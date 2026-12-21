"""Parser and lowering. One IR (nested tuples) feeds all three back ends: solver, interpreter, Lean.

IR: ('n',int) ('t',bool) ('v',name) ('old',e) ('sum',e) (op,a,b) for + - * <= < == and or =>,
('not',a) ('ite',c,a,b) ('mdf',a,b,d) ('mdc',a,b,d); code only: ('cadd',a,b) ('sadd',a,b).
"""
import ast, re

U64 = 2**64 - 1
MAXV = {'u8': 255, 'u32': 2**32 - 1, 'u64': U64, 'key': None}   # key: any natural number, only compared


class LangError(Exception):
    pass


def _imp(s):
    """Rewrite `a ==> b` (lowest precedence, right associative, any nesting) to implies(a, b)."""
    out, depth, cut, i, start = '', 0, None, 0, 0
    while i < len(s):
        if s[i] in '([':
            depth += 1
            j, d = i + 1, 1
            while j < len(s) and d:
                d += (s[j] in '([') - (s[j] in ')]')
                j += 1
            out += s[i] + _imp(s[i + 1:j - 1]) + s[j - 1:j]
            i, depth = j, depth - 1
        elif s.startswith('==>', i):
            return f"implies({out.strip()}, {_imp(s[i + 3:]).strip()})"
        else:
            out += s[i]
            i += 1
    return out


CMP = {ast.LtE: '<=', ast.Lt: '<', ast.Eq: '==', ast.GtE: '>=', ast.Gt: '>', ast.NotEq: '!='}


def parse_expr(src, prog):
    try:
        node = ast.parse(_imp(src.strip()), mode='eval').body
    except SyntaxError as e:
        raise LangError(f"syntax: {e.msg} in: {src.strip()}")
    return conv(node, prog)


def conv(n, p):
    r = lambda x: conv(x, p)
    if isinstance(n, ast.Constant):
        if isinstance(n.value, bool):
            return ('t', n.value)
        if isinstance(n.value, int):
            return ('n', n.value)
    if isinstance(n, ast.Name):
        if n.id in p.consts:
            return ('n', p.consts[n.id])
        return p.preds.get(n.id, ('v', n.id))
    if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name):
        f = f"{n.value.id}.{n.attr}"
        if f not in p.fields:
            raise LangError(f"unknown field {f}")
        return ('v', f)
    if isinstance(n, ast.BoolOp):
        op = 'and' if isinstance(n.op, ast.And) else 'or'
        out = r(n.values[0])
        for v in n.values[1:]:
            out = (op, out, r(v))
        return out
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
        return ('not', r(n.operand))
    if isinstance(n, ast.BinOp) and type(n.op) in (ast.Add, ast.Sub, ast.Mult):
        return ({ast.Add: '+', ast.Sub: '-', ast.Mult: '*'}[type(n.op)], r(n.left), r(n.right))
    if isinstance(n, ast.Compare):
        out, left = None, r(n.left)
        for o, c in zip(n.ops, n.comparators):
            if type(o) not in CMP:
                raise LangError("unsupported comparison")
            right, op = r(c), CMP[type(o)]
            t = {'>=': ('<=', right, left), '>': ('<', right, left),
                 '!=': ('not', ('==', left, right))}.get(op, (op, left, right))
            out, left = t if out is None else ('and', out, t), right
        return out
    if isinstance(n, ast.IfExp):
        return ('ite', r(n.test), r(n.body), r(n.orelse))
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
        f, a = n.func.id, [r(x) for x in n.args]
        table = {'mulDiv': ('mdf', 3), 'mulDivCeil': ('mdc', 3), 'implies': ('=>', 2), 'old': ('old', 1),
                 'sum': ('sum', 1), 'checked_add': ('cadd', 2), 'sat_add': ('sadd', 2)}
        if f in ('min', 'max') and len(a) == 2:
            c = ('<=', a[0], a[1])
            return ('ite', c, a[0], a[1]) if f == 'min' else ('ite', c, a[1], a[0])
        if f in table and len(a) == table[f][1]:
            return (table[f][0], *a)
        raise LangError(f"unknown function {f}/{len(a)}")
    raise LangError(f"not in the language: {ast.unparse(n)}")


def names(e, out=None):
    out = set() if out is None else out
    if e[0] == 'v':
        out.add(e[1])
    else:
        for x in e[1:]:
            if isinstance(x, tuple):
                names(x, out)
    return out


def has(e, tag):
    return e[0] == tag or any(has(x, tag) for x in e[1:] if isinstance(x, tuple))


def subst(e, cur, old=None):
    """Replace names through `cur`; inside old(...) through `old`. Sums become the variables sum<k> / sum<k>'."""
    if e[0] == 'v':
        if e[1] not in cur:
            raise LangError(f"unknown or out-of-scope name {e[1]}")
        return cur[e[1]]
    if e[0] == 'old':
        if old is None:
            raise LangError("old() is only meaningful in promise/assert/update")
        return subst(e[1], old, old)
    if e[0] == 'sum':
        return cur[e]
    return (e[0], *[subst(x, cur, old) if isinstance(x, tuple) else x for x in e[1:]])


def typeof(e, ty):
    """Return 'int', 'bool' or 'key'; raise on a mixture. ty: name -> declared type."""
    t = e[0]
    k = lambda x: typeof(x, ty)
    def want(xs, w):
        for x in xs:
            if k(x) != w and not (w == 'key' and x[0] == 'n'):
                raise LangError(f"type error: expected {w}: {show(x)}")
    if t == 'n': return 'int'
    if t == 't': return 'bool'
    if t == 'v':
        d = ty.get(e[1])
        if d is None: raise LangError(f"unknown name {e[1]}")
        return d if d in ('bool', 'key') else 'int'
    if t == 'old': return k(e[1])
    if t == 'sum': want([e[1]], 'int'); return 'int'
    if t in ('+', '-', '*', 'cadd', 'sadd', 'mdf', 'mdc'): want(e[1:], 'int'); return 'int'
    if t in ('<=', '<'): want(e[1:], 'int'); return 'bool'
    if t == '==':
        a, b = k(e[1]), k(e[2])
        if a != b and not (a == 'key' and e[2][0] == 'n' or b == 'key' and e[1][0] == 'n'):
            raise LangError(f"type error: comparing {a} with {b}: {show(e)}")
        return 'bool'
    if t in ('and', 'or', '=>', 'not'): want(e[1:], 'bool'); return 'bool'
    if t == 'ite':
        want([e[1]], 'bool'); want([e[3]], k(e[2])); return k(e[2])
    raise LangError(t)


def show(e):
    t = e[0]
    if t == 'n': return 'NOCAP' if e[1] == U64 else str(e[1])
    if t == 't': return str(e[1])
    if t == 'v': return e[1]
    if t in ('old', 'sum'): return f"{t}({show(e[1])})"
    if t == 'mdf': return f"mulDiv({', '.join(map(show, e[1:]))})"
    if t == 'mdc': return f"mulDivCeil({', '.join(map(show, e[1:]))})"
    if t == 'not': return f"not ({show(e[1])})"
    if t == 'ite': return f"({show(e[2])} if {show(e[1])} else {show(e[3])})"
    return f"({show(e[1])} {'==>' if t == '=>' else t} {show(e[2])})"


class Program:
    def __init__(self, model_src, spec_src):
        self.consts, self.preds, self.fields, self.types = {}, {}, {}, {}
        self.many = None
        self.init, self.contracts, self.ops = [], {}, {}
        self.ghosts, self.updates = {}, {}
        self.invariants, self.promises, self.asserts = {}, {}, []   # asserts: (op, name, expr) in file order
        self._model(model_src)
        for ln in spec_src.splitlines():
            ln = re.sub(r'\s+#.*|^#.*', '', ln).strip()
            if ln:
                self.add_spec(ln)

    def _model(self, src):
        lines = [re.sub(r'#.*', '', l).rstrip() for l in src.splitlines()]
        i = 0
        while i < len(lines):
            l = lines[i]
            j = i + 1
            if not l:
                i = j
                continue
            while j < len(lines) and (not lines[j] or lines[j][0] == ' '):
                j += 1
            body, w = lines[i + 1:j], l.split()[0]
            if w == 'const':
                m = re.match(r'const (\w+) = (\d+)$', l)
                self.consts[m[1]] = int(m[2])
            elif w in ('account', 'accounts'):
                name = re.match(r'\w+ (\w+):', l)[1]
                if w == 'accounts':
                    self.many = name
                for b in filter(None, body):
                    f, t = [x.strip() for x in b.split(':')]
                    self.fields[f"{name}.{f}"] = t
            elif w == 'pred':
                self._pred(l)
            elif w == 'init':
                self.init.append(parse_expr(l[5:], self))
            elif w in ('contract', 'op'):
                tree = ast.parse('\n' * i + '\n'.join(['def' + l[len(w):]] + body)).body[0]
                args = {a.arg: (a.annotation.id if a.annotation else 'u64') for a in tree.args.args}
                (self.contracts if w == 'contract' else self.ops)[tree.name] = (args, tree.body)
            else:
                raise LangError(f"line {i + 1}: {l}")
            i = j

    def _pred(self, l):
        m = re.match(r'pred (\w+) = (.*)', l)
        self.preds[m[1]] = parse_expr(m[2], self)

    def add_spec(self, ln):
        w = ln.split()[0]
        if w == 'pred':
            return self._pred(ln)
        if w == 'ghost':
            m = re.match(r'ghost (\S+) = (\d+)$', ln)
            self.fields[m[1]], self.ghosts[m[1]] = 'ghost', int(m[2])
            return
        if w == 'update':
            m = re.match(r'update (\w+) (\S+) = (.*)', ln)
            if m[2] not in self.ghosts:
                raise LangError(f"update of a non-ghost field {m[2]}")
            self.updates.setdefault(m[1], []).append((m[2], parse_expr(m[3], self)))
            return
        m = re.match(r'(invariant) ()(\w+):(.*)', ln) or re.match(r'(promise|assert) (\w+) (\w+):(.*)', ln)
        if not m:
            raise LangError(f"cannot parse: {ln}")
        e = parse_expr(m[4], self)
        if w == 'invariant':
            if has(e, 'old'):
                raise LangError("an invariant speaks about one state: old() not allowed")
            typeof(e, self.fields)
            self.invariants[m[3]] = e
        elif w == 'promise':
            self.promises[(m[2], m[3])] = e
        else:
            self.asserts.append((m[2], m[3], e))

    def is_many(self, f):
        return f.startswith(self.many + '.')

    def sums(self):
        """All distinct sum(...) bodies in the spec, in order of appearance."""
        out = []
        def go(e):
            if e[0] == 'sum' and e not in out:
                out.append(e)
            for x in e[1:]:
                if isinstance(x, tuple):
                    go(x)
        for e in [*self.invariants.values(), *self.promises.values(), *[a[2] for a in self.asserts]]:
            go(e)
        return out


class Flat:
    """An op as straight-line facts:  items = ('let',name,e) | ('req',cond,line) | ('ob',cond,line,text).
    cur: field/local -> IR of its final value.  Conditions are already guarded by the enclosing ifs."""

    def __init__(self, prog, op):
        self.p, self.op, self.items, self.count = prog, op, [], {}
        args, body = prog.ops[op]
        self.args = args
        self.pre = {f: ('v', f) for f in prog.fields}
        self.types = dict(prog.fields, **args)
        env = dict(self.pre, **{a: ('v', a) for a in args})
        self.cur = self.block(body, env, ('t', True))
        for g, e in prog.updates.get(op, []):
            e2 = subst(e, self.cur, dict(self.pre, **{a: ('v', a) for a in args}))
            self.cur[g] = self.let(g, e2, 'ghost')

    def let(self, name, e, ty):
        k = self.count[name] = self.count.get(name, 0) + 1
        ssa = f"{name}#{k}" if k > 1 or name in self.p.fields else name
        self.types[ssa] = ty
        self.items.append(('let', ssa, e))
        return ('v', ssa)

    def emit(self, kind, g, c, line, text=''):
        self.items.append((kind, c if g == ('t', True) else ('=>', g, c), line, text))

    def low(self, e, env, g, line):
        t = e[0]
        if t == 'ite':
            c = self.low(e[1], env, g, line)
            return ('ite', c, self.low(e[2], env, ('and', g, c), line), self.low(e[3], env, ('and', g, ('not', c)), line))
        if t in ('n', 't'):
            return e
        if t == 'v':
            if e[1] not in env:
                raise LangError(f"line {line}: unknown name {e[1]}")
            return env[e[1]]
        a = [self.low(x, env, g, line) for x in e[1:]]
        if t == '+':
            self.emit('ob', g, ('<=', ('+', *a), ('n', U64)), line, f"{show(e[1])} + {show(e[2])}")
        elif t == '-':
            self.emit('ob', g, ('<=', a[1], a[0]), line, f"{show(e[1])} - {show(e[2])}")
        elif t == 'cadd':
            self.emit('req', g, ('<=', ('+', *a), ('n', U64)), line)
            return ('+', *a)
        elif t == 'sadd':
            s = ('+', *a)
            return ('ite', ('<=', s, ('n', U64)), s, ('n', U64))
        elif t in ('mdf', 'mdc'):
            self.emit('req', g, ('<', ('n', 0), a[2]), line)
            self.emit('req', g, ('<=', (t, *a), ('n', U64)), line)
        elif t in ('*', 'old', 'sum'):
            raise LangError(f"line {line}: {t} is not allowed in code")
        return (t, *a)

    def block(self, body, env, g):
        env = dict(env)
        for s in body:
            ln = s.lineno
            if isinstance(s, ast.If):
                c = self.low(conv(s.test, self.p), env, g, ln)
                e1 = self.block(s.body, env, c if g == ('t', True) else ('and', g, c))
                e2 = self.block(s.orelse, env, ('not', c) if g == ('t', True) else ('and', g, ('not', c)))
                for n in list(dict.fromkeys([*e1, *e2])):
                    if n not in e1 or n not in e2:
                        env.pop(n, None)          # defined in one branch only: out of scope after the if
                    elif e1[n] != e2[n]:
                        env[n] = self.let(n, ('ite', c, e1[n], e2[n]), self.types.get(n) or self.lty(e1[n]))
                    else:
                        env[n] = e1[n]
            elif isinstance(s, ast.Assign) and len(s.targets) == 1:
                t = s.targets[0]
                n = t.id if isinstance(t, ast.Name) else f"{t.value.id}.{t.attr}"
                if '.' in n and (n not in self.p.fields or n in self.p.ghosts):
                    raise LangError(f"line {ln}: cannot assign {n}")
                e = self.low(conv(s.value, self.p), env, g, ln)
                env[n] = self.let(n, e, self.p.fields.get(n) or self.lty(e))
            elif isinstance(s, ast.Expr) and isinstance(s.value, ast.Call):
                f, a = s.value.func.id, s.value.args
                if f == 'require':
                    self.emit('req', g, self.low(conv(a[0], self.p), env, g, ln), ln)
                elif f in self.p.contracts:
                    ps, cb = self.p.contracts[f]
                    inner = {k: v for k, v in env.items() if '.' in k}
                    inner.update({q: self.low(conv(x, self.p), env, g, ln) for q, x in zip(ps, a)})
                    out = self.block(cb, inner, g)
                    env.update({k: v for k, v in out.items() if '.' in k})
                else:
                    raise LangError(f"line {ln}: unknown statement {f}")
            else:
                raise LangError(f"line {ln}: only require, if, assignment and contract calls")
        return env

    def lty(self, e):
        t = typeof(e, self.types)
        return 'u64' if t == 'int' else t
