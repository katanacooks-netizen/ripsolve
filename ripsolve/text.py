"""Short text answers. Hard cap: 40 lines / 4 KB unless --more is given. Never raw solver output."""
from .lang import show, names, U64
from .db import PROVED, FALSE, UNDECIDED, cone, DB
from .vc import predicate

CAP_LINES, CAP_BYTES = 40, 4096


def cap(lines, more=False):
    if more:
        return '\n'.join(lines)
    out, n = [], 0
    for l in lines:
        l = l if len(l) <= 220 else l[:217] + '...'
        if len(out) >= CAP_LINES - 1 or n + len(l) > CAP_BYTES - 60:
            out.append(f'... {len(lines) - len(out)} more lines (--more)')
            break
        out.append(l)
        n += len(l) + 1
    return '\n'.join(out)


def num(v):
    return str(v) if isinstance(v, bool) or v < 2**40 else 'MAX' if v == U64 else f'{v} (~2^{v.bit_length() - 1})'


def fields(db, S, only=None):
    """Named values of a state; words of a layout are shown through their named parts. Zeros are left out."""
    out = []
    for f, v in S.items():
        a, _, b = f.partition('.')
        if a in db.p.layouts or f.startswith('rest') or not v or only is not None and f not in only:
            continue
        out.append(f'{f}={num(v)}')
    for lay in db.p.layouts:
        for f, e in db.p.views.items():
            if f.startswith(lay + '.') and names(e) <= S.keys() and (only is None or names(e) & only):
                v = predicate(e)(S)
                if v: out.append(f'{f}={num(v)}')
    return ', '.join(out) or 'everything 0'


def trace(db, tr):
    out = []
    for i, (op, actor, args, S) in enumerate(tr):
        if op == 'initial state':
            out.append(f'  0. initial state: {fields(db, S)}')
        else:
            who = {'r': '', 'o': ' [second account]'}[actor] if db.p.many else ''
            ch = {f: v for f, v in S.items() if v != tr[i - 1][3][f]}
            show_ = fields(db, {**S}, set(ch)) if ch else 'nothing changes'
            zero = [f for f, v in ch.items() if not v and f.split('.')[0] not in db.p.layouts]
            out.append(f"  {i}. {op}({', '.join(f'{k}={num(v)}' for k, v in args.items() if v)}){who} -> "
                       + show_ + (', now 0: ' + ', '.join(zero) if zero else ''))
    return out


def open_(db, nodes, more=False):
    top = {n: x for n, x in nodes.items() if '@' not in n}
    c = {s: [n for n, x in top.items() if x['status'] == s] for s in (PROVED, FALSE, UNDECIDED)}
    out = [f"{db.name}: {len(c[PROVED])} proved, {len(c[FALSE])} false, {len(c[UNDECIDED])} undecided;"
           f" invariants accepted: {len(db.d['accepted'])}"]
    for n in sorted(c[UNDECIDED], key=lambda n: DB.size(top[n]['vc'])):
        x = top[n]
        out.append(f"UNDECIDED {n}  size {DB.size(x['vc'])}: {x['why']}")
        for k in x['kids']:
            if nodes[k]['status'] == UNDECIDED:
                out.append(f"    not yet shown to be preserved: {k}  size {DB.size(nodes[k]['vc'])}")
    for n in c[FALSE]:
        out.append(f"FALSE {n}: broken by {len(top[n]['trace']) - 1} transaction(s); see why {n}")
    if db.d['accepted']:
        out += ['invariants in use:'] + [f'    {n}: {s}' for n, s in db.d['accepted'].items()]
    if more:
        out += [f'PROVED {n}' for n in c[PROVED]]
    return cap(out, more)


def why(db, nodes, name, more=False):
    last = db.d.get('last', {})
    if name not in nodes and name in last:
        v = last[name]
        out = [f"{v['verdict']} {name}: {v.get('text', '')}", '  ' + v['why']]
        if v.get('trace'): out += trace(db, v['trace'])
        elif v.get('state'): out.append('  state before: ' + fields(db, {k: x for k, x in v['state'].items()}))
        return cap(out, more)
    if name not in nodes:
        near = [n for n in nodes if name in n]
        if len(near) != 1:
            return f'no node {name}' + (f"; did you mean {', '.join(near[:6])}" if near else '')
        name = near[0]
    x = nodes[name]
    vc = x['vc']
    out = [f"{x['status']} {name}"]
    if x['status'] == PROVED:
        uses = sorted({l[1] for l in x['core'] if l[0] == 'asm'})
        return cap(out + ['  follows from: ' + ('; '.join(uses) or 'definitions only')], more)
    out.append('  want: ' + show(vc.goal))
    if x['status'] == FALSE:
        return cap(out + ['  this sequence of transactions breaks it:'] + trace(db, x['trace']), more)
    items, seen = cone(vc)
    first = names(vc.goal)
    items.sort(key=lambda it: 0 if it[0] == 'let' and it[1] in first else 1 if it[0] == 'let' else 2 - bool(names(it[2]) & first))
    kids = [k for k in x['kids'] if nodes[k]['status'] == UNDECIDED]
    if x['state']:
        E = dict(x['state'])
        vc.violates(E)
        out.append('  state not ruled out (it may be unreachable; an invariant that excludes it would help):')
        out.append('    ' + fields(db, x['state'], None if more else seen | first))
        vals = [f"{it[1]}={num(E[it[1]])}" for it in items if it[0] == 'let' and it[1] in E]
        if vals: out.append('    then ' + ', '.join(vals[:14]))
    else:
        out.append('  ' + x['why'])
    if kids: out.append('  as an invariant it is not shown to be preserved by: ' + ', '.join(k.split('@')[1] for k in kids))
    out.append('  relevant facts:')
    for it in items if more else items[:14]:
        out.append(f"    {it[1]} = {show(it[2])}" if it[0] == 'let' else f"    [{it[1]}] {show(it[2])}")
    if len(items) > 14 and not more: out.append(f'    ... {len(items) - 14} more facts (--more)')
    return cap(out, more)


def feed(db, verdict, rec, nodes, more=False):
    s = rec['seconds']
    c = ', '.join(f'{v} {k}' for k, v in rec['counts'].items())
    out = [f"feed #{len(db.d['feeds'])}: {rec['n']} candidate(s) in {s['total']} s -> {c}"]
    if len(verdict) <= 60 or more:
        for n, v in verdict.items():
            op = f" [{v['op']}]" if v.get('op') else ''
            st = f"; state: {fields(db, v['state'])}" if v.get('state') and len(verdict) <= 12 else ''
            out.append(f"  {v['verdict']}{op} {n}: {v.get('text', '')} -- {v['why']}{st}")
    out.append('needed by some promise: ' + (', '.join(f"{n}: {db.d['accepted'][n]}" for n in rec['needed']) or 'none'))
    out.append(f"left undecided: {', '.join(rec['open']) or 'nothing'}" + (f"; false: {', '.join(rec['false'])}" if rec['false'] else ''))
    return cap(out, more)
