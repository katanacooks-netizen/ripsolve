"""Long-running process: one loaded program, commands over a unix socket."""
import json, os, socket, sys, time
from .db import DB
from .templates import templates
from . import text


def handle(db, q):
    t = time.time()
    db.load()
    cmd, more = q['cmd'], q.get('more', False)
    if cmd == 'open':
        out = text.open_(db, db.nodes(), more)
    elif cmd == 'why':
        out = text.why(db, db.nodes(), q['args'][0], more)
    elif cmd == 'feed':
        c = q['args'] or [l for l in (x.split('#')[0].strip() for x in q.get('stdin', '').splitlines()) if l]
        out = text.feed(db, *db.feed(c, q.get('source', 'user')), more)
    elif cmd == 'infer':
        c = templates(db.p, int(q['args'][0]) if q['args'] else None)
        out = text.feed(db, *db.feed(c, 'templates'), more)
    elif cmd == 'log':
        rows = [f"#{i + 1} {f['at']} {f['source']}: {f['n']} fed, {f['seconds']['total']} s, {f['counts']}, needed {f['needed']},"
                f" undecided left {len(f['open'])}" for i, f in enumerate(db.d['feeds'])]
        out = text.cap(rows or ['no feeds yet'], more)
    elif cmd == 'reset':
        db.__init__(db.name, db.root, db.search_secs, fresh=True)
        db.save()
        out = 'forgot accepted invariants, cache and log'
    else:
        out = f'unknown command {cmd}'
    return dict(text=out, ms=round((time.time() - t) * 1000, 1))


def main(name, root):
    path = os.path.join(root, '.state', name + '.sock')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    db = DB(name, root)
    if os.path.exists(path): os.unlink(path)
    srv = socket.socket(socket.AF_UNIX)
    srv.bind(path)
    srv.listen(8)
    srv.settimeout(3600)
    while True:
        try:
            c, _ = srv.accept()
        except socket.timeout:
            return os.unlink(path)
        with c, c.makefile('rwb') as f:
            q = json.loads(f.readline())
            if q['cmd'] == 'stop':
                f.write(b'{"text": "stopped", "ms": 0}\n')
                f.flush()
                return os.unlink(path)
            try:
                r = handle(db, q)
            except Exception as e:
                if os.environ.get('RIPSOLVE_DEBUG'): raise
                r = dict(text=f'error: {type(e).__name__}: {e}', ms=0)
            f.write(json.dumps(r).encode() + b'\n')
            f.flush()


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2])
