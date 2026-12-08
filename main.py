import os

# Token-literal parsing: map each literal token straight to its implication
# graph node, so the hot path never converts literals with int().
# Literal v -> node 2*(v-1); literal -v -> node 2*(v-1)+1; negation is node^1.
_KEYS = [str(_i).encode() for _i in range(1, 2001)]
TM = dict(zip(_KEYS, range(0, 4000, 2)))
TM.update(zip([b'-' + _k for _k in _KEYS], range(1, 4000, 2)))
TM_GET = TM.__getitem__
del _KEYS

# Stamp array for closure membership tests, shared across instances of one
# run; the stamp counter only grows, so no clearing is ever needed.
SEEN = [0] * 4000
STAMP = [0]


def solve_instance(toks, pos, n, m):
    """Decide one 2-SAT instance with Even-Itai-Shamir propagation.

    For each unassigned variable v, take the implication closure of v.
    If it reaches -v, v is forced false: take the closure of -v instead,
    and reaching v there proves UNSAT. Otherwise the closure is assigned
    true. A closure holding both y and -y would reach -v by contrapositive
    edges, so an accepted closure is always consistent.
    """
    N = 2 * n
    adj = [None] * N
    nodes = list(map(TM_GET, toks[pos:pos + 2 * m]))
    pos += 2 * m
    for ia, ib in zip(nodes[0::2], nodes[1::2]):
        na = ia ^ 1
        nb = ib ^ 1
        lst = adj[na]
        if lst is None:
            adj[na] = [ib]
        else:
            lst.append(ib)
        lst = adj[nb]
        if lst is None:
            adj[nb] = [ia]
        else:
            lst.append(ia)
    is_true = bytearray(N)
    seen = SEEN
    stamp = STAMP[0]
    stack = []
    reached = []
    sappend = stack.append
    spop = stack.pop
    rappend = reached.append
    for v in range(0, N, 2):
        if adj[v] is None and adj[v ^ 1] is None:
            continue
        if is_true[v] or is_true[v ^ 1]:
            continue
        stamp += 1
        stack.clear()
        reached.clear()
        sappend(v)
        seen[v] = stamp
        flip = False
        while stack:
            x = spop()
            rappend(x)
            if x == (v ^ 1):
                flip = True
                break
            if is_true[x]:
                continue
            nbrs = adj[x]
            if nbrs is None:
                continue
            for y in nbrs:
                if seen[y] != stamp:
                    seen[y] = stamp
                    sappend(y)
        if flip:
            stamp += 1
            stack.clear()
            reached.clear()
            sappend(v ^ 1)
            seen[v ^ 1] = stamp
            while stack:
                x = spop()
                rappend(x)
                if x == v:
                    STAMP[0] = stamp
                    return 'UNSAT', pos
                if is_true[x]:
                    continue
                nbrs = adj[x]
                if nbrs is None:
                    continue
                for y in nbrs:
                    if seen[y] != stamp:
                        seen[y] = stamp
                        sappend(y)
        for x in reached:
            is_true[x] = 1
    STAMP[0] = stamp
    return 'SAT', pos


def main():
    inp = None
    for name in os.listdir('/input'):
        if name.endswith('.in'):
            inp = name
            break
    with open('/input/' + inp, 'rb') as f:
        data = f.read()
    toks = data.split()
    T = int(toks[0])
    pos = 1
    out = []
    for _ in range(T):
        n = int(toks[pos])
        m = int(toks[pos + 1])
        pos += 2
        ans, pos = solve_instance(toks, pos, n, m)
        out.append(ans)
    os.makedirs('/output', exist_ok=True)
    with open('/output/' + inp[:-3] + '.out', 'w') as f:
        f.write('\n'.join(out) + '\n')


main()
