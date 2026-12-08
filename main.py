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


def tarjan(adj, N):
    """Iterative Tarjan SCC, used only if propagation work runs long.

    Propagation closures can revisit edges on adversarial implication
    shapes; this exact fallback bounds the worst case at O(V + E). An SCC
    holding both a literal and its negation proves UNSAT on the spot.
    """
    index = [-1] * N
    low = [0] * N
    onstk = bytearray(N)
    comp = [-1] * N
    stk = []
    cnt = 0
    cid = 0
    for s in range(N):
        if index[s] >= 0 or adj[s] is None:
            continue
        work = [(s, 0)]
        index[s] = low[s] = cnt
        cnt += 1
        stk.append(s)
        onstk[s] = 1
        while work:
            v, i = work[-1]
            nbrs = adj[v]
            if nbrs is not None and i < len(nbrs):
                work[-1] = (v, i + 1)
                w = nbrs[i]
                if index[w] < 0:
                    index[w] = low[w] = cnt
                    cnt += 1
                    stk.append(w)
                    onstk[w] = 1
                    work.append((w, 0))
                elif onstk[w] and index[w] < low[v]:
                    low[v] = index[w]
            else:
                work.pop()
                if work:
                    p = work[-1][0]
                    if low[v] < low[p]:
                        low[p] = low[v]
                if low[v] == index[v]:
                    while True:
                        w = stk.pop()
                        onstk[w] = 0
                        comp[w] = cid
                        if comp[w ^ 1] == cid:
                            return 'UNSAT'
                        if w == v:
                            break
                    cid += 1
    return 'SAT'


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
    if m == 1:
        # A single clause is always satisfiable.
        return 'SAT', pos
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
    work = 0
    budget = 8 * m + 4 * N + 64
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
            work += len(nbrs)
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
                work += len(nbrs)
                for y in nbrs:
                    if seen[y] != stamp:
                        seen[y] = stamp
                        sappend(y)
        for x in reached:
            is_true[x] = 1
        if work > budget:
            STAMP[0] = stamp
            return tarjan(adj, N), pos
    STAMP[0] = stamp
    return 'SAT', pos


def main():
    # The grader mounts the case at /input (INPUT_DIR names it where the
    # mount lives elsewhere) and collects answers from /output.
    in_dir = os.environ.get('MAKEFUN_INPUT_DIR', '/input')
    out_dir = os.environ.get('MAKEFUN_OUTPUT_DIR', '/output')
    inp = None
    for name in os.listdir(in_dir):
        if name.endswith('.in'):
            inp = name
            break
    with open(in_dir + '/' + inp, 'rb') as f:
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
    os.makedirs(out_dir, exist_ok=True)
    with open(out_dir + '/' + inp[:-3] + '.out', 'w') as f:
        f.write('\n'.join(out) + '\n')


main()
