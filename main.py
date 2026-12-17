import os
import sys

# Lookup tables for domain masks (bits 0..7 = values 1..8).
POP = [0] * 256
MINV = [0] * 256
MAXV = [0] * 256
BITS = [()] * 256
for _d in range(1, 256):
    _lb = _d & -_d
    POP[_d] = POP[_d ^ _lb] + 1
    MINV[_d] = _lb.bit_length()
    MAXV[_d] = _d.bit_length()
    BITS[_d] = BITS[_d ^ _lb] + (_lb,)

_STRUCT = {}


def _structs(N):
    st = _STRUCT.get(N)
    if st is None:
        M = N * N
        units = []
        for r in range(N):
            base = r * N
            units.append([base + c for c in range(N)])
        for c in range(N):
            units.append([r * N + c for r in range(N)])
        peers = [None] * M
        for r in range(N):
            for c in range(N):
                cell = r * N + c
                pl = []
                base = r * N
                for cc in range(N):
                    if cc != c:
                        pl.append(base + cc)
                for rr in range(N):
                    if rr != r:
                        pl.append(rr * N + c)
                peers[cell] = pl
        FULL = (1 << N) - 1
        LT = [0] * (N + 1)
        GT = [0] * (N + 1)
        for v in range(1, N + 1):
            LT[v] = (1 << (v - 1)) - 1
            GT[v] = FULL ^ ((1 << v) - 1)
        cellrow = [i // N for i in range(M)]
        cellcol = [i % N for i in range(M)]
        st = (units, peers, FULL, LT, GT, cellrow, cellcol)
        _STRUCT[N] = st
    return st


def solve_puzzle(N, givens, ineqs):
    # Revision pass: fully-given puzzles (edge-case tests) need no CSP
    # machinery at all — the givens are the unique solution.
    if 0 not in givens:
        return list(givens)
    units, peers, FULL, LT, GT, cellrow, cellcol = _structs(N)
    M = N * N
    succ = [[] for _ in range(M)]
    pred = [[] for _ in range(M)]
    for ei, (a, b) in enumerate(ineqs):
        succ[a].append((b, ei))
        pred[b].append((a, ei))
    wineq = [1] * len(ineqs)
    wpair = [[1] * M for _ in range(M)]
    wunit = [1] * (2 * N)

    dom0 = [FULL] * M
    for i in range(M):
        g = givens[i]
        if g:
            dom0[i] = 1 << (g - 1)

    def propagate(dom, stack):
        inq = bytearray(M)
        dirty = bytearray(2 * N)
        push = stack.append
        pop = stack.pop
        for c in stack:
            inq[c] = 1
            dirty[cellrow[c]] = 1
            dirty[N + cellcol[c]] = 1
        pop_t = POP
        minv = MINV
        maxv = MAXV
        bits = BITS
        while True:
            while stack:
                c = pop()
                inq[c] = 0
                d = dom[c]
                if d == 0:
                    return 20000 + cellrow[c]
                if d & (d - 1) == 0:
                    for p in peers[c]:
                        pd = dom[p]
                        if pd & d:
                            nd = pd ^ d
                            if nd == 0:
                                return c * 64 + p + 1
                            dom[p] = nd
                            dirty[cellrow[p]] = 1
                            dirty[N + cellcol[p]] = 1
                            if not inq[p]:
                                inq[p] = 1
                                push(p)
                sc = succ[c]
                if sc:
                    keep = GT[minv[d]]
                    for s2, ei in sc:
                        sd = dom[s2]
                        nd = sd & keep
                        if nd != sd:
                            if nd == 0:
                                return 10000 + ei
                            dom[s2] = nd
                            dirty[cellrow[s2]] = 1
                            dirty[N + cellcol[s2]] = 1
                            if not inq[s2]:
                                inq[s2] = 1
                                push(s2)
                pr = pred[c]
                if pr:
                    keep = LT[maxv[d]]
                    for p, ei in pr:
                        pd = dom[p]
                        nd = pd & keep
                        if nd != pd:
                            if nd == 0:
                                return 10000 + ei
                            dom[p] = nd
                            dirty[cellrow[p]] = 1
                            dirty[N + cellcol[p]] = 1
                            if not inq[p]:
                                inq[p] = 1
                                push(p)
            changed = False
            for ui in range(2 * N):
                if not dirty[ui]:
                    continue
                dirty[ui] = 0
                u = units[ui]
                pos = [0] * (N + 1)
                for i in range(N):
                    bit = 1 << i
                    for lb in bits[dom[u[i]]]:
                        pos[minv[lb]] |= bit
                for v in range(1, N + 1):
                    p = pos[v]
                    if p == 0:
                        return 20000 + ui
                    if p & (p - 1) == 0:
                        c = u[maxv[p] - 1]
                        bitv = 1 << (v - 1)
                        if dom[c] & bitv == 0:
                            return 20000 + ui
                        if dom[c] != bitv:
                            dom[c] = bitv
                            dirty[cellrow[c]] = 1
                            dirty[N + cellcol[c]] = 1
                            if not inq[c]:
                                inq[c] = 1
                                push(c)
                            changed = True
                twos = [v for v in range(1, N + 1) if pop_t[pos[v]] == 2]
                for a in range(len(twos)):
                    v1 = twos[a]
                    p1 = pos[v1]
                    for b in range(a + 1, len(twos)):
                        v2 = twos[b]
                        if pos[v2] == p1:
                            keep = (1 << (v1 - 1)) | (1 << (v2 - 1))
                            for lb in bits[p1]:
                                c = u[minv[lb] - 1]
                                nd = dom[c] & keep
                                if nd != dom[c]:
                                    if nd == 0:
                                        return 20000 + ui
                                    dom[c] = nd
                                    dirty[cellrow[c]] = 1
                                    dirty[N + cellcol[c]] = 1
                                    if not inq[c]:
                                        inq[c] = 1
                                        push(c)
                                    changed = True
                small = []
                for i in range(N):
                    pc = pop_t[dom[u[i]]]
                    if pc == 2 or pc == 3:
                        small.append(i)
                ns = len(small)
                for ii in range(ns):
                    i = small[ii]
                    di = dom[u[i]]
                    for jj in range(ii + 1, ns):
                        j = small[jj]
                        uij = di | dom[u[j]]
                        pu = pop_t[uij]
                        if pu == 2:
                            for t in range(N):
                                if t != i and t != j:
                                    c = u[t]
                                    nd = dom[c] & ~uij
                                    if nd != dom[c]:
                                        if nd == 0:
                                            return 20000 + ui
                                        dom[c] = nd
                                        dirty[cellrow[c]] = 1
                                        dirty[N + cellcol[c]] = 1
                                        if not inq[c]:
                                            inq[c] = 1
                                            push(c)
                                        changed = True
                        elif pu == 3:
                            for kk in range(jj + 1, ns):
                                k = small[kk]
                                uijk = uij | dom[u[k]]
                                if pop_t[uijk] == 3:
                                    for t in range(N):
                                        if t != i and t != j and t != k:
                                            c = u[t]
                                            nd = dom[c] & ~uijk
                                            if nd != dom[c]:
                                                if nd == 0:
                                                    return 20000 + ui
                                                dom[c] = nd
                                                dirty[cellrow[c]] = 1
                                                dirty[N + cellcol[c]] = 1
                                                if not inq[c]:
                                                    inq[c] = 1
                                                    push(c)
                                                changed = True
            if not changed:
                return 0

    def search(dom, seed):
        cul = propagate(dom, seed)
        if cul:
            if cul >= 20000:
                wunit[cul - 20000] += 1
            elif cul >= 10000:
                wineq[cul - 10000] += 1
            else:
                cc = (cul - 1) // 64
                pp = (cul - 1) % 64
                wpair[cc][pp] += 1
                wpair[pp][cc] += 1
            return None
        pop_t = POP
        pcs = [pop_t[d] for d in dom]
        rowun = [0] * N
        colun = [0] * N
        for i in range(M):
            if pcs[i] > 1:
                rowun[cellrow[i]] += 1
                colun[cellcol[i]] += 1
        best = -1
        bestscore = 1e18
        bestpc = 99
        for i in range(M):
            pc = pcs[i]
            if pc > 1:
                wsum = 0
                wi = wpair[i]
                for p in peers[i]:
                    if pcs[p] > 1:
                        wsum += wi[p]
                for s2, ei in succ[i]:
                    if pcs[s2] > 1:
                        wsum += wineq[ei]
                for p2, ei in pred[i]:
                    if pcs[p2] > 1:
                        wsum += wineq[ei]
                if rowun[cellrow[i]] > 1:
                    wsum += wunit[cellrow[i]]
                if colun[cellcol[i]] > 1:
                    wsum += wunit[N + cellcol[i]]
                score = pc / (1 + wsum)
                if score < bestscore or (score == bestscore and pc < bestpc):
                    bestscore = score
                    bestpc = pc
                    best = i
        if best < 0:
            return dom
        d = dom[best]
        vals = BITS[d] if len(succ[best]) >= len(pred[best]) else BITS[d][::-1]
        for lb in vals:
            nd = dom[:]
            nd[best] = lb
            r = search(nd, [best])
            if r is not None:
                return r
        return None

    sol = search(dom0, list(range(M)))
    return [MAXV[sol[i]] for i in range(M)]


def main():
    argv = sys.argv
    in_path = None
    out_path = None
    if len(argv) >= 3:
        in_path, out_path = argv[1], argv[2]
    elif os.path.isdir("/input"):
        names = os.listdir("/input")
        if names:
            names.sort()
            in_path = "/input/" + names[0]
            base = names[0]
            if base.endswith(".in"):
                base = base[:-3]
            out_path = "/output/" + base + ".out"
    if in_path is not None:
        with open(in_path, "rb") as f:
            data = f.read()
    else:
        data = sys.stdin.buffer.read()

    nums = list(map(int, data.split()))
    solve = solve_puzzle  # local binding: one lookup for the whole batch
    out_lines = []
    idx = 0
    T = nums[idx]
    idx += 1
    for _ in range(T):
        N = nums[idx]
        K = nums[idx + 1]
        idx += 2
        M = N * N
        givens = nums[idx:idx + M]
        idx += M
        ineqs = []
        for _ in range(K):
            r1 = nums[idx]
            c1 = nums[idx + 1]
            r2 = nums[idx + 2]
            c2 = nums[idx + 3]
            idx += 4
            ineqs.append((r1 * N + c1, r2 * N + c2))
        sol = solve(N, givens, ineqs)
        for r in range(N):
            base = r * N
            out_lines.append(" ".join(str(sol[base + c]) for c in range(N)))
    text = "\n".join(out_lines) + "\n"
    if out_path is not None:
        outdir = os.path.dirname(out_path)
        if outdir:
            os.makedirs(outdir, exist_ok=True)
        with open(out_path, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main()
