"""Run after lake build. Python 3.10+, standard library only."""
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from msvc_diameter5 import solve


def partitions(n, least=1):
    if n == 0:
        yield ()
    for x in range(least, n + 1):
        for rest in partitions(n - x, x):
            yield (x,) + rest


def trees():
    yield 1, []
    for n in range(2, 14):
        for i in range((n - 2) // 2 + 1):
            for left in partitions(i):
                for right in partitions(n - 2 - i):
                    if 2 * i == n - 2 and left > right:
                        continue
                    edges = [(0, 1)]
                    for root, side in enumerate((left, right)):
                        for size in side:
                            v = len(edges) + 1
                            edges.append((root, v))
                            edges.extend((v, v + j) for j in range(1, size))
                    yield n, edges


def exact(n, edges):
    # Subsets of vertices still present. Removing v now pays for all
    # its remaining incident edges. No orientation or centre is used.
    adj = [0] * n
    for a, b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    dp = [0] * (1 << n)
    for mask in range(1, 1 << n):
        position = n - mask.bit_count() + 1
        bits = mask
        best = n * n
        while bits:
            bit = bits & -bits
            bits ^= bit
            d = (adj[bit.bit_length() - 1] & mask).bit_count()
            best = min(best, dp[mask ^ bit] + position * d)
        dp[mask] = best
    return dp[-1]


def encoding(g, v, parent=-1):
    return "." + "".join(encoding(g, w, v) + "+" for w in g[v] if w != parent)


def height(g, v, parent=-1):
    return max((1 + height(g, w, v) for w in g[v] if w != parent), default=0)


def main():
    rng = Random(803)
    probes = []
    expected = []
    cases = 0
    for n, edges in trees():
        p = list(range(n))
        rng.shuffle(p)
        edges = [(p[u], p[v]) for u, v in edges]
        rng.shuffle(edges)
        answer = exact(n, edges)
        cost, rank = solve(n, edges)
        assert sorted(rank) == list(range(1, n + 1))
        assert cost == answer == sum(min(rank[u], rank[v]) for u, v in edges)
        g = [[] for _ in range(n)]
        for u, v in edges:
            g[u].append(v)
            g[v].append(u)
        diameter = max(height(g, v) for v in range(n))
        for root in range(n):
            probes.append(encoding(g, root))
            expected.append((n, diameter, 2 * answer))
        cases += 1
    result = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tests/FiveProbe.lean"],
        cwd=ROOT, input="\n".join(probes) + "\n", text=True, stdout=subprocess.PIPE, check=True
    )
    rows = result.stdout.splitlines()
    assert len(rows) == len(expected)
    for i, (row, want) in enumerate(zip(rows, expected)):
        n, d, doubled, ticks = map(int, row.split())
        assert (n, d, doubled) == want and ticks <= 45 * n + 2, (probes[i], row, want)
    print(f"Passed {cases} tree cases and {len(rows)} rooted Lean runs (1 to 13 vertices).")


if __name__ == "__main__":
    main()
