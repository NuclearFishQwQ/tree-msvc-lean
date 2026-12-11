"""Exact Minimum Sum Vertex Cover on trees of diameter at most 5.

Input: n followed by n-1 edges, with vertices numbered 1 through n.
Output: minimum sum of min(rank[u], rank[v]), then rank[1] ... rank[n].
Both time and memory are O(n). Only Python's standard library is needed.
"""
import sys


def solve(n, edges):
    """Use zero-based vertices internally. Return (cost, one-based ranks)."""
    if n < 1 or len(edges) != n - 1:
        raise ValueError("Expected a nonempty tree")
    if n == 1:
        return 0, [1]
    graph = [[] for _ in range(n)]
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)

    def farthest(s):
        parent = [-1] * n
        parent[s] = s
        queue = [s]
        for v in queue:
            for w in graph[v]:
                if parent[w] == -1:
                    parent[w] = v
                    queue.append(w)
        if len(queue) != n:
            raise ValueError("Disconnected input")
        return queue[-1], parent

    a, _ = farthest(0)
    b, parent = farthest(a)
    path = [b]
    while path[-1] != a:
        path.append(parent[path[-1]])
    if len(path) > 6:
        raise ValueError("This solver requires diameter at most five")
    mid = (len(path) - 2) // 2
    u, v = path[mid:mid + 2]

    def counts(root, other):
        # c[i] counts children with at least i private leaves.
        c = [0] * (n + 1)
        for child in graph[root]:
            if child != other:
                c[len(graph[child]) - 1] += 1
        for i in range(n - 1, -1, -1):
            c[i] += c[i + 1]
        return c

    def tri(k):
        return k * (k + 1) // 2

    cu, cv = counts(u, v), counts(v, u)
    best = None
    for low, high, A, B in ((u, v, cu, cv), (v, u, cv, cu)):
        # The central edge points from low to high. Maintain the three
        # prefix sums before layer i, then admit p=i-1 before testing q=i.
        early = middle = late = 0
        best_left = best_pair = None
        for i in range(1, n):
            p = i - 1
            if p == A[0] - A[p]:
                left = (early - middle, p)
                if best_left is None or left < best_left:
                    best_left = left
            early += tri(A[i] + B[i] + 2)
            middle += tri(A[i - 1] + B[i] + 1)
            late += tri(A[i - 1] + B[i - 1])
            q = i
            if best_left is not None and q == 1 + B[0] - B[q]:
                pair = (best_left[0] + middle - late, best_left[1], q)
                if best_pair is None or pair < best_pair:
                    best_pair = pair
        if best_pair is not None:
            delta, p, q = best_pair
            candidate = (late + delta, low, high, p, q)
            if best is None or candidate < best:
                best = candidate

    cost, low, high, p, q = best
    degree = [0] * n
    for root, other, h in ((low, high, p), (high, low, q)):
        degree[root] = h
        for child in graph[root]:
            if child != other:
                t = len(graph[child]) - 1
                degree[child] = t + int(t >= h)

    # Counting sort gives the optimal permutation without an n log n step.
    bucket = [[] for _ in range(n)]
    for x, d in enumerate(degree):
        bucket[d].append(x)
    rank = [0] * n
    position = 0
    for group in reversed(bucket):
        for x in group:
            position += 1
            rank[x] = position
    assert cost == sum(min(rank[x], rank[y]) for x, y in edges)
    return cost, rank


if __name__ == "__main__":
    data = iter(map(int, sys.stdin.buffer.read().split()))
    n = next(data)
    edges = [(next(data) - 1, next(data) - 1) for _ in range(n - 1)]
    cost, rank = solve(n, edges)
    print(cost)
    print(*rank)
