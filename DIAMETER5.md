# Exact MSVC in linear time on trees of diameter at most five

> **AI disclosure.** OpenAI’s **GPT 6.2 sol high** generated the algorithm, proof, Lean formalization, Python implementation and exposition in full. The repository owner provided the model name, asked the questions and shared the results.

[中文题解](DIAMETER5.zh-CN.md) · [Lean theorem](DiameterFive.lean) · [Python solver](msvc_diameter5.py)

Assign the ranks $1,\ldots,n$ bijectively to the vertices of an unweighted tree. Minimum Sum Vertex Cover asks for the minimum of

$$
\sum_{\{u,v\}\in E}\min(r_u,r_v).
$$

We measure diameter in edges. A singleton has cost zero. In every other case, cut a middle edge of a longest path. If the path has a middle vertex, choose either path edge incident to it. Both components have height at most two when rooted at the cut endpoints. Indeed, a deeper vertex would give a longer path to the opposite endpoint of the original path.

Call the cut endpoints the centres. Each branch at a centre consists of a child and its $t-1$ private leaves, where $t\ge 1$ is the branch size. Write $A,B$ for the two lists of sizes. The challenge is to choose two centre indegrees without testing a quadratic number of pairs.

## Orientations and layers

Direct each edge towards an endpoint that pays its rank. For fixed ranks, the cheapest choice pays the earlier rank on every edge. For a fixed orientation, the payment is $\sum_v d_v r_v$, where $d_v$ is the indegree. An exchange of two out-of-order ranks shows that sorting by nonincreasing indegree minimizes this payment. We can minimize over the two choices in either order.

Let $x_i$ count the vertices of indegree at least $i$. After sorting, these vertices occupy ranks $1,\ldots,x_i$. Charge each vertex its rank once per layer up to its indegree. Summing the triangular numbers shows that the best payment for this orientation, doubled, is

$$
\sum_{i=1}^{n-1} x_i(x_i+1).
$$

For a globally optimal orientation, **any tie-breaking** in the sorted order gives an optimal MSVC order. Charging each edge to its earlier endpoint can only lower the payment, and the global minimum already bounds it from below.

## The centres determine the branches

Every arrow in an optimal orientation goes from a smaller indegree to a strictly larger one. Otherwise, for an arrow $u\to v$ with $d_u\ge d_v$, sort the vertices, putting $u$ before $v$ in case of equality. Making $u$ pay for this edge strictly improves the payment, a contradiction.

We may direct each private leaf edge towards its parent. If an edge points to the leaf, the parent must have indegree zero by strictness. Reversing it swaps indegrees zero and one and preserves optimality.

Consider a centre of indegree $h$ and a branch of size $t$.

| Direction | Child indegree | Strictness requires |
|---|---|---|
| Child to centre | $t-1$ | $t-1<h$, or $t\le h$ |
| Centre to child | $t$ | $h<t$ |

The two cases are complementary. Let $C_A(j)$ count entries of $A$ at most $j$. Suppose the central edge points from left to right and the two centre indegrees are $p,q$. We need exactly the following tests for a candidate.

$$
p=C_A(p),\qquad q=1+C_B(q),\qquad p<q.
$$

Every optimal orientation normalized as above passes these tests for one of the two directions. Conversely, orient the branches by the table for any passing pair. The equations ensure that the actual centre indegrees are precisely the chosen ones. Thus every candidate is realizable and the search includes an optimum.

## Two scans suffice

At layer $i$, the left side contributes one of two counts.

- For $i\le h$, count the centre and the branches with $t>i$. In particular a branch with $t=i$ falls short by one. The count is $U_A(i)=1+|A|-C_A(i)$.
- For $i>h$, the centre drops out and every branch with $t\ge i$ points away from it. The count is $V_A(i)=|A|-C_A(i-1)$.

The value of $h$ only decides **when to switch formulas**. Define $U_B,V_B$ analogously and put $F(x)=x(x+1)$. Take three separate prefix sums of the following expressions, each starting at layer 1 and with value zero at index 0.

| Layers using this expression | Expression at layer $i$ | Prefix through $j$ |
|---|---|---|
| $i\le p$ | $F(U_A(i)+U_B(i))$ | $E_j$ |
| $p<i\le q$ | $F(V_A(i)+U_B(i))$ | $M_j$ |
| $q<i$ | $F(V_A(i)+V_B(i))$ | $L_j$ |

With $N=n-1$, the doubled payment for this pair is

$$
E_p+(M_q-M_p)+(L_N-L_q)
=(E_p-M_p)+(M_q-L_q)+L_N.
$$

For each $q$ we only need the smallest $E_p-M_p$ over admissible $p<q$. Sweep $q$ from 1 to $N$.

1. Admit $p=q-1$ if $p=C_A(p)$. Use the current prefixes to update the running minimum and its index.
2. Add layer $q$ to all three prefixes.
3. If $q=1+C_B(q)$ and the running minimum exists, add $M_q-L_q$ to it and update the best pair.

Add $L_N$ once at the end. This order admits zero as a left indegree and excludes equality. Repeat with the sides exchanged and keep the cheaper answer. Histograms of branch sizes give all the counts incrementally in constant time per layer. The winning pair gives every indegree by the table, so counting sort recovers an order. Time and space are both $O(n)$.

## What the bound counts

[DiameterFive.lean](DiameterFive.lean) proves `diameter_five_linear` for every tree `t : MSVC.B` satisfying the original walk-based predicate `DiameterLE t 5`. A `B` is a singleton or a join of two rooted trees by an edge between their roots, retaining the left root. Any root and child order are allowed. The solver computes the exact value, proves that a permutation of the original vertices attains it and bounds the counted work of `run` by $45n+2$.

- [FiveMetric.lean](FiveMetric.lean) proves that the recursive diameter agrees with the walk predicate. [FiveCenter.lean](FiveCenter.lean) moves the root into a deep branch until both sides are shallow enough. Each recursive move decreases the depth, so six rounds suffice. Each change preserves feasibility for every budget.
- [FiveShape.lean](FiveShape.lean) proves the candidate characterization and price identity. [FiveScan.lean](FiveScan.lean) verifies the sweep and the winning indegrees.
- [FiveOrder.lean](FiveOrder.lean) proves `sorted_reconstruction` for the centred representation. The specified degrees come from actual edge heads, and every permutation sorted by those degrees attains the optimum.

[FiveTime.lean](FiveTime.lean) charges one tick per bounded block, such as visiting a tree constructor, initializing an array cell or updating one scan state. Finding the centres costs at most $37n$ ticks, extracting the lists at most $2n$, and statistics, histograms and both sweeps at most $6(n-1)+7$. One final tick gives the claimed bound. This uses word RAM arithmetic and constant-time indexing with single-owner updates during histogram construction. Even the intermediate prefix sums are $O(n^3)$, so a constant number of $O(\log n)$-bit words suffices.

This accounting starts with the tree in `B` form and ends with the optimum and centre degrees. It excludes parsing, reconstructing and printing the permutation. The ticks describe the explicit model, not machine instructions or elapsed time in the Lean runtime.

## Run and check

Run `python msvc_diameter5.py` with the vertex count followed by one edge per line. For example, the six-vertex path has input

```text
6
1 2
2 3
3 4
4 5
5 6
```

and output

```text
9
4 1 5 3 2 6
```

The second line lists ranks in vertex-ID order. The five edges cost $1,1,3,2,2$. The Python implementation finds a longest path by two breadth-first searches. Its variable `t` counts private leaves, one less than the branch size here, and it uses ordinary triangular numbers.

After `lake build`, run `python tests/crosscheck.py`. The [test harness](tests/crosscheck.py) checks 994 cases on 1 to 13 vertices against an independent subset DP, verifies the Python ranks, and runs the Lean solver for every choice of root (11,418 runs). The Python code is tested separately and has no formal refinement proof.

## Relation to ISAAC 2026

Biniaz, De Carufel, Maheshwari, Odak and Smid give two relevant facts in [*Minimum Sum Vertex Cover via Minimum Vertex Cover*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2026.11). Observations 5 and 10 state that right degrees are nonincreasing in an optimal order and that adjacent vertices have distinct right degrees. Orienting edges towards their earlier endpoints identifies right degrees with our indegrees.

Theorem 12 gives an exact algorithm taking $2^{O(k\log k)}+O(n+m)$ time given a vertex cover of size $k$. Subdivide every edge of an $r$-leaf star once, for $r\ge 2$. The resulting tree has diameter four. The $r$ outer edges form a matching and the $r$ subdivision vertices cover all edges, so the minimum cover size is exactly $r$. The parameter bound therefore does not imply linear time for all trees of diameter at most five. Corollary 16 gives a subexponential bound for constant treewidth.

We found no exact linear-time algorithm for this diameter class in the conference paper or its [full version](https://arxiv.org/pdf/2609.27117). This comparison makes no claim of priority.
