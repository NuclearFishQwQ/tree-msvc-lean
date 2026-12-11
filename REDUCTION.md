# From exact cover to a tree of radius at most three

> **AI disclosure.** OpenAI’s **GPT 6.2 sol high** generated the reduction, proof, Lean formalization and exposition in full. The repository owner provided the model name, asked the questions and shared the results.

[Project home](README.md) · [Lean statements](Main.lean) · [X3C input](Triples.lean)

This is the direct X3C argument. Its only complexity-theoretic starting point is the standard NP-completeness of Exact Cover by 3-Sets. The separate circuit development in the repository does not assume that result.

## 1. The cost of an orientation

For an ordering of the vertices, charge each edge to one of its endpoints. The least charge for an edge is the position of the earlier endpoint. Thus we can minimize jointly over orders and orientations, charging each edge to its head. The two finite minimizations commute.

Fix an orientation. A vertex of indegree $d$ at position $j$ contributes $jd$. An exchange of two out-of-order vertices shows that a nonincreasing order of indegrees is optimal. Let $x_i$ count vertices of indegree at least $i$. In such an order, layer $i$ contributes the sum of positions $1$ through $x_i$. Twice the best cost for this orientation is

$$
C(x)=\sum_{i\ge1} x_i(x_i+1).
$$

The area $\sum_i x_i$ equals the number of edges. Also define $W(x)=\sum_i i x_i$. A new unit of indegree at a vertex of current indegree $t-1$ adds exactly one to $x_t$ and exactly $t$ to $W$.

## 2. One branch per triple

Take an explicit universe of $3q$ elements and a list of $s$ triples. Number the elements from 0. Choose $m\ge\max(1,3q)$ polynomial in the input size. For example use $m=\max(1,3q)$. The generic Lean encoder uses a larger polynomial scale, defined by `Raw.scale` in [Formula.lean](Formula.lean). Set $p=2m+2$ and $D=2p$.

Make a root with $D+2$ private leaves. Connect one centre per triple to this root. Each centre has $D$ children, called satellites. A satellite with parameter $t$ has $t-1$ private leaves. Assign the parameters in $p$ pairs.

- Each element $j$ of the triple contributes the pair $t_j=m+2+j$ and $D+1-t_j$.
- The remaining $p-3$ pairs are $(p,p+1)$.

The element labels are distinct, strictly below $p$, and disjoint from the mirror labels and both filler labels. Every parameter lies between $m+2$ and $3m+3$. Each pair sums to $D+1$.

We will add further children of the root, each with at most $D$ private leaves. Every new vertex has one parent, so the result is a tree of depth at most three.

## 3. Normalize the easy edges

An indegree change $(a+1,b)\mapsto(a,b+1)$ for $a\le b$ cannot increase the best cost. For $a=b$ it swaps the entries. Otherwise the recipient can already be placed earlier than the donor in an optimal order.

First orient every private leaf edge toward its parent, using the change with $a=0$. The root now has indegree at least $D+2$. Every neighbour has degree at most $D+1$, so every remaining root edge can be directed toward the root. This proves that a minimum is attained by a normalized orientation. Only centre–satellite edges remain free.

## 4. Why a partial selection loses moment

Start with all free edges pointing to satellites. Reverse any $r$ of the $D$ edges in one branch. The centre acquires units in layers 1 through $r$, while each reversed satellite loses a unit at its own parameter. The resulting change is

$$
\Delta W=\frac{r(r+1)}{2}-\sum_{t\text{ reversed}} t,
$$

where the sum includes repeated parameters. Both $r=0$ and $r=D$ give zero, the latter by the pair sums.

For $0<r\le p$, the mean of the acquired layers is at most $(p+1)/2=m+1.5$, strictly less than the least parameter. For $p<r<D$, start from the fully reversed state and undo $D-r$ reversals. The centre loses layers $r+1$ through $D$, whose mean exceeds $3m+3$, and the satellites regain at most $3m+3$ per edge. Thus every partial choice strictly decreases $W$.

## 5. A target computed without knowing a cover

For the moment ignore the root and its own private leaves. Let $b_i$ count the original satellites with parameter at least $i$. Write $e_t$ for a unit in coordinate $t$ and $\mathbf{1}$ for the length-$D$ all-ones vector. Compute the virtual profile

$$
v=b+q\mathbf{1}
-\sum_{j=0}^{3q-1}(e_{t_j}+e_{D+1-t_j})
-q(p-3)(e_p+e_{p+1}).
$$

This is the change expected from fully reversing exactly $q$ centres and covering each element once. Its area and moment equal those of $b$ by the pair sums. The arithmetic makes sense even if there is no cover.

Under all-or-nothing choices, coordinate 1 identifies the number of selected triples. Then coordinate $t_j$ identifies how many selected triples contain element $j$. Consequently a whole-branch selection produces $v$ exactly when it is an exact cover.

## 6. Padding and the budget

Set $v_{D+1}=0$ and choose $M$ as the maximum of 1 and all differences $v_i-v_{i+1}$ for $1\le i\le D$. For each $i$, add $M-(v_i-v_{i+1})$ new children of the root, each with $i$ private leaves. These multiplicities are nonnegative integers. In normalized orientations each such child has indegree $i$.

Let $H$ be the resulting degree of the root. Summing the padding counts from layer $i$ to layer $D$ telescopes. Including the root, the target is now

$$
y_i=1+M(D+1-i)\quad(1\le i\le D),\qquad
y_i=1\quad(D<i\le H).
$$

All higher layers vanish. Use the doubled budget $K=C(y)$. Above $D$, every normalized orientation agrees with $y$. The area is also fixed. Expanding the squares and using the linear formula for $y_i$ on the variable layers gives

$$
C(x)-K=\sum_{i=1}^D(x_i-y_i)^2+2M\bigl(W(y)-W(x)\bigr).
$$

Both terms are nonnegative by Section 4. A cost at most $K$ forces every branch to be all-or-nothing and the profile to equal $y$. Removing the fixed padding recovers $v$, hence an exact cover. Conversely a cover realizes $y$ and attains the budget. Normalization extends the equivalence to unrestricted orientations, and Section 1 transfers it back to MSVC.

## 7. Size and time

Each original branch has $O(D^2)$ vertices. Every entry of $v$ has absolute value $O((s+q+1)D)$, so the same bound holds for $M$ and each padding multiplicity. There are $D$ padding levels, each added star using at most $D+1$ vertices. The resulting size is $O((s+q+1)D^3)$. Counting the entries, constructing the tree, and evaluating the budget all take polynomial time with an explicit universe. If only $q$ is given in binary, reject $q>s$ first by returning a fixed NO instance.

For the formal implementation see [Triples.lean](Triples.lean), [Gadget.lean](Gadget.lean), and [Time.lean](Time.lean). The formal encoding charges for unary integers. Independent review of the encoding and reduction is welcome.
