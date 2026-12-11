> **This result was generated entirely by AI.** An OpenAI model developed the reduction, wrote the mathematical argument, and produced the Lean formalization and documentation. I asked the questions and shared the output. I contributed no mathematical ideas, proofs, or code.

# Minimum Sum Vertex Cover on trees of bounded diameter

**Research draft · Independent review welcome**

**Both proofs in one file** · [View `MSVC-Both.lean`](https://github.com/NuclearFishQwQ/tree-msvc-lean/blob/1516809acec72f677bf342a31bb1541aa1f23e01/MSVC-Both.lean) · [Download the Lean source](https://raw.githubusercontent.com/NuclearFishQwQ/tree-msvc-lean/1516809acec72f677bf342a31bb1541aa1f23e01/MSVC-Both.lean) · [qed.bot verification report #27](https://qed.bot/r/27)

qed.bot rebuilt the combined file at commit `1516809` and checked **430 theorems** across both results. All use only standard axioms, and none depends on `sorry`. The checker did not compare the formal statements with an independent specification.

Order the vertices of an unweighted tree, starting at position 1. Each edge costs the position of its earlier endpoint. How small can the sum of these costs be?

| Diameter bound | Result | Read the argument | Lean entry point |
|---|---|---|---|
| At most 5 | Exact linear-time algorithm | [English](DIAMETER5.md) · [中文](DIAMETER5.zh-CN.md) | [`diameter_five_linear`](DiameterFive.lean) |
| At most 6 | Candidate NP-hardness proof | [English](REDUCTION.md) · [中文](REDUCTION.zh-CN.md) | [`original_x3c` and `tree_msvc_np_hard`](Main.lean) |

[Run the Python solver](msvc_diameter5.py) · [Lean 中文导读](README.txt) · [Local verification log](verification.txt)

**Diameter five.** Removing a central edge leaves two trees of height at most two. Once the centre indegrees are fixed, the remaining choices follow from an exchange argument. Two scans find the optimum. Lean proves the optimal value and a bound of $45n+2$ counted steps in the [specified cost model](DIAMETER5.md#what-the-bound-counts). The Python implementation also returns an optimal permutation.

**Diameter six.** The reduction encodes Exact Cover by 3-Sets in a tree of depth at most three. The [qed.bot submission and review thread](https://qed.bot/thread?id=6) concerns this hardness claim. The earlier [verification report #25](https://qed.bot/r/25) covers the 322 theorems in the [hardness-only file at commit `a700250`](https://github.com/NuclearFishQwQ/tree-msvc-lean/blob/a700250a9edf618f7740a92080432e0b570faa9e/MSVC-Complete.lean).

Neither result has undergone independent peer review. No priority claim is made.

## Where to start

- **Linear algorithm.** [DiameterFive.lean](DiameterFive.lean) connects the executable solver to the original edge objective. [FiveOrder.lean](FiveOrder.lean) proves the reconstruction rule for a centred tree. [Cross-checks](tests/crosscheck.py) compare Lean and Python with an independent subset DP.
- **Graph algorithms.** Read the [direct reduction from Exact Cover by 3-Sets](REDUCTION.md). It can be assessed independently of the definition of NP used here. The corresponding formal statements are [`original_x3c`](Main.lean#L150) and [`triples_fast`](Triples.lean).
- **Lean.** Start with [`realizes_tree`](Gadget.lean), [`graph_iff`](Proof.lean) and [`smallTree`](Main.lean). These connect the degree argument to actual edges and vertex permutations, including the diameter guarantee.
- **Complexity theory.** Read [`explicit_reduction`](Main.lean) alongside [the verifier definition](Verifier.lean) and [the program and cost model](Machine.lean).

## Reproduce the checks

Both proofs use only Lean 4.19.0's bundled `Std`. To reproduce the combined check, [save the file checked in report #27](https://raw.githubusercontent.com/NuclearFishQwQ/tree-msvc-lean/1516809acec72f677bf342a31bb1541aa1f23e01/MSVC-Both.lean) as `MSVC-Both.lean` and run this command in the same directory.

```sh
lean -t 0 -DwarningAsError=true MSVC-Both.lean
```

To build the modular proofs, run the following from the repository root.

```sh
lake build
# Optional cross-check, Python 3.10 or later
python tests/crosscheck.py
```

For a fresh build of all 18 modules with warnings treated as errors, run `sh check.sh` on Linux or macOS, or `./check.ps1` in PowerShell. The [modular check log](verification.txt) was produced on Windows.

The earlier [`MSVC-Complete.lean`](MSVC-Complete.lean) and [its log](single-check.txt) cover the hardness proof only. To reproduce that check separately, run

```sh
lean -t 0 -DwarningAsError=true MSVC-Complete.lean
```

## Scope of the hardness claim

The direct X3C route takes triples of distinct elements in the explicit universe $\{0,\ldots,3q-1\}$. The general route starts with polynomial-time uniform NAND verifier circuits, encodes their constraints as CNF, and reduces the resulting coverage problem to the same tree construction. Both YES and NO instances produce valid trees.

The development defines its own costed programs with explicit lists, unary integers and binary trees. `Fast` bounds the program cost plus the explicit output size by a polynomial. The development does not prove an equivalence between this model and a separate Turing-machine library. The model, input encodings, and fidelity of the formal statement are open to review.

## Feedback

Please [open an issue](https://github.com/NuclearFishQwQ/tree-msvc-lean/issues) with a concrete counterexample, a question about a definition, or a reference to related work. Particularly useful checks include whether the padding step enforces exactly the requested multiplicities and whether the cost model matches the intended complexity claim.

## Background

Biniaz, De Carufel, Maheshwari, Odak and Smid describe the status of MSVC on trees on page 2 of [*Minimum Sum Vertex Cover via Minimum Vertex Cover*, ISAAC 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2026.11). Observations 5 and 10 give the ordering properties used in the diameter-five argument. See the [comparison with their results](DIAMETER5.md#relation-to-isaac-2026).
