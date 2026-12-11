> **This result was generated entirely by AI.** An OpenAI model developed the reduction, wrote the mathematical argument, and produced the Lean formalization and documentation. I asked the questions and shared the output. I contributed no mathematical ideas, proofs, or code.

# Minimum Sum Vertex Cover on trees of diameter at most six

**Research draft · Independent review welcome**

[Reduction in English](REDUCTION.md) · [中文数学证明](REDUCTION.zh-CN.md) · [Lean 中文导读](README.txt) · [Single Lean file](MSVC-Complete.lean) · [Verification log](verification.txt)

This repository presents a candidate proof that **Minimum Sum Vertex Cover (MSVC) is NP-hard even on trees of diameter at most six**. Given a tree and a budget, can its vertices be ordered so that the sum, over all edges, of the earlier endpoint's position is at most the budget? Positions start at 1.

The key construction adds stars to make a prescribed sequence of indegree counts an arithmetic progression. An exact identity then charges both a wrong coverage count and a partially selected triple. The entire tree fits within three edges of one root.

**Review status.** The code has been checked locally with Lean 4.19.0. The argument has not undergone independent peer review. No priority claim is made.

## Where to start

- **Graph algorithms.** Read the [direct reduction from Exact Cover by 3-Sets](REDUCTION.md). It can be assessed independently of the definition of NP used here. The corresponding formal statements are [`original_x3c`](Main.lean#L150) and [`triples_fast`](Triples.lean).
- **Lean.** Start with [`realizes_tree`](Gadget.lean), [`graph_iff`](Proof.lean) and [`smallTree`](Main.lean). These connect the degree argument to actual edges and vertex permutations, including the diameter guarantee.
- **Complexity theory.** Read [`explicit_reduction`](Main.lean) alongside [the verifier definition](Verifier.lean) and [the program and cost model](Machine.lean).

## Reproduce the checks

With Lean 4.19.0 installed, run the following from the repository root. Only Lean's bundled `Std` is used.

```sh
lean -t 0 -DwarningAsError=true MSVC-Complete.lean
```

To check the eleven individual modules instead, run `sh check.sh` on Linux or macOS, or `./check.ps1` in PowerShell. Each run creates a fresh local build directory. The included [modular](verification.txt) and [single-file](single-check.txt) logs were obtained on Windows. The main theorem reports only `propext`, `Classical.choice` and `Quot.sound`.

## Scope of the formal claim

The direct X3C route takes triples of distinct elements in the explicit universe $\{0,\ldots,3q-1\}$. The general route starts with polynomial-time uniform NAND verifier circuits, encodes their constraints as CNF, and reduces the resulting coverage problem to the same tree construction. Both YES and NO instances produce valid trees.

The development defines its own costed programs with explicit lists, unary integers and binary trees. `Fast` bounds the program cost plus the explicit output size by a polynomial. The development does not prove an equivalence between this model and a separate Turing-machine library. The model, input encodings, and fidelity of the formal statement are open to review.

## Feedback

Please [open an issue](https://github.com/NuclearFishQwQ/tree-msvc-lean/issues) with a concrete counterexample, a question about a definition, or a reference to related work. Particularly useful checks include whether the padding step enforces exactly the requested multiplicities and whether the cost model matches the intended complexity claim.

## Background

Biniaz, De Carufel, Maheshwari, Odak and Smid describe the status of MSVC on trees on page 2 of [*Minimum Sum Vertex Cover via Minimum Vertex Cover*, ISAAC 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2026.11). The candidate reduction here is independent of that paper.
