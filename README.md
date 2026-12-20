# Sharp Gaussian transport constants on prescribed dependency graphs

Robin Gounder and Samuel Schmidt · Research preprint · 20 December 2026

[Paper](Prescribed-Graph-Transport.pdf) · [LaTeX](Prescribed-Graph-Transport.tex) · [Versioned archive](https://github.com/Kohze/prescribed-graph-transport/releases/tag/v0.1.0)

We study a prescribed sequence of dependency graphs in fixed dimension. Each vertex has a cap on its pth moment, the normalized sum has prescribed covariance and the closed degree is bounded by D. The degree scale D^(p−1) n^(1−p/2) tends to zero. The orders satisfy p > 2 and 1 ≤ q ≤ p < q+2.

The paper proposes a common graph coefficient for all eligible transport orders. When D tends to infinity, a convex program with one weight per vertex and constraints indexed by cliques determines the coefficient to additive o(1). For bounded degree we give a moment allocation with an exact covariance constraint and a finite approximation. The conclusion concerns the first order on the specified scale. When the normalized coefficient vanishes, a finer asymptotic can remain unknown.

## Proof dependencies

Theorems 2 and 3 use the analytic expansions in [Gaussian transport bounds for dependency graphs of growing degree](https://github.com/Kohze/gaussian-transport-growing-graphs/releases/tag/v0.1.0) and [First-order limits and sharp Wasserstein-1 constants for dependency graphs](https://github.com/Kohze/sharp-w1-dependency-graphs/releases/tag/v0.1.0), as appropriate to the order. Both are research preprints. Theorem 1, Lemma 4, the covariance repair, the semidefinite comparison and the scalar gap in Proposition 8 have separate arguments here.

The section on five-cycles shows a strict scalar gap in a semidefinite bound. It also explains why the bound is asymptotically attained at high rank. This comparison of allocation problems does not give a dimension-uniform Gaussian approximation.

## Reproduction

From the extracted folder, use standard Python 3, XeLaTeX with Times New Roman and newtxmath, and Lean 4.34.1 with the Mathlib revision and imports described below.

```
python verify.py
python check.py PATH_TO_MATHLIB
xelatex -halt-on-error -interaction=nonstopmode Prescribed-Graph-Transport.tex
xelatex -halt-on-error -interaction=nonstopmode Prescribed-Graph-Transport.tex
```

The Python checks need no third-party packages. The Lean checker uses Git, elan and a Mathlib checkout at d13f23b723b8a846827a245b89c10fc7d3f11612 with its library cache. If needed, build the imports in that checkout with `lake build Mathlib.Analysis.MeanInequalities Mathlib.Analysis.Convex.SpecificFunctions.Basic Mathlib.Tactic.Linarith`. The recorded verification used cached imports. The option `--fresh` requests replay of transitive imports as well.

[Verification log](verification.txt) · [Finite controls](checks.txt) · [Review notes and limitations](REVIEW.md)

The nine Lean statements verify limited deterministic parts of Lemma 4 and Proposition 8. The transport theorems are not machine-verified. This preprint has not been peer reviewed. OpenAI tools assisted with research, proof development, review, formalization and writing. No claim of priority is made.
