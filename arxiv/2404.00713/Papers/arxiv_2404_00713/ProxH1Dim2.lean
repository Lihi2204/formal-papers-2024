module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.ProxH1Dim2.Explicit

/-!
# Proximity Operator of $h_1$: General Sphere Reduction and Two-Dimensional Analysis

Entry module re-exporting Sections 4.1–4.2 of *Computing Proximity Operators of Scale and
Signed Permutation Invariant Functions* (`arXiv:2404.00713v1`) under standard Lean axioms:

- `Papers.arxiv_2404_00713.ProxH1Dim2.Sphere`: rank-one matrix $\mathbf{A}_{\rho,\mathbf{x}}$,
  unconstrained sphere quartic reduction, constant-vector formula, norm-ball origin inclusion,
  and regions
  $S_1 \cup S_2$.
- `Papers.arxiv_2404_00713.ProxH1Dim2.Region`: angular parameterization $Q(\theta)$, $L(\theta)$
  convexity and root-count analysis, and $\mathbf{w}$-step minimizer
  characterization.
- `Papers.arxiv_2404_00713.ProxH1Dim2.Explicit`: two-dimensional region partition
  $I_{11}$–$I_{24}, I_3$, explicit proximity operator, and axis-ray
  formula.
-/
