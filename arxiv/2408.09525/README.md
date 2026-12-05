# Infinite Bifurcations in the Thomas System (`arXiv:2408.09525v1`)

Under standard Lean axioms, this directory formalizes the analytical mathematical results of Idan
Sorin and Michael Tulchinsky, *"Infinite Bifurcations in Thomas system"* (compiled TeX `\title`:
*"Thomas Attractor"*, `arXiv:2408.09525v1`, 2024), inside `namespace Papers.arxiv_2408_09525`.

All analytical definitions, symmetry identities, equilibrium characterizations, Jacobian spectra,
global quadratic Lyapunov bounds, pitchfork / infinite double saddle-node / infinite supercritical
Andronov–Hopf bifurcations, tangent variational / Liouville determinant identities, Kaplan–Yorke
dimension formulas, and conservative `b = 0` lattice, instability, invariant-density, and spatial
root-mean-square speed identities in §§1–4 of `main.tex` are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical trajectory
integrations, color maps, Poincaré scatter plots, bifurcation diagrams, and empirical QR Lyapunov
exponent tables in §§3–4 are computational illustrations outside the analytical Lean scope. Minor
statement discrepancies in `main.tex` identified and repaired during formalization are documented in
`README.md` (`## Formalization Notes`).

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2408.09525v1`)

This document records minor statement discrepancies and notation clarifications encountered while
formalizing Idan Sorin and Michael Tulchinsky, *"Infinite Bifurcations in Thomas system"* (TeX
`\title`: *"Thomas Attractor"*, `arXiv:2408.09525v1`, `main.tex`),
under standard Lean axioms.

---

### 1. Off-Diagonal Equilibria vs. Cyclic-Symmetry Equivariance (`§2`, `main.tex:61`)

- **Source location**: `§2` (*Fixed points and bifurcations*), `main.tex:61`:
  > *"One can notice that the system is invariant under clockwise permutation of the variables, and
  > symmetric with respect to the origin, so all the fixed points must be from the form `(x*, x*, x*)`."*
- **Mathematical note**: Equivariance of `F_b` under the cyclic coordinate shift
  `σ(x, y, z) = (y, z, x)` (`F_b(σ u) = σ(F_b u)`) implies that `σ` permutes the set of equilibria,
  not that every individual equilibrium is fixed pointwise by `σ`. Off-diagonal equilibria can form
  nontrivial 3-cycles `{u, σ u, σ² u}` when `0 ≤ b < 1`:
  - At `b = 0`, `(π, 0, 0)` is a non-diagonal equilibrium (matching the paper's own integer-lattice
    classification `(nπ, mπ, kπ)` in `§4`, `main.tex:260`).
  - For every `b ∈ (0, π⁻¹]` (for instance `b = 1 / 5 > 0`), the decoupled scalar fixed-point map
    `x ↦ b⁻¹ sin(b⁻¹ sin(b⁻¹ sin x))` sends `(0, b π / 2)` into `(b, π⁻¹)` and by the Intermediate
    Value Theorem admits an equilibrium `(x₀, y₀, z₀)` of `F_b` with `x₀ < π / 6 < z₀ < π / 2 < y₀`,
    hence `x₀ ≠ y₀`.
- **Lean counterexamples and standing-hypothesis witness**:
  - `Papers.arxiv_2408_09525.nonDiagonal_equilibrium_zero` (`b = 0`, `u = (π, 0, 0)`).
  - `Papers.arxiv_2408_09525.exists_nonDiagonal_equilibrium_of_pos_le_inv_pi` (`0 < b ≤ π⁻¹`).
  - `Papers.arxiv_2408_09525.not_forall_equilibrium_diagonal_of_pos` and standing-hypothesis
    witness `Papers.arxiv_2408_09525.nonDiagonal_standing_witness` (`b = 1 / 5 > 0`).
- **Repaired Lean theorems**:
  - **High-dissipation regime (`b ≥ 1`)**: `Papers.arxiv_2408_09525.eq_zero_of_thomasField_eq_zero_of_one_le`
    and `Papers.arxiv_2408_09525.thomasField_eq_zero_iff_of_one_le` prove that for all `b ≥ 1`,
    every equilibrium of `F_b` on `ℝ³` is diagonal — in fact uniquely `(0, 0, 0)`.
  - **Symmetric equilibria (`∀ b ∈ ℝ`)**: `Papers.arxiv_2408_09525.thomasField_eq_zero_and_cyclicPerm_iff`
    proves that for all `b ∈ ℝ`, the equilibria invariant under `σ` (`cyclicPerm u = u`) are
    precisely the diagonal points `thomasDiag x*` solving `b x* = sin x*` (`Eq. (2)`). All
    subsequent diagonal bifurcation analyses in `§2.2` apply verbatim to this diagonal equilibrium
    locus.

---

### 2. Sign Typo in the Complex-Eigenvalue Stability Criterion (`§2.2`, `main.tex:120` & `116`)

- **Source location**: `§2.2` (*`b < 1`*), `main.tex:120` (and display sign typo on `main.tex:116`):
  > *"For `λ_{1,2}` we know that their Real is negative iff `-(b + c/2) < 0` iff
  > `-(sin(x*)/x* - cos(x*)/2) < 0`"*
- **Mathematical note**: Substituting `b = sin(x*) / x*` and `c = cos(x*)` into `-(b + c / 2) < 0`
  yields `-(sin(x*) / x* + cos(x*) / 2) < 0` (with `+` before `cos(x*) / 2`, matching `b = -c / 2`
  later on `main.tex:138`). With the minus sign written on `main.tex:120`, the equivalence fails
  whenever `cos(x*) < 0` and `-cos(x*) / 2 > sin(x*) / x*`: for example, at `x* = 5π / 6` and
  `b = sin(x*) / x* = 3 / (5π) ∈ (0, 1)`, `Re λ_{1,2} = -(3 / (5π) - √3 / 4) > 0` (unstable),
  whereas `-(3 / (5π) + √3 / 4) < 0`. (Similarly, `main.tex:116` writes `b x ≈ x + x³ / 6 + ...`
  immediately before the intended `x ≈ ±√(6(1 - b))` coming from `sin x = x - x³ / 6 + O(x⁵)`.)
- **Lean counterexample and standing-hypothesis witness**:
  - `Papers.arxiv_2408_09525.not_re_thomasEig1_neg_iff_sub_cos_div_two` (`x* = 5π / 6`,
    `b = 3 / (5π) ∈ (0, 1)`).
  - `Papers.arxiv_2408_09525.pitchfork_standing_witness` (`x* = π / 3`, `b ∈ (0, 1)`).
- **Repaired Lean theorems**:
  - `Papers.arxiv_2408_09525.re_thomasEig1_neg_iff_add_cos_div_two` establishes the exact
    equivalence `(thomasEig1 b (Real.cos x*)).re < 0 ↔ -(Real.sin x* / x* + Real.cos x* / 2) < 0`,
    from which `Papers.arxiv_2408_09525.isLocallyExpStable_thomasDiag_of_mem_Ioo_hopfRoot_zero`
    proves local exponential stability on the entire pre-Hopf interval `x* ∈ (0, hopfRoot 0)`.
  - `Papers.arxiv_2408_09525.one_sub_sinc_div_sq_bounds`,
    `Papers.arxiv_2408_09525.tendsto_sinc_taylor_at_zero`, and
    `Papers.arxiv_2408_09525.tendsto_pitchforkRoot_div_sqrt` formalize the cubic `sin` Taylor
    expansion and `x* / √(6(1 - b)) → 1` as `b → 1⁻`.

---

### 3. Formalization Notes on Hopf Supercriticality (`main.tex:138`) and Kaplan–Yorke Notation (`main.tex:190–192`)

- **Nonlinear supercriticality at diagonal Hopf bifurcations (`§2.2`, `main.tex:138`)**:
  `main.tex:138` notes that `λ₀ = -3b < 0` at every positive diagonal root of
  `-(1 / 2) x cos x = sin x` (`cos x < 0`) and concludes that the bifurcating limit cycles are
  stable. While `λ₀ = -3b < 0` establishes linear attraction transverse to the 2D center subspace,
  orbital stability of the bifurcating periodic orbits within the center manifold is governed by
  Kuznetsov's first Lyapunov coefficient `l₁`. `Papers.arxiv_2408_09525.firstLyapunovCoeff_thomasField_eq`
  computes this normal-form invariant in closed form at every diagonal Hopf point `(b, thomasDiag x₀)`:
  $$l_1 = -\frac{3 + x_0^2}{6\sqrt{3}} < 0,$$
  confirming genuine supercriticality across the entire infinite Hopf sequence
  (`Papers.arxiv_2408_09525.infinite_supercritical_hopf_bifurcations`).
- **Kaplan–Yorke index and subscript convention (`§3.1`, `Eq. (10)`, `main.tex:189–192`)**:
  `Eq. (10)` prints `D_{KY} = k + (\sum_i \lambda_i) / |\lambda_{i+1}|` (with denominator subscript
  `i + 1` rather than `k + 1`) and states in prose that `k` is the largest index with `λ_k > 0`. In
  Kaplan & Yorke [5] (`main.tex:315`) and in the authors' own numerical table in Figure 3
  (`main.tex:198`, e.g., the `b = 0` row `(0.0049172, -0.0011661, -0.0037511)` reporting
  `D_{KY} = 3`, where `λ₂ < 0` yet `λ₁ + λ₂ > 0`), the integer part is the largest index `j` with
  nonnegative partial sum `\sum_{m \le j} \lambda_m \ge 0`. `Papers.arxiv_2408_09525.kaplanYorkeDim3`
  uses this canonical partial-sum definition, `Papers.arxiv_2408_09525.kaplanYorkeDim3_dissipative_two_pos`
  proves agreement with `k = 2` whenever `λ₁ ≥ λ₂ > 0 > λ₃` and `λ₁ + λ₂ + λ₃ = -3b < 0`, and
  `Papers.arxiv_2408_09525.kaplanYorkeDim3_zero_sum_eq_three` records both the `D_{KY} = 3` identity
  for zero-sum spectra and the divergence from `1 + λ₁ / |λ₂|` when `λ₂ < 0 < λ₁ - 2|λ₂|`.

## Source & Attribution

- **Title**: *Infinite Bifurcations in Thomas system* (TeX `\title`: *Thomas Attractor*)
- **Author(s)**: Idan Sorin, Michael Tulchinsky
- **Copyright**: Copyright © 2024 Idan Sorin, Michael Tulchinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09525 (`arXiv:2408.09525v1`, version `arXiv:2408.09525v1`); arXiv `math-ph` / `nlin.CD` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Papers/arxiv_2408_09525.lean`](Papers/arxiv_2408_09525/): Top-level umbrella module re-exporting all five paper modules.
- [`Basic.lean`](Papers/arxiv_2408_09525/Basic.lean): System (`Eq. (1)`), `C^∞` smoothness, cyclic permutation (`cyclicPerm`) and odd inversion symmetries, diagonal equilibria (`Eq. (2)`), counterexamples and sharp repairs for non-diagonal equilibria (`main.tex:61`), Fréchet derivatives up to order `3`, circulant Jacobian (`Eq. (3)`), characteristic polynomial, and exact complex eigenvalues (`Eq. (4)`).
- [`GlobalStability.lean`](Papers/arxiv_2408_09525/GlobalStability.lean): Regime `b ≥ 1` (`§2.1`, `main.tex:90–112`) and origin stability loss for `b < 1` (`main.tex:117–118`): unique global equilibrium at `0`, Hurwitz stable-spiral spectrum for `b > 1`, analytical proof of `x sin y + y sin z + z sin x ≤ x² + y² + z²` with equality solely at `(0, 0, 0)` (`main.tex:104–106`), global asymptotic stability of `0` on `ℝ³`, and global Euclidean `L²` exponential contraction `‖u(t)‖₂ ≤ ‖u(0)‖₂ exp((1 - b) t)`.
- [`HopfBifurcations.lean`](Papers/arxiv_2408_09525/HopfBifurcations.lean): Infinite sequence of diagonal Andronov–Hopf bifurcations (`§2.2`, `main.tex:131–139`), built on reusable Banach-space Hopf normal-form infrastructure in `PaperLib.Analysis.Bifurcation.HopfNormalFormExt`: positive roots `hopfRoot n ∈ (2nπ + π/2, 2nπ + π)` (`hopfRoot 0 ∈ (π/2, 3π/4)`), strictly decreasing critical parameters `hopfParam n → 0`, complexified Fourier eigenbasis, moving-equilibrium transversality `-1 - x₀² / 6 < 0`, Kuznetsov's first Lyapunov coefficient `l₁ = -(3 + x₀²) / (6 √3) < 0`, and `Bifurcation.IsHopfBifurcationAt` at every symmetric pair `± thomasDiag (hopfRoot n)`.
- [`SaddleNodeCascade.lean`](Papers/arxiv_2408_09525/SaddleNodeCascade.lean): Supercritical pitchfork at `b = 1` (`main.tex:116–120`) and infinite double saddle-node cascade (`main.tex:120–129`): normal-form pitchfork unfolding `thomas_pitchfork_at_one`, global branch `pitchforkRoot b` on `b ∈ (0, 1)`, cubic `sinc` Taylor bounds and scaling `pitchforkRoot b / √(6(1 - b)) → 1` as `b → 1⁻`, sign repair for `main.tex:120`, positive `sinc` maxima `sincMaxLobe k` with strictly decreasing critical values `saddleNodeParam k → 0` (`saddleNodeParam 0 ∈ (1/9, 1/6)`), double saddle-node unfoldings, 4-equilibrium lobe stability lifecycle across `hopfParam (k + 1) < saddleNodeParam k`, and unbounded diagonal equilibrium counts (`≥ 4 * N + 7`).
- [`ConservativeLimit.lean`](Papers/arxiv_2408_09525/ConservativeLimit.lean): Analytical chaos identities (`§3`, `main.tex:148–242`) and the conservative `b = 0` limit (`§4`, `main.tex:258–286`): exact divergence `-3 * b`, tangent variational propagator (`Eqs. (6)–(8)`), Liouville volume contraction `det Y(t) = exp(-3bt)`, Oseledets Gram determinant identity (`Eq. (9)`), 3D Kaplan–Yorke dimension `kaplanYorkeDim3` (`Eq. (10)`), Poincaré surface (`Eq. (11)`), `(nπ, mπ, kπ)` equilibrium lattice at `b = 0`, signed permutation Jacobian (`Eqs. (12)–(13)`), characteristic polynomials `-λ³ ± 1`, universal Lyapunov instability of every lattice equilibrium, constant Liouville invariant measure density, and spatial root-mean-square speed `√(3 / 2)`.

## Source-to-Lean Correspondence

| Source section / equation (`main.tex`) | Key Lean declarations (`Papers.arxiv_2408_09525`) |
| :--- | :--- |
| `§1–§2`, `Eq. (1)` (`main.tex:37–62`) | `thomasField`, `contDiff_thomasField`, `cyclicPerm`, `thomasField_cyclicPerm`, `thomasField_neg` |
| `§2`, `Eq. (2)` & `main.tex:61–64` | `thomasDiag`, `thomasField_thomasDiag_eq_zero_iff`, `nonDiagonal_equilibrium_zero`, `exists_nonDiagonal_equilibrium_of_pos_le_inv_pi`, `eq_zero_of_thomasField_eq_zero_of_one_le`, `thomasField_eq_zero_and_cyclicPerm_iff` |
| `§2`, `Eqs. (3)–(4)` (`main.tex:65–88`) | `thomasJacobian`, `hasFDerivAt_thomasField`, `thomasJacobian_thomasDiag_eq_circulant`, `charpoly_thomasJacobian_thomasDiag`, `thomasEig0`, `thomasEig1`, `thomasEig2`, `aeval_charpoly_thomasJacobian_thomasDiag_eq_zero_iff` |
| `§2.1` (`b > 1`, `main.tex:90–112`) | `thomasField_eq_zero_iff_of_one_le`, `isHurwitzStable_thomasJacobian_zero`, `isLocallyExpStable_thomasField_zero`, `thomasLyapunov`, `cyclic_sin_sum_le_sum_sq`, `cyclic_sin_sum_eq_sum_sq_iff`, `isGloballyAsymptoticallyStableIn_thomasField_zero`, `euclideanNorm_exp_decay_of_one_lt` |
| `§2.2` Pitchfork (`main.tex:114–120`) | `not_isLyapunovStable_thomasField_zero`, `thomas_pitchfork_at_one`, `pitchforkRoot`, `tendsto_sinc_taylor_at_zero`, `tendsto_pitchforkRoot_div_sqrt`, `re_thomasEig1_neg_iff_add_cos_div_two`, `isLocallyExpStable_thomasDiag_of_mem_Ioo_hopfRoot_zero` |
| `§2.2` Saddle-node cascade (`main.tex:120–129`) | `sincMaxLobe`, `saddleNodeParam`, `strictAnti_saddleNodeParam`, `tendsto_saddleNodeParam_atTop`, `saddleNodeParam_zero_mem_Ioo`, `thomas_double_saddleNode_at_lobe`, `lobe_four_equilibria_and_stability`, `exists_finset_diagonal_equilibria_card_ge` |
| `§2.2` Infinite Hopf (`main.tex:131–139`) | `hopfScalarEq`, `thomasDiag_hopf_iff`, `hopfRoot`, `hopfParam`, `hopfFreq`, `thomasEig0_hopfRoot`, `firstLyapunovCoeff_thomasField_eq`, `exists_hopfBranch_and_isHopfBifurcationAt`, `infinite_supercritical_hopf_bifurcations` |
| `§3`, `Eqs. (5)–(11)` (`main.tex:148–242`) | `divergence_thomasField`, `IsThomasVariationalSol`, `existsUnique_thomasVariationalSol`, `det_thomasVariationalSol`, `tendsto_det_thomasVariationalSol_atTop`, `log_det_gram_thomasVariationalSol`, `kaplanYorkeDim3`, `thomasPoincareSurface` |
| `§4`, `Eqs. (12)–(13)` (`b = 0`, `main.tex:258–286`) | `thomasLatticePoint`, `thomasField_zero_eq_zero_iff`, `thomasJacobian_zero`, `thomasJacobian_zero_latticePoint`, `det_sub_smul_thomasJacobian_zero_latticePoint`, `aeval_charpoly_thomasJacobian_zero_latticePoint_iff`, `not_isLyapunovStable_thomasField_zero_latticePoint`, `isInvariantMeasureDensity_const_thomasField_zero`, `mean_sin_sq_zero_pi`, `rms_speed_thomasField_zero` |

## Scope of Empirical Figures and Numerical Illustrations

The following computational elements of `arXiv:2408.09525v1` illustrate qualitative chaotic dynamics
numerically rather than stating analytical theorems:

- **Numerical surface inspection (`§2.1`, `main.tex:106`)**: Replaced in Lean by an exact analytical
  proof valid on all of `ℝ³` (`cyclic_sin_sum_eq_sum_sq_iff`).
- **Approximate decimal root / parameter values (`main.tex:120, 127, 134, 138`)**: Proved as exact
  root sequences (`hopfRoot`, `hopfParam`, `sincMaxLobe`, `saddleNodeParam`) accompanied by verified
  rational/radical enclosures (`hopfRoot_zero_mem_Ioo`, `saddleNodeParam_zero_mem_Ioo`).
- **Numerical QR Lyapunov table, phase portraits, color maps, bifurcation diagram, and Poincaré
  scatter plot (`§§3–4`, Figures 3–8, `main.tex:184–253, 259`)**: The underlying exact analytical
  objects — variational propagator `Y(t)`, Liouville contraction `det Y(t) = exp(-3bt)`, Gram
  determinant exponent sum `-3b`, Kaplan–Yorke dimension `kaplanYorkeDim3`, Poincaré surface
  `b z = sin x`, and `b = 0` conservative lattice/instability/RMS-speed laws — are formalized in
  [`ConservativeLimit.lean`](Papers/arxiv_2408_09525/ConservativeLimit.lean); finite-time numerical QR trajectories and
  heuristic Brownian-motion comparisons at `b = 0` are outside formal scope.
