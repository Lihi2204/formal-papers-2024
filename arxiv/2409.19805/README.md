# On the Uniqueness of the Norton–Sullivan Quasiconformal Extension (`arxiv-2409.19805`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source `FinalBGOM.tex` (`arXiv:2409.19805`, version dated 2026-01-30) by José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, and Lucas Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*. Each discrepancy is accompanied by a compiling counterexample on genuine mathematical carriers in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean) and the amended formulation used in the formalization.

---

### 1. Stieltjes Inversion Formula Normalization and Sign (Section 5.1, line 905)

- **Source location**: `FinalBGOM.tex`, Section 5.1 ("Alternative version of `(P2)`"), line 905.
- **Compiled statement**: After writing the Herglotz–Nevanlinna representation of an analytic map `g : ℍ → ℍ` with `g(z) = a z + b + ∫_ℝ (1/(t - z) - t/(t² + 1)) dμ(t)` (`a ≥ 0`, `b ∈ ℝ`, `μ ≥ 0`), the source states:
  $$\mu((t_1, t_2]) = \lim_{y \to 0^+} \int_{t_1}^{t_2} \operatorname{Im} g(x + i y)\, dx$$
  whenever `μ({t_1}) = μ({t_2}) = 0`.
- **Mathematical issue**: For `g(z) = a z + b + ∫_ℝ (1/(t - z) - t/(t² + 1)) dμ(t)`, one has
  $$\operatorname{Im} g(x + i y) = a y + \int_{\mathbb{R}} \frac{y}{(t - x)^2 + y^2}\, d\mu(t),$$
  so `lim_{y → 0⁺} ∫_{t_1}^{t_2} Im g(x + i y) dx = π μ((t_1, t_2])`, missing the factor `1 / π` (if the convention `1/(t - z)` is used; equivalently, writing `1/(π(t - z))` in the kernel restores unit normalization).
- **Formalized counterexample**: `Papers.arxiv_2409_19805.counterexample_stieltjes_inversion_factor` in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean) instantiates `g(z) = -1 / z` (`a = 0`, `b = 0`, `μ = δ_0`) on `[-1, 1]`, where `μ({-1}) = μ({1}) = 0` and `μ((-1, 1]) = 1`, whereas `lim_{y → 0⁺} ∫_{-1}^1 Im(-1/(x + i y)) dx = π ≠ 1`.
- **Formalization**: Include the factor `(1 / π)` in the Stieltjes–Perron inversion formula (`preservesAffineMaps_iff_isAnalyticOnAffineMaps` in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean)).

---

### 2. Regularity Hypothesis `f ∈ C²(ℝ)` vs. `f ∈ C³(ℝ)` in the `α = 0` Cauchy Problem (Section 5.3, line 917)

- **Source location**: `FinalBGOM.tex`, Section 5.3 ("Cauchy problem for Norton-Sullivan like extensions"), line 917.
- **Compiled statement**: The source states that for any `f ∈ C²(ℝ)` (`f' > 0`), `a ∈ ℝ`, and `α ≥ 0`, the function `F(x, y) = ℰ_{a, α}(f)(x + i y)` solves the Cauchy problem
  $$\operatorname{Tr}(A\,\operatorname{Hess}(F)) = 0, \qquad F(x, 0) = f(x), \quad \partial_y F(x, 0) = i f'(x), \qquad A = \begin{pmatrix} (\alpha - a)a & \tfrac{1}{2}(2a - \alpha) \\ \tfrac{1}{2}(2a - \alpha) & -1 \end{pmatrix}.$$
- **Mathematical issue**: When `α = 0`, the Norton–Sullivan map is
  $$F(x, y) = f(x + a y) - a y f'(x + a y) + i y f'(x + a y),$$
  which involves `f'(x + a y)` explicitly. Consequently, the second-order partial derivatives `F_{xx}(x, y)` and `F_{xy}(x, y)` involve `f'''(x + a y)` and require `f'''` to exist and be continuous (`f ∈ C³(ℝ)`) in order for `F` to belong to `C²(ℍ)`.
- **Formalized counterexample**: `Papers.arxiv_2409_19805.counterexample_cauchyProblem_zero_c2_not_c2` in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean) constructs an explicit `C²` map `f ∈ BL₊(ℝ)` such that for every `a : ℝ`, `nortonSullivanPlanar a 0 f` fails to be `C²` at `(-a, 1)` and on `ℍ`.
- **Formalization**: Formalize the `α > 0` case under `ContDiff ℝ 2 f` (`nortonSullivanPlanar_solves_cauchyProblem_of_pos`) and the `α = 0` case under `ContDiff ℝ 3 f` (`nortonSullivanPlanar_solves_cauchyProblem_zero`) in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean).

---

### 3. Matrix Entries and Row-Nonvanishing Claim in Step 5 (Section 4, lines 877–888)

- **Source location**: `FinalBGOM.tex`, Section 4, Step 5, lines 877–888.
- **Compiled statement**: Assuming `u ≠ v` and setting `z_j = a_j + i b_j`, the source writes the `2 × 4` linear system
  $$\begin{bmatrix} -\eta(u) \\ -\eta(v) \end{bmatrix} = \begin{bmatrix} a_1 + b_1 u - 1 & a_2 + b_2 u & -b_3 + a_3 u & -b_4 + a_4 u \\ a_1 + b_1 v - 1 & a_2 + b_2 v & -b_3 + a_3 v & -b_4 + a_4 v \end{bmatrix} \begin{bmatrix} \psi(u) \\ \psi(v) \\ \psi'(u) \\ \psi'(v) \end{bmatrix}$$
  and claims that "it is not possible that a row in the matrix above is identically zero" when `u ≠ v`.
- **Mathematical issue**:
  1. Because `-\eta(v) = -\psi(v) + A + B v`, the `-1` in the second row belongs in the second column (`a_2 + b_2 v - 1`, multiplying `\psi(v)`), not the first column (`a_1 + b_1 v - 1`, multiplying `\psi(u)`).
  2. Even with the corrected second row `(a_1 + b_1 v, a_2 + b_2 v - 1, -b_3 + a_3 v, -b_4 + a_4 v)`, a row CAN vanish identically when `u ≠ v`: for instance, `ℰ_{1, 0}` represented on `{0, 1}` (`u = 0 ≠ 1 = v`) has `(z_1, z_2, z_3, z_4) = (0, 1, 0, 1 + i)`, for which the true second row vanishes identically (`η(v) = 0` for all `ψ`), `z_4 = 1 + i ≠ 0`, and the paper's misprinted second row `(-1, 1, 0, 0)` disagrees with `-\eta(v)`.
- **Formalized counterexample**: `Papers.arxiv_2409_19805.counterexample_step5_matrix_row_zero` in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean) instantiates `nortonSullivanMap 1 0 le_rfl` with `u = 0 ≠ 1 = v` and `(z_1, z_2, z_3, z_4) = (0, 1, 0, 1 + i)`, verifying all hypotheses of Step 5 while the true second row vanishes identically, `z_4 ≠ 0`, and the misprinted second row `(-1, 1, 0, 0)` disagrees with `-\eta(v)` on a bump function.
- **Formalization**: Handle the boundary cases `z_1 = z_3 = 0` and `z_2 = z_4 = 0` explicitly via the single-point reduction (`exists_nortonSullivanLinear_at_I_of_two_point` in [`Main.lean`](Papers/arxiv_2409_19805/Main.lean)).

---

### 4. Non-Uniqueness and `C¹` Regularity of the Primitive in Step 3 (Section 4, lines 813, 823–827)

- **Source location**: `FinalBGOM.tex`, Section 4, Step 3, lines 813 and 823–827.
- **Compiled statement**: Representing `Λ(φ) = ∫_ℝ φ dν + i ∫_ℝ φ' dμ`, the source claims that if `μ` is written in the form `μ = z_3 δ_u + z_4 δ_v + κ'(t) dt` (integration by parts against `φ'`), then `κ` must be a `C¹` function on `ℝ` (`\kappa \in C^1(\mathbb{R})`).
- **Mathematical issue**: Only the distributional derivative `ν - i μ'` is uniquely determined by `Λ` (via integration by parts `∫ φ' dμ = -∫ φ dμ'`). Adding an arbitrary absolutely continuous component `g(t) dt` with `g ∈ L¹(ℝ)` to `μ` and compensating `ν` by `i g'(t) dt` (or taking `μ = 1_{[2, 3]} dt`, `ν = 0`) leaves `Λ` represented by regular Borel measures `(ν, μ)` whose primitive `κ(t) = ∫_0^t 1_{[2, 3]}(s) ds` has corners at `t = 2` and `t = 3` and is not `C¹`.
- **Formalized counterexample**: `Papers.arxiv_2409_19805.counterexample_step3_non_c1_representation` in [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean) exhibits regular complex Borel measures `(ν, μ)` with `ν = 0` and `μ = 1_{[2, 3]} dt`, proving that `μ` cannot be written as `z_3 δ_u + z_4 δ_v + κ'(t) dt` for any `u, v ∈ ℝ`, `z_3, z_4 ∈ ℂ`, and `κ ∈ C¹(ℝ)`.
- **Formalization**: Formalize Step 3 directly on the antiderivative `W(t) = ∫_0^t ν((-∞, s]) ds - i μ((-∞, t])` using `DuBoisReymond` (`ae_eq_const_of_integral_mul_deriv_eq_zero`) and right-continuity of `t ↦ μ((-∞, t])`, without assuming `κ ∈ C¹(ℝ)` (`exists_two_point_weights_of_linear_weak_at_I` in [`Variational.lean`](Papers/arxiv_2409_19805/Variational.lean)).

## Source & Attribution

- **Title**: *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
- **Author(s)**: José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira
- **Copyright**: Copyright © 2026 José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19805v2 (`arXiv:2409.19805v2`, version dated 2026-01-30; compiled source `FinalBGOM.tex`); arXiv `math.CA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the mathematical definitions, lemmas, theorems, corollary, open conjecture statement, and final remarks of Barrionuevo, Gonçalves, Medeiros, and Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension* (`arXiv:2409.19805`, `FinalBGOM.tex`), in `namespace Papers.arxiv_2409_19805`.

All proofs in `Papers/arxiv-2409.19805/` and its supporting `PaperLib/` prerequisite leaves depend **only on standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. The open Brazilian Dream problem (`BrazilianDreamConjecture`, Conjecture 1) is stated as an explicit `Prop` definition rather than an axiom and used conditionally in `brazilianDreamConjecture_implies_qc_uniqueness`.

---

## Module Map

### `Papers/arxiv-2409.19805/` (`namespace Papers.arxiv_2409_19805`)

- [`Papers/arxiv-2409.19805.lean`](Papers/arxiv_2409_19805/): Top-level umbrella exporting all eight paper modules.
- [`Defs.lean`](Papers/arxiv_2409_19805/Defs.lean): Real-line homeomorphism classes `BLip(ℝ)` (`BiLipschitzHomeo`) and `BL₊(ℝ)` (`BiLipschitzC1`) with convergence `TendstoBLPlus`, upper half-plane quasiconformal homeomorphisms `QC(ℍ)` (`QCHomeoUHP`), admissible extensions `𝒜` (`IsAdmissibleExtension`, Definition 1), the Norton–Sullivan family `ℰ_{a, α}` (`nortonSullivanMap`, Definition 2) and its affine-group parametrization (`affineParamEquivAffineUHP`), and Conjecture 1 (`BrazilianDreamConjecture`).
- [`Quasiconformal.lean`](Papers/arxiv_2409_19805/Quasiconformal.lean): Bi-Lipschitz homeomorphisms are quasisymmetric (`IsBiLipschitzHomeo.isQuasisymmetricHomeo`), plus the piecewise-linear witness separating `BLip(ℝ)` from `BL₊(ℝ)` (`isBiLipschitzHomeo_pwLinear`, `not_isBiLipschitzC1_pwLinear`).
- [`Basic.lean`](Papers/arxiv_2409_19805/Basic.lean): Group action properties of `𝒜` (`IsAdmissibleExtension.actExtension`), admissibility of `ℰ_{a, α}` (`isAdmissibleExtension_nortonSullivanMap`), quasiconformality and the sharp Beltrami dilatation formula `‖μ_{ℰ_{a, α}(f)}‖_∞ = (K(f) - 1)/(K(f) + 1)` for `α > 0` (`norm_beltramiCoeff_nortonSullivanMap_eq`, `isQuasiconformalUHP_nortonSullivanMap`), failure of quasiconformality when `α = 0` (`not_isQuasiconformalUHP_nortonSullivan_zero`), and the cubic witness `x ↦ x³` separating `QS(ℝ)` from `BLip(ℝ)` (`cube_isQuasisymmetric_not_biLipschitz_not_qc`).
- [`Remarks.lean`](Papers/arxiv_2409_19805/Remarks.lean): Section 5.1 equivalence `(P2) ↔ (P2*)` under `(P1)` (`preservesAffineMaps_iff_isAnalyticOnAffineMaps`), Section 5.3 Cauchy problem PDE (`nortonSullivanPlanar_solves_cauchyProblem_of_pos`, `nortonSullivanPlanar_one_two_wave_eq`, and the repaired `C³` hypothesis at `α = 0` in `nortonSullivanPlanar_solves_cauchyProblem_zero`), and explicit counterexamples witnessing the four source-paper discrepancies documented in `## Formalization Notes`.
- [`Reduction.lean`](Papers/arxiv_2409_19805/Reduction.lean): Remark 1 (basepoint shift `z₀ ↔ i` via `shiftCLM`), Lemma 4 (rigidity from equality on `‖f' - 1‖_∞ < ε₀` in `eq_of_eq_on_derivSubOneNorm_lt`), Section 2 continuous extension from `ℬ_∞(ε₀)` to `C¹₀(ℝ)` (`exists_unique_c1VanishingCLM_of_linear_at_I`), test-ball gluing (`exists_testBall_tendstoBLPlus`), and reduction of Theorem 1 to Theorem 2 (`eq_nortonSullivanMap_of_thm2_at_I`).
- [`VariationalLemmas.lean`](Papers/arxiv_2409_19805/VariationalLemmas.lean): Section 4 Step 1 Riesz representation at `z₀ = i` (`exists_integral_rep_at_I`), generalized functional/measure identity (`eq_genid_of_linear_weak_at_I`, `eq_genid_measures_of_linear_weak_at_I`), and the variational identity (`var_identity_functional`, `var_identity_measures`).
- [`Variational.lean`](Papers/arxiv_2409_19805/Variational.lean): Section 4 Step 3 two-point support modulo integration by parts (`exists_two_point_weights_of_linear_weak_at_I`).
- [`Main.lean`](Papers/arxiv_2409_19805/Main.lean): Section 4 Step 4 (`twoPoint_linear_equations_of_linear_weak_at_I`), two-point jet interpolation (`exists_testFunction_two_point_jet`), Step 5 (`exists_nortonSullivanLinear_at_I_of_two_point`), **Theorem 2** (`linear_at_idweak`), **Theorem 1** (`linear_at_id`), **Corollary 3** (`cor1_blip_qc_linear_at_id`, `cor1_blip_qc_linear_at_idweak`), conditional **Conjecture 1** (`brazilianDreamConjecture_implies_qc_uniqueness`), and intended-domain joint non-vacuity witnesses (`thm1_joint_witness_nortonSullivanMap`, `thm2_joint_witness_nortonSullivanMap`).

### Reusable Prerequisites in `PaperLib/`

- [`PaperLib/MeasureTheory/Integral/LocallyCompactRiesz.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Integral/LocallyCompactRiesz.lean): Riesz representation theorem for signed and complex Radon measures on `C₀(X)` for locally compact Hausdorff spaces (`SignedMeasure.existsUnique_regular_toC0DualCLM_eq`, `ComplexMeasure.existsUnique_regular_toC0DualCLM_eq`, `complexRieszC0Equiv`).
- [`PaperLib/Analysis/C1Vanishing/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/C1Vanishing/Basic.lean): The Banach space `C¹₀(ℝ)` (`C1VanishingMap`) of `C¹` functions vanishing at infinity together with their derivative, mollification and smooth cutoff approximations, and density of test functions `𝓓(⊤, ℝ)` (`denseRange_ofTestFunction`).
- [`PaperLib/Analysis/C1Vanishing/Dual.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/C1Vanishing/Dual.lean): Dual representation of `C¹₀(ℝ)*` by pairs of regular Borel measures `(ν, μ)` (`exists_regular_signedDualPairing_eq`, `exists_regular_complexDualPairing_eq`) and the integration-by-parts kernel (`complexDualPairing_ibp_kernel_eq_zero`).

---

## Key Formalized Results

| Paper Reference | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Definition 1 | `IsAdmissibleExtension` | Admissible extensions `E : BL₊(ℝ) → Hom(ℍ)` satisfying `(P1)`–`(P4)` |
| Definition 2 | `nortonSullivanMap` | Norton–Sullivan family `ℰ_{a, α}(f)(x + iy)` for `a ∈ ℝ`, `α ≥ 0` |
| Dilatation formula | `norm_beltramiCoeff_nortonSullivanMap_eq` | `‖μ_{ℰ_{a, α}(f)}‖_∞ = (K(f) - 1)/(K(f) + 1)` for `α > 0` |
| Theorem 1 | `linear_at_id` | Exact linearity at `z₀ ∈ ℍ` on `ℬ_∞(ε₀)` forces `E = ℰ_{a, α}` |
| Theorem 2 | `linear_at_idweak` | Weak differentiability at `id` at `z₀ ∈ ℍ` forces `Λ = ℰ_{a, α}(·)(z₀)` |
| Corollary 3 | `cor1_blip_qc_linear_at_id`, `cor1_blip_qc_linear_at_idweak` | Extension to `BLip(ℝ) → QC(ℍ)` under `(P1)`, `(P2)`, `(P3)`, `(P4)*` |
| Conjecture 1 | `BrazilianDreamConjecture` | Open Brazilian Dream uniqueness conjecture on `BL₊(ℝ) → QC(ℍ)` |
| Remark 1 | `linear_at_I_of_linear_at_pt`, `linear_weak_at_I_of_linear_weak_at_pt` | Reduction from general `z₀ ∈ ℍ` to `z₀ = i` |
| Lemma 4 | `eq_of_eq_on_derivSubOneNorm_lt` | Agreement on `‖f' - 1‖_∞ < ε₀` implies global agreement on `BL₊(ℝ)` |
| Section 5.1 `(P2) ↔ (P2*)` | `preservesAffineMaps_iff_isAnalyticOnAffineMaps` | Equivalence of `(P2)` and analyticity on affine maps under `(P1)` |
| Section 5.3 Cauchy problem | `nortonSullivanPlanar_solves_cauchyProblem_of_pos`, `nortonSullivanPlanar_solves_cauchyProblem_zero` | `ℰ_{a, α}(f)` solves `Tr(A Hess F) = 0` with `F(x, 0) = f(x)` and `∂_y F(x, 0) = i f'(x)` |

---
