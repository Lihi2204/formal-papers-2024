module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_18676.MetricGeometry
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuum Variational Formalism, Pullback Equivalence, and Scalar Wave Recovery

Continuum variational foundations for Rothkopf, Horowitz, and Nordström (`arXiv:2404.18676`,
Section 2.1):

1. **Low-energy / large-tension square-root expansions**: quantitative Taylor bounds for
   world-line and geodesic point-particle Lagrangians and the field-theory square-root expansion.
2. **Hypercube actions, change of variables, and first variation**: pullback equivalence on
   `X '' s` via Mathlib's Jacobian change-of-variables theorem, conjugate momenta
   (`bvpMomentumX`, `bvpMomentumφ`), Euler–Lagrange operators (`elOperatorX`, `elOperatorφ`), exact
   `(d+1)`-dimensional first variation with `TauCeti.boxBoundarySum` boundary fluxes, the
   multidimensional fundamental lemma (`eq_zero_on_Icc_of_integral_mul_bump_eq_zero`),
   Euler–Lagrange necessity (`elOperator_eq_zero_of_stationary`), and flat-spacetime scalar wave
   (`hasDerivAt_stdWaveAction`, `elOperatorφ_trivialX_eq_stdWave`).

## Main declarations

- **Expansions**: `sqrt_one_sub_taylor_bound`, `nonRelPointLagrangian`,
  `worldlinePointLagrangian`, `geodesicPointLagrangian`,
  `worldlinePointLagrangian_taylor_bound`, `geodesicPointLagrangian_taylor_bound`,
  `novelSqrt_taylor_bound`.
- **Hypercube actions & pullback**: `partialVec`, `partialVec_def`, `stdFieldAction`,
  `stdFieldAction_def`, `stdWaveAction`, `stdWaveAction_def`, `novelSqrtBVPAction`,
  `novelSqrtBVPAction_def`, `novelSquaredBVPAction`, `novelSquaredBVPAction_def`,
  `partialVec_comp`, `novelSqrtBVPAction_eq_stdFTactionbacksqrt`, `novelSqrtBVPAction_Icc_eq`.
- **Variational calculus & wave recovery**: `bvpMomentumX`, `bvpMomentumφ`, `bvpForceφ`,
  `elOperatorX`, `elOperatorX_def`, `elOperatorφ`, `elOperatorφ_def`,
  `hasDerivAt_novelSquaredBVPAction`, `eq_zero_on_Icc_of_integral_mul_bump_eq_zero`,
  `elOperator_eq_zero_of_stationary`, `stdWaveOperator`, `stdWaveOperator_def`,
  `hasDerivAt_stdWaveAction`, `elOperatorφ_trivialX_eq_stdWave`.

## Source correspondence

- `main.tex` (Section 2.1, compiled body strictly before
  `\end{document}` at line 1303):
  - `\label{eq:nonrelac}`–`\label{eq:nonrelacderiv}` (lines 366–380): `nonRelPointLagrangian`,
    `worldlinePointLagrangian`, `geodesicPointLagrangian`,
    `worldlinePointLagrangian_taylor_bound`, `geodesicPointLagrangian_taylor_bound`.
  - `\label{eq:stdFTaction}`–`\label{eq:stdWPgoveq}` (lines 388–405): `stdFieldAction`,
    `stdWaveAction`, `stdWaveOperator`, `hasDerivAt_stdWaveAction`,
    `elOperatorφ_trivialX_eq_stdWave`.
  - `\label{eq:stdFTactionbacksqrt}`–`\label{eq:varEbnd2}` (lines 418–511):
    `novelSqrt_taylor_bound`, `novelSqrtBVPAction`, `novelSquaredBVPAction`,
    `novelSqrtBVPAction_eq_stdFTactionbacksqrt`, `bvpMomentumX`, `bvpMomentumφ`, `bvpForceφ`,
    `elOperatorX`, `elOperatorφ`, `hasDerivAt_novelSquaredBVPAction`,
    `elOperator_eq_zero_of_stationary`.

## Formalization Notes

None in this module's positive theorems; repaired expressions are used where the compiled source
has slips (the `1 + 2 V / (m c^2)` coefficient in `geodesicPointLagrangian`, and the boundary
signs, `c` factor, and transverse integrals in `hasDerivAt_stdWaveAction`). Counterexamples are
formalized in `Papers.arxiv-2404.18676.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2404_18676

open Matrix MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped Matrix.Norms.Operator

/-! ### 1. Point-Particle and Field-Theory Square-Root Expansions -/

section SquareRootExpansions

/-- Quantitative linear Taylor error bound for `Real.sqrt (1 - κ)` on `[-1/2, 1/2]`:
`|√(1 - κ) - (1 - κ / 2)| ≤ κ ^ 2`. -/
theorem sqrt_one_sub_taylor_bound {κ : ℝ} (hκ : |κ| ≤ 1 / 2) :
    |Real.sqrt (1 - κ) - (1 - κ / 2)| ≤ κ ^ 2 := by
  have hlo : -1 / 2 ≤ κ := by linarith [neg_abs_le κ]
  have hhi : κ ≤ 1 / 2 := (abs_le.mp hκ).2
  have hpos1 : 0 ≤ 1 - κ := by linarith
  have hpos2 : 0 ≤ 1 - κ / 2 := by linarith
  have hsq : Real.sqrt (1 - κ) ^ 2 = 1 - κ := Real.sq_sqrt hpos1
  have hdiff : (1 - κ / 2) ^ 2 - Real.sqrt (1 - κ) ^ 2 = κ ^ 2 / 4 := by rw [hsq]; ring
  have hle : Real.sqrt (1 - κ) ≤ 1 - κ / 2 := by nlinarith [sq_nonneg κ]
  have hge : 1 / 2 ≤ 1 - κ / 2 + Real.sqrt (1 - κ) := by linarith [Real.sqrt_nonneg (1 - κ)]
  have hfac : (1 - κ / 2 - Real.sqrt (1 - κ)) * (1 - κ / 2 + Real.sqrt (1 - κ)) = κ ^ 2 / 4 := by
    linarith [hdiff]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  nlinarith [sq_nonneg κ]

/-- Non-relativistic point-particle Lagrangian `(1 / 2) * m * (v ⬝ᵥ v) - V x` (`eq:nonrelac`). -/
noncomputable def nonRelPointLagrangian {d : ℕ} (m : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x v : Fin d → ℝ) : ℝ :=
  (1 / 2) * m * (v ⬝ᵥ v) - V x

@[simp, grind =]
lemma nonRelPointLagrangian_apply {d : ℕ} (m : ℝ) (V : (Fin d → ℝ) → ℝ) (x v : Fin d → ℝ) :
    nonRelPointLagrangian m V x v = (1 / 2) * m * (v ⬝ᵥ v) - V x := rfl

/-- Relativistic world-line point-particle Lagrangian (`eq:geodesic` with time-reparameterization
invariant potential coupling `td * V x`). -/
noncomputable def worldlinePointLagrangian {d : ℕ} (m c : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (td : ℝ) (xd : Fin d → ℝ) : ℝ :=
  (-m * c) * Real.sqrt (c ^ 2 * td ^ 2 - xd ⬝ᵥ xd) - td * V x

@[simp, grind =]
lemma worldlinePointLagrangian_apply {d : ℕ} (m c : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (td : ℝ) (xd : Fin d → ℝ) :
    worldlinePointLagrangian m c V x td xd =
      (-m * c) * Real.sqrt (c ^ 2 * td ^ 2 - xd ⬝ᵥ xd) - td * V x := rfl

/-- Repaired geodesic point-particle Lagrangian absorbing the weak potential `V` into
`G₀₀ (1 + 2V / (m c²))` (`eq:geodesicincl`). -/
noncomputable def geodesicPointLagrangian {d : ℕ} (m c : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (td : ℝ) (xd : Fin d → ℝ) : ℝ :=
  (-m * c) * Real.sqrt ((c ^ 2 * (1 + 2 * V x / (m * c ^ 2))) * td ^ 2 - xd ⬝ᵥ xd)

@[simp, grind =]
lemma geodesicPointLagrangian_apply {d : ℕ} (m c : ℝ) (V : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (td : ℝ) (xd : Fin d → ℝ) :
    geodesicPointLagrangian m c V x td xd =
      (-m * c) * Real.sqrt ((c ^ 2 * (1 + 2 * V x / (m * c ^ 2))) * td ^ 2 - xd ⬝ᵥ xd) := rfl

/-- Non-relativistic `v / c ≪ 1` expansion of `worldlinePointLagrangian` in `t = γ` gauge
(`td = 1`), recovering `-m c² + (1/2) m v² - V(x)` up to `O((v² / c²)²)` (`eq:nonrelacderiv`). -/
theorem worldlinePointLagrangian_taylor_bound {d : ℕ} {m c : ℝ} (hm : 0 ≤ m) (hc : 0 < c)
    (V : (Fin d → ℝ) → ℝ) (x xd : Fin d → ℝ) (hvc : (xd ⬝ᵥ xd) / c ^ 2 ≤ 1 / 2) :
    |worldlinePointLagrangian m c V x 1 xd -
        (-m * c ^ 2 + nonRelPointLagrangian m V x xd)| ≤
      m * c ^ 2 * ((xd ⬝ᵥ xd) / c ^ 2) ^ 2 := by
  have hnn : 0 ≤ (xd ⬝ᵥ xd) / c ^ 2 :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (xd i)) (sq_nonneg c)
  have hκ : |(xd ⬝ᵥ xd) / c ^ 2| ≤ 1 / 2 := (abs_of_nonneg hnn).le.trans hvc
  have hsq := sqrt_one_sub_taylor_bound hκ
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hsqrt : Real.sqrt (c ^ 2 * 1 ^ 2 - xd ⬝ᵥ xd) =
      c * Real.sqrt (1 - (xd ⬝ᵥ xd) / c ^ 2) := by
    have hfac : c ^ 2 * 1 ^ 2 - xd ⬝ᵥ xd = c ^ 2 * (1 - (xd ⬝ᵥ xd) / c ^ 2) := by
      field_simp [hc2]
    rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hid : worldlinePointLagrangian m c V x 1 xd -
      (-m * c ^ 2 + nonRelPointLagrangian m V x xd) =
      (-m * c ^ 2) * (Real.sqrt (1 - (xd ⬝ᵥ xd) / c ^ 2) - (1 - ((xd ⬝ᵥ xd) / c ^ 2) / 2)) := by
    rw [worldlinePointLagrangian_apply, nonRelPointLagrangian_apply, hsqrt]
    field_simp [hc2]; ring
  rw [hid, abs_mul, abs_of_nonpos (by nlinarith [sq_nonneg c])]
  have hle_mul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hm (sq_nonneg c))
  linarith

/-- Non-relativistic expansion of `geodesicPointLagrangian` (`eq:geodesicincl` → `eq:nonrelacderiv`)
in `t = γ` gauge (`td = 1`) for small `(v² - 2V/m) / c²`. -/
theorem geodesicPointLagrangian_taylor_bound {d : ℕ} {m c : ℝ} (hm : 0 < m) (hc : 0 < c)
    (V : (Fin d → ℝ) → ℝ) (x xd : Fin d → ℝ)
    (hκ : |((xd ⬝ᵥ xd) - 2 * V x / m) / c ^ 2| ≤ 1 / 2) :
    |geodesicPointLagrangian m c V x 1 xd -
        (-m * c ^ 2 + nonRelPointLagrangian m V x xd)| ≤
      m * c ^ 2 * (((xd ⬝ᵥ xd) - 2 * V x / m) / c ^ 2) ^ 2 := by
  set κ := ((xd ⬝ᵥ xd) - 2 * V x / m) / c ^ 2
  have hsq := sqrt_one_sub_taylor_bound hκ
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  have hsqrt : Real.sqrt ((c ^ 2 * (1 + 2 * V x / (m * c ^ 2))) * 1 ^ 2 - xd ⬝ᵥ xd) =
      c * Real.sqrt (1 - κ) := by
    have hfac : (c ^ 2 * (1 + 2 * V x / (m * c ^ 2))) * 1 ^ 2 - xd ⬝ᵥ xd =
        c ^ 2 * (1 - κ) := by
      dsimp only [κ]; field_simp [hm.ne', hc2]; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hid : geodesicPointLagrangian m c V x 1 xd -
      (-m * c ^ 2 + nonRelPointLagrangian m V x xd) =
      (-m * c ^ 2) * (Real.sqrt (1 - κ) - (1 - κ / 2)) := by
    rw [geodesicPointLagrangian_apply, nonRelPointLagrangian_apply, hsqrt]
    dsimp only [κ]; field_simp [hm.ne', hc2]; ring
  rw [hid, abs_mul, abs_of_nonpos (by nlinarith [sq_nonneg c])]
  have hle_mul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hm.le (sq_nonneg c))
  linarith

/-- Field-theory square-root expansion (`eq:stdFTactionbacksqrt`): for `|κ| ≤ 1/2` with
`κ = (1 / T) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)`, `(-T) √(1 - κ)` approximates
`-T + (1/2) (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)` with error at most `|T| * κ ^ 2`. -/
theorem novelSqrt_taylor_bound {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {T : ℝ} (hT : T ≠ 0) (V : ℝ → ℝ) (φ : ℝ) (dφ : Fin (d + 1) → ℝ)
    (hκ : |(1 / T) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)| ≤ 1 / 2) :
    |(-T) * Real.sqrt (1 - (1 / T) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)) -
        (-T + (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ))| ≤
      |T| * ((1 / T) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)) ^ 2 := by
  set κ := (1 / T) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)
  have hsq := sqrt_one_sub_taylor_bound hκ
  have hid : (-T) * Real.sqrt (1 - κ) - (-T + (1 / 2) * (dφ ⬝ᵥ (G⁻¹ *ᵥ dφ) + V φ)) =
      (-T) * (Real.sqrt (1 - κ) - (1 - κ / 2)) := by
    dsimp only [κ]; field_simp [hT]; ring
  rw [hid, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left hsq (abs_nonneg T)

end SquareRootExpansions

/-! ### 2. Hypercube Actions, Pullback Change of Variables, and First Variation Calculus -/

section HypercubeActions

/-- Coordinate partial derivative vector `(∂₀ u, ..., ∂_d u)` at `ξ : Fin (d + 1) → ℝ`. -/
noncomputable def partialVec {d : ℕ} (u : (Fin (d + 1) → ℝ) → ℝ)
    (ξ : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun a ↦ fderiv ℝ u ξ (Pi.single a 1)

lemma partialVec_def {d : ℕ} (u : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) :
    partialVec u ξ = fun a ↦ fderiv ℝ u ξ (Pi.single a 1) := rfl

@[simp, grind =]
lemma partialVec_apply {d : ℕ} (u : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ)
    (a : Fin (d + 1)) : partialVec u ξ a = fderiv ℝ u ξ (Pi.single a 1) := rfl

lemma partialVec_add {d : ℕ} {u v : (Fin (d + 1) → ℝ) → ℝ} {ξ : Fin (d + 1) → ℝ}
    (hu : DifferentiableAt ℝ u ξ) (hv : DifferentiableAt ℝ v ξ) :
    partialVec (u + v) ξ = partialVec u ξ + partialVec v ξ := by
  ext a; simp [partialVec_apply, fderiv_add hu hv]

lemma partialVec_smul {d : ℕ} (c : ℝ) {u : (Fin (d + 1) → ℝ) → ℝ} {ξ : Fin (d + 1) → ℝ}
    (hu : DifferentiableAt ℝ u ξ) :
    partialVec (c • u) ξ = c • partialVec u ξ := by
  ext a; simp [partialVec_apply, fderiv_const_smul hu c]

lemma partialVec_sub {d : ℕ} {u v : (Fin (d + 1) → ℝ) → ℝ} {ξ : Fin (d + 1) → ℝ}
    (hu : DifferentiableAt ℝ u ξ) (hv : DifferentiableAt ℝ v ξ) :
    partialVec (u - v) ξ = partialVec u ξ - partialVec v ξ := by
  ext a; simp [partialVec_apply, fderiv_sub hu hv]

lemma jacobianMatrix_add {d : ℕ} {X Y : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {ξ : Fin (d + 1) → ℝ} (hX : DifferentiableAt ℝ X ξ) (hY : DifferentiableAt ℝ Y ξ) :
    jacobianMatrix (X + Y) ξ = jacobianMatrix X ξ + jacobianMatrix Y ξ := by
  ext μ a; simp [jacobianMatrix_apply, fderiv_add hX hY]

lemma jacobianMatrix_smul {d : ℕ} (c : ℝ) {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {ξ : Fin (d + 1) → ℝ} (hX : DifferentiableAt ℝ X ξ) :
    jacobianMatrix (c • X) ξ = c • jacobianMatrix X ξ := by
  ext μ a; simp [jacobianMatrix_apply, fderiv_const_smul hX c]

lemma jacobianMatrix_sub {d : ℕ} {X Y : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {ξ : Fin (d + 1) → ℝ} (hX : DifferentiableAt ℝ X ξ) (hY : DifferentiableAt ℝ Y ξ) :
    jacobianMatrix (X - Y) ξ = jacobianMatrix X ξ - jacobianMatrix Y ξ := by
  ext μ a; simp [jacobianMatrix_apply, fderiv_sub hX hY]

/-- Chain rule for coordinate derivatives under a differentiable coordinate map `X`:
`∂_a (φX ∘ X) = ∑ μ, (∂X^μ / ∂ξ^a) * ∂_μ φX` (`eq:stdFTactionbacksqrtmod3`, line 450). -/
theorem partialVec_comp {d : ℕ} {φX : (Fin (d + 1) → ℝ) → ℝ}
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {ξ : Fin (d + 1) → ℝ}
    (hφ : DifferentiableAt ℝ φX (X ξ)) (hX : DifferentiableAt ℝ X ξ) :
    partialVec (φX ∘ X) ξ = (jacobianMatrix X ξ)ᵀ *ᵥ partialVec φX (X ξ) := by
  have hcomp : fderiv ℝ (φX ∘ X) ξ = (fderiv ℝ φX (X ξ)).comp (fderiv ℝ X ξ) :=
    fderiv_comp ξ hφ hX
  ext a
  rw [partialVec_apply, hcomp, ContinuousLinearMap.comp_apply]
  have hvec : fderiv ℝ X ξ (Pi.single a 1) =
      ∑ μ : Fin (d + 1), (jacobianMatrix X ξ μ a) • Pi.single μ (1 : ℝ) := by
    ext ν; simp [jacobianMatrix_apply, Finset.sum_apply, Pi.single_apply]
  rw [hvec, map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    partialVec_apply]

/-- Standard relativistic field-theory action over a hypercube `[a, b]` (`eq:stdFTaction`). -/
noncomputable def stdFieldAction {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ X in Icc a b, stdFieldLagrangian G V (φ X) (partialVec φ X)

lemma stdFieldAction_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ) :
    stdFieldAction G V a b φ =
      ∫ X in Icc a b, stdFieldLagrangian G V (φ X) (partialVec φ X) := rfl

/-- Standard flat-spacetime scalar wave propagation action on `[a, b]` (`eq:stdWPaction`). -/
noncomputable def stdWaveAction {d : ℕ} (c : ℝ) (a b : Fin (d + 1) → ℝ)
    (φ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  stdFieldAction (minkowskiMetric d c) (fun _ ↦ 0) a b φ

lemma stdWaveAction_def {d : ℕ} (c : ℝ) (a b : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ) :
    stdWaveAction c a b φ =
      ∫ X in Icc a b, stdFieldLagrangian (minkowskiMetric d c) (fun _ ↦ 0) (φ X)
        (partialVec φ X) := rfl

/-- Novel reparameterization-invariant square-root BVP action over parameter hypercube `[a, b]`
(`eq:novelaction`). -/
noncomputable def novelSqrtBVPAction {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ ξ in Icc a b, novelSqrtBVPLagrangian G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)

lemma novelSqrtBVPAction_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ) :
    novelSqrtBVPAction G T V a b X φ =
      ∫ ξ in Icc a b,
        novelSqrtBVPLagrangian G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ) := rfl

/-- Novel squared BVP action functional over parameter hypercube `[a, b]` (`eq:novelactionE`). -/
noncomputable def novelSquaredBVPAction {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ) : ℝ :=
  ∫ ξ in Icc a b, novelSquaredBVPLagrangian G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)

lemma novelSquaredBVPAction_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (a b : Fin (d + 1) → ℝ)
    (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (φ : (Fin (d + 1) → ℝ) → ℝ) :
    novelSquaredBVPAction G T V a b X φ =
      ∫ ξ in Icc a b,
        novelSquaredBVPLagrangian G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ) := rfl

/-- Full integral change-of-variables equivalence (`eq:stdFTactionbacksqrt` → `eq:novelaction`):
for any injective differentiable coordinate map `X` on a measurable set `s` with invertible
Jacobian, pulling back `φX` via `φX ∘ X` transforms the spacetime integral on `X '' s` into
the parameter-space integral of `novelSqrtBVPLagrangian` on `s`. -/
theorem novelSqrtBVPAction_eq_stdFTactionbacksqrt {d : ℕ}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.det < 0) (T : ℝ) (V : ℝ → ℝ)
    {s : Set (Fin (d + 1) → ℝ)} (hs : MeasurableSet s)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} (hXinj : InjOn X s)
    (hXdiff : ∀ ξ ∈ s, DifferentiableAt ℝ X ξ)
    (hJ : ∀ ξ ∈ s, IsUnit (jacobianMatrix X ξ).det)
    {φX : (Fin (d + 1) → ℝ) → ℝ} (hφdiff : ∀ ξ ∈ s, DifferentiableAt ℝ φX (X ξ)) :
    (∫ Y in X '' s,
        Real.sqrt (-G.det) * (-T) *
          Real.sqrt (1 - (1 / T) * (partialVec φX Y ⬝ᵥ (G⁻¹ *ᵥ partialVec φX Y) + V (φX Y)))) =
      ∫ ξ in s,
        novelSqrtBVPLagrangian G T V (jacobianMatrix X ξ) (φX (X ξ))
          (partialVec (φX ∘ X) ξ) := by
  have hmat : ∀ ξ : Fin (d + 1) → ℝ,
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin (d + 1))) (Pi.basisFun ℝ (Fin (d + 1)))
          (fderiv ℝ X ξ : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)) =
        jacobianMatrix X ξ := fun ξ ↦ by
    ext μ a; simp [jacobianMatrix_apply]
  have hf' : ∀ ξ ∈ s, HasFDerivWithinAt X (fderiv ℝ X ξ) s ξ :=
    fun ξ hξ ↦ (hXdiff ξ hξ).hasFDerivAt.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs hf' hXinj]
  refine setIntegral_congr_fun hs fun ξ hξ ↦ ?_
  have hdet : (fderiv ℝ X ξ).det = (jacobianMatrix X ξ).det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin (d + 1)))
      (fderiv ℝ X ξ : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ)), hmat ξ]
  rw [smul_eq_mul, hdet]
  have hdφ := partialVec_comp (hφdiff ξ hξ) (hXdiff ξ hξ)
  have hpt := novelSqrtBVPLagrangian_eq_stdFTactionbacksqrt hG (hJ ξ hξ) hdφ (T := T) (V := V)
    (φ := φX (X ξ))
  calc
    |(jacobianMatrix X ξ).det| *
        (Real.sqrt (-G.det) * (-T) *
          Real.sqrt (1 - (1 / T) * (partialVec φX (X ξ) ⬝ᵥ (G⁻¹ *ᵥ partialVec φX (X ξ)) +
            V (φX (X ξ)))))
        = (-T) * Real.sqrt (1 - (1 / T) * (partialVec φX (X ξ) ⬝ᵥ
            (G⁻¹ *ᵥ partialVec φX (X ξ)) + V (φX (X ξ)))) *
          |(jacobianMatrix X ξ).det| * Real.sqrt (-G.det) := by ring
    _ = novelSqrtBVPLagrangian G T V (jacobianMatrix X ξ) (φX (X ξ))
          (partialVec (φX ∘ X) ξ) := hpt

/-- Specialization of `novelSqrtBVPAction_eq_stdFTactionbacksqrt` to a parameter hypercube `Icc a b`
(`novelSqrtBVPAction` matches the spacetime square-root action on `X '' Icc a b`). -/
theorem novelSqrtBVPAction_Icc_eq {d : ℕ}
    {G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hG : G.det < 0) (T : ℝ) (V : ℝ → ℝ)
    (a b : Fin (d + 1) → ℝ) {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    (hXinj : InjOn X (Icc a b)) (hXdiff : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ X ξ)
    (hJ : ∀ ξ ∈ Icc a b, IsUnit (jacobianMatrix X ξ).det)
    {φX : (Fin (d + 1) → ℝ) → ℝ} (hφdiff : ∀ ξ ∈ Icc a b, DifferentiableAt ℝ φX (X ξ)) :
    novelSqrtBVPAction G T V a b X (φX ∘ X) =
      ∫ Y in X '' Icc a b,
        Real.sqrt (-G.det) * (-T) *
          Real.sqrt (1 - (1 / T) * (partialVec φX Y ⬝ᵥ (G⁻¹ *ᵥ partialVec φX Y) + V (φX Y))) :=
  (novelSqrtBVPAction_eq_stdFTactionbacksqrt hG T V measurableSet_Icc hXinj hXdiff hJ
    hφdiff).symm

/-- Conjugate momentum matrix `∂E_BVP / ∂(∂_a X^μ)` at `ξ`. -/
noncomputable def bvpMomentumX {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun μ a ↦
    novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ) (Matrix.single μ a 1)

@[simp, grind =]
lemma bvpMomentumX_apply {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) (μ a : Fin (d + 1)) :
    bvpMomentumX G T V X φ ξ μ a =
      novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
        (Matrix.single μ a 1) := rfl

lemma bvpMomentumX_sum {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ)
    (H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) :
    ∑ μ : Fin (d + 1), ∑ a : Fin (d + 1), bvpMomentumX G T V X φ ξ μ a * H μ a =
      novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ) H := by
  have hH : H = ∑ μ : Fin (d + 1), ∑ a : Fin (d + 1), H μ a • Matrix.single μ a (1 : ℝ) := by
    ext i j
    simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; rw [ite_eq_right_iff.mpr (fun ⟨_, h2⟩ ↦ False.elim (hb h2)), mul_zero]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro r _ hr
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [ite_eq_right_iff.mpr (fun ⟨h1, _⟩ ↦ False.elim (hr h1)), mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  conv_rhs => rw [hH, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, bvpMomentumX_apply]

/-- Conjugate momentum covector `∂E_BVP / ∂(∂_a φ)` at `ξ`. -/
noncomputable def bvpMomentumφ {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  fun a ↦ novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ) (partialVec φ ξ) (Pi.single a 1)

@[simp, grind =]
lemma bvpMomentumφ_apply {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) (a : Fin (d + 1)) :
    bvpMomentumφ G T X φ ξ a =
      novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ) (partialVec φ ξ) (Pi.single a 1) := rfl

lemma bvpMomentumφ_dotProduct {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) (v : Fin (d + 1) → ℝ) :
    bvpMomentumφ G T X φ ξ ⬝ᵥ v =
      novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ) (partialVec φ ξ) v := by
  have hv : v = ∑ a : Fin (d + 1), v a • Pi.single a (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [dotProduct, map_smul, smul_eq_mul, bvpMomentumφ_apply]
  exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _

/-- Potential force density `∂E_BVP / ∂φ = (1 / 2) (V'(φ) / T) det g` at `ξ`. -/
noncomputable def bvpForceφ {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V' : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) : ℝ :=
  (1 / 2) * (V' (φ ξ) / T * (inducedMetric G (jacobianMatrix X ξ)).det)

@[simp, grind =]
lemma bvpForceφ_apply {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V' : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) :
    bvpForceφ G T V' X φ ξ =
      (1 / 2) * (V' (φ ξ) / T * (inducedMetric G (jacobianMatrix X ξ)).det) := rfl

/-- Euler–Lagrange residual `- ∂_a (∂E_BVP / ∂(∂_a X^μ))` for coordinate `X^μ` (`eq:varEeom`). -/
noncomputable def elOperatorX {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) : ℝ :=
  -∑ a : Fin (d + 1), fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ (Pi.single a 1)

lemma elOperatorX_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) (μ : Fin (d + 1)) :
    elOperatorX G T V X φ ξ μ =
      -∑ a : Fin (d + 1), fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ a) ξ (Pi.single a 1) :=
  rfl

/-- Euler–Lagrange residual `∂E_BVP / ∂φ - ∂_a (∂E_BVP / ∂(∂_a φ))` for field `φ` (`eq:varEeom`). -/
noncomputable def elOperatorφ {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V' : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) : ℝ :=
  bvpForceφ G T V' X φ ξ -
    ∑ a : Fin (d + 1), fderiv ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' a) ξ (Pi.single a 1)

lemma elOperatorφ_def {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) (V' : ℝ → ℝ) (X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (ξ : Fin (d + 1) → ℝ) :
    elOperatorφ G T V' X φ ξ = bvpForceφ G T V' X φ ξ -
      ∑ a : Fin (d + 1), fderiv ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' a) ξ (Pi.single a 1) := rfl

private lemma contDiffOn_fderiv_eval {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U)
    {m : ℕ∞} {n : WithTop ℕ∞} (hm : (m : WithTop ℕ∞) + 1 ≤ n) (hf : ContDiffOn ℝ n f U) (v : E) :
    ContDiffOn ℝ m (fun x ↦ fderiv ℝ f x v) U :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hU hm)

lemma contDiffOn_partialVec {d : ℕ} {u : (Fin (d + 1) → ℝ) → ℝ}
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U) {m : ℕ∞} {n : WithTop ℕ∞}
    (hm : (m : WithTop ℕ∞) + 1 ≤ n) (hu : ContDiffOn ℝ n u U) :
    ContDiffOn ℝ m (partialVec u) U :=
  contDiffOn_pi.mpr fun a ↦ contDiffOn_fderiv_eval hU hm hu (Pi.single a 1)

lemma contDiffOn_jacobianMatrix_entry {d : ℕ}
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    {m : ℕ∞} {n : WithTop ℕ∞} (hm : (m : WithTop ℕ∞) + 1 ≤ n)
    (hX : ContDiffOn ℝ n X U) (μ a : Fin (d + 1)) :
    ContDiffOn ℝ m (fun ξ ↦ jacobianMatrix X ξ μ a) U :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ).contDiff.comp_contDiffOn
    (contDiffOn_fderiv_eval hU hm hX (Pi.single a 1))

private lemma contDiffOn_inducedMetric_entry {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set E} {m : ℕ∞}
    (hJ : ∀ μ a, ContDiffOn ℝ m (fun x ↦ J x μ a) U) (a b : Fin (d + 1)) :
    ContDiffOn ℝ m (fun x ↦ inducedMetric G (J x) a b) U := by
  simp only [inducedMetric_apply]
  exact ContDiffOn.sum fun μ _ ↦ ContDiffOn.sum fun ν _ ↦
    (contDiffOn_const.mul (hJ μ a)).mul (hJ ν b)

private lemma contDiffOn_matrix_det_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E → Matrix ι ι ℝ} {U : Set E} {m : ℕ∞}
    (hA : ∀ i j, ContDiffOn ℝ m (fun x ↦ A x i j) U) :
    ContDiffOn ℝ m (fun x ↦ (A x).det) U := by
  classical
  simp only [Matrix.det_apply]
  refine ContDiffOn.sum fun σ _ ↦ ?_
  refine ((contDiffOn_prod (t := Finset.univ) fun i _ ↦ hA (σ i) i).const_smul
    ((Equiv.Perm.sign σ : ℤ) : ℝ)).congr fun x _ ↦ ?_
  simp [Units.smul_def, smul_eq_mul]

private lemma contDiffOn_matrix_adjugate_entry {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set E} {m : ℕ∞}
    (hA : ∀ i j, ContDiffOn ℝ m (fun x ↦ A x i j) U) (i j : Fin (d + 1)) :
    ContDiffOn ℝ m (fun x ↦ (A x).adjugate i j) U := by
  simp_rw [Matrix.adjugate_apply]
  refine contDiffOn_matrix_det_entry (A := fun x ↦ (A x).updateRow j (Pi.single i 1)) fun r c ↦ ?_
  have hrw : (fun x ↦ (A x).updateRow j (Pi.single i (1 : ℝ)) r c) =
      fun x ↦ if r = j then (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) c : ℝ) else A x r c :=
    funext fun x ↦ by simp [Matrix.updateRow_apply]
  rw [hrw]
  by_cases h : r = j
  · simp only [h, ↓reduceIte]; exact contDiffOn_const
  · simp only [h, ↓reduceIte]; exact hA r c

private lemma continuousOn_inducedMetric_entry {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    {E : Type*} [TopologicalSpace E] {J : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set E}
    (hJ : ∀ μ a, ContinuousOn (fun x ↦ J x μ a) U) (a b : Fin (d + 1)) :
    ContinuousOn (fun x ↦ inducedMetric G (J x) a b) U := by
  simp only [inducedMetric_apply]
  exact continuousOn_finsetSum _ fun μ _ ↦ continuousOn_finsetSum _ fun ν _ ↦
    (continuousOn_const.mul (hJ μ a)).mul (hJ ν b)

private lemma continuousOn_matrix_det_entry {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace E] {A : E → Matrix ι ι ℝ} {U : Set E}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U) :
    ContinuousOn (fun x ↦ (A x).det) U := by
  classical
  simp only [Matrix.det_apply]
  exact continuousOn_finsetSum _ fun σ _ ↦
    (continuousOn_finsetProd _ fun i _ ↦ hA (σ i) i).const_smul (Equiv.Perm.sign σ : ℤ)

private lemma continuousOn_matrix_adjugate_entry {d : ℕ} {E : Type*} [TopologicalSpace E]
    {A : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {U : Set E}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U) (i j : Fin (d + 1)) :
    ContinuousOn (fun x ↦ (A x).adjugate i j) U := by
  simp_rw [Matrix.adjugate_apply]
  refine continuousOn_matrix_det_entry
    (A := fun x ↦ (A x).updateRow j (Pi.single i 1)) fun r c ↦ ?_
  have hrw : (fun x ↦ (A x).updateRow j (Pi.single i (1 : ℝ)) r c) =
      fun x ↦ if r = j then (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) c : ℝ) else A x r c :=
    funext fun x ↦ by simp [Matrix.updateRow_apply]
  rw [hrw]
  by_cases h : r = j
  · simp only [h, ↓reduceIte]; exact continuousOn_const
  · simp only [h, ↓reduceIte]; exact hA r c

private lemma continuousOn_novelSquaredBVPJDeriv {d : ℕ} {E : Type*} [TopologicalSpace E]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    {J H : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {φ : E → ℝ} {dφ : E → Fin (d + 1) → ℝ}
    {U : Set E} (hJ : ∀ μ a, ContinuousOn (fun x ↦ J x μ a) U)
    (hH : ∀ μ a, ContinuousOn (fun x ↦ H x μ a) U) (hφ : ContinuousOn φ U)
    (hdφ : ∀ a, ContinuousOn (fun x ↦ dφ x a) U) :
    ContinuousOn (fun x ↦ novelSquaredBVPJDeriv G T V (J x) (φ x) (dφ x) (H x)) U := by
  have hg := continuousOn_inducedMetric_entry G hJ
  have hadj1 := continuousOn_matrix_adjugate_entry hg
  have hgad : ∀ i j, ContinuousOn
      (fun x ↦ (inducedMetric G (J x) + Matrix.vecMulVec (dφ x) (dφ x)) i j) U := fun i j ↦
    (hg i j).add ((hdφ i).mul (hdφ j))
  have hadj2 := continuousOn_matrix_adjugate_entry hgad
  have hpert : ∀ k l, ContinuousOn
      (fun x ↦ ((H x)ᵀ * G * J x + (J x)ᵀ * G * H x) k l) U := fun k l ↦ by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (continuousOn_finsetSum _ fun m _ ↦ (continuousOn_finsetSum _ fun r _ ↦
      (hH r k).mul continuousOn_const).mul (hJ m l)).add (continuousOn_finsetSum _ fun m _ ↦
      (continuousOn_finsetSum _ fun r _ ↦ (hJ r k).mul continuousOn_const).mul (hH m l))
  refine ContinuousOn.congr (f := fun x ↦ (1 / 2) * (((V (φ x) / T - 1) - 1 / T) *
      ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), (inducedMetric G (J x)).adjugate i k *
        ((H x)ᵀ * G * J x + (J x)ᵀ * G * H x) k i +
      (1 / T) * ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
        (inducedMetric G (J x) + Matrix.vecMulVec (dφ x) (dφ x)).adjugate i k *
        ((H x)ᵀ * G * J x + (J x)ᵀ * G * H x) k i)) ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.add
      (((((hV.comp_continuousOn hφ).div_const T).sub continuousOn_const).sub
        continuousOn_const).mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun k _ ↦ (hadj1 i k).mul (hpert k i)))
      (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦
        continuousOn_finsetSum _ fun k _ ↦ (hadj2 i k).mul (hpert k i))))
  · intro x _
    exact (novelSquaredBVPJDeriv_apply G T V (J x) (φ x) (dφ x) (H x)).trans
      (by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply])

private lemma continuousOn_novelSquaredBVPdφDeriv {d : ℕ} {E : Type*} [TopologicalSpace E]
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ)
    {J : E → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {dφ δ : E → Fin (d + 1) → ℝ}
    {U : Set E} (hJ : ∀ μ a, ContinuousOn (fun x ↦ J x μ a) U)
    (hdφ : ∀ a, ContinuousOn (fun x ↦ dφ x a) U)
    (hδ : ∀ a, ContinuousOn (fun x ↦ δ x a) U) :
    ContinuousOn (fun x ↦ novelSquaredBVPdφDeriv G T (J x) (dφ x) (δ x)) U := by
  have hadj := continuousOn_matrix_adjugate_entry (continuousOn_inducedMetric_entry G hJ)
  refine ContinuousOn.congr (f := fun x ↦ (1 / 2) * (1 / T) *
      (∑ i : Fin (d + 1), δ x i * ∑ j : Fin (d + 1), (inducedMetric G (J x)).adjugate i j * dφ x j +
       ∑ i : Fin (d + 1), dφ x i * ∑ j : Fin (d + 1), (inducedMetric G (J x)).adjugate i j * δ x j))
      ?_ ?_
  · refine continuousOn_const.mul ((continuousOn_finsetSum _ fun i _ ↦
      (hδ i).mul (continuousOn_finsetSum _ fun j _ ↦ (hadj i j).mul (hdφ j))).add
      (continuousOn_finsetSum _ fun i _ ↦
        (hdφ i).mul (continuousOn_finsetSum _ fun j _ ↦ (hadj i j).mul (hδ j))))
  · intro x _
    simp [novelSquaredBVPdφDeriv_apply, dotProduct, Matrix.mulVec]

lemma contDiffOn_bvpMomentumX_entry {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) {V : ℝ → ℝ} {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)}
    {φ : (Fin (d + 1) → ℝ) → ℝ} {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    (hV : ContDiff ℝ 1 V) (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U)
    (μ a : Fin (d + 1)) :
    ContDiffOn ℝ 1 (fun ξ ↦ bvpMomentumX G T V X φ ξ μ a) U := by
  have hJ : ∀ r c, ContDiffOn ℝ 1 (fun ξ ↦ jacobianMatrix X ξ r c) U :=
    contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX
  have hdφ : ContDiffOn ℝ 1 (partialVec φ) U := contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  have hVφ : ContDiffOn ℝ 1 (fun ξ ↦ V (φ ξ)) U := hV.comp_contDiffOn (hφ.of_le (by decide))
  have hg := contDiffOn_inducedMetric_entry G hJ
  have hadj1 := contDiffOn_matrix_adjugate_entry hg
  have hadj2 := contDiffOn_matrix_adjugate_entry fun i j ↦
    (hg i j).add ((contDiffOn_pi.mp hdφ i).mul (contDiffOn_pi.mp hdφ j))
  have hpert : ∀ k l, ContDiffOn ℝ 1 (fun ξ ↦
      ((Matrix.single μ a (1 : ℝ))ᵀ * G * jacobianMatrix X ξ +
        (jacobianMatrix X ξ)ᵀ * G * Matrix.single μ a (1 : ℝ)) k l) U := fun k l ↦ by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (ContDiffOn.sum fun m _ ↦ contDiffOn_const.mul (hJ m l)).add
      (ContDiffOn.sum fun m _ ↦ (ContDiffOn.sum fun r _ ↦
        (hJ r k).mul contDiffOn_const).mul contDiffOn_const)
  refine ContDiffOn.congr (f := fun ξ ↦ (1 / 2) * (((V (φ ξ) / T - 1) - 1 / T) *
      ∑ i : Fin (d + 1), ∑ k : Fin (d + 1), (inducedMetric G (jacobianMatrix X ξ)).adjugate i k *
        ((Matrix.single μ a (1 : ℝ))ᵀ * G * jacobianMatrix X ξ +
          (jacobianMatrix X ξ)ᵀ * G * Matrix.single μ a (1 : ℝ)) k i +
      (1 / T) * ∑ i : Fin (d + 1), ∑ k : Fin (d + 1),
        (inducedMetric G (jacobianMatrix X ξ) +
          Matrix.vecMulVec (partialVec φ ξ) (partialVec φ ξ)).adjugate i k *
        ((Matrix.single μ a (1 : ℝ))ᵀ * G * jacobianMatrix X ξ +
          (jacobianMatrix X ξ)ᵀ * G * Matrix.single μ a (1 : ℝ)) k i)) ?_ ?_
  · refine contDiffOn_const.mul (ContDiffOn.add
      (((((hVφ.div_const T).sub contDiffOn_const).sub contDiffOn_const).mul
        (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun k _ ↦
          (hadj1 i k).mul (hpert k i))))
      (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun k _ ↦
        (hadj2 i k).mul (hpert k i))))
  · intro ξ _
    exact (bvpMomentumX_apply G T V X φ ξ μ a ▸
      novelSquaredBVPJDeriv_apply G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
        (Matrix.single μ a 1)).trans
      (by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply])

lemma contDiffOn_bvpMomentumφ_entry {d : ℕ} (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (T : ℝ) {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {φ : (Fin (d + 1) → ℝ) → ℝ}
    {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U)
    (hφ : ContDiffOn ℝ 2 φ U) (a : Fin (d + 1)) :
    ContDiffOn ℝ 1 (fun ξ ↦ bvpMomentumφ G T X φ ξ a) U := by
  have hadj := contDiffOn_matrix_adjugate_entry (contDiffOn_inducedMetric_entry G
    (contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX))
  have hdφ : ContDiffOn ℝ 1 (partialVec φ) U := contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  refine ContDiffOn.congr (f := fun ξ ↦ (1 / 2) * (1 / T) *
      (∑ i : Fin (d + 1), (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) i : ℝ) *
          ∑ j : Fin (d + 1),
            (inducedMetric G (jacobianMatrix X ξ)).adjugate i j * partialVec φ ξ j +
        ∑ i : Fin (d + 1), partialVec φ ξ i *
          ∑ j : Fin (d + 1), (inducedMetric G (jacobianMatrix X ξ)).adjugate i j *
            (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) j : ℝ))) ?_ ?_
  · refine contDiffOn_const.mul ((ContDiffOn.sum fun i _ ↦
      (contDiffOn_const (c := (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) i : ℝ))).mul
        (ContDiffOn.sum fun j _ ↦ (hadj i j).mul (contDiffOn_pi.mp hdφ j))).add
      (ContDiffOn.sum fun i _ ↦ (contDiffOn_pi.mp hdφ i).mul
        (ContDiffOn.sum fun j _ ↦ (hadj i j).mul
          (contDiffOn_const (c := (Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) j : ℝ))))))
  · intro ξ _
    simp [bvpMomentumφ_apply, dotProduct, Matrix.mulVec]

lemma hasDerivAt_setIntegral_Icc_of_continuousOn {n : ℕ}
    {a b : Fin n → ℝ} {t₀ : ℝ} {u : Set ℝ} (hu : IsOpen u) (ht₀ : t₀ ∈ u)
    {F F' : ℝ → (Fin n → ℝ) → ℝ}
    (hFc : ContinuousOn F.uncurry (u ×ˢ Icc a b))
    (hF'c : ContinuousOn F'.uncurry (u ×ˢ Icc a b))
    (hderiv : ∀ t ∈ u, ∀ x ∈ Icc a b, HasDerivAt (F · x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in Icc a b, F t x) (∫ x in Icc a b, F' t₀ x) t₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu t₀ ht₀
  have hcb_sub : Metric.closedBall t₀ (r / 2) ⊆ u :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hcompact : IsCompact (Metric.closedBall t₀ (r / 2) ×ˢ Icc a b) :=
    (isCompact_closedBall t₀ (r / 2)).prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image (hF'c.mono (prod_mono_left hcb_sub)).norm
  have hIcc_ne_top : volume (Icc a b) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hs_nhds : Metric.closedBall t₀ (r / 2) ∈ 𝓝 t₀ :=
    Metric.closedBall_mem_nhds t₀ (half_pos hr)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    (eventually_of_mem (hu.mem_nhds ht₀) fun t ht ↦
      (hFc.uncurry_left t ht).aestronglyMeasurable_of_subset_isCompact isCompact_Icc
        measurableSet_Icc Subset.rfl)
    ((hFc.uncurry_left t₀ ht₀).integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl hIcc_ne_top)
    ((hF'c.uncurry_left t₀ ht₀).aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx t ht ↦
      hB ⟨(t, x), ⟨ht, hx⟩, rfl⟩)
    (integrableOn_const hIcc_ne_top)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx t ht ↦
      hderiv t (hcb_sub ht) x hx)).2

private lemma Ioo_pi_subset_Icc {n : ℕ} (a b : Fin n → ℝ) :
    (pi Set.univ fun i ↦ Ioo (a i) (b i)) ⊆ Icc a b :=
  fun _ hx ↦ ⟨fun i ↦ (hx i (mem_univ i)).1.le, fun i ↦ (hx i (mem_univ i)).2.le⟩

/-- Exact `(d+1)`-dimensional first variation of `novelSquaredBVPAction` on the hypercube
`Icc a b`, decomposed via `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` into
bulk Euler–Lagrange residuals and `TauCeti.boxBoundarySum` boundary fluxes (`eq:varEeom`–
`eq:varEbnd2`). -/
theorem hasDerivAt_novelSquaredBVPAction {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V V' : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hVV' : ∀ y, HasDerivAt V (V' y) y)
    {a b : Fin (d + 1) → ℝ} (hle : a ≤ b) {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    (hsub : Icc a b ⊆ U)
    {X δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {φ δφ : (Fin (d + 1) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U)
    (hδX : ContDiffOn ℝ 1 δX U) (hδφ : ContDiffOn ℝ 1 δφ U) :
    HasDerivAt
      (fun ε : ℝ ↦
        novelSquaredBVPAction G T V a b (fun ξ ↦ X ξ + ε • δX ξ) (fun ξ ↦ φ ξ + ε • δφ ξ))
      ((∫ ξ in Icc a b,
          (∑ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ * δX ξ μ +
            elOperatorφ G T V' X φ ξ * δφ ξ)) +
        TauCeti.boxBoundarySum a b
          (fun n ξ ↦ ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ξ μ n * δX ξ μ) +
        TauCeti.boxBoundarySum a b (fun n ξ ↦ bvpMomentumφ G T X φ ξ n * δφ ξ))
      0 := by
  have hX1 : ContDiffOn ℝ 1 X U := hX.of_le (by decide)
  have hφ1 : ContDiffOn ℝ 1 φ U := hφ.of_le (by decide)
  have hJ_cont : ∀ μ c, ContDiffOn ℝ 1 (fun ξ ↦ jacobianMatrix X ξ μ c) U :=
    contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX
  have hδJ_cont : ∀ μ c, ContDiffOn ℝ 0 (fun ξ ↦ jacobianMatrix δX ξ μ c) U :=
    contDiffOn_jacobianMatrix_entry hU (m := 0) (by norm_num) hδX
  have hdφ_cont : ContDiffOn ℝ 1 (partialVec φ) U :=
    contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  have hδdφ_cont : ContDiffOn ℝ 0 (partialVec δφ) U :=
    contDiffOn_partialVec hU (m := 0) (by norm_num) hδφ
  let F : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ε ξ ↦
    novelSquaredBVPLagrangian G T V
      (jacobianMatrix X ξ + ε • jacobianMatrix δX ξ) (φ ξ + ε • δφ ξ)
      (partialVec φ ξ + ε • partialVec δφ ξ)
  let F' : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ε ξ ↦
    novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ + ε • jacobianMatrix δX ξ) (φ ξ + ε • δφ ξ)
        (partialVec φ ξ + ε • partialVec δφ ξ) (jacobianMatrix δX ξ) +
      (1 / 2 * (V' (φ ξ + ε • δφ ξ) / T *
          (inducedMetric G (jacobianMatrix X ξ + ε • jacobianMatrix δX ξ)).det)) * δφ ξ +
      novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ + ε • jacobianMatrix δX ξ)
        (partialVec φ ξ + ε • partialVec δφ ξ) (partialVec δφ ξ)
  have hact_eq : (fun ε ↦ novelSquaredBVPAction G T V a b (fun ξ ↦ X ξ + ε • δX ξ)
      (fun ξ ↦ φ ξ + ε • δφ ξ)) = fun ε ↦ ∫ ξ in Icc a b, F ε ξ := by
    ext ε
    refine setIntegral_congr_fun measurableSet_Icc fun ξ hξ ↦ ?_
    have hξU := hsub hξ
    have hdX := (hX1.differentiableOn one_ne_zero ξ hξU).differentiableAt (hU.mem_nhds hξU)
    have hdδX := (hδX.differentiableOn one_ne_zero ξ hξU).differentiableAt (hU.mem_nhds hξU)
    have hdφ := (hφ1.differentiableOn one_ne_zero ξ hξU).differentiableAt (hU.mem_nhds hξU)
    have hdδφ := (hδφ.differentiableOn one_ne_zero ξ hξU).differentiableAt (hU.mem_nhds hξU)
    change novelSquaredBVPLagrangian G T V (jacobianMatrix (X + ε • δX) ξ) ((φ + ε • δφ) ξ)
        (partialVec (φ + ε • δφ) ξ) = F ε ξ
    rw [jacobianMatrix_add hdX (hdδX.const_smul ε), jacobianMatrix_smul ε hdδX,
      partialVec_add hdφ (hdδφ.const_smul ε), partialVec_smul ε hdδφ]
    rfl
  let hsnd : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ p.2) (univ ×ˢ Icc a b) :=
    continuousOn_snd
  have hmaps : MapsTo (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ p.2) (univ ×ˢ Icc a b) U :=
    fun _ hp ↦ hsub hp.2
  have hJε : ∀ μ c, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
      (jacobianMatrix X p.2 + p.1 • jacobianMatrix δX p.2) μ c) (univ ×ˢ Icc a b) := fun μ c ↦
    ((hJ_cont μ c).continuousOn.comp hsnd hmaps).add
      (continuousOn_fst.smul ((hδJ_cont μ c).continuousOn.comp hsnd hmaps))
  have hδJc : ∀ μ c, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ jacobianMatrix δX p.2 μ c)
      (univ ×ˢ Icc a b) := fun μ c ↦ (hδJ_cont μ c).continuousOn.comp hsnd hmaps
  have hφε : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ φ p.2 + p.1 • δφ p.2)
      (univ ×ˢ Icc a b) :=
    (hφ1.continuousOn.comp hsnd hmaps).add
      (continuousOn_fst.smul (hδφ.continuousOn.comp hsnd hmaps))
  have hdφε : ∀ c, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
      (partialVec φ p.2 + p.1 • partialVec δφ p.2) c) (univ ×ˢ Icc a b) := fun c ↦
    ((continuousOn_pi.mp hdφ_cont.continuousOn c).comp hsnd hmaps).add
      (continuousOn_fst.smul ((continuousOn_pi.mp hδdφ_cont.continuousOn c).comp hsnd hmaps))
  have hδdφc : ∀ c, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ partialVec δφ p.2 c)
      (univ ×ˢ Icc a b) := fun c ↦
    (continuousOn_pi.mp hδdφ_cont.continuousOn c).comp hsnd hmaps
  have hgε := continuousOn_inducedMetric_entry G hJε
  have hdetε := continuousOn_matrix_det_entry hgε
  have hadjε := continuousOn_matrix_adjugate_entry hgε
  have hFc : ContinuousOn F.uncurry ((univ : Set ℝ) ×ˢ Icc a b) := by
    refine continuousOn_const.mul
      (((((hV.continuous.comp_continuousOn hφε).div_const T).sub continuousOn_const).mul
        hdetε).add (continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun i _ ↦
        (hdφε i).mul (continuousOn_finsetSum Finset.univ fun j _ ↦ (hadjε i j).mul (hdφε j)))))
  have hV'c : Continuous V' := Continuous.congr (hV.continuous_deriv le_rfl) fun y ↦ (hVV' y).deriv
  have hF'c : ContinuousOn F'.uncurry ((univ : Set ℝ) ×ˢ Icc a b) :=
    ((continuousOn_novelSquaredBVPJDeriv G T hV.continuous hJε hδJc hφε hdφε).add
      ((continuousOn_const.mul (((hV'c.comp_continuousOn hφε).div_const T).mul hdetε)).mul
        (hδφ.continuousOn.comp hsnd hmaps))).add
      (continuousOn_novelSquaredBVPdφDeriv G T hJε hdφε hδdφc)
  have hderiv : ∀ ε ∈ (univ : Set ℝ), ∀ ξ ∈ Icc a b, HasDerivAt (F · ξ) (F' ε ξ) ε := by
    intro ε _ ξ _
    let γ : ℝ → (Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ × ℝ) × (Fin (d + 1) → ℝ) := fun r ↦
      ((jacobianMatrix X ξ + r • jacobianMatrix δX ξ, φ ξ + r • δφ ξ),
        partialVec φ ξ + r • partialVec δφ ξ)
    have hγ : HasDerivAt γ ((jacobianMatrix δX ξ, δφ ξ), partialVec δφ ξ) ε := by
      have h1 : HasDerivAt (fun r : ℝ ↦ jacobianMatrix X ξ + r • jacobianMatrix δX ξ)
          (jacobianMatrix δX ξ) ε :=
        ((hasDerivAt_const ε (jacobianMatrix X ξ)).add
          ((hasDerivAt_id ε).smul_const (jacobianMatrix δX ξ))).congr_deriv (by simp)
      have h2 : HasDerivAt (fun r : ℝ ↦ φ ξ + r • δφ ξ) (δφ ξ) ε :=
        ((hasDerivAt_const ε (φ ξ)).add
          ((hasDerivAt_id ε).smul_const (δφ ξ))).congr_deriv (by simp)
      have h3 : HasDerivAt (fun r : ℝ ↦ partialVec φ ξ + r • partialVec δφ ξ)
          (partialVec δφ ξ) ε :=
        ((hasDerivAt_const ε (partialVec φ ξ)).add
          ((hasDerivAt_id ε).smul_const (partialVec δφ ξ))).congr_deriv (by simp)
      exact (h1.prodMk h2).prodMk h3
    have hL := hasFDerivAt_novelSquaredBVPLagrangian_full G T
      (jacobianMatrix X ξ + ε • jacobianMatrix δX ξ) (φ ξ + ε • δφ ξ)
      (partialVec φ ξ + ε • partialVec δφ ξ) (hVV' (φ ξ + ε • δφ ξ))
    exact (hL.comp_hasDerivAt ε hγ).congr_deriv rfl
  have hdiff_int := hasDerivAt_setIntegral_Icc_of_continuousOn isOpen_univ (mem_univ (0 : ℝ))
    hFc hF'c hderiv
  rw [hact_eq]
  refine hdiff_int.congr_deriv ?_
  have hMomX : ∀ μ c, ContDiffOn ℝ 1 (fun ξ ↦ bvpMomentumX G T V X φ ξ μ c) U :=
    contDiffOn_bvpMomentumX_entry G T hU hV hX hφ
  have hMomφ : ∀ c, ContDiffOn ℝ 1 (fun ξ ↦ bvpMomentumφ G T X φ ξ c) U :=
    contDiffOn_bvpMomentumφ_entry G T hU hX hφ
  let FX : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun n ξ ↦
    ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ξ μ n * δX ξ μ
  let FX' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun n ξ ↦
    ∑ μ : Fin (d + 1),
      (δX ξ μ • fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ n) ξ +
        bvpMomentumX G T V X φ ξ μ n • fderiv ℝ (fun ξ' ↦ δX ξ' μ) ξ)
  have hFX_cont : ∀ n, ContinuousOn (FX n) (Icc a b) := fun n ↦
    continuousOn_finsetSum _ fun μ _ ↦
      ((hMomX μ n).continuousOn.mono hsub).mul
        ((continuousOn_pi.mp hδX.continuousOn μ).mono hsub)
  have hFX_deriv : ∀ ξ ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)) \ ∅, ∀ n,
      HasFDerivAt (FX n) (FX' n ξ) ξ := fun ξ hξ n ↦ by
    have hξU : ξ ∈ U := hsub (Ioo_pi_subset_Icc a b hξ.1)
    have hU_nhds := hU.mem_nhds hξU
    refine HasFDerivAt.fun_sum fun μ _ ↦ ?_
    have hm1 : DifferentiableAt ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ n) ξ :=
      ((hMomX μ n).differentiableOn one_ne_zero ξ hξU).differentiableAt hU_nhds
    have hm2 : DifferentiableAt ℝ (fun ξ' ↦ δX ξ' μ) ξ :=
      ((contDiffOn_pi.mp hδX μ).differentiableOn one_ne_zero ξ hξU).differentiableAt hU_nhds
    exact (hm1.hasFDerivAt.mul hm2.hasFDerivAt).congr_fderiv (add_comm _ _)
  have hFX_div_cont : ContinuousOn (fun ξ ↦ ∑ n, FX' n ξ (Pi.single n 1)) (Icc a b) := by
    simp_rw [FX', FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, _root_.smul_apply]
    refine continuousOn_finsetSum _ fun n _ ↦ continuousOn_finsetSum _ fun μ _ ↦ ?_
    have hd1 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (hMomX μ n)
      (Pi.single n 1)).continuousOn.mono hsub
    have hd2 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (contDiffOn_pi.mp hδX μ)
      (Pi.single n 1)).continuousOn.mono hsub
    exact (((continuousOn_pi.mp hδX.continuousOn μ).mono hsub).mul hd1).add
      (((hMomX μ n).continuousOn.mono hsub).mul hd2)
  have hFX_int : IntegrableOn (fun ξ ↦ ∑ n, FX' n ξ (Pi.single n 1)) (Icc a b) volume :=
    hFX_div_cont.integrableOn_Icc
  have hdivX := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle FX FX' ∅
    countable_empty hFX_cont hFX_deriv hFX_int
  let Fφ : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun n ξ ↦
    bvpMomentumφ G T X φ ξ n * δφ ξ
  let Fφ' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun n ξ ↦
    δφ ξ • fderiv ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' n) ξ +
      bvpMomentumφ G T X φ ξ n • fderiv ℝ δφ ξ
  have hFφ_cont : ∀ n, ContinuousOn (Fφ n) (Icc a b) := fun n ↦
    ((hMomφ n).continuousOn.mono hsub).mul (hδφ.continuousOn.mono hsub)
  have hFφ_deriv : ∀ ξ ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)) \ ∅, ∀ n,
      HasFDerivAt (Fφ n) (Fφ' n ξ) ξ := fun ξ hξ n ↦ by
    have hξU : ξ ∈ U := hsub (Ioo_pi_subset_Icc a b hξ.1)
    have hU_nhds := hU.mem_nhds hξU
    have hm1 : DifferentiableAt ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' n) ξ :=
      ((hMomφ n).differentiableOn one_ne_zero ξ hξU).differentiableAt hU_nhds
    have hm2 : DifferentiableAt ℝ δφ ξ :=
      (hδφ.differentiableOn one_ne_zero ξ hξU).differentiableAt hU_nhds
    exact (hm1.hasFDerivAt.mul hm2.hasFDerivAt).congr_fderiv (add_comm _ _)
  have hFφ_div_cont : ContinuousOn (fun ξ ↦ ∑ n, Fφ' n ξ (Pi.single n 1)) (Icc a b) := by
    simp_rw [Fφ', _root_.add_apply, _root_.smul_apply]
    refine continuousOn_finsetSum _ fun n _ ↦ ?_
    have hd1 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (hMomφ n)
      (Pi.single n 1)).continuousOn.mono hsub
    have hd2 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) hδφ
      (Pi.single n 1)).continuousOn.mono hsub
    exact ((hδφ.continuousOn.mono hsub).mul hd1).add (((hMomφ n).continuousOn.mono hsub).mul hd2)
  have hFφ_int : IntegrableOn (fun ξ ↦ ∑ n, Fφ' n ξ (Pi.single n 1)) (Icc a b) volume :=
    hFφ_div_cont.integrableOn_Icc
  have hdivφ := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle Fφ Fφ' ∅
    countable_empty hFφ_cont hFφ_deriv hFφ_int
  have hbulk_eq : ∫ ξ in Icc a b, F' 0 ξ =
      (∫ ξ in Icc a b,
          (∑ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ * δX ξ μ +
            elOperatorφ G T V' X φ ξ * δφ ξ)) +
        (∫ ξ in Icc a b, ∑ n, FX' n ξ (Pi.single n 1)) +
        (∫ ξ in Icc a b, ∑ n, Fφ' n ξ (Pi.single n 1)) := by
    have hpt : ∀ ξ ∈ Icc a b, F' 0 ξ =
        (∑ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ * δX ξ μ +
          elOperatorφ G T V' X φ ξ * δφ ξ) +
          (∑ n, FX' n ξ (Pi.single n 1) + ∑ n, Fφ' n ξ (Pi.single n 1)) := fun ξ hξ ↦ by
      have hξU := hsub hξ
      have hdδX := ((hδX.differentiableOn one_ne_zero ξ hξU).differentiableAt (hU.mem_nhds hξU))
      have hJalg : novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
          (jacobianMatrix δX ξ) = ∑ μ : Fin (d + 1), ∑ c : Fin (d + 1),
            bvpMomentumX G T V X φ ξ μ c * fderiv ℝ (fun ξ' ↦ δX ξ' μ) ξ (Pi.single c 1) := by
        rw [← bvpMomentumX_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
        let pμ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) μ
        have hcomp : fderiv ℝ (pμ ∘ δX) ξ = pμ.comp (fderiv ℝ δX ξ) :=
          (pμ.hasFDerivAt.comp ξ hdδX.hasFDerivAt).fderiv
        change _ * jacobianMatrix δX ξ μ n = _ * fderiv ℝ (pμ ∘ δX) ξ (Pi.single n 1)
        simp [jacobianMatrix_apply, hcomp, pμ]
      have hdφalg : novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ) (partialVec φ ξ)
          (partialVec δφ ξ) = ∑ n : Fin (d + 1),
            bvpMomentumφ G T X φ ξ n * fderiv ℝ δφ ξ (Pi.single n 1) := by
        rw [← bvpMomentumφ_dotProduct]; rfl
      dsimp only [F', FX', Fφ']
      have hF0 : F' 0 ξ =
          novelSquaredBVPJDeriv G T V (jacobianMatrix X ξ) (φ ξ) (partialVec φ ξ)
            (jacobianMatrix δX ξ) +
          bvpForceφ G T V' X φ ξ * δφ ξ +
          novelSquaredBVPdφDeriv G T (jacobianMatrix X ξ) (partialVec φ ξ) (partialVec δφ ξ) := by
        dsimp only [F', bvpForceφ]; simp only [zero_smul, add_zero]
      have hFX_eval : ∑ n : Fin (d + 1), FX' n ξ (Pi.single n 1) =
          (∑ μ : Fin (d + 1), ∑ n : Fin (d + 1),
            δX ξ μ * fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ n) ξ (Pi.single n 1)) +
          (∑ μ : Fin (d + 1), ∑ n : Fin (d + 1),
            bvpMomentumX G T V X φ ξ μ n * fderiv ℝ (fun ξ' ↦ δX ξ' μ) ξ (Pi.single n 1)) := by
        dsimp only [FX']
        simp_rw [FunLike.coe_sum, Finset.sum_apply, _root_.add_apply, _root_.smul_apply,
          smul_eq_mul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
      have hFφ_eval : ∑ n : Fin (d + 1), Fφ' n ξ (Pi.single n 1) =
          (∑ n : Fin (d + 1),
            δφ ξ * fderiv ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' n) ξ (Pi.single n 1)) +
          (∑ n : Fin (d + 1), bvpMomentumφ G T X φ ξ n * fderiv ℝ δφ ξ (Pi.single n 1)) := by
        dsimp only [Fφ']
        simp_rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
      have helX_eval : ∑ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ * δX ξ μ =
          -∑ μ : Fin (d + 1), ∑ n : Fin (d + 1),
            δX ξ μ * fderiv ℝ (fun ξ' ↦ bvpMomentumX G T V X φ ξ' μ n) ξ (Pi.single n 1) := by
        simp_rw [elOperatorX_def, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      have helφ_eval : elOperatorφ G T V' X φ ξ * δφ ξ =
          bvpForceφ G T V' X φ ξ * δφ ξ -
          ∑ n : Fin (d + 1),
            δφ ξ * fderiv ℝ (fun ξ' ↦ bvpMomentumφ G T X φ ξ' n) ξ (Pi.single n 1) := by
        rw [elOperatorφ_def, sub_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change F' 0 ξ =
        (∑ μ, elOperatorX G T V X φ ξ μ * δX ξ μ + elOperatorφ G T V' X φ ξ * δφ ξ) +
        (∑ n, FX' n ξ (Pi.single n 1) + ∑ n, Fφ' n ξ (Pi.single n 1))
      rw [hF0, hJalg, hdφalg, hFX_eval, hFφ_eval, helX_eval, helφ_eval]
      ring
    have hF'0_int : IntegrableOn (F' 0) (Icc a b) volume :=
      (hF'c.uncurry_left 0 (mem_univ _)).integrableOn_Icc
    have hsum_int : IntegrableOn
        (fun ξ ↦ ∑ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ * δX ξ μ +
          elOperatorφ G T V' X φ ξ * δφ ξ) (Icc a b) volume := by
      refine (hF'0_int.sub (hFX_int.add hFφ_int)).congr ?_
      exact ae_restrict_of_forall_mem measurableSet_Icc fun ξ hξ ↦ by
        dsimp only [Pi.sub_apply, Pi.add_apply]; linarith [hpt ξ hξ]
    have hFXφ_int : IntegrableOn
        (fun ξ ↦ ∑ n, FX' n ξ (Pi.single n 1) + ∑ n, Fφ' n ξ (Pi.single n 1))
        (Icc a b) volume := hFX_int.add hFφ_int
    rw [setIntegral_congr_fun measurableSet_Icc hpt, integral_add hsum_int hFXφ_int,
      integral_add hFX_int hFφ_int, ← add_assoc]
  rw [hbulk_eq, hdivX, hdivφ, TauCeti.boxBoundarySum_def, TauCeti.boxBoundarySum_def]

private lemma not_pos_of_integral_mul_bump_eq_zero {d : ℕ} {a b : Fin (d + 1) → ℝ}
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b))
    (hvan : ∀ η : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 η →
      (∀ x, x ∉ (pi Set.univ fun i ↦ Ioo (a i) (b i)) → η x = 0) →
      ∫ x in Icc a b, f x * η x = 0)
    {y : Fin (d + 1) → ℝ} (hy : y ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)))
    (hpos : 0 < f y) : False := by
  have hIoo_mem : (pi Set.univ fun i ↦ Ioo (a i) (b i)) ∈ 𝓝 y :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds hy
  have hcontAt : ContinuousAt f y :=
    (hf y (Ioo_pi_subset_Icc a b hy)).continuousAt
      (Filter.mem_of_superset hIoo_mem (Ioo_pi_subset_Icc a b))
  have hfpos_nhds : ∀ᶠ x in 𝓝 y, 0 < f x ∧ x ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)) :=
    (hcontAt.eventually (Ioi_mem_nhds hpos)).and hIoo_mem
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hfpos_nhds
  let bump : ContDiffBump y := ⟨r / 2, r, half_pos hr, by linarith⟩
  have hη_eq := hvan bump bump.contDiff fun x hx ↦
    bump.zero_of_le_dist (not_lt.mp fun hlt_d ↦ hx (hball x (Metric.mem_ball.mpr hlt_d)).2)
  have hnonneg_prod : ∀ x ∈ Icc a b, 0 ≤ f x * bump x := fun x _ ↦ by
    by_cases hmem : x ∈ Metric.ball y r
    · exact mul_nonneg (hball x hmem).1.le bump.nonneg
    · rw [bump.zero_of_le_dist (not_lt.mp hmem), mul_zero]
  have hint : IntegrableOn (fun x ↦ f x * bump x) (Icc a b) :=
    (hf.mul bump.continuous.continuousOn).integrableOn_Icc
  have hsup_pos : (0 : ℝ) < ∫ x in Icc a b, f x * bump x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Icc hnonneg_prod) hint]
    refine lt_of_lt_of_le
      ((Metric.isOpen_ball (x := y) (ε := r)).measure_pos volume ⟨y, Metric.mem_ball_self hr⟩)
      (measure_mono fun x hx ↦ ?_)
    have hx_b : x ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)) := (hball x hx).2
    exact ⟨mul_ne_zero (hball x hx).1.ne' (bump.pos_of_mem_ball hx).ne',
      Ioo_pi_subset_Icc a b hx_b⟩
  linarith

/-- Multidimensional fundamental lemma of calculus of variations on `[a, b]`: if `f` is continuous
on `Icc a b` and `∫ x in Icc a b, f x * η x = 0` for every `C^1` variation `η` vanishing off the
open interior `∏ i, Ioo (a i) (b i)`, then `f x = 0` for all `x ∈ Icc a b`. -/
theorem eq_zero_on_Icc_of_integral_mul_bump_eq_zero {d : ℕ} {a b : Fin (d + 1) → ℝ}
    (hlt : ∀ i, a i < b i) {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContinuousOn f (Icc a b))
    (hvan : ∀ η : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 η →
      (∀ x, x ∉ (pi Set.univ fun i ↦ Ioo (a i) (b i)) → η x = 0) →
      ∫ x in Icc a b, f x * η x = 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  have hIoo : ∀ x₀ ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)), f x₀ = 0 := by
    intro x₀ hx₀
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt_y | hgt_y
    · have hvan_neg : ∀ η : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ 1 η →
          (∀ x, x ∉ (pi Set.univ fun i ↦ Ioo (a i) (b i)) → η x = 0) →
          ∫ x in Icc a b, (-f x) * η x = 0 := fun η hη hsupp ↦ by
        simp only [neg_mul, integral_neg, neg_eq_zero]
        exact hvan η hη hsupp
      exact not_pos_of_integral_mul_bump_eq_zero hf.neg hvan_neg hx₀ (neg_pos.mpr hlt_y)
    · exact not_pos_of_integral_mul_bump_eq_zero hf hvan hx₀ hgt_y
  have hcl : closure (pi Set.univ fun i ↦ Ioo (a i) (b i)) = Icc a b := by
    rw [closure_pi_set, ← pi_univ_Icc]
    exact congrArg (pi Set.univ) (funext fun i ↦ closure_Ioo (hlt i).ne)
  intro x hx
  by_contra hne
  have hmem_nhds : {y : Fin (d + 1) → ℝ | f y ≠ 0} ∈ 𝓝[Icc a b] x :=
    (hf x hx).eventually (isOpen_ne.mem_nhds hne)
  obtain ⟨t, ht_open, hx_t, ht_sub⟩ := mem_nhdsWithin.mp hmem_nhds
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ht_open.mem_nhds hx_t)
  obtain ⟨y, hy_Ioo, hy_dist⟩ := Metric.mem_closure_iff.mp (hcl ▸ hx) r hr
  have hy_Icc : y ∈ Icc a b := Ioo_pi_subset_Icc a b hy_Ioo
  have hy_ne : f y ≠ 0 := ht_sub ⟨hball (by simpa [dist_comm] using hy_dist), hy_Icc⟩
  exact hy_ne (hIoo y hy_Ioo)

/-- **Euler–Lagrange equations from stationarity**: if `X, φ` are `C^2` on an open neighborhood
`U ⊇ Icc a b` (`a < b` coordinatewise) and the first variation of `novelSquaredBVPAction` vanishes
for all `C^1` variations supported in the interior `∏ i, Ioo (a i) (b i)`, then `elOperatorX` and
`elOperatorφ` vanish everywhere on `Icc a b` (`eq:varEeom`). -/
theorem elOperator_eq_zero_of_stationary {d : ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) {V V' : ℝ → ℝ}
    (hV : ContDiff ℝ 1 V) (hVV' : ∀ y, HasDerivAt V (V' y) y)
    {a b : Fin (d + 1) → ℝ} (hlt : ∀ i, a i < b i) {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    (hsub : Icc a b ⊆ U)
    {X : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)} {φ : (Fin (d + 1) → ℝ) → ℝ}
    (hX : ContDiffOn ℝ 2 X U) (hφ : ContDiffOn ℝ 2 φ U)
    (hstat : ∀ (δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ)) (δφ : (Fin (d + 1) → ℝ) → ℝ),
      ContDiffOn ℝ 1 δX U → ContDiffOn ℝ 1 δφ U →
      (∀ ξ, ξ ∉ (pi Set.univ fun i ↦ Ioo (a i) (b i)) → δX ξ = 0 ∧ δφ ξ = 0) →
      deriv (fun ε : ℝ ↦ novelSquaredBVPAction G T V a b
        (fun ξ ↦ X ξ + ε • δX ξ) (fun ξ ↦ φ ξ + ε • δφ ξ)) 0 = 0) :
    (∀ ξ ∈ Icc a b, ∀ μ : Fin (d + 1), elOperatorX G T V X φ ξ μ = 0) ∧
      (∀ ξ ∈ Icc a b, elOperatorφ G T V' X φ ξ = 0) := by
  have hle : a ≤ b := fun i ↦ (hlt i).le
  have hMomX := contDiffOn_bvpMomentumX_entry G T hU hV hX hφ
  have hMomφ := contDiffOn_bvpMomentumφ_entry G T hU hX hφ
  have hV'c : Continuous V' := Continuous.congr (hV.continuous_deriv le_rfl) fun y ↦ (hVV' y).deriv
  have hface_zero : ∀ {g : (Fin (d + 1) → ℝ) → ℝ}
      (hg : ∀ ξ, ξ ∉ (pi Set.univ fun i ↦ Ioo (a i) (b i)) → g ξ = 0)
      (n : Fin (d + 1)) (v : ℝ) (hv : v = a n ∨ v = b n)
      (σ : Fin d → ℝ), g (n.insertNth v σ) = 0 := fun hg n v hv σ ↦ by
    refine hg (n.insertNth v σ) fun hmem ↦ ?_
    have hn := (mem_pi.mp hmem) n (mem_univ n)
    rw [Fin.insertNth_apply_same] at hn
    rcases hv with rfl | rfl <;> linarith [hn.1, hn.2]
  constructor
  · intro ξ hξ μ
    refine eq_zero_on_Icc_of_integral_mul_bump_eq_zero hlt
        (f := fun ζ ↦ elOperatorX G T V X φ ζ μ) ?_ ?_ ξ hξ
    · refine (continuousOn_finsetSum Finset.univ fun c _ ↦ ?_).neg
      exact (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (hMomX μ c)
        (Pi.single c 1)).continuousOn.mono hsub
    · intro η hη hsupp
      let δX : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun ζ ↦ Pi.single μ (η ζ)
      have hδX : ContDiffOn ℝ 1 δX U :=
        contDiffOn_pi.mpr fun ν ↦ by
          by_cases hν : ν = μ
          · subst hν; simpa [δX] using hη.contDiffOn
          · simpa [δX, hν] using contDiffOn_const
      have hd := hasDerivAt_novelSquaredBVPAction G T hV hVV' hle hU hsub hX hφ hδX
        (δφ := fun _ ↦ 0) (contDiffOn_const (c := (0 : ℝ)))
      have h0 := hstat δX (fun _ ↦ 0) hδX (contDiffOn_const (c := (0 : ℝ))) fun ζ hζ ↦
        ⟨by simp [δX, hsupp ζ hζ], rfl⟩
      rw [hd.deriv] at h0
      have hbx1 : TauCeti.boxBoundarySum a b (fun n ζ ↦
          ∑ ν : Fin (d + 1), bvpMomentumX G T V X φ ζ ν n * δX ζ ν) = 0 := by
        rw [TauCeti.boxBoundarySum_def]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hb1 : ∀ σ, (∑ ν, bvpMomentumX G T V X φ (n.insertNth (b n) σ) ν n *
            δX (n.insertNth (b n) σ) ν) = 0 := fun σ ↦
          Finset.sum_eq_zero fun ν _ ↦ by
            simp [δX, hface_zero hsupp n (b n) (Or.inr rfl) σ]
        have hb0 : ∀ σ, (∑ ν, bvpMomentumX G T V X φ (n.insertNth (a n) σ) ν n *
            δX (n.insertNth (a n) σ) ν) = 0 := fun σ ↦
          Finset.sum_eq_zero fun ν _ ↦ by
            simp [δX, hface_zero hsupp n (a n) (Or.inl rfl) σ]
        simp_rw [hb1, hb0]; simp
      have hbx2 : TauCeti.boxBoundarySum a b (fun n ζ ↦ bvpMomentumφ G T X φ ζ n * (0 : ℝ)) =
          0 := by simp
      rw [hbx1, hbx2, add_zero, add_zero] at h0
      have hsub_int : ∫ ζ in Icc a b,
          (∑ ν : Fin (d + 1), elOperatorX G T V X φ ζ ν * δX ζ ν +
            elOperatorφ G T V' X φ ζ * (0 : ℝ)) =
          ∫ ζ in Icc a b, elOperatorX G T V X φ ζ μ * η ζ := by
        refine setIntegral_congr_fun measurableSet_Icc fun ζ _ ↦ ?_
        rw [mul_zero, add_zero, Finset.sum_eq_single μ]
        · simp [δX]
        · intro ν _ hν; simp [δX, hν]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rwa [hsub_int] at h0
  · intro ξ hξ
    refine eq_zero_on_Icc_of_integral_mul_bump_eq_zero hlt
        (f := elOperatorφ G T V' X φ) ?_ ?_ ξ hξ
    · have hforce : ContinuousOn (bvpForceφ G T V' X φ) (Icc a b) := by
        have hdet : ContinuousOn (fun ζ ↦ (inducedMetric G (jacobianMatrix X ζ)).det) (Icc a b) :=
          continuousOn_matrix_det_entry (continuousOn_inducedMetric_entry G fun μ c ↦
            ((contDiffOn_jacobianMatrix_entry hU (m := 1) (by norm_num) hX μ c).continuousOn.mono
              hsub))
        exact continuousOn_const.mul (((hV'c.comp_continuousOn
          ((hφ.of_le (by decide : (0 : WithTop ℕ∞) ≤ 2)).continuousOn.mono hsub)).div_const T).mul
          hdet)
      have hdiv : ContinuousOn (fun ζ ↦
          ∑ c : Fin (d + 1), fderiv ℝ (fun ζ' ↦ bvpMomentumφ G T X φ ζ' c) ζ (Pi.single c 1))
          (Icc a b) :=
        continuousOn_finsetSum _ fun c _ ↦
          (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (hMomφ c)
            (Pi.single c 1)).continuousOn.mono hsub
      exact hforce.sub hdiv
    · intro η hη hsupp
      have hd := hasDerivAt_novelSquaredBVPAction G T hV hVV' hle hU hsub hX hφ
        (δX := fun _ ↦ 0) (contDiffOn_const (c := (0 : Fin (d + 1) → ℝ))) hη.contDiffOn
      have h0 := hstat (fun _ ↦ 0) η (contDiffOn_const (c := (0 : Fin (d + 1) → ℝ))) hη.contDiffOn
        fun ζ hζ ↦ ⟨rfl, hsupp ζ hζ⟩
      rw [hd.deriv] at h0
      have hbx1 : TauCeti.boxBoundarySum a b
          (fun n ζ ↦ ∑ μ : Fin (d + 1), bvpMomentumX G T V X φ ζ μ n * (0 : Fin (d + 1) → ℝ) μ) =
          0 := by simp
      have hbx2 : TauCeti.boxBoundarySum a b (fun n ζ ↦ bvpMomentumφ G T X φ ζ n * η ζ) = 0 := by
        rw [TauCeti.boxBoundarySum_def]
        refine Finset.sum_eq_zero fun n _ ↦ ?_
        simp [hface_zero hsupp n (b n) (Or.inr rfl), hface_zero hsupp n (a n) (Or.inl rfl)]
      rw [hbx1, hbx2, add_zero, add_zero] at h0
      simpa using h0

/-- Conventional flat-spacetime scalar wave operator
`-(c * ((c ^ 2)⁻¹ * ∂₀² φ - ∑ i, ∂_{i+1}² φ))` (`eq:stdWPgoveq`, with factor `c` from
`eq:stdWPaction`). -/
noncomputable def stdWaveOperator {d : ℕ} (c : ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (X : Fin (d + 1) → ℝ) : ℝ :=
  -(c * ((c ^ 2)⁻¹ * fderiv ℝ (fun Y ↦ partialVec φ Y 0) X (Pi.single 0 1) -
    ∑ i : Fin d, fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X (Pi.single i.succ 1)))

/-- Definitional unfolding lemma for `stdWaveOperator`. -/
lemma stdWaveOperator_def {d : ℕ} (c : ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ)
    (X : Fin (d + 1) → ℝ) :
    stdWaveOperator c φ X =
      -(c * ((c ^ 2)⁻¹ * fderiv ℝ (fun Y ↦ partialVec φ Y 0) X (Pi.single 0 1) -
        ∑ i : Fin d, fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X (Pi.single i.succ 1))) := rfl

/-- First variation of `stdWaveAction` on `[a, b]` with repaired spatial boundary sign (`-` instead
of `+`), explicit `c` factor, and codimension-`1` boundary integrals via `TauCeti.boxBoundarySum`
(`eq:stdWPaction`–`eq:stdWPgoveq`). -/
theorem hasDerivAt_stdWaveAction {d : ℕ} {c : ℝ} (hc₀ : 0 ≤ c) (hc : c ≠ 0) (hd : Odd d)
    {a b : Fin (d + 1) → ℝ} (hle : a ≤ b) {U : Set (Fin (d + 1) → ℝ)} (hU : IsOpen U)
    (hsub : Icc a b ⊆ U) {φ δφ : (Fin (d + 1) → ℝ) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ U) (hδφ : ContDiffOn ℝ 1 δφ U) :
    HasDerivAt (fun ε : ℝ ↦ stdWaveAction c a b (fun X ↦ φ X + ε • δφ X))
      ((∫ X in Icc a b, stdWaveOperator c φ X * δφ X) +
        TauCeti.boxBoundarySum a b (fun n X ↦
          c * ((if n = 0 then (c ^ 2)⁻¹ else -1) * partialVec φ X n) * δφ X))
      0 := by
  have hφ1 : ContDiffOn ℝ 1 φ U := hφ.of_le (by decide)
  have hdφ_cont : ContDiffOn ℝ 1 (partialVec φ) U :=
    contDiffOn_partialVec hU (m := 1) (by norm_num) hφ
  have hδdφ_cont : ContDiffOn ℝ 0 (partialVec δφ) U :=
    contDiffOn_partialVec hU (m := 0) (by norm_num) hδφ
  let F : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ε X ↦
    c * (1 / 2) * ((c ^ 2)⁻¹ * (partialVec φ X 0 + ε * partialVec δφ X 0) ^ 2 -
      ∑ i : Fin d, (partialVec φ X i.succ + ε * partialVec δφ X i.succ) ^ 2)
  let F' : ℝ → (Fin (d + 1) → ℝ) → ℝ := fun ε X ↦
    c * ((c ^ 2)⁻¹ * (partialVec φ X 0 + ε * partialVec δφ X 0) * partialVec δφ X 0 -
      ∑ i : Fin d, (partialVec φ X i.succ + ε * partialVec δφ X i.succ) * partialVec δφ X i.succ)
  have hact_eq : (fun ε ↦ stdWaveAction c a b (fun X ↦ φ X + ε • δφ X)) =
      fun ε ↦ ∫ X in Icc a b, F ε X := by
    ext ε
    refine setIntegral_congr_fun measurableSet_Icc fun X hX ↦ ?_
    have hXU := hsub hX
    have hd1 := (hφ1.differentiableOn one_ne_zero X hXU).differentiableAt (hU.mem_nhds hXU)
    have hd2 := (hδφ.differentiableOn one_ne_zero X hXU).differentiableAt (hU.mem_nhds hXU)
    change stdFieldLagrangian (minkowskiMetric d c) (fun _ ↦ 0) _
        (partialVec (φ + ε • δφ) X) = F ε X
    rw [stdFieldLagrangian_minkowski_wave hd hc₀ hc,
      partialVec_add hd1 (hd2.const_smul ε), partialVec_smul ε hd2]
    rfl
  let hsnd : ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ p.2) (univ ×ˢ Icc a b) :=
    continuousOn_snd
  have hmaps : MapsTo (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ p.2) (univ ×ˢ Icc a b) U :=
    fun _ hp ↦ hsub hp.2
  have hdφp : ∀ k, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦
      partialVec φ p.2 k + p.1 * partialVec δφ p.2 k) (univ ×ˢ Icc a b) := fun k ↦
    ((continuousOn_pi.mp hdφ_cont.continuousOn k).comp hsnd hmaps).add
      (continuousOn_fst.mul ((continuousOn_pi.mp hδdφ_cont.continuousOn k).comp hsnd hmaps))
  have hδp : ∀ k, ContinuousOn (fun p : ℝ × (Fin (d + 1) → ℝ) ↦ partialVec δφ p.2 k)
      (univ ×ˢ Icc a b) := fun k ↦
    (continuousOn_pi.mp hδdφ_cont.continuousOn k).comp hsnd hmaps
  have hFc : ContinuousOn F.uncurry ((univ : Set ℝ) ×ˢ Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.mul ((hdφp 0).pow 2)).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hdφp i.succ).pow 2))
  have hF'c : ContinuousOn F'.uncurry ((univ : Set ℝ) ×ˢ Icc a b) :=
    continuousOn_const.mul (((continuousOn_const.mul (hdφp 0)).mul (hδp 0)).sub
      (continuousOn_finsetSum _ fun i _ ↦ (hdφp i.succ).mul (hδp i.succ)))
  have hderiv : ∀ ε ∈ (univ : Set ℝ), ∀ X ∈ Icc a b, HasDerivAt (F · X) (F' ε X) ε := by
    intro ε _ X _
    have h0 : HasDerivAt (fun r : ℝ ↦
        (c ^ 2)⁻¹ * (partialVec φ X 0 + r * partialVec δφ X 0) ^ 2)
        (2 * (c ^ 2)⁻¹ * (partialVec φ X 0 + ε * partialVec δφ X 0) * partialVec δφ X 0) ε := by
      have hlin : HasDerivAt (fun r : ℝ ↦ partialVec φ X 0 + r * partialVec δφ X 0)
          (partialVec δφ X 0) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (partialVec δφ X 0)).const_add (partialVec φ X 0)
      exact (((hasDerivAt_pow 2 _).comp ε hlin).const_mul (c ^ 2)⁻¹).congr_deriv (by ring)
    have hs : HasDerivAt (fun r : ℝ ↦
        ∑ i : Fin d, (partialVec φ X i.succ + r * partialVec δφ X i.succ) ^ 2)
        (∑ i : Fin d, 2 * (partialVec φ X i.succ + ε * partialVec δφ X i.succ) *
          partialVec δφ X i.succ) ε := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hlin : HasDerivAt (fun r : ℝ ↦ partialVec φ X i.succ + r * partialVec δφ X i.succ)
          (partialVec δφ X i.succ) ε := by
        simpa using ((hasDerivAt_id ε).mul_const (partialVec δφ X i.succ)).const_add
          (partialVec φ X i.succ)
      exact ((hasDerivAt_pow 2 _).comp ε hlin).congr_deriv (by ring)
    refine ((h0.sub hs).const_mul (c * (1 / 2))).congr_deriv ?_
    dsimp only [F']
    have hsum_scale : (c * (1 / 2)) *
        (∑ i : Fin d, 2 * (partialVec φ X i.succ + ε * partialVec δφ X i.succ) *
          partialVec δφ X i.succ) =
        c * ∑ i : Fin d, (partialVec φ X i.succ + ε * partialVec δφ X i.succ) *
          partialVec δφ X i.succ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linear_combination -hsum_scale
  have hdiff_int := hasDerivAt_setIntegral_Icc_of_continuousOn isOpen_univ (mem_univ (0 : ℝ))
    hFc hF'c hderiv
  rw [hact_eq]
  refine hdiff_int.congr_deriv ?_
  let FW : Fin (d + 1) → (Fin (d + 1) → ℝ) → ℝ := fun n X ↦
    c * ((if n = 0 then (c ^ 2)⁻¹ else -1) * partialVec φ X n) * δφ X
  let FW' : Fin (d + 1) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) →L[ℝ] ℝ := fun n X ↦
    (c * (if n = 0 then (c ^ 2)⁻¹ else -1)) •
      (δφ X • fderiv ℝ (fun Y ↦ partialVec φ Y n) X + partialVec φ X n • fderiv ℝ δφ X)
  have hFW_cont : ∀ n, ContinuousOn (FW n) (Icc a b) := fun n ↦
    ((continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_pi.mp hdφ_cont.continuousOn n).mono hsub))).mul
      (hδφ.continuousOn.mono hsub))
  have hFW_deriv : ∀ X ∈ (pi Set.univ fun i ↦ Ioo (a i) (b i)) \ ∅, ∀ n,
      HasFDerivAt (FW n) (FW' n X) X := fun X hX n ↦ by
    have hXU := hsub (Ioo_pi_subset_Icc a b hX.1)
    have hU_nhds := hU.mem_nhds hXU
    have hd1 : DifferentiableAt ℝ (fun Y ↦ partialVec φ Y n) X :=
      ((contDiffOn_pi.mp hdφ_cont n).differentiableOn one_ne_zero X hXU).differentiableAt hU_nhds
    have hd2 : DifferentiableAt ℝ δφ X :=
      (hδφ.differentiableOn one_ne_zero X hXU).differentiableAt hU_nhds
    refine (((hd1.hasFDerivAt.mul hd2.hasFDerivAt).const_smul
      (c * if n = 0 then (c ^ 2)⁻¹ else -1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun Y ↦ ?_)).congr_fderiv ?_
    · simp only [FW, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
    · dsimp only [FW']; exact congrArg (_ • ·) (add_comm _ _)
  have hFW_div_cont : ContinuousOn (fun X ↦ ∑ n, FW' n X (Pi.single n 1)) (Icc a b) := by
    simp_rw [FW', _root_.smul_apply, _root_.add_apply]
    refine continuousOn_finsetSum _ fun n _ ↦ continuousOn_const.mul ?_
    have hd1 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) (contDiffOn_pi.mp hdφ_cont n)
      (Pi.single n 1)).continuousOn.mono hsub
    have hd2 := (contDiffOn_fderiv_eval hU (m := 0) (by norm_num) hδφ
      (Pi.single n 1)).continuousOn.mono hsub
    exact ((hδφ.continuousOn.mono hsub).mul hd1).add
      (((continuousOn_pi.mp hdφ_cont.continuousOn n).mono hsub).mul hd2)
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle FW FW' ∅
    countable_empty hFW_cont hFW_deriv hFW_div_cont.integrableOn_Icc
  have hpt : ∀ X ∈ Icc a b, F' 0 X = stdWaveOperator c φ X * δφ X +
      ∑ n, FW' n X (Pi.single n 1) := fun X _ ↦ by
    have hdδ : ∀ n, fderiv ℝ δφ X (Pi.single n 1) = partialVec δφ X n := fun _ ↦ rfl
    have hFW_sum : ∑ n : Fin (d + 1), FW' n X (Pi.single n 1) =
        c * ((c ^ 2)⁻¹ * (δφ X * fderiv ℝ (fun Y ↦ partialVec φ Y 0) X (Pi.single 0 1) +
          partialVec φ X 0 * partialVec δφ X 0)) -
        c * ∑ i : Fin d, (δφ X * fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X
          (Pi.single i.succ 1) + partialVec φ X i.succ * partialVec δφ X i.succ) := by
      dsimp only [FW']
      rw [Fin.sum_univ_succ]
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, ↓reduceIte, Fin.succ_ne_zero,
        hdδ]
      have hsp : (∑ i : Fin d, (c * -1) * (δφ X * fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X
          (Pi.single i.succ 1) + partialVec φ X i.succ * partialVec δφ X i.succ)) =
          -c * ∑ i : Fin d, (δφ X * fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X
            (Pi.single i.succ 1) + partialVec φ X i.succ * partialVec δφ X i.succ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linear_combination hsp
    have hcomm : ∑ i : Fin d, (δφ X * fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X
        (Pi.single i.succ 1) + partialVec φ X i.succ * partialVec δφ X i.succ) =
        (∑ i : Fin d, fderiv ℝ (fun Y ↦ partialVec φ Y i.succ) X (Pi.single i.succ 1)) * δφ X +
        ∑ i : Fin d, partialVec φ X i.succ * partialVec δφ X i.succ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change F' 0 X = stdWaveOperator c φ X * δφ X + ∑ n, FW' n X (Pi.single n 1)
    rw [hFW_sum, hcomm]
    dsimp only [F', stdWaveOperator]
    simp only [zero_mul, add_zero]
    ring
  have hF'0_int : IntegrableOn (F' 0) (Icc a b) :=
    (hF'c.uncurry_left 0 (mem_univ _)).integrableOn_Icc
  have hsw_int : IntegrableOn (fun X ↦ stdWaveOperator c φ X * δφ X) (Icc a b) := by
    refine (hF'0_int.sub hFW_div_cont.integrableOn_Icc).congr ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc fun X hX ↦ by
      dsimp only [Pi.sub_apply]; linarith [hpt X hX]
  rw [setIntegral_congr_fun measurableSet_Icc hpt,
    integral_add hsw_int hFW_div_cont.integrableOn_Icc, hdiv, TauCeti.boxBoundarySum_def]

/-- Exact recovery of the scalar wave operator from `elOperatorφ` when `G = minkowskiMetric d c`,
`V = 0`, and `X = id` (`eq:stdWPgoveq`): for odd `d` and `c ≠ 0`,
`elOperatorφ (minkowskiMetric d c) T 0 id φ ξ = -(c / T) * stdWaveOperator c φ ξ =
(c ^ 2 / T) * ((c ^ 2)⁻¹ * ∂₀² φ - ∑ i, ∂_{i+1}² φ)`. -/
theorem elOperatorφ_trivialX_eq_stdWave {d : ℕ} {c : ℝ} (hc : c ≠ 0) (hd : Odd d)
    (T : ℝ) {φ : (Fin (d + 1) → ℝ) → ℝ} (ξ : Fin (d + 1) → ℝ) :
    elOperatorφ (minkowskiMetric d c) T (fun _ ↦ 0) (fun ζ ↦ ζ) φ ξ =
      -(c / T) * stdWaveOperator c φ ξ := by
  have hJ : ∀ ξ' : Fin (d + 1) → ℝ, jacobianMatrix (fun ζ : Fin (d + 1) → ℝ ↦ ζ) ξ' = 1 :=
    fun ξ' ↦ by ext μ a; simp [jacobianMatrix_apply, Matrix.one_apply, Pi.single_apply]
  have hadj : (inducedMetric (minkowskiMetric d c)
      (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)).adjugate =
      ((-1 : ℝ) ^ d * c ^ 2) • minkowskiInvMetric d c := by
    have h1 := inducedMetric_adjugate_eq_det_smul_inv (G := minkowskiMetric d c) (J := 1)
      (isUnit_minkowskiMetric_det hc) (by rw [Matrix.det_one]; exact isUnit_one)
    have hinv : inducedMetric (minkowskiMetric d c) 1 = minkowskiMetric d c := by
      simp [inducedMetric_def]
    rw [hinv, minkowskiMetric_det, minkowskiMetric_inv hc] at h1
    rw [hinv]; exact h1
  have hneg : (-1 : ℝ) ^ d = -1 := hd.neg_one_pow
  have hmom : bvpMomentumφ (minkowskiMetric d c) T (fun ζ ↦ ζ) φ = fun ξ' a ↦
      ((1 / T) * (-c ^ 2) * (if a = 0 then (c ^ 2)⁻¹ else -1)) * partialVec φ ξ' a := by
    ext ξ' a
    rw [bvpMomentumφ_apply, novelSquaredBVPdφDeriv_apply_of_isSymm (minkowskiMetric_isSymm d c),
      hJ ξ', hadj, hneg, neg_one_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, minkowskiInvMetric_apply, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    split_ifs <;> ring
  rw [elOperatorφ_def, bvpForceφ_apply, zero_div, zero_mul, mul_zero, zero_sub, hmom]
  have hderiv : ∀ a : Fin (d + 1),
      fderiv ℝ (fun ξ' ↦ ((1 / T) * (-c ^ 2) * (if a = 0 then (c ^ 2)⁻¹ else -1)) *
          partialVec φ ξ' a) ξ (Pi.single a 1) =
        ((1 / T) * (-c ^ 2) * (if a = 0 then (c ^ 2)⁻¹ else -1)) *
          fderiv ℝ (fun ξ' ↦ partialVec φ ξ' a) ξ (Pi.single a 1) := by
    intro a
    set k : ℝ := (1 / T) * (-c ^ 2) * (if a = 0 then (c ^ 2)⁻¹ else -1)
    by_cases hk : k = 0
    · simp [hk]
    · by_cases hdiff : DifferentiableAt ℝ (fun ξ' ↦ partialVec φ ξ' a) ξ
      · exact congrArg (fun L : (Fin (d + 1) → ℝ) →L[ℝ] ℝ ↦ L (Pi.single a 1))
          (fderiv_const_mul hdiff k)
      · have hndiff : ¬ DifferentiableAt ℝ (fun ξ' ↦ k * partialVec φ ξ' a) ξ := fun h ↦ by
          apply hdiff
          have hinv : (fun ξ' ↦ partialVec φ ξ' a) = fun ξ' ↦ k⁻¹ * (k * partialVec φ ξ' a) := by
            ext ξ'; simp [hk]
          rw [hinv]
          exact h.const_mul k⁻¹
        rw [fderiv_zero_of_not_differentiableAt hdiff,
          fderiv_zero_of_not_differentiableAt hndiff]
        simp
  simp_rw [hderiv]
  rw [Fin.sum_univ_succ]
  simp only [↓reduceIte, Fin.succ_ne_zero, stdWaveOperator]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp [hc2]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]; ring

end HypercubeActions

end Papers.arxiv_2404_18676
