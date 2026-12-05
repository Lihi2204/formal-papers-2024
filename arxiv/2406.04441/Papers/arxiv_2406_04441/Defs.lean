module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions for Schrödinger Semigroups under the Hörmander Condition

This module establishes the foundational definitions and algebraic-analytic identities for
degenerate Schrödinger equations with linear drift,
$$\partial_t f - i\,\mathrm{tr}(Q \nabla^2 f) - \langle B x, \nabla f \rangle = 0,$$
from Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the Hörmander
hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2406.04441».covMatrix`: the time-`t` covariance matrix
  `Q(t) = ∫₀ᵗ e^{sB} Q e^{sBᵀ} ds`, together with `covMatrix_zero`, `covMatrix_isHermitian`,
  `covMatrix_posSemidef`, `hasDerivAt_covMatrix`, `covMatrix_add`,
  `covMatrix_quadratic_strictMono`, and `exp_neg_mul_cov_identity`.
* `Papers.«arxiv-2406.04441».HormanderCondition`: positive definiteness of `Q(t)` for all `t > 0`,
  together with `HormanderCondition.isHermitian`, `HormanderCondition.posSemidef`, and
  `hormanderCondition_iff_exists_pos`.
* `Papers.«arxiv-2406.04441».schrodingerDriftOp` and
  `Papers.«arxiv-2406.04441».schrodingerDriftOpSchwartz`: the spatial differential generator `𝓛`
  acting on functions and as a continuous `ℂ`-linear endomorphism of
  `𝓢(EuclideanSpace ℝ (Fin m), ℂ)`.
* `Papers.«arxiv-2406.04441».schrodingerKernel`,
  `Papers.«arxiv-2406.04441».schrodingerSemigroup`, and
  `Papers.«arxiv-2406.04441».spatialDistortion`: the fundamental kernel `𝒮(x, y, t)`, the solution
  operator `𝒯(t)`, and the spatial distortion matrix `K(t)` with `det_spatialDistortion`,
  `det_spatialDistortion_pos`, and `isUnit_spatialDistortion`.

## Source correspondence

* `main.tex` (`arXiv:2406.04441v1`):
  * `\eqref{A}`, `\eqref{sL}`: `schrodingerDriftOp`, `schrodingerDriftOpSchwartz`.
  * `\eqref{Ds}` and Section 1 equivalence (`main.tex:339-342`): `covMatrix`,
    `HormanderCondition`, `HormanderCondition.posSemidef`, `hormanderCondition_iff_exists_pos`.
  * `\eqref{f}`, `\eqref{Skolmo}`: `schrodingerKernel`, `schrodingerSemigroup`.
  * `\eqref{id}` (`main.tex:680-682`): `exp_neg_mul_cov_identity`.
  * Lemma 2.6 (`\label{L:Q}`, `main.tex:697-703`): `covMatrix_add`,
    `covMatrix_quadratic_strictMono`.
  * `\eqref{Kt}` and determinant positivity (`main.tex:1000-1007`): `spatialDistortion`,
    `det_spatialDistortion`, `det_spatialDistortion_pos`, `isUnit_spatialDistortion`.

## Formalization notes

No source divergences in this module (see `Papers/arxiv-2406.04441/README.md`).
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory
open scoped FourierTransform Matrix Matrix.Norms.Operator SchwartzMap

section ExponentialHelpers

private theorem exp_smul_conjTranspose_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᴴ = NormedSpace.exp (s • Bᵀ) := by
  rw [← Matrix.exp_conjTranspose]
  simp

private theorem exp_smul_transpose_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) := by
  rw [← Matrix.exp_transpose]
  simp

private theorem det_exp_smul_raw {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • B)).det = Real.exp (t * B.trace) := by
  rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, ← Real.exp_eq_exp_ℝ]

end ExponentialHelpers

attribute [local instance] Matrix.linftyOpTopologicalSpace

section MatrixHelpers

private theorem exp_smul_conjTranspose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᴴ = NormedSpace.exp (s • Bᵀ) :=
  exp_smul_conjTranspose_raw B s

private theorem exp_smul_transpose {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
  exp_smul_transpose_raw B s

private theorem det_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (NormedSpace.exp (t • B)).det = Real.exp (t * B.trace) :=
  det_exp_smul_raw B t

private noncomputable def matQuadCLM {m : ℕ} (x : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star x ⬝ᵥ M.mulVec x
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private noncomputable def matLeftMulCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M
      map_add' := fun M N ↦ mul_add A M N
      map_smul' := fun r M ↦ mul_smul_comm r A M }

private noncomputable def matRightMulCLM {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M * A
      map_add' := fun M N ↦ add_mul M N A
      map_smul' := fun r M ↦ smul_mul_assoc r M A }

private noncomputable def matConjTransposeCLM (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Mᴴ
      map_add' := fun M N ↦ Matrix.conjTranspose_add M N
      map_smul' := fun r M ↦ by simp }

private noncomputable def matVecLeftCLM {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ Q.mulVec (M.mulVec v)
      map_add' := fun M N ↦ by simp [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun r M ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }

private theorem hasDerivAt_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B)) (B * NormedSpace.exp (t • B)) t := by
  have hcomm : Commute (NormedSpace.exp (t • B)) B :=
    ((Commute.refl B).smul_left t).exp_left
  exact hcomm.eq ▸ hasDerivAt_exp_smul_const B t

private theorem hasDerivAt_exp_neg_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • B))
      (-B * NormedSpace.exp ((-t) • B)) t := by
  have hf : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
      (B * NormedSpace.exp ((-t) • B)) (-t) := hasDerivAt_exp_smul B (-t)
  have hg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) t := hasDerivAt_neg t
  convert hf.scomp t hg using 1
  · ext s
    simp [neg_smul]
  · simp [neg_smul]

private theorem continuous_exp_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul B t).continuousAt

private theorem continuous_covIntegrand {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) :=
  ((continuous_exp_smul B).mul continuous_const).mul (continuous_exp_smul Bᵀ)

end MatrixHelpers

section Covariance

/-- The time-`t` covariance matrix `Q(t) = ∫₀ᵗ e^{sB} Q e^{sBᵀ} ds`. -/
noncomputable def covMatrix {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)

/-- Definitional expansion of `covMatrix Q B t`. -/
theorem covMatrix_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    covMatrix Q B t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ) := by
  simp only [covMatrix]

@[simp]
theorem covMatrix_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    covMatrix Q B 0 = 0 := by
  simp [covMatrix]

/-- If `Q` is Hermitian, then `Q(t)` is Hermitian for every `t : ℝ`. -/
theorem covMatrix_isHermitian {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.IsHermitian) (t : ℝ) :
    (covMatrix Q B t).IsHermitian := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) volume 0 t :=
    (continuous_covIntegrand Q B).intervalIntegrable 0 t
  change (matConjTransposeCLM m) (covMatrix Q B t) = covMatrix Q B t
  rw [covMatrix, ← (matConjTransposeCLM m).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexpT : (NormedSpace.exp (s • Bᵀ))ᵀ = NormedSpace.exp (s • B) := by
    simpa [Matrix.transpose_transpose] using exp_smul_transpose Bᵀ s
  have hQT : Qᵀ = Q := hQ.eq
  simp [matConjTransposeCLM, Matrix.transpose_mul, mul_assoc, exp_smul_transpose B s,
    hexpT, hQT]

/-- If `Q` is positive semidefinite, then `Q(t)` is positive semidefinite for all `t ≥ 0`. -/
theorem covMatrix_posSemidef {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (covMatrix Q B t).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (covMatrix_isHermitian hQ.isHermitian t) ?_
  intro x
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) volume 0 t :=
    (continuous_covIntegrand Q B).intervalIntegrable 0 t
  have hcomm := (matQuadCLM x).intervalIntegral_comp_comm hint
  change 0 ≤ matQuadCLM x (covMatrix Q B t)
  rw [covMatrix, ← hcomm]
  refine intervalIntegral.integral_nonneg ht fun s _ ↦ ?_
  have hpos : (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).PosSemidef := by
    simpa only [exp_smul_conjTranspose B s] using
      hQ.mul_mul_conjTranspose_same (NormedSpace.exp (s • B))
  exact hpos.dotProduct_mulVec_nonneg x

/-- The derivative of `t ↦ Q(t)` is `e^{tB} Q e^{tBᵀ}`. -/
theorem hasDerivAt_covMatrix {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    HasDerivAt (covMatrix Q B) (NormedSpace.exp (t • B) * Q * NormedSpace.exp (t • Bᵀ)) t := by
  have hcont := continuous_covIntegrand Q B
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt

/-- Cocycle identity for the covariance matrix: `Q(t + s) = Q(t) + e^{tB} Q(s) e^{tBᵀ}`. -/
theorem covMatrix_add {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (s t : ℝ) :
    covMatrix Q B (t + s) =
      covMatrix Q B t + NormedSpace.exp (t • B) * covMatrix Q B s * NormedSpace.exp (t • Bᵀ) := by
  have hcont := continuous_covIntegrand Q B
  rw [covMatrix, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 t) (hcont.intervalIntegrable t (t + s))]
  congr 1
  have hshift : ∫ τ in t..(t + s), NormedSpace.exp (τ • B) * Q * NormedSpace.exp (τ • Bᵀ) =
      ∫ σ in (0 : ℝ)..s,
        NormedSpace.exp ((σ + t) • B) * Q * NormedSpace.exp ((σ + t) • Bᵀ) := by
    simpa [zero_add, add_comm s t] using
      (intervalIntegral.integral_comp_add_right
        (fun τ : ℝ ↦ NormedSpace.exp (τ • B) * Q * NormedSpace.exp (τ • Bᵀ)) t
        (a := 0) (b := s)).symm
  rw [hshift]
  have hint : IntervalIntegrable
      (fun σ : ℝ ↦ NormedSpace.exp (σ • B) * Q * NormedSpace.exp (σ • Bᵀ)) volume 0 s :=
    hcont.intervalIntegrable 0 s
  have hintL : IntervalIntegrable
      (fun σ : ℝ ↦ NormedSpace.exp (t • B) *
        (NormedSpace.exp (σ • B) * Q * NormedSpace.exp (σ • Bᵀ))) volume 0 s :=
    ((matLeftMulCLM (NormedSpace.exp (t • B))).continuous.comp hcont).intervalIntegrable 0 s
  have hleft := (matLeftMulCLM (NormedSpace.exp (t • B))).intervalIntegral_comp_comm hint
  have hright := (matRightMulCLM (NormedSpace.exp (t • Bᵀ))).intervalIntegral_comp_comm hintL
  have hcalc : NormedSpace.exp (t • B) * covMatrix Q B s * NormedSpace.exp (t • Bᵀ) =
      ∫ σ in (0 : ℝ)..s,
        NormedSpace.exp (t • B) * (NormedSpace.exp (σ • B) * Q * NormedSpace.exp (σ • Bᵀ)) *
          NormedSpace.exp (t • Bᵀ) := by
    change (matRightMulCLM (NormedSpace.exp (t • Bᵀ)))
      ((matLeftMulCLM (NormedSpace.exp (t • B))) (covMatrix Q B s)) = _
    rw [covMatrix, ← hleft]
    dsimp only [matLeftMulCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [← hright]
    rfl
  rw [hcalc]
  refine intervalIntegral.integral_congr fun σ _ ↦ ?_
  have hB : NormedSpace.exp ((σ + t) • B) = NormedSpace.exp (t • B) * NormedSpace.exp (σ • B) := by
    rw [add_comm σ t, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left t).smul_right σ)
  have hBT : NormedSpace.exp ((σ + t) • Bᵀ) =
      NormedSpace.exp (σ • Bᵀ) * NormedSpace.exp (t • Bᵀ) := by
    rw [add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl Bᵀ).smul_left σ).smul_right t)
  simp only [hB, hBT, mul_assoc]

/-- The Hörmander hypoellipticity condition: `Q(t)` is positive definite for every `t > 0`. -/
@[expose]
def HormanderCondition {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → (covMatrix Q B t).PosDef

/-- Definitional characterization of `HormanderCondition Q B`. -/
theorem hormanderCondition_iff {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    HormanderCondition Q B ↔ ∀ t : ℝ, 0 < t → (covMatrix Q B t).PosDef :=
  Iff.rfl

/-- If `HormanderCondition Q B` holds, then `Q` is symmetric (`Q.IsHermitian`), obtained by
differentiating `t ↦ Q(t)` at `t = 0⁺`. -/
theorem HormanderCondition.isHermitian {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) : Q.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  let entryCLM (a b : Fin m) : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hd0 : HasDerivAt (covMatrix Q B) Q 0 := by
    simpa using hasDerivAt_covMatrix Q B 0
  have hdi : HasDerivAt (fun t : ℝ ↦ covMatrix Q B t j i) (Q j i) 0 :=
    (entryCLM j i).hasFDerivAt.comp_hasDerivAt 0 hd0
  have hdj : HasDerivAt (fun t : ℝ ↦ covMatrix Q B t i j) (Q i j) 0 :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt 0 hd0
  have hli := (hasDerivAt_iff_tendsto_slope.mp hdi).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun t ht ↦ ne_of_gt ht)
  have hlj := (hasDerivAt_iff_tendsto_slope.mp hdj).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun t ht ↦ ne_of_gt ht)
  refine tendsto_nhds_unique hli (hlj.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hsym := (hH t ht).isHermitian.eq
  have heij : covMatrix Q B t j i = covMatrix Q B t i j := by
    simpa using (congrFun (congrFun hsym j) i).symm
  simp [slope_def_field, covMatrix_zero, heij]

/-- If `HormanderCondition Q B` holds, then `Q` is positive semidefinite (`Q.PosSemidef`),
obtained by differentiating `t ↦ ⟨Q(t) x, x⟩ ≥ 0` at `t = 0⁺`. -/
theorem HormanderCondition.posSemidef {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) : Q.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH.isHermitian fun x ↦ ?_
  have hd0 : HasDerivAt (covMatrix Q B) Q 0 := by
    simpa using hasDerivAt_covMatrix Q B 0
  have hdq : HasDerivAt (fun t : ℝ ↦ star x ⬝ᵥ (covMatrix Q B t).mulVec x)
      (star x ⬝ᵥ Q.mulVec x) 0 :=
    (matQuadCLM x).hasFDerivAt.comp_hasDerivAt 0 hd0
  have hlq := (hasDerivAt_iff_tendsto_slope.mp hdq).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun t ht ↦ ne_of_gt ht)
  refine ge_of_tendsto hlq ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [slope_def_field, covMatrix_zero, Matrix.zero_mulVec, dotProduct_zero, sub_zero]
  exact div_nonneg ((hH t ht).posSemidef.dotProduct_mulVec_nonneg x)
    (sub_nonneg.mpr ht.le)

/-- Under the Hörmander condition, `t ↦ ⟨Q(t)x, x⟩` is strictly increasing for `x ≠ 0`. -/
theorem covMatrix_quadratic_strictMono {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t₁ t₂ : ℝ} (ht : t₁ < t₂) {x : Fin m → ℝ} (hx : x ≠ 0) :
    star x ⬝ᵥ (covMatrix Q B t₁).mulVec x < star x ⬝ᵥ (covMatrix Q B t₂).mulVec x := by
  have hs : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hsplit : covMatrix Q B t₂ =
      covMatrix Q B t₁ +
        NormedSpace.exp (t₁ • B) * covMatrix Q B (t₂ - t₁) * NormedSpace.exp (t₁ • Bᵀ) := by
    simpa only [add_sub_cancel] using covMatrix_add Q B (t₂ - t₁) t₁
  have hconj : (NormedSpace.exp (t₁ • B) * covMatrix Q B (t₂ - t₁) *
      NormedSpace.exp (t₁ • Bᵀ)).PosDef := by
    have hunit : IsUnit (NormedSpace.exp (t₁ • B)) := Matrix.isUnit_exp (t₁ • B)
    rw [← exp_smul_conjTranspose B t₁]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hunit).mpr (hH (t₂ - t₁) hs)
  have hpos := hconj.dotProduct_mulVec_pos hx
  rw [hsplit, Matrix.add_mulVec, dotProduct_add]
  linarith

/-- If `Q` is positive semidefinite and `Q(t₀)` is positive definite for some `t₀ > 0`, then
`Q(t)` is positive definite for all `t > 0`. -/
theorem hormanderCondition_iff_exists_pos {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) :
    HormanderCondition Q B ↔ ∃ t₀ : ℝ, 0 < t₀ ∧ (covMatrix Q B t₀).PosDef := by
  refine ⟨fun hH ↦ ⟨1, zero_lt_one, hH 1 zero_lt_one⟩, ?_⟩
  rintro ⟨t₀, ht₀, hpos₀⟩ t ht
  have hpsd : (covMatrix Q B t).PosSemidef := covMatrix_posSemidef hQ ht.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  have hnonneg : 0 ≤ star x ⬝ᵥ (covMatrix Q B t).mulVec x := hpsd.dotProduct_mulVec_nonneg x
  refine lt_of_le_of_ne hnonneg (fun hzero ↦ ?_)
  symm at hzero
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) volume 0 t :=
    (continuous_covIntegrand Q B).intervalIntegrable 0 t
  have hquad_int : ∫ s in (0 : ℝ)..t,
      star x ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x = 0 := by
    have hcomm := (matQuadCLM x).intervalIntegral_comp_comm hint
    change matQuadCLM x (covMatrix Q B t) = 0 at hzero
    rwa [covMatrix, ← hcomm] at hzero
  have hnonneg_fn : ∀ s : ℝ,
      0 ≤ star x ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x := by
    intro s
    have hpos_s : (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).PosSemidef := by
      simpa only [exp_smul_conjTranspose B s] using
        hQ.mul_mul_conjTranspose_same (NormedSpace.exp (s • B))
    exact hpos_s.dotProduct_mulVec_nonneg x
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ht.le
    (Filter.Eventually.of_forall hnonneg_fn)
    ((matQuadCLM x).continuous.comp (continuous_covIntegrand Q B) |>.intervalIntegrable 0 t)).mp
    hquad_int
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      Q.mulVec ((NormedSpace.exp (s • Bᵀ)).mulVec x) = 0 := by
    intro s hs
    obtain ⟨hs0, hst⟩ := hs
    have hcont_g : Continuous (fun u : ℝ ↦
        star x ⬝ᵥ (NormedSpace.exp (u • B) * Q * NormedSpace.exp (u • Bᵀ)).mulVec x) :=
      (matQuadCLM x).continuous.comp (continuous_covIntegrand Q B)
    have hgs : star x ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x = 0 := by
      by_contra hne
      have hgt : 0 < star x ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x :=
        lt_of_le_of_ne (hnonneg_fn s) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_g.continuousAt (star x ⬝ᵥ
        (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x / 2) (half_pos hgt)
      let a := max 0 (s - δ / 2)
      let b := min t (s + δ / 2)
      have hab : a < b := by
        simp only [a, b, lt_min_iff, max_lt_iff]
        refine ⟨⟨ht, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub : Set.Ioc a b ⊆ Set.Ioc 0 t :=
        Set.Ioc_subset_Ioc (le_max_left _ _) (min_le_left _ _)
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub hae
      have hmeas_pos : 0 < volume (Set.Ioc a b) := by
        simp [Real.volume_Ioc, sub_pos.mpr hab]
      have hne_ae : ∀ u ∈ Set.Ioc a b,
          star x ⬝ᵥ (NormedSpace.exp (u • B) * Q * NormedSpace.exp (u • Bᵀ)).mulVec x ≠ 0 := by
        intro u hu
        have hdist : dist u s < δ := by
          rw [Real.dist_eq, abs_lt]
          have ha1 : s - δ / 2 < u := lt_of_le_of_lt (le_max_right _ _) hu.1
          have hb1 : u ≤ s + δ / 2 := le_trans hu.2 (min_le_right _ _)
          constructor <;> linarith
        have hclose := hball hdist
        rw [Real.dist_eq, abs_lt] at hclose
        linarith [hclose.1]
      have hemp : (Set.Ioc a b ∩ {u |
          star x ⬝ᵥ (NormedSpace.exp (u • B) * Q * NormedSpace.exp (u • Bᵀ)).mulVec x ≠ 0}) =
          Set.Ioc a b := Set.inter_eq_left.mpr hne_ae
      have hzero_meas : volume (Set.Ioc a b) = 0 := by
        rw [← hemp, Set.inter_comm, ← Measure.restrict_apply' measurableSet_Ioc]
        exact hae_sub
      exact hmeas_pos.ne' hzero_meas
    have hrewrite :
        star x ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec x =
          star ((NormedSpace.exp (s • Bᵀ)).mulVec x) ⬝ᵥ
            Q.mulVec ((NormedSpace.exp (s • Bᵀ)).mulVec x) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [star_trivial]
      rw [← Matrix.mulVec_transpose, exp_smul_transpose]
    rw [hrewrite] at hgs
    exact hQ.dotProduct_mulVec_zero_iff.mp hgs
  let s₀ := t / 2
  have hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) t := ⟨half_pos ht, half_lt_self ht⟩
  have hiter (k : ℕ) (u : ℝ) :
      iteratedDeriv k (fun r : ℝ ↦ Q.mulVec ((NormedSpace.exp (r • Bᵀ)).mulVec x)) u =
        Q.mulVec (((Bᵀ) ^ k * NormedSpace.exp (u • Bᵀ)).mulVec x) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv k
          (fun r : ℝ ↦ Q.mulVec ((NormedSpace.exp (r • Bᵀ)).mulVec x)) =
          fun r : ℝ ↦ Q.mulVec (((Bᵀ) ^ k * NormedSpace.exp (r • Bᵀ)).mulVec x) :=
        funext ih
      rw [hfun]
      have hd0 : HasDerivAt (fun r : ℝ ↦ (Bᵀ) ^ k * NormedSpace.exp (r • Bᵀ))
          ((Bᵀ) ^ (k + 1) * NormedSpace.exp (u • Bᵀ)) u := by
        have h := (hasDerivAt_exp_smul Bᵀ u).const_mul ((Bᵀ) ^ k)
        simp only [← mul_assoc, ← pow_succ] at h
        exact h
      have hd := (matVecLeftCLM Q x).hasFDerivAt.comp_hasDerivAt u hd0
      exact hd.deriv
  have hzero_deriv (n : ℕ) (u : ℝ) : iteratedDeriv n (0 : ℝ → Fin m → ℝ) u = 0 := by
    induction n generalizing u with
    | zero => simp
    | succ n ihn =>
      rw [iteratedDeriv_succ]
      have hfun0 : iteratedDeriv n (0 : ℝ → Fin m → ℝ) = fun _ ↦ 0 := funext ihn
      rw [hfun0]
      exact deriv_const u (0 : Fin m → ℝ)
  have hderiv_k : ∀ k : ℕ, Q.mulVec (((Bᵀ) ^ k * NormedSpace.exp (s₀ • Bᵀ)).mulVec x) = 0 := by
    intro k
    have hev : (fun u : ℝ ↦ Q.mulVec ((NormedSpace.exp (u • Bᵀ)).mulVec x)) =ᶠ[nhds s₀] 0 :=
      Filter.Eventually.mono (IsOpen.mem_nhds isOpen_Ioo hs₀) hIoo
    have hid := hev.iteratedDeriv_eq k
    rw [hiter k s₀, hzero_deriv k s₀] at hid
    exact hid
  have hall_s : ∀ s : ℝ, Q.mulVec ((NormedSpace.exp (s • Bᵀ)).mulVec x) = 0 := by
    intro s
    have hsplit_exp : NormedSpace.exp (s • Bᵀ) =
        NormedSpace.exp ((s - s₀) • Bᵀ) * NormedSpace.exp (s₀ • Bᵀ) := by
      have : s • Bᵀ = (s - s₀) • Bᵀ + s₀ • Bᵀ := by rw [← add_smul, sub_add_cancel]
      rw [this]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl Bᵀ).smul_left _).smul_right _)
    let M₀ := NormedSpace.exp (s₀ • Bᵀ)
    let L₀ : Matrix (Fin m) (Fin m) ℝ →L[ℝ] (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ Q.mulVec ((A * M₀).mulVec x)
          map_add' := fun A₁ A₂ ↦ by simp [add_mul, Matrix.add_mulVec, Matrix.mulVec_add]
          map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec, Matrix.mulVec_smul] }
    have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((s - s₀) • Bᵀ)).map
      L₀.toAddMonoidHom L₀.continuous
    have hterm : ∀ k : ℕ, L₀ ((k.factorial⁻¹ : ℝ) • ((s - s₀) • Bᵀ) ^ k) = 0 := by
      intro k
      dsimp only [L₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [smul_pow, smul_mul_assoc, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_mul_assoc,
        Matrix.smul_mulVec, Matrix.mulVec_smul, hderiv_k k, smul_zero, smul_zero]
    have h0 := hsum.unique (hasSum_zero.congr fun s_fin ↦
      Finset.sum_congr rfl fun k _ ↦ by
        change (0 : Fin m → ℝ) = L₀ ((k.factorial⁻¹ : ℝ) • ((s - s₀) • Bᵀ) ^ k)
        exact (hterm k).symm)
    rw [hsplit_exp]
    simpa [L₀, M₀] using h0
  have hzero₀ : star x ⬝ᵥ (covMatrix Q B t₀).mulVec x = 0 := by
    have hint₀ : IntervalIntegrable
        (fun s : ℝ ↦ NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) volume 0 t₀ :=
      (continuous_covIntegrand Q B).intervalIntegrable 0 t₀
    have hcomm := (matQuadCLM x).intervalIntegral_comp_comm hint₀
    change matQuadCLM x (covMatrix Q B t₀) = 0
    rw [covMatrix, ← hcomm]
    have hcongr : ∫ s in (0 : ℝ)..t₀,
        matQuadCLM x (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) =
        ∫ _ in (0 : ℝ)..t₀, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      dsimp only [matQuadCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      simp only [star_trivial]
      rw [← Matrix.mulVec_transpose, exp_smul_transpose, hall_s s, dotProduct_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  exact (hpos₀.dotProduct_mulVec_pos hx).ne' hzero₀

/-- Algebraic identity relating `e^{-tB} Q e^{-tBᵀ}`, `Q`, and `e^{-tB} Q(t) e^{-tBᵀ}`:
`e^{-tB} Q e^{-tBᵀ} = Q - B e^{-tB} Q(t) e^{-tBᵀ} - e^{-tB} Q(t) e^{-tBᵀ} Bᵀ`. -/
theorem exp_neg_mul_cov_identity {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    NormedSpace.exp ((-t) • B) * Q * NormedSpace.exp ((-t) • Bᵀ) =
      Q - B * NormedSpace.exp ((-t) • B) * covMatrix Q B t * NormedSpace.exp ((-t) • Bᵀ) -
        NormedSpace.exp ((-t) • B) * covMatrix Q B t * NormedSpace.exp ((-t) • Bᵀ) * Bᵀ := by
  let L : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ NormedSpace.exp ((-s) • B) * Q * NormedSpace.exp ((-s) • Bᵀ)
  let M : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ NormedSpace.exp ((-s) • B) * covMatrix Q B s * NormedSpace.exp ((-s) • Bᵀ)
  let R : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ Q - B * M s - M s * Bᵀ
  have hL : ∀ s : ℝ, HasDerivAt L (-B * L s - L s * Bᵀ) s := by
    intro s
    have hd1 := (hasDerivAt_exp_neg_smul B s).mul_const Q
    have hd2 := hd1.mul (hasDerivAt_exp_neg_smul Bᵀ s)
    convert hd2 using 1
    have hcomm : Commute (NormedSpace.exp ((-s) • Bᵀ)) Bᵀ :=
      ((Commute.refl Bᵀ).smul_left (-s)).exp_left
    simp only [L, mul_assoc, neg_mul, mul_neg, sub_eq_add_neg]
    rw [hcomm.eq]
  have hM : ∀ s : ℝ, HasDerivAt M (-B * M s + Q - M s * Bᵀ) s := by
    intro s
    have hd1 := (hasDerivAt_exp_neg_smul B s).mul (hasDerivAt_covMatrix Q B s)
    have hd2 := hd1.mul (hasDerivAt_exp_neg_smul Bᵀ s)
    convert hd2 using 1
    have hcancel1 : NormedSpace.exp ((-s) • B) * NormedSpace.exp (s • B) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_neg_mul_exp (s • B)
    have hcancel2 : NormedSpace.exp (s • Bᵀ) * NormedSpace.exp ((-s) • Bᵀ) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_mul_exp_neg (s • Bᵀ)
    have hcomm : Commute (NormedSpace.exp ((-s) • Bᵀ)) Bᵀ :=
      ((Commute.refl Bᵀ).smul_left (-s)).exp_left
    simp only [M, Pi.mul_apply, mul_assoc, neg_mul, mul_neg, sub_eq_add_neg]
    rw [← mul_assoc (NormedSpace.exp ((-s) • B)) (NormedSpace.exp (s • B)), hcancel1, one_mul,
      add_mul, mul_assoc Q, hcancel2, mul_one, hcomm.eq]
    simp only [neg_mul, mul_assoc]
  have hR : ∀ s : ℝ, HasDerivAt R (-B * R s - R s * Bᵀ) s := by
    intro s
    have hd1 : HasDerivAt (fun u ↦ Q - B * M u) (-(B * (-B * M s + Q - M s * Bᵀ))) s := by
      convert (hasDerivAt_const s Q).sub ((hM s).const_mul B) using 1
      simp
    have hd2 : HasDerivAt R
        (-(B * (-B * M s + Q - M s * Bᵀ)) - (-B * M s + Q - M s * Bᵀ) * Bᵀ) s :=
      hd1.sub ((hM s).mul_const Bᵀ)
    convert hd2 using 1
    simp only [R, mul_sub, sub_mul, mul_add, add_mul, mul_assoc, neg_mul, mul_neg]
    abel
  let D : ℝ → Matrix (Fin m) (Fin m) ℝ := fun s ↦ L s - R s
  have hD : ∀ s : ℝ, HasDerivAt D (-B * D s - D s * Bᵀ) s := by
    intro s
    convert (hL s).sub (hR s) using 1
    simp only [D, mul_sub, sub_mul]
    abel
  let E : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ NormedSpace.exp (s • B) * D s * NormedSpace.exp (s • Bᵀ)
  have hE : ∀ s : ℝ, HasDerivAt E 0 s := by
    intro s
    have hd1 := (hasDerivAt_exp_smul B s).mul (hD s)
    have hd2 := hd1.mul (hasDerivAt_exp_smul Bᵀ s)
    convert hd2 using 1
    have hcommB : Commute B (NormedSpace.exp (s • B)) :=
      ((Commute.refl B).smul_right s).exp_right
    have hcommBT : Commute (NormedSpace.exp (s • Bᵀ)) Bᵀ :=
      ((Commute.refl Bᵀ).smul_left s).exp_left
    simp only [Pi.mul_apply, mul_sub, sub_mul, add_mul, mul_assoc, neg_mul, mul_neg]
    rw [← mul_assoc B, hcommB.eq, mul_assoc (NormedSpace.exp (s • B)), ← hcommBT.eq]
    abel
  have hE_const : E t = E 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0
  have hE0 : E 0 = 0 := by
    simp [E, D, L, R, M, covMatrix_zero]
  rw [hE0] at hE_const
  have hD_t : D t = 0 := by
    have h1 := congrArg (fun X ↦ NormedSpace.exp ((-t) • B) * X * NormedSpace.exp ((-t) • Bᵀ))
      hE_const
    have hcancel1 : NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_neg_mul_exp (t • B)
    have hcancel2 : NormedSpace.exp (t • Bᵀ) * NormedSpace.exp ((-t) • Bᵀ) = 1 := by
      rw [neg_smul]
      exact Matrix.exp_mul_exp_neg (t • Bᵀ)
    have hcalc : NormedSpace.exp ((-t) • B) * E t * NormedSpace.exp ((-t) • Bᵀ) = D t := by
      calc NormedSpace.exp ((-t) • B) * E t * NormedSpace.exp ((-t) • Bᵀ)
          = (NormedSpace.exp ((-t) • B) * NormedSpace.exp (t • B)) * D t *
              (NormedSpace.exp (t • Bᵀ) * NormedSpace.exp ((-t) • Bᵀ)) := by
            simp only [E, mul_assoc]
        _ = D t := by rw [hcancel1, hcancel2, one_mul, mul_one]
    rw [hcalc] at h1
    simpa using h1
  dsimp only [D, L, R, M] at hD_t
  simp only [mul_assoc] at hD_t ⊢
  exact sub_eq_zero.mp hD_t

end Covariance

section Generator

/-- The spatial differential operator `𝓛 φ(x) = i tr(Q ∇² φ(x)) + ⟨B x, ∇ φ(x)⟩`. -/
noncomputable def schrodingerDriftOp {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  Complex.I * ∑ i : Fin m, ∑ j : Fin m,
    (Q i j : ℂ) * fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) +
  ∑ i : Fin m, ((B.mulVec x.ofLp i : ℝ) : ℂ) * fderiv ℝ φ x (EuclideanSpace.single i 1)

/-- Definitional expansion of `schrodingerDriftOp`. -/
theorem schrodingerDriftOp_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerDriftOp Q B φ x =
      Complex.I * ∑ i : Fin m, ∑ j : Fin m,
        (Q i j : ℂ) * fderiv ℝ (fun y ↦ fderiv ℝ φ y (EuclideanSpace.single j 1)) x
          (EuclideanSpace.single i 1) +
      ∑ i : Fin m, ((B.mulVec x.ofLp i : ℝ) : ℂ) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  simp only [schrodingerDriftOp]

/-- The `i`-th partial derivative as a continuous `ℂ`-linear map on Schwartz space. -/
noncomputable def partialDerivSchwartz (m : ℕ) (i : Fin m) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  SchwartzMap.evalCLM ℂ (EuclideanSpace ℝ (Fin m)) ℂ (EuclideanSpace.single i 1) ∘L
    SchwartzMap.fderivCLM ℂ (EuclideanSpace ℝ (Fin m)) ℂ

@[simp]
theorem partialDerivSchwartz_apply (m : ℕ) (i : Fin m)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    partialDerivSchwartz m i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  simp only [partialDerivSchwartz, ContinuousLinearMap.comp_apply]
  rfl

/-- The `i`-th linear drift coordinate `x ↦ (B x)_i` as a continuous `ℝ`-linear map into `ℂ`. -/
noncomputable def driftCoeffCLM {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ((B.mulVec x.ofLp i : ℝ) : ℂ)
      map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun r x ↦ by simp [Matrix.mulVec_smul] }

/-- The `i`-th linear drift coordinate `x ↦ (B x)_i` has temperate growth. -/
theorem hasTemperateGrowth_driftCoeff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    Function.HasTemperateGrowth
      (fun x : EuclideanSpace ℝ (Fin m) ↦ ((B.mulVec x.ofLp i : ℝ) : ℂ)) :=
  (driftCoeffCLM B i).hasTemperateGrowth

/-- The differential generator `𝓛` acting continuously on Schwartz space `𝓢(ℝ^m, ℂ)`. -/
noncomputable def schrodingerDriftOpSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  Complex.I • ∑ i : Fin m, ∑ j : Fin m,
    (Q i j : ℂ) • (partialDerivSchwartz m i ∘L partialDerivSchwartz m j) +
  ∑ i : Fin m,
    SchwartzMap.smulLeftCLM ℂ (fun x ↦ ((B.mulVec x.ofLp i : ℝ) : ℂ)) ∘L
      partialDerivSchwartz m i

/-- Definitional expansion of `schrodingerDriftOpSchwartz Q B φ`. -/
theorem schrodingerDriftOpSchwartz_def {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    schrodingerDriftOpSchwartz Q B φ =
      (Complex.I • ∑ i : Fin m, ∑ j : Fin m,
        (Q i j : ℂ) • (partialDerivSchwartz m i ∘L partialDerivSchwartz m j)) φ +
      (∑ i : Fin m,
        SchwartzMap.smulLeftCLM ℂ (fun x ↦ ((B.mulVec x.ofLp i : ℝ) : ℂ)) ∘L
          partialDerivSchwartz m i) φ := by
  simp only [schrodingerDriftOpSchwartz, add_apply]

@[simp]
theorem schrodingerDriftOpSchwartz_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerDriftOpSchwartz Q B φ x = schrodingerDriftOp Q B ⇑φ x := by
  simp only [schrodingerDriftOpSchwartz, schrodingerDriftOp, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_driftCoeff B i), smul_eq_mul,
    partialDerivSchwartz_apply]

end Generator

section KernelAndDistortion

/-- The oscillatory Schrödinger fundamental kernel `𝒮(x, y, t)` for `t > 0`. -/
noncomputable def schrodingerKernel {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℂ :=
  (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
    ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
    Complex.exp (Complex.I *
      ((star (y.ofLp - x.ofLp) ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec (y.ofLp - x.ofLp) : ℝ) : ℂ) / 4)

/-- Definitional expansion of `schrodingerKernel`. -/
theorem schrodingerKernel_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    schrodingerKernel Q B x y t =
      (((4 * Real.pi : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (m : ℂ) * Real.pi / 4) *
        ((Real.sqrt (covMatrix Q B t).det : ℝ) : ℂ)⁻¹ *
        Complex.exp (Complex.I *
          ((star (y.ofLp - x.ofLp) ⬝ᵥ (covMatrix Q B t)⁻¹.mulVec (y.ofLp - x.ofLp) : ℝ) : ℂ) /
            4) := by
  simp only [schrodingerKernel]

/-- The Schrödinger solution operator `𝒯(t)`, given by integration against
`𝒮(e^{tB} x, y, t)` for `t > 0` and returning `φ x` for `t ≤ 0`. -/
noncomputable def schrodingerSemigroup {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  if 0 < t then
    ∫ y : EuclideanSpace ℝ (Fin m),
      schrodingerKernel Q B (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t * φ y
  else
    φ x

@[simp]
theorem schrodingerSemigroup_pos {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroup Q B t φ x =
      ∫ y : EuclideanSpace ℝ (Fin m),
        schrodingerKernel Q B (WithLp.toLp 2 ((NormedSpace.exp (t • B)).mulVec x.ofLp)) y t *
          φ y :=
  ite_eq_left_iff.mpr fun h ↦ (h ht).elim

@[simp]
theorem schrodingerSemigroup_of_nonpos {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) {t : ℝ}
    (ht : t ≤ 0) (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroup Q B t φ x = φ x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)

/-- Evaluation of `schrodingerSemigroup` at `t = 0`: `𝒯(0) φ(x) = φ(x)`. -/
theorem schrodingerSemigroup_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℂ) (x : EuclideanSpace ℝ (Fin m)) :
    schrodingerSemigroup Q B 0 φ x = φ x :=
  schrodingerSemigroup_of_nonpos Q B le_rfl φ x

/-- The spatial distortion matrix `K(t) = 4π t⁻¹ Q(t) e^{-tB}`. -/
noncomputable def spatialDistortion {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  (4 * Real.pi * t⁻¹) • (covMatrix Q B t * NormedSpace.exp ((-t) • B))

/-- Definitional expansion of `spatialDistortion`. -/
theorem spatialDistortion_apply {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    spatialDistortion Q B t =
      (4 * Real.pi * t⁻¹) • (covMatrix Q B t * NormedSpace.exp ((-t) • B)) := by
  simp only [spatialDistortion]

/-- Determinant of the spatial distortion matrix:
`det K(t) = (4π)^m t^{-m} e^{-t tr B} det Q(t)`. -/
theorem det_spatialDistortion {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    (spatialDistortion Q B t).det =
      (4 * Real.pi) ^ m * t ^ (-(m : ℤ)) * Real.exp (-t * B.trace) * (covMatrix Q B t).det := by
  rw [spatialDistortion, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, det_exp_smul,
    mul_pow, inv_pow, ← zpow_natCast t m, ← zpow_neg]
  ring

/-- Under the Hörmander condition, `det K(t) > 0` for all `t > 0`. -/
theorem det_spatialDistortion_pos {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    0 < (spatialDistortion Q B t).det := by
  rw [det_spatialDistortion]
  have h1 : 0 < (4 * Real.pi) ^ m := by positivity
  have h2 : 0 < t ^ (-(m : ℤ)) := zpow_pos ht _
  have h3 : 0 < Real.exp (-t * B.trace) := Real.exp_pos _
  have h4 : 0 < (covMatrix Q B t).det := (hH t ht).det_pos
  positivity

/-- Under the Hörmander condition, `K(t)` is invertible for every `t > 0`. -/
theorem isUnit_spatialDistortion {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t) :
    IsUnit (spatialDistortion Q B t) :=
  (Matrix.isUnit_iff_isUnit_det (spatialDistortion Q B t)).mpr
    (Ne.isUnit (det_spatialDistortion_pos hH ht).ne')

end KernelAndDistortion

end Papers.arxiv_2406_04441
