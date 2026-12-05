module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrizio Neff, Sebastian Holthause, Sergey
   N. Korobeynikov, Ionel-Dumitrel Ghiba, Robert J. Martin, "A natural requirement for objective
   corotational rates -- on structure preserving corotational rates", arXiv:2409.19707 (v1),
   https://arxiv.org/abs/2409.19707. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19707.Defs

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Spatial Strain Tensors and Structure-Preserving Positivity

Formalization of Section 1.3 (excluding Section 1.3.1, which is in `SethHillRates.lean`) of
`arXiv:2409.19707v1` under standard Lean axioms: 1D stretch motivation and Remark 1.5
(`oneDim_deriv_mul_sq_pos_iff`, `deriv_comp_scale_mul_deriv`, `oneDim_rate_pos_iff_deriv_pos`,
`oneDim_hasDerivAt_rate_pos_iff`, `oneDim_forall_curve_rate_pos_iff`), primary vs. isotropic
tensor functions (`Remark 1.4`), Daleckii–Krein positivity in `Sym_4^{++}(6)` and invertibility
equivalence, positivity of the Zaremba–Jaumann, Green–Naghdi, and logarithmic rate operators,
`Conjecture 1.8`, `Remark 1.9`, `Proposition 1.10`, and `Remark 1.11`
(`zarembaJaumannOp_spatialStrain_rate_pos`).

## Formalization Notes

None (Section 1.3.1 errata are formalized in `SethHillRates.lean`).
-/

public section

namespace Papers.arxiv_2409_19707

open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace

private lemma coe_smul_sym3 (r : ℝ) (S : Sym3) : ((r • S : Sym3) : Mat3) = r • (S : Mat3) := rfl
private lemma sym3_coe_ne_zero {S : Sym3} (hS : S ≠ 0) : (S : Mat3) ≠ 0 :=
  fun h0 ↦ hS (Subtype.ext h0)
private lemma frobenius_inner_smul_left_real (r : ℝ) (X Y : Mat3) :
    ⟪r • X, Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by simpa using Matrix.frobenius_inner_smul_left r X Y

/-! ### One-Dimensional Motivation and Logarithmic Stretch Representation -/

private lemma differentiableAt_of_isStronglyMonotoneScale {e : ℝ → ℝ}
    (he : IsStronglyMonotoneScale e) {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ e x :=
  (((isStronglyMonotoneScale_iff e).mp he).1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt
    one_ne_zero

/-- Pointwise quadratic characterization of a strictly positive scalar derivative. -/
theorem oneDim_deriv_mul_sq_pos_iff (e : ℝ → ℝ) (ℓ : ℝ) :
    (∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ↔ 0 < deriv e ℓ := by
  refine ⟨fun h ↦ by simpa using h 1 one_ne_zero, fun h ℓ' hℓ' ↦ ?_⟩
  rw [mul_assoc]; exact mul_pos h (mul_self_pos.mpr hℓ')

/-- Chain-rule product identity along a differentiable 1D stretch curve `ℓ`. -/
theorem deriv_comp_scale_mul_deriv {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : DifferentiableAt ℝ e (ℓ t)) (hℓ : DifferentiableAt ℝ ℓ t) :
    deriv (e ∘ ℓ) t * deriv ℓ t = deriv e (ℓ t) * deriv ℓ t * deriv ℓ t := by
  rw [deriv_comp t he hℓ]

/-- Positivity of `deriv (e ∘ ℓ) t * deriv ℓ t` for `deriv ℓ t ≠ 0` iff `0 < deriv e (ℓ t)`. -/
theorem oneDim_rate_pos_iff_deriv_pos {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : DifferentiableAt ℝ e (ℓ t)) (hℓ : DifferentiableAt ℝ ℓ t) (hℓ' : deriv ℓ t ≠ 0) :
    0 < deriv (e ∘ ℓ) t * deriv ℓ t ↔ 0 < deriv e (ℓ t) := by
  rw [deriv_comp_scale_mul_deriv he hℓ, mul_assoc]
  exact mul_pos_iff_of_pos_right (mul_self_pos.mpr hℓ')

/-- Curve-derivative form of 1D rate positivity along `HasDerivAt ℓ ℓ' t` with `ℓ' ≠ 0`. -/
theorem oneDim_hasDerivAt_rate_pos_iff {e ℓ : ℝ → ℝ} {ℓ' t : ℝ}
    (he : DifferentiableAt ℝ e (ℓ t)) (hℓ : HasDerivAt ℓ ℓ' t) (hℓ' : ℓ' ≠ 0) :
    0 < deriv (e ∘ ℓ) t * ℓ' ↔ 0 < deriv e (ℓ t) := by
  rw [← hℓ.deriv]; exact oneDim_rate_pos_iff_deriv_pos he hℓ.differentiableAt (hℓ.deriv.symm ▸ hℓ')

/-- Quantifying over differentiable stretch curves through `ℓ₀` recovers `0 < deriv e ℓ₀`. -/
theorem oneDim_forall_curve_rate_pos_iff {e : ℝ → ℝ} {ℓ₀ t : ℝ} (he : DifferentiableAt ℝ e ℓ₀) :
    (∀ ℓ : ℝ → ℝ, DifferentiableAt ℝ ℓ t → ℓ t = ℓ₀ → deriv ℓ t ≠ 0 →
      0 < deriv (e ∘ ℓ) t * deriv ℓ t) ↔ 0 < deriv e ℓ₀ := by
  refine ⟨fun h ↦ ?_, fun hpos ℓ hℓ hℓ0 hℓ' ↦
    (oneDim_rate_pos_iff_deriv_pos (hℓ0 ▸ he) hℓ hℓ').mpr (hℓ0 ▸ hpos)⟩
  let ℓ : ℝ → ℝ := fun s ↦ s + (ℓ₀ - t)
  have hd : HasDerivAt ℓ 1 t := (hasDerivAt_id t).add_const (ℓ₀ - t)
  have hℓ0 : ℓ t = ℓ₀ := add_sub_cancel t ℓ₀
  have hne : deriv ℓ t ≠ 0 := by rw [hd.deriv]; exact one_ne_zero
  have hpos := (oneDim_rate_pos_iff_deriv_pos (hℓ0 ▸ he) hd.differentiableAt hne).mp
    (h ℓ hd.differentiableAt hℓ0 hne)
  rwa [hℓ0] at hpos

/-- For `IsSpatialStrainScale e` and `0 < ℓ t`, `deriv (e ∘ ℓ) t = 0 ↔ deriv ℓ t = 0`. -/
theorem deriv_comp_spatialStrainScale_eq_zero_iff {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : IsSpatialStrainScale e) (hℓ : DifferentiableAt ℝ ℓ t) (hpos : 0 < ℓ t) :
    deriv (e ∘ ℓ) t = 0 ↔ deriv ℓ t = 0 := by
  have he_mono := ((isSpatialStrainScale_iff e).mp he).1
  have hde_pos := ((isStronglyMonotoneScale_iff e).mp he_mono).2 (ℓ t) hpos
  rw [deriv_comp t (differentiableAt_of_isStronglyMonotoneScale he_mono hpos) hℓ, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hde_pos.ne', Or.inr⟩

/-- Normalization of a spatial strain scale along a positive curve: `e (ℓ t) = 0 ↔ ℓ t = 1`. -/
theorem spatialStrainScale_comp_eq_zero_iff {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : IsSpatialStrainScale e) (hpos : 0 < ℓ t) : e (ℓ t) = 0 ↔ ℓ t = 1 :=
  he.eq_zero_iff_of_pos hpos

/-- Local vanishing `e (ℓ s) = 0` for `0 < ℓ s` forces `ℓ t = 1` and `deriv ℓ t = 0`. -/
theorem deriv_zero_of_eventually_spatialStrainScale_eq_zero {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : IsSpatialStrainScale e) (hpos : ∀ᶠ s in nhds t, 0 < ℓ s)
    (hzero : ∀ᶠ s in nhds t, e (ℓ s) = 0) : ℓ t = 1 ∧ deriv ℓ t = 0 := by
  have h1 : ∀ᶠ s in nhds t, ℓ s = 1 :=
    (hpos.and hzero).mono fun _ ⟨hp, hz⟩ ↦ (he.eq_zero_iff_of_pos hp).mp hz
  exact ⟨h1.self_of_nhds, ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h1).deriv⟩

/-- Normalization `logScaleRep e 0 = 0` of a spatial strain scale in logarithmic stretch. -/
theorem logScaleRep_zero_of_isSpatialStrainScale {e : ℝ → ℝ}
    (he : IsSpatialStrainScale e) : logScaleRep e 0 = 0 := by
  rw [logScaleRep_apply, Real.exp_zero, ((isSpatialStrainScale_iff e).mp he).2]

/-- Global `C¹` smoothness of `logScaleRep e` on `ℝ` for any `IsStronglyMonotoneScale e`. -/
theorem contDiff_logScaleRep {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e) :
    ContDiff ℝ 1 (logScaleRep e) := by
  rw [logScaleRep_def]
  exact ((isStronglyMonotoneScale_iff e).mp he).1.comp_contDiff Real.contDiff_exp Real.exp_pos

/-- Derivative of `logScaleRep e` at an arbitrary logarithmic stretch `y : ℝ`. -/
theorem deriv_logScaleRep {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e) (y : ℝ) :
    deriv (logScaleRep e) y = Real.exp y * deriv e (Real.exp y) := by
  have hd : HasDerivAt (logScaleRep e) (deriv e (Real.exp y) * Real.exp y) y := by
    rw [logScaleRep_def]
    exact (differentiableAt_of_isStronglyMonotoneScale he (Real.exp_pos y)).hasDerivAt.comp y
      (Real.hasDerivAt_exp y)
  rw [hd.deriv, mul_comm]

/-- Strict positivity of `deriv (logScaleRep e) y` across all `y : ℝ`. -/
theorem deriv_logScaleRep_pos {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e) (y : ℝ) :
    0 < deriv (logScaleRep e) y := by
  rw [deriv_logScaleRep he y]
  exact mul_pos (Real.exp_pos y) (((isStronglyMonotoneScale_iff e).mp he).2 _ (Real.exp_pos y))

/-- Evaluation of `deriv (logScaleRep e)` at `Real.log ℓ` for `0 < ℓ`. -/
theorem deriv_logScaleRep_log {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    deriv (logScaleRep e) (Real.log ℓ) = ℓ * deriv e ℓ := by
  rw [deriv_logScaleRep he (Real.log ℓ), Real.exp_log hℓ]

/-- Chain-rule formula for `s ↦ logScaleRep e (Real.log (ℓ s))` in terms of `deriv ℓ t / ℓ t`. -/
theorem deriv_comp_logScaleRep_log {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : IsStronglyMonotoneScale e) (hℓ : DifferentiableAt ℝ ℓ t) (hpos : 0 < ℓ t) :
    deriv (fun s ↦ logScaleRep e (Real.log (ℓ s))) t =
      deriv (logScaleRep e) (Real.log (ℓ t)) * (deriv ℓ t / ℓ t) :=
  (((contDiff_logScaleRep he).differentiable one_ne_zero _).hasDerivAt.comp t
    (hℓ.hasDerivAt.log hpos.ne')).deriv

/-- Quadratic characterization of positivity of `deriv (logScaleRep e) (Real.log ℓ)`. -/
theorem oneDim_logScaleRep_rate_pos_iff (e : ℝ → ℝ) (ℓ : ℝ) :
    (∀ dBar : ℝ, dBar ≠ 0 → 0 < deriv (logScaleRep e) (Real.log ℓ) * dBar * dBar) ↔
      0 < deriv (logScaleRep e) (Real.log ℓ) :=
  oneDim_deriv_mul_sq_pos_iff (logScaleRep e) (Real.log ℓ)

/-- Logarithmic curve rate positivity for `deriv ℓ t / ℓ t ≠ 0`. -/
theorem oneDim_logScaleRep_curve_rate_pos_iff {e ℓ : ℝ → ℝ} {t : ℝ}
    (he : IsStronglyMonotoneScale e) (hℓ : DifferentiableAt ℝ ℓ t) (hpos : 0 < ℓ t)
    (hdBar : deriv ℓ t / ℓ t ≠ 0) :
    0 < deriv (fun s ↦ logScaleRep e (Real.log (ℓ s))) t * (deriv ℓ t / ℓ t) ↔
      0 < deriv (logScaleRep e) (Real.log (ℓ t)) := by
  rw [deriv_comp_logScaleRep_log he hℓ hpos, mul_assoc]
  exact mul_pos_iff_of_pos_right (mul_self_pos.mpr hdBar)

/-! ### Primary Matrix Functions vs. Isotropic Tensor Functions -/

/-- The identity scale induces the identity primary matrix function on `Sym3`. -/
@[simp, grind =] theorem primarySymFun_id (B : Sym3) : primarySymFun id B = B :=
  Subtype.ext <| by rw [coe_primarySymFun]; exact cfc_id' ℝ (B : Mat3)

/-- On positive-semidefinite tensors, `primarySymFun Real.sqrt` agrees with `CFC.sqrt`. -/
theorem coe_primarySymFun_sqrt {B : Sym3} (hB : B ∈ SymPosSemidef3) :
    (primarySymFun Real.sqrt B : Mat3) = CFC.sqrt (B : Mat3) := by
  have hnn : 0 ≤ (B : Mat3) := ((mem_symPosSemidef3_iff B).mp hB).nonneg
  let S : Mat3 := cfc Real.sqrt (B : Mat3)
  have hS_sq : S * S = (B : Mat3) := by
    dsimp only [S]
    have hc : cfc (fun x : ℝ ↦ Real.sqrt x * Real.sqrt x) (B : Mat3) =
        cfc (fun x : ℝ ↦ x) (B : Mat3) :=
      cfc_congr fun x hx ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hnn hx)
    rw [← cfc_mul Real.sqrt Real.sqrt (B : Mat3), hc, cfc_id' ℝ (B : Mat3)]
  rw [coe_primarySymFun]
  exact ((CFC.sqrt_eq_iff (B : Mat3) S hnn (cfc_nonneg fun x _ ↦ Real.sqrt_nonneg x)).mpr
    hS_sq).symm

/-- Isotropic tensor map `B ↦ (det B) • I` on `Sym3`, which is not a primary matrix function. -/
def detIdSymFun (B : Sym3) : Sym3 := (B : Mat3).det • sym3One
theorem detIdSymFun_def : detIdSymFun = fun B : Sym3 ↦ (B : Mat3).det • sym3One := by rfl
theorem detIdSymFun_apply (B : Sym3) :
    detIdSymFun B = (B : Mat3).det • sym3One := by rfl
@[simp, grind =] theorem coe_detIdSymFun (B : Sym3) :
    (detIdSymFun B : Mat3) = (B : Mat3).det • (1 : Mat3) := by
  rw [detIdSymFun_apply, coe_smul_sym3, coe_sym3One]

/-- `detIdSymFun` is orthogonally equivariant (`IsIsotropicSymFun`). -/
theorem isIsotropicSymFun_detIdSymFun : IsIsotropicSymFun detIdSymFun := by
  rw [isIsotropicSymFun_iff]; intro Q B
  have hQQT : (Q : Mat3) * (Q : Mat3)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp Q.2
  have hdet : (conjSym3 (Q : Mat3) B : Mat3).det = (B : Mat3).det := by
    rw [coe_conjSym3, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hQQT,
      Matrix.det_one, one_mul]
  rw [coe_detIdSymFun, coe_detIdSymFun, hdet, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    hQQT]

/-- `detIdSymFun` does not coincide with `primarySymFun e` on `SymPosDef3` for any scale `e`. -/
theorem not_exists_primarySymFun_eq_detIdSymFun_on_symPosDef3 :
    ¬ ∃ e : ℝ → ℝ, ∀ B ∈ SymPosDef3, detIdSymFun B = primarySymFun e B := by
  rintro ⟨e, he⟩
  let d₁ : Fin 3 → ℝ := ![1, 1, 1]; let d₂ : Fin 3 → ℝ := ![2, 1, 1]
  let B₁ : Sym3 := ⟨Matrix.diagonal d₁, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal d₁)⟩
  let B₂ : Sym3 := ⟨Matrix.diagonal d₂, mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal d₂)⟩
  have hB₁ : B₁ ∈ SymPosDef3 := by
    rw [mem_symPosDef3_iff, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [d₁]
  have hB₂ : B₂ ∈ SymPosDef3 := by
    rw [mem_symPosDef3_iff, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num [d₂]
  have h1 := congrFun (congrFun (congrArg Subtype.val (he B₁ hB₁)) 1) 1
  have h2 := congrFun (congrFun (congrArg Subtype.val (he B₂ hB₂)) 1) 1
  rw [coe_detIdSymFun, coe_primarySymFun, cfc_diagonal_real] at h1 h2
  simp only [B₁, B₂, Matrix.det_diagonal, Fin.prod_univ_three, Matrix.smul_apply, Matrix.one_apply,
    ite_true, Matrix.diagonal_apply_eq, Function.comp_apply, smul_eq_mul, d₁, d₂,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  linarith

/-- Global corollary: `detIdSymFun` is not equal to `primarySymFun e` for any `e : ℝ → ℝ`. -/
theorem not_exists_primarySymFun_eq_detIdSymFun : ¬ ∃ e : ℝ → ℝ, detIdSymFun = primarySymFun e :=
  fun ⟨e, he⟩ ↦ not_exists_primarySymFun_eq_detIdSymFun_on_symPosDef3 ⟨e, fun B _ ↦ congrFun he B⟩

/-! ### Daleckii–Krein Positivity and Invertibility Equivalence -/

private lemma eig_pos {B : Sym3} (hB : B ∈ SymPosDef3) (hH : (B : Mat3).IsHermitian) (i : Fin 3) :
    0 < hH.eigenvalues i := by
  have hsub : hH = ((mem_symPosDef3_iff B).mp hB).1 := Subsingleton.elim _ _
  exact hsub ▸ ((mem_symPosDef3_iff B).mp hB).eigenvalues_pos i
private lemma unitary_mul_transpose_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3) * (U : Mat3)ᵀ = 1 := mem_orthogonalGroup_fin3_iff.mp U.2
private lemma transpose_unitary_mul_self {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    (U : Mat3)ᵀ * (U : Mat3) = 1 := mem_orthogonalGroup_fin3_iff'.mp U.2
private lemma conj_T_mul (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    (U : Mat3)ᵀ * (X * Y) * (U : Mat3) =
      ((U : Mat3)ᵀ * X * (U : Mat3)) * ((U : Mat3)ᵀ * Y * (U : Mat3)) := by
  calc (U : Mat3)ᵀ * (X * Y) * (U : Mat3)
      = (U : Mat3)ᵀ * X * ((U : Mat3) * (U : Mat3)ᵀ) * Y * (U : Mat3) := by
          rw [unitary_mul_transpose_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
private lemma conj_mul (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    ((U : Mat3) * X * (U : Mat3)ᵀ) * ((U : Mat3) * Y * (U : Mat3)ᵀ) =
      (U : Mat3) * (X * Y) * (U : Mat3)ᵀ := by
  calc ((U : Mat3) * X * (U : Mat3)ᵀ) * ((U : Mat3) * Y * (U : Mat3)ᵀ)
      = (U : Mat3) * X * ((U : Mat3)ᵀ * (U : Mat3)) * Y * (U : Mat3)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = _ := by rw [transpose_unitary_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma eq_eigenvectorUnitary_mul_diagonal {B : Sym3} (hH : (B : Mat3).IsHermitian) :
    (B : Mat3) = (hH.eigenvectorUnitary : Mat3) * Matrix.diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Mat3)ᵀ := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_inv, Unitary.coe_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
private lemma coe_primarySymFun_eq_eigenvectorUnitary (f : ℝ → ℝ) (B : Sym3)
    (hH : (B : Mat3).IsHermitian) :
    (primarySymFun f B : Mat3) = (hH.eigenvectorUnitary : Mat3) *
      Matrix.diagonal (f ∘ hH.eigenvalues) * (hH.eigenvectorUnitary : Mat3)ᵀ := by
  have hBeq : B = conjSym3 (hH.eigenvectorUnitary : Mat3)
      ⟨Matrix.diagonal hH.eigenvalues,
        mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal hH.eigenvalues)⟩ :=
    Subtype.ext (by rw [coe_conjSym3]; exact eq_eigenvectorUnitary_mul_diagonal hH)
  exact (congrArg (fun Y : Sym3 ↦ (primarySymFun f Y : Mat3)) hBeq).trans
    (coe_primarySymFun_conj_diagonal f hH.eigenvectorUnitary hH.eigenvalues)
private lemma frobenius_inner_conj_unitary (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    ⟪(U : Mat3) * X * (U : Mat3)ᵀ, Y⟫_ℝ = ⟪X, (U : Mat3)ᵀ * Y * (U : Mat3)⟫_ℝ := by
  rw [frobenius_inner_mat3_eq_trace_transpose_mul, frobenius_inner_mat3_eq_trace_transpose_mul]
  calc (((U : Mat3) * X * (U : Mat3)ᵀ)ᵀ * Y).trace
      = ((U : Mat3) * (Xᵀ * (U : Mat3)ᵀ * Y)).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = ((Xᵀ * (U : Mat3)ᵀ * Y) * (U : Mat3)).trace := Matrix.trace_mul_comm _ _
    _ = (Xᵀ * ((U : Mat3)ᵀ * Y * (U : Mat3))).trace := by simp only [Matrix.mul_assoc]
private lemma inner_eq_sum_unitary (U : Matrix.unitaryGroup (Fin 3) ℝ) (X Y : Mat3) :
    ⟪X, Y⟫_ℝ = ∑ i : Fin 3, ∑ j : Fin 3,
      ((U : Mat3)ᵀ * X * (U : Mat3)) i j * ((U : Mat3)ᵀ * Y * (U : Mat3)) i j := by
  have hX : X = (U : Mat3) * ((U : Mat3)ᵀ * X * (U : Mat3)) * (U : Mat3)ᵀ := by
    calc X = ((U : Mat3) * (U : Mat3)ᵀ) * X * ((U : Mat3) * (U : Mat3)ᵀ) := by
            rw [unitary_mul_transpose_self, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hX]
  rw [frobenius_inner_conj_unitary U, Matrix.frobenius_inner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma conj_transpose_unitary_eq_zero_iff (U : Matrix.unitaryGroup (Fin 3) ℝ) (X : Mat3) :
    (U : Mat3)ᵀ * X * (U : Mat3) = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  calc X = ((U : Mat3) * (U : Mat3)ᵀ) * X * ((U : Mat3) * (U : Mat3)ᵀ) := by
          rw [unitary_mul_transpose_self, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Mat3) * ((U : Mat3)ᵀ * X * (U : Mat3)) * (U : Mat3)ᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
private lemma dividedDiffMatrix_pos_of_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn f s) (hderiv : ∀ x ∈ s, 0 < deriv f x) {A : Sym3}
    (hA : (A : Mat3).IsHermitian) (heig : ∀ i : Fin 3, hA.eigenvalues i ∈ s) (i j : Fin 3) :
    0 < Matrix.dividedDiffMatrix f (A : Mat3) hA i j := by
  rw [Matrix.dividedDiffMatrix_apply]
  rcases lt_trichotomy (hA.eigenvalues i) (hA.eigenvalues j) with hlt | heq | hgt
  · rw [dslope_of_ne f hlt.ne', slope_def_field]
    exact div_pos (sub_pos.mpr (hmono (heig i) (heig j) hlt)) (sub_pos.mpr hlt)
  · rw [heq, dslope_same]; exact hderiv _ (heig j)
  · rw [dslope_of_ne f hgt.ne, slope_def_field]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (hmono (heig j) (heig i) hgt)) (sub_neg.mpr hgt)

/-- Strict positivity of every entry of `Matrix.dividedDiffMatrix e B hH` on `SymPosDef3`. -/
theorem dividedDiffMatrix_pos_of_isStronglyMonotoneScale {e : ℝ → ℝ}
    (he : IsStronglyMonotoneScale e) {B : Sym3} (hB : B ∈ SymPosDef3)
    (hH : (B : Mat3).IsHermitian) (i j : Fin 3) :
    0 < Matrix.dividedDiffMatrix e (B : Mat3) hH i j :=
  dividedDiffMatrix_pos_of_strictMonoOn he.strictMonoOn
    (fun x hx ↦ ((isStronglyMonotoneScale_iff e).mp he).2 x hx) hH (eig_pos hB hH) i j

/-- `Real.log` is a strongly monotone `C¹` scale function on `(0, ∞)`. -/
theorem isStronglyMonotoneScale_log : IsStronglyMonotoneScale Real.log := by
  rw [isStronglyMonotoneScale_iff]
  refine ⟨(Real.contDiffOn_log.mono fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').of_le le_top, fun x hx ↦ ?_⟩
  rw [Real.deriv_log x]; exact inv_pos.mpr hx

/-- Spectral-basis expansion of the Frobenius bilinear form of `Matrix.daleckiiKreinCLM`. -/
theorem inner_daleckiiKreinCLM_eq_sum (f : ℝ → ℝ) (A G : Sym3) (Y : Mat3) :
    ⟪Matrix.daleckiiKreinCLM f A G, Y⟫_ℝ =
      let hA : (A : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
      let U : Mat3 := hA.eigenvectorUnitary
      ∑ i : Fin 3, ∑ j : Fin 3, Matrix.dividedDiffMatrix f (A : Mat3) hA i j *
        (Uᵀ * (G : Mat3) * U) i j * (Uᵀ * Y * U) i j := by
  rw [Matrix.daleckiiKreinCLM_apply]; dsimp only
  set hA : (A : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,
    frobenius_inner_conj_unitary hA.eigenvectorUnitary, Matrix.frobenius_inner_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.hadamard_apply, Matrix.map_apply, Algebra.algebraMap_self, RingHom.id_apply,
      RCLike.inner_apply, conj_trivial]; ring

/-- Spectral-basis expansion of the Frobenius bilinear form of `primarySymFunCLM`. -/
theorem inner_primarySymFunCLM_eq_sum (f : ℝ → ℝ) (A G H : Sym3) :
    ⟪(primarySymFunCLM f A G : Mat3), (H : Mat3)⟫_ℝ =
      let hA : (A : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
      let U : Mat3 := hA.eigenvectorUnitary
      ∑ i : Fin 3, ∑ j : Fin 3, Matrix.dividedDiffMatrix f (A : Mat3) hA i j *
        (Uᵀ * (G : Mat3) * U) i j * (Uᵀ * (H : Mat3) * U) i j := by
  rw [coe_primarySymFunCLM_apply, inner_daleckiiKreinCLM_eq_sum]

/-- Spectral-basis quadratic form of `primarySymFunCLM` on `H : Sym3`. -/
theorem inner_primarySymFunCLM_self_eq_sum (f : ℝ → ℝ) (A H : Sym3) :
    ⟪(primarySymFunCLM f A H : Mat3), (H : Mat3)⟫_ℝ =
      let hA : (A : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
      let U : Mat3 := hA.eigenvectorUnitary
      ∑ i : Fin 3, ∑ j : Fin 3, Matrix.dividedDiffMatrix f (A : Mat3) hA i j *
        ((Uᵀ * (H : Mat3) * U) i j) ^ 2 := by
  rw [inner_primarySymFunCLM_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `primarySymFunCLM f A` is major symmetric for every scalar function `f` and `A : Sym3`. -/
theorem isMajorSymmetric_primarySymFunCLM (f : ℝ → ℝ) (A : Sym3) :
    IsMajorSymmetric (primarySymFunCLM f A).toLinearMap := by
  rw [isMajorSymmetric_iff]; intro S₁ S₂
  simp only [ContinuousLinearMap.coe_coe, inner_primarySymFunCLM_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma double_sum_mul_sq_pos {W M : Mat3} (hW : ∀ i j : Fin 3, 0 < W i j) (hM : M ≠ 0) :
    0 < ∑ i : Fin 3, ∑ j : Fin 3, W i j * (M i j) ^ 2 := by
  have hex : ∃ p : Fin 3 × Fin 3, M p.1 p.2 ≠ 0 := by
    by_contra! hall; exact hM (Matrix.ext fun i j ↦ hall (i, j))
  rcases hex with ⟨⟨i₀, j₀⟩, hij⟩; rw [← Fintype.sum_prod_type']
  exact Finset.sum_pos' (fun p _ ↦ mul_nonneg (hW p.1 p.2).le (sq_nonneg _))
    ⟨(i₀, j₀), Finset.mem_univ _, mul_pos (hW i₀ j₀) (sq_pos_of_ne_zero hij)⟩

private lemma inSym4PosDef_primarySymFunCLM_of_dividedDiffMatrix_pos {f : ℝ → ℝ} {A : Sym3}
    (hpos : ∀ i j : Fin 3, 0 < Matrix.dividedDiffMatrix f (A : Mat3)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2) i j) :
    InSym4PosDef (primarySymFunCLM f A).toLinearMap := by
  rw [inSym4PosDef_iff]; refine ⟨isMajorSymmetric_primarySymFunCLM f A, ?_⟩
  rw [isPosDefSym4_iff]; intro H hH
  simp only [ContinuousLinearMap.coe_coe, inner_primarySymFunCLM_self_eq_sum]
  set hA : (A : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr A.2
  exact double_sum_mul_sq_pos hpos <|
    mt (conj_transpose_unitary_eq_zero_iff hA.eigenvectorUnitary (H : Mat3)).mp
      (sym3_coe_ne_zero hH)

/-- For `IsStronglyMonotoneScale e` and `B ∈ SymPosDef3`, `primarySymFunCLM e B ∈ Sym_4^{++}(6)`. -/
theorem inSym4PosDef_primarySymFunCLM {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    {B : Sym3} (hB : B ∈ SymPosDef3) : InSym4PosDef (primarySymFunCLM e B).toLinearMap :=
  inSym4PosDef_primarySymFunCLM_of_dividedDiffMatrix_pos
    (dividedDiffMatrix_pos_of_isStronglyMonotoneScale he hB _)

/-- For `IsStronglyMonotoneScale e` and `B ∈ SymPosDef3`, `fderiv ℝ (primarySymFun e) B` lies in
`Sym_4^{++}(6)`. -/
theorem inSym4PosDef_fderiv_primarySymFun {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (fderiv ℝ (primarySymFun e) B).toLinearMap := by
  rw [(hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    ((isStronglyMonotoneScale_iff e).mp he).1 (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).fderiv]
  exact inSym4PosDef_primarySymFunCLM he hB

/-- For `B ∈ SymPosDef3`, `primarySymFunCLM Real.log B` belongs to `Sym_4^{++}(6)`. -/
theorem inSym4PosDef_primarySymFunCLM_log {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (primarySymFunCLM Real.log B).toLinearMap :=
  inSym4PosDef_primarySymFunCLM isStronglyMonotoneScale_log hB

/-- For `B ∈ SymPosDef3`, `fderiv ℝ (primarySymFun Real.log) B` belongs to `Sym_4^{++}(6)`. -/
theorem inSym4PosDef_fderiv_primarySymFun_log {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (fderiv ℝ (primarySymFun Real.log) B).toLinearMap :=
  inSym4PosDef_fderiv_primarySymFun isStronglyMonotoneScale_log hB

/-- Global Daleckii–Krein positivity of `primarySymFunCLM (logScaleRep e) X` at every `X : Sym3`. -/
theorem inSym4PosDef_primarySymFunCLM_logScaleRep {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    (X : Sym3) : InSym4PosDef (primarySymFunCLM (logScaleRep e) X).toLinearMap :=
  inSym4PosDef_primarySymFunCLM_of_dividedDiffMatrix_pos <|
    dividedDiffMatrix_pos_of_strictMonoOn
      ((strictMono_of_deriv_pos (deriv_logScaleRep_pos he)).strictMonoOn Set.univ)
      (fun y _ ↦ deriv_logScaleRep_pos he y) _ fun _ ↦ Set.mem_univ _

/-- Global positivity of `fderiv ℝ (primarySymFun (logScaleRep e)) X` at every `X : Sym3`. -/
theorem inSym4PosDef_fderiv_primarySymFun_logScaleRep {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    (X : Sym3) : InSym4PosDef (fderiv ℝ (primarySymFun (logScaleRep e)) X).toLinearMap := by
  have hd : HasFDerivAt (primarySymFun (logScaleRep e)) (primarySymFunCLM (logScaleRep e) X) X :=
    hasFDerivAt_primarySymFun_of_contDiffOn isOpen_univ convex_univ
      (contDiff_logScaleRep he).contDiffOn (Set.subset_univ (spectrum ℝ (X : Mat3)))
  rw [hd.fderiv]; exact inSym4PosDef_primarySymFunCLM_logScaleRep he X

/-- Logarithmic strain representation `Ê(log B) = E(B)` on `SymPosDef3`. -/
theorem primarySymFun_logScaleRep_comp_log (e : ℝ → ℝ) {B : Sym3} (hB : B ∈ SymPosDef3) :
    primarySymFun (logScaleRep e) (primarySymFun Real.log B) = primarySymFun e B := by
  set hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
  have hlog : primarySymFun Real.log B = conjSym3 (hH.eigenvectorUnitary : Mat3)
      ⟨Matrix.diagonal (Real.log ∘ hH.eigenvalues),
        mem_selfAdjoint_mat3_iff.mpr (Matrix.isSymm_diagonal _)⟩ :=
    Subtype.ext <| by rw [coe_primarySymFun_eq_eigenvectorUnitary Real.log B hH, coe_conjSym3]
  have hcomp : logScaleRep e ∘ Real.log ∘ hH.eigenvalues = e ∘ hH.eigenvalues :=
    funext fun i ↦ logScaleRep_log_of_pos e (eig_pos hB hH i)
  exact Subtype.ext <| by
    rw [hlog, coe_primarySymFun_conj_diagonal, coe_primarySymFun_eq_eigenvectorUnitary e B hH,
      hcomp]

/-- Chain-rule factorization of `fderiv ℝ (primarySymFun e) B` through `primarySymFun Real.log`. -/
theorem fderiv_primarySymFun_eq_comp_logScaleRep {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    {B : Sym3} (hB : B ∈ SymPosDef3) :
    fderiv ℝ (primarySymFun e) B =
      (fderiv ℝ (primarySymFun (logScaleRep e)) (primarySymFun Real.log B)).comp
        (fderiv ℝ (primarySymFun Real.log) B) := by
  have hev : primarySymFun e =ᶠ[nhds B] primarySymFun (logScaleRep e) ∘ primarySymFun Real.log :=
    Filter.eventually_of_mem (isOpen_symPosDef3.mem_nhds hB) fun _ hX ↦
      (primarySymFun_logScaleRep_comp_log e hX).symm
  have hd_log := hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)
  have hd_hat : HasFDerivAt (primarySymFun (logScaleRep e))
      (primarySymFunCLM (logScaleRep e) (primarySymFun Real.log B)) (primarySymFun Real.log B) :=
    hasFDerivAt_primarySymFun_of_contDiffOn isOpen_univ convex_univ
      (contDiff_logScaleRep he).contDiffOn
      (Set.subset_univ (spectrum ℝ (primarySymFun Real.log B : Mat3)))
  exact ((hd_hat.comp B hd_log).congr_of_eventuallyEq hev).fderiv.trans
    (by rw [hd_hat.fderiv, hd_log.fderiv]; rfl)

/-- Every spatial strain tensor vanishes identically on rigid rotations `F = Q ∈ O(3)`. -/
theorem primarySymFun_leftCauchyGreenSym3_orthogonal {e : ℝ → ℝ} (he : IsSpatialStrainScale e)
    {Q : Mat3} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    primarySymFun e (leftCauchyGreenSym3 Q) = 0 := by
  have hB : leftCauchyGreenSym3 Q = sym3One := Subtype.ext <| by
    rw [coe_leftCauchyGreenSym3, coe_sym3One]
    exact leftCauchyGreen_eq_one_of_mem_orthogonalGroup hQ
  rw [hB]; exact (he.primarySymFun_eq_zero_iff_eq_sym3One sym3One_mem_symPosDef3).mpr rfl

/-- Injectivity `fderiv ℝ (primarySymFun e) B X = 0 ↔ X = 0` on `SymPosDef3`. -/
theorem fderiv_primarySymFun_eq_zero_iff {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    {B : Sym3} (hB : B ∈ SymPosDef3) (X : Sym3) :
    fderiv ℝ (primarySymFun e) B X = 0 ↔ X = 0 :=
  ((inSym4PosDef_iff _).mp (inSym4PosDef_fderiv_primarySymFun he hB)).2.eq_zero_iff X

/-- Equivalence of vanishing spatial-strain rate with vanishing left Cauchy–Green rate. -/
theorem spatialStrain_rate_eq_zero_iff_equiv {e : ℝ → ℝ} (he : IsSpatialStrainScale e)
    (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    (fderiv ℝ (primarySymFun e) B (𝔸 B D) = 0 ↔ D = 0) ↔ (𝔸 B D = 0 ↔ D = 0) := by
  rw [fderiv_primarySymFun_eq_zero_iff ((isSpatialStrainScale_iff e).mp he).1 hB (𝔸 B D)]

/-- `IsInvertibleCorotationalOp 𝔸` characterized via any spatial strain scale `e`. -/
theorem isInvertibleCorotationalOp_iff_spatialStrain {e : ℝ → ℝ} (he : IsSpatialStrainScale e)
    (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    IsInvertibleCorotationalOp 𝔸 ↔
      ∀ B ∈ SymPosDef3, ∀ D : Sym3, fderiv ℝ (primarySymFun e) B (𝔸 B D) = 0 ↔ D = 0 := by
  rw [isInvertibleCorotationalOp_iff]
  exact forall₂_congr fun B hB ↦ forall_congr' fun D ↦
    (spatialStrain_rate_eq_zero_iff_equiv he 𝔸 hB D).symm

/-! ### Prominent Positive Corotational Rates, Conjecture, and Zaremba–Jaumann Proof -/

private lemma isSymm_anticommutator_sym3 (B D : Sym3) :
    ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    sym3_coe_transpose, sym3_coe_transpose, add_comm]
private lemma isSymm_sqrt_conj_sym3 (B D : Sym3) :
    (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)).IsSymm := by
  have hs : (CFC.sqrt (B : Mat3)).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (B : Mat3))).isHermitian
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hs.eq, sym3_coe_transpose,
    Matrix.mul_assoc]

/-- Fourth-order corotational stiffness operator `D ↦ B D + D B` of the Zaremba–Jaumann rate. -/
noncomputable def zarembaJaumannOp (B : Sym3) : Sym3 →ₗ[ℝ] Sym3 where
  toFun D := symPartSym3 ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3))
  map_add' _ _ := by
    rw [← symPartCLM_apply, ← symPartCLM_apply, ← symPartCLM_apply, ← map_add]
    congr 1; simp only [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← symPartCLM_apply, ← symPartCLM_apply, ← map_smul, coe_smul_sym3,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
theorem zarembaJaumannOp_def (B : Sym3) : (zarembaJaumannOp B : Sym3 → Sym3) =
    fun D : Sym3 ↦ symPartSym3 ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) := by rfl
theorem zarembaJaumannOp_apply (B D : Sym3) :
    zarembaJaumannOp B D = symPartSym3 ((B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3)) := by rfl
@[simp, grind =] theorem coe_zarembaJaumannOp_apply (B D : Sym3) :
    (zarembaJaumannOp B D : Mat3) = (B : Mat3) * (D : Mat3) + (D : Mat3) * (B : Mat3) := by
  rw [zarembaJaumannOp_apply, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm (isSymm_anticommutator_sym3 B D)

/-- Kinematic compatibility of `zarembaJaumannOp` with `zarembaJaumannRate` on `B = F Fᵀ`. -/
theorem zarembaJaumannRate_leftCauchyGreen_eq_op {F : ℝ → Mat3} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (hdet : (F t).det ≠ 0) :
    zarembaJaumannRate (velocityGradient F) (fun s ↦ leftCauchyGreen (F s)) t =
      (zarembaJaumannOp (leftCauchyGreenSym3 (F t)) (eulerianStretching F t) : Mat3) := by
  rw [zarembaJaumannRate_leftCauchyGreen hF hdet, coe_zarembaJaumannOp_apply,
    coe_leftCauchyGreenSym3, add_comm]

/-- Fourth-order corotational stiffness operator `D ↦ 2 √B D √B` of the Green–Naghdi rate. -/
noncomputable def greenNaghdiOp (B : Sym3) : Sym3 →ₗ[ℝ] Sym3 where
  toFun D := symPartSym3 ((2 : ℝ) • (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)))
  map_add' _ _ := by
    rw [← symPartCLM_apply, ← symPartCLM_apply, ← symPartCLM_apply, ← map_add]
    congr 1; simp only [AddSubgroup.coe_add, Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' _ _ := by
    rw [RingHom.id_apply, ← symPartCLM_apply, ← symPartCLM_apply, ← map_smul, coe_smul_sym3,
      Matrix.mul_smul, Matrix.smul_mul, smul_comm]
theorem greenNaghdiOp_def (B : Sym3) : (greenNaghdiOp B : Sym3 → Sym3) = fun D : Sym3 ↦
    symPartSym3 ((2 : ℝ) • (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3))) := by rfl
theorem greenNaghdiOp_apply (B D : Sym3) : greenNaghdiOp B D =
    symPartSym3 ((2 : ℝ) • (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3))) := by rfl
@[simp, grind =] theorem coe_greenNaghdiOp_apply (B D : Sym3) : (greenNaghdiOp B D : Mat3) =
    (2 : ℝ) • (CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3)) := by
  rw [greenNaghdiOp_apply, coe_symPartSym3]
  exact Matrix.infinitesimalStrain_eq_self_of_isSymm ((isSymm_sqrt_conj_sym3 B D).smul _)

/-- Fourth-order corotational stiffness operator `D ↦ 2 (D_B log B)⁻¹ D` on `SymPosDef3`. -/
noncomputable def logarithmicRateOp (B : Sym3) : Sym3 →ₗ[ℝ] Sym3 :=
  @dite _ (B ∈ SymPosDef3) (Classical.propDecidable _)
    (fun hB ↦ (2 : ℝ) • (LinearEquiv.ofBijective (primarySymFunCLM Real.log B).toLinearMap
      ((inSym4PosDef_iff _).mp
        (inSym4PosDef_primarySymFunCLM_log hB)).2.bijective).symm.toLinearMap)
    (fun _ ↦ 0)
theorem logarithmicRateOp_def (B : Sym3) : logarithmicRateOp B =
    @dite _ (B ∈ SymPosDef3) (Classical.propDecidable _)
      (fun hB ↦ (2 : ℝ) • (LinearEquiv.ofBijective (primarySymFunCLM Real.log B).toLinearMap
        ((inSym4PosDef_iff _).mp
          (inSym4PosDef_primarySymFunCLM_log hB)).2.bijective).symm.toLinearMap)
      (fun _ ↦ 0) := by rfl

/-- Explicit inverse formula for `logarithmicRateOp B` when `B ∈ SymPosDef3`. -/
theorem logarithmicRateOp_of_mem_symPosDef3 {B : Sym3} (hB : B ∈ SymPosDef3) :
    logarithmicRateOp B =
      (2 : ℝ) • (LinearEquiv.ofBijective (primarySymFunCLM Real.log B).toLinearMap
        ((inSym4PosDef_iff _).mp
          (inSym4PosDef_primarySymFunCLM_log hB)).2.bijective).symm.toLinearMap := by
  rw [logarithmicRateOp_def]; exact dite_eq_left_of_eq_true (eq_true hB)

/-- Totalization value `logarithmicRateOp B = 0` outside `SymPosDef3`. -/
theorem logarithmicRateOp_of_not_mem_symPosDef3 {B : Sym3} (hB : B ∉ SymPosDef3) :
    logarithmicRateOp B = 0 := by
  rw [logarithmicRateOp_def]; exact dite_eq_right_of_eq_false (eq_false hB)

/-- Defining inverse property `(D_B log B)[𝔸^log(B) D] = 2 • D` on `SymPosDef3`. -/
@[simp, grind =] theorem primarySymFunCLM_log_logarithmicRateOp {B : Sym3} (hB : B ∈ SymPosDef3)
    (D : Sym3) : primarySymFunCLM Real.log B (logarithmicRateOp B D) = (2 : ℝ) • D := by
  rw [logarithmicRateOp_of_mem_symPosDef3 hB, LinearMap.smul_apply, map_smul]
  let ev := LinearEquiv.ofBijective (primarySymFunCLM Real.log B).toLinearMap
    ((inSym4PosDef_iff _).mp (inSym4PosDef_primarySymFunCLM_log hB)).2.bijective
  exact congrArg ((2 : ℝ) • ·) (ev.apply_symm_apply D)

/-- Fréchet-derivative form of `(D_B log B)[𝔸^log(B) D] = 2 • D` on `SymPosDef3`. -/
theorem fderiv_log_logarithmicRateOp {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    fderiv ℝ (primarySymFun Real.log) B (logarithmicRateOp B D) = (2 : ℝ) • D := by
  rw [(hasFDerivAt_primarySymFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
    ((isStronglyMonotoneScale_iff Real.log).mp isStronglyMonotoneScale_log).1
    (spectrum_subset_Ioi_of_mem_symPosDef3 hB)).fderiv]
  exact primarySymFunCLM_log_logarithmicRateOp hB D

private lemma conj_eigenvectorUnitary_eq_diagonal {B : Sym3} (hH : (B : Mat3).IsHermitian) :
    (hH.eigenvectorUnitary : Mat3)ᵀ * (B : Mat3) * (hH.eigenvectorUnitary : Mat3) =
      Matrix.diagonal hH.eigenvalues := by
  let U : Mat3 := hH.eigenvectorUnitary
  refine (congrArg (fun M : Mat3 ↦ Uᵀ * M * U) (eq_eigenvectorUnitary_mul_diagonal hH)).trans ?_
  calc Uᵀ * (U * Matrix.diagonal hH.eigenvalues * Uᵀ) * U
      = (Uᵀ * U) * Matrix.diagonal hH.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal hH.eigenvalues := by
          rw [transpose_unitary_mul_self, Matrix.one_mul, Matrix.mul_one]
private lemma conj_eigenvectorUnitary_zarembaJaumannOp {B : Sym3} (hH : (B : Mat3).IsHermitian)
    (D : Sym3) :
    let U : Mat3 := hH.eigenvectorUnitary
    Uᵀ * (zarembaJaumannOp B D : Mat3) * U =
      Matrix.of fun i j ↦ (hH.eigenvalues i + hH.eigenvalues j) * (Uᵀ * (D : Mat3) * U) i j := by
  intro U
  rw [coe_zarembaJaumannOp_apply, Matrix.mul_add, Matrix.add_mul,
    conj_T_mul hH.eigenvectorUnitary (B : Mat3) (D : Mat3),
    conj_T_mul hH.eigenvectorUnitary (D : Mat3) (B : Mat3),
    conj_eigenvectorUnitary_eq_diagonal hH]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]; ring
private lemma conj_eigenvectorUnitary_sqrt_mul_mul_sqrt {B : Sym3} (hB : B ∈ SymPosDef3)
    (hH : (B : Mat3).IsHermitian) (D : Sym3) :
    let U : Mat3 := hH.eigenvectorUnitary
    let V : Mat3 := CFC.sqrt (B : Mat3)
    Uᵀ * (V * (D : Mat3) * V) * U = Matrix.of fun i j ↦
      Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues j) * (Uᵀ * (D : Mat3) * U) i j := by
  intro U V
  have hV_eq : V = U * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * Uᵀ := by
    dsimp only [V]
    rw [← coe_primarySymFun_sqrt ((mem_symPosSemidef3_iff B).mpr
      ((mem_symPosDef3_iff B).mp hB).posSemidef),
      coe_primarySymFun_eq_eigenvectorUnitary Real.sqrt B hH]
  have hV : Uᵀ * V * U = Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) := by
    rw [hV_eq]
    calc Uᵀ * (U * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal (Real.sqrt ∘ hH.eigenvalues) * (Uᵀ * U) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [transpose_unitary_mul_self, Matrix.one_mul, Matrix.mul_one]
  rw [conj_T_mul hH.eigenvectorUnitary (V * (D : Mat3)) V,
    conj_T_mul hH.eigenvectorUnitary V (D : Mat3), hV]; ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Function.comp_apply, Matrix.of_apply]; ring

/-- Spectral-basis expansion of `<CFC.sqrt B * D * CFC.sqrt B, D>_ℝ` for `B ∈ SymPosDef3`. -/
theorem inner_sqrt_conj_sym3_eq_sum {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    ⟪CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3), (D : Mat3)⟫_ℝ =
      let hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
      let U : Mat3 := (hH.eigenvectorUnitary : Mat3)
      ∑ i : Fin 3, ∑ j : Fin 3,
        (Real.sqrt (hH.eigenvalues i) * Real.sqrt (hH.eigenvalues j)) *
          ((Uᵀ * (D : Mat3) * U) i j) ^ 2 := by
  set hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
  rw [inner_eq_sum_unitary hH.eigenvectorUnitary, conj_eigenvectorUnitary_sqrt_mul_mul_sqrt hB hH D]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.of_apply]; ring

/-- Strict positivity `<CFC.sqrt B * D * CFC.sqrt B, D>_ℝ > 0` for `B ∈ SymPosDef3` and `D ≠ 0`. -/
theorem inner_sqrt_conj_sym3_pos {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < ⟪CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3), (D : Mat3)⟫_ℝ := by
  rw [inner_sqrt_conj_sym3_eq_sum hB D]
  set hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
  exact double_sum_mul_sq_pos (fun i j ↦ mul_pos (Real.sqrt_pos.mpr (eig_pos hB hH i))
    (Real.sqrt_pos.mpr (eig_pos hB hH j))) <|
    mt (conj_transpose_unitary_eq_zero_iff hH.eigenvectorUnitary (D : Mat3)).mp
      (sym3_coe_ne_zero hD)

/-- `zarembaJaumannOp B` belongs to `Sym_4^{++}(6)` for every `B ∈ SymPosDef3`. -/
theorem inSym4PosDef_zarembaJaumannOp {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (zarembaJaumannOp B) := by
  rw [inSym4PosDef_iff]; refine ⟨?_, ?_⟩
  · rw [isMajorSymmetric_iff]; intro S₁ S₂
    rw [coe_zarembaJaumannOp_apply, coe_zarembaJaumannOp_apply,
      frobenius_inner_mat3_eq_trace_mul_transpose, frobenius_inner_mat3_eq_trace_mul_transpose,
      sym3_coe_transpose, sym3_coe_transpose, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add,
      Matrix.trace_add]
    have h1 : ((B : Mat3) * (S₁ : Mat3) * (S₂ : Mat3)).trace =
        ((S₂ : Mat3) * (B : Mat3) * (S₁ : Mat3)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have h2 : ((S₁ : Mat3) * (B : Mat3) * (S₂ : Mat3)).trace =
        ((B : Mat3) * (S₂ : Mat3) * (S₁ : Mat3)).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    linarith
  · rw [isPosDefSym4_iff]; intro D hD
    set hH : (B : Mat3).IsHermitian := sym3_coe_isHermitian B
    set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
    rw [inner_eq_sum_unitary hH.eigenvectorUnitary, conj_eigenvectorUnitary_zarembaJaumannOp hH D]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
        (Matrix.of fun i j ↦ (hH.eigenvalues i + hH.eigenvalues j) *
          (Uᵀ * (D : Mat3) * U) i j) i j * (Uᵀ * (D : Mat3) * U) i j) =
        ∑ i : Fin 3, ∑ j : Fin 3, (hH.eigenvalues i + hH.eigenvalues j) *
          ((Uᵀ * (D : Mat3) * U) i j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Matrix.of_apply]; ring
    rw [hsum]
    exact double_sum_mul_sq_pos (fun i j ↦ add_pos (eig_pos hB hH i) (eig_pos hB hH j)) <|
      mt (conj_transpose_unitary_eq_zero_iff hH.eigenvectorUnitary (D : Mat3)).mp
        (sym3_coe_ne_zero hD)

/-- The Zaremba–Jaumann rate operator is a positive corotational rate operator. -/
theorem isPositiveCorotationalOp_zarembaJaumannOp : IsPositiveCorotationalOp zarembaJaumannOp :=
  (isPositiveCorotationalOp_iff _).mpr fun _ hB ↦
    ((inSym4PosDef_iff _).mp (inSym4PosDef_zarembaJaumannOp hB)).2

/-- The Zaremba–Jaumann rate operator is an invertible corotational rate operator. -/
theorem isInvertibleCorotationalOp_zarembaJaumannOp : IsInvertibleCorotationalOp zarembaJaumannOp :=
  isPositiveCorotationalOp_zarembaJaumannOp.isInvertibleCorotationalOp

/-- Quadratic form identity `<greenNaghdiOp B D, D>_ℝ = 2 * <√B D √B, D>_ℝ`. -/
theorem inner_greenNaghdiOp_apply (B D : Sym3) :
    ⟪(greenNaghdiOp B D : Mat3), (D : Mat3)⟫_ℝ =
      2 * ⟪CFC.sqrt (B : Mat3) * (D : Mat3) * CFC.sqrt (B : Mat3), (D : Mat3)⟫_ℝ := by
  rw [coe_greenNaghdiOp_apply, frobenius_inner_smul_left_real]

/-- `greenNaghdiOp B` belongs to `Sym_4^{++}(6)` for every `B ∈ SymPosDef3`. -/
theorem inSym4PosDef_greenNaghdiOp {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (greenNaghdiOp B) := by
  rw [inSym4PosDef_iff]; refine ⟨?_, ?_⟩
  · rw [isMajorSymmetric_iff]; intro S₁ S₂
    rw [coe_greenNaghdiOp_apply, coe_greenNaghdiOp_apply, frobenius_inner_smul_left_real,
      frobenius_inner_smul_left_real, frobenius_inner_mat3_eq_trace_mul_transpose,
      frobenius_inner_mat3_eq_trace_mul_transpose, sym3_coe_transpose, sym3_coe_transpose]
    congr 1
    calc (CFC.sqrt (B : Mat3) * (S₁ : Mat3) * CFC.sqrt (B : Mat3) * (S₂ : Mat3)).trace
        = (CFC.sqrt (B : Mat3) * ((S₁ : Mat3) * CFC.sqrt (B : Mat3) * (S₂ : Mat3))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (((S₁ : Mat3) * CFC.sqrt (B : Mat3) * (S₂ : Mat3)) * CFC.sqrt (B : Mat3)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((S₁ : Mat3) * (CFC.sqrt (B : Mat3) * (S₂ : Mat3) * CFC.sqrt (B : Mat3))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt (B : Mat3) * (S₂ : Mat3) * CFC.sqrt (B : Mat3) * (S₁ : Mat3)).trace :=
            Matrix.trace_mul_comm _ _
  · rw [isPosDefSym4_iff]; intro D hD
    rw [inner_greenNaghdiOp_apply]; exact mul_pos two_pos (inner_sqrt_conj_sym3_pos hB hD)

/-- The Green–Naghdi rate operator is a positive corotational rate operator. -/
theorem isPositiveCorotationalOp_greenNaghdiOp : IsPositiveCorotationalOp greenNaghdiOp :=
  (isPositiveCorotationalOp_iff _).mpr fun _ hB ↦
    ((inSym4PosDef_iff _).mp (inSym4PosDef_greenNaghdiOp hB)).2

/-- The Green–Naghdi rate operator is an invertible corotational rate operator. -/
theorem isInvertibleCorotationalOp_greenNaghdiOp : IsInvertibleCorotationalOp greenNaghdiOp :=
  isPositiveCorotationalOp_greenNaghdiOp.isInvertibleCorotationalOp

/-- The inverse of an operator in `Sym_4^{++}(6)` also belongs to `Sym_4^{++}(6)`. -/
theorem InSym4PosDef.inv_ofBijective {𝔸 : Sym3 →ₗ[ℝ] Sym3} (h𝔸 : InSym4PosDef 𝔸) :
    InSym4PosDef (LinearEquiv.ofBijective 𝔸
      ((inSym4PosDef_iff 𝔸).mp h𝔸).2.bijective).symm.toLinearMap := by
  obtain ⟨hsym, hpos⟩ := (inSym4PosDef_iff 𝔸).mp h𝔸
  let ev := LinearEquiv.ofBijective 𝔸 hpos.bijective
  have happ (X : Sym3) : 𝔸 (ev.symm X) = X := ev.apply_symm_apply X
  rw [inSym4PosDef_iff]; refine ⟨?_, ?_⟩
  · rw [isMajorSymmetric_iff]; intro S₁ S₂
    change ⟪(ev.symm S₁ : Mat3), (S₂ : Mat3)⟫_ℝ = ⟪(ev.symm S₂ : Mat3), (S₁ : Mat3)⟫_ℝ
    conv_lhs => rw [← happ S₂]
    conv_rhs => rw [← happ S₁]
    rw [real_inner_comm, ((isMajorSymmetric_iff 𝔸).mp hsym) (ev.symm S₂) (ev.symm S₁),
      real_inner_comm]
  · rw [isPosDefSym4_iff]; intro D hD
    let X : Sym3 := ev.symm D
    have hXne : X ≠ 0 := fun h0 ↦ hD (by rw [← happ D]; change 𝔸 X = 0; rw [h0, map_zero])
    change 0 < ⟪(X : Mat3), (D : Mat3)⟫_ℝ
    rw [← happ D, real_inner_comm]; exact ((isPosDefSym4_iff 𝔸).mp hpos) X hXne

/-- `logarithmicRateOp B` belongs to `Sym_4^{++}(6)` for every `B ∈ SymPosDef3`. -/
theorem inSym4PosDef_logarithmicRateOp {B : Sym3} (hB : B ∈ SymPosDef3) :
    InSym4PosDef (logarithmicRateOp B) := by
  obtain ⟨hsym, hpos⟩ :=
    (inSym4PosDef_iff _).mp (inSym4PosDef_primarySymFunCLM_log hB).inv_ofBijective
  rw [logarithmicRateOp_of_mem_symPosDef3 hB, inSym4PosDef_iff]; refine ⟨?_, ?_⟩
  · rw [isMajorSymmetric_iff]; intro S₁ S₂
    rw [LinearMap.smul_apply, LinearMap.smul_apply, coe_smul_sym3, coe_smul_sym3,
      frobenius_inner_smul_left_real, frobenius_inner_smul_left_real,
      ((isMajorSymmetric_iff _).mp hsym) S₁ S₂]
  · rw [isPosDefSym4_iff]; intro D hD
    rw [LinearMap.smul_apply, coe_smul_sym3, frobenius_inner_smul_left_real]
    exact mul_pos two_pos (((isPosDefSym4_iff _).mp hpos) D hD)

/-- The logarithmic rate operator is a positive corotational rate operator. -/
theorem isPositiveCorotationalOp_logarithmicRateOp : IsPositiveCorotationalOp logarithmicRateOp :=
  (isPositiveCorotationalOp_iff _).mpr fun _ hB ↦
    ((inSym4PosDef_iff _).mp (inSym4PosDef_logarithmicRateOp hB)).2

/-- The logarithmic rate operator is an invertible corotational rate operator. -/
theorem isInvertibleCorotationalOp_logarithmicRateOp :
    IsInvertibleCorotationalOp logarithmicRateOp :=
  isPositiveCorotationalOp_logarithmicRateOp.isInvertibleCorotationalOp

/-- Single-scale version of the structure-preserving positivity conjecture. -/
def StructurePreservingConjectureFor (e : ℝ → ℝ) (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) : Prop :=
  IsPositiveCorotationalOp 𝔸 ↔
    (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
    (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
      0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
    (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
      0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)
theorem structurePreservingConjectureFor_def (e : ℝ → ℝ) (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    StructurePreservingConjectureFor e 𝔸 = (IsPositiveCorotationalOp 𝔸 ↔
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
        0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
      (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
        0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)) := by rfl
@[simp, grind =] theorem structurePreservingConjectureFor_iff (e : ℝ → ℝ)
    (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    StructurePreservingConjectureFor e 𝔸 ↔ (IsPositiveCorotationalOp 𝔸 ↔
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' ≠ 0 → 0 < deriv e ℓ * ℓ' * ℓ') ∧
      (∀ ℓ > 0, ∀ ℓ' : ℝ, ℓ' / ℓ ≠ 0 →
        0 < deriv (logScaleRep e) (Real.log ℓ) * (ℓ' / ℓ) * (ℓ' / ℓ)) ∧
      (∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
        0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ)) := by rfl

/-- Every corotational rate vanishes on the constant identity tensor `1 : Mat3`. -/
theorem corotationalStep_one (Ω : Mat3) : corotationalStep Ω 1 0 = 0 := by
  rw [corotationalStep_apply, zero_add, Matrix.one_mul, Matrix.mul_one, sub_self]

/-- Explicit formula for the Finger strain `sethHillStrain 1`: `E_1(B) = (1 / 2) • (B - I)`. -/
theorem sethHillStrain_one_eq (B : Sym3) : sethHillStrain 1 B = (1 / 2 : ℝ) • (B - sym3One) := by
  apply Subtype.ext
  have hscale : sethHillScale 1 = fun χ : ℝ ↦ (1 / 2 : ℝ) • (χ - 1) := by
    ext χ; rw [sethHillScale_of_ne_zero one_ne_zero, Real.rpow_one, smul_eq_mul]; ring
  rw [sethHillStrain_apply, coe_primarySymFun, hscale,
    cfc_smul (1 / 2 : ℝ) (fun χ : ℝ ↦ χ - 1) (B : Mat3),
    cfc_sub (fun χ : ℝ ↦ χ) (fun _ : ℝ ↦ (1 : ℝ)) (B : Mat3), cfc_id' ℝ (B : Mat3),
    cfc_const (1 : ℝ) (B : Mat3), Algebra.algebraMap_eq_smul_one, one_smul, coe_smul_sym3,
    AddSubgroup.coe_sub, coe_sym3One]

/-- Coerced matrix formula for the Finger strain `sethHillStrain 1`. -/
theorem coe_sethHillStrain_one (B : Sym3) :
    (sethHillStrain 1 B : Mat3) = (1 / 2 : ℝ) • ((B : Mat3) - 1) := by
  rw [sethHillStrain_one_eq, coe_smul_sym3, AddSubgroup.coe_sub, coe_sym3One]

/-- Fréchet derivative of the Finger strain `sethHillStrain 1`: `D_B E_1(B)[H] = (1 / 2) • H`. -/
theorem fderiv_sethHillStrain_one (B H : Sym3) :
    fderiv ℝ (sethHillStrain 1) B H = (1 / 2 : ℝ) • H := by
  have hfun : sethHillStrain 1 = fun X : Sym3 ↦ (1 / 2 : ℝ) • (X - sym3One) :=
    funext sethHillStrain_one_eq
  have hd : HasFDerivAt (fun X : Sym3 ↦ (1 / 2 : ℝ) • (X - sym3One))
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Sym3) B :=
    ((hasFDerivAt_id B).sub_const sym3One).const_smul (1 / 2 : ℝ)
  rw [hfun, hd.fderiv, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply]

/-- Converse direction of `StructurePreservingConjecture` via Finger strain `sethHillScale 1`. -/
theorem isPositiveCorotationalOp_of_forall_spatialStrainScale (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3)
    (h : ∀ e : ℝ → ℝ, IsSpatialStrainScale e → ∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
      0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ) :
    IsPositiveCorotationalOp 𝔸 := by
  rw [isPositiveCorotationalOp_iff]; intro B hB; rw [isPosDefSym4_iff]; intro D hD
  have h1 := h (sethHillScale 1) (isSpatialStrainScale_sethHillScale 1) B hB D hD
  rw [← sethHillStrain_def, fderiv_sethHillStrain_one, coe_smul_sym3,
    frobenius_inner_smul_left_real] at h1
  linarith

/-- Reduction of `StructurePreservingConjecture 𝔸` to the forward 3D implication. -/
theorem structurePreservingConjecture_iff_forward (𝔸 : Sym3 → Sym3 →ₗ[ℝ] Sym3) :
    StructurePreservingConjecture 𝔸 ↔
      (IsPositiveCorotationalOp 𝔸 → ∀ e : ℝ → ℝ, IsSpatialStrainScale e →
        ∀ B ∈ SymPosDef3, ∀ D : Sym3, D ≠ 0 →
          0 < ⟪(fderiv ℝ (primarySymFun e) B (𝔸 B D) : Mat3), (D : Mat3)⟫_ℝ) := by
  rw [structurePreservingConjecture_iff]
  refine ⟨fun h hpos e he B hB D hD ↦ (h.mp hpos e he).2.2 B hB D hD, fun hfwd ↦ ⟨?_, ?_⟩⟩
  · intro hpos e he
    have he_mono := ((isSpatialStrainScale_iff e).mp he).1
    exact ⟨fun ℓ hℓ ↦ (oneDim_deriv_mul_sq_pos_iff e ℓ).mpr
      (((isStronglyMonotoneScale_iff e).mp he_mono).2 ℓ hℓ),
      fun ℓ _ ℓ' hne ↦ (oneDim_logScaleRep_rate_pos_iff e ℓ).mpr
        (deriv_logScaleRep_pos he_mono (Real.log ℓ)) (ℓ' / ℓ) hne, hfwd hpos e he⟩
  · exact fun hrhs ↦ isPositiveCorotationalOp_of_forall_spatialStrainScale 𝔸
      fun e he ↦ (hrhs e he).2.2

/-- Spectral-basis expansion of `<D_B E(B)[zarembaJaumannOp B D], D>_ℝ` for `C¹` scale `e`. -/
theorem inner_fderiv_primarySymFun_zarembaJaumannOp {e : ℝ → ℝ}
    (he : ContDiffOn ℝ 1 e (Set.Ioi 0)) {B : Sym3} (hB : B ∈ SymPosDef3) (D : Sym3) :
    ⟪(fderiv ℝ (primarySymFun e) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ =
      let hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
      let U : Mat3 := (hH.eigenvectorUnitary : Mat3)
      ∑ i : Fin 3, ∑ j : Fin 3, Matrix.dividedDiffMatrix e (B : Mat3) hH i j *
        (hH.eigenvalues i + hH.eigenvalues j) * ((Uᵀ * (D : Mat3) * U) i j) ^ 2 := by
  rw [coe_fderiv_primarySymFun_of_mem_symPosDef3 he hB, inner_daleckiiKreinCLM_eq_sum]; dsimp only
  set hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  rw [conj_eigenvectorUnitary_zarembaJaumannOp hH D]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.of_apply]; ring

/-- Strict positivity of the Zaremba–Jaumann spatial strain rate pairing for any monotone scale. -/
theorem zarembaJaumannOp_spatialStrain_rate_pos {e : ℝ → ℝ} (he : IsStronglyMonotoneScale e)
    {B : Sym3} (hB : B ∈ SymPosDef3) {D : Sym3} (hD : D ≠ 0) :
    0 < ⟪(fderiv ℝ (primarySymFun e) B (zarembaJaumannOp B D) : Mat3), (D : Mat3)⟫_ℝ := by
  rw [inner_fderiv_primarySymFun_zarembaJaumannOp ((isStronglyMonotoneScale_iff e).mp he).1 hB D]
  set hH : (B : Mat3).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr B.2
  exact double_sum_mul_sq_pos
    (fun i j ↦ mul_pos (dividedDiffMatrix_pos_of_isStronglyMonotoneScale he hB hH i j)
      (add_pos (eig_pos hB hH i) (eig_pos hB hH j))) <|
    mt (conj_transpose_unitary_eq_zero_iff hH.eigenvectorUnitary (D : Mat3)).mp
      (sym3_coe_ne_zero hD)

/-- `StructurePreservingConjecture` holds unconditionally for the Zaremba–Jaumann rate operator. -/
theorem structurePreservingConjecture_zarembaJaumannOp :
    StructurePreservingConjecture zarembaJaumannOp :=
  (structurePreservingConjecture_iff_forward _).mpr fun _ _ he _ hB _ hD ↦
    zarembaJaumannOp_spatialStrain_rate_pos ((isSpatialStrainScale_iff _).mp he).1 hB hD

/-- `StructurePreservingConjectureFor e zarembaJaumannOp` holds for any monotone scale `e`. -/
theorem structurePreservingConjectureFor_zarembaJaumannOp {e : ℝ → ℝ}
    (he : IsStronglyMonotoneScale e) : StructurePreservingConjectureFor e zarembaJaumannOp := by
  rw [structurePreservingConjectureFor_iff]
  exact ⟨fun _ ↦ ⟨fun ℓ hℓ ↦ (oneDim_deriv_mul_sq_pos_iff e ℓ).mpr
      (((isStronglyMonotoneScale_iff e).mp he).2 ℓ hℓ),
    fun ℓ _ ℓ' hne ↦ (oneDim_logScaleRep_rate_pos_iff e ℓ).mpr
      (deriv_logScaleRep_pos he (Real.log ℓ)) (ℓ' / ℓ) hne,
    fun _ hB _ hD ↦ zarembaJaumannOp_spatialStrain_rate_pos he hB hD⟩,
    fun _ ↦ isPositiveCorotationalOp_zarembaJaumannOp⟩

end Papers.arxiv_2409_19707
