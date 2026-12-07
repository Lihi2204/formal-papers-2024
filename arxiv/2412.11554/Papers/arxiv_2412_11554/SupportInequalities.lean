module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungdong Lee, Joshua Bang, Youngrae Kim,
   Hyungwon Choi, Sang-Yun Oh, Joong-Ho Won, "Learning Massive-scale Partial Correlation
   Networks in Clinical Multi-omics Studies with HP-ACCORD", arXiv:2412.11554 (v4),
   https://arxiv.org/abs/2412.11554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11554.Defs
import Papers.arxiv_2412_11554.PopulationAndUniqueness
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Structural Complexity Inequalities and Diagonal Remainder Bound

This module formalizes universal structural inequalities for the ACCORD complexity parameters
(`maxRowDegree`, `κ_{Ω*}`, `γ₁`, `κ_{Γ*}`) and the nonlinear diagonal remainder expansion and
quadratic control (Lemma A.9) from arXiv:2412.11554v4, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_11554

open scoped BigOperators NNReal Matrix

section StructuralInequalities
variable {p : ℕ}

private theorem accordDom_pos' {Ω : Matrix (Fin p) (Fin p) ℝ} (hΩ : Ω ∈ accordDom p)
    (i : Fin p) : 0 < Ω i i :=
  mem_accordDom_iff.mp hΩ i

private theorem isSymm_of_posDef' {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) : S.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.isHermitian.eq

private theorem mem_matrixSupport_swap_iff {Θ : Matrix (Fin p) (Fin p) ℝ} (hΘ : Θ.IsSymm)
    (ij : Fin p × Fin p) : ij.swap ∈ matrixSupport Θ ↔ ij ∈ matrixSupport Θ :=
  mem_matrixSupport_swap_iff_of_isSymm hΘ ij

private theorem diag_mem_matrixSupport_of_posDef {Θ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : Θ.PosDef) (i : Fin p) : (i, i) ∈ matrixSupport Θ :=
  mem_matrixSupport_iff.mpr (accordDom_pos' (PosDef.mem_accordDom hΘ) i).ne'

/-- For `1 ≤ p` and positive definite `Θ*`, the maximum row degree `maxRowDegree Θ*` is at
least `1`. -/
theorem maxRowDegree_pos_of_posDef (hp : 1 ≤ p) {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) : 1 ≤ maxRowDegree ΘStar := by
  have h1 : matrixSupport (1 : Matrix (Fin p) (Fin p) ℝ) ⊆ matrixSupport ΘStar := by
    intro ⟨i, j⟩ hij
    rw [mem_matrixSupport_iff] at hij ⊢
    by_cases heq : i = j
    · subst heq; exact (accordDom_pos' (PosDef.mem_accordDom hΘ) i).ne'
    · exact absurd (Matrix.one_apply_ne heq) hij
  exact (maxRowDegree_one hp).symm.le.trans (maxRowDegree_mono_of_support_subset h1)

/-- For `1 ≤ p` and positive definite `Θ*`, `κ_{Ω*} > 0`. -/
theorem kappaOmega_pos_of_posDef (hp : 1 ≤ p) {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) : 0 < kappaOmega ΘStar := by
  let i₀ : Fin p := ⟨0, by omega⟩
  have hpos : 0 < trueAccordParam ΘStar i₀ i₀ :=
    accordDom_pos' (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)) i₀
  have hle : |trueAccordParam ΘStar i₀ i₀| ≤ kappaOmega ΘStar :=
    (Matrix.abs_entry_le_entryMaxNorm (trueAccordParam ΘStar) i₀ i₀).trans
      ((entryMaxNorm_le_linftyOpNorm _).trans_eq (kappaOmega_def ΘStar).symm)
  exact lt_of_lt_of_le (abs_pos.mpr hpos.ne') hle

/-- For `1 ≤ p` and positive definite `Θ*`, `γ₁ > 0`. -/
theorem gammaOne_pos_of_posDef (hp : 1 ≤ p) {ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) : 0 < gammaOne ΘStar := by
  let i₀ : Fin p := ⟨0, by omega⟩
  have hpos : 0 < (trueAccordParam ΘStar i₀ i₀)⁻¹ :=
    inv_pos.mpr (accordDom_pos' (trueAccordParam_mem_accordDom (PosDef.mem_accordDom hΘ)) i₀)
  exact lt_of_lt_of_le hpos (inv_trueAccordParam_diag_le_gammaOne (PosDef.mem_accordDom hΘ) i₀)

/-- Diagonal entries of `Θ*` and its inverse `Σ*` satisfy `(Θ*_{ii})⁻¹ ≤ Σ*_{ii}` for every
coordinate `i`. -/
theorem inv_diag_le_cov_diag_of_posDef {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1) (i : Fin p) :
    (ΘStar i i)⁻¹ ≤ SigmaStar i i := by
  let ei : Fin p → ℝ := Pi.single i 1
  let v : Fin p → ℝ := (ΘStar i i)⁻¹ • ei - SigmaStar *ᵥ ei
  have hquad : 0 ≤ dotProduct v (ΘStar *ᵥ v) := hΘ.posSemidef.dotProduct_mulVec_nonneg v
  have hei_mul : ΘStar *ᵥ ei = fun k ↦ ΘStar k i := by
    ext k; simp [Matrix.mulVec, dotProduct, ei, Pi.single_apply]
  have hS_mul : ΘStar *ᵥ (SigmaStar *ᵥ ei) = ei := by
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hv_mul : ΘStar *ᵥ v = (ΘStar i i)⁻¹ • (ΘStar *ᵥ ei) - ei := by
    simp only [v, Matrix.mulVec_sub, Matrix.mulVec_smul, hS_mul]
  have h1 : dotProduct ei (ΘStar *ᵥ ei) = ΘStar i i := by
    rw [hei_mul]; simp [dotProduct, ei, Pi.single_apply]
  have h2 : dotProduct (SigmaStar *ᵥ ei) (ΘStar *ᵥ ei) = 1 := by
    have hSymm := isSymm_of_posDef' hΘ
    have heq : dotProduct (SigmaStar *ᵥ ei) (ΘStar *ᵥ ei) =
        dotProduct ei (ΘStar *ᵥ (SigmaStar *ᵥ ei)) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
    rw [heq, hS_mul]; simp [dotProduct, ei, Pi.single_apply]
  have h3 : dotProduct ei ei = 1 := by
    simp [dotProduct, ei, Pi.single_apply]
  have h4 : dotProduct (SigmaStar *ᵥ ei) ei = SigmaStar i i := by
    simp [dotProduct, Matrix.mulVec, ei, Pi.single_apply]
  have hval : dotProduct v (ΘStar *ᵥ v) = -(ΘStar i i)⁻¹ + SigmaStar i i := by
    simp only [v, hv_mul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, h1, h2, h3, h4]
    have hpos : ΘStar i i ≠ 0 := (accordDom_pos' (PosDef.mem_accordDom hΘ) i).ne'
    field_simp [hpos]; ring
  linarith

/-- `γ₁² ≤ max_i Σ*_{ii}` for `1 ≤ p` and positive definite `Θ*` with `Θ* Σ* = 1`. -/
theorem gammaOne_sq_le_sup_diag_cov (hp : 1 ≤ p) {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1) :
    gammaOne ΘStar ^ 2 ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i ↦ SigmaStar i i) := by
  let hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hDom := PosDef.mem_accordDom hΘ
  have hγ_def : gammaOne ΘStar = ‖fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹‖ := by
    rw [gammaOne_def, inv_diagPart_of_mem_accordDom (trueAccordParam_mem_accordDom hDom),
      linftyOpNorm_diagonal]
  rw [hγ_def, Pi.norm_def]
  have hsup_eq : ((Finset.univ.sup fun i : Fin p ↦ ‖(trueAccordParam ΘStar i i)⁻¹‖₊ : ℝ≥0) : ℝ) =
      Finset.univ.sup' hne (fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
      (fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹)
    apply le_antisymm
    · have h0 : 0 ≤ Finset.univ.sup' hne (fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹) :=
        (inv_pos.mpr (accordDom_pos' (trueAccordParam_mem_accordDom hDom) i₀)).le.trans
          (Finset.le_sup' (fun k : Fin p ↦ (trueAccordParam ΘStar k k)⁻¹) (Finset.mem_univ i₀))
      rw [← Real.coe_toNNReal _ h0, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro i _
      have hpos : 0 < (trueAccordParam ΘStar i i)⁻¹ :=
        inv_pos.mpr (accordDom_pos' (trueAccordParam_mem_accordDom hDom) i)
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0, coe_nnNorm, Real.norm_of_nonneg hpos.le]
      exact Finset.le_sup' (fun k : Fin p ↦ (trueAccordParam ΘStar k k)⁻¹) (Finset.mem_univ i)
    · rw [hi₀]
      have hpos : 0 < (trueAccordParam ΘStar i₀ i₀)⁻¹ :=
        inv_pos.mpr (accordDom_pos' (trueAccordParam_mem_accordDom hDom) i₀)
      have hle := Finset.le_sup
        (f := fun k : Fin p ↦ ‖(trueAccordParam ΘStar k k)⁻¹‖₊) (Finset.mem_univ i₀)
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hpos.le] at hle
      exact hle
  rw [hsup_eq]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
    (fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹)
  rw [hi₀]
  have hsq : ((trueAccordParam ΘStar i₀ i₀)⁻¹) ^ 2 = (ΘStar i₀ i₀)⁻¹ := by
    rw [trueAccordParam_def, accordTransform_apply_self hDom i₀, inv_pow,
      Real.sq_sqrt (accordDom_pos' hDom i₀).le]
  rw [hsq]
  exact (inv_diag_le_cov_diag_of_posDef hΘ hInv i₀).trans
    (Finset.le_sup' (fun i : Fin p ↦ SigmaStar i i) (Finset.mem_univ i₀))

/-- Structural lower bound `1 / 2 ≤ γ₁² * κ_{Γ*}` whenever `1 ≤ p`, `Σ*, Θ*` are positive
definite, and `Θ* Σ* = 1`. -/
theorem one_half_le_gammaOne_sq_mul_kappaGamma (hp : 1 ≤ p)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1) :
    (1 / 2 : ℝ) ≤ gammaOne ΘStar ^ 2 * kappaGamma SigmaStar ΘStar := by
  have hDom := PosDef.mem_accordDom hΘ
  have hSymmS := isSymm_of_posDef' hSigma
  have hSymmΘ := isSymm_of_posDef' hΘ
  let S := matrixSupport ΘStar
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hDom
  have hSupp_swap : ∀ ij : Fin p × Fin p, ij.swap ∈ S ↔ ij ∈ S := mem_matrixSupport_swap_iff hSymmΘ
  have hΩ_zero : ∀ ij, ij ∉ S → ΩStar ij.1 ij.2 = 0 := fun ⟨i, j⟩ hij ↦ by
    by_contra hnz
    exact hij (by
      dsimp [S]; rw [← matrixSupport_trueAccordParam hDom]; exact mem_matrixSupport_iff.mpr hnz)
  let Γ := accordPopHessian SigmaStar ΩStar
  let A := submatrixSS Γ S
  have hA_unit : IsUnit A := isUnit_submatrixSS_accordPopHessian hSigma hΩDom S
  have hHess_mul : Γ *ᵥ vecColMajor ΩStar = vecColMajor ((2 : ℝ) • ΩStar.diagPart⁻¹) := by
    rw [accordPopHessian_mulVec_vecColMajor hSymmS ΩStar, trueAccordParam_mul_cov hDom hInv]
    have hdiag_inv : ΩStar.diagPart⁻¹ * ΩStar.diagPart * ΩStar.diagPart⁻¹ =
        ΩStar.diagPart⁻¹ := by
      have hmul : ΩStar.diagPart⁻¹ * ΩStar.diagPart = 1 := by
        rw [inv_diagPart_of_mem_accordDom hΩDom, Matrix.diagPart_def,
          Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp [(accordDom_pos' hΩDom i).ne']
        · simp [hij]
      rw [hmul, Matrix.one_mul]
    rw [hdiag_inv, two_smul]
  have hA_mul : A *ᵥ vecColMajorS S ΩStar = (2 : ℝ) • vecColMajorS S ΩStar.diagPart⁻¹ := by
    rw [submatrixSS_mulVec_vecColMajorS Γ S hSupp_swap hΩ_zero, hHess_mul]
    ext ⟨⟨j, i⟩, h⟩; simp
  have hvec_eq : vecColMajorS S ΩStar =
      (2 : ℝ) • (A⁻¹ *ᵥ vecColMajorS S ΩStar.diagPart⁻¹) := by
    have hmulA : A⁻¹ *ᵥ (A *ᵥ vecColMajorS S ΩStar) = vecColMajorS S ΩStar := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit),
        Matrix.one_mulVec]
    rw [← hmulA, hA_mul, Matrix.mulVec_smul]
  have hnorm_rhs : ‖vecColMajorS S ΩStar.diagPart⁻¹‖ ≤ gammaOne ΘStar := by
    rw [pi_norm_le_iff_of_nonneg (gammaOne_nonneg ΘStar)]; rintro ⟨⟨j, i⟩, h⟩
    simp only [vecColMajorS_apply, Real.norm_eq_abs, inv_diagPart_apply hΩDom]
    by_cases hji : i = j
    · subst hji; simp only [↓reduceIte, abs_inv, abs_of_pos (accordDom_pos' hΩDom i)]
      exact inv_trueAccordParam_diag_le_gammaOne hDom i
    · simp only [hji, ↓reduceIte, abs_zero]; exact gammaOne_nonneg ΘStar
  have hnorm_Omega : ‖vecColMajorS S ΩStar‖ ≤ 2 * kappaGamma SigmaStar ΘStar * gammaOne ΘStar := by
    rw [hvec_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc 2 * ‖A⁻¹ *ᵥ vecColMajorS S ΩStar.diagPart⁻¹‖
        ≤ 2 * (Matrix.linftyOpNorm A⁻¹ * ‖vecColMajorS S ΩStar.diagPart⁻¹‖) :=
          mul_le_mul_of_nonneg_left (norm_mulVec_le_linftyOpNorm A⁻¹ _) (by norm_num)
      _ ≤ 2 * (kappaGamma SigmaStar ΘStar * gammaOne ΘStar) := by
          rw [← kappaGamma_def]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_rhs (kappaGamma_nonneg SigmaStar ΘStar)) (by norm_num)
      _ = 2 * kappaGamma SigmaStar ΘStar * gammaOne ΘStar := by ring
  let hne : (Finset.univ : Finset (Fin p)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne
    (fun i : Fin p ↦ (trueAccordParam ΘStar i i)⁻¹)
  have hγ_eq : gammaOne ΘStar = (ΩStar i₀ i₀)⁻¹ := by
    apply le_antisymm
    · rw [gammaOne_def, inv_diagPart_of_mem_accordDom hΩDom, linftyOpNorm_diagonal, Pi.norm_def]
      rw [← Real.coe_toNNReal _ (inv_pos.mpr (accordDom_pos' hΩDom i₀)).le, NNReal.coe_le_coe,
        Finset.sup_le_iff]
      intro i _
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (inv_pos.mpr (accordDom_pos' hΩDom i₀)).le,
        coe_nnNorm, Real.norm_of_nonneg (inv_pos.mpr (accordDom_pos' hΩDom i)).le, ← hi₀]
      exact Finset.le_sup' (fun k : Fin p ↦ (trueAccordParam ΘStar k k)⁻¹) (Finset.mem_univ i)
    · exact inv_trueAccordParam_diag_le_gammaOne hDom i₀
  have hΩi₀ : ΩStar i₀ i₀ ≤ ‖vecColMajorS S ΩStar‖ := by
    have hmem : (i₀, i₀) ∈ S := diag_mem_matrixSupport_of_posDef hΘ i₀
    have hle := norm_le_pi_norm (vecColMajorS S ΩStar) ⟨(i₀, i₀), hmem⟩
    simpa [Real.norm_of_nonneg (accordDom_pos' hΩDom i₀).le] using hle
  have hinv_le : (gammaOne ΘStar)⁻¹ ≤ 2 * kappaGamma SigmaStar ΘStar * gammaOne ΘStar := by
    conv_lhs => rw [hγ_eq, inv_inv]
    exact hΩi₀.trans hnorm_Omega
  have hγ_pos := gammaOne_pos_of_posDef hp hΘ
  have hmul_le := mul_le_mul_of_nonneg_left hinv_le hγ_pos.le
  rw [mul_inv_cancel₀ hγ_pos.ne'] at hmul_le
  nlinarith

/-- Structural lower bound `1 / 2 ≤ (max_i Σ*_{ii}) * κ_{Γ*}` whenever `1 ≤ p`, `Σ*, Θ*` are
positive definite, and `Θ* Σ* = 1`. -/
theorem one_half_le_sup_diag_cov_mul_kappaGamma (hp : 1 ≤ p)
    {SigmaStar ΘStar : Matrix (Fin p) (Fin p) ℝ}
    (hSigma : SigmaStar.PosDef) (hΘ : ΘStar.PosDef) (hInv : ΘStar * SigmaStar = 1) :
    (1 / 2 : ℝ) ≤ Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
      (fun i ↦ SigmaStar i i) * kappaGamma SigmaStar ΘStar := by
  have h1 := one_half_le_gammaOne_sq_mul_kappaGamma hp hSigma hΘ hInv
  have h2 := gammaOne_sq_le_sup_diag_cov hp hΘ hInv
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (kappaGamma_nonneg SigmaStar ΘStar))

end StructuralInequalities

section RemainderLemmaA9
variable {p : ℕ}

/-- Nonlinear diagonal remainder
`R(Δ_D) = -(Ω*_D + Δ_D)⁻¹ + Ω*_D⁻¹ - Ω*_D⁻¹ Δ_D Ω*_D⁻¹`. -/
noncomputable def accordDiagRemainder (ΩStar Δ : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  -(ΩStar + Δ).diagPart⁻¹ + ΩStar.diagPart⁻¹ -
    ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹

/-- Definitional expansion of `accordDiagRemainder`. -/
theorem accordDiagRemainder_def (ΩStar Δ : Matrix (Fin p) (Fin p) ℝ) :
    accordDiagRemainder ΩStar Δ = -(ΩStar + Δ).diagPart⁻¹ + ΩStar.diagPart⁻¹ -
      ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹ := by
  rfl

/-- Off-diagonal entries of `accordDiagRemainder` vanish identically. -/
@[simp] theorem accordDiagRemainder_apply_of_ne (ΩStar Δ : Matrix (Fin p) (Fin p) ℝ)
    {i j : Fin p} (hij : i ≠ j) :
    accordDiagRemainder ΩStar Δ i j = 0 := by
  rw [accordDiagRemainder_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
  have h1 : (ΩStar + Δ).diagPart⁻¹ i j = 0 := by
    rw [Matrix.diagPart_def, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hij]
  have h2 : ΩStar.diagPart⁻¹ i j = 0 := by
    rw [Matrix.diagPart_def, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hij]
  have h3 : (ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) i j = 0 := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single i]
    · have h4 : (Δ.diagPart * ΩStar.diagPart⁻¹) i j = 0 := by
        rw [diagPart_mul_apply, Matrix.diagPart_def, Matrix.inv_diagonal,
          Matrix.diagonal_apply_ne _ hij, mul_zero]
      rw [h4, mul_zero]
    · intro k _ hk
      have hki : ΩStar.diagPart⁻¹ i k = 0 := by
        rw [Matrix.diagPart_def, Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ hk.symm]
      rw [hki, zero_mul]
    · simp
  rw [h1, h2, h3]; ring

/-- Closed-form diagonal entries of `accordDiagRemainder` on `accordDom p`. -/
theorem accordDiagRemainder_apply_diag {ΩStar Δ : Matrix (Fin p) (Fin p) ℝ}
    (hΩ : ΩStar ∈ accordDom p) (hΩΔ : ΩStar + Δ ∈ accordDom p) (i : Fin p) :
    accordDiagRemainder ΩStar Δ i i =
      -(Δ i i) ^ 2 / ((ΩStar i i) ^ 2 * (ΩStar i i + Δ i i)) := by
  have h1 : 0 < ΩStar i i := accordDom_pos' hΩ i
  have h2 : 0 < ΩStar i i + Δ i i := accordDom_pos' hΩΔ i
  rw [accordDiagRemainder_def]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, inv_diagPart_apply hΩ,
    inv_diagPart_apply hΩΔ, ↓reduceIte]
  have h3 : (ΩStar.diagPart⁻¹ * Δ.diagPart * ΩStar.diagPart⁻¹) i i =
      (ΩStar i i)⁻¹ * Δ i i * (ΩStar i i)⁻¹ := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · have h4 : (ΩStar.diagPart⁻¹ * Δ.diagPart) i i = (ΩStar i i)⁻¹ * Δ i i := by
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [inv_diagPart_apply hΩ, diagPart_apply]; simp
        · intro k _ hk; rw [inv_diagPart_apply hΩ, diagPart_apply]; simp [hk]
        · simp
      rw [h4, inv_diagPart_apply hΩ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro k _ hk; simp [inv_diagPart_apply hΩ, hk]
    · simp
  rw [h3]
  field_simp [h1.ne', h2.ne']; ring

/-- Power-series representation of `accordDiagRemainder` when `‖diagPart Δ‖_∞ * γ₁ < 1`:
`R(Δ_D) = -Ω*_D⁻¹ * ∑' k, (-Δ_D Ω*_D⁻¹)^(k + 2)`. -/
theorem accordDiagRemainder_eq_neg_mul_tsum {ΘStar Δ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p)
    (hsmall : Matrix.entryMaxNorm Δ.diagPart * gammaOne ΘStar < 1) :
    accordDiagRemainder (trueAccordParam ΘStar) Δ =
      -(trueAccordParam ΘStar).diagPart⁻¹ *
        ∑' k : ℕ, (-Δ.diagPart * (trueAccordParam ΘStar).diagPart⁻¹) ^ (k + 2) := by
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hΘ
  have hentry : ∀ i : Fin p, |Δ i i / ΩStar i i| < 1 := fun i ↦ by
    have hΩi := accordDom_pos' hΩDom i
    have h1 : |Δ i i| ≤ Matrix.entryMaxNorm Δ.diagPart := by
      simpa [diagPart_apply] using Matrix.abs_entry_le_entryMaxNorm Δ.diagPart i i
    have h2 : (ΩStar i i)⁻¹ ≤ gammaOne ΘStar := inv_trueAccordParam_diag_le_gammaOne hΘ i
    calc |Δ i i / ΩStar i i| = |Δ i i| * (ΩStar i i)⁻¹ := by
          rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hΩi)]
      _ ≤ Matrix.entryMaxNorm Δ.diagPart * gammaOne ΘStar :=
          mul_le_mul h1 h2 (inv_pos.mpr hΩi).le (Matrix.entryMaxNorm_nonneg _)
      _ < 1 := hsmall
  have hΩΔ : ΩStar + Δ ∈ accordDom p := mem_accordDom_iff.mpr fun i ↦ by
    have hΩi := accordDom_pos' hΩDom i
    have hlt := (abs_lt.mp (hentry i)).1
    rw [lt_div_iff₀ hΩi] at hlt
    simp only [Matrix.add_apply]; linarith
  let dvec : Fin p → ℝ := fun i ↦ -Δ i i / ΩStar i i
  have hmat_eq : -Δ.diagPart * ΩStar.diagPart⁻¹ = Matrix.diagonal dvec := by
    ext i j; by_cases hij : i = j
    · subst hij
      rw [Matrix.neg_mul, Matrix.neg_apply, diagPart_mul_apply, inv_diagPart_apply hΩDom,
        Matrix.diagonal_apply_eq]
      simp [dvec, div_eq_mul_inv]
    · rw [Matrix.neg_mul, Matrix.neg_apply, diagPart_mul_apply, inv_diagPart_apply hΩDom,
        Matrix.diagonal_apply_ne _ hij]
      simp [hij]
  have hpow_eq : ∀ k : ℕ, (-Δ.diagPart * ΩStar.diagPart⁻¹) ^ (k + 2) =
      Matrix.diagonal (fun i ↦ dvec i ^ (k + 2)) := fun k ↦ by
    rw [hmat_eq, Matrix.diagonal_pow]; rfl
  have hsum_vec : ∀ i : Fin p, Summable (fun k : ℕ ↦ dvec i ^ (k + 2)) := fun i ↦ by
    have hi : |dvec i| < 1 := by simpa [dvec, neg_div] using hentry i
    exact (summable_geometric_of_abs_lt_one hi).comp_injective
      (fun a b (hab : a + 2 = b + 2) ↦ by omega)
  have hsum_pi : Summable (fun k : ℕ ↦ fun i : Fin p ↦ dvec i ^ (k + 2)) :=
    Pi.summable.mpr hsum_vec
  have htsum_apply : ∀ i : Fin p,
      (∑' k : ℕ, (fun i : Fin p ↦ dvec i ^ (k + 2))) i = ∑' k : ℕ, dvec i ^ (k + 2) := fun i ↦ by
    have hhs := (Pi.hasSum (f := fun k : ℕ ↦ fun j : Fin p ↦ dvec j ^ (k + 2))
      (g := ∑' k : ℕ, fun j : Fin p ↦ dvec j ^ (k + 2))).mp hsum_pi.hasSum i
    exact hhs.tsum_eq.symm
  have htsum_diag : (∑' k : ℕ, (-Δ.diagPart * ΩStar.diagPart⁻¹) ^ (k + 2)) =
      Matrix.diagonal (fun i ↦ ∑' k : ℕ, dvec i ^ (k + 2)) := by
    simp_rw [hpow_eq, ← Matrix.diagonal_tsum (f := fun k i ↦ dvec i ^ (k + 2))]
    congr 1; ext i; exact htsum_apply i
  rw [htsum_diag]
  ext i j; by_cases hij : i = j
  · subst hij
    have hΩi := accordDom_pos' hΩDom i
    have hΩΔi : 0 < ΩStar i i + Δ i i := accordDom_pos' hΩΔ i
    rw [accordDiagRemainder_apply_diag hΩDom hΩΔ i]
    rw [Matrix.neg_mul, Matrix.neg_apply, inv_diagPart_of_mem_accordDom hΩDom,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    have hi : |dvec i| < 1 := by simpa [dvec, neg_div] using hentry i
    have hgeom : (∑' k : ℕ, dvec i ^ (k + 2)) = dvec i ^ 2 / (1 - dvec i) := by
      have hshift : (fun k : ℕ ↦ dvec i ^ (k + 2)) = fun k : ℕ ↦ dvec i ^ 2 * dvec i ^ k := by
        ext k; ring
      rw [hshift, tsum_mul_left, tsum_geometric_of_abs_lt_one hi, div_eq_mul_inv]
    rw [hgeom]; simp only [dvec]
    field_simp [hΩi.ne', hΩΔi.ne']; ring
  · rw [accordDiagRemainder_apply_of_ne ΩStar Δ hij]
    rw [Matrix.neg_mul, Matrix.neg_apply, inv_diagPart_of_mem_accordDom hΩDom,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij, neg_zero]

/-- If `Θ* ∈ accordDom p` and `‖Δ‖_∞ ≤ 1 / (3 γ₁)`, then `Ω* + Δ ∈ accordDom p` and
`‖R(Δ_D)‖_∞ ≤ (3 / 2) γ₁³ ‖Δ‖_∞²`. -/
theorem entryMaxNorm_accordDiagRemainder_le (hp : 1 ≤ p) {ΘStar Δ : Matrix (Fin p) (Fin p) ℝ}
    (hΘ : ΘStar ∈ accordDom p) (hΔ : Matrix.entryMaxNorm Δ ≤ 1 / (3 * gammaOne ΘStar)) :
    trueAccordParam ΘStar + Δ ∈ accordDom p ∧
      Matrix.entryMaxNorm (accordDiagRemainder (trueAccordParam ΘStar) Δ) ≤
        (3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * Matrix.entryMaxNorm Δ ^ 2 := by
  let ΩStar := trueAccordParam ΘStar
  have hΩDom : ΩStar ∈ accordDom p := trueAccordParam_mem_accordDom hΘ
  let i₀ : Fin p := ⟨0, by omega⟩
  have hγ_pos : 0 < gammaOne ΘStar := lt_of_lt_of_le
    (inv_pos.mpr (accordDom_pos' hΩDom i₀)) (inv_trueAccordParam_diag_le_gammaOne hΘ i₀)
  have hΩΔ : ΩStar + Δ ∈ accordDom p := mem_accordDom_iff.mpr fun i ↦ by
    have hΩi := accordDom_pos' hΩDom i
    have hγi := inv_trueAccordParam_diag_le_gammaOne hΘ i
    have h1 : |Δ i i| ≤ 1 / (3 * gammaOne ΘStar) :=
      (Matrix.abs_entry_le_entryMaxNorm Δ i i).trans hΔ
    have h2 : 1 / (3 * gammaOne ΘStar) ≤ ΩStar i i / 3 := by
      rw [one_div, mul_inv_rev, mul_comm (gammaOne ΘStar)⁻¹]
      have hinv := (inv_anti₀ (inv_pos.mpr hΩi) hγi).trans_eq (inv_inv (ΩStar i i))
      nlinarith
    have hlow := (abs_le.mp (h1.trans h2)).1
    simp only [Matrix.add_apply]; linarith
  refine ⟨hΩΔ, ?_⟩
  rw [entryMaxNorm_le_iff_of_nonneg (by positivity)]; intro i j
  by_cases hij : i = j
  · subst hij
    rw [accordDiagRemainder_apply_diag hΩDom hΩΔ i, abs_div, abs_neg, abs_pow]
    have hΩi := accordDom_pos' hΩDom i
    have hγi := inv_trueAccordParam_diag_le_gammaOne hΘ i
    have h_low : (2 / 3 : ℝ) * ΩStar i i ≤ ΩStar i i + Δ i i := by
      have h1 : |Δ i i| ≤ 1 / (3 * gammaOne ΘStar) :=
        (Matrix.abs_entry_le_entryMaxNorm Δ i i).trans hΔ
      have h2 : 1 / (3 * gammaOne ΘStar) ≤ ΩStar i i / 3 := by
        rw [one_div, mul_inv_rev, mul_comm (gammaOne ΘStar)⁻¹]
        have hinv := (inv_anti₀ (inv_pos.mpr hΩi) hγi).trans_eq (inv_inv (ΩStar i i))
        nlinarith
      linarith [(abs_le.mp (h1.trans h2)).1]
    have hden_pos : 0 < (2 / 3 : ℝ) * ΩStar i i ^ 3 := by positivity
    have hden_le : (2 / 3 : ℝ) * ΩStar i i ^ 3 ≤ |ΩStar i i ^ 2 * (ΩStar i i + Δ i i)| := by
      have hpos_prod : 0 < ΩStar i i ^ 2 * (ΩStar i i + Δ i i) :=
        mul_pos (sq_pos_of_pos hΩi) (accordDom_pos' hΩΔ i)
      rw [abs_of_pos hpos_prod]
      nlinarith [sq_pos_of_pos hΩi]
    calc |Δ i i| ^ 2 / |ΩStar i i ^ 2 * (ΩStar i i + Δ i i)|
        ≤ Matrix.entryMaxNorm Δ ^ 2 / ((2 / 3 : ℝ) * ΩStar i i ^ 3) :=
          div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _)
            (Matrix.abs_entry_le_entryMaxNorm Δ i i) 2) hden_pos hden_le
      _ = (3 / 2 : ℝ) * (ΩStar i i)⁻¹ ^ 3 * Matrix.entryMaxNorm Δ ^ 2 := by
          field_simp [hΩi.ne']
      _ ≤ (3 / 2 : ℝ) * gammaOne ΘStar ^ 3 * Matrix.entryMaxNorm Δ ^ 2 := by
          gcongr
  · rw [accordDiagRemainder_apply_of_ne ΩStar Δ hij, abs_zero]
    positivity

end RemainderLemmaA9

end Papers.arxiv_2412_11554
