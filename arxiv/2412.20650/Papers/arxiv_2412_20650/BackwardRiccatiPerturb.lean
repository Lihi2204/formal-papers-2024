module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wencan Wang and Huanjun Zhang,
   "Indefinite linear quadratic control of mean-field backward stochastic differential equation",
   arXiv:2412.20650 (v1), https://arxiv.org/abs/2412.20650. Dedicated to the public domain (2024)
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20650.BackwardRiccatiLimit

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Topology.Instances.Matrix

/-!
# Backward LQ Riccati Equations: Perturbation, Lyapunov Defect, and Uniform Positivity Helpers

Helper infrastructure for the converse terminal-perturbation and inversion theorem
(`\label{th: sufficient}`, `lines 1268–1323`) of Wencan Wang and Huanjun Zhang, *Indefinite linear
quadratic control of mean-field backward stochastic differential equation* (`arXiv:2412.20650v1`),
under standard Lean axioms: ball invertibility bounds, symmetric Frobenius clamping, small-defect
quadratic positivity, resolvent congruence, backward Lyapunov defect positivity, open
positive-definiteness neighborhoods, uniform coercivity from inverse bounds, and clamped
Carathéodory perturbation ODEs.

## Main declarations

- **Matrix perturbation & clamping helpers**:
  `isUnit_one_add_of_norm_le_half`, `isUnit_add_of_norm_inv_mul_le_half`, `symmClamp`,
  `symmClamp_props`, `posSemidef_and_posDef_sub_self_mul_mul_self`,
  `inv_one_add_mul_mul_sub_congruence`, `backwardRiccati2RHS_sub_expand`.
- **Lyapunov defect, uniform positivity, and clamped backward perturbations**:
  `posDef_of_backward_lyapunov_defect`, `posDef_of_open_nhds_symm`,
  `isUniformlyPosDefOn_of_ae_posDef_and_inv_norm_le`, `isUniformlyPosDefOn_blockDiag_R2`,
  `exists_clamped_backward2_sol`, `exists_clamped_backward1_sol`.

## Source correspondence

- `main.tex` (`arXiv:2412.20650v1`):
  - Section 4 (`\label{th: sufficient}`, `lines 1268–1323`): small-perturbation solvability,
    Lyapunov defect comparison, and uniform coercivity of perturbed resolvents.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_20650

open MeasureTheory Filter Set
open scoped NNReal ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace Topology MatrixOrder

/-! ### Perturbation, Lyapunov Defect, and Clamped ODE Helpers -/

section PerturbationHelpers

private lemma isSymm_integral_of_ae {n : ℕ} {T : ℝ≥0}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {K δ : ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ K))
    (g : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hg_cont : ContinuousOn g (Icc (0 : ℝ) T))
    (hg_eq : ∀ t ∈ Icc (0 : ℝ) T, g t = δ • 1 - ∫ s in t..(T : ℝ), f s (g s))
    (hae_sym : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), (f s (g s)).IsSymm) :
    ∀ t ∈ Icc (0 : ℝ) T, (g t).IsSymm := by
  let trCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.mkContinuous
      { toFun := Matrix.transpose
        map_add' := Matrix.transpose_add
        map_smul' := fun r X ↦ Matrix.transpose_smul r X }
      1 (fun X ↦ by simp)
  intro t ht
  have hint_f := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    ((hf.integrableOn_comp hg_cont).mono_set (Icc_subset_Icc_left ht.1))
  have hcomm := trCLM.intervalIntegral_comp_comm hint_f
  have hcongr : ∫ s in t..(T : ℝ), (f s (g s))ᵀ = ∫ s in t..(T : ℝ), f s (g s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_sym] with s hs hmem
    exact (hs ⟨ht.1.trans (uIoc_of_le ht.2 ▸ hmem).1.le, (uIoc_of_le ht.2 ▸ hmem).2⟩).eq
  rw [Matrix.IsSymm, hg_eq t ht, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one]
  change δ • 1 - trCLM (∫ s in t..(T : ℝ), f s (g s)) = _
  exact congrArg (δ • 1 - ·) (hcomm.symm.trans hcongr)

/-- If `‖M‖ ≤ 1 / 2`, then `1 + M` is invertible with `‖(1 + M)⁻¹‖ ≤ 2 * ‖1‖`. -/
theorem isUnit_one_add_of_norm_le_half {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ‖M‖ ≤ 1 / 2) : IsUnit (1 + M) ∧
      ‖(1 + M)⁻¹‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
  have hker : Function.Injective (1 + M).mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hv' : (1 + M) *ᵥ v = 0 := hv
    have hnorm : ‖WithLp.toLp 2 v‖ ≤ (1 / 2) * ‖WithLp.toLp 2 v‖ := by
      have h0 : matVecMul (1 + M) (WithLp.toLp 2 v) = 0 := by
        ext i; simp [matVecMul_apply, hv']
      rw [add_matVecMul, one_matVecMul, add_eq_zero_iff_eq_neg] at h0
      calc ‖WithLp.toLp 2 v‖ = ‖matVecMul M (WithLp.toLp 2 v)‖ := by
            conv_lhs => rw [h0, norm_neg]
        _ ≤ ‖M‖ * ‖WithLp.toLp 2 v‖ := norm_matVecMul_le M _
        _ ≤ (1 / 2) * ‖WithLp.toLp 2 v‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg _)
    have hv0 : WithLp.toLp 2 v = 0 := norm_le_zero_iff.mp (by linarith)
    ext i; exact congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hv0
  have hu : IsUnit (1 + M) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hd; obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv0 (hker (by simpa only [Matrix.mulVecLin_apply, map_zero] using hv))
  have hid : (1 + M)⁻¹ = 1 - M * (1 + M)⁻¹ := by
    have h1 := Matrix.mul_nonsing_inv (1 + M) ((Matrix.isUnit_iff_isUnit_det _).mp hu)
    rw [Matrix.add_mul, Matrix.one_mul] at h1; exact eq_sub_of_add_eq h1
  refine ⟨hu, ?_⟩
  have hnb : ‖(1 + M)⁻¹‖ ≤ ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ + (1 / 2) * ‖(1 + M)⁻¹‖ := by
    conv_lhs => rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add_right ((Matrix.frobenius_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) _)
  linarith

/-- Perturbation invertibility: if `A` is a unit and `‖A⁻¹ * E‖ ≤ 1 / 2`, then `A + E` is a
unit with `‖(A + E)⁻¹‖ ≤ 2 * ‖1‖ * ‖A⁻¹‖`. -/
theorem isUnit_add_of_norm_inv_mul_le_half {n : ℕ} {A E : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hE : ‖A⁻¹ * E‖ ≤ 1 / 2) : IsUnit (A + E) ∧
      ‖(A + E)⁻¹‖ ≤ 2 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ * ‖A⁻¹‖ := by
  have hdA := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hfac : A + E = A * (1 + A⁻¹ * E) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdA,
      Matrix.one_mul]
  obtain ⟨hu1, hb1⟩ := isUnit_one_add_of_norm_le_half hE
  refine ⟨hfac ▸ hA.mul hu1, ?_⟩
  rw [hfac, Matrix.mul_inv_rev]
  exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))

/-- Symmetrized Frobenius-ball projection of radius `r`. -/
def symmClamp {n : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let S := (1 / 2 : ℝ) • (X + Xᵀ)
  (min 1 (r / max ‖S‖ r)) • S

/-- Properties of `symmClamp r`: symmetry, norm bound `≤ r`, identity on symmetric matrices of
norm `≤ r`, and global Lipschitz constant `2`. -/
theorem symmClamp_props {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (∀ X : Matrix (Fin n) (Fin n) ℝ, (symmClamp r X).IsSymm ∧ ‖symmClamp r X‖ ≤ r) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm → ‖X‖ ≤ r → symmClamp r X = X) ∧
      ∀ X Y : Matrix (Fin n) (Fin n) ℝ, ‖symmClamp r X - symmClamp r Y‖ ≤ 2 * ‖X - Y‖ := by
  have hsym (X : Matrix (Fin n) (Fin n) ℝ) : ((1 / 2 : ℝ) • (X + Xᵀ)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
      add_comm]
  have hproj_le (S : Matrix (Fin n) (Fin n) ℝ) : ‖(min 1 (r / max ‖S‖ r)) • S‖ ≤ r := by
    have hmax : 0 < max ‖S‖ r := lt_of_lt_of_le hr (le_max_right _ _)
    rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hr.le hmax.le))]
    by_cases hle : ‖S‖ ≤ r
    · rw [max_eq_right hle, div_self hr.ne', min_self, one_mul]; exact hle
    · push Not at hle
      rw [max_eq_left hle.le, min_eq_right ((div_le_one (by linarith)).mpr hle.le),
        div_mul_cancel₀ _ (by linarith)]
  have hrad (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ) :
      ‖(min 1 (r / max ‖S₁‖ r)) • S₁ - (min 1 (r / max ‖S₂‖ r)) • S₂‖ ≤ 2 * ‖S₁ - S₂‖ := by
    have hstep (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : ‖B‖ ≤ ‖A‖) :
        ‖(min 1 (r / max ‖A‖ r)) • A - (min 1 (r / max ‖B‖ r)) • B‖ ≤ 2 * ‖A - B‖ := by
      set α := min 1 (r / max ‖A‖ r); set β := min 1 (r / max ‖B‖ r)
      have hα0 : 0 ≤ α :=
        le_min zero_le_one (div_nonneg hr.le (lt_of_lt_of_le hr (le_max_right _ _)).le)
      have hid : α • A - β • B = α • (A - B) + (α - β) • B := by rw [smul_sub, sub_smul]; abel
      rw [hid]; refine (norm_add_le _ _).trans ?_
      have h1 : ‖α • (A - B)‖ ≤ ‖A - B‖ := by
        rw [norm_smul, Real.norm_of_nonneg hα0]
        exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
      have h2 : ‖(α - β) • B‖ ≤ ‖A - B‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hdiff : |α - β| * ‖B‖ ≤ ‖A‖ - ‖B‖ := by
          by_cases hAr : ‖A‖ ≤ r
          · have hBr : ‖B‖ ≤ r := hAB.trans hAr
            simp [α, β, max_eq_right hAr, max_eq_right hBr, div_self hr.ne']; linarith
          · push Not at hAr
            have hαeq : α = r / ‖A‖ := by
              dsimp [α]; rw [max_eq_left hAr.le]
              exact min_eq_right ((div_le_one (by linarith)).mpr hAr.le)
            by_cases hBr : ‖B‖ ≤ r
            · have hβeq : β = 1 := by simp [β, max_eq_right hBr, div_self hr.ne']
              have hrA : r / ‖A‖ ≤ 1 := (div_le_one (by linarith)).mpr hAr.le
              rw [hαeq, hβeq, abs_of_nonpos (sub_nonpos.mpr hrA)]
              have : (1 - r / ‖A‖) * ‖B‖ ≤ (1 - r / ‖A‖) * r :=
                mul_le_mul_of_nonneg_left hBr (sub_nonneg.mpr hrA)
              have hA0 : 0 < ‖A‖ := lt_trans hr hAr
              have hmul : (1 - r / ‖A‖) * ‖A‖ = ‖A‖ - r := by field_simp
              have : (1 - r / ‖A‖) * r ≤ (1 - r / ‖A‖) * ‖A‖ :=
                mul_le_mul_of_nonneg_left hAr.le (sub_nonneg.mpr hrA)
              linarith
            · push Not at hBr
              have hβeq : β = r / ‖B‖ := by
                dsimp [β]; rw [max_eq_left hBr.le]
                exact min_eq_right ((div_le_one (by linarith)).mpr hBr.le)
              have hB0 : 0 < ‖B‖ := lt_trans hr hBr; have hA0 : 0 < ‖A‖ := lt_trans hr hAr
              have hle : r / ‖A‖ ≤ r / ‖B‖ := div_le_div_of_nonneg_left hr.le hB0 hAB
              rw [hαeq, hβeq, abs_of_nonpos (sub_nonpos.mpr hle)]
              have : (r / ‖B‖ - r / ‖A‖) * ‖B‖ = (r / ‖A‖) * (‖A‖ - ‖B‖) := by field_simp
              have hrA : r / ‖A‖ ≤ 1 := (div_le_one hA0).mpr hAr.le
              nlinarith [sub_nonneg.mpr hAB]
        exact hdiff.trans (norm_sub_norm_le A B)
      linarith
    rcases le_total ‖S₂‖ ‖S₁‖ with h | h
    · exact hstep S₁ S₂ h
    · rw [← norm_neg, neg_sub, norm_sub_rev S₁ S₂]; exact hstep S₂ S₁ h
  refine ⟨fun X ↦ ⟨?_, hproj_le _⟩, fun X hXs hXn ↦ ?_, fun X Y ↦ (hrad _ _).trans ?_⟩
  · dsimp [symmClamp]; exact (hsym X).smul _
  · have hS : (1 / 2 : ℝ) • (X + Xᵀ) = X := by rw [hXs.eq, ← two_smul ℝ, smul_smul]; norm_num
    dsimp [symmClamp]; rw [hS, max_eq_right hXn, div_self hr.ne', min_self, one_smul]
  · have hsub : (1 / 2 : ℝ) • (X + Xᵀ) - (1 / 2 : ℝ) • (Y + Yᵀ) =
        (1 / 2 : ℝ) • ((X - Y) + (X - Y)ᵀ) := by
      rw [Matrix.transpose_sub, ← smul_sub]; congr 1; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri := (norm_add_le (X - Y) (X - Y)ᵀ).trans (by rw [frobenius_norm_transpose])
    linarith

/-- If `Δ ≥ 0`, `B` is symmetric, and `n * ‖B‖ * ‖Δ‖ ≤ 1 / 2`, then `Δ - Δ * B * Δ ≥ 0`
(and is positive definite whenever `Δ > 0`). -/
theorem posSemidef_and_posDef_sub_self_mul_mul_self {n : ℕ}
    {Δ B : Matrix (Fin n) (Fin n) ℝ} (hΔ : Δ.PosSemidef) (hB : B.IsSymm)
    (hsmall : (n : ℝ) * ‖B‖ * ‖Δ‖ ≤ 1 / 2) :
    (Δ - Δ * B * Δ).PosSemidef ∧ (Δ.PosDef → (Δ - Δ * B * Δ).PosDef) := by
  set S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Δ
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Δ)
  have hS_sym : Sᵀ = S := hS_psd.isHermitian.eq
  have hSS : S * S = Δ := by
    rw [show S * S = S * Sᵀ by rw [hS_sym]]
    exact hΔ.sqrt_mul_transpose_sqrt
  have hS_norm_sq : ‖S‖ ^ 2 ≤ (n : ℝ) * ‖Δ‖ := by
    rw [frobenius_norm_sq_eq]
    calc ∑ i : Fin n, ∑ j : Fin n, (S i j) ^ 2
        = ∑ i : Fin n, Δ i i := Finset.sum_congr rfl fun i _ ↦ by
          rw [← hSS, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ ↦ by
            have hij : S i j = S j i := by
              simpa only [Matrix.transpose_apply] using
                congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hS_sym
            rw [sq, hij]
      _ ≤ ∑ _ : Fin n, ‖Δ‖ := Finset.sum_le_sum fun i _ ↦
          (le_abs_self _).trans (abs_apply_le_frobenius_norm Δ i i)
      _ = (n : ℝ) * ‖Δ‖ := by simp [nsmul_eq_mul]
  have hSBS : ‖S * B * S‖ ≤ 1 / 2 := calc
    ‖S * B * S‖ ≤ ‖S‖ * ‖B‖ * ‖S‖ := norm_mul3_le S B S
    _ = ‖B‖ * ‖S‖ ^ 2 := by ring
    _ ≤ ‖B‖ * ((n : ℝ) * ‖Δ‖) := mul_le_mul_of_nonneg_left hS_norm_sq (norm_nonneg B)
    _ ≤ 1 / 2 := by linarith
  have hmid_pd : (1 - S * B * S).PosDef := by
    refine (posDef_iff_isSymm_and_inner_pos _).mpr ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, hS_sym, hB.eq, Matrix.mul_assoc]
    · rw [sub_matVecMul, one_matVecMul, inner_sub_left, real_inner_self_eq_norm_sq]
      have hcs := abs_real_inner_le_norm (matVecMul (S * B * S) x) x
      have hle : ⟪matVecMul (S * B * S) x, x⟫_ℝ ≤ (1 / 2) * ‖x‖ ^ 2 := calc
        ⟪matVecMul (S * B * S) x, x⟫_ℝ ≤ |⟪matVecMul (S * B * S) x, x⟫_ℝ| := le_abs_self _
        _ ≤ ‖matVecMul (S * B * S) x‖ * ‖x‖ := hcs
        _ ≤ (‖S * B * S‖ * ‖x‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_matVecMul_le _ _) (norm_nonneg _)
        _ ≤ ((1 / 2) * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hSBS (norm_nonneg _)) (norm_nonneg _)
        _ = (1 / 2) * ‖x‖ ^ 2 := by ring
      have hxpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      linarith
  have hfac : Sᴴ * (1 - S * B * S) * S = Δ - Δ * B * Δ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_sym, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hSS]; simp only [Matrix.mul_assoc]; rw [hSS, ← Matrix.mul_assoc S, hSS]
  refine ⟨hfac ▸ hmid_pd.posSemidef.conjTranspose_mul_mul_same S, fun hΔpd ↦ ?_⟩
  have hS_inj : Function.Injective S.mulVecLin := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hv' : S *ᵥ v = 0 := hv
    have hΔv : Δ *ᵥ v = 0 := by rw [← hSS, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_zero]
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hΔpd.isUnit
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd] using congrArg (Δ⁻¹ *ᵥ ·) hΔv
  exact hfac ▸ hmid_pd.conjTranspose_mul_mul_same hS_inj

/-- Congruence factorization for the difference of two resolvents
`(1 + Υ₁ * R)⁻¹ * Υ₁ - (1 + Υ₂ * R)⁻¹ * Υ₂`. -/
theorem inv_one_add_mul_mul_sub_congruence {n : ℕ} {Υ₁ Υ₂ R : Matrix (Fin n) (Fin n) ℝ}
    (hΥ₁ : Υ₁.IsSymm) (hΥ₂ : Υ₂.IsSymm) (hR : R.IsSymm)
    (h1 : IsUnit (1 + Υ₁ * R)) (h2 : IsUnit (1 + Υ₂ * R)) :
    let A := (1 + R * Υ₂)⁻¹
    let B := R * (1 + Υ₁ * R)⁻¹
    (1 + Υ₁ * R)⁻¹ * Υ₁ - (1 + Υ₂ * R)⁻¹ * Υ₂ =
      Aᵀ * ((Υ₁ - Υ₂) - (Υ₁ - Υ₂) * B * (Υ₁ - Υ₂)) * A ∧ B.IsSymm ∧ IsUnit A := by
  intro A B
  have hA_u : IsUnit A := Matrix.isUnit_nonsing_inv_iff.mpr (isUnit_one_add_mul_swap h2)
  have hA_T : Aᵀ = (1 + Υ₂ * R)⁻¹ := by
    dsimp [A]; rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_mul, hΥ₂.eq, hR.eq]
  have hB_sym : B.IsSymm := by
    dsimp [B]; rw [← inv_one_add_mul_mul_comm R Υ₁]
    exact isSymm_inv_one_add_mul_mul hR hΥ₁
  have hres : (1 + Υ₁ * R)⁻¹ = (1 + Υ₂ * R)⁻¹ - (1 + Υ₂ * R)⁻¹ * ((Υ₁ - Υ₂) * B) := by
    have hd1 := (Matrix.isUnit_iff_isUnit_det _).mp h1
    have hd2 := (Matrix.isUnit_iff_isUnit_det _).mp h2
    have hdiff : (1 + Υ₁ * R) - (1 + Υ₂ * R) = (Υ₁ - Υ₂) * R := by rw [Matrix.sub_mul]; abel
    calc (1 + Υ₁ * R)⁻¹ = (1 + Υ₂ * R)⁻¹ * ((1 + Υ₂ * R) * (1 + Υ₁ * R)⁻¹) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd2, Matrix.one_mul]
      _ = (1 + Υ₂ * R)⁻¹ * ((1 + Υ₁ * R) - (Υ₁ - Υ₂) * R) * (1 + Υ₁ * R)⁻¹ := by
          rw [← hdiff, sub_sub_cancel, Matrix.mul_assoc]
      _ = (1 + Υ₂ * R)⁻¹ - (1 + Υ₂ * R)⁻¹ * ((Υ₁ - Υ₂) * B) := by
          dsimp [B]; rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (1 + Υ₁ * R),
            Matrix.mul_nonsing_inv _ hd1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  refine ⟨?_, hB_sym, hA_u⟩
  rw [inv_one_add_mul_mul_sub h1 h2, hres, hA_T]
  dsimp only [A]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Difference expansion of `backwardRiccati2RHS` isolating the closed-loop Lyapunov linear
operator and quadratic resolvent defect when `X₁` and `X₂` are symmetric. -/
theorem backwardRiccati2RHS_sub_expand {n m : ℕ} (c : MeanFieldCoeffs n m)
    (w : MeanFieldWeights n m) (t : ℝ) {Υ₁ Υ₂ X₁ X₂ : Matrix (Fin n) (Fin n) ℝ}
    (hΥ₁ : Υ₁.IsSymm) (hX₁ : X₁.IsSymm) (hX₂ : X₂.IsSymm)
    (hR11 : (w.R11Tilde t).IsSymm) (hR22 : (w.R22Tilde t).IsSymm) :
    let K₁ := (1 + Υ₁ * w.R11Tilde t)⁻¹ * Υ₁
    let K₂ := (1 + Υ₂ * w.R11Tilde t)⁻¹ * Υ₂
    let M₁ := (c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * X₁
    let M₂ := (c.CTilde t)ᵀ + (w.S1Tilde t)ᵀ * X₂
    let N₁ := (c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * X₁
    let N₂ := (c.BTilde t)ᵀ + (w.S2Tilde t)ᵀ * X₂
    let F := c.ATilde t - ((1 / 2 : ℝ) • (M₁ + M₂))ᵀ * K₁ * (w.S1Tilde t)ᵀ -
      ((1 / 2 : ℝ) • (N₁ + N₂))ᵀ * (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ
    backwardRiccati2RHS c w t Υ₁ X₁ - backwardRiccati2RHS c w t Υ₂ X₂ =
      (X₁ - X₂) * Fᵀ + F * (X₁ - X₂) - M₂ᵀ * (K₁ - K₂) * M₂ := by
  intro K₁ K₂ M₁ M₂ N₁ N₂ F
  have hK₁s : K₁.IsSymm := isSymm_inv_one_add_mul_mul hΥ₁ hR11
  have hR22s : (w.R22Tilde t)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hR22.eq]
  have hΔs : (X₁ - X₂)ᵀ = X₁ - X₂ := (hX₁.sub hX₂).eq
  have hq {k : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ) (S : Matrix (Fin k) (Fin k) ℝ)
      (W : Matrix (Fin n) (Fin k) ℝ) (hS : S.IsSymm) (hAB : A - B = Wᵀ * (X₁ - X₂)) :
      Aᵀ * S * A - Bᵀ * S * B =
        (X₁ - X₂) * (((1 / 2 : ℝ) • (A + B))ᵀ * S * Wᵀ)ᵀ +
          (((1 / 2 : ℝ) • (A + B))ᵀ * S * Wᵀ) * (X₁ - X₂) := by
    have hT : (((1 / 2 : ℝ) • (A + B))ᵀ * S * Wᵀ)ᵀ = W * S * ((1 / 2 : ℝ) • (A + B)) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, hS.eq, Matrix.mul_assoc]
    have h1 : (A - B)ᵀ * S * (A + B) + (A + B)ᵀ * S * (A - B) =
        (2 : ℝ) • (Aᵀ * S * A - Bᵀ * S * B) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_sub, two_smul ℝ]; abel
    have h2 : (A - B)ᵀ * S * ((1 / 2 : ℝ) • (A + B)) + ((1 / 2 : ℝ) • (A + B))ᵀ * S * (A - B) =
        Aᵀ * S * A - Bᵀ * S * B := by
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← smul_add,
        h1, smul_smul]; norm_num
    rw [← h2, hT, hAB, Matrix.transpose_mul, Matrix.transpose_transpose, hΔs]
    simp only [Matrix.mul_assoc]
  have hMdiff : M₁ - M₂ = (w.S1Tilde t)ᵀ * (X₁ - X₂) := by
    dsimp [M₁, M₂]; rw [Matrix.mul_sub]; abel
  have hNdiff : N₁ - N₂ = (w.S2Tilde t)ᵀ * (X₁ - X₂) := by
    dsimp [N₁, N₂]; rw [Matrix.mul_sub]; abel
  have hqM := hq M₁ M₂ K₁ (w.S1Tilde t) hK₁s hMdiff
  have hqN := hq N₁ N₂ (w.R22Tilde t)⁻¹ (w.S2Tilde t) hR22s hNdiff
  rw [backwardRiccati2RHS_factored, backwardRiccati2RHS_factored]
  have hsplit : M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂ = (M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₁ * M₂) +
      M₂ᵀ * (K₁ - K₂) * M₂ := by simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have hFT : Fᵀ = (c.ATilde t)ᵀ - (((1 / 2 : ℝ) • (M₁ + M₂))ᵀ * K₁ * (w.S1Tilde t)ᵀ)ᵀ -
      (((1 / 2 : ℝ) • (N₁ + N₂))ᵀ * (w.R22Tilde t)⁻¹ * (w.S2Tilde t)ᵀ)ᵀ := by
    dsimp [F]; simp only [Matrix.transpose_sub]
  rw [show (X₁ * (c.ATilde t)ᵀ + c.ATilde t * X₁ -
        (M₁ᵀ * K₁ * M₁ + N₁ᵀ * (w.R22Tilde t)⁻¹ * N₁)) -
      (X₂ * (c.ATilde t)ᵀ + c.ATilde t * X₂ -
        (M₂ᵀ * K₂ * M₂ + N₂ᵀ * (w.R22Tilde t)⁻¹ * N₂)) =
    ((X₁ - X₂) * (c.ATilde t)ᵀ + c.ATilde t * (X₁ - X₂)) -
      ((M₁ᵀ * K₁ * M₁ - M₂ᵀ * K₂ * M₂) +
        (N₁ᵀ * (w.R22Tilde t)⁻¹ * N₁ - N₂ᵀ * (w.R22Tilde t)⁻¹ * N₂)) by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel, hsplit, hqM, hqN, hFT]
  dsimp [F]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel

private lemma hasDerivAt_entrywise_of_frobenius {n : ℕ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℝ} {f' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (h : @HasDerivAt ℝ _ (Matrix (Fin n) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toAddCommGroup
      Matrix.frobeniusNormedSpace.toModule
      Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ f f' t) :
    HasDerivAt f f' t := by
  let idCLM :
      @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ)
        (Matrix (Fin n) (Fin n) ℝ)
        Matrix.frobeniusNormedAddCommGroup.toUniformSpace.toTopologicalSpace
        Matrix.frobeniusNormedAddCommGroup.toAddCommGroup.toAddCommMonoid
        (Matrix (Fin n) (Fin n) ℝ) instTopologicalSpaceMatrix
        Matrix.addCommGroup.toAddCommMonoid
        Matrix.frobeniusNormedSpace.toModule Matrix.module :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_matrix fun i j ↦
        (@LipschitzWith.of_dist_le_mul _ _
          Matrix.frobeniusNormedAddCommGroup.toPseudoMetricSpace _
          1 (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) fun A B ↦ by
            simpa [Real.dist_eq, dist_eq_norm, one_mul] using
              abs_apply_le_frobenius_norm (A - B) i j).continuous }
  exact (idCLM.hasFDerivAt (x := f t)).comp t h

private lemma hasDerivAt_matrix_mul {n : ℕ} {c d : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {c' d' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hc : HasDerivAt c c' t) (hd : HasDerivAt d d' t) :
    HasDerivAt (fun s ↦ c s * d s) (c' * d t + c t * d') t := by
  have hc_s := hasDerivAt_iff_tendsto_slope_zero.mp hc
  have hd_s := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hd_t : Tendsto (fun h : ℝ ↦ d (t + h)) (𝓝[≠] 0) (𝓝 (d t)) := by
    have h1 : @ContinuousAt ℝ (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix
        (fun h : ℝ ↦ d (t + h)) 0 :=
      (show @ContinuousAt ℝ (Matrix (Fin n) (Fin n) ℝ) _ instTopologicalSpaceMatrix d (t + 0) by
        rw [add_zero]; exact hd.continuousAt).comp
        (continuous_const.add continuous_id).continuousAt
    exact (by simpa only [ContinuousAt, add_zero] using h1 :
      Tendsto (fun h : ℝ ↦ d (t + h)) (𝓝 0) (𝓝 (d t))).mono_left nhdsWithin_le_nhds
  refine hasDerivAt_iff_tendsto_slope_zero.mpr
    (((hc_s.mul hd_t).add (tendsto_const_nhds.mul hd_s)).congr fun h ↦ ?_)
  rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
  congr 1
  simp only [Matrix.sub_mul, Matrix.mul_sub]; abel

/-- Backward Lyapunov defect positivity: if `E' = E Fᵀ + F E - Q` a.e. on `[t₀, T]` with
`Q ≥ 0` a.e. and `E(T) = δ • 1` (`δ > 0`), then `E(t)` is positive definite for all
`t ∈ [t₀, T]`. -/
theorem posDef_of_backward_lyapunov_defect {n : ℕ} {T : ℝ≥0} {t₀ δ : ℝ}
    {E F Q : ℝ → Matrix (Fin n) (Fin n) ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) T) (hδ : 0 < δ)
    (hE_ac : AbsolutelyContinuousOnInterval E 0 T) (hE_sym : ∀ t ∈ Icc (0 : ℝ) T, (E t).IsSymm)
    (hE_T : E T = δ • 1) (hF : MemDetLinfty T F) (hQ : MemDetLinfty T Q)
    (hQ_psd : ∀ᵐ s ∂volume.restrict (Icc t₀ T), (Q s).PosSemidef)
    (hE_deriv : ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      HasDerivAt E (E s * (F s)ᵀ + F s * E s - Q s) s) :
    ∀ t ∈ Icc t₀ T, (E t).PosDef := by
  let mkLΨ (M : Matrix (Fin n) (Fin n) ℝ) :=
    LinearMap.mkContinuous
      ({ toFun := fun X ↦ -Mᵀ * X
         map_add' := fun X Y ↦ by rw [Matrix.mul_add]
         map_smul' := fun r X ↦ by rw [Matrix.mul_smul, RingHom.id_apply] } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
      ‖M‖ (fun X ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.neg_mul, norm_neg]
        exact (Matrix.frobenius_norm_mul _ _).trans (by rw [frobenius_norm_transpose]))
  let mkLΦ (M : Matrix (Fin n) (Fin n) ℝ) :=
    LinearMap.mkContinuous
      ({ toFun := fun X ↦ X * Mᵀ
         map_add' := fun X Y ↦ by rw [Matrix.add_mul]
         map_smul' := fun r X ↦ by rw [Matrix.smul_mul, RingHom.id_apply] } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
      ‖M‖ (fun X ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact (Matrix.frobenius_norm_mul _ _).trans (by rw [frobenius_norm_transpose, mul_comm]))
  let L_Ψ (s : ℝ) := mkLΨ (F s)
  let L_Φ (s : ℝ) := mkLΦ (F s)
  have hcont_LΨ : Continuous mkLΨ := by
    let lin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _ :=
      { toFun := mkLΨ
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun X ↦ by
          change -(M + N)ᵀ * X = -Mᵀ * X + -Nᵀ * X
          rw [Matrix.transpose_add, neg_add, Matrix.add_mul]
        map_smul' := fun r M ↦ ContinuousLinearMap.ext fun X ↦ by
          change -(r • M)ᵀ * X = r • (-Mᵀ * X)
          rw [Matrix.transpose_smul, Matrix.neg_mul, Matrix.smul_mul, Matrix.neg_mul, smul_neg] }
    exact lin.continuous_of_finiteDimensional
  have hcont_LΦ : Continuous mkLΦ := by
    let lin : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _ :=
      { toFun := mkLΦ
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun X ↦ by
          change X * (M + N)ᵀ = X * Mᵀ + X * Nᵀ
          rw [Matrix.transpose_add, Matrix.mul_add]
        map_smul' := fun r M ↦ ContinuousLinearMap.ext fun X ↦ by
          change X * (r • M)ᵀ = r • (X * Mᵀ)
          rw [Matrix.transpose_smul, Matrix.mul_smul] }
    exact lin.continuous_of_finiteDimensional
  have hF_asm : AEStronglyMeasurable F (volume.restrict (Icc (0 : ℝ) T)) :=
    hF.integrableOn.aestronglyMeasurable
  obtain ⟨CF, hCF0, hCF⟩ := hF.exists_ae_norm_le
  have hode_Ψ := ODE.isCaratheodoryLipschitzOn_linear (A := L_Ψ) (g := 0) T.coe_nonneg
    (hcont_LΨ.comp_aestronglyMeasurable hF_asm)
    (Integrable.mono' (integrableOn_const (C := CF) (hs := measure_Icc_lt_top.ne))
      (hcont_LΨ.comp_aestronglyMeasurable hF_asm).norm (hCF.mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans hs))
    (integrableOn_zero)
  have hode_Φ := ODE.isCaratheodoryLipschitzOn_linear (A := L_Φ) (g := 0) T.coe_nonneg
    (hcont_LΦ.comp_aestronglyMeasurable hF_asm)
    (Integrable.mono' (integrableOn_const (C := CF) (hs := measure_Icc_lt_top.ne))
      (hcont_LΦ.comp_aestronglyMeasurable hF_asm).norm (hCF.mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _).trans hs))
    (integrableOn_zero)
  let Ψ := hode_Ψ.backwardSol (1 : Matrix (Fin n) (Fin n) ℝ)
  let Φ := hode_Φ.backwardSol (1 : Matrix (Fin n) (Fin n) ℝ)
  have hΨ_ac := hode_Ψ.absolutelyContinuousOnInterval_backwardSol 1
  have hΦ_ac := hode_Φ.absolutelyContinuousOnInterval_backwardSol 1
  have hΨ_d : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Ψ (-(F s)ᵀ * Ψ s) s :=
    (hode_Ψ.ae_hasDerivAt_backwardSol 1).mono fun s hs ↦
      hasDerivAt_entrywise_of_frobenius (by simpa [Ψ, L_Ψ, mkLΨ] using hs)
  have hΦ_d : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt Φ (Φ s * (F s)ᵀ) s :=
    (hode_Φ.ae_hasDerivAt_backwardSol 1).mono fun s hs ↦
      hasDerivAt_entrywise_of_frobenius (by simpa [Φ, L_Φ, mkLΦ] using hs)
  have hmul_ac {A B : ℝ → Matrix (Fin n) (Fin n) ℝ}
      (hA : AbsolutelyContinuousOnInterval A 0 T) (hB : AbsolutelyContinuousOnInterval B 0 T) :
      AbsolutelyContinuousOnInterval (fun t ↦ A t * B t) 0 T := by
    obtain ⟨CA, hCA⟩ := hA.exists_bound
    obtain ⟨CB, hCB⟩ := hB.exists_bound
    rw [absolutelyContinuousOnInterval_iff] at hA hB ⊢
    intro ε hε
    have hK₁ : 0 < max CA 0 + 1 := by positivity
    have hK₂ : 0 < max CB 0 + 1 := by positivity
    obtain ⟨δ₁, hδ₁, hAδ⟩ := hA (ε / (2 * (max CB 0 + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hBδ⟩ := hB (ε / (2 * (max CA 0 + 1))) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun E hE hlen ↦ ?_⟩
    have hsumA := hAδ E hE (hlen.trans_le (min_le_left _ _))
    have hsumB := hBδ E hE (hlen.trans_le (min_le_right _ _))
    have hterm : ∀ i ∈ Finset.range E.1,
        dist (A (E.2 i).1 * B (E.2 i).1) (A (E.2 i).2 * B (E.2 i).2) ≤
          (max CA 0 + 1) * dist (B (E.2 i).1) (B (E.2 i).2) +
            (max CB 0 + 1) * dist (A (E.2 i).1) (A (E.2 i).2) := fun i hi ↦ by
      have hbA : ‖A (E.2 i).1‖ ≤ max CA 0 + 1 :=
        (hCA _ (hE.1 i hi).1).trans (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
      have hbB : ‖B (E.2 i).2‖ ≤ max CB 0 + 1 :=
        (hCB _ (hE.1 i hi).2).trans (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show A (E.2 i).1 * B (E.2 i).1 - A (E.2 i).2 * B (E.2 i).2 =
          A (E.2 i).1 * (B (E.2 i).1 - B (E.2 i).2) +
            (A (E.2 i).1 - A (E.2 i).2) * B (E.2 i).2 by
          rw [Matrix.mul_sub, Matrix.sub_mul]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_right hbA (norm_nonneg _)))
        ((Matrix.frobenius_norm_mul _ _).trans
          ((mul_le_mul_of_nonneg_left hbB (norm_nonneg _)).trans_eq (mul_comm _ _))))
    calc ∑ i ∈ Finset.range E.1, dist (A (E.2 i).1 * B (E.2 i).1) (A (E.2 i).2 * B (E.2 i).2)
        ≤ ∑ i ∈ Finset.range E.1, ((max CA 0 + 1) * dist (B (E.2 i).1) (B (E.2 i).2) +
            (max CB 0 + 1) * dist (A (E.2 i).1) (A (E.2 i).2)) := Finset.sum_le_sum hterm
      _ = (max CA 0 + 1) * ∑ i ∈ Finset.range E.1, dist (B (E.2 i).1) (B (E.2 i).2) +
            (max CB 0 + 1) * ∑ i ∈ Finset.range E.1, dist (A (E.2 i).1) (A (E.2 i).2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ < (max CA 0 + 1) * (ε / (2 * (max CA 0 + 1))) +
            (max CB 0 + 1) * (ε / (2 * (max CB 0 + 1))) :=
          add_lt_add (mul_lt_mul_of_pos_left hsumB hK₁) (mul_lt_mul_of_pos_left hsumA hK₂)
      _ = ε := by field_simp; ring
  have hΦΨ_eq : ∀ t ∈ Icc (0 : ℝ) T, Φ t * Ψ t = 1 := by
    have hd0 : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T), HasDerivAt (fun r ↦ Φ r * Ψ r) 0 s := by
      filter_upwards [hΦ_d, hΨ_d] with s h1 h2
      have hprod := hasDerivAt_matrix_mul h1 h2
      have h0 : Φ s * (F s)ᵀ * Ψ s + Φ s * (-(F s)ᵀ * Ψ s) = 0 := by
        simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
      rwa [h0] at hprod
    have hint :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        (x := fun r ↦ Φ r * Ψ r) T.coe_nonneg integrableOn_zero).mp ⟨hmul_ac hΦ_ac hΨ_ac, hd0⟩
    intro t ht
    simpa [Φ, Ψ, hode_Φ.backwardSol_terminal, hode_Ψ.backwardSol_terminal] using hint t ht
  let trCLM :=
    LinearMap.mkContinuous
      ({ toFun := Matrix.transpose
         map_add' := Matrix.transpose_add
         map_smul' := fun r X ↦ Matrix.transpose_smul r X } :
        Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
      1 (fun X ↦ by simp)
  have hΨT_ac : AbsolutelyContinuousOnInterval (fun t ↦ (Ψ t)ᵀ) 0 T :=
    (LipschitzWith.of_dist_le_mul (K := 1) (f := Matrix.transpose) fun X Y ↦ by
      simp [dist_eq_norm, ← Matrix.transpose_sub]).comp_absolutelyContinuousOnInterval hΨ_ac
  have hΨT_d : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      HasDerivAt (fun r ↦ (Ψ r)ᵀ) (-(Ψ s)ᵀ * F s) s := by
    filter_upwards [hΨ_d] with s hs
    have h1 : HasDerivAt (fun r ↦ (Ψ r)ᵀ) (-(F s)ᵀ * Ψ s)ᵀ s :=
      trCLM.hasFDerivAt.comp_hasDerivAt s hs
    rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.mul_neg, ← Matrix.neg_mul] at h1
    exact hasDerivAt_entrywise_of_frobenius h1
  let H (t : ℝ) : Matrix (Fin n) (Fin n) ℝ := (Ψ t)ᵀ * E t * Ψ t
  have hH_ac : AbsolutelyContinuousOnInterval H t₀ T :=
    (hmul_ac (hmul_ac hΨT_ac hE_ac) hΨ_ac).mono (uIcc_subset_uIcc
      (uIcc_of_le T.coe_nonneg ▸ ht₀) (uIcc_of_le T.coe_nonneg ▸ ⟨T.coe_nonneg, le_rfl⟩))
  have hsub_t0 : Icc t₀ (T : ℝ) ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ht₀.1
  have hH_d : ∀ᵐ s ∂volume.restrict (Icc t₀ T), HasDerivAt H (-((Ψ s)ᵀ * Q s * Ψ s)) s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t0 hΨT_d,
      ae_restrict_of_ae_restrict_of_subset hsub_t0 hΨ_d, hE_deriv] with s h1 h2 h3
    have hd := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul h1 h3) h2
    have halg : (-(Ψ s)ᵀ * F s * E s + (Ψ s)ᵀ * (E s * (F s)ᵀ + F s * E s - Q s)) * Ψ s +
        (Ψ s)ᵀ * E s * (-(F s)ᵀ * Ψ s) = -((Ψ s)ᵀ * Q s * Ψ s) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rwa [halg] at hd
  have hm_Ψ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hΨ_ac.continuousOn)
  have hnegQ_int := ((hm_Ψ.transpose.mul hQ).mul hm_Ψ).neg.integrableOn.mono_set hsub_t0
  have hH_int :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      (x := H) ht₀.2 hnegQ_int).mp ⟨hH_ac, hH_d⟩
  intro t ht
  have hHt_eq : H t = δ • 1 + ∫ s in t..(T : ℝ), (Ψ s)ᵀ * Q s * Ψ s := by
    have h1 := hH_int t ht
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, sub_neg_eq_add] at h1
    have hΨT : Ψ T = 1 := hode_Ψ.backwardSol_terminal 1
    simpa [H, Ψ, hΨT, hE_T] using h1
  have hH_pd : (H t).PosDef := by
    refine (posDef_iff_isSymm_and_inner_pos _).mpr ⟨?_, fun x hx ↦ ?_⟩
    · exact isSymm_transpose_mul_mul (hE_sym t (hsub_t0 ht)) (Ψ t)
    · let qCLM :=
        LinearMap.mkContinuous
          ({ toFun := fun M ↦ ⟪matVecMul M x, x⟫_ℝ
             map_add' := fun M N ↦ by rw [add_matVecMul, inner_add_left]
             map_smul' := fun r M ↦ by simp [smul_matVecMul, inner_smul_left] } :
            Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ)
          (‖x‖ ^ 2) (fun M ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
            calc |⟪matVecMul M x, x⟫_ℝ| ≤ ‖matVecMul M x‖ * ‖x‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖M‖ * ‖x‖) * ‖x‖ :=
                  mul_le_mul_of_nonneg_right (norm_matVecMul_le _ _) (norm_nonneg _)
              _ = ‖x‖ ^ 2 * ‖M‖ := by ring)
      have hint_sub := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (((hm_Ψ.transpose.mul hQ).mul hm_Ψ).integrableOn.mono_set
          (Icc_subset_Icc_left (ht₀.1.trans ht.1)))
      have hnn_int : 0 ≤ ∫ s in t..(T : ℝ), ⟪matVecMul ((Ψ s)ᵀ * Q s * Ψ s) x, x⟫_ℝ := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict ht.2 ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) hQ_psd]
          with s hs
        exact posSemidef_inner_matVecMul_nonneg
          (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hs.conjTranspose_mul_mul_same (Ψ s)) x
      have hcomm := qCLM.intervalIntegral_comp_comm hint_sub
      rw [hHt_eq, add_matVecMul, inner_add_left, smul_matVecMul, one_matVecMul, inner_smul_left,
        conj_trivial, real_inner_self_eq_norm_sq]
      change 0 < δ * ‖x‖ ^ 2 + qCLM (∫ s in t..(T : ℝ), (Ψ s)ᵀ * Q s * Ψ s)
      dsimp only [Ψ] at hcomm ⊢
      rw [← hcomm]
      exact add_pos_of_pos_of_nonneg (mul_pos hδ (sq_pos_of_pos (norm_pos_iff.mpr hx))) hnn_int
  have hΨ_u : IsUnit (Ψ t) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (IsUnit.of_mul_eq_one (Φ t).det
      (by rw [mul_comm, ← Matrix.det_mul, hΦΨ_eq t (hsub_t0 ht), Matrix.det_one]))
  have hΦ_inj : Function.Injective (Ψ t)⁻¹.mulVecLin := fun u v huv ↦ by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hΨ_u
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd] using
      congrArg (Ψ t *ᵥ ·) huv
  have hE_eq : ((Ψ t)⁻¹)ᴴ * H t * (Ψ t)⁻¹ = E t := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hΨ_u
    dsimp [H]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((Ψ t)ᵀ)⁻¹ (Ψ t)ᵀ,
      Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.one_mul,
      Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
  exact hE_eq ▸ hH_pd.conjTranspose_mul_mul_same hΦ_inj

/-- Symmetric Frobenius-ball openness of the positive-definite cone around `M`. -/
theorem posDef_of_open_nhds_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    ∃ η > 0, ∀ N : Matrix (Fin n) (Fin n) ℝ, N.IsSymm → ‖N - M‖ < η → N.PosDef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, one_pos, fun N hN _ ↦ (posDef_iff_isSymm_and_inner_pos N).mpr
      ⟨hN, fun x hx ↦ (hx (Subsingleton.elim x 0)).elim⟩⟩
  · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp [S]⟩
    have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪matVecMul M x, x⟫_ℝ) S :=
      ((continuous_matVecMul.comp (continuous_const.prodMk continuous_id)).inner
        continuous_id).continuousOn
    obtain ⟨x₀, hx₀S, hx₀min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn hS_ne hcont
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by subst h0; simp at hx₀S
    set α := ⟪matVecMul M x₀, x₀⟫_ℝ
    have hα : 0 < α := posDef_inner_matVecMul_pos hM hx₀_ne
    refine ⟨α, hα, fun N hN hNM ↦ (posDef_iff_isSymm_and_inner_pos N).mpr ⟨hN, fun x hx ↦ ?_⟩⟩
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u := ‖x‖⁻¹ • x
    have huS : u ∈ S := by simp [S, u, norm_smul, inv_mul_cancel₀ hxnorm.ne']
    have hMu : α ≤ ⟪matVecMul M u, u⟫_ℝ := hx₀min huS
    have hNu : 0 < ⟪matVecMul N u, u⟫_ℝ := by
      have hdiff : |⟪matVecMul (N - M) u, u⟫_ℝ| ≤ ‖N - M‖ := calc
        |⟪matVecMul (N - M) u, u⟫_ℝ| ≤ ‖matVecMul (N - M) u‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖N - M‖ * ‖u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (norm_matVecMul_le _ _) (norm_nonneg _)
        _ = ‖N - M‖ := by rw [mem_sphere_zero_iff_norm.mp huS]; ring
      rw [sub_matVecMul, inner_sub_left] at hdiff
      linarith [(abs_le.mp hdiff).1]
    have hscale : ⟪matVecMul N x, x⟫_ℝ = ‖x‖ ^ 2 * ⟪matVecMul N u, u⟫_ℝ := by
      dsimp [u]; rw [matVecMul_smul, inner_smul_left, inner_smul_right, conj_trivial]
      field_simp [hxnorm.ne']
    rw [hscale]; exact mul_pos (sq_pos_of_pos hxnorm) hNu

/-- Uniform positive definiteness on `[0, T]` from a.e. positive definiteness and a.e. uniform
bound `‖(M t)⁻¹‖ ≤ C`. -/
theorem isUniformlyPosDefOn_of_ae_posDef_and_inv_norm_le {n : ℕ} {T : ℝ≥0}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hpd : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), (M t).PosDef)
    (hinv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), ‖(M t)⁻¹‖ ≤ C) :
    IsUniformlyPosDefOn T M := by
  refine ⟨hpd.mono fun _ h ↦ h.isHermitian.isSymm, (C + 1)⁻¹, by positivity, ?_⟩
  filter_upwards [hpd, hinv] with t ht hC_t x
  set Q := CFC.sqrt (M t)
  have hQ_sym : Qᵀ = Q := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (M t))).isHermitian.eq
  have hQQ : Q * Q = M t := by
    rw [show Q * Q = Q * Qᵀ by rw [hQ_sym]]
    exact ht.posSemidef.sqrt_mul_transpose_sqrt
  have hQ_u : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr fun h0 ↦ ((Matrix.isUnit_iff_isUnit_det _).mp ht.isUnit).ne_zero
      (by rw [← hQQ, Matrix.det_mul, h0, mul_zero]))
  have hQinv_sq : Q⁻¹ * Q⁻¹ = (M t)⁻¹ := by rw [← Matrix.mul_inv_rev, hQQ]
  have hQinv_sym : (Q⁻¹)ᵀ = Q⁻¹ := by rw [Matrix.transpose_nonsing_inv, hQ_sym]
  have hinner_Q : ⟪matVecMul (M t) x, x⟫_ℝ = ‖matVecMul Q x‖ ^ 2 := by
    rw [← hQQ, ← matVecMul_matVecMul, inner_matVecMul_left, hQ_sym, real_inner_self_eq_norm_sq]
  have hinner_Qinv : ‖matVecMul Q⁻¹ x‖ ^ 2 ≤ C * ‖x‖ ^ 2 := by
    have heq : ‖matVecMul Q⁻¹ x‖ ^ 2 = ⟪matVecMul (M t)⁻¹ x, x⟫_ℝ := by
      rw [← hQinv_sq, ← matVecMul_matVecMul, inner_matVecMul_left, hQinv_sym,
        real_inner_self_eq_norm_sq]
    rw [heq]
    calc ⟪matVecMul (M t)⁻¹ x, x⟫_ℝ ≤ |⟪matVecMul (M t)⁻¹ x, x⟫_ℝ| := le_abs_self _
      _ ≤ ‖matVecMul (M t)⁻¹ x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖(M t)⁻¹‖ * ‖x‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (norm_matVecMul_le _ _) (norm_nonneg _)
      _ ≤ (C * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_t (norm_nonneg _)) (norm_nonneg _)
      _ = C * ‖x‖ ^ 2 := by ring
  have hx_eq : ‖x‖ ^ 2 = ⟪matVecMul Q x, matVecMul Q⁻¹ x⟫_ℝ := by
    rw [inner_matVecMul_right, hQinv_sym, matVecMul_matVecMul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ_u), one_matVecMul,
      real_inner_self_eq_norm_sq]
  have hsq : (‖x‖ ^ 2) ^ 2 ≤ ⟪matVecMul (M t) x, x⟫_ℝ * (C * ‖x‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (matVecMul Q x) (matVecMul Q⁻¹ x)) 2
    rw [sq_abs, mul_pow, ← hx_eq, ← hinner_Q] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hinner_Qinv
      (posSemidef_inner_matVecMul_nonneg ht.posSemidef x))
  by_cases hx0 : x = 0
  · simp [hx0, matVecMul_zero]
  · have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hmul : ‖x‖ ^ 2 ≤ ⟪matVecMul (M t) x, x⟫_ℝ * C := by nlinarith
    have hC1 : 0 < C + 1 := by linarith
    have hnn : 0 ≤ ⟪matVecMul (M t) x, x⟫_ℝ := posSemidef_inner_matVecMul_nonneg ht.posSemidef x
    rw [inv_mul_le_iff₀ hC1]; nlinarith

/-- Block-diagonal uniform positive definiteness of `forwardRiccatiBlockR2 w t (PiMat t)`
when `w.R12Tilde = 0` a.e. -/
theorem isUniformlyPosDefOn_blockDiag_R2 {n m : ℕ} {T : ℝ≥0}
    {w : MeanFieldWeights n m} {PiMat : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hR12 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), w.R12Tilde t = 0)
    (hTop : IsUniformlyPosDefOn T (fun t ↦ w.R11Tilde t + PiMat t))
    (hBot : IsUniformlyPosDefOn T w.R22Tilde) :
    IsUniformlyPosDefOn T (fun t ↦ forwardRiccatiBlockR2 w t (PiMat t)) := by
  obtain ⟨hTsym, α₁, hα₁, hTq⟩ := hTop; obtain ⟨hBsym, α₂, hα₂, hBq⟩ := hBot
  let e := finSumFinEquiv (m := n) (n := m)
  refine ⟨?_, min α₁ α₂, lt_min hα₁ hα₂, ?_⟩
  · filter_upwards [hR12, hTsym, hBsym] with t hr12 hts hbs
    rw [forwardRiccatiBlockR2_def, hr12, Matrix.transpose_zero]
    ext i j; simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases e.symm i with i₁ | i₂ <;> rcases e.symm j with j₁ | j₂
    · simp only [Matrix.fromBlocks_apply₁₁]; exact (hts.apply j₁ i₁).symm
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · simp [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁]
    · simp only [Matrix.fromBlocks_apply₂₂]; exact (hbs.apply j₂ i₂).symm
  · filter_upwards [hR12, hTq, hBq] with t hr12 htq hbq x
    let x₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ x.ofLp (e (Sum.inl i))
    let x₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ x.ofLp (e (Sum.inr j))
    have hnorm : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]; rw [← e.sum_comp]
      simp [x₁, x₂, Fintype.sum_sum_type]
    have hquad : ⟪matVecMul (forwardRiccatiBlockR2 w t (PiMat t)) x, x⟫_ℝ =
        ⟪matVecMul (w.R11Tilde t + PiMat t) x₁, x₁⟫_ℝ + ⟪matVecMul (w.R22Tilde t) x₂, x₂⟫_ℝ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, matVecMul_def,
        WithLp.equiv_symm_apply, WithLp.equiv_apply, dotProduct, forwardRiccatiBlockR2_def, hr12,
        Matrix.transpose_zero, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← e.sum_comp]; simp only [Fintype.sum_sum_type, e, Equiv.symm_apply_apply]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ congrArg (x.ofLp (e (Sum.inl i)) * ·) ?_
        rw [← e.sum_comp]; simp [x₁, e, Fintype.sum_sum_type]
      · refine Finset.sum_congr rfl fun i _ ↦ congrArg (x.ofLp (e (Sum.inr i)) * ·) ?_
        rw [← e.sum_comp]; simp [x₂, e, Fintype.sum_sum_type]
    rw [hnorm, hquad, mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (htq x₁))
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hbq x₂))

/-- Small clamped perturbation solver for the coupled backward Riccati equation `\eqref{eq.RE2}`
around a base solution `(Υ₀, ΥT₀)`. -/
theorem exists_clamped_backward2_sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ₀ ΥT₀ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22Tilde : IsUniformlyPosDefOn T w.R22Tilde)
    (hsol₀ : IsBackwardRiccati2Sol T c w Υ₀ ΥT₀)
    (hΥ₀_cont : ContinuousOn Υ₀ (Icc (0 : ℝ) T)) (hΥ₀_sym : ∀ t ∈ Icc (0 : ℝ) T, (Υ₀ t).IsSymm)
    {ε : ℝ} (hε : 0 < ε)
    (hε_small : ∃ M_R ≥ 0, ∃ M_inv ≥ 0, (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11Tilde t‖ ≤ M_R ∧ ‖(1 + Υ₀ t * w.R11Tilde t)⁻¹‖ ≤ M_inv) ∧
      ε * M_inv * M_R ≤ 1 / 2) :
    ∃ K ≥ 0, ∀ (Δ : ℝ → Matrix (Fin n) (Fin n) ℝ),
      ContinuousOn Δ (Icc (0 : ℝ) T) → (∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm ∧ ‖Δ t‖ ≤ ε) →
      ∀ δ : ℝ, ∃ ΔT : ℝ → Matrix (Fin n) (Fin n) ℝ,
        AbsolutelyContinuousOnInterval ΔT 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (ΔT t).IsSymm) ∧
          ΔT T = δ • 1 ∧
          (∀ t ∈ Icc (0 : ℝ) T, ‖ΔT t‖ ≤
            (‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ∫ s in t..(T : ℝ), K * ‖Δ s‖) *
              Real.exp (K * (T - t))) ∧
          ((∀ t ∈ Icc (0 : ℝ) T, ‖ΔT t‖ ≤ ε) →
            IsPerturbedBackwardRiccati2Sol T c w (δ • 1) (fun t ↦ Υ₀ t + Δ t)
              (fun t ↦ ΥT₀ t + ΔT t)) := by
  obtain ⟨M_R, hMR0, M_inv, hMinv0, hMRinv, hε_prod⟩ := hε_small
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_ae_coeff_weight_bound hc hw hR22Tilde
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hΥ₀_cont).isBounded.exists_norm_le
  obtain ⟨MT₀, hMT₀⟩ := (isCompact_Icc.image_of_continuousOn
    (uIcc_of_le T.coe_nonneg ▸ hsol₀.1.continuousOn)).isBounded.exists_norm_le
  let I1 : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  let B : ℝ := B₀ + max M₀ 0 + max MT₀ 0 + ε + 2 * I1 * M_inv + M_inv
  have hB0 : 0 ≤ B := by positivity
  let K : ℝ := 2 * backwardRiccatiLipConst n B
  have hK0 : 0 ≤ K := mul_nonneg zero_le_two (backwardRiccatiLipConst_nonneg n hB0)
  have hres_ball (t : ℝ) (hu₀ : IsUnit (1 + Υ₀ t * w.R11Tilde t))
      (hR : ‖w.R11Tilde t‖ ≤ M_R) (hI : ‖(1 + Υ₀ t * w.R11Tilde t)⁻¹‖ ≤ M_inv)
      {D : Matrix (Fin n) (Fin n) ℝ} (hD : ‖D‖ ≤ ε) :
      IsUnit (1 + (Υ₀ t + D) * w.R11Tilde t) ∧
        ‖(1 + (Υ₀ t + D) * w.R11Tilde t)⁻¹‖ ≤ 2 * I1 * M_inv := by
    have heq : 1 + (Υ₀ t + D) * w.R11Tilde t = (1 + Υ₀ t * w.R11Tilde t) + D * w.R11Tilde t := by
      rw [Matrix.add_mul]; abel
    rw [heq]
    have hsmall : ‖(1 + Υ₀ t * w.R11Tilde t)⁻¹ * (D * w.R11Tilde t)‖ ≤ 1 / 2 := calc
      ‖(1 + Υ₀ t * w.R11Tilde t)⁻¹ * (D * w.R11Tilde t)‖
          ≤ ‖(1 + Υ₀ t * w.R11Tilde t)⁻¹‖ * (‖D‖ * ‖w.R11Tilde t‖) :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ M_inv * (ε * M_R) := by gcongr
      _ = ε * M_inv * M_R := by ring
      _ ≤ 1 / 2 := hε_prod
    have hres := isUnit_add_of_norm_inv_mul_le_half hu₀ hsmall
    exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left hI (by positivity))⟩
  refine ⟨K, hK0, fun Δ hΔ_cont hΔ_bnd δ ↦ ?_⟩
  let f (s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    backwardRiccati2RHS c w s (Υ₀ s + Δ s) (ΥT₀ s + symmClamp ε Z) -
      backwardRiccati2RHS c w s (Υ₀ s) (ΥT₀ s)
  have hclamp := symmClamp_props (n := n) hε
  have hm_Υ₀ := memDetLinfty_of_continuousOn hΥ₀_cont
  have hm_ΥT₀ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol₀.1.continuousOn)
  have hm_Δ := memDetLinfty_of_continuousOn hΔ_cont
  have hae_uΔ : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      IsUnit (1 + (Υ₀ s + Δ s) * w.R11Tilde s) ∧
        ‖(1 + (Υ₀ s + Δ s) * w.R11Tilde s)⁻¹‖ ≤ 2 * I1 * M_inv := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol₀.2.2.2.1, hMRinv] with s hs hu hr
    exact hres_ball s hu hr.1 hr.2 (hΔ_bnd s hs).2
  have hinvΔ_mem : MemDetLinfty T (fun s ↦ (1 + (Υ₀ s + Δ s) * w.R11Tilde s)⁻¹) :=
    ((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
      ((hm_Υ₀.add hm_Δ).mul hw.memDetLinfty_R11Tilde)).inv_of_ae_norm_le
      ⟨2 * I1 * M_inv, by positivity, hae_uΔ.mono fun _ h ↦ h.2⟩
  have hrhs₀_mem := memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde hm_Υ₀ hm_ΥT₀ hsol₀.2.2.2.2.1
  have hf_meas (Z : Matrix (Fin n) (Fin n) ℝ) :
      AEStronglyMeasurable (fun s ↦ f s Z) (volume.restrict (Icc (0 : ℝ) T)) :=
    ((memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde (hm_Υ₀.add hm_Δ)
      (hm_ΥT₀.add (memDetLinfty_const T (symmClamp ε Z))) hinvΔ_mem).sub
      hrhs₀_mem).integrableOn.aestronglyMeasurable
  have hf_zero_mem : MemDetLinfty T (fun s ↦ f s 0) :=
    (memDetLinfty_backwardRiccati2RHS hc hw hR22Tilde (hm_Υ₀.add hm_Δ)
      (hm_ΥT₀.add (memDetLinfty_const T (symmClamp ε 0))) hinvΔ_mem).sub hrhs₀_mem
  have hf_zero := hf_zero_mem.integrableOn
  have h2I1 : 0 ≤ 2 * I1 * M_inv := by positivity
  have hB0_le_B : B₀ ≤ B := by
    dsimp [B]; linarith [h2I1, le_max_right M₀ 0, le_max_right MT₀ 0]
  have hI_le_B : 2 * I1 * M_inv ≤ B := by
    dsimp [B]; linarith [le_max_right M₀ 0, le_max_right MT₀ 0]
  have hr_le_B : M_inv ≤ B := by
    dsimp [B]; linarith [h2I1, le_max_right M₀ 0, le_max_right MT₀ 0]
  have hae_lip_f : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      (∀ Z₁ Z₂, ‖f s Z₁ - f s Z₂‖ ≤ K * ‖Z₁ - Z₂‖) ∧ ‖f s 0‖ ≤ K * ‖Δ s‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB₀, hMRinv, hsol₀.2.2.2.1, hae_uΔ]
      with s hs hb hr hu₀ huΔ
    have hΥ₀s : ‖Υ₀ s‖ ≤ max M₀ 0 := (hM₀ _ (mem_image_of_mem _ hs)).trans (le_max_left _ _)
    have hΥT₀s : ‖ΥT₀ s‖ ≤ max MT₀ 0 := (hMT₀ _ (mem_image_of_mem _ hs)).trans (le_max_left _ _)
    have hΥ₀s_B : ‖Υ₀ s‖ ≤ B :=
      hΥ₀s.trans (by dsimp [B]; linarith [hB₀0, h2I1, hMinv0, le_max_right MT₀ 0])
    have hΥT₀s_B : ‖ΥT₀ s‖ ≤ B :=
      hΥT₀s.trans (by dsimp [B]; linarith [hB₀0, h2I1, hMinv0, le_max_right M₀ 0])
    have hΥΔs : ‖Υ₀ s + Δ s‖ ≤ B := (norm_add_le _ _).trans (by
      have := (hΔ_bnd s hs).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0, le_max_right MT₀ 0])
    have hbB : CoeffWeightBoundAt c w B s := hb.mono hB0_le_B
    refine ⟨fun Z₁ Z₂ ↦ ?_, ?_⟩
    · rw [show f s Z₁ - f s Z₂ = backwardRiccati2RHS c w s (Υ₀ s + Δ s) (ΥT₀ s + symmClamp ε Z₁) -
          backwardRiccati2RHS c w s (Υ₀ s + Δ s) (ΥT₀ s + symmClamp ε Z₂) by dsimp [f]; abel]
      have h1 := norm_backwardRiccati2RHS_sub_le hB0 huΔ.1 huΔ.1 hbB
        (huΔ.2.trans hI_le_B) (huΔ.2.trans hI_le_B) hΥΔs hΥΔs
        ((norm_add_le (ΥT₀ s) (symmClamp ε Z₁)).trans (by
          have := (hclamp.1 Z₁).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0, le_max_right M₀ 0]))
        ((norm_add_le (ΥT₀ s) (symmClamp ε Z₂)).trans (by
          have := (hclamp.1 Z₂).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0, le_max_right M₀ 0]))
      rw [sub_self, norm_zero, zero_add, add_sub_add_left_eq_sub] at h1
      calc _ ≤ backwardRiccatiLipConst n B * ‖symmClamp ε Z₁ - symmClamp ε Z₂‖ := h1
        _ ≤ backwardRiccatiLipConst n B * (2 * ‖Z₁ - Z₂‖) :=
            mul_le_mul_of_nonneg_left (hclamp.2.2 Z₁ Z₂) (backwardRiccatiLipConst_nonneg n hB0)
        _ = K * ‖Z₁ - Z₂‖ := by dsimp [K]; ring
    · have hsc0 : symmClamp ε (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
        hclamp.2.1 0 Matrix.isSymm_zero (by simpa using hε.le)
      dsimp [f]; rw [hsc0, add_zero]
      have h1 := norm_backwardRiccati2RHS_sub_le hB0 huΔ.1 hu₀ hbB
        (huΔ.2.trans hI_le_B) (hr.2.trans hr_le_B) hΥΔs hΥ₀s_B hΥT₀s_B hΥT₀s_B
      rw [add_sub_cancel_left, sub_self, norm_zero, add_zero] at h1
      have hK_le : backwardRiccatiLipConst n B ≤ K := by
        dsimp [K]; linarith [backwardRiccatiLipConst_nonneg n hB0]
      exact h1.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))
  have hode : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ K) :=
    (ODE.isCaratheodoryLipschitzOn_iff f 0 T (fun _ ↦ K)).mpr
      ⟨T.coe_nonneg, integrableOn_const (hs := measure_Icc_lt_top.ne),
        .of_forall fun _ ↦ hK0, hf_meas, hf_zero, hae_lip_f.mono fun _ h ↦ h.1⟩
  let ΔT := hode.backwardSol (δ • 1)
  have hΔT_sym : ∀ t ∈ Icc (0 : ℝ) T, (ΔT t).IsSymm := by
    refine isSymm_integral_of_ae hode ΔT (hode.continuousOn_backwardSol (δ • 1))
      (fun t ht ↦ hode.backwardSol_eq_sub_intervalIntegral (δ • 1) t ht) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw.ae_isSymm_R11Tilde,
      hw.ae_isSymm_R22Tilde] with s hs h11 h22
    exact (isSymm_backwardRiccati2RHS c w s ((hΥ₀_sym s hs).add (hΔ_bnd s hs).1)
      ((hsol₀.2.1 s hs).add (hclamp.1 (ΔT s)).1) h11 h22).sub
      (isSymm_backwardRiccati2RHS c w s (hΥ₀_sym s hs) (hsol₀.2.1 s hs) h11 h22)
  have hΔT_norm : ∀ t ∈ Icc (0 : ℝ) T, ‖ΔT t‖ ≤
      (‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ + ∫ s in t..(T : ℝ), K * ‖Δ s‖) *
        Real.exp (K * (T - t)) := by
    have hgron := ODE.norm_sub_le_of_eq_sub_intervalIntegral hode
      (hode.continuousOn_backwardSol (δ • 1)) continuousOn_const
      (f₂ := fun _ _ ↦ 0) (p₂ := fun _ ↦ 0) integrableOn_zero
      (fun t ht ↦ by
        rw [hode.backwardSol_terminal]; exact hode.backwardSol_eq_sub_intervalIntegral _ t ht)
      (fun _ _ ↦ by simp)
    intro t ht
    have h1 := hgron t ht
    simp only [sub_zero, hode.backwardSol_terminal, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm ((T : ℝ) - t) K] at h1
    have hint_le : (∫ s in t..(T : ℝ), ‖f s 0‖) ≤ ∫ s in t..(T : ℝ), K * ‖Δ s‖ := by
      refine intervalIntegral.integral_mono_ae_restrict ht.2
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (hf_zero.mono_set (Icc_subset_Icc_left ht.1)).norm)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((memDetLinfty_of_continuousOn
            (continuousOn_const.mul hΔ_cont.norm)).integrableOn.mono_set
              (Icc_subset_Icc_left ht.1))) ?_
      exact (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht.1) hae_lip_f).mono
        fun _ h ↦ h.2
    exact h1.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hint_le) (Real.exp_nonneg _))
  refine ⟨ΔT, hode.absolutelyContinuousOnInterval_backwardSol (δ • 1), hΔT_sym,
    hode.backwardSol_terminal (δ • 1), hΔT_norm, fun hstay ↦ ?_⟩
  refine ⟨hsol₀.1.add (hode.absolutelyContinuousOnInterval_backwardSol (δ • 1)),
    fun t ht ↦ (hsol₀.2.1 t ht).add (hΔT_sym t ht),
    by simp [hsol₀.2.2.1, ΔT], hae_uΔ.mono fun _ h ↦ h.1,
    hinvΔ_mem, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hsol₀.2.2.2.2.2,
    hode.ae_hasDerivAt_backwardSol (δ • 1)] with s hs hd0 hd1
  have hcl : symmClamp ε (ΔT s) = ΔT s := hclamp.2.1 (ΔT s) (hΔT_sym s hs) (hstay s hs)
  exact hasDerivAt_entrywise_of_frobenius (by simpa [f, hcl, ΔT] using hd0.fun_add hd1)

/-- Small clamped perturbation solver for the backward Riccati equation `\eqref{eq.RE1}` around a
base solution `Υ₀`. -/
theorem exists_clamped_backward1_sol {n m : ℕ} {T : ℝ≥0} {c : MeanFieldCoeffs n m}
    {w : MeanFieldWeights n m} {Υ₀ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hc : IsBoundedCoeffs T c) (hw : IsBoundedSymmWeights T w)
    (hR22 : IsUniformlyPosDefOn T w.R22) (hsol₀ : IsBackwardRiccati1Sol T c w Υ₀)
    {ε : ℝ} (hε : 0 < ε)
    (hε_small : ∃ M_R ≥ 0, ∃ M_inv ≥ 0, (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      ‖w.R11 t‖ ≤ M_R ∧ ‖(1 + Υ₀ t * w.R11 t)⁻¹‖ ≤ M_inv) ∧ ε * M_inv * M_R ≤ 1 / 2) :
    ∃ K ≥ 0, ∀ δ : ℝ, ∃ Δ : ℝ → Matrix (Fin n) (Fin n) ℝ,
      AbsolutelyContinuousOnInterval Δ 0 T ∧ (∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm) ∧
        Δ T = δ • 1 ∧
        (∀ t ∈ Icc (0 : ℝ) T,
          ‖Δ t‖ ≤ ‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp (K * (T - t))) ∧
        ((∀ t ∈ Icc (0 : ℝ) T, ‖Δ t‖ ≤ ε) →
          IsPerturbedBackwardRiccati1Sol T c w (δ • 1) (fun t ↦ Υ₀ t + Δ t)) := by
  obtain ⟨M_R, hMR0, M_inv, hMinv0, hMRinv, hε_prod⟩ := hε_small
  have hR22s : IsUniformlyPosDefOn T w.singlePop.R22Tilde := by simpa using hR22
  have hsol₀s := isPerturbedBackwardRiccati1Sol_iff_singlePop.mp hsol₀
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_ae_coeff_weight_bound hc.singlePop hw.singlePop hR22s
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn
    (uIcc_of_le T.coe_nonneg ▸ hsol₀.1.continuousOn)).isBounded.exists_norm_le
  let I1 : ℝ := ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖
  let B : ℝ := B₀ + max M₀ 0 + ε + 2 * I1 * M_inv + M_inv
  have hB0 : 0 ≤ B := by positivity
  let K : ℝ := 4 * backwardRiccatiLipConst n B
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) (backwardRiccatiLipConst_nonneg n hB0)
  have hclamp := symmClamp_props (n := n) hε
  let f (s : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    backwardRiccati1RHS c w s (Υ₀ s + symmClamp ε Z) - backwardRiccati1RHS c w s (Υ₀ s)
  have hres_ball (t : ℝ) (hu₀ : IsUnit (1 + Υ₀ t * w.R11 t))
      (hR : ‖w.R11 t‖ ≤ M_R) (hI : ‖(1 + Υ₀ t * w.R11 t)⁻¹‖ ≤ M_inv)
      {D : Matrix (Fin n) (Fin n) ℝ} (hD : ‖D‖ ≤ ε) :
      IsUnit (1 + (Υ₀ t + D) * w.R11 t) ∧
        ‖(1 + (Υ₀ t + D) * w.R11 t)⁻¹‖ ≤ 2 * I1 * M_inv := by
    have heq : 1 + (Υ₀ t + D) * w.R11 t = (1 + Υ₀ t * w.R11 t) + D * w.R11 t := by
      rw [Matrix.add_mul]; abel
    rw [heq]
    have hsmall : ‖(1 + Υ₀ t * w.R11 t)⁻¹ * (D * w.R11 t)‖ ≤ 1 / 2 := calc
      ‖(1 + Υ₀ t * w.R11 t)⁻¹ * (D * w.R11 t)‖
          ≤ ‖(1 + Υ₀ t * w.R11 t)⁻¹‖ * (‖D‖ * ‖w.R11 t‖) :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ ≤ M_inv * (ε * M_R) := by gcongr
      _ = ε * M_inv * M_R := by ring
      _ ≤ 1 / 2 := hε_prod
    have hres := isUnit_add_of_norm_inv_mul_le_half hu₀ hsmall
    exact ⟨hres.1, hres.2.trans (mul_le_mul_of_nonneg_left hI (by positivity))⟩
  have hm_Υ₀ := memDetLinfty_of_continuousOn (uIcc_of_le T.coe_nonneg ▸ hsol₀.1.continuousOn)
  have hrhs₀_mem := memDetLinfty_backwardRiccati2RHS hc.singlePop hw.singlePop hR22s
    hm_Υ₀ hm_Υ₀ hsol₀s.2.2.2.2.1
  have hr11 : w.singlePop.R11Tilde = w.R11 := by ext t i j; simp
  have hf_meas (Z : Matrix (Fin n) (Fin n) ℝ) :
      AEStronglyMeasurable (fun s ↦ f s Z) (volume.restrict (Icc (0 : ℝ) T)) := by
    have hinvZ :
        MemDetLinfty T (fun s ↦ (1 + (Υ₀ s + symmClamp ε Z) * w.singlePop.R11Tilde s)⁻¹) :=
      hr11 ▸ ((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
        ((hm_Υ₀.add (memDetLinfty_const T (symmClamp ε Z))).mul
          hw.memDetLinfty_R11)).inv_of_ae_norm_le
        ⟨2 * I1 * M_inv, by positivity, by
          filter_upwards [hsol₀.2.2.2.1, hMRinv] with s hu hr
          exact (hres_ball s hu hr.1 hr.2 (hclamp.1 Z).2).2⟩
    have heq : (fun s ↦ f s Z) = fun s ↦
        backwardRiccati2RHS c.singlePop w.singlePop s (Υ₀ s + symmClamp ε Z)
          (Υ₀ s + symmClamp ε Z) -
        backwardRiccati2RHS c.singlePop w.singlePop s (Υ₀ s) (Υ₀ s) := by
      ext s i j; simp only [f, backwardRiccati1RHS_eq_singlePop]
    rw [heq]
    exact ((memDetLinfty_backwardRiccati2RHS hc.singlePop hw.singlePop hR22s
      (hm_Υ₀.add (memDetLinfty_const T (symmClamp ε Z)))
      (hm_Υ₀.add (memDetLinfty_const T (symmClamp ε Z))) hinvZ).sub
      hrhs₀_mem).integrableOn.aestronglyMeasurable
  have hf_zero : (fun s ↦ f s 0) = 0 := by
    ext s i j
    have h0 : symmClamp ε (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
      hclamp.2.1 0 Matrix.isSymm_zero (by simpa using hε.le)
    simp [f, h0]
  have h2I1 : 0 ≤ 2 * I1 * M_inv := by positivity
  have hB0_le_B : B₀ ≤ B := by dsimp [B]; linarith [h2I1, le_max_right M₀ 0]
  have hI_le_B : 2 * I1 * M_inv ≤ B := by dsimp [B]; linarith [le_max_right M₀ 0]
  have hae_lip : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      ∀ Z₁ Z₂, ‖f s Z₁ - f s Z₂‖ ≤ K * ‖Z₁ - Z₂‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB₀, hMRinv, hsol₀.2.2.2.1]
      with s hs hb hr hu₀ Z₁ Z₂
    have hΥ₀s : ‖Υ₀ s‖ ≤ max M₀ 0 := (hM₀ _ (mem_image_of_mem _ hs)).trans (le_max_left _ _)
    have hu1 := hres_ball s hu₀ hr.1 hr.2 (hclamp.1 Z₁).2
    have hu2 := hres_ball s hu₀ hr.1 hr.2 (hclamp.1 Z₂).2
    rw [show f s Z₁ - f s Z₂ =
        backwardRiccati2RHS c.singlePop w.singlePop s
          (Υ₀ s + symmClamp ε Z₁) (Υ₀ s + symmClamp ε Z₁) -
        backwardRiccati2RHS c.singlePop w.singlePop s
          (Υ₀ s + symmClamp ε Z₂) (Υ₀ s + symmClamp ε Z₂) by
      simp only [f, backwardRiccati1RHS_eq_singlePop]; abel]
    have h1 := norm_backwardRiccati2RHS_sub_le hB0
      (hr11 ▸ hu1.1) (hr11 ▸ hu2.1) (hb.mono hB0_le_B)
      ((hr11 ▸ hu1.2).trans hI_le_B) ((hr11 ▸ hu2.2).trans hI_le_B)
      ((norm_add_le (Υ₀ s) (symmClamp ε Z₁)).trans (by
        have := (hclamp.1 Z₁).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0]))
      ((norm_add_le (Υ₀ s) (symmClamp ε Z₂)).trans (by
        have := (hclamp.1 Z₂).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0]))
      ((norm_add_le (Υ₀ s) (symmClamp ε Z₁)).trans (by
        have := (hclamp.1 Z₁).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0]))
      ((norm_add_le (Υ₀ s) (symmClamp ε Z₂)).trans (by
        have := (hclamp.1 Z₂).2; dsimp [B]; linarith [hB₀0, h2I1, hMinv0]))
    rw [add_sub_add_left_eq_sub, ← two_mul] at h1
    calc _ ≤ backwardRiccatiLipConst n B * (2 * ‖symmClamp ε Z₁ - symmClamp ε Z₂‖) := h1
      _ ≤ backwardRiccatiLipConst n B * (2 * (2 * ‖Z₁ - Z₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hclamp.2.2 Z₁ Z₂) zero_le_two)
            (backwardRiccatiLipConst_nonneg n hB0)
      _ = K * ‖Z₁ - Z₂‖ := by dsimp [K]; ring
  have hode : ODE.IsCaratheodoryLipschitzOn f 0 T (fun _ ↦ K) :=
    (ODE.isCaratheodoryLipschitzOn_iff f 0 T (fun _ ↦ K)).mpr
      ⟨T.coe_nonneg, integrableOn_const (hs := measure_Icc_lt_top.ne),
        .of_forall fun _ ↦ hK0, hf_meas, by rw [hf_zero]; exact integrableOn_zero, hae_lip⟩
  refine ⟨K, hK0, fun δ ↦ ?_⟩
  let Δ := hode.backwardSol (δ • 1)
  have hΔ_sym : ∀ t ∈ Icc (0 : ℝ) T, (Δ t).IsSymm := by
    refine isSymm_integral_of_ae hode Δ (hode.continuousOn_backwardSol (δ • 1))
      (fun t ht ↦ hode.backwardSol_eq_sub_intervalIntegral (δ • 1) t ht) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw.ae_isSymm_R11, hw.ae_isSymm_R22]
      with s hs h11 h22
    exact (isSymm_backwardRiccati1RHS c w s ((hsol₀.2.1 s hs).add (hclamp.1 (Δ s)).1) h11 h22).sub
      (isSymm_backwardRiccati1RHS c w s (hsol₀.2.1 s hs) h11 h22)
  have hΔ_norm : ∀ t ∈ Icc (0 : ℝ) T,
      ‖Δ t‖ ≤ ‖δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ * Real.exp (K * (T - t)) := by
    have hgron := ODE.norm_sub_le_of_eq_sub_intervalIntegral hode
      (hode.continuousOn_backwardSol (δ • 1)) continuousOn_const
      (f₂ := fun _ _ ↦ 0) (p₂ := fun _ ↦ 0) integrableOn_zero
      (fun t ht ↦ by
        rw [hode.backwardSol_terminal]; exact hode.backwardSol_eq_sub_intervalIntegral _ t ht)
      (fun _ _ ↦ by simp)
    intro t ht
    have h1 := hgron t ht
    have hf0 : ∀ s, f s 0 = 0 := congrFun hf_zero
    simp only [sub_zero, hf0, norm_zero, intervalIntegral.integral_zero, add_zero,
      hode.backwardSol_terminal, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm ((T : ℝ) - t) K] at h1
    exact h1
  refine ⟨Δ, hode.absolutelyContinuousOnInterval_backwardSol (δ • 1), hΔ_sym,
    hode.backwardSol_terminal (δ • 1), hΔ_norm, fun hstay ↦ ?_⟩
  have hae_u : ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
      IsUnit (1 + (Υ₀ s + Δ s) * w.R11 s) ∧
        ‖(1 + (Υ₀ s + Δ s) * w.R11 s)⁻¹‖ ≤ 2 * I1 * M_inv := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hsol₀.2.2.2.1, hMRinv] with s hs hu hr
    exact hres_ball s hu hr.1 hr.2 (hstay s hs)
  have hm_Δ := memDetLinfty_of_continuousOn (hode.continuousOn_backwardSol (δ • 1))
  refine ⟨hsol₀.1.add (hode.absolutelyContinuousOnInterval_backwardSol (δ • 1)),
    fun t ht ↦ (hsol₀.2.1 t ht).add (hΔ_sym t ht),
    by simp [hsol₀.2.2.1, Δ], hae_u.mono fun _ h ↦ h.1,
    ((memDetLinfty_const T (1 : Matrix (Fin n) (Fin n) ℝ)).add
      ((hm_Υ₀.add hm_Δ).mul hw.memDetLinfty_R11)).inv_of_ae_norm_le
      ⟨2 * I1 * M_inv, by positivity, hae_u.mono fun _ h ↦ h.2⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hsol₀.2.2.2.2.2,
    hode.ae_hasDerivAt_backwardSol (δ • 1)] with s hs hd0 hd1
  have hcl : symmClamp ε (Δ s) = Δ s := hclamp.2.1 (Δ s) (hΔ_sym s hs) (hstay s hs)
  exact hasDerivAt_entrywise_of_frobenius (by simpa [f, hcl, Δ] using hd0.fun_add hd1)

end PerturbationHelpers

end Papers.arxiv_2412_20650

end
