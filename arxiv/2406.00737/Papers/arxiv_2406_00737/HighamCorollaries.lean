module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, Bowen Zhu, "On
   a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
   arXiv:2406.00737, https://arxiv.org/abs/2406.00737. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, and Bowen Zhu,
"On a perturbation analysis of Higham squared maximum Gaussian elimination growth matrices",
arXiv:2406.00737 (2025-04-15 e-print), https://arxiv.org/abs/2406.00737.
Original paper copyright (c) 2025 Alan Edelman, John Urschel, and Bowen Zhu, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2406_00737/README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2406_00737.PivotPerturbation

/-!
# Condition Number and Top-Right Perturbation Bounds for Higham Squared Matrices

Spectral (`ℓ₂`) condition number lower bounds and guaranteed top-right pivot decay bounds for
unpermuted Higham squared (`Higham²`) maximum Gaussian elimination growth matrices under entrywise
perturbations.

## Main declarations

* `Papers.arxiv_2406_00737.real_sqrt_le_l2_opNorm_highamSqMatrix`,
  `Papers.arxiv_2406_00737.real_sqrt_mul_abs_upper_inv_div_le_l2CondNumber`: lower bounds on
  the spectral norm `‖highamSqMatrix U_hat‖` and spectral condition number
  `(highamSqMatrix U_hat).l2CondNumber` in terms of entries of `U⁻¹`.
* `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.l2CondNumber_ge_of_perturbedLastPivot`:
  spectral condition number lower bound `κ₂(A) ≥ √n * |3 * ε * p_ε^{(i, j)}|⁻¹` whenever
  `|ε| < 1` and `√n < |p_ε^{(i, j)}| < 2 ^ (n - 5)`, proved across all coordinate pairs `(i, j)`.
* `Papers.arxiv_2406_00737.topRightRemainder`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.hasUniqueLU_topRight`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.perturbedLastPivot_topRight_eq`,
  `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix.abs_perturbedLastPivot_topRight_le`:
  guaranteed top-right `(1, n - 1)` pivot decay `|p_ε^{(1, n - 1)}| ≤ (4 + |o_n(1)|) / |ε|` with
  `|o_n(1)| < 2 ^ (-(n - 6)) * |ε|⁻¹` for `|ε| > 2 ^ (-(n - 4))`.
* `Papers.arxiv_2406_00737.IsUnpermutedHighamSqMatrix` submatrix extension
  (`IsUnpermutedHighamSqMatrix.abs_submatrix_perturbedLastPivot_topRight_le`):
  submatrix extension bounding trailing-column entries of the perturbed upper-triangular factor
  under `(1, n - k)` entry perturbations.

## Source correspondence

Corresponds to `main.tex`:
* `\label{cor:cond}`: `real_sqrt_le_l2_opNorm_highamSqMatrix`,
  `real_sqrt_mul_abs_upper_inv_div_le_l2CondNumber`,
  `IsUnpermutedHighamSqMatrix.l2CondNumber_ge_of_perturbedLastPivot`.
* `\label{cor:topright}` and `\label{ineq:top_right}`: `topRightRemainder`,
  `IsUnpermutedHighamSqMatrix.hasUniqueLU_topRight`,
  `IsUnpermutedHighamSqMatrix.perturbedLastPivot_topRight_eq`,
  `IsUnpermutedHighamSqMatrix.abs_perturbedLastPivot_topRight_le`.
* Section 2 submatrix discussion:
  `IsUnpermutedHighamSqMatrix.abs_submatrix_perturbedLastPivot_topRight_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_00737

open Matrix

/-! ### 1. Spectral condition number bound under small perturbed pivots -/

section ConditionNumberBound

open scoped Matrix.Norms.L2Operator InnerProductSpace

private theorem norm_toLp_fin_real {n : ℕ} (v : Fin n → ℝ) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm v‖ = Real.sqrt (∑ i : Fin n, (v i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

private theorem norm_basisFun_fin_real {n : ℕ} (j : Fin n) :
    ‖EuclideanSpace.basisFun (Fin n) ℝ j‖ = 1 :=
  (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j

private theorem mulVec_basisFun_fin_real {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    (B *ᵥ (EuclideanSpace.basisFun (Fin n) ℝ j : EuclideanSpace ℝ (Fin n))) = fun i ↦ B i j := by
  ext i
  simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply]

private theorem abs_apply_le_l2_opNorm_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    |(B *ᵥ x) k| ≤ ‖B‖ * ‖x‖ := by
  have h1 : |(B *ᵥ x) k| ≤ ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (B *ᵥ x)‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le ((EuclideanSpace.equiv (Fin n) ℝ).symm (B *ᵥ x)) k
  exact h1.trans (Matrix.l2_opNorm_mulVec B x)

/-- Every `(m + 1) × (m + 1)` Higham squared matrix `highamSqMatrix U_hat` has Euclidean (`ℓ₂`)
operator norm at least `√(m + 1)`. -/
theorem real_sqrt_le_l2_opNorm_highamSqMatrix {m : ℕ} (U_hat : Matrix (Fin m) (Fin m) ℝ) :
    Real.sqrt (m + 1) ≤ ‖highamSqMatrix U_hat‖ := by
  let eLast : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.basisFun (Fin (m + 1)) ℝ (Fin.last m)
  have hmul : (highamSqMatrix U_hat) *ᵥ (eLast : EuclideanSpace ℝ (Fin (m + 1))) =
      fun _ : Fin (m + 1) ↦ (1 : ℝ) := by
    rw [mulVec_basisFun_fin_real]
    ext i
    exact highamSqMatrix_apply_last U_hat i
  have hbd := Matrix.l2_opNorm_mulVec (highamSqMatrix U_hat) eLast
  rw [hmul, norm_toLp_fin_real, norm_basisFun_fin_real, mul_one] at hbd
  simpa using hbd

private theorem norm_highamLower_mulVec_basisFun {m : ℕ} (c : Fin (m + 1)) :
    ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (highamLower (m + 1) *ᵥ
        (EuclideanSpace.basisFun (Fin (m + 1)) ℝ c : EuclideanSpace ℝ (Fin (m + 1))))‖ =
      Real.sqrt (m - c.val + 1) := by
  rw [mulVec_basisFun_fin_real, norm_toLp_fin_real]
  congr 1
  have hterm : ∀ r : Fin (m + 1),
      (highamLower (m + 1) r c) ^ 2 = if c ≤ r then (1 : ℝ) else 0 := by
    intro r
    rcases lt_trichotomy r c with hrc | rfl | hcr
    · rw [highamLower_apply_of_gt hrc, ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hrc h))]
      norm_num
    · rw [highamLower_apply_diag, ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
      norm_num
    · rw [highamLower_apply_of_lt hcr, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcr.le))]
      norm_num
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun r : Fin (m + 1) ↦ c ≤ r)).card = m - c.val + 1 := by
    have hbij : Finset.univ.filter (fun r : Fin (m + 1) ↦ c ≤ r) =
        (Finset.range (m - c.val + 1)).attach.image
          (fun t ↦ (⟨c.val + t.1, by
            have ht := Finset.mem_range.mp t.2
            have := c.isLt
            omega⟩ : Fin (m + 1))) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hcr
        have hr_lt := r.isLt
        exact ⟨⟨r.val - c.val, Finset.mem_range.mpr (by omega)⟩,
          Fin.ext (by dsimp only; have : c.val ≤ r.val := hcr; omega)⟩
      · rintro ⟨t, _, rfl⟩
        exact Nat.le_add_right c.val t.1
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hval : c.val + a.1 = c.val + b.1 := congrArg Fin.val hab
      exact Subtype.ext (Nat.add_left_cancel hval)
  rw [hcard, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ c.isLt), Nat.cast_one]

/-- Entrywise lower bound on the spectral condition number of `highamSqMatrix U_hat` in terms of
entries of `U⁻¹`, where `U = borderUpper U_hat (highamUpperCol m) (2 ^ m)`. -/
theorem real_sqrt_mul_abs_upper_inv_div_le_l2CondNumber {m : ℕ}
    {U_hat : Matrix (Fin m) (Fin m) ℝ} (hU_unit : IsUnit U_hat)
    (k c : Fin (m + 1)) :
    Real.sqrt (m + 1) *
      (|(borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m))⁻¹ k c| / Real.sqrt (m - c.val + 1)) ≤
      (highamSqMatrix U_hat).l2CondNumber := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := highamLower (m + 1)
  let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    borderUpper U_hat (highamUpperCol m) ((2 : ℝ) ^ m)
  have hA_eq : highamSqMatrix U_hat = L * U := by
    rw [highamSqMatrix_def, borderLower_highamLower_neg_one]
  have hL_unit : IsUnit L := (isUnitLowerTriangular_highamLower (m + 1)).isUnit
  have hU_border_unit : IsUnit U :=
    (isUnit_borderUpper_iff U_hat (highamUpperCol m) ((2 : ℝ) ^ m)).mpr
      ⟨hU_unit, pow_ne_zero m two_ne_zero⟩
  have hA_inv : (highamSqMatrix U_hat)⁻¹ = U⁻¹ * L⁻¹ := by
    rw [hA_eq, Matrix.mul_inv_rev]
  let ec : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.basisFun (Fin (m + 1)) ℝ c
  let y : EuclideanSpace ℝ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (L *ᵥ ec)
  have hy_val : (y : Fin (m + 1) → ℝ) = L *ᵥ ec := rfl
  have hAinv_y : ((highamSqMatrix U_hat)⁻¹ *ᵥ y) k = U⁻¹ k c := by
    rw [hA_inv, hy_val, mulVec_mulVec, Matrix.mul_assoc,
      (isUnitLowerTriangular_highamLower (m + 1)).inv_mul, Matrix.mul_one,
      mulVec_basisFun_fin_real]
  have hbd_y := abs_apply_le_l2_opNorm_mulVec (highamSqMatrix U_hat)⁻¹ y k
  rw [hAinv_y, norm_highamLower_mulVec_basisFun c] at hbd_y
  have hsqrt_c_pos : 0 < Real.sqrt (m - c.val + 1) := by
    rw [Real.sqrt_pos]
    have := c.isLt
    have : (c.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ this)
    linarith
  have hdiv_le : |U⁻¹ k c| / Real.sqrt (m - c.val + 1) ≤ ‖(highamSqMatrix U_hat)⁻¹‖ := by
    rw [div_le_iff₀ hsqrt_c_pos]
    exact hbd_y
  rw [Matrix.l2CondNumber_def]
  exact mul_le_mul (real_sqrt_le_l2_opNorm_highamSqMatrix U_hat) hdiv_le
    (div_nonneg (abs_nonneg _) hsqrt_c_pos.le) (norm_nonneg _)

private theorem sqrt_add_two_le_linear (k : ℕ) :
    Real.sqrt ((k : ℝ) + 2) ≤ 1 + ((k : ℝ) + 1) / 2 := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private theorem dyadic_linear_sum_eq (N : ℕ) :
    (∑ ℓ : Fin N, (1 + ((ℓ.val : ℝ) + 1) / 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1))) =
      2 / 3 - ((N : ℝ) + 4) / (6 * (2 : ℝ) ^ N) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, CharP.cast_eq_zero, zero_add, pow_zero,
      mul_one]
    norm_num
  | succ N' ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih, Fin.val_last, Nat.cast_succ]
    have hpow : (2 : ℝ) ^ (N' + 1) = 2 * (2 : ℝ) ^ N' := pow_succ' 2 N'
    have hpow_ne : (2 : ℝ) ^ N' ≠ 0 := pow_ne_zero N' two_ne_zero
    rw [hpow]
    field_simp [hpow_ne]
    ring

private theorem dyadic_sqrt_sum_lt_two_thirds (N : ℕ) :
    (∑ ℓ : Fin N, Real.sqrt ((ℓ.val : ℝ) + 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1))) < 2 / 3 := by
  have hle : (∑ ℓ : Fin N, Real.sqrt ((ℓ.val : ℝ) + 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1))) ≤
      ∑ ℓ : Fin N, (1 + ((ℓ.val : ℝ) + 1) / 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1)) := by
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    exact div_le_div_of_nonneg_right (sqrt_add_two_le_linear ℓ.val) (by positivity)
  rw [dyadic_linear_sum_eq] at hle
  have hpos : 0 < ((N : ℝ) + 4) / (6 * (2 : ℝ) ^ N) := by positivity
  linarith

private theorem two_pow_sub_five_lt_two_pow_pred (m : ℕ) :
    (2 : ℝ) ^ ((m + 1 : ℤ) - 5) < (1 / 8 : ℝ) * (2 : ℝ) ^ m := by
  have hexp : (2 : ℝ) ^ ((m + 1 : ℤ) - 5) = (1 / 16 : ℝ) * (2 : ℝ) ^ m := by
    have hsub : (m + 1 : ℤ) - 5 = (-4 : ℤ) + (m : ℤ) := by omega
    rw [hsub, zpow_add₀ two_ne_zero, zpow_natCast]
    norm_num
  rw [hexp]
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  linarith

/-- Corollary 2.4: if `A` is an `(m + 1) × (m + 1)` unpermuted Higham squared
matrix (`P = D = I`), `|ε| < 1`, and `√(m + 1) < |p_ε^{(i, j)}| < 2 ^ ((m + 1) - 5)`, then
`κ₂(A) ≥ √(m + 1) * |3 * ε * p_ε^{(i, j)}|⁻¹`. -/
theorem IsUnpermutedHighamSqMatrix.l2CondNumber_ge_of_perturbedLastPivot {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : IsUnpermutedHighamSqMatrix A)
    {ε : ℝ} (hε : |ε| < 1) {i j : Fin (m + 1)}
    (hp_lo : Real.sqrt (m + 1) < |perturbedLastPivot A ε i j|)
    (hp_hi : |perturbedLastPivot A ε i j| < (2 : ℝ) ^ ((m + 1 : ℤ) - 5)) :
    Real.sqrt (m + 1) * |3 * ε * perturbedLastPivot A ε i j|⁻¹ ≤ A.l2CondNumber := by
  obtain ⟨U_hat, hU_upper, hU_unit, _, _, rfl⟩ := (isUnpermutedHighamSqMatrix_def A).mp hA
  set p : ℝ := perturbedLastPivot (highamSqMatrix U_hat) ε i j
  have hp_pos : 0 < |p| := lt_of_le_of_lt (Real.sqrt_nonneg _) hp_lo
  have hp_ne : p ≠ 0 := abs_pos.mp hp_pos
  have hp_ge_one : 1 ≤ |p| := by
    have hpos_m : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_pos m
    have h1 : (1 : ℝ) ≤ Real.sqrt (m + 1) := by
      calc
        (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((m : ℝ) + 1) := Real.sqrt_le_sqrt hpos_m
    exact h1.trans hp_lo.le
  have hLU : HasUniqueLU (highamSqMatrix U_hat + ε • Matrix.single i j (1 : ℝ)) := by
    by_contra hnot
    exact hp_ne (luLastPivot_of_not_hasUniqueLU hnot)
  have hε_ne : ε ≠ 0 := by
    rintro rfl
    dsimp only [p] at hp_hi
    rw [perturbedLastPivot_zero, luLastPivot_highamSqMatrix hU_upper hU_unit,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)] at hp_hi
    have hlt := two_pow_sub_five_lt_two_pow_pred m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    linarith
  have hε_pos : 0 < |ε| := abs_pos.mpr hε_ne
  have hdenom_pos : 0 < |3 * ε * p| := by
    rw [abs_mul, abs_mul]
    positivity
  by_contra hlt_cond
  push Not at hlt_cond
  have hUinv_lt : ∀ (j₀ c₀ : Fin m),
      |U_hat⁻¹ j₀ c₀| < Real.sqrt (m - c₀.val + 1) * |3 * ε * p|⁻¹ := by
    intro j₀ c₀
    have hcond_entry := real_sqrt_mul_abs_upper_inv_div_le_l2CondNumber hU_unit
      j₀.castSucc c₀.castSucc
    rw [borderUpper_inv hU_unit (highamUpperCol m) (pow_ne_zero m two_ne_zero),
      borderUpper_castSucc_castSucc, Fin.val_castSucc] at hcond_entry
    have hcomb : Real.sqrt (m + 1) * (|U_hat⁻¹ j₀ c₀| / Real.sqrt (m - c₀.val + 1)) <
        Real.sqrt (m + 1) * |3 * ε * p|⁻¹ := lt_of_le_of_lt hcond_entry hlt_cond
    have hsqrt_m_pos : 0 < Real.sqrt (m + 1) := by
      rw [Real.sqrt_pos]; exact_mod_cast Nat.succ_pos m
    have hdiv_lt : |U_hat⁻¹ j₀ c₀| / Real.sqrt (m - c₀.val + 1) < |3 * ε * p|⁻¹ :=
      lt_of_mul_lt_mul_left hcomb hsqrt_m_pos.le
    have hsqrt_c_pos : 0 < Real.sqrt (m - c₀.val + 1) := by
      rw [Real.sqrt_pos]
      have : (c₀.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr c₀.isLt.le
      linarith
    rw [mul_comm]
    exact (div_lt_iff₀ hsqrt_c_pos).mp hdiv_lt
  have h_eps_Uinv_lt : ∀ (j₀ c₀ : Fin m), |ε * U_hat⁻¹ j₀ c₀| < 1 / 3 := by
    intro j₀ c₀
    have h1 := hUinv_lt j₀ c₀
    have hsqrt_le : Real.sqrt (m - c₀.val + 1) ≤ Real.sqrt (m + 1) := by
      refine Real.sqrt_le_sqrt ?_
      have : (0 : ℝ) ≤ (c₀.val : ℝ) := Nat.cast_nonneg c₀.val
      linarith
    have h2 : |U_hat⁻¹ j₀ c₀| < |p| * |3 * ε * p|⁻¹ := by
      refine h1.trans_le ?_
      exact mul_le_mul_of_nonneg_right (hsqrt_le.trans hp_lo.le) (inv_nonneg.mpr hdenom_pos.le)
    rw [abs_mul]
    calc
      |ε| * |U_hat⁻¹ j₀ c₀| < |ε| * (|p| * |3 * ε * p|⁻¹) :=
        mul_lt_mul_of_pos_left h2 hε_pos
      _ = 1 / 3 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        field_simp [hε_pos.ne', hp_pos.ne']
  have h_dyadic_tail : ∀ (j₀ : Fin m) (N : ℕ) (hN : N ≤ m),
      |ε * ∑ ℓ : Fin N, (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩| <
        (2 / 3) * |p|⁻¹ := by
    intro j₀ N hN
    have hsum_le : |ε * ∑ ℓ : Fin N, (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩| ≤
        ∑ ℓ : Fin N, |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          |U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩|) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have hsum_lt : (∑ ℓ : Fin N, |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
        |U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩|)) <
        (2 / 3) * |p|⁻¹ := by
      by_cases hN0 : N = 0
      · subst hN0
        simp only [Finset.univ_eq_empty, Finset.sum_empty]
        positivity
      · have hstrict : (∑ ℓ : Fin N, |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
            |U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩|)) <
            (∑ ℓ : Fin N, Real.sqrt ((ℓ.val : ℝ) + 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1))) * |p|⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩ fun ℓ _ ↦ ?_
          let c₀ : Fin m := ⟨m - 1 - ℓ.val, by have := ℓ.isLt; omega⟩
          have hc₀ : (m : ℝ) - (c₀.val : ℝ) + 1 = (ℓ.val : ℝ) + 2 := by
            have : ℓ.val < N := ℓ.isLt
            have hsub : ((m - 1 - ℓ.val : ℕ) : ℝ) = (m : ℝ) - 1 - (ℓ.val : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
            simp only [c₀]
            rw [hsub]
            ring
          have h1 := hUinv_lt j₀ c₀
          rw [hc₀] at h1
          have hpow : (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (ℓ.val + 1))⁻¹ := by
            rw [_root_.zpow_neg, zpow_natCast]
          calc
            |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) * |U_hat⁻¹ j₀ c₀|)
              < |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  (Real.sqrt ((ℓ.val : ℝ) + 2) * |3 * ε * p|⁻¹)) := by
                exact mul_lt_mul_of_pos_left
                  (mul_lt_mul_of_pos_left h1 (zpow_pos (by norm_num : (0 : ℝ) < 2) _)) hε_pos
            _ = Real.sqrt ((ℓ.val : ℝ) + 2) / (3 * (2 : ℝ) ^ (ℓ.val + 1)) * |p|⁻¹ := by
                rw [hpow, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
                field_simp [hε_pos.ne', hp_pos.ne']
        exact hstrict.trans
          (mul_lt_mul_of_pos_right (dyadic_sqrt_sum_lt_two_thirds N) (inv_pos.mpr hp_pos))
    exact hsum_le.trans_lt hsum_lt
  have h2m_lt : (2 : ℝ) ^ (-(m : ℤ)) < (1 / 16 : ℝ) * |p|⁻¹ := by
    have h1 : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ ((m + 1 : ℤ) - 5) = 1 / 16 := by
      rw [← zpow_add₀ two_ne_zero]
      have hexp : -(m : ℤ) + ((m + 1 : ℤ) - 5) = -4 := by omega
      rw [hexp]
      norm_num
    have h2 : (2 : ℝ) ^ (-(m : ℤ)) * |p| < 1 / 16 := by
      rw [← h1]
      exact mul_lt_mul_of_pos_left hp_hi (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
    rw [← lt_div_iff₀ hp_pos] at h2
    simpa [div_eq_mul_inv] using h2
  have hp_eq_orig : p = perturbedLastPivot (highamSqMatrix U_hat) ε i j := rfl
  revert hLU hp_eq_orig
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    intro hLU hp_eq_orig
  · have hp_eq : p = (2 : ℝ) ^ m + ε :=
      hp_eq_orig.trans (perturbedLastPivot_highamSqMatrix_last_last hU_upper hU_unit ε)
    have habs : (2 : ℝ) ^ m - |ε| ≤ |p| := by
      rw [hp_eq]
      simpa using abs_sub_abs_le_abs_sub ((2 : ℝ) ^ m) (-ε)
    have h2m_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    have hlt := two_pow_sub_five_lt_two_pow_pred m
    linarith
  · have hp_eq : p = (2 : ℝ) ^ m * (1 - ε * ∑ ℓ : Fin (m - j₀.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩) :=
      hp_eq_orig.trans (perturbedLastPivot_highamSqMatrix_last_castSucc hU_upper hU_unit ε j₀)
    have htail := h_dyadic_tail j₀ (m - j₀.val) (Nat.sub_le m j₀.val)
    have htail_lt : |ε * ∑ ℓ : Fin (m - j₀.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| < 2 / 3 := by
      refine htail.trans_le ?_
      have : |p|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp_ge_one
      linarith
    have hfac : 1 / 3 ≤ |1 - ε * ∑ ℓ : Fin (m - j₀.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| := by
      have h1 := abs_sub_abs_le_abs_sub (1 : ℝ) (ε * ∑ ℓ : Fin (m - j₀.val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩)
      rw [abs_one] at h1
      linarith
    have hp_ge : (1 / 3 : ℝ) * (2 : ℝ) ^ m ≤ |p| := by
      rw [hp_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), mul_comm]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    have hlt := two_pow_sub_five_lt_two_pow_pred m
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    linarith [h2m]
  · have hp_eq : p = (2 : ℝ) ^ m * (1 + ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))) :=
      hp_eq_orig.trans (perturbedLastPivot_highamSqMatrix_castSucc_last hU_upper hU_unit ε i₀)
    have hpow_le : (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
      have h1 : (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (-1 : ℤ) := by omega
      calc
        (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) h1
        _ = 1 / 2 := by norm_num
    have hprod_lt : |ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
      nlinarith [abs_nonneg ε]
    have hfac : 1 / 2 ≤ |1 + ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))| := by
      have h1 := abs_sub_abs_le_abs_sub (1 : ℝ) (-(ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))))
      rw [abs_one, abs_neg, sub_neg_eq_add] at h1
      linarith
    have hp_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ m ≤ |p| := by
      rw [hp_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m), mul_comm]
      exact mul_le_mul_of_nonneg_left hfac (by positivity)
    have hlt := two_pow_sub_five_lt_two_pow_pred m
    linarith
  · rcases lt_or_ge i₀ j₀ with hij | hji
    · have hp_eq : p = 1 / ((2 : ℝ) ^ (-(m : ℤ)) +
          ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
            ∑ ℓ : Fin (m - j₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩) :=
        hp_eq_orig.trans (perturbedLastPivot_highamSqMatrix_of_lt hU_upper hU_unit ε hij hLU)
      set D : ℝ := (2 : ℝ) ^ (-(m : ℤ)) +
        ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
          ∑ ℓ : Fin (m - j₀.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩
      have hD_ne : D ≠ 0 := highamDenom_ne_zero_of_lt hU_upper hU_unit hij hLU
      have hpow_le : (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
        have h1 : (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (-1 : ℤ) := by omega
        calc
          (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h1
          _ = 1 / 2 := by norm_num
      have htail := h_dyadic_tail j₀ (m - j₀.val) (Nat.sub_le m j₀.val)
      have hD_lt : |D| < (19 / 48 : ℝ) * |p|⁻¹ := by
        have h1 : |D| ≤ |(2 : ℝ) ^ (-(m : ℤ))| +
            |ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              ∑ ℓ : Fin (m - j₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| :=
          abs_add_le _ _
        rw [abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)] at h1
        have hterm2 :
            |ε * (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              ∑ ℓ : Fin (m - j₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| =
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              |ε * ∑ ℓ : Fin (m - j₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| := by
          rw [mul_right_comm, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _),
            mul_comm]
        rw [hterm2] at h1
        have h2 : (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
            |ε * ∑ ℓ : Fin (m - j₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| <
            (1 / 2) * ((2 / 3) * |p|⁻¹) := by
          calc
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
                |ε * ∑ ℓ : Fin (m - j₀.val),
                  (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩|
              ≤ (1 / 2) * |ε * ∑ ℓ : Fin (m - j₀.val),
                  (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := j₀.isLt; omega⟩| :=
                mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
            _ < (1 / 2) * ((2 / 3) * |p|⁻¹) :=
                mul_lt_mul_of_pos_left htail (by norm_num)
        linarith
      have hp_abs : |p| = |D|⁻¹ := by
        rw [hp_eq, abs_div, abs_one, one_div]
      have hprod_lt : |p| * |D| < 1 := by
        calc
          |p| * |D| < |p| * ((19 / 48 : ℝ) * |p|⁻¹) := mul_lt_mul_of_pos_left hD_lt hp_pos
          _ = 19 / 48 := by field_simp [hp_pos.ne']
          _ < 1 := by norm_num
      rw [hp_abs, inv_mul_cancel₀ (abs_ne_zero.mpr hD_ne)] at hprod_lt
      exact lt_irrefl 1 hprod_lt
    · have hp_eq : p = (1 + (1 / 2 : ℝ) * ε *
          (U_hat⁻¹ j₀ i₀ - ∑ ℓ : Fin (i₀.val - j₀.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)) /
        ((2 : ℝ) ^ (-(m : ℤ)) +
          ε * ((2 : ℝ) ^ (-(m : ℤ)) * U_hat⁻¹ j₀ i₀ +
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              ∑ ℓ : Fin (m - 1 - i₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩)) :=
        hp_eq_orig.trans (perturbedLastPivot_highamSqMatrix_of_le hU_upper hU_unit ε hji hLU)
      set N : ℝ := 1 + (1 / 2 : ℝ) * ε *
        (U_hat⁻¹ j₀ i₀ - ∑ ℓ : Fin (i₀.val - j₀.val),
          (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
            U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)
      set D : ℝ := (2 : ℝ) ^ (-(m : ℤ)) +
        ε * ((2 : ℝ) ^ (-(m : ℤ)) * U_hat⁻¹ j₀ i₀ +
          (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
            ∑ ℓ : Fin (m - 1 - i₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩)
      have hD_ne : D ≠ 0 := highamDenom_ne_zero_of_le hU_unit hLU
      have hgeom_le : (∑ ℓ : Fin (i₀.val - j₀.val), (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ))) ≤ 1 := by
        have hsum_eq : ∀ K : ℕ,
            (∑ ℓ : Fin K, (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ))) = 1 - (2 : ℝ) ^ (-(K : ℤ)) := by
          intro K
          induction K with
          | zero => simp
          | succ K' ihK =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc]
            rw [ihK, Fin.val_last]
            have hexp : (-((K' + 1 : ℕ) : ℤ)) = (-(K' : ℤ)) + (-1 : ℤ) := by omega
            rw [hexp, zpow_add₀ two_ne_zero]
            norm_num
            ring
        rw [hsum_eq]
        have : (0 : ℝ) < (2 : ℝ) ^ (-((i₀.val - j₀.val : ℕ) : ℤ)) := by positivity
        linarith
      have hnum_pert_lt :
          |ε * (U_hat⁻¹ j₀ i₀ - ∑ ℓ : Fin (i₀.val - j₀.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)| <
            2 / 3 := by
        rw [mul_sub]
        have htri : |ε * U_hat⁻¹ j₀ i₀ -
            ε * ∑ ℓ : Fin (i₀.val - j₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩| ≤
            |ε * U_hat⁻¹ j₀ i₀| +
              |ε * ∑ ℓ : Fin (i₀.val - j₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩| :=
          abs_sub _ _
        have hterm2 :
            |ε * ∑ ℓ : Fin (i₀.val - j₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩| ≤
              1 / 3 := by
          rw [Finset.mul_sum]
          have hsum1 : |∑ ℓ : Fin (i₀.val - j₀.val), ε * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)| ≤
              ∑ ℓ : Fin (i₀.val - j₀.val), (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) * (1 / 3) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ ?_)
            rw [abs_mul, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
            have hentry := h_eps_Uinv_lt j₀
              ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩
            rw [abs_mul] at hentry
            calc
              |ε| * ((2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  |U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩|)
                = (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    (|ε| * |U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by
                      have := i₀.isLt; have := ℓ.isLt; omega⟩|) := by ring
              _ ≤ (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) * (1 / 3) :=
                mul_le_mul_of_nonneg_left hentry.le (by positivity)
          rw [← Finset.sum_mul] at hsum1
          linarith
        linarith [h_eps_Uinv_lt j₀ i₀]
      have hN_gt : 2 / 3 < |N| := by
        have htri := abs_sub_abs_le_abs_sub (1 : ℝ) (-(1 / 2 : ℝ) * (ε *
          (U_hat⁻¹ j₀ i₀ - ∑ ℓ : Fin (i₀.val - j₀.val),
            (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
              U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)))
        rw [abs_one, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
        have hN_eq : N = 1 - -(1 / 2 : ℝ) * (ε *
            (U_hat⁻¹ j₀ i₀ - ∑ ℓ : Fin (i₀.val - j₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨i₀.val - 1 - ℓ.val, by have := i₀.isLt; have := ℓ.isLt; omega⟩)) := by
          dsimp only [N]; ring
        rw [hN_eq]
        linarith
      have hpow_le : (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ 1 / 2 := by
        have h1 : (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (-1 : ℤ) := by omega
        calc
          (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) h1
          _ = 1 / 2 := by norm_num
      have htail := h_dyadic_tail j₀ (m - 1 - i₀.val) (by omega)
      have hD_lt : |D| < (5 / 12 : ℝ) * |p|⁻¹ := by
        have hD_split : D = (2 : ℝ) ^ (-(m : ℤ)) +
            (2 : ℝ) ^ (-(m : ℤ)) * (ε * U_hat⁻¹ j₀ i₀) +
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              (ε * ∑ ℓ : Fin (m - 1 - i₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩) := by
          dsimp only [D]; ring
        rw [hD_split]
        have htri1 : |(2 : ℝ) ^ (-(m : ℤ)) + (2 : ℝ) ^ (-(m : ℤ)) * (ε * U_hat⁻¹ j₀ i₀) +
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
              (ε * ∑ ℓ : Fin (m - 1 - i₀.val),
                (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                  U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩)| ≤
            |(2 : ℝ) ^ (-(m : ℤ))| + |(2 : ℝ) ^ (-(m : ℤ)) * (ε * U_hat⁻¹ j₀ i₀)| +
              |(2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
                (ε * ∑ ℓ : Fin (m - 1 - i₀.val),
                  (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        have hpos_2m : |(2 : ℝ) ^ (-(m : ℤ))| = (2 : ℝ) ^ (-(m : ℤ)) :=
          abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        have hpos_i0 : |(2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))| =
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) :=
          abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
        rw [hpos_2m, abs_mul, hpos_2m,
          abs_mul ((2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ))), hpos_i0] at htri1
        have hmid : (2 : ℝ) ^ (-(m : ℤ)) * |ε * U_hat⁻¹ j₀ i₀| <
            (1 / 48 : ℝ) * |p|⁻¹ := by
          have h1 : (2 : ℝ) ^ (-(m : ℤ)) * |ε * U_hat⁻¹ j₀ i₀| ≤
              (2 : ℝ) ^ (-(m : ℤ)) * (1 / 3) :=
            mul_le_mul_of_nonneg_left (h_eps_Uinv_lt j₀ i₀).le (by positivity)
          linarith
        have hbot : (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
            |ε * ∑ ℓ : Fin (m - 1 - i₀.val),
              (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩| <
            (1 / 3 : ℝ) * |p|⁻¹ := by
          calc
            (2 : ℝ) ^ (-((i₀.val + 1 : ℕ) : ℤ)) *
                |ε * ∑ ℓ : Fin (m - 1 - i₀.val),
                  (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩|
              ≤ (1 / 2) * |ε * ∑ ℓ : Fin (m - 1 - i₀.val),
                  (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
                    U_hat⁻¹ j₀ ⟨m - 1 - ℓ.val, by have := i₀.isLt; omega⟩| :=
                mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
            _ < (1 / 2) * ((2 / 3) * |p|⁻¹) :=
                mul_lt_mul_of_pos_left htail (by norm_num)
            _ = (1 / 3 : ℝ) * |p|⁻¹ := by ring
        linarith
      have hp_abs : |p| = |N| / |D| := by
        rw [hp_eq, abs_div]
      have hprod_lt : |p| * |D| < 2 / 3 := by
        calc
          |p| * |D| < |p| * ((5 / 12 : ℝ) * |p|⁻¹) := mul_lt_mul_of_pos_left hD_lt hp_pos
          _ = 5 / 12 := by field_simp [hp_pos.ne']
          _ < 2 / 3 := by norm_num
      rw [hp_abs, div_mul_cancel₀ _ (abs_ne_zero.mpr hD_ne)] at hprod_lt
      linarith

end ConditionNumberBound

/-! ### 2. Guaranteed top-right `(1, n - 1)` pivot decay -/

section TopRightPerturbation

/-- Explicit remainder term `o_n(1)` in the top-right `(1, n - 1)` pivot perturbation bound for an
`n × n` (`n = m' + 3 ≥ 3`) unpermuted Higham squared matrix:
`-(2 ^ (-(n - 5)) * u_last) / (ε + 2 ^ (-(n - 3)) * u_last)`, where `u_last` is the trailing
diagonal entry of `highamUpperFactor A`. -/
noncomputable def topRightRemainder {m' : ℕ}
    (A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ) (ε : ℝ) : ℝ :=
  -(2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) *
      highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1)) /
    (ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) *
      highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1)))

theorem topRightRemainder_def {m' : ℕ}
    (A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ) (ε : ℝ) :
    topRightRemainder A ε =
      -(2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) *
          highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1)) /
        (ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) *
          highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1))) :=
  rfl

private theorem inv_last_last_of_isUpperTriangular {k : ℕ}
    {U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hU : U.IsUpperTriangular) (hU_unit : IsUnit U) :
    U⁻¹ (Fin.last k) (Fin.last k) = (U (Fin.last k) (Fin.last k))⁻¹ := by
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU_unit
  have hmul : (U * U⁻¹) (Fin.last k) (Fin.last k) = 1 := by
    have h := congrFun (congrFun (mul_nonsing_inv U hU_det) (Fin.last k)) (Fin.last k)
    simpa [one_apply_eq] using h
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last k)] at hmul
  · exact eq_inv_of_mul_eq_one_right hmul
  · intro r _ hr
    have hlt : r < Fin.last k := lt_of_le_of_ne (Fin.le_last r) hr
    have hzero : U (Fin.last k) r = 0 := hU hlt
    rw [hzero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ (Fin.last k)))

private theorem highamUpperFactor_last_ne_zero_and_abs_le_one {m' : ℕ}
    {A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ} (hA : IsUnpermutedHighamSqMatrix A) :
    let u_last : ℝ := highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1))
    u_last ≠ 0 ∧ |u_last| ≤ 1 := by
  intro u_last
  have hU := hA.isUpperTriangular_highamUpperFactor
  have hU_unit := hA.isUnit_highamUpperFactor
  have hdet : (highamUpperFactor A).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hU_unit)
  rw [det_of_isUpperTriangular hU] at hdet
  have hne : u_last ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet) (Fin.last (m' + 1)) (Finset.mem_univ _)
  have hle : |u_last| ≤ 1 :=
    abs_diag_last_le_one hA.norm_highamLower_mul_highamUpperFactor_le_one
      hA.norm_ones_vecMul_highamUpperFactor_le_one
  exact ⟨hne, hle⟩

private theorem half_abs_eps_lt_abs_eps_add_shift {m' : ℕ}
    {A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ} (hA : IsUnpermutedHighamSqMatrix A)
    {ε : ℝ} (hε : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) < |ε|) :
    let u_last : ℝ := highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1))
    (1 / 2 : ℝ) * |ε| < |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| := by
  intro u_last
  obtain ⟨_, hu_le⟩ := highamUpperFactor_last_ne_zero_and_abs_le_one hA
  have hpow_rel : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) := by
    have hexp : (-((m' + 3 : ℤ) - 3)) = (-1 : ℤ) + (-((m' + 3 : ℤ) - 4)) := by omega
    rw [hexp, zpow_add₀ two_ne_zero]
    norm_num
  have hshift_lt : |(2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| < (1 / 2 : ℝ) * |ε| := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _), hpow_rel]
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) * |u_last|
        ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) * 1 :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) := mul_one _
      _ < (1 / 2 : ℝ) * |ε| := mul_lt_mul_of_pos_left hε (by norm_num)
  have htri := abs_sub_abs_le_abs_sub ε (-((2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last))
  rw [abs_neg, sub_neg_eq_add] at htri
  linarith

/-- For any unpermuted Higham squared matrix `A` of size `n = m' + 3 ≥ 3` and any perturbation
`|ε| > 2 ^ (-(n - 4))`, the top-right perturbed matrix
`A + ε • Matrix.single (0 : Fin (m' + 2)).castSucc (Fin.last (m' + 1)).castSucc 1` unconditionally
admits a unique LU factorization without pivoting. -/
theorem IsUnpermutedHighamSqMatrix.hasUniqueLU_topRight {m' : ℕ}
    {A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ} (hA : IsUnpermutedHighamSqMatrix A)
    {ε : ℝ} (hε : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) < |ε|) :
    HasUniqueLU (A + ε • Matrix.single (0 : Fin (m' + 2)).castSucc
      (Fin.last (m' + 1)).castSucc (1 : ℝ)) := by
  let U_hat := highamUpperFactor A
  let u_last : ℝ := U_hat (Fin.last (m' + 1)) (Fin.last (m' + 1))
  obtain ⟨hu_ne, _⟩ := highamUpperFactor_last_ne_zero_and_abs_le_one hA
  have hdenom_pos : 0 < |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| := by
    have hε_pos : 0 < |ε| := lt_trans (by positivity) hε
    linarith [half_abs_eps_lt_abs_eps_add_shift hA hε]
  have hdenom_ne : ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last ≠ 0 :=
    abs_pos.mp hdenom_pos
  have hU_upper := hA.isUpperTriangular_highamUpperFactor
  have hU_unit := hA.isUnit_highamUpperFactor
  have hinv_last : U_hat⁻¹ (Fin.last (m' + 1)) (Fin.last (m' + 1)) = u_last⁻¹ :=
    inv_last_last_of_isUpperTriangular hU_upper hU_unit
  have hA_eq : A = borderLower (highamLower (m' + 2)) (-1) *
      borderUpper U_hat (highamUpperCol (m' + 2)) ((2 : ℝ) ^ (m' + 2)) := by
    rw [← highamSqMatrix_def]
    exact hA.eq_highamSqMatrix_highamUpperFactor
  rw [hA_eq, hasUniqueLU_add_smul_single_castSucc_lastPred_iff
    (isUnitLowerTriangular_highamLower (m' + 2)) (-1) hU_upper hU_unit
    (highamUpperCol (m' + 2)) ((2 : ℝ) ^ (m' + 2)) ε 0]
  have hinv_entry : (highamLower (m' + 2) * U_hat)⁻¹ (Fin.last (m' + 1)) 0 =
      (2 : ℝ) ^ m' * u_last⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_apply, Finset.sum_eq_single (Fin.last (m' + 1))]
    · simp only [hinv_last, highamLower_inv_apply, Fin.val_last, Fin.val_zero, CharP.cast_eq_zero,
        sub_zero]
      have hpos : (0 : ℤ) < ((m' + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [highamPhi_of_pos hpos]
      have hexp : ((m' + 1 : ℕ) : ℤ) - 1 = (m' : ℤ) := by push_cast; omega
      rw [hexp, zpow_natCast]
      ring
    · intro r _ hr
      have hlt : r < Fin.last (m' + 1) := lt_of_le_of_ne (Fin.le_last r) hr
      have hU_det : IsUnit U_hat.det := (isUnit_iff_isUnit_det U_hat).mp hU_unit
      let _ : Invertible U_hat := U_hat.invertibleOfIsUnitDet hU_det
      have hUinv_upper : U_hat⁻¹.IsUpperTriangular :=
        blockTriangular_inv_of_blockTriangular hU_upper
      have hUinv_zero : U_hat⁻¹ (Fin.last (m' + 1)) r = 0 := hUinv_upper hlt
      rw [hUinv_zero, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (Fin.last (m' + 1))))
  rw [hinv_entry]
  have hpow_rel : (2 : ℝ) ^ m' * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    have hexp : (m' : ℤ) + (-((m' + 3 : ℤ) - 3)) = 0 := by omega
    rw [hexp, zpow_zero]
  intro hzero
  apply hdenom_ne
  have hmul : (ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last) *
      ((2 : ℝ) ^ m' * u_last⁻¹) =
      1 + ε * ((2 : ℝ) ^ m' * u_last⁻¹) := by
    calc
      (ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last) * ((2 : ℝ) ^ m' * u_last⁻¹)
        = ((2 : ℝ) ^ m' * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3))) * (u_last * u_last⁻¹) +
            ε * ((2 : ℝ) ^ m' * u_last⁻¹) := by ring
      _ = 1 + ε * ((2 : ℝ) ^ m' * u_last⁻¹) := by
            rw [hpow_rel, mul_inv_cancel₀ hu_ne, mul_one, add_comm]
  rw [hzero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right
    (mul_ne_zero (pow_ne_zero _ two_ne_zero) (inv_ne_zero hu_ne))

/-- Exact decomposition identity for the top-right `(1, n - 1)` perturbed last pivot of an
`n × n` (`n = m' + 3 ≥ 3`) unpermuted Higham squared matrix:
`p_ε^{(1, n - 1)} = (u_last / ε) * (4 + topRightRemainder A ε)`. -/
theorem IsUnpermutedHighamSqMatrix.perturbedLastPivot_topRight_eq {m' : ℕ}
    {A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ} (hA : IsUnpermutedHighamSqMatrix A)
    {ε : ℝ} (hε : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) < |ε|) :
    let u_last : ℝ := highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1))
    perturbedLastPivot A ε (0 : Fin (m' + 2)).castSucc (Fin.last (m' + 1)).castSucc =
      (u_last / ε) * (4 + topRightRemainder A ε) := by
  intro u_last
  have hLU := hA.hasUniqueLU_topRight hε
  have hU_upper := hA.isUpperTriangular_highamUpperFactor
  have hU_unit := hA.isUnit_highamUpperFactor
  obtain ⟨hu_ne, _⟩ := highamUpperFactor_last_ne_zero_and_abs_le_one hA
  have hε_pos : 0 < |ε| := lt_trans (by positivity) hε
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hdenom_pos : 0 < |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| := by
    linarith [half_abs_eps_lt_abs_eps_add_shift hA hε]
  have hdenom_ne : ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last ≠ 0 :=
    abs_pos.mp hdenom_pos
  have hlt : (0 : Fin (m' + 2)) < Fin.last (m' + 1) := Fin.castSucc_lt_last (0 : Fin (m' + 1))
  have hinv_last : (highamUpperFactor A)⁻¹ (Fin.last (m' + 1)) (Fin.last (m' + 1)) = u_last⁻¹ :=
    inv_last_last_of_isUpperTriangular hU_upper hU_unit
  rw [hA.perturbedLastPivot_of_lt ε hlt hLU]
  have hsum_one :
      (∑ ℓ : Fin (m' + 2 - (Fin.last (m' + 1)).val),
        (2 : ℝ) ^ (-((ℓ.val + 1 : ℕ) : ℤ)) *
          (highamUpperFactor A)⁻¹ (Fin.last (m' + 1))
            ⟨m' + 2 - 1 - ℓ.val, by have := (Fin.last (m' + 1)).isLt; omega⟩) =
      (2 : ℝ) ^ (-(1 : ℤ)) * u_last⁻¹ := by
    have hcard : m' + 2 - (Fin.last (m' + 1)).val = 1 := by
      rw [Fin.val_last]; omega
    let ℓ₀ : Fin (m' + 2 - (Fin.last (m' + 1)).val) := ⟨0, by omega⟩
    rw [Finset.sum_eq_single ℓ₀]
    · have hidx : (⟨m' + 2 - 1 - ℓ₀.val, by have := (Fin.last (m' + 1)).isLt; omega⟩ :
          Fin (m' + 2)) = Fin.last (m' + 1) := by
        ext; simp [ℓ₀]
      rw [hidx, hinv_last]
      simp [ℓ₀]
    · intro ℓ _ hne
      exfalso
      apply hne
      ext
      have := ℓ.isLt
      simp [ℓ₀]
      omega
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ ℓ₀))
  rw [hsum_one, topRightRemainder_def]
  change 1 / ((2 : ℝ) ^ (-((m' + 2 : ℕ) : ℤ)) +
      ε * (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ)) * ((2 : ℝ) ^ (-(1 : ℤ)) * u_last⁻¹)) =
    (u_last / ε) * (4 + -(2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) * u_last /
      (ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last))
  have h1 : (2 : ℝ) ^ (-((m' + 2 : ℕ) : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) := by
    push_cast
    have hexp : (-((m' : ℤ) + 2)) = (-2 : ℤ) + (-((m' + 3 : ℤ) - 3)) := by omega
    rw [hexp, zpow_add₀ two_ne_zero]
    norm_num
  have h2 : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) = 4 * (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) := by
    have hexp : (-((m' + 3 : ℤ) - 5)) = (2 : ℤ) + (-((m' + 3 : ℤ) - 3)) := by omega
    rw [hexp, zpow_add₀ two_ne_zero]
    norm_num
  have h3 : (2 : ℝ) ^ (-((0 + 1 : ℕ) : ℤ)) = 1 / 2 := by norm_num
  have h4 : (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 := by norm_num
  rw [h1, h2, h3, h4]
  set c : ℝ := (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3))
  have hlhs_denom : (1 / 4 : ℝ) * c + ε * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * u_last⁻¹)) ≠ 0 := by
    intro hzero
    apply hdenom_ne
    have hmul : (ε + c * u_last) * (4 * u_last⁻¹) =
        16 * ((1 / 4 : ℝ) * c + ε * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * u_last⁻¹))) := by
      have : u_last * u_last⁻¹ = 1 := mul_inv_cancel₀ hu_ne
      calc
        (ε + c * u_last) * (4 * u_last⁻¹)
          = 4 * c * (u_last * u_last⁻¹) + 4 * ε * u_last⁻¹ := by ring
        _ = 4 * c * 1 + 4 * ε * u_last⁻¹ := by rw [this]
        _ = 16 * ((1 / 4 : ℝ) * c + ε * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * u_last⁻¹))) := by ring
    rw [hzero, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (by norm_num) (inv_ne_zero hu_ne))
  have hrhs_simpl : 4 + -(4 * c) * u_last / (ε + c * u_last) =
      4 * ε / (ε + c * u_last) := by
    rw [add_div' _ _ _ hdenom_ne]
    congr 1
    ring
  have hassoc : (1 / 4 : ℝ) * c + ε * (1 / 2 : ℝ) * ((1 / 2 : ℝ) * u_last⁻¹) =
      (1 / 4 : ℝ) * c + ε * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * u_last⁻¹)) := by ring
  rw [hrhs_simpl, div_mul_div_comm, hassoc,
    div_eq_div_iff hlhs_denom (mul_ne_zero hε_ne hdenom_ne)]
  have hu_cancel : u_last * u_last⁻¹ = 1 := mul_inv_cancel₀ hu_ne
  linear_combination -ε ^ 2 * hu_cancel

/-- Corollary 2.5: for every `n × n`
(`n = m' + 3 ≥ 3`) unpermuted Higham squared matrix `A` (`P = D = I`) and every `ε` with
`|ε| > 2 ^ (-(n - 4))`, the top-right perturbed last pivot satisfies
`|p_ε^{(1, n - 1)}| ≤ (4 + |topRightRemainder A ε|) / |ε|` with
`|topRightRemainder A ε| < 2 ^ (-(n - 6)) * |ε|⁻¹`. -/
theorem IsUnpermutedHighamSqMatrix.abs_perturbedLastPivot_topRight_le {m' : ℕ}
    {A : Matrix (Fin (m' + 3)) (Fin (m' + 3)) ℝ} (hA : IsUnpermutedHighamSqMatrix A)
    {ε : ℝ} (hε : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 4)) < |ε|) :
    |perturbedLastPivot A ε (0 : Fin (m' + 2)).castSucc (Fin.last (m' + 1)).castSucc| ≤
      (4 + |topRightRemainder A ε|) / |ε| ∧
    |topRightRemainder A ε| < (2 : ℝ) ^ (-((m' + 3 : ℤ) - 6)) * |ε|⁻¹ := by
  let u_last : ℝ := highamUpperFactor A (Fin.last (m' + 1)) (Fin.last (m' + 1))
  obtain ⟨_, hu_le⟩ := highamUpperFactor_last_ne_zero_and_abs_le_one hA
  have hε_pos : 0 < |ε| := lt_trans (by positivity) hε
  have hdenom_lb := half_abs_eps_lt_abs_eps_add_shift hA hε
  have hdenom_pos : 0 < |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| := by linarith
  refine ⟨?_, ?_⟩
  · rw [hA.perturbedLastPivot_topRight_eq hε, abs_mul, abs_div]
    have htri : |4 + topRightRemainder A ε| ≤ 4 + |topRightRemainder A ε| := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 4)] using
        abs_add_le (4 : ℝ) (topRightRemainder A ε)
    calc
      |u_last| / |ε| * |4 + topRightRemainder A ε|
        ≤ 1 / |ε| * (4 + |topRightRemainder A ε|) :=
          mul_le_mul (div_le_div_of_nonneg_right hu_le hε_pos.le) htri (abs_nonneg _)
            (div_nonneg zero_le_one hε_pos.le)
      _ = (4 + |topRightRemainder A ε|) / |ε| := by ring
  · rw [topRightRemainder_def, abs_div, abs_mul, abs_neg,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    have hnum_le : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) * |u_last| ≤
        (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) := by
      simpa using mul_le_mul_of_nonneg_left hu_le (by positivity)
    have hpow_rel : (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) / ((1 / 2 : ℝ) * |ε|) =
        (2 : ℝ) ^ (-((m' + 3 : ℤ) - 6)) * |ε|⁻¹ := by
      have hexp : (-((m' + 3 : ℤ) - 6)) = (1 : ℤ) + (-((m' + 3 : ℤ) - 5)) := by omega
      rw [hexp, zpow_add₀ two_ne_zero]
      norm_num
      field_simp [hε_pos.ne']
    calc
      (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) * |u_last| /
          |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last|
        ≤ (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) /
            |ε + (2 : ℝ) ^ (-((m' + 3 : ℤ) - 3)) * u_last| :=
          div_le_div_of_nonneg_right hnum_le hdenom_pos.le
      _ < (2 : ℝ) ^ (-((m' + 3 : ℤ) - 5)) / ((1 / 2 : ℝ) * |ε|) :=
          div_lt_div_of_pos_left (by positivity) (by positivity) hdenom_lb
      _ = (2 : ℝ) ^ (-((m' + 3 : ℤ) - 6)) * |ε|⁻¹ := hpow_rel

/-- Submatrix extension of Corollary 2.5 (Section 2): for an `n × n` (`n = m + 1`) unpermuted
Higham squared matrix `A = highamSqMatrix U_hat`, perturbing entry `(0, r.castSucc)` (`r = r' + 2`)
by `ε` with `|ε| > 2 ^ (-(r - 3))` forces the `(r, last)` entry of the perturbed upper-triangular
factor `U_ε` to satisfy `|U_ε r (Fin.last m)| ≤ (4 + |o_r(1)|) / |ε|` with
`|o_r(1)| < 2 ^ (-(r - 5)) * |ε|⁻¹`. -/
theorem IsUnpermutedHighamSqMatrix.abs_submatrix_perturbedLastPivot_topRight_le {m r' : ℕ}
    {U_hat : Matrix (Fin m) (Fin m) ℝ}
    (hA : (IsUnpermutedHighamSqMatrix (highamSqMatrix U_hat)))
    (hr : r' + 2 < m) {ε : ℝ} (hε : (2 : ℝ) ^ (-(((r' + 3 : ℕ) : ℤ) - 4)) < |ε|) :
    let r : Fin (m + 1) := ⟨r' + 2, Nat.lt_succ_of_lt hr⟩
    let A_sub : Matrix (Fin (r' + 3)) (Fin (r' + 3)) ℝ :=
      (highamSqMatrix U_hat).submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt))
        (luSubmatrixCol r (Fin.last m) (Fin.le_last r))
    |perturbedLastPivot A_sub ε (0 : Fin (r' + 2)).castSucc (Fin.last (r' + 1)).castSucc| ≤
      (4 + |topRightRemainder A_sub ε|) / |ε| ∧
    |topRightRemainder A_sub ε| < (2 : ℝ) ^ (-(((r' + 3 : ℕ) : ℤ) - 6)) * |ε|⁻¹ := by
  intro r A_sub
  obtain ⟨hU_upper, _, _, _⟩ := (highamSqMatrix_isUnpermutedHighamSqMatrix_iff U_hat).mp hA
  have hsub_eq : A_sub = highamSqMatrix (U_hat.submatrix
      (Fin.castLE (Nat.le_of_lt_succ r.isLt))
      (Fin.castLE (Nat.le_of_lt_succ r.isLt))) :=
    submatrix_highamSqMatrix_luSubmatrixCol hU_upper r
  have hsub_higham : IsUnpermutedHighamSqMatrix A_sub := by
    rw [hsub_eq]
    exact hA.highamSqMatrix_submatrix r
  exact hsub_higham.abs_perturbedLastPivot_topRight_le hε

end TopRightPerturbation

end Papers.arxiv_2406_00737
