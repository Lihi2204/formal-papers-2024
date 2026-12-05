module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Caro-Montoya,
   Daniel Núñez-Alarcón, Diana Serrano-Rodríguez, "The sharp constants in the real
   anisotropic Littlewood’s 4/3 inequality and applications", arXiv:2407.06804,
   https://arxiv.org/abs/2407.06804, DOI: https://doi.org/10.1090/proc/17367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06804.AnisotropicInterpolation
public import PaperLib.Analysis.BanachLocalTheory.SteinhausKhintchine
public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher

/-!
# Canonical Test Bilinear Forms and Necessary Conditions for Anisotropic Admissibility

This module constructs the canonical test bilinear forms on `c₀(𝕜)` from Section 1 and Section 2
of Caro-Montoya, Núñez-Alarcón, and Serrano-Rodríguez (`arXiv:2407.06804`):

1. **Rank-1 unit coordinate form** `unitCoordBilinForm`: gives the universal lower bound
   `1 ≤ anisoLittlewoodConst 𝕜 a b` for all `0 < a, b ≤ ∞`.
2. **`2 × 2` Hadamard/Walsh form `A₀`** `hadamardBilinFormA0`: attains operator norm `‖A₀‖ = 2`
   over `ℝ` and mixed norm `2^(1/a + 1/b)`, proving `2^(1/a + 1/b - 1) ≤ anisoLittlewoodConst ℝ a b`
   for all `0 < a, b ≤ ∞`.
3. **Zalduendo test forms `A₁`, `A₂`** `zalduendoBilinFormLeft`, `zalduendoBilinFormRight`:
   disprove admissibility for `(a, b)` whenever `0 < a < 1` or `0 < b < 1`
   (Remark `\ref{0<s<1;(s,infty)and(infty,s)nonadmissible}`).
4. **Walsh–Hadamard `2^m × 2^m` forms** `walshBilinForm`: prove the full necessary condition
   `(a) ⇒ (b)` (`1 ≤ a`, `1 ≤ b`, `1/a + 1/b ≤ 3/2`) in Proposition `\ref{Lab-weak}`.

## Main declarations

- `Papers.arxiv_2407_06804.unitCoordBilinForm`, `one_le_anisoLittlewoodConst`.
- `hadamardBilinFormA0`, `norm_hadamardBilinFormA0_real`,
  `bilinAnisoENorm_hadamardBilinFormA0`,
  `two_rpow_inv_add_inv_sub_one_le_anisoLittlewoodConst_real`.
- `zalduendoBilinFormLeft`, `zalduendoBilinFormRight`,
  `not_isAdmissibleAniso_of_lt_one_left`, `not_isAdmissibleAniso_of_lt_one_right`,
  `anisoLittlewoodConst_eq_top_of_lt_one_left`, `anisoLittlewoodConst_eq_top_of_lt_one_right`.
- `walshBilinForm`, `norm_walshBilinForm_le`, `bilinAnisoENorm_walshBilinForm`,
  `inv_add_inv_le_three_halves_of_isAdmissibleAniso`.

## Source correspondence

Corresponds to `arXivDDN2025.tex`:
- `\label{0<s<1;(s,infty)and(infty,s)nonadmissible}`: `zalduendoBilinFormLeft`,
  `zalduendoBilinFormRight`, `not_isAdmissibleAniso_of_lt_one_left`,
  `not_isAdmissibleAniso_of_lt_one_right`.
- `\label{Lab-weak}` (`(a) ⇒ (b)`): `walshBilinForm`, `norm_walshBilinForm_le`,
  `bilinAnisoENorm_walshBilinForm`, `inv_add_inv_le_three_halves_of_isAdmissibleAniso`.
- Extremizer `A₀` in proof of `\label{main-Lab^R}`: `hadamardBilinFormA0`,
  `norm_hadamardBilinFormA0_real`, `bilinAnisoENorm_hadamardBilinFormA0`,
  `two_rpow_inv_add_inv_sub_one_le_anisoLittlewoodConst_real`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped BigOperators ENNReal NNReal ZeroAtInfty

namespace Papers.arxiv_2407_06804

section UnitCoord

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The rank-1 unit coordinate bilinear form `(x, y) ↦ x 0 * y 0` on `C₀(ℕ, 𝕜)`. -/
noncomputable def unitCoordBilinForm : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  mkBilinFinset 𝕜 1 1 (fun _ _ ↦ 1)

variable {𝕜}

/-- Evaluation formula `unitCoordBilinForm 𝕜 x y = x 0 * y 0`. -/
@[simp]
theorem unitCoordBilinForm_apply (x y : C₀(ℕ, 𝕜)) :
    unitCoordBilinForm 𝕜 x y = x 0 * y 0 := by
  rw [unitCoordBilinForm, mkBilinFinset_apply]; simp

/-- Matrix entries of `unitCoordBilinForm 𝕜`. -/
theorem unitCoordBilinForm_basisVec (k j : ℕ) :
    unitCoordBilinForm 𝕜 (basisVec 𝕜 k) (basisVec 𝕜 j) = if k = 0 ∧ j = 0 then 1 else 0 := by
  rw [unitCoordBilinForm, mkBilinFinset_basisVec]
  by_cases hk : k = 0 <;> by_cases hj : j = 0 <;> simp [hk, hj]

/-- The operator norm of `unitCoordBilinForm 𝕜` equals `1`. -/
theorem norm_unitCoordBilinForm : ‖unitCoordBilinForm 𝕜‖ = 1 := by
  refine le_antisymm (opNorm_bilin_le_of_unitBall _ zero_le_one fun x y hx hy ↦ ?_) ?_
  · rw [unitCoordBilinForm_apply, norm_mul]
    calc ‖x 0‖ * ‖y 0‖ ≤ 1 * 1 :=
          mul_le_mul ((x.norm_coe_le_norm 0).trans hx) ((y.norm_coe_le_norm 0).trans hy)
            (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · have h := norm_bilin_basisVec_le (unitCoordBilinForm 𝕜) 0 0
    simpa [unitCoordBilinForm_basisVec] using h

/-- For all `0 < a` and `0 < b`, `bilinAnisoENorm a b (unitCoordBilinForm 𝕜) = 1`. -/
theorem bilinAnisoENorm_unitCoordBilinForm {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) :
    bilinAnisoENorm a b (unitCoordBilinForm 𝕜) = 1 := by
  have h1 (p : ℝ≥0∞) (hp : 0 < p) : seqFinsetENorm p (Finset.range 1) (fun _ ↦ 1) = 1 := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp [Finset.range_one]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
      rw [seqFinsetENorm_of_ne_top hp_top, Finset.range_one]
      simp
  rw [unitCoordBilinForm, bilinAnisoENorm_mkBilinFinset ha hb]
  simp only [eNorm_one, h1 a ha]
  exact h1 b hb

/-- Every admissible pair `(a, b)` with `0 < a` and `0 < b` satisfies
`1 ≤ anisoLittlewoodConst 𝕜 a b`. -/
theorem one_le_anisoLittlewoodConst {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ anisoLittlewoodConst 𝕜 a b := by
  rw [anisoLittlewoodConst_def]
  refine le_iInf₂ fun L hL ↦ ?_
  have h := hL.le_mul (unitCoordBilinForm 𝕜)
  rw [bilinAnisoENorm_unitCoordBilinForm ha hb, eNorm_eq_nnNorm] at h
  have hnorm : ‖unitCoordBilinForm 𝕜‖₊ = 1 := by
    ext; simpa using norm_unitCoordBilinForm (𝕜 := 𝕜)
  simpa [hnorm] using h

end UnitCoord

section HadamardA0

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The `2 × 2` Hadamard/Walsh bilinear form
`A₀(x, y) = x 0 * y 0 + x 0 * y 1 + x 1 * y 0 - x 1 * y 1` on `C₀(ℕ, 𝕜)`. -/
noncomputable def hadamardBilinFormA0 : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  mkBilinFinset 𝕜 2 2 (fun k j ↦ if k = 1 ∧ j = 1 then -1 else 1)

variable {𝕜}

/-- Evaluation formula for `hadamardBilinFormA0`. -/
@[simp]
theorem hadamardBilinFormA0_apply (x y : C₀(ℕ, 𝕜)) :
    hadamardBilinFormA0 𝕜 x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 0 - x 1 * y 1 := by
  rw [hadamardBilinFormA0, mkBilinFinset_apply, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [zero_ne_one, false_and, and_false, and_self, ↓reduceIte, one_mul, neg_one_mul]
  ring

/-- Matrix entries of `hadamardBilinFormA0 𝕜`. -/
theorem hadamardBilinFormA0_basisVec (k j : ℕ) :
    hadamardBilinFormA0 𝕜 (basisVec 𝕜 k) (basisVec 𝕜 j) =
      if k < 2 ∧ j < 2 then (if k = 1 ∧ j = 1 then -1 else 1) else 0 := by
  rw [hadamardBilinFormA0, mkBilinFinset_basisVec]

/-- Over `ℝ`, the operator norm of `hadamardBilinFormA0 ℝ` equals `2`. -/
theorem norm_hadamardBilinFormA0_real : ‖hadamardBilinFormA0 ℝ‖ = 2 := by
  refine le_antisymm (opNorm_bilin_le_of_unitBall _ zero_le_two fun x y hx hy ↦ ?_) ?_
  · have hx0 : |x 0| ≤ 1 := (x.norm_coe_le_norm 0).trans hx
    have hx1 : |x 1| ≤ 1 := (x.norm_coe_le_norm 1).trans hx
    have hy0 : |y 0| ≤ 1 := (y.norm_coe_le_norm 0).trans hy
    have hy1 : |y 1| ≤ 1 := (y.norm_coe_le_norm 1).trans hy
    have hsplit : hadamardBilinFormA0 ℝ x y = x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1) := by
      rw [hadamardBilinFormA0_apply]; ring
    rw [hsplit, Real.norm_eq_abs]
    have htri : |x 0 * (y 0 + y 1) + x 1 * (y 0 - y 1)| ≤
        |x 0| * |y 0 + y 1| + |x 1| * |y 0 - y 1| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    have h1 : |x 0| * |y 0 + y 1| ≤ |y 0 + y 1| := mul_le_of_le_one_left (abs_nonneg _) hx0
    have h2 : |x 1| * |y 0 - y 1| ≤ |y 0 - y 1| := mul_le_of_le_one_left (abs_nonneg _) hx1
    have hsum_abs : |y 0 + y 1| + |y 0 - y 1| ≤ 2 := by
      rcases abs_cases (y 0 + y 1) with ⟨_, ha⟩ | ⟨_, ha⟩ <;>
        rcases abs_cases (y 0 - y 1) with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        rcases abs_cases (y 0) with ⟨_, h0⟩ | ⟨_, h0⟩ <;>
        rcases abs_cases (y 1) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        linarith
    linarith
  · let x₀ : C₀(ℕ, ℝ) := basisVec ℝ 0 + basisVec ℝ 1
    let y₀ : C₀(ℕ, ℝ) := basisVec ℝ 0
    have hx₀ : ‖x₀‖ ≤ 1 := (ZeroAtInftyContinuousMap.norm_le zero_le_one).2 fun i ↦ by
      rcases i with _ | _ | i <;> simp [x₀]
    have hy₀ : ‖y₀‖ ≤ 1 := by simp [y₀]
    have hle := (hadamardBilinFormA0 ℝ).le_of_opNorm₂_le_of_le le_rfl hx₀ hy₀
    have heval : ‖hadamardBilinFormA0 ℝ x₀ y₀‖ = 2 := by simp [x₀, y₀]; norm_num
    rwa [heval, mul_one, mul_one] at hle

/-- Exact anisotropic mixed norm of `hadamardBilinFormA0 𝕜`:
`bilinAnisoENorm a b (hadamardBilinFormA0 𝕜) = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal)`
for all `0 < a` and `0 < b`. -/
theorem bilinAnisoENorm_hadamardBilinFormA0 {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) :
    bilinAnisoENorm a b (hadamardBilinFormA0 𝕜) = (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal) := by
  have hen : ∀ k j, ‖(if k = 1 ∧ j = 1 then (-1 : 𝕜) else 1)‖ₑ = 1 := fun k j ↦ by
    split_ifs <;> simp [eNorm_eq_nnNorm]
  have hne2 : (Finset.range 2).Nonempty := Finset.nonempty_range_iff.2 (by norm_num)
  rw [hadamardBilinFormA0, bilinAnisoENorm_mkBilinFinset ha hb]
  have hrow (k : ℕ) :
      seqFinsetENorm a (Finset.range 2) (fun j ↦ ‖(if k = 1 ∧ j = 1 then (-1 : 𝕜) else 1)‖ₑ) =
        (2 : ℝ≥0∞) ^ a⁻¹.toReal := by
    simp_rw [hen]
    rcases eq_or_ne a ∞ with rfl | ha_top
    · simp [Finset.sup_const hne2]
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
      rw [seqFinsetENorm_of_ne_top ha_top, Finset.sum_range_succ, Finset.sum_range_one]
      simp [ENNReal.one_rpow, ← one_add_one_eq_two, ENNReal.toReal_inv, one_div]
  simp_rw [hrow]
  rcases eq_or_ne b ∞ with rfl | hb_top
  · simp [Finset.sup_const hne2]
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
    rw [seqFinsetENorm_of_ne_top hb_top, Finset.sum_range_succ, Finset.sum_range_one, ← two_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hb_pos.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hb_pos.ne', mul_one,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_inv,
      ENNReal.toReal_inv, one_div, add_comm]

/-- Lower bound from `hadamardBilinFormA0 ℝ` in the real case:
`(2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) ≤ anisoLittlewoodConst ℝ a b` for all `0 < a, 0 < b`.
-/
theorem two_rpow_inv_add_inv_sub_one_le_anisoLittlewoodConst_real {a b : ℝ≥0∞} (ha : 0 < a)
    (hb : 0 < b) :
    (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) ≤ anisoLittlewoodConst ℝ a b := by
  rw [anisoLittlewoodConst_def]
  refine le_iInf₂ fun L hL ↦ ?_
  have h := hL.le_mul (hadamardBilinFormA0 ℝ)
  rw [bilinAnisoENorm_hadamardBilinFormA0 ha hb, eNorm_eq_nnNorm] at h
  have hnorm : (‖hadamardBilinFormA0 ℝ‖₊ : ℝ≥0∞) = 2 := by
    rw [← ENNReal.coe_ofNat, ENNReal.coe_inj]
    ext
    exact norm_hadamardBilinFormA0_real
  rw [hnorm, show (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal) =
      (2 : ℝ≥0∞) ^ (a⁻¹.toReal + b⁻¹.toReal - 1) * 2 from by
    conv_lhs => rw [show a⁻¹.toReal + b⁻¹.toReal = (a⁻¹.toReal + b⁻¹.toReal - 1) + 1 by ring]
    rw [ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.rpow_one]] at h
  exact (ENNReal.mul_le_mul_iff_left two_ne_zero ENNReal.ofNat_ne_top).1 h

end HadamardA0

section ZalduendoTestForms

variable (𝕜 : Type*) [RCLike 𝕜]

/-- First Zalduendo test bilinear form `A₁(x, y) = x 0 * zalduendoFunctional 𝕜 y`. -/
noncomputable def zalduendoBilinFormLeft : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.evalCLM 𝕜 (0 : ℕ)).smulRight (BanachLocalTheory.zalduendoFunctional 𝕜)

/-- Second Zalduendo test bilinear form `A₂(x, y) = zalduendoFunctional 𝕜 x * y 0`. -/
noncomputable def zalduendoBilinFormRight : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  bilinFlip (zalduendoBilinFormLeft 𝕜)

variable {𝕜}

/-- Evaluation formula for `zalduendoBilinFormLeft`. -/
@[simp]
theorem zalduendoBilinFormLeft_apply (x y : C₀(ℕ, 𝕜)) :
    zalduendoBilinFormLeft 𝕜 x y = x 0 * BanachLocalTheory.zalduendoFunctional 𝕜 y := by
  rw [zalduendoBilinFormLeft]; simp

/-- Evaluation formula for `zalduendoBilinFormRight`. -/
@[simp]
theorem zalduendoBilinFormRight_apply (x y : C₀(ℕ, 𝕜)) :
    zalduendoBilinFormRight 𝕜 x y = BanachLocalTheory.zalduendoFunctional 𝕜 x * y 0 := by
  rw [zalduendoBilinFormRight, bilinFlip_apply, zalduendoBilinFormLeft_apply, mul_comm]

/-- Matrix entries of `zalduendoBilinFormLeft`. -/
theorem zalduendoBilinFormLeft_basisVec (k j : ℕ) :
    zalduendoBilinFormLeft 𝕜 (basisVec 𝕜 k) (basisVec 𝕜 j) =
      if k = 0 then (BanachLocalTheory.zalduendoSeq j : 𝕜) else 0 := by
  rw [zalduendoBilinFormLeft_apply, basisVec_apply, basisVec_eq_single_one,
    BanachLocalTheory.zalduendoFunctional_apply_single_one]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- Matrix entries of `zalduendoBilinFormRight`. -/
theorem zalduendoBilinFormRight_basisVec (k j : ℕ) :
    zalduendoBilinFormRight 𝕜 (basisVec 𝕜 k) (basisVec 𝕜 j) =
      if j = 0 then (BanachLocalTheory.zalduendoSeq k : 𝕜) else 0 := by
  rw [zalduendoBilinFormRight_apply, basisVec_apply, basisVec_eq_single_one,
    BanachLocalTheory.zalduendoFunctional_apply_single_one]
  by_cases hj : j = 0 <;> simp [hj, eq_comm]

/-- The operator norm of `zalduendoBilinFormLeft 𝕜` equals
`‖BanachLocalTheory.zalduendoFunctional 𝕜‖`. -/
theorem norm_zalduendoBilinFormLeft :
    ‖zalduendoBilinFormLeft 𝕜‖ = ‖BanachLocalTheory.zalduendoFunctional 𝕜‖ := by
  refine le_antisymm (opNorm_bilin_le_of_unitBall _ (norm_nonneg _) fun x y hx hy ↦ ?_) ?_
  · rw [zalduendoBilinFormLeft_apply, norm_mul]
    calc ‖x 0‖ * ‖BanachLocalTheory.zalduendoFunctional 𝕜 y‖
        ≤ 1 * (‖BanachLocalTheory.zalduendoFunctional 𝕜‖ * ‖y‖) :=
          mul_le_mul ((x.norm_coe_le_norm 0).trans hx)
            ((BanachLocalTheory.zalduendoFunctional 𝕜).le_opNorm y) (norm_nonneg _) zero_le_one
      _ ≤ ‖BanachLocalTheory.zalduendoFunctional 𝕜‖ := by
          rw [one_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hy
  · refine (BanachLocalTheory.zalduendoFunctional 𝕜).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
    have h := (zalduendoBilinFormLeft 𝕜).le_opNorm₂ (basisVec 𝕜 0) y
    simpa [zalduendoBilinFormLeft_apply] using h

/-- The operator norm of `zalduendoBilinFormRight 𝕜` equals
`‖BanachLocalTheory.zalduendoFunctional 𝕜‖`. -/
theorem norm_zalduendoBilinFormRight :
    ‖zalduendoBilinFormRight 𝕜‖ = ‖BanachLocalTheory.zalduendoFunctional 𝕜‖ := by
  rw [zalduendoBilinFormRight, norm_bilinFlip, norm_zalduendoBilinFormLeft]

private lemma tsum_enorm_zalduendo_rpow_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∑' n : ℕ, ‖BanachLocalTheory.zalduendoFunctional 𝕜 (basisVec 𝕜 n)‖ₑ ^ s = ⊤ := by
  by_contra hne
  let f : ℕ → ℝ≥0 := fun n ↦
    ‖BanachLocalTheory.zalduendoFunctional 𝕜 (basisVec 𝕜 n)‖₊ ^ s
  have hf_eq (n : ℕ) :
      (f n : ℝ≥0∞) = ‖BanachLocalTheory.zalduendoFunctional 𝕜 (basisVec 𝕜 n)‖ₑ ^ s := by
    simp [f, eNorm_eq_nnNorm, ENNReal.coe_rpow_of_nonneg _ hs0.le]
  simp_rw [← hf_eq] at hne
  have hsum_real : Summable fun n : ℕ ↦
      ‖BanachLocalTheory.zalduendoFunctional 𝕜 (ZeroAtInftyContinuousMap.single n (1 : 𝕜))‖ ^
        s := by
    simpa only [f, basisVec_eq_single_one, NNReal.coe_rpow, coe_nnNorm] using
      NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)
  exact BanachLocalTheory.not_summable_norm_zalduendoFunctional_rpow (𝕜 := 𝕜) hs0 hs1 hsum_real

/-- For `0 < a < 1` and `0 < b ≤ ∞`, `bilinAnisoENorm a b (zalduendoBilinFormLeft 𝕜) = ∞`. -/
theorem bilinAnisoENorm_zalduendoBilinFormLeft_eq_top {a b : ℝ≥0∞} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) : bilinAnisoENorm a b (zalduendoBilinFormLeft 𝕜) = ∞ := by
  have ha_top : a ≠ ∞ := (ha1.trans ENNReal.one_lt_top).ne
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
  have ha_lt_one : a.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ha_top ENNReal.one_ne_top).2 ha1
  have hrow0 : bilinRowENorm a (zalduendoBilinFormLeft 𝕜) 0 = ∞ := by
    rw [bilinRowENorm_of_ne_top ha_top]
    have htsum :
        ∑' j : ℕ, ‖zalduendoBilinFormLeft 𝕜 (basisVec 𝕜 0) (basisVec 𝕜 j)‖ₑ ^ a.toReal = ⊤ := by
      simpa [zalduendoBilinFormLeft_apply, basisVec_eq_single_one] using
        tsum_enorm_zalduendo_rpow_eq_top (𝕜 := 𝕜) ha_pos ha_lt_one
    rw [htsum, ENNReal.top_rpow_of_pos (one_div_pos.2 ha_pos)]
  exact top_unique (hrow0 ▸ bilinRowENorm_le_bilinAnisoENorm hb (zalduendoBilinFormLeft 𝕜) 0)

/-- For `0 < a ≤ ∞` and `0 < b < 1`, `bilinAnisoENorm a b (zalduendoBilinFormRight 𝕜) = ∞`. -/
theorem bilinAnisoENorm_zalduendoBilinFormRight_eq_top {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b < 1) : bilinAnisoENorm a b (zalduendoBilinFormRight 𝕜) = ∞ := by
  have hb_top : b ≠ ∞ := (hb1.trans ENNReal.one_lt_top).ne
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
  have hb_lt_one : b.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hb_top ENNReal.one_ne_top).2 hb1
  have hrow (k : ℕ) : bilinRowENorm a (zalduendoBilinFormRight 𝕜) k =
      ‖BanachLocalTheory.zalduendoFunctional 𝕜 (basisVec 𝕜 k)‖ₑ := by
    rcases eq_or_ne a ∞ with rfl | ha_top
    · rw [bilinRowENorm_top]
      refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup_of_le 0 ?_)
      · by_cases hj : j = 0 <;> simp [zalduendoBilinFormRight_apply, basisVec_eq_single_one, hj]
      · simp [zalduendoBilinFormRight_apply, basisVec_eq_single_one]
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
      rw [bilinRowENorm_of_ne_top ha_top, tsum_eq_single 0]
      · simp only [zalduendoBilinFormRight_apply, basisVec_apply, ↓reduceIte, mul_one,
          ← ENNReal.rpow_mul]
        rw [mul_one_div_cancel ha_pos.ne', ENNReal.rpow_one]
      · intro j hj
        rw [zalduendoBilinFormRight_apply, basisVec_apply, ite_eq_right (Ne.symm hj),
          mul_zero, eNorm_zero, ENNReal.zero_rpow_of_pos ha_pos]
  rw [bilinAnisoENorm_of_ne_top a hb_top]
  simp_rw [hrow]
  rw [tsum_enorm_zalduendo_rpow_eq_top (𝕜 := 𝕜) hb_pos hb_lt_one,
    ENNReal.top_rpow_of_pos (one_div_pos.2 hb_pos)]

/-- No pair `(a, b)` with `0 < a < 1` and `0 < b ≤ ∞` is admissible (covering `(s, ∞)`). -/
theorem not_isAdmissibleAniso_of_lt_one_left {a b : ℝ≥0∞} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (L : ℝ≥0) : ¬ IsAdmissibleAniso 𝕜 a b L := fun hL ↦ by
  have h := hL.le_mul (zalduendoBilinFormLeft 𝕜)
  rw [bilinAnisoENorm_zalduendoBilinFormLeft_eq_top ha ha1 hb] at h
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top).not_ge h

/-- No pair `(a, b)` with `0 < a ≤ ∞` and `0 < b < 1` is admissible (covering `(∞, s)`). -/
theorem not_isAdmissibleAniso_of_lt_one_right {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b < 1) (L : ℝ≥0) : ¬ IsAdmissibleAniso 𝕜 a b L := fun hL ↦ by
  have h := hL.le_mul (zalduendoBilinFormRight 𝕜)
  rw [bilinAnisoENorm_zalduendoBilinFormRight_eq_top ha hb hb1] at h
  exact (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top).not_ge h

/-- When `0 < a < 1` and `0 < b`, `anisoLittlewoodConst 𝕜 a b = ∞`. -/
theorem anisoLittlewoodConst_eq_top_of_lt_one_left {a b : ℝ≥0∞} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) : anisoLittlewoodConst 𝕜 a b = ∞ := by
  rw [anisoLittlewoodConst_def]
  exact iInf_eq_top.2 fun L ↦ by simp [not_isAdmissibleAniso_of_lt_one_left (𝕜 := 𝕜) ha ha1 hb L]

/-- When `0 < a` and `0 < b < 1`, `anisoLittlewoodConst 𝕜 a b = ∞`. -/
theorem anisoLittlewoodConst_eq_top_of_lt_one_right {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b < 1) : anisoLittlewoodConst 𝕜 a b = ∞ := by
  rw [anisoLittlewoodConst_def]
  exact iInf_eq_top.2 fun L ↦ by simp [not_isAdmissibleAniso_of_lt_one_right (𝕜 := 𝕜) ha hb hb1 L]

end ZalduendoTestForms

section WalshTestForms

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The `2^m × 2^m` Walsh–Hadamard bilinear form on `C₀(ℕ, 𝕜)` with matrix entries
`walshSign m k j` for `k, j < 2^m`. -/
noncomputable def walshBilinForm (m : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] StrongDual 𝕜 C₀(ℕ, 𝕜) :=
  mkBilinFinset 𝕜 (2 ^ m) (2 ^ m) (fun k j ↦ ((MeasureTheory.walshSign m k j : ℝ) : 𝕜))

variable {𝕜}

/-- Evaluation formula for `walshBilinForm`. -/
@[simp]
theorem walshBilinForm_apply (m : ℕ) (x y : C₀(ℕ, 𝕜)) :
    walshBilinForm 𝕜 m x y =
      ∑ k ∈ Finset.range (2 ^ m), ∑ j ∈ Finset.range (2 ^ m),
        ((MeasureTheory.walshSign m k j : ℝ) : 𝕜) * x k * y j := by
  rw [walshBilinForm, mkBilinFinset_apply]

/-- Matrix entries of `walshBilinForm 𝕜 m`. -/
theorem walshBilinForm_basisVec (m k j : ℕ) :
    walshBilinForm 𝕜 m (basisVec 𝕜 k) (basisVec 𝕜 j) =
      if k < 2 ^ m ∧ j < 2 ^ m then ((MeasureTheory.walshSign m k j : ℝ) : 𝕜) else 0 := by
  rw [walshBilinForm, mkBilinFinset_basisVec]

private lemma abs_walshSign_eq_one (m k j : ℕ) : |MeasureTheory.walshSign m k j| = 1 := by
  rw [MeasureTheory.walshSign_def, Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow]

/-- Operator norm bound `‖walshBilinForm 𝕜 m‖ ≤ ((2 : ℝ) ^ m) ^ (3 / 2 : ℝ)`. -/
theorem norm_walshBilinForm_le (m : ℕ) :
    ‖walshBilinForm 𝕜 m‖ ≤ ((2 : ℝ) ^ m) ^ (3 / 2 : ℝ) := by
  refine opNorm_bilin_le_of_unitBall _ (by positivity) fun x y hx hy ↦ ?_
  let u : ℕ → 𝕜 := fun k ↦
    ∑ j ∈ Finset.range (2 ^ m), ((MeasureTheory.walshSign m k j : ℝ) : 𝕜) * y j
  have hrewrite : walshBilinForm 𝕜 m x y = ∑ k ∈ Finset.range (2 ^ m), x k * u k := by
    rw [walshBilinForm_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have htri : ‖walshBilinForm 𝕜 m x y‖ ≤ ∑ k ∈ Finset.range (2 ^ m), 1 * ‖u k‖ := by
    rw [hrewrite]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((x.norm_coe_le_norm k).trans hx)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ m)) (fun _ ↦ (1 : ℝ))
    (fun k ↦ ‖u k‖)
  have hsum_sq_u : ∑ k ∈ Finset.range (2 ^ m), ‖u k‖ ^ 2 =
      (2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m), ‖y j‖ ^ 2 := by
    have hterm (k : ℕ) : ‖u k‖ ^ 2 = RCLike.re (u k * starRingEnd 𝕜 (u k)) := by
      rw [RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    simp_rw [hterm, ← map_sum]
    have hprod_sum :
        ∑ k ∈ Finset.range (2 ^ m), u k * starRingEnd 𝕜 (u k) =
          ∑ j ∈ Finset.range (2 ^ m), ∑ j' ∈ Finset.range (2 ^ m),
            ((∑ k ∈ Finset.range (2 ^ m),
              MeasureTheory.walshSign m k j * MeasureTheory.walshSign m k j' : ℝ) : 𝕜) *
              (y j * starRingEnd 𝕜 (y j')) := by
      have hexp (k : ℕ) : u k * starRingEnd 𝕜 (u k) =
          ∑ j ∈ Finset.range (2 ^ m), ∑ j' ∈ Finset.range (2 ^ m),
            ((MeasureTheory.walshSign m k j * MeasureTheory.walshSign m k j' : ℝ) : 𝕜) *
              (y j * starRingEnd 𝕜 (y j')) := by
        dsimp only [u]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [map_mul, RCLike.conj_ofReal, RCLike.ofReal_mul]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [← Finset.sum_mul, ← RCLike.ofReal_sum]
    rw [hprod_sum]
    have hdiag :
        (∑ j ∈ Finset.range (2 ^ m), ∑ j' ∈ Finset.range (2 ^ m),
          ((∑ k ∈ Finset.range (2 ^ m),
            MeasureTheory.walshSign m k j * MeasureTheory.walshSign m k j' : ℝ) : 𝕜) *
            (y j * starRingEnd 𝕜 (y j'))) =
          ∑ j ∈ Finset.range (2 ^ m), (((2 : ℝ) ^ m * ‖y j‖ ^ 2 : ℝ) : 𝕜) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have horth (j' : ℕ) (hj' : j' ∈ Finset.range (2 ^ m)) :
          ((∑ k ∈ Finset.range (2 ^ m),
            MeasureTheory.walshSign m k j * MeasureTheory.walshSign m k j' : ℝ) : 𝕜) *
            (y j * starRingEnd 𝕜 (y j')) =
            if j' = j then ((2 : ℝ) ^ m : 𝕜) * (y j * starRingEnd 𝕜 (y j')) else 0 := by
        rw [MeasureTheory.sum_walshSign_mul_left m j j' (Finset.mem_range.1 hj)
          (Finset.mem_range.1 hj')]
        by_cases heq : j' = j
        · subst heq; simp
        · simp [heq, Ne.symm heq]
      rw [Finset.sum_congr rfl horth, Finset.sum_ite_eq', ite_eq_left hj,
        RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, RCLike.ofReal_mul]
    rw [hdiag, ← RCLike.ofReal_sum, RCLike.ofReal_re, ← Finset.mul_sum]
  have hy_sq : ∑ j ∈ Finset.range (2 ^ m), ‖y j‖ ^ 2 ≤ (2 : ℝ) ^ m := by
    calc ∑ j ∈ Finset.range (2 ^ m), ‖y j‖ ^ 2
        ≤ ∑ _j ∈ Finset.range (2 ^ m), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by
            have h1 : ‖y j‖ ≤ 1 := (y.norm_coe_le_norm j).trans hy
            nlinarith [norm_nonneg (y j)]
      _ = (2 : ℝ) ^ m := by simp
  have hsq_le : ‖walshBilinForm 𝕜 m x y‖ ^ 2 ≤ ((2 : ℝ) ^ m) ^ 3 := by
    calc ‖walshBilinForm 𝕜 m x y‖ ^ 2
        ≤ (∑ k ∈ Finset.range (2 ^ m), 1 * ‖u k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ _k ∈ Finset.range (2 ^ m), (1 : ℝ) ^ 2) * ∑ k ∈ Finset.range (2 ^ m), ‖u k‖ ^ 2 := hcs
      _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * ∑ j ∈ Finset.range (2 ^ m), ‖y j‖ ^ 2) := by
          rw [hsum_sq_u]; simp
      _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by gcongr
      _ = ((2 : ℝ) ^ m) ^ 3 := by ring
  have hpow := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast ‖walshBilinForm 𝕜 m x y‖ 2,
    ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_natCast ((2 : ℝ) ^ m) 3,
    ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
    show ((3 : ℕ) : ℝ) * (1 / 2) = 3 / 2 by norm_num] at hpow
  exact hpow

/-- Exact anisotropic mixed norm of `walshBilinForm 𝕜 m`:
`bilinAnisoENorm a b (walshBilinForm 𝕜 m) = (2 : ℝ≥0∞) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal))`
for all `0 < a` and `0 < b`. -/
theorem bilinAnisoENorm_walshBilinForm {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    bilinAnisoENorm a b (walshBilinForm 𝕜 m) =
      (2 : ℝ≥0∞) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal)) := by
  have hen (k j : ℕ) : ‖((MeasureTheory.walshSign m k j : ℝ) : 𝕜)‖ₑ = 1 := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_walshSign_eq_one, ENNReal.ofReal_one]
  rw [walshBilinForm, bilinAnisoENorm_mkBilinFinset ha hb]
  have hne : (Finset.range (2 ^ m)).Nonempty :=
    Finset.nonempty_range_iff.2 (Nat.two_pow_pos m).ne'
  have hrow (k : ℕ) :
      seqFinsetENorm a (Finset.range (2 ^ m))
        (fun j ↦ ‖((MeasureTheory.walshSign m k j : ℝ) : 𝕜)‖ₑ) =
        (2 : ℝ≥0∞) ^ ((m : ℝ) * a⁻¹.toReal) := by
    simp_rw [hen]
    rcases eq_or_ne a ∞ with rfl | ha_top
    · simp [Finset.sup_const hne]
    · have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
      rw [seqFinsetENorm_of_ne_top ha_top, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.one_rpow, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        ← ENNReal.rpow_natCast (2 : ℝ≥0∞) m, ← ENNReal.rpow_mul, ENNReal.toReal_inv, one_div]
  simp_rw [hrow]
  rcases eq_or_ne b ∞ with rfl | hb_top
  · simp [Finset.sup_const hne]
  · have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
    rw [seqFinsetENorm_of_ne_top hb_top, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hb_pos.le),
      ← ENNReal.rpow_natCast (2 : ℝ≥0∞) m, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_one_div_cancel hb_pos.ne', ENNReal.rpow_one,
      ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_inv,
      ENNReal.toReal_inv, one_div, ← mul_add, add_comm]

/-- Necessary condition `(a) ⇒ (b)` in the anisotropic Littlewood `4/3` inequality:
every admissible pair `(a, b)` (`0 < a, b ≤ ∞`) satisfies `1 ≤ a`, `1 ≤ b`, and
`a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2`. -/
theorem inv_add_inv_le_three_halves_of_isAdmissibleAniso {a b : ℝ≥0∞} {L : ℝ≥0}
    (ha : 0 < a) (hb : 0 < b) (hL : IsAdmissibleAniso 𝕜 a b L) :
    1 ≤ a ∧ 1 ≤ b ∧ a⁻¹.toReal + b⁻¹.toReal ≤ 3 / 2 := by
  have ha1 : 1 ≤ a := not_lt.1 fun h ↦ not_isAdmissibleAniso_of_lt_one_left (𝕜 := 𝕜) ha h hb L hL
  have hb1 : 1 ≤ b := not_lt.1 fun h ↦ not_isAdmissibleAniso_of_lt_one_right (𝕜 := 𝕜) ha hb h L hL
  refine ⟨ha1, hb1, ?_⟩
  by_contra hgt
  push Not at hgt
  set δ : ℝ := a⁻¹.toReal + b⁻¹.toReal - 3 / 2
  have hδ : 0 < δ := sub_pos.2 hgt
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / δ)
  obtain ⟨n, hn⟩ := exists_nat_gt (L : ℝ)
  let m : ℕ := n * k
  have hm_δ : (n : ℝ) ≤ (m : ℝ) * δ := by
    have hk' : 1 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ).1 hk
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * ((k : ℝ) * δ) := mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)
      _ = (m : ℝ) * δ := by simp only [m, Nat.cast_mul]; ring
  have hwalsh := hL.le_mul (walshBilinForm 𝕜 m)
  have hnorm_en : ‖walshBilinForm 𝕜 m‖ₑ ≤ (2 : ℝ≥0∞) ^ ((m : ℝ) * (3 / 2 : ℝ)) := by
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖walshBilinForm 𝕜 m‖
        ≤ ENNReal.ofReal (((2 : ℝ) ^ m) ^ (3 / 2 : ℝ)) :=
          ENNReal.ofReal_le_ofReal (norm_walshBilinForm_le m)
      _ = (2 : ℝ≥0∞) ^ ((m : ℝ) * (3 / 2 : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
            ← ENNReal.ofReal_rpow_of_pos zero_lt_two]
          simp
  have hle_enn : (2 : ℝ≥0∞) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal)) ≤
      (L : ℝ≥0∞) * (2 : ℝ≥0∞) ^ ((m : ℝ) * (3 / 2 : ℝ)) := by
    rw [← bilinAnisoENorm_walshBilinForm (𝕜 := 𝕜) ha hb m]
    exact hwalsh.trans (mul_le_mul_of_nonneg_left hnorm_en bot_le)
  have hle_real : (2 : ℝ) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal)) ≤
      (L : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ)) := by
    have hrhs_top : (L : ℝ≥0∞) * (2 : ℝ≥0∞) ^ ((m : ℝ) * (3 / 2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        ENNReal.ofNat_ne_top)
    have hto := ENNReal.toReal_mono hrhs_top hle_enn
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofNat] using hto
  have hlt_pow : (L : ℝ) < (2 : ℝ) ^ ((m : ℝ) * δ) := by
    have hnat : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    calc (L : ℝ) < (n : ℝ) := hn
      _ < (2 : ℝ) ^ n := hnat
      _ = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * δ) := Real.rpow_le_rpow_of_exponent_le one_le_two hm_δ
  have hlt_real : (L : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ)) <
      (2 : ℝ) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal)) := by
    have hpos : 0 < (2 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    calc (L : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ))
        < (2 : ℝ) ^ ((m : ℝ) * δ) * (2 : ℝ) ^ ((m : ℝ) * (3 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_right hlt_pow hpos
      _ = (2 : ℝ) ^ ((m : ℝ) * (a⁻¹.toReal + b⁻¹.toReal)) := by
          rw [← Real.rpow_add zero_lt_two]; congr 1; dsimp [δ]; ring
  linarith

end WalshTestForms

end Papers.arxiv_2407_06804

end
