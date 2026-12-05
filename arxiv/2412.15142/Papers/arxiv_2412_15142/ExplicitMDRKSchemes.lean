module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.ExplicitMDRK
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimal 3-Stage 5th-Order SD-MDRK Schemes and TVD Counterexample (`\eqref{3s5p}`)

Formalization of the optimal 3-stage 5th-order explicit second-derivative SSP family
(`\eqref{3s5p}`) and the non-SSP 3rd-order total-variation counterexample (`\eqref{bad2s3p}`)
from Section 3.1 of `arXiv:2412.15142v1`
under standard Lean axioms.

## Main declarations

- Optimal 3-stage 5th-order explicit SD-SSP family (`\eqref{3s5p}`): `method3s5pFamily`,
  `method3s5pA21`, `method3s5pQuartic`, `method3s5pFamily_isExplicit`,
  `method3s5pFamily_isOrderFive`, `method3s5pFamily_hasBSeriesOrder_five`, `method3s5p_ssp_exists`.
- Non-SSP 2-stage 3rd-order explicit counterexample (`\eqref{bad2s3p}`): `bad2s3p`,
  `bad2s3p_isExplicit`, `bad2s3p_isOrderThree`, `bad2s3p_not_thmSD`, `bad2s3p_tv_increase`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`, Section 3.1):
  - `\eqref{3s5p}`: 3-stage 5th-order explicit SD-SSP family breaking the classical fourth-order
    SSP Runge–Kutta barrier (`explicit_ssp_rk_order_le_four`), with optimal threshold
    `r_opt ∈ (0.6746, 0.6747)` at `K = 1 / √2`.
  - `\eqref{bad2s3p}`: non-SSP 2-stage 3rd-order method failing Theorem 1
    (`isSDSSPMethod`) and strictly increasing `NumericalAnalysis.periodicTotalVariation` for all
    `dt ∈ (0, 1 / 4]`.

## Formalization Notes

None for `\eqref{3s5p}` or `\eqref{bad2s3p}` (see `ExplicitMDRK.lean` and `OrderConditions.lean`
for Section 3.1 `\eqref{TSmethod}`, `\eqref{2s3p}`, and Appendix A errata).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

section Method3s5p

/-- One-parameter 3-stage 2-derivative 5th-order explicit MDRK family parameterized by `a₂₁`. -/
noncomputable def method3s5pFamily (a21 : ℝ) : MDRKMethod 3 :=
  let adot21 := a21 ^ 2 / 2
  let a31 := (3 / 5 - a21) / (1 - 2 * a21)
  let adot32 := ((3 / 5 - a21) ^ 2 / (a21 * (1 - 2 * a21) ^ 3) -
    (3 / 5 - a21) / (1 - 2 * a21) ^ 2) / 10
  let adot31 := (3 / 5 - a21) ^ 2 / (2 * (1 - 2 * a21) ^ 2) - adot32
  let bdot2 := (2 * a31 - 1) / (12 * a21 * (a31 - a21))
  let bdot3 := (1 - 2 * a21) / (12 * a31 * (a31 - a21))
  let bdot1 := 1 / 2 - bdot2 - bdot3
  { A := !![0, 0, 0; a21, 0, 0; a31, 0, 0]
    Adot := !![0, 0, 0; adot21, 0, 0; adot31, adot32, 0]
    b := ![1, 0, 0]
    bdot := ![bdot1, bdot2, bdot3] }

/-- Optimal `a₂₁(K, r)` rational function for the 3-stage 5th-order SD-SSP family. -/
noncomputable def method3s5pA21 (K r : ℝ) : ℝ :=
  (K ^ 6 / r ^ 6) * (-(2 / K ^ 4) * r ^ 5 + (10 / K ^ 4) * r ^ 4 +
    (40 / K ^ 2) * r ^ 3 - (120 / K ^ 2) * r ^ 2 - 240 * r + 240)

/-- Quartic optimality polynomial in `a₂₁(K, r)` for the 3-stage 5th-order SD-SSP family. -/
noncomputable def method3s5pQuartic (K r : ℝ) : ℝ :=
  let a := method3s5pA21 K r
  10 * r ^ 2 * a ^ 4 - (100 * K ^ 2 + 10 * r ^ 2) * a ^ 3 +
    (130 * K ^ 2 + 3 * r ^ 2) * a ^ 2 - 50 * K ^ 2 * a + 6 * K ^ 2

/-- Every `method3s5pFamily a21` is explicit. -/
theorem method3s5pFamily_isExplicit (a21 : ℝ) : (method3s5pFamily a21).IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> simp [method3s5pFamily]

/-- Every member of `method3s5pFamily a21` (`a21 ≠ 0, 1/2, 3/5`) satisfies all 17 fifth-order
two-derivative B-series conditions (`IsOrderFive` and `HasBSeriesOrder 5`). -/
theorem method3s5pFamily_isOrderFive {a21 : ℝ} (ha0 : a21 ≠ 0) (ha12 : a21 ≠ 1 / 2)
    (ha35 : a21 ≠ 3 / 5) :
    (method3s5pFamily a21).IsOrderFive ∧ (method3s5pFamily a21).HasBSeriesOrder 5 := by
  have h12 : 1 - 2 * a21 ≠ 0 := fun h ↦ ha12 (by linarith)
  have h35 : 3 / 5 - a21 ≠ 0 := fun h ↦ ha35 (by linarith)
  let M := method3s5pFamily a21
  let a31 := (3 / 5 - a21) / (1 - 2 * a21)
  let adot32 := ((3 / 5 - a21) ^ 2 / (a21 * (1 - 2 * a21) ^ 3) -
    (3 / 5 - a21) / (1 - 2 * a21) ^ 2) / 10
  have h35_eq : 3 / 5 - a21 = a31 * (1 - 2 * a21) := (div_mul_cancel₀ _ h12).symm
  have ha31_rel : a21 + a31 - 2 * a21 * a31 = 3 / 5 := by linarith [h35_eq]
  have ha31_ne : a31 ≠ 0 := div_ne_zero h35 h12
  have hdiff_ne : a31 - a21 ≠ 0 := fun h ↦ by
    have h2 : a21 + a21 - 2 * a21 * a21 = 3 / 5 := (sub_eq_zero.mp h) ▸ ha31_rel
    nlinarith [sq_nonneg (a21 - 1 / 2)]
  have hA_zero : ∀ v : Fin 3 → ℝ, v 0 = 0 → M.A *ᵥ v = 0 := fun v hv0 ↦ by
    ext i; fin_cases i <;> simp [M, method3s5pFamily, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hv0]
  have hc : M.c = ![0, a21, a31] := by
    ext i; fin_cases i <;> simp [M, method3s5pFamily, MDRKMethod.c_apply, Fin.sum_univ_three, a31]
  have hcd : M.cdot = ![0, a21 ^ 2 / 2, a31 ^ 2 / 2] := by
    ext i; rw [MDRKMethod.cdot_apply, Fin.sum_univ_three]; fin_cases i
    · simp [M, method3s5pFamily]
    · simp [M, method3s5pFamily]
    · change (3 / 5 - a21) ^ 2 / (2 * (1 - 2 * a21) ^ 2) - adot32 + adot32 + 0 = a31 ^ 2 / 2
      rw [sub_add_cancel, add_zero, h35_eq]
      exact (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 h12)) (by norm_num)).mpr
        (by ring)
  have hAc : M.A *ᵥ M.c = 0 := hA_zero _ (by rw [hc]; rfl)
  have hAcd : M.A *ᵥ M.cdot = 0 := hA_zero _ (by rw [hcd]; rfl)
  have hAc2 : M.A *ᵥ (M.c ^ 2) = 0 := hA_zero _ (by rw [hc]; norm_num)
  have hAc3 : M.A *ᵥ (M.c ^ 3) = 0 := hA_zero _ (by rw [hc]; norm_num)
  have hAccd : M.A *ᵥ (M.c * M.cdot) = 0 := hA_zero _ (by rw [hc, hcd]; norm_num)
  have hAdotc : M.Adot *ᵥ M.c = ![0, 0, adot32 * a21] := by
    ext i; rw [hc]; fin_cases i <;>
      simp [M, method3s5pFamily, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adot32]
  have hAdotc2 : M.Adot *ᵥ (M.c ^ 2) = ![0, 0, adot32 * a21 ^ 2] := by
    ext i; rw [hc]; fin_cases i <;>
      simp [M, method3s5pFamily, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adot32]
  have hAdotcd : M.Adot *ᵥ M.cdot = ![0, 0, adot32 * (a21 ^ 2 / 2)] := by
    ext i; rw [hcd]; fin_cases i <;>
      simp [M, method3s5pFamily, Matrix.mulVec, dotProduct, Fin.sum_univ_three, adot32]
  have hAAdotc : M.A *ᵥ (M.Adot *ᵥ M.c) = 0 := hA_zero _ (by rw [hAdotc]; rfl)
  have hb_dot : ∀ v : Fin 3 → ℝ, M.b ⬝ᵥ v = v 0 := fun v ↦ by
    simp [M, method3s5pFamily, dotProduct, Fin.sum_univ_three]
  have hD_ne : 12 * (a31 - a21) ≠ 0 := mul_ne_zero (by norm_num) hdiff_ne
  have hb1_mul : M.bdot 1 * a21 = (2 * a31 - 1) / (12 * (a31 - a21)) := by
    change (2 * a31 - 1) / (12 * a21 * (a31 - a21)) * a21 = _; rw [div_mul_eq_mul_div]
    exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ha0) hdiff_ne) hD_ne).mpr
      (by ring)
  have hb2_mul : M.bdot 2 * a31 = (1 - 2 * a21) / (12 * (a31 - a21)) := by
    change (1 - 2 * a21) / (12 * a31 * (a31 - a21)) * a31 = _; rw [div_mul_eq_mul_div]
    exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) ha31_ne) hdiff_ne) hD_ne).mpr
      (by ring)
  have hadot32_eq : adot32 = a31 * (a31 - a21) / (10 * a21 * (1 - 2 * a21)) := by
    dsimp [adot32]; rw [h35_eq]
    have hden1 : a21 * (1 - 2 * a21) ^ 3 ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 3 h12)
    have hden2 : (1 - 2 * a21) ^ 2 ≠ 0 := pow_ne_zero 2 h12
    have hsub : (a31 * (1 - 2 * a21)) ^ 2 / (a21 * (1 - 2 * a21) ^ 3) -
        a31 * (1 - 2 * a21) / (1 - 2 * a21) ^ 2 = a31 * (a31 - a21) / (a21 * (1 - 2 * a21)) := by
      rw [div_sub_div _ _ hden1 hden2]
      exact (div_eq_div_iff (mul_ne_zero hden1 hden2) (mul_ne_zero ha0 h12)).mpr (by ring)
    rw [hsub, div_div]
    exact (div_eq_div_iff (mul_ne_zero (mul_ne_zero ha0 h12) (by norm_num))
      (mul_ne_zero (mul_ne_zero (by norm_num) ha0) h12)).mpr (by ring)
  have hbd0_sum : M.bdot ⬝ᵥ 1 = 1 / 2 := by
    simp [M, method3s5pFamily, dotProduct, Fin.sum_univ_three]; ring
  have hbd_v : ∀ x y : ℝ, M.bdot ⬝ᵥ ![0, x, y] = M.bdot 1 * x + M.bdot 2 * y := fun x y ↦ by
    simp [dotProduct, Fin.sum_univ_three]
  have hbd_c : M.bdot ⬝ᵥ M.c = 1 / 6 := by
    rw [hc, hbd_v, hb1_mul, hb2_mul, ← add_div]
    exact (div_eq_div_iff hD_ne (by norm_num)).mpr (by ring)
  have hbd_c2 : M.bdot ⬝ᵥ (M.c ^ 2) = 1 / 12 := by
    rw [hc, show (![0, a21, a31] : Fin 3 → ℝ) ^ 2 = ![0, a21 ^ 2, a31 ^ 2] by
      ext i; fin_cases i <;> simp, hbd_v,
      show M.bdot 1 * a21 ^ 2 + M.bdot 2 * a31 ^ 2 =
        (M.bdot 1 * a21) * a21 + (M.bdot 2 * a31) * a31 by ring,
      hb1_mul, hb2_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    exact (div_eq_div_iff hD_ne (by norm_num)).mpr (by ring)
  have hbd_cd : M.bdot ⬝ᵥ M.cdot = 1 / 24 := by
    rw [hcd, hbd_v]; have := hbd_c2
    rw [hc, show (![0, a21, a31] : Fin 3 → ℝ) ^ 2 = ![0, a21 ^ 2, a31 ^ 2] by
      ext i; fin_cases i <;> simp, hbd_v] at this; linarith
  have hbd_c3 : M.bdot ⬝ᵥ (M.c ^ 3) = 1 / 20 := by
    rw [hc, show (![0, a21, a31] : Fin 3 → ℝ) ^ 3 = ![0, a21 ^ 3, a31 ^ 3] by
      ext i; fin_cases i <;> simp, hbd_v,
      show M.bdot 1 * a21 ^ 3 + M.bdot 2 * a31 ^ 3 =
        (M.bdot 1 * a21) * a21 ^ 2 + (M.bdot 2 * a31) * a31 ^ 2 by ring,
      hb1_mul, hb2_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    refine (div_eq_div_iff hD_ne (by norm_num)).mpr ?_
    calc ((2 * a31 - 1) * a21 ^ 2 + (1 - 2 * a21) * a31 ^ 2) * 20
        = (a31 - a21) * (a21 + a31 - 2 * a21 * a31) * 20 := by ring
      _ = 1 * (12 * (a31 - a21)) := by rw [ha31_rel]; ring
  have hbd_ccd : M.bdot ⬝ᵥ (M.c * M.cdot) = 1 / 40 := by
    rw [hc, hcd, show (![0, a21, a31] : Fin 3 → ℝ) * ![0, a21 ^ 2 / 2, a31 ^ 2 / 2] =
      ![0, a21 ^ 3 / 2, a31 ^ 3 / 2] by ext i; fin_cases i <;> simp <;> ring, hbd_v]
    have := hbd_c3; rw [hc, show (![0, a21, a31] : Fin 3 → ℝ) ^ 3 = ![0, a21 ^ 3, a31 ^ 3] by
      ext i; fin_cases i <;> simp, hbd_v] at this; linarith
  have hbd_adc : M.bdot ⬝ᵥ (M.Adot *ᵥ M.c) = 1 / 120 := by
    rw [hAdotc, hbd_v, mul_zero, zero_add]
    have hadot_mul : adot32 * a21 = (a31 * (a31 - a21) * a21) / (10 * a21 * (1 - 2 * a21)) := by
      rw [hadot32_eq, div_mul_eq_mul_div]
    change (1 - 2 * a21) / (12 * a31 * (a31 - a21)) * (adot32 * a21) = 1 / 120
    rw [hadot_mul, div_mul_div_comm]
    exact (div_eq_div_iff
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha31_ne) hdiff_ne)
        (mul_ne_zero (mul_ne_zero (by norm_num) ha0) h12)) (by norm_num)).mpr (by ring)
  have h1 : M.IsOrderOne := by rw [MDRKMethod.isOrderOne_iff, hb_dot]; rfl
  have h2 : M.IsOrderTwo := by
    rw [MDRKMethod.isOrderTwo_iff, hb_dot, hbd0_sum]; exact ⟨h1, by rw [hc]; norm_num⟩
  have h3 : M.IsOrderThree := by
    rw [MDRKMethod.isOrderThree_iff]
    exact ⟨h2, by rw [hb_dot, hbd_c, hc]; norm_num,
      by rw [hAc, hb_dot, hb_dot, hbd_c, hcd]; norm_num⟩
  have h4 : M.IsOrderFour := by
    rw [MDRKMethod.isOrderFour_iff, hAc, hAcd, hAc2, hAdotc, hbd_c2, hbd_cd]
    simp only [h3, hb_dot, hc, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Pi.mul_apply,
      Pi.pow_apply, Pi.zero_apply, Matrix.cons_val_zero]; norm_num
  have h5 : M.IsOrderFive := by
    rw [MDRKMethod.isOrderFive_iff, MDRKMethod.trueOrderFiveTree4_def, hAc, hAcd, hAc2, hAc3,
      hAccd, hAAdotc, hbd_c3, hbd_ccd, hbd_adc, hAdotc, hAdotc2, hAdotcd]
    simp only [h4, hb_dot, hc, hcd, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Pi.mul_apply,
      Pi.pow_apply, Pi.zero_apply, Matrix.cons_val_zero]; norm_num
  exact ⟨h5, (MDRKMethod.hasBSeriesOrder_five_iff M).mpr h5⟩

/-- Every member of `method3s5pFamily a21` (`a21 ≠ 0, 1/2, 3/5`) has B-series order 5. -/
theorem method3s5pFamily_hasBSeriesOrder_five {a21 : ℝ} (ha0 : a21 ≠ 0) (ha12 : a21 ≠ 1 / 2)
    (ha35 : a21 ≠ 3 / 5) : (method3s5pFamily a21).HasBSeriesOrder 5 :=
  (method3s5pFamily_isOrderFive ha0 ha12 ha35).2

/-- Fifth-order SD-SSP existence: explicit two-derivative methods break the classical fourth-order
SSP RK barrier (`explicit_ssp_rk_order_le_four`). At `K = 1 / √2` and `r = 3373 / 5000` (`0.6746`),
`method3s5pFamily (method3s5pA21 K r)` is explicit, fifth-order (`IsOrderFive` and
`HasBSeriesOrder 5`), and satisfies `isSDSSPMethod`; moreover, `method3s5pQuartic (1 / √2)` has an
exact root `r_opt ∈ (0.6746, 0.6747)`. -/
theorem method3s5p_ssp_exists :
    let K := 1 / Real.sqrt 2
    let r : ℝ := 3373 / 5000
    let M := method3s5pFamily (method3s5pA21 K r)
    M.IsExplicit ∧ M.IsOrderFive ∧ M.HasBSeriesOrder 5 ∧ isSDSSPMethod M r K ∧
      (∃ r_opt ∈ Set.Ioo (0.6746 : ℝ) 0.6747, method3s5pQuartic K r_opt = 0) := by
  intro K r M
  have hr_pos : 0 < r := by norm_num
  have hK_pos : 0 < K := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hK2 : K ^ 2 = 1 / 2 := by dsimp [K]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hK4 : K ^ 4 = 1 / 4 := by rw [show K ^ 4 = (K ^ 2) ^ 2 by ring, hK2]; norm_num
  have hK6 : K ^ 6 = 1 / 8 := by rw [show K ^ 6 = (K ^ 2) ^ 3 by ring, hK2]; norm_num
  have ha_val : method3s5pA21 K r =
      1175794612453384535000 / 1472644931982899117689 := by
    dsimp [method3s5pA21, r]; rw [hK2, hK4, hK6]; norm_num
  have hOrd5 : M.IsOrderFive ∧ M.HasBSeriesOrder 5 := by
    dsimp [M]
    exact method3s5pFamily_isOrderFive (by rw [ha_val]; norm_num)
      (by rw [ha_val]; norm_num) (by rw [ha_val]; norm_num)
  have hSSP : isSDSSPMethod M r K := by
    refine isSDSSPMethod_three_of M (method3s5pFamily_isExplicit _) hr_pos hK_pos
      (by simp [M, method3s5pFamily]) (by simp [M, method3s5pFamily])
      (by simp [M, method3s5pFamily]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      (dsimp [M, method3s5pFamily]; rw [ha_val]; dsimp only [r]
       try rw [hK2]
       norm_num)
  refine ⟨method3s5pFamily_isExplicit _, hOrd5.1, hOrd5.2, hSSP, ?_⟩
  let f : ℝ → ℝ := fun x ↦
    let a := ((1 / 8 : ℝ) / x ^ 6) * (-8 * x ^ 5 + 40 * x ^ 4 + 80 * x ^ 3 -
      240 * x ^ 2 - 240 * x + 240)
    10 * x ^ 2 * a ^ 4 - (50 + 10 * x ^ 2) * a ^ 3 + (65 + 3 * x ^ 2) * a ^ 2 - 25 * a + 3
  have hf_eq : ∀ x : ℝ, method3s5pQuartic K x = f x := fun x ↦ by
    dsimp [method3s5pQuartic, method3s5pA21, f]; rw [hK2, hK4, hK6]; ring
  have hf_cont : ContinuousOn f (Set.Icc 0.6746 0.6747) := by
    dsimp [f]
    refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_) ?_)
      continuousOn_const
    all_goals fun_prop (disch := intro x hx; have := hx.1; positivity)
  have hf_lo : f 0.6746 < 0 := by dsimp [f]; norm_num
  have hf_hi : 0 < f 0.6747 := by dsimp [f]; norm_num
  obtain ⟨r_opt, hr_mem, hr_zero⟩ := intermediate_value_Icc (by norm_num : (0.6746 : ℝ) ≤ 0.6747)
    hf_cont ⟨hf_lo.le, hf_hi.le⟩
  exact ⟨r_opt, ⟨lt_of_le_of_ne hr_mem.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hr_mem.2 (fun h ↦ by subst h; linarith)⟩, by rw [hf_eq, hr_zero]⟩

end Method3s5p

section Bad2s3p

/-- Non-SSP 2-stage 3rd-order explicit method. -/
noncomputable def bad2s3p : MDRKMethod 2 where
  A := !![0, 0; -1, 0]
  Adot := !![0, 0; 1 / 2, 0]
  b := ![-1 / 3, 4 / 3]
  bdot := ![4 / 3, 1 / 2]

lemma bad2s3p_def :
    bad2s3p =
      ⟨!![0, 0; -1, 0], !![0, 0; 1 / 2, 0], ![-1 / 3, 4 / 3], ![4 / 3, 1 / 2]⟩ := by rfl

/-- `bad2s3p` is explicit. -/
theorem bad2s3p_isExplicit : bad2s3p.IsExplicit :=
  MDRKMethod.isExplicit_iff.mpr fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> exact ⟨rfl, rfl⟩

/-- `bad2s3p` has classical and B-series order 3. -/
theorem bad2s3p_isOrderThree : bad2s3p.IsOrderThree ∧ bad2s3p.HasBSeriesOrder 3 := by
  have ho : bad2s3p.IsOrderThree := by
    simp [MDRKMethod.isOrderThree_iff, MDRKMethod.isOrderTwo_iff, MDRKMethod.isOrderOne_iff,
      bad2s3p, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; norm_num
  exact ⟨ho, (MDRKMethod.hasBSeriesOrder_three_iff bad2s3p).mpr ho⟩

/-- `bad2s3p` violates `isSDSSPMethod` for every `r > 0` and `K : ℝ` (`P_{1,0} = -r < 0`). -/
theorem bad2s3p_not_thmSD {r K : ℝ} (hr : 0 < r) : ¬ isSDSSPMethod bad2s3p r K := by
  intro h
  have hP10 := ((isSDSSPMethod_two_iff bad2s3p bad2s3p_isExplicit r K).mp h).2.2.2.2.1
  dsimp [bad2s3p] at hP10; linarith

private lemma bad2s3p_scalar_pos {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 4) :
    (2 : ℝ) < 2 + 16 / 3 * dt ^ 2 - 2 / 3 * dt ^ 3 - 2 * dt ^ 4 := by
  have hpos_coef : 0 < 16 / 3 - 2 / 3 * dt - 2 * dt ^ 2 := by nlinarith
  nlinarith [mul_pos (sq_pos_of_pos hdt0) hpos_coef]

private lemma bad2s3p_tv_poly {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 4)
    (w : Fin 6 → ℝ) (y0 y1 y2 y3 y4 y5 : ℝ)
    (hy0 : y0 = -dt + dt ^ 2 / 2) (hy1 : y1 = 1 - dt ^ 2 / 2) (hy2 : y2 = 1)
    (hy3 : y3 = 1 + dt - dt ^ 2 / 2) (hy4 : y4 = dt ^ 2 / 2) (hy5 : y5 = 0)
    (hw0 : w 0 = -dt / 3 + 4 / 3 * dt * (y1 - y0) + 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y1 - 2 * y0 + y5))
    (hw1 : w 1 = 1 + 4 / 3 * dt * (y2 - y1) - 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y2 - 2 * y1 + y0))
    (hw2 : w 2 = 1 + 4 / 3 * dt * (y3 - y2) + 1 / 2 * dt ^ 2 * (y3 - 2 * y2 + y1))
    (hw3 : w 3 = 1 + dt / 3 + 4 / 3 * dt * (y4 - y3) - 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y4 - 2 * y3 + y2))
    (hw4 : w 4 = 4 / 3 * dt * (y5 - y4) + 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y5 - 2 * y4 + y3))
    (hw5 : w 5 = 4 / 3 * dt * (y0 - y5) + 1 / 2 * dt ^ 2 * (y0 - 2 * y5 + y4)) :
    (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) w =
        2 + 16 / 3 * dt ^ 2 - 2 / 3 * dt ^ 3 - 2 * dt ^ 4 ∧
      (2 : ℝ) < (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) w := by
  have hnext : ∀ j : Fin 6, NumericalAnalysis.periodicNext j = j + 1 := fun j ↦ by
    ext; rw [NumericalAnalysis.periodicNext_val, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hfin : ((0 : Fin 6) + 1) = 1 ∧ ((1 : Fin 6) + 1) = 2 ∧ ((2 : Fin 6) + 1) = 3 ∧
      ((3 : Fin 6) + 1) = 4 ∧ ((4 : Fin 6) + 1) = 5 ∧ ((5 : Fin 6) + 1) = 0 := by decide
  rcases hfin with ⟨ha0, ha1, ha2, ha3, ha4, ha5⟩
  have hp0 : 0 ≤ 1 - dt - 5 * dt ^ 2 + 1 / 2 * dt ^ 3 + 3 / 2 * dt ^ 4 := by
    nlinarith [sq_nonneg dt, pow_pos hdt0 3, pow_pos hdt0 4]
  have hp1 : 0 ≤ 19 / 6 * dt ^ 2 - 1 / 3 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    have : 0 ≤ 19 / 6 - 1 / 3 * dt - 5 / 4 * dt ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg dt) this]
  have hp2 : 0 ≤ dt + 9 / 2 * dt ^ 2 - 1 / 2 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    have : 0 ≤ 9 / 2 - 1 / 2 * dt - 5 / 4 * dt ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg dt) this]
  have habs0 : |w (0 + 1) - w 0| = 1 - dt - 5 * dt ^ 2 + 1 / 2 * dt ^ 3 + 3 / 2 * dt ^ 4 := by
    rw [ha0, show w 1 - w 0 = 1 - dt - 5 * dt ^ 2 + 1 / 2 * dt ^ 3 + 3 / 2 * dt ^ 4 by
      rw [hw1, hw0, hy0, hy1, hy2, hy5]; ring, abs_of_nonneg hp0]
  have habs1 : |w (1 + 1) - w 1| = 19 / 6 * dt ^ 2 - 1 / 3 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    rw [ha1, show w 2 - w 1 = 19 / 6 * dt ^ 2 - 1 / 3 * dt ^ 3 - 5 / 4 * dt ^ 4 by
      rw [hw2, hw1, hy0, hy1, hy2, hy3]; ring, abs_of_nonneg hp1]
  have habs2 : |w (2 + 1) - w 2| = dt + 9 / 2 * dt ^ 2 - 1 / 2 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    rw [ha2, show w 3 - w 2 = -(dt + 9 / 2 * dt ^ 2 - 1 / 2 * dt ^ 3 - 5 / 4 * dt ^ 4) by
      rw [hw3, hw2, hy1, hy2, hy3, hy4]; ring, abs_neg, abs_of_nonneg hp2]
  have habs3 : |w (3 + 1) - w 3| = 1 - dt - 5 * dt ^ 2 + 1 / 2 * dt ^ 3 + 3 / 2 * dt ^ 4 := by
    rw [ha3, show w 4 - w 3 = -(1 - dt - 5 * dt ^ 2 + 1 / 2 * dt ^ 3 + 3 / 2 * dt ^ 4) by
      rw [hw4, hw3, hy2, hy3, hy4, hy5]; ring, abs_neg, abs_of_nonneg hp0]
  have habs4 : |w (4 + 1) - w 4| = 19 / 6 * dt ^ 2 - 1 / 3 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    rw [ha4, show w 5 - w 4 = -(19 / 6 * dt ^ 2 - 1 / 3 * dt ^ 3 - 5 / 4 * dt ^ 4) by
      rw [hw5, hw4, hy0, hy3, hy4, hy5]; ring, abs_neg, abs_of_nonneg hp1]
  have habs5 : |w (5 + 1) - w 5| = dt + 9 / 2 * dt ^ 2 - 1 / 2 * dt ^ 3 - 5 / 4 * dt ^ 4 := by
    rw [ha5, show w 0 - w 5 = dt + 9 / 2 * dt ^ 2 - 1 / 2 * dt ^ 3 - 5 / 4 * dt ^ 4 by
      rw [hw0, hw5, hy0, hy1, hy4, hy5]; ring, abs_of_nonneg hp2]
  have htv1 : (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) w =
      2 + 16 / 3 * dt ^ 2 - 2 / 3 * dt ^ 3 - 2 * dt ^ 4 := by
    rw [NumericalAnalysis.periodicTotalVariation_apply]
    simp_rw [hnext]
    rw [Fin.sum_univ_six, habs0, habs1, habs2, habs3, habs4, habs5]; ring
  exact ⟨htv1, htv1 ▸ bad2s3p_scalar_pos hdt0 hdt1⟩

/-- Total-variation increase for arbitrarily small positive time steps: on periodic `Fin 6` step
initial data `u₀ = ![0, 1, 1, 1, 0, 0]` with `dx = 1` (where `upwindFirstDeriv 6 1` and
`centeredSecondDeriv 6 1` satisfy `SatisfiesForwardEuler` and `SatisfiesSecondDerivative`),
`bad2s3p` strictly increases periodic total variation
(`periodicTotalVariation u₁ = 2 + 16/3 dt^2 - 2/3 dt^3 - 2 dt^4 > 2 = periodicTotalVariation u₀`)
for `dt ∈ (0, 1 / 4]`. -/
theorem bad2s3p_tv_increase {dt : ℝ} (hdt0 : 0 < dt) (hdt1 : dt ≤ 1 / 4) :
    let u0 : Fin 6 → ℝ := ![0, 1, 1, 1, 0, 0]
    let u1 := bad2s3p.explicitStep (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0
    (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) u1 =
        2 + 16 / 3 * dt ^ 2 - 2 / 3 * dt ^ 3 - 2 * dt ^ 4 ∧
      (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) u0 <
        (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) u1 := by
  intro u0 u1
  have hnext : ∀ j : Fin 6, NumericalAnalysis.periodicNext j = j + 1 := fun j ↦ by
    ext; rw [NumericalAnalysis.periodicNext_val, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hu0_vals : u0 0 = 0 ∧ u0 1 = 1 ∧ u0 2 = 1 ∧ u0 3 = 1 ∧ u0 4 = 0 ∧ u0 5 = 0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hfin : ((0 : Fin 6) + 1) = 1 ∧ ((1 : Fin 6) + 1) = 2 ∧ ((2 : Fin 6) + 1) = 3 ∧
      ((3 : Fin 6) + 1) = 4 ∧ ((4 : Fin 6) + 1) = 5 ∧ ((5 : Fin 6) + 1) = 0 ∧
      ((0 : Fin 6) - 1) = 5 ∧ ((1 : Fin 6) - 1) = 0 ∧ ((2 : Fin 6) - 1) = 1 ∧
      ((3 : Fin 6) - 1) = 2 ∧ ((4 : Fin 6) - 1) = 3 ∧ ((5 : Fin 6) - 1) = 4 := by decide
  rcases hu0_vals with ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
  rcases hfin with ⟨ha0, ha1, ha2, ha3, ha4, ha5, hs0, hs1, hs2, hs3, hs4, hs5⟩
  have htv0 : (NumericalAnalysis.periodicTotalVariation : (Fin 6 → ℝ) → ℝ) u0 = 2 := by
    rw [NumericalAnalysis.periodicTotalVariation_apply]
    simp_rw [hnext]
    rw [Fin.sum_univ_six, ha0, ha1, ha2, ha3, ha4, ha5, hv0, hv1, hv2, hv3, hv4, hv5]
    norm_num
  have hy0 : bad2s3p.explicitStages (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0 0 = u0 :=
    MDRKMethod.explicitStages_zero _ _ _ _ _
  have hy1 : ∀ j : Fin 6,
      bad2s3p.explicitStages (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0 1 j =
        u0 j - dt * (u0 (j + 1) - u0 j) + dt ^ 2 / 2 * (u0 (j + 1) - 2 * u0 j + u0 (j - 1)) := by
    intro j
    rw [MDRKMethod.explicitStages_apply]
    have hfilt : (Finset.univ.filter (· < (1 : Fin 2))) = {0} := by decide
    rw [hfilt, Finset.sum_singleton, Finset.sum_singleton, hy0]
    simp only [bad2s3p, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      upwindFirstDeriv_apply, centeredSecondDeriv_apply, div_one, one_pow]
    ring
  let y1 := bad2s3p.explicitStages (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0 1
  have hu1_val : ∀ j : Fin 6, u1 j =
      u0 j - dt / 3 * (u0 (j + 1) - u0 j) +
        4 / 3 * dt * (y1 (j + 1) - y1 j) +
        4 / 3 * dt ^ 2 * (u0 (j + 1) - 2 * u0 j + u0 (j - 1)) +
        1 / 2 * dt ^ 2 * (y1 (j + 1) - 2 * y1 j + y1 (j - 1)) := by
    intro j
    dsimp only [u1]
    rw [MDRKMethod.explicitStep_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hy0_eq : bad2s3p.explicitStages (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0 0 =
        u0 := hy0
    have hy1_eq : bad2s3p.explicitStages (upwindFirstDeriv 6 1) (centeredSecondDeriv 6 1) dt u0 1 =
        y1 := rfl
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0_eq, hy1_eq,
      upwindFirstDeriv_apply, centeredSecondDeriv_apply, div_one, one_pow]
    have hb0 : bad2s3p.b 0 = -1 / 3 := rfl
    have hb1 : bad2s3p.b 1 = 4 / 3 := rfl
    have hbd0 : bad2s3p.bdot 0 = 4 / 3 := rfl
    have hbd1 : bad2s3p.bdot 1 = 1 / 2 := rfl
    rw [hb0, hb1, hbd0, hbd1]; ring
  have hy1_0 : y1 0 = -dt + dt ^ 2 / 2 := by
    dsimp [y1]; rw [hy1 0, ha0, hs0, hv0, hv1, hv5]; ring
  have hy1_1 : y1 1 = 1 - dt ^ 2 / 2 := by
    dsimp [y1]; rw [hy1 1, ha1, hs1, hv0, hv1, hv2]; ring
  have hy1_2 : y1 2 = 1 := by
    dsimp [y1]; rw [hy1 2, ha2, hs2, hv1, hv2, hv3]; ring
  have hy1_3 : y1 3 = 1 + dt - dt ^ 2 / 2 := by
    dsimp [y1]; rw [hy1 3, ha3, hs3, hv2, hv3, hv4]; ring
  have hy1_4 : y1 4 = dt ^ 2 / 2 := by
    dsimp [y1]; rw [hy1 4, ha4, hs4, hv3, hv4, hv5]; ring
  have hy1_5 : y1 5 = 0 := by
    dsimp [y1]; rw [hy1 5, ha5, hs5, hv4, hv5, hv0]; ring
  have hu1_0 : u1 0 = -dt / 3 + 4 / 3 * dt * (y1 1 - y1 0) + 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y1 1 - 2 * y1 0 + y1 5) := by
    rw [hu1_val 0, ha0, hs0, hv0, hv1, hv5]; ring
  have hu1_1 : u1 1 = 1 + 4 / 3 * dt * (y1 2 - y1 1) - 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y1 2 - 2 * y1 1 + y1 0) := by
    rw [hu1_val 1, ha1, hs1, hv0, hv1, hv2]; ring
  have hu1_2 : u1 2 = 1 + 4 / 3 * dt * (y1 3 - y1 2) +
      1 / 2 * dt ^ 2 * (y1 3 - 2 * y1 2 + y1 1) := by
    rw [hu1_val 2, ha2, hs2, hv1, hv2, hv3]; ring
  have hu1_3 : u1 3 = 1 + dt / 3 + 4 / 3 * dt * (y1 4 - y1 3) - 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y1 4 - 2 * y1 3 + y1 2) := by
    rw [hu1_val 3, ha3, hs3, hv2, hv3, hv4]; ring
  have hu1_4 : u1 4 = 4 / 3 * dt * (y1 5 - y1 4) + 4 / 3 * dt ^ 2 +
      1 / 2 * dt ^ 2 * (y1 5 - 2 * y1 4 + y1 3) := by
    rw [hu1_val 4, ha4, hs4, hv3, hv4, hv5]; ring
  have hu1_5 : u1 5 = 4 / 3 * dt * (y1 0 - y1 5) +
      1 / 2 * dt ^ 2 * (y1 0 - 2 * y1 5 + y1 4) := by
    rw [hu1_val 5, ha5, hs5, hv4, hv5, hv0]; ring
  rw [htv0]
  exact bad2s3p_tv_poly hdt0 hdt1 u1 (y1 0) (y1 1) (y1 2) (y1 3) (y1 4) (y1 5)
    hy1_0 hy1_1 hy1_2 hy1_3 hy1_4 hy1_5 hu1_0 hu1_1 hu1_2 hu1_3 hu1_4 hu1_5

end Bad2s3p

end Papers.arxiv_2412_15142
