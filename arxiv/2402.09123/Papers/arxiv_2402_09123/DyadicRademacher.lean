module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safak Alpay, Svetlana Gorokhova, "On
   limited and almost limited operators between Banach lattices", arXiv:2402.09123,
   https://arxiv.org/abs/2402.09123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import Papers.arxiv_2402_09123.ContinuousUnitInterval

import PaperLib.Analysis.Normed.BanachLattice.Operators.PropertyD
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dyadic Rademacher Counterexample on `C([0, 1], ℝ)`

This module completes the analysis of `dyadicRademacherDual` on `C(Set.Icc (0 : ℝ) 1, ℝ)`: it
computes `‖dyadicRademacherDual n‖ = 1`, proves that `(dyadicRademacherDual n)` is neither
weakly null nor relatively weakly compact in `OrderedDual C([0, 1], ℝ)`, and deduces that
`C([0, 1], ℝ)` fails `HasDualDisjointSchurProperty`, `HasPropertyD`, and
`HasDisjointGrothendieckProperty`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_09123.norm_dyadicRademacherDual`
- `Papers.arxiv_2402_09123.not_isWeakNullSeq_dyadicRademacherDual`
- `Papers.arxiv_2402_09123.not_isCompact_closure_toWeakSpace_range_dyadicRademacherDual`
- `Papers.arxiv_2402_09123.not_hasDualDisjointSchurProperty_continuousMap_unitInterval`
- `Papers.arxiv_2402_09123.not_hasPropertyD_continuousMap_unitInterval`
- `Papers.arxiv_2402_09123.not_hasDisjointGrothendieckProperty_continuousMap_unitInterval`

## Source correspondence

- `Limited_aLimited_13feb2025_arX.tex`, Example 1.8:
  `‖g_n‖ = 1`, failure of `(DDSP)`, `(d)`, `(DGP)`, and non-weak-compactness of `{g_n}`.
-/

public section

namespace Papers.arxiv_2402_09123

open BanachLattice Bornology Filter MeasureTheory Metric Set Topology
open scoped Pointwise

/-! ### Continuous Extension and Dyadic Endpoint Helpers -/

private noncomputable def extIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(ℝ, ℝ) :=
  ContinuousMap.IccExtend (zero_le_one : (0 : ℝ) ≤ 1) h

private lemma extIcc_apply_of_mem (h : C(Set.Icc (0 : ℝ) 1, ℝ)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : extIcc h t = h ⟨t, ht⟩ :=
  Set.IccExtend_of_mem zero_le_one h ht

private lemma intervalIntegrable_extIcc (h : C(Set.Icc (0 : ℝ) 1, ℝ)) (a b : ℝ) :
    IntervalIntegrable (extIcc h) volume a b :=
  (extIcc h).continuous.intervalIntegrable a b

private lemma integral_eq_zero_of_eq_zero_on {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, f t = 0) : (∫ t in a..b, f t) = 0 := by
  have hcongr : (∫ t in a..b, f t) = ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht; exact hf t ht
  rw [hcongr, intervalIntegral.integral_zero]

private noncomputable def dyadicLeft (n : ℕ) : ℝ := (1 : ℝ) / 2 ^ (n + 1)
private noncomputable def dyadicMid (n : ℕ) : ℝ := (3 : ℝ) / 2 ^ (n + 2)
private noncomputable def dyadicRight (n : ℕ) : ℝ := (1 : ℝ) / 2 ^ n

private lemma dyadic_sub_left (n : ℕ) :
    dyadicMid n - dyadicLeft n = (1 : ℝ) / 2 ^ (n + 2) := by
  dsimp [dyadicMid, dyadicLeft]; ring

private lemma dyadic_sub_right (n : ℕ) :
    dyadicRight n - dyadicMid n = (1 : ℝ) / 2 ^ (n + 2) := by
  dsimp [dyadicRight, dyadicMid]; ring

private lemma dyadic_bounds (n : ℕ) :
    0 ≤ dyadicLeft n ∧ dyadicLeft n ≤ dyadicMid n ∧
      dyadicMid n ≤ dyadicRight n ∧ dyadicRight n ≤ 1 := by
  have hpow : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨by dsimp [dyadicLeft]; positivity, sub_nonneg.mp ?_, sub_nonneg.mp ?_, ?_⟩
  · rw [dyadic_sub_left]; positivity
  · rw [dyadic_sub_right]; positivity
  · dsimp [dyadicRight]; exact div_le_one_of_le₀ hpow (by positivity)

private lemma ofOrderedDual_dyadicRademacherDual_eq (n : ℕ) (h : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    OrderedDual.ofOrderedDual (dyadicRademacherDual n) h =
      (2 : ℝ) ^ (n + 1) *
        ((∫ t in dyadicLeft n..dyadicMid n, extIcc h t) -
          (∫ t in dyadicMid n..dyadicRight n, extIcc h t)) :=
  ofOrderedDual_dyadicRademacherDual_apply n h

/-! ### Trapezoidal Dyadic Test Waves, Norm `= 1`, and Non-Weak-Compactness -/

private noncomputable def trapBump (p q η t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - p) / η) ((q - t) / η)))

private lemma continuous_trapBump (p q η : ℝ) : Continuous (trapBump p q η) :=
  continuous_const.max <| continuous_const.min <|
    ((continuous_id.sub continuous_const).div_const η).min
      ((continuous_const.sub continuous_id).div_const η)

private lemma trapBump_nonneg (p q η t : ℝ) : 0 ≤ trapBump p q η t := le_max_left _ _
private lemma trapBump_le_one (p q η t : ℝ) : trapBump p q η t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma trapBump_eq_zero_of_le {p q η t : ℝ} (hη : 0 < η) (ht : t ≤ p) :
    trapBump p q η t = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)))

private lemma trapBump_eq_zero_of_ge {p q η t : ℝ} (hη : 0 < η) (ht : q ≤ t) :
    trapBump p q η t = 0 :=
  max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)))

private lemma trapBump_eq_one {p q η t : ℝ} (hη : 0 < η) (htp : p + η ≤ t) (htq : t ≤ q - η) :
    trapBump p q η t = 1 := by
  dsimp [trapBump]
  rw [min_eq_left (le_min ((one_le_div hη).mpr (by linarith)) ((one_le_div hη).mpr (by linarith))),
    max_eq_right zero_le_one]

private noncomputable def dyadicTestWave (n : ℕ) (η : ℝ) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := trapBump (dyadicLeft n) (dyadicMid n) η x.1 -
    trapBump (dyadicMid n) (dyadicRight n) η x.1
  continuous_toFun :=
    ((continuous_trapBump _ _ η).comp continuous_subtype_val).sub
      ((continuous_trapBump _ _ η).comp continuous_subtype_val)

private lemma abs_dyadicTestWave_le_one (n : ℕ) {η : ℝ} (hη : 0 < η)
    (x : Set.Icc (0 : ℝ) 1) : |dyadicTestWave n η x| ≤ 1 := by
  dsimp [dyadicTestWave]
  rcases le_total x.1 (dyadicMid n) with hle | hge
  · rw [trapBump_eq_zero_of_le hη hle, sub_zero, abs_of_nonneg (trapBump_nonneg _ _ _ _)]
    exact trapBump_le_one _ _ _ _
  · rw [trapBump_eq_zero_of_ge hη hge, zero_sub, abs_neg,
      abs_of_nonneg (trapBump_nonneg _ _ _ _)]
    exact trapBump_le_one _ _ _ _

private lemma norm_dyadicTestWave_le_one (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ‖dyadicTestWave n η‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by
    simpa only [Real.norm_eq_abs] using abs_dyadicTestWave_le_one n hη x

private lemma dyadicTestWave_eq_zero_outside (n : ℕ) {η : ℝ} (hη : 0 < η)
    {x : Set.Icc (0 : ℝ) 1} (hx : x.1 ≤ dyadicLeft n ∨ dyadicRight n ≤ x.1) :
    dyadicTestWave n η x = 0 := by
  obtain ⟨_, hlm, hmr, _⟩ := dyadic_bounds n
  dsimp [dyadicTestWave]
  rcases hx with hle | hge
  · rw [trapBump_eq_zero_of_le hη hle, trapBump_eq_zero_of_le hη (hle.trans hlm), sub_self]
  · rw [trapBump_eq_zero_of_ge hη (hmr.trans hge), trapBump_eq_zero_of_ge hη hge, sub_self]

private lemma dyadicRademacherDual_apply_testWave_ge (n : ℕ) {η : ℝ} (hη : 0 < η)
    (hη_small : 2 * η ≤ (1 : ℝ) / 2 ^ (n + 2)) :
    1 - (2 : ℝ) ^ (n + 3) * η ≤
      OrderedDual.ofOrderedDual (dyadicRademacherDual n) (dyadicTestWave n η) := by
  obtain ⟨hl, hlm, hmr, hr⟩ := dyadic_bounds n
  have hlen1 := dyadic_sub_left n
  have hlen2 := dyadic_sub_right n
  have hsub1 : dyadicLeft n + η ≤ dyadicMid n - η := by linarith
  have hsub2 : dyadicMid n + η ≤ dyadicRight n - η := by linarith
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := dyadicTestWave n η
  have hI1 : (dyadicMid n - dyadicLeft n) - 2 * η ≤
      ∫ t in dyadicLeft n..dyadicMid n, extIcc w t := by
    have hsplit1 : (∫ t in dyadicLeft n..dyadicMid n, extIcc w t) =
        (∫ t in dyadicLeft n..(dyadicLeft n + η), extIcc w t) +
          (∫ t in (dyadicLeft n + η)..dyadicMid n, extIcc w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extIcc w _ _) (intervalIntegrable_extIcc w _ _)).symm
    have hsplit2 : (∫ t in (dyadicLeft n + η)..dyadicMid n, extIcc w t) =
        (∫ t in (dyadicLeft n + η)..(dyadicMid n - η), extIcc w t) +
          (∫ t in (dyadicMid n - η)..dyadicMid n, extIcc w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_extIcc w _ _) (intervalIntegrable_extIcc w _ _)).symm
    have hnonneg_on : ∀ t ∈ Set.Icc (dyadicLeft n) (dyadicMid n), 0 ≤ extIcc w t := fun t ht ↦ by
      rw [extIcc_apply_of_mem w ⟨hl.trans ht.1, (ht.2.trans hmr).trans hr⟩]
      dsimp [w, dyadicTestWave]
      rw [trapBump_eq_zero_of_le hη ht.2, sub_zero]; exact trapBump_nonneg _ _ _ _
    have hp_left := intervalIntegral.integral_nonneg (μ := volume) (a := dyadicLeft n)
      (b := dyadicLeft n + η) (by linarith) fun t ht ↦
      hnonneg_on t ⟨ht.1, ht.2.trans (by linarith)⟩
    have hp_right := intervalIntegral.integral_nonneg (μ := volume) (a := dyadicMid n - η)
      (b := dyadicMid n) (by linarith) fun t ht ↦
      hnonneg_on t ⟨le_trans (by linarith) ht.1, ht.2⟩
    have hp_mid : (∫ t in (dyadicLeft n + η)..(dyadicMid n - η), extIcc w t) =
        (dyadicMid n - dyadicLeft n) - 2 * η := by
      have hcongr : (∫ t in (dyadicLeft n + η)..(dyadicMid n - η), extIcc w t) =
          ∫ _ in (dyadicLeft n + η)..(dyadicMid n - η), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hsub1] at ht
        have htl : dyadicLeft n ≤ t := by linarith [ht.1]
        have htr : t ≤ dyadicMid n := by linarith [ht.2]
        rw [extIcc_apply_of_mem w ⟨hl.trans htl, htr.trans (hmr.trans hr)⟩]
        dsimp [w, dyadicTestWave]
        rw [trapBump_eq_one hη ht.1 ht.2, trapBump_eq_zero_of_le hη htr, sub_zero]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [hsplit1, hsplit2, hp_mid]; linarith
  have hI2 : (dyadicRight n - dyadicMid n) - 2 * η ≤
      -(∫ t in dyadicMid n..dyadicRight n, extIcc w t) := by
    rw [(intervalIntegral.integral_neg).symm]
    have hneg_intble : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ -extIcc w t) volume a b :=
      fun a b ↦ (intervalIntegrable_extIcc w a b).neg
    have hsplit1 : (∫ t in dyadicMid n..dyadicRight n, -extIcc w t) =
        (∫ t in dyadicMid n..(dyadicMid n + η), -extIcc w t) +
          (∫ t in (dyadicMid n + η)..dyadicRight n, -extIcc w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hneg_intble _ _) (hneg_intble _ _)).symm
    have hsplit2 : (∫ t in (dyadicMid n + η)..dyadicRight n, -extIcc w t) =
        (∫ t in (dyadicMid n + η)..(dyadicRight n - η), -extIcc w t) +
          (∫ t in (dyadicRight n - η)..dyadicRight n, -extIcc w t) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hneg_intble _ _) (hneg_intble _ _)).symm
    have hnonneg_on : ∀ t ∈ Set.Icc (dyadicMid n) (dyadicRight n),
        0 ≤ -extIcc w t := fun t ht ↦ by
      rw [extIcc_apply_of_mem w ⟨(hl.trans hlm).trans ht.1, ht.2.trans hr⟩]
      dsimp [w, dyadicTestWave]
      rw [trapBump_eq_zero_of_ge hη ht.1, zero_sub, neg_neg]; exact trapBump_nonneg _ _ _ _
    have hp_left := intervalIntegral.integral_nonneg (μ := volume) (a := dyadicMid n)
      (b := dyadicMid n + η) (by linarith) fun t ht ↦
      hnonneg_on t ⟨ht.1, ht.2.trans (by linarith)⟩
    have hp_right := intervalIntegral.integral_nonneg (μ := volume) (a := dyadicRight n - η)
      (b := dyadicRight n) (by linarith) fun t ht ↦
      hnonneg_on t ⟨le_trans (by linarith) ht.1, ht.2⟩
    have hp_mid : (∫ t in (dyadicMid n + η)..(dyadicRight n - η), -extIcc w t) =
        (dyadicRight n - dyadicMid n) - 2 * η := by
      have hcongr : (∫ t in (dyadicMid n + η)..(dyadicRight n - η), -extIcc w t) =
          ∫ _ in (dyadicMid n + η)..(dyadicRight n - η), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hsub2] at ht
        have htl : dyadicMid n ≤ t := by linarith [ht.1]
        have htr : t ≤ dyadicRight n := by linarith [ht.2]
        rw [extIcc_apply_of_mem w ⟨(hl.trans hlm).trans htl, htr.trans hr⟩]
        dsimp [w, dyadicTestWave]
        rw [trapBump_eq_zero_of_ge hη htl, trapBump_eq_one hη ht.1 ht.2, zero_sub,
          neg_neg]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    rw [hsplit1, hsplit2, hp_mid]; linarith
  rw [ofOrderedDual_dyadicRademacherDual_eq n w]
  calc 1 - (2 : ℝ) ^ (n + 3) * η
      = (2 : ℝ) ^ (n + 1) *
          (((dyadicMid n - dyadicLeft n) - 2 * η) +
            ((dyadicRight n - dyadicMid n) - 2 * η)) := by
        rw [hlen1, hlen2]
        have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [pow_succ]; ring
    _ ≤ (2 : ℝ) ^ (n + 1) *
          ((∫ t in dyadicLeft n..dyadicMid n, extIcc w t) -
            (∫ t in dyadicMid n..dyadicRight n, extIcc w t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Every functional `dyadicRademacherDual n` has dual norm equal to `1`. -/
theorem norm_dyadicRademacherDual (n : ℕ) : ‖dyadicRademacherDual n‖ = 1 := by
  refine le_antisymm (norm_dyadicRademacherDual_le_one n) ?_
  by_contra hlt; push Not at hlt
  let ε : ℝ := 1 - ‖dyadicRademacherDual n‖
  have hε : 0 < ε := sub_pos.mpr hlt
  let η : ℝ := min ((1 : ℝ) / 2 ^ (n + 3)) (ε / (2 * (2 : ℝ) ^ (n + 3)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_small : 2 * η ≤ (1 : ℝ) / 2 ^ (n + 2) := by
    have h1 : η ≤ (1 : ℝ) / 2 ^ (n + 3) := min_le_left _ _
    have h2 : 2 * ((1 : ℝ) / 2 ^ (n + 3)) = (1 : ℝ) / 2 ^ (n + 2) := by
      have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [pow_succ]; ring
    linarith
  have hge := dyadicRademacherDual_apply_testWave_ge n hη_pos hη_small
  have hle_op : OrderedDual.ofOrderedDual (dyadicRademacherDual n) (dyadicTestWave n η) ≤
      ‖dyadicRademacherDual n‖ := by
    calc OrderedDual.ofOrderedDual (dyadicRademacherDual n) (dyadicTestWave n η)
        ≤ ‖OrderedDual.ofOrderedDual (dyadicRademacherDual n) (dyadicTestWave n η)‖ :=
          le_abs_self _
      _ ≤ ‖OrderedDual.ofOrderedDual (dyadicRademacherDual n)‖ * ‖dyadicTestWave n η‖ :=
          (OrderedDual.ofOrderedDual (dyadicRademacherDual n)).le_opNorm _
      _ ≤ ‖OrderedDual.ofOrderedDual (dyadicRademacherDual n)‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_dyadicTestWave_le_one n hη_pos)
            (norm_nonneg (OrderedDual.ofOrderedDual (dyadicRademacherDual n)))
      _ = ‖dyadicRademacherDual n‖ := by
          rw [mul_one, OrderedDual.norm_ofOrderedDual]
  have hη_eps : (2 : ℝ) ^ (n + 3) * η ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right ((1 : ℝ) / 2 ^ (n + 3))
      (ε / (2 * (2 : ℝ) ^ (n + 3)))) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 3))
    have hne : (2 : ℝ) ^ (n + 3) ≠ 0 := by positivity
    calc (2 : ℝ) ^ (n + 3) * η
        ≤ (2 : ℝ) ^ (n + 3) * (ε / (2 * (2 : ℝ) ^ (n + 3))) := h1
      _ = ε / 2 := by field_simp [hne]
  dsimp [ε] at hη_eps hε; linarith

private noncomputable def dyadicFixedWave (n : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  dyadicTestWave n ((1 : ℝ) / 2 ^ (n + 4))

private lemma dyadicFixedWave_disjoint_support {m n : ℕ} (hmn : m ≠ n)
    (x : Set.Icc (0 : ℝ) 1) : dyadicFixedWave m x = 0 ∨ dyadicFixedWave n x = 0 := by
  have hwlog : ∀ {j k : ℕ}, j < k → dyadicFixedWave j x = 0 ∨ dyadicFixedWave k x = 0 := by
    intro j k hjk
    have hsep : dyadicRight k ≤ dyadicLeft j := by
      dsimp [dyadicRight, dyadicLeft]
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hjk))
    rcases le_total x.1 (dyadicRight k) with hle | hge
    · exact Or.inl (dyadicTestWave_eq_zero_outside j (by positivity) (Or.inl (hle.trans hsep)))
    · exact Or.inr (dyadicTestWave_eq_zero_outside k (by positivity) (Or.inr hge))
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hwlog hlt
  · exact (hwlog hgt).symm

private lemma norm_sum_signed_dyadicFixedWave_le_one (s : Finset ℕ) (σ : ℕ → ℝ)
    (hσ : ∀ n ∈ s, |σ n| ≤ 1) : ‖∑ n ∈ s, σ n • dyadicFixedWave n‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Real.norm_eq_abs]
  by_cases hne : ∃ n₀ ∈ s, dyadicFixedWave n₀ x ≠ 0
  · obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := hne
    have hsum_eq :
        (∑ n ∈ s, (σ n • dyadicFixedWave n) x) = σ n₀ * dyadicFixedWave n₀ x := by
      rw [Finset.sum_eq_single n₀]
      · rfl
      · intro n _ hnn₀
        rcases dyadicFixedWave_disjoint_support hnn₀ x with h0 | h0
        · simp [h0]
        · exact absurd h0 hn₀_ne
      · intro hn₀; exact absurd hn₀_mem hn₀
    rw [hsum_eq, abs_mul]
    calc |σ n₀| * |dyadicFixedWave n₀ x|
        ≤ 1 * 1 := mul_le_mul (hσ n₀ hn₀_mem)
          (abs_dyadicTestWave_le_one n₀ (by positivity) x) (abs_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  · push Not at hne
    have hsum0 : (∑ n ∈ s, (σ n • dyadicFixedWave n) x) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hne n hn]
    rw [hsum0, abs_zero]; exact zero_le_one

private lemma summable_abs_apply_dyadicFixedWave
    (f : OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Summable (fun n : ℕ ↦ |OrderedDual.ofOrderedDual f (dyadicFixedWave n)|) ∧
      (∑' n : ℕ, |OrderedDual.ofOrderedDual f (dyadicFixedWave n)|) ≤ ‖f‖ := by
  have hsum_le : ∀ s : Finset ℕ,
      (∑ n ∈ s, |OrderedDual.ofOrderedDual f (dyadicFixedWave n)|) ≤ ‖f‖ := fun s ↦ by
    let σ : ℕ → ℝ := fun n ↦
      if 0 ≤ OrderedDual.ofOrderedDual f (dyadicFixedWave n) then 1 else -1
    have hσ_abs : ∀ n ∈ s, |σ n| ≤ 1 := fun n _ ↦ by dsimp [σ]; split_ifs <;> simp
    have hterm : ∀ n : ℕ,
        |OrderedDual.ofOrderedDual f (dyadicFixedWave n)| =
          OrderedDual.ofOrderedDual f (σ n • dyadicFixedWave n) := fun n ↦ by
      rw [map_smul, smul_eq_mul]; dsimp [σ]
      split_ifs with h0
      · rw [abs_of_nonneg h0, one_mul]
      · rw [abs_of_neg (not_le.mp h0)]; ring
    calc ∑ n ∈ s, |OrderedDual.ofOrderedDual f (dyadicFixedWave n)|
        = OrderedDual.ofOrderedDual f (∑ n ∈ s, σ n • dyadicFixedWave n) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun n _ ↦ hterm n
      _ ≤ ‖OrderedDual.ofOrderedDual f (∑ n ∈ s, σ n • dyadicFixedWave n)‖ := le_abs_self _
      _ ≤ ‖OrderedDual.ofOrderedDual f‖ * ‖∑ n ∈ s, σ n • dyadicFixedWave n‖ :=
          (OrderedDual.ofOrderedDual f).le_opNorm _
      _ ≤ ‖f‖ * 1 := by
          rw [OrderedDual.norm_ofOrderedDual]
          exact mul_le_mul_of_nonneg_left (norm_sum_signed_dyadicFixedWave_le_one s σ hσ_abs)
            (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  have hsumm := summable_of_sum_le (fun _ ↦ abs_nonneg _) hsum_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hsum_le⟩

private noncomputable def dyadicBidualProbe :
    StrongDual ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' n : ℕ, OrderedDual.ofOrderedDual f (dyadicFixedWave n)
      map_add' := fun f₁ f₂ ↦ by
        have hs₁ := (summable_abs_apply_dyadicFixedWave f₁).1.of_abs
        have hs₂ := (summable_abs_apply_dyadicFixedWave f₂).1.of_abs
        simpa only [map_add, add_apply] using hs₁.tsum_add hs₂
      map_smul' := fun c f ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply, tsum_mul_left] }
    1
    fun f ↦ by
      obtain ⟨hsumm, htsum_le⟩ := summable_abs_apply_dyadicFixedWave f
      change ‖∑' n : ℕ, OrderedDual.ofOrderedDual f (dyadicFixedWave n)‖ ≤ 1 * ‖f‖
      rw [one_mul]
      have hnorm : Summable (fun n : ℕ ↦ ‖OrderedDual.ofOrderedDual f (dyadicFixedWave n)‖) := by
        simpa only [Real.norm_eq_abs] using hsumm
      exact (norm_tsum_le_tsum_norm hnorm).trans (by simpa only [Real.norm_eq_abs] using htsum_le)

private lemma dyadicRademacherDual_apply_dyadicFixedWave_of_ne {k n : ℕ} (hkn : k ≠ n) :
    OrderedDual.ofOrderedDual (dyadicRademacherDual k) (dyadicFixedWave n) = 0 := by
  obtain ⟨hl, hlm, hmr, hr⟩ := dyadic_bounds k
  have hzero_on : ∀ t ∈ Set.Icc (dyadicLeft k) (dyadicRight k),
      extIcc (dyadicFixedWave n) t = 0 := fun t ht ↦ by
    rw [extIcc_apply_of_mem _ ⟨hl.trans ht.1, ht.2.trans hr⟩]
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · have hsep : dyadicRight n ≤ dyadicLeft k := by
        dsimp [dyadicRight, dyadicLeft]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hlt))
      exact dyadicTestWave_eq_zero_outside n (by positivity) (Or.inr (hsep.trans ht.1))
    · have hsep : dyadicRight k ≤ dyadicLeft n := by
        dsimp [dyadicRight, dyadicLeft]
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hgt))
      exact dyadicTestWave_eq_zero_outside n (by positivity) (Or.inl (ht.2.trans hsep))
  have hI1 := integral_eq_zero_of_eq_zero_on hlm fun t ht ↦ hzero_on t ⟨ht.1, ht.2.trans hmr⟩
  have hI2 := integral_eq_zero_of_eq_zero_on hmr fun t ht ↦ hzero_on t ⟨hlm.trans ht.1, ht.2⟩
  rw [ofOrderedDual_dyadicRademacherDual_eq k (dyadicFixedWave n), hI1, hI2, sub_self, mul_zero]

private lemma half_le_dyadicBidualProbe_dyadicRademacherDual (k : ℕ) :
    (1 : ℝ) / 2 ≤ dyadicBidualProbe (dyadicRademacherDual k) := by
  change (1 : ℝ) / 2 ≤
    ∑' n : ℕ, OrderedDual.ofOrderedDual (dyadicRademacherDual k) (dyadicFixedWave n)
  rw [tsum_eq_single k fun n hnk ↦
    dyadicRademacherDual_apply_dyadicFixedWave_of_ne hnk.symm]
  have hsmall : 2 * ((1 : ℝ) / 2 ^ (k + 4)) ≤ (1 : ℝ) / 2 ^ (k + 2) := by
    have h1 : 2 * ((1 : ℝ) / 2 ^ (k + 4)) = (1 : ℝ) / 2 ^ (k + 3) := by
      have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [pow_succ]; ring
    rw [h1]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hge := dyadicRademacherDual_apply_testWave_ge k (by positivity) hsmall
  have hval : 1 - (2 : ℝ) ^ (k + 3) * ((1 : ℝ) / 2 ^ (k + 4)) = (1 : ℝ) / 2 := by
    have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [pow_succ]; ring
  change (1 : ℝ) / 2 ≤ OrderedDual.ofOrderedDual (dyadicRademacherDual k)
    (dyadicTestWave k ((1 : ℝ) / 2 ^ (k + 4)))
  linarith

/-- The disjoint weak*-null sequence `dyadicRademacherDual` is not weakly null in
`OrderedDual C([0, 1], ℝ)`. -/
theorem not_isWeakNullSeq_dyadicRademacherDual :
    ¬ OrderedDual.IsWeakNullSeq dyadicRademacherDual := by
  rw [OrderedDual.isWeakNullSeq_def]
  intro hweak
  have h0 : (0 : WeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ))) =
      toWeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
  have hlim := hweak dyadicBidualProbe
  rw [map_zero] at hlim
  linarith [ge_of_tendsto' hlim half_le_dyadicBidualProbe_dyadicRademacherDual]

/-- The range `{dyadicRademacherDual n | n : ℕ}` is not relatively weakly compact in
`OrderedDual C([0, 1], ℝ)`. -/
theorem not_isCompact_closure_toWeakSpace_range_dyadicRademacherDual :
    ¬ IsCompact (closure (toWeakSpace ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) ''
        Set.range dyadicRademacherDual)) := by
  intro hcpt
  obtain ⟨g₀, φ, hφ, hsub_weak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcpt fun n ↦ ⟨n, rfl⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hsub_weak
  have hg₀_eq : g₀ = 0 := by
    refine OrderedDual.ext fun h ↦ ?_
    let evh : StrongDual ℝ (OrderedDual C(Set.Icc (0 : ℝ) 1, ℝ)) :=
      (NormedSpace.inclusionInDoubleDual ℝ C(Set.Icc (0 : ℝ) 1, ℝ) h).comp
        OrderedDual.ofOrderedDual.toLinearIsometry.toContinuousLinearMap
    have h1 : Tendsto (fun j ↦ OrderedDual.ofOrderedDual (dyadicRademacherDual (φ j)) h)
        atTop (𝓝 (OrderedDual.ofOrderedDual g₀ h)) := hsub_weak evh
    have h2 : Tendsto (fun j ↦ OrderedDual.ofOrderedDual (dyadicRademacherDual (φ j)) h)
        atTop (𝓝 0) := (isWeakStarNullSeq_dyadicRademacherDual h).comp hφ.tendsto_atTop
    simpa using tendsto_nhds_unique h1 h2
  subst hg₀_eq
  have hlim := hsub_weak dyadicBidualProbe
  rw [map_zero] at hlim
  linarith [ge_of_tendsto' hlim fun j ↦ half_le_dyadicBidualProbe_dyadicRademacherDual (φ j)]

/-- The Banach lattice `C([0, 1], ℝ)` fails the dual disjoint Schur property. -/
theorem not_hasDualDisjointSchurProperty_continuousMap_unitInterval :
    ¬ HasDualDisjointSchurProperty C(Set.Icc (0 : ℝ) 1, ℝ) := by
  intro hDDSP
  have hlim : Tendsto (fun n ↦ ‖dyadicRademacherDual n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (hDDSP.1 isDisjointSeq_dyadicRademacherDual isWeakStarNullSeq_dyadicRademacherDual)
  linarith [ge_of_tendsto' hlim fun n ↦ (norm_dyadicRademacherDual n).ge]

/-- The Banach lattice `C([0, 1], ℝ)` fails property (d). -/
theorem not_hasPropertyD_continuousMap_unitInterval :
    ¬ HasPropertyD C(Set.Icc (0 : ℝ) 1, ℝ) := by
  intro hD
  have hboth := hasDualDisjointSchurProperty_and_hasPropertyD_iff.mpr
    ⟨hasDualPositiveSchurProperty_continuousMap_unitInterval, hD⟩
  exact not_hasDualDisjointSchurProperty_continuousMap_unitInterval hboth.1

/-- The Banach lattice `C([0, 1], ℝ)` fails the disjoint Grothendieck property. -/
theorem not_hasDisjointGrothendieckProperty_continuousMap_unitInterval :
    ¬ HasDisjointGrothendieckProperty C(Set.Icc (0 : ℝ) 1, ℝ) := fun hDGP ↦
  not_isWeakNullSeq_dyadicRademacherDual
    (hDGP.1 isDisjointSeq_dyadicRademacherDual isWeakStarNullSeq_dyadicRademacherDual)

end Papers.arxiv_2402_09123

end
