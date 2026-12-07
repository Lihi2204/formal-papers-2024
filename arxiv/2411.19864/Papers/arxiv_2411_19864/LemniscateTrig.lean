module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "An Elementary Proof of a Remarkable Relation Between the Squircle and
   Lemniscate", arXiv:2411.19864 (v4), https://arxiv.org/abs/2411.19864, DOI:
   https://doi.org/10.1080/0025570X.2026.2649689. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19864.Defs
public import Papers.arxiv_2411_19864.PolarAndMain
public import Papers.arxiv_2411_19864.SiegelAlternate

/-!
# Lemniscate Trigonometric Functions (`acl`, `cl`, `sl`) and Pythagorean Identity

This module formalizes the lemniscate arccosine `acl`, lemniscate cosine `cl`, lemniscate sine
`sl`, their periodicity and reflection symmetries, and the lemniscate Pythagorean identity from
Section 3 of Z. Fiedorowicz and M. V. Ramalingam, *An Elementary Proof of a Remarkable Relation
Between the Squircle and Lemniscate* (`arXiv:2411.19864v4`).

## Main definitions and results

* `Papers.arxiv_2411_19864.acl`: the lemniscate arccosine `acl R = ∫_R^1 (1 - r⁴)⁻¹/² dr`.
* `Papers.arxiv_2411_19864.clBase`: the principal inverse of `acl` on `[0, ϖ / 2]`.
* `Papers.arxiv_2411_19864.cl`, `Papers.arxiv_2411_19864.sl`: the `2ϖ`-periodic lemniscate
  cosine and sine functions on `ℝ`, related by `sl u = cl (ϖ / 2 - u)`.
* `Papers.arxiv_2411_19864.cl_sq_add_sl_sq_add_mul_sq`: the lemniscate Pythagorean identity
  `cl² u + sl² u + cl² u * sl² u = 1` for all `u : ℝ` (repairing the typographical omission of
  squares on the product term in Equation (23) of `lemni_squircle_v7.tex`).
* `Papers.arxiv_2411_19864.lemni_pythagorean_literal_counterexample`: explicit disproof of the
  un-squared literal formula `cl² u + sl² u + cl u * sl u = 1` at `u = ϖ / 4`.

## Source correspondence

* `lemni_squircle_v7.tex`, Section 3 (lemniscate trigonometric functions `acl`, `cl`, `sl`, and
  Equation (23)).
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2411_19864

/-! ### Lemniscate arccosine `acl` and principal branch `clBase` -/

/-- The lemniscate arccosine function `acl R = ∫_R^1 (1 - r⁴)⁻¹/² dr` (`Section 3`). -/
noncomputable def acl (R : ℝ) : ℝ :=
  ∫ r in R..1, 1 / √(1 - r ^ 4)

theorem acl_def (R : ℝ) : acl R = ∫ r in R..1, 1 / √(1 - r ^ 4) := rfl

@[simp]
theorem acl_one : acl 1 = 0 := by
  simp [acl_def]

@[simp]
theorem acl_zero : acl 0 = TauCeti.Real.lemniscateConstant / 2 := by
  rw [acl_def, ← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral zero_le_one,
    ← lemniscateArcLengthFromP_pi_div_four,
    lemniscateArcLengthFromP_eq_radial (by positivity) le_rfl]
  have hcos : Real.cos (2 * (π / 4)) = 0 := by
    rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two]
  rw [hcos, Real.sqrt_zero]

/-- Strict antitonicity of `acl` on `[0, 1]`. -/
theorem strictAntiOn_acl : StrictAntiOn acl (Icc 0 1) := by
  intro a ha b hb hab
  rw [acl_def, acl_def, ← sub_pos]
  have hi_a : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume a 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ha.2).mpr
      (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left ha.1))
  have hi_b : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume b 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.2).mpr
      (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left hb.1))
  have hi_ab : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr
      (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo ha.1 hb.2))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_ab hi_b, add_sub_cancel_right,
    ← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral hab.le]
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ ?_).mpr ?_
  · filter_upwards with r
    positivity
  · exact integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo ha.1 hb.2)
  · have hsub : Ioo a b ⊆ Function.support (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) ∩ Ioo a b := by
      intro r hr
      refine ⟨?_, hr⟩
      have hr0 : 0 ≤ r := le_trans ha.1 hr.1.le
      have hr1 : r < 1 := lt_of_lt_of_le hr.2 hb.2
      have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr0 hr1 (by norm_num)
      exact ne_of_gt (div_pos zero_lt_one (Real.sqrt_pos.mpr (by linarith)))
    exact lt_of_lt_of_le (by simp [hab]) (measure_mono hsub)

/-- Continuity of `acl` on `[0, 1]`. -/
theorem continuousOn_acl : ContinuousOn acl (Icc 0 1) := by
  have heq : ∀ x ∈ Icc (0 : ℝ) 1,
      acl x = acl 0 - ∫ r in (0 : ℝ)..x, 1 / √(1 - r ^ 4) := by
    intro x hx
    have hi_0x : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1).mpr
        (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_right hx.2))
    have hi_x1 : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume x 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2).mpr
        (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left hx.1))
    rw [acl_def, acl_def, ← intervalIntegral.integral_add_adjacent_intervals hi_0x hi_x1]
    ring
  have hcont_den : Continuous (fun r : ℝ ↦ √(1 - r ^ 4)) := by fun_prop
  have hmeas : Measurable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) :=
    measurable_const.div hcont_den.measurable
  refine ContinuousOn.congr (ContinuousOn.sub continuousOn_const ?_) heq
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hx1 | rfl
  · have hcont_inner : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1]
      refine ContinuousOn.div continuousOn_const hcont_den.continuousOn fun r hr ↦ ?_
      have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr.1 (lt_of_le_of_lt hr.2 hx1) (by norm_num)
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have hftc : HasDerivAt (fun y ↦ ∫ r in (0 : ℝ)..y, 1 / √(1 - r ^ 4))
        (1 / √(1 - x ^ 4)) x := by
      refine intervalIntegral.integral_hasDerivAt_right
        hcont_inner.intervalIntegrable hmeas.stronglyMeasurable.stronglyMeasurableAtFilter ?_
      have hx4 : x ^ 4 < 1 := pow_lt_one₀ hx.1 hx1 (by norm_num)
      refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
      exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
    exact hftc.continuousAt.continuousWithinAt
  · rw [ContinuousWithinAt, ← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral zero_le_one]
    have heq_f : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1,
        (∫ r in (0 : ℝ)..t, 1 / √(1 - r ^ 4)) =
          ∫ r in Ioo (0 : ℝ) 1, (Ioo 0 t).indicator (fun r ↦ 1 / √(1 - r ^ 4)) r := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral ht.1,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        inter_eq_self_of_subset_right (Ioo_subset_Ioo_right ht.2)]
    have hdom : Tendsto (fun t ↦ ∫ r in Ioo (0 : ℝ) 1,
        (Ioo 0 t).indicator (fun r ↦ 1 / √(1 - r ^ 4)) r)
        (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 (∫ r in Ioo (0 : ℝ) 1, 1 / √(1 - r ^ 4))) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun r ↦ 1 / √(1 - r ^ 4)) ?_ ?_ integrableOn_Ioo_lemniscate_radial ?_
      · filter_upwards with t
        exact (hmeas.indicator measurableSet_Ioo).aestronglyMeasurable
      · filter_upwards with t
        filter_upwards with r
        by_cases hr : r ∈ Ioo 0 t
        · rw [indicator_of_mem hr, Real.norm_of_nonneg (by positivity)]
        · rw [indicator_of_notMem hr, norm_zero]
          positivity
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have ht_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[Icc (0 : ℝ) 1] 1) (𝓝 1) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine Filter.tendsto_iff_eventually.mpr fun s hs ↦ ?_
        filter_upwards [ht_lim.eventually (lt_mem_nhds hr.2)] with t ht
        rw [indicator_of_mem (show r ∈ Ioo 0 t from ⟨hr.1, ht⟩)]
        exact mem_of_mem_nhds hs
    exact hdom.congr' (heq_f.mono fun t ht ↦ ht.symm)

/-- `acl` maps `[0, 1]` onto `[0, ϖ / 2]`. -/
theorem acl_surjOn : SurjOn acl (Icc 0 1) (Icc 0 (TauCeti.Real.lemniscateConstant / 2)) := by
  intro u hu
  have hmem : u ∈ Icc (acl 1) (acl 0) := by
    simpa [acl_one, acl_zero] using hu
  exact intermediate_value_Icc' zero_le_one continuousOn_acl hmem

/-- Principal branch of the lemniscate cosine on `[0, ϖ / 2]`, defined as the inverse of
`acl : [0, 1] → [0, ϖ / 2]`. -/
noncomputable def clBase (u : ℝ) : ℝ :=
  if hu : u ∈ Icc 0 (TauCeti.Real.lemniscateConstant / 2) then
    Classical.choose (acl_surjOn hu)
  else 0

theorem clBase_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ TauCeti.Real.lemniscateConstant / 2) :
    clBase u ∈ Icc 0 1 := by
  have hu : u ∈ Icc 0 (TauCeti.Real.lemniscateConstant / 2) := ⟨hu0, hu1⟩
  simp only [clBase, hu, ↓reduceDIte]
  exact (Classical.choose_spec (acl_surjOn hu)).1

theorem acl_clBase {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ TauCeti.Real.lemniscateConstant / 2) :
    acl (clBase u) = u := by
  have hu : u ∈ Icc 0 (TauCeti.Real.lemniscateConstant / 2) := ⟨hu0, hu1⟩
  simp only [clBase, hu, ↓reduceDIte]
  exact (Classical.choose_spec (acl_surjOn hu)).2

theorem clBase_acl {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    clBase (acl R) = R := by
  have ha0 : 0 ≤ acl R := by
    rw [← acl_one]
    exact strictAntiOn_acl.antitoneOn ⟨hR0, hR1⟩ ⟨zero_le_one, le_rfl⟩ hR1
  have ha1 : acl R ≤ TauCeti.Real.lemniscateConstant / 2 := by
    rw [← acl_zero]
    exact strictAntiOn_acl.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hR0, hR1⟩ hR0
  exact strictAntiOn_acl.injOn (clBase_mem_Icc ha0 ha1) ⟨hR0, hR1⟩ (acl_clBase ha0 ha1)

@[simp]
theorem clBase_zero : clBase 0 = 1 := by
  rw [← acl_one]
  exact clBase_acl zero_le_one le_rfl

@[simp]
theorem clBase_half_varpi : clBase (TauCeti.Real.lemniscateConstant / 2) = 0 := by
  rw [← acl_zero]
  exact clBase_acl le_rfl zero_le_one

/-- Complementary Pythagorean relation on `[0, ϖ / 2]`:
`clBase(ϖ / 2 - u)² = (1 - clBase(u)²) / (1 + clBase(u)²)`. -/
theorem clBase_compl_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ TauCeti.Real.lemniscateConstant / 2) :
    clBase (TauCeti.Real.lemniscateConstant / 2 - u) ^ 2 =
      (1 - clBase u ^ 2) / (1 + clBase u ^ 2) := by
  set R : ℝ := clBase u
  have hR_mem : R ∈ Icc 0 1 := clBase_mem_Icc hu0 hu1
  set R0 : ℝ := √R
  have hR0_0 : 0 ≤ R0 := Real.sqrt_nonneg R
  have hR0_1 : R0 ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hR_mem.2
  have hR0_sq : R0 ^ 2 = R := Real.sq_sqrt hR_mem.1
  have hR0_4 : R0 ^ 4 = R ^ 2 := by
    calc
      R0 ^ 4 = (R0 ^ 2) ^ 2 := by ring
      _ = R ^ 2 := by rw [hR0_sq]
  set γ : ℝ := √((1 - R ^ 2) / (1 + R ^ 2))
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_sq : γ ^ 2 = (1 - R ^ 2) / (1 + R ^ 2) :=
    Real.sq_sqrt (div_nonneg (by nlinarith [hR_mem.1, hR_mem.2]) (by positivity))
  have hγ1 : γ ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by rw [div_le_one (by positivity)]; linarith [sq_nonneg R])
  have hγ_cond : γ ^ 2 = (1 - R0 ^ 4) / (1 + R0 ^ 4) := by
    rw [hγ_sq, hR0_4]
  have hint := arc_equality_integral hR0_0 hR0_1 hγ0 hγ1 hγ_cond
  rw [hR0_sq] at hint
  have hi_0γ : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume 0 γ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hγ0).mpr
      (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_right hγ1))
  have hi_γ1 : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume γ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hγ1).mpr
      (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left hγ0))
  have hacl_γ : acl γ = TauCeti.Real.lemniscateConstant / 2 - u := by
    have hsum : (∫ r in (0 : ℝ)..γ, 1 / √(1 - r ^ 4)) + acl γ =
        TauCeti.Real.lemniscateConstant / 2 := by
      rw [acl_def, intervalIntegral.integral_add_adjacent_intervals hi_0γ hi_γ1,
        ← acl_def, acl_zero]
    have hleft : ∫ r in (0 : ℝ)..γ, 1 / √(1 - r ^ 4) = u := by
      rw [hint, ← acl_def, acl_clBase hu0 hu1]
    linarith
  rw [← hacl_γ, clBase_acl hγ0 hγ1, hγ_sq]

/-! ### Global `2ϖ`-periodic lemniscate cosine `cl` and sine `sl` -/

/-- The `2ϖ`-periodic lemniscate cosine function `cl : ℝ → ℝ` obtained by extending `clBase`
from `[0, ϖ / 2]` via the symmetries of the lemniscate. -/
noncomputable def cl (u : ℝ) : ℝ :=
  let p := 2 * TauCeti.Real.lemniscateConstant
  let m := u - p * ↑⌊u / p⌋
  if m ≤ TauCeti.Real.lemniscateConstant / 2 then clBase m
  else if m ≤ TauCeti.Real.lemniscateConstant then -clBase (TauCeti.Real.lemniscateConstant - m)
  else if m ≤ 3 * TauCeti.Real.lemniscateConstant / 2 then
    -clBase (m - TauCeti.Real.lemniscateConstant)
  else clBase (p - m)

/-- The lemniscate sine function `sl u = cl (ϖ / 2 - u)` (`Section 3`). -/
noncomputable def sl (u : ℝ) : ℝ :=
  cl (TauCeti.Real.lemniscateConstant / 2 - u)

theorem sl_def (u : ℝ) : sl u = cl (TauCeti.Real.lemniscateConstant / 2 - u) := rfl

private lemma varpi_pos : 0 < TauCeti.Real.lemniscateConstant :=
  TauCeti.Real.lemniscateConstant_pos

/-- Periodicity `cl (u + 2ϖ) = cl u` for all `u : ℝ`. -/
theorem cl_periodic (u : ℝ) : cl (u + 2 * TauCeti.Real.lemniscateConstant) = cl u := by
  have hp : 0 < 2 * TauCeti.Real.lemniscateConstant := by linarith [varpi_pos]
  have hdiv : (u + 2 * TauCeti.Real.lemniscateConstant) / (2 * TauCeti.Real.lemniscateConstant) =
      u / (2 * TauCeti.Real.lemniscateConstant) + 1 := by
    rw [add_div, div_self hp.ne']
  have hm : (u + 2 * TauCeti.Real.lemniscateConstant) -
      (2 * TauCeti.Real.lemniscateConstant) *
        ↑⌊(u + 2 * TauCeti.Real.lemniscateConstant) / (2 * TauCeti.Real.lemniscateConstant)⌋ =
      u - (2 * TauCeti.Real.lemniscateConstant) * ↑⌊u / (2 * TauCeti.Real.lemniscateConstant)⌋ := by
    rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
    ring
  dsimp [cl]
  rw [hm]

/-- On the principal quarter-period `[0, ϖ / 2]`, `cl u = clBase u`. -/
theorem cl_eq_clBase {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ TauCeti.Real.lemniscateConstant / 2) :
    cl u = clBase u := by
  have hp : 0 < 2 * TauCeti.Real.lemniscateConstant := by linarith [varpi_pos]
  have hfl : ⌊u / (2 * TauCeti.Real.lemniscateConstant)⌋ = 0 := by
    rw [Int.floor_eq_iff, Int.cast_zero, zero_add]
    refine ⟨div_nonneg hu0 hp.le, ?_⟩
    rw [div_lt_one hp]
    linarith [varpi_pos]
  simp [cl, hfl, hu1]

private lemma mod_two_varpi_bounds (u : ℝ) :
    0 ≤ u - (2 * TauCeti.Real.lemniscateConstant) * ↑⌊u / (2 * TauCeti.Real.lemniscateConstant)⌋ ∧
      u - (2 * TauCeti.Real.lemniscateConstant) * ↑⌊u / (2 * TauCeti.Real.lemniscateConstant)⌋ <
        2 * TauCeti.Real.lemniscateConstant := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hp : 0 < 2 * ϖ := by linarith [varpi_pos]
  refine ⟨?_, ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (Int.floor_le (u / (2 * ϖ))) hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at hmul
    linarith
  · have hmul := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (u / (2 * ϖ))) hp
    rw [mul_div_cancel₀ _ hp.ne'] at hmul
    linarith

/-- Evenness `cl (-u) = cl u` for all `u : ℝ`. -/
theorem cl_even (u : ℝ) : cl (-u) = cl u := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := varpi_pos
  have hp : 0 < 2 * ϖ := by linarith
  set m := u - (2 * ϖ) * ↑⌊u / (2 * ϖ)⌋
  obtain ⟨hm0, hm1⟩ : 0 ≤ m ∧ m < 2 * ϖ := mod_two_varpi_bounds u
  rcases eq_or_lt_of_le hm0 with hm_eq0 | hm_pos
  · dsimp [m] at hm_eq0
    set z : ℤ := ⌊u / (2 * ϖ)⌋
    have hdiv_int : (-u) / (2 * ϖ) = ((-z : ℤ) : ℝ) := by
      have h1 : u = (2 * ϖ) * (z : ℝ) := by linarith
      rw [neg_div, h1, mul_div_cancel_left₀ _ hp.ne', Int.cast_neg]
    have hfl_neg : ⌊(-u) / (2 * ϖ)⌋ = -z := by
      rw [hdiv_int, Int.floor_intCast]
    have hm_neg : (-u) - (2 * ϖ) * ↑⌊(-u) / (2 * ϖ)⌋ = 0 := by
      rw [hfl_neg, Int.cast_neg]
      linarith
    dsimp [cl]
    rw [show TauCeti.Real.lemniscateConstant = ϖ from rfl, hm_neg, hm_eq0]
  · have hfl_neg : ⌊(-u) / (2 * ϖ)⌋ = -⌊u / (2 * ϖ)⌋ - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_neg, Int.cast_one]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_lt_iff₀ hp]
        linarith
    have hm_neg : (-u) - (2 * ϖ) * ↑⌊(-u) / (2 * ϖ)⌋ = 2 * ϖ - m := by
      rw [hfl_neg, Int.cast_sub, Int.cast_neg, Int.cast_one]
      dsimp [m]
      ring
    dsimp [cl]
    rw [show TauCeti.Real.lemniscateConstant = ϖ from rfl,
      show u - 2 * ϖ * ↑⌊u / (2 * ϖ)⌋ = m from rfl, hm_neg]
    split_ifs <;> first
      | linarith
      | (congr 1; linarith)
      | (congr 2; linarith)
      | (have h1 : 2 * ϖ - m = TauCeti.Real.lemniscateConstant / 2 := by linarith
         have h2 : m - ϖ = TauCeti.Real.lemniscateConstant / 2 := by linarith
         rw [h1, h2, clBase_half_varpi]; ring)
      | (have h1 : 2 * ϖ - m - ϖ = TauCeti.Real.lemniscateConstant / 2 := by linarith
         have h2 : m = TauCeti.Real.lemniscateConstant / 2 := by linarith
         rw [h1, h2, clBase_half_varpi]; ring)

/-- Half-period sign reversal `cl (u + ϖ) = -cl u` for all `u : ℝ`. -/
theorem cl_half_period (u : ℝ) :
    cl (u + TauCeti.Real.lemniscateConstant) = -cl u := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := varpi_pos
  have hp : 0 < 2 * ϖ := by linarith
  set m := u - (2 * ϖ) * ↑⌊u / (2 * ϖ)⌋
  obtain ⟨hm0, hm1⟩ : 0 ≤ m ∧ m < 2 * ϖ := mod_two_varpi_bounds u
  by_cases hm_lt : m < ϖ
  · have hfl : ⌊(u + ϖ) / (2 * ϖ)⌋ = ⌊u / (2 * ϖ)⌋ := by
      rw [Int.floor_eq_iff]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_lt_iff₀ hp]
        linarith
    have hm_add : (u + ϖ) - (2 * ϖ) * ↑⌊(u + ϖ) / (2 * ϖ)⌋ = m + ϖ := by
      rw [hfl]
      dsimp [m]
      ring
    dsimp [cl]
    rw [show TauCeti.Real.lemniscateConstant = ϖ from rfl,
      show u - 2 * ϖ * ↑⌊u / (2 * ϖ)⌋ = m from rfl, hm_add]
    split_ifs <;> (try rw [neg_neg]) <;> first
      | linarith
      | (congr 1; linarith)
      | (congr 2; linarith)
  · have hm_ge : ϖ ≤ m := not_lt.mp hm_lt
    have hfl : ⌊(u + ϖ) / (2 * ϖ)⌋ = ⌊u / (2 * ϖ)⌋ + 1 := by
      rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ hp]
        linarith
      · rw [div_lt_iff₀ hp]
        linarith
    have hm_add : (u + ϖ) - (2 * ϖ) * ↑⌊(u + ϖ) / (2 * ϖ)⌋ = m - ϖ := by
      rw [hfl, Int.cast_add, Int.cast_one]
      dsimp [m]
      ring
    dsimp [cl]
    rw [show TauCeti.Real.lemniscateConstant = ϖ from rfl,
      show u - 2 * ϖ * ↑⌊u / (2 * ϖ)⌋ = m from rfl, hm_add]
    split_ifs <;> (try rw [neg_neg]) <;> first
      | linarith
      | (congr 1; linarith)
      | (congr 2; linarith)

@[simp]
theorem cl_zero : cl 0 = 1 := by
  have hϖ := varpi_pos
  rw [cl_eq_clBase le_rfl (by linarith), clBase_zero]

@[simp]
theorem cl_half_varpi : cl (TauCeti.Real.lemniscateConstant / 2) = 0 := by
  have hϖ := varpi_pos
  rw [cl_eq_clBase (by linarith) le_rfl, clBase_half_varpi]

@[simp]
theorem cl_varpi : cl TauCeti.Real.lemniscateConstant = -1 := by
  have h := cl_half_period 0
  simpa using h

@[simp]
theorem sl_zero : sl 0 = 0 := by
  simp [sl_def]

@[simp]
theorem sl_half_varpi : sl (TauCeti.Real.lemniscateConstant / 2) = 1 := by
  simp [sl_def]

/-- Oddness `sl (-u) = -sl u` for all `u : ℝ`. -/
theorem sl_odd (u : ℝ) : sl (-u) = -sl u := by
  set ϖ := TauCeti.Real.lemniscateConstant
  rw [sl_def, sl_def,
    show ϖ / 2 - (-u) = -(ϖ / 2 - u) + ϖ by ring,
    cl_half_period, cl_even]

/-- Periodicity `sl (u + 2ϖ) = sl u` for all `u : ℝ`. -/
theorem sl_periodic (u : ℝ) : sl (u + 2 * TauCeti.Real.lemniscateConstant) = sl u := by
  set ϖ := TauCeti.Real.lemniscateConstant
  rw [sl_def, sl_def, show ϖ / 2 - (u + 2 * ϖ) = (ϖ / 2 - u - 2 * ϖ) by ring]
  have hper := cl_periodic (ϖ / 2 - u - 2 * ϖ)
  rw [show ϖ / 2 - u - 2 * ϖ + 2 * ϖ = ϖ / 2 - u by ring] at hper
  exact hper.symm

/-- Half-period sign reversal `sl (u + ϖ) = -sl u` for all `u : ℝ`. -/
theorem sl_half_period (u : ℝ) : sl (u + TauCeti.Real.lemniscateConstant) = -sl u := by
  set ϖ := TauCeti.Real.lemniscateConstant
  rw [sl_def, sl_def, show ϖ / 2 - (u + ϖ) = ϖ / 2 - u - ϖ by ring]
  have h := cl_half_period (ϖ / 2 - u - ϖ)
  rw [show ϖ / 2 - u - ϖ + ϖ = ϖ / 2 - u by ring] at h
  linarith

/-! ### Lemniscate Pythagorean identity (Equation (23)) and counterexample -/

/-- Lemniscate Pythagorean identity (Equation (23), repaired):
for every `u : ℝ`, `cl² u + sl² u + cl² u * sl² u = 1`. -/
theorem cl_sq_add_sl_sq_add_mul_sq (u : ℝ) :
    cl u ^ 2 + sl u ^ 2 + cl u ^ 2 * sl u ^ 2 = 1 := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := varpi_pos
  have hp : 0 < 2 * ϖ := by linarith
  have h_principal : ∀ v ∈ Icc (0 : ℝ) (ϖ / 2),
      cl v ^ 2 + sl v ^ 2 + cl v ^ 2 * sl v ^ 2 = 1 := by
    intro v hv
    rw [cl_eq_clBase hv.1 hv.2, sl_def,
      cl_eq_clBase (by linarith [hv.2]) (by linarith [hv.1]),
      clBase_compl_sq hv.1 hv.2]
    have h1p : 1 + clBase v ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  set m := u - (2 * ϖ) * ↑⌊u / (2 * ϖ)⌋
  obtain ⟨hm0, hm1⟩ : 0 ≤ m ∧ m < 2 * ϖ := mod_two_varpi_bounds u
  have hu_eq : u = m + (2 * ϖ) * ↑⌊u / (2 * ϖ)⌋ := by
    dsimp [m]
    ring
  have hshift_nat : ∀ n : ℕ, ∀ x : ℝ,
      cl (x + (2 * ϖ) * (n : ℝ)) = cl x ∧ sl (x + (2 * ϖ) * (n : ℝ)) = sl x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
        intro x
        rw [Nat.cast_succ,
          show x + 2 * ϖ * ((n : ℝ) + 1) = (x + 2 * ϖ * (n : ℝ)) + 2 * ϖ by ring,
          cl_periodic, sl_periodic]
        exact ih x
  have hshift : ∀ k : ℤ, ∀ x : ℝ,
      cl (x + (2 * ϖ) * ↑k) = cl x ∧ sl (x + (2 * ϖ) * ↑k) = sl x := by
    intro k x
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hshift_nat n x
    · push_cast
      have h1 := (hshift_nat n (x + 2 * ϖ * -(n : ℝ))).1
      have h2 := (hshift_nat n (x + 2 * ϖ * -(n : ℝ))).2
      have heq : x + 2 * ϖ * -(n : ℝ) + 2 * ϖ * (n : ℝ) = x := by ring
      rw [heq] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
  rw [hu_eq, (hshift ⌊u / (2 * ϖ)⌋ m).1, (hshift ⌊u / (2 * ϖ)⌋ m).2]
  by_cases hm_half : m ≤ ϖ / 2
  · exact h_principal m ⟨hm0, hm_half⟩
  · by_cases hm_pi : m ≤ ϖ
    · have h1 := h_principal (ϖ - m) ⟨by linarith, by linarith⟩
      have hcl : cl m = -cl (ϖ - m) := by
        have := cl_half_period (ϖ - m)
        have h2 : ϖ - m + ϖ = 2 * ϖ - m := by ring
        rw [h2, ← cl_even, show -(2 * ϖ - m) = m - 2 * ϖ by ring] at this
        have hper := cl_periodic (m - 2 * ϖ)
        have h3 : m - 2 * ϖ + 2 * ϖ = m := by ring
        rw [h3] at hper
        linarith
      have hsl : sl m = sl (ϖ - m) := by
        rw [sl_def, sl_def, ← cl_even (ϖ / 2 - (ϖ - m)),
          show -(ϖ / 2 - (ϖ - m)) = ϖ / 2 - m by ring]
      rw [hcl, hsl]
      linarith [show (-cl (ϖ - m)) ^ 2 = cl (ϖ - m) ^ 2 by ring]
    · by_cases hm_3half : m ≤ 3 * ϖ / 2
      · have h1 := h_principal (m - ϖ) ⟨by linarith, by linarith⟩
        have hcl : cl m = -cl (m - ϖ) := by
          have := cl_half_period (m - ϖ)
          have h2 : m - ϖ + ϖ = m := by ring
          rw [h2] at this
          exact this
        have hsl : sl m = -sl (m - ϖ) := by
          have := sl_half_period (m - ϖ)
          have h2 : m - ϖ + ϖ = m := by ring
          rw [h2] at this
          exact this
        rw [hcl, hsl]
        linarith [show (-cl (m - ϖ)) ^ 2 = cl (m - ϖ) ^ 2 by ring,
          show (-sl (m - ϖ)) ^ 2 = sl (m - ϖ) ^ 2 by ring]
      · have h1 := h_principal (2 * ϖ - m) ⟨by linarith, by linarith⟩
        have hcl : cl m = cl (2 * ϖ - m) := by
          rw [← cl_even (2 * ϖ - m), show -(2 * ϖ - m) = m - 2 * ϖ by ring]
          have hper := cl_periodic (m - 2 * ϖ)
          have h2 : m - 2 * ϖ + 2 * ϖ = m := by ring
          rw [h2] at hper
          exact hper
        have hsl : sl m = -sl (2 * ϖ - m) := by
          rw [sl_def, sl_def, ← cl_even (ϖ / 2 - (2 * ϖ - m)),
            show -(ϖ / 2 - (2 * ϖ - m)) = (ϖ / 2 - m - ϖ) + 2 * ϖ by ring,
            cl_periodic]
          have h := cl_half_period (ϖ / 2 - m - ϖ)
          rw [show ϖ / 2 - m - ϖ + ϖ = ϖ / 2 - m by ring] at h
          linarith
        rw [hcl, hsl]
        linarith [show (-sl (2 * ϖ - m)) ^ 2 = sl (2 * ϖ - m) ^ 2 by ring]

/-- Explicit counterexample at `u = ϖ / 4` showing that the un-squared literal formula
`cl² u + sl² u + cl u * sl u = 1` printed in Equation (23) of
`lemni_squircle_v7.tex` is false (the true value at `u = ϖ / 4` is `3 √2 - 3 ≈ 1.24264 ≠ 1`). -/
theorem lemni_pythagorean_literal_counterexample :
    let u := TauCeti.Real.lemniscateConstant / 4
    cl u ^ 2 + sl u ^ 2 + cl u * sl u ≠ 1 := by
  intro u
  have hϖ : 0 < TauCeti.Real.lemniscateConstant := varpi_pos
  have hsl : sl u = cl u := by
    dsimp [u]
    rw [sl_def]
    congr 1
    ring
  have hcl_nn : 0 ≤ cl u := by
    dsimp [u]
    rw [cl_eq_clBase (by linarith) (by linarith)]
    exact (clBase_mem_Icc (by linarith) (by linarith)).1
  have hpyth := cl_sq_add_sl_sq_add_mul_sq u
  rw [hsl] at hpyth
  have hsq : cl u ^ 2 = √2 - 1 := by
    have hquad : (cl u ^ 2 + 1) ^ 2 = 2 := by linarith
    have hpos : 0 ≤ cl u ^ 2 + 1 := by positivity
    have hroot : cl u ^ 2 + 1 = √2 := by
      have h1 := congr_arg Real.sqrt hquad
      rwa [Real.sqrt_sq hpos] at h1
    linarith
  rw [hsl]
  intro heq
  have h3 : 3 * √2 = 4 := by
    have h4 : 3 * cl u ^ 2 = 1 := by linarith
    rw [hsq] at h4
    linarith
  have hsq3 := congr_arg (fun x : ℝ ↦ x ^ 2) h3
  rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq3
  norm_num at hsq3

end Papers.arxiv_2411_19864
