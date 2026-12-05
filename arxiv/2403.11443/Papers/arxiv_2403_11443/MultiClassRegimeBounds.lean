module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipayan Banerjee, Alan Erera, Alejandro
   Toriello, "On Linear Threshold Policies for Continuous-Time Dynamic Yield Management",
   arXiv:2403.11443, https://arxiv.org/abs/2403.11443. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11443.MultiClassMeasurability

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multi-Class Pushforward Integrals and Low/High Regime Regret Bounds

Pushforward integral identities (`setIntegral_abs_finalExtInv_finsetSum`), upper-exit sample-path
characterizations (`coneUpperPreSet_samplePath_eq`), and uniform regret bounds in the low regime
(`n < β₀ * T`, `multi_regret_bound_low`) and high regime (`β_{K - 2} * T < n`,
`multi_regret_bound_high`) for Section 3 of Banerjee, Erera, and Toriello (`arXiv:2403.11443v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.11443».setIntegral_abs_finalExtInv_finsetSum`,
  `Papers.«arxiv-2403.11443».multiLtEvalList_zero_preCut_irrel`,
  `Papers.«arxiv-2403.11443».coneUpperPreSet_samplePath_eq`.
- `Papers.«arxiv-2403.11443».multi_regret_bound_low`,
  `Papers.«arxiv-2403.11443».multi_regret_bound_high`.

## Source correspondence & errata

- `_main.tex` (`arXiv:2403.11443v1`, Section 3, lines 449–476).
- Uses the repaired upper threshold index `β_{K - 1}` (`β ⟨K - 2, _⟩`) from
  `Errata.erratum_line471_repaired`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_11443

/-! ### 1. Pushforward Integrals, Upper Cone Sample-Path, and Below-Line Pre-Sets -/

/-- Pushforward of `∫ ω ∈ pair ⁻¹' S, |finalExtInv β (pair ω).1 (pair ω).2 T z₀|` along disjoint
class-subset sums `(∑ i ∈ I, ω i, ∑ j ∈ J, ω j)` equals the canonical two-class integral over `S`.
-/
theorem setIntegral_abs_finalExtInv_finsetSum {K : ℕ} (lam : Fin K → ℝ≥0)
    {I J : Finset (Fin K)} (hIJ : Disjoint I J) (β : ℝ) (T : ℝ≥0) (z₀ : ℤ)
    {S : Set (Measure ℝ≥0 × Measure ℝ≥0)} (hS : MeasurableSet S) :
    ∫ ω in (fun ω : Fin K → Measure ℝ≥0 ↦ (∑ i ∈ I, ω i, ∑ j ∈ J, ω j)) ⁻¹' S,
        |(finalExtInv β (∑ i ∈ I, ω i) (∑ j ∈ J, ω j) T z₀ : ℝ)|
        ∂canonicalMultiClassMeasure K lam =
      ∫ p in S, |(finalExtInv β p.1 p.2 T z₀ : ℝ)|
        ∂canonicalTwoClassMeasure (∑ i ∈ I, lam i) (∑ j ∈ J, lam j) := by
  let P := canonicalMultiClassMeasure K lam
  let P2 := canonicalTwoClassMeasure (∑ i ∈ I, lam i) (∑ j ∈ J, lam j)
  let pair : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (∑ i ∈ I, ω i, ∑ j ∈ J, ω j)
  have hlaw := hasLaw_pair_canonicalTwoClass_finsetSum K lam hIJ
  have hpair_meas : Measurable pair :=
    (measurable_finsetSum_measure I).prodMk (measurable_finsetSum_measure J)
  have hint : Integrable (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
      |(finalExtInv β p.1 p.2 T z₀ : ℝ)|) P2 :=
    integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
      (isPoissonRandomMeasure_snd_canonicalTwoClass _ _)
      (indepFun_canonicalTwoClass _ _) β T z₀
  rw [← integral_indicator (hS.preimage hpair_meas), ← integral_indicator hS]
  have hind_comp : (pair ⁻¹' S).indicator
      (fun ω ↦ |(finalExtInv β (pair ω).1 (pair ω).2 T z₀ : ℝ)|) =
      fun ω ↦ (S.indicator (fun p : Measure ℝ≥0 × Measure ℝ≥0 ↦
        |(finalExtInv β p.1 p.2 T z₀ : ℝ)|)) (pair ω) := by
    ext ω; by_cases h : pair ω ∈ S <;> simp [h]
  rw [hind_comp, ← hlaw.map_eq]
  exact (integral_map hpair_meas.aemeasurable
    ((hlaw.map_eq.symm ▸ (hint.indicator hS).aestronglyMeasurable))).symm

/-- When the switch time is `U = 0`, `preCut` does not affect `multiLtEvalList` on simple
multi-class configurations. -/
theorem multiLtEvalList_zero_preCut_irrel {K : ℕ} {μ : Fin K → Measure ℝ≥0}
    (hcfg : IsSimpleMultiClassConfig K μ) (T : ℝ≥0) (preCut cut : ℕ) (β_cut : ℝ) (z₀ : ℤ) :
    multiLtEvalList T 0 preCut cut β_cut z₀ (multiArrivalEvents K μ T) =
      multiLtEvalList T 0 cut cut β_cut z₀ (multiArrivalEvents K μ T) := by
  have hL : ∀ ev ∈ multiArrivalEvents K μ T, 0 < ev.1 :=
    fun ev hev ↦ ((mem_multiArrivalEvents_iff hcfg T ev).mp hev).1.1
  rw [multiLtEvalList_def, multiLtEvalList_def]
  generalize multiArrivalEvents K μ T = L at hL ⊢
  generalize (z₀.toNat, z₀, fun _ : Fin K ↦ (0 : ℕ)) = st
  induction L generalizing st with
  | nil => rfl
  | cons ev rest ih =>
    have hev0 : ¬ ev.1 ≤ 0 := not_le.mpr (hL ev List.mem_cons_self)
    rw [List.foldl_cons, List.foldl_cons, multiLtStep_def, multiLtStep_def]
    simp only [hev0, ↓reduceIte]
    exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem ev hx)) _

/-- Two-class sample-path height at upper-boundary cone exit time `hitGridRem β_hi m`. -/
theorem coneUpperPreSet_samplePath_eq {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β_lo β_hi : ℝ} (hβ_hi : 0 < β_hi)
    {n : ℕ} {T : ℝ≥0} (hhi : (n : ℝ) < β_hi * (T : ℝ)) {m : ℕ} (hm : m ∈ Finset.Icc 1 n)
    (hmem : (μ₁, μ₂) ∈ coneUpperPreSet β_lo β_hi n T m)
    (hna : μ₂ {hitGridElapsed β_hi T m} = 0) :
    samplePath β_hi n μ₁ μ₂ T (hitGridRem β_hi m) = (m : ℤ) := by
  have := hcfg.1
  rw [Finset.mem_Icc] at hm
  rw [coneUpperPreSet_def] at hmem
  rcases hmem with ⟨hle_m, hgt_q, _⟩; dsimp only at hle_m hgt_q
  obtain ⟨_, hrem_lt, _, hsub_m⟩ := hitGridRem_props hβ_hi m hhi hm.1 hm.2
  have hel_le_T : hitGridElapsed β_hi T m ≤ T := by rw [hitGridElapsed_def]; exact tsub_le_self
  have heq_cnt : arrivalCount μ₁ (hitGridElapsed β_hi T m) = n - m := by
    rcases eq_or_lt_of_le hm.2 with rfl | hmlt
    · simp only [tsub_self] at hle_m ⊢; exact Nat.eq_zero_of_le_zero hle_m
    · have hgt := hgt_q (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hmlt⟩)
      have hel_le : hitGridElapsed β_hi T (m + 1) ≤ hitGridElapsed β_hi T m := by
        simp only [hitGridElapsed_def, hitGridRem_def]
        exact tsub_le_tsub_left
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
      have hmono := arrivalCount_mono (μ := μ₁) hel_le; omega
  have hbelow_hi : ∀ u < hitGridElapsed β_hi T m,
      (n : ℝ) - (arrivalCount μ₁ u : ℝ) < β_hi * (T - u : ℝ≥0) := by
    intro u hu; by_contra! hge
    have hcnt_le : arrivalCount μ₁ u ≤ n - m := heq_cnt ▸ arrivalCount_mono hu.le
    set q : ℕ := n - arrivalCount μ₁ u
    have hqR : (q : ℝ) = (n : ℝ) - (arrivalCount μ₁ u : ℝ) := by
      dsimp only [q]; rw [Nat.cast_sub (by omega)]
    have hq_ne_m : q ≠ m := by
      intro hqm
      have hrem_m : ((T - u : ℝ≥0) : ℝ) ≤ (hitGridRem β_hi m : ℝ) := by
        rw [hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_hi hβ_hi.le, NNReal.coe_natCast]
        exact (le_div_iff₀ hβ_hi).mpr (by rw [← hqm]; linarith)
      rw [NNReal.coe_sub (hu.le.trans hel_le_T)] at hrem_m
      exact hu.not_ge (NNReal.coe_le_coe.mp
        (by rw [hitGridElapsed_def, NNReal.coe_sub hrem_lt.le]; linarith))
    obtain ⟨_, hq_lt_T, _, _⟩ := hitGridRem_props hβ_hi q hhi (by omega) (by omega)
    have hq_le_u : hitGridElapsed β_hi T q ≤ u := by
      rw [hitGridElapsed_def, ← NNReal.coe_le_coe, NNReal.coe_sub hq_lt_T.le,
        hitGridRem_def, NNReal.coe_div, Real.coe_toNNReal β_hi hβ_hi.le, NNReal.coe_natCast]
      have hrem_q : ((T - u : ℝ≥0) : ℝ) ≤ (q : ℝ) / β_hi := (le_div_iff₀ hβ_hi).mpr (by linarith)
      rw [NNReal.coe_sub (hu.le.trans hel_le_T)] at hrem_q; linarith
    have := hgt_q q (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have := arrivalCount_mono (μ := μ₁) hq_le_u; omega
  rw [samplePath_def, ← hitGridElapsed_def]
  have hon : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ (hitGridElapsed β_hi T m) →
      (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β_hi * ((T : ℝ) - (v : ℝ)) := by
    intro v hv
    have hspec_v := (mem_arrivalEvents_iff hcfg (hitGridElapsed β_hi T m) (v, false)).mp hv
    have hv_lt : v < hitGridElapsed β_hi T m := lt_of_le_of_ne hspec_v.1.2 fun h ↦ by
      subst h; simp only [Bool.cond_false] at hspec_v; rw [hna] at hspec_v
      exact zero_ne_one hspec_v.2
    have hTv : ((T - v : ℝ≥0) : ℝ) = (T : ℝ) - (v : ℝ) :=
      NNReal.coe_sub (hv_lt.le.trans hel_le_T)
    simpa [hTv] using hbelow_hi v hv_lt
  rw [ltEvalList_no_online_of_below' hcfg β_hi n T (hitGridElapsed β_hi T m) hon, heq_cnt]; omega

private def mcBelowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    Set (Measure ℝ≥0 × Measure ℝ≥0) :=
  {p | arrivalCount p.1 (hitGridElapsed β T m) ≤ n - m ∧
    ∀ k ∈ Finset.Icc (m + 1) n, n - k < arrivalCount p.1 (hitGridElapsed β T k)}

private theorem measurableSet_mcBelowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    MeasurableSet (mcBelowHitPreSet β n T m) := by
  have hset : mcBelowHitPreSet β n T m =
      {p : Measure ℝ≥0 × Measure ℝ≥0 | arrivalCount p.1 (hitGridElapsed β T m) ≤ n - m} ∩
      ⋂ k ∈ Finset.Icc (m + 1) n,
        {p : Measure ℝ≥0 × Measure ℝ≥0 | n - k < arrivalCount p.1 (hitGridElapsed β T k)} := by
    ext p; simp [mcBelowHitPreSet]
  rw [hset]
  exact (measurableSet_le ((measurable_arrivalCount_at' _).comp measurable_fst)
    measurable_const).inter (Finset.measurableSet_biInter _ fun _ _ ↦
      measurableSet_lt measurable_const ((measurable_arrivalCount_at' _).comp measurable_fst))

private theorem preimage_restrict_mcBelowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) (m : ℕ) :
    {ω : Measure ℝ≥0 × Measure ℝ≥0 |
      (ω.1.restrict (Set.Ioc 0 (hitGridElapsed β T m)),
        ω.2.restrict (Set.Ioc 0 (hitGridElapsed β T m))) ∈ mcBelowHitPreSet β n T m} =
    mcBelowHitPreSet β n T m := by
  ext ω; simp only [mcBelowHitPreSet, Set.mem_ofPred_eq, arrivalCount_def,
    Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
  refine and_congr_right fun _ ↦ forall₂_congr fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hel_le : hitGridElapsed β T k ≤ hitGridElapsed β T m := by
    simp only [hitGridElapsed_def, hitGridRem_def]
    exact tsub_le_tsub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
  rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hel_le)]

private theorem pairwiseDisjoint_mcBelowHitPreSet (β : ℝ) (n : ℕ) (T : ℝ≥0) :
    Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ) (mcBelowHitPreSet β n T) := by
  intro m₁ hm₁ m₂ hm₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h1.2 m₂ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₂).2⟩)).not_ge h2.1
  · exact (h2.2 m₁ (Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp hm₁).2⟩)).not_ge h1.1

private theorem mcBelowHitPreSet_char {μ₁ μ₂ : Measure ℝ≥0}
    (hcfg : IsSimpleDisjointConfig μ₁ μ₂) {β : ℝ} (hβ : 0 < β) {n : ℕ} {T : ℝ≥0}
    (hn : (n : ℝ) < β * (T : ℝ)) (hnoatom : ∀ m ∈ Finset.Icc 1 n, μ₂ {hitGridElapsed β T m} = 0) :
    ((μ₁, μ₂) ∉ ⋃ m ∈ Finset.Icc 1 n, mcBelowHitPreSet β n T m →
      ∀ t ∈ Set.Ioc (0 : ℝ≥0) T, (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) < β * (t : ℝ)) ∧
    (∀ m ∈ Finset.Icc 1 n, (μ₁, μ₂) ∈ mcBelowHitPreSet β n T m →
      samplePath β n μ₁ μ₂ T (hitGridRem β m) = (m : ℤ)) := by
  have := hcfg.1; constructor
  · intro hnot t ⟨ht0, _⟩
    have hall_gt : ∀ m ∈ Finset.Icc 1 n, n - m < arrivalCount μ₁ (hitGridElapsed β T m) := by
      by_contra! hex; rcases hex with ⟨m, hm, hle⟩
      let S := (Finset.Icc 1 n).filter (fun m ↦ arrivalCount μ₁ (hitGridElapsed β T m) ≤ n - m)
      have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hle⟩⟩
      obtain ⟨hmStar_Icc, hmStar_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
      refine hnot (Set.mem_iUnion₂.mpr ⟨S.max' hSne, hmStar_Icc, hmStar_le, fun k hk ↦ ?_⟩)
      by_contra! hle_k; dsimp only at hle_k
      have hk_Icc : k ∈ Finset.Icc 1 n := by rw [Finset.mem_Icc] at hk hmStar_Icc ⊢; omega
      have hk_le_max := Finset.le_max' S k (Finset.mem_filter.mpr ⟨hk_Icc, hle_k⟩)
      rw [Finset.mem_Icc] at hk; omega
    by_contra! hge
    have hltR : (0 : ℝ) < (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) :=
      (mul_pos hβ (NNReal.coe_pos.mpr ht0)).trans_le hge
    have hcnt_lt_n : arrivalCount μ₁ (T - t) < n := by
      have hltZ : (arrivalCount μ₁ (T - t) : ℤ) < (n : ℤ) := by exact_mod_cast sub_pos.mp hltR
      omega
    set k : ℕ := n - arrivalCount μ₁ (T - t)
    obtain ⟨_, _, hmul_k, _⟩ := hitGridRem_props hβ k hn (by omega) (by omega)
    have hkR : (k : ℝ) = (n : ℝ) - (arrivalCount μ₁ (T - t) : ℝ) := by
      have hk_eqR : (k : ℝ) + (arrivalCount μ₁ (T - t) : ℝ) = (n : ℝ) := by
        exact_mod_cast (by omega : k + arrivalCount μ₁ (T - t) = n)
      linarith
    have ht_le_tk : t ≤ hitGridRem β k :=
      NNReal.coe_le_coe.mp (le_of_mul_le_mul_left (by linarith) hβ)
    have hle_k : hitGridElapsed β T k ≤ T - t := by
      rw [hitGridElapsed_def]; exact tsub_le_tsub_left ht_le_tk T
    have hmono_k : arrivalCount μ₁ (hitGridElapsed β T k) ≤ arrivalCount μ₁ (T - t) :=
      arrivalCount_mono (μ := μ₁) hle_k
    have := hall_gt k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
  · intro m hm ⟨hle_m, hgt_k⟩; rw [Finset.mem_Icc] at hm; dsimp only at hle_m hgt_k
    obtain ⟨_, ht_lt, _, _⟩ := hitGridRem_props hβ m hn hm.1 hm.2
    have heq_cnt : arrivalCount μ₁ (hitGridElapsed β T m) = n - m := by
      rcases eq_or_lt_of_le hm.2 with rfl | hmlt
      · simp only [tsub_self] at hle_m ⊢; exact Nat.eq_zero_of_le_zero hle_m
      · have hgt := hgt_k (m + 1) (Finset.mem_Icc.mpr ⟨le_rfl, hmlt⟩)
        have hel_le : hitGridElapsed β T (m + 1) ≤ hitGridElapsed β T m := by
          simp only [hitGridElapsed_def, hitGridRem_def]
          exact tsub_le_tsub_left
            (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le) T
        have hmono := arrivalCount_mono (μ := μ₁) hel_le; omega
    have hbelow_v : ∀ v : ℝ≥0, (v, false) ∈ arrivalEvents μ₁ μ₂ (hitGridElapsed β T m) →
        (n : ℝ) - (arrivalCount μ₁ v : ℝ) < β * ((T : ℝ) - (v : ℝ)) := by
      intro v hv
      obtain ⟨⟨_, hvu⟩, hv_mu₂⟩ :=
        (mem_arrivalEvents_iff hcfg (hitGridElapsed β T m) (v, false)).mp hv
      have hv_ne : v ≠ hitGridElapsed β T m := fun h ↦ by
        subst h; simp only [Bool.cond_false, hnoatom m (Finset.mem_Icc.mpr hm)] at hv_mu₂
        exact zero_ne_one hv_mu₂
      have hv_lt : v < hitGridElapsed β T m := lt_of_le_of_ne hvu hv_ne
      by_contra! hge
      have hrem_gt : (hitGridRem β m : ℝ) < (T : ℝ) - (v : ℝ) := by
        have hvR : (v : ℝ) < (hitGridElapsed β T m : ℝ) := NNReal.coe_lt_coe.mpr hv_lt
        rw [hitGridElapsed_def, NNReal.coe_sub ht_lt.le] at hvR; linarith
      have hm_lt_diff : (m : ℝ) < (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
        linarith [mul_lt_mul_of_pos_left hrem_gt hβ]
      have hcnt_lt : arrivalCount μ₁ v < n - m := by
        have hZ : (m : ℤ) < (n : ℤ) - (arrivalCount μ₁ v : ℤ) := by exact_mod_cast hm_lt_diff
        omega
      set k : ℕ := n - arrivalCount μ₁ v
      obtain ⟨_, htk_lt, hmul_k, _⟩ := hitGridRem_props hβ k hn (by omega) (by omega)
      have hkR : (k : ℝ) = (n : ℝ) - (arrivalCount μ₁ v : ℝ) := by
        have hk_eqR : (k : ℝ) + (arrivalCount μ₁ v : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : k + arrivalCount μ₁ v = n)
        linarith
      have hrem_le_tk : (T : ℝ) - (v : ℝ) ≤ (hitGridRem β k : ℝ) :=
        le_of_mul_le_mul_left (by linarith) hβ
      have huk_le_v : hitGridElapsed β T k ≤ v := NNReal.coe_le_coe.mp (by
        rw [hitGridElapsed_def, NNReal.coe_sub htk_lt.le]; linarith)
      have := arrivalCount_mono (μ := μ₁) huk_le_v
      have := hgt_k k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩); omega
    rw [samplePath_def, ← hitGridElapsed_def]
    rw [ltEvalList_no_online_of_below' hcfg β n T (hitGridElapsed β T m) hbelow_v, heq_cnt]; omega

/-! ### 2. Low-Regime and High-Regime Multi-Class Regret Bounds -/

/-- Low-regime multi-class regret bound (`n < β₀ * T`): `multiRegret K p lam β n T ≤ p₀ * η₀`. -/
theorem multi_regret_bound_low {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) {η₀ : ℝ} (hη₀_nn : 0 ≤ η₀)
    (hη₀ : ∀ m : ℕ, expectedFinalAbsPos (lam ⟨0, by omega⟩) (lam ⟨1, by omega⟩)
      (β ⟨0, by omega⟩) (m : ℤ) ((m : ℝ≥0) / Real.toNNReal (β ⟨0, by omega⟩)) ≤ η₀)
    {n : ℕ} {T : ℝ≥0} (hlow : (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ)) :
    multiRegret K p lam β n T ≤ p ⟨0, by omega⟩ * η₀ := by
  let P := canonicalMultiClassMeasure K lam
  let β₀ := β ⟨0, by omega⟩
  have hβ₀_pos : 0 < β₀ := (strictMono_of_isValid hlam hβ).2 ⟨0, by omega⟩
  let I₀ : Finset (Fin K) := {⟨0, by omega⟩}
  let J₀ : Finset (Fin K) := {⟨1, by omega⟩}
  have hdisj : Disjoint I₀ J₀ := Finset.disjoint_singleton.mpr (Fin.ne_of_val_ne Nat.zero_ne_one)
  let pair : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
    fun ω ↦ (∑ i ∈ I₀, ω i, ∑ j ∈ J₀, ω j)
  let P2 := canonicalTwoClassMeasure (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j)
  have hpair_eq (ω : Fin K → Measure ℝ≥0) : pair ω = (ω ⟨0, by omega⟩, ω ⟨1, by omega⟩) := by
    simp [pair, I₀, J₀]
  have hpair_meas : Measurable pair :=
    (measurable_finsetSum_measure I₀).prodMk (measurable_finsetSum_measure J₀)
  let F2 : Set (Measure ℝ≥0 × Measure ℝ≥0) := ⋃ m ∈ Finset.Icc 1 n, mcBelowHitPreSet β₀ n T m
  have hF2_meas : MeasurableSet F2 :=
    Finset.measurableSet_biUnion _ fun m _ ↦ measurableSet_mcBelowHitPreSet β₀ n T m
  let F : Set (Fin K → Measure ℝ≥0) := pair ⁻¹' F2
  have hF_meas : MeasurableSet F := hF2_meas.preimage hpair_meas
  have hae_na : ∀ᵐ ω ∂P, ∀ m ∈ Finset.Icc 1 n, ω ⟨1, by omega⟩ {hitGridElapsed β₀ T m} = 0 :=
    ae_finset_forall_multi _ fun m _ ↦ ae_singleton_zero
      (isPoissonRandomMeasure_coord_canonicalMultiClass K lam ⟨1, by omega⟩) _
  have hreg_ae : (fun ω ↦ multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ≤ᵐ[P]
      fun ω ↦ p ⟨0, by omega⟩ * F.indicator
        (fun ω ↦ |(finalExtInv β₀ (pair ω).1 (pair ω).2 T n : ℝ)|) ω := by
    filter_upwards [ae_isSimpleMultiClassConfig K lam, hae_na] with ω hcfg hna
    have hcfg2 : IsSimpleDisjointConfig (ω ⟨0, by omega⟩) (ω ⟨1, by omega⟩) := by
      simpa [I₀, J₀] using isSimpleDisjointConfig_finsetSum hcfg hdisj
    by_cases hmem : ω ∈ F
    · rw [Set.indicator_of_mem hmem]
      have hpol_eq : (multiLTPolicy K β n ω T).2.1 =
          finalExtInv β₀ (pair ω).1 (pair ω).2 T n := by
        rw [multiLTPolicy_def, multiRegimeParams_def]; simp only [hK, ↓reduceDIte, hlow, ↓reduceIte]
        have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : 0 + 1 < K) β₀ n T
        have hI : (Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ 0) = {⟨0, by omega⟩} := by
          ext i; simp [Fin.ext_iff]
        simp only [hI, Finset.sum_singleton] at hcpl
        have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
        rw [hpair_eq, finalExtInv_def]; exact h2
      exact hpol_eq ▸ multi_pathwise_regret_le_mul_abs hK hp_nn hp_anti β n ω T
    · rw [Set.indicator_of_notMem hmem, mul_zero]
      have hnot2 : (ω ⟨0, by omega⟩, ω ⟨1, by omega⟩) ∉ F2 := fun h ↦ hmem (by
        change pair ω ∈ F2; rwa [hpair_eq])
      have hbelow := (mcBelowHitPreSet_char hcfg2 hβ₀_pos hlow hna).1 hnot2
      rw [multiPolicyRevenue_low_eq_hindsight hK hcfg p β hlow hbelow, sub_self]
  have hint_abs : Integrable (fun ω ↦ |(finalExtInv β₀ (pair ω).1 (pair ω).2 T n : ℝ)|) P := by
    have hint2 := integrable_abs_finalExtInv
      (isPoissonRandomMeasure_fst_canonicalTwoClass (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j))
      (isPoissonRandomMeasure_snd_canonicalTwoClass (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j))
      (indepFun_canonicalTwoClass _ _) β₀ T n
    exact (hasLaw_pair_canonicalTwoClass_finsetSum K lam hdisj).integrable_comp hint2
  have h1 : multiRegret K p lam β n T ≤
      p ⟨0, by omega⟩ * ∫ ω, F.indicator (fun ω ↦ |(finalExtInv β₀ (pair ω).1 (pair ω).2 T n : ℝ)|)
        ω ∂P := by
    rw [multiRegret_def, ← integral_const_mul]
    exact integral_mono_ae
      (integrable_multiHindsight_sub_multiPolicyRevenue hK hp_nn hp_anti hlam hβ n T)
      ((hint_abs.indicator hF_meas).const_mul (p ⟨0, by omega⟩)) hreg_ae
  have h2 : ∫ ω, F.indicator (fun ω ↦ |(finalExtInv β₀ (pair ω).1 (pair ω).2 T n : ℝ)|) ω ∂P =
      ∫ q in F2, |(finalExtInv β₀ q.1 q.2 T n : ℝ)| ∂P2 := by
    rw [integral_indicator hF_meas]
    exact setIntegral_abs_finalExtInv_finsetSum lam hdisj β₀ T n hF2_meas
  have hint2 : Integrable (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦ |(finalExtInv β₀ q.1 q.2 T n : ℝ)|)
      P2 := integrable_abs_finalExtInv (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
        (isPoissonRandomMeasure_snd_canonicalTwoClass _ _) (indepFun_canonicalTwoClass _ _) β₀ T n
  have hdisj2 := pairwiseDisjoint_mcBelowHitPreSet β₀ n T
  have h3 : ∀ m ∈ Finset.Icc 1 n,
      ∫ q in mcBelowHitPreSet β₀ n T m, |(finalExtInv β₀ q.1 q.2 T n : ℝ)| ∂P2 ≤
        P2.real (mcBelowHitPreSet β₀ n T m) * η₀ := by
    intro m hm; have hm' := Finset.mem_Icc.mp hm
    obtain ⟨_, _, _, hT_sub⟩ := hitGridRem_props hβ₀_pos m hlow hm'.1 hm'.2
    have hel_le_T : hitGridElapsed β₀ T m ≤ T := by rw [hitGridElapsed_def]; exact tsub_le_self
    have hpre := preimage_restrict_mcBelowHitPreSet β₀ n T m
    have heq_int := setIntegral_abs_finalExtInv_eq_mul (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j)
      β₀ (hitGridElapsed β₀ T m) T (n : ℤ) (m : ℤ) (measurableSet_mcBelowHitPreSet β₀ n T m) (by
        have hM₁ := isPoissonRandomMeasure_fst_canonicalTwoClass (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j)
        have hM₂ := isPoissonRandomMeasure_snd_canonicalTwoClass (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j)
        have hind := indepFun_canonicalTwoClass (∑ i ∈ I₀, lam i) (∑ j ∈ J₀, lam j)
        have hae2 : ∀ᵐ q ∂P2, ∀ k ∈ Finset.Icc 1 n, q.2 {hitGridElapsed β₀ T k} = 0 :=
          ae_finset_forall_multi _ fun k _ ↦ ae_singleton_zero hM₂ _
        filter_upwards [ae_isSimpleDisjointConfig hM₁ hM₂ hind, hae2] with q hcfg2 hna2 hq
        have hq' : q ∈ mcBelowHitPreSet β₀ n T m := by rwa [← hpre]
        rw [finalExtInv_eq_shift_samplePath hcfg2 β₀ (a := hitGridElapsed β₀ T m) hel_le_T n,
          hT_sub, (mcBelowHitPreSet_char hcfg2 hβ₀_pos hlow hna2).2 m hm hq'])
    rw [hpre, hT_sub] at heq_int
    change ∫ q in mcBelowHitPreSet β₀ n T m, |(finalExtInv β₀ q.1 q.2 T n : ℝ)| ∂P2 ≤ _
    rw [heq_int]
    have hlam0 : (∑ i ∈ I₀, lam i) = lam ⟨0, by omega⟩ := by simp [I₀]
    have hlam1 : (∑ j ∈ J₀, lam j) = lam ⟨1, by omega⟩ := by simp [J₀]
    dsimp only [P2, β₀]
    rw [hlam0, hlam1, hitGridRem_def]
    exact mul_le_mul_of_nonneg_left (hη₀ m) measureReal_nonneg
  have h4 : ∫ q in F2, |(finalExtInv β₀ q.1 q.2 T n : ℝ)| ∂P2 ≤ η₀ := by
    rw [show F2 = ⋃ m ∈ Finset.Icc 1 n, mcBelowHitPreSet β₀ n T m from rfl,
      integral_biUnion_finset (Finset.Icc 1 n) (fun m _ ↦ measurableSet_mcBelowHitPreSet β₀ n T m)
        hdisj2 (fun _ _ ↦ hint2.integrableOn)]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.sum_mul, ← measureReal_biUnion_finset hdisj2
      (fun m _ ↦ measurableSet_mcBelowHitPreSet β₀ n T m)]
    exact mul_le_of_le_one_left hη₀_nn (by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.symm ▸ h4) (hp_nn ⟨0, by omega⟩))

/-- High-regime multi-class regret bound (`β_{K - 2} * T < n`):
`multiRegret K p lam β n T ≤ p₀ * η_hat`. -/
theorem multi_regret_bound_high {K : ℕ} (hK : 2 < K) {p : Fin K → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_anti : Antitone p) {lam : Fin K → ℝ≥0} (hlam : ∀ i, 0 < lam i) {β : Fin (K - 1) → ℝ}
    (hβ : IsValidMultiClassThresholds K (fun i ↦ (lam i : ℝ)) β) {η_hat : ℝ} (hη_nn : 0 ≤ η_hat)
    (hfloor : ∀ s : ℝ≥0, 0 < s →
      expectedFinalAbsPos (∑ i ∈ Finset.univ.filter (fun i : Fin K ↦ (i : ℕ) ≤ K - 2), lam i)
        (lam ⟨K - 1, by omega⟩) (β ⟨K - 2, by omega⟩)
        (⌊β ⟨K - 2, by omega⟩ * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat)
    {n : ℕ} {T : ℝ≥0} (hhigh : β ⟨K - 2, by omega⟩ * (T : ℝ) < (n : ℝ)) :
    multiRegret K p lam β n T ≤ p ⟨0, by omega⟩ * η_hat := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT_pos
  · rw [← hT0, multiRegret_zero_horizon]; exact mul_nonneg (hp_nn ⟨0, by omega⟩) hη_nn
  · let P := canonicalMultiClassMeasure K lam
    let β_top := β ⟨K - 2, by omega⟩
    obtain ⟨hmono, hβ_pos⟩ := strictMono_of_isValid hlam hβ
    have hβ_top_pos : 0 < β_top := hβ_pos ⟨K - 2, by omega⟩
    have hβ_le : β ⟨0, by omega⟩ ≤ β_top := hmono.monotone (by simp)
    have hnot_low : ¬ (n : ℝ) < β ⟨0, by omega⟩ * (T : ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hβ_le (NNReal.coe_nonneg T)]
    let I_top : Finset (Fin K) := Finset.univ.filter fun i : Fin K ↦ (i : ℕ) ≤ K - 2
    let c_top : Fin K := ⟨K - 1, by omega⟩
    have hc_not_I : c_top ∉ I_top := by simp [I_top, c_top]; omega
    have hdisj := Finset.disjoint_singleton_right.mpr hc_not_I
    let pair : (Fin K → Measure ℝ≥0) → Measure ℝ≥0 × Measure ℝ≥0 :=
      fun ω ↦ (∑ i ∈ I_top, ω i, ∑ j ∈ ({c_top} : Finset (Fin K)), ω j)
    let P2 :=
      canonicalTwoClassMeasure (∑ i ∈ I_top, lam i) (∑ j ∈ ({c_top} : Finset (Fin K)), lam j)
    have hpair_meas : Measurable pair :=
      (measurable_finsetSum_measure I_top).prodMk (measurable_finsetSum_measure {c_top})
    have hlaw := hasLaw_pair_canonicalTwoClass_finsetSum K lam hdisj
    have hfloor' : ∀ s : ℝ≥0, 0 < s →
        expectedFinalAbsPos (∑ i ∈ I_top, lam i) (∑ j ∈ ({c_top} : Finset (Fin K)), lam j)
          β_top (⌊β_top * (s : ℝ)⌋₊ : ℤ) s ≤ η_hat := by
      simpa [Finset.sum_singleton] using hfloor
    obtain ⟨CrossM, hCrossM_meas, hCross_ae, hnot_raw_ae, hCross_int⟩ :=
      exists_measurableSet_cross_integral_le hβ_top_pos hfloor' hT_pos hhigh
    obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null
      (ae_iff.mp hnot_raw_ae)
    have hPN : ∀ᵐ ω ∂P, pair ω ∉ N := by
      rw [ae_iff, show {ω | ¬ pair ω ∉ N} = pair ⁻¹' N from by ext ω; simp,
        ← Measure.map_apply hpair_meas hN_meas, hlaw.map_eq]; exact hN_zero
    have hI_union : I_top ∪ {c_top} = Finset.univ := by
      ext i; simp only [I_top, c_top, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, Fin.ext_iff, iff_true]; omega
    have hreg_ae : (fun ω ↦ multiHindsightRevenue K p n ω T - multiPolicyRevenue K p β n ω T) ≤ᵐ[P]
        fun ω ↦ p ⟨0, by omega⟩ * (pair ⁻¹' CrossM).indicator
          (fun ω ↦ |(finalExtInv β_top (pair ω).1 (pair ω).2 T n : ℝ)|) ω := by
      filter_upwards [ae_isSimpleMultiClassConfig K lam, hPN] with ω hcfg hnotN
      by_cases hmem : pair ω ∈ CrossM
      · rw [Set.indicator_of_mem (s := pair ⁻¹' CrossM) hmem]
        have hpol_eq : (multiLTPolicy K β n ω T).2.1 =
            finalExtInv β_top (pair ω).1 (pair ω).2 T n := by
          rw [multiLTPolicy_def, multiRegimeParams_def]
          simp only [hK, ↓reduceDIte, hnot_low, ↓reduceIte, hhigh]
          have hcpl := multiLtEvalList_zero_eq_twoClass hcfg (by omega : K - 2 + 1 < K) β_top n T
          have hc_eq : (⟨K - 2 + 1, by omega⟩ : Fin K) = c_top := Fin.ext (by dsimp [c_top]; omega)
          rw [hc_eq] at hcpl
          have h2 := congrArg (fun q : ℕ × ℤ × ℕ × ℕ ↦ q.2.1) hcpl
          simpa [pair, I_top, Finset.sum_singleton, finalExtInv_def] using h2
        exact hpol_eq ▸ multi_pathwise_regret_le_mul_abs hK hp_nn hp_anti β n ω T
      · rw [Set.indicator_of_notMem (s := pair ⁻¹' CrossM) hmem, mul_zero]
        have hnot_raw : ∀ t ≤ T, β_top * (t : ℝ) ≤
            (n : ℝ) - ((arrivalCount (pair ω).1 (T - t) : ℝ) +
              (arrivalCount (pair ω).2 (T - t) : ℝ)) :=
          (by by_contra hc; exact hnotN (hN_sub hc) : ¬ _ → _) hmem
        have habove : ∀ t ≤ T, β_top * (t : ℝ) ≤
            (n : ℝ) - ∑ i : Fin K, (arrivalCount (ω i) (T - t) : ℝ) := fun t ht ↦ by
          have h1 := hnot_raw t ht
          have hsum : arrivalCount (pair ω).1 (T - t) + arrivalCount (pair ω).2 (T - t) =
              ∑ i : Fin K, arrivalCount (ω i) (T - t) := by
            dsimp only [pair]; rw [arrivalCount_finsetSum hcfg, arrivalCount_finsetSum hcfg,
              ← Finset.sum_union hdisj, hI_union]
          have hsumR : (arrivalCount (pair ω).1 (T - t) : ℝ) +
              (arrivalCount (pair ω).2 (T - t) : ℝ) =
              ∑ i : Fin K, (arrivalCount (ω i) (T - t) : ℝ) := by exact_mod_cast hsum
          linarith
        rw [multiPolicyRevenue_high_eq_hindsight hK hcfg p β hβ_le hhigh habove, sub_self]
    have hint_abs : Integrable (fun ω ↦ |(finalExtInv β_top (pair ω).1 (pair ω).2 T n : ℝ)|) P :=
      hlaw.integrable_comp (integrable_abs_finalExtInv
        (isPoissonRandomMeasure_fst_canonicalTwoClass _ _)
        (isPoissonRandomMeasure_snd_canonicalTwoClass _ _)
        (indepFun_canonicalTwoClass _ _) β_top T n)
    have h1 : multiRegret K p lam β n T ≤
        p ⟨0, by omega⟩ * ∫ ω, (pair ⁻¹' CrossM).indicator
          (fun ω ↦ |(finalExtInv β_top (pair ω).1 (pair ω).2 T n : ℝ)|) ω ∂P := by
      rw [multiRegret_def, ← integral_const_mul]
      exact integral_mono_ae
        (integrable_multiHindsight_sub_multiPolicyRevenue hK hp_nn hp_anti hlam hβ n T)
        ((hint_abs.indicator (hCrossM_meas.preimage hpair_meas)).const_mul (p ⟨0, by omega⟩))
        hreg_ae
    have h2 : ∫ ω, (pair ⁻¹' CrossM).indicator
          (fun ω ↦ |(finalExtInv β_top (pair ω).1 (pair ω).2 T n : ℝ)|) ω ∂P =
        ∫ q, CrossM.indicator (fun q : Measure ℝ≥0 × Measure ℝ≥0 ↦
          |(finalExtInv β_top q.1 q.2 T n : ℝ)|) q ∂P2 := by
      rw [integral_indicator (hCrossM_meas.preimage hpair_meas), integral_indicator hCrossM_meas]
      exact setIntegral_abs_finalExtInv_finsetSum lam hdisj β_top T n hCrossM_meas
    have hP2_le : P2.real {q | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        (samplePath β_top n q.1 q.2 T t : ℝ) < β_top * (t : ℝ)} ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact h1.trans (mul_le_mul_of_nonneg_left
      ((h2 ▸ hCross_int).trans (mul_le_of_le_one_right hη_nn hP2_le)) (hp_nn ⟨0, by omega⟩))

end Papers.arxiv_2403_11443
