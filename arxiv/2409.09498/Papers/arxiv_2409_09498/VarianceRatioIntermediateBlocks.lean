module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v2,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.VarianceRatioIntermediateExpectation

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotone-Block Sandwich and Characteristic-Function Bounds

Formalizes clamped negative-power approximations, upper-triangular unit-square block sums,
and characteristic-function stability bounds for intermediate-regime distributional convergence
(`arXiv:2409.09498`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 3. Monotone-Block Sandwich and Distributional Convergence (`\label{limit_ind_dist}`) -/

section DistributionalConvergence

/-- Clamped negative power `z ↦ (max (M^{-1/r}) z)^{-r}` bounded on `ℝ` by `M`. -/
@[expose] def clampNegRpow (r M z : ℝ) : ℝ := (max (M ^ (-1 / r)) z) ^ (-r)

lemma continuous_clampNegRpow {r M : ℝ} (hM : 0 < M) : Continuous (clampNegRpow r M) :=
  (continuous_const.max continuous_id).rpow_const fun z ↦
    Or.inl (lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) (le_max_left _ z)).ne'

lemma uniformContinuous_clampNegRpow {r M : ℝ} (hr : 0 < r) (hM : 0 < M) :
    UniformContinuous (clampNegRpow r M) := by
  let f := clampNegRpow r M
  let a : ℝ := M ^ (-1 / r)
  have ha : 0 < a := Real.rpow_pos_of_pos hM _
  have hflat {z : ℝ} (hz : z ≤ a) : f z = M := by
    dsimp [f, clampNegRpow, a]
    rw [max_eq_left hz, ← Real.rpow_mul hM.le, show (-1 / r) * (-r) = 1 by field_simp [hr.ne'],
      Real.rpow_one]
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp <| (eventually_gt_atTop (max a 1)).and
    ((tendsto_rpow_neg_atTop hr).eventually (gt_mem_nhds (by positivity : 0 < ε / 4)))
  obtain ⟨hR_gt, hR_lt⟩ := hR₀ (max R₀ (max a 1 + 1)) (le_max_left _ _)
  let R : ℝ := max R₀ (max a 1 + 1)
  have hRa : a < R := (le_max_left a 1).trans_lt hR_gt
  have hRpos : 0 < R := zero_lt_one.trans ((le_max_right a 1).trans_lt hR_gt)
  obtain ⟨δ₀, hδ₀, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (a - 1) (R + 1))
      (continuous_clampNegRpow hM).continuousOn) ε hε
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀, fun x y hxy ↦ ?_⟩
  have hxy_1 : |x - y| < 1 := (Real.dist_eq x y ▸ hxy).trans_le (min_le_left 1 δ₀)
  by_cases hleft : x ≤ a ∧ y ≤ a
  · change dist (f x) (f y) < ε; rw [hflat hleft.1, hflat hleft.2, dist_self]; exact hε
  · by_cases hright : R ≤ x ∧ R ≤ y
    · have hbd {z : ℝ} (hz : R ≤ z) : 0 ≤ f z ∧ f z ≤ R ^ (-r) :=
        ⟨Real.rpow_nonneg (ha.le.trans (le_max_left _ _)) _, by
          dsimp [f, clampNegRpow]; rw [max_eq_right (hRa.le.trans hz)]
          exact Real.rpow_le_rpow_of_nonpos hRpos hz (neg_nonpos.mpr hr.le)⟩
      rw [Real.dist_eq, abs_lt]
      constructor <;>
        linarith [(hbd hright.1).1, (hbd hright.1).2, (hbd hright.2).1, (hbd hright.2).2, hR_lt]
    · have h1 := abs_lt.mp hxy_1
      have hax : a - 1 ≤ x := by by_contra!; exact hleft ⟨by linarith, by linarith⟩
      have hay : a - 1 ≤ y := by by_contra!; exact hleft ⟨by linarith, by linarith⟩
      have hxR : x ≤ R + 1 := by by_contra!; exact hright ⟨by linarith, by linarith⟩
      have hyR : y ≤ R + 1 := by by_contra!; exact hright ⟨by linarith, by linarith⟩
      exact hδ_uc x ⟨hax, hxR⟩ y ⟨hay, hyR⟩ (hxy.trans_le (min_le_right 1 δ₀))

lemma clampNegRpow_nonneg {r M : ℝ} (hM : 0 < M) (z : ℝ) : 0 ≤ clampNegRpow r M z :=
  Real.rpow_nonneg ((Real.rpow_pos_of_pos hM _).le.trans (le_max_left _ z)) _

lemma clampNegRpow_le {r M : ℝ} (hr : 0 < r) (hM : 0 < M) (z : ℝ) :
    clampNegRpow r M z ≤ M :=
  (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hM _) (le_max_left _ z)
    (neg_nonpos.mpr hr.le)).trans_eq (by
    rw [← Real.rpow_mul hM.le, show (-1 / r) * (-r) = 1 by field_simp [hr.ne'], Real.rpow_one])

lemma clampNegRpow_anti {r M : ℝ} (hr : 0 < r) (hM : 0 < M) {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    clampNegRpow r M z₂ ≤ clampNegRpow r M z₁ :=
  Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (Real.rpow_pos_of_pos hM _) (le_max_left _ z₁))
    (max_le_max_left _ hz) (neg_nonpos.mpr hr.le)

lemma clampNegRpow_le_rpow_neg {r M z : ℝ} (hr : 0 < r) (hz : 0 < z) :
    clampNegRpow r M z ≤ z ^ (-r) :=
  Real.rpow_le_rpow_of_nonpos hz (le_max_right _ z) (neg_nonpos.mpr hr.le)

/-- Strictly upper-diagonal `m × m` index blocks `{(q₁, q₂) | q₁ + 2 ≤ q₂}`. -/
@[expose] def upperBlocks (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun q : Fin m × Fin m ↦ q.1.1 + 2 ≤ q.2.1

/-- Open rectangle `((q₁/m, (q₁+1)/m)) × ((q₂/m, (q₂+1)/m))` inside `[0, 1]^2`. -/
@[expose] def blockRect (m : ℕ) (q : Fin m × Fin m) : Set (ℝ × ℝ) :=
  Ioo ((q.1.1 : ℝ) / m) (((q.1.1 + 1 : ℕ) : ℝ) / m) ×ˢ
    Ioo ((q.2.1 : ℝ) / m) (((q.2.1 + 1 : ℕ) : ℝ) / m)

lemma blockRect_subset_unitSquare {m : ℕ} (hm : 1 ≤ m) (q : Fin m × Fin m) :
    blockRect m q ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨⟨(div_nonneg (Nat.cast_nonneg _) hm_pos.le).trans hx.1.le,
      hx.2.le.trans ((div_le_one hm_pos).mpr (by exact_mod_cast q.1.2))⟩,
    ⟨(div_nonneg (Nat.cast_nonneg _) hm_pos.le).trans hy.1.le,
      hy.2.le.trans ((div_le_one hm_pos).mpr (by exact_mod_cast q.2.2))⟩⟩

private lemma pairwiseDisjoint_blockRect (m : ℕ) :
    (Set.univ : Set (Fin m × Fin m)).PairwiseDisjoint (blockRect m) := by
  intro q₁ _ q₂ _ hne
  refine Set.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  by_cases h1 : q₁.1 = q₂.1
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h2 ↦ hne (Prod.ext h1 h2))) with hlt | hgt
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        ((q₁.2.1 + 1 : ℕ) : ℝ) ≤ q₂.2.1) hm_nn; linarith [hp₁.2.2, hp₂.2.1]
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt :
        ((q₂.2.1 + 1 : ℕ) : ℝ) ≤ q₁.2.1) hm_nn; linarith [hp₂.2.2, hp₁.2.1]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hlt :
        ((q₁.1.1 + 1 : ℕ) : ℝ) ≤ q₂.1.1) hm_nn; linarith [hp₁.1.2, hp₂.1.1]
    · have := div_le_div_of_nonneg_right (by exact_mod_cast hgt :
        ((q₂.1.1 + 1 : ℕ) : ℝ) ≤ q₁.1.1) hm_nn; linarith [hp₂.1.2, hp₁.1.1]

private lemma volume_real_blockRect {m : ℕ} (hm : 1 ≤ m) (q : Fin m × Fin m) :
    volume.real (blockRect m q) = ((m : ℝ) ^ 2)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (q.1.1 : ℝ) / m ≤ ((q.1.1 + 1 : ℕ) : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hm_pos.le
  have h2 : (q.2.1 : ℝ) / m ≤ ((q.2.1 + 1 : ℕ) : ℝ) / m :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hm_pos.le
  rw [blockRect, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))]
  push_cast; field_simp [hm_pos.ne']; ring

lemma two_div_sq_sum_upperBlocks_le_setIntegral {m : ℕ} (hm : 1 ≤ m)
    {K : ℝ × ℝ → ℝ} (hInt : IntegrableOn K (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume)
    (h_nn : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, 0 ≤ K p)
    (h_symm : ∀ p : ℝ × ℝ, K (Prod.swap p) = K p) {c : Fin m × Fin m → ℝ}
    (hc_le : ∀ q ∈ upperBlocks m, ∀ᵐ p ∂(volume.restrict (blockRect m q)), c q ≤ K p) :
    (2 / (m : ℝ) ^ 2) * ∑ q ∈ upperBlocks m, c q ≤
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K p := by
  let U := upperBlocks m
  let U' := U.map ⟨Prod.swap, Prod.swap_injective⟩
  have hdisj_UU' : Disjoint U U' := Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
    rcases Finset.mem_map.mp hq2 with ⟨q', hq', hswap⟩
    have h1 := (Finset.mem_filter.mp hq1).2; have h2 := (Finset.mem_filter.mp hq').2
    rw [show q'.2 = q.1 from congrArg Prod.fst hswap,
      show q'.1 = q.2 from congrArg Prod.snd hswap] at h2; omega
  let A := U ∪ U'
  have hrect_m (q : Fin m × Fin m) : MeasurableSet (blockRect m q) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hrect_fin (q : Fin m × Fin m) : volume (blockRect m q) < ∞ := by
    rw [blockRect, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top
  have hswap_int (q : Fin m × Fin m) :
      ∫ p in blockRect m (Prod.swap q), K p = ∫ p in blockRect m q, K p := by
    have hpre : Prod.swap ⁻¹' blockRect m (Prod.swap q) = blockRect m q := by
      ext ⟨x, y⟩; simp [blockRect]
    have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume := by
      simpa only [Measure.volume_eq_prod] using
        (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
    rw [← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding K _, hpre]
    exact setIntegral_congr_fun (hrect_m q) fun p _ ↦ h_symm p
  have hcq_le (q : Fin m × Fin m) (hq : q ∈ U) :
      c q * ((m : ℝ) ^ 2)⁻¹ ≤ ∫ p in blockRect m q, K p := by
    rw [show c q * ((m : ℝ) ^ 2)⁻¹ = ∫ _ in blockRect m q, c q by
      rw [setIntegral_const, smul_eq_mul, volume_real_blockRect hm q, mul_comm]]
    exact setIntegral_mono_ae_restrict (integrableOn_const (hs := (hrect_fin q).ne))
      (hInt.mono_set (blockRect_subset_unitSquare hm q)) (hc_le q hq)
  calc (2 / (m : ℝ) ^ 2) * ∑ q ∈ U, c q
      = (∑ q ∈ U, c q * ((m : ℝ) ^ 2)⁻¹) + (∑ q ∈ U, c q * ((m : ℝ) ^ 2)⁻¹) := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (∑ q ∈ U, ∫ p in blockRect m q, K p) +
          (∑ q ∈ U, ∫ p in blockRect m (Prod.swap q), K p) :=
        add_le_add (Finset.sum_le_sum fun q hq ↦ hcq_le q hq)
          (Finset.sum_le_sum fun q hq ↦ by rw [hswap_int q]; exact hcq_le q hq)
    _ = ∑ q ∈ A, ∫ p in blockRect m q, K p := by
        rw [Finset.sum_union hdisj_UU', Finset.sum_map]; rfl
    _ = ∫ p in ⋃ q ∈ A, blockRect m q, K p :=
        (integral_biUnion_finset A (fun q _ ↦ hrect_m q)
          ((pairwiseDisjoint_blockRect m).subset (Set.subset_univ _))
          (fun q _ ↦ hInt.mono_set (blockRect_subset_unitSquare hm q))).symm
    _ ≤ ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K p :=
        setIntegral_mono_set hInt (ae_restrict_of_forall_mem
          (measurableSet_Icc.prod measurableSet_Icc) h_nn)
          (Eventually.of_forall (iUnion₂_subset fun q _ ↦ blockRect_subset_unitSquare hm q))

lemma ae_diag_ne_unitSquare {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {L : ℝ → Ω' → ℝ} {α : ℝ}
    (hL : IsUnitAlphaStableSubordinator P' L α) :
    ∀ᵐ ω' ∂P', ∀ᵐ p ∂(volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)), L p.1 ω' ≠ L p.2 ω' := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hm_diag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun continuous_fst.measurable continuous_snd.measurable
  have hdiag : ∀ᵐ p ∂(volume.restrict S), p.1 ≠ p.2 := by
    rw [ae_iff, show {a : ℝ × ℝ | ¬a.1 ≠ a.2} = {p : ℝ × ℝ | p.1 = p.2} by ext p; simp,
      Measure.restrict_apply hm_diag]
    exact measure_mono_null inter_subset_left volume_diag_zero
  have hm_set : MeasurableSet
      {q : (ℝ × ℝ) × Ω' | L (max q.1.1 0) q.2 = L (max q.1.2 0) q.2} :=
    measurableSet_eq_fun
      (hL.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
      (hL.measurable_uncurry.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have hprod_null : (volume.restrict S).prod P'
      {q : (ℝ × ℝ) × Ω' | L (max q.1.1 0) q.2 = L (max q.1.2 0) q.2} = 0 := by
    rw [Measure.prod_apply hm_set]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hm_set).aemeasurable).mpr ?_
    filter_upwards [hdiag, ae_restrict_mem hSm] with p hp_ne hp_mem
    have hne_ae := hL.ae_ne_sub hp_mem.1.1 hp_mem.2.1 hp_ne
    rw [ae_iff] at hne_ae
    simpa [max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1, ne_eq, not_not] using hne_ae
  filter_upwards [(Measure.ae_ae_comm hm_set.compl).mp
    ((Measure.ae_prod_iff_ae_ae hm_set.compl).mp
      (ae_iff.mpr (by simpa [ne_eq, not_not] using hprod_null)))] with ω' hω'
  filter_upwards [hω', ae_restrict_mem hSm] with p hp hp_mem
  simpa [max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1] using hp

private lemma blockRect_disjoint_pair_mem {m : ℕ} {q q₀ : Fin m × Fin m}
    (hq : q ∈ upperBlocks m) (hq₀ : q₀ ∈ upperBlocks m) (hq_ne : q ≠ q₀) {p : ℝ × ℝ}
    (hmem : p ∈ blockRect m q₀ ∨ p ∈ blockRect m (Prod.swap q₀)) :
    p ∉ blockRect m q ∧ p ∉ blockRect m (Prod.swap q) := by
  have hdisj {x y : Fin m × Fin m} (hxy : x ≠ y) :=
    pairwiseDisjoint_blockRect m (Set.mem_univ x) (Set.mem_univ y) hxy
  have h1 := (Finset.mem_filter.mp hq).2; have h2 := (Finset.mem_filter.mp hq₀).2
  rcases hmem with hp_q | hp_sw
  · refine ⟨fun hpq ↦ Set.disjoint_left.mp (hdisj hq_ne) hpq hp_q, fun hpq ↦ ?_⟩
    exact Set.disjoint_left.mp (hdisj (fun heq ↦ by rw [← heq] at h2; simp at h2; omega)) hpq hp_q
  · refine ⟨fun hpq ↦ ?_,
      fun hpq ↦ Set.disjoint_left.mp (hdisj (fun heq ↦ hq_ne (Prod.swap_injective heq))) hpq hp_sw⟩
    exact Set.disjoint_left.mp (hdisj (fun heq ↦ by rw [heq] at h1; simp at h1; omega)) hpq hp_sw

private lemma ae_prod_notMem_countable {S : Set (ℝ × ℝ)} (hSm : MeasurableSet S)
    {A : Set ℝ} (hA : A.Countable) :
    ∀ᵐ p : ℝ × ℝ ∂(volume.restrict S), p.1 ∉ A ∧ p.2 ∉ A := by
  have h1 : (volume.restrict S) {p : ℝ × ℝ | ¬ p.1 ∉ A} = 0 := by
    rw [show {p : ℝ × ℝ | ¬ p.1 ∉ A} = A ×ˢ Set.univ by ext p; simp, Measure.restrict_apply' hSm]
    exact measure_mono_null Set.inter_subset_left
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, hA.measure_zero volume, zero_mul])
  have h2 : (volume.restrict S) {p : ℝ × ℝ | ¬ p.2 ∉ A} = 0 := by
    rw [show {p : ℝ × ℝ | ¬ p.2 ∉ A} = Set.univ ×ˢ A by ext p; simp, Measure.restrict_apply' hSm]
    exact measure_mono_null Set.inter_subset_left
      (by rw [Measure.volume_eq_prod, Measure.prod_prod, hA.measure_zero volume, mul_zero])
  exact (ae_iff.mpr h1).and (ae_iff.mpr h2)

lemma ae_tendsto_upperBlock_indicator {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {L : ℝ → Ω' → ℝ} {α d : ℝ}
    (hL : IsUnitAlphaStableSubordinator P' L α) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) :
    ∀ᵐ ω' ∂P', Tendsto (fun m : ℕ ↦
        (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3),
          clampNegRpow (1 - 2 * d) ((m + 1 : ℕ) : ℝ)
            (Real.Gamma (1 - α) ^ (1 / α) *
              (L (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' -
                L ((q.1.1 : ℝ) / (m + 3 : ℕ)) ω')))
      atTop (𝓝 (Real.Gamma (1 - α) ^ (-(1 - 2 * d) / α) * subordinatorDoubleIntegral L d ω')) := by
  let r : ℝ := 1 - 2 * d
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hL.alpha_lt_one)
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hSm : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hIoo : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict S), p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [show (volume.restrict S) = volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        Measure.restrict_congr_set Ioo_ae_eq_Icc]]
    exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
  have hae_rat := (ae_prod_notMem_countable hSm (Set.countable_range ((↑) : ℚ → ℝ))).and hIoo
  filter_upwards [hL.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα,
    ae_diag_ne_unitSquare hL] with ω' hω'_int hω'_ne
  let g : ℝ → ℝ := fun t ↦ L (max t 0) ω'
  have hg_mono : Monotone g := fun s t hst ↦ hL.monotoneOn ω' (le_max_right s 0) (le_max_right t 0)
    (max_le_max_right 0 hst)
  have hae_cont := ae_prod_notMem_countable hSm hg_mono.countable_not_continuousAt
  let val (m : ℕ) (q : Fin (m + 3) × Fin (m + 3)) : ℝ :=
    clampNegRpow r ((m + 1 : ℕ) : ℝ) (Real.Gamma (1 - α) ^ (1 / α) *
      (L (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q.1.1 : ℝ) / (m + 3 : ℕ)) ω'))
  let f (m : ℕ) (p : ℝ × ℝ) : ℝ :=
    ∑ q ∈ upperBlocks (m + 3),
      (Set.indicator (blockRect (m + 3) q) (fun _ ↦ val m q) p +
       Set.indicator (blockRect (m + 3) (Prod.swap q)) (fun _ ↦ val m q) p)
  have hint_ind (m : ℕ) (q : Fin (m + 3) × Fin (m + 3)) (c : ℝ) :
      IntegrableOn (Set.indicator (blockRect (m + 3) q) (fun _ ↦ c)) S volume :=
    (integrableOn_const (hs := hS_fin.ne)).indicator (measurableSet_Ioo.prod measurableSet_Ioo)
  have hf_int_eq (m : ℕ) :
      ∫ p in S, f m p = (2 / (((m + 3 : ℕ) : ℝ) ^ 2)) * ∑ q ∈ upperBlocks (m + 3), val m q := by
    let g_q (q : Fin (m + 3) × Fin (m + 3)) (p : ℝ × ℝ) : ℝ :=
      (blockRect (m + 3) q).indicator (fun _ ↦ val m q) p +
      (blockRect (m + 3) (Prod.swap q)).indicator (fun _ ↦ val m q) p
    have hint_pair (q : Fin (m + 3) × Fin (m + 3)) : IntegrableOn (g_q q) S volume :=
      (hint_ind m q _).add (hint_ind m (Prod.swap q) _)
    have hsum_int : ∫ p in S, ∑ q ∈ upperBlocks (m + 3), g_q q p =
        ∑ q ∈ upperBlocks (m + 3), ∫ p in S, g_q q p :=
      integral_finsetSum (upperBlocks (m + 3)) fun q _ ↦ hint_pair q
    change ∫ p in S, ∑ q ∈ upperBlocks (m + 3), g_q q p = _
    rw [hsum_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [g_q, blockRect]
    rw [integral_add
        ((integrableOn_const (hs := hS_fin.ne)).indicator
          (measurableSet_Ioo.prod measurableSet_Ioo))
        ((integrableOn_const (hs := hS_fin.ne)).indicator
          (measurableSet_Ioo.prod measurableSet_Ioo)),
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      show S ∩ (Ioo ((q.1.1 : ℝ) / (m + 3 : ℕ)) (((q.1.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ×ˢ
          Ioo ((q.2.1 : ℝ) / (m + 3 : ℕ)) (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))) =
          blockRect (m + 3) q from
        Set.inter_eq_self_of_subset_right (blockRect_subset_unitSquare (by omega) q),
      show S ∩ (Ioo ((q.swap.1.1 : ℝ) / (m + 3 : ℕ))
            (((q.swap.1.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ×ˢ
          Ioo ((q.swap.2.1 : ℝ) / (m + 3 : ℕ))
            (((q.swap.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ))) =
          blockRect (m + 3) (Prod.swap q) from
        Set.inter_eq_self_of_subset_right (blockRect_subset_unitSquare (by omega) (Prod.swap q)),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      volume_real_blockRect (by omega) q, volume_real_blockRect (by omega) (Prod.swap q)]
    ring
  let K (p : ℝ × ℝ) : ℝ :=
    Real.Gamma (1 - α) ^ (-(1 - 2 * d) / α) * |L p.1 ω' - L p.2 ω'| ^ (2 * d - 1)
  have hK_int : IntegrableOn K S volume := hω'_int.const_mul _
  have hK_eval : ∫ p in S, K p =
      Real.Gamma (1 - α) ^ (-(1 - 2 * d) / α) * subordinatorDoubleIntegral L d ω' := by
    dsimp only [K]; rw [integral_const_mul, subordinatorDoubleIntegral_def]
  have hK_rpow (p : ℝ × ℝ) :
      (Real.Gamma (1 - α) ^ (1 / α) * |L p.1 ω' - L p.2 ω'|) ^ (-r) = K p := by
    dsimp only [K, r]
    rw [Real.mul_rpow (Real.rpow_nonneg hΓ_pos.le _) (abs_nonneg _), ← Real.rpow_mul hΓ_pos.le,
      show (1 / α) * (-(1 - 2 * d)) = -(1 - 2 * d) / α by ring,
      show -(1 - 2 * d) = 2 * d - 1 by ring]
  rw [← hK_eval]
  refine (tendsto_integral_filter_of_dominated_convergence K
    (Eventually.of_forall fun m ↦ (integrable_finsetSum _ fun q _ ↦
      (hint_ind m q _).add (hint_ind m (Prod.swap q) _)).aestronglyMeasurable)
    (Eventually.of_forall fun m ↦ ?_) hK_int ?_).congr fun m ↦ hf_int_eq m
  · filter_upwards [hω'_ne, ae_restrict_mem hSm] with p hp_ne hp_mem
    have hf_nn : 0 ≤ f m p := Finset.sum_nonneg fun q _ ↦ add_nonneg
      (Set.indicator_nonneg (fun _ _ ↦ clampNegRpow_nonneg (by positivity) _) p)
      (Set.indicator_nonneg (fun _ _ ↦ clampNegRpow_nonneg (by positivity) _) p)
    have hf_le : f m p ≤ K p := by
      have hex_le (q : Fin (m + 3) × Fin (m + 3)) (hq : q ∈ upperBlocks (m + 3))
          {q' : Fin (m + 3) × Fin (m + 3)} (hq' : q' = q ∨ q' = Prod.swap q)
          (hp_q' : p ∈ blockRect (m + 3) q') : val m q ≤ K p := by
        have hq_le : q.1.1 + 2 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
        have hle_inc : |L p.1 ω' - L p.2 ω'| ≤
            L (((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q.1.1 : ℝ) / (m + 3 : ℕ)) ω' := by
          obtain ⟨hx, hy⟩ := hp_q'
          have h12 : (q.1.1 : ℝ) / (m + 3 : ℕ) ≤ (q.2.1 : ℝ) / (m + 3 : ℕ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : q.1.1 ≤ q.2.1))
              (by positivity)
          have h12' : ((q.1.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ) ≤ ((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast (by omega : q.1.1 + 1 ≤ q.2.1 + 1))
              (by positivity)
          have hx_lo : (q.1.1 : ℝ) / (m + 3 : ℕ) ≤ min p.1 p.2 := by
            rcases hq' with rfl | rfl <;> [exact le_min hx.1.le (h12.trans hy.1.le);
              exact le_min (h12.trans hx.1.le) hy.1.le]
          have hy_hi : max p.1 p.2 ≤ ((q.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ) := by
            rcases hq' with rfl | rfl <;> [exact max_le (hx.2.le.trans h12') hy.2.le;
              exact max_le hx.2.le (hy.2.le.trans h12')]
          have hL1 := hL.monotoneOn ω' (mem_Ici.mpr (by positivity)) hp_mem.1.1
            (hx_lo.trans (min_le_left _ _))
          have hL2 := hL.monotoneOn ω' hp_mem.1.1 (mem_Ici.mpr (by positivity))
            ((le_max_left _ _).trans hy_hi)
          have hL3 := hL.monotoneOn ω' (mem_Ici.mpr (by positivity)) hp_mem.2.1
            (hx_lo.trans (min_le_right _ _))
          have hL4 := hL.monotoneOn ω' hp_mem.2.1 (mem_Ici.mpr (by positivity))
            ((le_max_right _ _).trans hy_hi)
          rw [abs_sub_le_iff]; constructor <;> linarith
        exact (clampNegRpow_anti hr0 (by positivity)
          (mul_le_mul_of_nonneg_left hle_inc (Real.rpow_nonneg hΓ_pos.le _))).trans
          ((clampNegRpow_le_rpow_neg hr0 (mul_pos (Real.rpow_pos_of_pos hΓ_pos _)
            (abs_pos.mpr (sub_ne_zero.mpr hp_ne)))).trans_eq (hK_rpow p))
      by_cases hex : ∃ q ∈ upperBlocks (m + 3),
          p ∈ blockRect (m + 3) q ∨ p ∈ blockRect (m + 3) (Prod.swap q)
      · rcases hex with ⟨q₀, hq₀, hmem⟩
        have hsum_single : f m p =
            Set.indicator (blockRect (m + 3) q₀) (fun _ ↦ val m q₀) p +
            Set.indicator (blockRect (m + 3) (Prod.swap q₀)) (fun _ ↦ val m q₀) p :=
          Finset.sum_eq_single q₀
            (fun q hq hq_ne ↦ by
              obtain ⟨hn1, hn2⟩ := blockRect_disjoint_pair_mem hq hq₀ hq_ne hmem
              simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2])
            (fun habs ↦ absurd hq₀ habs)
        rw [hsum_single]
        have hdisj_self : Disjoint (blockRect (m + 3) q₀) (blockRect (m + 3) (Prod.swap q₀)) :=
          pairwiseDisjoint_blockRect (m + 3) (Set.mem_univ _) (Set.mem_univ _) fun heq ↦ by
            have h2 := (Finset.mem_filter.mp hq₀).2
            have h1 := congrArg Prod.fst heq; simp at h1; omega
        rcases hmem with hp_q | hp_sw
        · simp only [Set.indicator_of_mem hp_q, Set.indicator_of_notMem
            (fun h2 ↦ Set.disjoint_left.mp hdisj_self hp_q h2), add_zero]
          exact hex_le q₀ hq₀ (Or.inl rfl) hp_q
        · simp only [Set.indicator_of_notMem (fun h1 ↦ Set.disjoint_left.mp hdisj_self h1 hp_sw),
            Set.indicator_of_mem hp_sw, zero_add]
          exact hex_le q₀ hq₀ (Or.inr rfl) hp_sw
      · push Not at hex
        have hf0 : f m p = 0 := Finset.sum_eq_zero fun q hq ↦ by
          obtain ⟨hn1, hn2⟩ := hex q hq
          simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
        rw [hf0]; dsimp only [K]; positivity
    change ‖f m p‖ ≤ K p; rw [Real.norm_of_nonneg hf_nn]; exact hf_le
  filter_upwards [hae_rat, hae_cont, hω'_ne, ae_restrict_mem hSm] with p hrat hcont hp_ne hp_mem
  let z_p : ℝ := Real.Gamma (1 - α) ^ (1 / α) * |L p.1 ω' - L p.2 ω'|
  have hz_pos : 0 < z_p :=
    mul_pos (Real.rpow_pos_of_pos hΓ_pos _) (abs_pos.mpr (sub_ne_zero.mpr hp_ne))
  have hz_eq_K : z_p ^ (-r) = K p := hK_rpow p
  have hp_ne_coord : p.1 ≠ p.2 := fun heq ↦ hp_ne (by rw [heq])
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, 2 / |p.1 - p.2| < (M₀ + 3 : ℝ) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / |p.1 - p.2|)
    exact ⟨M₀, hM₀.trans (by linarith)⟩
  let a_seq (m : ℕ) : ℝ :=
    ((min ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊ : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)
  let b_seq (m : ℕ) : ℝ :=
    ((max ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊ + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ)
  have hfl_lim (c : ℝ) (hc : 0 ≤ c) :
      Tendsto (fun m : ℕ ↦ ((⌊((m + 3 : ℕ) : ℝ) * c⌋₊ : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ))
        atTop (𝓝 c) :=
    (tendsto_floor_mul_div_nat c hc).comp (tendsto_add_atTop_nat 3)
  have ha_lim : Tendsto a_seq atTop (𝓝 (min p.1 p.2)) :=
    (((hfl_lim p.1 hp_mem.1.1).min (hfl_lim p.2 hp_mem.2.1))).congr fun m ↦ by
      dsimp [a_seq]; rw [Nat.cast_min, min_div_div_right (by positivity)]
  have hb_lim : Tendsto b_seq atTop (𝓝 (max p.1 p.2)) := by
    have hfl_add (c : ℝ) (hc : 0 ≤ c) :
        Tendsto (fun m : ℕ ↦ ((⌊((m + 3 : ℕ) : ℝ) * c⌋₊ + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ))
          atTop (𝓝 c) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m + 3 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 3)
      simpa only [add_zero] using ((hfl_lim c hc).add hinv).congr fun m ↦ by
        push_cast [add_div]; ring
    refine (((hfl_add p.1 hp_mem.1.1).max (hfl_add p.2 hp_mem.2.1))).congr fun m ↦ ?_
    dsimp [b_seq]
    rw [show max ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊ + 1 =
      max (⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ + 1) (⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊ + 1) by omega,
      Nat.cast_max, max_div_div_right (by positivity)]
  have hga : Tendsto (fun m : ℕ ↦ g (a_seq m)) atTop (𝓝 (g (min p.1 p.2))) := by
    rcases le_total p.1 p.2 with h12 | h21
    · rw [min_eq_left h12]
      exact (not_not.mp hcont.1).tendsto.comp (by simpa [min_eq_left h12] using ha_lim)
    · rw [min_eq_right h21]
      exact (not_not.mp hcont.2).tendsto.comp (by simpa [min_eq_right h21] using ha_lim)
  have hgb : Tendsto (fun m : ℕ ↦ g (b_seq m)) atTop (𝓝 (g (max p.1 p.2))) := by
    rcases le_total p.1 p.2 with h12 | h21
    · rw [max_eq_right h12]
      exact (not_not.mp hcont.2).tendsto.comp (by simpa [max_eq_right h12] using hb_lim)
    · rw [max_eq_left h21]
      exact (not_not.mp hcont.1).tendsto.comp (by simpa [max_eq_left h21] using hb_lim)
  have hdiff_lim : Tendsto (fun m : ℕ ↦ Real.Gamma (1 - α) ^ (1 / α) * (g (b_seq m) - g (a_seq m)))
      atTop (𝓝 z_p) := by
    have heq_z : Real.Gamma (1 - α) ^ (1 / α) * (g (max p.1 p.2) - g (min p.1 p.2)) = z_p := by
      dsimp only [g, z_p]
      rw [max_eq_left (le_max_of_le_left hp_mem.1.1), max_eq_left (le_min hp_mem.1.1 hp_mem.2.1)]
      rcases le_total p.1 p.2 with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (hL.monotoneOn ω' hp_mem.1.1 hp_mem.2.1 h12))]
      · rw [max_eq_left h21, min_eq_right h21,
          abs_of_nonneg (sub_nonneg.mpr (hL.monotoneOn ω' hp_mem.2.1 hp_mem.1.1 h21))]
    rw [← heq_z]; exact tendsto_const_nhds.mul (hgb.sub hga)
  have hclamp_diff : Tendsto (fun m : ℕ ↦ clampNegRpow r ((m + 1 : ℕ) : ℝ)
      (Real.Gamma (1 - α) ^ (1 / α) * (g (b_seq m) - g (a_seq m)))) atTop (𝓝 (K p)) := by
    rw [Metric.tendsto_atTop] at hdiff_lim ⊢; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (Real.continuousAt_rpow_const z_p (-r) (Or.inl hz_pos.ne')) ε hε
    obtain ⟨N₁, hN₁⟩ := hdiff_lim (min (z_p / 2) δ) (lt_min (half_pos hz_pos) hδ_pos)
    refine ⟨max N₁ ⌈(z_p / 2) ^ (-r)⌉₊, fun m hm ↦ ?_⟩
    have hdm := hN₁ m ((le_max_left _ _).trans hm)
    rw [Real.dist_eq, abs_lt] at hdm
    have hz_m_ge : z_p / 2 < Real.Gamma (1 - α) ^ (1 / α) * (g (b_seq m) - g (a_seq m)) :=
      by linarith [min_le_left (z_p / 2) δ]
    have hm_ge_Mc : (z_p / 2) ^ (-r) ≤ ((m + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right N₁ _).trans hm).trans (Nat.le_succ m))
    have hle1 : ((m + 1 : ℕ) : ℝ) ^ (-1 / r) ≤ z_p / 2 := by
      calc ((m + 1 : ℕ) : ℝ) ^ (-1 / r) ≤ ((z_p / 2) ^ (-r)) ^ (-1 / r) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (half_pos hz_pos) _) hm_ge_Mc
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) hr0.le)
        _ = z_p / 2 := by
            rw [← Real.rpow_mul (half_pos hz_pos).le,
              show (-r) * (-1 / r) = 1 by field_simp [hr0.ne'], Real.rpow_one]
    dsimp [clampNegRpow]; rw [max_eq_right (hle1.trans hz_m_ge.le), ← hz_eq_K]
    exact hδ_ball ((Real.dist_eq _ _ ▸ abs_lt.mpr hdm).trans_le (min_le_right _ _))
  refine hclamp_diff.congr' ((eventually_ge_atTop M₀).mono fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < (m + 3 : ℕ) := by positivity
  have hm_gt : 2 / |p.1 - p.2| < (m + 3 : ℕ) :=
    hM₀.trans_le (by exact_mod_cast Nat.add_le_add_right hm 3)
  let i₁ : ℕ := ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊
  let i₂ : ℕ := ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊
  have hi₁_lt : i₁ < m + 3 :=
    (Nat.floor_lt (mul_nonneg hm_pos.le hrat.2.1.1.le)).mpr (by nlinarith [hrat.2.1.2])
  have hi₂_lt : i₂ < m + 3 :=
    (Nat.floor_lt (mul_nonneg hm_pos.le hrat.2.2.1.le)).mpr (by nlinarith [hrat.2.2.2])
  have hp_in (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hx_nrat : x ∉ Set.range ((↑) : ℚ → ℝ)) :
      x ∈ Ioo ((⌊((m + 3 : ℕ) : ℝ) * x⌋₊ : ℝ) / (m + 3 : ℕ))
        (((⌊((m + 3 : ℕ) : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) := by
    refine ⟨lt_of_le_of_ne ((div_le_iff₀ hm_pos).mpr
        ((Nat.floor_le (mul_nonneg hm_pos.le hx.1.le)).trans_eq (mul_comm _ _))) fun heq ↦
        hx_nrat ⟨⌊((m + 3 : ℕ) : ℝ) * x⌋₊ / (m + 3 : ℕ), by push_cast at heq ⊢; exact heq⟩, ?_⟩
    rw [lt_div_iff₀ hm_pos, mul_comm x]; push_cast; exact Nat.lt_floor_add_one _
  have hgap : 2 ≤ Int.natAbs ((i₁ : ℤ) - (i₂ : ℤ)) := by
    have hmul : 2 < ((m + 3 : ℕ) : ℝ) * |p.1 - p.2| := by
      have := mul_lt_mul_of_pos_right hm_gt (abs_pos.mpr (sub_ne_zero.mpr hp_ne_coord))
      rwa [div_mul_cancel₀ _ (abs_pos.mpr (sub_ne_zero.mpr hp_ne_coord)).ne'] at this
    have hk_low : ((m + 3 : ℕ) : ℝ) * |p.1 - p.2| - 1 < (Int.natAbs ((i₁ : ℤ) - i₂) : ℝ) := by
      have h1 := Nat.sub_one_lt_floor (((m + 3 : ℕ) : ℝ) * p.1)
      have h1' := Nat.floor_le (mul_nonneg hm_pos.le hp_mem.1.1)
      have h2 := Nat.sub_one_lt_floor (((m + 3 : ℕ) : ℝ) * p.2)
      have h2' := Nat.floor_le (mul_nonneg hm_pos.le hp_mem.2.1)
      rw [← Int.cast_natCast ((i₁ : ℤ) - i₂).natAbs, Int.natCast_natAbs, Int.cast_abs,
        Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      change _ < |(i₁ : ℝ) - (i₂ : ℝ)|
      have hi1 : ((m + 3 : ℕ) : ℝ) * p.1 - 1 < (i₁ : ℝ) := h1
      have hi1' : (i₁ : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * p.1 := h1'
      have hi2 : ((m + 3 : ℕ) : ℝ) * p.2 - 1 < (i₂ : ℝ) := h2
      have hi2' : (i₂ : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * p.2 := h2'
      rcases le_total p.1 p.2 with h12 | h21
      · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, abs_sub_comm]
        linarith [le_abs_self ((i₂ : ℝ) - (i₁ : ℝ))]
      · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
        linarith [le_abs_self ((i₁ : ℝ) - (i₂ : ℝ))]
    exact_mod_cast (by linarith : (1 : ℝ) < (Int.natAbs ((i₁ : ℤ) - i₂) : ℝ))
  let q₀ : Fin (m + 3) × Fin (m + 3) :=
    if i₁ ≤ i₂ then (⟨i₁, hi₁_lt⟩, ⟨i₂, hi₂_lt⟩) else (⟨i₂, hi₂_lt⟩, ⟨i₁, hi₁_lt⟩)
  have hq₀_mem : q₀ ∈ upperBlocks (m + 3) := by
    dsimp [upperBlocks, q₀]; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h12 : i₁ ≤ i₂
    · simp only [h12, ↓reduceIte]; rw [show Int.natAbs ((i₁ : ℤ) - i₂) = i₂ - i₁ by omega] at hgap
      omega
    · simp only [h12, ↓reduceIte]; rw [show Int.natAbs ((i₁ : ℤ) - i₂) = i₁ - i₂ by omega] at hgap
      omega
  have ha_eq : a_seq m = (q₀.1.1 : ℝ) / (m + 3 : ℕ) := by
    dsimp [a_seq, q₀, i₁, i₂]
    by_cases h12 : ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ ≤ ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊
    · simp only [h12, ↓reduceIte, min_eq_left h12]
    · have h21 := Nat.le_of_not_ge h12
      simp only [h12, ↓reduceIte, min_eq_right h21]
  have hb_eq : b_seq m = ((q₀.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ) := by
    dsimp [b_seq, q₀, i₁, i₂]
    by_cases h12 : ⌊((m + 3 : ℕ) : ℝ) * p.1⌋₊ ≤ ⌊((m + 3 : ℕ) : ℝ) * p.2⌋₊
    · simp only [h12, ↓reduceIte, max_eq_right h12]
    · have h21 := Nat.le_of_not_ge h12
      simp only [h12, ↓reduceIte, max_eq_left h21]
  have hg_eq : g (b_seq m) - g (a_seq m) =
      L (((q₀.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q₀.1.1 : ℝ) / (m + 3 : ℕ)) ω' := by
    dsimp only [g]; rw [ha_eq, hb_eq, max_eq_left (by positivity), max_eq_left (by positivity)]
  rw [hg_eq]
  have hp_q0 : p ∈ blockRect (m + 3) q₀ ∨ p ∈ blockRect (m + 3) (Prod.swap q₀) := by
    have h1 := hp_in p.1 hrat.2.1 hrat.1.1
    have h2 := hp_in p.2 hrat.2.2 hrat.1.2
    dsimp [q₀]; split_ifs with h <;> [exact Or.inl ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩]
  have hsum_single : f m p =
      Set.indicator (blockRect (m + 3) q₀) (fun _ ↦ val m q₀) p +
      Set.indicator (blockRect (m + 3) (Prod.swap q₀)) (fun _ ↦ val m q₀) p :=
    Finset.sum_eq_single q₀
      (fun q hq hq_ne ↦ by
        obtain ⟨hn1, hn2⟩ := blockRect_disjoint_pair_mem hq hq₀_mem hq_ne hp_q0
        simp [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2])
      (fun h ↦ absurd hq₀_mem h)
  have hdisj_self : Disjoint (blockRect (m + 3) q₀) (blockRect (m + 3) (Prod.swap q₀)) :=
    pairwiseDisjoint_blockRect (m + 3) (Set.mem_univ _) (Set.mem_univ _) fun heq ↦ by
      have h2 := (Finset.mem_filter.mp hq₀_mem).2
      have h1 := congrArg Prod.fst heq; simp at h1; omega
  change clampNegRpow r ((m + 1 : ℕ) : ℝ) (Real.Gamma (1 - α) ^ (1 / α) *
      (L (((q₀.2.1 + 1 : ℕ) : ℝ) / (m + 3 : ℕ)) ω' - L ((q₀.1.1 : ℝ) / (m + 3 : ℕ)) ω')) = f m p
  rw [hsum_single]
  rcases hp_q0 with hmem | hmem
  · simp [Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (fun h2 ↦ Set.disjoint_left.mp hdisj_self hmem h2), val]
  · simp [Set.indicator_of_notMem (fun h1 ↦ Set.disjoint_left.mp hdisj_self h1 hmem),
      Set.indicator_of_mem hmem, val]

lemma norm_charFun_sub_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {X Y : Ω₀ → ℝ} (hXm : AEMeasurable X P₀) (hYm : AEMeasurable Y P₀)
    (hXY : Integrable (fun ω ↦ |X ω - Y ω|) P₀) (u : ℝ) :
    ‖charFun (P₀.map X) u - charFun (P₀.map Y) u‖ ≤ |u| * ∫ ω, |X ω - Y ω| ∂P₀ := by
  have heq (Z : Ω₀ → ℝ) (hZm : AEMeasurable Z P₀) :
      charFun (P₀.map Z) u = ∫ ω, Complex.exp ((u : ℂ) * (Z ω : ℂ) * Complex.I) ∂P₀ := by
    rw [charFun_apply_real, integral_map hZm (by fun_prop)]
  rw [heq X hXm, heq Y hYm]
  have hInt (Z : Ω₀ → ℝ) (hZm : AEMeasurable Z P₀) :
      Integrable (fun ω ↦ Complex.exp ((u : ℂ) * (Z ω : ℂ) * Complex.I)) P₀ :=
    Integrable.of_bound (Complex.continuous_exp.measurable.comp_aemeasurable
      ((aemeasurable_const.mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable hZm)).mul_const
          _)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [show (u : ℂ) * (Z ω : ℂ) * Complex.I = ((u * Z ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [← integral_sub (hInt X hXm) (hInt Y hYm)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (((hInt X hXm).sub (hInt Y hYm)).norm) (hXY.const_mul _) fun ω ↦ ?_
  have hfac : Complex.exp ((u : ℂ) * (X ω : ℂ) * Complex.I) -
        Complex.exp ((u : ℂ) * (Y ω : ℂ) * Complex.I) =
      Complex.exp (((u * Y ω : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((u * (X ω - Y ω) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2
    · push_cast; ring
    · push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs, abs_mul])


end DistributionalConvergence

end Papers.arxiv_2409_09498

end
