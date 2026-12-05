module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Blatt, Uta Freiberg, Vladimir
   Shikhman, "Mathematics of Family Planning in Talmud", arXiv:2408.09387 (v1),
   https://arxiv.org/abs/2408.09387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09387.SpecialRules

/-!
# Almost-Sure Finiteness, Integrability, and Series Expectations (`arXiv:2408.09387v1`)

This module establishes:
1. Almost-sure finiteness `∀ᵐ ω ∂μ, familyStoppingTime ξ n k ω ≠ ⊤` for every birth process.
2. Integrability of `T_{n,k}`, `B_{T_{n,k}}`, and `G_{T_{n,k}}` (`𝔼[T_{n,k}] < ∞`).
3. Infinite-series formulas for `expectedFamilySize`, `expectedBoys`, and `expectedGirls`,
   and the gender-swap identity `G(n, k, p) = B(k, n, 1 - p)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2408_09387

section AlmostSureFiniteness

private lemma canonicalBirthMeasure_all_bool_Ico {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (a b : ℕ) (val : Bool) :
    (canonicalBirthMeasure p hp0.le hp1.le)
      {ω : ℕ → Bool | ∀ i ∈ Finset.Ico a b, ω i = val} =
      ENNReal.ofReal ((if val then p else 1 - p) ^ (b - a)) := by
  let ber := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
  let S : Finset (Finset.Ico a b → Bool) := {fun _ ↦ val}
  have hpre : {ω : ℕ → Bool | ∀ i ∈ Finset.Ico a b, ω i = val} =
      (Finset.Ico a b).restrict ⁻¹' (S : Set (Finset.Ico a b → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_singleton, Set.mem_singleton_iff, S]
    constructor
    · intro h; ext ⟨i, hi⟩; exact h i hi
    · intro h i hi; exact congrFun h ⟨i, hi⟩
  rw [hpre, ← Measure.map_apply (Finset.measurable_restrict _) (Finset.measurableSet _),
    canonicalBirthMeasure_def, Measure.infinitePi_map_restrict (μ := fun _ : ℕ ↦ ber),
    Finset.coe_singleton, Measure.pi_singleton]
  have hsing : ber {val} = ENNReal.ofReal (if val then p else 1 - p) := by
    cases val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _) (by decide) rfl]
      congr 1; exact Subtype.ext (Real.coe_toNNReal (1 - p) (sub_nonneg.mpr hp1.le)).symm
    · simp only [↓reduceIte]
      rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _) rfl (by decide)]
      congr 1; exact Subtype.ext (Real.coe_toNNReal p hp0.le).symm
  simp only [hsing, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Nat.card_Ico]
  split_ifs
  · rw [← ENNReal.ofReal_pow hp0.le]
  · rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hp1.le)]

private lemma canonicalBirthMeasure_ae_exists_count_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (val : Bool) :
    ∀ᵐ ω ∂canonicalBirthMeasure p hp0.le hp1.le,
      ∃ m : ℕ, n ≤ ((Finset.range m).filter (fun i ↦ ω i = val)).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Filter.Eventually.of_forall fun _ ↦ ⟨0, Nat.zero_le _⟩
  · let μ₀ := canonicalBirthMeasure p hp0.le hp1.le
    let q : ℝ := if val then p else 1 - p
    have hq0 : 0 < q := by dsimp [q]; split_ifs <;> linarith
    have hq1 : q < 1 := by dsimp [q]; split_ifs <;> linarith
    let B : ℕ → Set (ℕ → Bool) :=
      fun k ↦ {ω | ∀ i ∈ Finset.Ico (k * n) ((k + 1) * n), ω i = val}
    have hmeasB : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦ by
      have heq : B k = ⋂ i ∈ Finset.Ico (k * n) ((k + 1) * n),
          (fun ω : ℕ → Bool ↦ ω i) ⁻¹' {val} := by
        ext ω; simp [B]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_eq_fun (measurable_pi_apply i) measurable_const
    have hprob_prefix : ∀ N : ℕ, μ₀ (⋂ k < N, (B k)ᶜ) = ENNReal.ofReal ((1 - q ^ n) ^ N) := by
      intro N
      induction N with
      | zero => simp [μ₀]
      | succ N ih =>
        have hsplit : (⋂ k < N + 1, (B k)ᶜ) = (⋂ k < N, (B k)ᶜ) ∩ (B N)ᶜ := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff]
          constructor
          · intro h; exact ⟨fun k hk ↦ h k (Nat.lt_succ_of_lt hk), h N (Nat.lt_succ_self N)⟩
          · rintro ⟨h1, h2⟩ k hk
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact h1 k hlt
            · exact h2
        let ber := bernoulliMeasure true false ⟨p, hp0.le, hp1.le⟩
        have hbase : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i)
            (Measure.infinitePi (fun _ : ℕ ↦ ber)) :=
          iIndepFun_infinitePi
            (P := fun _ : ℕ ↦ ber) (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
        have hdisj : Disjoint (Finset.range (N * n)) (Finset.Ico (N * n) ((N + 1) * n)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          rw [Finset.mem_range] at hi1
          rw [Finset.mem_Ico] at hi2
          omega
        have hfin := iIndepFun.indepFun_finset
          (Finset.range (N * n)) (Finset.Ico (N * n) ((N + 1) * n)) hdisj hbase
          (fun i ↦ measurable_pi_apply i)
        let S1 : Set (Finset.range (N * n) → Bool) :=
          {g | ∀ k < N, ¬ ∀ i ∈ Finset.Ico (k * n) ((k + 1) * n),
            ∃ hi : i ∈ Finset.range (N * n), g ⟨i, hi⟩ = val}
        let S2 : Set (Finset.Ico (N * n) ((N + 1) * n) → Bool) :=
          {g | ¬ ∀ x : Finset.Ico (N * n) ((N + 1) * n), g x = val}
        have hpre1 : (⋂ k < N, (B k)ᶜ) = (Finset.range (N * n)).restrict ⁻¹' S1 := by
          ext ω
          simp only [Set.mem_iInter, Set.mem_compl_iff, B, Set.mem_ofPred_eq,
            Set.mem_preimage, S1]
          refine forall₂_congr fun k hk ↦ not_congr ?_
          refine forall₂_congr fun i hi ↦ ?_
          have hilt : i ∈ Finset.range (N * n) := by
            rw [Finset.mem_Ico] at hi
            rw [Finset.mem_range]
            have : (k + 1) * n ≤ N * n := Nat.mul_le_mul_right n hk
            omega
          exact ⟨fun h ↦ ⟨hilt, h⟩, fun ⟨_, h⟩ ↦ h⟩
        have hpre2 : (B N)ᶜ = (Finset.Ico (N * n) ((N + 1) * n)).restrict ⁻¹' S2 := by
          ext ω
          simp only [Set.mem_compl_iff, B, Set.mem_ofPred_eq, Set.mem_preimage, S2]
          refine not_congr ?_
          constructor
          · intro h ⟨i, hi⟩; exact h i hi
          · intro h i hi; exact h ⟨i, hi⟩
        have hinter_mul : μ₀ ((⋂ k < N, (B k)ᶜ) ∩ (B N)ᶜ) =
            μ₀ (⋂ k < N, (B k)ᶜ) * μ₀ (B N)ᶜ := by
          rw [hpre1, hpre2]
          dsimp only [μ₀]
          rw [canonicalBirthMeasure_def]
          exact hfin.measure_inter_preimage_eq_mul S1 S2 .of_discrete .of_discrete
        rw [hsplit, hinter_mul, ih,
          prob_compl_eq_one_sub (hmeasB N),
          canonicalBirthMeasure_all_bool_Ico hp0 hp1 (N * n) ((N + 1) * n) val]
        have hsub_n : (N + 1) * n - N * n = n := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
        rw [hsub_n]
        have hqn1 : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity),
          ← ENNReal.ofReal_mul (by positivity), pow_succ]
    have hzero : μ₀ (⋂ k : ℕ, (B k)ᶜ) = 0 := by
      refine le_antisymm ?_ bot_le
      have hqn1 : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have htend : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((1 - q ^ n) ^ N)) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hqn1)
          (sub_lt_self 1 (pow_pos hq0 n))
      refine ge_of_tendsto' htend fun N ↦ ?_
      rw [← hprob_prefix N]
      exact measure_mono (fun ω hω ↦ Set.mem_iInter₂.mpr fun k _ ↦ Set.mem_iInter.mp hω k)
    rw [ae_iff]
    refine measure_mono_null (fun ω hnot ↦ ?_) hzero
    simp only [Set.mem_ofPred_eq, not_exists, not_le] at hnot
    rw [Set.mem_iInter]
    intro k hBk
    have hsub : Finset.Ico (k * n) ((k + 1) * n) ⊆
        (Finset.range ((k + 1) * n)).filter (fun i ↦ ω i = val) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2, hBk i (Finset.mem_Ico.mpr hi)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left] at hcard
    have hlt := hnot ((k + 1) * n)
    rw [Nat.add_mul, one_mul] at hlt
    exact absurd hcard (not_le.mpr hlt)

/-- Under any birth process, `familyStoppingTime ξ n k` is almost surely finite. -/
theorem IsBirthProcess.ae_familyStoppingTime_ne_top
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    ∀ᵐ ω ∂μ, familyStoppingTime ξ n k ω ≠ ⊤ := by
  have hae_can : ∀ᵐ ω' ∂canonicalBirthMeasure p h.pos.le h.lt_one.le,
      familyStoppingTime canonicalBirthSeq n k ω' ≠ ⊤ := by
    have hb := canonicalBirthMeasure_ae_exists_count_ge h.pos h.lt_one n true
    have hg := canonicalBirthMeasure_ae_exists_count_ge h.pos h.lt_one k false
    filter_upwards [hb, hg] with ω' ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    have hm₁' : n ≤ boysCount canonicalBirthSeq m₁ ω' := by
      simpa [boysCount_def] using hm₁
    have hm₂' : k ≤ girlsCount canonicalBirthSeq m₂ ω' := by
      simpa [girlsCount_def] using hm₂
    have hm : familyStoppingTime canonicalBirthSeq n k ω' ≤ ((max m₁ m₂ : ℕ) : ℕ∞) := by
      rw [familyStoppingTime_le_coe_iff]
      refine ⟨le_trans hm₁' (boysCount_mono canonicalBirthSeq ω' (le_max_left m₁ m₂)),
        le_trans hm₂' (girlsCount_mono canonicalBirthSeq ω' (le_max_right m₁ m₂))⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hm
  have hmeas_seq : Measurable (fun ω i ↦ ξ i ω) := measurable_pi_iff.mpr h.measurable
  have hmeas_can : ∀ i : ℕ, Measurable (canonicalBirthSeq i) := fun i ↦ by
    have : canonicalBirthSeq i = fun f : ℕ → Bool ↦ f i := by ext f; simp
    rw [this]; exact measurable_pi_apply i
  have hmeas_set : MeasurableSet {ω' : ℕ → Bool |
      familyStoppingTime canonicalBirthSeq n k ω' = ⊤} := by
    have heq : {ω' : ℕ → Bool | familyStoppingTime canonicalBirthSeq n k ω' = ⊤} =
        {ω' : ℕ → Bool | (familyStoppingTime canonicalBirthSeq n k ω' : ℝ≥0∞) = ⊤} := by
      ext ω'; simp
    rw [heq]
    exact measurableSet_eq_fun
      (measurable_familyStoppingTime_toENNReal canonicalBirthSeq hmeas_can n k)
      measurable_const
  simp only [ae_iff, not_not] at hae_can ⊢
  have hpre : {ω | familyStoppingTime ξ n k ω = ⊤} =
      (fun ω i ↦ ξ i ω) ⁻¹' {ω' | familyStoppingTime canonicalBirthSeq n k ω' = ⊤} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, familyStoppingTime_def,
      boysCount_def, girlsCount_def, canonicalBirthSeq_apply]
  rw [hpre, ← Measure.map_apply hmeas_seq hmeas_set, h.map_seq_eq_canonical, hae_can]

end AlmostSureFiniteness

section SeriesExpectations

/-- Stepwise contribution to `B(n, k, p)` at stopping value `T = ℓ + 1`. -/
def boysStepPmf (p : ℝ) (n k ℓ : ℕ) : ℝ :=
  (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
    (n : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
  (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
    ((ℓ + 1 - k : ℕ) : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0)

theorem boysStepPmf_def (p : ℝ) (n k ℓ : ℕ) :
    boysStepPmf p n k ℓ =
      (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
        (n : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
      (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
        ((ℓ + 1 - k : ℕ) : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) *
          p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0) := by
  unfold boysStepPmf
  rfl

lemma boysStepPmf_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k ℓ : ℕ) :
    0 ≤ boysStepPmf p n k ℓ := by
  unfold boysStepPmf
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

/-- Stepwise contribution to `G(n, k, p)` at stopping value `T = ℓ + 1`. -/
def girlsStepPmf (p : ℝ) (n k ℓ : ℕ) : ℝ :=
  (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
    ((ℓ + 1 - n : ℕ) : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
  (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
    (k : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0)

theorem girlsStepPmf_def (p : ℝ) (n k ℓ : ℕ) :
    girlsStepPmf p n k ℓ =
      (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
        ((ℓ + 1 - n : ℕ) : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) +
      (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
        (k : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0) := by
  unfold girlsStepPmf
  rfl

lemma girlsStepPmf_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k ℓ : ℕ) :
    0 ≤ girlsStepPmf p n k ℓ := by
  unfold girlsStepPmf
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

lemma boysStepPmf_add_girlsStepPmf (p : ℝ) (n k ℓ : ℕ) :
    boysStepPmf p n k ℓ + girlsStepPmf p n k ℓ = (ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ := by
  rw [boysStepPmf, girlsStepPmf, stoppingTimePmf_def]
  split_ifs <;> try simp only [zero_add, add_zero, mul_zero]
  · have hcast1 : ((ℓ + 1 - n : ℕ) : ℝ) = (ℓ + 1 : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast2 : ((ℓ + 1 - k : ℕ) : ℝ) = (ℓ + 1 : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast1, hcast2]; ring
  · have hcast1 : ((ℓ + 1 - n : ℕ) : ℝ) = (ℓ + 1 : ℝ) - (n : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast1]; ring
  · have hcast2 : ((ℓ + 1 - k : ℕ) : ℝ) = (ℓ + 1 : ℝ) - (k : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast2]; ring

lemma girlsStepPmf_eq_boysStepPmf_swap (p : ℝ) (n k ℓ : ℕ) :
    girlsStepPmf p n k ℓ = boysStepPmf (1 - p) k n ℓ := by
  unfold girlsStepPmf boysStepPmf
  have h1p : 1 - (1 - p) = p := by ring
  rw [h1p, add_comm]
  congr 1
  · split_ifs with h1 h2
    · ring
    · omega
    · omega
    · rfl
  · split_ifs with h1 h2
    · ring
    · omega
    · omega
    · rfl

lemma summable_boysStepPmf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    Summable (boysStepPmf p n k) := by
  refine (summable_succ_mul_stoppingTimePmf hp0 hp1 n k).of_nonneg_of_le
    (boysStepPmf_nonneg hp0.le hp1.le n k) (fun ℓ ↦ ?_)
  rw [← boysStepPmf_add_girlsStepPmf]
  linarith [girlsStepPmf_nonneg hp0.le hp1.le n k ℓ]

lemma summable_girlsStepPmf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n k : ℕ) :
    Summable (girlsStepPmf p n k) := by
  have hs := summable_boysStepPmf (sub_pos.mpr hp1) (sub_lt_self 1 hp0) k n
  exact hs.congr fun ℓ ↦ (girlsStepPmf_eq_boysStepPmf_swap p n k ℓ).symm

private lemma measurable_eval_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {f : ℕ → Ω → ℕ} (hf : ∀ m, Measurable (f m)) {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable (fun ω ↦ f (τ ω) ω) := by
  refine measurable_to_countable' fun c ↦ ?_
  have hpre : (fun ω ↦ f (τ ω) ω) ⁻¹' {c} = ⋃ m : ℕ, (τ ⁻¹' {m} ∩ f m ⁻¹' {c}) := by
    ext ω; simp [eq_comm]
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦
    (hτ (measurableSet_singleton m)).inter (hf m (measurableSet_singleton c))

private lemma integral_natCast_eq_lintegral
    {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℕ) (hf : Measurable f) :
    (∫ ω, (f ω : ℝ) ∂μ) = (∫⁻ ω, (f ω : ℝ≥0∞) ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    (measurable_from_top.comp hf).aestronglyMeasurable]
  simp [ENNReal.ofReal_natCast]

private lemma lintegral_stoppingTime_func_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0)
    (g : ℕ → Ω → ℝ≥0∞) :
    (∫⁻ ω, g (familyStoppingTime ξ n k ω).toNat ω ∂μ) =
      ∑' ℓ : ℕ, ∫⁻ ω in {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)},
        g (ℓ + 1) ω ∂μ := by
  let E : ℕ → Set Ω := fun ℓ ↦ {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)}
  have hmeasE : ∀ ℓ : ℕ, MeasurableSet (E ℓ) := fun ℓ ↦ by
    have heq : E ℓ = {ω | (familyStoppingTime ξ n k ω : ℝ≥0∞) =
        (((ℓ + 1 : ℕ) : ℕ∞) : ℝ≥0∞)} := by
      ext ω
      simp only [E, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ by simp [h], fun h ↦ by exact_mod_cast h⟩
    rw [heq]
    exact measurableSet_eq_fun (measurable_familyStoppingTime_toENNReal ξ h.measurable n k)
      measurable_const
  have hdisj : Pairwise (fun ℓ₁ ℓ₂ ↦ Disjoint (E ℓ₁) (E ℓ₂)) := by
    intro ℓ₁ ℓ₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    have heq : (((ℓ₁ + 1 : ℕ) : ℕ∞)) = ((ℓ₂ + 1 : ℕ) : ℕ∞) := h1.symm.trans h2
    have hsucc : ℓ₁ + 1 = ℓ₂ + 1 := ENat.natCast_inj.mp heq
    omega
  have hcompl : (⋃ ℓ : ℕ, E ℓ)ᶜ = {ω | familyStoppingTime ξ n k ω = ⊤} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, E, Set.mem_ofPred_eq]
    cases hT : familyStoppingTime ξ n k ω with
    | top =>
      exact ⟨fun _ ↦ rfl, fun _ ⟨i, hi⟩ ↦ ENat.top_ne_natCast (i + 1) hi⟩
    | coe m =>
      have hm0 : m ≠ 0 := by
        intro hm
        subst hm
        have hbg := boysCount_and_girlsCount_of_familyStoppingTime_eq_coe hT
        simp only [boysCount_zero, girlsCount_zero, nonpos_iff_eq_zero] at hbg
        rcases hnk with hn | hk
        · exact hn hbg.1
        · exact hk hbg.2
      simp only [ENat.natCast_ne_top, iff_false, not_not]
      refine ⟨m - 1, ?_⟩
      congr 1
      omega
  have hnull : μ (⋃ ℓ : ℕ, E ℓ)ᶜ = 0 := by
    rw [hcompl]
    have hae := h.ae_familyStoppingTime_ne_top n k
    simp only [ae_iff, not_not] at hae
    exact hae
  rw [← lintegral_add_compl _ (MeasurableSet.iUnion hmeasE),
    setLIntegral_measure_zero _ _ hnull, add_zero, lintegral_iUnion hmeasE hdisj]
  refine tsum_congr fun ℓ ↦ setLIntegral_congr_fun (hmeasE ℓ) fun ω hω ↦ ?_
  have hto : (familyStoppingTime ξ n k ω).toNat = ℓ + 1 := by
    rw [hω, ENat.toNat_natCast]
  rw [hto]

/-- Expected family size as an infinite series for `(n, k) ≠ (0, 0)`. -/
theorem IsBirthProcess.expectedFamilySize_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    expectedFamilySize μ ξ n k = ∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ) := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  rw [expectedFamilySize_def,
    integral_natCast_eq_lintegral μ _ (measurable_familyStoppingTime_toNat ξ h.measurable n k),
    lintegral_stoppingTime_func_eq_tsum h hnk (fun m _ ↦ (m : ℝ≥0∞))]
  have hterm : ∀ ℓ : ℕ,
      (∫⁻ _ in {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)},
        ((ℓ + 1 : ℕ) : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal ((ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ) := by
    intro ℓ
    rw [setLIntegral_const, ← h.measureReal_familyStoppingTime_eq_succ n k ℓ,
      measureReal_def, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
    norm_cast
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun ℓ ↦ mul_nonneg (by positivity) (stoppingTimePmf_nonneg h.pos.le h.lt_one.le n k ℓ))
    (summable_succ_mul_stoppingTimePmf h.pos h.lt_one n k),
    ENNReal.toReal_ofReal (tsum_nonneg fun ℓ ↦
      mul_nonneg (by positivity) (stoppingTimePmf_nonneg h.pos.le h.lt_one.le n k ℓ))]

/-- `𝔼[T_{n,k}] < ∞`: `(familyStoppingTime ξ n k ω).toNat` is Bochner integrable. -/
theorem IsBirthProcess.integrable_familyStoppingTime_toReal
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    Integrable (fun ω ↦ ((familyStoppingTime ξ n k ω).toNat : ℝ)) μ := by
  have : IsProbabilityMeasure μ := h.isProbabilityMeasure
  have hmeas : Measurable (fun ω ↦ ((familyStoppingTime ξ n k ω).toNat : ℝ)) :=
    measurable_from_top.comp (measurable_familyStoppingTime_toNat ξ h.measurable n k)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hle : ∀ ω : Ω, ‖((familyStoppingTime ξ n k ω).toNat : ℝ)‖ₑ ≤
      ((familyStoppingTime ξ n k ω).toNat : ℝ≥0∞) := by
    intro ω
    rw [Real.eNorm_eq_ofReal (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  by_cases hnk : n ≠ 0 ∨ k ≠ 0
  · rw [lintegral_stoppingTime_func_eq_tsum h hnk (fun m _ ↦ (m : ℝ≥0∞))]
    have hterm : ∀ ℓ : ℕ,
        (∫⁻ _ in {ω | familyStoppingTime ξ n k ω = ((ℓ + 1 : ℕ) : ℕ∞)},
          ((ℓ + 1 : ℕ) : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal ((ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ) := by
      intro ℓ
      rw [setLIntegral_const, ← h.measureReal_familyStoppingTime_eq_succ n k ℓ,
        measureReal_def, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      norm_cast
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun ℓ ↦ mul_nonneg (by positivity) (stoppingTimePmf_nonneg h.pos.le h.lt_one.le n k ℓ))
      (summable_succ_mul_stoppingTimePmf h.pos h.lt_one n k)]
    exact ENNReal.ofReal_lt_top
  · push Not at hnk
    rcases hnk with ⟨rfl, rfl⟩
    simp [familyStoppingTime_zero_zero, ENNReal.zero_lt_top]

/-- Bochner integrability of stopped boy count `B_{T_{n,k}}`. -/
theorem IsBirthProcess.integrable_boysCount_stopped
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    Integrable (fun ω ↦ (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ)) μ := by
  refine (h.integrable_familyStoppingTime_toReal n k).mono'
    (measurable_from_top.comp (measurable_eval_nat (measurable_boysCount ξ h.measurable)
      (measurable_familyStoppingTime_toNat ξ h.measurable n k))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show boysCount ξ (familyStoppingTime ξ n k ω).toNat ω ≤
      (familyStoppingTime ξ n k ω).toNat by
    have htot := boysCount_add_girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω
    omega)

/-- Bochner integrability of stopped girl count `G_{T_{n,k}}`. -/
theorem IsBirthProcess.integrable_girlsCount_stopped
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    Integrable (fun ω ↦ (girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ)) μ := by
  refine (h.integrable_familyStoppingTime_toReal n k).mono'
    (measurable_from_top.comp (measurable_eval_nat (measurable_girlsCount ξ h.measurable)
      (measurable_familyStoppingTime_toNat ξ h.measurable n k))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω ≤
      (familyStoppingTime ξ n k ω).toNat by
    have htot := boysCount_add_girlsCount ξ (familyStoppingTime ξ n k ω).toNat ω
    omega)

/-- Expected boys `B(n, k, p)` as an infinite series for `(n, k) ≠ (0, 0)`. -/
theorem IsBirthProcess.expectedBoys_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    expectedBoys μ ξ n k = ∑' ℓ : ℕ, boysStepPmf p n k ℓ := by
  have hmeas_can : ∀ i : ℕ, Measurable (canonicalBirthSeq i) := fun i ↦ by
    have : canonicalBirthSeq i = fun f : ℕ → Bool ↦ f i := by ext f; simp
    rw [this]; exact measurable_pi_apply i
  have hcan : expectedBoys (canonicalBirthMeasure p h.pos.le h.lt_one.le) canonicalBirthSeq n k =
      ∑' ℓ : ℕ, boysStepPmf p n k ℓ := by
    have hcan_proc := isBirthProcess_canonical h.pos h.lt_one
    rw [expectedBoys_def,
      integral_natCast_eq_lintegral _ _ (measurable_eval_nat
        (measurable_boysCount _ hmeas_can)
        (measurable_familyStoppingTime_toNat canonicalBirthSeq hmeas_can n k)),
      lintegral_stoppingTime_func_eq_tsum hcan_proc hnk
        (fun m ω ↦ (boysCount canonicalBirthSeq m ω : ℝ≥0∞))]
    have hterm : ∀ ℓ : ℕ,
        (∫⁻ ω in {ω' | familyStoppingTime canonicalBirthSeq n k ω' = ((ℓ + 1 : ℕ) : ℕ∞)},
          (boysCount canonicalBirthSeq (ℓ + 1) ω : ℝ≥0∞)
          ∂canonicalBirthMeasure p h.pos.le h.lt_one.le) =
        ENNReal.ofReal (boysStepPmf p n k ℓ) := by
      intro ℓ
      let A₁ : Set (ℕ → Bool) := {ω' | 1 ≤ n ∧ canonicalBirthSeq ℓ ω' = true ∧
        boysCount canonicalBirthSeq ℓ ω' = n - 1 ∧ k ≤ girlsCount canonicalBirthSeq ℓ ω'}
      let A₂ : Set (ℕ → Bool) := {ω' | 1 ≤ k ∧ canonicalBirthSeq ℓ ω' = false ∧
        girlsCount canonicalBirthSeq ℓ ω' = k - 1 ∧ n ≤ boysCount canonicalBirthSeq ℓ ω'}
      have hsplit : {ω' | familyStoppingTime canonicalBirthSeq n k ω' = ((ℓ + 1 : ℕ) : ℕ∞)} =
          A₁ ∪ A₂ := by
        ext ω'; exact familyStoppingTime_eq_succ_iff ω'
      have hdisj : Disjoint A₁ A₂ := by
        rw [Set.disjoint_left]; intro ω' h1 h2
        have hb1 := h1.2.1; have hb2 := h2.2.1; rw [hb1] at hb2; exact Bool.noConfusion hb2
      have hm1 : MeasurableSet A₁ := by
        by_cases h1 : 1 ≤ n
        · have heq : A₁ = {ω' | canonicalBirthSeq ℓ ω' = true} ∩
              ({ω' | boysCount canonicalBirthSeq ℓ ω' = n - 1} ∩
               {ω' | k ≤ girlsCount canonicalBirthSeq ℓ ω'}) := by ext ω'; simp [A₁, h1]
          rw [heq]
          exact (measurableSet_eq_fun (hmeas_can ℓ) measurable_const).inter
            ((measurableSet_eq_fun (measurable_boysCount _ hmeas_can ℓ) measurable_const).inter
              (measurableSet_le measurable_const (measurable_girlsCount _ hmeas_can ℓ)))
        · have : A₁ = ∅ := by ext ω'; simp [A₁, h1]
          rw [this]; exact MeasurableSet.empty
      have hm2 : MeasurableSet A₂ := by
        by_cases h1 : 1 ≤ k
        · have heq : A₂ = {ω' | canonicalBirthSeq ℓ ω' = false} ∩
              ({ω' | girlsCount canonicalBirthSeq ℓ ω' = k - 1} ∩
               {ω' | n ≤ boysCount canonicalBirthSeq ℓ ω'}) := by ext ω'; simp [A₂, h1]
          rw [heq]
          exact (measurableSet_eq_fun (hmeas_can ℓ) measurable_const).inter
            ((measurableSet_eq_fun (measurable_girlsCount _ hmeas_can ℓ) measurable_const).inter
              (measurableSet_le measurable_const (measurable_boysCount _ hmeas_can ℓ)))
        · have : A₂ = ∅ := by ext ω'; simp [A₂, h1]
          rw [this]; exact MeasurableSet.empty
      rw [hsplit, lintegral_union hm2 hdisj]
      have hI₁ : (∫⁻ ω in A₁, (boysCount canonicalBirthSeq (ℓ + 1) ω : ℝ≥0∞)
          ∂canonicalBirthMeasure p h.pos.le h.lt_one.le) =
          ENNReal.ofReal (if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
            (n : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0) := by
        have hconst : Set.EqOn (fun ω ↦ (boysCount canonicalBirthSeq (ℓ + 1) ω : ℝ≥0∞))
            (fun _ ↦ (n : ℝ≥0∞)) A₁ := by
          intro ω hω
          dsimp only
          rw [boysCount_succ, hω.2.1]
          simp [hω.2.2.1, Nat.sub_add_cancel hω.1]
        rw [setLIntegral_congr_fun hm1 hconst, setLIntegral_const]
        by_cases hcond : 1 ≤ n ∧ n - 1 + k ≤ ℓ
        · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
          have hset : A₁ = {ω' | canonicalBirthSeq ℓ ω' = true ∧
              boysCount canonicalBirthSeq ℓ ω' = n - 1} := by
            ext ω'; simp only [A₁, Set.mem_ofPred_eq, hcond.1, true_and]
            constructor
            · rintro ⟨ha, hb, _⟩; exact ⟨ha, hb⟩
            · rintro ⟨ha, hb⟩
              have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
              exact ⟨ha, hb, by omega⟩
          rw [hset]
          have hreal := canonicalBirthMeasure_birth_and_boysCount_eq h.pos h.lt_one
            (show n - 1 ≤ ℓ by omega)
          have hpow : n - 1 + 1 = n := Nat.sub_add_cancel hcond.1
          have hexp : ℓ - (n - 1) = ℓ + 1 - n := by omega
          rw [hpow, hexp] at hreal
          have hmeas_eq : (canonicalBirthMeasure p h.pos.le h.lt_one.le)
              {ω' | canonicalBirthSeq ℓ ω' = true ∧ boysCount canonicalBirthSeq ℓ ω' = n - 1} =
              ENNReal.ofReal ((Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n)) := by
            rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          rw [hmeas_eq, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
        · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hcond)]
          have hemp : A₁ = ∅ := by
            ext ω'; simp only [A₁, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hn, _, hb, hg⟩
            have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
            omega
          rw [hemp]; simp
      have hI₂ : (∫⁻ ω in A₂, (boysCount canonicalBirthSeq (ℓ + 1) ω : ℝ≥0∞)
          ∂canonicalBirthMeasure p h.pos.le h.lt_one.le) =
          ENNReal.ofReal (if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
            ((ℓ + 1 - k : ℕ) : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) *
              p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0) := by
        have hconst : Set.EqOn (fun ω ↦ (boysCount canonicalBirthSeq (ℓ + 1) ω : ℝ≥0∞))
            (fun _ ↦ ((ℓ + 1 - k : ℕ) : ℝ≥0∞)) A₂ := by
          intro ω hω
          dsimp only
          have hstep : girlsCount canonicalBirthSeq (ℓ + 1) ω = k := by
            rw [girlsCount_succ, hω.2.1]
            simp [hω.2.2.1, Nat.sub_add_cancel hω.1]
          have htot := boysCount_add_girlsCount canonicalBirthSeq (ℓ + 1) ω
          congr 1
          omega
        rw [setLIntegral_congr_fun hm2 hconst, setLIntegral_const]
        by_cases hcond : 1 ≤ k ∧ n + (k - 1) ≤ ℓ
        · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hcond hnot)]
          have hset : A₂ = {ω' | canonicalBirthSeq ℓ ω' = false ∧
              girlsCount canonicalBirthSeq ℓ ω' = k - 1} := by
            ext ω'; simp only [A₂, Set.mem_ofPred_eq, hcond.1, true_and]
            constructor
            · rintro ⟨ha, hg, _⟩; exact ⟨ha, hg⟩
            · rintro ⟨ha, hg⟩
              have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
              exact ⟨ha, hg, by omega⟩
          rw [hset]
          have hreal := canonicalBirthMeasure_birth_and_girlsCount_eq h.pos h.lt_one
            (show k - 1 ≤ ℓ by omega)
          have hpow : k - 1 + 1 = k := Nat.sub_add_cancel hcond.1
          have hexp : ℓ - (k - 1) = ℓ + 1 - k := by omega
          rw [hpow, hexp] at hreal
          have hmeas_eq : (canonicalBirthMeasure p h.pos.le h.lt_one.le)
              {ω' | canonicalBirthSeq ℓ ω' = false ∧ girlsCount canonicalBirthSeq ℓ ω' = k - 1} =
              ENNReal.ofReal ((Nat.choose ℓ (k - 1) : ℝ) * p ^ (ℓ + 1 - k) * (1 - p) ^ k) := by
            rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          rw [hmeas_eq, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
        · rw [ite_eq_right_iff.mpr (fun hyes ↦ absurd hyes hcond)]
          have hemp : A₂ = ∅ := by
            ext ω'; simp only [A₂, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hk, _, hg, hb⟩
            have htot := boysCount_add_girlsCount canonicalBirthSeq ℓ ω'
            omega
          rw [hemp]; simp
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr h.lt_one.le
      have hnonneg1 : 0 ≤ if 1 ≤ n ∧ n - 1 + k ≤ ℓ then
          (n : ℝ) * (Nat.choose ℓ (n - 1) : ℝ) * p ^ n * (1 - p) ^ (ℓ + 1 - n) else 0 := by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (pow_nonneg h.pos.le _)) (pow_nonneg h1p _)
        · exact le_rfl
      have hnonneg2 : 0 ≤ if 1 ≤ k ∧ n + (k - 1) ≤ ℓ then
          ((ℓ + 1 - k : ℕ) : ℝ) * (Nat.choose ℓ (k - 1) : ℝ) *
            p ^ (ℓ + 1 - k) * (1 - p) ^ k else 0 := by
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (pow_nonneg h.pos.le _)) (pow_nonneg h1p _)
        · exact le_rfl
      rw [hI₁, hI₂, ← ENNReal.ofReal_add hnonneg1 hnonneg2]
      rfl
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
      (fun ℓ ↦ boysStepPmf_nonneg h.pos.le h.lt_one.le n k ℓ)
      (summable_boysStepPmf h.pos h.lt_one n k),
      ENNReal.toReal_ofReal (tsum_nonneg fun ℓ ↦ boysStepPmf_nonneg h.pos.le h.lt_one.le n k ℓ)]
  have hmeas_seq : Measurable (fun ω i ↦ ξ i ω) := measurable_pi_iff.mpr h.measurable
  have hmeas_fn : Measurable (fun ω' : ℕ → Bool ↦
      (boysCount canonicalBirthSeq
        (familyStoppingTime canonicalBirthSeq n k ω').toNat ω' : ℝ≥0∞)) :=
    measurable_from_top.comp (measurable_eval_nat (measurable_boysCount _ hmeas_can)
      (measurable_familyStoppingTime_toNat canonicalBirthSeq hmeas_can n k))
  have hcomp : ∀ ω : Ω,
      (boysCount ξ (familyStoppingTime ξ n k ω).toNat ω : ℝ≥0∞) =
      (boysCount canonicalBirthSeq
        (familyStoppingTime canonicalBirthSeq n k (fun i ↦ ξ i ω)).toNat
        (fun i ↦ ξ i ω) : ℝ≥0∞) := by
    intro ω
    simp [familyStoppingTime_def, boysCount_def, girlsCount_def, canonicalBirthSeq_apply]
  rw [expectedBoys_def,
    integral_natCast_eq_lintegral μ _ (measurable_eval_nat (measurable_boysCount ξ h.measurable)
      (measurable_familyStoppingTime_toNat ξ h.measurable n k))]
  simp_rw [hcomp]
  rw [← lintegral_map hmeas_fn hmeas_seq, h.map_seq_eq_canonical,
    ← integral_natCast_eq_lintegral _ _
      (measurable_eval_nat (measurable_boysCount _ hmeas_can)
        (measurable_familyStoppingTime_toNat canonicalBirthSeq hmeas_can n k)),
    ← expectedBoys_def, hcan]

/-- Expected girls `G(n, k, p)` as an infinite series for `(n, k) ≠ (0, 0)`. -/
theorem IsBirthProcess.expectedGirls_eq_tsum
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    expectedGirls μ ξ n k = ∑' ℓ : ℕ, girlsStepPmf p n k ℓ := by
  have htot := h.expectedFamilySize_eq_tsum hnk
  have hboys := h.expectedBoys_eq_tsum hnk
  rw [expectedFamilySize_eq_expectedBoys_add_expectedGirls
    (h.integrable_boysCount_stopped n k) (h.integrable_girlsCount_stopped n k)] at htot
  have hsum_eq : (∑' ℓ : ℕ, ((ℓ + 1 : ℝ) * stoppingTimePmf p n k ℓ)) =
      (∑' ℓ : ℕ, boysStepPmf p n k ℓ) + (∑' ℓ : ℕ, girlsStepPmf p n k ℓ) := by
    rw [← Summable.tsum_add (summable_boysStepPmf h.pos h.lt_one n k)
      (summable_girlsStepPmf h.pos h.lt_one n k)]
    exact tsum_congr fun ℓ ↦ (boysStepPmf_add_girlsStepPmf p n k ℓ).symm
  linarith

/-- Gender-swap symmetry `G(n, k, p) = B(k, n, 1 - p)` on canonical birth processes. -/
theorem IsBirthProcess.expectedGirls_eq_expectedBoys_swap
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) (n k : ℕ) :
    expectedGirls μ ξ n k =
      expectedBoys
        (canonicalBirthMeasure (1 - p) (sub_nonneg.mpr h.lt_one.le) (sub_le_self 1 h.pos.le))
        canonicalBirthSeq k n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [expectedGirls_def, expectedBoys_def, familyStoppingTime_zero_zero,
        boysCount_def, girlsCount_def]
    · have h1 := h.expectedGirls_eq_tsum (Or.inr hk : 0 ≠ 0 ∨ k ≠ 0)
      have h2 := (isBirthProcess_canonical (sub_pos.mpr h.lt_one)
        (sub_lt_self 1 h.pos)).expectedBoys_eq_tsum (Or.inl hk : k ≠ 0 ∨ 0 ≠ 0)
      rw [h1, h2]
      exact tsum_congr (girlsStepPmf_eq_boysStepPmf_swap p 0 k)
  · have h1 := h.expectedGirls_eq_tsum (Or.inl hn : n ≠ 0 ∨ k ≠ 0)
    have h2 := (isBirthProcess_canonical (sub_pos.mpr h.lt_one)
      (sub_lt_self 1 h.pos)).expectedBoys_eq_tsum (Or.inr hn : k ≠ 0 ∨ n ≠ 0)
    rw [h1, h2]
    exact tsum_congr (girlsStepPmf_eq_boysStepPmf_swap p n k)

/-- Positivity of `G(n, k, p)` whenever `(n, k) ≠ (0, 0)` (nonzero denominator for `r(n, k, p)`). -/
theorem IsBirthProcess.expectedGirls_pos
    {Ω : Type*} {m0 : MeasurableSpace Ω} {p : ℝ} {ξ : ℕ → Ω → Bool} {μ : Measure Ω}
    (h : IsBirthProcess p ξ μ) {n k : ℕ} (hnk : n ≠ 0 ∨ k ≠ 0) :
    0 < expectedGirls μ ξ n k := by
  rw [h.expectedGirls_eq_tsum hnk]
  have hp := h.pos
  have h1p : 0 < 1 - p := sub_pos.mpr h.lt_one
  by_cases hk : 1 ≤ k
  · refine (summable_girlsStepPmf h.pos h.lt_one n k).tsum_pos
      (girlsStepPmf_nonneg h.pos.le h.lt_one.le n k) (n + (k - 1)) ?_
    rw [girlsStepPmf_def]
    have hc2 : 1 ≤ k ∧ n + (k - 1) ≤ n + (k - 1) := ⟨hk, le_rfl⟩
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc2 hnot)]
    have hpos1 : 0 ≤ if 1 ≤ n ∧ n - 1 + k ≤ n + (k - 1) then
        ((n + (k - 1) + 1 - n : ℕ) : ℝ) * ((n + (k - 1)).choose (n - 1) : ℝ) *
          p ^ n * (1 - p) ^ (n + (k - 1) + 1 - n) else 0 := by
      split_ifs <;> positivity
    have hch : 0 < ((n + (k - 1)).choose (k - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : 0 < (k : ℝ) * ((n + (k - 1)).choose (k - 1) : ℝ) *
        p ^ (n + (k - 1) + 1 - k) * (1 - p) ^ k := by positivity
    linarith
  · have hn : 1 ≤ n := by omega
    refine (summable_girlsStepPmf h.pos h.lt_one n k).tsum_pos
      (girlsStepPmf_nonneg h.pos.le h.lt_one.le n k) n ?_
    rw [girlsStepPmf_def]
    have hc1 : 1 ≤ n ∧ n - 1 + k ≤ n := by omega
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc1 hnot)]
    have hpos2 : 0 ≤ if 1 ≤ k ∧ n + (k - 1) ≤ n then
        (k : ℝ) * (n.choose (k - 1) : ℝ) * p ^ (n + 1 - k) * (1 - p) ^ k else 0 := by
      split_ifs <;> positivity
    have hsub : 0 < ((n + 1 - n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch : 0 < (n.choose (n - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos1 : 0 < ((n + 1 - n : ℕ) : ℝ) * (n.choose (n - 1) : ℝ) *
        p ^ n * (1 - p) ^ (n + 1 - n) := by positivity
    linarith

end SeriesExpectations

end Papers.arxiv_2408_09387
