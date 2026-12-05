module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "A straightforward proof of
   the critical value in the Hegselmann-Krause model: up to one-half", arXiv:2408.03718,
   https://arxiv.org/abs/2408.03718. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03718.MidpointPreservation

/-!
# Deterministic Quantile Configuration & One-Step Contraction (`1/2 ≤ ε ≤ 3/4`)

Defines the deterministic high-probability balanced configuration `BalancedSixthConfig n x` for
`n ≥ 240` and proves:

- `connected_zero_and_one_of_balanced`: `opinionGraph ε x` and `opinionGraph ε (hkStep ε x)` are
  both connected for `ε ≥ 1/2` via six quantile checkpoints and Lemma
  `\ref{condition to keep edge}` (`adj_hkStep_of_overlap_bound`).
- `hkStep_one_bounds_of_balanced`: for `1/2 ≤ ε ≤ 3/4`, one synchronous step `y = hkStep ε x`
  contracts all opinions into `[1/5, 4/5]` and places at least `(2/3) n` opinions in `[1/5, 7/10]`
  and `[3/10, 4/5]` respectively.

## Main declarations

- `Papers.arxiv_2408_03718.BalancedSixthConfig`
- `Papers.arxiv_2408_03718.connected_zero_and_one_of_balanced`
- `Papers.arxiv_2408_03718.hkStep_one_bounds_of_balanced`
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section QuantileSetup

/-- Canonical pairwise-disjoint `s`-th `1/40`-grid bin `[s/40, (s+1)/40)` (closed at `1` for
`s = 39`) on `[0, 1]`. -/
noncomputable def bin40Set {n : ℕ} (x : Fin n → ℝ) (s : Fin 40) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n ↦
    (s.1 : ℝ) / 40 ≤ x i ∧
      (if s.1 = 39 then x i ≤ 1 else x i < ((s.1 : ℝ) + 1) / 40)

private lemma bin40Set_subset_Icc {n : ℕ} (x : Fin n → ℝ) (s : Fin 40) :
    bin40Set x s ⊆ Finset.univ.filter fun i : Fin n ↦
      x i ∈ Set.Icc ((s.1 : ℝ) / 40) (((s.1 : ℝ) + 1) / 40) := by
  classical
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, ?_⟩
  split_ifs at h with hs39
  · rw [hs39]; norm_num; exact h.2
  · exact h.2.le

/-- Underlying interval `[s/40, (s+1)/40)` (or `[39/40, 1]` for `s = 39`) of `bin40Set`. -/
private noncomputable def bin40Interval (s : Fin 40) : Set ℝ :=
  if s.1 = 39 then Set.Icc (39 / 40 : ℝ) 1 else Set.Ico ((s.1 : ℝ) / 40) (((s.1 : ℝ) + 1) / 40)

private lemma measurableSet_bin40Interval (s : Fin 40) : MeasurableSet (bin40Interval s) := by
  dsimp [bin40Interval]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ico

private lemma uniformUnitMeasure_real_bin40Interval (s : Fin 40) :
    uniformUnitMeasure.real (bin40Interval s) = 1 / 40 := by
  dsimp [bin40Interval]
  split_ifs with hs39
  · rw [uniformUnitMeasure_real_Icc (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have ha : (0 : ℝ) ≤ (s.1 : ℝ) / 40 := by positivity
    have hb : ((s.1 : ℝ) + 1) / 40 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact_mod_cast (by omega : s.1 + 1 ≤ 40)
    have hsub : Set.Ico ((s.1 : ℝ) / 40) (((s.1 : ℝ) + 1) / 40) ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)
    have hlen : (0 : ℝ) ≤ ((s.1 : ℝ) + 1) / 40 - (s.1 : ℝ) / 40 := by
      have : ((s.1 : ℝ) + 1) / 40 - (s.1 : ℝ) / 40 = 1 / 40 := by ring
      linarith
    rw [Measure.real, uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr hsub, Real.volume_Ico, ENNReal.toReal_ofReal hlen]
    ring

private lemma card_bin40Set_cast_eq_sum_indicator {n : ℕ} (x : Fin n → ℝ) (s : Fin 40) :
    ((bin40Set x s).card : ℝ) =
      ∑ k : Fin n, (bin40Interval s).indicator (fun _ ↦ (1 : ℝ)) (x k) := by
  classical
  have hmem : ∀ k : Fin n, k ∈ bin40Set x s ↔ x k ∈ bin40Interval s := by
    intro k
    simp only [bin40Set, bin40Interval, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hs39
    · rw [hs39]; norm_num [Set.mem_Icc]
    · simp [Set.mem_Ico]
  have hfilter : bin40Set x s = Finset.univ.filter fun k : Fin n ↦ x k ∈ bin40Interval s := by
    ext k
    simp [hmem k]
  rw [hfilter]
  simp [Set.indicator_apply, Finset.sum_boole]

/-- Multiplicative Chernoff lower-tail bound for `(bin40Set ω s).card`. -/
theorem card_bin40Set_le_prob_le (n : ℕ) (s : Fin 40) {δ : ℝ} (hδ : 0 ≤ δ) :
    (uniformOpinionMeasure n).real
        {ω : Fin n → ℝ | ((bin40Set ω s).card : ℝ) ≤ (1 - δ) * ((1 / 40 : ℝ) * n)} ≤
      Real.exp (-((1 / 40 : ℝ) * n) * δ ^ 2 / 2) := by
  classical
  let X : Fin n → (Fin n → ℝ) → ℝ :=
    fun k ω ↦ (bin40Interval s).indicator (fun _ ↦ (1 : ℝ)) (ω k)
  have hind : iIndepFun X (uniformOpinionMeasure n) := by
    rw [uniformOpinionMeasure_def]
    exact iIndepFun_pi fun _ ↦
      (measurable_const.indicator (measurableSet_bin40Interval s)).aemeasurable
  have hX_meas :
      ∀ k ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X k) (uniformOpinionMeasure n) :=
    fun k _ ↦ ((measurable_const.indicator (measurableSet_bin40Interval s)).comp
      (measurable_pi_apply k)).aemeasurable
  have hX_01 : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      ∀ᵐ ω ∂(uniformOpinionMeasure n), X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    refine fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_
    dsimp [X]
    rw [Set.indicator_apply]
    split_ifs <;> norm_num
  have hmean : ∀ k : Fin n, (uniformOpinionMeasure n)[X k] = 1 / 40 := by
    intro k
    have hmp :
        MeasurePreserving (Function.eval k) (uniformOpinionMeasure n) uniformUnitMeasure := by
      rw [uniformOpinionMeasure_def]
      exact measurePreserving_eval (fun _ : Fin n ↦ uniformUnitMeasure) k
    have h1 :
        ∫ ω, ((bin40Interval s).indicator (fun _ ↦ (1 : ℝ))) (Function.eval k ω)
          ∂(uniformOpinionMeasure n) =
        ∫ y, (bin40Interval s).indicator (fun _ ↦ (1 : ℝ)) y ∂uniformUnitMeasure := by
      rw [← integral_map (measurable_pi_apply k).aemeasurable
        (measurable_const.indicator (measurableSet_bin40Interval s)).aestronglyMeasurable,
        hmp.map_eq]
    rw [integral_indicator_const (1 : ℝ) (measurableSet_bin40Interval s), smul_eq_mul, mul_one,
      uniformUnitMeasure_real_bin40Interval s] at h1
    exact h1
  have hsum_mean : ∑ k : Fin n, (uniformOpinionMeasure n)[X k] = (1 / 40 : ℝ) * n := by
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have heq_set : {ω : Fin n → ℝ | ((bin40Set ω s).card : ℝ) ≤ (1 - δ) * ((1 / 40 : ℝ) * n)} =
      {ω : Fin n → ℝ | ∑ k : Fin n, X k ω ≤ (1 - δ) * ((1 / 40 : ℝ) * n)} := by
    ext ω
    simp [X, card_bin40Set_cast_eq_sum_indicator]
  rw [heq_set]
  have hch := hind.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 hδ
  rw [hsum_mean] at hch
  exact hch

/-- Deterministic balanced quantile configuration on `[0, 1]^n` (`n ≥ 240`) ensuring
connectedness persistence for every `1/2 ≤ ε ≤ 3/4`. -/
def BalancedSixthConfig (n : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) ∧
  (0 < intervalCount 0 (1 / 120) x) ∧
  (0 < intervalCount (119 / 120) 1 x) ∧
  (∀ r : Fin 5,
    intervalCount 0 ((10 * (r.1 + 1 : ℝ) - 1) / 60) x ≤ ((r.1 + 1) * n) / 6 ∧
    ((r.1 + 1) * n) / 6 < intervalCount 0 ((10 * (r.1 + 1 : ℝ) + 1) / 60) x) ∧
  ((10 / 21 : ℝ) * n ≤ (intervalCount (1 / 60) (1 / 2) x : ℝ)) ∧
  ((10 / 21 : ℝ) * n ≤ (intervalCount (1 / 2) (59 / 60) x : ℝ)) ∧
  (∀ m : Fin 120,
    (intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x : ℝ) ≤ (17 / 2000 : ℝ) * n) ∧
  (∀ s : Fin 40,
    (99 / 4000 : ℝ) * n ≤ ((bin40Set x s).card : ℝ))

/-- Unfolding characterization of `BalancedSixthConfig`. -/
theorem balancedSixthConfig_iff {n : ℕ} {x : Fin n → ℝ} :
    BalancedSixthConfig n x ↔
      (∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1) ∧
      (0 < intervalCount 0 (1 / 120) x) ∧
      (0 < intervalCount (119 / 120) 1 x) ∧
      (∀ r : Fin 5,
        intervalCount 0 ((10 * (r.1 + 1 : ℝ) - 1) / 60) x ≤ ((r.1 + 1) * n) / 6 ∧
        ((r.1 + 1) * n) / 6 < intervalCount 0 ((10 * (r.1 + 1 : ℝ) + 1) / 60) x) ∧
      ((10 / 21 : ℝ) * n ≤ (intervalCount (1 / 60) (1 / 2) x : ℝ)) ∧
      ((10 / 21 : ℝ) * n ≤ (intervalCount (1 / 2) (59 / 60) x : ℝ)) ∧
      (∀ m : Fin 120,
        (intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x : ℝ) ≤ (17 / 2000 : ℝ) * n) ∧
      (∀ s : Fin 40,
        (99 / 4000 : ℝ) * n ≤ ((bin40Set x s).card : ℝ)) := by
  unfold BalancedSixthConfig
  rfl

/-- Upper bound on the agent count in a union of `1/120`-grid bins under `BalancedSixthConfig`. -/
private lemma card_biUnion_bin120_le {n : ℕ} {x : Fin n → ℝ} (hb : BalancedSixthConfig n x)
    (S : Finset (Fin 120)) :
    ((S.biUnion fun m : Fin 120 ↦
      Finset.univ.filter fun i : Fin n ↦
        x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card : ℝ) ≤
      (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := by
  classical
  have hcard : (S.biUnion fun m : Fin 120 ↦
      Finset.univ.filter fun i : Fin n ↦
        x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card ≤
      ∑ m ∈ S, intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x := by
    calc
      (S.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun i : Fin n ↦
            x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card ≤
          ∑ m ∈ S, (Finset.univ.filter fun i : Fin n ↦
            x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card :=
        Finset.card_biUnion_le
      _ = ∑ m ∈ S, intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [intervalCount_def]
  calc
    ((S.biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun i : Fin n ↦
          x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)).card : ℝ) ≤
        ∑ m ∈ S, (intervalCount ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) x : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _m ∈ S, (17 / 2000 : ℝ) * n :=
      Finset.sum_le_sum fun m _ ↦ hb.2.2.2.2.2.2.1 m
    _ = (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- Pairwise disjointness of the `40` bins `bin40Set x s` on `[0, 1]`. -/
private lemma pairwiseDisjoint_bin40 {n : ℕ} (x : Fin n → ℝ) (S : Finset (Fin 40)) :
    Set.PairwiseDisjoint (S : Set (Fin 40)) (bin40Set x) := by
  classical
  intro s₁ _ s₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  have h1 := (Finset.mem_filter.mp hi1).2
  have h2 := (Finset.mem_filter.mp hi2).2
  have hne' : s₁.1 ≠ s₂.1 := Fin.val_ne_of_ne hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hs39 : ¬ s₁.1 = 39 := by omega
    simp only [hs39, ↓reduceIte] at h1
    have hs12 : (s₁.1 : ℝ) + 1 ≤ (s₂.1 : ℝ) := by exact_mod_cast hlt
    linarith [h1.2, h2.1]
  · have hs39 : ¬ s₂.1 = 39 := by omega
    simp only [hs39, ↓reduceIte] at h2
    have hs21 : (s₂.1 : ℝ) + 1 ≤ (s₁.1 : ℝ) := by exact_mod_cast hgt
    linarith [h2.2, h1.1]

/-- Every point in `[0, 1]` lies in one of the `120` bins `[m/120, (m+1)/120]`. -/
private lemma mem_bin120_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    ∃ m : Fin 120, y ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
  let idx : ℕ := min 119 ⌊120 * y⌋₊
  have hidx_lt : idx < 120 := by omega
  refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]
    have hfl : (⌊120 * y⌋₊ : ℝ) ≤ 120 * y := Nat.floor_le (by linarith [hy.1])
    have hmin : (idx : ℝ) ≤ ⌊120 * y⌋₊ := Nat.cast_le.mpr (min_le_right _ _)
    linarith
  · rw [le_div_iff₀ (by norm_num)]
    by_cases htop : 119 ≤ ⌊120 * y⌋₊
    · have hidx_eq : (idx : ℝ) = 119 := by
        have : idx = 119 := min_eq_left htop
        simp [this]
      linarith [hy.2]
    · push Not at htop
      have hidx_eq : idx = ⌊120 * y⌋₊ := min_eq_right htop.le
      have hidx_real : (idx : ℝ) = (⌊120 * y⌋₊ : ℝ) := by exact_mod_cast hidx_eq
      have hlt := Nat.lt_floor_add_one (120 * y)
      linarith

/-- Any interval `[L, R] ⊆ [0, 1]` of length `R - L ≤ 1/5` contains at most `(5/21) * n` agents
under `BalancedSixthConfig n x`. -/
private lemma intervalCount_le_five_div_twentyone_of_balanced
    {n : ℕ} {x : Fin n → ℝ} (hb : BalancedSixthConfig n x) {L R : ℝ}
    (hlen : R - L ≤ 1 / 5) :
    (intervalCount L R x : ℝ) ≤ (5 / 21 : ℝ) * n := by
  classical
  let k₀ : ℕ := min 119 ⌊120 * L⌋₊
  let S : Finset (Fin 120) :=
    Finset.univ.filter fun m : Fin 120 ↦ k₀ - 1 ≤ m.1 ∧ m.1 ≤ k₀ + 24
  have hS_card : S.card ≤ 26 := by
    have hsub : S.image (fun m : Fin 120 ↦ m.1) ⊆ Finset.Icc (k₀ - 1) (k₀ + 24) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hm).2
    have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) S := fun _ _ _ _ h ↦ Fin.ext h
    calc
      S.card = (S.image fun m : Fin 120 ↦ m.1).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (k₀ - 1) (k₀ + 24)).card := Finset.card_le_card hsub
      _ ≤ 26 := by
        simp only [Nat.card_Icc]
        omega
  have hcov : Finset.univ.filter (fun i : Fin n ↦ x i ∈ Set.Icc L R) ⊆
      S.biUnion fun m : Fin 120 ↦
        Finset.univ.filter (fun i : Fin n ↦
          x i ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)) := by
    intro i hi
    have hxi := (Finset.mem_filter.mp hi).2
    have hxi01 := hb.1 i
    obtain ⟨m, hm⟩ := mem_bin120_of_mem_Icc hxi01
    have hk₀_le : k₀ - 1 ≤ m.1 := by
      by_cases hL0 : 0 ≤ L
      · have h1 : (k₀ : ℝ) ≤ ⌊120 * L⌋₊ := Nat.cast_le.mpr (min_le_right _ _)
        have h2 : (⌊120 * L⌋₊ : ℝ) ≤ 120 * L := Nat.floor_le (by linarith)
        have h3 : (k₀ : ℝ) ≤ (m.1 : ℝ) + 1 := by linarith [hxi.1, hm.2]
        have h4 : k₀ ≤ m.1 + 1 := by exact_mod_cast h3
        omega
      · push Not at hL0
        have hfl0 : ⌊120 * L⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
        have hk0' : k₀ = 0 := by simp [k₀, hfl0]
        omega
    have hm_le : m.1 ≤ k₀ + 24 := by
      by_cases htopL : 119 ≤ ⌊120 * L⌋₊
      · have hk₀_eq : k₀ = 119 := min_eq_left htopL
        have hm_lt : m.1 < 120 := m.2
        omega
      · push Not at htopL
        have hk₀_eq : k₀ = ⌊120 * L⌋₊ := min_eq_right htopL.le
        have h1 : (⌊120 * L⌋₊ : ℝ) + 1 > 120 * L := Nat.lt_floor_add_one _
        have h2 : (m.1 : ℝ) < (⌊120 * L⌋₊ : ℝ) + 25 := by linarith [hm.1, hxi.2]
        have h3 : m.1 < ⌊120 * L⌋₊ + 25 := by exact_mod_cast h2
        omega
    refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀_le, hm_le⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hcard_le : (intervalCount L R x : ℝ) ≤ (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := by
    rw [intervalCount_def]
    exact (Nat.cast_le.mpr (Finset.card_le_card hcov)).trans (card_biUnion_bin120_le hb S)
  calc
    (intervalCount L R x : ℝ) ≤ (S.card : ℝ) * ((17 / 2000 : ℝ) * n) := hcard_le
    _ ≤ 26 * ((17 / 2000 : ℝ) * n) := by
      gcongr
      exact_mod_cast hS_card
    _ ≤ (5 / 21 : ℝ) * n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith

/-- Under `BalancedSixthConfig n x` (`n ≥ 240`) and `ε ≥ 1/2`, `opinionGraph ε x` is connected
and `opinionGraph ε (hkStep ε x)` is also connected via Lemma `\ref{condition to keep edge}`. -/
theorem connected_zero_and_one_of_balanced {n : ℕ} (hn : 240 ≤ n) {ε : ℝ} (hε : 1 / 2 ≤ ε)
    {x : Fin n → ℝ} (hb : BalancedSixthConfig n x) :
    (opinionGraph ε x).Connected ∧ (opinionGraph ε (hkStep ε x)).Connected := by
  have hε0 : 0 ≤ ε := by linarith
  have hpos0 : 0 < intervalCount 0 (1 / 60) x := by
    refine lt_of_lt_of_le hb.2.1 ?_
    rw [intervalCount_def, intervalCount_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    have hxi := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi.1, by linarith [hxi.2]⟩
  have hpos1 : 0 < intervalCount (59 / 60) 1 x := by
    refine lt_of_lt_of_le hb.2.2.1 ?_
    rw [intervalCount_def, intervalCount_def]
    refine Finset.card_le_card fun i hi ↦ ?_
    have hxi := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hxi.1], hxi.2⟩
  let idx : Fin 7 → Fin n := fun s ↦
    if hs0 : s.1 = 0 then ⟨0, by omega⟩
    else if hs6 : s.1 = 6 then ⟨n - 1, by omega⟩
    else ⟨(s.1 * n) / 6, by
      have hs_le : s.1 ≤ 5 := by omega
      have hmul : s.1 * n < 6 * n := by nlinarith
      exact Nat.div_lt_of_lt_mul hmul⟩
  have hidx_mono : Monotone idx := by
    intro a b hab
    dsimp [idx]
    split_ifs with ha0 ha6 hb0 hb6 hb0' hb6'
    · exact le_rfl
    · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    · exact Fin.mk_le_mk.mpr (Nat.zero_le _)
    · omega
    · exact le_rfl
    · omega
    · omega
    · refine Fin.mk_le_mk.mpr ?_
      have ha_le : a.1 ≤ 5 := by omega
      have hmul : a.1 * n < 6 * n := by nlinarith
      exact Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul hmul)
    · refine Fin.mk_le_mk.mpr ?_
      exact Nat.div_le_div_right (Nat.mul_le_mul_right n (Fin.mk_le_mk.mp hab))
  have hq_mid : ∀ r : Fin 5,
      ((10 * (r.1 + 1 : ℝ) - 1) / 60) ≤
        sortedOpinion x ⟨((r.1 + 1) * n) / 6, by
          have hr5 : r.1 + 1 ≤ 5 := by omega
          have hmul : (r.1 + 1) * n < 6 * n := by nlinarith
          exact Nat.div_lt_of_lt_mul hmul⟩ ∧
      sortedOpinion x ⟨((r.1 + 1) * n) / 6, by
          have hr5 : r.1 + 1 ≤ 5 := by omega
          have hmul : (r.1 + 1) * n < 6 * n := by nlinarith
          exact Nat.div_lt_of_lt_mul hmul⟩ ≤
        ((10 * (r.1 + 1 : ℝ) + 1) / 60) := by
    intro r
    have hq := hb.2.2.2.1 r
    exact ⟨le_sortedOpinion_of_intervalCount_le hb.1 hq.1,
      sortedOpinion_le_of_lt_intervalCount hb.1 hq.2⟩
  have hpos_bounds : ∀ s : Fin 7,
      ((10 * (s.1 : ℝ) - 1) / 60) ≤ sortedOpinion x (idx s) ∧
      sortedOpinion x (idx s) ≤ ((10 * (s.1 : ℝ) + 1) / 60) := by
    intro s
    fin_cases s
    · dsimp [idx]
      constructor
      · have h0 : 0 ≤ sortedOpinion x ⟨0, by omega⟩ := by
          rw [sortedOpinion_def]
          exact (hb.1 _).1
        linarith
      · have h0 : sortedOpinion x ⟨0, by omega⟩ ≤ 1 / 60 :=
          sortedOpinion_le_of_lt_intervalCount hb.1 hpos0
        linarith
    · dsimp [idx]
      have hq := hq_mid ⟨0, by omega⟩
      norm_num at hq ⊢
      exact hq
    · dsimp [idx]
      have hq := hq_mid ⟨1, by omega⟩
      norm_num at hq ⊢
      exact hq
    · dsimp [idx]
      have hq := hq_mid ⟨2, by omega⟩
      norm_num at hq ⊢
      exact hq
    · dsimp [idx]
      have hq := hq_mid ⟨3, by omega⟩
      norm_num at hq ⊢
      exact hq
    · dsimp [idx]
      have hq := hq_mid ⟨4, by omega⟩
      norm_num at hq ⊢
      exact hq
    · dsimp [idx]
      constructor
      · have h1 : 59 / 60 ≤ sortedOpinion x ⟨n - 1, by omega⟩ :=
          le_sortedOpinion_last_of_intervalCount_pos (by omega) hpos1
        linarith
      · have h1 : sortedOpinion x ⟨n - 1, by omega⟩ ≤ 1 := by
          rw [sortedOpinion_def]
          exact (hb.1 _).2
        linarith
  have hstep_edge : ∀ s : Fin 6,
      EdgeOverlapGood ε x (Tuple.sort x (idx ⟨s.1, by omega⟩))
        (Tuple.sort x (idx ⟨s.1 + 1, by omega⟩)) := by
    intro s
    let u := Tuple.sort x (idx ⟨s.1, by omega⟩)
    let v := Tuple.sort x (idx ⟨s.1 + 1, by omega⟩)
    have hbu := hpos_bounds ⟨s.1, by omega⟩
    have hbv := hpos_bounds ⟨s.1 + 1, by omega⟩
    have huv_le : x u ≤ x v := by
      dsimp [u, v]
      rw [← sortedOpinion_def x, ← sortedOpinion_def x]
      exact sortedOpinion_monotone x (hidx_mono (Fin.mk_le_mk.mpr (Nat.le_succ s.1)))
    have huv_diff : x v - x u ≤ 1 / 5 := by
      have h1 : x u = sortedOpinion x (idx ⟨s.1, by omega⟩) := (sortedOpinion_def x _).symm
      have h2 : x v = sortedOpinion x (idx ⟨s.1 + 1, by omega⟩) := (sortedOpinion_def x _).symm
      push_cast at hbu hbv
      linarith
    have huv_adj : |x u - x v| ≤ ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv_le)]
      linarith
    have hNu_diff_bound :
        ((neighborSet ε x u \ neighborSet ε x v).card : ℝ) ≤ (5 / 21 : ℝ) * n := by
      by_cases hε1 : 1 ≤ ε
      · have hsub : neighborSet ε x u ⊆ neighborSet ε x v := by
          intro j _
          rw [mem_neighborSet, abs_le]
          have h1 := (hb.1 j).1; have h2 := (hb.1 j).2
          have h3 := (hb.1 v).1; have h4 := (hb.1 v).2
          constructor <;> linarith
        simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
      · push Not at hε1
        let L := max 0 (x u - ε)
        let R := min 1 (x v - ε)
        have hsub : neighborSet ε x u \ neighborSet ε x v ⊆
            Finset.univ.filter fun j : Fin n ↦ x j ∈ Set.Icc L R := by
          intro j hj
          obtain ⟨hju, hjv⟩ := Finset.mem_sdiff.mp hj
          rw [mem_neighborSet, abs_le] at hju
          rw [mem_neighborSet, not_le] at hjv
          have hj01 := hb.1 j
          have hxj_lt : x j < x v - ε := by
            rcases lt_abs.mp hjv with h | h <;> linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨max_le hj01.1 (by linarith [hju.1]), le_min hj01.2 hxj_lt.le⟩⟩
        by_cases hLR : L ≤ R
        · have hcard := intervalCount_le_five_div_twentyone_of_balanced
            hb (x := x) (L := L) (R := R)
            (by
              have h1 : min 1 (x v - ε) ≤ x v - ε := min_le_right _ _
              have h2 : x u - ε ≤ max 0 (x u - ε) := le_max_right _ _
              linarith)
          have hle : (neighborSet ε x u \ neighborSet ε x v).card ≤ intervalCount L R x := by
            classical
            rw [intervalCount_def]
            exact Finset.card_le_card hsub
          exact (Nat.cast_le.mpr hle).trans hcard
        · push Not at hLR
          have hemp : neighborSet ε x u \ neighborSet ε x v = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have hmem := (Finset.mem_filter.mp (hsub hj)).2
            linarith [hmem.1, hmem.2]
          simp only [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
    have hNv_diff_bound :
        ((neighborSet ε x v \ neighborSet ε x u).card : ℝ) ≤ (5 / 21 : ℝ) * n := by
      by_cases hε1 : 1 ≤ ε
      · have hsub : neighborSet ε x v ⊆ neighborSet ε x u := by
          intro j _
          rw [mem_neighborSet, abs_le]
          have h1 := (hb.1 j).1; have h2 := (hb.1 j).2
          have h3 := (hb.1 u).1; have h4 := (hb.1 u).2
          constructor <;> linarith
        simp [Finset.sdiff_eq_empty_iff_subset.mpr hsub]
      · push Not at hε1
        let L := max 0 (x u + ε)
        let R := min 1 (x v + ε)
        have hsub : neighborSet ε x v \ neighborSet ε x u ⊆
            Finset.univ.filter fun j : Fin n ↦ x j ∈ Set.Icc L R := by
          intro j hj
          obtain ⟨hjv, hju⟩ := Finset.mem_sdiff.mp hj
          rw [mem_neighborSet, abs_le] at hjv
          rw [mem_neighborSet, not_le] at hju
          have hj01 := hb.1 j
          have hxj_gt : x u + ε < x j := by
            rcases lt_abs.mp hju with h | h <;> linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨max_le hj01.1 hxj_gt.le, le_min hj01.2 (by linarith [hjv.2])⟩⟩
        by_cases hLR : L ≤ R
        · have hcard := intervalCount_le_five_div_twentyone_of_balanced
            hb (x := x) (L := L) (R := R)
            (by
              have h1 : min 1 (x v + ε) ≤ x v + ε := min_le_right _ _
              have h2 : x u + ε ≤ max 0 (x u + ε) := le_max_right _ _
              linarith)
          have hle : (neighborSet ε x v \ neighborSet ε x u).card ≤ intervalCount L R x := by
            classical
            rw [intervalCount_def]
            exact Finset.card_le_card hsub
          exact (Nat.cast_le.mpr hle).trans hcard
        · push Not at hLR
          have hemp : neighborSet ε x v \ neighborSet ε x u = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro j hj
            have hmem := (Finset.mem_filter.mp (hsub hj)).2
            linarith [hmem.1, hmem.2]
          simp only [hemp, Finset.card_empty, Nat.cast_zero]
          positivity
    have hinter_bound : (10 / 21 : ℝ) * n ≤ ((neighborSet ε x u ∩ neighborSet ε x v).card : ℝ) := by
      have hs_cases : s.1 ≤ 2 ∨ 3 ≤ s.1 := by omega
      rcases hs_cases with hs_left | hs_right
      · have hs_real : (s.1 : ℝ) ≤ 2 := by exact_mod_cast hs_left
        have hsub : Finset.univ.filter (fun j : Fin n ↦ x j ∈ Set.Icc (1 / 60 : ℝ) (1 / 2)) ⊆
            neighborSet ε x u ∩ neighborSet ε x v := by
          intro j hj
          have hxj := (Finset.mem_filter.mp hj).2
          have hu_eq : x u = sortedOpinion x (idx ⟨s.1, by omega⟩) := (sortedOpinion_def x _).symm
          have hv_eq : x v = sortedOpinion x (idx ⟨s.1 + 1, by omega⟩) :=
            (sortedOpinion_def x _).symm
          push_cast at hbu hbv
          rw [Finset.mem_inter, mem_neighborSet, mem_neighborSet, abs_le, abs_le]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
            linarith [(hb.1 u).1, (hb.1 v).2, hu_eq, hv_eq, hbu.1, hbu.2, hbv.1, hbv.2,
              hxj.1, hxj.2, hs_real, hε]
        have hle : intervalCount (1 / 60) (1 / 2) x ≤
            (neighborSet ε x u ∩ neighborSet ε x v).card := by
          classical
          rw [intervalCount_def]
          exact Finset.card_le_card hsub
        exact hb.2.2.2.2.1.trans (Nat.cast_le.mpr hle)
      · have hs_real : 3 ≤ (s.1 : ℝ) := by exact_mod_cast hs_right
        have hsub : Finset.univ.filter (fun j : Fin n ↦ x j ∈ Set.Icc (1 / 2 : ℝ) (59 / 60)) ⊆
            neighborSet ε x u ∩ neighborSet ε x v := by
          intro j hj
          have hxj := (Finset.mem_filter.mp hj).2
          have hu_eq : x u = sortedOpinion x (idx ⟨s.1, by omega⟩) := (sortedOpinion_def x _).symm
          have hv_eq : x v = sortedOpinion x (idx ⟨s.1 + 1, by omega⟩) :=
            (sortedOpinion_def x _).symm
          push_cast at hbu hbv
          rw [Finset.mem_inter, mem_neighborSet, mem_neighborSet, abs_le, abs_le]
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
            linarith [(hb.1 u).1, (hb.1 v).2, hu_eq, hv_eq, hbu.1, hbu.2, hbv.1, hbv.2,
              hxj.1, hxj.2, hs_real, hε]
        have hle : intervalCount (1 / 2) (59 / 60) x ≤
            (neighborSet ε x u ∩ neighborSet ε x v).card := by
          classical
          rw [intervalCount_def]
          exact Finset.card_le_card hsub
        exact hb.2.2.2.2.2.1.trans (Nat.cast_le.mpr hle)
    have hmax_real :
        (2 * max (neighborSet ε x u \ neighborSet ε x v).card
          (neighborSet ε x v \ neighborSet ε x u).card : ℝ) ≤
        ((neighborSet ε x u ∩ neighborSet ε x v).card : ℝ) := by
      push_cast
      have hmax_le : max ((neighborSet ε x u \ neighborSet ε x v).card : ℝ)
          ((neighborSet ε x v \ neighborSet ε x u).card : ℝ) ≤ (5 / 21 : ℝ) * n :=
        max_le hNu_diff_bound hNv_diff_bound
      linarith
    exact edgeOverlapGood_iff.mpr ⟨huv_adj, by exact_mod_cast hmax_real⟩
  have hk_in : ∀ k : Fin (n - 1), ∃ s : Fin 6, (idx ⟨s.1, by omega⟩).1 ≤ k.1 ∧
      k.1 + 1 ≤ (idx ⟨s.1 + 1, by omega⟩).1 := by
    intro k
    let s0 : ℕ := min 5 ((6 * k.1 + 5) / n)
    refine ⟨⟨s0, by omega⟩, ?_, ?_⟩
    · dsimp [idx]
      split_ifs with hs0 hs6
      · exact Nat.zero_le _
      · omega
      · have hmul1 : s0 * n ≤ ((6 * k.1 + 5) / n) * n := Nat.mul_le_mul_right n (min_le_right _ _)
        have hmul2 : ((6 * k.1 + 5) / n) * n ≤ 6 * k.1 + 5 := Nat.div_mul_le_self (6 * k.1 + 5) n
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · dsimp [idx]
      split_ifs with hs6
      · dsimp only
        have hk_lt : k.1 < n - 1 := k.2
        omega
      · dsimp only
        have hs0_lt5 : s0 < 5 := by omega
        have hdiv_lt : (6 * k.1 + 5) / n < 5 := by
          by_contra hge
          have : s0 = 5 := min_eq_left (Nat.not_lt.mp hge)
          omega
        have hs0_eq : s0 = (6 * k.1 + 5) / n := min_eq_right hdiv_lt.le
        have hdm := Nat.div_add_mod (6 * k.1 + 5) n
        have hmod := Nat.mod_lt (6 * k.1 + 5) (by omega : 0 < n)
        have hmul_le : (k.1 + 1) * 6 ≤ (s0 + 1) * n := by
          rw [hs0_eq]
          nlinarith
        exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
  have hconn0 : (opinionGraph ε x).Connected := by
    rw [opinionGraph_connected_iff_sorted_adj (by omega) ε]
    intro k
    obtain ⟨s, hs1, hs2⟩ := hk_in k
    have hm1 := sortedOpinion_monotone x
      (a := idx ⟨s.1, by omega⟩) (b := ⟨k.1, by omega⟩) (Fin.le_def.mpr hs1)
    have hm2 := sortedOpinion_monotone x
      (a := ⟨k.1 + 1, by omega⟩) (b := idx ⟨s.1 + 1, by omega⟩) (Fin.le_def.mpr hs2)
    have hadj := (edgeOverlapGood_iff.mp (hstep_edge s)).1
    rw [sortedOpinion_def, sortedOpinion_def] at hm1 hm2
    rw [sortedOpinion_def, sortedOpinion_def]
    rw [abs_sub_comm, abs_le] at hadj
    linarith [hadj.2]
  have hconn1 : (opinionGraph ε (hkStep ε x)).Connected := by
    rw [opinionGraph_connected_iff_sorted_adj (by omega) ε]
    intro k
    obtain ⟨s, hs1, hs2⟩ := hk_in k
    have hm1 := sortedOpinion_monotone (hkStep ε x)
      (a := idx ⟨s.1, by omega⟩) (b := ⟨k.1, by omega⟩) (Fin.le_def.mpr hs1)
    have hm2 := sortedOpinion_monotone (hkStep ε x)
      (a := ⟨k.1 + 1, by omega⟩) (b := idx ⟨s.1 + 1, by omega⟩) (Fin.le_def.mpr hs2)
    have hs_edge := edgeOverlapGood_iff.mp (hstep_edge s)
    have hkeep := adj_hkStep_of_overlap_bound hε0 hs_edge.1 hs_edge.2
    have hsort_step := sortedOpinion_hkStep hε0 x
    rw [hsort_step] at hm1 hm2 ⊢
    rw [abs_sub_comm, abs_le] at hkeep
    dsimp at hm1 hm2 ⊢
    linarith [hkeep.2]
  exact ⟨hconn0, hconn1⟩

/-- Helper bound for `hkStep ε x₀ u₀` from `K` full lower `1/40`-bins and `M` upper `1/120`-bins. -/
private lemma hkStep_u₀_aux {n : ℕ} (hn : 240 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀)
    (K M : ℕ) (hK : K ≤ 40) (hM : M ≤ 120)
    (hsubK : ∀ s : Fin 40, s.1 < K →
      bin40Set x₀ s ⊆ neighborSet ε x₀ (Tuple.sort x₀ ⟨0, by omega⟩))
    (hcovM : neighborSet ε x₀ (Tuple.sort x₀ ⟨0, by omega⟩) ⊆
      (Finset.univ.filter fun m : Fin 120 ↦ m.1 < M).biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun j : Fin n ↦
          x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)) :
    (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) ≤
      ((M : ℝ) * (17 / 2000 : ℝ)) * hkStep ε x₀ (Tuple.sort x₀ ⟨0, by omega⟩) := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  let u₀ : Fin n := Tuple.sort x₀ ⟨0, by omega⟩
  let SK := Finset.univ.filter fun s : Fin 40 ↦ s.1 < K
  let U := SK.biUnion (bin40Set x₀)
  have hU_sub : U ⊆ neighborSet ε x₀ u₀ :=
    Finset.biUnion_subset.mpr fun s hs ↦ hsubK s (Finset.mem_filter.mp hs).2
  have hdisj := pairwiseDisjoint_bin40 x₀ SK
  have hsum_ge : ∑ j ∈ U, x₀ j ≤ ∑ j ∈ neighborSet ε x₀ u₀, x₀ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun j _ _ ↦ (hb.1 j).1
  have hU_sum : ∑ j ∈ U, x₀ j = ∑ s ∈ SK, ∑ j ∈ bin40Set x₀ s, x₀ j :=
    Finset.sum_biUnion hdisj
  have hterm : ∀ s ∈ SK, ((s.1 : ℝ) / 40) * ((99 / 4000 : ℝ) * n) ≤
      ∑ j ∈ bin40Set x₀ s, x₀ j := by
    intro s _
    calc
      ((s.1 : ℝ) / 40) * ((99 / 4000 : ℝ) * n) ≤
          ((s.1 : ℝ) / 40) * ((bin40Set x₀ s).card : ℝ) :=
        mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.2 s) (by positivity)
      _ = ∑ _j ∈ bin40Set x₀ s, ((s.1 : ℝ) / 40) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ bin40Set x₀ s, x₀ j :=
        Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2.1
  have hid : ∑ s ∈ SK, ((s.1 : ℝ) / 40) * ((99 / 4000 : ℝ) * n) =
      (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n := by
    have himg : SK.image (fun s : Fin 40 ↦ s.1) = Finset.range K := by
      ext a
      simp only [SK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    have hsum_nat : ∑ s ∈ SK, s.1 = K * (K - 1) / 2 := by
      have hinj : Set.InjOn (fun s : Fin 40 ↦ s.1) SK := fun _ _ _ _ h ↦ Fin.ext h
      have h := Finset.sum_image (f := id) (g := fun s : Fin 40 ↦ s.1) hinj
      simpa [himg, Finset.sum_range_id] using h.symm
    have hsum_real : ∑ s ∈ SK, (s.1 : ℝ) = ((K * (K - 1) : ℕ) : ℝ) / 2 := by
      have heven : 2 ∣ K * (K - 1) := (Nat.even_mul_pred_self K).two_dvd
      have hcast : ((∑ s ∈ SK, s.1 : ℕ) : ℝ) = (((K * (K - 1)) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      rw [Nat.cast_sum] at hcast
      rw [hcast, Nat.cast_div heven (by norm_num)]
      push_cast; ring
    calc
      ∑ s ∈ SK, ((s.1 : ℝ) / 40) * ((99 / 4000 : ℝ) * n) =
          (∑ s ∈ SK, (s.1 : ℝ)) * (((99 / 4000 : ℝ) * n) / 40) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n := by
        rw [hsum_real]; ring
  have hsum_K : (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n ≤
      ∑ j ∈ neighborSet ε x₀ u₀, x₀ j := by
    linarith [Finset.sum_le_sum hterm]
  let SM := Finset.univ.filter fun m : Fin 120 ↦ m.1 < M
  have hSM_card : (SM.card : ℝ) = M := by
    have himg : SM.image (fun m : Fin 120 ↦ m.1) = Finset.range M := by
      ext a
      simp only [SM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact hm
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) SM := fun _ _ _ _ h ↦ Fin.ext h
    have hcard_nat : SM.card = M := by
      rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    exact_mod_cast hcard_nat
  have hN_le : ((neighborSet ε x₀ u₀).card : ℝ) ≤ (M : ℝ) * ((17 / 2000 : ℝ) * n) := by
    have h1 := (Nat.cast_le.mpr (Finset.card_le_card hcovM)).trans (card_biUnion_bin120_le hb SM)
    rw [hSM_card] at h1
    exact h1
  have hcard_pos : (0 : ℝ) < (neighborSet ε x₀ u₀).card :=
    Nat.cast_pos.mpr (card_neighborSet_pos hε0 x₀ u₀)
  have hy0_nonneg : 0 ≤ hkStep ε x₀ u₀ := by
    rw [hkStep_def]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ (hb.1 j).1) (Nat.cast_nonneg _)
  have hdiv : ∑ j ∈ neighborSet ε x₀ u₀, x₀ j =
      hkStep ε x₀ u₀ * ((neighborSet ε x₀ u₀).card : ℝ) := by
    rw [hkStep_def, div_mul_cancel₀ _ hcard_pos.ne']
  have hprod : hkStep ε x₀ u₀ * ((neighborSet ε x₀ u₀).card : ℝ) ≤
      hkStep ε x₀ u₀ * ((M : ℝ) * ((17 / 2000 : ℝ) * n)) :=
    mul_le_mul_of_nonneg_left hN_le hy0_nonneg
  have hcancel : (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n ≤
      ((M : ℝ) * (17 / 2000 : ℝ)) * hkStep ε x₀ u₀ * n := by
    linarith
  exact le_of_mul_le_mul_right hcancel hn_pos

/-- Helper bound for `1 - hkStep ε x₀ un` from `K` upper `1/40`-bins and `M` `1/120`-bins. -/
private lemma hkStep_un_aux {n : ℕ} (hn : 240 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀)
    (K M : ℕ) (hK : K ≤ 40) (hM : M ≤ 120)
    (hsubK : ∀ s : Fin 40, s.1 < K →
      bin40Set x₀ ⟨39 - s.1, by omega⟩ ⊆
        neighborSet ε x₀ (Tuple.sort x₀ ⟨n - 1, by omega⟩))
    (hcovM : neighborSet ε x₀ (Tuple.sort x₀ ⟨n - 1, by omega⟩) ⊆
      (Finset.univ.filter fun m : Fin 120 ↦ m.1 < M).biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun j : Fin n ↦
          x₀ j ∈ Set.Icc (((119 - m.1 : ℕ) : ℝ) / 120) ((((119 - m.1 : ℕ) : ℝ) + 1) / 120)) :
    (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) ≤
      ((M : ℝ) * (17 / 2000 : ℝ)) * (1 - hkStep ε x₀ (Tuple.sort x₀ ⟨n - 1, by omega⟩)) := by
  classical
  have hn_pos : (0 : ℝ) < n := by positivity
  let un : Fin n := Tuple.sort x₀ ⟨n - 1, by omega⟩
  let SK := Finset.univ.filter fun s : Fin 40 ↦ s.1 < K
  let U := SK.biUnion fun s : Fin 40 ↦ bin40Set x₀ ⟨39 - s.1, by omega⟩
  have hU_sub : U ⊆ neighborSet ε x₀ un :=
    Finset.biUnion_subset.mpr fun s hs ↦ hsubK s (Finset.mem_filter.mp hs).2
  have hdisj : Set.PairwiseDisjoint (SK : Set (Fin 40))
      (fun s : Fin 40 ↦ bin40Set x₀ ⟨39 - s.1, by omega⟩) := by
    intro s₁ _ s₂ _ hne
    have hne_idx : (⟨39 - s₁.1, by omega⟩ : Fin 40) ≠ ⟨39 - s₂.1, by omega⟩ := by
      intro h
      apply hne
      ext
      have := Fin.mk.inj h
      omega
    exact pairwiseDisjoint_bin40 x₀ Finset.univ (Finset.mem_univ _) (Finset.mem_univ _) hne_idx
  have hsplit : ∑ j ∈ neighborSet ε x₀ un, x₀ j =
      (∑ j ∈ U, x₀ j) + ∑ j ∈ neighborSet ε x₀ un \ U, x₀ j := by
    have hu : U ∪ (neighborSet ε x₀ un \ U) = neighborSet ε x₀ un :=
      Finset.union_sdiff_of_subset hU_sub
    nth_rw 1 [← hu]
    exact Finset.sum_union Finset.disjoint_sdiff
  have hrest_le : ∑ j ∈ neighborSet ε x₀ un \ U, x₀ j ≤
      (((neighborSet ε x₀ un).card : ℝ) - (U.card : ℝ)) * 1 := by
    have hcs : ((neighborSet ε x₀ un \ U).card : ℝ) =
        ((neighborSet ε x₀ un).card : ℝ) - (U.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hU_sub, Nat.cast_sub (Finset.card_le_card hU_sub)]
    calc
      ∑ j ∈ neighborSet ε x₀ un \ U, x₀ j ≤ ∑ _j ∈ neighborSet ε x₀ un \ U, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (hb.1 j).2
      _ = (((neighborSet ε x₀ un).card : ℝ) - (U.card : ℝ)) * 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcs]
  have hU_card : (U.card : ℝ) = ∑ s ∈ SK, ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
  have hU_sum_le : ∑ j ∈ U, x₀ j ≤ ∑ s ∈ SK,
      ((((39 - s.1 : ℕ) : ℝ) + 1) / 40) * ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    calc
      ∑ j ∈ bin40Set x₀ ⟨39 - s.1, by omega⟩, x₀ j ≤
        ∑ _j ∈ bin40Set x₀ ⟨39 - s.1, by omega⟩, ((((39 - s.1 : ℕ) : ℝ) + 1) / 40) :=
        Finset.sum_le_sum fun j hj ↦
          (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ ⟨39 - s.1, by omega⟩ hj)).2.2
      _ = ((((39 - s.1 : ℕ) : ℝ) + 1) / 40) *
            ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hgain : ∑ s ∈ SK, (1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) ≤
      ∑ s ∈ SK, (1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40)) *
        ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hnonneg : 0 ≤ 1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40) := by
      have hs_le : (((39 - s.1 : ℕ) : ℝ) + 1) ≤ 40 := by
        exact_mod_cast (by omega : 39 - s.1 + 1 ≤ 40)
      linarith
    exact mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.2 ⟨39 - s.1, by omega⟩) hnonneg
  have hgain_id : ∑ s ∈ SK, (1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) =
      (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n := by
    have hterm_eq : ∀ s ∈ SK,
        (1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) =
          (s.1 : ℝ) * (((99 / 4000 : ℝ) * n) / 40) := by
      intro s _
      have hsub : ((39 - s.1 : ℕ) : ℝ) = 39 - (s.1 : ℝ) := Nat.cast_sub (by omega : s.1 ≤ 39)
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    have himg : SK.image (fun s : Fin 40 ↦ s.1) = Finset.range K := by
      ext a
      simp only [SK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    have hsum_nat : ∑ s ∈ SK, s.1 = K * (K - 1) / 2 := by
      have hinj : Set.InjOn (fun s : Fin 40 ↦ s.1) SK := fun _ _ _ _ h ↦ Fin.ext h
      have h := Finset.sum_image (f := id) (g := fun s : Fin 40 ↦ s.1) hinj
      simpa [himg, Finset.sum_range_id] using h.symm
    have hsum_real : ∑ s ∈ SK, (s.1 : ℝ) = ((K * (K - 1) : ℕ) : ℝ) / 2 := by
      have heven : 2 ∣ K * (K - 1) := (Nat.even_mul_pred_self K).two_dvd
      have hcast : ((∑ s ∈ SK, s.1 : ℕ) : ℝ) = (((K * (K - 1)) / 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      rw [Nat.cast_sum] at hcast
      rw [hcast, Nat.cast_div heven (by norm_num)]
      push_cast; ring
    rw [hsum_real]; ring
  have hsum_upper : ∑ j ∈ neighborSet ε x₀ un, x₀ j ≤
      ((neighborSet ε x₀ un).card : ℝ) -
        (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n := by
    have hdiff_id : (U.card : ℝ) - ∑ s ∈ SK,
        ((((39 - s.1 : ℕ) : ℝ) + 1) / 40) * ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) =
        ∑ s ∈ SK, (1 - ((((39 - s.1 : ℕ) : ℝ) + 1) / 40)) *
          ((bin40Set x₀ ⟨39 - s.1, by omega⟩).card : ℝ) := by
      rw [hU_card, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    linarith
  let SM := Finset.univ.filter fun m : Fin 120 ↦ m.1 < M
  let SM' := SM.image fun m : Fin 120 ↦ (⟨119 - m.1, by omega⟩ : Fin 120)
  have hSM'_card : (SM'.card : ℝ) ≤ M := by
    have himg : SM.image (fun m : Fin 120 ↦ m.1) = Finset.range M := by
      ext a
      simp only [SM, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact hm
      · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
    have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) SM := fun _ _ _ _ h ↦ Fin.ext h
    have hcard_nat : SM'.card ≤ M := by
      calc
        SM'.card ≤ SM.card := Finset.card_image_le
        _ = M := by rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
    exact_mod_cast hcard_nat
  have hcovM' : neighborSet ε x₀ un ⊆
      SM'.biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun j : Fin n ↦
          x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
    intro j hj
    rcases Finset.mem_biUnion.mp (hcovM hj) with ⟨m, hm, hjm⟩
    refine Finset.mem_biUnion.mpr ⟨⟨119 - m.1, by omega⟩,
      Finset.mem_image.mpr ⟨m, hm, rfl⟩, hjm⟩
  have hN_le : ((neighborSet ε x₀ un).card : ℝ) ≤ (M : ℝ) * ((17 / 2000 : ℝ) * n) := by
    calc
      ((neighborSet ε x₀ un).card : ℝ) ≤ (SM'.card : ℝ) * ((17 / 2000 : ℝ) * n) :=
        (Nat.cast_le.mpr (Finset.card_le_card hcovM')).trans (card_biUnion_bin120_le hb SM')
      _ ≤ (M : ℝ) * ((17 / 2000 : ℝ) * n) := by gcongr
  have hcard_pos : (0 : ℝ) < (neighborSet ε x₀ un).card :=
    Nat.cast_pos.mpr (card_neighborSet_pos hε0 x₀ un)
  have hyun_le1 : hkStep ε x₀ un ≤ 1 := by
    rw [hkStep_def, div_le_one hcard_pos]
    calc
      ∑ j ∈ neighborSet ε x₀ un, x₀ j ≤ ∑ _j ∈ neighborSet ε x₀ un, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (hb.1 j).2
      _ = ((neighborSet ε x₀ un).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiv : ∑ j ∈ neighborSet ε x₀ un, x₀ j =
      hkStep ε x₀ un * ((neighborSet ε x₀ un).card : ℝ) := by
    rw [hkStep_def, div_mul_cancel₀ _ hcard_pos.ne']
  have hprod : (1 - hkStep ε x₀ un) * ((neighborSet ε x₀ un).card : ℝ) ≤
      (1 - hkStep ε x₀ un) * ((M : ℝ) * ((17 / 2000 : ℝ) * n)) :=
    mul_le_mul_of_nonneg_left hN_le (by linarith)
  have hcancel : (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) * n ≤
      ((M : ℝ) * (17 / 2000 : ℝ)) * (1 - hkStep ε x₀ un) * n := by
    linarith
  exact le_of_mul_le_mul_right hcancel hn_pos

/-- Coverage of `neighborSet ε x₀ u₀` by the first `M` `1/120`-grid bins when every neighbor lies
strictly below `M / 120`. -/
private lemma neighborSet_subset_lower_bin120 {n : ℕ} {ε : ℝ} {x₀ : Fin n → ℝ}
    (hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1) (u₀ : Fin n) (M : ℕ)
    (hlt : ∀ j ∈ neighborSet ε x₀ u₀, x₀ j < (M : ℝ) / 120) :
    neighborSet ε x₀ u₀ ⊆
      (Finset.univ.filter fun m : Fin 120 ↦ m.1 < M).biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun j : Fin n ↦
          x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
  classical
  intro j hj
  obtain ⟨m, hm⟩ := mem_bin120_of_mem_Icc (hx01 j)
  refine Finset.mem_biUnion.mpr ⟨m, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hm⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ m, ?_⟩
  have hltj := (lt_div_iff₀ (by norm_num)).mp (hlt j hj)
  have hm1 : (m.1 : ℝ) ≤ x₀ j * 120 := (div_le_iff₀ (by norm_num)).mp hm.1
  exact_mod_cast (by linarith : (m.1 : ℝ) < M)

/-- Coverage of `neighborSet ε x₀ un` by the top `M` `1/120`-grid bins when every neighbor lies
strictly above `(120 - M) / 120`. -/
private lemma neighborSet_subset_upper_bin120 {n : ℕ} {ε : ℝ} {x₀ : Fin n → ℝ}
    (hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1) (un : Fin n) (M : ℕ) (hM : M ≤ 120)
    (hgt : ∀ j ∈ neighborSet ε x₀ un, ((120 - M : ℕ) : ℝ) / 120 < x₀ j) :
    neighborSet ε x₀ un ⊆
      (Finset.univ.filter fun m : Fin 120 ↦ m.1 < M).biUnion fun m : Fin 120 ↦
        Finset.univ.filter fun j : Fin n ↦
          x₀ j ∈ Set.Icc (((119 - m.1 : ℕ) : ℝ) / 120) ((((119 - m.1 : ℕ) : ℝ) + 1) / 120) := by
  classical
  intro j hj
  obtain ⟨m, hm⟩ := mem_bin120_of_mem_Icc (hx01 j)
  refine Finset.mem_biUnion.mpr ⟨⟨119 - m.1, by omega⟩, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hgtj := hgt j hj
    have hsub : ((120 - M : ℕ) : ℝ) = 120 - (M : ℝ) := Nat.cast_sub hM
    rw [hsub, div_lt_iff₀ (by norm_num)] at hgtj
    have hm2 : x₀ j * 120 ≤ (m.1 : ℝ) + 1 := (le_div_iff₀ (by norm_num)).mp hm.2
    have hm_gt : 120 - (M : ℝ) < (m.1 : ℝ) + 1 := by linarith
    have hm_nat : 120 - M ≤ m.1 := by
      by_cases hM120 : M ≤ 119
      · have hcast : ((119 - M : ℕ) : ℝ) < (m.1 : ℝ) := by
          rw [Nat.cast_sub hM120]
          push_cast
          linarith
        have hnat : 119 - M < m.1 := by exact_mod_cast hcast
        omega
      · omega
    dsimp only
    omega
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
    have hsub_eq : 119 - (119 - m.1) = m.1 := by omega
    simpa [hsub_eq] using hm

/-- Minimum opinion after one synchronous step under `BalancedSixthConfig` is at least `1/5`. -/
private lemma hkStep_u₀_ge_fifth {n : ℕ} (hn : 240 ≤ n)
    {ε : ℝ} (hε_low : 1 / 2 ≤ ε) (hε_high : ε ≤ 3 / 4)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀) :
    1 / 5 ≤ hkStep ε x₀ (Tuple.sort x₀ ⟨0, by omega⟩) := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  have hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1 := hb.1
  set u₀ : Fin n := Tuple.sort x₀ ⟨0, by omega⟩
  have hu₀_nonneg : 0 ≤ x₀ u₀ := (hx01 u₀).1
  have hu₀_le : x₀ u₀ ≤ 1 / 120 := by
    have h : sortedOpinion x₀ ⟨0, by omega⟩ ≤ 1 / 120 :=
      sortedOpinion_le_of_lt_intervalCount hx01 hb.2.1
    simpa [sortedOpinion_def, u₀] using h
  have haux : ∀ K M : ℕ, K ≤ 40 → M ≤ 120 →
      (∀ s : Fin 40, s.1 < K → bin40Set x₀ s ⊆ neighborSet ε x₀ u₀) →
      (∀ j ∈ neighborSet ε x₀ u₀, x₀ j < (M : ℝ) / 120) →
      (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) ≤
        ((M : ℝ) * (17 / 2000 : ℝ)) * hkStep ε x₀ u₀ := by
    intro K M hK hM hsubK hltM
    simpa [u₀] using hkStep_u₀_aux hn hε0 hb K M hK hM hsubK
      (neighborSet_subset_lower_bin120 hx01 u₀ M hltM)
  clear_value u₀
  by_cases hε1 : ε ≤ 55 / 100
  · have h := haux 20 68 (by omega) (by omega)
      (fun s hs j hj ↦ by
        rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2 with ⟨hxj1, hxj2⟩
        have hs_le : (s.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : s.1 ≤ 19)
        rw [mem_neighborSet, abs_le]
        constructor <;> linarith [hu₀_nonneg, hu₀_le, hxj1, hxj2, hε_low])
      (fun j hj ↦ by
        have hxj := mem_neighborSet.mp hj
        rw [abs_le] at hxj
        norm_num
        linarith [hu₀_le, hxj.1, hε1])
    norm_num at h
    linarith
  · push Not at hε1
    by_cases hε2 : ε ≤ 65 / 100
    · have h := haux 22 80 (by omega) (by omega)
        (fun s hs j hj ↦ by
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2 with ⟨hxj1, hxj2⟩
          have hs_le : (s.1 : ℝ) ≤ 21 := by exact_mod_cast (by omega : s.1 ≤ 21)
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hu₀_nonneg, hu₀_le, hxj1, hxj2, hε1])
        (fun j hj ↦ by
          have hxj := mem_neighborSet.mp hj
          rw [abs_le] at hxj
          norm_num
          linarith [hu₀_le, hxj.1, hε2])
      norm_num at h
      linarith
    · push Not at hε2
      have h := haux 26 92 (by omega) (by omega)
        (fun s hs j hj ↦ by
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2 with ⟨hxj1, hxj2⟩
          have hs_le : (s.1 : ℝ) ≤ 25 := by exact_mod_cast (by omega : s.1 ≤ 25)
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hu₀_nonneg, hu₀_le, hxj1, hxj2, hε2])
        (fun j hj ↦ by
          have hxj := mem_neighborSet.mp hj
          rw [abs_le] at hxj
          norm_num
          linarith [hu₀_le, hxj.1, hε_high])
      norm_num at h
      linarith

/-- Maximum opinion after one synchronous step under `BalancedSixthConfig` is at most `4/5`. -/
private lemma hkStep_un_le_four_fifths {n : ℕ} (hn : 240 ≤ n)
    {ε : ℝ} (hε_low : 1 / 2 ≤ ε) (hε_high : ε ≤ 3 / 4)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀) :
    hkStep ε x₀ (Tuple.sort x₀ ⟨n - 1, by omega⟩) ≤ 4 / 5 := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  have hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1 := hb.1
  set un : Fin n := Tuple.sort x₀ ⟨n - 1, by omega⟩
  have hun_le1 : x₀ un ≤ 1 := (hx01 un).2
  have hun_ge : 119 / 120 ≤ x₀ un := by
    have h : 119 / 120 ≤ sortedOpinion x₀ ⟨n - 1, by omega⟩ :=
      le_sortedOpinion_last_of_intervalCount_pos (by omega) hb.2.2.1
    simpa [sortedOpinion_def, un] using h
  have haux : ∀ K M : ℕ, K ≤ 40 → M ≤ 120 →
      (∀ s : Fin 40, s.1 < K → bin40Set x₀ ⟨39 - s.1, by omega⟩ ⊆ neighborSet ε x₀ un) →
      (∀ j ∈ neighborSet ε x₀ un, ((120 - M : ℕ) : ℝ) / 120 < x₀ j) →
      (99 / 4000 : ℝ) * (((K * (K - 1) : ℕ) : ℝ) / 80) ≤
        ((M : ℝ) * (17 / 2000 : ℝ)) * (1 - hkStep ε x₀ un) := by
    intro K M hK hM hsubK hgtM
    simpa [un] using hkStep_un_aux hn hε0 hb K M hK hM hsubK
      (neighborSet_subset_upper_bin120 hx01 un M hM hgtM)
  clear_value un
  by_cases hε1 : ε ≤ 55 / 100
  · have h := haux 20 68 (by omega) (by omega)
      (fun s hs j hj ↦ by
        rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ ⟨39 - s.1, by omega⟩ hj)).2 with
          ⟨hxj1, hxj2⟩
        have hsub : ((39 - s.1 : ℕ) : ℝ) = 39 - (s.1 : ℝ) := Nat.cast_sub (by omega)
        have hs_le : (s.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : s.1 ≤ 19)
        rw [hsub] at hxj1 hxj2
        rw [mem_neighborSet, abs_le]
        constructor <;> linarith [hun_le1, hun_ge, hxj1, hxj2, hε_low])
      (fun j hj ↦ by
        have hxj := mem_neighborSet.mp hj
        rw [abs_le] at hxj
        norm_num
        linarith [hun_ge, hxj.2, hε1])
    norm_num at h
    linarith
  · push Not at hε1
    by_cases hε2 : ε ≤ 65 / 100
    · have h := haux 22 80 (by omega) (by omega)
        (fun s hs j hj ↦ by
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ ⟨39 - s.1, by omega⟩ hj)).2 with
            ⟨hxj1, hxj2⟩
          have hsub : ((39 - s.1 : ℕ) : ℝ) = 39 - (s.1 : ℝ) := Nat.cast_sub (by omega)
          have hs_le : (s.1 : ℝ) ≤ 21 := by exact_mod_cast (by omega : s.1 ≤ 21)
          rw [hsub] at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hun_le1, hun_ge, hxj1, hxj2, hε1])
        (fun j hj ↦ by
          have hxj := mem_neighborSet.mp hj
          rw [abs_le] at hxj
          norm_num
          linarith [hun_ge, hxj.2, hε2])
      norm_num at h
      linarith
    · push Not at hε2
      have h := haux 26 92 (by omega) (by omega)
        (fun s hs j hj ↦ by
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ ⟨39 - s.1, by omega⟩ hj)).2 with
            ⟨hxj1, hxj2⟩
          have hsub : ((39 - s.1 : ℕ) : ℝ) = 39 - (s.1 : ℝ) := Nat.cast_sub (by omega)
          have hs_le : (s.1 : ℝ) ≤ 25 := by exact_mod_cast (by omega : s.1 ≤ 25)
          rw [hsub] at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hun_le1, hun_ge, hxj1, hxj2, hε2])
        (fun j hj ↦ by
          have hxj := mem_neighborSet.mp hj
          rw [abs_le] at hxj
          norm_num
          linarith [hun_ge, hxj.2, hε_high])
      norm_num at h
      linarith

/-- Under `BalancedSixthConfig n x₀` (`n ≥ 240`) and `1/2 ≤ ε ≤ 3/4`, one synchronous step
`y = hkStep ε x₀` maps all opinions into `[1/5, 4/5]` and maps `x₀ i ≤ 7/10` into `y i ≤ 7/10`
and `3/10 ≤ x₀ i` into `3/10 ≤ y i`. -/
theorem hkStep_one_bounds_of_balanced {n : ℕ} (hn : 240 ≤ n)
    {ε : ℝ} (hε_low : 1 / 2 ≤ ε) (hε_high : ε ≤ 3 / 4)
    {x₀ : Fin n → ℝ} (hb : BalancedSixthConfig n x₀) :
    (∀ i : Fin n, hkStep ε x₀ i ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)) ∧
    (∀ i : Fin n, x₀ i ≤ 7 / 10 → hkStep ε x₀ i ≤ 7 / 10) ∧
    (∀ i : Fin n, 3 / 10 ≤ x₀ i → 3 / 10 ≤ hkStep ε x₀ i) := by
  classical
  have hε0 : 0 ≤ ε := by linarith
  let u₀ : Fin n := Tuple.sort x₀ ⟨0, by omega⟩
  let un : Fin n := Tuple.sort x₀ ⟨n - 1, by omega⟩
  have hy_u₀ : 1 / 5 ≤ hkStep ε x₀ u₀ := hkStep_u₀_ge_fifth hn hε_low hε_high hb
  have hy_un : hkStep ε x₀ un ≤ 4 / 5 := hkStep_un_le_four_fifths hn hε_low hε_high hb
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h1 : hkStep ε x₀ u₀ ≤ hkStep ε x₀ i := hkStep_le_of_le hε0 (by
      have h := sortedOpinion_monotone x₀ (a := ⟨0, by omega⟩) (b := (Tuple.sort x₀).symm i)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [sortedOpinion_def, u₀] using h)
    have h2 : hkStep ε x₀ i ≤ hkStep ε x₀ un := hkStep_le_of_le hε0 (by
      have h := sortedOpinion_monotone x₀ (a := (Tuple.sort x₀).symm i) (b := ⟨n - 1, by omega⟩)
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x₀).symm i).2))
      simpa [sortedOpinion_def, un] using h)
    exact ⟨hy_u₀.trans h1, h2.trans hy_un⟩
  · intro i hxi
    have hS20_ex : ∃ S20 : Finset (Fin 40),
        (∀ s ∈ S20, bin40Set x₀ s ⊆ neighborSet ε x₀ i) ∧
        (∀ s ∈ S20, ((s.1 : ℝ) + 1) / 40 ≤ 7 / 10) ∧
        (1881 / 16000 : ℝ) * n ≤
          ∑ s ∈ S20, (7 / 10 - (((s.1 : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) := by
      by_cases hi_low : x₀ i < 1 / 5
      · let f : {r : ℕ // r ∈ Finset.range 20} → Fin 40 :=
          fun r ↦ ⟨r.1, by have := Finset.mem_range.mp r.2; omega⟩
        refine ⟨(Finset.range 20).attach.image f, ?_, ?_, ?_⟩
        · intro s hs j hj
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ (f r) hj)).2 with ⟨hxj1, hxj2⟩
          dsimp [f] at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [(hb.1 i).1, hi_low, hxj1, hxj2, hε_low]
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          dsimp [f]
          linarith
        · have hinj : Set.InjOn f (Finset.range 20).attach :=
            fun _ _ _ _ h ↦ Subtype.ext (Fin.mk.inj h)
          rw [Finset.sum_image hinj,
            Finset.sum_attach (Finset.range 20)
              (fun r : ℕ ↦ (7 / 10 - (((r : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n))]
          have hsum_id : ∑ r ∈ Finset.range 20, (r : ℝ) = 190 := by
            rw [← Nat.cast_sum]
            norm_num [Finset.sum_range_id]
          have heq : ∑ r ∈ Finset.range 20,
              (7 / 10 - (((r : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) =
              (3465 / 16000 : ℝ) * n := by
            simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring
          rw [heq]
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      · push Not at hi_low
        let f : {r : ℕ // r ∈ Finset.range 20} → Fin 40 :=
          fun r ↦ ⟨r.1 + 8, by have := Finset.mem_range.mp r.2; omega⟩
        refine ⟨(Finset.range 20).attach.image f, ?_, ?_, ?_⟩
        · intro s hs j hj
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ (f r) hj)).2 with ⟨hxj1, hxj2⟩
          dsimp [f] at hxj1 hxj2
          push_cast at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hi_low, hxi, hxj1, hxj2, hε_low]
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          dsimp [f]
          push_cast
          linarith
        · have hinj : Set.InjOn f (Finset.range 20).attach :=
            fun _ _ _ _ h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)
          rw [Finset.sum_image hinj,
            Finset.sum_attach (Finset.range 20)
              (fun r : ℕ ↦ (7 / 10 - ((((r + 8 : ℕ) : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n))]
          have hsum_id : ∑ r ∈ Finset.range 20, (r : ℝ) = 190 := by
            rw [← Nat.cast_sum]
            norm_num [Finset.sum_range_id]
          have heq : ∑ r ∈ Finset.range 20,
              (7 / 10 - ((((r + 8 : ℕ) : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) =
              (1881 / 16000 : ℝ) * n := by
            push_cast
            simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring
          rw [heq]
    rcases hS20_ex with ⟨S20, hS20_sub, hS20_le, hU₁_val⟩
    let U₁ := S20.biUnion (bin40Set x₀)
    have hU₁_sub : U₁ ⊆ neighborSet ε x₀ i :=
      Finset.biUnion_subset.mpr fun s hs ↦ hS20_sub s hs
    let S_top := Finset.univ.filter fun m : Fin 120 ↦ 84 ≤ m.1
    let U₂ := (neighborSet ε x₀ i \ U₁).filter fun j : Fin n ↦
      ∃ m ∈ S_top, x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)
    let U₃ := (neighborSet ε x₀ i \ U₁) \ U₂
    have hU₂_sub : U₂ ⊆ neighborSet ε x₀ i \ U₁ := Finset.filter_subset _ _
    have hpart : U₁ ∪ (U₂ ∪ U₃) = neighborSet ε x₀ i := by
      rw [Finset.union_sdiff_of_subset hU₂_sub, Finset.union_sdiff_of_subset hU₁_sub]
    have hdisj1 : Disjoint U₁ (U₂ ∪ U₃) := by
      rw [Finset.union_sdiff_of_subset hU₂_sub]
      exact Finset.disjoint_sdiff
    have hdisj2 : Disjoint U₂ U₃ := Finset.disjoint_sdiff
    have hcard_split : ((neighborSet ε x₀ i).card : ℝ) =
        (U₁.card : ℝ) + (U₂.card : ℝ) + (U₃.card : ℝ) := by
      have hnat : (neighborSet ε x₀ i).card = U₁.card + (U₂.card + U₃.card) := by
        rw [← hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
      have hcast : ((neighborSet ε x₀ i).card : ℝ) =
          (U₁.card : ℝ) + ((U₂.card : ℝ) + (U₃.card : ℝ)) := by exact_mod_cast hnat
      linarith
    have hsum_split : ∑ j ∈ neighborSet ε x₀ i, x₀ j =
        (∑ j ∈ U₁, x₀ j) + (∑ j ∈ U₂, x₀ j) + (∑ j ∈ U₃, x₀ j) := by
      nth_rw 1 [← hpart]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      ring
    have hdisj_S20 := pairwiseDisjoint_bin40 x₀ S20
    have hU₁_card : (U₁.card : ℝ) = ∑ s ∈ S20, ((bin40Set x₀ s).card : ℝ) := by
      rw [Finset.card_biUnion hdisj_S20, Nat.cast_sum]
    have hU₁_sum : ∑ j ∈ U₁, x₀ j ≤ ∑ s ∈ S20,
        (((s.1 : ℝ) + 1) / 40) * ((bin40Set x₀ s).card : ℝ) := by
      rw [Finset.sum_biUnion hdisj_S20]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      calc
        ∑ j ∈ bin40Set x₀ s, x₀ j ≤ ∑ _j ∈ bin40Set x₀ s, (((s.1 : ℝ) + 1) / 40) :=
          Finset.sum_le_sum fun j hj ↦
            (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2.2
        _ = (((s.1 : ℝ) + 1) / 40) * ((bin40Set x₀ s).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hU₁_gain : ∑ s ∈ S20, (7 / 10 - (((s.1 : ℝ) + 1) / 40)) * ((99 / 4000 : ℝ) * n) ≤
        ∑ s ∈ S20, (7 / 10 - (((s.1 : ℝ) + 1) / 40)) * ((bin40Set x₀ s).card : ℝ) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_le := hS20_le s hs
      exact mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.2 s) (by linarith)
    have hU₁_bound : ∑ j ∈ U₁, x₀ j ≤ (7 / 10 : ℝ) * (U₁.card : ℝ) - (1881 / 16000 : ℝ) * n := by
      have hid : (7 / 10 : ℝ) * (U₁.card : ℝ) - ∑ s ∈ S20,
          (((s.1 : ℝ) + 1) / 40) * ((bin40Set x₀ s).card : ℝ) =
          ∑ s ∈ S20, (7 / 10 - (((s.1 : ℝ) + 1) / 40)) * ((bin40Set x₀ s).card : ℝ) := by
        rw [hU₁_card, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    have hU₂_card_le : (U₂.card : ℝ) ≤ (13 / 40 : ℝ) * n := by
      have hsub2 : U₂ ⊆ S_top.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun j : Fin n ↦
            x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm, hjm⟩
        exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩⟩
      have hStop_card : (S_top.card : ℝ) ≤ 36 := by
        have hsub_t : S_top.image (fun m : Fin 120 ↦ m.1) ⊆ Finset.Ico 84 120 := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
          exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.2⟩
        have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) S_top := fun _ _ _ _ h ↦ Fin.ext h
        have hnat : S_top.card ≤ 36 := by
          calc
            S_top.card = (S_top.image fun m : Fin 120 ↦ m.1).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.Ico 84 120).card := Finset.card_le_card hsub_t
            _ = 36 := by simp
        exact_mod_cast hnat
      have h1 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub2)).trans (card_biUnion_bin120_le hb S_top)
      calc
        (U₂.card : ℝ) ≤ (S_top.card : ℝ) * ((17 / 2000 : ℝ) * n) := h1
        _ ≤ 36 * ((17 / 2000 : ℝ) * n) := by gcongr
        _ ≤ (13 / 40 : ℝ) * n := by linarith
    have hU₂_bound : ∑ j ∈ U₂, x₀ j ≤ (7 / 10 : ℝ) * (U₂.card : ℝ) + (39 / 400 : ℝ) * n := by
      have hle1 : ∑ j ∈ U₂, x₀ j ≤ (U₂.card : ℝ) := by
        calc
          ∑ j ∈ U₂, x₀ j ≤ ∑ _j ∈ U₂, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hb.1 j).2
          _ = (U₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hU₃_bound : ∑ j ∈ U₃, x₀ j ≤ (7 / 10 : ℝ) * (U₃.card : ℝ) := by
      calc
        ∑ j ∈ U₃, x₀ j ≤ ∑ _j ∈ U₃, (7 / 10 : ℝ) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
          obtain ⟨m, hm⟩ := mem_bin120_of_mem_Icc (hb.1 j)
          have hm_not_top : ¬ 84 ≤ m.1 := by
            intro hm84
            exact hj2 (Finset.mem_filter.mpr ⟨hj1, m,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm84⟩, hm⟩)
          have hm_lt : (m.1 : ℝ) + 1 ≤ 84 := by exact_mod_cast (by omega : m.1 + 1 ≤ 84)
          linarith [hm.2]
        _ = (7 / 10 : ℝ) * (U₃.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hcard_pos : (0 : ℝ) < (neighborSet ε x₀ i).card :=
      Nat.cast_pos.mpr (card_neighborSet_pos hε0 x₀ i)
    rw [hkStep_def, div_le_iff₀ hcard_pos]
    linarith
  · intro i hxi
    have hS20_ex : ∃ S20 : Finset (Fin 40),
        (∀ s ∈ S20, bin40Set x₀ s ⊆ neighborSet ε x₀ i) ∧
        (∀ s ∈ S20, 3 / 10 ≤ (s.1 : ℝ) / 40) ∧
        (1881 / 16000 : ℝ) * n ≤
          ∑ s ∈ S20, ((s.1 : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n) := by
      by_cases hi_high : 4 / 5 < x₀ i
      · let f : {r : ℕ // r ∈ Finset.range 20} → Fin 40 :=
          fun r ↦ ⟨r.1 + 20, by have := Finset.mem_range.mp r.2; omega⟩
        refine ⟨(Finset.range 20).attach.image f, ?_, ?_, ?_⟩
        · intro s hs j hj
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ (f r) hj)).2 with ⟨hxj1, hxj2⟩
          dsimp [f] at hxj1 hxj2
          push_cast at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [(hb.1 i).2, hi_high, hxj1, hxj2, hε_low]
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          dsimp [f]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r.1]
        · have hinj : Set.InjOn f (Finset.range 20).attach :=
            fun _ _ _ _ h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)
          rw [Finset.sum_image hinj,
            Finset.sum_attach (Finset.range 20)
              (fun r : ℕ ↦ (((r + 20 : ℕ) : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n))]
          have hsum_id : ∑ r ∈ Finset.range 20, (r : ℝ) = 190 := by
            rw [← Nat.cast_sum]
            norm_num [Finset.sum_range_id]
          have heq : ∑ r ∈ Finset.range 20,
              (((r + 20 : ℕ) : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n) =
              (3465 / 16000 : ℝ) * n := by
            push_cast
            simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring
          rw [heq]
          have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      · push Not at hi_high
        let f : {r : ℕ // r ∈ Finset.range 20} → Fin 40 :=
          fun r ↦ ⟨r.1 + 12, by have := Finset.mem_range.mp r.2; omega⟩
        refine ⟨(Finset.range 20).attach.image f, ?_, ?_, ?_⟩
        · intro s hs j hj
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          have hr_lt : r.1 < 20 := Finset.mem_range.mp r.2
          have hr_le : (r.1 : ℝ) ≤ 19 := by exact_mod_cast (by omega : r.1 ≤ 19)
          rcases (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ (f r) hj)).2 with ⟨hxj1, hxj2⟩
          dsimp [f] at hxj1 hxj2
          push_cast at hxj1 hxj2
          rw [mem_neighborSet, abs_le]
          constructor <;> linarith [hxi, hi_high, hxj1, hxj2, hε_low]
        · intro s hs
          rcases Finset.mem_image.mp hs with ⟨r, _, rfl⟩
          dsimp [f]
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r.1]
        · have hinj : Set.InjOn f (Finset.range 20).attach :=
            fun _ _ _ _ h ↦ Subtype.ext (by have := Fin.mk.inj h; omega)
          rw [Finset.sum_image hinj,
            Finset.sum_attach (Finset.range 20)
              (fun r : ℕ ↦ (((r + 12 : ℕ) : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n))]
          have hsum_id : ∑ r ∈ Finset.range 20, (r : ℝ) = 190 := by
            rw [← Nat.cast_sum]
            norm_num [Finset.sum_range_id]
          have heq : ∑ r ∈ Finset.range 20,
              (((r + 12 : ℕ) : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n) =
              (1881 / 16000 : ℝ) * n := by
            push_cast
            simp only [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            ring
          rw [heq]
    rcases hS20_ex with ⟨S20, hS20_sub, hS20_ge, hU₁_val⟩
    let U₁ := S20.biUnion (bin40Set x₀)
    have hU₁_sub : U₁ ⊆ neighborSet ε x₀ i :=
      Finset.biUnion_subset.mpr fun s hs ↦ hS20_sub s hs
    let S_bot := Finset.univ.filter fun m : Fin 120 ↦ m.1 < 36
    let U₂ := (neighborSet ε x₀ i \ U₁).filter fun j : Fin n ↦
      ∃ m ∈ S_bot, x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120)
    let U₃ := (neighborSet ε x₀ i \ U₁) \ U₂
    have hU₂_sub : U₂ ⊆ neighborSet ε x₀ i \ U₁ := Finset.filter_subset _ _
    have hpart : U₁ ∪ (U₂ ∪ U₃) = neighborSet ε x₀ i := by
      rw [Finset.union_sdiff_of_subset hU₂_sub, Finset.union_sdiff_of_subset hU₁_sub]
    have hdisj1 : Disjoint U₁ (U₂ ∪ U₃) := by
      rw [Finset.union_sdiff_of_subset hU₂_sub]
      exact Finset.disjoint_sdiff
    have hdisj2 : Disjoint U₂ U₃ := Finset.disjoint_sdiff
    have hcard_split : ((neighborSet ε x₀ i).card : ℝ) =
        (U₁.card : ℝ) + (U₂.card : ℝ) + (U₃.card : ℝ) := by
      have hnat : (neighborSet ε x₀ i).card = U₁.card + (U₂.card + U₃.card) := by
        rw [← hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
      have hcast : ((neighborSet ε x₀ i).card : ℝ) =
          (U₁.card : ℝ) + ((U₂.card : ℝ) + (U₃.card : ℝ)) := by exact_mod_cast hnat
      linarith
    have hsum_split : ∑ j ∈ neighborSet ε x₀ i, x₀ j =
        (∑ j ∈ U₁, x₀ j) + (∑ j ∈ U₂, x₀ j) + (∑ j ∈ U₃, x₀ j) := by
      nth_rw 1 [← hpart]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2]
      ring
    have hdisj_S20 := pairwiseDisjoint_bin40 x₀ S20
    have hU₁_card : (U₁.card : ℝ) = ∑ s ∈ S20, ((bin40Set x₀ s).card : ℝ) := by
      rw [Finset.card_biUnion hdisj_S20, Nat.cast_sum]
    have hU₁_sum : ∑ s ∈ S20, ((s.1 : ℝ) / 40) * ((bin40Set x₀ s).card : ℝ) ≤
        ∑ j ∈ U₁, x₀ j := by
      rw [Finset.sum_biUnion hdisj_S20]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      calc
        ((s.1 : ℝ) / 40) * ((bin40Set x₀ s).card : ℝ) =
            ∑ _j ∈ bin40Set x₀ s, ((s.1 : ℝ) / 40) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ bin40Set x₀ s, x₀ j :=
          Finset.sum_le_sum fun j hj ↦
            (Finset.mem_filter.mp (bin40Set_subset_Icc x₀ s hj)).2.1
    have hU₁_gain : ∑ s ∈ S20, ((s.1 : ℝ) / 40 - 3 / 10) * ((99 / 4000 : ℝ) * n) ≤
        ∑ s ∈ S20, ((s.1 : ℝ) / 40 - 3 / 10) * ((bin40Set x₀ s).card : ℝ) := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hs_ge := hS20_ge s hs
      exact mul_le_mul_of_nonneg_left (hb.2.2.2.2.2.2.2 s) (by linarith)
    have hU₁_bound : (3 / 10 : ℝ) * (U₁.card : ℝ) + (1881 / 16000 : ℝ) * n ≤ ∑ j ∈ U₁, x₀ j := by
      have hid : (∑ s ∈ S20, ((s.1 : ℝ) / 40) * ((bin40Set x₀ s).card : ℝ)) -
          (3 / 10 : ℝ) * (U₁.card : ℝ) =
          ∑ s ∈ S20, ((s.1 : ℝ) / 40 - 3 / 10) * ((bin40Set x₀ s).card : ℝ) := by
        rw [hU₁_card, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      linarith
    have hU₂_card_le : (U₂.card : ℝ) ≤ (13 / 40 : ℝ) * n := by
      have hsub2 : U₂ ⊆ S_bot.biUnion fun m : Fin 120 ↦
          Finset.univ.filter fun j : Fin n ↦
            x₀ j ∈ Set.Icc ((m.1 : ℝ) / 120) (((m.1 : ℝ) + 1) / 120) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm, hjm⟩
        exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩⟩
      have hSbot_card : (S_bot.card : ℝ) ≤ 36 := by
        have hsub_b : S_bot.image (fun m : Fin 120 ↦ m.1) ⊆ Finset.range 36 := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨m, hm, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
        have hinj : Set.InjOn (fun m : Fin 120 ↦ m.1) S_bot := fun _ _ _ _ h ↦ Fin.ext h
        have hnat : S_bot.card ≤ 36 := by
          calc
            S_bot.card = (S_bot.image fun m : Fin 120 ↦ m.1).card :=
              (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range 36).card := Finset.card_le_card hsub_b
            _ = 36 := Finset.card_range 36
        exact_mod_cast hnat
      have h1 :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub2)).trans (card_biUnion_bin120_le hb S_bot)
      calc
        (U₂.card : ℝ) ≤ (S_bot.card : ℝ) * ((17 / 2000 : ℝ) * n) := h1
        _ ≤ 36 * ((17 / 2000 : ℝ) * n) := by gcongr
        _ ≤ (13 / 40 : ℝ) * n := by linarith
    have hU₂_bound : (3 / 10 : ℝ) * (U₂.card : ℝ) - (39 / 400 : ℝ) * n ≤ ∑ j ∈ U₂, x₀ j := by
      have hge0 : (0 : ℝ) ≤ ∑ j ∈ U₂, x₀ j := Finset.sum_nonneg fun j _ ↦ (hb.1 j).1
      linarith
    have hU₃_bound : (3 / 10 : ℝ) * (U₃.card : ℝ) ≤ ∑ j ∈ U₃, x₀ j := by
      calc
        (3 / 10 : ℝ) * (U₃.card : ℝ) = ∑ _j ∈ U₃, (3 / 10 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ U₃, x₀ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
          obtain ⟨m, hm⟩ := mem_bin120_of_mem_Icc (hb.1 j)
          have hm_not_bot : ¬ m.1 < 36 := by
            intro hm36
            exact hj2 (Finset.mem_filter.mpr ⟨hj1, m,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm36⟩, hm⟩)
          have hm_ge : (36 : ℝ) ≤ (m.1 : ℝ) := by exact_mod_cast (by omega : 36 ≤ m.1)
          linarith [hm.1]
    have hcard_pos : (0 : ℝ) < (neighborSet ε x₀ i).card :=
      Nat.cast_pos.mpr (card_neighborSet_pos hε0 x₀ i)
    rw [hkStep_def, le_div_iff₀ hcard_pos]
    linarith

end QuantileSetup

end Papers.arxiv_2408_03718
