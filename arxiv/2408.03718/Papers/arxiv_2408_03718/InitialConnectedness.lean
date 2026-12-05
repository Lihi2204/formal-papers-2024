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

public import Papers.arxiv_2408_03718.GraphConnectivity
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

/-!
# Interval Concentration and Initial Opinion Graph Connectedness

Formalizes interval counting under `uniformOpinionMeasure n`, multiplicative Chernoff
concentration bounds for interval occupancy, quantile-to-order-statistic bridges, and
Lemma `\ref{connected initially}` of `arXiv:2408.03718`: for every confidence threshold `ε > 0`,
the initial opinion graph `opinionGraph ε x₀` is asymptotically almost surely connected as `n → ∞`.

## Main declarations

- `Papers.arxiv_2408_03718.intervalCount`: number of agents with opinions in `[a, b]`.
- `Papers.arxiv_2408_03718.intervalCount_eq_zero_prob_le`,
  `Papers.arxiv_2408_03718.intervalCount_le_prob_le`,
  `Papers.arxiv_2408_03718.intervalCount_ge_prob_le`: exponential tail bounds for interval counts.
- `Papers.arxiv_2408_03718.sortedOpinion_le_of_lt_intervalCount`,
  `Papers.arxiv_2408_03718.le_sortedOpinion_of_intervalCount_le`,
  `Papers.arxiv_2408_03718.le_sortedOpinion_last_of_intervalCount_pos`: order-statistic bounds.
- `Papers.arxiv_2408_03718.tendsto_prob_initial_connected`:
  Lemma `\ref{connected initially}` (`P(𝒢(0) connected) → 1` as `n → ∞` for any `ε > 0`).

## Source correspondence

- `main.tex`: Lemma `\ref{connected initially}` (`arXiv:2408.03718`).

## Formalization Notes

See `README.md#formalization-notes` (Note 1): the statement `P(𝒢(0) connected) → 1` as
`n → ∞` holds for all `ε > 0`, while the intermediate inequality
`P(𝒢(0) disconnected) ≤ (1 - ε)^{n-2}` in the paper's proof omits the combinatorial factor counting
gap locations (we bound the complement via `M = max 2 ⌈2 / ε⌉₊` equal subintervals, giving
`M (1 - 1 / M)^n → 0`).
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section IntervalCounts

/-- Number of agents in `Fin n` whose opinion lies in `Set.Icc a b`. -/
noncomputable def intervalCount {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun k ↦ x k ∈ Set.Icc a b).card

/-- Unfolding formula for `intervalCount`. -/
theorem intervalCount_def {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    intervalCount a b x = (Finset.univ.filter fun k ↦ x k ∈ Set.Icc a b).card := by
  unfold intervalCount
  rfl

/-- `intervalCount a b x` equals the sum of interval indicators over `k : Fin n`. -/
theorem intervalCount_cast_eq_sum_indicator {n : ℕ} (a b : ℝ) (x : Fin n → ℝ) :
    (intervalCount a b x : ℝ) =
      ∑ k : Fin n, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (x k) := by
  rw [intervalCount_def]
  simp [Set.indicator_apply, Finset.sum_boole]

/-- Measure of `[a, b] ⊆ [0, 1]` under `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_Icc {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformUnitMeasure (Set.Icc a b) = ENNReal.ofReal (b - a) := by
  rw [uniformUnitMeasure_def, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc ha hb), Real.volume_Icc]

/-- Real-valued measure of `[a, b] ⊆ [0, 1]` under `uniformUnitMeasure`. -/
theorem uniformUnitMeasure_real_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformUnitMeasure.real (Set.Icc a b) = b - a := by
  rw [Measure.real, uniformUnitMeasure_Icc ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Mutual independence of interval indicator functions under `uniformOpinionMeasure n`. -/
theorem iIndepFun_intervalIndicator (n : ℕ) (a b : ℝ) :
    iIndepFun (fun (k : Fin n) (ω : Fin n → ℝ) ↦
      (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k)) (uniformOpinionMeasure n) := by
  rw [uniformOpinionMeasure_def]
  exact iIndepFun_pi fun _ ↦ (measurable_const.indicator measurableSet_Icc).aemeasurable

/-- Expected value of each interval indicator under `uniformOpinionMeasure n` is `b - a`. -/
theorem integral_intervalIndicator (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (k : Fin n) :
    ∫ ω, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k) ∂(uniformOpinionMeasure n) = b - a := by
  have hmp : MeasurePreserving (Function.eval k) (uniformOpinionMeasure n) uniformUnitMeasure := by
    rw [uniformOpinionMeasure_def]
    exact measurePreserving_eval (fun _ : Fin n ↦ uniformUnitMeasure) k
  have h1 :
      ∫ ω, ((Set.Icc a b).indicator (fun _ ↦ (1 : ℝ))) (Function.eval k ω)
        ∂(uniformOpinionMeasure n) =
      ∫ y, (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) y ∂uniformUnitMeasure := by
    rw [← integral_map (measurable_pi_apply k).aemeasurable
      (measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, hmp.map_eq]
  rw [integral_indicator_const (1 : ℝ) measurableSet_Icc, smul_eq_mul, mul_one,
    uniformUnitMeasure_real_Icc ha hab hb] at h1
  exact h1

/-- Almost every configuration under `uniformOpinionMeasure n` lies in `[0, 1]^n`. -/
theorem uniformOpinionMeasure_real_not_all_mem_Icc (n : ℕ) :
    (uniformOpinionMeasure n).real
      {ω : Fin n → ℝ | ¬ ∀ i : Fin n, ω i ∈ Set.Icc (0 : ℝ) 1} = 0 := by
  have hsub : {ω : Fin n → ℝ | ¬ ∀ i : Fin n, ω i ∈ Set.Icc (0 : ℝ) 1} ⊆
      ⋃ i : Fin n, (fun ω : Fin n → ℝ ↦ ω i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by
    intro ω hω
    push Not at hω
    obtain ⟨i, hi⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  refine le_antisymm ?_ MeasureTheory.measureReal_nonneg
  calc
    (uniformOpinionMeasure n).real {ω | ¬ ∀ i : Fin n, ω i ∈ Set.Icc (0 : ℝ) 1} ≤
        (uniformOpinionMeasure n).real
          (⋃ i : Fin n, (fun ω : Fin n → ℝ ↦ ω i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) :=
      MeasureTheory.measureReal_mono hsub
    _ ≤ ∑ i : Fin n,
          (uniformOpinionMeasure n).real
            ((fun ω : Fin n → ℝ ↦ ω i) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ) :=
      MeasureTheory.measureReal_iUnion_fintype_le _
    _ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmp :
          MeasurePreserving (Function.eval i) (uniformOpinionMeasure n) uniformUnitMeasure := by
        rw [uniformOpinionMeasure_def]
        exact measurePreserving_eval (fun _ : Fin n ↦ uniformUnitMeasure) i
      rw [Measure.real, hmp.measure_preimage measurableSet_Icc.compl.nullMeasurableSet,
        uniformUnitMeasure_def]
      simp

/-- Shared independence, measurability, `[0, 1]`-boundedness, and expected sum setup for
Chernoff bounds on `[a, b]` indicators under `uniformOpinionMeasure n`. -/
private lemma intervalIndicator_chernoff_setup (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let X : Fin n → (Fin n → ℝ) → ℝ :=
      fun k ω ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k)
    iIndepFun X (uniformOpinionMeasure n) ∧
      (∀ k ∈ (Finset.univ : Finset (Fin n)), AEMeasurable (X k) (uniformOpinionMeasure n)) ∧
      (∀ k ∈ (Finset.univ : Finset (Fin n)),
        ∀ᵐ ω ∂(uniformOpinionMeasure n), X k ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∑ k : Fin n, (uniformOpinionMeasure n)[X k] = (b - a) * n) := by
  refine ⟨iIndepFun_intervalIndicator n a b,
    fun k _ ↦ ((measurable_const.indicator measurableSet_Icc).comp
      (measurable_pi_apply k)).aemeasurable,
    fun k _ ↦ Filter.Eventually.of_forall fun ω ↦ ?_, ?_⟩
  · simp only [Set.indicator_apply]
    split_ifs <;> norm_num
  · simp_rw [integral_intervalIndicator n ha hab hb, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Exponential upper bound on the probability that `[a, b]` contains zero opinions. -/
theorem intervalCount_eq_zero_prob_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (uniformOpinionMeasure n).real {ω : Fin n → ℝ | intervalCount a b ω = 0} ≤
      Real.exp (-((b - a) * n)) := by
  let X : Fin n → (Fin n → ℝ) → ℝ :=
    fun k ω ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k)
  obtain ⟨hind, hX_meas, hX_01, hsum_mean⟩ := intervalIndicator_chernoff_setup n ha hab hb
  have hsub : {ω : Fin n → ℝ | intervalCount a b ω = 0} ⊆
      {ω : Fin n → ℝ | ∑ k : Fin n, X k ω ≤ 0} := by
    intro ω hω
    change ∑ k : Fin n, X k ω ≤ 0
    rw [← intervalCount_cast_eq_sum_indicator, hω]
    simp
  calc
    (uniformOpinionMeasure n).real {ω | intervalCount a b ω = 0} ≤
        (uniformOpinionMeasure n).real {ω | ∑ k : Fin n, X k ω ≤ 0} :=
      MeasureTheory.measureReal_mono hsub
    _ ≤ Real.exp (-(∑ k : Fin n, (uniformOpinionMeasure n)[X k])) :=
      hind.measureReal_sum_le_zero_le_exp_neg hX_meas hX_01
    _ = Real.exp (-((b - a) * n)) := by rw [hsum_mean]

/-- Multiplicative Chernoff lower-tail bound for `intervalCount a b`. -/
theorem intervalCount_le_prob_le (n : ℕ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hδ : 0 ≤ δ) :
    (uniformOpinionMeasure n).real
        {ω : Fin n → ℝ | (intervalCount a b ω : ℝ) ≤ (1 - δ) * ((b - a) * n)} ≤
      Real.exp (-((b - a) * n) * δ ^ 2 / 2) := by
  let X : Fin n → (Fin n → ℝ) → ℝ :=
    fun k ω ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k)
  obtain ⟨hind, hX_meas, hX_01, hsum_mean⟩ := intervalIndicator_chernoff_setup n ha hab hb
  have heq_set : {ω : Fin n → ℝ | (intervalCount a b ω : ℝ) ≤ (1 - δ) * ((b - a) * n)} =
      {ω : Fin n → ℝ | ∑ k : Fin n, X k ω ≤ (1 - δ) * ((b - a) * n)} := by
    ext ω
    simp [X, intervalCount_cast_eq_sum_indicator]
  rw [heq_set]
  have hch := hind.measureReal_sum_le_one_sub_mul_le_exp hX_meas hX_01 hδ
  rw [hsum_mean] at hch
  exact hch

/-- Multiplicative Chernoff upper-tail bound for `intervalCount a b`. -/
theorem intervalCount_ge_prob_le (n : ℕ) {a b δ : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (uniformOpinionMeasure n).real
        {ω : Fin n → ℝ | (1 + δ) * ((b - a) * n) ≤ (intervalCount a b ω : ℝ)} ≤
      Real.exp (-((b - a) * n) * δ ^ 2 / 3) := by
  let X : Fin n → (Fin n → ℝ) → ℝ :=
    fun k ω ↦ (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) (ω k)
  obtain ⟨hind, hX_meas, hX_01, hsum_mean⟩ := intervalIndicator_chernoff_setup n ha hab hb
  have heq_set : {ω : Fin n → ℝ | (1 + δ) * ((b - a) * n) ≤ (intervalCount a b ω : ℝ)} =
      {ω : Fin n → ℝ | (1 + δ) * ((b - a) * n) ≤ ∑ k : Fin n, X k ω} := by
    ext ω
    simp [X, intervalCount_cast_eq_sum_indicator]
  rw [heq_set]
  have hch := hind.measureReal_sum_ge_one_add_mul_le_exp_div_three hX_meas hX_01 hδ0 hδ1
  rw [hsum_mean] at hch
  exact hch

/-- Order-statistic upper bound: if `k.1 < intervalCount 0 b x` and `x i ∈ [0, 1]` for all `i`,
then `sortedOpinion x k ≤ b`. -/
theorem sortedOpinion_le_of_lt_intervalCount {n : ℕ} {b : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {k : Fin n} (hk : k.1 < intervalCount 0 b x) :
    sortedOpinion x k ≤ b := by
  classical
  have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ sortedOpinion x j ≤ b).card =
      intervalCount 0 b x := by
    rw [intervalCount_def]
    refine Finset.card_bij (fun j _ ↦ Tuple.sort x j) ?_ ?_ ?_
    · intro j hj
      have hjb : x (Tuple.sort x j) ≤ b := by
        simpa [sortedOpinion_def] using (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hx _).1, hjb⟩⟩
    · intro j₁ _ j₂ _ h
      exact (Tuple.sort x).injective h
    · intro i hi
      refine ⟨(Tuple.sort x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        (Tuple.sort x).apply_symm_apply i⟩
      have hib : x i ≤ b := (Finset.mem_filter.mp hi).2.2
      simpa [sortedOpinion_def] using hib
  have hlt : k.1 < (Finset.univ.filter fun j : Fin n ↦ sortedOpinion x j ≤ b).card := by
    rwa [hcard_eq]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (sortedOpinion_monotone x)).mp hlt

/-- Order-statistic lower bound: if `intervalCount 0 a x ≤ k.1` and `x i ∈ [0, 1]` for all `i`,
then `a ≤ sortedOpinion x k`. -/
theorem le_sortedOpinion_of_intervalCount_le {n : ℕ} {a : ℝ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {k : Fin n} (hk : intervalCount 0 a x ≤ k.1) :
    a ≤ sortedOpinion x k := by
  by_contra hlt
  push Not at hlt
  have hcard_le : (Finset.univ.filter fun j : Fin n ↦ sortedOpinion x j ≤ a).card ≤ k.1 := by
    have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ sortedOpinion x j ≤ a).card =
        intervalCount 0 a x := by
      classical
      rw [intervalCount_def]
      refine Finset.card_bij (fun j _ ↦ Tuple.sort x j) ?_ ?_ ?_
      · intro j hj
        have hja : x (Tuple.sort x j) ≤ a := by
          simpa [sortedOpinion_def] using (Finset.mem_filter.mp hj).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(hx _).1, hja⟩⟩
      · intro j₁ _ j₂ _ h
        exact (Tuple.sort x).injective h
      · intro i hi
        refine ⟨(Tuple.sort x).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (Tuple.sort x).apply_symm_apply i⟩
        have hia : x i ≤ a := (Finset.mem_filter.mp hi).2.2
        simpa [sortedOpinion_def] using hia
    linarith
  have hk_lt := (Tuple.lt_card_le_iff_apply_le_of_monotone (sortedOpinion_monotone x)).mpr hlt.le
  omega

/-- Lower bound on the maximum sorted opinion from a nonempty upper interval `[a, 1]`. -/
theorem le_sortedOpinion_last_of_intervalCount_pos {n : ℕ} (hn : 1 ≤ n) {a : ℝ}
    {x : Fin n → ℝ} (hpos : 0 < intervalCount a 1 x) :
    a ≤ sortedOpinion x ⟨n - 1, by omega⟩ := by
  classical
  rw [intervalCount_def, Finset.card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  have hai : a ≤ x i := (Finset.mem_filter.mp hi).2.1
  have h1 := sortedOpinion_monotone x (a := (Tuple.sort x).symm i) (b := ⟨n - 1, by omega⟩)
    (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm i).2))
  have h2 : sortedOpinion x ((Tuple.sort x).symm i) = x i := by simp [sortedOpinion_def]
  linarith

end IntervalCounts

section InitialConnectedness

/-- **Lemma (`\ref{connected initially}`)**: For every confidence threshold `ε > 0`, the
initial opinion graph `opinionGraph ε x₀` is asymptotically almost surely connected as
`n → ∞` under `uniformOpinionMeasure n`. -/
theorem tendsto_prob_initial_connected {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | (opinionGraph ε x₀).Connected})
      Filter.atTop (nhds 1) := by
  let M : ℕ := max 2 ⌈2 / ε⌉₊
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_pos : (0 : ℝ) < M := by positivity
  have h2M_le_ε : 2 / (M : ℝ) ≤ ε := by
    have hceil : 2 / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hM_pos] at ⊢
    rw [div_le_iff₀ hε] at hceil
    linarith
  have hbound : ∀ n : ℕ, 1 ≤ n →
      1 - (M : ℝ) * Real.exp (-((1 / (M : ℝ)) * n)) ≤
        (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | (opinionGraph ε x₀).Connected} := by
    intro n hn
    let A := {x₀ : Fin n → ℝ | (opinionGraph ε x₀).Connected}
    let B₀ := {x₀ : Fin n → ℝ | ¬ ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1}
    let Bm : Fin M → Set (Fin n → ℝ) := fun m ↦
      {x₀ : Fin n → ℝ | intervalCount ((m.1 : ℝ) / M) (((m.1 : ℝ) + 1) / M) x₀ = 0}
    have hcompl_sub : Aᶜ ⊆ B₀ ∪ ⋃ m : Fin M, Bm m := by
      intro x₀ hx₀
      by_cases hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1
      · right
        by_contra hall_pos
        simp only [Set.mem_iUnion, Bm, Set.mem_ofPred_eq, not_exists] at hall_pos
        apply hx₀
        change (opinionGraph ε x₀).Connected
        rw [opinionGraph_connected_iff_sorted_adj hn ε x₀]
        intro k
        have hk_lt : k.1 < n - 1 := k.2
        let u := sortedOpinion x₀ ⟨k.1, by omega⟩
        let v := sortedOpinion x₀ ⟨k.1 + 1, by omega⟩
        have huv : u ≤ v := sortedOpinion_monotone x₀ (Fin.mk_le_mk.mpr (Nat.le_succ k.1))
        have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [u, sortedOpinion_def] using hx01 (Tuple.sort x₀ ⟨k.1, by omega⟩)
        have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [v, sortedOpinion_def] using hx01 (Tuple.sort x₀ ⟨k.1 + 1, by omega⟩)
        let idx : ℕ := min (M - 1) ⌊u * M⌋₊
        have hidx_lt : idx < M := by omega
        have hidx_le_u : (idx : ℝ) / M ≤ u := by
          rw [div_le_iff₀ hM_pos]
          have hfl : (⌊u * M⌋₊ : ℝ) ≤ u * M := Nat.floor_le (mul_nonneg hu01.1 hM_pos.le)
          have hmin : (idx : ℝ) ≤ ⌊u * M⌋₊ := Nat.cast_le.mpr (min_le_right _ _)
          linarith
        have hu_le_succ : u ≤ ((idx : ℝ) + 1) / M := by
          rw [le_div_iff₀ hM_pos]
          by_cases htop : M - 1 ≤ ⌊u * M⌋₊
          · have hidx_eq : (idx : ℝ) = (M : ℝ) - 1 := by
              have : idx = M - 1 := min_eq_left htop
              rw [this, Nat.cast_sub (by omega)]
              simp
            nlinarith [hu01.2]
          · push Not at htop
            have hidx_eq : idx = ⌊u * M⌋₊ := min_eq_right htop.le
            rw [hidx_eq]
            have hlt_fl : u * M < (⌊u * M⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            linarith
        by_cases hv_in : v ≤ ((idx : ℝ) + 1) / M
        · have h1 : v - u ≤ 1 / (M : ℝ) := by
            have : ((idx : ℝ) + 1) / M - (idx : ℝ) / M = 1 / (M : ℝ) := by ring
            linarith
          have h2 : 1 / (M : ℝ) ≤ 2 / (M : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) hM_pos.le
          linarith
        · push Not at hv_in
          have hidx_succ_lt : idx + 1 < M := by
            by_contra hge
            have h1 : (M : ℝ) ≤ (idx : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ idx + 1)
            have h2 : 1 ≤ ((idx : ℝ) + 1) / M := (one_le_div hM_pos).mpr h1
            linarith [hv01.2]
          have hu_lt_succ : u < ((idx : ℝ) + 1) / M := by
            rw [lt_div_iff₀ hM_pos]
            have hlt_top : ⌊u * M⌋₊ < M - 1 := by
              have : min (M - 1) ⌊u * M⌋₊ < M - 1 := by omega
              exact (min_lt_iff.mp this).resolve_left (lt_irrefl _)
            have hidx_eq : idx = ⌊u * M⌋₊ := min_eq_right hlt_top.le
            rw [hidx_eq]
            exact Nat.lt_floor_add_one _
          have hcnt_pos : 0 < intervalCount (((idx + 1 : ℕ) : ℝ) / M)
              ((((idx + 1 : ℕ) : ℝ) + 1) / M) x₀ :=
            Nat.pos_of_ne_zero (hall_pos ⟨idx + 1, hidx_succ_lt⟩)
          classical
          rw [intervalCount_def, Finset.card_pos] at hcnt_pos
          obtain ⟨j, hj⟩ := hcnt_pos
          have hj_mem := (Finset.mem_filter.mp hj).2
          have hj_ge : ((idx : ℝ) + 1) / M ≤ x₀ j := by
            have := hj_mem.1
            push_cast at this
            exact this
          have hj_le : x₀ j ≤ ((idx : ℝ) + 2) / M := by
            have h1 := hj_mem.2
            push_cast at h1
            have h2 : ((idx : ℝ) + 1 + 1) / (M : ℝ) = ((idx : ℝ) + 2) / M := by ring
            linarith
          have hv_le_xj : v ≤ x₀ j := by
            let r := (Tuple.sort x₀).symm j
            have hr_gt : k.1 + 1 ≤ r.1 := by
              rcases Nat.lt_or_ge r.1 (k.1 + 1) with hlt | hge
              · have h1 : x₀ j ≤ u := by
                  have h2 := sortedOpinion_monotone x₀ (a := r) (b := ⟨k.1, by omega⟩)
                    (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hlt))
                  simpa [sortedOpinion_def, u, r] using h2
                linarith
              · exact hge
            have h1 := sortedOpinion_monotone x₀ (a := ⟨k.1 + 1, by omega⟩) (b := r)
              (Fin.mk_le_mk.mpr hr_gt)
            simpa [sortedOpinion_def, v, r] using h1
          have hdiff : v - u ≤ 2 / (M : ℝ) := by
            have : ((idx : ℝ) + 2) / M - (idx : ℝ) / M = 2 / (M : ℝ) := by ring
            linarith
          linarith
      · exact Or.inl hx01
    have hmeas_compl : (uniformOpinionMeasure n).real Aᶜ ≤
        (M : ℝ) * Real.exp (-((1 / (M : ℝ)) * n)) := by
      calc
        (uniformOpinionMeasure n).real Aᶜ ≤
            (uniformOpinionMeasure n).real (B₀ ∪ ⋃ m : Fin M, Bm m) :=
          MeasureTheory.measureReal_mono hcompl_sub
        _ ≤ (uniformOpinionMeasure n).real B₀ +
              (uniformOpinionMeasure n).real (⋃ m : Fin M, Bm m) :=
          MeasureTheory.measureReal_union_le _ _
        _ ≤ 0 + ∑ m : Fin M, (uniformOpinionMeasure n).real (Bm m) := by
          gcongr
          · exact (uniformOpinionMeasure_real_not_all_mem_Icc n).le
          · exact MeasureTheory.measureReal_iUnion_fintype_le _
        _ ≤ ∑ _m : Fin M, Real.exp (-((1 / (M : ℝ)) * n)) := by
          rw [zero_add]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have ha : 0 ≤ (m.1 : ℝ) / M := by positivity
          have hab : (m.1 : ℝ) / M ≤ ((m.1 : ℝ) + 1) / M :=
            div_le_div_of_nonneg_right (by linarith) hM_pos.le
          have hb : ((m.1 : ℝ) + 1) / M ≤ 1 := by
            rw [div_le_one hM_pos]
            exact_mod_cast (by omega : m.1 + 1 ≤ M)
          have hlen : ((m.1 : ℝ) + 1) / M - (m.1 : ℝ) / M = 1 / (M : ℝ) := by ring
          simpa [Bm, hlen] using intervalCount_eq_zero_prob_le n ha hab hb
        _ = (M : ℝ) * Real.exp (-((1 / (M : ℝ)) * n)) := by
          simp
    have huniv : (uniformOpinionMeasure n).real Set.univ ≤
        (uniformOpinionMeasure n).real A + (uniformOpinionMeasure n).real Aᶜ := by
      rw [← Set.union_compl_self A]
      exact MeasureTheory.measureReal_union_le _ _
    have huniv1 : (uniformOpinionMeasure n).real Set.univ = 1 := by simp
    linarith
  have hlim_low : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (M : ℝ) * Real.exp (-((1 / (M : ℝ)) * n)))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ -((1 / (M : ℝ)) * (n : ℝ)))
        Filter.atTop Filter.atBot := by
      have hrate : 0 < 1 / (M : ℝ) := by positivity
      exact Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop)
    have h2 : Filter.Tendsto (fun n : ℕ ↦ (M : ℝ) * Real.exp (-((1 / (M : ℝ)) * (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (M : ℝ)
    simpa using tendsto_const_nhds.sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hbound n hn
  · filter_upwards with n
    have hle : (uniformOpinionMeasure n).real {x₀ | (opinionGraph ε x₀).Connected} ≤
        (uniformOpinionMeasure n).real Set.univ :=
      MeasureTheory.measureReal_mono (Set.subset_univ _)
    simp at hle ⊢

end InitialConnectedness

end Papers.arxiv_2408_03718
