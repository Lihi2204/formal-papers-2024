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

public import Papers.arxiv_2408_03718.InitialConnectedness

/-!
# Connectedness Preservation via Three-Checkpoint Edge Overlap (`ε > 2/3`)

Formalizes the single-midpoint three-checkpoint event `ℋ_t` (`u₀, um, un`) used in the proof of
Lemma 10 (`main.tex:185`) in `arXiv:2408.03718v1`:

- `EdgeOverlapGood ε x u v`: the hypothesis of Lemma 8 (`main.tex:155`) for a pair of
  agents `(u, v)`.
- `SingleMidpointConnWitness n ε x`: the event `ℋ_t` asserting that the minimum agent `(1)`, the
  median agent `(⌈n/2⌉)`, and the maximum agent `(n)` satisfy `EdgeOverlapGood` in pairs.
- `connected_of_singleMidpointConnWitness`: `ℋ_t` implies `opinionGraph ε x` is connected.
- `singleMidpointConnWitness_hkStep`: forward invariance `ℋ_t → ℋ_{t+1}` under synchronous HK
  updates for `0 ≤ ε`.
- `tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds`: for every `ε > 2/3`,
  `P(∀ t ≥ 0, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)) → 1` as `n → ∞`.
- `tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters`: specialization to `ε > 3/4`.

## Main declarations

- `Papers.arxiv_2408_03718.EdgeOverlapGood`
- `Papers.arxiv_2408_03718.SingleMidpointConnWitness`
- `Papers.arxiv_2408_03718.connected_of_singleMidpointConnWitness`
- `Papers.arxiv_2408_03718.singleMidpointConnWitness_hkStep`
- `Papers.arxiv_2408_03718.tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds`
- `Papers.arxiv_2408_03718.tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters`

## Source correspondence

- `main.tex`: Lemma 10 (`main.tex:185`, `arXiv:2408.03718v1`).

## Formalization Notes

See `README.md#formalization-notes` (Note 2): the three-checkpoint single-midpoint event `ℋ_t`
holds with asymptotic probability `1` throughout the sharp range `ε > 2/3` (where
`deg(u₀), deg(un) ≥ 2n/3`), whereas for `1/2 ≤ ε ≤ 2/3` (including `ε = 1/2`),
`Papers/arxiv_2408_03718/QuantilePreservation.lean` proves Lemma 10 (`main.tex:185`) via six
quantile checkpoints.
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section MidpointPreservation

/-- Helper predicate asserting that two agents `(u, v)` lie within confidence threshold `ε`
and satisfy the overlap condition of Lemma 8 (`main.tex:155`). -/
def EdgeOverlapGood {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ℝ) (x : ι → ℝ) (u v : ι) : Prop :=
  |x u - x v| ≤ ε ∧
    2 * max (neighborSet ε x u \ neighborSet ε x v).card
      (neighborSet ε x v \ neighborSet ε x u).card ≤
      (neighborSet ε x u ∩ neighborSet ε x v).card

/-- Unfolding characterization of `EdgeOverlapGood`. -/
theorem edgeOverlapGood_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ} {x : ι → ℝ} {u v : ι} :
    EdgeOverlapGood ε x u v ↔
      |x u - x v| ≤ ε ∧
        2 * max (neighborSet ε x u \ neighborSet ε x v).card
          (neighborSet ε x v \ neighborSet ε x u).card ≤
          (neighborSet ε x u ∩ neighborSet ε x v).card := by
  unfold EdgeOverlapGood
  rfl

/-- **Single-midpoint event `ℋ_t` from Lemma 10 (`main.tex:185`)**:
the minimum agent `(1)`, median agent `(⌈n/2⌉)`, and maximum agent `(n)` satisfy the
edge-overlap condition of Lemma 8 (`main.tex:155`). -/
def SingleMidpointConnWitness (n : ℕ) (ε : ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ hn : 3 ≤ n,
    let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
    let um : Fin n := Tuple.sort x ⟨(n + 1) / 2 - 1, by omega⟩
    let un : Fin n := Tuple.sort x ⟨n - 1, by omega⟩
    EdgeOverlapGood ε x u₀ um ∧ EdgeOverlapGood ε x um un

/-- Unfolding characterization of `SingleMidpointConnWitness`. -/
theorem singleMidpointConnWitness_iff {n : ℕ} {ε : ℝ} {x : Fin n → ℝ} :
    SingleMidpointConnWitness n ε x ↔
      ∃ hn : 3 ≤ n,
        let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
        let um : Fin n := Tuple.sort x ⟨(n + 1) / 2 - 1, by omega⟩
        let un : Fin n := Tuple.sort x ⟨n - 1, by omega⟩
        EdgeOverlapGood ε x u₀ um ∧ EdgeOverlapGood ε x um un := by
  unfold SingleMidpointConnWitness
  rfl

/-- `SingleMidpointConnWitness n ε x` implies that `opinionGraph ε x` is connected. -/
theorem connected_of_singleMidpointConnWitness {n : ℕ} (ε : ℝ)
    {x : Fin n → ℝ} (hw : SingleMidpointConnWitness n ε x) :
    (opinionGraph ε x).Connected := by
  obtain ⟨hn, h1, h2⟩ := hw
  rw [opinionGraph_connected_iff_sorted_adj (by omega) ε]
  intro k
  have hk_mono1 : sortedOpinion x ⟨0, by omega⟩ ≤ sortedOpinion x ⟨k.1, by omega⟩ :=
    sortedOpinion_monotone x (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hk_mono2 : sortedOpinion x ⟨k.1 + 1, by omega⟩ ≤ sortedOpinion x ⟨n - 1, by omega⟩ :=
    sortedOpinion_monotone x (Fin.mk_le_mk.mpr (by omega))
  by_cases hkm : k.1 + 1 ≤ (n + 1) / 2 - 1
  · have hkm_le :
        sortedOpinion x ⟨k.1 + 1, by omega⟩ ≤ sortedOpinion x ⟨(n + 1) / 2 - 1, by omega⟩ :=
      sortedOpinion_monotone x (Fin.mk_le_mk.mpr hkm)
    have hd1 : sortedOpinion x ⟨(n + 1) / 2 - 1, by omega⟩ - sortedOpinion x ⟨0, by omega⟩ ≤ ε := by
      have h := h1.1
      rw [abs_sub_comm, abs_le] at h
      rw [sortedOpinion_def, sortedOpinion_def]
      exact h.2
    linarith
  · push Not at hkm
    have hkm_ge :
        sortedOpinion x ⟨(n + 1) / 2 - 1, by omega⟩ ≤ sortedOpinion x ⟨k.1, by omega⟩ :=
      sortedOpinion_monotone x (Fin.mk_le_mk.mpr (by omega))
    have hd2 :
        sortedOpinion x ⟨n - 1, by omega⟩ - sortedOpinion x ⟨(n + 1) / 2 - 1, by omega⟩ ≤ ε := by
      have h := h2.1
      rw [abs_sub_comm, abs_le] at h
      rw [sortedOpinion_def, sortedOpinion_def]
      exact h.2
    linarith

/-- Forward invariance of `SingleMidpointConnWitness n ε`: if `SingleMidpointConnWitness n ε x`
holds at `x`, then `x(t + 1)` has diameter `≤ ε`, so `SingleMidpointConnWitness n ε (hkStep ε x)`
holds automatically. -/
theorem singleMidpointConnWitness_hkStep {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x : Fin n → ℝ}
    (hw : SingleMidpointConnWitness n ε x) :
    SingleMidpointConnWitness n ε (hkStep ε x) := by
  obtain ⟨hn, h1, h2⟩ := hw
  let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
  let um : Fin n := Tuple.sort x ⟨(n + 1) / 2 - 1, by omega⟩
  let un : Fin n := Tuple.sort x ⟨n - 1, by omega⟩
  have h1_next : |hkStep ε x u₀ - hkStep ε x um| ≤ ε :=
    adj_hkStep_of_overlap_bound hε h1.1 h1.2
  have h2_next : |hkStep ε x um - hkStep ε x un| ≤ ε :=
    adj_hkStep_of_overlap_bound hε h2.1 h2.2
  have hNm_univ : neighborSet ε x um = Finset.univ := by
    ext j
    simp only [mem_neighborSet, Finset.mem_univ, iff_true]
    have hmin : x u₀ ≤ x j := by
      have h := sortedOpinion_monotone x (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm j)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [sortedOpinion_def, u₀] using h
    have hmax : x j ≤ x un := by
      have h := sortedOpinion_monotone x (a := (Tuple.sort x).symm j) (b := ⟨n - 1, by omega⟩)
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm j).2))
      simpa [sortedOpinion_def, un] using h
    have hd1 : x um - x u₀ ≤ ε := by
      have h := h1.1; rw [abs_sub_comm, abs_le] at h; exact h.2
    have hd2 : x un - x um ≤ ε := by
      have h := h2.1; rw [abs_sub_comm, abs_le] at h; exact h.2
    rw [abs_le]
    constructor <;> linarith
  have hNu₀_large : 2 * n ≤ 3 * (neighborSet ε x u₀).card := by
    have hdiff : (neighborSet ε x um \ neighborSet ε x u₀).card =
        n - (neighborSet ε x u₀).card := by
      rw [hNm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
        Fintype.card_fin]
    have hinter : (neighborSet ε x u₀ ∩ neighborSet ε x um).card = (neighborSet ε x u₀).card := by
      rw [hNm_univ, Finset.inter_univ]
    have hle_univ : (neighborSet ε x u₀).card ≤ n := by
      simpa using (neighborSet ε x u₀).card_le_univ
    have hmax := h1.2
    have hright : 2 * (neighborSet ε x um \ neighborSet ε x u₀).card ≤
        (neighborSet ε x u₀ ∩ neighborSet ε x um).card :=
      (Nat.mul_le_mul_left 2 (le_max_right _ _)).trans hmax
    omega
  have hNun_large : 2 * n ≤ 3 * (neighborSet ε x un).card := by
    have hdiff : (neighborSet ε x um \ neighborSet ε x un).card =
        n - (neighborSet ε x un).card := by
      rw [hNm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl,
        Fintype.card_fin]
    have hinter : (neighborSet ε x um ∩ neighborSet ε x un).card = (neighborSet ε x un).card := by
      rw [hNm_univ, Finset.univ_inter]
    have hle_univ : (neighborSet ε x un).card ≤ n := by
      simpa using (neighborSet ε x un).card_le_univ
    have hmax := h2.2
    have hleft : 2 * (neighborSet ε x um \ neighborSet ε x un).card ≤
        (neighborSet ε x um ∩ neighborSet ε x un).card :=
      (Nat.mul_le_mul_left 2 (le_max_left _ _)).trans hmax
    omega
  let I := neighborSet ε x u₀ ∩ neighborSet ε x un
  have hI_card : (neighborSet ε x u₀).card + (neighborSet ε x un).card ≤ n + I.card := by
    have h := Finset.card_union_add_card_inter (neighborSet ε x u₀) (neighborSet ε x un)
    have hunion : (neighborSet ε x u₀ ∪ neighborSet ε x un).card ≤ n := by
      simpa using (neighborSet ε x u₀ ∪ neighborSet ε x un).card_le_univ
    dsimp [I]
    omega
  have h2I_ge_Nu₀ : (neighborSet ε x u₀).card ≤ 2 * I.card := by
    have hle1 : (neighborSet ε x un).card ≤ n := by
      simpa using (neighborSet ε x un).card_le_univ
    omega
  have h2I_ge_Nun : (neighborSet ε x un).card ≤ 2 * I.card := by
    have hle0 : (neighborSet ε x u₀).card ≤ n := by
      simpa using (neighborSet ε x u₀).card_le_univ
    omega
  have hu₀_le_un : x u₀ ≤ x un := by
    have h := sortedOpinion_monotone x (a := ⟨0, by omega⟩) (b := ⟨n - 1, by omega⟩)
      (Fin.mk_le_mk.mpr (Nat.zero_le _))
    simpa [sortedOpinion_def, u₀, un] using h
  have hlow_step : (x u₀ + (x un - ε)) / 2 ≤ hkStep ε x u₀ := by
    let r : ℝ := (neighborSet ε x u₀).card
    let q : ℝ := I.card
    have hr_pos : 0 < r := Nat.cast_pos.mpr (card_neighborSet_pos hε x u₀)
    have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
    have hr_le_2q : r ≤ 2 * q := by
      dsimp [r, q]
      exact_mod_cast h2I_ge_Nu₀
    have hI_sub : I ⊆ neighborSet ε x u₀ := Finset.inter_subset_left
    have hsum_split : ∑ j ∈ neighborSet ε x u₀, x j =
        (∑ j ∈ I, x j) + ∑ j ∈ neighborSet ε x u₀ \ I, x j := by
      have hu : I ∪ (neighborSet ε x u₀ \ I) = neighborSet ε x u₀ :=
        Finset.union_sdiff_of_subset hI_sub
      nth_rw 1 [← hu]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hI_lower : q * (x un - ε) ≤ ∑ j ∈ I, x j := by
      calc
        q * (x un - ε) = ∑ _j ∈ I, (x un - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I, x j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hjun := mem_neighborSet.mp (Finset.mem_inter.mp hj).2
          rw [abs_sub_comm, abs_le] at hjun
          linarith [hjun.1]
    have hrest_lower : (r - q) * x u₀ ≤ ∑ j ∈ neighborSet ε x u₀ \ I, x j := by
      have hcard_sdiff : ((neighborSet ε x u₀ \ I).card : ℝ) = r - q := by
        rw [Finset.card_sdiff_of_subset hI_sub, Nat.cast_sub (Finset.card_le_card hI_sub)]
      calc
        (r - q) * x u₀ = ∑ _j ∈ neighborSet ε x u₀ \ I, x u₀ := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
        _ ≤ ∑ j ∈ neighborSet ε x u₀ \ I, x j := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h := sortedOpinion_monotone x (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm j)
            (Fin.mk_le_mk.mpr (Nat.zero_le _))
          simpa [sortedOpinion_def, u₀] using h
    by_cases hxun_sub : x un - ε ≤ x u₀
    · have hge_u₀ : x u₀ ≤ hkStep ε x u₀ := by
        rw [hkStep_def, le_div_iff₀ hr_pos]
        calc
          x u₀ * r = ∑ _j ∈ neighborSet ε x u₀, x u₀ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ neighborSet ε x u₀, x j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h := sortedOpinion_monotone x (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm j)
              (Fin.mk_le_mk.mpr (Nat.zero_le _))
            simpa [sortedOpinion_def, u₀] using h
      linarith
    · push Not at hxun_sub
      rw [hkStep_def, le_div_iff₀ hr_pos]
      have hlin : (x u₀ + (x un - ε)) * r ≤ 2 * (q * (x un - ε) + (r - q) * x u₀) := by
        nlinarith [hxun_sub.le]
      linarith
  have hhigh_step : hkStep ε x un ≤ (x un + (x u₀ + ε)) / 2 := by
    let s : ℝ := (neighborSet ε x un).card
    let q : ℝ := I.card
    have hs_pos : 0 < s := Nat.cast_pos.mpr (card_neighborSet_pos hε x un)
    have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
    have hs_le_2q : s ≤ 2 * q := by
      dsimp [s, q]
      exact_mod_cast h2I_ge_Nun
    have hI_sub : I ⊆ neighborSet ε x un := Finset.inter_subset_right
    have hsum_split : ∑ j ∈ neighborSet ε x un, x j =
        (∑ j ∈ I, x j) + ∑ j ∈ neighborSet ε x un \ I, x j := by
      have hu : I ∪ (neighborSet ε x un \ I) = neighborSet ε x un :=
        Finset.union_sdiff_of_subset hI_sub
      nth_rw 1 [← hu]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hI_upper : ∑ j ∈ I, x j ≤ q * (x u₀ + ε) := by
      calc
        ∑ j ∈ I, x j ≤ ∑ _j ∈ I, (x u₀ + ε) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hju := mem_neighborSet.mp (Finset.mem_inter.mp hj).1
          rw [abs_sub_comm, abs_le] at hju
          linarith [hju.2]
        _ = q * (x u₀ + ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hrest_upper : ∑ j ∈ neighborSet ε x un \ I, x j ≤ (s - q) * x un := by
      have hcard_sdiff : ((neighborSet ε x un \ I).card : ℝ) = s - q := by
        rw [Finset.card_sdiff_of_subset hI_sub, Nat.cast_sub (Finset.card_le_card hI_sub)]
      calc
        ∑ j ∈ neighborSet ε x un \ I, x j ≤ ∑ _j ∈ neighborSet ε x un \ I, x un := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h := sortedOpinion_monotone x (a := (Tuple.sort x).symm j) (b := ⟨n - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm j).2))
          simpa [sortedOpinion_def, un] using h
        _ = (s - q) * x un := by rw [Finset.sum_const, nsmul_eq_mul, hcard_sdiff]
    by_cases hxu₀_add : x un ≤ x u₀ + ε
    · have hle_un : hkStep ε x un ≤ x un := by
        rw [hkStep_def, div_le_iff₀ hs_pos]
        calc
          ∑ j ∈ neighborSet ε x un, x j ≤ ∑ _j ∈ neighborSet ε x un, x un := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h := sortedOpinion_monotone x (a := (Tuple.sort x).symm j) (b := ⟨n - 1, by omega⟩)
              (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm j).2))
            simpa [sortedOpinion_def, un] using h
          _ = x un * s := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    · push Not at hxu₀_add
      rw [hkStep_def, div_le_iff₀ hs_pos]
      have hlin : 2 * (q * (x u₀ + ε) + (s - q) * x un) ≤ (x un + (x u₀ + ε)) * s := by
        nlinarith [hxu₀_add.le]
      linarith
  have hdiam_next : hkStep ε x un - hkStep ε x u₀ ≤ ε := by linarith
  have hsort_step : sortedOpinion (hkStep ε x) = hkStep ε x ∘ Tuple.sort x :=
    sortedOpinion_hkStep hε x
  have hall_adj : ∀ a b : Fin n, |hkStep ε x a - hkStep ε x b| ≤ ε := by
    intro a b
    have ha_ge : hkStep ε x u₀ ≤ hkStep ε x a := by
      have h := sortedOpinion_monotone (hkStep ε x)
        (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm a)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [hsort_step] at h
      simpa [sortedOpinion_def, u₀] using h
    have ha_le : hkStep ε x a ≤ hkStep ε x un := by
      have h := sortedOpinion_monotone (hkStep ε x)
        (a := (Tuple.sort x).symm a) (b := ⟨n - 1, by omega⟩)
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm a).2))
      rw [hsort_step] at h
      simpa [sortedOpinion_def, un] using h
    have hb_ge : hkStep ε x u₀ ≤ hkStep ε x b := by
      have h := sortedOpinion_monotone (hkStep ε x)
        (a := ⟨0, by omega⟩) (b := (Tuple.sort x).symm b)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [hsort_step] at h
      simpa [sortedOpinion_def, u₀] using h
    have hb_le : hkStep ε x b ≤ hkStep ε x un := by
      have h := sortedOpinion_monotone (hkStep ε x)
        (a := (Tuple.sort x).symm b) (b := ⟨n - 1, by omega⟩)
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort x).symm b).2))
      rw [hsort_step] at h
      simpa [sortedOpinion_def, un] using h
    rw [abs_le]
    constructor <;> linarith
  have hall_N : ∀ a : Fin n, neighborSet ε (hkStep ε x) a = Finset.univ := by
    intro a
    ext j
    simp [hall_adj a j]
  refine ⟨hn, ?_, ?_⟩
  · refine ⟨hall_adj _ _, ?_⟩
    simp [hall_N]
  · refine ⟨hall_adj _ _, ?_⟩
    simp [hall_N]

/-- **Lemma 10 (`main.tex:185` — sharp regime `ε > 2/3`)**:
For every confidence threshold `ε > 2/3`, the single-midpoint three-checkpoint event
`SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)` holds for all `t ≥ 0` with probability tending
to `1` as `n → ∞`. -/
theorem tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds {ε : ℝ} (hε : 2 / 3 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real
        {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)})
      Filter.atTop (nhds 1) := by
  have hε_pos : 0 < ε := by linarith
  let p : ℝ := min ε 1
  have hp_gt : 2 / 3 < p := lt_min hε (by norm_num)
  have hp_le_one : p ≤ 1 := min_le_right _ _
  have hp_le_eps : p ≤ ε := min_le_left _ _
  have hp_pos : 0 < p := by linarith
  let γ : ℝ := (p - 2 / 3) / (2 * p)
  have hγ_pos : 0 < γ := div_pos (by linarith) (by positivity)
  have hγ_val : (1 - γ) * p = (p + 2 / 3) / 2 := by
    dsimp [γ]
    have hp0 : p ≠ 0 := hp_pos.ne'
    field_simp
    ring
  let δ : ℝ := min (1 / 8) ((ε - 1 / 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_left _ _
  have hδ_le_gap : δ ≤ (ε - 1 / 2) / 2 := min_le_right _ _
  let N₀ : ℕ := max 16 ⌈2 / δ⌉₊
  have hbound : ∀ n : ℕ, N₀ ≤ n →
      1 - (Real.exp (-(δ * n)) + Real.exp (-(δ * n)) +
          Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
          Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2)) ≤
        (uniformOpinionMeasure n).real
          {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)} := by
    intro n hnN
    have hn : 16 ≤ n := (le_max_left 16 _).trans hnN
    have hceil_n : ⌈2 / δ⌉₊ ≤ n := (le_max_right 16 _).trans hnN
    have hδn_ge2 : 2 ≤ δ * n := by
      have hceil_le : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_n)
      rw [div_le_iff₀ hδ_pos] at hceil_le
      linarith
    let A := {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)}
    let B₀ := {x₀ : Fin n → ℝ | ¬ ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1}
    let B₁ := {x₀ : Fin n → ℝ | intervalCount 0 δ x₀ = 0}
    let B₂ := {x₀ : Fin n → ℝ | intervalCount (1 - δ) 1 x₀ = 0}
    let B₃ := {x₀ : Fin n → ℝ | (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
      (intervalCount 0 (1 / 2 - δ) x₀ : ℝ)}
    let B₄ := {x₀ : Fin n → ℝ | (intervalCount 0 (1 / 2 + δ) x₀ : ℝ) ≤
      (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n)}
    let B₅ := {x₀ : Fin n → ℝ | (intervalCount 0 p x₀ : ℝ) ≤ (1 - γ) * (p * n)}
    let B₆ := {x₀ : Fin n → ℝ | (intervalCount (1 - p) 1 x₀ : ℝ) ≤ (1 - γ) * (p * n)}
    have hcompl_sub : Aᶜ ⊆ B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ := by
      intro x₀ hx₀
      by_cases hx01 : ∀ i : Fin n, x₀ i ∈ Set.Icc (0 : ℝ) 1
      · by_cases h1 : intervalCount 0 δ x₀ = 0
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1)))))
        · by_cases h2 : intervalCount (1 - δ) 1 x₀ = 0
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
          · by_cases h3 : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) ≤
                (intervalCount 0 (1 / 2 - δ) x₀ : ℝ)
            · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
            · by_cases h4 : (intervalCount 0 (1 / 2 + δ) x₀ : ℝ) ≤
                  (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n)
              · exact Or.inl (Or.inl (Or.inr h4))
              · by_cases h5 : (intervalCount 0 p x₀ : ℝ) ≤ (1 - γ) * (p * n)
                · exact Or.inl (Or.inr h5)
                · by_cases h6 : (intervalCount (1 - p) 1 x₀ : ℝ) ≤ (1 - γ) * (p * n)
                  · exact Or.inr h6
                  · exfalso
                    apply hx₀
                    intro t
                    induction t with
                    | zero =>
                      rw [hkOrbit_zero]
                      push Not at h3 h4 h5 h6
                      have hn_real : (16 : ℝ) ≤ n := by exact_mod_cast hn
                      let u₀ : Fin n := Tuple.sort x₀ ⟨0, by omega⟩
                      let um : Fin n := Tuple.sort x₀ ⟨(n + 1) / 2 - 1, by omega⟩
                      let un : Fin n := Tuple.sort x₀ ⟨n - 1, by omega⟩
                      have hu₀_le : x₀ u₀ ≤ δ := by
                        simpa [sortedOpinion_def, u₀] using
                          sortedOpinion_le_of_lt_intervalCount hx01 (Nat.pos_of_ne_zero h1)
                      have hun_ge : 1 - δ ≤ x₀ un := by
                        simpa [sortedOpinion_def, un] using
                          le_sortedOpinion_last_of_intervalCount_pos (by omega : 1 ≤ n)
                            (Nat.pos_of_ne_zero h2)
                      have hcnt_low_le :
                          intervalCount 0 (1 / 2 - δ) x₀ ≤
                            (⟨(n + 1) / 2 - 1, by omega⟩ : Fin n).1 := by
                        have h1' : (intervalCount 0 (1 / 2 - δ) x₀ : ℝ) < (1 / 2 - δ / 2) * n := by
                          have hden : 1 / 2 - δ ≠ 0 := by linarith
                          have heq : (1 + (δ / 2) / (1 / 2 - δ)) * ((1 / 2 - δ) * n) =
                              (1 / 2 - δ / 2) * n := by
                            rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                            ring
                          linarith
                        have h2' : (1 / 2 - δ / 2) * n ≤ ((n + 1) / 2 - 1 : ℕ) := by
                          have hnat : n - 2 ≤ 2 * ((n + 1) / 2 - 1) := by omega
                          have hcast : ((n - 2 : ℕ) : ℝ) ≤ 2 * (((n + 1) / 2 - 1 : ℕ) : ℝ) := by
                            exact_mod_cast hnat
                          have hnsub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 :=
                            Nat.cast_sub (by omega : 2 ≤ n)
                          linarith
                        exact Nat.cast_le.mp (h1'.le.trans h2')
                      have hum_ge : 1 / 2 - δ ≤ x₀ um := by
                        simpa [sortedOpinion_def, um] using
                          le_sortedOpinion_of_intervalCount_le hx01 hcnt_low_le
                      have hcnt_high_gt :
                          (⟨(n + 1) / 2 - 1, by omega⟩ : Fin n).1 <
                            intervalCount 0 (1 / 2 + δ) x₀ := by
                        have h1' : (1 / 2 + δ / 2) * n < (intervalCount 0 (1 / 2 + δ) x₀ : ℝ) := by
                          have hden : 1 / 2 + δ ≠ 0 := by linarith
                          have heq : (1 - (δ / 2) / (1 / 2 + δ)) * ((1 / 2 + δ) * n) =
                              (1 / 2 + δ / 2) * n := by
                            rw [sub_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hden]
                            ring
                          linarith
                        have h2' : (((n + 1) / 2 - 1 : ℕ) : ℝ) < (1 / 2 + δ / 2) * n := by
                          have hcast : (((n + 1) / 2 - 1 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
                            have hle : 2 * ((n + 1) / 2 - 1) ≤ n := by omega
                            have hle' : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℝ) ≤ (n : ℝ) :=
                              Nat.cast_le.mpr hle
                            push_cast at hle'
                            linarith
                          nlinarith
                        exact Nat.cast_lt.mp (h2'.trans h1')
                      have hum_le : x₀ um ≤ 1 / 2 + δ := by
                        simpa [sortedOpinion_def, um] using
                          sortedOpinion_le_of_lt_intervalCount hx01 hcnt_high_gt
                      have hd1 : |x₀ u₀ - x₀ um| ≤ ε := by
                        rw [abs_sub_comm, abs_le]
                        constructor <;> linarith [(hx01 u₀).1]
                      have hd2 : |x₀ um - x₀ un| ≤ ε := by
                        rw [abs_sub_comm, abs_le]
                        constructor <;> linarith [(hx01 un).2]
                      have hNm_univ : neighborSet ε x₀ um = Finset.univ := by
                        ext j
                        simp only [mem_neighborSet, Finset.mem_univ, iff_true, abs_le]
                        constructor <;> linarith [(hx01 j).1, (hx01 j).2]
                      have hNu₀_ge : 2 * n ≤ 3 * (neighborSet ε x₀ u₀).card := by
                        have hsub :
                            Finset.univ.filter (fun j : Fin n ↦ x₀ j ∈ Set.Icc (0 : ℝ) p) ⊆
                              neighborSet ε x₀ u₀ := by
                          intro j hj
                          have hj01 := (Finset.mem_filter.mp hj).2
                          rw [mem_neighborSet, abs_le]
                          constructor <;> linarith [(hx01 u₀).1, hj01.1, hj01.2]
                        have hcard_le :
                            intervalCount 0 p x₀ ≤ (neighborSet ε x₀ u₀).card := by
                          classical
                          rw [intervalCount_def]
                          exact Finset.card_le_card hsub
                        have htwo_thirds : (2 / 3 : ℝ) < (1 - γ) * p := by
                          rw [hγ_val]
                          linarith
                        have hcard_real :
                            ((2 * n : ℕ) : ℝ) ≤ ((3 * (neighborSet ε x₀ u₀).card : ℕ) : ℝ) := by
                          have h1' : 2 * (n : ℝ) ≤ 3 * (intervalCount 0 p x₀ : ℝ) := by
                            have hmul : (2 / 3 : ℝ) * n ≤ ((1 - γ) * p) * n := by
                              gcongr
                            linarith [h5]
                          have h2' :
                              (intervalCount 0 p x₀ : ℝ) ≤ (neighborSet ε x₀ u₀).card :=
                            Nat.cast_le.mpr hcard_le
                          push_cast
                          linarith
                        exact Nat.cast_le.mp hcard_real
                      have hNun_ge : 2 * n ≤ 3 * (neighborSet ε x₀ un).card := by
                        have hsub :
                            Finset.univ.filter (fun j : Fin n ↦ x₀ j ∈ Set.Icc (1 - p) 1) ⊆
                              neighborSet ε x₀ un := by
                          intro j hj
                          have hj01 := (Finset.mem_filter.mp hj).2
                          rw [mem_neighborSet, abs_le]
                          constructor <;> linarith [(hx01 un).2, hj01.1, hj01.2]
                        have hcard_le :
                            intervalCount (1 - p) 1 x₀ ≤ (neighborSet ε x₀ un).card := by
                          classical
                          rw [intervalCount_def]
                          exact Finset.card_le_card hsub
                        have htwo_thirds : (2 / 3 : ℝ) < (1 - γ) * p := by
                          rw [hγ_val]
                          linarith
                        have hcard_real :
                            ((2 * n : ℕ) : ℝ) ≤ ((3 * (neighborSet ε x₀ un).card : ℕ) : ℝ) := by
                          have h1' : 2 * (n : ℝ) ≤ 3 * (intervalCount (1 - p) 1 x₀ : ℝ) := by
                            have hmul : (2 / 3 : ℝ) * n ≤ ((1 - γ) * p) * n := by
                              gcongr
                            linarith [h6]
                          have h2' :
                              (intervalCount (1 - p) 1 x₀ : ℝ) ≤ (neighborSet ε x₀ un).card :=
                            Nat.cast_le.mpr hcard_le
                          push_cast
                          linarith
                        exact Nat.cast_le.mp hcard_real
                      refine ⟨by omega, ⟨hd1, ?_⟩, ⟨hd2, ?_⟩⟩
                      · have hdiff : (neighborSet ε x₀ um \ neighborSet ε x₀ u₀).card =
                            n - (neighborSet ε x₀ u₀).card := by
                          rw [hNm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter,
                            Finset.card_compl, Fintype.card_fin]
                        have hinter : (neighborSet ε x₀ u₀ ∩ neighborSet ε x₀ um).card =
                            (neighborSet ε x₀ u₀).card := by
                          rw [hNm_univ, Finset.inter_univ]
                        have hle_u : (neighborSet ε x₀ u₀).card ≤ n := by
                          simpa using (neighborSet ε x₀ u₀).card_le_univ
                        have h0 : (neighborSet ε x₀ u₀ \ neighborSet ε x₀ um).card = 0 := by
                          simp [hNm_univ]
                        dsimp [u₀, um] at *
                        omega
                      · have hdiff : (neighborSet ε x₀ um \ neighborSet ε x₀ un).card =
                            n - (neighborSet ε x₀ un).card := by
                          rw [hNm_univ, Finset.sdiff_eq_inter_compl, Finset.univ_inter,
                            Finset.card_compl, Fintype.card_fin]
                        have hinter : (neighborSet ε x₀ um ∩ neighborSet ε x₀ un).card =
                            (neighborSet ε x₀ un).card := by
                          rw [hNm_univ, Finset.univ_inter]
                        have hle_u : (neighborSet ε x₀ un).card ≤ n := by
                          simpa using (neighborSet ε x₀ un).card_le_univ
                        have h0 : (neighborSet ε x₀ un \ neighborSet ε x₀ um).card = 0 := by
                          simp [hNm_univ]
                        dsimp [um, un] at *
                        omega
                    | succ t ih =>
                      rw [hkOrbit_succ]
                      exact singleMidpointConnWitness_hkStep hε_pos.le ih
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx01)))))
    have hmeas_compl : (uniformOpinionMeasure n).real Aᶜ ≤
        Real.exp (-(δ * n)) + Real.exp (-(δ * n)) +
          Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
          Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2) := by
      have hu1 :=
        MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _) hcompl_sub
      have hu2 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
        (B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆
      have hu3 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
        (B₀ ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
      have hu4 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
        (B₀ ∪ B₁ ∪ B₂ ∪ B₃) B₄
      have hu5 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
        (B₀ ∪ B₁ ∪ B₂) B₃
      have hu6 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n)
        (B₀ ∪ B₁) B₂
      have hu7 := MeasureTheory.measureReal_union_le (μ := uniformOpinionMeasure n) B₀ B₁
      have hb0 : (uniformOpinionMeasure n).real B₀ = 0 :=
        uniformOpinionMeasure_real_not_all_mem_Icc n
      have hb1 : (uniformOpinionMeasure n).real B₁ ≤ Real.exp (-(δ * n)) := by
        simpa [B₁] using intervalCount_eq_zero_prob_le n le_rfl hδ_pos.le (by linarith)
      have hb2 : (uniformOpinionMeasure n).real B₂ ≤ Real.exp (-(δ * n)) := by
        have h := intervalCount_eq_zero_prob_le n (a := 1 - δ) (b := 1)
          (by linarith) (by linarith) le_rfl
        have hlen : 1 - (1 - δ) = δ := by ring
        rw [hlen] at h
        exact h
      have hb3 : (uniformOpinionMeasure n).real B₃ ≤
          Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) := by
        have hhalf_sub : 0 < 1 / 2 - δ := by linarith
        have hd0 : 0 ≤ (δ / 2) / (1 / 2 - δ) := by positivity
        have hd1 : (δ / 2) / (1 / 2 - δ) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        simpa [B₃] using intervalCount_ge_prob_le n le_rfl (by linarith) (by linarith) hd0 hd1
      have hb4 : (uniformOpinionMeasure n).real B₄ ≤
          Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) := by
        have hd0 : 0 ≤ (δ / 2) / (1 / 2 + δ) := by positivity
        simpa [B₄] using intervalCount_le_prob_le n le_rfl (by linarith) (by linarith) hd0
      have hb5 : (uniformOpinionMeasure n).real B₅ ≤ Real.exp (-(p * n) * γ ^ 2 / 2) := by
        have h := intervalCount_le_prob_le n (a := 0) (b := p) (δ := γ)
          le_rfl hp_pos.le hp_le_one hγ_pos.le
        simpa [B₅] using h
      have hb6 : (uniformOpinionMeasure n).real B₆ ≤ Real.exp (-(p * n) * γ ^ 2 / 2) := by
        have h := intervalCount_le_prob_le n (a := 1 - p) (b := 1) (δ := γ)
          (by linarith) (by linarith) le_rfl hγ_pos.le
        have hlen : 1 - (1 - p) = p := by ring
        rw [hlen] at h
        simpa [B₆] using h
      linarith
    have huniv : (uniformOpinionMeasure n).real Set.univ ≤
        (uniformOpinionMeasure n).real A + (uniformOpinionMeasure n).real Aᶜ := by
      rw [← Set.union_compl_self A]
      exact MeasureTheory.measureReal_union_le _ _
    have huniv1 : (uniformOpinionMeasure n).real Set.univ = 1 := by simp
    linarith
  have hexp_zero : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c * (n : ℝ)))) Filter.atTop (nhds 0) := by
    intro c hc
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop))
  have hlim_low : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (Real.exp (-(δ * n)) + Real.exp (-(δ * n)) +
          Real.exp (-((1 / 2 - δ) * n) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
          Real.exp (-((1 / 2 + δ) * n) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2) +
          Real.exp (-(p * n) * γ ^ 2 / 2)))
      Filter.atTop (nhds 1) := by
    have ht1 := hexp_zero δ hδ_pos
    have hhalf_sub : 0 < 1 / 2 - δ := by linarith
    have ht3 : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-((1 / 2 - δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3))
        Filter.atTop (nhds 0) := by
      have hc : 0 < (1 / 2 - δ) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3 := by positivity
      convert hexp_zero _ hc using 2 with n
      ring_nf
    have ht4 : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-((1 / 2 + δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2))
        Filter.atTop (nhds 0) := by
      have hc : 0 < (1 / 2 + δ) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2 := by positivity
      convert hexp_zero _ hc using 2 with n
      ring_nf
    have ht5 : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-(p * (n : ℝ)) * γ ^ 2 / 2))
        Filter.atTop (nhds 0) := by
      have hc : 0 < p * γ ^ 2 / 2 := by positivity
      convert hexp_zero _ hc using 2 with n
      ring_nf
    have hsum_zero : Filter.Tendsto
        (fun n : ℕ ↦ Real.exp (-(δ * (n : ℝ))) + Real.exp (-(δ * (n : ℝ))) +
          Real.exp (-((1 / 2 - δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 - δ)) ^ 2 / 3) +
          Real.exp (-((1 / 2 + δ) * (n : ℝ)) * ((δ / 2) / (1 / 2 + δ)) ^ 2 / 2) +
          Real.exp (-(p * (n : ℝ)) * γ ^ 2 / 2) +
          Real.exp (-(p * (n : ℝ)) * γ ^ 2 / 2))
        Filter.atTop (nhds 0) := by
      simpa using ((((ht1.add ht1).add ht3).add ht4).add ht5).add ht5
    simpa using tendsto_const_nhds.sub hsum_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hn
    exact hbound n hn
  · filter_upwards with n
    have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
      (Set.subset_univ {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)})
    simp at hle
    simp

/-- **Lemma 10 (`main.tex:185` — three-checkpoint regime `ε > 3/4`)**:
Specialization of `tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds` to `ε > 3/4`. -/
theorem tendsto_prob_singleMidpointConnWitness_of_gt_three_quarters {ε : ℝ} (hε : 3 / 4 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformOpinionMeasure n).real
        {x₀ : Fin n → ℝ | ∀ t : ℕ, SingleMidpointConnWitness n ε (hkOrbit ε x₀ t)})
      Filter.atTop (nhds 1) :=
  tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds (by linarith)

end MidpointPreservation

end Papers.arxiv_2408_03718
