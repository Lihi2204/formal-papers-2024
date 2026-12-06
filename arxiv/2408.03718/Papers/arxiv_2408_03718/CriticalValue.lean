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

public import Papers.arxiv_2408_03718.QuantilePreservation

/-!
# Critical Value of the Synchronous Hegselmann-Krause Model (`ε ≥ 1/2`)

Formalizes the main theorem (Theorem 1, `main.tex:94`) of `arXiv:2408.03718v1`:

- `tendsto_prob_achievesConsensus_of_gt_two_thirds`: direct derivation of asymptotic consensus
  for `ε > 2/3` from the three-checkpoint witness `SingleMidpointConnWitness`
  (Lemma 10, `main.tex:185`) and `achievesConsensus_iff_forall_connected`
  (Lemma 6, `main.tex:147`).
- `tendsto_prob_achievesConsensus_of_gt_three_quarters`: specialization to `ε > 3/4`.
- `tendsto_prob_achievesConsensus_of_ge_half` & `critical_value_up_to_half`
  (Theorem 1, `main.tex:94`): for every confidence threshold `ε ≥ 1/2`, the probability
  that the synchronous Hegselmann-Krause dynamics achieves consensus under `n` i.i.d.
  `Uniform([0, 1])` initial opinions tends to `1` as `n → ∞`.
- Non-vacuity witness (`n = 3`, `ε = 1/2`, `x₀ = ![0, 1/2, 1]`): explicit realization of
  `QuantileConnWitness` and `AchievesConsensus` at the critical boundary `ε = 1/2` (consensus at
  `t = 2` with value `1/2`).

## Main declarations

- `Papers.arxiv_2408_03718.tendsto_prob_achievesConsensus_of_gt_two_thirds`
- `Papers.arxiv_2408_03718.tendsto_prob_achievesConsensus_of_gt_three_quarters`
- `Papers.arxiv_2408_03718.tendsto_prob_achievesConsensus_of_ge_half`
- `Papers.arxiv_2408_03718.critical_value_up_to_half`
- `Papers.arxiv_2408_03718.achievesConsensus_boundary_example`

## Source correspondence

- `main.tex`: Theorem 1 (`main.tex:94`, `arXiv:2408.03718v1`).
-/

public section

namespace Papers.arxiv_2408_03718

open Filter MeasureTheory ProbabilityTheory Topology

section CriticalValue

/-- Three-checkpoint route (`ε > 2/3`): combining `SingleMidpointConnWitness`
(Lemma 10, `main.tex:185`) with `achievesConsensus_iff_forall_connected`
(Lemma 6, `main.tex:147`) yields asymptotic almost sure consensus. -/
theorem tendsto_prob_achievesConsensus_of_gt_two_thirds {ε : ℝ} (hε : 2 / 3 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
      Filter.atTop (nhds 1) := by
  have hε0 : 0 ≤ ε := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_singleMidpointConnWitness_of_gt_two_thirds hε) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    refine MeasureTheory.measureReal_mono
      (h₂ := measure_ne_top (uniformOpinionMeasure n) _) fun x₀ hx₀ ↦ ?_
    rw [Set.mem_ofPred_eq, achievesConsensus_iff_forall_connected (by omega : 1 ≤ n) hε0]
    intro t
    exact connected_of_singleMidpointConnWitness ε (hx₀ t)
  · filter_upwards with n
    have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
      (Set.subset_univ {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
    simp at hle
    simp

/-- Three-checkpoint route (`ε > 3/4`): specialization of
`tendsto_prob_achievesConsensus_of_gt_two_thirds` to `ε > 3/4`. -/
theorem tendsto_prob_achievesConsensus_of_gt_three_quarters {ε : ℝ} (hε : 3 / 4 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
      Filter.atTop (nhds 1) :=
  tendsto_prob_achievesConsensus_of_gt_two_thirds (by linarith)

/-- **Theorem 1 (`main.tex:94`)**: For every confidence threshold `ε ≥ 1/2`, the
probability that `n` i.i.d. `Uniform([0, 1])` initial opinions achieve consensus under the
synchronous Hegselmann-Krause dynamics tends to `1` as `n → ∞`. -/
theorem tendsto_prob_achievesConsensus_of_ge_half {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
      Filter.atTop (nhds 1) := by
  have hε0 : 0 ≤ ε := by linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_prob_quantileConnWitness_of_ge_half hε) tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    refine MeasureTheory.measureReal_mono
      (h₂ := measure_ne_top (uniformOpinionMeasure n) _) fun x₀ hx₀ ↦ ?_
    rw [Set.mem_ofPred_eq, achievesConsensus_iff_forall_connected hn hε0]
    exact (quantileConnWitness_iff.mp hx₀).2
  · filter_upwards with n
    have hle := MeasureTheory.measureReal_mono (h₂ := measure_ne_top (uniformOpinionMeasure n) _)
      (Set.subset_univ {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
    simp at hle
    simp

/-- **Theorem 1 (`main.tex:94` — universal form over `ε ≥ 1/2`)**: The critical
confidence threshold of the synchronous Hegselmann-Krause model on `[0, 1]` is at most `1/2`:
for all `ε ≥ 1/2`, consensus occurs asymptotically almost surely as `n → ∞`. -/
theorem critical_value_up_to_half :
    ∀ ε : ℝ, 1 / 2 ≤ ε →
      Filter.Tendsto
        (fun n : ℕ ↦
          (uniformOpinionMeasure n).real {x₀ : Fin n → ℝ | AchievesConsensus ε x₀})
        Filter.atTop (nhds 1) :=
  fun _ hε ↦ tendsto_prob_achievesConsensus_of_ge_half hε

/-- Non-vacuity witness at the critical boundary `ε = 1/2`: for `n = 3` and `x₀ = ![0, 1/2, 1]`,
`opinionGraph (1/2) (hkOrbit (1/2) x₀ t)` is connected for every `t : ℕ`, and consensus is
achieved at `t = 2` with common opinion `1/2`. -/
theorem achievesConsensus_boundary_example :
    let x₀ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    QuantileConnWitness 3 (1 / 2) x₀ ∧
      AchievesConsensus (1 / 2) x₀ ∧
      (∀ i : Fin 3, hkOrbit (1 / 2) x₀ 2 i = 1 / 2) := by
  intro x₀
  have hN0 : neighborSet (1 / 2) x₀ 0 = {0, 1} := by
    ext j
    fin_cases j <;> simp [x₀, mem_neighborSet]; norm_num
  have hN1 : neighborSet (1 / 2) x₀ 1 = Finset.univ := by
    ext j
    fin_cases j
    · simp [x₀, mem_neighborSet]
    · simp [x₀, mem_neighborSet]
    · simp [x₀, mem_neighborSet]; norm_num
  have hN2 : neighborSet (1 / 2) x₀ 2 = {1, 2} := by
    ext j
    fin_cases j
    · simp [x₀, mem_neighborSet]; norm_num
    · simp [x₀, mem_neighborSet]; norm_num
    · simp [x₀, mem_neighborSet]
  have hstep1 : hkStep (1 / 2) x₀ = ![1 / 4, 1 / 2, 3 / 4] := by
    ext i
    fin_cases i
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have hsum0 : ∑ j ∈ ({0, 1} : Finset (Fin 3)), x₀ j = 1 / 2 := by
        rw [Finset.sum_pair h01]; simp [x₀]
      have hcard0 : ({0, 1} : Finset (Fin 3)).card = 2 := Finset.card_pair h01
      change hkStep (1 / 2) x₀ 0 = 1 / 4
      rw [hkStep_def (1 / 2) x₀ 0, hN0, hsum0, hcard0]
      norm_num
    · change hkStep (1 / 2) x₀ 1 = 1 / 2
      rw [hkStep_def (1 / 2) x₀ 1, hN1]
      simp [Fin.sum_univ_three, x₀]
      norm_num
    · have h12 : (1 : Fin 3) ≠ 2 := by decide
      have hsum2 : ∑ j ∈ ({1, 2} : Finset (Fin 3)), x₀ j = 3 / 2 := by
        rw [Finset.sum_pair h12]; simp [x₀]; norm_num
      have hcard2 : ({1, 2} : Finset (Fin 3)).card = 2 := Finset.card_pair h12
      change hkStep (1 / 2) x₀ 2 = 3 / 4
      rw [hkStep_def (1 / 2) x₀ 2, hN2, hsum2, hcard2]
      norm_num
  have horb1 : hkOrbit (1 / 2) x₀ 1 = ![1 / 4, 1 / 2, 3 / 4] := by
    rw [hkOrbit_succ, hkOrbit_zero, hstep1]
  have hN1_univ : ∀ i : Fin 3, neighborSet (1 / 2) (hkOrbit (1 / 2) x₀ 1) i = Finset.univ := by
    intro i
    rw [horb1]
    ext j
    fin_cases i <;> fin_cases j <;> simp [mem_neighborSet] <;> norm_num
  have horb2 : ∀ i : Fin 3, hkOrbit (1 / 2) x₀ 2 i = 1 / 2 := by
    intro i
    rw [hkOrbit_succ, hkStep_def, hN1_univ i, horb1]
    simp [Fin.sum_univ_three]
    norm_num
  have hcons2 : IsConsensus (hkOrbit (1 / 2) x₀ 2) := by
    rw [isConsensus_iff]
    intro i j
    rw [horb2 i, horb2 j]
  have hcons : AchievesConsensus (1 / 2) x₀ := by
    rw [achievesConsensus_iff]
    exact ⟨2, hcons2⟩
  have hconn : ∀ t : ℕ, (opinionGraph (1 / 2) (hkOrbit (1 / 2) x₀ t)).Connected := by
    intro t
    rcases t with _ | _ | t
    · rw [hkOrbit_zero]
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      have h01 : (opinionGraph (1 / 2) x₀).Adj 0 1 := by
        rw [opinionGraph_adj]; refine ⟨by decide, ?_⟩; simp [x₀]
      have h12 : (opinionGraph (1 / 2) x₀).Adj 1 2 := by
        rw [opinionGraph_adj]; refine ⟨by decide, ?_⟩; simp [x₀]; norm_num
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact SimpleGraph.Reachable.rfl
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact SimpleGraph.Reachable.rfl
    · refine SimpleGraph.Connected.mk fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · refine (opinionGraph_adj.mpr ⟨huv, ?_⟩).reachable
        rw [horb1]
        fin_cases u <;> fin_cases v <;> simp at huv ⊢ <;> norm_num
    · have hcons_t := isConsensus_hkOrbit_of_le (by norm_num) hcons2 (by omega : 2 ≤ t + 2)
      rw [isConsensus_iff] at hcons_t
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · refine (opinionGraph_adj.mpr ⟨huv, ?_⟩).reachable
        rw [hcons_t u v, sub_self, abs_zero]
        norm_num
  exact ⟨quantileConnWitness_iff.mpr ⟨by omega, hconn⟩, hcons, horb2⟩

end CriticalValue

end Papers.arxiv_2408_03718
