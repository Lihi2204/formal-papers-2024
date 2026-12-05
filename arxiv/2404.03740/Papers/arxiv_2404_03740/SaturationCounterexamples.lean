module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Michael Hibbard, Takashi
   Tanaka, Ufuk Topcu, Abolfazl Hashemi, "Randomized Greedy Methods for Weak Submodular Sensor
   Selection with Robustness Considerations", arXiv:2404.03740 (arXiv:2404.03740v2),
   https://arxiv.org/abs/2404.03740, DOI: https://doi.org/10.1016/j.automatica.2024.111984.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03740.BisectionSearch

/-!
# Sharpness Counterexamples for Multi-Objective Submodular Saturation

Formalizes finite-carrier counterexamples on genuine integer-valued polymatroid objectives for the
compiled line-search update, strict optimality inequality, and unscaled multi-objective marginal
gain in Section 5 of `main.tex` (`arXiv:2404.03740v2`).

## Main declarations

* `Papers.arxiv_2404_03740.rawSubBisectIter`,
  `Papers.arxiv_2404_03740.exists_counterexample_ssa_sub_bisection_nonterminating`
* `Papers.arxiv_2404_03740.exists_counterexample_ssa_strict_inequality`
* `Papers.arxiv_2404_03740.exists_counterexample_wssa_unscaled_min_gain`

## Source correspondence

Documents compiled-source discrepancies in `\label{alg:ssa}` (`main.tex:742`),
`\label{thm:ssa}` (`main.tex:767–769`), `\label{alg:random-wssa}` (`main.tex:855`), and
`\label{thm:random-wssa}` (`main.tex:879–887`) of `arXiv:2404.03740v2`.

## Formalization Notes

* Updating `k ← (k_M - k_m) / 2` in `\label{alg:ssa}` (`main.tex:742`) and
  `\label{alg:random-wssa}` (`main.tex:855`) keeps `k_M - k_m ≥ 1 > 1 / n` at every step on a
  `Fin 2` polymatroid instance (`exists_counterexample_ssa_sub_bisection_nonterminating`).
* Strict inequality `min_i f^i(S_hat) > OPT` in `\label{thm:ssa}` (`main.tex:767`) and
  `\label{thm:random-wssa}` (`main.tex:879`) without `- 1 / n` is impossible whenever a feasible
  subset achieves `min_i f^i(Finset.univ)` (`exists_counterexample_ssa_strict_inequality`).
* Defining `m = min_{j, i} f^i_j(N \ {j})` across individual untruncated objectives in
  `\label{thm:random-wssa}` (`main.tex:887`) omits the `1 / n` scaling when `n - 1` objectives
  saturate early (`exists_counterexample_wssa_unscaled_min_gain`).
-/

public section

namespace Papers.arxiv_2404_03740

section Counterexamples

/-- Literal subtraction-probe iteration (`k ← (hi - lo) / 2`): starting from `(lo, hi)`, updates
`(k, cur.2)` when `feas k = true` and `(cur.1, k)` otherwise. -/
noncomputable def rawSubBisectIter (feas : ℝ → Bool) (lo hi : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lo, hi)
  | t + 1 =>
      let cur := rawSubBisectIter feas lo hi t
      let k := (cur.2 - cur.1) / 2
      if feas k then (k, cur.2) else (cur.1, k)

@[simp, grind =] theorem rawSubBisectIter_zero (feas : ℝ → Bool) (lo hi : ℝ) :
    rawSubBisectIter feas lo hi 0 = (lo, hi) := by rfl

@[simp, grind =] theorem rawSubBisectIter_succ (feas : ℝ → Bool) (lo hi : ℝ) (t : ℕ) :
    rawSubBisectIter feas lo hi (t + 1) =
      let cur := rawSubBisectIter feas lo hi t
      let k := (cur.2 - cur.1) / 2
      if feas k then (k, cur.2) else (cur.1, k) := by rfl

private lemma isPolymatroidFn_const_nonempty {E : Type*} [DecidableEq E] {v : ℝ} (hv : 0 ≤ v) :
    IsPolymatroidFn (fun S : Finset E ↦ if S.Nonempty then v else 0) := by
  refine ⟨by simp, fun A B hAB ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hA hB
    · exact le_rfl
    · exact absurd (hA.mono hAB) hB
    · exact hv
    · exact le_rfl
  · rw [isSubmodular_iff_marginalReturn_antitone]
    intro A B hAB e _
    simp only [marginalReturn_def, Finset.insert_nonempty, ↓reduceIte]
    split_ifs with hB hA hA
    · exact le_rfl
    · simp [hv]
    · exact absurd (hA.mono hAB) hB
    · exact le_rfl

/-- **Counterexample (non-termination of subtraction probe `k = (k_M - k_m) / 2`)**: on `Fin 2`
with `n = 2` integer-valued polymatroid functions `f i S = if S.Nonempty then 2 else 0`, cardinality
bound `K = 1 ≤ 2`, and any relaxation factor `α ≥ 1`, the actual `SSA` subroutine test
`((drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k).card : ℝ) ≤ α * K` succeeds at every `k ≤ 2`, so
`rawSubBisectIter` satisfies `1 ≤ k_M(t) - k_m(t)` (hence `1 / 2 ≤ k_M(t) - k_m(t)`) at **every**
iteration `t : ℕ` and never terminates. -/
theorem exists_counterexample_ssa_sub_bisection_nonterminating :
    ∃ (hn : 0 < 2) (f : Fin 2 → Finset (Fin 2) → ℝ) (K : ℕ),
      (∀ i, IsPolymatroidFn (f i)) ∧
      (∀ i S, ∃ z : ℤ, f i S = z) ∧
      0 < K ∧ K ≤ Fintype.card (Fin 2) ∧
      ∀ α : ℝ, 1 ≤ α →
        let feas : ℝ → Bool := fun k ↦
          @decide (((drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k).card : ℝ) ≤ α * (K : ℝ))
            (Classical.dec _)
        let M₀ := worstCaseObj hn f Finset.univ
        ∀ t : ℕ, 1 / (2 : ℝ) ≤ (rawSubBisectIter feas 0 M₀ t).2 -
          (rawSubBisectIter feas 0 M₀ t).1 := by
  have hn : 0 < 2 := by decide
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun _ S ↦ if S.Nonempty then 2 else 0
  have hf : ∀ i, IsPolymatroidFn (f i) := fun _ ↦ isPolymatroidFn_const_nonempty (by norm_num)
  have hf_int : ∀ i S, ∃ z : ℤ, f i S = z := fun _ S ↦ by
    dsimp only [f]; split_ifs <;> [exact ⟨2, by norm_num⟩; exact ⟨0, by norm_num⟩]
  have hM₀ : worstCaseObj hn f Finset.univ = 2 := by
    refine le_antisymm ?_ (le_worstCaseObj_iff.mpr fun _ ↦ by simp [f])
    simpa [f] using worstCaseObj_le hn f Finset.univ 0
  have hcard_le_one : ∀ k : ℝ, k ≤ 2 →
      (drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k).card ≤ 1 := fun k hk ↦ by
    rw [card_drgDetRun]
    by_contra! hgt
    have h1_lt : 1 < drgSteps (avgTruncSetFn f k) (fun _ ↦ 1) k (fun _ ↦ Finset.univ) := by
      rwa [drgDetSteps_def] at hgt
    have h0_lt : 0 < drgSteps (avgTruncSetFn f k) (fun _ ↦ 1) k (fun _ ↦ Finset.univ) :=
      Nat.zero_lt_one.trans h1_lt
    have hcard1 : (drgSeq (avgTruncSetFn f k) (fun _ ↦ 1) k (fun _ ↦ Finset.univ) 1).card = 1 :=
      card_drgSeq_of_le_drgSteps h0_lt
    have hne1 : (drgSeq (avgTruncSetFn f k) (fun _ ↦ 1) k (fun _ ↦ Finset.univ) 1).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨hlt_k, _⟩ := lt_drgSteps_iff.mp h1_lt
    have hge_k : k ≤ avgTruncSetFn f k
        (drgSeq (avgTruncSetFn f k) (fun _ ↦ 1) k (fun _ ↦ Finset.univ) 1) := by
      rw [k_le_avgTruncSetFn_iff hn]
      intro _; dsimp only [f]; split_ifs with h <;> [exact hk; exact absurd hne1 h]
    exact hlt_k.not_ge hge_k
  refine ⟨hn, f, 1, hf, hf_int, by decide, by decide, fun α hα ↦ ?_⟩
  dsimp only
  set feas : ℝ → Bool := fun k ↦
    @decide (((drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k).card : ℝ) ≤ α * ((1 : ℕ) : ℝ))
      (Classical.dec _)
  have hfeas_true : ∀ k : ℝ, k ≤ 2 → feas k = true := fun k hk ↦ by
    dsimp only [feas]
    rw [decide_eq_true_eq]
    have hc := hcard_le_one k hk
    have hc_real : ((drgDetRun (avgTruncSetFn f k) (fun _ ↦ 1) k).card : ℝ) ≤ 1 := by
      exact_mod_cast hc
    push_cast
    linarith
  have hinv : ∀ t : ℕ, 0 ≤ (rawSubBisectIter feas 0 2 t).1 ∧
      (rawSubBisectIter feas 0 2 t).1 ≤ 1 ∧ (rawSubBisectIter feas 0 2 t).2 = 2 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      obtain ⟨hlo0, hlo1, hhi2⟩ := ih
      rw [rawSubBisectIter_succ]
      dsimp only
      have hk_le2 : ((rawSubBisectIter feas 0 2 t).2 - (rawSubBisectIter feas 0 2 t).1) / 2 ≤ 2 :=
        by linarith
      rw [hfeas_true _ hk_le2]
      simp only [↓reduceIte]
      exact ⟨by linarith, by linarith, hhi2⟩
  intro t
  rw [hM₀]
  obtain ⟨_, hlo1, hhi2⟩ := hinv t
  linarith

/-- **Counterexample (impossibility of strict inequality `>` above the constrained optimum)**: on
`Fin 2` with `n = 2` `[0, 1]`-valued integer polymatroid objectives and cardinality bound
`K = 1 < 2`, `robustCardOpt hn f 1 = 1 = worstCaseObj hn f Finset.univ`, so **no** subset
`S_hat : Finset (Fin 2)` can satisfy `robustCardOpt hn f 1 < worstCaseObj hn f S_hat`. -/
theorem exists_counterexample_ssa_strict_inequality :
    ∃ (hn : 0 < 2) (f : Fin 2 → Finset (Fin 2) → ℝ) (K : ℕ),
      (∀ i, IsPolymatroidFn (f i)) ∧
      (∀ i S, ∃ z : ℤ, f i S = z) ∧
      (∀ i, f i Finset.univ = 1) ∧
      0 < K ∧ K < Fintype.card (Fin 2) ∧
      robustCardOpt hn f K = 1 ∧
      ∀ S_hat : Finset (Fin 2), ¬ (robustCardOpt hn f K < worstCaseObj hn f S_hat) := by
  have hn : 0 < 2 := by decide
  let f : Fin 2 → Finset (Fin 2) → ℝ := fun _ S ↦ if S.Nonempty then 1 else 0
  have hf : ∀ i, IsPolymatroidFn (f i) := fun _ ↦ isPolymatroidFn_const_nonempty zero_le_one
  have hf_int : ∀ i S, ∃ z : ℤ, f i S = z := fun _ S ↦ by
    dsimp only [f]; split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
  have hfuniv : ∀ i, f i Finset.univ = 1 := fun _ ↦ by simp [f]
  have hopt : robustCardOpt hn f 1 = 1 := by
    refine le_antisymm ?_ ?_
    · exact (robustCardOpt_le_worstCaseObj_univ hn (fun i ↦ (hf i).monotone) 1).trans
        ((worstCaseObj_le hn f Finset.univ 0).trans_eq (hfuniv 0))
    · have h0 : worstCaseObj hn f {0} = 1 := le_antisymm
        ((worstCaseObj_le hn f {0} 0).trans_eq (by simp [f]))
        (le_worstCaseObj_iff.mpr fun _ ↦ by simp [f])
      exact h0.symm.trans_le (worstCaseObj_le_robustCardOpt hn f (S := {0}) (by decide))
  refine ⟨hn, f, 1, hf, hf_int, hfuniv, by decide, by decide, hopt, fun S_hat ↦ not_lt.mpr ?_⟩
  rw [hopt]
  exact (worstCaseObj_le hn f S_hat 0).trans
    (((hf 0).monotone (Finset.subset_univ S_hat)).trans_eq (hfuniv 0))

private lemma drgDetSeq_succ_eq_insert_of_strict_max {E : Type*} [Fintype E] [DecidableEq E]
    [Nonempty E] {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {t : ℕ} {j_star : E}
    (ht : t < drgDetSteps f c A)
    (hj_not : j_star ∉ drgSeq f c A (fun _ ↦ Finset.univ) t)
    (hstrict : ∀ j ∉ drgSeq f c A (fun _ ↦ Finset.univ) t, j ≠ j_star →
      marginalReturn f j (drgSeq f c A (fun _ ↦ Finset.univ) t) / c j <
        marginalReturn f j_star (drgSeq f c A (fun _ ↦ Finset.univ) t) / c j_star) :
    drgSeq f c A (fun _ ↦ Finset.univ) (t + 1) =
      insert j_star (drgSeq f c A (fun _ ↦ Finset.univ) t) := by
  let R1 : ℕ → Finset E := fun _ ↦ Finset.univ
  have hlt : t < drgSteps f c A R1 := drgDetSteps_def f c A ▸ ht
  obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp hlt
  rw [drgSeq_succ_of_lt_drgSteps hlt]
  suffices hch : drgChoice f c A R1 t = j_star by rw [hch]
  by_contra hne
  have hnot_ch : drgChoice f c A R1 t ∉ drgSeq f c A R1 t := drgChoice_notMem_of_lt_drgSteps hlt
  have hlt_rat := hstrict (drgChoice f c A R1 t) hnot_ch hne
  have hge_rat : marginalReturn f j_star (drgSeq f c A R1 t) / c j_star ≤
      marginalReturn f (drgChoice f c A R1 t) (drgSeq f c A R1 t) / c (drgChoice f c A R1 t) := by
    rw [drgChoice_eq_drgPick f c A R1 t hrem]
    exact le_drgPick_ratio f c Finset.univ _ hrem
      (by rw [drgPool_univ_left]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_not⟩)
  exact hlt_rat.not_ge hge_rat

private noncomputable def unscaledCeWeights : Fin 10 → Fin 3 → ℝ :=
  fun i ↦ if i.val = 0 then ![1, 2, 1] else ![2, 2, 1]

private noncomputable def unscaledCeObj (i : Fin 10) (S : Finset (Fin 3)) : ℝ :=
  ∑ j ∈ S, unscaledCeWeights i j

private lemma unscaledCe_avg_vals :
    let g := avgTruncSetFn unscaledCeObj 2
    (∀ i, IsPolymatroidFn (unscaledCeObj i)) ∧
    g ∅ = 0 ∧ g {0} = 19 / 10 ∧ g {1} = 2 ∧ g {2} = 1 ∧ g {0, 1} = 2 ∧ g {0, 2} = 2 := by
  have hw_pos : ∀ (i : Fin 10) (j : Fin 3), 0 ≤ unscaledCeWeights i j := fun i j ↦ by
    dsimp only [unscaledCeWeights]; split_ifs <;> (fin_cases j <;> norm_num)
  have hf : ∀ i, IsPolymatroidFn (unscaledCeObj i) := fun i ↦ isPolymatroidFn_finsetSum (hw_pos i)
  have hsum_split : ∀ p : Fin 10 → ℝ, (∀ i : Fin 10, i ≠ 0 → p i = p 1) →
      ∑ i : Fin 10, p i = p 0 + 9 * p 1 := fun p hp ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 10))]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Fin 10), p i =
        ∑ _i ∈ Finset.univ.erase (0 : Fin 10), p 1 :=
      Finset.sum_congr rfl fun i hi ↦ hp i (Finset.ne_of_mem_erase hi)
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    norm_num
  refine ⟨hf, avgTruncSetFn_empty (fun i ↦ (hf i).map_empty) (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [avgTruncSetFn_apply, hsum_split _ fun i hi ↦ by simp [unscaledCeObj, unscaledCeWeights, hi]]
    norm_num [unscaledCeObj, unscaledCeWeights]
  · rw [avgTruncSetFn_apply, hsum_split _ fun i hi ↦ by simp [unscaledCeObj, unscaledCeWeights, hi]]
    norm_num [unscaledCeObj, unscaledCeWeights]
  · rw [avgTruncSetFn_apply, hsum_split _ fun i hi ↦ by simp [unscaledCeObj, unscaledCeWeights, hi]]
    norm_num [unscaledCeObj, unscaledCeWeights]
  · rw [avgTruncSetFn_apply, hsum_split _ fun i hi ↦ by
      simp [unscaledCeObj, unscaledCeWeights, hi, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]]
    simp only [unscaledCeObj, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), unscaledCeWeights]
    norm_num
  · rw [avgTruncSetFn_apply, hsum_split _ fun i hi ↦ by
      simp [unscaledCeObj, unscaledCeWeights, hi, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]]
    simp only [unscaledCeObj, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), unscaledCeWeights]
    norm_num

/-- **Counterexample (unscaled multi-objective `m = min_{j, i} f^i_j(N \ {j})`)**: on `Fin 3` with
`n = 10` integer-valued additive polymatroid objectives `f`, positive costs `c = ![9/10, 1, 19/20]`,
and threshold `k = 2`, the singleton maximum is `M = maxObjSingletonVal hn f = 2` and every
individual objective satisfies `marginalReturn (f i) j (Finset.univ \ {j}) ≥ 1` (with equality at
`(0, 0)`, so `m_unscaled = 1`), yet `drgDetRun (avgTruncSetFn f 2) c 2 = {0, 2}` has cost `37 / 20`
against optimal `{1}` of cost `1`, violating `1 + log (M / m_unscaled) = 1 + log 2 < 9 / 5`
because `9` of the `10` objectives saturate at step `0` and shrink the step-`1` marginal return of
`avgTruncSetFn f 2` to `1 / 10`. -/
theorem exists_counterexample_wssa_unscaled_min_gain :
    ∃ (hn : 0 < 10) (f : Fin 10 → Finset (Fin 3) → ℝ) (c : Fin 3 → ℝ)
      (S_opt : Finset (Fin 3)),
      (∀ i, IsPolymatroidFn (f i)) ∧
      (∀ j, 0 < c j) ∧
      2 ≤ worstCaseObj hn f S_opt ∧
      (∀ S, 2 ≤ worstCaseObj hn f S → setCost c S_opt ≤ setCost c S) ∧
      maxObjSingletonVal hn f = 2 ∧
      (∀ (i : Fin 10) (j : Fin 3), 1 ≤ marginalReturn (f i) j (Finset.univ \ {j})) ∧
      marginalReturn (f 0) 0 (Finset.univ \ {0}) = 1 ∧
      ¬ (setCost c (drgDetRun (avgTruncSetFn f 2) c 2) / setCost c S_opt ≤
          1 + Real.log (maxObjSingletonVal hn f / 1)) := by
  have hn : 0 < 10 := by decide
  let c : Fin 3 → ℝ := ![9 / 10, 1, 19 / 20]
  have hw_bounds : ∀ (i : Fin 10) (j : Fin 3),
      1 ≤ unscaledCeWeights i j ∧ unscaledCeWeights i j ≤ 2 := fun i j ↦ by
    dsimp only [unscaledCeWeights]; split_ifs <;> (fin_cases j <;> norm_num)
  obtain ⟨hf, hg_empty, hg0, hg1, hg2, hg01, hg02⟩ := unscaledCe_avg_vals
  set g := avgTruncSetFn unscaledCeObj 2
  have hc : ∀ j, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hmrg_eq : ∀ (i : Fin 10) (j : Fin 3),
      marginalReturn (unscaledCeObj i) j (Finset.univ \ {j}) = unscaledCeWeights i j :=
    fun i j ↦ marginalReturn_finsetSum_of_notMem (unscaledCeWeights i) (by simp)
  have hM : maxObjSingletonVal hn unscaledCeObj = 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxObjSingletonVal_def]
      exact Finset.sup'_le _ _ fun i _ ↦ maxSingletonVal_le fun j ↦ by
        simpa [unscaledCeObj] using (hw_bounds i j).2
    · have hf01 : unscaledCeObj 0 {1} = 2 := by simp [unscaledCeObj, unscaledCeWeights]
      exact hf01.symm.trans_le (singleton_le_maxObjSingletonVal hn unscaledCeObj 0 1)
  have hopt_feas : 2 ≤ worstCaseObj hn unscaledCeObj {1} :=
    le_worstCaseObj_iff.mpr fun i ↦ by
      dsimp only [unscaledCeObj, unscaledCeWeights]; split_ifs <;> simp
  have hopt_min : ∀ S : Finset (Fin 3),
      2 ≤ worstCaseObj hn unscaledCeObj S → setCost c {1} ≤ setCost c S :=
    fun S hS ↦ by
      have hf0S : 2 ≤ unscaledCeObj 0 S := (le_worstCaseObj_iff.mp hS) 0
      by_cases h1 : (1 : Fin 3) ∈ S
      · exact setCost_mono (fun j ↦ (hc j).le) (Finset.singleton_subset_iff.mpr h1)
      · have hsub02 : S ⊆ {0, 2} := fun x hx ↦ by
          fin_cases x <;> dsimp only at hx ⊢
          · simp
          · exact absurd hx h1
          · simp
        rcases eq_or_ssubset_of_subset hsub02 with rfl | hssub
        · rw [setCost_singleton, setCost_def, Finset.sum_pair (by decide)]; norm_num [c]
        · have hcard : S.card < 2 :=
            (Finset.card_lt_card hssub).trans_eq (by decide : ({0, 2} : Finset (Fin 3)).card = 2)
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_pred_of_lt hcard) with hc0 | hc1
          · rw [Finset.card_eq_zero.mp hc0, (hf 0).map_empty] at hf0S; norm_num at hf0S
          · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc1
            have hx_not1 : x ≠ 1 := fun h ↦ h1 (by simp [h])
            have hfx : unscaledCeObj 0 {x} = 1 := by
              fin_cases x <;> [norm_num [unscaledCeObj, unscaledCeWeights];
                exact absurd rfl hx_not1; norm_num [unscaledCeObj, unscaledCeWeights]]
            linarith
  let R1 : ℕ → Finset (Fin 3) := fun _ ↦ Finset.univ
  have h0_lt : 0 < drgDetSteps g c 2 := by
    rw [drgDetSteps_def, lt_drgSteps_iff, drgSeq_zero, hg_empty]
    exact ⟨by norm_num, ⟨0, by simp⟩⟩
  have hS1 : drgSeq g c 2 R1 1 = {0} := by
    have hstep := drgDetSeq_succ_eq_insert_of_strict_max (j_star := 0) h0_lt (by simp)
      fun j _ hj ↦ by
        fin_cases j
        · contradiction
        · simp [marginalReturn_def, hg_empty, hg0, hg1, c]; norm_num
        · simp [marginalReturn_def, hg_empty, hg0, hg2, c]; norm_num
    simpa [R1] using hstep
  have h1_lt : 1 < drgDetSteps g c 2 := by
    rw [drgDetSteps_def, lt_drgSteps_iff]
    change g (drgSeq g c 2 R1 1) < 2 ∧ _
    rw [hS1, hg0]; exact ⟨by norm_num, ⟨1, by decide⟩⟩
  have hS2 : drgSeq g c 2 R1 2 = {0, 2} := by
    have hstep := drgDetSeq_succ_eq_insert_of_strict_max (j_star := 2) h1_lt
      (by change (2 : Fin 3) ∉ drgSeq g c 2 R1 1; rw [hS1]; decide) fun j hj_not hj_ne ↦ by
        change j ∉ drgSeq g c 2 R1 1 at hj_not; rw [hS1] at hj_not
        change marginalReturn g j (drgSeq g c 2 R1 1) / c j <
          marginalReturn g 2 (drgSeq g c 2 R1 1) / c 2
        rw [hS1]
        fin_cases j
        · exact absurd (Finset.mem_singleton_self 0) hj_not
        · have h10 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
          have h20 : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
          have h1eq : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
          rw [marginalReturn_def, marginalReturn_def, h1eq, h10, h20, hg01, hg02, hg0]
          norm_num [c]
        · contradiction
    rw [show drgSeq g c 2 R1 2 = drgSeq g c 2 R1 (1 + 1) from rfl, hstep, hS1]
    decide
  have hsteps2 : drgDetSteps g c 2 = 2 := by
    refine le_antisymm ?_ h1_lt
    by_contra! hgt
    have h2_lt : 2 < drgSteps g c 2 R1 := drgDetSteps_def g c 2 ▸ hgt
    obtain ⟨hgS2, _⟩ := lt_drgSteps_iff.mp h2_lt
    rw [hS2, hg02] at hgS2; norm_num at hgS2
  have hrun : drgDetRun g c 2 = {0, 2} := by
    rw [drgDetRun_def, drgRun_eq_drgSeq_drgSteps, ← drgDetSteps_def, hsteps2, hS2]
  have hlog2 : Real.log 2 < 4 / 5 := by
    have he15 : (6 / 5 : ℝ) < Real.exp (1 / 5) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 5 : ℝ) ≠ 0)]
    have hexp45 : (2 : ℝ) < Real.exp (4 / 5) := by
      calc (2 : ℝ) < (6 / 5 : ℝ) ^ 4 := by norm_num
        _ < Real.exp (1 / 5) ^ 4 := pow_lt_pow_left₀ he15 (by norm_num) (by omega)
        _ = Real.exp (4 / 5) := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_log (by norm_num) hexp45).trans_eq (Real.log_exp (4 / 5))
  refine ⟨hn, unscaledCeObj, c, {1}, hf, hc, hopt_feas, hopt_min, hM,
    fun i j ↦ by rw [hmrg_eq]; exact (hw_bounds i j).1,
    by rw [hmrg_eq]; norm_num [unscaledCeWeights], not_le_of_gt ?_⟩
  rw [hM, div_one, hrun, setCost_singleton, setCost_def, Finset.sum_pair (by decide)]
  norm_num [c]
  linarith

end Counterexamples

end Papers.arxiv_2404_03740

end
