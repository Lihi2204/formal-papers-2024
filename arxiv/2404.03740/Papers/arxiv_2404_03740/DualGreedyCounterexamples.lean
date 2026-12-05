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

public import Papers.arxiv_2404_03740.DeterministicSetCover
public import Papers.arxiv_2404_03740.MartingaleConcentration

/-!
# Sharpness Counterexamples for Dual Randomized Greedy

Formalizes finite-carrier sharpness counterexamples on genuine polymatroid objectives demonstrating
the role of threshold truncation when `0 < A < f Finset.univ`, minimizing positive marginal returns
across all active steps, dividing `maxSingletonVal f` by a positive marginal-gain lower bound for
real-valued polymatroids, and conditional step-efficiency drift with bounded variance caps.

## Main declarations

* `Papers.arxiv_2404_03740.isPolymatroidFn_weightedCoverage`
* `Papers.arxiv_2404_03740.exists_counterexample_drg_untruncated`,
  `Papers.arxiv_2404_03740.exists_counterexample_drg_last_step_min_gain`,
  `Papers.arxiv_2404_03740.exists_counterexample_lemma_gpc_real`,
  `Papers.arxiv_2404_03740.exists_counterexample_drg_martingale_assumption`

## Source correspondence

Documents compiled-source discrepancies in `\label{alg:dg}` (`main.tex:515–532`),
`\label{eq:dg-bound}` (`main.tex:551–554`), `\label{thm:dual}` (`main.tex:562–574`), and
`\label{lemma:gpc}` (`main.tex:774–780`) of `main.tex`
(`arXiv:2404.03740v2`).

## Formalization Notes

* When `0 < A < f Finset.univ` with nonuniform costs, scoring untruncated `f` in `\label{alg:dg}`
  can select an expensive high-excess element (`exists_counterexample_drg_untruncated`).
* Defining `m` solely at step `L - 1` in `\label{eq:dg-bound}` omits smaller positive gains at
  earlier steps (`exists_counterexample_drg_last_step_min_gain`).
* Real-valued polymatroid functions in `\label{lemma:gpc}` can violate the unscaled bound
  `1 + log (maxSingletonVal f)` without a positive marginal-gain denominator
  (`exists_counterexample_lemma_gpc_real`).
* Under `\label{ass:mar}` and random stopped variance `setCostSq c S_drg`, `\label{thm:dual}`
  fails on a `32`-sensor coverage instance (`exists_counterexample_drg_martingale_assumption`).
-/

public section

namespace Papers.arxiv_2404_03740

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

section Counterexamples

/-- Nonnegative-weight finite set coverage `S ↦ ∑_{p ∈ S.biUnion cov} u p` is a polymatroid
function (`IsPolymatroidFn`). -/
theorem isPolymatroidFn_weightedCoverage {E P : Type*} [DecidableEq E] [DecidableEq P]
    (cov : E → Finset P) {u : P → ℝ} (hu : ∀ p, 0 ≤ u p) :
    IsPolymatroidFn (fun S : Finset E ↦ ∑ p ∈ S.biUnion cov, u p) := by
  refine ⟨by simp, fun A B hAB ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.biUnion_subset_biUnion_of_subset_left cov hAB) (fun p _ _ ↦ hu p), ?_⟩
  rw [isSubmodular_iff_marginalReturn_antitone]
  intro A B hAB e _
  simp only [marginalReturn_def, Finset.biUnion_insert]
  have hdiff : ∀ X : Finset P, ∑ p ∈ cov e ∪ X, u p - ∑ p ∈ X, u p = ∑ p ∈ cov e \ X, u p :=
    fun X ↦ by rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union Finset.sdiff_disjoint,
      add_sub_cancel_right]
  rw [hdiff, hdiff]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.biUnion_subset_biUnion_of_subset_left cov hAB)) fun p _ _ ↦ hu p

private lemma drgDetSeq_succ_of_strict_max {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    {f : Finset E → ℝ} {c : E → ℝ} {A : ℝ} {t : ℕ} {j_star : E}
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

/-- **Counterexample (untruncated `A < f Finset.univ`)**: on `Fin 2` with additive polymatroid
objective `f S = ∑_{j ∈ S} (if j = 0 then 100 else 1)`, costs `c = ![50, 1]`, and threshold
`A = 1`, running deterministic Greedy on untruncated `f` selects `{0}` of cost `50` instead of
optimal `{1}` of cost `1`, violating `1 + log (M / m) = 1 + log 100 < 50`. -/
theorem exists_counterexample_drg_untruncated :
    ∃ (f : Finset (Fin 2) → ℝ) (c : Fin 2 → ℝ) (A : ℝ) (S_opt : Finset (Fin 2)),
      IsPolymatroidFn f ∧ (∀ j, 0 < c j) ∧ 0 < A ∧ A < f Finset.univ ∧ A ≤ f S_opt ∧
      (∀ S, A ≤ f S → setCost c S_opt ≤ setCost c S) ∧
      ¬ (setCost c (drgDetRun f c A) / setCost c S_opt ≤
          1 + Real.log (maxSingletonVal f / drgDetMinPosGain f c A)) := by
  let w : Fin 2 → ℝ := fun j ↦ if j = 0 then 100 else 1
  let f : Finset (Fin 2) → ℝ := fun S ↦ ∑ j ∈ S, w j
  let c : Fin 2 → ℝ := fun j ↦ if j = 0 then 50 else 1
  have hf : IsPolymatroidFn f := isPolymatroidFn_finsetSum fun j ↦ by fin_cases j <;> norm_num [w]
  have hc : ∀ j, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have h0_lt : 0 < drgDetSteps f c 1 := by
    rw [drgDetSteps_def, lt_drgSteps_iff]
    exact ⟨by simp [f], ⟨0, by simp⟩⟩
  have hS1 : drgSeq f c 1 (fun _ ↦ Finset.univ) 1 = {0} := by
    have hstep := drgDetSeq_succ_of_strict_max (j_star := 0) h0_lt (by simp) fun j _ hj ↦ by
      fin_cases j
      · contradiction
      · simp [f, w, c, marginalReturn_def]; norm_num
    simpa using hstep
  have hsteps1 : drgDetSteps f c 1 = 1 := by
    refine le_antisymm ?_ h0_lt
    by_contra! hgt
    have h1_lt : 1 < drgSteps f c 1 (fun _ ↦ Finset.univ) := drgDetSteps_def f c 1 ▸ hgt
    obtain ⟨hf1, _⟩ := lt_drgSteps_iff.mp h1_lt
    rw [hS1] at hf1; norm_num [f, w] at hf1
  have hrun : drgDetRun f c 1 = {0} := by
    rw [drgDetRun_def, drgRun_eq_drgSeq_drgSteps, ← drgDetSteps_def, hsteps1, hS1]
  have hM : maxSingletonVal f ≤ 100 := maxSingletonVal_le fun j ↦ by fin_cases j <;> norm_num [f, w]
  have hm : (1 : ℝ) ≤ drgDetMinPosGain f c 1 := by
    rw [drgDetMinPosGain_def]
    refine le_drgMinPosGain (IsWeakSubmodular.of_isPolymatroidFn hf)
      (by norm_num [f, w, Fin.sum_univ_two])
      (drgDetSteps_def f c 1 ▸ h0_lt) fun t ht j hpos ↦ ?_
    have ht0 : t = 0 := by rw [← drgDetSteps_def, hsteps1] at ht; omega
    subst ht0; fin_cases j <;> norm_num [f, w, marginalReturn_def]
  have hlog100 : Real.log 100 < 7 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp7 : (100 : ℝ) < Real.exp 7 := by
      calc (100 : ℝ) < 2 ^ 7 := by norm_num
        _ < Real.exp 1 ^ 7 := pow_lt_pow_left₀ he1 (by norm_num) (by omega)
        _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_log (by norm_num) hexp7).trans_eq (Real.log_exp 7)
  have hdiv_le : maxSingletonVal f / drgDetMinPosGain f c 1 ≤ 100 := by
    have hm_pos := drgDetMinPosGain_pos f c 1
    exact (div_le_div_of_nonneg_right hM hm_pos.le).trans
      ((div_le_iff₀ hm_pos).mpr (by linarith))
  have hM_pos : 0 < maxSingletonVal f :=
    (show (0 : ℝ) < f {0} by norm_num [f, w]).trans_le (singleton_le_maxSingletonVal f 0)
  have hlog_le : Real.log (maxSingletonVal f / drgDetMinPosGain f c 1) ≤ Real.log 100 :=
    Real.log_le_log (div_pos hM_pos (drgDetMinPosGain_pos f c 1)) hdiv_le
  refine ⟨f, c, 1, {1}, hf, hc, zero_lt_one, by norm_num [f, w, Fin.sum_univ_two],
    by norm_num [f, w], fun S hS ↦ ?_, not_le_of_gt ?_⟩
  · have hSne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with rfl | hne; · norm_num [f] at hS
      exact hne
    obtain ⟨x, hx⟩ := hSne
    calc setCost c {1} = 1 := by simp [c]
      _ ≤ c x := by fin_cases x <;> norm_num [c]
      _ = setCost c {x} := (setCost_singleton c x).symm
      _ ≤ setCost c S := setCost_mono (fun j ↦ (hc j).le) (Finset.singleton_subset_iff.mpr hx)
  · rw [hrun, setCost_singleton, setCost_singleton, show c 0 / c 1 = 50 by norm_num [c]]; linarith

/-- **Counterexample (last-step-only minimum marginal gain `m_last`)**: on `Fin 3` with weighted
coverage polymatroid objective `f` (`A = f Finset.univ = 200`) and costs
`c = ![98 / 100, 1, 200]`, deterministic Greedy selects `{0, 1, 2}` in `L = 3` steps with cost
`201.98 > 201 = setCost c {1, 2}`, whereas at step `L - 1 = 2` the sole remaining element `2` has
marginal return `100 = M`, making `1 + log (M / m_last) = 1 < 201.98 / 201`. -/
theorem exists_counterexample_drg_last_step_min_gain :
    ∃ (f : Finset (Fin 3) → ℝ) (c : Fin 3 → ℝ) (S_opt : Finset (Fin 3))
      (hrem_last : (Finset.univ \ drgSeq f c (f Finset.univ) (fun _ ↦ Finset.univ)
        (drgDetSteps f c (f Finset.univ) - 1)).Nonempty),
      IsPolymatroidFn f ∧ (∀ j, 0 < c j) ∧ 0 < f Finset.univ ∧ f Finset.univ ≤ f S_opt ∧
      (∀ S, f Finset.univ ≤ f S → setCost c S_opt ≤ setCost c S) ∧
      let m_last := (Finset.univ \ drgSeq f c (f Finset.univ) (fun _ ↦ Finset.univ)
        (drgDetSteps f c (f Finset.univ) - 1)).inf' hrem_last
        (fun j ↦ marginalReturn f j (drgSeq f c (f Finset.univ) (fun _ ↦ Finset.univ)
          (drgDetSteps f c (f Finset.univ) - 1)))
      0 < m_last ∧
      ¬ (setCost c (drgDetRun f c (f Finset.univ)) / setCost c S_opt ≤
          1 + Real.log (maxSingletonVal f / m_last)) := by
  let cov : Fin 3 → Finset (Fin 3) := ![{0}, {0, 1}, {2}]
  let u : Fin 3 → ℝ := ![99, 1, 100]
  let f : Finset (Fin 3) → ℝ := fun S ↦ ∑ p ∈ S.biUnion cov, u p
  let c : Fin 3 → ℝ := ![98 / 100, 1, 200]
  have hf : IsPolymatroidFn f :=
    isPolymatroidFn_weightedCoverage cov fun p ↦ by fin_cases p <;> norm_num [u]
  have hc : ∀ j, 0 < c j := fun j ↦ by fin_cases j <;> norm_num [c]
  have hfuniv : f Finset.univ = 200 := by
    rw [show f Finset.univ = ∑ p ∈ (Finset.univ : Finset (Fin 3)).biUnion cov, u p from rfl,
      show (Finset.univ : Finset (Fin 3)).biUnion cov = Finset.univ by decide, Fin.sum_univ_three]
    norm_num [u]
  have hf0 : f {0} = 99 := by
    simp [f, show ({0} : Finset (Fin 3)).biUnion cov = {0} by decide, u]
  have hf1 : f {1} = 100 := by
    rw [show f {1} = ∑ p ∈ ({1} : Finset (Fin 3)).biUnion cov, u p from rfl,
      show ({1} : Finset (Fin 3)).biUnion cov = {0, 1} by decide]
    norm_num [u]
  have hf2 : f {2} = 100 := by
    simp [f, show ({2} : Finset (Fin 3)).biUnion cov = {2} by decide, u]
  have hf01 : f {0, 1} = 100 := by
    rw [show f {0, 1} = ∑ p ∈ ({0, 1} : Finset (Fin 3)).biUnion cov, u p from rfl,
      show ({0, 1} : Finset (Fin 3)).biUnion cov = {0, 1} by decide]
    norm_num [u]
  have hf02 : f {0, 2} = 199 := by
    rw [show f {0, 2} = ∑ p ∈ ({0, 2} : Finset (Fin 3)).biUnion cov, u p from rfl,
      show ({0, 2} : Finset (Fin 3)).biUnion cov = {0, 2} by decide]
    norm_num [u]
  have hf12 : f {1, 2} = 200 := by
    rw [show f {1, 2} = ∑ p ∈ ({1, 2} : Finset (Fin 3)).biUnion cov, u p from rfl,
      show ({1, 2} : Finset (Fin 3)).biUnion cov = Finset.univ by decide, Fin.sum_univ_three]
    norm_num [u]
  let R1 : ℕ → Finset (Fin 3) := fun _ ↦ Finset.univ
  have h0_lt : 0 < drgDetSteps f c (f Finset.univ) := by
    rw [drgDetSteps_def, lt_drgSteps_iff, hfuniv]; exact ⟨by simp [hf.map_empty], ⟨0, by simp⟩⟩
  have hS1 : drgSeq f c (f Finset.univ) R1 1 = {0} := by
    have hstep := drgDetSeq_succ_of_strict_max (j_star := 0) h0_lt (by simp) fun j _ hj ↦ by
      fin_cases j
      · contradiction
      · simp [marginalReturn_def, hf.map_empty, hf0, hf1, c]; norm_num
      · simp [marginalReturn_def, hf.map_empty, hf0, hf2, c]; norm_num
    simpa [R1] using hstep
  have h1_lt : 1 < drgDetSteps f c (f Finset.univ) := by
    rw [drgDetSteps_def, lt_drgSteps_iff]; change f (drgSeq f c _ R1 1) < _ ∧ _
    rw [hS1, hf0, hfuniv]; exact ⟨by norm_num, ⟨1, by decide⟩⟩
  have hS2 : drgSeq f c (f Finset.univ) R1 2 = {0, 1} := by
    have hstep := drgDetSeq_succ_of_strict_max (j_star := 1) h1_lt
      (by change (1 : Fin 3) ∉ drgSeq f c _ R1 1; rw [hS1]; decide) fun j hj_not hj_ne ↦ by
      change j ∉ drgSeq f c _ R1 1 at hj_not; rw [hS1] at hj_not
      change marginalReturn f j (drgSeq f c _ R1 1) / c j <
        marginalReturn f 1 (drgSeq f c _ R1 1) / c 1
      rw [hS1]
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj_not
      · contradiction
      · have h10 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
        have h20 : insert (2 : Fin 3) ({0} : Finset (Fin 3)) = {0, 2} := by decide
        have h2eq : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [marginalReturn_def, marginalReturn_def, h2eq, h10, h20, hf01, hf02, hf0]; norm_num [c]
    rw [show drgSeq f c (f Finset.univ) R1 2 = drgSeq f c (f Finset.univ) R1 (1 + 1) from rfl,
      hstep, hS1]
    decide
  have h2_lt : 2 < drgDetSteps f c (f Finset.univ) := by
    rw [drgDetSteps_def, lt_drgSteps_iff]; change f (drgSeq f c _ R1 2) < _ ∧ _
    rw [hS2, hf01, hfuniv]; exact ⟨by norm_num, ⟨2, by decide⟩⟩
  have hsteps3 : drgDetSteps f c (f Finset.univ) = 3 :=
    le_antisymm (by simpa [drgDetSteps_def] using drgSteps_le_card f c (f Finset.univ) R1) h2_lt
  have hrun : drgDetRun f c (f Finset.univ) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [card_drgDetRun, hsteps3]; rfl)
  have hrem_last : (Finset.univ \ drgSeq f c (f Finset.univ) R1
      (drgDetSteps f c (f Finset.univ) - 1)).Nonempty := by
    rw [hsteps3, show 3 - 1 = 2 from rfl, hS2]; exact ⟨2, by decide⟩
  have hM : maxSingletonVal f = 100 := le_antisymm
    (maxSingletonVal_le fun j ↦ by
      fin_cases j
      · exact (hf0.trans_le (by norm_num) : f {0} ≤ 100)
      · exact (hf1.trans_le (by norm_num) : f {1} ≤ 100)
      · exact (hf2.trans_le (by norm_num) : f {2} ≤ 100))
    (by simpa [hf1] using singleton_le_maxSingletonVal f 1)
  refine ⟨f, c, {1, 2}, hrem_last, hf, hc, by linarith [hfuniv], by linarith [hfuniv, hf12],
    fun S hS ↦ ?_, ?_⟩
  · have hsub : ({1, 2} : Finset (Fin 3)) ⊆ S := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · by_contra h1
        have hs02 : S ⊆ {0, 2} := fun y hy ↦ by
          fin_cases y <;> dsimp only at hy ⊢; · simp
          · exact absurd hy h1
          · simp
        linarith [hf.monotone hs02, hf02, hfuniv]
      · rw [Finset.mem_singleton] at hx2; subst hx2
        by_contra h2
        have hs01 : S ⊆ {0, 1} := fun y hy ↦ by
          fin_cases y <;> dsimp only at hy ⊢; · simp
          · simp
          · exact absurd hy h2
        linarith [hf.monotone hs01, hf01, hfuniv]
    exact setCost_mono (fun j ↦ (hc j).le) hsub
  · dsimp only
    have hm_eq : (Finset.univ \ drgSeq f c (f Finset.univ) R1
        (drgDetSteps f c (f Finset.univ) - 1)).inf' hrem_last
        (fun j ↦ marginalReturn f j (drgSeq f c (f Finset.univ) R1
          (drgDetSteps f c (f Finset.univ) - 1))) = 100 := by
      have hsdiff : Finset.univ \ drgSeq f c (f Finset.univ) R1
          (drgDetSteps f c (f Finset.univ) - 1) = {2} := by
        rw [hsteps3, show 3 - 1 = 2 from rfl, hS2]; decide
      simp only [hsdiff, Finset.inf'_singleton]
      rw [hsteps3, show 3 - 1 = 2 from rfl, hS2, marginalReturn_def,
        show insert (2 : Fin 3) ({0, 1} : Finset (Fin 3)) = Finset.univ by decide, hfuniv, hf01]
      norm_num
    rw [hm_eq, hM, hrun]
    refine ⟨by norm_num, not_le_of_gt ?_⟩
    have hc_univ : setCost c Finset.univ = 20198 / 100 := by
      rw [setCost_def, Fin.sum_univ_three]; norm_num [c]
    have hc_opt : setCost c ({1, 2} : Finset (Fin 3)) = 201 := by
      rw [setCost_def, Finset.sum_pair (by decide)]; norm_num [c]
    rw [hc_univ, hc_opt, div_self (by norm_num), Real.log_one, add_zero]
    norm_num

/-- **Counterexample (real-valued unit-cost Greedy without minimum positive gain denominator)**:
on `Fin 3` with `[0, 1]`-valued coverage polymatroid objective `f` (`f Finset.univ = 1`,
`maxSingletonVal f = 2 / 3`), optimal `{1, 2}` has cardinality `2` whereas unit-cost Greedy selects
all `3` elements, so `3 / 2 > 1 > 1 + log (2 / 3) = 1 + log (maxSingletonVal f)`. -/
theorem exists_counterexample_lemma_gpc_real :
    ∃ (f : Finset (Fin 3) → ℝ) (k : ℝ) (S_opt : Finset (Fin 3)),
      IsPolymatroidFn f ∧ 0 < k ∧ k ≤ f Finset.univ ∧ k ≤ f S_opt ∧
      (∀ S, k ≤ f S → S_opt.card ≤ S.card) ∧
      ¬ (((drgDetRun f (fun _ ↦ 1) k).card : ℝ) / (S_opt.card : ℝ) ≤
          1 + Real.log (maxSingletonVal f)) := by
  let cov : Fin 3 → Finset (Fin 6) := ![{0, 1, 2, 3}, {0, 1, 4}, {2, 3, 5}]
  let f : Finset (Fin 3) → ℝ := fun S ↦ ∑ _p ∈ S.biUnion cov, (1 / 6 : ℝ)
  let c1 : Fin 3 → ℝ := fun _ ↦ 1
  have hf : IsPolymatroidFn f := isPolymatroidFn_weightedCoverage cov fun _ ↦ by norm_num
  have hf_card : ∀ S : Finset (Fin 3), f S = ((S.biUnion cov).card : ℝ) / 6 := fun S ↦ by
    simp [f, div_eq_mul_inv]
  have hf0 : f {0} = 2 / 3 := by
    rw [hf_card, show (({0} : Finset (Fin 3)).biUnion cov).card = 4 by decide]; norm_num
  have hf1 : f {1} = 1 / 2 := by
    rw [hf_card, show (({1} : Finset (Fin 3)).biUnion cov).card = 3 by decide]; norm_num
  have hf2 : f {2} = 1 / 2 := by
    rw [hf_card, show (({2} : Finset (Fin 3)).biUnion cov).card = 3 by decide]; norm_num
  have hfuniv : f Finset.univ = 1 := by
    rw [hf_card, show ((Finset.univ : Finset (Fin 3)).biUnion cov).card = 6 by decide]; norm_num
  have hf12 : f {1, 2} = 1 := by
    rw [hf_card, show (({1, 2} : Finset (Fin 3)).biUnion cov).card = 6 by decide]; norm_num
  have hM : maxSingletonVal f = 2 / 3 := le_antisymm
    (maxSingletonVal_le fun j ↦ by
      fin_cases j
      · exact (hf0.trans_le (by norm_num) : f {0} ≤ 2 / 3)
      · exact (hf1.trans_le (by norm_num) : f {1} ≤ 2 / 3)
      · exact (hf2.trans_le (by norm_num) : f {2} ≤ 2 / 3))
    (by simpa [hf0] using singleton_le_maxSingletonVal f 0)
  have h0_lt : 0 < drgDetSteps f c1 1 := by
    rw [drgDetSteps_def, lt_drgSteps_iff]; exact ⟨by simp [hf.map_empty], ⟨0, by simp⟩⟩
  have hS1 : drgSeq f c1 1 (fun _ ↦ Finset.univ) 1 = {0} := by
    have hstep := drgDetSeq_succ_of_strict_max (j_star := 0) h0_lt (by simp) fun j _ hj ↦ by
      fin_cases j
      · contradiction
      · simp [marginalReturn_def, hf.map_empty, hf0, hf1, c1]; norm_num
      · simp [marginalReturn_def, hf.map_empty, hf0, hf2, c1]; norm_num
    simpa using hstep
  have h1_lt : 1 < drgDetSteps f c1 1 := by
    rw [drgDetSteps_def, lt_drgSteps_iff, hS1, hf0]; exact ⟨by norm_num, ⟨1, by decide⟩⟩
  have h2_lt : 2 < drgDetSteps f c1 1 := by
    rw [drgDetSteps_def, lt_drgSteps_iff]
    have hS2_sub := drgSeq_succ_of_lt_drgSteps (drgDetSteps_def f c1 1 ▸ h1_lt)
    rw [hS1] at hS2_sub
    have hpair_le : ∀ j : Fin 3, f (insert j ({0} : Finset (Fin 3))) ≤ 5 / 6 := fun j ↦ by
      rw [hf_card]
      have hcard_le : ((insert j ({0} : Finset (Fin 3))).biUnion cov).card ≤ 5 := by
        fin_cases j <;> decide
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) (by norm_num)).trans_eq
        (by norm_num)
    have hfS2 : f (drgSeq f c1 1 (fun _ ↦ Finset.univ) 2) ≤ 5 / 6 := by
      rw [hS2_sub]; exact hpair_le _
    have hcard2 : (drgSeq f c1 1 (fun _ ↦ Finset.univ) 2).card = 2 :=
      card_drgSeq_of_le_drgSteps (Nat.succ_le_of_lt (drgDetSteps_def f c1 1 ▸ h1_lt))
    have hrem2 : (Finset.univ \ drgSeq f c1 1 (fun _ ↦ Finset.univ) 2).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset]
      intro hsub
      have h3 := Finset.card_le_card hsub
      rw [hcard2] at h3; norm_num at h3
    exact ⟨by linarith, hrem2⟩
  have hsteps3 : drgDetSteps f c1 1 = 3 :=
    le_antisymm (by simpa [drgDetSteps_def] using drgSteps_le_card f c1 1 (fun _ ↦ Finset.univ))
      h2_lt
  refine ⟨f, 1, {1, 2}, hf, zero_lt_one, by linarith, by linarith, fun S hS ↦ ?_, ?_⟩
  · by_contra! hlt
    have hcard_le : S.card ≤ 1 := by
      have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, hf.map_empty] at hS; linarith
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      linarith [singleton_le_maxSingletonVal f x, hM]
  · rw [card_drgDetRun, hsteps3, show ({1, 2} : Finset (Fin 3)).card = 2 by decide, hM]
    exact not_le_of_gt (by linarith [Real.log_neg (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)])

end Counterexamples

section MartingaleCounterexample


private noncomputable def cloneCov : Fin 32 → Finset (Fin 16) :=
  fun j ↦ {⟨j.val % 16, Nat.mod_lt _ (by omega)⟩}

private noncomputable def cloneObj (S : Finset (Fin 32)) : ℝ :=
  ∑ _p ∈ S.biUnion cloneCov, (1 : ℝ)

private noncomputable def cloneCost (j : Fin 32) : ℝ :=
  if j.val < 16 then 1 else 2

private def clonePool (t : ℕ) (b : Bool) : Finset (Fin 32) :=
  if ht : t < 16 then {if b then ⟨t, by omega⟩ else ⟨16 + t, by omega⟩} else Finset.univ

private lemma cloneObj_trajectory :
    IsPolymatroidFn cloneObj ∧ cloneObj Finset.univ = 16 ∧
    (∀ b : Bool, ∀ {k : ℕ}, k ≤ 16 →
      drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) k =
        Finset.univ.filter (fun j : Fin 32 ↦
          if b then j.val < k else 16 ≤ j.val ∧ j.val < 16 + k) ∧
      cloneObj (drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) k) = (k : ℝ)) ∧
    (∀ b : Bool, drgSteps cloneObj cloneCost 16 (fun t ↦ clonePool t b) = 16) ∧
    (∀ b : Bool, ∀ {t : ℕ}, t < 16 →
      drgStepEff cloneObj cloneCost 16 (fun s ↦ clonePool s b) t = if b then 1 else 1 / 2) := by
  have hf : IsPolymatroidFn cloneObj :=
    isPolymatroidFn_weightedCoverage cloneCov fun _ ↦ zero_le_one
  have hc : ∀ j, 0 < cloneCost j := fun j ↦ by simp only [cloneCost]; split_ifs <;> norm_num
  have hf_eq : ∀ S : Finset (Fin 32), cloneObj S = ((S.biUnion cloneCov).card : ℝ) :=
    fun S ↦ by simp [cloneObj]
  have hfuniv : cloneObj Finset.univ = 16 := by
    have hu : (Finset.univ : Finset (Fin 32)).biUnion cloneCov = Finset.univ := by
      ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cloneCov,
        Finset.mem_singleton, iff_true]
      exact ⟨⟨k.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt k.isLt).symm⟩
    rw [hf_eq, hu]; norm_num
  have hSt_eq : ∀ (b : Bool) {k : ℕ} (hk : k ≤ 16),
      drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) k =
        Finset.univ.filter (fun j : Fin 32 ↦
          if b then j.val < k else 16 ≤ j.val ∧ j.val < 16 + k) ∧
      cloneObj (drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) k) = (k : ℝ) := by
    intro b k hk
    induction k with
    | zero => refine ⟨by ext j; cases b <;> simp, by simp [hf.map_empty]⟩
    | succ k ih =>
      have hk_lt : k < 16 := Nat.lt_of_succ_le hk
      obtain ⟨hseq_k, hf_k⟩ := ih hk_lt.le
      let xk : Fin 32 := if b then ⟨k, by omega⟩ else ⟨16 + k, by omega⟩
      have hxk_not : xk ∉ drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) k := by
        rw [hseq_k]; cases b <;> simp [xk]
      have hact_k : k < drgSteps cloneObj cloneCost 16 (fun t ↦ clonePool t b) := by
        rw [lt_drgSteps_iff, hf_k]
        exact ⟨by exact_mod_cast hk_lt, ⟨xk, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxk_not⟩⟩⟩
      have hch : drgChoice cloneObj cloneCost 16 (fun t ↦ clonePool t b) k = xk :=
        drgChoice_of_singleton (dite_eq_left_of_eq_true (eq_true hk_lt)) hxk_not
      have hseq_succ : drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) (k + 1) =
          Finset.univ.filter (fun j : Fin 32 ↦
            if b then j.val < k + 1 else 16 ≤ j.val ∧ j.val < 16 + (k + 1)) := by
        rw [drgSeq_succ_of_lt_drgSteps hact_k, hch, hseq_k]
        ext j; cases b <;> simp only [xk, ↓reduceIte, Bool.false_eq_true, Finset.mem_insert,
          Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] <;> omega
      refine ⟨hseq_succ, ?_⟩
      rw [hseq_succ, hf_eq]
      have hbi_eq : ((Finset.univ.filter (fun j : Fin 32 ↦
          if b then j.val < k + 1 else 16 ≤ j.val ∧ j.val < 16 + (k + 1))).biUnion cloneCov) =
          Finset.univ.filter (fun p : Fin 16 ↦ p.val < k + 1) := by
        ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          cloneCov, Finset.mem_singleton, Fin.ext_iff]
        refine ⟨fun ⟨j, hj, hmod⟩ ↦ ?_, fun hp ↦ ?_⟩
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hj; omega
          · simp only [↓reduceIte] at hj; rw [Nat.mod_eq_of_lt (hj.trans_le hk)] at hmod; omega
        · cases b
          · exact ⟨⟨16 + p.val, by omega⟩, by simp; omega,
              by simp [Nat.add_mod_left, Nat.mod_eq_of_lt p.isLt]⟩
          · exact ⟨⟨p.val, by omega⟩, by simpa using hp, (Nat.mod_eq_of_lt p.isLt).symm⟩
      have hcard_p : (Finset.univ.filter (fun p : Fin 16 ↦ p.val < k + 1)).card = k + 1 := by
        have himg : Finset.univ.filter (fun p : Fin 16 ↦ p.val < k + 1) =
            (Finset.range (k + 1)).attach.image (fun ⟨s, hs⟩ ↦
              (⟨s, (Finset.mem_range.mp hs).trans_le hk⟩ : Fin 16)) := by
          ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Fin.ext_iff]
          exact ⟨fun hp ↦ ⟨p.val, hp, rfl⟩, fun ⟨s, hs, hsp⟩ ↦ hsp ▸ hs⟩
        rw [himg, Finset.card_image_of_injective _ fun ⟨s₁, _⟩ ⟨s₂, _⟩ h ↦
          Subtype.ext (Fin.mk.inj h), Finset.card_attach, Finset.card_range]
      rw [hbi_eq, hcard_p, Nat.cast_add, Nat.cast_one]
  have hsteps_eq : ∀ b : Bool, drgSteps cloneObj cloneCost 16 (fun t ↦ clonePool t b) = 16 :=
    fun b ↦ le_antisymm
      (by by_contra! hgt
          obtain ⟨hf16, _⟩ := lt_drgSteps_iff.mp (Nat.lt_of_succ_le (Nat.succ_le_of_lt hgt))
          rw [(hSt_eq b le_rfl).2] at hf16; norm_num at hf16)
      (by by_contra! hlt
          set L := drgSteps cloneObj cloneCost 16 (fun t ↦ clonePool t b)
          have hspec := not_active_at_drgSteps cloneObj cloneCost 16 (fun t ↦ clonePool t b)
          have hfL : cloneObj (drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) L) < 16 := by
            rw [(hSt_eq b hlt.le).2]; exact_mod_cast hlt
          have hremL : (Finset.univ \
              drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t b) L).Nonempty := by
            refine ⟨⟨15, by omega⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [(hSt_eq b hlt.le).1]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
                true_and, not_and, not_lt]; intro _; omega
            · simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
              exact Nat.le_pred_of_lt hlt
          exact hspec ⟨hfL, hremL⟩)
  have hmrg_ub : ∀ (S : Finset (Fin 32)) (j : Fin 32), marginalReturn cloneObj j S ≤ 1 :=
    fun S j ↦ by
      rw [marginalReturn_def, hf_eq, hf_eq, Finset.biUnion_insert]
      have hcard_le := Finset.card_union_le (cloneCov j) (S.biUnion cloneCov)
      have hcast : (((cloneCov j ∪ S.biUnion cloneCov).card : ℕ) : ℝ) ≤
          ((1 + (S.biUnion cloneCov).card : ℕ) : ℝ) := by
        have hcov1 : (cloneCov j).card = 1 := Finset.card_singleton _
        exact_mod_cast hcard_le.trans_eq (by rw [hcov1])
      push_cast at hcast; linarith
  refine ⟨hf, hfuniv, hSt_eq, hsteps_eq, fun b {t} ht ↦ ?_⟩
  have hact : t < drgSteps cloneObj cloneCost 16 (fun s ↦ clonePool s b) := by
    rw [hsteps_eq b]; exact ht
  obtain ⟨_, hrem⟩ := lt_drgSteps_iff.mp hact
  let xt : Fin 32 := if b then ⟨t, by omega⟩ else ⟨16 + t, by omega⟩
  let j0 : Fin 32 := ⟨t, by omega⟩
  have hSt := (hSt_eq b ht.le).1
  have hj0_not : j0 ∉ drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t := by
    rw [hSt]; cases b; · (simp [j0]; omega)
    · simp [j0]
  have hxt_not : xt ∉ drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t := by
    rw [hSt]; cases b <;> simp [xt]
  have hmrg_single : ∀ y : Fin 32, y.val % 16 = t →
      marginalReturn cloneObj y (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t) = 1 :=
    fun y hy ↦ by
      have h0 := (hSt_eq b ht.le).2
      rw [marginalReturn_def, h0, hf_eq, Finset.biUnion_insert]
      have hnot_bi : (⟨t, ht⟩ : Fin 16) ∉
          (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t).biUnion cloneCov := by
        rw [hSt]; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          cloneCov, Finset.mem_singleton, Fin.ext_iff, not_exists, not_and]
        intro j hj hmod
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hj; omega
        · simp only [↓reduceIte] at hj; rw [Nat.mod_eq_of_lt (hj.trans ht)] at hmod; omega
      have hcov_y : cloneCov y = {⟨t, ht⟩} := by simp [cloneCov, hy]
      rw [hcov_y, Finset.singleton_union, Finset.card_insert_of_notMem hnot_bi, Nat.cast_add,
        Nat.cast_one, ← hf_eq, h0]; ring
  have hmrg_j0 := hmrg_single j0 (Nat.mod_eq_of_lt ht)
  have hmrg_xt := hmrg_single xt (by cases b <;> simp [xt, Nat.add_mod_left, Nat.mod_eq_of_lt ht])
  have hmax1 : (Finset.univ \ drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t).sup' hrem
      (fun j ↦ marginalReturn cloneObj j
        (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t) / cloneCost j) = 1 := by
    refine le_antisymm (Finset.sup'_le hrem _ fun j _ ↦ ?_) ?_
    · have hcj1 : 1 ≤ cloneCost j := by simp only [cloneCost]; split_ifs <;> norm_num
      exact (div_le_one (hc j)).mpr ((hmrg_ub _ j).trans hcj1)
    · have hj0_mem : j0 ∈ Finset.univ \
          drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj0_not⟩
      have hcj0 : cloneCost j0 = 1 := by simp [cloneCost, j0, ht]
      exact (by rw [hmrg_j0, hcj0, div_one] : (1 : ℝ) = _).trans_le
        (Finset.le_sup' (fun j ↦ marginalReturn cloneObj j _ / cloneCost j) hj0_mem)
  have hpick_xt : drgPick cloneObj cloneCost (clonePool t b)
      (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s b) t) hrem = xt := by
    have hch := drgChoice_of_singleton (f := cloneObj) (c := cloneCost) (A := 16)
      (R := fun s ↦ clonePool s b) (t := t) (x := xt)
      (dite_eq_left_of_eq_true (eq_true ht)) hxt_not
    rwa [drgChoice_eq_drgPick _ _ _ _ _ hrem] at hch
  rw [drgStepEff_def, dite_eq_left_of_eq_true (eq_true hrem)]; dsimp only
  rw [hmax1, dite_eq_left_of_eq_true (eq_true zero_lt_one), div_one, hpick_xt, hmrg_xt]
  cases b <;> simp [xt, cloneCost, ht]

/-- **Counterexample (subset-trajectory martingale assumption in randomized DRG)**: on `Fin 32`
with coverage polymatroid objective `f` (`A = f Finset.univ = 16`), positive costs `c`, and
`(Bool, azumaCounterexampleMeasure)`, there exist candidate pools `R` and a `(0, 1]`-valued
`IsStepEffMartingale` `η` relative to `S_i(ω) = drgSeq f c A (R · ω) i` with `E[η_i] = 3 / 4`,
bounded increments `|η_{i + 1} - η_i| ≤ 1 / 4`, and `η_{t + 1}(ω) = drgStepEff f c A (R · ω) t`
for all `t < drgSteps`, such that at `δ = 1 / 4` the high-probability cost ratio bound holds with
probability at most `1 / 2 < 1 - δ`. -/
theorem exists_counterexample_drg_martingale_assumption :
    ∃ (f : Finset (Fin 32) → ℝ) (c : Fin 32 → ℝ) (S_opt : Finset (Fin 32))
      (R : ℕ → Bool → Finset (Fin 32)) (η : ℕ → Bool → ℝ)
      (hS : ∀ i, Measurable (fun b : Bool ↦ drgSeq f c (f Finset.univ) (fun t ↦ R t b) i)),
      IsPolymatroidFn f ∧ (∀ j, 0 < c j) ∧ 0 < f Finset.univ ∧ f Finset.univ ≤ f S_opt ∧
      (∀ S, f Finset.univ ≤ f S → setCost c S_opt ≤ setCost c S) ∧
      IsStepEffMartingale η (fun i b ↦ drgSeq f c (f Finset.univ) (fun t ↦ R t b) i)
        hS azumaCounterexampleMeasure ∧
      (∀ i, ∫ b, η i b ∂azumaCounterexampleMeasure = 3 / 4) ∧
      (∀ i b, |η (i + 1) b - η i b| ≤ 1 / 4) ∧
      (∀ b t, t < drgSteps f c (f Finset.univ) (fun s ↦ R s b) →
        η (t + 1) b = drgStepEff f c (f Finset.univ) (fun s ↦ R s b) t) ∧
      azumaCounterexampleMeasure.real
        {b : Bool |
          let S_drg := drgRun f c (f Finset.univ) (fun s ↦ R s b)
          let L := drgSteps f c (f Finset.univ) (fun s ↦ R s b)
          let m_pos := drgMinPosGain f c (f Finset.univ) (fun s ↦ R s b)
          setCost c S_drg / setCost c S_opt ≤
            (weakSubmodularityConst f / (3 / 4 : ℝ)) *
              (1 + ((L : ℝ) - 1) * Real.log (weakSubmodularityConst f) +
                Real.log (maxSingletonVal f / m_pos)) +
            1 / ((3 / 4 : ℝ) * setCost c S_opt) *
              Real.sqrt (1 / 2 * Real.log (1 / (1 / 4 : ℝ)) * setCostSq c S_drg)} <
        1 - (1 / 4 : ℝ) := by
  obtain ⟨hf, hfuniv, hSt_eq, hsteps_eq, heff_eq⟩ := cloneObj_trajectory
  have hc : ∀ j, 0 < cloneCost j := fun j ↦ by simp only [cloneCost]; split_ifs <;> norm_num
  have hf_eq : ∀ S : Finset (Fin 32), cloneObj S = ((S.biUnion cloneCov).card : ℝ) :=
    fun S ↦ by simp [cloneObj]
  let S_opt : Finset (Fin 32) := Finset.univ.filter (fun j ↦ j.val < 16)
  have hf_opt' : cloneObj S_opt = 16 := by
    have h1 := (hSt_eq true (le_rfl : 16 ≤ 16)).1
    have h2 := (hSt_eq true (le_rfl : 16 ≤ 16)).2
    simp only [↓reduceIte] at h1; rwa [h1] at h2
  have hc_opt : setCost cloneCost S_opt = 16 := by
    have hcard : S_opt.card = 16 := by
      have h1 := (hSt_eq true (le_rfl : 16 ≤ 16)).1
      simp only [↓reduceIte] at h1
      have hcard_seq : (drgSeq cloneObj cloneCost 16 (fun t ↦ clonePool t true) 16).card = 16 :=
        card_drgSeq_of_le_drgSteps (by rw [hsteps_eq])
      rwa [h1] at hcard_seq
    rw [setCost_def, show ∑ j ∈ S_opt, cloneCost j = ∑ _j ∈ S_opt, (1 : ℝ) from
      Finset.sum_congr rfl fun j hj ↦ by simp [cloneCost, (Finset.mem_filter.mp hj).2]]
    simp [hcard]
  have hopt_min : ∀ S : Finset (Fin 32),
      cloneObj Finset.univ ≤ cloneObj S → setCost cloneCost S_opt ≤ setCost cloneCost S :=
    fun S hS ↦ by
      rw [hfuniv, hf_eq] at hS
      have hcard16 : 16 ≤ (S.biUnion cloneCov).card := by exact_mod_cast hS
      have hbi_le : (S.biUnion cloneCov).card ≤ S.card :=
        Finset.card_biUnion_le.trans_eq (by simp [cloneCov])
      have hS16 : (16 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard16.trans hbi_le
      have h1_le_c : (S.card : ℝ) ≤ setCost cloneCost S := by
        rw [setCost_def]
        calc (S.card : ℝ) = ∑ _j ∈ S, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ S, cloneCost j := Finset.sum_le_sum fun j _ ↦ by
              simp only [cloneCost]; split_ifs <;> norm_num
      linarith [hc_opt]
  let S_proc : ℕ → Bool → Finset (Fin 32) :=
    fun i b ↦ drgSeq cloneObj cloneCost (cloneObj Finset.univ) (fun t ↦ clonePool t b) i
  have hS_meas : ∀ i, Measurable (S_proc i) := fun _ ↦ measurable_of_finite _
  have hF0_bot : processFiltration S_proc hS_meas 0 = ⊥ := by
    rw [processFiltration_zero]; refine le_antisymm ?_ bot_le
    rintro s ⟨u, -, rfl⟩
    have hS0 : S_proc 0 = fun _ ↦ ∅ := by ext b; simp [S_proc]
    rw [hS0]
    by_cases he : (∅ : Finset (Fin 32)) ∈ u
    · rw [show (fun _ : Bool ↦ (∅ : Finset (Fin 32))) ⁻¹' u = Set.univ by ext; simp [he]]
      exact @MeasurableSet.univ Bool ⊥
    · rw [show (fun _ : Bool ↦ (∅ : Finset (Fin 32))) ⁻¹' u = ∅ by ext; simp [he]]
      exact @MeasurableSet.empty Bool ⊥
  have hS1_sep : S_proc 1 true ≠ S_proc 1 false := by
    intro heq
    have ht1 := (hSt_eq true (by omega : 1 ≤ 16)).1
    have hf1 := (hSt_eq false (by omega : 1 ≤ 16)).1
    simp only [S_proc, hfuniv] at heq; rw [ht1, hf1] at heq
    have hmem : (⟨0, by omega⟩ : Fin 32) ∈
        Finset.univ.filter (fun j : Fin 32 ↦ if true then j.val < 1 else 16 ≤ j.val ∧ j.val < 17) :=
      by simp
    rw [heq] at hmem; simp at hmem
  have hmart : IsStepEffMartingale azumaCounterexampleProcess S_proc hS_meas
      azumaCounterexampleMeasure := by
    rw [isStepEffMartingale_iff]; refine ⟨azumaCounterexampleProcess_mem_Ioc, ?_⟩
    let ℱ := processFiltration S_proc hS_meas
    have hadp : StronglyAdapted ℱ azumaCounterexampleProcess := fun n ↦ by
      cases n with
      | zero => rw [azumaCounterexampleProcess_zero]; exact stronglyMeasurable_const
      | succ k =>
        let decode : Finset (Fin 32) → ℝ := fun s ↦
          if s = S_proc 1 true then azumaCounterexampleProcess (k + 1) true
          else azumaCounterexampleProcess (k + 1) false
        have hcomp : azumaCounterexampleProcess (k + 1) = decode ∘ S_proc 1 := by
          ext b; cases b <;> simp [decode, hS1_sep.symm]
        rw [hcomp]
        exact (measurable_of_finite decode).stronglyMeasurable.comp_measurable
          (measurable_of_le_processFiltration hS_meas (by omega : 1 ≤ k + 1))
    have hint : ∀ n, Integrable (azumaCounterexampleProcess n) azumaCounterexampleMeasure :=
      fun _ ↦ by
        rw [azumaCounterexampleMeasure_def]
        exact ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _
    refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
    cases k with
    | zero =>
      change azumaCounterexampleMeasure[
        azumaCounterexampleProcess 1 - azumaCounterexampleProcess 0 | ℱ 0] =ᵐ[_] 0
      rw [show ℱ 0 = ⊥ from hF0_bot, condExp_bot]
      refine ae_of_all _ fun _ ↦ ?_
      rw [azumaCounterexampleMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]; norm_num
    | succ m =>
      have h0 : azumaCounterexampleProcess (m + 2) - azumaCounterexampleProcess (m + 1) = 0 := by
        ext b; simp
      change azumaCounterexampleMeasure[
        azumaCounterexampleProcess (m + 2) - azumaCounterexampleProcess (m + 1) | ℱ (m + 1)] =ᵐ[_] 0
      rw [h0, condExp_zero]
  have hM1 : maxSingletonVal cloneObj = 1 := le_antisymm
    (maxSingletonVal_le fun j ↦ by simp [hf_eq, cloneCov])
    (by have : cloneObj {0} = 1 := by simp [hf_eq, cloneCov]
        simpa [this] using singleton_le_maxSingletonVal cloneObj 0)
  have hw1 : weakSubmodularityConst cloneObj = 1 :=
    weakSubmodularityConst_eq_one_of_isSubmodular hf.submodular hf.monotone
      ⟨∅, 0, by simp, by simp [marginalReturn_def, hf.map_empty, hf_eq, cloneCov]⟩
  have hm_false : drgMinPosGain cloneObj cloneCost (cloneObj Finset.univ)
      (fun s ↦ clonePool s false) = 1 := by
    rw [hfuniv]; refine le_antisymm ?_ ?_
    · have h0_lt16 : 0 < drgSteps cloneObj cloneCost 16 (fun s ↦ clonePool s false) := by
        rw [hsteps_eq]; omega
      have hpos0 : 0 < marginalReturn cloneObj 0
          (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s false) 0) := by
        simp [marginalReturn_def, hf.map_empty, hf_eq, cloneCov]
      exact (drgMinPosGain_le_of_pos h0_lt16 hpos0).trans_eq
        (by simp [marginalReturn_def, hf.map_empty, hf_eq, cloneCov])
    · refine le_drgMinPosGain (IsWeakSubmodular.of_isPolymatroidFn hf) (by linarith [hfuniv])
        (by rw [hsteps_eq]; omega) fun t _ j hpos ↦ ?_
      rw [marginalReturn_def, hf_eq, hf_eq] at hpos ⊢
      set n1 := ((insert j (drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s false) t)).biUnion
        cloneCov).card
      set n0 := ((drgSeq cloneObj cloneCost 16 (fun s ↦ clonePool s false) t).biUnion
        cloneCov).card
      have hcast : (n0 : ℝ) + 1 ≤ (n1 : ℝ) := by
        exact_mod_cast (by exact_mod_cast sub_pos.mp hpos : n0 < n1)
      linarith
  have hSdrg_false : drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false) =
      Finset.univ.filter (fun j : Fin 32 ↦ 16 ≤ j.val ∧ j.val < 32) := by
    rw [drgRun_eq_drgSeq_drgSteps, hsteps_eq false, (hSt_eq false le_rfl).1]; simp
  have hcard_false : (drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false)).card = 16 := by
    rw [card_drgRun, hsteps_eq false]
  have hcost_false : setCost cloneCost
      (drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false)) = 32 := by
    rw [setCost_def, show ∑ j ∈ drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false),
        cloneCost j = ∑ _j ∈ drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false), (2 : ℝ) from
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hSdrg_false, Finset.mem_filter] at hj
        simp [cloneCost, show ¬ j.val < 16 by omega]]
    simp [hcard_false]; norm_num
  have hcostSq_false : setCostSq cloneCost
      (drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false)) = 64 := by
    rw [setCostSq_def, show ∑ j ∈ drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false),
        cloneCost j ^ 2 =
        ∑ _j ∈ drgRun cloneObj cloneCost 16 (fun s ↦ clonePool s false), (4 : ℝ) from
      Finset.sum_congr rfl fun j hj ↦ by
        rw [hSdrg_false, Finset.mem_filter] at hj
        simp [cloneCost, show ¬ j.val < 16 by omega]; norm_num]
    simp [hcard_false]; norm_num
  have hlog4_lt2 : Real.log 4 < 2 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ < Real.exp 1 ^ 2 := pow_lt_pow_left₀ he1 (by norm_num) (by omega)
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    exact (Real.log_lt_log (by norm_num) hexp2).trans_eq (Real.log_exp 2)
  refine ⟨cloneObj, cloneCost, S_opt, clonePool, azumaCounterexampleProcess, hS_meas, hf, hc,
    by linarith [hfuniv], by linarith [hfuniv, hf_opt'], hopt_min, hmart,
    fun i ↦ by
      rw [azumaCounterexampleMeasure_def, ProbabilityTheory.integral_bernoulliMeasure]
      cases i <;> norm_num,
    fun i b ↦ by simpa using abs_azumaCounterexampleProcess_succ_sub_le i b,
    fun b t ht ↦ by
      rw [hfuniv] at ht ⊢; rw [hsteps_eq b] at ht
      rw [azumaCounterexampleProcess_succ, heff_eq b ht],
    ?_⟩
  set Ev : Set Bool := {b : Bool |
    let S_drg := drgRun cloneObj cloneCost (cloneObj Finset.univ) (fun s ↦ clonePool s b)
    let L := drgSteps cloneObj cloneCost (cloneObj Finset.univ) (fun s ↦ clonePool s b)
    let m_pos := drgMinPosGain cloneObj cloneCost (cloneObj Finset.univ) (fun s ↦ clonePool s b)
    setCost cloneCost S_drg / setCost cloneCost S_opt ≤
      (weakSubmodularityConst cloneObj / (3 / 4 : ℝ)) *
        (1 + ((L : ℝ) - 1) * Real.log (weakSubmodularityConst cloneObj) +
          Real.log (maxSingletonVal cloneObj / m_pos)) +
      1 / ((3 / 4 : ℝ) * setCost cloneCost S_opt) *
        Real.sqrt (1 / 2 * Real.log (1 / (1 / 4 : ℝ)) * setCostSq cloneCost S_drg)}
  have hfalse_not : false ∉ Ev := by
    simp only [Ev, Set.mem_ofPred_eq]
    rw [hm_false, hM1, hw1, hc_opt, hfuniv, hcost_false, hcostSq_false, hsteps_eq false,
      div_one, Real.log_one, mul_zero, add_zero, add_zero, mul_one,
      show (1 : ℝ) / (1 / 4 : ℝ) = 4 by norm_num]
    have hsqrt_lt : Real.sqrt (1 / 2 * Real.log 4 * 64) < 8 := by
      calc Real.sqrt (1 / 2 * Real.log 4 * 64) < Real.sqrt 64 :=
            Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 8 := by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact not_le_of_gt (by linarith)
  have hsub_true : Ev ⊆ {true} := fun b hb ↦ by
    cases b; · exact absurd hb hfalse_not
    · exact Set.mem_singleton true
  have hmeas_true : azumaCounterexampleMeasure.real {true} = 1 / 2 := by
    rw [azumaCounterexampleMeasure_def,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
        (measurableSet_singleton _) (by simp) (by simp)]
  exact (measureReal_mono hsub_true).trans_lt (by rw [hmeas_true]; norm_num)


end MartingaleCounterexample

end Papers.arxiv_2404_03740

end
