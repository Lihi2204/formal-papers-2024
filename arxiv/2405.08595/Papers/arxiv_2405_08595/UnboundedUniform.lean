module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs
public import Papers.arxiv_2405_08595.UnboundedUniformLB

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1 Upper Bound & Tightness — `UnboundedUniform(α)`

Formalization of Algorithm 1 (`alg:unbounded_uniform_scheduler`, `main.tex:216-229`) and
Theorem `thm:unbounded_uniform` (`main.tex:231-248`) of
"Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main definitions

- `unboundedUniformAlg`: Algorithm `UnboundedUniform(α)` for unit jobs and `α ∈ [0, 1]`.
- `unboundedUniformAlgUniform`: Scaled version for arbitrary uniform processing time `p > 0`.

## Main results

- `unboundedUniformAlg_two_competitive`: For every `α ∈ [0, 1]`, `UnboundedUniform(α)` is
  `2`-competitive on unit jobs with unbounded parallelism.
- `unboundedUniformAlgUniform_two_competitive`: Same for arbitrary uniform processing time
  `p > 0`.
- `unbounded_uniform_tight` (`thm:unbounded_uniform`, `main.tex:231-233`): Tight
  `2`-competitive online algorithm for unbounded parallelism and uniform jobs.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-- Pick the job in a nonempty `U : Finset (Fin n)` minimizing `deadline`, breaking ties by
smallest index `j.val`. -/
private lemma pickMinDeadline_tied_nonempty {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) :
    let _ := Classical.decEq ℝ
    (U.filter fun j ↦
      (J j).deadline = (U.image fun j ↦ (J j).deadline).min' (hU.image _)).Nonempty := by
  classical
  have hmem := Finset.min'_mem (U.image fun j ↦ (J j).deadline) (hU.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjd⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjd⟩⟩

private noncomputable def pickMinDeadline {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : Fin n :=
  let _ := Classical.decEq ℝ
  (U.filter fun j ↦
    (J j).deadline = (U.image fun j ↦ (J j).deadline).min' (hU.image _)).min'
    (pickMinDeadline_tied_nonempty J U hU)

private lemma pickMinDeadline_mem {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : pickMinDeadline J U hU ∈ U := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinDeadline_tied_nonempty J U hU)
  exact (Finset.mem_filter.mp hmem).1

private lemma pickMinDeadline_le {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U) :
    (J (pickMinDeadline J U hU)).deadline ≤ (J j).deadline := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinDeadline_tied_nonempty J U hU)
  have heq : (J (pickMinDeadline J U hU)).deadline =
      (U.image fun k ↦ (J k).deadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

private lemma pickMinDeadline_tie {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U)
    (heq : (J j).deadline = (J (pickMinDeadline J U hU)).deadline) :
    (pickMinDeadline J U hU).val ≤ j.val := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinDeadline_tied_nonempty J U hU)
  have hminD : (J (pickMinDeadline J U hU)).deadline =
      (U.image fun k ↦ (J k).deadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  have hj_tied : j ∈ U.filter (fun k ↦
      (J k).deadline = (U.image fun k ↦ (J k).deadline).min' (hU.image _)) :=
    Finset.mem_filter.mpr ⟨hj, heq.trans hminD⟩
  exact Finset.min'_le _ j hj_tied

/-- Recursive trace of `UnboundedUniform(α)` on remaining unit jobs `U`, returning the list
of flag jobs together with start times for jobs in `U`. -/
private noncomputable def unboundedUniformRun {n : ℕ} (J : JobInstance n) (α : ℝ)
    (U : Finset (Fin n)) : List (Fin n) × (Fin n → ℝ) := by
  classical
  exact
    if hU : U.Nonempty then
      let f := pickMinDeadline J U hU
      let sf : ℝ := (J f).deadline - 1
      let rem : Finset (Fin n) := (U.erase f).filter fun j ↦ sf + α < (J j).release
      let recRes := unboundedUniformRun J α rem
      (f :: recRes.1, fun j ↦
        if j ∈ rem then recRes.2 j else max (J j).release sf)
    else ([], fun _ ↦ 0)
termination_by U.card
decreasing_by
  exact lt_of_le_of_lt (Finset.card_filter_le _ _)
    (Finset.card_erase_lt_of_mem (pickMinDeadline_mem J U hU))

private lemma unboundedUniformRun_spec {n : ℕ} (J : JobInstance n) (hJ : IsUniform 1 J)
    {α : ℝ} (hα0 : 0 ≤ α) :
    ∀ (U : Finset (Fin n)),
      let res := unboundedUniformRun J α U
      (∀ f ∈ res.1, f ∈ U) ∧
      res.1.Pairwise (fun f₁ f₂ ↦ (J f₁).deadline - 1 + α < (J f₂).release) ∧
      (∀ j ∈ U,
        (J j).release ≤ res.2 j ∧
        res.2 j + 1 ≤ (J j).deadline ∧
        ∃ f ∈ res.1,
          Ico (res.2 j) (res.2 j + 1) ⊆ Ico ((J f).deadline - 1) ((J f).deadline + α)) := by
  classical
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | _ k ih =>
    rw [unboundedUniformRun]
    split_ifs with hU
    · set f := pickMinDeadline J U hU
      set sf : ℝ := (J f).deadline - 1
      set rem : Finset (Fin n) := (U.erase f).filter fun j ↦ sf + α < (J j).release
      have hrem_lt : rem.card < k := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_filter_le _ _)
          (Finset.card_erase_lt_of_mem (pickMinDeadline_mem J U hU))
      rcases ih rem.card hrem_lt rem rfl with ⟨ih_mem, ih_pw, ih_jobs⟩
      have hf_mem : f ∈ U := pickMinDeadline_mem J U hU
      have hf_flex : (J f).release ≤ sf := by
        have := (J f).flexible; have := hJ.proc_eq f; dsimp [sf]; linarith
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hf_mem
        · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (ih_mem g hg')).1
      · rw [List.pairwise_cons]
        refine ⟨fun g hg ↦ ?_, ih_pw⟩
        exact (Finset.mem_filter.mp (ih_mem g hg)).2
      · intro j hj
        dsimp only
        split_ifs with hjr
        · rcases ih_jobs j hjr with ⟨h1, h2, g, hg, hsub⟩
          exact ⟨h1, h2, g, List.mem_cons_of_mem f hg, hsub⟩
        · have hrel_le : (J j).release ≤ sf + α := by
            by_cases hjf : j = f
            · subst hjf; linarith
            · have : j ∈ U.erase f := Finset.mem_erase.mpr ⟨hjf, hj⟩
              by_contra hgt
              exact hjr (Finset.mem_filter.mpr ⟨this, lt_of_not_ge hgt⟩)
          have hddl_ge : (J f).deadline ≤ (J j).deadline := pickMinDeadline_le J U hU hj
          have hj_flex : (J j).release + 1 ≤ (J j).deadline := by
            have := (J j).flexible; have := hJ.proc_eq j; linarith
          refine ⟨le_max_left _ _, ?_, f, List.mem_cons_self .., ?_⟩
          · rcases max_cases (J j).release sf with ⟨hm, _⟩ | ⟨hm, _⟩
            · rw [hm]; exact hj_flex
            · rw [hm]; dsimp [sf]; linarith
          · intro x hx
            refine ⟨le_trans (le_max_right _ _) hx.1, ?_⟩
            have hmax_le : max (J j).release sf ≤ sf + α := max_le hrel_le (by linarith)
            have : x < sf + α + 1 := lt_of_lt_of_le hx.2 (by linarith)
            dsimp [sf] at this ⊢; linarith
    · simp only [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU; simp

/-- Prefix-causality of `unboundedUniformRun` for lookahead `0`. -/
private lemma unboundedUniformRun_causal {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (hJ₁ : IsUniform 1 J₁) (hJ₂ : IsUniform 1 J₂)
    {α : ℝ} (hα0 : 0 ≤ α) (t : ℝ)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i)
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t < (J₂ j).release) :
    ∀ (U₁ : Finset (Fin n₁)) (U₂ : Finset (Fin n₂)),
      (∀ i : Fin n₁, i ∈ U₁ ↔ Fin.castLE h i ∈ U₂) →
      (∀ i : Fin n₁, i ∈ U₁ →
        ((unboundedUniformRun J₁ α U₁).2 i ≤ t ↔
          (unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) ≤ t) ∧
        ((unboundedUniformRun J₁ α U₁).2 i ≤ t →
          (unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) =
            (unboundedUniformRun J₁ α U₁).2 i)) := by
  classical
  intro U₁
  induction hcard : U₁.card using Nat.strong_induction_on generalizing U₁ with
  | _ k ih =>
    intro U₂ hU_agree
    have hU2_no_early_new : ∀ j ∈ U₂, (J₂ j).deadline - 1 ≤ t → j.val < n₁ := by
      intro j _ hdj
      by_contra hge
      have h1 := hnew j (Nat.le_of_not_lt hge)
      have h2 := (J₂ j).flexible
      have h3 := hJ₂.proc_eq j
      linarith
    by_cases hex1 : ∃ j ∈ U₁, (J₁ j).deadline - 1 ≤ t
    · have hU₁_ne : U₁.Nonempty := by rcases hex1 with ⟨j, hj, _⟩; exact ⟨j, hj⟩
      set f₁ := pickMinDeadline J₁ U₁ hU₁_ne
      set sf₁ := (J₁ f₁).deadline - 1
      have hsf₁_le : sf₁ ≤ t := by
        rcases hex1 with ⟨j, hj, hdj⟩
        have := pickMinDeadline_le J₁ U₁ hU₁_ne hj
        dsimp [sf₁]; linarith
      have hf₁_in_U₂ : Fin.castLE h f₁ ∈ U₂ :=
        (hU_agree f₁).mp (pickMinDeadline_mem J₁ U₁ hU₁_ne)
      have hU₂_ne : U₂.Nonempty := ⟨Fin.castLE h f₁, hf₁_in_U₂⟩
      set f₂ := pickMinDeadline J₂ U₂ hU₂_ne
      have hf₂_eq : f₂ = Fin.castLE h f₁ := by
        have hd2_le : (J₂ f₂).deadline ≤ (J₁ f₁).deadline := by
          have := pickMinDeadline_le J₂ U₂ hU₂_ne hf₁_in_U₂
          simpa [hpref f₁] using this
        have hf₂_lt : f₂.val < n₁ :=
          hU2_no_early_new f₂ (pickMinDeadline_mem J₂ U₂ hU₂_ne)
            (by dsimp [sf₁] at hsf₁_le; linarith)
        let f₂' : Fin n₁ := ⟨f₂.val, hf₂_lt⟩
        have hf₂_cast : Fin.castLE h f₂' = f₂ := Fin.ext rfl
        have hf₂'_in_U₁ : f₂' ∈ U₁ :=
          (hU_agree f₂').mpr (by rw [hf₂_cast]; exact pickMinDeadline_mem J₂ U₂ hU₂_ne)
        have hd1_le : (J₁ f₁).deadline ≤ (J₁ f₂').deadline :=
          pickMinDeadline_le J₁ U₁ hU₁_ne hf₂'_in_U₁
        have hd_eq : (J₁ f₂').deadline = (J₁ f₁).deadline := by
          have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hf₂_cast, hpref f₂']
          rw [hjeq] at hd2_le; linarith
        have hval1 : f₁.val ≤ f₂'.val := pickMinDeadline_tie J₁ U₁ hU₁_ne hf₂'_in_U₁ hd_eq
        have hval2 : f₂.val ≤ (Fin.castLE h f₁).val :=
          pickMinDeadline_tie J₂ U₂ hU₂_ne hf₁_in_U₂ (by
            have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hf₂_cast, hpref f₂']
            rw [hpref f₁, hjeq, hd_eq])
        exact Fin.ext (by
          simp only [Fin.val_castLE] at hval2 ⊢
          dsimp [f₂'] at hval1
          omega)
      set rem₁ := (U₁.erase f₁).filter fun j ↦ sf₁ + α < (J₁ j).release
      set sf₂ := (J₂ f₂).deadline - 1
      have hsf_eq : sf₂ = sf₁ := by simp [sf₂, sf₁, hf₂_eq, hpref f₁]
      set rem₂ := (U₂.erase f₂).filter fun j ↦ sf₂ + α < (J₂ j).release
      have hrem_agree : ∀ i : Fin n₁, i ∈ rem₁ ↔ Fin.castLE h i ∈ rem₂ := by
        intro i
        simp only [rem₁, rem₂, Finset.mem_filter, Finset.mem_erase, hf₂_eq, hsf_eq, hpref i,
          (Fin.castLE_injective h).ne_iff, hU_agree i]
      have hrem_lt : rem₁.card < k := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_filter_le _ _)
          (Finset.card_erase_lt_of_mem (pickMinDeadline_mem J₁ U₁ hU₁_ne))
      have hrec := ih rem₁.card hrem_lt rem₁ rfl rem₂ hrem_agree
      intro i _
      have hunf1 : (unboundedUniformRun J₁ α U₁).2 i =
          if i ∈ rem₁ then (unboundedUniformRun J₁ α rem₁).2 i else max (J₁ i).release sf₁ := by
        rw [unboundedUniformRun]
        simp only [hU₁_ne, ↓reduceDIte]
        split_ifs <;> rfl
      have hunf2 : (unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) =
          if Fin.castLE h i ∈ rem₂ then (unboundedUniformRun J₂ α rem₂).2 (Fin.castLE h i)
          else max (J₂ (Fin.castLE h i)).release sf₂ := by
        rw [unboundedUniformRun]
        simp only [hU₂_ne, ↓reduceDIte]
        split_ifs <;> rfl
      rw [hunf1, hunf2]
      by_cases hirem : i ∈ rem₁
      · have hirem2 : Fin.castLE h i ∈ rem₂ := (hrem_agree i).mp hirem
        simp only [hirem, hirem2, ↓reduceIte]
        exact hrec i hirem
      · have hirem2 : Fin.castLE h i ∉ rem₂ := fun h2 ↦ hirem ((hrem_agree i).mpr h2)
        simp [hirem, hirem2, hpref i, hsf_eq]
    · push Not at hex1
      have h1_gt : ∀ i ∈ U₁, t < (unboundedUniformRun J₁ α U₁).2 i := by
        intro i hi
        rcases (unboundedUniformRun_spec J₁ hJ₁ hα0 U₁).2.2 i hi with ⟨_, _, f, hf, hsub⟩
        have hfU₁ : f ∈ U₁ := (unboundedUniformRun_spec J₁ hJ₁ hα0 U₁).1 f hf
        have hft : t < (J₁ f).deadline - 1 := hex1 f hfU₁
        have hmem : (unboundedUniformRun J₁ α U₁).2 i ∈
            Ico ((unboundedUniformRun J₁ α U₁).2 i) ((unboundedUniformRun J₁ α U₁).2 i + 1) :=
          ⟨le_rfl, by linarith⟩
        exact lt_of_lt_of_le hft (hsub hmem).1
      have h2_gt : ∀ i ∈ U₁, t < (unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) := by
        intro i hi
        have hiU₂ : Fin.castLE h i ∈ U₂ := (hU_agree i).mp hi
        rcases (unboundedUniformRun_spec J₂ hJ₂ hα0 U₂).2.2 (Fin.castLE h i) hiU₂ with
          ⟨_, _, f₂, hf₂, hsub⟩
        have hf₂U₂ : f₂ ∈ U₂ := (unboundedUniformRun_spec J₂ hJ₂ hα0 U₂).1 f₂ hf₂
        have hft : t < (J₂ f₂).deadline - 1 := by
          by_contra hle
          have hf₂_lt := hU2_no_early_new f₂ hf₂U₂ (le_of_not_gt hle)
          let f₂' : Fin n₁ := ⟨f₂.val, hf₂_lt⟩
          have hcast : Fin.castLE h f₂' = f₂ := Fin.ext rfl
          have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hcast, hpref f₂']
          have hf₂'_U₁ : f₂' ∈ U₁ := (hU_agree f₂').mpr (by rw [hcast]; exact hf₂U₂)
          have := hex1 f₂' hf₂'_U₁
          rw [← hjeq] at this; linarith
        have hmem : (unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) ∈
            Ico ((unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i))
              ((unboundedUniformRun J₂ α U₂).2 (Fin.castLE h i) + 1) :=
          ⟨le_rfl, by linarith⟩
        exact lt_of_lt_of_le hft (hsub hmem).1
      intro i hi
      exact ⟨⟨fun h1 ↦ absurd h1 (not_le_of_gt (h1_gt i hi)),
              fun h2 ↦ absurd h2 (not_le_of_gt (h2_gt i hi))⟩,
             fun h1 ↦ absurd h1 (not_le_of_gt (h1_gt i hi))⟩

/-- Algorithm `UnboundedUniform(α)` (`alg:unbounded_uniform_scheduler`, `main.tex:216-229`)
for unit jobs (`p = 1`) and parameter `α ∈ [0, 1]`. -/
public noncomputable def unboundedUniformAlg {α : ℝ} (hα0 : 0 ≤ α) :
    OnlineAlgorithm ⊤ 0 (IsUniform 1) where
  run J _ :=
    { start := (unboundedUniformRun J α Finset.univ).2
      machine := fun _ ↦ 0 }
  feasible J hJ := by
    rw [isFeasible_top_iff]
    refine ⟨fun j ↦ ((unboundedUniformRun_spec J hJ hα0 Finset.univ).2.2 j (Finset.mem_univ j)).1,
      fun j ↦ ?_⟩
    have := ((unboundedUniformRun_spec J hJ hα0 Finset.univ).2.2 j (Finset.mem_univ j)).2.1
    rw [hJ.proc_eq j]; exact this
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    have hc := unboundedUniformRun_causal h J₁ J₂ hJ₁ hJ₂ hα0 t hpref
      (fun j hj ↦ by simpa using hnew j hj) Finset.univ Finset.univ (fun _ ↦ by simp)
      i (Finset.mem_univ i)
    exact ⟨hc.1, fun h1 ↦ ⟨hc.2 h1, rfl⟩⟩

/-- Upper bound (`thm:unbounded_uniform`, `main.tex:231-248`): for every `α ∈ [0, 1]`,
`UnboundedUniform(α)` is `2`-competitive for unbounded parallelism and unit jobs. -/
public theorem unboundedUniformAlg_two_competitive {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (unboundedUniformAlg hα0).IsCompetitive 2 := by
  classical
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ S hS
  have hcol := busyTime_collapseToSingle_le J S
  rw [busyTime_single_machine J S.collapseToSingle 0
      (fun j ↦ Schedule.collapseToSingle_machine S j)] at hcol
  rcases exists_interval_components (Finset.univ : Finset (Fin n)) S.start
      (fun j ↦ S.start j + (J j).proc) (fun j _ ↦ by linarith [(J j).proc_pos]) with
    ⟨cs, hcs_sep, _, hcomp_in, hspan_cs⟩
  have hS_span : (cs.map IntervalComponent.length).sum ≤ busyTime J S := by
    have hEq : (⋃ j ∈ (Finset.univ : Finset (Fin n)), Ico (S.start j) (S.start j + (J j).proc)) =
        (⋃ j : Fin n, jobInterval J S.collapseToSingle j) := by
      ext x
      simp [jobInterval_eq_Ico, Schedule.collapseToSingle_start]
    rw [← hspan_cs, hEq]
    exact hcol
  set res := unboundedUniformRun J α Finset.univ
  rcases unboundedUniformRun_spec J hJ hα0 Finset.univ with ⟨_, hF_pw, hjobs_cov⟩
  have hALG_sub :
      (⋃ j : Fin n, jobInterval J ((unboundedUniformAlg hα0).run J hJ) j) ⊆
        ⋃ f ∈ res.1.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α) := by
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
    rcases (hjobs_cov j (Finset.mem_univ j)).2.2 with ⟨f, hf, hsub⟩
    refine Set.mem_iUnion₂.mpr ⟨f, List.mem_toFinset.mpr hf, hsub ?_⟩
    rw [jobInterval_eq_Ico] at hj
    simpa [unboundedUniformAlg, hJ.proc_eq j] using hj
  have hF_in_cs : ∀ f ∈ res.1, ∃ c ∈ cs, c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi := by
    intro f _
    rcases hcomp_in f (Finset.mem_univ f) with ⟨c, hc, h1, h2⟩
    exact ⟨c, hc, h1, by rw [hJ.proc_eq f] at h2; exact h2⟩
  have hcomp_bound : ∀ c ∈ cs,
      span (⋃ f ∈ (res.1.filter fun f ↦ decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)).toFinset,
        Ico ((J f).deadline - 1) ((J f).deadline + α)) ≤ 2 * c.length := by
    intro c _
    let Fc : List (Fin n) := res.1.filter fun f ↦ decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)
    have hFc_pw : Fc.Pairwise (fun f₁ f₂ ↦ (J f₁).deadline - 1 + α < (J f₂).release) :=
      hF_pw.filter _
    have hFc_in : ∀ f ∈ Fc, c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi := fun f hf ↦
      of_decide_eq_true (List.mem_filter.mp hf).2
    change span (⋃ f ∈ Fc.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ≤ 2 * c.length
    cases hFc : Fc with
    | nil =>
      have hlen_pos : 0 ≤ c.length := le_of_lt c.length_pos
      simp [span_empty]; linarith
    | cons f₀ tl =>
      rw [hFc] at hFc_pw hFc_in
      cases htl : tl with
      | nil =>
        have hc_ge1 : 1 ≤ c.length := by
          rcases hFc_in f₀ (List.mem_cons_self ..) with ⟨h1, h2⟩
          rw [IntervalComponent.length_eq]; linarith
        have hEq : (⋃ f ∈ ([f₀] : List (Fin n)).toFinset,
            Ico ((J f).deadline - 1) ((J f).deadline + α)) =
            Ico ((J f₀).deadline - 1) ((J f₀).deadline + α) := by simp
        rw [hEq, span_Ico_of_le (by linarith)]
        linarith
      | cons f₁ tl' =>
        have hne : (f₀ :: tl) ≠ [] := List.cons_ne_nil _ _
        let flast := (f₀ :: tl).getLast hne
        let init := (f₀ :: tl).dropLast
        have hsplit : f₀ :: tl = init ++ [flast] := (List.dropLast_append_getLast hne).symm
        have hpw_split :
            (init ++ [flast]).Pairwise (fun a b ↦ (J a).deadline - 1 + α < (J b).release) := by
          rwa [← hsplit]
        have hpw_app := List.pairwise_append.mp hpw_split
        have hinit_ne : init ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hsplit
          simp [hnil, htl] at hlen
        have hinit_sub : (⋃ f ∈ init.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ⊆
            Ico c.lo c.hi := by
          intro x hx
          rcases Set.mem_iUnion₂.mp hx with ⟨f, hf, hxf⟩
          have hf_init : f ∈ init := List.mem_toFinset.mp hf
          have hf_mem : f ∈ f₀ :: tl := by rw [hsplit]; exact List.mem_append_left _ hf_init
          have hfl_mem : flast ∈ f₀ :: tl := by rw [hsplit]; simp
          have hsep : (J f).deadline - 1 + α < (J flast).release :=
            hpw_app.2.2 f hf_init flast (List.mem_singleton_self flast)
          have hlo : c.lo ≤ (J f).deadline - 1 := by
            have h1 := (hFc_in f hf_mem).1
            have h2 := hS.end_le_deadline f
            have h3 := hJ.proc_eq f
            linarith
          have hhi : (J f).deadline + α ≤ c.hi := by
            have h1 := (hFc_in flast hfl_mem).2
            have h2 := hS.release_le flast
            linarith
          exact ⟨le_trans hlo hxf.1, lt_of_lt_of_le hxf.2 hhi⟩
        have hlen_ge : 1 + α ≤ c.length := by
          have hf0_init : f₀ ∈ init := by
            have hlen_i : 0 < init.length := List.length_pos_iff.mpr hinit_ne
            have hget0 : init[0]'hlen_i = f₀ := by
              have h0 := congrArg (fun l ↦ l[0]?) hsplit
              rw [List.getElem?_append_left hlen_i, List.getElem?_eq_getElem hlen_i,
                List.getElem?_cons_zero] at h0
              exact Option.some.inj h0.symm
            rw [← hget0]; exact List.getElem_mem hlen_i
          have hsep0 := hpw_app.2.2 f₀ hf0_init flast (List.mem_singleton_self flast)
          have h1 := (hFc_in f₀ (List.mem_cons_self ..)).1
          have h2 := hS.end_le_deadline f₀
          have h3 := hJ.proc_eq f₀
          have h4 := (hFc_in flast (by rw [hsplit]; simp)).2
          have h5 := hS.release_le flast
          rw [IntervalComponent.length_eq]
          linarith
        have hunion_eq :
            (⋃ f ∈ (f₀ :: tl).toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) =
            (⋃ f ∈ init.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ∪
              Ico ((J flast).deadline - 1) ((J flast).deadline + α) := by
          ext x
          simp only [Set.mem_iUnion, List.mem_toFinset, Set.mem_union]
          rw [hsplit]
          simp only [List.mem_append, List.mem_singleton]
          constructor
          · rintro ⟨f, hf | rfl, hxf⟩
            · exact Or.inl ⟨f, hf, hxf⟩
            · exact Or.inr hxf
          · rintro (⟨f, hf, hxf⟩ | hxf)
            · exact ⟨f, Or.inl hf, hxf⟩
            · exact ⟨flast, Or.inr rfl, hxf⟩
        rw [← htl, hunion_eq]
        have hv1 :
            volume (⋃ f ∈ init.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ≠ ⊤ :=
          volume_biUnion_Ico_ne_top _ _ _
        have hv2 : volume (Ico ((J flast).deadline - 1) ((J flast).deadline + α)) ≠ ⊤ := by
          rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
        have hsp1 :
            span (⋃ f ∈ init.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ≤
              c.length := by
          calc _ ≤ span (Ico c.lo c.hi) :=
                span_mono_of_ne_top hinit_sub (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
            _ = c.length := by
                rw [span_Ico_of_le (le_of_lt c.lo_lt_hi), IntervalComponent.length_eq]
        have hsp2 : span (Ico ((J flast).deadline - 1) ((J flast).deadline + α)) = 1 + α := by
          rw [span_Ico_of_le (by linarith)]; ring
        linarith [span_union_le hv1 hv2]
  have hF_cov_by_cs :
      (⋃ f ∈ res.1.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) ⊆
        ⋃ c ∈ cs.toFinset,
          ⋃ f ∈ (res.1.filter fun f ↦ decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)).toFinset,
            Ico ((J f).deadline - 1) ((J f).deadline + α) := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨f, hf, hxf⟩
    have hf_list : f ∈ res.1 := List.mem_toFinset.mp hf
    rcases hF_in_cs f hf_list with ⟨c, hc, h1, h2⟩
    refine Set.mem_iUnion₂.mpr ⟨c, List.mem_toFinset.mpr hc, ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨f, ?_, hxf⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hf_list, decide_eq_true ⟨h1, h2⟩⟩
  have hcs_nodup : cs.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    refine hcs_sep.imp fun {c₁ c₂} hlt hEq ↦ ?_
    subst hEq
    exact lt_asymm c₁.lo_lt_hi hlt
  rw [busyTime_single_machine J _ 0 (fun _ ↦ rfl)]
  have hv_rhs :
      volume (⋃ c ∈ cs.toFinset,
        ⋃ f ∈ (res.1.filter fun f ↦ decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)).toFinset,
          Ico ((J f).deadline - 1) ((J f).deadline + α)) ≠ ⊤ := by
    refine ne_of_lt (measure_biUnion_lt_top cs.toFinset.finite_toSet fun c _ ↦ ?_)
    exact lt_top_iff_ne_top.mpr (volume_biUnion_Ico_ne_top _ _ _)
  calc span (⋃ j : Fin n, jobInterval J ((unboundedUniformAlg hα0).run J hJ) j)
      ≤ span (⋃ f ∈ res.1.toFinset, Ico ((J f).deadline - 1) ((J f).deadline + α)) :=
        span_mono_of_ne_top hALG_sub (volume_biUnion_Ico_ne_top _ _ _)
    _ ≤ span (⋃ c ∈ cs.toFinset,
          ⋃ f ∈ (res.1.filter fun f ↦ decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)).toFinset,
            Ico ((J f).deadline - 1) ((J f).deadline + α)) :=
        span_mono_of_ne_top hF_cov_by_cs hv_rhs
    _ ≤ ∑ c ∈ cs.toFinset,
          span (⋃ f ∈ (res.1.filter fun f ↦
            decide (c.lo ≤ S.start f ∧ S.start f + 1 ≤ c.hi)).toFinset,
            Ico ((J f).deadline - 1) ((J f).deadline + α)) :=
        span_biUnion_finset_le _ _ fun _ _ ↦ volume_biUnion_Ico_ne_top _ _ _
    _ ≤ ∑ c ∈ cs.toFinset, (2 * c.length) :=
        Finset.sum_le_sum fun c hc ↦ hcomp_bound c (List.mem_toFinset.mp hc)
    _ = 2 * ∑ c ∈ cs.toFinset, c.length := (Finset.mul_sum _ _ _).symm
    _ = 2 * (cs.map IntervalComponent.length).sum := by rw [List.sum_toFinset _ hcs_nodup]
    _ ≤ 2 * busyTime J S := by linarith

/-- Scaled version of `UnboundedUniform(α)` for arbitrary uniform processing time `p > 0`
and parameter `α ∈ [0, 1]`. -/
public noncomputable def unboundedUniformAlgUniform {p α : ℝ} (hp : 0 < p) (hα0 : 0 ≤ α) :
    OnlineAlgorithm ⊤ 0 (IsUniform p) where
  run J hJ :=
    scaleSchedule p ((unboundedUniformAlg hα0).run
      (scaleInstance (inv_pos.mpr hp) J) (isUniform_scaleInstance hp hJ))
  feasible J hJ := by
    have hinv := inv_pos.mpr hp
    have hfeas := (unboundedUniformAlg hα0).feasible
      (scaleInstance hinv J) (isUniform_scaleInstance hp hJ)
    have hfeas' :=
      (isFeasible_scale_iff hp (scaleInstance hinv J)
        ((unboundedUniformAlg hα0).run _ (isUniform_scaleInstance hp hJ))).mpr hfeas
    rwa [scaleInstance_mul_inv hp J] at hfeas'
  causal h J₁ J₂ hJ₁ hJ₂ t hpref hnew i := by
    have hinv := inv_pos.mpr hp
    have hp0 : p ≠ 0 := ne_of_gt hp
    have hct := (unboundedUniformAlg hα0).causal h
      (scaleInstance hinv J₁) (scaleInstance hinv J₂)
      (isUniform_scaleInstance hp hJ₁) (isUniform_scaleInstance hp hJ₂) (p⁻¹ * t)
      (fun k ↦ by rw [scaleInstance_apply, scaleInstance_apply, hpref k])
      (fun j hj ↦ by
        rw [scaleInstance_apply, scaleJob_release, add_zero]
        have := hnew j hj; rw [add_zero] at this
        exact mul_lt_mul_of_pos_left this hinv)
      i
    simp only [scaleSchedule_start, scaleSchedule_machine]
    have hle_iff : ∀ u : ℝ, p * u ≤ t ↔ u ≤ p⁻¹ * t := fun u ↦ by
      constructor
      · intro h1
        simpa [inv_mul_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hinv)
      · intro h1
        simpa [mul_inv_cancel_left₀ hp0] using mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
    rw [hle_iff, hle_iff]
    refine ⟨hct.1, fun h1 ↦ ?_⟩
    rcases hct.2 h1 with ⟨hs, hm⟩
    exact ⟨by rw [hs], hm⟩

/-- `UnboundedUniform(α)` is `2`-competitive for arbitrary uniform processing time `p > 0`
and `α ∈ [0, 1]`. -/
public theorem unboundedUniformAlgUniform_two_competitive {p α : ℝ} (hp : 0 < p)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (unboundedUniformAlgUniform hp hα0).IsCompetitive 2 := by
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J hJ S hS
  have hinv := inv_pos.mpr hp
  have hp0 : p ≠ 0 := ne_of_gt hp
  have hS_sc : IsFeasible ⊤ (scaleInstance hinv J) (scaleSchedule p⁻¹ S) :=
    (isFeasible_scale_iff hinv J S).mpr hS
  have hbound := (unboundedUniformAlg_two_competitive hα0 hα1).bound
    (scaleInstance hinv J) (isUniform_scaleInstance hp hJ) (scaleSchedule p⁻¹ S) hS_sc
  have hbt1 : busyTime J ((unboundedUniformAlgUniform hp hα0).run J hJ) =
      p * busyTime (scaleInstance hinv J)
        ((unboundedUniformAlg hα0).run (scaleInstance hinv J) (isUniform_scaleInstance hp hJ)) := by
    have h := busyTime_scale hp (scaleInstance hinv J)
      ((unboundedUniformAlg hα0).run _ (isUniform_scaleInstance hp hJ))
    rwa [scaleInstance_mul_inv hp J] at h
  have hbt2 : busyTime (scaleInstance hinv J) (scaleSchedule p⁻¹ S) = p⁻¹ * busyTime J S :=
    busyTime_scale hinv J S
  rw [hbt1]
  rw [hbt2] at hbound
  have := mul_le_mul_of_nonneg_left hbound (le_of_lt hp)
  simpa [mul_left_comm, mul_inv_cancel_left₀ hp0] using this

/-- Theorem (`thm:unbounded_uniform`, `main.tex:231-233`):
The online busy time scheduling problem with unbounded parallelism and uniform processing
time `p > 0` admits a tight `2`-competitive online algorithm: there exists a `2`-competitive
online algorithm, and no online algorithm has competitive ratio strictly less than `2`. -/
public theorem unbounded_uniform_tight {p : ℝ} (hp : 0 < p) :
    (∃ A : OnlineAlgorithm ⊤ 0 (IsUniform p), A.IsCompetitive 2) ∧
    (∀ A : OnlineAlgorithm ⊤ 0 (IsUniform p), ∀ c < 2, ¬ A.IsCompetitive c) :=
  ⟨⟨unboundedUniformAlgUniform hp le_rfl,
    unboundedUniformAlgUniform_two_competitive hp le_rfl (by norm_num)⟩,
   fun A _ hc ↦ unbounded_uniform_lower_bound hp A hc⟩

end Papers.arxiv_2405_08595
