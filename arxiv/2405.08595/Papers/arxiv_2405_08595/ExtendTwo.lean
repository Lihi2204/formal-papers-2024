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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 Prerequisite — Unbounded `5`-Competitive `Extend(2)` and Job Fixing

Formalization of the `5`-competitive `0`-lookahead online algorithm `Extend(2)` of
Koehler and Khuller (WADS 2017) for unbounded parallelism (`g = ⊤`) with arbitrary processing
times, together with the rigid job-fixing reduction `fixInstance` used in Section 3.2
(`main.tex:479, 557-567`) of "Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers
and G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main definitions

- `extendTwoAlg`: `0`-lookahead unbounded-parallelism online algorithm `Extend(2)`.
- `fixInstance`: Converts a flexible job instance `J` into a rigid job instance by fixing each
  job to its execution interval under `extendTwoAlg`.

## Main results

- `extendTwoAlg_five_competitive`: `extendTwoAlg` is `5`-competitive for unbounded parallelism
  and arbitrary processing times.
- `isRigidInstance_fixInstance`, `maxProcLe_fixInstance`, `totalLoad_fixInstance`,
  `fixInstance_causal_prefix`: Properties transferring competitiveness and lookahead causality
  from `fixInstance J` to `J`.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Minimum Start-Deadline Selection and Batch Definition -/

private lemma pickMinStartD_tied_nonempty {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) :
    let _ := Classical.decEq ℝ
    (U.filter fun j ↦
      (J j).startDeadline = (U.image fun k ↦ (J k).startDeadline).min' (hU.image _)).Nonempty := by
  classical
  have hmem := Finset.min'_mem (U.image fun k ↦ (J k).startDeadline) (hU.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjd⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjd⟩⟩

private noncomputable def pickMinStartD {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : Fin n :=
  let _ := Classical.decEq ℝ
  (U.filter fun j ↦
    (J j).startDeadline = (U.image fun k ↦ (J k).startDeadline).min' (hU.image _)).min'
    (pickMinStartD_tied_nonempty J U hU)

private lemma pickMinStartD_mem {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) : pickMinStartD J U hU ∈ U := by
  let _ := Classical.decEq ℝ
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (pickMinStartD_tied_nonempty J U hU))).1

private lemma pickMinStartD_le {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U) :
    (J (pickMinStartD J U hU)).startDeadline ≤ (J j).startDeadline := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinStartD_tied_nonempty J U hU)
  have heq : (J (pickMinStartD J U hU)).startDeadline =
      (U.image fun k ↦ (J k).startDeadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  rw [heq]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)

private lemma pickMinStartD_tie {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) {j : Fin n} (hj : j ∈ U)
    (heq : (J j).startDeadline = (J (pickMinStartD J U hU)).startDeadline) :
    (pickMinStartD J U hU).val ≤ j.val := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMinStartD_tied_nonempty J U hU)
  have hmin : (J (pickMinStartD J U hU)).startDeadline =
      (U.image fun k ↦ (J k).startDeadline).min' (hU.image _) := (Finset.mem_filter.mp hmem).2
  exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, heq.trans hmin⟩)

/-- Jobs in `U` absorbed into the extension window `[sf, R)` of a flag job starting at `sf`. -/
private noncomputable def extendBatch {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (sf R : ℝ) : Finset (Fin n) :=
  let _ := Classical.decPred fun j : Fin n ↦ max (J j).release sf + (J j).proc ≤ R
  U.filter fun j ↦ max (J j).release sf + (J j).proc ≤ R

private lemma mem_extendBatch {n : ℕ} {J : JobInstance n} {U : Finset (Fin n)} {sf R : ℝ}
    {j : Fin n} :
    j ∈ extendBatch J U sf R ↔ j ∈ U ∧ max (J j).release sf + (J j).proc ≤ R := by
  let _ := Classical.decPred fun x : Fin n ↦ max (J x).release sf + (J x).proc ≤ R
  exact Finset.mem_filter

private lemma flag_mem_extendBatch {n : ℕ} (J : JobInstance n) (U : Finset (Fin n))
    (hU : U.Nonempty) :
    let f := pickMinStartD J U hU
    f ∈ extendBatch J U (J f).startDeadline ((J f).startDeadline + 2 * (J f).proc) := by
  intro f
  rw [mem_extendBatch]
  refine ⟨pickMinStartD_mem J U hU, ?_⟩
  have hrel : (J f).release ≤ (J f).startDeadline := (J f).release_le_startDeadline
  rw [max_eq_right hrel]
  linarith [(J f).proc_pos]

/-! ### Recursive Execution of `Extend(2)` -/

/-- Recursive execution of `Extend(2)`: pick the remaining job `f ∈ U` with smallest
`startDeadline`, open `[sf, sf + 2 * p_f)`, schedule every `j ∈ U` fitting inside `[sf, sf + 2 p_f)`
at `max r_j sf`, and recurse on the remaining jobs. -/
private noncomputable def extendTwoRun {n : ℕ} (J : JobInstance n) (U : Finset (Fin n)) :
    List (Fin n) × (Fin n → ℝ) :=
  if hU : U.Nonempty then
    let f := pickMinStartD J U hU
    let sf := (J f).startDeadline
    let batch := extendBatch J U sf (sf + 2 * (J f).proc)
    let recRes := extendTwoRun J (U \ batch)
    (f :: recRes.1, fun x ↦ if x ∈ batch then max (J x).release sf else recRes.2 x)
  else ([], fun _ ↦ 0)
termination_by U.card
decreasing_by
  have hf_U : pickMinStartD J U hU ∈ U := pickMinStartD_mem J U hU
  have hf_b : pickMinStartD J U hU ∈ extendBatch J U (J (pickMinStartD J U hU)).startDeadline
      ((J (pickMinStartD J U hU)).startDeadline + 2 * (J (pickMinStartD J U hU)).proc) :=
    flag_mem_extendBatch J U hU
  exact Finset.card_lt_card
    (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
      ⟨pickMinStartD J U hU, hf_U, fun hm ↦ (Finset.mem_sdiff.mp hm).2 hf_b⟩)

/-- Structural invariants of `extendTwoRun`: feasibility, flag coverage, pairwise non-absorption
between consecutive flag jobs, and start-time lower bound for causality. -/
private lemma extendTwoRun_spec {n : ℕ} (J : JobInstance n) :
    ∀ (k : ℕ) (U : Finset (Fin n)), U.card = k →
      let res := extendTwoRun J U
      -- (1) All flag jobs lie in `U`
      (∀ f ∈ res.1, f ∈ U) ∧
      -- (2) Pairwise monotone start deadlines and non-absorption
      res.1.Pairwise (fun f₁ f₂ ↦
        (J f₁).startDeadline ≤ (J f₂).startDeadline ∧
        (J f₁).startDeadline + 2 * (J f₁).proc <
          max (J f₂).release (J f₁).startDeadline + (J f₂).proc) ∧
      -- (3) Feasibility and flag-window coverage for every `j ∈ U`
      (∀ j ∈ U,
        (J j).release ≤ res.2 j ∧ res.2 j + (J j).proc ≤ (J j).deadline ∧
        ∃ f ∈ res.1, (J f).startDeadline ≤ res.2 j ∧
          res.2 j + (J j).proc ≤ (J f).startDeadline + 2 * (J f).proc) ∧
      -- (4) Strict lower bound on start times for `0`-lookahead causality
      (∀ j ∈ U, ∀ t : ℝ, (∀ u ∈ U, t < (J u).startDeadline) → t < res.2 j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U hk
    by_cases hU : U.Nonempty
    · let f := pickMinStartD J U hU
      let sf := (J f).startDeadline
      let R := sf + 2 * (J f).proc
      let batch := extendBatch J U sf R
      have hf_U : f ∈ U := pickMinStartD_mem J U hU
      have hf_b : f ∈ batch := flag_mem_extendBatch J U hU
      have hcard_lt : (U \ batch).card < k := by
        rw [← hk]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
            ⟨f, hf_U, fun hm ↦ (Finset.mem_sdiff.mp hm).2 hf_b⟩)
      rcases ih (U \ batch).card hcard_lt (U \ batch) rfl with ⟨ih1, ih2, ih3, ih4⟩
      have hunf1 : (extendTwoRun J U).1 = f :: (extendTwoRun J (U \ batch)).1 := by
        conv_lhs => rw [extendTwoRun]
        simp only [hU, ↓reduceDIte]; rfl
      have hunf2 : ∀ x, (extendTwoRun J U).2 x =
          if x ∈ batch then max (J x).release sf else (extendTwoRun J (U \ batch)).2 x := by
        intro x; conv_lhs => rw [extendTwoRun]
        simp only [hU, ↓reduceDIte]; rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro g hg; rw [hunf1] at hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hf_U
        · exact (Finset.mem_sdiff.mp (ih1 g hg')).1
      · rw [hunf1, List.pairwise_cons]
        refine ⟨fun g hg ↦ ?_, ih2⟩
        have hg_sd : g ∈ U \ batch := ih1 g hg
        rcases Finset.mem_sdiff.mp hg_sd with ⟨hgU, hgnb⟩
        refine ⟨pickMinStartD_le J U hU hgU, ?_⟩
        by_contra hle
        exact hgnb (mem_extendBatch.mpr ⟨hgU, le_of_not_gt hle⟩)
      · intro j hj
        rw [hunf2 j]
        by_cases hjb : j ∈ batch
        · simp only [hjb, ↓reduceIte]
          have hfit := (mem_extendBatch.mp hjb).2
          have hle_sd : sf ≤ (J j).startDeadline := pickMinStartD_le J U hU hj
          have hrel_sd : (J j).release ≤ (J j).startDeadline := (J j).release_le_startDeadline
          have hmax_le : max (J j).release sf ≤ (J j).startDeadline := max_le hrel_sd hle_sd
          refine ⟨le_max_left _ _, ?_, f, by rw [hunf1]; exact List.mem_cons_self ..,
            le_max_right _ _, hfit⟩
          rw [Job.startDeadline_eq] at hmax_le
          linarith
        · simp only [hjb, ↓reduceIte]
          rcases ih3 j (Finset.mem_sdiff.mpr ⟨hj, hjb⟩) with ⟨h1, h2, g, hg, h3, h4⟩
          exact ⟨h1, h2, g, by rw [hunf1]; exact List.mem_cons_of_mem _ hg, h3, h4⟩
      · intro j hj t ht
        rw [hunf2 j]
        by_cases hjb : j ∈ batch
        · simp only [hjb, ↓reduceIte]
          exact lt_of_lt_of_le (ht f hf_U) (le_max_right _ _)
        · simp only [hjb, ↓reduceIte]
          exact ih4 j (Finset.mem_sdiff.mpr ⟨hj, hjb⟩) t
            (fun u hu ↦ ht u (Finset.mem_sdiff.mp hu).1)
    · have hunf1 : (extendTwoRun J U).1 = [] := by
        rw [extendTwoRun]; simp only [hU, ↓reduceDIte]
      simp only [Finset.not_nonempty_iff_eq_empty] at hU
      subst hU
      refine ⟨by rw [hunf1]; simp, by rw [hunf1]; exact List.Pairwise.nil, by simp, by simp⟩

/-- `0`-lookahead prefix causality of `extendTwoRun`. -/
private lemma extendTwoRun_causal {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂) (t : ℝ)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i)
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t < (J₂ j).release) :
    ∀ (k : ℕ) (U₁ : Finset (Fin n₁)) (U₂ : Finset (Fin n₂)),
      U₁.card = k →
      (∀ i : Fin n₁, i ∈ U₁ ↔ Fin.castLE h i ∈ U₂) →
      ∀ i ∈ U₁,
        ((extendTwoRun J₁ U₁).2 i ≤ t ↔ (extendTwoRun J₂ U₂).2 (Fin.castLE h i) ≤ t) ∧
        ((extendTwoRun J₁ U₁).2 i ≤ t →
          (extendTwoRun J₂ U₂).2 (Fin.castLE h i) = (extendTwoRun J₁ U₁).2 i) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U₁ U₂ hk hagree
    have hno_early_new : ∀ j : Fin n₂, (J₂ j).startDeadline ≤ t → j.val < n₁ := by
      intro j hdj
      by_contra hge
      have h1 := hnew j (Nat.le_of_not_lt hge)
      have h2 := (J₂ j).release_le_startDeadline
      linarith
    by_cases hex : ∃ u ∈ U₁, (J₁ u).startDeadline ≤ t
    · have hU₁ : U₁.Nonempty := by rcases hex with ⟨u, hu, _⟩; exact ⟨u, hu⟩
      let f₁ := pickMinStartD J₁ U₁ hU₁
      have hf₁_U₁ : f₁ ∈ U₁ := pickMinStartD_mem J₁ U₁ hU₁
      have hf₁_le : (J₁ f₁).startDeadline ≤ t := by
        rcases hex with ⟨u, hu, hdu⟩; linarith [pickMinStartD_le J₁ U₁ hU₁ hu]
      have hf₁_U₂ : Fin.castLE h f₁ ∈ U₂ := (hagree f₁).mp hf₁_U₁
      have hU₂ : U₂.Nonempty := ⟨Fin.castLE h f₁, hf₁_U₂⟩
      have hf₂_eq : pickMinStartD J₂ U₂ hU₂ = Fin.castLE h f₁ := by
        set f₂ := pickMinStartD J₂ U₂ hU₂
        have hd2_le : (J₂ f₂).startDeadline ≤ (J₁ f₁).startDeadline := by
          simpa [hpref f₁] using pickMinStartD_le J₂ U₂ hU₂ hf₁_U₂
        have hf₂_lt : f₂.val < n₁ := hno_early_new f₂ (by linarith)
        let f₂' : Fin n₁ := ⟨f₂.val, hf₂_lt⟩
        have hcast : Fin.castLE h f₂' = f₂ := Fin.ext rfl
        have hf₂'_U₁ : f₂' ∈ U₁ :=
          (hagree f₂').mpr (by rw [hcast]; exact pickMinStartD_mem J₂ U₂ hU₂)
        have hjeq : J₂ f₂ = J₁ f₂' := by rw [← hcast, hpref f₂']
        have hd1_le : (J₁ f₁).startDeadline ≤ (J₁ f₂').startDeadline :=
          pickMinStartD_le J₁ U₁ hU₁ hf₂'_U₁
        have hd_eq : (J₁ f₂').startDeadline = (J₁ f₁).startDeadline :=
          le_antisymm (by rwa [← hjeq]) hd1_le
        have hv1 : f₁.val ≤ f₂'.val := pickMinStartD_tie J₁ U₁ hU₁ hf₂'_U₁ hd_eq
        have hv2 : f₂.val ≤ (Fin.castLE h f₁).val :=
          pickMinStartD_tie J₂ U₂ hU₂ hf₁_U₂ (by rw [hpref f₁, hjeq, hd_eq])
        exact Fin.ext (by simp only [Fin.val_castLE] at hv2 ⊢; dsimp [f₂'] at hv1; omega)
      let sf := (J₁ f₁).startDeadline
      let R := sf + 2 * (J₁ f₁).proc
      let batch₁ := extendBatch J₁ U₁ sf R
      let batch₂ := extendBatch J₂ U₂ sf R
      have hbatch_agree : ∀ i : Fin n₁, i ∈ batch₁ ↔ Fin.castLE h i ∈ batch₂ := fun i ↦ by
        simp only [batch₁, batch₂, mem_extendBatch, hagree i, hpref i]
      have hsd_agree : ∀ i : Fin n₁, i ∈ U₁ \ batch₁ ↔ Fin.castLE h i ∈ U₂ \ batch₂ := fun i ↦ by
        simp only [Finset.mem_sdiff, hagree i, hbatch_agree i]
      have hunf1 : ∀ x, (extendTwoRun J₁ U₁).2 x =
          if x ∈ batch₁ then max (J₁ x).release sf else (extendTwoRun J₁ (U₁ \ batch₁)).2 x := by
        intro x; conv_lhs => rw [extendTwoRun]
        simp only [hU₁, ↓reduceDIte]; rfl
      have hunf2 : ∀ x, (extendTwoRun J₂ U₂).2 x =
          if x ∈ batch₂ then max (J₂ x).release sf else (extendTwoRun J₂ (U₂ \ batch₂)).2 x := by
        intro x; conv_lhs => rw [extendTwoRun]
        simp only [hU₂, ↓reduceDIte, hf₂_eq, hpref f₁]; rfl
      have hcard_lt : (U₁ \ batch₁).card < k := by
        rw [← hk]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.mpr
            ⟨f₁, hf₁_U₁, fun hm ↦ (Finset.mem_sdiff.mp hm).2 (flag_mem_extendBatch J₁ U₁ hU₁)⟩)
      intro i hiU₁
      rw [hunf1 i, hunf2 (Fin.castLE h i)]
      by_cases hib : i ∈ batch₁
      · have hib2 : Fin.castLE h i ∈ batch₂ := (hbatch_agree i).mp hib
        simp only [hib, hib2, ↓reduceIte, hpref i]
        exact ⟨trivial, fun _ ↦ trivial⟩
      · have hib2 : Fin.castLE h i ∉ batch₂ := fun h2 ↦ hib ((hbatch_agree i).mpr h2)
        simp only [hib, hib2, ↓reduceIte]
        exact ih _ hcard_lt (U₁ \ batch₁) (U₂ \ batch₂) rfl hsd_agree i
          (Finset.mem_sdiff.mpr ⟨hiU₁, hib⟩)
    · push Not at hex
      have htU₂ : ∀ u ∈ U₂, t < (J₂ u).startDeadline := by
        intro u hu
        by_contra hle
        have hlt := hno_early_new u (le_of_not_gt hle)
        let u' : Fin n₁ := ⟨u.val, hlt⟩
        have hcast : Fin.castLE h u' = u := Fin.ext rfl
        have hu'U₁ : u' ∈ U₁ := (hagree u').mpr (by rw [hcast]; exact hu)
        have := hex u' hu'U₁
        rw [← hpref u', hcast] at this; linarith
      intro i hiU₁
      have h1 : t < (extendTwoRun J₁ U₁).2 i :=
        (extendTwoRun_spec J₁ U₁.card U₁ rfl).2.2.2 i hiU₁ t hex
      have h2 : t < (extendTwoRun J₂ U₂).2 (Fin.castLE h i) :=
        (extendTwoRun_spec J₂ U₂.card U₂ rfl).2.2.2 (Fin.castLE h i) ((hagree i).mp hiU₁) t htU₂
      exact ⟨⟨fun h' ↦ absurd h' (not_le_of_gt h1), fun h' ↦ absurd h' (not_le_of_gt h2)⟩,
        fun h' ↦ absurd h' (not_le_of_gt h1)⟩

/-! ### `Extend(2)` as a `0`-Lookahead Online Algorithm and `5`-Competitiveness -/

/-- The `5`-competitive `0`-lookahead online algorithm `Extend(2)` of Koehler and Khuller (2017)
for unbounded parallelism (`g = ⊤`) and arbitrary flexible jobs. -/
public noncomputable def extendTwoAlg : OnlineAlgorithm ⊤ 0 (fun _ ↦ True) where
  run J _ :=
    { start := (extendTwoRun J Finset.univ).2
      machine := fun _ ↦ 0 }
  feasible J _ := by
    rw [isFeasible_top_iff]
    have hspec := extendTwoRun_spec J _ Finset.univ rfl
    exact ⟨fun j ↦ (hspec.2.2.1 j (Finset.mem_univ j)).1,
      fun j ↦ (hspec.2.2.1 j (Finset.mem_univ j)).2.1⟩
  causal h J₁ J₂ _ _ t hpref hnew i := by
    have hc := extendTwoRun_causal h J₁ J₂ t hpref (fun j hj ↦ by simpa using hnew j hj)
      _ Finset.univ Finset.univ rfl (fun _ ↦ by simp) i (Finset.mem_univ i)
    exact ⟨hc.1, fun h1 ↦ ⟨hc.2 h1, rfl⟩⟩

/-- Geometric growth helper for Group 2 flag jobs: if `2 * p_x < p_y` pairwise along a
nonempty list `L`, then `2 * p_{head} + 2 * ∑_{x ∈ L} p_x ≤ 4 * p_{last}`. -/
private lemma geom_double_sum_le {n : ℕ} (J : JobInstance n) :
    ∀ (L : List (Fin n)) (hL : L ≠ []),
      L.Pairwise (fun a b ↦ 2 * (J a).proc < (J b).proc) →
      2 * (J (L.head hL)).proc + 2 * (L.map fun x ↦ (J x).proc).sum ≤
        4 * (J (L.getLast hL)).proc
  | [], hL, _ => absurd rfl hL
  | [x], _, _ => by simp; linarith
  | x :: y :: tl, _, hpw => by
    have hxy : 2 * (J x).proc < (J y).proc :=
      (List.pairwise_cons.mp hpw).1 y (List.mem_cons_self ..)
    have htl : (y :: tl).Pairwise (fun a b ↦ 2 * (J a).proc < (J b).proc) :=
      (List.pairwise_cons.mp hpw).2
    have hih := geom_double_sum_le J (y :: tl) (List.cons_ne_nil y tl) htl
    simp only [List.head_cons, List.map_cons, List.sum_cons,
      List.getLast_cons (List.cons_ne_nil y tl)] at hih ⊢
    linarith

/-- Koehler–Khuller (2017) `5`-competitiveness theorem for `Extend(2)` under unbounded
parallelism and arbitrary processing times. -/
public theorem extendTwoAlg_five_competitive : extendTwoAlg.IsCompetitive 5 := by
  classical
  rw [OnlineAlgorithm.isCompetitive_iff]
  intro n J _ Sstar hSstar
  have hspec := extendTwoRun_spec J _ Finset.univ rfl
  set flags := (extendTwoRun J Finset.univ).1
  -- Decompose the optimal single-machine span into separated connected components `cs`.
  rcases exists_interval_components (Finset.univ : Finset (Fin n)) Sstar.start
      (fun j ↦ Sstar.start j + (J j).proc) (fun j _ ↦ by linarith [(J j).proc_pos]) with
    ⟨cs, _, _, hcs_in, hcs_span⟩
  have hcs_sum_le : (cs.map IntervalComponent.length).sum ≤ busyTime J Sstar := by
    have hcol := busyTime_collapseToSingle_le J Sstar
    rw [busyTime_single_machine J Sstar.collapseToSingle 0
      (fun j ↦ Schedule.collapseToSingle_machine Sstar j)] at hcol
    have heq : (⋃ j : Fin n, jobInterval J Sstar.collapseToSingle j) =
        ⋃ j ∈ (Finset.univ : Finset (Fin n)), Ico (Sstar.start j) (Sstar.start j + (J j).proc) := by
      ext x; simp [mem_jobInterval, Schedule.collapseToSingle_start]
    rw [heq, hcs_span] at hcol
    exact hcol
  -- Assign every job to an optimal component containing its optimal execution interval.
  choose compOf hcomp_mem hcomp_lo hcomp_hi using fun j : Fin n ↦ hcs_in j (Finset.mem_univ j)
  -- For each component `c ∈ cs`, bound the span of flag windows assigned to `c` by `5 * c.length`.
  let win (f : Fin n) : Set ℝ := Ico (J f).startDeadline ((J f).startDeadline + 2 * (J f).proc)
  have hcomp_bound : ∀ c ∈ cs,
      span (⋃ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c), win f) ≤ 5 * c.length := by
    intro c _
    let Fc : List (Fin n) := flags.filter fun f ↦ decide (compOf f = c)
    have hFc_mem : ∀ f, f ∈ Fc ↔ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c) := fun f ↦ by
      simp [Fc, List.mem_filter, Finset.mem_filter, List.mem_toFinset]
    have hFc_pw : Fc.Pairwise (fun f₁ f₂ ↦
        (J f₁).startDeadline ≤ (J f₂).startDeadline ∧
        (J f₁).startDeadline + 2 * (J f₁).proc <
          max (J f₂).release (J f₁).startDeadline + (J f₂).proc) :=
      hspec.2.1.filter _
    have hFc_props : ∀ f ∈ Fc, c.lo ≤ (J f).startDeadline ∧ (J f).release < c.hi ∧
        (J f).proc ≤ c.length := by
      intro f hf
      have hce : compOf f = c := of_decide_eq_true (List.mem_filter.mp hf).2
      have hlo : c.lo ≤ Sstar.start f := hce ▸ hcomp_lo f
      have hhi : Sstar.start f + (J f).proc ≤ c.hi := hce ▸ hcomp_hi f
      have hrel : (J f).release ≤ Sstar.start f := hSstar.release_le f
      have hsd : Sstar.start f ≤ (J f).startDeadline := hSstar.start_le_startDeadline f
      have hpos : 0 < (J f).proc := (J f).proc_pos
      rw [IntervalComponent.length_eq]
      exact ⟨le_trans hlo hsd, by linarith, by linarith⟩
    -- Partition `Fc` into Group 1 (`sf ≤ c.hi`) and Group 2 (`c.hi < sf`).
    let G₁ : List (Fin n) := Fc.filter fun f ↦ decide ((J f).startDeadline ≤ c.hi)
    let G₂ : List (Fin n) := Fc.filter fun f ↦ decide (c.hi < (J f).startDeadline)
    have hG₂_pw : G₂.Pairwise (fun a b ↦ 2 * (J a).proc < (J b).proc) := by
      have hpw2 := hFc_pw.filter (fun f ↦ decide (c.hi < (J f).startDeadline))
      refine hpw2.imp_of_mem fun {a b} ha hb hab ↦ ?_
      have ha_gt : c.hi < (J a).startDeadline := of_decide_eq_true (List.mem_filter.mp ha).2
      have hb_rel : (J b).release < c.hi := (hFc_props b (List.mem_filter.mp hb).1).2.1
      have hmax : max (J b).release (J a).startDeadline = (J a).startDeadline :=
        max_eq_right (le_of_lt (lt_trans hb_rel ha_gt))
      have hlt := hab.2
      rw [hmax] at hlt
      linarith
    have hG₂_span : span (⋃ f ∈ G₂.toFinset, win f) ≤
        2 * (G₂.map fun f ↦ (J f).proc).sum := by
      have hle1 : span (⋃ f ∈ G₂.toFinset, win f) ≤ ∑ f ∈ G₂.toFinset, span (win f) :=
        span_biUnion_finset_le _ _ fun f _ ↦ by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
      have hle2 : ∑ f ∈ G₂.toFinset, span (win f) =
          ∑ f ∈ G₂.toFinset, 2 * (J f).proc :=
        Finset.sum_congr rfl fun f _ ↦ by
          rw [span_Ico_of_le (by linarith [(J f).proc_pos])]; ring
      have hnd : G₂.Nodup := by
        rw [List.nodup_iff_pairwise_ne]
        refine hG₂_pw.imp fun {a b} hlt heq ↦ ?_
        subst heq; linarith [(J a).proc_pos]
      rw [hle2, ← Finset.mul_sum, List.sum_toFinset _ hnd] at hle1
      exact hle1
    have hG₂_sum_le : ∀ (hG₂ : G₂ ≠ []),
        2 * (J (G₂.head hG₂)).proc + 2 * (G₂.map fun f ↦ (J f).proc).sum ≤ 4 * c.length := by
      intro hG₂
      have h1 := geom_double_sum_le J G₂ hG₂ hG₂_pw
      have hlast_mem : G₂.getLast hG₂ ∈ Fc := (List.mem_filter.mp (List.getLast_mem hG₂)).1
      have hlast_le : (J (G₂.getLast hG₂)).proc ≤ c.length := (hFc_props _ hlast_mem).2.2
      linarith
    have hunion_split :
        (⋃ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c), win f) =
        (⋃ f ∈ G₁.toFinset, win f) ∪ (⋃ f ∈ G₂.toFinset, win f) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, List.mem_toFinset, G₁, G₂, List.mem_filter,
        decide_eq_true_eq, ← hFc_mem]
      constructor
      · rintro ⟨f, hf, hxf⟩
        by_cases hle : (J f).startDeadline ≤ c.hi
        · exact Or.inl ⟨f, ⟨hf, hle⟩, hxf⟩
        · exact Or.inr ⟨f, ⟨hf, lt_of_not_ge hle⟩, hxf⟩
      · rintro (⟨f, ⟨hf, _⟩, hxf⟩ | ⟨f, ⟨hf, _⟩, hxf⟩) <;> exact ⟨f, hf, hxf⟩
    have hv1 : volume (⋃ f ∈ G₁.toFinset, win f) ≠ ⊤ :=
      volume_biUnion_Ico_ne_top _ _ _
    have hv2 : volume (⋃ f ∈ G₂.toFinset, win f) ≠ ⊤ :=
      volume_biUnion_Ico_ne_top _ _ _
    rw [hunion_split]
    have hsplit_le := span_union_le hv1 hv2
    by_cases hG₁_ne : G₁.toFinset.Nonempty
    · -- Group 1 nonempty: maximize right endpoint `R₁ = sf + 2 p_f` over `G₁`.
      rcases Finset.exists_max_image G₁.toFinset (fun f ↦ (J f).startDeadline + 2 * (J f).proc)
          hG₁_ne with ⟨gstar, hgstar_mem, hgstar_max⟩
      let R₁ := (J gstar).startDeadline + 2 * (J gstar).proc
      have hgstar_G₁ : gstar ∈ G₁ := List.mem_toFinset.mp hgstar_mem
      have hgstar_Fc : gstar ∈ Fc := (List.mem_filter.mp hgstar_G₁).1
      have hgstar_le_hi : (J gstar).startDeadline ≤ c.hi :=
        of_decide_eq_true (List.mem_filter.mp hgstar_G₁).2
      have hG₁_sub : (⋃ f ∈ G₁.toFinset, win f) ⊆ Ico c.lo R₁ := by
        intro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨f, hf, hxf⟩
        have hf_Fc : f ∈ Fc := (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
        exact ⟨le_trans (hFc_props f hf_Fc).1 hxf.1, lt_of_lt_of_le hxf.2 (hgstar_max f hf)⟩
      have hG₁_span : span (⋃ f ∈ G₁.toFinset, win f) ≤ R₁ - c.lo := by
        have h1 := span_mono_of_ne_top hG₁_sub
          (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        have hlo_le : c.lo ≤ R₁ := by
          have := (hFc_props gstar hgstar_Fc).1
          linarith [(J gstar).proc_pos]
        rwa [span_Ico_of_le hlo_le] at h1
      by_cases hG₂_empty : G₂ = []
      · have h20 : span (⋃ f ∈ G₂.toFinset, win f) = 0 := by simp [hG₂_empty]
        have hp_le : (J gstar).proc ≤ c.length := (hFc_props gstar hgstar_Fc).2.2
        have hlen_pos : 0 < c.length := c.length_pos
        dsimp only [R₁] at hG₁_span
        rw [IntervalComponent.length_eq] at hp_le hlen_pos ⊢
        linarith
      · let f₁ := G₂.head hG₂_empty
        have hf₁_G₂ : f₁ ∈ G₂ := List.head_mem hG₂_empty
        have hf₁_Fc : f₁ ∈ Fc := (List.mem_filter.mp hf₁_G₂).1
        have hf₁_gt_hi : c.hi < (J f₁).startDeadline :=
          of_decide_eq_true (List.mem_filter.mp hf₁_G₂).2
        have hf₁_rel : (J f₁).release < c.hi := (hFc_props f₁ hf₁_Fc).2.1
        -- `gstar` appears strictly before `f₁` in `Fc` since `s_{gstar} ≤ c.hi < s_{f₁}`.
        have hnonabs : R₁ < max (J f₁).release (J gstar).startDeadline + (J f₁).proc := by
          rcases List.getElem_of_mem hgstar_Fc with ⟨i, hi, hig⟩
          rcases List.getElem_of_mem hf₁_Fc with ⟨k, hk, hkf⟩
          by_cases hik : i < k
          · have hpw := List.pairwise_iff_getElem.mp hFc_pw i k hi hk hik
            rw [hig, hkf] at hpw; exact hpw.2
          · by_cases hki : k < i
            · have hpw := List.pairwise_iff_getElem.mp hFc_pw k i hk hi hki
              rw [hig, hkf] at hpw; linarith
            · have heq : i = k := by omega
              subst heq
              have : gstar = f₁ := hig.symm.trans hkf
              subst this; linarith
        have hmax_le : max (J f₁).release (J gstar).startDeadline ≤ c.hi :=
          max_le (le_of_lt hf₁_rel) hgstar_le_hi
        have hR₁_lt : R₁ - c.hi < (J f₁).proc := by linarith
        have hG₂_tot := hG₂_sum_le hG₂_empty
        have hp₁_pos : 0 < (J f₁).proc := (J f₁).proc_pos
        rw [IntervalComponent.length_eq] at hG₂_tot ⊢
        linarith
    · simp only [Finset.not_nonempty_iff_eq_empty] at hG₁_ne
      have h10 : span (⋃ f ∈ G₁.toFinset, win f) = 0 := by simp [hG₁_ne]
      by_cases hG₂_empty : G₂ = []
      · have h20 : span (⋃ f ∈ G₂.toFinset, win f) = 0 := by simp [hG₂_empty]
        linarith [c.length_pos]
      · have hG₂_tot := hG₂_sum_le hG₂_empty
        have hp₁_pos : 0 < (J (G₂.head hG₂_empty)).proc := (J _).proc_pos
        linarith [c.length_pos]
  -- Sum over all optimal components `c ∈ cs`.
  have hALG_le : busyTime J (extendTwoAlg.run J trivial) ≤
      span (⋃ c ∈ cs.toFinset, ⋃ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c), win f) := by
    rw [busyTime_single_machine J (extendTwoAlg.run J trivial) 0 (fun _ ↦ rfl)]
    refine span_mono_of_ne_top (fun x hx ↦ ?_) ?_
    · rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      rcases (hspec.2.2.1 j (Finset.mem_univ j)).2.2 with ⟨f, hf, hf1, hf2⟩
      rw [mem_jobInterval] at hxj
      refine Set.mem_iUnion₂.mpr ⟨compOf f, List.mem_toFinset.mpr (hcomp_mem f), ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨f, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hf, rfl⟩, ?_⟩
      exact ⟨le_trans hf1 hxj.1, lt_of_lt_of_le hxj.2 hf2⟩
    · refine ne_of_lt (measure_biUnion_lt_top cs.toFinset.finite_toSet fun c _ ↦ ?_)
      exact lt_top_iff_ne_top.mpr (volume_biUnion_Ico_ne_top _ _ _)
  have hsum_toFinset_le : ∑ c ∈ cs.toFinset, c.length ≤ (cs.map IntervalComponent.length).sum := by
    have haux : ∀ xs : List IntervalComponent,
        (∀ c ∈ xs, 0 ≤ c.length) →
        ∑ c ∈ xs.toFinset, c.length ≤ (xs.map IntervalComponent.length).sum := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hnn
        have htl := ih (fun c hc ↦ hnn c (List.mem_cons_of_mem _ hc))
        simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
        by_cases ha : a ∈ tl.toFinset
        · rw [Finset.insert_eq_of_mem ha]
          linarith [hnn a (List.mem_cons_self ..)]
        · rw [Finset.sum_insert ha]; linarith
    exact haux cs fun c _ ↦ le_of_lt c.length_pos
  calc busyTime J (extendTwoAlg.run J trivial)
      ≤ span (⋃ c ∈ cs.toFinset,
          ⋃ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c), win f) := hALG_le
    _ ≤ ∑ c ∈ cs.toFinset,
          span (⋃ f ∈ flags.toFinset.filter (fun f ↦ compOf f = c), win f) :=
        span_biUnion_finset_le _ _ fun c _ ↦ volume_biUnion_Ico_ne_top _ _ _
    _ ≤ ∑ c ∈ cs.toFinset, 5 * c.length :=
        Finset.sum_le_sum fun c hc ↦ hcomp_bound c (List.mem_toFinset.mp hc)
    _ = 5 * ∑ c ∈ cs.toFinset, c.length := by rw [← Finset.mul_sum]
    _ ≤ 5 * (cs.map IntervalComponent.length).sum := by linarith
    _ ≤ 5 * busyTime J Sstar := by linarith

/-! ### Rigid Job-Fixing Reduction (`fixInstance`) -/

/-- Fix each flexible job `j` of `J` to the rigid interval `[s_j, s_j + p_j)` produced by
`extendTwoAlg` (Section 3.2, `main.tex:479, 557-567`). -/
public noncomputable def fixInstance {n : ℕ} (J : JobInstance n) : JobInstance n :=
  let S := extendTwoAlg.run J trivial
  fun j ↦
    { release := S.start j
      deadline := S.start j + (J j).proc
      proc := (J j).proc
      proc_pos := (J j).proc_pos
      flexible := le_rfl }

public lemma fixInstance_release {n : ℕ} (J : JobInstance n) (j : Fin n) :
    (fixInstance J j).release = (extendTwoAlg.run J trivial).start j := by rfl

public lemma fixInstance_deadline {n : ℕ} (J : JobInstance n) (j : Fin n) :
    (fixInstance J j).deadline = (extendTwoAlg.run J trivial).start j + (J j).proc := by rfl

public lemma fixInstance_proc {n : ℕ} (J : JobInstance n) (j : Fin n) :
    (fixInstance J j).proc = (J j).proc := by rfl

public lemma isRigidInstance_fixInstance {n : ℕ} (J : JobInstance n) :
    IsRigidInstance (fixInstance J) := by
  rw [isRigidInstance_iff]
  intro j
  rw [Job.isRigid_iff, fixInstance_release, fixInstance_proc, fixInstance_deadline]

public lemma maxProcLe_fixInstance {P : ℝ} {n : ℕ} {J : JobInstance n} (hJ : MaxProcLe P J) :
    MaxProcLe P (fixInstance J) := by
  rw [maxProcLe_iff]
  intro j
  rw [fixInstance_proc]
  exact hJ.proc_le j

public lemma totalLoad_fixInstance {n : ℕ} (J : JobInstance n) :
    totalLoad (fixInstance J) = totalLoad J := by
  simp only [totalLoad_eq_sum, fixInstance_proc]

public lemma span_fixInstance_eq_busyTime_extendTwo {n : ℕ} (J : JobInstance n) :
    span (⋃ j : Fin n, Ico (fixInstance J j).release (fixInstance J j).deadline) =
      busyTime J (extendTwoAlg.run J trivial) := by
  rw [busyTime_single_machine J (extendTwoAlg.run J trivial) 0 (fun _ ↦ rfl)]
  congr 1
  ext x
  simp [mem_jobInterval, fixInstance_release, fixInstance_deadline]

public lemma isFeasible_of_fixInstance {g : ℕ∞} {n : ℕ} {J : JobInstance n} {S : Schedule n}
    (hS : IsFeasible g (fixInstance J) S) : IsFeasible g J S := by
  have hext := extendTwoAlg.feasible J trivial
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun m t ↦ ?_⟩
  · have h1 := hS.release_le j
    rw [fixInstance_release] at h1
    exact le_trans (hext.release_le j) h1
  · have h2 := hS.end_le_deadline j
    rw [fixInstance_proc, fixInstance_deadline] at h2
    exact le_trans h2 (hext.end_le_deadline j)
  · have hrun : runningOn J S m t = runningOn (fixInstance J) S m t := by
      ext j
      simp only [mem_runningOn, mem_jobInterval, fixInstance_proc]
    rw [hrun]
    exact hS.parallelism_le m t

public lemma busyTime_fixInstance {n : ℕ} (J : JobInstance n) (S : Schedule n) :
    busyTime (fixInstance J) S = busyTime J S := by
  simp only [busyTime_eq_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [machineSpan_eq]
  congr 1
  ext x
  simp only [mem_machineBusySet, mem_jobInterval, fixInstance_proc]

/-- Lookahead-preserving prefix causality of `fixInstance`: extending `J₁` to `J₂` solely with
jobs released strictly after `t + ℓ` preserves the exact fixed rigid job for every prefix job
released at or before `t + ℓ` in `fixInstance J₁`, and places all new jobs strictly after
`t + ℓ`. -/
public lemma fixInstance_causal_prefix {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂) (t ℓ : ℝ)
    (hpref : ∀ i : Fin n₁, J₂ (Fin.castLE h i) = J₁ i)
    (hnew : ∀ j : Fin n₂, n₁ ≤ j.val → t + ℓ < (J₂ j).release) :
    (∀ i : Fin n₁,
      ((fixInstance J₁ i).release ≤ t + ℓ ↔
        (fixInstance J₂ (Fin.castLE h i)).release ≤ t + ℓ) ∧
      ((fixInstance J₁ i).release ≤ t + ℓ →
        fixInstance J₂ (Fin.castLE h i) = fixInstance J₁ i)) ∧
    (∀ j : Fin n₂, n₁ ≤ j.val → t + ℓ < (fixInstance J₂ j).release) := by
  refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hc := extendTwoAlg.causal h J₁ J₂ trivial trivial (t + ℓ) hpref
      (fun j hj ↦ by simpa using hnew j hj) i
    refine ⟨hc.1, fun hle ↦ ?_⟩
    have hs := (hc.2 hle).1
    ext
    · exact hs
    · simp only [fixInstance_deadline, hs, hpref i]
    · simp only [fixInstance_proc, hpref i]
  · have hfeas := extendTwoAlg.feasible J₂ trivial
    exact lt_of_lt_of_le (hnew j hj) (hfeas.release_le j)

end Papers.arxiv_2405_08595
