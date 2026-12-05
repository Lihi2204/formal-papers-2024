module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17483.SIMDLowerBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# GEMINI and Hierarchical Priority-Queue Exact 1-NN / `k`-NN Search (`arXiv:2411.17483`)

Formalizes Section 2.1 (`sec:exact_sim_search_using_gemini`, `main.tex:141-150`) and Section 3.1
(`sec:messi`, `main.tex:181-215`) of Schäfer, Brand, Leser, Peng, and Palpanas (`arXiv:2411.17483`).

## Main definitions

- `geminiCandidates`, `geminiRangeSearch`: GEMINI two-phase filter-and-refine range query
  (`main.tex:145`).
- `IndexTree`, `IndexTree.allSeries`, `IndexTree.IsValidLBD`, `IndexTree.pruneCollect`:
  hierarchical MESSI/SOFA index tree, lower-bounding invariant, and BSF subtree pruning
  (`main.tex:197-210`).
- `scanLeafEntries`, `processPriorityQueue`, `processWorkerQueues`: exact 1-NN branch-and-bound
  leaf scanning, sorted priority-queue `DeleteMin` with early queue abandonment, and multi-queue
  worker execution (`main.tex:206-215`).
- `insertSorted`, `updateTopK`, `knnThreshold`, `IsTopKBuffer`, `scanLeafEntriesKnn`,
  `processPriorityQueueKnn`, `processWorkerQueuesKnn`: exact `k`-NN extension (`main.tex:215`).

## Main results

- `gemini_superset`, `gemini_rangeSearch_exact`: GEMINI zero-false-dismissal superset property
  and exact range-search correctness (`main.tex:145`).
- `not_exact_of_inverted_gemini_pruning`: counterexample to the inverted prose condition
  ("exceeds") at `main.tex:147`.
- `IndexTree.nodeLbd_le_of_mem_allSeries`, `IndexTree.pruneCollect_sound`: hierarchical pruning
  soundness.
- `exact_1nn_tree_search`, `exact_knn_tree_search`: general exactness of tree pruning and
  priority-queue abandonment for 1-NN and `k`-NN.
-/

public section

namespace Papers.arxiv_2411_17483

/-! ### Section 2.1: GEMINI Exact Range Search (`main.tex:141-150`) -/

/-- GEMINI candidate set (`main.tex:145`): all `A ∈ S` whose lower-bounding distance to query `Q`
is at most `ε`. -/
noncomputable def geminiCandidates {α β γ : Type*} (E_idx : α → β) (E_q : α → γ)
    (d' : β → γ → ℝ) (S : Finset α) (Q : α) (ε : ℝ) : Finset α := by
  classical
  exact S.filter fun A ↦ d' (E_idx A) (E_q Q) ≤ ε

/-- GEMINI two-phase exact range search (`main.tex:145`): prunes false alarms from
`geminiCandidates` using the true distance `d`. -/
noncomputable def geminiRangeSearch {α β γ : Type*} (E_idx : α → β) (E_q : α → γ)
    (d : α → α → ℝ) (d' : β → γ → ℝ) (S : Finset α) (Q : α) (ε : ℝ) : Finset α := by
  classical
  exact (geminiCandidates E_idx E_q d' S Q ε).filter fun A ↦ d A Q ≤ ε

/-- GEMINI superset property (`main.tex:145`): under any asymmetric LBD, the reduced-space query
returns a superset of the exact range query (zero false dismissals). -/
theorem gemini_superset {α β γ : Type*} {E_idx : α → β} {E_q : α → γ}
    {d : α → α → ℝ} {d' : β → γ → ℝ} (hlbd : IsAsymLowerBoundingDistance E_idx E_q d d')
    (S : Finset α) (Q : α) (ε : ℝ) :
    ∀ A ∈ S, d A Q ≤ ε → A ∈ geminiCandidates E_idx E_q d' S Q ε := by
  classical
  intro A hA hd
  simp only [geminiCandidates, Finset.mem_filter]
  exact ⟨hA, ((isAsymLowerBoundingDistance_iff E_idx E_q d d').mp hlbd A Q).trans hd⟩

/-- GEMINI exactness (`main.tex:145`): filtering `geminiCandidates` with the true distance returns
the exact set `{A ∈ S | d A Q ≤ ε}`. -/
theorem gemini_rangeSearch_exact {α β γ : Type*} {E_idx : α → β} {E_q : α → γ}
    {d : α → α → ℝ} {d' : β → γ → ℝ} (hlbd : IsAsymLowerBoundingDistance E_idx E_q d d')
    (S : Finset α) (Q : α) (ε : ℝ) (A : α) :
    A ∈ geminiRangeSearch E_idx E_q d d' S Q ε ↔ A ∈ S ∧ d A Q ≤ ε := by
  classical
  simp only [geminiRangeSearch, Finset.mem_filter]
  constructor
  · rintro ⟨hmem, hd⟩
    simp only [geminiCandidates, Finset.mem_filter] at hmem
    exact ⟨hmem.1, hd⟩
  · rintro ⟨hA, hd⟩
    exact ⟨gemini_superset hlbd S Q ε A hA hd, hd⟩

/-- Counterexample for the inverted pruning phrasing in `main.tex:147` ("The exact distance
between A and Q is only calculated if the lower-bounding distance exceeds the current best-so-far
exact distance computation"): if an algorithm skips candidates with `d'(E A, E Q) ≤ bsf` and only
evaluates candidates with `d'(E A, E Q) > bsf`, then starting from a non-optimal `bsf` on
z-normalized `DataSeries 4` series fails to evaluate the true nearest neighbor. -/
theorem not_exact_of_inverted_gemini_pruning :
    ∃ (S_q S_init S_near : DataSeries 4),
      IsZNormalized S_q ∧ IsZNormalized S_init ∧ IsZNormalized S_near ∧
      ed S_near S_q < ed S_init S_q ∧
      ¬ (ed S_init S_q < dftLbd 1 (by omega) S_near S_q) := by
  let S_q : DataSeries 4 := WithLp.toLp 2 ![1, 1, -1, -1]
  let S_init : DataSeries 4 := WithLp.toLp 2 ![-1, 1, -1, 1]
  let S_near : DataSeries 4 := WithLp.toLp 2 ![7 / 5, -1 / 5, 1 / 5, -7 / 5]
  have hmean_q : seriesMean S_q = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_q]
  have hmean_i : seriesMean S_init = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_init]
  have hmean_n : seriesMean S_near = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [S_near]
  have hz_q : IsZNormalized S_q := (isZNormalized_iff S_q).mpr ⟨hmean_q, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean_q, Fin.sum_univ_four]
    norm_num [S_q]⟩
  have hz_i : IsZNormalized S_init := (isZNormalized_iff S_init).mpr ⟨hmean_i, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean_i, Fin.sum_univ_four]
    norm_num [S_init]⟩
  have hz_n : IsZNormalized S_near := (isZNormalized_iff S_near).mpr ⟨hmean_n, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmean_n, Fin.sum_univ_four]
    norm_num [S_near]⟩
  have hlt : ed S_near S_q < ed S_init S_q := by
    rw [ed_eq_sqrt_edSq, ed_eq_sqrt_edSq]
    have h1 : edSq S_near S_q = 16 / 5 := by
      rw [edSq_eq_sum, Fin.sum_univ_four]; norm_num [S_near, S_q]
    have h2 : edSq S_init S_q = 8 := by
      rw [edSq_eq_sum, Fin.sum_univ_four]; norm_num [S_init, S_q]
    rw [h1, h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨S_q, S_init, S_near, hz_q, hz_i, hz_n, hlt, ?_⟩
  have hlb : dftLbd 1 (by omega) S_near S_q ≤ ed S_near S_q :=
    dftLbd_le_ed (by omega) (by omega) S_near S_q
  linarith

/-! ### Section 3.1: Hierarchical Index Tree & Subtree Pruning (`main.tex:197-215`) -/

/-- Hierarchical index tree generalizing MESSI and SOFA (`main.tex:198-204`):
leaf nodes carry a summary `β` and a list of data series `α`; inner/root nodes carry a summary `β`
and a list of child subtrees. -/
inductive IndexTree (α β : Type*) where
  /-- Leaf node storing a node summary and data series entries. -/
  | leaf (summary : β) (entries : List α)
  /-- Inner or root node storing a summary covering all descendant subtrees. -/
  | inner (summary : β) (children : List (IndexTree α β))

/-- Root summary of an `IndexTree`. -/
def IndexTree.summary {α β : Type*} : IndexTree α β → β
  | .leaf s _ => s
  | .inner s _ => s

/-- Summary of a leaf node. -/
@[simp]
theorem IndexTree.summary_leaf {α β : Type*} (s : β) (entries : List α) :
    (IndexTree.leaf s entries).summary = s := by
  rfl

/-- Summary of an inner node. -/
@[simp]
theorem IndexTree.summary_inner {α β : Type*} (s : β) (cs : List (IndexTree α β)) :
    (IndexTree.inner s cs).summary = s := by
  rfl

/-- All data series stored across the leaves of an `IndexTree`. -/
def IndexTree.allSeries {α β : Type*} : IndexTree α β → List α
  | .leaf _ entries => entries
  | .inner _ children => allSeriesList children
where
  /-- Concatenate `allSeries` over a list of child trees. -/
  allSeriesList : List (IndexTree α β) → List α
    | [] => []
    | c :: cs => c.allSeries ++ allSeriesList cs

private theorem mem_allSeriesList_iff {α β : Type*} (cs : List (IndexTree α β)) (A : α) :
    A ∈ IndexTree.allSeries.allSeriesList cs ↔ ∃ c ∈ cs, A ∈ c.allSeries := by
  induction cs with
  | nil => simp [IndexTree.allSeries.allSeriesList]
  | cons c cs ih =>
    simp only [IndexTree.allSeries.allSeriesList, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', hA⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', hA⟩
    · rintro ⟨c', rfl | hc', hA⟩
      · exact Or.inl hA
      · exact Or.inr ⟨c', hc', hA⟩

/-- Membership in `allSeries` of a leaf node. -/
theorem IndexTree.mem_allSeries_leaf {α β : Type*} (s : β) (entries : List α) (A : α) :
    A ∈ (IndexTree.leaf s entries).allSeries ↔ A ∈ entries := by
  simp [IndexTree.allSeries]

/-- Membership in `allSeries` of an inner node. -/
theorem IndexTree.mem_allSeries_inner {α β : Type*} (s : β) (cs : List (IndexTree α β)) (A : α) :
    A ∈ (IndexTree.inner s cs).allSeries ↔ ∃ c ∈ cs, A ∈ c.allSeries := by
  simpa [IndexTree.allSeries] using mem_allSeriesList_iff cs A

/-- Hierarchical lower-bounding invariant for an `IndexTree` (`main.tex:199-214`):
every leaf summary lower-bounds all its stored series, and every inner node summary lower-bounds
all of its children's summaries. -/
def IndexTree.IsValidLBD {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (E_q : α → γ) : IndexTree α β → Prop
  | .leaf sum entries => ∀ Q : α, ∀ A ∈ entries, nodeLbd sum (E_q Q) ≤ d A Q
  | .inner sum children => isValidLBDList sum children
where
  /-- Conjunction of validity and parent-child LBD monotonicity over a list of children. -/
  isValidLBDList (parentSum : β) : List (IndexTree α β) → Prop
    | [] => True
    | c :: cs =>
      ((∀ Q : α, nodeLbd parentSum (E_q Q) ≤ nodeLbd c.summary (E_q Q)) ∧
        c.IsValidLBD d nodeLbd E_q) ∧
        isValidLBDList parentSum cs

/-- Characterization of `IndexTree.IsValidLBD` on a leaf node. -/
theorem IndexTree.isValidLBD_leaf_iff {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (E_q : α → γ) (sum : β) (entries : List α) :
    (IndexTree.leaf sum entries).IsValidLBD d nodeLbd E_q ↔
      ∀ Q : α, ∀ A ∈ entries, nodeLbd sum (E_q Q) ≤ d A Q := by
  simp [IndexTree.IsValidLBD]

private theorem isValidLBDList_iff {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (E_q : α → γ) (parentSum : β) (cs : List (IndexTree α β)) :
    IndexTree.IsValidLBD.isValidLBDList d nodeLbd E_q parentSum cs ↔
      ∀ c ∈ cs, (∀ Q : α, nodeLbd parentSum (E_q Q) ≤ nodeLbd c.summary (E_q Q)) ∧
        c.IsValidLBD d nodeLbd E_q := by
  induction cs with
  | nil => simp [IndexTree.IsValidLBD.isValidLBDList]
  | cons c cs ih =>
    simp only [IndexTree.IsValidLBD.isValidLBDList, List.mem_cons, forall_eq_or_imp, ih]

/-- Characterization of `IndexTree.IsValidLBD` on an inner node. -/
theorem IndexTree.isValidLBD_inner_iff {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (E_q : α → γ) (sum : β) (children : List (IndexTree α β)) :
    (IndexTree.inner sum children).IsValidLBD d nodeLbd E_q ↔
      ∀ c ∈ children, (∀ Q : α, nodeLbd sum (E_q Q) ≤ nodeLbd c.summary (E_q Q)) ∧
        c.IsValidLBD d nodeLbd E_q := by
  rw [IndexTree.IsValidLBD]
  exact isValidLBDList_iff d nodeLbd E_q sum children

/-- Every valid LBD tree's root summary lower-bounds the true distance to `Q` of every series in
the entire tree. -/
theorem IndexTree.nodeLbd_le_of_mem_allSeries {α β γ : Type*} {d : α → α → ℝ}
    {nodeLbd : β → γ → ℝ} {E_q : α → γ} :
    ∀ (t : IndexTree α β), t.IsValidLBD d nodeLbd E_q →
      ∀ (Q : α), ∀ A ∈ t.allSeries, nodeLbd t.summary (E_q Q) ≤ d A Q
  | .leaf sum entries, hvalid, Q, A, hA =>
    ((IndexTree.isValidLBD_leaf_iff d nodeLbd E_q sum entries).mp hvalid) Q A
      ((IndexTree.mem_allSeries_leaf sum entries A).mp hA)
  | .inner sum children, hvalid, Q, A, hA => by
    rw [IndexTree.mem_allSeries_inner] at hA
    obtain ⟨c, hc, hAc⟩ := hA
    have ⟨hmono, hc_valid⟩ :=
      (IndexTree.isValidLBD_inner_iff d nodeLbd E_q sum children).mp hvalid c hc
    exact (hmono Q).trans (nodeLbd_le_of_mem_allSeries c hc_valid Q A hAc)
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [IndexTree.inner.sizeOf_spec]
  omega

/-- Subtree pruning collector (`main.tex:209`): traverses `t` and collects all leaves in subtrees
whose lower-bound distance is strictly below `thresh` (`none` means no pruning threshold yet). -/
noncomputable def IndexTree.pruneCollect {α β γ : Type*} (nodeLbd : β → γ → ℝ) (E_q : α → γ)
    (Q : α) (thresh : Option ℝ) : IndexTree α β → List (β × List α)
  | .leaf sum entries => by
    classical
    exact match thresh with
      | some b => if b ≤ nodeLbd sum (E_q Q) then [] else [(sum, entries)]
      | none => [(sum, entries)]
  | .inner sum children => by
    classical
    exact match thresh with
      | some b => if b ≤ nodeLbd sum (E_q Q) then [] else pruneCollectList children
      | none => pruneCollectList children
where
  /-- Collect unpruned leaves across a list of child subtrees. -/
  pruneCollectList : List (IndexTree α β) → List (β × List α)
    | [] => []
    | c :: cs => c.pruneCollect nodeLbd E_q Q thresh ++ pruneCollectList cs

private theorem mem_pruneCollectList_iff {α β γ : Type*} (nodeLbd : β → γ → ℝ) (E_q : α → γ)
    (Q : α) (thresh : Option ℝ) (cs : List (IndexTree α β)) (lf : β × List α) :
    lf ∈ IndexTree.pruneCollect.pruneCollectList nodeLbd E_q Q thresh cs ↔
      ∃ c ∈ cs, lf ∈ c.pruneCollect nodeLbd E_q Q thresh := by
  induction cs with
  | nil => simp [IndexTree.pruneCollect.pruneCollectList]
  | cons c cs ih =>
    simp only [IndexTree.pruneCollect.pruneCollectList, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', hlf⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', hlf⟩
    · rintro ⟨c', rfl | hc', hlf⟩
      · exact Or.inl hlf
      · exact Or.inr ⟨c', hc', hlf⟩

/-- Every leaf collected by `pruneCollect` is valid and all its entries belong to `t.allSeries`. -/
theorem IndexTree.pruneCollect_valid_and_sub {α β γ : Type*} {d : α → α → ℝ}
    {nodeLbd : β → γ → ℝ} {E_q : α → γ} (Q : α) (thresh : Option ℝ) :
    ∀ (t : IndexTree α β), t.IsValidLBD d nodeLbd E_q →
      ∀ lf ∈ t.pruneCollect nodeLbd E_q Q thresh,
        (∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q) ∧ (∀ A ∈ lf.2, A ∈ t.allSeries)
  | .leaf sum entries, hvalid, lf, hlf => by
    classical
    have hv := (IndexTree.isValidLBD_leaf_iff d nodeLbd E_q sum entries).mp hvalid
    simp only [IndexTree.pruneCollect] at hlf
    cases thresh with
    | none =>
      dsimp only at hlf
      simp only [List.mem_singleton] at hlf
      subst hlf
      exact ⟨fun A hA ↦ hv Q A hA, fun A hA ↦ (IndexTree.mem_allSeries_leaf sum entries A).mpr hA⟩
    | some b =>
      dsimp only at hlf
      split_ifs at hlf
      · simp at hlf
      · simp only [List.mem_singleton] at hlf
        subst hlf
        exact ⟨fun A hA ↦ hv Q A hA, fun A hA ↦ (IndexTree.mem_allSeries_leaf sum entries A).mpr hA⟩
  | .inner sum children, hvalid, lf, hlf => by
    classical
    simp only [IndexTree.pruneCollect] at hlf
    have hmem : lf ∈ IndexTree.pruneCollect.pruneCollectList nodeLbd E_q Q thresh children := by
      cases thresh with
      | none => exact hlf
      | some b =>
        dsimp only at hlf
        split_ifs at hlf
        · simp at hlf
        · exact hlf
    rw [mem_pruneCollectList_iff] at hmem
    obtain ⟨c, hc, hlf_c⟩ := hmem
    have ⟨_, hc_valid⟩ :=
      (IndexTree.isValidLBD_inner_iff d nodeLbd E_q sum children).mp hvalid c hc
    have ⟨hleaf_lbd, hleaf_sub⟩ :=
      pruneCollect_valid_and_sub Q thresh c hc_valid lf hlf_c
    exact ⟨hleaf_lbd, fun A hA ↦
      (IndexTree.mem_allSeries_inner sum children A).mpr ⟨c, hc, hleaf_sub A hA⟩⟩
termination_by t => sizeOf t
decreasing_by
  have hlt := List.sizeOf_lt_of_mem hc
  simp only [IndexTree.inner.sizeOf_spec]
  omega

/-- Zero-false-dismissal soundness of subtree pruning (`main.tex:209`):
every `A ∈ t.allSeries` either survives into some unpruned leaf of `t.pruneCollect`, or satisfies
`b ≤ d A Q` (when `thresh = some b`). -/
theorem IndexTree.pruneCollect_sound {α β γ : Type*} {d : α → α → ℝ}
    {nodeLbd : β → γ → ℝ} {E_q : α → γ} (Q : α) (thresh : Option ℝ) :
    ∀ (t : IndexTree α β), t.IsValidLBD d nodeLbd E_q →
      ∀ A ∈ t.allSeries,
        (∃ lf ∈ t.pruneCollect nodeLbd E_q Q thresh, A ∈ lf.2) ∨
          (∃ b, thresh = some b ∧ b ≤ d A Q)
  | .leaf sum entries, hvalid, A, hA => by
    classical
    have hv := (IndexTree.isValidLBD_leaf_iff d nodeLbd E_q sum entries).mp hvalid
    have hAe := (IndexTree.mem_allSeries_leaf sum entries A).mp hA
    cases thresh with
    | none =>
      left
      exact ⟨(sum, entries), by simp [IndexTree.pruneCollect], hAe⟩
    | some b =>
      by_cases hle : b ≤ nodeLbd sum (E_q Q)
      · right
        exact ⟨b, rfl, hle.trans (hv Q A hAe)⟩
      · left
        exact ⟨(sum, entries), by simp [IndexTree.pruneCollect, hle], hAe⟩
  | .inner sum children, hvalid, A, hA => by
    classical
    cases thresh with
    | none =>
      rw [IndexTree.mem_allSeries_inner] at hA
      obtain ⟨c, hc, hAc⟩ := hA
      have ⟨_, hc_valid⟩ :=
        (IndexTree.isValidLBD_inner_iff d nodeLbd E_q sum children).mp hvalid c hc
      rcases pruneCollect_sound Q none c hc_valid A hAc with ⟨lf, hlf, hAlf⟩ | ⟨_, hEq, _⟩
      · left
        refine ⟨lf, ?_, hAlf⟩
        simp only [IndexTree.pruneCollect]
        exact (mem_pruneCollectList_iff nodeLbd E_q Q none children lf).mpr ⟨c, hc, hlf⟩
      · cases hEq
    | some b =>
      by_cases hle : b ≤ nodeLbd sum (E_q Q)
      · right
        exact ⟨b, rfl, hle.trans (IndexTree.nodeLbd_le_of_mem_allSeries _ hvalid Q A hA)⟩
      · rw [IndexTree.mem_allSeries_inner] at hA
        obtain ⟨c, hc, hAc⟩ := hA
        have ⟨_, hc_valid⟩ :=
          (IndexTree.isValidLBD_inner_iff d nodeLbd E_q sum children).mp hvalid c hc
        rcases pruneCollect_sound Q (some b) c hc_valid A hAc with ⟨lf, hlf, hAlf⟩ | hpruned
        · left
          refine ⟨lf, ?_, hAlf⟩
          simp only [IndexTree.pruneCollect, hle, ↓reduceIte]
          exact (mem_pruneCollectList_iff nodeLbd E_q Q (some b) children lf).mpr ⟨c, hc, hlf⟩
        · right; exact hpruned
termination_by t => sizeOf t
decreasing_by
  all_goals
    have hlt := List.sizeOf_lt_of_mem hc
    simp only [IndexTree.inner.sizeOf_spec]
    omega

/-! ### Exact 1-NN Priority-Queue Branch-and-Bound Search (`main.tex:206-215`) -/

/-- Scan all series in a leaf using a series-level pruning predicate `canPrune A bsf` (which may
use Algorithm 3's early-abandoned SIMD lower bound `bsf < simdSfaLbdSq ...`, `main.tex:211`). -/
noncomputable def scanLeafEntries {α : Type*} (d : α → α → ℝ)
    (canPrune : α → ℝ → Prop) (Q : α) : List α → α → α
  | [], best => best
  | A :: rest, best => by
    classical
    let bsf := d best Q
    let nextBest := if canPrune A bsf then best else if d A Q < bsf then A else best
    exact scanLeafEntries d canPrune Q rest nextBest

/-- Soundness of `scanLeafEntries`: whenever `canPrune A bsf → bsf ≤ d A Q`, scanning a leaf
returns a candidate `res` in `best :: entries` with `d res Q ≤ d best Q` and
`∀ A ∈ entries, d res Q ≤ d A Q`. -/
theorem scanLeafEntries_sound {α : Type*} (d : α → α → ℝ) (canPrune : α → ℝ → Prop)
    (Q : α) (hprune : ∀ A bsf, canPrune A bsf → bsf ≤ d A Q) :
    ∀ (entries : List α) (best : α),
      let res := scanLeafEntries d canPrune Q entries best
      (res = best ∨ res ∈ entries) ∧
        d res Q ≤ d best Q ∧
        ∀ A ∈ entries, d res Q ≤ d A Q := by
  intro entries
  induction entries with
  | nil =>
    intro best
    exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons A rest ih =>
    intro best
    classical
    dsimp only [scanLeafEntries]
    let nextBest := if canPrune A (d best Q) then best else if d A Q < d best Q then A else best
    have hnext_mem : nextBest = best ∨ nextBest = A := by
      dsimp only [nextBest]
      split_ifs <;> simp
    have hnext_le_best : d nextBest Q ≤ d best Q := by
      dsimp only [nextBest]
      split_ifs with hp hlt
      · exact le_rfl
      · exact hlt.le
      · exact le_rfl
    have hnext_le_A : d nextBest Q ≤ d A Q := by
      dsimp only [nextBest]
      split_ifs with hp hlt
      · exact hprune A (d best Q) hp
      · exact le_rfl
      · exact not_lt.mp hlt
    have ⟨hres_mem, hres_le_next, hres_le_rest⟩ := ih nextBest
    refine ⟨?_, hres_le_next.trans hnext_le_best, ?_⟩
    · rcases hres_mem with hEq | hmem
      · rw [hEq]
        rcases hnext_mem with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (h2 ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem A hmem)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hres_le_next.trans hnext_le_A
      · exact hres_le_rest x hrest

/-- Process a single leaf priority queue sorted ascending by `nodeLbd ·.1 (E_q Q)` via `DeleteMin`
with early queue abandonment (`main.tex:211-214`): as soon as the popped minimum leaf satisfies
`d best Q ≤ nodeLbd sum (E_q Q)`, the entire remaining queue is abandoned. -/
noncomputable def processPriorityQueue {α β γ : Type*} (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) :
    List (β × List α) → α → α
  | [], best => best
  | (sum, entries) :: rest, best => by
    classical
    exact if d best Q ≤ nodeLbd sum (E_q Q) then
      best
    else
      let nextBest := scanLeafEntries d canPrune Q entries best
      processPriorityQueue d nodeLbd canPrune E_q Q rest nextBest

/-- Soundness of `processPriorityQueue` with early queue abandonment (`main.tex:211-214`). -/
theorem processPriorityQueue_sound {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α)
    (hprune : ∀ A bsf, canPrune A bsf → bsf ≤ d A Q) :
    ∀ (pq : List (β × List α)) (best : α),
      pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q)) →
      (∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q) →
      let res := processPriorityQueue d nodeLbd canPrune E_q Q pq best
      (res = best ∨ ∃ lf ∈ pq, res ∈ lf.2) ∧
        d res Q ≤ d best Q ∧
        ∀ lf ∈ pq, ∀ A ∈ lf.2, d res Q ≤ d A Q := by
  intro pq
  induction pq with
  | nil =>
    intro best _ _
    exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons hd rest ih =>
    rcases hd with ⟨sum, entries⟩
    intro best hsorted hvalid
    classical
    dsimp only [processPriorityQueue]
    have hpair := List.pairwise_cons.mp hsorted
    split_ifs with habandon
    · refine ⟨Or.inl rfl, le_rfl, ?_⟩
      intro lf hlf A hA
      rcases List.mem_cons.mp hlf with rfl | hrest
      · exact habandon.trans (hvalid (sum, entries) List.mem_cons_self A hA)
      · exact habandon.trans
          ((hpair.1 lf hrest).trans (hvalid lf (List.mem_cons_of_mem _ hrest) A hA))
    · have hvalid_rest : ∀ lf ∈ rest, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q :=
        fun lf hlf ↦ hvalid lf (List.mem_cons_of_mem _ hlf)
      let nextBest := scanLeafEntries d canPrune Q entries best
      have ⟨hscan_mem, hscan_le_best, hscan_le_entries⟩ :=
        scanLeafEntries_sound d canPrune Q hprune entries best
      have ⟨hres_mem, hres_le_next, hres_le_rest⟩ := ih nextBest hpair.2 hvalid_rest
      refine ⟨?_, hres_le_next.trans hscan_le_best, ?_⟩
      · rcases hres_mem with hEq | ⟨lf, hlf, hres_lf⟩
        · rw [hEq]
          rcases hscan_mem with h1 | hmem
          · exact Or.inl h1
          · exact Or.inr ⟨(sum, entries), List.mem_cons_self, hmem⟩
        · exact Or.inr ⟨lf, List.mem_cons_of_mem _ hlf, hres_lf⟩
      · intro lf hlf A hA
        rcases List.mem_cons.mp hlf with rfl | hrest
        · exact hres_le_next.trans (hscan_le_entries A hA)
        · exact hres_le_rest lf hrest A hA

/-- Process multiple worker priority queues (`main.tex:209-215`), passing the updated BSF across
queues in arbitrary order. -/
noncomputable def processWorkerQueues {α β γ : Type*} (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) :
    List (List (β × List α)) → α → α
  | [], best => best
  | pq :: pqs, best =>
    processWorkerQueues d nodeLbd canPrune E_q Q pqs
      (processPriorityQueue d nodeLbd canPrune E_q Q pq best)

/-- Soundness of multi-queue worker processing (`main.tex:209-215`). -/
theorem processWorkerQueues_sound {α β γ : Type*} (d : α → α → ℝ) (nodeLbd : β → γ → ℝ)
    (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α)
    (hprune : ∀ A bsf, canPrune A bsf → bsf ≤ d A Q) :
    ∀ (queues : List (List (β × List α))) (best : α),
      (∀ pq ∈ queues, pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q))) →
      (∀ pq ∈ queues, ∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q) →
      let res := processWorkerQueues d nodeLbd canPrune E_q Q queues best
      (res = best ∨ ∃ pq ∈ queues, ∃ lf ∈ pq, res ∈ lf.2) ∧
        d res Q ≤ d best Q ∧
        ∀ pq ∈ queues, ∀ lf ∈ pq, ∀ A ∈ lf.2, d res Q ≤ d A Q := by
  intro queues
  induction queues with
  | nil =>
    intro best _ _
    exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons pq pqs ih =>
    intro best hsorted hvalid
    dsimp only [processWorkerQueues]
    let nextBest := processPriorityQueue d nodeLbd canPrune E_q Q pq best
    have ⟨hpq_mem, hpq_le_best, hpq_le_all⟩ :=
      processPriorityQueue_sound d nodeLbd canPrune E_q Q hprune pq best
        (hsorted pq List.mem_cons_self) (hvalid pq List.mem_cons_self)
    have ⟨hres_mem, hres_le_next, hres_le_pqs⟩ :=
      ih nextBest
        (fun q hq ↦ hsorted q (List.mem_cons_of_mem _ hq))
        (fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq))
    refine ⟨?_, hres_le_next.trans hpq_le_best, ?_⟩
    · rcases hres_mem with hEq | ⟨q, hq, lf, hlf, hres_lf⟩
      · rw [hEq]
        rcases hpq_mem with h1 | ⟨lf, hlf, hnext_lf⟩
        · exact Or.inl h1
        · exact Or.inr ⟨pq, List.mem_cons_self, lf, hlf, hnext_lf⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, lf, hlf, hres_lf⟩
    · intro q hq lf hlf A hA
      rcases List.mem_cons.mp hq with rfl | hpqs
      · exact hres_le_next.trans (hpq_le_all lf hlf A hA)
      · exact hres_le_pqs q hpqs lf hlf A hA

/-- General exact 1-NN theorem for MESSI/SOFA tree indexing (`main.tex:206-215`):
starting from any valid initial candidate `init ∈ t.allSeries` (e.g. from Approximate Search),
pruning subtrees with `t.pruneCollect`, distributing unpruned leaves into any collection of
sorted worker priority queues, and scanning with any sound candidate-level pruning rule returns
an exact nearest neighbor of `Q` over all series stored in `t`. -/
theorem exact_1nn_tree_search {α β γ : Type*} [DecidableEq α] (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ)
    (t : IndexTree α β) (hvalid : t.IsValidLBD d nodeLbd E_q)
    (Q init : α) (hinit : init ∈ t.allSeries)
    (hprune : ∀ A bsf, canPrune A bsf → bsf ≤ d A Q)
    (queues : List (List (β × List α)))
    (hsorted : ∀ pq ∈ queues,
      pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q)))
    (hsub : ∀ pq ∈ queues, ∀ lf ∈ pq,
      lf ∈ t.pruneCollect nodeLbd E_q Q (some (d init Q)))
    (hcov : ∀ lf ∈ t.pruneCollect nodeLbd E_q Q (some (d init Q)),
      ∃ pq ∈ queues, lf ∈ pq) :
    IsNearestNeighbor d t.allSeries.toFinset Q
      (processWorkerQueues d nodeLbd canPrune E_q Q queues init) := by
  have hq_valid : ∀ pq ∈ queues, ∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q :=
    fun pq hpq lf hlf ↦
      (IndexTree.pruneCollect_valid_and_sub Q (some (d init Q)) t hvalid lf
        (hsub pq hpq lf hlf)).1
  have ⟨hres_mem, hres_le_init, hres_le_q⟩ :=
    processWorkerQueues_sound d nodeLbd canPrune E_q Q hprune queues init hsorted hq_valid
  rw [isNearestNeighbor_iff]
  refine ⟨?_, ?_⟩
  · rw [List.mem_toFinset]
    rcases hres_mem with hEq | ⟨pq, hpq, lf, hlf, hres_lf⟩
    · rw [hEq]; exact hinit
    · exact (IndexTree.pruneCollect_valid_and_sub Q (some (d init Q)) t hvalid lf
        (hsub pq hpq lf hlf)).2 _ hres_lf
  · intro A hA
    rw [List.mem_toFinset] at hA
    rcases IndexTree.pruneCollect_sound Q (some (d init Q)) t hvalid A hA with
      ⟨lf, hlf, hAlf⟩ | ⟨b, hb, hble⟩
    · obtain ⟨pq, hpq, hlfpq⟩ := hcov lf hlf
      exact hres_le_q pq hpq lf hlfpq A hAlf
    · cases hb
      exact hres_le_init.trans hble

/-! ### Exact `k`-NN Extension (`main.tex:215`) -/

/-- Insert `A` into a distance-sorted list `topK` (preserving ascending order by `d · Q`). -/
noncomputable def insertSorted {α : Type*} (d : α → α → ℝ) (Q : α) (A : α) : List α → List α
  | [] => [A]
  | x :: xs => by
    classical
    exact if d A Q ≤ d x Q then A :: x :: xs else x :: insertSorted d Q A xs

private theorem mem_insertSorted_iff {α : Type*} (d : α → α → ℝ) (Q A : α) :
    ∀ (xs : List α) (y : α), y ∈ insertSorted d Q A xs ↔ y = A ∨ y ∈ xs := by
  intro xs
  induction xs with
  | nil => intro y; simp [insertSorted]
  | cons x xs ih =>
    intro y
    classical
    simp only [insertSorted]
    split_ifs
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      tauto

private theorem length_insertSorted {α : Type*} (d : α → α → ℝ) (Q A : α) :
    ∀ (xs : List α), (insertSorted d Q A xs).length = xs.length + 1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    classical
    simp only [insertSorted]
    split_ifs <;> simp [ih]

private theorem pairwise_insertSorted {α : Type*} (d : α → α → ℝ) (Q A : α) :
    ∀ (xs : List α), xs.Pairwise (fun x y ↦ d x Q ≤ d y Q) →
      (insertSorted d Q A xs).Pairwise (fun x y ↦ d x Q ≤ d y Q) := by
  intro xs
  induction xs with
  | nil => intro _; simp [insertSorted]
  | cons x xs ih =>
    intro hp
    classical
    have hpc := List.pairwise_cons.mp hp
    simp only [insertSorted]
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, hp⟩
      rcases List.mem_cons.mp hy with rfl | hxs
      · exact hle
      · exact hle.trans (hpc.1 y hxs)
    · rw [List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih hpc.2⟩
      rcases (mem_insertSorted_iff d Q A xs y).mp hy with rfl | hxs
      · exact (not_le.mp hle).le
      · exact hpc.1 y hxs

private theorem nodup_insertSorted {α : Type*} (d : α → α → ℝ) (Q A : α) :
    ∀ (xs : List α), xs.Nodup → A ∉ xs → (insertSorted d Q A xs).Nodup := by
  intro xs
  induction xs with
  | nil => intro _ _; simp [insertSorted]
  | cons x xs ih =>
    intro hnd hnot
    classical
    have hndc := List.nodup_cons.mp hnd
    have hAx : A ≠ x := fun h ↦ hnot (by simp [h])
    have hAxs : A ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem x h)
    simp only [insertSorted]
    split_ifs
    · exact List.nodup_cons.mpr ⟨hnot, hnd⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hndc.2 hAxs⟩
      intro hx
      rcases (mem_insertSorted_iff d Q A xs x).mp hx with hEq | hmem
      · exact hAx hEq.symm
      · exact hndc.1 hmem

/-- Maintain the sorted top-`k` distinct closest candidates to `Q` when considering `A`. -/
noncomputable def updateTopK {α : Type*} (d : α → α → ℝ) (Q : α) (k : ℕ) (topK : List α)
    (A : α) : List α := by
  classical
  exact if A ∈ topK then topK else (insertSorted d Q A topK).take k

/-- Current `k`-NN pruning threshold: `some (d last Q)` once `topK` holds `k` candidates, and
`none` (`+∞`) while fewer than `k` distinct candidates have been seen (`main.tex:215`). -/
def knnThreshold {α : Type*} (d : α → α → ℝ) (Q : α) (k : ℕ) (topK : List α) : Option ℝ :=
  if h : k ≤ topK.length ∧ topK ≠ [] then some (d (topK.getLast h.2) Q) else none

/-- Invariant for an exact `k`-NN top-`k` buffer over a visited set `V` of seen series:
`topK` is sorted ascending by `d · Q`, duplicate-free, has length `min k V.card`, is a subset of
`V`, and every element in `topK` is at least as close to `Q` as every element of `V \ topK`. -/
def IsTopKBuffer {α : Type*} [DecidableEq α] (d : α → α → ℝ) (Q : α) (k : ℕ)
    (V : Finset α) (topK : List α) : Prop :=
  topK.Pairwise (fun x y ↦ d x Q ≤ d y Q) ∧
    topK.Nodup ∧
    IsKNearestNeighbors d V Q k topK.toFinset

private theorem getLast_ge_mem_of_pairwise {α : Type*} (d : α → α → ℝ) (Q : α) :
    ∀ (xs : List α) (hne : xs ≠ []),
      xs.Pairwise (fun x y ↦ d x Q ≤ d y Q) →
      ∀ x ∈ xs, d x Q ≤ d (xs.getLast hne) Q
  | [], hne, _, _, _ => absurd rfl hne
  | [a], _, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simp
  | a :: b :: rest, hne, hp, x, hx => by
    have hpc := List.pairwise_cons.mp hp
    have hne' : b :: rest ≠ [] := List.cons_ne_nil _ _
    have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast hne' := rfl
    rw [hlast]
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hpc.1 ((b :: rest).getLast hne') (List.getLast_mem hne')
    · exact getLast_ge_mem_of_pairwise d Q (b :: rest) hne' hpc.2 x htail

private theorem updateTopK_preserves_isTopKBuffer {α : Type*} [DecidableEq α]
    (d : α → α → ℝ) (Q : α) (k : ℕ) {V : Finset α} {topK : List α}
    (hbuf : IsTopKBuffer d Q k V topK) (A : α) :
    IsTopKBuffer d Q k (insert A V) (updateTopK d Q k topK A) := by
  classical
  rcases hbuf with ⟨hpair, hnd, hknn⟩
  rw [isKNearestNeighbors_iff] at hknn
  rcases hknn with ⟨hsub, hcard, hmin⟩
  have hlen : topK.length = min k V.card := by
    rw [← List.toFinset_card_of_nodup hnd, hcard]
  unfold updateTopK
  split_ifs with hAmem
  · have hAV : A ∈ V := hsub (List.mem_toFinset.mpr hAmem)
    have hins : insert A V = V := Finset.insert_eq_of_mem hAV
    rw [hins]
    exact ⟨hpair, hnd, (isKNearestNeighbors_iff d V Q k topK.toFinset).mpr ⟨hsub, hcard, hmin⟩⟩
  · let ins := insertSorted d Q A topK
    have hins_pair : ins.Pairwise (fun x y ↦ d x Q ≤ d y Q) :=
      pairwise_insertSorted d Q A topK hpair
    have hins_nd : ins.Nodup := nodup_insertSorted d Q A topK hnd hAmem
    have htk_pair : (ins.take k).Pairwise (fun x y ↦ d x Q ≤ d y Q) := hins_pair.take
    have htk_nd : (ins.take k).Nodup := hins_nd.take
    by_cases hAV : A ∈ V
    · have hcard_lt : topK.toFinset.card < V.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun hEq ↦ hAmem (List.mem_toFinset.mp (hEq.symm ▸ hAV))⟩)
      have hk_eq : topK.length = k := by
        rw [List.toFinset_card_of_nodup hnd] at hcard_lt
        omega
      have hins_len : ins.length = k + 1 := by rw [length_insertSorted, hk_eq]
      have hinsV : insert A V = V := Finset.insert_eq_of_mem hAV
      rw [hinsV]
      refine ⟨htk_pair, htk_nd, (isKNearestNeighbors_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        have hx' := List.mem_of_mem_take (List.mem_toFinset.mp hx)
        rcases (mem_insertSorted_iff d Q A topK x).mp hx' with hEq | hxtop
        · rw [hEq]; exact hAV
        · exact hsub (List.mem_toFinset.mpr hxtop)
      · rw [List.toFinset_card_of_nodup htk_nd, List.length_take, hins_len]
        omega
      · intro x hx y hy hy_not
        have hx_take : x ∈ ins.take k := List.mem_toFinset.mp hx
        have hy_not_take : y ∉ ins.take k := fun h ↦ hy_not (List.mem_toFinset.mpr h)
        by_cases hy_ins : y ∈ ins
        · have hy_drop : y ∈ ins.drop k := by
            have hsp : ins = ins.take k ++ ins.drop k := (List.take_append_drop k ins).symm
            rw [hsp, List.mem_append] at hy_ins
            exact hy_ins.resolve_left hy_not_take
          have hpa : (ins.take k ++ ins.drop k).Pairwise (fun a b ↦ d a Q ≤ d b Q) := by
            rwa [List.take_append_drop]
          exact (List.pairwise_append.mp hpa).2.2 x hx_take y hy_drop
        · have hy_not_top : y ∉ topK.toFinset := fun hmem ↦
            hy_ins ((mem_insertSorted_iff d Q A topK y).mpr (Or.inr (List.mem_toFinset.mp hmem)))
          rcases (mem_insertSorted_iff d Q A topK x).mp (List.mem_of_mem_take hx_take) with
            hEq | hx_top
          · subst hEq
            have hdrop_ne : ins.drop k ≠ [] := by
              intro hnil
              have hlen_drop : (ins.drop k).length = 0 := by simp [hnil]
              rw [List.length_drop, hins_len] at hlen_drop
              omega
            obtain ⟨z, hz_drop⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
            have hz_ne_x : z ≠ x := by
              intro hzx
              rw [hzx] at hz_drop
              have hpa_nd : (ins.take k ++ ins.drop k).Nodup := by rwa [List.take_append_drop]
              exact (List.nodup_append.mp hpa_nd).2.2 x hx_take x hz_drop rfl
            have hz_top : z ∈ topK :=
              ((mem_insertSorted_iff d Q x topK z).mp (List.mem_of_mem_drop hz_drop)).resolve_left
                hz_ne_x
            have hpa : (ins.take k ++ ins.drop k).Pairwise (fun a b ↦ d a Q ≤ d b Q) := by
              rwa [List.take_append_drop]
            have hxz : d x Q ≤ d z Q := (List.pairwise_append.mp hpa).2.2 x hx_take z hz_drop
            exact hxz.trans (hmin z (List.mem_toFinset.mpr hz_top) y hy hy_not_top)
          · exact hmin x (List.mem_toFinset.mpr hx_top) y hy hy_not_top
    · have hins_len : ins.length = min k V.card + 1 := by rw [length_insertSorted, hlen]
      refine ⟨htk_pair, htk_nd, (isKNearestNeighbors_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
      · intro x hx
        have hx' := List.mem_of_mem_take (List.mem_toFinset.mp hx)
        rcases (mem_insertSorted_iff d Q A topK x).mp hx' with hEq | hxtop
        · rw [hEq]; exact Finset.mem_insert_self A V
        · exact Finset.mem_insert_of_mem (hsub (List.mem_toFinset.mpr hxtop))
      · rw [List.toFinset_card_of_nodup htk_nd, List.length_take, hins_len,
          Finset.card_insert_of_notMem hAV]
        omega
      · intro x hx y hy hy_not
        have hx_take : x ∈ ins.take k := List.mem_toFinset.mp hx
        have hy_not_take : y ∉ ins.take k := fun h ↦ hy_not (List.mem_toFinset.mpr h)
        by_cases hy_ins : y ∈ ins
        · have hy_drop : y ∈ ins.drop k := by
            have hsp : ins = ins.take k ++ ins.drop k := (List.take_append_drop k ins).symm
            rw [hsp, List.mem_append] at hy_ins
            exact hy_ins.resolve_left hy_not_take
          have hpa : (ins.take k ++ ins.drop k).Pairwise (fun a b ↦ d a Q ≤ d b Q) := by
            rwa [List.take_append_drop]
          exact (List.pairwise_append.mp hpa).2.2 x hx_take y hy_drop
        · have hy_ne_A : y ≠ A :=
            fun h ↦ hy_ins ((mem_insertSorted_iff d Q A topK y).mpr (Or.inl h))
          have hyV : y ∈ V := (Finset.mem_insert.mp hy).resolve_left hy_ne_A
          have hy_not_top : y ∉ topK.toFinset := fun hmem ↦
            hy_ins ((mem_insertSorted_iff d Q A topK y).mpr (Or.inr (List.mem_toFinset.mp hmem)))
          rcases (mem_insertSorted_iff d Q A topK x).mp (List.mem_of_mem_take hx_take) with
            hEq | hx_top
          · subst hEq
            have hltV : topK.toFinset.card < V.card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨hsub, fun hEq' ↦ hy_not_top (hEq'.symm ▸ hyV)⟩)
            have hk_le : k ≤ topK.length := by
              rw [List.toFinset_card_of_nodup hnd] at hltV
              omega
            have hdrop_ne : ins.drop k ≠ [] := by
              intro hnil
              have hlen_drop : (ins.drop k).length = 0 := by simp [hnil]
              rw [List.length_drop, length_insertSorted] at hlen_drop
              omega
            obtain ⟨z, hz_drop⟩ := List.exists_mem_of_ne_nil _ hdrop_ne
            have hz_ne_x : z ≠ x := by
              intro hzx
              rw [hzx] at hz_drop
              have hpa_nd : (ins.take k ++ ins.drop k).Nodup := by rwa [List.take_append_drop]
              exact (List.nodup_append.mp hpa_nd).2.2 x hx_take x hz_drop rfl
            have hz_top : z ∈ topK :=
              ((mem_insertSorted_iff d Q x topK z).mp (List.mem_of_mem_drop hz_drop)).resolve_left
                hz_ne_x
            have hpa : (ins.take k ++ ins.drop k).Pairwise (fun a b ↦ d a Q ≤ d b Q) := by
              rwa [List.take_append_drop]
            have hxz : d x Q ≤ d z Q := (List.pairwise_append.mp hpa).2.2 x hx_take z hz_drop
            exact hxz.trans (hmin z (List.mem_toFinset.mpr hz_top) y hyV hy_not_top)
          · exact hmin x (List.mem_toFinset.mpr hx_top) y hyV hy_not_top

private theorem isTopKBuffer_insert_of_ge_threshold {α : Type*} [DecidableEq α]
    (d : α → α → ℝ) (Q : α) (k : ℕ) {V : Finset α} {topK : List α}
    (hbuf : IsTopKBuffer d Q k V topK) {b : ℝ}
    (hth : knnThreshold d Q k topK = some b) {A : α} (hbA : b ≤ d A Q) :
    IsTopKBuffer d Q k (insert A V) topK := by
  rcases hbuf with ⟨hpair, hnd, hknn⟩
  rw [isKNearestNeighbors_iff] at hknn
  rcases hknn with ⟨hsub, hcard, hmin⟩
  simp only [knnThreshold] at hth
  split_ifs at hth with hcond
  cases hth
  have hcard_eq : topK.toFinset.card = k := by
    have h1 := List.toFinset_card_of_nodup hnd
    have := hcond.1
    omega
  refine ⟨hpair, hnd, (isKNearestNeighbors_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩⟩
  · exact hsub.trans (Finset.subset_insert A V)
  · rw [hcard_eq]
    have hleV : k ≤ (insert A V).card := by
      have hsub_le := Finset.card_le_card (hsub.trans (Finset.subset_insert A V))
      omega
    exact (Nat.min_eq_left hleV).symm
  · intro x hx y hy hy_not
    rcases Finset.mem_insert.mp hy with rfl | hyV
    · exact (getLast_ge_mem_of_pairwise d Q topK hcond.2 hpair x (List.mem_toFinset.mp hx)).trans
        hbA
    · exact hmin x hx y hyV hy_not

/-- Scan a leaf's entries for `k`-NN, pruning any candidate `A` for which `canPrune A b` holds
against the current `k`-NN threshold `b` (`main.tex:215`). -/
noncomputable def scanLeafEntriesKnn {α : Type*} (d : α → α → ℝ)
    (canPrune : α → ℝ → Prop) (Q : α) (k : ℕ) : List α → List α → List α
  | [], topK => topK
  | A :: rest, topK => by
    classical
    let nextTopK := match knnThreshold d Q k topK with
      | some b => if canPrune A b then topK else updateTopK d Q k topK A
      | none => updateTopK d Q k topK A
    exact scanLeafEntriesKnn d canPrune Q k rest nextTopK

private theorem scanLeafEntriesKnn_sound {α : Type*} [DecidableEq α] (d : α → α → ℝ)
    (canPrune : α → ℝ → Prop) (Q : α) (k : ℕ)
    (hprune : ∀ A b, canPrune A b → b ≤ d A Q) :
    ∀ (entries : List α) (V : Finset α) (topK : List α),
      IsTopKBuffer d Q k V topK →
      IsTopKBuffer d Q k (V ∪ entries.toFinset)
        (scanLeafEntriesKnn d canPrune Q k entries topK) := by
  intro entries
  induction entries with
  | nil =>
    intro V topK hbuf
    simpa [scanLeafEntriesKnn] using hbuf
  | cons A rest ih =>
    intro V topK hbuf
    classical
    dsimp only [scanLeafEntriesKnn]
    have hstep : IsTopKBuffer d Q k (insert A V)
        (match knnThreshold d Q k topK with
          | some b => if canPrune A b then topK else updateTopK d Q k topK A
          | none => updateTopK d Q k topK A) := by
      cases hth : knnThreshold d Q k topK with
      | none => exact updateTopK_preserves_isTopKBuffer d Q k hbuf A
      | some b =>
        dsimp
        split_ifs with hp
        · exact isTopKBuffer_insert_of_ge_threshold d Q k hbuf hth (hprune A b hp)
        · exact updateTopK_preserves_isTopKBuffer d Q k hbuf A
    have hunion : V ∪ (A :: rest).toFinset = insert A V ∪ rest.toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
      tauto
    rw [hunion]
    exact ih (insert A V) _ hstep

private theorem isTopKBuffer_union_of_forall_ge {α : Type*} [DecidableEq α]
    (d : α → α → ℝ) (Q : α) (k : ℕ) {V W : Finset α} {topK : List α}
    (hbuf : IsTopKBuffer d Q k V topK) {b : ℝ}
    (hth : knnThreshold d Q k topK = some b) (hW : ∀ A ∈ W, b ≤ d A Q) :
    IsTopKBuffer d Q k (V ∪ W) topK := by
  induction W using Finset.induction_on with
  | empty => simpa using hbuf
  | insert A W' _ ih =>
    have hprev := ih (fun x hx ↦ hW x (Finset.mem_insert_of_mem hx))
    have hstep := isTopKBuffer_insert_of_ge_threshold d Q k hprev hth
      (hW A (Finset.mem_insert_self A W'))
    have heq : V ∪ insert A W' = insert A (V ∪ W') := by
      ext x; simp [Finset.mem_union, Finset.mem_insert]
    rwa [heq]

/-- Process one sorted priority queue for exact `k`-NN with early queue abandonment
(`main.tex:213-215`). -/
noncomputable def processPriorityQueueKnn {α β γ : Type*} (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) (k : ℕ) :
    List (β × List α) → List α → List α
  | [], topK => topK
  | (sum, entries) :: rest, topK => by
    classical
    exact match knnThreshold d Q k topK with
      | some b =>
        if b ≤ nodeLbd sum (E_q Q) then
          topK
        else
          processPriorityQueueKnn d nodeLbd canPrune E_q Q k rest
            (scanLeafEntriesKnn d canPrune Q k entries topK)
      | none =>
        processPriorityQueueKnn d nodeLbd canPrune E_q Q k rest
          (scanLeafEntriesKnn d canPrune Q k entries topK)

private def leavesSeriesFinset {α β : Type*} [DecidableEq α] : List (β × List α) → Finset α
  | [] => ∅
  | lf :: rest => lf.2.toFinset ∪ leavesSeriesFinset rest

private theorem mem_leavesSeriesFinset_iff {α β : Type*} [DecidableEq α]
    (pq : List (β × List α)) (A : α) :
    A ∈ leavesSeriesFinset pq ↔ ∃ lf ∈ pq, A ∈ lf.2 := by
  induction pq with
  | nil => simp [leavesSeriesFinset]
  | cons lf rest ih =>
    simp only [leavesSeriesFinset, Finset.mem_union, List.mem_toFinset, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨lf', hlf', hA⟩)
      · exact ⟨lf, Or.inl rfl, h⟩
      · exact ⟨lf', Or.inr hlf', hA⟩
    · rintro ⟨lf', rfl | hlf', hA⟩
      · exact Or.inl hA
      · exact Or.inr ⟨lf', hlf', hA⟩

private theorem processPriorityQueueKnn_sound {α β γ : Type*} [DecidableEq α] (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) (k : ℕ)
    (hprune : ∀ A b, canPrune A b → b ≤ d A Q) :
    ∀ (pq : List (β × List α)) (V : Finset α) (topK : List α),
      pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q)) →
      (∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q) →
      IsTopKBuffer d Q k V topK →
      IsTopKBuffer d Q k (V ∪ leavesSeriesFinset pq)
        (processPriorityQueueKnn d nodeLbd canPrune E_q Q k pq topK) := by
  intro pq
  induction pq with
  | nil =>
    intro V topK _ _ hbuf
    simpa [processPriorityQueueKnn, leavesSeriesFinset] using hbuf
  | cons hd rest ih =>
    rcases hd with ⟨sum, entries⟩
    intro V topK hsorted hvalid hbuf
    classical
    have hpair := List.pairwise_cons.mp hsorted
    have hvalid_rest : ∀ lf ∈ rest, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q :=
      fun lf hlf ↦ hvalid lf (List.mem_cons_of_mem _ hlf)
    dsimp only [processPriorityQueueKnn]
    cases hth : knnThreshold d Q k topK with
    | none =>
      have hscan := scanLeafEntriesKnn_sound d canPrune Q k hprune entries V topK hbuf
      have hres := ih (V ∪ entries.toFinset) _ hpair.2 hvalid_rest hscan
      have heq : V ∪ leavesSeriesFinset ((sum, entries) :: rest) =
          (V ∪ entries.toFinset) ∪ leavesSeriesFinset rest := by
        simp [leavesSeriesFinset, Finset.union_assoc]
      rwa [heq]
    | some b =>
      dsimp
      split_ifs with habandon
      · refine isTopKBuffer_union_of_forall_ge d Q k hbuf hth ?_
        intro A hA
        rw [mem_leavesSeriesFinset_iff] at hA
        obtain ⟨lf, hlf, hAlf⟩ := hA
        rcases List.mem_cons.mp hlf with rfl | hrest
        · exact habandon.trans (hvalid (sum, entries) List.mem_cons_self A hAlf)
        · exact habandon.trans
            ((hpair.1 lf hrest).trans (hvalid lf (List.mem_cons_of_mem _ hrest) A hAlf))
      · have hscan := scanLeafEntriesKnn_sound d canPrune Q k hprune entries V topK hbuf
        have hres := ih (V ∪ entries.toFinset) _ hpair.2 hvalid_rest hscan
        have heq : V ∪ leavesSeriesFinset ((sum, entries) :: rest) =
            (V ∪ entries.toFinset) ∪ leavesSeriesFinset rest := by
          simp [leavesSeriesFinset, Finset.union_assoc]
        rwa [heq]

/-- Process multiple worker priority queues for exact `k`-NN (`main.tex:209-215`). -/
noncomputable def processWorkerQueuesKnn {α β γ : Type*} (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) (k : ℕ) :
    List (List (β × List α)) → List α → List α
  | [], topK => topK
  | pq :: pqs, topK =>
    processWorkerQueuesKnn d nodeLbd canPrune E_q Q k pqs
      (processPriorityQueueKnn d nodeLbd canPrune E_q Q k pq topK)

private def queuesSeriesFinset {α β : Type*} [DecidableEq α] :
    List (List (β × List α)) → Finset α
  | [] => ∅
  | pq :: pqs => leavesSeriesFinset pq ∪ queuesSeriesFinset pqs

private theorem mem_queuesSeriesFinset_iff {α β : Type*} [DecidableEq α]
    (queues : List (List (β × List α))) (A : α) :
    A ∈ queuesSeriesFinset queues ↔ ∃ pq ∈ queues, ∃ lf ∈ pq, A ∈ lf.2 := by
  induction queues with
  | nil => simp [queuesSeriesFinset]
  | cons pq pqs ih =>
    simp only [queuesSeriesFinset, Finset.mem_union, mem_leavesSeriesFinset_iff, List.mem_cons, ih]
    constructor
    · rintro (⟨lf, hlf, hA⟩ | ⟨q, hq, lf, hlf, hA⟩)
      · exact ⟨pq, Or.inl rfl, lf, hlf, hA⟩
      · exact ⟨q, Or.inr hq, lf, hlf, hA⟩
    · rintro ⟨q, rfl | hq, lf, hlf, hA⟩
      · exact Or.inl ⟨lf, hlf, hA⟩
      · exact Or.inr ⟨q, hq, lf, hlf, hA⟩

private theorem processWorkerQueuesKnn_sound {α β γ : Type*} [DecidableEq α] (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ) (Q : α) (k : ℕ)
    (hprune : ∀ A b, canPrune A b → b ≤ d A Q) :
    ∀ (queues : List (List (β × List α))) (V : Finset α) (topK : List α),
      (∀ pq ∈ queues, pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q))) →
      (∀ pq ∈ queues, ∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q) →
      IsTopKBuffer d Q k V topK →
      IsTopKBuffer d Q k (V ∪ queuesSeriesFinset queues)
        (processWorkerQueuesKnn d nodeLbd canPrune E_q Q k queues topK) := by
  intro queues
  induction queues with
  | nil =>
    intro V topK _ _ hbuf
    simpa [processWorkerQueuesKnn, queuesSeriesFinset] using hbuf
  | cons pq pqs ih =>
    intro V topK hsorted hvalid hbuf
    dsimp only [processWorkerQueuesKnn]
    have h1 := processPriorityQueueKnn_sound d nodeLbd canPrune E_q Q k hprune pq V topK
      (hsorted pq List.mem_cons_self) (hvalid pq List.mem_cons_self) hbuf
    have h2 := ih (V ∪ leavesSeriesFinset pq) _
      (fun q hq ↦ hsorted q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq)) h1
    have heq : V ∪ queuesSeriesFinset (pq :: pqs) =
        (V ∪ leavesSeriesFinset pq) ∪ queuesSeriesFinset pqs := by
      simp [queuesSeriesFinset, Finset.union_assoc]
    rwa [heq]

/-- General exact `k`-NN theorem for MESSI/SOFA tree indexing (`main.tex:215`):
starting from an empty buffer and processing sorted worker priority queues covering all leaves
with early queue abandonment and sound candidate pruning returns an exact `k`-NN set of `Q` over
all series stored in `t`. -/
theorem exact_knn_tree_search {α β γ : Type*} [DecidableEq α] (d : α → α → ℝ)
    (nodeLbd : β → γ → ℝ) (canPrune : α → ℝ → Prop) (E_q : α → γ)
    (t : IndexTree α β) (hvalid : t.IsValidLBD d nodeLbd E_q)
    (Q : α) (k : ℕ)
    (hprune : ∀ A b, canPrune A b → b ≤ d A Q)
    (queues : List (List (β × List α)))
    (hsorted : ∀ pq ∈ queues,
      pq.Pairwise (fun l₁ l₂ ↦ nodeLbd l₁.1 (E_q Q) ≤ nodeLbd l₂.1 (E_q Q)))
    (hsub : ∀ pq ∈ queues, ∀ lf ∈ pq, lf ∈ t.pruneCollect nodeLbd E_q Q none)
    (hcov : ∀ lf ∈ t.pruneCollect nodeLbd E_q Q none, ∃ pq ∈ queues, lf ∈ pq) :
    IsKNearestNeighbors d t.allSeries.toFinset Q k
      (processWorkerQueuesKnn d nodeLbd canPrune E_q Q k queues []).toFinset := by
  have hq_valid : ∀ pq ∈ queues, ∀ lf ∈ pq, ∀ A ∈ lf.2, nodeLbd lf.1 (E_q Q) ≤ d A Q :=
    fun pq hpq lf hlf ↦
      (IndexTree.pruneCollect_valid_and_sub Q none t hvalid lf (hsub pq hpq lf hlf)).1
  have hinit_buf : IsTopKBuffer d Q k ∅ ([] : List α) := by
    refine ⟨List.Pairwise.nil, List.nodup_nil, (isKNearestNeighbors_iff _ _ _ _ _).mpr ?_⟩
    simp
  have hres := processWorkerQueuesKnn_sound d nodeLbd canPrune E_q Q k hprune queues ∅ []
    hsorted hq_valid hinit_buf
  have hset_eq : (∅ : Finset α) ∪ queuesSeriesFinset queues = t.allSeries.toFinset := by
    ext A
    simp only [Finset.empty_union, mem_queuesSeriesFinset_iff, List.mem_toFinset]
    constructor
    · rintro ⟨pq, hpq, lf, hlf, hA⟩
      exact (IndexTree.pruneCollect_valid_and_sub Q none t hvalid lf (hsub pq hpq lf hlf)).2 A hA
    · intro hA
      rcases IndexTree.pruneCollect_sound Q none t hvalid A hA with
        ⟨lf, hlf, hAlf⟩ | ⟨_, hEq, _⟩
      · obtain ⟨pq, hpq, hlfpq⟩ := hcov lf hlf
        exact ⟨pq, hpq, lf, hlfpq, hAlf⟩
      · cases hEq
  rw [hset_eq] at hres
  exact hres.2.2

end Papers.arxiv_2411_17483
