module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Therese Biedl, Prashant Gokhale, "Finding
   maximum matchings in RDV graphs efficiently", arXiv:2406.03632,
   https://arxiv.org/abs/2406.03632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03632.SegTree
public import Papers.arxiv_2406_03632.WordRAMLayout
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Word-RAM Phase 3 base: combinatorial bridge, FIFO queues, and step realizations

This module provides the foundational lemmas, Word-RAM Phase-3 programs, realization
certificates, loop invariant, and inner leaf-scan simulation for the delayed-greedy
matching loop of Biedl and Gokhale (`main.tex:380-412, 517-525`), consumed by
`WordRAMGreedyLoop`.

## Main definitions

- `Papers.arxiv_2406_03632.greedyLeafStep`: single leaf-endpoint segment-tree lookup step.
- `Papers.arxiv_2406_03632.greedyOuterStep`: single vertex step of Algorithm 2 on the Word RAM.
- `Papers.arxiv_2406_03632.GreedyPreState`: memory precondition produced by Phases 1–2.

## Main results

- `Papers.arxiv_2406_03632.adj_iff_exists_leaf_isAncestor_top_of_bottomUp`: bottom-up
  adjacency via leaf-ancestor queries.
- `Papers.arxiv_2406_03632.greedyLeafStep_realizes` and
  `Papers.arxiv_2406_03632.greedyOuterStep_realizes`: `Basis.exact` step realizations.
- `Papers.arxiv_2406_03632.greedyLeaf_run`: exact leaf-loop correctness and safety.
-/

public section

namespace Papers.arxiv_2406_03632

open SimpleGraph
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write StateTransitionSpec.clientState_map

/-! ## Pure combinatorial bridge: bottom-up adjacency and deepest active ancestors -/

/-- In a bottom-up enumeration `σ` of a `BoundedLeafInstance`, an earlier vertex `σ i` (`i < j`)
is adjacent to `σ j` iff `top (σ i)` is an ancestor of at least one leaf endpoint of `σ j`. -/
theorem adj_iff_exists_leaf_isAncestor_top_of_bottomUp (inst : BoundedLeafInstance)
    {σ : Fin inst.n ≃ Fin inst.n} (hbu : inst.rep.IsBottomUpOrder σ)
    {i j : Fin inst.n} (hij : i < j) :
    inst.G.Adj (σ i) (σ j) ↔
      ∃ b ∈ inst.rep.leaves (σ j),
        inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ i)) b := by
  have hdist_le : inst.T.dist inst.root (inst.rep.top (σ j)) ≤
      inst.T.dist inst.root (inst.rep.top (σ i)) :=
    hbu.dist_le (le_of_lt hij)
  constructor
  · intro hadj
    obtain ⟨_, hw⟩ := (inst.rep.adj_iff (σ i) (σ j)).mp hadj
    have htop_mem : inst.rep.top (σ i) ∈ inst.rep.subtree (σ j) :=
      inst.rep.top_mem_of_inter_of_dist_le hw hdist_le
    rw [inst.rep.subtree_eq_biUnion_paths (σ j), Set.mem_iUnion₂] at htop_mem
    obtain ⟨b, hb, hpath⟩ := htop_mem
    exact ⟨b, hb, ((mem_downwardPath_iff inst.rep.isTree).mp hpath).2⟩
  · rintro ⟨b, hb, hanc⟩
    have hb_mem : b ∈ inst.rep.subtree (σ j) := inst.rep.leaves_subset (σ j) hb
    have htopj_b : inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ j)) b :=
      inst.rep.top_isAncestor (σ j) hb_mem
    have htopj_topi : inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ j))
        (inst.rep.top (σ i)) := by
      rcases isAncestor_total_of_common_descendant inst.rep.isTree htopj_b hanc with h | h
      · exact h
      · have hle2 :=
          (isAncestor_iff_dist_le_of_common_descendant inst.rep.isTree hanc htopj_b).mp h
        have hEq := eq_of_isAncestor_of_dist_eq inst.rep.isTree hanc htopj_b
          (le_antisymm hle2 hdist_le)
        rw [hEq]; exact inst.rep.isTree.isAncestor_refl _ _
    have hmem_j : inst.rep.top (σ i) ∈ inst.rep.subtree (σ j) := by
      rw [inst.rep.subtree_eq_biUnion_paths (σ j), Set.mem_iUnion₂]
      exact ⟨b, hb, (mem_downwardPath_iff inst.rep.isTree).mpr ⟨htopj_topi, hanc⟩⟩
    exact (inst.rep.adj_iff (σ i) (σ j)).mpr
      ⟨fun hEq ↦ (ne_of_lt hij) (σ.injective hEq), ⟨inst.rep.top (σ i), inst.rep.top_mem _, hmem_j⟩⟩

/-- Whenever a node `b` has at least one active marked ancestor, it has a unique deepest one. -/
private theorem exists_deepest_active_ancestor (inst : BoundedLeafInstance)
    (active : Fin inst.m → Bool) (b : Fin inst.m)
    (hex : ∃ u : Fin inst.m, inst.isTopBool u = true ∧ active u = true ∧
      inst.rep.isTree.IsAncestor inst.root u b) :
    ∃ uStar : Fin inst.m, inst.isTopBool uStar = true ∧ active uStar = true ∧
      inst.rep.isTree.IsAncestor inst.root uStar b ∧
      ∀ u : Fin inst.m, inst.isTopBool u = true → active u = true →
        inst.rep.isTree.IsAncestor inst.root u b →
        inst.rep.isTree.IsAncestor inst.root u uStar := by
  classical
  let S : Finset (Fin inst.m) := Finset.univ.filter fun u ↦
    inst.isTopBool u = true ∧ active u = true ∧ inst.rep.isTree.IsAncestor inst.root u b
  have hS : S.Nonempty := by
    obtain ⟨u, h1, h2, h3⟩ := hex
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1, h2, h3⟩⟩
  obtain ⟨uStar, huStar, hmax⟩ := S.exists_max_image (fun u ↦ inst.T.dist inst.root u) hS
  obtain ⟨_, htS, haS, hancS⟩ := Finset.mem_filter.mp huStar
  refine ⟨uStar, htS, haS, hancS, fun u ht ha hanc ↦ ?_⟩
  have hle : inst.T.dist inst.root u ≤ inst.T.dist inst.root uStar :=
    hmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ht, ha, hanc⟩)
  rcases isAncestor_total_of_common_descendant inst.rep.isTree hanc hancS with h | h
  · exact h
  · have hle2 :=
      (isAncestor_iff_dist_le_of_common_descendant inst.rep.isTree hancS hanc).mp h
    have hEq := eq_of_isAncestor_of_dist_eq inst.rep.isTree hancS hanc (le_antisymm hle2 hle)
    rw [hEq]; exact inst.rep.isTree.isAncestor_refl _ _

/-- Exact identification of `segQueryProg` on `E.bracketVal active` at `q = E.qPos b`. -/
private theorem segQuery_bracketVal_spec (inst : BoundedLeafInstance)
    {sumBase maxBase h : ℕ} {active : Fin inst.m → Bool} {s : Memory.State}
    (hinv : SegTreeInv sumBase maxBase h (inst.toCompressedEulerTour.bracketVal active) s)
    (h2K : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ h) (b : Fin inst.m) :
    let E := inst.toCompressedEulerTour
    let P := 2 ^ h
    let pos := (Memory.spec 0).clientResult s
      (segQueryProg (((sumBase, maxBase), (P, h)), E.qPos b))
    ((∀ u : Fin inst.m, inst.isTopBool u = true → active u = true →
        ¬inst.rep.isTree.IsAncestor inst.root u b) → pos = P) ∧
    (∀ uStar : Fin inst.m, inst.isTopBool uStar = true → active uStar = true →
      inst.rep.isTree.IsAncestor inst.root uStar b →
      (∀ u : Fin inst.m, inst.isTopBool u = true → active u = true →
        inst.rep.isTree.IsAncestor inst.root u b →
        inst.rep.isTree.IsAncestor inst.root u uStar) →
      pos = E.tin uStar ∧ pos < P) := by
  set E := inst.toCompressedEulerTour
  set P := 2 ^ h
  have hqP : E.qPos b ≤ P := le_trans (E.qPos_le b) h2K
  have hqspec := segQueryProg_spec hinv hqP
  set pos := (Memory.spec 0).clientResult s (segQueryProg (((sumBase, maxBase), (P, h)), E.qPos b))
  constructor
  · intro hnone
    by_contra hne
    obtain ⟨_, hpos_sum, _⟩ := hqspec.2 hne
    have hle := E.suffixSum_le_zero_of_no_active_ancestor active b hnone pos
    exact absurd hpos_sum (not_lt.mpr hle)
  · intro uStar htS haS hancS hdeep
    obtain ⟨htin_lt, hsum1, hsuff⟩ :=
      E.deepest_active_ancestor_spec active b uStar htS haS hancS hdeep
    have hne : pos ≠ P := fun heq ↦ by
      have hle := hqspec.1 heq (E.tin uStar) htin_lt
      omega
    obtain ⟨hpos_lt, hpos_sum, hpos_suff⟩ := hqspec.2 hne
    have hEq : pos = E.tin uStar := by
      by_contra hne2
      rcases lt_or_gt_of_ne hne2 with hlt | hgt
      · have := hpos_suff (E.tin uStar) hlt htin_lt; omega
      · exact absurd hpos_sum (not_lt.mpr (hsuff pos hgt hpos_lt))
    exact ⟨hEq, by change pos < P; rw [hEq]; exact lt_of_lt_of_le htin_lt hqP⟩

/-! ## Canonical FIFO queues and linked-list chain representation -/

/-- Boolean indicator of whether tree node `u` currently owns at least one free index in `F`. -/
noncomputable def activeBool (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) : Bool := by
  classical
  exact decide (∃ i ∈ F, inst.rep.top (σ i) = u)

theorem activeBool_eq_true_iff (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) :
    activeBool inst σ F u = true ↔ ∃ i ∈ F, inst.rep.top (σ i) = u := by
  classical
  unfold activeBool; simp

theorem activeBool_empty (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n) :
    activeBool inst σ ∅ = fun _ ↦ false := by
  classical
  ext u; unfold activeBool; simp

/-- Canonical strictly increasing FIFO queue of free bottom-up indices whose `top` is `u`. -/
noncomputable def qList (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) : List (Fin inst.n) := by
  classical
  exact (List.finRange inst.n).filter fun i ↦ decide (i ∈ F ∧ inst.rep.top (σ i) = u)

theorem mem_qList_iff (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) (i : Fin inst.n) :
    i ∈ qList inst σ F u ↔ i ∈ F ∧ inst.rep.top (σ i) = u := by
  classical
  simp [qList]

theorem qList_pairwise_lt (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) :
    (qList inst σ F u).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange inst.n).filter _

theorem qList_eq_nil_iff (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) :
    qList inst σ F u = [] ↔ activeBool inst σ F u = false := by
  classical
  rw [List.eq_nil_iff_forall_not_mem, Bool.eq_false_iff, ne_eq, activeBool_eq_true_iff]
  simp [mem_qList_iff]

theorem qList_empty (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (u : Fin inst.m) : qList inst σ ∅ u = [] := by
  classical
  simp [qList]

theorem qList_erase_head (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (u : Fin inst.m) (hd : Fin inst.n) (tl : List (Fin inst.n))
    (hq : qList inst σ F u = hd :: tl) :
    qList inst σ (F.erase hd) u = tl ∧
    (∀ u' : Fin inst.m, u' ≠ u → qList inst σ (F.erase hd) u' = qList inst σ F u') := by
  classical
  have hhd_mem : hd ∈ qList inst σ F u := hq ▸ List.mem_cons_self
  have hhd_top : inst.rep.top (σ hd) = u := ((mem_qList_iff inst σ F u hd).mp hhd_mem).2
  have hnod : (qList inst σ F u).Nodup := (qList_pairwise_lt inst σ F u).imp ne_of_lt
  rw [hq] at hnod
  have hhd_nt : hd ∉ tl := (List.nodup_cons.mp hnod).1
  constructor
  · have hfilt : qList inst σ (F.erase hd) u =
        (qList inst σ F u).filter (fun i ↦ decide (i ≠ hd)) := by
      unfold qList
      rw [List.filter_filter]
      refine List.filter_congr fun i _ ↦ ?_
      by_cases hi : i = hd <;> simp [Finset.mem_erase, hi]
    rw [hfilt, hq, List.filter_cons]
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact List.filter_eq_self.mpr fun x hx ↦ by
      simp only [decide_eq_true_eq]; exact fun hEq ↦ hhd_nt (hEq ▸ hx)
  · intro u' hu'
    unfold qList
    refine List.filter_congr fun i _ ↦ ?_
    by_cases hi : i = hd
    · subst hi; simp [hhd_top, hu'.symm]
    · simp [Finset.mem_erase, hi]

theorem qList_insert_tail (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (j : Fin inst.n) (hFlt : ∀ x ∈ F, x < j) :
    qList inst σ (insert j F) (inst.rep.top (σ j)) =
      qList inst σ F (inst.rep.top (σ j)) ++ [j] ∧
    (∀ u' : Fin inst.m, u' ≠ inst.rep.top (σ j) →
      qList inst σ (insert j F) u' = qList inst σ F u') := by
  classical
  set u := inst.rep.top (σ j)
  constructor
  · have hsplit : List.finRange inst.n =
        (List.finRange inst.n).take j.1 ++ j :: (List.finRange inst.n).drop (j.1 + 1) := by
      have hj_lt : j.1 < (List.finRange inst.n).length := by simp
      have h1 := (List.take_append_drop j.1 (List.finRange inst.n)).symm
      rw [List.drop_eq_getElem_cons hj_lt] at h1
      simpa using h1
    have hlt_take : ∀ x ∈ (List.finRange inst.n).take j.1, x < j := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt j.2)] at hk
      rw [List.getElem_take, List.getElem_finRange]
      exact Fin.lt_def.mpr hk
    have hgt_drop : ∀ x ∈ (List.finRange inst.n).drop (j.1 + 1), j < x := fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      rw [List.length_drop, List.length_finRange] at hk
      rw [List.getElem_drop, List.getElem_finRange]
      simp only [Fin.lt_def, Fin.val_cast]; omega
    have hdrop_nil : ∀ (S : Finset (Fin inst.n)), (∀ x ∈ S, x ≤ j) →
        ((List.finRange inst.n).drop (j.1 + 1)).filter
          (fun i ↦ decide (i ∈ S ∧ inst.rep.top (σ i) = u)) = [] := fun S hSle ↦
      List.filter_eq_nil_iff.mpr fun x hx ↦ by
        simp only [decide_eq_true_eq, not_and]
        intro hxS; exact absurd (hgt_drop x hx) (not_lt.mpr (hSle x hxS))
    have htake_eq : ((List.finRange inst.n).take j.1).filter
        (fun i ↦ decide (i ∈ insert j F ∧ inst.rep.top (σ i) = u)) =
        ((List.finRange inst.n).take j.1).filter
          (fun i ↦ decide (i ∈ F ∧ inst.rep.top (σ i) = u)) :=
      List.filter_congr fun x hx ↦ by
        have hne : x ≠ j := ne_of_lt (hlt_take x hx)
        simp [Finset.mem_insert, hne]
    have hj_nmem : j ∉ F := fun h ↦ lt_irrefl j (hFlt j h)
    unfold qList
    rw [hsplit, List.filter_append, List.filter_append, List.filter_cons, List.filter_cons,
      htake_eq, hdrop_nil (insert j F) (fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact le_rfl
        · exact le_of_lt (hFlt x hxF)),
      hdrop_nil F (fun x hx ↦ le_of_lt (hFlt x hx))]
    simp [u, hj_nmem]
  · intro u' hu'
    unfold qList
    refine List.filter_congr fun i _ ↦ ?_
    by_cases hi : i = j
    · subst hi; simp [u, hu'.symm]
    · simp [Finset.mem_insert, hi]

/-- At the deepest active marked ancestor `uStar` of `b`, the head `hd` of `qList F uStar`
belongs to `F`, has `top (σ hd)` an ancestor of `b`, and satisfies `hd ≤ i` for every `i ∈ F`
whose `top (σ i)` is an ancestor of `b`. -/
private theorem qList_head_min_of_deepest (inst : BoundedLeafInstance)
    {σ : Fin inst.n ≃ Fin inst.n} (hbu : inst.rep.IsBottomUpOrder σ)
    {F : Finset (Fin inst.n)} {b uStar : Fin inst.m} {hd : Fin inst.n} {tl : List (Fin inst.n)}
    (hq : qList inst σ F uStar = hd :: tl)
    (hancS : inst.rep.isTree.IsAncestor inst.root uStar b)
    (hdeep : ∀ u : Fin inst.m, inst.isTopBool u = true → activeBool inst σ F u = true →
      inst.rep.isTree.IsAncestor inst.root u b → inst.rep.isTree.IsAncestor inst.root u uStar) :
    hd ∈ F ∧ inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ hd)) b ∧
    ∀ i ∈ F, inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ i)) b → hd ≤ i := by
  have hhd := (mem_qList_iff inst σ F uStar hd).mp (hq ▸ List.mem_cons_self)
  refine ⟨hhd.1, hhd.2.symm ▸ hancS, fun i hiF hianc ↦ ?_⟩
  set ui := inst.rep.top (σ i)
  have hui_top : inst.isTopBool ui = true := (inst.isTopBool_eq_true_iff ui).mpr ⟨σ i, rfl⟩
  have hui_act : activeBool inst σ F ui = true :=
    (activeBool_eq_true_iff inst σ F ui).mpr ⟨i, hiF, rfl⟩
  have hui_anc : inst.rep.isTree.IsAncestor inst.root ui uStar :=
    hdeep ui hui_top hui_act hianc
  by_cases hEq : ui = uStar
  · have hi_mem : i ∈ hd :: tl := hq ▸ (mem_qList_iff inst σ F uStar i).mpr ⟨hiF, hEq⟩
    rcases List.mem_cons.mp hi_mem with rfl | hitl
    · exact le_rfl
    · have hpw := qList_pairwise_lt inst σ F uStar
      rw [hq, List.pairwise_cons] at hpw
      exact le_of_lt (hpw.1 i hitl)
  · by_contra hnotle
    have hilt : i < hd := lt_of_not_ge hnotle
    have hbu_le : inst.T.dist inst.root (inst.rep.top (σ hd)) ≤
        inst.T.dist inst.root (inst.rep.top (σ i)) :=
      hbu.dist_le (le_of_lt hilt)
    rw [hhd.2] at hbu_le
    have hle2 :=
      (isAncestor_iff_dist_le_of_common_descendant inst.rep.isTree hianc hancS).mp hui_anc
    exact hEq (eq_of_isAncestor_of_dist_eq inst.rep.isTree hianc hancS
      (le_antisymm hle2 hbu_le))

/-- Linked-list chain predicate for `activeNext[0..n-1]` with sentinel `n`. -/
@[expose] def activeChainMatches (mem : ℕ → ℕ) (nxtBase n : ℕ) : List (Fin n) → Prop
  | [] => True
  | [x] => mem (nxtBase + x.1) = n
  | x :: y :: rest => mem (nxtBase + x.1) = y.1 ∧ activeChainMatches mem nxtBase n (y :: rest)

@[simp]
theorem activeChainMatches_singleton (mem : ℕ → ℕ) (nxtBase n : ℕ) (x : Fin n) :
    activeChainMatches mem nxtBase n [x] ↔ mem (nxtBase + x.1) = n :=
  Iff.rfl

theorem activeChainMatches_of_mem_eq {mem₁ mem₂ : ℕ → ℕ} {nxtBase n : ℕ}
    {l : List (Fin n)} (h : activeChainMatches mem₁ nxtBase n l)
    (heq : ∀ x ∈ l, mem₂ (nxtBase + x.1) = mem₁ (nxtBase + x.1)) :
    activeChainMatches mem₂ nxtBase n l := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil =>
      dsimp only [activeChainMatches] at h ⊢
      rw [heq x List.mem_cons_self, h]
    | cons y ys =>
      dsimp only [activeChainMatches] at h ⊢
      exact ⟨(heq x List.mem_cons_self).trans h.1,
        ih h.2 fun z hz ↦ heq z (List.mem_cons_of_mem x hz)⟩

theorem activeChainMatches_append_singleton {mem : ℕ → ℕ} {nxtBase n : ℕ}
    (h : Fin n) (tl : List (Fin n)) (j : Fin n) (hj_nmem : j ∉ h :: tl)
    (hnod : (h :: tl).Nodup) (hch : activeChainMatches mem nxtBase n (h :: tl)) :
    let last := (h :: tl).getLast (List.cons_ne_nil h tl)
    let mem' := Function.update (Function.update mem (nxtBase + j.1) n) (nxtBase + last.1) j.1
    activeChainMatches mem' nxtBase n ((h :: tl) ++ [j]) := by
  induction tl generalizing h with
  | nil =>
    dsimp only [List.cons_append, List.nil_append, List.getLast_singleton, activeChainMatches]
    have hjh : j ≠ h := fun heq ↦ hj_nmem (heq ▸ List.mem_cons_self)
    refine ⟨Function.update_self _ _ _, ?_⟩
    rw [Function.update_of_ne (fun heq ↦ hjh (Fin.ext (Nat.add_left_cancel heq))),
      Function.update_self]
  | cons y ys ih =>
    obtain ⟨h_nmem, hnod_y⟩ := List.nodup_cons.mp hnod
    have hlast_mem : (y :: ys).getLast (List.cons_ne_nil y ys) ∈ y :: ys := List.getLast_mem _
    have hne_last : h ≠ (y :: ys).getLast (List.cons_ne_nil y ys) :=
      fun heq ↦ h_nmem (heq ▸ hlast_mem)
    have hne_j : h ≠ j := fun heq ↦ hj_nmem (heq ▸ List.mem_cons_self)
    have hj_nmem_y : j ∉ y :: ys := fun hm ↦ hj_nmem (List.mem_cons_of_mem h hm)
    dsimp only [List.cons_append, activeChainMatches] at hch ⊢
    refine ⟨?_, ih y hj_nmem_y hnod_y hch.2⟩
    rw [List.getLast_cons (List.cons_ne_nil y ys)]
    have h1 : nxtBase + h.1 ≠ nxtBase + ((y :: ys).getLast (List.cons_ne_nil y ys)).1 :=
      fun heq ↦ hne_last (Fin.ext (Nat.add_left_cancel heq))
    have h2 : nxtBase + h.1 ≠ nxtBase + j.1 :=
      fun heq ↦ hne_j (Fin.ext (Nat.add_left_cancel heq))
    rw [Function.update_of_ne h1, Function.update_of_ne h2, hch.1]

/-- Free neighbors of bottom-up vertex `j` in `F` under `inst.G.comap σ`. -/
noncomputable def freeNbrs (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (j : Fin inst.n) : Finset (Fin inst.n) := by
  classical
  exact F.filter fun i ↦ (inst.G.comap σ).Adj i j

theorem mem_freeNbrs_iff (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n)
    (F : Finset (Fin inst.n)) (j i : Fin inst.n) :
    i ∈ freeNbrs inst σ F j ↔ i ∈ F ∧ (inst.G.comap σ).Adj i j := by
  classical
  simp [freeNbrs]

/-! ## Word-RAM Phase-3 programs -/

/-- Type alias for Phase-3 immutable parameters `(((base, m), n), (P, h))`. -/
abbrev GreedyParam : Type := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ))

/-- Single leaf-endpoint lookup step: query `segQueryProg` at `qPos[leafList[idx]]`, read the
deepest active ancestor's FIFO head `activeHead[invTin[pos]]`, and update `bestI`. -/
@[expose] def greedyLeafStep (d : GreedyParam × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1.1.1
  let m := d.1.1.1.2
  let n := d.1.1.2
  let P := d.1.2.1
  let h := d.1.2.2
  let idx := d.2.1
  let bestI := d.2.2
  let b ← Memory.read (inLeafListBase m n + idx)
  let q ← Memory.read (qPosBase base m + b)
  let pos ← segQueryProg (((segSumBase base m n, segMaxBase base m n), (P, h)), q)
  if pos < P then
    let u ← Memory.read (invTinBase base m n + pos)
    let cand ← Memory.read (activeHeadBase base m + u)
    if cand < bestI then
      pure (idx + 1, cand)
    else
      pure (idx + 1, bestI)
  else
    pure (idx + 1, bestI)

/-- Single vertex iteration of Algorithm 2 (delayed-greedy) on the Word RAM.
State `(j, outCnt)` tracks the current bottom-up index `j` and emitted edge count `outCnt`. -/
@[expose] def greedyOuterStep (d : GreedyParam × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let base := d.1.1.1.1
  let m := d.1.1.1.2
  let n := d.1.1.2
  let P := d.1.2.1
  let h := d.1.2.2
  let j := d.2.1
  let outCnt := d.2.2
  let v ← Memory.read (ordBase base m n + j)
  let lStart ← Memory.read (inLeafStartBase m n + v)
  let lEnd ← Memory.read (inLeafStartBase m n + (v + 1))
  let leafRes ← iterate greedyLeafStep d.1 (lEnd - lStart) (lStart, n)
  let bestI := leafRes.2
  if bestI < n then
    let uV ← Memory.read (ordBase base m n + bestI)
    let uNode ← Memory.read (inTopBase m + uV)
    let nxt ← Memory.read (activeNextBase base m n + bestI)
    Memory.write (activeHeadBase base m + uNode) nxt
    if nxt = n then
      Memory.write (activeTailBase base m + uNode) n
      let ti ← Memory.read (tinBase base m + uNode)
      let toutVal ← Memory.read (toutBase base m + uNode)
      segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (ti, 1))
      segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (toutVal, 1))
      Memory.write (outPairsAt base m n + 2 * outCnt) uV
      Memory.write (outPairsAt base m n + (2 * outCnt + 1)) v
      pure (j + 1, outCnt + 1)
    else
      Memory.write (outPairsAt base m n + 2 * outCnt) uV
      Memory.write (outPairsAt base m n + (2 * outCnt + 1)) v
      pure (j + 1, outCnt + 1)
  else
    let tNode ← Memory.read (inTopBase m + v)
    let hd ← Memory.read (activeHeadBase base m + tNode)
    Memory.write (activeNextBase base m n + j) n
    if hd = n then
      Memory.write (activeHeadBase base m + tNode) j
      Memory.write (activeTailBase base m + tNode) j
      let ti ← Memory.read (tinBase base m + tNode)
      let toutVal ← Memory.read (toutBase base m + tNode)
      segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (ti, 2))
      segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (toutVal, 0))
      pure (j + 1, outCnt)
    else
      let tl ← Memory.read (activeTailBase base m + tNode)
      Memory.write (activeNextBase base m n + tl) j
      Memory.write (activeTailBase base m + tNode) j
      pure (j + 1, outCnt)

theorem greedyOuterStep_eq (base m n P h j outCnt : ℕ) :
    greedyOuterStep ((((base, m), n), (P, h)), (j, outCnt)) = (do
      let v ← Memory.read (ordBase base m n + j)
      let lStart ← Memory.read (inLeafStartBase m n + v)
      let lEnd ← Memory.read (inLeafStartBase m n + (v + 1))
      let leafRes ← iterate greedyLeafStep (((base, m), n), (P, h)) (lEnd - lStart) (lStart, n)
      let bestI := leafRes.2
      if bestI < n then
        let uV ← Memory.read (ordBase base m n + bestI)
        let uNode ← Memory.read (inTopBase m + uV)
        let nxt ← Memory.read (activeNextBase base m n + bestI)
        Memory.write (activeHeadBase base m + uNode) nxt
        if nxt = n then
          Memory.write (activeTailBase base m + uNode) n
          let ti ← Memory.read (tinBase base m + uNode)
          let toutVal ← Memory.read (toutBase base m + uNode)
          segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (ti, 1))
          segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (toutVal, 1))
          Memory.write (outPairsAt base m n + 2 * outCnt) uV
          Memory.write (outPairsAt base m n + (2 * outCnt + 1)) v
          pure (j + 1, outCnt + 1)
        else
          Memory.write (outPairsAt base m n + 2 * outCnt) uV
          Memory.write (outPairsAt base m n + (2 * outCnt + 1)) v
          pure (j + 1, outCnt + 1)
      else
        let tNode ← Memory.read (inTopBase m + v)
        let hd ← Memory.read (activeHeadBase base m + tNode)
        Memory.write (activeNextBase base m n + j) n
        if hd = n then
          Memory.write (activeHeadBase base m + tNode) j
          Memory.write (activeTailBase base m + tNode) j
          let ti ← Memory.read (tinBase base m + tNode)
          let toutVal ← Memory.read (toutBase base m + tNode)
          segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (ti, 2))
          segUpdateProg (((segSumBase base m n, segMaxBase base m n), (P, h)), (toutVal, 0))
          pure (j + 1, outCnt)
        else
          let tl ← Memory.read (activeTailBase base m + tNode)
          Memory.write (activeNextBase base m n + tl) j
          Memory.write (activeTailBase base m + tNode) j
          pure (j + 1, outCnt)) := rfl

/-! ## Realization and read-only framing for `greedyLeafStep` and `greedyOuterStep` -/

/-- Arithmetic safety precondition for a single `greedyLeafStep` call. -/
@[expose] def GreedyLeafSafe (w : ℕ) (d : GreedyParam × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((base, m), n), (P, h)) := d.1
  let (idx, _) := d.2
  P = 2 ^ h ∧ 1 ≤ P ∧
  Fits w (inLeafListBase m n + idx + 1) ∧
  Fits w (segSumBase base m n + 2 * P) ∧
  Fits w (segMaxBase base m n + 2 * P) ∧
  Fits w (invTinBase base m n + P) ∧
  Fits w (activeHeadBase base m + m) ∧
  Fits w (qPosBase base m + m) ∧
  Fits w (4 * P) ∧
  s.mem (inLeafListBase m n + idx) < m ∧
  s.mem (qPosBase base m + s.mem (inLeafListBase m n + idx)) ≤ P ∧
  SegTreeValid (segSumBase base m n) (segMaxBase base m n) h s ∧
  let b := s.mem (inLeafListBase m n + idx)
  let q := s.mem (qPosBase base m + b)
  let pos := (Memory.spec 0).clientResult s
    (segQueryProg (((segSumBase base m n, segMaxBase base m n), (P, h)), q))
  pos < P → s.mem (invTinBase base m n + pos) < m

theorem clientState_greedyLeafStep (d : GreedyParam × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (greedyLeafStep d) = s := by
  unfold greedyLeafStep; dsimp only
  rw [clientState_bind_read, clientState_bind_read, clientState_bind, clientState_segQueryProg]
  split_ifs
  · rw [clientState_bind_read, clientState_bind_read]
    split_ifs <;> rfl
  · rfl

theorem greedyLeafStep_realizes :
    Realizes .exact greedyLeafStep (WordEncoding.encode (α := GreedyParam × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) GreedyLeafSafe (fun _ _ ↦ 0) := by
  unfold greedyLeafStep
  realize [segQueryProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, m⟩, n⟩, ⟨P, h'⟩⟩, ⟨idx, bestI⟩⟩
    obtain ⟨hP, hP1, hfi, hfs, hfm, hfinv, hfah, hfq, hf4, hb, hqP, hstv, hu⟩ := h
    dsimp only at *
    have : inLeafListBase m n = 6 + 2 * m + 2 * n := rfl
    have : qPosBase base m = base + 4 * m := rfl; have : activeHeadBase base m = base + 8 * m := rfl
    have : invTinBase base m n = base + 10 * m + 2 * n := rfl
    have : segSumBase base m n = base + 10 * m + 5 * n := rfl
    have : segMaxBase base m n = base + 10 * m + 13 * n + 2 := rfl
    try rw [clientState_segQueryProg] at *
    first
    | exact hP
    | exact hqP
    | exact hstv
    | omega
    | (refine hfi.of_le ?_; omega)
    | (refine hfs.of_le ?_; omega)
    | (refine hfm.of_le ?_; omega)

theorem memoryCost_greedyLeafStep_le (d : GreedyParam × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (greedyLeafStep d) s ≤ 6 * d.1.2.2 + 6 := by
  unfold greedyLeafStep; dsimp only
  exact le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ t ↦
    memoryCost_bind_le (memoryCost_segQueryProg_le _ _ _ _ _ t) fun _ t1 ↦
      memoryCost_ite_le (k := 2)
        (le_trans (memoryCost_read_bind_le fun _ _ ↦ memoryCost_read_bind_le fun _ t2 ↦
          memoryCost_ite_le (k := 0) (memoryCost_pure _ t2).le (memoryCost_pure _ t2).le)
          (by omega))
        (le_trans (memoryCost_pure _ t1).le (by omega))) (by omega)

/-- Arithmetic safety precondition for a single `greedyOuterStep` call. -/
@[expose] def GreedyOuterSafe (w : ℕ) (d : GreedyParam × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((base, m), n), (P, h)) := d.1
  let (j, outCnt) := d.2
  1 ≤ m ∧ P = 2 ^ h ∧ 1 ≤ P ∧ 2 * P ≤ 8 * n + 2 ∧
  6 + 2 * m + 2 * n ≤ base ∧
  Fits w (outPairsAt base m n + n) ∧
  j < n ∧
  SegTreeValid (segSumBase base m n) (segMaxBase base m n) h s ∧
  let v := s.mem (ordBase base m n + j)
  let lStart := s.mem (inLeafStartBase m n + v)
  let lEnd := s.mem (inLeafStartBase m n + (v + 1))
  v < n ∧ lStart ≤ lEnd ∧
  iterationSafe greedyLeafStep GreedyLeafSafe w d.1 (lEnd - lStart) (lStart, n) s ∧
  let bestI := ((Memory.spec 0).clientResult s
    (iterate greedyLeafStep d.1 (lEnd - lStart) (lStart, n))).2
  (bestI < n →
    2 * outCnt + 1 < n ∧
    let uV := s.mem (ordBase base m n + bestI)
    uV < n ∧
    let uNode := s.mem (inTopBase m + uV)
    uNode < m ∧
    s.mem (tinBase base m + uNode) < P ∧
    s.mem (toutBase base m + uNode) < P) ∧
  (n ≤ bestI →
    let tNode := s.mem (inTopBase m + v)
    tNode < m ∧
    s.mem (tinBase base m + tNode) < P ∧
    s.mem (toutBase base m + tNode) < P ∧
    (s.mem (activeHeadBase base m + tNode) ≠ n →
      s.mem (activeTailBase base m + tNode) < n))

theorem greedyOuterStep_realizes :
    Realizes .exact greedyOuterStep (WordEncoding.encode (α := GreedyParam × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) GreedyOuterSafe (fun _ _ ↦ 0) := by
  unfold greedyOuterStep
  realize [greedyLeafStep_realizes, segUpdateProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨⟨base, m⟩, n⟩, ⟨P, h'⟩⟩, ⟨j, outCnt⟩⟩
    obtain ⟨hm, hP, hP1, h2P, hsep, hfit, hj, hstv, hv, hlse, hleaf, hmatch, hunm⟩ := h
    have hcl_leaf : ∀ t, (Memory.spec 0).clientState t
        (iterate greedyLeafStep (((base, m), n), (P, h'))
          (t.mem (inLeafStartBase m n + (t.mem (ordBase base m n + j) + 1)) -
            t.mem (inLeafStartBase m n + t.mem (ordBase base m n + j)))
          (t.mem (inLeafStartBase m n + t.mem (ordBase base m n + j)), n)) = t :=
      fun t ↦ clientState_iterate_eq_of greedyLeafStep _
        (fun _ u ↦ clientState_greedyLeafStep _ u) _ _ t
    simp only [hcl_leaf] at *
    clear hcl_leaf
    try first
    | exact hP
    | omega
    | exact iterationSafe_repack greedyLeafStep GreedyLeafSafe
        (fun p : (((((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ) ↦ p.1.1.1.1) hleaf
    | (refine hfit.of_le ?_
       rw [outPairsAt_eq]
       (try rw [ordBase_eq]); (try rw [inLeafStartBase_eq]); (try rw [inTopBase_eq])
       (try rw [activeHeadBase_eq]); (try rw [activeTailBase_eq]); (try rw [activeNextBase_eq])
       (try rw [tinBase_eq]); (try rw [toutBase_eq]); (try rw [segSumBase_eq])
       (try rw [segMaxBase_eq])
       omega)
  -- Remaining goals are inside matched (`bestI < n`) or unmatched (`n ≤ bestI`) branches
  all_goals
    clear hleaf
    by_cases hbest : ((Memory.spec 0).clientResult s
        (iterate greedyLeafStep (((base, m), n), (P, h'))
          (s.mem (inLeafStartBase m n + (s.mem (ordBase base m n + j) + 1)) -
            s.mem (inLeafStartBase m n + s.mem (ordBase base m n + j)))
          (s.mem (inLeafStartBase m n + s.mem (ordBase base m n + j)), n))).2 < n
    · first
      | contradiction
      | (obtain ⟨hout_lt, huV, huNode, hti, hto⟩ := hmatch hbest
         clear hmatch hunm
         rw [outPairsAt_eq] at hfit
         rw [segSumBase_eq, segMaxBase_eq] at hstv
         rw [ordBase_eq, inLeafStartBase_eq, inTopBase_eq, tinBase_eq, toutBase_eq] at *
         (try rw [activeHeadBase_eq] at *); (try rw [activeTailBase_eq] at *)
         (try rw [activeNextBase_eq] at *); (try rw [segSumBase_eq] at *)
         (try rw [segMaxBase_eq] at *)
         first
         | omega
         | (refine hfit.of_le ?_; omega)
         | ((repeat rw [Function.update_of_ne (by omega)]); exact hti)
         | ((repeat rw [Function.update_of_ne (by omega)]); exact hto)
         | (refine hstv.of_mem_eq (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            · dsimp only; repeat rw [Function.update_of_ne (by omega)]
            · dsimp only; repeat rw [Function.update_of_ne (by omega)])
         | (obtain ⟨A, hA⟩ := hstv.exists_array
            subst hP
            refine (segUpdateProg_spec (hdisj := Or.inl (by omega))
              (hinv := hA.of_mem_eq
                (fun i hi ↦ by dsimp only; repeat rw [Function.update_of_ne (by omega)])
                (fun i hi ↦ by dsimp only; repeat rw [Function.update_of_ne (by omega)]))
              (hpos := by (repeat rw [Function.update_of_ne (by omega)]); exact hti)
              (hval := (by decide : (1 : ℕ) ≤ 2))).2.1.toValid))
    · first
      | contradiction
      | (obtain ⟨htNode, hti, hto, htl⟩ := hunm (Nat.le_of_not_lt hbest)
         clear hmatch hunm
         rw [outPairsAt_eq] at hfit
         rw [segSumBase_eq, segMaxBase_eq] at hstv
         rw [ordBase_eq, inLeafStartBase_eq, inTopBase_eq, activeHeadBase_eq, activeTailBase_eq,
           tinBase_eq, toutBase_eq] at *
         (try rw [activeNextBase_eq] at *); (try rw [segSumBase_eq] at *)
         (try rw [segMaxBase_eq] at *)
         first
         | omega
         | (refine hfit.of_le ?_; omega)
         | ((repeat rw [Function.update_of_ne (by omega)]); exact hti)
         | ((repeat rw [Function.update_of_ne (by omega)]); exact hto)
         | (by_cases hhd :
              s.mem (base + 8 * m + s.mem (5 + 2 * m + s.mem (base + 10 * m + n + j))) = n
            · contradiction
            · have htl_lt := htl hhd
              rw [Function.update_of_ne (by omega)]
              refine hfit.of_le ?_; omega)
         | (refine hstv.of_mem_eq (fun i hi ↦ ?_) (fun i hi ↦ ?_)
            · dsimp only; repeat rw [Function.update_of_ne (by omega)]
            · dsimp only; repeat rw [Function.update_of_ne (by omega)])
         | (obtain ⟨A, hA⟩ := hstv.exists_array
            subst hP
            refine (segUpdateProg_spec (hdisj := Or.inl (by omega))
              (hinv := hA.of_mem_eq
                (fun i hi ↦ by dsimp only; repeat rw [Function.update_of_ne (by omega)])
                (fun i hi ↦ by dsimp only; repeat rw [Function.update_of_ne (by omega)]))
              (hpos := by (repeat rw [Function.update_of_ne (by omega)]); exact hti)
              (hval := (by decide : (2 : ℕ) ≤ 2))).2.1.toValid))

/-! ## Phase-3 semantic invariant and simulation proofs -/

/-- Memory precondition entering Phase 3 (`greedyPhaseProg`) after Phases 1–2 complete. -/
@[expose] def GreedyPreState (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n) (h : ℕ)
    (s : Memory.State) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let E := inst.toCompressedEulerTour
  inst.rep.IsBottomUpOrder σ ∧
  2 * E.K ≤ 2 ^ h ∧ 2 ^ h ≤ 4 * inst.n + 1 ∧
  InputLoaded inst s ∧
  (∀ i : Fin inst.n, s.mem (ordBase base inst.m inst.n + i.1) = (σ i).1) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true → s.mem (tinBase base inst.m + u.1) = E.tin u) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true → s.mem (toutBase base inst.m + u.1) = E.tout u) ∧
  (∀ u : Fin inst.m, s.mem (qPosBase base inst.m + u.1) = E.qPos u) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true →
    s.mem (invTinBase base inst.m inst.n + E.tin u) = u.1) ∧
  (∀ u : Fin inst.m, s.mem (activeHeadBase base inst.m + u.1) = inst.n) ∧
  (∀ u : Fin inst.m, s.mem (activeTailBase base inst.m + u.1) = inst.n) ∧
  SegTreeInv (segSumBase base inst.m inst.n) (segMaxBase base inst.m inst.n) h (fun _ ↦ 0) s

/-- Loop invariant after `j` outer iterations (`j + rem = inst.n`). -/
@[expose] def GreedyInv (inst : BoundedLeafInstance) (σ : Fin inst.n ≃ Fin inst.n) (h : ℕ)
    (s₀ : Memory.State) (rem : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop :=
  let base := scratchBase inst.m inst.n inst.L
  let E := inst.toCompressedEulerTour
  let j := st.1
  let outCnt := st.2
  let dg := delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)
  j + rem = inst.n ∧
  t.frontier = s₀.frontier ∧
  InputLoaded inst t ∧
  (∀ i : Fin inst.n, t.mem (ordBase base inst.m inst.n + i.1) = (σ i).1) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true → t.mem (tinBase base inst.m + u.1) = E.tin u) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true → t.mem (toutBase base inst.m + u.1) = E.tout u) ∧
  (∀ u : Fin inst.m, t.mem (qPosBase base inst.m + u.1) = E.qPos u) ∧
  (∀ u : Fin inst.m, inst.isTopBool u = true →
    t.mem (invTinBase base inst.m inst.n + E.tin u) = u.1) ∧
  2 * outCnt + dg.2.card = j ∧
  (∀ i ∈ dg.2, i.1 < j) ∧
  (∀ u : Fin inst.m,
    (qList inst σ dg.2 u = [] →
      t.mem (activeHeadBase base inst.m + u.1) = inst.n ∧
      t.mem (activeTailBase base inst.m + u.1) = inst.n) ∧
    (∀ hd tl, qList inst σ dg.2 u = hd :: tl →
      t.mem (activeHeadBase base inst.m + u.1) = hd.1 ∧
      t.mem (activeTailBase base inst.m + u.1) = ((hd :: tl).getLast (List.cons_ne_nil hd tl)).1 ∧
      activeChainMatches t.mem (activeNextBase base inst.m inst.n) inst.n (hd :: tl))) ∧
  SegTreeInv (segSumBase base inst.m inst.n) (segMaxBase base inst.m inst.n) h
    (E.bracketVal (activeBool inst σ dg.2)) t ∧
  ∃ pairs : List (Fin inst.n × Fin inst.n),
    ∃ hlen : pairs.length = outCnt, pairs.Nodup ∧ pairs.toFinset = dg.1 ∧
    ∀ (k : ℕ) (hk : k < outCnt),
      t.mem (outPairsAt base inst.m inst.n + 2 * k) = (σ (pairs[k]'(hlen.symm ▸ hk)).1).1 ∧
      t.mem (outPairsAt base inst.m inst.n + (2 * k + 1)) = (σ (pairs[k]'(hlen.symm ▸ hk)).2).1

/-- Leaf-loop correctness, `iterationSafe`, and `ValidHistory` at step `j < inst.n`. -/
theorem greedyLeaf_run (inst : BoundedLeafInstance) {σ : Fin inst.n ≃ Fin inst.n}
    (hbu : inst.rep.IsBottomUpOrder σ) {h rem j outCnt : ℕ} {s₀ t : Memory.State}
    (h2K : 2 * inst.toCompressedEulerTour.K ≤ 2 ^ h) (hP_le : 2 ^ h ≤ 4 * inst.n + 1)
    (hi : GreedyInv inst σ h s₀ (rem + 1) (j, outCnt) t) :
    let base := scratchBase inst.m inst.n inst.L
    let p : GreedyParam := (((base, inst.m), inst.n), (2 ^ h, h))
    let jFin : Fin inst.n := ⟨j, by have := hi.1; omega⟩
    let v := σ jFin
    let lStart := inst.leafStart ⟨v.1, by omega⟩
    let lEnd := inst.leafStart ⟨v.1 + 1, by omega⟩
    let dg := delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)
    let nbrs := freeNbrs inst σ dg.2 jFin
    let res := (Memory.spec 0).clientResult t
      (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n))
    res = (lEnd, if hne : nbrs.Nonempty then (nbrs.min' hne).1 else inst.n) ∧
    (∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) →
      iterationSafe greedyLeafStep GreedyLeafSafe w p (lEnd - lStart) (lStart, inst.n) t) ∧
    (∀ w, Memory.WellFormed w t → rdvWorkspace inst.m inst.n inst.L ≤ t.frontier →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
        (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n)))) := by
  classical
  have hm := inst.hm
  obtain ⟨hsum, _, hL, hord, htin, htout, hqPos, hinvTin, _, hFlt, hq, hseg, _⟩ := hi
  have hj_lt : j < inst.n := by omega
  set base := scratchBase inst.m inst.n inst.L
  set E := inst.toCompressedEulerTour
  set P := 2 ^ h
  set p : GreedyParam := (((base, inst.m), inst.n), (P, h))
  set jFin : Fin inst.n := ⟨j, hj_lt⟩
  set v := σ jFin
  set lStart := inst.leafStart ⟨v.1, by omega⟩
  set lEnd := inst.leafStart ⟨v.1 + 1, by omega⟩
  set dg := delayedGreedyFold (inst.G.comap σ) (∅, ∅) ((List.finRange inst.n).take j)
  set F := dg.2
  have hlse : lStart ≤ lEnd := inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hlEnd_le : lEnd ≤ inst.L :=
    inst.leafStart_last ▸ inst.leafStart_mono (Fin.mk_le_mk.mpr (by omega))
  have hP1 : 1 ≤ P := Nat.one_le_pow h 2 (by decide)
  -- Leaf loop invariant on `k` scanned leaves (`lStart ≤ idx ≤ lEnd`)
  let LeafInv : ℕ → ℕ × ℕ → Memory.State → Prop := fun remL st u ↦
    u = t ∧ st.1 + remL = lEnd ∧ lStart ≤ st.1 ∧
    (st.2 ≤ inst.n) ∧
    (st.2 < inst.n → ∃ i : Fin inst.n, i.1 = st.2 ∧ i ∈ F ∧
      ∃ idx0 : Fin inst.L, lStart ≤ idx0.1 ∧ idx0.1 < st.1 ∧
        inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ i)) (inst.leafList idx0)) ∧
    (∀ (idx0 : Fin inst.L), lStart ≤ idx0.1 → idx0.1 < st.1 →
      ∀ i ∈ F, inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ i)) (inst.leafList idx0) →
        st.2 ≤ i.1)
  have hstep : ∀ remL st u, LeafInv (remL + 1) st u →
      (∀ w, Fits w (outPairsAt base inst.m inst.n + inst.n) → GreedyLeafSafe w (p, st) u) ∧
      (∀ w, Memory.WellFormed w u → rdvWorkspace inst.m inst.n inst.L ≤ u.frontier →
        (Memory.spec w).ValidHistory u ((Memory.spec w).clientHistory u (greedyLeafStep (p, st)))) ∧
      LeafInv remL ((Memory.spec 0).clientResult u (greedyLeafStep (p, st)))
        ((Memory.spec 0).clientState u (greedyLeafStep (p, st))) := by
    intro remL ⟨idx, bestI⟩ u ⟨hu, hremL, hlo, hble, hb_wit, hb_min⟩
    subst u
    have hidx_lt : idx < inst.L := by omega
    set b := inst.leafList ⟨idx, hidx_lt⟩
    have hb_mem : t.mem (inLeafListBase inst.m inst.n + idx) = b.1 :=
      hL.2.2.2.2.2.2.2.2 ⟨idx, hidx_lt⟩
    have hq_mem : t.mem (qPosBase base inst.m + b.1) = E.qPos b := hqPos b
    have hqP : E.qPos b ≤ P := le_trans (E.qPos_le b) h2K
    have hqspec := segQuery_bracketVal_spec inst hseg h2K b
    set pos := (Memory.spec 0).clientResult t
      (segQueryProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n), (P, h)),
        E.qPos b))
    have hpos_valid : pos < P →
        ∃ uStar : Fin inst.m, inst.isTopBool uStar = true ∧ activeBool inst σ F uStar = true ∧
          inst.rep.isTree.IsAncestor inst.root uStar b ∧
          (∀ x : Fin inst.m, inst.isTopBool x = true → activeBool inst σ F x = true →
            inst.rep.isTree.IsAncestor inst.root x b →
            inst.rep.isTree.IsAncestor inst.root x uStar) ∧
          pos = E.tin uStar := by
      intro hlt
      have hex : ∃ x : Fin inst.m, inst.isTopBool x = true ∧ activeBool inst σ F x = true ∧
          inst.rep.isTree.IsAncestor inst.root x b := by
        by_contra hno; push Not at hno
        have heqP : pos = P := hqspec.1 hno
        omega
      obtain ⟨uStar, htS, haS, hancS, hdeep⟩ := exists_deepest_active_ancestor inst _ b hex
      exact ⟨uStar, htS, haS, hancS, hdeep, (hqspec.2 uStar htS haS hancS hdeep).1⟩
    have : base = 6 + 2 * inst.m + 2 * inst.n + inst.L := rfl
    have : rdvWorkspace inst.m inst.n inst.L = 12 * inst.m + 24 * inst.n + inst.L + 11 := rfl
    have : inLeafListBase inst.m inst.n = 6 + 2 * inst.m + 2 * inst.n := rfl
    have : qPosBase base inst.m = base + 4 * inst.m := rfl
    have : activeHeadBase base inst.m = base + 8 * inst.m := rfl
    have : invTinBase base inst.m inst.n = base + 10 * inst.m + 2 * inst.n := rfl
    have : segSumBase base inst.m inst.n = base + 10 * inst.m + 5 * inst.n := rfl
    have : segMaxBase base inst.m inst.n = base + 10 * inst.m + 13 * inst.n + 2 := rfl
    have : outPairsAt base inst.m inst.n = base + 10 * inst.m + 21 * inst.n + 5 := rfl
    refine ⟨?_, ?_, ?_⟩
    · intro w hfit
      have hws_fit : ∀ x ≤ outPairsAt base inst.m inst.n + inst.n, Fits w x :=
        fun _ hx ↦ hfit.of_le hx
      dsimp only [GreedyLeafSafe, p]
      refine ⟨rfl, hP1,
        hws_fit _ (by omega), hws_fit _ (by omega), hws_fit _ (by omega), hws_fit _ (by omega),
        hws_fit _ (by omega), hws_fit _ (by omega), hws_fit _ (by omega),
        by rw [hb_mem]; exact b.2, by rw [hb_mem, hq_mem]; exact hqP, hseg.toValid, ?_⟩
      rw [hb_mem, hq_mem]
      intro hlt
      obtain ⟨uStar, htS, _, _, _, hpos_eq⟩ := hpos_valid hlt
      dsimp only [pos] at hpos_eq
      rw [hpos_eq, hinvTin uStar htS]; exact uStar.2
    · intro w hwf hfr
      unfold greedyLeafStep; dsimp only [p]
      refine validHistory_read_bind (by omega) ?_
      rw [hb_mem]
      refine validHistory_read_bind (by omega) ?_
      rw [hq_mem]
      have hvq := validHistory_segQueryProg (F := rdvWorkspace inst.m inst.n inst.L) ⟨hwf, hfr⟩
        (by omega) (by omega) (by omega) hseg hqP
      refine validHistory_bind_step hvq ?_
      rw [clientState_segQueryProg]
      by_cases hlt : pos < P
      · have hlt' : (Memory.spec 0).clientResult t
            (segQueryProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n),
              (P, h)), E.qPos b)) < P := hlt
        rw [ite_eq_left hlt']
        obtain ⟨uStar, htS, _, _, _, hpos_eq⟩ := hpos_valid hlt
        dsimp only [pos] at hpos_eq
        have htin_lt : E.tin uStar < 2 * inst.n := by
          have := E.tin_lt_tout uStar htS; have := E.tout_lt uStar htS
          have hK : E.K ≤ inst.n := inst.markedCount_root_le_n
          omega
        refine validHistory_read_bind (by rw [hpos_eq]; omega) ?_
        rw [hpos_eq, hinvTin uStar htS]
        refine validHistory_read_bind (by omega) ?_
        split_ifs <;> exact validHistory_pure _ _ _
      · have hlt' : ¬(Memory.spec 0).clientResult t
            (segQueryProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n),
              (P, h)), E.qPos b)) < P := hlt
        rw [ite_eq_right hlt']; exact validHistory_pure _ _ _
    · rw [clientState_greedyLeafStep]
      unfold greedyLeafStep; dsimp only [p]
      rw [clientResult_bind_read, hb_mem, clientResult_bind_read, hq_mem, clientResult_bind,
        clientState_segQueryProg]
      by_cases hlt : pos < P
      · have hlt' : (Memory.spec 0).clientResult t
            (segQueryProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n),
              (P, h)), E.qPos b)) < P := hlt
        rw [ite_eq_left hlt']
        obtain ⟨uStar, htS, haS, hancS, hdeep, hpos_eq⟩ := hpos_valid hlt
        dsimp only [pos] at hpos_eq
        rw [clientResult_bind_read, hpos_eq, hinvTin uStar htS, clientResult_bind_read]
        have hqne : qList inst σ F uStar ≠ [] := by
          rw [ne_eq, qList_eq_nil_iff, haS]; decide
        obtain ⟨hd, tl, hq_eq⟩ := List.exists_cons_of_ne_nil hqne
        have hhd_mem := ((hq uStar).2 hd tl hq_eq).1
        rw [hhd_mem]
        obtain ⟨hhdF, hhd_anc, hhd_min⟩ := qList_head_min_of_deepest inst hbu hq_eq hancS hdeep
        by_cases hcmp : hd.1 < bestI
        · rw [ite_eq_left hcmp, clientResult_pure]
          refine ⟨rfl, by omega, by omega, le_of_lt hd.2, fun _ ↦
            ⟨hd, rfl, hhdF, ⟨idx, hidx_lt⟩, hlo, by dsimp only; omega, hhd_anc⟩,
            fun idx0 h0 h1 i hiF hianc ↦ ?_⟩
          by_cases hEq : idx0.1 = idx
          · have hfeq : idx0 = ⟨idx, hidx_lt⟩ := Fin.ext hEq
            subst hfeq; exact Fin.le_iff_val_le_val.mp (hhd_min i hiF hianc)
          · have := hb_min idx0 h0 (by omega) i hiF hianc; omega
        · rw [ite_eq_right hcmp, clientResult_pure]
          refine ⟨rfl, by omega, by omega, hble, fun hlt' ↦ ?_, fun idx0 h0 h1 i hiF hianc ↦ ?_⟩
          · obtain ⟨i, hi1, hiF, idx0, h0, h1, hanc0⟩ := hb_wit hlt'
            exact ⟨i, hi1, hiF, idx0, h0, by omega, hanc0⟩
          · by_cases hEq : idx0.1 = idx
            · have hfeq : idx0 = ⟨idx, hidx_lt⟩ := Fin.ext hEq
              subst hfeq
              have := Fin.le_iff_val_le_val.mp (hhd_min i hiF hianc); omega
            · exact hb_min idx0 h0 (by omega) i hiF hianc
      · have hlt' : ¬(Memory.spec 0).clientResult t
            (segQueryProg (((segSumBase base inst.m inst.n, segMaxBase base inst.m inst.n),
              (P, h)), E.qPos b)) < P := hlt
        rw [ite_eq_right hlt', clientResult_pure]
        have hno_anc : ∀ i ∈ F, ¬inst.rep.isTree.IsAncestor inst.root (inst.rep.top (σ i)) b := by
          intro i hiF hanc
          have hex : ∃ x : Fin inst.m, inst.isTopBool x = true ∧ activeBool inst σ F x = true ∧
              inst.rep.isTree.IsAncestor inst.root x b :=
            ⟨inst.rep.top (σ i), (inst.isTopBool_eq_true_iff _).mpr ⟨σ i, rfl⟩,
              (activeBool_eq_true_iff inst σ F _).mpr ⟨i, hiF, rfl⟩, hanc⟩
          obtain ⟨uStar, htS, haS, hancS, hdeep⟩ := exists_deepest_active_ancestor inst _ b hex
          exact hlt (hqspec.2 uStar htS haS hancS hdeep).2
        refine ⟨rfl, by omega, by omega, hble, fun hlt' ↦ ?_, fun idx0 h0 h1 i hiF hianc ↦ ?_⟩
        · obtain ⟨i, hi1, hiF, idx0, h0, h1, hanc0⟩ := hb_wit hlt'
          exact ⟨i, hi1, hiF, idx0, h0, by omega, hanc0⟩
        · by_cases hEq : idx0.1 = idx
          · have hfeq : idx0 = ⟨idx, hidx_lt⟩ := Fin.ext hEq
            subst hfeq; exact (hno_anc i hiF hianc).elim
          · exact hb_min idx0 h0 (by omega) i hiF hianc
  have hinit : LeafInv (lEnd - lStart) (lStart, inst.n) t :=
    ⟨rfl, by omega, le_rfl, le_rfl, fun h ↦ by omega, fun _ h0 h1 _ _ _ ↦ by omega⟩
  have hfin := iterate_invariant_of greedyLeafStep p LeafInv
    (fun r st u hi' ↦ (hstep r st u hi').2.2) hinit
  obtain ⟨_, hfin_idx, _, hfin_le, hfin_wit, hfin_min⟩ := hfin
  set res := (Memory.spec 0).clientResult t
    (iterate greedyLeafStep p (lEnd - lStart) (lStart, inst.n))
  set nbrs := freeNbrs inst σ F jFin
  have hres_eq : res = (lEnd, if hne : nbrs.Nonempty then (nbrs.min' hne).1 else inst.n) := by
    apply Prod.ext
    · omega
    · dsimp only
      by_cases hne : nbrs.Nonempty
      · rw [dite_eq_left hne]
        set imin := nbrs.min' hne
        have himin_mem : imin ∈ nbrs := Finset.min'_mem nbrs hne
        obtain ⟨himinF, himinAdj⟩ := (mem_freeNbrs_iff inst σ F jFin imin).mp himin_mem
        have himin_lt : imin < jFin := Fin.mk_lt_mk.mpr (hFlt imin himinF)
        obtain ⟨b, hb_leaf, hb_anc⟩ :=
          (adj_iff_exists_leaf_isAncestor_top_of_bottomUp inst hbu himin_lt).mp himinAdj
        obtain ⟨idx0, h0, h1, hb_eq⟩ := (inst.mem_leafSlice_iff v b).mp hb_leaf
        have hle1 : res.2 ≤ imin.1 := hfin_min idx0 h0 (by omega) imin himinF (hb_eq ▸ hb_anc)
        obtain ⟨i, hi_eq, hiF, idx1, h10, h11, hi_anc⟩ := hfin_wit (by omega)
        have hi_lt : i < jFin := Fin.mk_lt_mk.mpr (hFlt i hiF)
        have hi_leaf : inst.leafList idx1 ∈ inst.rep.leaves v :=
          (inst.mem_leafSlice_iff v _).mpr ⟨idx1, h10, by omega, rfl⟩
        have hi_adj : (inst.G.comap σ).Adj i jFin :=
          (adj_iff_exists_leaf_isAncestor_top_of_bottomUp inst hbu hi_lt).mpr
            ⟨inst.leafList idx1, hi_leaf, hi_anc⟩
        have hle2 : imin ≤ i :=
          Finset.min'_le nbrs i ((mem_freeNbrs_iff inst σ F jFin i).mpr ⟨hiF, hi_adj⟩)
        have : imin.1 ≤ i.1 := Fin.le_iff_val_le_val.mp hle2
        omega
      · rw [dite_eq_right hne]
        by_contra hne_n
        obtain ⟨i, _, hiF, idx1, h10, h11, hi_anc⟩ := hfin_wit (by omega)
        have hi_lt : i < jFin := Fin.mk_lt_mk.mpr (hFlt i hiF)
        have hi_leaf : inst.leafList idx1 ∈ inst.rep.leaves v :=
          (inst.mem_leafSlice_iff v _).mpr ⟨idx1, h10, by omega, rfl⟩
        have hi_adj : (inst.G.comap σ).Adj i jFin :=
          (adj_iff_exists_leaf_isAncestor_top_of_bottomUp inst hbu hi_lt).mpr
            ⟨inst.leafList idx1, hi_leaf, hi_anc⟩
        exact hne ⟨i, (mem_freeNbrs_iff inst σ F jFin i).mpr ⟨hiF, hi_adj⟩⟩
  refine ⟨hres_eq, fun w hfit ↦ ?_, fun w hwf hfr ↦ ?_⟩
  · exact iterationSafe_of_stepInv greedyLeafStep GreedyLeafSafe w p LeafInv
      (fun r st u hi' ↦ ⟨(hstep r st u hi').1 w hfit, (hstep r st u hi').2.2⟩) hinit
  · exact validHistory_iterate_stepInv (Inv := fun r st u ↦ LeafInv r st u)
      greedyLeafStep p (lEnd - lStart) (lStart, inst.n) t hinit
      fun r st u hi' ↦ ⟨(hstep r st u hi').2.1 w (by rw [hi'.1]; exact hwf)
        (by rw [hi'.1]; exact hfr), (hstep r st u hi').2.2⟩


end Papers.arxiv_2406_03632

end
