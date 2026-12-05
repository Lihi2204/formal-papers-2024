module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hielke Walinga, Robert Baumgartner, Sicco
   Verwer, "Database-assisted automata learning", arXiv:2406.07208,
   https://arxiv.org/abs/2406.07208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Basic
public import Papers.arxiv_2406_07208.Defs
public import TauCeti.Computability.DFAO
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The DAALder Red-Blue State-Merging Algorithm and Invariants

This module formalizes Algorithm 1 (`DAALder`) of Walinga, Baumgartner, and Verwer,
*Database-assisted automata learning* (arXiv:2406.07208, Section 2.2), together with its
structural invariants, explore-vs-exploit `2×` score-ratio rule, hypothesis construction,
partial correctness, and bounded termination on finite trace databases.

## Main definitions

* `Papers.arxiv_2406_07208.RedBlueState`: an observation tree equipped with a prefix-closed
  red core `S` containing the root `[]`, inducing the blue fringe `F` (`blueFringe`).
* `Papers.arxiv_2406_07208.RedBlueState.isolatedBlue`, `identifiedBlue`, `unidentifiedBlue`:
  the three-way partition of the blue fringe by `possibleMerges` (`= 0`, `= 1`, `> 1`) from
  Algorithm 1.
* `Papers.arxiv_2406_07208.RedBlueState.daalPromote`: `DAALPromote(p)`, promoting an isolated
  blue state into the red core.
* `Papers.arxiv_2406_07208.needsMoreExploration`: the `2×` merge-score ratio heuristic from
  Algorithm 1's footnote (`highest < 2 * second_highest`).
* `Papers.arxiv_2406_07208.buildHypothesisDFAO` / `buildHypothesisDFA`: `BuildHypothesis`,
  constructing a `TauCeti.DFAO` / `Mathlib.Computability.DFA` on the red core `S`.
* `Papers.arxiv_2406_07208.daalderStep` / `daalderLoop`: operational semantics of Algorithm 1's
  main loop (including observation-tree reset upon new data or counterexamples).

## Main results

* `Papers.arxiv_2406_07208.RedBlueState.blueFringe_card_eq_sum`: exact partition of the blue
  fringe into isolated, uniquely identified, and unidentified states.
* `Papers.arxiv_2406_07208.RedBlueState.daalPromote_preserves_pairwiseApart` and
  `pairwiseApart_red_card_le_states` / `pairwiseApart_red_card_le_nerode`: red-core promotion
  preserves pairwise apartness and never exceeds the target state count or Myhill–Nerode index.
* `Papers.arxiv_2406_07208.RedBlueState.uniqueMerge_eq_eval`: whenever a blue state has a
  unique consistent red candidate and its target state is represented in `S`, that candidate
  matches the true target state.
* `Papers.arxiv_2406_07208.buildHypothesisDFAO_equiv` and `buildHypothesisDFA_accepts_eq`:
  sound merges on a complete observed red core recover the exact target automaton behavior.
* `Papers.arxiv_2406_07208.daalderLoop_consistentWith_db` and `daalderLoop_terminates`:
  partial correctness (`\KwResult` of Algorithm 1) and explicit lexicographic termination bound
  on any finite trace database.
-/

public section

universe u v w

namespace Papers.arxiv_2406_07208

/-- Red-blue state of the observation tree $\mathcal{T}$ with red core $S$ containing the root
`[]` (Algorithm 1, lines 257–259). -/
@[ext]
structure RedBlueState (α : Type u) (Δ : Type v) where
  /-- Current observation tree (PTA). -/
  tree : ObsTree α Δ
  /-- Red core $S$: prefix-closed finite set of identified access traces. -/
  red : Finset (List α)
  /-- The root trace `[]` always belongs to the red core $S$. -/
  root_mem : [] ∈ red
  /-- The red core $S$ is prefix-closed. -/
  red_prefix_closed : ∀ u v : List α, u <+: v → v ∈ red → u ∈ red
  /-- Every red access trace occurs as a node (prefix of an observed trace or root) in `tree`. -/
  red_subset_nodes : ∀ u ∈ red, u = [] ∨ ∃ tr ∈ tree.traces, u <+: tr.word

namespace RedBlueState

variable {α : Type u} {σ : Type w} {Δ : Type v}

/-- Initial red-blue state with red core $S = \{[]\}$ on a given observation tree. -/
def init (T : ObsTree α Δ) : RedBlueState α Δ where
  tree := T
  red := {[]}
  root_mem := Finset.mem_singleton_self []
  red_prefix_closed := by
    intro u v huv hv
    rw [Finset.mem_singleton] at hv ⊢
    subst hv
    exact List.prefix_nil.mp huv
  red_subset_nodes := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    exact Or.inl hu

@[simp]
theorem init_red (T : ObsTree α Δ) : (init T).red = {[]} := by
  rfl

@[simp]
theorem init_tree (T : ObsTree α Δ) : (init T).tree = T := by
  rfl

/-- `st.red` is a subset of the finite node set `st.tree.nodes`. -/
theorem red_subset_tree_nodes [DecidableEq α] (st : RedBlueState α Δ) :
    st.red ⊆ st.tree.nodes := by
  intro u hu
  exact ObsTree.mem_nodes_iff.mpr (st.red_subset_nodes u hu)

/-- The blue fringe $F$ (Algorithm 1, line 259 & 264): tree nodes outside the red core $S$ whose
immediate parent belongs to $S$. -/
def blueFringe [DecidableEq α] (st : RedBlueState α Δ) : Finset (List α) :=
  (st.tree.nodes \ st.red).filter (fun p => p ≠ [] ∧ p.dropLast ∈ st.red)

theorem mem_blueFringe_iff [DecidableEq α] {st : RedBlueState α Δ} {p : List α} :
    p ∈ st.blueFringe ↔
      p ∈ st.tree.nodes ∧ p ∉ st.red ∧ ∃ s ∈ st.red, ∃ a : α, s ++ [a] = p := by
  unfold blueFringe
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hnode, hnred⟩, hne, hpar⟩
    refine ⟨hnode, hnred, p.dropLast, hpar, p.getLast hne, List.dropLast_append_getLast hne⟩
  · rintro ⟨hnode, hnred, s, hs, a, rfl⟩
    refine ⟨⟨hnode, hnred⟩, List.append_ne_nil_of_right_ne_nil s (List.cons_ne_nil a []), ?_⟩
    simpa [List.dropLast_concat] using hs

/-- Red core $S$ is pairwise apart when every two distinct red states are inconsistent in
`st.tree`. -/
def PairwiseApart (st : RedBlueState α Δ) : Prop :=
  ∀ q₁ ∈ st.red, ∀ q₂ ∈ st.red, q₁ ≠ q₂ → st.tree.Apart q₁ q₂

theorem pairwiseApart_iff {st : RedBlueState α Δ} :
    st.PairwiseApart ↔ ∀ q₁ ∈ st.red, ∀ q₂ ∈ st.red, q₁ ≠ q₂ → st.tree.Apart q₁ q₂ :=
  Iff.rfl

theorem init_pairwiseApart (T : ObsTree α Δ) : (init T).PairwiseApart := by
  intro q₁ h₁ q₂ h₂ hne
  simp only [init_red, Finset.mem_singleton] at h₁ h₂
  exact absurd (h₁.trans h₂.symm) hne

/-- The set of red states consistent with blue node `p` (inner loop of Algorithm 1, lines
267–272). -/
def consistentReds [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) (p : List α) :
    Finset (List α) :=
  st.red.filter (fun q => st.tree.Consistent p q)

theorem mem_consistentReds_iff [DecidableEq α] [DecidableEq Δ] {st : RedBlueState α Δ}
    {p q : List α} :
    q ∈ st.consistentReds p ↔ q ∈ st.red ∧ st.tree.Consistent p q := by
  unfold consistentReds
  simp

/-- `possible_merges` count for a node `p` (Algorithm 1, lines 265–272). -/
def possibleMerges [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) (p : List α) : ℕ :=
  (st.consistentReds p).card

theorem possibleMerges_eq_card [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ)
    (p : List α) :
    st.possibleMerges p = (st.consistentReds p).card := by
  rfl

/-- Isolated blue nodes (`possible_merges = 0`, Algorithm 1, line 276). -/
def isolatedBlue [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) : Finset (List α) :=
  st.blueFringe.filter (fun p => st.possibleMerges p = 0)

/-- Uniquely identified blue nodes (`possible_merges = 1`, Algorithm 1, line 273). -/
def identifiedBlue [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) : Finset (List α) :=
  st.blueFringe.filter (fun p => st.possibleMerges p = 1)

/-- Unidentified blue nodes (`possible_merges > 1`, Algorithm 1, line 280). -/
def unidentifiedBlue [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) : Finset (List α) :=
  st.blueFringe.filter (fun p => 1 < st.possibleMerges p)

theorem mem_isolatedBlue_iff [DecidableEq α] [DecidableEq Δ] {st : RedBlueState α Δ} {p : List α} :
    p ∈ st.isolatedBlue ↔ p ∈ st.blueFringe ∧ st.possibleMerges p = 0 := by
  unfold isolatedBlue
  simp

theorem mem_identifiedBlue_iff [DecidableEq α] [DecidableEq Δ] {st : RedBlueState α Δ}
    {p : List α} :
    p ∈ st.identifiedBlue ↔ p ∈ st.blueFringe ∧ st.possibleMerges p = 1 := by
  unfold identifiedBlue
  simp

theorem mem_unidentifiedBlue_iff [DecidableEq α] [DecidableEq Δ] {st : RedBlueState α Δ}
    {p : List α} :
    p ∈ st.unidentifiedBlue ↔ p ∈ st.blueFringe ∧ 1 < st.possibleMerges p := by
  unfold unidentifiedBlue
  simp

theorem disjoint_isolated_identified [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) :
    Disjoint st.isolatedBlue st.identifiedBlue := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  rw [mem_isolatedBlue_iff] at h₁
  rw [mem_identifiedBlue_iff] at h₂
  omega

theorem disjoint_isolated_unidentified [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) :
    Disjoint st.isolatedBlue st.unidentifiedBlue := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  rw [mem_isolatedBlue_iff] at h₁
  rw [mem_unidentifiedBlue_iff] at h₂
  omega

theorem disjoint_identified_unidentified [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) :
    Disjoint st.identifiedBlue st.unidentifiedBlue := by
  rw [Finset.disjoint_left]
  intro p h₁ h₂
  rw [mem_identifiedBlue_iff] at h₁
  rw [mem_unidentifiedBlue_iff] at h₂
  omega

/-- Algorithm 1's three branches (`= 0`, `= 1`, `> 1`) partition the blue fringe `F`. -/
theorem blueFringe_eq_union_partition [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) :
    st.blueFringe = st.isolatedBlue ∪ st.identifiedBlue ∪ st.unidentifiedBlue := by
  ext p
  simp only [Finset.mem_union, mem_isolatedBlue_iff, mem_identifiedBlue_iff,
    mem_unidentifiedBlue_iff]
  constructor
  · intro hp
    have hcases :
        st.possibleMerges p = 0 ∨ st.possibleMerges p = 1 ∨ 1 < st.possibleMerges p := by omega
    rcases hcases with h0 | h1 | hgt
    · exact Or.inl (Or.inl ⟨hp, h0⟩)
    · exact Or.inl (Or.inr ⟨hp, h1⟩)
    · exact Or.inr ⟨hp, hgt⟩
  · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp

/-- Cardinality partition of the blue fringe into isolated, identified, and unidentified nodes. -/
theorem blueFringe_card_eq_sum [DecidableEq α] [DecidableEq Δ] (st : RedBlueState α Δ) :
    st.blueFringe.card =
      st.isolatedBlue.card + st.identifiedBlue.card + st.unidentifiedBlue.card := by
  rw [blueFringe_eq_union_partition st]
  have hdisj12 : Disjoint st.isolatedBlue st.identifiedBlue := disjoint_isolated_identified st
  have hdisj12_3 : Disjoint (st.isolatedBlue ∪ st.identifiedBlue) st.unidentifiedBlue :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_isolated_unidentified st, disjoint_identified_unidentified st⟩
  rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]

/-- Adding more traces to the observation tree (while keeping the red core fixed) can only
shrink the set of consistent red candidates for `p`, reducing `possibleMerges p`. -/
theorem possibleMerges_antitone [DecidableEq α] [DecidableEq Δ]
    {st₁ st₂ : RedBlueState α Δ} (hred : st₁.red = st₂.red)
    (hsub : st₁.tree.traces ⊆ st₂.tree.traces) (p : List α) :
    st₂.possibleMerges p ≤ st₁.possibleMerges p := by
  unfold possibleMerges
  apply Finset.card_le_card
  intro q hq
  rw [mem_consistentReds_iff] at hq ⊢
  exact ⟨hred ▸ hq.1, ObsTree.consistent_antitone hsub hq.2⟩

/-- `DAALPromote(p)` (Algorithm 1, line 277): promotes a blue fringe node `p` into the red core
`S`, preserving prefix closure and tree membership. -/
def daalPromote [DecidableEq α] (st : RedBlueState α Δ) (p : List α)
    (hp : p ∈ st.blueFringe) : RedBlueState α Δ where
  tree := st.tree
  red := insert p st.red
  root_mem := Finset.mem_insert_of_mem st.root_mem
  red_prefix_closed := by
    intro u v huv hv
    rcases Finset.mem_insert.mp hv with rfl | hv_red
    · rcases mem_blueFringe_iff.mp hp with ⟨_, _, s, hs, a, rfl⟩
      rcases huv with ⟨t, ht⟩
      cases t using List.reverseRecOn with
      | nil =>
        simp only [List.append_nil] at ht
        subst ht
        exact Finset.mem_insert_self _ _
      | append_singleton t' b =>
        rw [← List.append_assoc] at ht
        have hpref : u ++ t' = s := List.append_inj_left' ht rfl
        exact Finset.mem_insert_of_mem (st.red_prefix_closed u s ⟨t', hpref⟩ hs)
    · exact Finset.mem_insert_of_mem (st.red_prefix_closed u v huv hv_red)
  red_subset_nodes := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu_red
    · exact ObsTree.mem_nodes_iff.mp (mem_blueFringe_iff.mp hp).1
    · exact st.red_subset_nodes u hu_red

@[simp]
theorem daalPromote_red [DecidableEq α] (st : RedBlueState α Δ) (p : List α)
    (hp : p ∈ st.blueFringe) :
    (st.daalPromote p hp).red = insert p st.red := by
  rfl

@[simp]
theorem daalPromote_tree [DecidableEq α] (st : RedBlueState α Δ) (p : List α)
    (hp : p ∈ st.blueFringe) :
    (st.daalPromote p hp).tree = st.tree := by
  rfl

/-- Promoting a blue fringe node strictly increases the red core cardinality by `1`. -/
theorem daalPromote_red_card [DecidableEq α] (st : RedBlueState α Δ) (p : List α)
    (hp : p ∈ st.blueFringe) :
    (st.daalPromote p hp).red.card = st.red.card + 1 := by
  have hnred : p ∉ st.red := (mem_blueFringe_iff.mp hp).2.1
  rw [daalPromote_red, Finset.card_insert_of_notMem hnred]

/-- Promotion soundness: promoting an isolated blue node (`possible_merges = 0`) preserves
pairwise apartness of the red core. -/
theorem daalPromote_preserves_pairwiseApart [DecidableEq α] [DecidableEq Δ]
    {st : RedBlueState α Δ} (hapart : st.PairwiseApart) {p : List α}
    (hp : p ∈ st.blueFringe) (hiso : st.possibleMerges p = 0) :
    (st.daalPromote p hp).PairwiseApart := by
  have hzero : ∀ q ∈ st.red, st.tree.Apart p q := by
    intro q hq
    rw [ObsTree.apart_iff_not_consistent]
    intro hcons
    have hmem : q ∈ st.consistentReds p := mem_consistentReds_iff.mpr ⟨hq, hcons⟩
    have hpos : 0 < (st.consistentReds p).card := Finset.card_pos.mpr ⟨q, hmem⟩
    exact absurd hiso (Nat.ne_of_gt hpos)
  intro q₁ h₁ q₂ h₂ hne
  simp only [daalPromote_red, daalPromote_tree, Finset.mem_insert] at h₁ h₂ ⊢
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact absurd rfl hne
  · exact hzero q₂ h₂
  · exact ObsTree.apart_symm (hzero q₁ h₁)
  · exact hapart q₁ h₁ q₂ h₂ hne

/-- State-count bound on pairwise-apart red cores: if `st.tree` is consistent with a finite-state
`TauCeti.DFAO` `M`, then `st.red.card ≤ Fintype.card σ`. Consequently, `DAALPromote` can fire at
most `Fintype.card σ - 1` times on any pairwise-apart red core. -/
theorem pairwiseApart_red_card_le_states [Fintype σ] {st : RedBlueState α Δ}
    {M : TauCeti.DFAO α σ Δ} (hcons : st.tree.ConsistentWith M) (hapart : st.PairwiseApart) :
    st.red.card ≤ Fintype.card σ := by
  classical
  have hinj : Set.InjOn M.eval (st.red : Set (List α)) := by
    intro q₁ h₁ q₂ h₂ heq
    by_contra hne
    exact ObsTree.eval_ne_of_apart hcons (hapart q₁ h₁ q₂ h₂ hne) heq
  calc
    st.red.card = (st.red.image M.eval).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card σ := Finset.card_le_univ _

/-- Myhill–Nerode state-count bound (via `Cslib.Computability.Languages.MyhillNerode`): for any
finite-state `DFA` `M` consistent with `st.tree`, a pairwise-apart red core has cardinality at
most `Nat.card (M.accepts.NerodeQuotient)`. -/
theorem pairwiseApart_red_card_le_nerode {α : Type} {σ : Type w} [Finite σ]
    {st : RedBlueState α Bool} {M : DFA α σ}
    (hcons : st.tree.ConsistentWithDFA M) (hapart : st.PairwiseApart) :
    st.red.card ≤ Nat.card (M.accepts.NerodeQuotient) := by
  have hreg : M.accepts.IsRegular := by
    let _ : Fintype σ := Fintype.ofFinite σ
    exact Language.isRegular_iff.mpr ⟨σ, inferInstance, M, rfl⟩
  have : Finite (M.accepts.NerodeQuotient) := hreg.finite_nerodeQuotient
  have hpair :
      (st.red : Set (List α)).Pairwise (fun x y => ¬ (M.accepts.NerodeCongruence).r x y) := by
    intro x hx y hy hne
    exact ObsTree.not_nerodeCongruence_of_apart hcons (hapart x hx y hy hne)
  have hge := Language.dfa_num_state_ge (l := M.accepts) hpair
    (M := M.accepts.NerodeCongruenceDA) (Language.nerodeCongruenceDA_language_eq M.accepts)
  simpa [Nat.card_coe_set_eq] using hge

/-- Unique-candidate characterization for `identifiedBlue` (`possible_merges = 1`, Algorithm 1,
line 273). -/
theorem existsUnique_of_possibleMerges_eq_one [DecidableEq α] [DecidableEq Δ]
    {st : RedBlueState α Δ} {p : List α} (h1 : st.possibleMerges p = 1) :
    ∃! q : List α, q ∈ st.red ∧ st.tree.Consistent p q := by
  rcases Finset.card_eq_one.mp h1 with ⟨q, hq⟩
  refine ⟨q, ?_, ?_⟩
  · exact mem_consistentReds_iff.mp (hq ▸ Finset.mem_singleton_self q)
  · intro q' hq'
    have hmem : q' ∈ st.consistentReds p := mem_consistentReds_iff.mpr hq'
    rw [hq, Finset.mem_singleton] at hmem
    exact hmem

/-- Target soundness of uniquely identified merges: if `st.tree` is consistent with `M`, the
state `M.eval p` is already represented in `st.red`, and `possibleMerges p = 1` with unique
candidate `q`, then `M.eval p = M.eval q`. -/
theorem uniqueMerge_eq_eval [DecidableEq α] [DecidableEq Δ] {st : RedBlueState α Δ}
    {M : TauCeti.DFAO α σ Δ} (hcons : st.tree.ConsistentWith M) {p q : List α}
    (hcov : ∃ q₀ ∈ st.red, M.eval p = M.eval q₀) (h1 : st.possibleMerges p = 1)
    (hq : q ∈ st.consistentReds p) :
    M.eval p = M.eval q := by
  rcases hcov with ⟨q₀, hq₀_red, hq₀_eq⟩
  have hq₀_mem : q₀ ∈ st.consistentReds p :=
    mem_consistentReds_iff.mpr ⟨hq₀_red, ObsTree.consistent_of_eval_eq hcons hq₀_eq⟩
  rcases Finset.card_eq_one.mp h1 with ⟨r, hr⟩
  have hqr : q = r := Finset.mem_singleton.mp (hr ▸ hq)
  have hq₀r : q₀ = r := Finset.mem_singleton.mp (hr ▸ hq₀_mem)
  rw [hq₀_eq, hq₀r, ← hqr]

end RedBlueState

/-! ### Explore-vs-Exploit `2×` Merge-Score Ratio Heuristic (Algorithm 1 Footnote, Section 2.2.2) -/

/-- Computes `(highest, second_highest)` from a list of nonnegative merge scores (defaulting
missing entries to `0`). -/
def topTwoScores : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let (m₁, m₂) := topTwoScores xs
    if m₁ ≤ x then (x, m₁)
    else if m₂ ≤ x then (m₁, x)
    else (m₁, m₂)

/-- The DAALder exploration decision rule from Algorithm 1's footnote: request additional traces
via `PrefixQuery` when the highest merge score is strictly less than twice the second-highest
merge score. -/
def needsMoreExploration (scores : List ℕ) : Bool :=
  let (m₁, m₂) := topTwoScores scores
  decide (m₁ < 2 * m₂)

@[simp]
theorem topTwoScores_nil : topTwoScores [] = (0, 0) := by
  rfl

@[simp]
theorem topTwoScores_singleton (a : ℕ) : topTwoScores [a] = (a, 0) := by
  unfold topTwoScores
  simp

theorem topTwoScores_snd_le_fst (scores : List ℕ) :
    (topTwoScores scores).2 ≤ (topTwoScores scores).1 := by
  induction scores with
  | nil => simp
  | cons x xs ih =>
    unfold topTwoScores
    dsimp only
    split_ifs <;> omega

theorem le_topTwoScores_fst {scores : List ℕ} {x : ℕ} (hx : x ∈ scores) :
    x ≤ (topTwoScores scores).1 := by
  induction scores with
  | nil => simp at hx
  | cons y ys ih =>
    unfold topTwoScores
    dsimp only
    rcases List.mem_cons.mp hx with rfl | hx_ys
    · split_ifs <;> omega
    · have hle := ih hx_ys
      split_ifs <;> omega

/-- A single merge candidate never triggers exploration under the `2×` ratio test. -/
theorem needsMoreExploration_singleton (a : ℕ) : needsMoreExploration [a] = false := by
  unfold needsMoreExploration
  simp

/-- For two candidate merge scores `a` and `b`, exploration triggers iff `max a b < 2 * min a b`.
-/
theorem needsMoreExploration_pair_iff (a b : ℕ) :
    needsMoreExploration [a, b] = true ↔ max a b < 2 * min a b := by
  unfold needsMoreExploration topTwoScores
  dsimp only
  by_cases h : b ≤ a
  · simp [h]
  · have hlt : a < b := Nat.lt_of_not_ge h
    simp [h, max_eq_right (Nat.le_of_lt hlt), min_eq_left (Nat.le_of_lt hlt)]

/-! ### Hypothesis Construction (`BuildHypothesis`, Algorithm 1, Line 289) -/

section HypothesisAndLoop

variable {α : Type u} {σ : Type w} {Δ : Type v}

/-- `BuildHypothesis(\mathcal{T}, all_merges_todo)` as a `TauCeti.DFAO` whose state space is the
red core `st.red`: transitions staying in `st.red` follow the PTA edges, while fringe transitions
leaving `st.red` are redirected by `merge` to a red representative. -/
def buildHypothesisDFAO [DecidableEq α] (st : RedBlueState α Δ) (merge : List α → List α)
    (hmerge : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red → merge (s ++ [a]) ∈ st.red)
    (d₀ : Δ) : TauCeti.DFAO α st.red Δ where
  start := ⟨[], st.root_mem⟩
  step q a :=
    if h : q.1 ++ [a] ∈ st.red then ⟨q.1 ++ [a], h⟩
    else ⟨merge (q.1 ++ [a]), hmerge q.1 q.2 a h⟩
  output q := (st.tree.obs q.1).getD d₀

/-- `BuildHypothesis` specialized to a `Mathlib.Computability.DFA` on Boolean-labeled traces. -/
def buildHypothesisDFA [DecidableEq α] (st : RedBlueState α Bool) (merge : List α → List α)
    (hmerge : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red → merge (s ++ [a]) ∈ st.red) :
    DFA α st.red :=
  (buildHypothesisDFAO st merge hmerge false).toDFA {true}

theorem mem_buildHypothesisDFA_accepts_iff [DecidableEq α] (st : RedBlueState α Bool)
    (merge : List α → List α)
    (hmerge : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red → merge (s ++ [a]) ∈ st.red)
    (w : List α) :
    w ∈ (buildHypothesisDFA st merge hmerge).accepts ↔
      (buildHypothesisDFAO st merge hmerge false).output
        ((buildHypothesisDFAO st merge hmerge false).eval w) = true := by
  unfold buildHypothesisDFA
  rw [TauCeti.DFAO.mem_accepts_toDFA, Set.mem_singleton_iff]

theorem buildHypothesisDFAO_start [DecidableEq α] (st : RedBlueState α Δ)
    (merge : List α → List α) (hmerge) (d₀ : Δ) :
    (buildHypothesisDFAO st merge hmerge d₀).start = ⟨[], st.root_mem⟩ := by
  rfl

theorem buildHypothesisDFAO_step_of_mem [DecidableEq α] (st : RedBlueState α Δ)
    (merge : List α → List α) (hmerge) (d₀ : Δ) (q : st.red) (a : α)
    (h : q.1 ++ [a] ∈ st.red) :
    (buildHypothesisDFAO st merge hmerge d₀).step q a = ⟨q.1 ++ [a], h⟩ := by
  unfold buildHypothesisDFAO
  simp [h]

theorem buildHypothesisDFAO_step_of_notMem [DecidableEq α] (st : RedBlueState α Δ)
    (merge : List α → List α) (hmerge) (d₀ : Δ) (q : st.red) (a : α)
    (h : q.1 ++ [a] ∉ st.red) :
    (buildHypothesisDFAO st merge hmerge d₀).step q a =
      ⟨merge (q.1 ++ [a]), hmerge q.1 q.2 a h⟩ := by
  unfold buildHypothesisDFAO
  simp [h]

theorem buildHypothesisDFAO_output_of_obs [DecidableEq α] (st : RedBlueState α Δ)
    (merge : List α → List α) (hmerge) (d₀ : Δ) (q : st.red) {y : Δ}
    (hobs : st.tree.obs q.1 = some y) :
    (buildHypothesisDFAO st merge hmerge d₀).output q = y := by
  unfold buildHypothesisDFAO
  simp [hobs]

/-- Every red access string `q ∈ st.red` reaches its own state `q` in the constructed hypothesis.
-/
theorem buildHypothesisDFAO_eval_red [DecidableEq α] (st : RedBlueState α Δ)
    (merge : List α → List α) (hmerge) (d₀ : Δ) (q : st.red) :
    (buildHypothesisDFAO st merge hmerge d₀).eval q.1 = q := by
  rcases q with ⟨w, hw⟩
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, buildHypothesisDFAO_start]
  | append_singleton u a ih =>
    have hu : u ∈ st.red := st.red_prefix_closed u (u ++ [a]) (List.prefix_append u [a]) hw
    rw [TauCeti.DFAO.eval_append_singleton, ih hu,
      buildHypothesisDFAO_step_of_mem st merge hmerge d₀ ⟨u, hu⟩ a hw]

/-- Transition-soundness preservation: if every redirected fringe transition `s ++ [a] ∉ st.red`
lands on a red representative reaching the same target state in `M`, then `H.eval w` and `w`
reach the exact same state in `M` for every word `w : List α`. -/
theorem buildHypothesisDFAO_eval_sound [DecidableEq α] {st : RedBlueState α Δ}
    {M : TauCeti.DFAO α σ Δ} {merge : List α → List α} (hmerge) (d₀ : Δ)
    (hsound : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red →
      M.eval (merge (s ++ [a])) = M.eval (s ++ [a]))
    (w : List α) :
    M.eval ((buildHypothesisDFAO st merge hmerge d₀).eval w).1 = M.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [TauCeti.DFAO.eval_nil, buildHypothesisDFAO_start]
  | append_singleton u a ih =>
    set q := (buildHypothesisDFAO st merge hmerge d₀).eval u
    rw [TauCeti.DFAO.eval_append_singleton, TauCeti.DFAO.eval_append_singleton]
    by_cases hmem : q.1 ++ [a] ∈ st.red
    · rw [buildHypothesisDFAO_step_of_mem st merge hmerge d₀ q a hmem]
      simpa [TauCeti.DFAO.eval_append_singleton] using congrArg (fun s => M.step s a) ih
    · rw [buildHypothesisDFAO_step_of_notMem st merge hmerge d₀ q a hmem]
      rw [hsound q.1 q.2 a hmem, TauCeti.DFAO.eval_append_singleton, ih]

/-- Exact target identification for `BuildHypothesis`: if `st.tree` is consistent with `M`,
every red state is observed in `st.tree`, and every fringe merge preserves target states, then
the built hypothesis produces the exact same output as `M` on every word `w : List α`. -/
theorem buildHypothesisDFAO_equiv [DecidableEq α] {st : RedBlueState α Δ}
    {M : TauCeti.DFAO α σ Δ} {merge : List α → List α} (hmerge) (d₀ : Δ)
    (hcons : st.tree.ConsistentWith M)
    (hobs : ∀ s ∈ st.red, (st.tree.obs s).isSome)
    (hsound : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red →
      M.eval (merge (s ++ [a])) = M.eval (s ++ [a]))
    (w : List α) :
    (buildHypothesisDFAO st merge hmerge d₀).output
      ((buildHypothesisDFAO st merge hmerge d₀).eval w) = M.output (M.eval w) := by
  set H := buildHypothesisDFAO st merge hmerge d₀
  set q := H.eval w
  rcases Option.isSome_iff_exists.mp (hobs q.1 q.2) with ⟨y, hy⟩
  have hout : H.output q = y := buildHypothesisDFAO_output_of_obs st merge hmerge d₀ q hy
  have htr : ⟨q.1, y⟩ ∈ st.tree.traces := ObsTree.obs_eq_some_iff.mp hy
  have hM : M.output (M.eval q.1) = y := ObsTree.consistentWith_iff.mp hcons ⟨q.1, y⟩ htr
  rw [hout, ← hM, buildHypothesisDFAO_eval_sound hmerge d₀ hsound w]

/-- DFA language equivalence corollary of `buildHypothesisDFAO_equiv`: the constructed `DFA`
accepts the exact same language as the target `M.toDFA {true}`. -/
theorem buildHypothesisDFA_accepts_eq [DecidableEq α] {st : RedBlueState α Bool}
    {M : TauCeti.DFAO α σ Bool} {merge : List α → List α} (hmerge)
    (hcons : st.tree.ConsistentWith M)
    (hobs : ∀ s ∈ st.red, (st.tree.obs s).isSome)
    (hsound : ∀ s ∈ st.red, ∀ a : α, s ++ [a] ∉ st.red →
      M.eval (merge (s ++ [a])) = M.eval (s ++ [a])) :
    (buildHypothesisDFA st merge hmerge).accepts = (M.toDFA {true}).accepts := by
  ext w
  unfold buildHypothesisDFA
  rw [TauCeti.DFAO.mem_accepts_toDFA, TauCeti.DFAO.mem_accepts_toDFA,
    Set.mem_singleton_iff, Set.mem_singleton_iff,
    buildHypothesisDFAO_equiv hmerge false hcons hobs hsound w]

/-! ### Operational Loop Semantics, Partial Correctness, and Bounded Termination (Algorithm 1) -/

/-- Outcome of a single iteration of Algorithm 1's main loop (lines 260–296). -/
inductive DAALderStepResult (α : Type u) (Δ : Type v) where
  /-- Loop continues (`continue` at line 287 or line 293) with an updated red-blue state. -/
  | next (state : RedBlueState α Δ)
  /-- Loop returns (`return H` at line 295) a hypothesis automaton on red core `red`. -/
  | finished (red : Finset (List α)) (hyp : TauCeti.DFAO α red Δ)

/-- One iteration of Algorithm 1 (`DAALder`, lines 260–296), parameterized explicitly by the
promotion selector, unidentified-state handler, hypothesis builder, equivalence oracle, and
counterexample processor. -/
def daalderStep [DecidableEq α] [DecidableEq Δ]
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (processUnidentified : RedBlueState α Δ → Bool × RedBlueState α Δ)
    (buildHyp : ∀ st : RedBlueState α Δ, TauCeti.DFAO α st.red Δ)
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ)
    (st : RedBlueState α Δ) : DAALderStepResult α Δ :=
  if hiso : st.isolatedBlue.Nonempty then
    let p := pickIsolated st hiso
    .next (st.daalPromote p.1 (RedBlueState.mem_isolatedBlue_iff.mp p.2).1)
  else
    let (exploreMore, st₁) := processUnidentified st
    if exploreMore then
      .next st₁
    else
      let H := buildHyp st₁
      match equivOracle st₁.red H with
      | some ce => .next (processCE st₁ ce)
      | none => .finished st₁.red H

/-- Semantic step lemma: when no blue state is isolated, `processUnidentified` does not request
further exploration, and the equivalence oracle accepts the built hypothesis, `daalderStep`
immediately finishes with that hypothesis. -/
theorem daalderStep_finished_of_oracle_none [DecidableEq α] [DecidableEq Δ]
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (processUnidentified : RedBlueState α Δ → Bool × RedBlueState α Δ)
    (buildHyp : ∀ st : RedBlueState α Δ, TauCeti.DFAO α st.red Δ)
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ)
    {st : RedBlueState α Δ}
    (hiso : ¬ st.isolatedBlue.Nonempty)
    (hexp : (processUnidentified st).1 = false)
    (horc : equivOracle (processUnidentified st).2.red
      (buildHyp (processUnidentified st).2) = none) :
    daalderStep pickIsolated processUnidentified buildHyp equivOracle processCE st =
      .finished (processUnidentified st).2.red (buildHyp (processUnidentified st).2) := by
  unfold daalderStep
  simp only [hiso, ↓reduceDIte, hexp, Bool.false_eq_true, ↓reduceIte, horc]

/-- Fuel-bounded execution of Algorithm 1's main loop. -/
def daalderLoop [DecidableEq α] [DecidableEq Δ]
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (processUnidentified : RedBlueState α Δ → Bool × RedBlueState α Δ)
    (buildHyp : ∀ st : RedBlueState α Δ, TauCeti.DFAO α st.red Δ)
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ) :
    ℕ → RedBlueState α Δ → Option (Σ red : Finset (List α), TauCeti.DFAO α red Δ)
  | 0, _ => none
  | fuel + 1, st =>
    match daalderStep pickIsolated processUnidentified buildHyp equivOracle processCE st with
    | .finished red H => some ⟨red, H⟩
    | .next st' =>
      daalderLoop pickIsolated processUnidentified buildHyp equivOracle processCE fuel st'

/-- Partial correctness of Algorithm 1 (`\KwResult`, line 256): whenever `daalderLoop` terminates
with a hypothesis `H` under an exact database equivalence oracle, `H` is consistent with the
entire trace database `D`. -/
theorem daalderLoop_consistentWith_db [DecidableEq α] [DecidableEq Δ]
    {D : TraceDB α Δ}
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (processUnidentified : RedBlueState α Δ → Bool × RedBlueState α Δ)
    (buildHyp : ∀ st : RedBlueState α Δ, TauCeti.DFAO α st.red Δ)
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ)
    (horacle : ∀ (red : Finset (List α)) (H : TauCeti.DFAO α red Δ),
      equivOracle red H = none → D.ConsistentWith H)
    {fuel : ℕ} {st : RedBlueState α Δ}
    {res : Σ red : Finset (List α), TauCeti.DFAO α red Δ}
    (hres : daalderLoop pickIsolated processUnidentified buildHyp equivOracle processCE fuel st =
      some res) :
    D.ConsistentWith res.2 := by
  induction fuel generalizing st with
  | zero => simp [daalderLoop] at hres
  | succ n ih =>
    unfold daalderLoop at hres
    cases hstep :
        daalderStep pickIsolated processUnidentified buildHyp equivOracle processCE st with
    | next st' =>
      rw [hstep] at hres
      exact ih hres
    | finished red H =>
      rw [hstep] at hres
      injection hres with hres'
      subst hres'
      unfold daalderStep at hstep
      by_cases hiso : st.isolatedBlue.Nonempty
      · simp [hiso] at hstep
      · simp only [hiso, ↓reduceDIte] at hstep
        by_cases hexp : (processUnidentified st).1 = true
        · simp [hexp] at hstep
        · have hexpf : (processUnidentified st).1 = false := Bool.eq_false_iff.mpr hexp
          simp only [hexpf, Bool.false_eq_true, ↓reduceIte] at hstep
          cases heq : equivOracle (processUnidentified st).2.red
              (buildHyp (processUnidentified st).2) with
          | some ce => simp [heq] at hstep
          | none =>
            simp only [heq, DAALderStepResult.finished.injEq] at hstep
            rcases hstep with ⟨rfl, hH⟩
            cases hH
            exact horacle _ _ heq

/-- All prefix-tree nodes induced by the traces stored in database `D`. -/
def dbAllNodes [DecidableEq α] [DecidableEq Δ] (D : TraceDB α Δ) : Finset (List α) :=
  insert [] (D.rows.toFinset.biUnion (fun tr => tr.word.inits.toFinset))

theorem red_subset_dbAllNodes [DecidableEq α] [DecidableEq Δ] {D : TraceDB α Δ}
    {st : RedBlueState α Δ} (hsub : st.tree.traces ⊆ D.rows.toFinset) :
    st.red ⊆ dbAllNodes D := by
  intro u hu
  unfold dbAllNodes
  rcases st.red_subset_nodes u hu with rfl | ⟨tr, htr, hpref⟩
  · exact Finset.mem_insert_self [] _
  · exact Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨tr, hsub htr, by simpa [List.mem_inits] using hpref⟩)

/-- Lexicographic termination potential for Algorithm 1 on a finite trace database `D`: counts
unseen database traces in the high-order component and unpromoted prefix nodes in the low-order
component, accommodating observation-tree resets upon new traces (Section 2.2, lines 231–237). -/
def daalderMeasure [DecidableEq α] [DecidableEq Δ] (D : TraceDB α Δ) (st : RedBlueState α Δ) : ℕ :=
  (D.rows.toFinset.card - st.tree.traces.card) * ((dbAllNodes D).card + 1) +
    ((dbAllNodes D).card - st.red.card)

/-- Bounded termination of Algorithm 1 on any finite trace database `D`: if every `explore_more`
step and every counterexample step strictly grows `st.tree.traces` inside `D.rows.toFinset`
(even if it resets the red core `st.red` to `{[]}`), and every non-exploring `processUnidentified`
preserves `st.tree.traces ⊆ D.rows.toFinset`, then `daalderLoop` terminates within
`daalderMeasure D st + 1` iterations and returns a hypothesis consistent with `D`. -/
theorem daalderLoop_terminates [DecidableEq α] [DecidableEq Δ]
    {D : TraceDB α Δ}
    (pickIsolated : ∀ st : RedBlueState α Δ, st.isolatedBlue.Nonempty →
      { p : List α // p ∈ st.isolatedBlue })
    (processUnidentified : RedBlueState α Δ → Bool × RedBlueState α Δ)
    (buildHyp : ∀ st : RedBlueState α Δ, TauCeti.DFAO α st.red Δ)
    (equivOracle : ∀ (red : Finset (List α)), TauCeti.DFAO α red Δ → Option (LabeledTrace α Δ))
    (processCE : RedBlueState α Δ → LabeledTrace α Δ → RedBlueState α Δ)
    (horacle : ∀ (red : Finset (List α)) (H : TauCeti.DFAO α red Δ),
      equivOracle red H = none → D.ConsistentWith H)
    (hexplore : ∀ st : RedBlueState α Δ, st.tree.traces ⊆ D.rows.toFinset →
      (processUnidentified st).1 = true →
      (processUnidentified st).2.tree.traces ⊆ D.rows.toFinset ∧
        st.tree.traces.card < (processUnidentified st).2.tree.traces.card)
    (hexploit : ∀ st : RedBlueState α Δ, st.tree.traces ⊆ D.rows.toFinset →
      (processUnidentified st).1 = false →
      (processUnidentified st).2.tree.traces ⊆ D.rows.toFinset ∧
        st.tree.traces.card ≤ (processUnidentified st).2.tree.traces.card)
    (hce : ∀ st : RedBlueState α Δ, st.tree.traces ⊆ D.rows.toFinset →
      ∀ ce : LabeledTrace α Δ,
      equivOracle st.red (buildHyp st) = some ce →
      (processCE st ce).tree.traces ⊆ D.rows.toFinset ∧
        st.tree.traces.card < (processCE st ce).tree.traces.card)
    {st : RedBlueState α Δ} (hsub : st.tree.traces ⊆ D.rows.toFinset) :
    ∃ res : Σ red : Finset (List α), TauCeti.DFAO α red Δ,
      daalderLoop pickIsolated processUnidentified buildHyp equivOracle processCE
        (daalderMeasure D st + 1) st = some res ∧ D.ConsistentWith res.2 := by
  suffices hmain : ∀ m : ℕ, ∀ st : RedBlueState α Δ,
      st.tree.traces ⊆ D.rows.toFinset → daalderMeasure D st ≤ m →
      ∃ res : Σ red : Finset (List α), TauCeti.DFAO α red Δ,
        daalderLoop pickIsolated processUnidentified buildHyp equivOracle processCE
          (m + 1) st = some res by
    rcases hmain (daalderMeasure D st) st hsub le_rfl with ⟨res, hrun⟩
    exact ⟨res, hrun,
      daalderLoop_consistentWith_db pickIsolated processUnidentified buildHyp equivOracle
        processCE horacle hrun⟩
  intro m
  induction m with
  | zero =>
    intro st hsub hm
    have htr_le : st.tree.traces.card ≤ D.rows.toFinset.card := Finset.card_le_card hsub
    have hred_le : st.red.card ≤ (dbAllNodes D).card :=
      Finset.card_le_card (red_subset_dbAllNodes hsub)
    have htr_eq : st.tree.traces.card = D.rows.toFinset.card := by
      unfold daalderMeasure at hm
      have hpos : 0 < (dbAllNodes D).card + 1 := Nat.succ_pos _
      have hmul :
          (D.rows.toFinset.card - st.tree.traces.card) * ((dbAllNodes D).card + 1) = 0 := by
        omega
      rcases Nat.mul_eq_zero.mp hmul with h0 | h0
      · omega
      · omega
    have hred_eq : st.red.card = (dbAllNodes D).card := by
      unfold daalderMeasure at hm
      omega
    unfold daalderLoop daalderStep
    by_cases hiso : st.isolatedBlue.Nonempty
    · exfalso
      let p := pickIsolated st hiso
      have hp_fringe : p.1 ∈ st.blueFringe := (RedBlueState.mem_isolatedBlue_iff.mp p.2).1
      have hsub' : (st.daalPromote p.1 hp_fringe).tree.traces ⊆ D.rows.toFinset := hsub
      have hcard' : (st.daalPromote p.1 hp_fringe).red.card ≤ (dbAllNodes D).card :=
        Finset.card_le_card (red_subset_dbAllNodes hsub')
      rw [RedBlueState.daalPromote_red_card] at hcard'
      omega
    · simp only [hiso, ↓reduceDIte]
      by_cases hexp : (processUnidentified st).1 = true
      · exfalso
        rcases hexplore st hsub hexp with ⟨hsub', hlt⟩
        have hle' : (processUnidentified st).2.tree.traces.card ≤ D.rows.toFinset.card :=
          Finset.card_le_card hsub'
        omega
      · have hexpf : (processUnidentified st).1 = false := Bool.eq_false_iff.mpr hexp
        simp only [hexpf, Bool.false_eq_true, ↓reduceIte]
        rcases hexploit st hsub hexpf with ⟨hsub₁, hle₁⟩
        cases heq : equivOracle (processUnidentified st).2.red
            (buildHyp (processUnidentified st).2) with
        | some ce =>
          exfalso
          rcases hce (processUnidentified st).2 hsub₁ ce heq with ⟨hsub₂, hlt₂⟩
          have hle₂ : (processCE (processUnidentified st).2 ce).tree.traces.card ≤
              D.rows.toFinset.card := Finset.card_le_card hsub₂
          omega
        | none =>
          exact ⟨⟨(processUnidentified st).2.red, buildHyp (processUnidentified st).2⟩, rfl⟩
  | succ m ih =>
    intro st hsub hm
    have hmeasure_lt_of_traces :
        ∀ st' : RedBlueState α Δ, st'.tree.traces ⊆ D.rows.toFinset →
          st.tree.traces.card < st'.tree.traces.card →
          daalderMeasure D st' ≤ m := by
      intro st' hsub' hlt
      unfold daalderMeasure at hm ⊢
      have hle' : st'.tree.traces.card ≤ D.rows.toFinset.card := Finset.card_le_card hsub'
      have h1 : D.rows.toFinset.card - st'.tree.traces.card + 1 ≤
          D.rows.toFinset.card - st.tree.traces.card := by omega
      have h2 : (D.rows.toFinset.card - st'.tree.traces.card + 1) * ((dbAllNodes D).card + 1) ≤
          (D.rows.toFinset.card - st.tree.traces.card) * ((dbAllNodes D).card + 1) :=
        Nat.mul_le_mul_right _ h1
      have h3 : (dbAllNodes D).card - st'.red.card ≤ (dbAllNodes D).card := Nat.sub_le _ _
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega
    unfold daalderLoop
    cases hstep :
        daalderStep pickIsolated processUnidentified buildHyp equivOracle processCE st with
    | finished red H =>
      exact ⟨⟨red, H⟩, rfl⟩
    | next st' =>
      unfold daalderStep at hstep
      by_cases hiso : st.isolatedBlue.Nonempty
      · simp only [hiso, ↓reduceDIte, DAALderStepResult.next.injEq] at hstep
        subst hstep
        let p := pickIsolated st hiso
        have hp_fringe : p.1 ∈ st.blueFringe := (RedBlueState.mem_isolatedBlue_iff.mp p.2).1
        have hred_le' : (st.daalPromote p.1 hp_fringe).red.card ≤ (dbAllNodes D).card :=
          Finset.card_le_card (red_subset_dbAllNodes hsub)
        have hm' : daalderMeasure D (st.daalPromote p.1 hp_fringe) ≤ m := by
          unfold daalderMeasure at hm ⊢
          rw [RedBlueState.daalPromote_tree, RedBlueState.daalPromote_red_card]
          rw [RedBlueState.daalPromote_red_card] at hred_le'
          omega
        exact ih (st.daalPromote p.1 hp_fringe) hsub hm'
      · simp only [hiso, ↓reduceDIte] at hstep
        by_cases hexp : (processUnidentified st).1 = true
        · simp only [hexp, ↓reduceIte, DAALderStepResult.next.injEq] at hstep
          subst hstep
          rcases hexplore st hsub hexp with ⟨hsub', hlt⟩
          exact ih (processUnidentified st).2 hsub' (hmeasure_lt_of_traces _ hsub' hlt)
        · have hexpf : (processUnidentified st).1 = false := Bool.eq_false_iff.mpr hexp
          simp only [hexpf, Bool.false_eq_true, ↓reduceIte] at hstep
          rcases hexploit st hsub hexpf with ⟨hsub₁, hle₁⟩
          cases heq : equivOracle (processUnidentified st).2.red
              (buildHyp (processUnidentified st).2) with
          | none => simp [heq] at hstep
          | some ce =>
            simp only [heq, DAALderStepResult.next.injEq] at hstep
            subst hstep
            rcases hce (processUnidentified st).2 hsub₁ ce heq with ⟨hsub₂, hlt₂⟩
            exact ih (processCE (processUnidentified st).2 ce) hsub₂
              (hmeasure_lt_of_traces _ hsub₂ (Nat.lt_of_le_of_lt hle₁ hlt₂))

end HypothesisAndLoop

end Papers.arxiv_2406_07208

end
