module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert P. Streit, Vijay K. Garg, "The
   Polymatroid Representation of a Greedoid, and Associated Galois Connections",
   arXiv:2411.15363, https://arxiv.org/abs/2411.15363. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15363.GaloisStrong
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Papers.arxiv_2411_15363.GreedyTheory

/-!
# Undirected Branching Greedoids, Witnesses, and the 5-Cycle Counterexample

This module formalizes the undirected branching greedoid examples and counterexamples for
Streit–Garg:

- General undirected branching greedoids over finite simple graphs (`undirectedBranchingGreedoid`)
  together with their vertex-coverage polymatroid rank function (`ubgCoverageRank`), establishing
  integrality, alignment, interval/local-poset structure, optimism, and normality on connected
  graphs.
- A non-degenerate 4-vertex connected graph witness (`fig2Graph`, `fig2Greedoid`) that is normal,
  interval, local-poset, optimistic, strong polymatroid, strong-exchange, and greedy-optimal.
- The 5-cycle undirected branching greedoid (`cycle5Graph`, `cycle5Greedoid`), proving that its
  flat supports are not closed under intersection, that it is not a strong polymatroid greedoid,
  and that its candidate greatest representation `ρ^∨` fails submodularity.
- A general order isomorphism `G.Flat ≃o RawSpanFixed (greatestRep G)` for every normal interval
  greedoid, yielding a counterexample to the literal fixed-point-poset formulation of the fourth
  characterization condition when `ρ^∨` is not assumed submodular.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_15363

open PaperLib.Greedoid PaperLib.Greedoid.LanguageGreedoid

/-! ### Undirected Branching Greedoid and Coverage Representation -/

private lemma exists_path_from_mem_support {V : Type*} {G : SimpleGraph V} {s u : V}
    {p : G.Walk u s} (hp : p.IsPath) {b : V} (hb : b ∈ p.support) :
    ∃ q : G.Walk b s, q.IsPath ∧ q.support ⊆ p.support ∧ (b ≠ u → u ∉ q.support) := by
  classical
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hb
    subst hb
    exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, List.Subset.refl _,
      fun h ↦ (h rfl).elim⟩
  | @cons a c d hac p' ih =>
    by_cases hba : b = a
    · subst hba
      exact ⟨SimpleGraph.Walk.cons hac p', hp, List.Subset.refl _, fun h ↦ (h rfl).elim⟩
    · have hb' : b ∈ p'.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hb
        exact hb.resolve_left hba
      have ha_not : a ∉ p'.support := by
        have hnd := hp.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      obtain ⟨q, hq, hqsub, _⟩ := ih hp.of_cons hb'
      exact ⟨q, hq, fun x hx ↦ List.mem_cons_of_mem a (hqsub hx), fun _ haq ↦ ha_not (hqsub haq)⟩

section UndirectedBranching

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices reached by a set of edges `X` together with the root vertex `s`. -/
def ubgReached (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) : Finset V :=
  Finset.univ.filter (fun v : V ↦ v = s ∨ ∃ e ∈ X, v ∈ (e : Sym2 V))

theorem ubgReached_def (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) :
    ubgReached G s X = Finset.univ.filter (fun v : V ↦ v = s ∨ ∃ e ∈ X, v ∈ (e : Sym2 V)) := by
  rfl

@[simp]
theorem mem_ubgReached_iff (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) (v : V) :
    v ∈ ubgReached G s X ↔ v = s ∨ ∃ e ∈ X, v ∈ (e : Sym2 V) := by
  simp [ubgReached]

@[simp]
theorem ubgReached_empty (G : SimpleGraph V) (s : V) : ubgReached G s ∅ = {s} := by
  ext v
  simp

theorem root_mem_ubgReached (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) :
    s ∈ ubgReached G s X := by
  simp

theorem ubgReached_mono (G : SimpleGraph V) (s : V) : Monotone (ubgReached G s) := by
  intro X Y hXY v hv
  rw [mem_ubgReached_iff] at hv ⊢
  rcases hv with rfl | ⟨e, heX, hve⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨e, hXY heX, hve⟩

private lemma ubgReached_insert_pair (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet)
    {e : G.edgeSet} {a b : V} (he : (e : Sym2 V) = s(a, b)) :
    ubgReached G s (insert e X) = insert a (insert b (ubgReached G s X)) := by
  ext v
  simp only [mem_ubgReached_iff, Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨e', rfl | he'X, hve'⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [he, Sym2.mem_iff] at hve'
      rcases hve' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨e', he'X, hve'⟩))
  · rintro (rfl | rfl | (rfl | ⟨e', he'X, hve'⟩))
    · exact Or.inr ⟨e, Or.inl rfl, by rw [he]; simp⟩
    · exact Or.inr ⟨e, Or.inl rfl, by rw [he]; simp⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨e', Or.inr he'X, hve'⟩

private lemma ubgReached_insert_of_step (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet)
    {e : G.edgeSet} {a b : V} (he : (e : Sym2 V) = s(a, b))
    (ha : a ∈ ubgReached G s X) :
    ubgReached G s (insert e X) = insert b (ubgReached G s X) := by
  rw [ubgReached_insert_pair G s X he, Finset.insert_comm, Finset.insert_eq_of_mem ha]

/-- The coverage rank `ρ(X)` counting non-root vertices incident to at least one edge in `X`. -/
def ubgCoverageRank (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) : ℝ :=
  ((Finset.univ.filter (fun v : V ↦ v ≠ s ∧ ∃ e ∈ X, v ∈ (e : Sym2 V))).card : ℝ)

theorem ubgCoverageRank_def (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) :
    ubgCoverageRank G s X =
      ((Finset.univ.filter (fun v : V ↦ v ≠ s ∧ ∃ e ∈ X, v ∈ (e : Sym2 V))).card : ℝ) := by
  rfl

private def ubgCovered (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) : Finset V :=
  Finset.univ.filter (fun v : V ↦ v ≠ s ∧ ∃ e ∈ X, v ∈ (e : Sym2 V))

private lemma ubgCovered_eq_erase (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) :
    ubgCovered G s X = (ubgReached G s X).erase s := by
  ext v
  simp only [ubgCovered, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, mem_ubgReached_iff]
  tauto

private lemma ubgCoverageRank_add_one (G : SimpleGraph V) (s : V) (X : Finset G.edgeSet) :
    ubgCoverageRank G s X + 1 = ((ubgReached G s X).card : ℝ) := by
  have hmem : s ∈ ubgReached G s X := root_mem_ubgReached G s X
  have hcard : ((ubgReached G s X).erase s).card + 1 = (ubgReached G s X).card :=
    Finset.card_erase_add_one hmem
  rw [ubgCoverageRank_def]
  change ((ubgCovered G s X).card : ℝ) + 1 = ((ubgReached G s X).card : ℝ)
  rw [ubgCovered_eq_erase]
  exact_mod_cast hcard

/-- The non-root vertex-coverage function of any finite simple graph is a polymatroid rank
function. -/
theorem ubgCoverageRank_isPolymatroidFn (G : SimpleGraph V) (s : V) :
    IsPolymatroidFn (ubgCoverageRank G s) := by
  rw [isPolymatroidFn_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [ubgCoverageRank]
  · intro X Y hXY
    have hsub : ubgCovered G s X ⊆ ubgCovered G s Y := by
      intro v hv
      simp only [ubgCovered, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, hv.2.imp fun e he ↦ ⟨hXY he.1, he.2⟩⟩
    change ((ubgCovered G s X).card : ℝ) ≤ ((ubgCovered G s Y).card : ℝ)
    exact_mod_cast Finset.card_le_card hsub
  · rw [TauCeti.isSubmodular_def]
    intro X Y
    have hunion : ubgCovered G s (X ∪ Y) = ubgCovered G s X ∪ ubgCovered G s Y := by
      ext v
      simp only [ubgCovered, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hne, e, heX | heY, hve⟩
        · exact Or.inl ⟨hne, e, heX, hve⟩
        · exact Or.inr ⟨hne, e, heY, hve⟩
      · rintro (⟨hne, e, heX, hve⟩ | ⟨hne, e, heY, hve⟩)
        · exact ⟨hne, e, Or.inl heX, hve⟩
        · exact ⟨hne, e, Or.inr heY, hve⟩
    have hinter : ubgCovered G s (X ∩ Y) ⊆ ubgCovered G s X ∩ ubgCovered G s Y := by
      intro v hv
      simp only [ubgCovered, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter] at hv ⊢
      rcases hv with ⟨hne, e, ⟨heX, heY⟩, hve⟩
      exact ⟨⟨hne, e, heX, hve⟩, ⟨hne, e, heY, hve⟩⟩
    have hnat :
        (ubgCovered G s (X ∪ Y)).card + (ubgCovered G s (X ∩ Y)).card ≤
          (ubgCovered G s X).card + (ubgCovered G s Y).card := by
      calc (ubgCovered G s (X ∪ Y)).card + (ubgCovered G s (X ∩ Y)).card
          = (ubgCovered G s X ∪ ubgCovered G s Y).card + (ubgCovered G s (X ∩ Y)).card := by
            rw [hunion]
        _ ≤ (ubgCovered G s X ∪ ubgCovered G s Y).card +
              (ubgCovered G s X ∩ ubgCovered G s Y).card :=
            Nat.add_le_add_left (Finset.card_le_card hinter) _
        _ = (ubgCovered G s X).card + (ubgCovered G s Y).card :=
            Finset.card_union_add_card_inter _ _
    change ((ubgCovered G s (X ∪ Y)).card : ℝ) + ((ubgCovered G s (X ∩ Y)).card : ℝ) ≤
      ((ubgCovered G s X).card : ℝ) + ((ubgCovered G s Y).card : ℝ)
    exact_mod_cast hnat

private lemma marginalReturn_ubgCoverageRank_eq_one_iff (G : SimpleGraph V) (s : V)
    (X : Finset G.edgeSet) (e : G.edgeSet) :
    marginalReturn (ubgCoverageRank G s) e X = 1 ↔
      ∃ a b : V, (e : Sym2 V) = s(a, b) ∧
        a ∈ ubgReached G s X ∧ b ∉ ubgReached G s X := by
  rcases e with ⟨e0, he0⟩
  induction e0 using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp he0)
    have hpair : ubgReached G s (insert ⟨s(u, v), he0⟩ X) =
        insert u (insert v (ubgReached G s X)) :=
      ubgReached_insert_pair G s X rfl
    have hmr : marginalReturn (ubgCoverageRank G s) ⟨s(u, v), he0⟩ X =
        ((ubgReached G s (insert ⟨s(u, v), he0⟩ X)).card : ℝ) -
          ((ubgReached G s X).card : ℝ) := by
      rw [marginalReturn_def]
      have h1 := ubgCoverageRank_add_one G s (insert ⟨s(u, v), he0⟩ X)
      have h2 := ubgCoverageRank_add_one G s X
      linarith
    rw [hmr, hpair]
    by_cases hu : u ∈ ubgReached G s X <;> by_cases hv : v ∈ ubgReached G s X
    · have h1 : insert u (insert v (ubgReached G s X)) = ubgReached G s X := by
        rw [Finset.insert_eq_of_mem hv, Finset.insert_eq_of_mem hu]
      rw [h1, sub_self]
      constructor
      · intro h; norm_num at h
      · rintro ⟨a, b, hab, _, hb⟩
        change s(u, v) = s(a, b) at hab
        have hmem : b ∈ s(u, v) := by rw [hab]; simp
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl
        · exact (hb hu).elim
        · exact (hb hv).elim
    · have h1 : insert u (insert v (ubgReached G s X)) = insert v (ubgReached G s X) := by
        rw [Finset.insert_comm, Finset.insert_eq_of_mem hu]
      rw [h1, Finset.card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
      constructor
      · intro _; exact ⟨u, v, rfl, hu, hv⟩
      · intro _; ring
    · have h1 : insert u (insert v (ubgReached G s X)) = insert u (ubgReached G s X) := by
        rw [Finset.insert_eq_of_mem hv]
      rw [h1, Finset.card_insert_of_notMem hu, Nat.cast_add, Nat.cast_one]
      constructor
      · intro _; exact ⟨v, u, Sym2.eq_swap, hv, hu⟩
      · intro _; ring
    · have hu' : u ∉ insert v (ubgReached G s X) := by
        simp [huv, hu]
      rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv,
        Nat.cast_add, Nat.cast_add, Nat.cast_one]
      constructor
      · intro h; linarith
      · rintro ⟨a, b, hab, ha, _⟩
        change s(u, v) = s(a, b) at hab
        have hmem : a ∈ s(u, v) := by rw [hab]; simp
        rw [Sym2.mem_iff] at hmem
        rcases hmem with rfl | rfl <;> contradiction

/-- Feasible edge sequences of the undirected branching greedoid rooted at `s`: starting from the
empty sequence, each appended edge crosses from the currently reached vertex set to a new vertex.
-/
inductive ubgWord (G : SimpleGraph V) (s : V) : List G.edgeSet → Prop
  | nil : ubgWord G s []
  | append_singleton {u : List G.edgeSet} {e : G.edgeSet} (hu : ubgWord G s u)
      (hstep : ∃ a b : V, (e : Sym2 V) = s(a, b) ∧
        a ∈ ubgReached G s u.toFinset ∧ b ∉ ubgReached G s u.toFinset) :
      ubgWord G s (u ++ [e])

theorem ubgWord_append_singleton_iff (G : SimpleGraph V) (s : V)
    (u : List G.edgeSet) (e : G.edgeSet) :
    ubgWord G s (u ++ [e]) ↔
      ubgWord G s u ∧ ∃ a b : V, (e : Sym2 V) = s(a, b) ∧
        a ∈ ubgReached G s u.toFinset ∧ b ∉ ubgReached G s u.toFinset := by
  constructor
  · intro h
    generalize hw : u ++ [e] = w at h
    cases h with
    | nil => simp at hw
    | @append_singleton u' e' hu' hstep =>
      have h1 : u' = u := List.append_inj_left' hw.symm (by simp)
      have h2 : e' = e := by simpa using List.append_inj_right' hw.symm (by simp)
      subst h1; subst h2
      exact ⟨hu', hstep⟩
  · rintro ⟨hu, hstep⟩
    exact ubgWord.append_singleton hu hstep

private lemma ubgWord_notMem_of_step {G : SimpleGraph V} {s : V} {u : List G.edgeSet}
    {e : G.edgeSet} {a b : V} (he : (e : Sym2 V) = s(a, b))
    (hb : b ∉ ubgReached G s u.toFinset) : e ∉ u := by
  intro heu
  apply hb
  rw [mem_ubgReached_iff]
  exact Or.inr ⟨e, List.mem_toFinset.mpr heu, by rw [he]; simp⟩

private lemma ubgWord_nodup {G : SimpleGraph V} {s : V} {w : List G.edgeSet}
    (hw : ubgWord G s w) : w.Nodup := by
  induction hw with
  | nil => exact List.nodup_nil
  | @append_singleton u e _ hstep ih =>
    rcases hstep with ⟨a, b, he, _, hb⟩
    have hne : e ∉ u := ubgWord_notMem_of_step he hb
    refine List.nodup_append.mpr ⟨ih, List.nodup_singleton e, fun x hx y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact fun heq ↦ hne (heq ▸ hx)

private lemma ubgWord_card_reached {G : SimpleGraph V} {s : V} {w : List G.edgeSet}
    (hw : ubgWord G s w) : (ubgReached G s w.toFinset).card = w.length + 1 := by
  induction hw with
  | nil => simp
  | @append_singleton u e _ hstep ih =>
    rcases hstep with ⟨a, b, he, ha, hb⟩
    have hsupp : (u ++ [e]).toFinset = insert e u.toFinset := by
      ext z; simp
    rw [hsupp, ubgReached_insert_of_step G s u.toFinset he ha,
      Finset.card_insert_of_notMem hb, ih, List.length_append, List.length_singleton]

private lemma ubgWord_prefix_closed {G : SimpleGraph V} {s : V} {u v : List G.edgeSet}
    (huv : ubgWord G s (u ++ v)) : ubgWord G s u := by
  induction v using List.reverseRecOn with
  | nil => simpa using huv
  | append_singleton v' e ih =>
    rw [← List.append_assoc] at huv
    exact ih ((ubgWord_append_singleton_iff G s (u ++ v') e).mp huv).1

private lemma ubgWord_exists_crossing {G : SimpleGraph V} {s : V} {v : List G.edgeSet}
    (hv : ubgWord G s v) {R : Finset V} (hsR : s ∈ R)
    (hnot : ¬ ubgReached G s v.toFinset ⊆ R) :
    ∃ e ∈ v, ∃ a b : V, (e : Sym2 V) = s(a, b) ∧ a ∈ R ∧ b ∉ R := by
  induction hv with
  | nil =>
    exfalso
    apply hnot
    intro x hx
    simp only [List.toFinset_nil, ubgReached_empty, Finset.mem_singleton] at hx
    exact hx ▸ hsR
  | @append_singleton v' e hv' hstep ih =>
    rcases hstep with ⟨a, b, he, ha, _⟩
    by_cases hsub : ubgReached G s v'.toFinset ⊆ R
    · have hsupp : (v' ++ [e]).toFinset = insert e v'.toFinset := by ext z; simp
      rw [hsupp, ubgReached_insert_of_step G s v'.toFinset he ha] at hnot
      have hbR : b ∉ R := by
        intro hb
        exact hnot (Finset.insert_subset hb hsub)
      exact ⟨e, by simp, a, b, he, hsub ha, hbR⟩
    · obtain ⟨e', he'v', a', b', he', ha', hb'⟩ := ih hsub
      exact ⟨e', List.mem_append_left [e] he'v', a', b', he', ha', hb'⟩

/-- The undirected branching greedoid of a finite simple graph `G` rooted at `s`. -/
def undirectedBranchingGreedoid (G : SimpleGraph V) (s : V) : LanguageGreedoid G.edgeSet where
  words := {w | ubgWord G s w}
  nodup _ hw := ubgWord_nodup hw
  nonempty := ⟨[], ubgWord.nil⟩
  prefix_closed _ _ huv := ubgWord_prefix_closed huv
  exchange u v hu hv hlt := by
    have hcard : (ubgReached G s v.toFinset).card < (ubgReached G s u.toFinset).card := by
      rw [ubgWord_card_reached hu, ubgWord_card_reached hv]
      omega
    have hnot : ¬ ubgReached G s u.toFinset ⊆ ubgReached G s v.toFinset := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨e, heu, a, b, he, ha, hb⟩ :=
      ubgWord_exists_crossing hu (root_mem_ubgReached G s v.toFinset) hnot
    exact ⟨e, heu, ubgWord.append_singleton hv ⟨a, b, he, ha, hb⟩⟩

@[simp]
theorem mem_undirectedBranchingGreedoid_words (G : SimpleGraph V) (s : V) (w : List G.edgeSet) :
    w ∈ (undirectedBranchingGreedoid G s).words ↔ ubgWord G s w :=
  Iff.rfl

/-- The vertex-coverage rank function is a polymatroid representation of the undirected branching
greedoid. -/
theorem ubgCoverageRank_isPolymatroidRep (G : SimpleGraph V) (s : V) :
    IsPolymatroidRep (undirectedBranchingGreedoid G s) (ubgCoverageRank G s) := by
  rw [isPolymatroidRep_iff_step (ubgCoverageRank_isPolymatroidFn G s)]
  intro w hw e
  rw [mem_undirectedBranchingGreedoid_words, ubgWord_append_singleton_iff,
    marginalReturn_ubgCoverageRank_eq_one_iff]
  exact and_iff_right hw

/-- A word is feasible in the undirected branching greedoid if and only if it has no duplicate edges
and every prefix of length `i` covers exactly `i` non-root vertices. -/
theorem ubgWord_iff_prefix_coverage (G : SimpleGraph V) (s : V) (w : List G.edgeSet) :
    ubgWord G s w ↔
      w.Nodup ∧ ∀ i : Fin w.length,
        ubgCoverageRank G s (w.take (i.1 + 1)).toFinset = (i.1 + 1 : ℝ) :=
  ((isPolymatroidRep_def _ _).mp (ubgCoverageRank_isPolymatroidRep G s)).2 w

/-- The vertex-coverage rank function is an integral polymatroid representation of the undirected
branching greedoid. -/
theorem ubgCoverageRank_isIntegralRep (G : SimpleGraph V) (s : V) :
    IsIntegralRep (undirectedBranchingGreedoid G s) (ubgCoverageRank G s) :=
  (isIntegralRep_def _ _).mpr ⟨ubgCoverageRank_isPolymatroidRep G s, fun X ↦
    ⟨((ubgCovered G s X).card : ℤ), by simp [ubgCoverageRank, ubgCovered]⟩⟩

/-- The vertex-coverage rank function is an aligned polymatroid representation of the undirected
branching greedoid. -/
theorem ubgCoverageRank_isAlignedRep (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :
    IsAlignedRep (undirectedBranchingGreedoid G s) (ubgCoverageRank G s) :=
  isAlignedRep_of_isIntegralRep (ubgCoverageRank_isIntegralRep G s)

/-- Every undirected branching greedoid has the interval property. -/
theorem undirectedBranchingGreedoid_isInterval (G : SimpleGraph V) (s : V) :
    (undirectedBranchingGreedoid G s).IsInterval :=
  isInterval_of_isPolymatroidRep (ubgCoverageRank_isPolymatroidRep G s)

/-- Every undirected branching greedoid is a local poset greedoid. -/
theorem undirectedBranchingGreedoid_isLocalPoset (G : SimpleGraph V) (s : V) :
    (undirectedBranchingGreedoid G s).IsLocalPoset :=
  isLocalPoset_of_isPolymatroidRep (ubgCoverageRank_isPolymatroidRep G s)

/-- Every undirected branching greedoid is optimistic. -/
theorem undirectedBranchingGreedoid_isOptimistic (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :
    IsOptimistic (undirectedBranchingGreedoid G s) :=
  isOptimistic_of_isAlignedRep (ubgCoverageRank_isAlignedRep G s)

private lemma exists_ubgWord_of_path {G : SimpleGraph V} {s u : V}
    {q : G.Walk u s} (hq : q.IsPath) :
    ∃ w : List G.edgeSet, ubgWord G s w ∧ ubgReached G s w.toFinset = q.support.toFinset := by
  induction q with
  | nil =>
    exact ⟨[], ubgWord.nil, by simp⟩
  | @cons a b c hab q' ih =>
    have hq' : q'.IsPath := hq.of_cons
    have ha_not : a ∉ q'.support := by
      have hnd := hq.support_nodup
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    obtain ⟨w, hw, hreach⟩ := ih hq'
    let e : G.edgeSet := ⟨s(b, a), G.mem_edgeSet.mpr hab.symm⟩
    have hb_in : b ∈ ubgReached G c w.toFinset := by
      rw [hreach, List.mem_toFinset]
      exact q'.start_mem_support
    have ha_out : a ∉ ubgReached G c w.toFinset := by
      rw [hreach, List.mem_toFinset]
      exact ha_not
    refine ⟨w ++ [e], ubgWord.append_singleton hw ⟨b, a, rfl, hb_in, ha_out⟩, ?_⟩
    have hsupp : (w ++ [e]).toFinset = insert e w.toFinset := by ext z; simp
    rw [hsupp, ubgReached_insert_of_step G c w.toFinset (e := e) rfl hb_in, hreach]
    ext v
    simp [SimpleGraph.Walk.support_cons]

/-- If `G` is connected, then the undirected branching greedoid rooted at `s` is normal. -/
theorem undirectedBranchingGreedoid_isNormal_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (s : V) :
    (undirectedBranchingGreedoid G s).IsNormal := by
  rw [LanguageGreedoid.isNormal_iff]
  intro e
  rcases e with ⟨e0, he0⟩
  induction e0 using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he0)
    obtain ⟨p, hp⟩ := (hconn a s).exists_isPath
    by_cases hb : b ∈ p.support
    · obtain ⟨q, hq, _, ha_out⟩ := exists_path_from_mem_support hp hb
      obtain ⟨w, hw, hreach⟩ := exists_ubgWord_of_path hq
      have hb_in : b ∈ ubgReached G s w.toFinset := by
        rw [hreach, List.mem_toFinset]
        exact q.start_mem_support
      have ha_not : a ∉ ubgReached G s w.toFinset := by
        rw [hreach, List.mem_toFinset]
        exact ha_out hab.symm
      refine ⟨w ++ [⟨s(a, b), he0⟩],
        ubgWord.append_singleton hw ⟨b, a, Sym2.eq_swap, hb_in, ha_not⟩, by simp⟩
    · obtain ⟨w, hw, hreach⟩ := exists_ubgWord_of_path hp
      have ha_in : a ∈ ubgReached G s w.toFinset := by
        rw [hreach, List.mem_toFinset]
        exact p.start_mem_support
      have hb_not : b ∉ ubgReached G s w.toFinset := by
        rw [hreach, List.mem_toFinset]
        exact hb
      refine ⟨w ++ [⟨s(a, b), he0⟩],
        ubgWord.append_singleton hw ⟨a, b, rfl, ha_in, hb_not⟩, by simp⟩

/-- In any undirected branching greedoid, flat comparison agrees with inclusion of reached vertex
sets. -/
theorem ubg_toFlat_le_iff_reached_subset (G : SimpleGraph V) (s : V)
    {u v : List G.edgeSet} (hu : u ∈ (undirectedBranchingGreedoid G s).words)
    (hv : v ∈ (undirectedBranchingGreedoid G s).words) :
    (undirectedBranchingGreedoid G s).toFlat u hu ≤
        (undirectedBranchingGreedoid G s).toFlat v hv ↔
      ubgReached G s u.toFinset ⊆ ubgReached G s v.toFinset := by
  classical
  set L := undirectedBranchingGreedoid G s
  have hI : L.IsInterval := undirectedBranchingGreedoid_isInterval G s
  constructor
  · intro hle
    by_contra hnot
    obtain ⟨e, heu, a, b, he, ha, hb⟩ :=
      ubgWord_exists_crossing hu (root_mem_ubgReached G s v.toFinset) hnot
    have he_cont : e ∈ L.cont v := by
      rw [L.mem_cont_iff]
      exact ubgWord.append_singleton hv ⟨a, b, he, ha, hb⟩
    have hdisj := LanguageGreedoid.IsInterval.disjoint_cont_of_toFlat_le hv hu hle
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr heu) he_cont
  · intro hsub
    apply hI.toFlat_le_of_disjoint_cont hv hu
    rw [Finset.disjoint_left]
    intro e heu he_cont
    rw [L.mem_cont_iff, mem_undirectedBranchingGreedoid_words,
      ubgWord_append_singleton_iff] at he_cont
    rcases he_cont.2 with ⟨a, b, he, _, hb⟩
    have hb_in : b ∈ ubgReached G s u.toFinset := by
      rw [mem_ubgReached_iff]
      exact Or.inr ⟨e, heu, by rw [he]; simp⟩
    exact hb (hsub hb_in)

/-- Every edge in the flat support of a word in an undirected branching greedoid has both endpoints
in the reached vertex set of that word. -/
theorem ubg_endpoints_mem_reached_of_mem_flatKappa (G : SimpleGraph V) [DecidableRel G.Adj] (s : V)
    {u : List G.edgeSet} (hu : u ∈ (undirectedBranchingGreedoid G s).words)
    {e : G.edgeSet} {a b : V} (he : (e : Sym2 V) = s(a, b))
    (heK : e ∈ (undirectedBranchingGreedoid G s).flatKappa
      ((undirectedBranchingGreedoid G s).toFlat u hu)) :
    a ∈ ubgReached G s u.toFinset ∧ b ∈ ubgReached G s u.toFinset := by
  obtain ⟨w, hw, hF, hew⟩ := (LanguageGreedoid.mem_flatKappa_iff _).mp heK
  have hsub : ubgReached G s w.toFinset ⊆ ubgReached G s u.toFinset :=
    (ubg_toFlat_le_iff_reached_subset G s hw hu).mp (le_of_eq hF)
  have ha : a ∈ ubgReached G s w.toFinset := by
    rw [mem_ubgReached_iff]
    exact Or.inr ⟨e, List.mem_toFinset.mpr hew, by rw [he]; simp⟩
  have hb : b ∈ ubgReached G s w.toFinset := by
    rw [mem_ubgReached_iff]
    exact Or.inr ⟨e, List.mem_toFinset.mpr hew, by rw [he]; simp⟩
  exact ⟨hsub ha, hsub hb⟩

end UndirectedBranching

/-! ### Non-Degenerate 4-Vertex Witness (`fig2Graph`) -/

section Fig2Witness

/-- The 4-vertex connected graph formed by a triangle on `{1, 2, 3}` attached to root `0` via the
bridge edge `s(0, 1)`. -/
def fig2Graph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ 0 ∧ v ≠ 0))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hu, hv⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨hv, hu⟩)⟩
  loopless := ⟨fun u ⟨hne, _⟩ ↦ hne rfl⟩

theorem fig2Graph_adj_iff (u v : Fin 4) :
    fig2Graph.Adj u v ↔
      u ≠ v ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u ≠ 0 ∧ v ≠ 0)) := by
  rfl

instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (fig2Graph_adj_iff u v).symm

/-- Edge `a = s(0, 1)` of `fig2Graph`. -/
def fig2EdgeA : fig2Graph.edgeSet := ⟨s(0, 1), by decide⟩

/-- Edge `b = s(2, 3)` of `fig2Graph`. -/
def fig2EdgeB : fig2Graph.edgeSet := ⟨s(2, 3), by decide⟩

/-- Edge `c = s(1, 2)` of `fig2Graph`. -/
def fig2EdgeC : fig2Graph.edgeSet := ⟨s(1, 2), by decide⟩

/-- Edge `d = s(1, 3)` of `fig2Graph`. -/
def fig2EdgeD : fig2Graph.edgeSet := ⟨s(1, 3), by decide⟩

private lemma fig2Graph_reachable_from_zero (v : Fin 4) : fig2Graph.Reachable 0 v := by
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 4)) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))
  · exact (SimpleGraph.Adj.reachable (v := (1 : Fin 4)) (by decide)).trans
      (SimpleGraph.Adj.reachable (by decide))

/-- `fig2Graph` is connected. -/
theorem fig2Graph_connected : fig2Graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (fig2Graph_reachable_from_zero u).symm.trans (fig2Graph_reachable_from_zero v)

/-- The undirected branching greedoid on `fig2Graph` rooted at `0`. -/
def fig2Greedoid : LanguageGreedoid fig2Graph.edgeSet :=
  undirectedBranchingGreedoid fig2Graph 0

theorem fig2Greedoid_isNormal : fig2Greedoid.IsNormal :=
  undirectedBranchingGreedoid_isNormal_of_connected fig2Graph_connected 0

theorem fig2Greedoid_isInterval : fig2Greedoid.IsInterval :=
  undirectedBranchingGreedoid_isInterval fig2Graph 0

theorem fig2Greedoid_isLocalPoset : fig2Greedoid.IsLocalPoset :=
  undirectedBranchingGreedoid_isLocalPoset fig2Graph 0

theorem fig2Greedoid_isAlignedRep :
    IsAlignedRep fig2Greedoid (ubgCoverageRank fig2Graph 0) :=
  ubgCoverageRank_isAlignedRep fig2Graph 0

theorem fig2Greedoid_isOptimistic : IsOptimistic fig2Greedoid :=
  undirectedBranchingGreedoid_isOptimistic fig2Graph 0

private lemma fig2Edge_cases (e : fig2Graph.edgeSet) :
    e = fig2EdgeA ∨ e = fig2EdgeB ∨ e = fig2EdgeC ∨ e = fig2EdgeD := by
  rcases e with ⟨e0, he0⟩
  induction e0 using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    all_goals
      dsimp only at he0 ⊢
      first
      | (exfalso; revert he0; decide)
      | (left; apply Subtype.ext; simp [fig2EdgeA, Sym2.eq_swap]; done)
      | (right; left; apply Subtype.ext; simp [fig2EdgeB, Sym2.eq_swap]; done)
      | (right; right; left; apply Subtype.ext; simp [fig2EdgeC, Sym2.eq_swap]; done)
      | (right; right; right; apply Subtype.ext; simp [fig2EdgeD, Sym2.eq_swap])

private lemma fig2_mem_words_nil : ([] : List fig2Graph.edgeSet) ∈ fig2Greedoid.words :=
  ubgWord.nil

private lemma fig2_mem_words_a : [fig2EdgeA] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([] ++ [fig2EdgeA])
  exact ubgWord.append_singleton ubgWord.nil ⟨0, 1, rfl, by decide, by decide⟩

private lemma fig2_mem_words_ac : [fig2EdgeA, fig2EdgeC] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([fig2EdgeA] ++ [fig2EdgeC])
  refine ubgWord.append_singleton fig2_mem_words_a ⟨1, 2, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]
    exact Or.inr ⟨fig2EdgeA, by simp, by decide⟩
  · simp [mem_ubgReached_iff, fig2EdgeA]

private lemma fig2_mem_words_ad : [fig2EdgeA, fig2EdgeD] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([fig2EdgeA] ++ [fig2EdgeD])
  refine ubgWord.append_singleton fig2_mem_words_a ⟨1, 3, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]
    exact Or.inr ⟨fig2EdgeA, by simp, by decide⟩
  · simp [mem_ubgReached_iff, fig2EdgeA]

private lemma fig2_mem_words_acd : [fig2EdgeA, fig2EdgeC, fig2EdgeD] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([fig2EdgeA, fig2EdgeC] ++ [fig2EdgeD])
  refine ubgWord.append_singleton fig2_mem_words_ac ⟨1, 3, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]
    exact Or.inr ⟨fig2EdgeA, by simp, by decide⟩
  · simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeC]

private lemma fig2_mem_words_acb : [fig2EdgeA, fig2EdgeC, fig2EdgeB] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([fig2EdgeA, fig2EdgeC] ++ [fig2EdgeB])
  refine ubgWord.append_singleton fig2_mem_words_ac ⟨2, 3, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]
    exact Or.inr ⟨fig2EdgeC, by simp, by decide⟩
  · simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeC]

private lemma fig2_mem_words_adb : [fig2EdgeA, fig2EdgeD, fig2EdgeB] ∈ fig2Greedoid.words := by
  change ubgWord fig2Graph 0 ([fig2EdgeA, fig2EdgeD] ++ [fig2EdgeB])
  refine ubgWord.append_singleton fig2_mem_words_ad ⟨3, 2, Sym2.eq_swap, ?_, ?_⟩
  · rw [mem_ubgReached_iff]
    exact Or.inr ⟨fig2EdgeD, by simp, by decide⟩
  · simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeD]

private lemma fig2_reached_a : ubgReached fig2Graph 0 ([fig2EdgeA] : List _).toFinset = {0, 1} := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, fig2EdgeA]

private lemma fig2_reached_ac :
    ubgReached fig2Graph 0 ([fig2EdgeA, fig2EdgeC] : List _).toFinset = {0, 1, 2} := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeC]

private lemma fig2_reached_ad :
    ubgReached fig2Graph 0 ([fig2EdgeA, fig2EdgeD] : List _).toFinset = {0, 1, 3} := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeD]

private lemma fig2_reached_acd :
    ubgReached fig2Graph 0 ([fig2EdgeA, fig2EdgeC, fig2EdgeD] : List _).toFinset = Finset.univ := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeC, fig2EdgeD]

private lemma fig2_reached_acb :
    ubgReached fig2Graph 0 ([fig2EdgeA, fig2EdgeC, fig2EdgeB] : List _).toFinset = Finset.univ := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, fig2EdgeA, fig2EdgeC, fig2EdgeB]

private lemma fig2_first_eq_a {w : List fig2Graph.edgeSet} (hw : w ∈ fig2Greedoid.words)
    (hne : w ≠ []) : fig2EdgeA ∈ w := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @append_singleton u e hu hstep ih =>
    by_cases hu0 : u = []
    · subst hu0
      rcases hstep with ⟨a, b, he, ha, hb⟩
      simp only [List.toFinset_nil, ubgReached_empty, Finset.mem_singleton] at ha hb
      subst ha
      have he_eq : e = fig2EdgeA := by
        rcases fig2Edge_cases e with rfl | rfl | rfl | rfl
        · rfl
        · exfalso
          have h0 : (0 : Fin 4) ∈ (fig2EdgeB : Sym2 (Fin 4)) := by rw [he]; simp
          revert h0; decide
        · exfalso
          have h0 : (0 : Fin 4) ∈ (fig2EdgeC : Sym2 (Fin 4)) := by rw [he]; simp
          revert h0; decide
        · exfalso
          have h0 : (0 : Fin 4) ∈ (fig2EdgeD : Sym2 (Fin 4)) := by rw [he]; simp
          revert h0; decide
      subst he_eq
      simp
    · exact List.mem_append_left [e] (ih hu0)

private lemma fig2_reached_cases {w : List fig2Graph.edgeSet} (hw : w ∈ fig2Greedoid.words) :
    ubgReached fig2Graph 0 w.toFinset = {0} ∨
    ubgReached fig2Graph 0 w.toFinset = {0, 1} ∨
    ubgReached fig2Graph 0 w.toFinset = {0, 1, 2} ∨
    ubgReached fig2Graph 0 w.toFinset = {0, 1, 3} ∨
    ubgReached fig2Graph 0 w.toFinset = Finset.univ := by
  by_cases hw0 : w = []
  · subst hw0; left; simp
  · have ha : fig2EdgeA ∈ w := fig2_first_eq_a hw hw0
    have h0 : (0 : Fin 4) ∈ ubgReached fig2Graph 0 w.toFinset := root_mem_ubgReached _ _ _
    have h1 : (1 : Fin 4) ∈ ubgReached fig2Graph 0 w.toFinset := by
      rw [mem_ubgReached_iff]
      exact Or.inr ⟨fig2EdgeA, List.mem_toFinset.mpr ha, by decide⟩
    by_cases h2 : (2 : Fin 4) ∈ ubgReached fig2Graph 0 w.toFinset <;>
    by_cases h3 : (3 : Fin 4) ∈ ubgReached fig2Graph 0 w.toFinset
    · right; right; right; right
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    · right; right; left
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    · right; right; right; left
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]
    · right; left
      ext v; fin_cases v <;> simp [h0, h1, h2, h3]

private lemma fig2_flatKappa_nil :
    fig2Greedoid.flatKappa (fig2Greedoid.toFlat [] fig2_mem_words_nil) = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro heK
  rcases fig2Edge_cases e with rfl | rfl | rfl | rfl <;>
  · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_nil rfl heK
    simp at h

private lemma fig2_flatKappa_a :
    fig2Greedoid.flatKappa (fig2Greedoid.toFlat [fig2EdgeA] fig2_mem_words_a) = {fig2EdgeA} := by
  ext e
  simp only [Finset.mem_singleton]
  constructor
  · intro heK
    rcases fig2Edge_cases e with rfl | rfl | rfl | rfl
    · rfl
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_a rfl heK
      rw [fig2_reached_a] at h; simp at h
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_a rfl heK
      rw [fig2_reached_a] at h; simp at h
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_a rfl heK
      rw [fig2_reached_a] at h; simp at h
  · rintro rfl
    exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_a (by simp)

private lemma fig2_flatKappa_ac :
    fig2Greedoid.flatKappa (fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC] fig2_mem_words_ac) =
      {fig2EdgeA, fig2EdgeC} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro heK
    rcases fig2Edge_cases e with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_ac rfl heK
      rw [fig2_reached_ac] at h; simp at h
    · exact Or.inr rfl
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_ac rfl heK
      rw [fig2_reached_ac] at h; simp at h
  · rintro (rfl | rfl) <;>
      exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_ac (by simp)

private lemma fig2_flatKappa_ad :
    fig2Greedoid.flatKappa (fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeD] fig2_mem_words_ad) =
      {fig2EdgeA, fig2EdgeD} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro heK
    rcases fig2Edge_cases e with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_ad rfl heK
      rw [fig2_reached_ad] at h; simp at h
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa fig2Graph 0 fig2_mem_words_ad rfl heK
      rw [fig2_reached_ad] at h; simp at h
    · exact Or.inr rfl
  · rintro (rfl | rfl) <;>
      exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_ad (by simp)

private lemma fig2_toFlat_le_iff {u v : List fig2Graph.edgeSet}
    (hu : u ∈ fig2Greedoid.words) (hv : v ∈ fig2Greedoid.words) :
    fig2Greedoid.toFlat u hu ≤ fig2Greedoid.toFlat v hv ↔
      ubgReached fig2Graph 0 u.toFinset ⊆ ubgReached fig2Graph 0 v.toFinset :=
  ubg_toFlat_le_iff_reached_subset fig2Graph 0 hu hv

private lemma fig2_flatKappa_acd :
    fig2Greedoid.flatKappa
      (fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC, fig2EdgeD] fig2_mem_words_acd) =
      Finset.univ := by
  have heq : fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC, fig2EdgeB] fig2_mem_words_acb =
      fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC, fig2EdgeD] fig2_mem_words_acd := by
    apply le_antisymm
    · rw [fig2_toFlat_le_iff, fig2_reached_acb, fig2_reached_acd]
    · rw [fig2_toFlat_le_iff, fig2_reached_acd, fig2_reached_acb]
  ext e
  simp only [Finset.mem_univ, iff_true]
  rcases fig2Edge_cases e with rfl | rfl | rfl | rfl
  · exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_acd (by simp)
  · rw [← heq]
    exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_acb (by simp)
  · exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_acd (by simp)
  · exact fig2Greedoid.toFinset_subset_flatKappa fig2_mem_words_acd (by simp)

private lemma fig2_flat_cases (F : fig2Greedoid.Flat) :
    F = fig2Greedoid.toFlat [] fig2_mem_words_nil ∨
    F = fig2Greedoid.toFlat [fig2EdgeA] fig2_mem_words_a ∨
    F = fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC] fig2_mem_words_ac ∨
    F = fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeD] fig2_mem_words_ad ∨
    F = fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC, fig2EdgeD] fig2_mem_words_acd := by
  obtain ⟨w, hw, rfl⟩ := fig2Greedoid.exists_rep_toFlat F
  rcases fig2_reached_cases hw with h | h | h | h | h
  · left
    apply le_antisymm <;>
      rw [fig2_toFlat_le_iff, h, List.toFinset_nil, ubgReached_empty]
  · right; left
    apply le_antisymm <;> rw [fig2_toFlat_le_iff, h, fig2_reached_a]
  · right; right; left
    apply le_antisymm <;> rw [fig2_toFlat_le_iff, h, fig2_reached_ac]
  · right; right; right; left
    apply le_antisymm <;> rw [fig2_toFlat_le_iff, h, fig2_reached_ad]
  · right; right; right; right
    apply le_antisymm <;> rw [fig2_toFlat_le_iff, h, fig2_reached_acd]

/-- The flat supports of `fig2Greedoid` form a Moore family (closed under intersection). -/
theorem fig2Greedoid_flatSupportsClosedUnderInter :
    FlatSupportsClosedUnderInter fig2Greedoid := by
  rw [flatSupportsClosedUnderInter_def]
  intro F₁ F₂
  set F0 := fig2Greedoid.toFlat [] fig2_mem_words_nil
  set Fa := fig2Greedoid.toFlat [fig2EdgeA] fig2_mem_words_a
  set Fac := fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC] fig2_mem_words_ac
  set Fad := fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeD] fig2_mem_words_ad
  set Ftop := fig2Greedoid.toFlat [fig2EdgeA, fig2EdgeC, fig2EdgeD] fig2_mem_words_acd
  by_cases h10 : F₁ = F0
  · exact ⟨F0, by rw [h10, fig2_flatKappa_nil, Finset.empty_inter]⟩
  by_cases h20 : F₂ = F0
  · exact ⟨F0, by rw [h20, fig2_flatKappa_nil, Finset.inter_empty]⟩
  by_cases h1t : F₁ = Ftop
  · exact ⟨F₂, by rw [h1t, fig2_flatKappa_acd, Finset.univ_inter]⟩
  by_cases h2t : F₂ = Ftop
  · exact ⟨F₁, by rw [h2t, fig2_flatKappa_acd, Finset.inter_univ]⟩
  by_cases heq : F₁ = F₂
  · exact ⟨F₁, by rw [heq, Finset.inter_self]⟩
  have h1 : F₁ = Fa ∨ F₁ = Fac ∨ F₁ = Fad := by
    rcases fig2_flat_cases F₁ with h | h | h | h | h
    · exact (h10 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (h1t h).elim
  have h2 : F₂ = Fa ∨ F₂ = Fac ∨ F₂ = Fad := by
    rcases fig2_flat_cases F₂ with h | h | h | h | h
    · exact (h20 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact (h2t h).elim
  refine ⟨Fa, ?_⟩
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  all_goals try exact (heq rfl).elim
  all_goals
    rw [fig2_flatKappa_a]
    try rw [fig2_flatKappa_ac]
    try rw [fig2_flatKappa_ad]
    ext e
    rcases fig2Edge_cases e with rfl | rfl | rfl | rfl <;> decide

/-- `fig2Greedoid` is a strong polymatroid greedoid. -/
theorem fig2Greedoid_isStrongPolymatroidGreedoid :
    IsStrongPolymatroidGreedoid fig2Greedoid :=
  (isStrongPolymatroidGreedoid_iff fig2Greedoid_isNormal).mpr
    ⟨fig2Greedoid_isInterval, fig2Greedoid_isOptimistic,
      fig2Greedoid_flatSupportsClosedUnderInter⟩

private lemma fig2_length_le_three {w : List fig2Graph.edgeSet} (hw : w ∈ fig2Greedoid.words) :
    w.length ≤ 3 := by
  have hcard : (ubgReached fig2Graph 0 w.toFinset).card ≤ Fintype.card (Fin 4) :=
    Finset.card_le_univ _
  rw [ubgWord_card_reached hw, Fintype.card_fin] at hcard
  omega

private lemma fig2_isBasic_length {v : List fig2Graph.edgeSet} (hv : fig2Greedoid.IsBasic v) :
    v.length = 3 := by
  have hle : v.length ≤ 3 := fig2_length_le_three hv.mem
  have hge : ([fig2EdgeA, fig2EdgeC, fig2EdgeD] : List _).length ≤ v.length :=
    (fig2Greedoid.isBasic_iff.mp hv).2 _ fig2_mem_words_acd
  simp at hge
  omega

/-- `fig2Greedoid` satisfies the Korte–Lovász strong exchange property. -/
theorem fig2Greedoid_hasStrongExchange : HasStrongExchange fig2Greedoid := by
  rw [hasStrongExchange_def]
  intro u v hu hv huv x hxv hxu
  have hv_len : v.length = 3 := fig2_isBasic_length hv
  have hv_ne : v ≠ [] := by intro h; simp [h] at hv_len
  have ha_v : fig2EdgeA ∈ v.toFinset := List.mem_toFinset.mpr (fig2_first_eq_a hv.mem hv_ne)
  have hx_ne_a : x ≠ fig2EdgeA := fun h ↦ hxv (h ▸ ha_v)
  have hux_mem : u ++ [x] ∈ fig2Greedoid.words := (fig2Greedoid.mem_cont_iff).mp hxu
  have hu_ne : u ≠ [] := by
    intro h
    subst h
    have ha_x : fig2EdgeA ∈ [x] := fig2_first_eq_a hux_mem (by simp)
    simp only [List.mem_singleton] at ha_x
    exact hx_ne_a ha_x.symm
  have hux_len : (u ++ [x]).length ≤ 3 := fig2_length_le_three hux_mem
  simp only [List.length_append, List.length_singleton] at hux_len
  have hu_card : u.toFinset.card = u.length := (fig2Greedoid.length_eq_card_toFinset hu).symm
  have hv_card : v.toFinset.card = 3 := by
    rw [← fig2Greedoid.length_eq_card_toFinset hv.mem, hv_len]
  have hlen_u : u.length = 1 ∨ u.length = 2 := by
    have hpos : 0 < u.length := List.length_pos_iff.mpr hu_ne
    omega
  rcases hlen_u with hu1 | hu2
  · have ha_u : fig2EdgeA ∈ u.toFinset := List.mem_toFinset.mpr (fig2_first_eq_a hu hu_ne)
    have hu_eq : u.toFinset = {fig2EdgeA} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ha_u)
        (by simp [hu_card, hu1])).symm
    have hreach_u : ubgReached fig2Graph 0 u.toFinset = {0, 1} := by
      rw [hu_eq]
      exact fig2_reached_a
    have hx_cd : x = fig2EdgeC ∨ x = fig2EdgeD := by
      have hstep := ((ubgWord_append_singleton_iff fig2Graph 0 u x).mp hux_mem).2
      rcases hstep with ⟨a, b, hx_eq, ha_r, hb_r⟩
      rw [hreach_u] at ha_r hb_r
      rcases fig2Edge_cases x with rfl | rfl | rfl | rfl
      · exact (hx_ne_a rfl).elim
      · exfalso
        have hmem : a ∈ (fig2EdgeB : Sym2 (Fin 4)) := by rw [hx_eq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_r
        rcases ha_r with rfl | rfl <;> (revert hmem; decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hab_ne : fig2EdgeA ≠ fig2EdgeB := by decide
    have hac_ne : fig2EdgeA ≠ fig2EdgeC := by decide
    have had_ne : fig2EdgeA ≠ fig2EdgeD := by decide
    have hbc_ne : fig2EdgeB ≠ fig2EdgeC := by decide
    have hbd_ne : fig2EdgeB ≠ fig2EdgeD := by decide
    have hcd_ne : fig2EdgeC ≠ fig2EdgeD := by decide
    have hv_eq : ∀ z : fig2Graph.edgeSet, z ≠ x → z ∈ v.toFinset := by
      have hcard_er : (Finset.univ.erase x : Finset fig2Graph.edgeSet).card = 3 := by
        have htot : (Finset.univ : Finset fig2Graph.edgeSet).card = 4 := by
          have huniv : (Finset.univ : Finset fig2Graph.edgeSet) =
              {fig2EdgeA, fig2EdgeB, fig2EdgeC, fig2EdgeD} := by
            ext e; simp [fig2Edge_cases e]
          rw [huniv]
          simp [hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne]
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), htot]
      have hsub_er : v.toFinset ⊆ Finset.univ.erase x := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun hzx ↦ hxv (hzx ▸ hz), Finset.mem_univ z⟩
      have heq_er : v.toFinset = Finset.univ.erase x :=
        Finset.eq_of_subset_of_card_le hsub_er (by omega)
      intro z hzx
      rw [heq_er]
      exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩
    rcases hx_cd with rfl | rfl
    · refine ⟨fig2EdgeD, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff, hu_eq, Finset.mem_singleton]
        exact ⟨hv_eq fig2EdgeD hcd_ne.symm, had_ne.symm⟩
      · rw [fig2Greedoid.mem_cont_iff]
        change u ++ [fig2EdgeD] ∈ (undirectedBranchingGreedoid fig2Graph 0).words
        rw [mem_undirectedBranchingGreedoid_words, ubgWord_append_singleton_iff]
        refine ⟨hu, 1, 3, rfl, ?_, ?_⟩ <;> rw [hreach_u] <;> decide
      · rw [fig2Greedoid.mem_feasibleSupports_iff]
        refine ⟨[fig2EdgeA, fig2EdgeC, fig2EdgeB], fig2_mem_words_acb, ?_⟩
        ext e
        rcases fig2Edge_cases e with rfl | rfl | rfl | rfl <;>
          simp [hv_eq, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
            hcd_ne.symm, hbc_ne.symm, hac_ne.symm, had_ne.symm, hbd_ne.symm, hxv]
    · refine ⟨fig2EdgeC, ?_, ?_, ?_⟩
      · rw [Finset.mem_sdiff, hu_eq, Finset.mem_singleton]
        exact ⟨hv_eq fig2EdgeC hcd_ne, hac_ne.symm⟩
      · rw [fig2Greedoid.mem_cont_iff]
        change u ++ [fig2EdgeC] ∈ (undirectedBranchingGreedoid fig2Graph 0).words
        rw [mem_undirectedBranchingGreedoid_words, ubgWord_append_singleton_iff]
        refine ⟨hu, 1, 2, rfl, ?_, ?_⟩ <;> rw [hreach_u] <;> decide
      · rw [fig2Greedoid.mem_feasibleSupports_iff]
        refine ⟨[fig2EdgeA, fig2EdgeD, fig2EdgeB], fig2_mem_words_adb, ?_⟩
        ext e
        rcases fig2Edge_cases e with rfl | rfl | rfl | rfl <;>
          simp [hv_eq, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
            hcd_ne.symm, hbc_ne.symm, hac_ne.symm, had_ne.symm, hbd_ne.symm, hxv]
  · obtain ⟨y, hyv, hyu, huy⟩ := fig2Greedoid.exchange_notMem hv.mem hu (by omega)
    have hdiff_card : (v.toFinset \ u.toFinset).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr huv, hv_card, hu_card, hu2]
    have hdiff_eq : v.toFinset \ u.toFinset = {y} :=
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr hyv, fun h ↦ hyu (List.mem_toFinset.mp h)⟩))
        (by rw [hdiff_card, Finset.card_singleton])).symm
    have herase : v.toFinset.erase y = u.toFinset := by
      ext z
      constructor
      · intro hz
        rcases Finset.mem_erase.mp hz with ⟨hzy, hzv⟩
        by_contra hzu
        have hz_diff : z ∈ v.toFinset \ u.toFinset := Finset.mem_sdiff.mpr ⟨hzv, hzu⟩
        rw [hdiff_eq, Finset.mem_singleton] at hz_diff
        exact hzy hz_diff
      · intro hzu
        refine Finset.mem_erase.mpr ⟨?_, huv hzu⟩
        intro hzy
        exact hyu (List.mem_toFinset.mp (hzy ▸ hzu))
    refine ⟨y, by rw [hdiff_eq]; simp, (fig2Greedoid.mem_cont_iff).mpr huy, ?_⟩
    rw [herase]
    refine fig2Greedoid.mem_feasibleSupports_iff.mpr ⟨u ++ [x], hux_mem, ?_⟩
    ext z; simp

/-- `fig2Greedoid` is greedy-optimal for all linear weight functions. -/
theorem fig2Greedoid_greedyOptimal : GreedyOptimal fig2Greedoid :=
  (greedyOptimal_iff_hasStrongExchange fig2Greedoid).mpr fig2Greedoid_hasStrongExchange

end Fig2Witness

/-! ### 5-Cycle Counterexample (`cycle5Graph`, `cycle5Greedoid`) -/

section Cycle5Counterexample

/-- The 5-cycle graph on `Fin 5` with root `0` and edges `s(i, i + 1 mod 5)`. -/
def cycle5Graph : SimpleGraph (Fin 5) where
  Adj u v := (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

theorem cycle5Graph_adj_iff (u v : Fin 5) :
    cycle5Graph.Adj u v ↔ (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val := by
  rfl

instance instDecidableRelCycle5GraphAdj : DecidableRel cycle5Graph.Adj :=
  fun u v ↦ decidable_of_iff _ (cycle5Graph_adj_iff u v).symm

/-- Edge `s(0, 1)` of `cycle5Graph`. -/
def cycle5Edge0 : cycle5Graph.edgeSet := ⟨s(0, 1), by decide⟩

/-- Edge `s(1, 2)` of `cycle5Graph`. -/
def cycle5Edge1 : cycle5Graph.edgeSet := ⟨s(1, 2), by decide⟩

/-- Edge `s(2, 3)` of `cycle5Graph`. -/
def cycle5Edge2 : cycle5Graph.edgeSet := ⟨s(2, 3), by decide⟩

/-- Edge `s(3, 4)` of `cycle5Graph`. -/
def cycle5Edge3 : cycle5Graph.edgeSet := ⟨s(3, 4), by decide⟩

/-- Edge `s(4, 0)` of `cycle5Graph`. -/
def cycle5Edge4 : cycle5Graph.edgeSet := ⟨s(4, 0), by decide⟩

private lemma cycle5Graph_reachable_from_zero (v : Fin 5) : cycle5Graph.Reachable 0 v := by
  have h01 : cycle5Graph.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h12 : cycle5Graph.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
  have h23 : cycle5Graph.Reachable 2 3 := SimpleGraph.Adj.reachable (by decide)
  have h04 : cycle5Graph.Reachable 0 4 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact h04

/-- `cycle5Graph` is connected. -/
theorem cycle5Graph_connected : cycle5Graph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    (cycle5Graph_reachable_from_zero u).symm.trans (cycle5Graph_reachable_from_zero v)

/-- The undirected branching greedoid on `cycle5Graph` rooted at `0`. -/
def cycle5Greedoid : LanguageGreedoid cycle5Graph.edgeSet :=
  undirectedBranchingGreedoid cycle5Graph 0

theorem cycle5Greedoid_isNormal : cycle5Greedoid.IsNormal :=
  undirectedBranchingGreedoid_isNormal_of_connected cycle5Graph_connected 0

theorem cycle5Greedoid_isInterval : cycle5Greedoid.IsInterval :=
  undirectedBranchingGreedoid_isInterval cycle5Graph 0

theorem cycle5Greedoid_isLocalPoset : cycle5Greedoid.IsLocalPoset :=
  undirectedBranchingGreedoid_isLocalPoset cycle5Graph 0

theorem cycle5Greedoid_isAlignedRep :
    IsAlignedRep cycle5Greedoid (ubgCoverageRank cycle5Graph 0) :=
  ubgCoverageRank_isAlignedRep cycle5Graph 0

theorem cycle5Greedoid_isOptimistic : IsOptimistic cycle5Greedoid :=
  undirectedBranchingGreedoid_isOptimistic cycle5Graph 0

private lemma cycle5Edge_cases (e : cycle5Graph.edgeSet) :
    e = cycle5Edge0 ∨ e = cycle5Edge1 ∨ e = cycle5Edge2 ∨ e = cycle5Edge3 ∨ e = cycle5Edge4 := by
  rcases e with ⟨e0, he0⟩
  induction e0 using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v
    all_goals
      dsimp only at he0 ⊢
      first
      | (exfalso; revert he0; decide)
      | (left; apply Subtype.ext; simp [cycle5Edge0, Sym2.eq_swap]; done)
      | (right; left; apply Subtype.ext; simp [cycle5Edge1, Sym2.eq_swap]; done)
      | (right; right; left; apply Subtype.ext; simp [cycle5Edge2, Sym2.eq_swap]; done)
      | (right; right; right; left; apply Subtype.ext; simp [cycle5Edge3, Sym2.eq_swap]; done)
      | (right; right; right; right; apply Subtype.ext; simp [cycle5Edge4, Sym2.eq_swap])

private lemma cycle5_mem_w1 :
    [cycle5Edge0, cycle5Edge1, cycle5Edge2] ∈ cycle5Greedoid.words := by
  have h0 : [cycle5Edge0] ∈ cycle5Greedoid.words := by
    change ubgWord cycle5Graph 0 ([] ++ [cycle5Edge0])
    exact ubgWord.append_singleton ubgWord.nil ⟨0, 1, rfl, by decide, by decide⟩
  have h01 : [cycle5Edge0, cycle5Edge1] ∈ cycle5Greedoid.words := by
    change ubgWord cycle5Graph 0 ([cycle5Edge0] ++ [cycle5Edge1])
    refine ubgWord.append_singleton h0 ⟨1, 2, rfl, ?_, ?_⟩
    · rw [mem_ubgReached_iff]; exact Or.inr ⟨cycle5Edge0, by simp, by decide⟩
    · simp [mem_ubgReached_iff, cycle5Edge0]
  change ubgWord cycle5Graph 0 ([cycle5Edge0, cycle5Edge1] ++ [cycle5Edge2])
  refine ubgWord.append_singleton h01 ⟨2, 3, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]; exact Or.inr ⟨cycle5Edge1, by simp, by decide⟩
  · simp [mem_ubgReached_iff, cycle5Edge0, cycle5Edge1]

private lemma cycle5_mem_w1_ext :
    [cycle5Edge0, cycle5Edge1, cycle5Edge2, cycle5Edge3] ∈ cycle5Greedoid.words := by
  change ubgWord cycle5Graph 0 ([cycle5Edge0, cycle5Edge1, cycle5Edge2] ++ [cycle5Edge3])
  refine ubgWord.append_singleton cycle5_mem_w1 ⟨3, 4, rfl, ?_, ?_⟩
  · rw [mem_ubgReached_iff]; exact Or.inr ⟨cycle5Edge2, by simp, by decide⟩
  · simp [mem_ubgReached_iff, cycle5Edge0, cycle5Edge1, cycle5Edge2]

private lemma cycle5_mem_w2 :
    [cycle5Edge4, cycle5Edge3, cycle5Edge2] ∈ cycle5Greedoid.words := by
  have h4 : [cycle5Edge4] ∈ cycle5Greedoid.words := by
    change ubgWord cycle5Graph 0 ([] ++ [cycle5Edge4])
    exact ubgWord.append_singleton ubgWord.nil ⟨0, 4, Sym2.eq_swap, by decide, by decide⟩
  have h43 : [cycle5Edge4, cycle5Edge3] ∈ cycle5Greedoid.words := by
    change ubgWord cycle5Graph 0 ([cycle5Edge4] ++ [cycle5Edge3])
    refine ubgWord.append_singleton h4 ⟨4, 3, Sym2.eq_swap, ?_, ?_⟩
    · rw [mem_ubgReached_iff]; exact Or.inr ⟨cycle5Edge4, by simp, by decide⟩
    · simp [mem_ubgReached_iff, cycle5Edge4]
  change ubgWord cycle5Graph 0 ([cycle5Edge4, cycle5Edge3] ++ [cycle5Edge2])
  refine ubgWord.append_singleton h43 ⟨3, 2, Sym2.eq_swap, ?_, ?_⟩
  · rw [mem_ubgReached_iff]; exact Or.inr ⟨cycle5Edge3, by simp, by decide⟩
  · simp [mem_ubgReached_iff, cycle5Edge4, cycle5Edge3]

private lemma cycle5_reached_w1 :
    ubgReached cycle5Graph 0 ([cycle5Edge0, cycle5Edge1, cycle5Edge2] : List _).toFinset =
      {0, 1, 2, 3} := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, cycle5Edge0, cycle5Edge1, cycle5Edge2]

private lemma cycle5_reached_w2 :
    ubgReached cycle5Graph 0 ([cycle5Edge4, cycle5Edge3, cycle5Edge2] : List _).toFinset =
      {0, 2, 3, 4} := by
  ext v; fin_cases v <;> simp [mem_ubgReached_iff, cycle5Edge4, cycle5Edge3, cycle5Edge2]

private lemma cycle5_first_edge_in_zero_nbrs {w : List cycle5Graph.edgeSet}
    (hw : w ∈ cycle5Greedoid.words) (hne : w ≠ []) :
    (1 : Fin 5) ∈ ubgReached cycle5Graph 0 w.toFinset ∨
    (4 : Fin 5) ∈ ubgReached cycle5Graph 0 w.toFinset := by
  induction hw with
  | nil => exact (hne rfl).elim
  | @append_singleton u e hu hstep ih =>
    have hsub : ubgReached cycle5Graph 0 u.toFinset ⊆
        ubgReached cycle5Graph 0 (u ++ [e]).toFinset := by
      apply ubgReached_mono
      intro z hz; simp [hz]
    by_cases hu0 : u = []
    · subst hu0
      rcases hstep with ⟨a, b, he, ha, _⟩
      simp only [List.toFinset_nil, ubgReached_empty, Finset.mem_singleton] at ha
      subst ha
      rcases cycle5Edge_cases e with rfl | rfl | rfl | rfl | rfl
      · left
        rw [mem_ubgReached_iff]
        exact Or.inr ⟨cycle5Edge0, by simp, by decide⟩
      · exfalso
        have h0 : (0 : Fin 5) ∈ (cycle5Edge1 : Sym2 (Fin 5)) := by rw [he]; simp
        revert h0; decide
      · exfalso
        have h0 : (0 : Fin 5) ∈ (cycle5Edge2 : Sym2 (Fin 5)) := by rw [he]; simp
        revert h0; decide
      · exfalso
        have h0 : (0 : Fin 5) ∈ (cycle5Edge3 : Sym2 (Fin 5)) := by rw [he]; simp
        revert h0; decide
      · right
        rw [mem_ubgReached_iff]
        exact Or.inr ⟨cycle5Edge4, by simp, by decide⟩
    · rcases ih hu0 with h1 | h4
      · exact Or.inl (hsub h1)
      · exact Or.inr (hsub h4)

private lemma cycle5_flatKappa_w1 :
    cycle5Greedoid.flatKappa
      (cycle5Greedoid.toFlat [cycle5Edge0, cycle5Edge1, cycle5Edge2] cycle5_mem_w1) =
      {cycle5Edge0, cycle5Edge1, cycle5Edge2} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro heK
    rcases cycle5Edge_cases e with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 cycle5_mem_w1 rfl heK
      rw [cycle5_reached_w1] at h; simp at h
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 cycle5_mem_w1 rfl heK
      rw [cycle5_reached_w1] at h; simp at h
  · rintro (rfl | rfl | rfl) <;>
      exact cycle5Greedoid.toFinset_subset_flatKappa cycle5_mem_w1 (by simp)

private lemma cycle5_flatKappa_w2 :
    cycle5Greedoid.flatKappa
      (cycle5Greedoid.toFlat [cycle5Edge4, cycle5Edge3, cycle5Edge2] cycle5_mem_w2) =
      {cycle5Edge4, cycle5Edge3, cycle5Edge2} := by
  ext e
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro heK
    rcases cycle5Edge_cases e with rfl | rfl | rfl | rfl | rfl
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 cycle5_mem_w2 rfl heK
      rw [cycle5_reached_w2] at h; simp at h
    · have h := ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 cycle5_mem_w2 rfl heK
      rw [cycle5_reached_w2] at h; simp at h
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl) <;>
      exact cycle5Greedoid.toFinset_subset_flatKappa cycle5_mem_w2 (by simp)

private lemma cycle5_flatRank_ge_three_of_mem_e2 {F : cycle5Greedoid.Flat}
    (he2 : cycle5Edge2 ∈ cycle5Greedoid.flatKappa F) :
    3 ≤ cycle5Greedoid.flatRank F := by
  obtain ⟨u, hu, rfl⟩ := cycle5Greedoid.exists_rep_toFlat F
  have ⟨h2, h3⟩ := ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 hu rfl he2
  have h0 : (0 : Fin 5) ∈ ubgReached cycle5Graph 0 u.toFinset := root_mem_ubgReached _ _ _
  have hu_ne : u ≠ [] := by
    intro h
    subst h
    simp at h2
  have h14 := cycle5_first_edge_in_zero_nbrs hu hu_ne
  have hcard : 4 ≤ (ubgReached cycle5Graph 0 u.toFinset).card := by
    rcases h14 with h1 | h4
    · have hsub : ({0, 1, 2, 3} : Finset (Fin 5)) ⊆ ubgReached cycle5Graph 0 u.toFinset := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      exact le_trans (by decide : 4 ≤ ({0, 1, 2, 3} : Finset (Fin 5)).card)
        (Finset.card_le_card hsub)
    · have hsub : ({0, 2, 3, 4} : Finset (Fin 5)) ⊆ ubgReached cycle5Graph 0 u.toFinset := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      exact le_trans (by decide : 4 ≤ ({0, 2, 3, 4} : Finset (Fin 5)).card)
        (Finset.card_le_card hsub)
  rw [ubgWord_card_reached hu] at hcard
  rw [LanguageGreedoid.flatRank_toFlat]
  omega

/-- The flat supports of `cycle5Greedoid` are not closed under intersection. -/
theorem cycle5Greedoid_not_flatSupportsClosedUnderInter :
    ¬ FlatSupportsClosedUnderInter cycle5Greedoid := by
  rw [flatSupportsClosedUnderInter_iff_flatKappa_flatInf cycle5Greedoid_isInterval]
  intro hclosed
  set F₁ := cycle5Greedoid.toFlat [cycle5Edge0, cycle5Edge1, cycle5Edge2] cycle5_mem_w1
  set F₂ := cycle5Greedoid.toFlat [cycle5Edge4, cycle5Edge3, cycle5Edge2] cycle5_mem_w2
  set M := cycle5Greedoid_isInterval.flatInf F₁ F₂
  have hM_eq : cycle5Greedoid.flatKappa M =
      cycle5Greedoid.flatKappa F₁ ∩ cycle5Greedoid.flatKappa F₂ := hclosed F₁ F₂
  have he2_in : cycle5Edge2 ∈ cycle5Greedoid.flatKappa M := by
    rw [hM_eq, cycle5_flatKappa_w1, cycle5_flatKappa_w2]
    simp
  obtain ⟨u, hu, huM⟩ := cycle5Greedoid.exists_rep_toFlat M
  have hM_le1 : cycle5Greedoid.toFlat u hu ≤ F₁ := by
    rw [huM, cycle5Greedoid_isInterval.flat_le_iff_flatKappa_subset, hM_eq]
    exact Finset.inter_subset_left
  have hM_le2 : cycle5Greedoid.toFlat u hu ≤ F₂ := by
    rw [huM, cycle5Greedoid_isInterval.flat_le_iff_flatKappa_subset, hM_eq]
    exact Finset.inter_subset_right
  have hsub1 : ubgReached cycle5Graph 0 u.toFinset ⊆ {0, 1, 2, 3} := by
    rw [← cycle5_reached_w1]
    exact (ubg_toFlat_le_iff_reached_subset cycle5Graph 0 hu cycle5_mem_w1).mp hM_le1
  have hsub2 : ubgReached cycle5Graph 0 u.toFinset ⊆ {0, 2, 3, 4} := by
    rw [← cycle5_reached_w2]
    exact (ubg_toFlat_le_iff_reached_subset cycle5Graph 0 hu cycle5_mem_w2).mp hM_le2
  have hu_nil : u = [] := by
    by_contra hne
    rcases cycle5_first_edge_in_zero_nbrs hu hne with h1 | h4
    · have := hsub2 h1; simp at this
    · have := hsub1 h4; simp at this
  have h2_in : (2 : Fin 5) ∈ ubgReached cycle5Graph 0 u.toFinset :=
    (ubg_endpoints_mem_reached_of_mem_flatKappa cycle5Graph 0 hu rfl (huM ▸ he2_in)).1
  subst hu_nil
  simp at h2_in

/-- `cycle5Greedoid` is not a strong polymatroid greedoid. -/
theorem cycle5Greedoid_not_isStrong : ¬ IsStrongPolymatroidGreedoid cycle5Greedoid := by
  rw [isStrongPolymatroidGreedoid_iff cycle5Greedoid_isNormal]
  rintro ⟨_, _, hM⟩
  exact cycle5Greedoid_not_flatSupportsClosedUnderInter hM

/-- On `cycle5Greedoid`, the candidate greatest representation `ρ^∨` fails submodularity:
`ρ^∨(κ(F₁)) + ρ^∨(κ(F₂)) = 3 + 3 < 4 + 3 = ρ^∨(κ(F₁) ∪ κ(F₂)) + ρ^∨(κ(F₁) ∩ κ(F₂))`. -/
theorem cycle5Greedoid_greatestRep_not_submodular :
    ¬ IsPolymatroidFn (greatestRep cycle5Greedoid) := by
  intro hρ
  set F₁ := cycle5Greedoid.toFlat [cycle5Edge0, cycle5Edge1, cycle5Edge2] cycle5_mem_w1
  set F₂ := cycle5Greedoid.toFlat [cycle5Edge4, cycle5Edge3, cycle5Edge2] cycle5_mem_w2
  have h1_le : greatestRepNat cycle5Greedoid (cycle5Greedoid.flatKappa F₁) ≤ 3 := by
    have := greatestRepNat_le cycle5Greedoid (F := F₁) Finset.Subset.rfl
    simpa [F₁, LanguageGreedoid.flatRank_toFlat] using this
  have h2_le : greatestRepNat cycle5Greedoid (cycle5Greedoid.flatKappa F₂) ≤ 3 := by
    have := greatestRepNat_le cycle5Greedoid (F := F₂) Finset.Subset.rfl
    simpa [F₂, LanguageGreedoid.flatRank_toFlat] using this
  have hunion_ge :
      4 ≤ greatestRepNat cycle5Greedoid
        (cycle5Greedoid.flatKappa F₁ ∪ cycle5Greedoid.flatKappa F₂) := by
    obtain ⟨F, hsub, hrank⟩ :=
      exists_flat_eq_greatestRepNat cycle5Greedoid cycle5Greedoid_isNormal
        (cycle5Greedoid.flatKappa F₁ ∪ cycle5Greedoid.flatKappa F₂)
    rw [← hrank]
    have hw_sub : ([cycle5Edge0, cycle5Edge1, cycle5Edge2, cycle5Edge3] : List _).toFinset ⊆
        cycle5Greedoid.flatKappa F := by
      intro e he
      apply hsub
      rw [cycle5_flatKappa_w1, cycle5_flatKappa_w2]
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
        Finset.notMem_empty, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp
    have hle := cycle5Greedoid_isInterval.toFlat_le_of_support_subset_flatKappa
      cycle5_mem_w1_ext hw_sub
    have hr := cycle5Greedoid.flatRank_mono hle
    simpa [LanguageGreedoid.flatRank_toFlat] using hr
  have hinter_ge :
      3 ≤ greatestRepNat cycle5Greedoid
        (cycle5Greedoid.flatKappa F₁ ∩ cycle5Greedoid.flatKappa F₂) := by
    obtain ⟨F, hsub, hrank⟩ :=
      exists_flat_eq_greatestRepNat cycle5Greedoid cycle5Greedoid_isNormal
        (cycle5Greedoid.flatKappa F₁ ∩ cycle5Greedoid.flatKappa F₂)
    rw [← hrank]
    have he2 : cycle5Edge2 ∈ cycle5Greedoid.flatKappa F := by
      apply hsub
      rw [cycle5_flatKappa_w1, cycle5_flatKappa_w2]
      simp
    exact cycle5_flatRank_ge_three_of_mem_e2 he2
  have hsubmod := (TauCeti.isSubmodular_def _).mp hρ.submodular
    (cycle5Greedoid.flatKappa F₁) (cycle5Greedoid.flatKappa F₂)
  simp only [greatestRep_def] at hsubmod
  have h1_r : (greatestRepNat cycle5Greedoid (cycle5Greedoid.flatKappa F₁) : ℝ) ≤ 3 := by
    exact_mod_cast h1_le
  have h2_r : (greatestRepNat cycle5Greedoid (cycle5Greedoid.flatKappa F₂) : ℝ) ≤ 3 := by
    exact_mod_cast h2_le
  have hu_r :
      (4 : ℝ) ≤
        (greatestRepNat cycle5Greedoid
          (cycle5Greedoid.flatKappa F₁ ∪ cycle5Greedoid.flatKappa F₂) : ℝ) := by
    exact_mod_cast hunion_ge
  have hi_r :
      (3 : ℝ) ≤
        (greatestRepNat cycle5Greedoid
          (cycle5Greedoid.flatKappa F₁ ∩ cycle5Greedoid.flatKappa F₂) : ℝ) := by
    exact_mod_cast hinter_ge
  linarith

end Cycle5Counterexample

/-! ### Raw Span-Fixed Poset and Case-1 Counterexample to Literal Main Result 3 (4) -/

section RawSpanFixedCounterexample

variable {α : Type*} [DecidableEq α]

/-- The subposet of `(Finset α, ⊆)` consisting of subsets fixed by the raw span map
`σ_ρ(X) = {y | ρ(insert y X) = ρ(X)}`, without assuming `ρ` is submodular. -/
abbrev RawSpanFixed [Fintype α] (ρ : Finset α → ℝ) : Type _ :=
  {X : Finset α // polymatroidSpanFn ρ X = X}

private lemma greatestRep_mono [Fintype α] {G : LanguageGreedoid α} (hN : G.IsNormal) :
    Monotone (greatestRep G) := by
  intro X Y hXY
  obtain ⟨F, hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN Y
  have hle : greatestRepNat G X ≤ greatestRepNat G Y := by
    rw [← hrank]
    exact greatestRepNat_le G (hXY.trans hsub)
  simp only [greatestRep_def]
  exact_mod_cast hle

private lemma polymatroidSpanFn_greatestRep_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) (F : G.Flat) :
    polymatroidSpanFn (greatestRep G) (G.flatKappa F) = G.flatKappa F := by
  have hval : greatestRepNat G (G.flatKappa F) = G.flatRank F := by
    apply le_antisymm
    · exact greatestRepNat_le G Finset.Subset.rfl
    · obtain ⟨F', hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (G.flatKappa F)
      rw [← hrank]
      exact G.flatRank_mono ((hI.flat_le_iff_flatKappa_subset).mpr hsub)
  ext y
  rw [mem_polymatroidSpanFn_iff]
  constructor
  · intro heq
    have hnat : greatestRepNat G (insert y (G.flatKappa F)) = G.flatRank F := by
      rw [greatestRep_def, greatestRep_def, hval] at heq
      exact_mod_cast heq
    obtain ⟨F', hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (insert y (G.flatKappa F))
    have hF_le : F ≤ F' :=
      (hI.flat_le_iff_flatKappa_subset).mpr ((Finset.subset_insert y _).trans hsub)
    have hF_eq : F = F' := by
      by_contra hne
      have hlt := G.flatRank_strictMono (lt_of_le_of_ne hF_le hne)
      omega
    rw [hF_eq]
    exact hsub (Finset.mem_insert_self y _)
  · intro hy
    rw [Finset.insert_eq_of_mem hy]

private lemma exists_flatKappa_eq_of_mem_rawSpanFixed_greatestRep [Fintype α]
    {G : LanguageGreedoid α} (hN : G.IsNormal) (X : RawSpanFixed (greatestRep G)) :
    ∃ F : G.Flat, (X : Finset α) = G.flatKappa F := by
  obtain ⟨F, hsub, hrank⟩ := exists_flat_eq_greatestRepNat G hN (X : Finset α)
  refine ⟨F, Finset.Subset.antisymm hsub ?_⟩
  intro y hy
  have hins_sub : insert y (X : Finset α) ⊆ G.flatKappa F := Finset.insert_subset hy hsub
  have hle1 : greatestRepNat G (insert y (X : Finset α)) ≤ greatestRepNat G (X : Finset α) := by
    rw [← hrank]
    exact greatestRepNat_le G hins_sub
  have hle2 : greatestRep G (X : Finset α) ≤ greatestRep G (insert y (X : Finset α)) :=
    greatestRep_mono hN (Finset.subset_insert y _)
  have heq : greatestRep G (insert y (X : Finset α)) = greatestRep G (X : Finset α) := by
    have hle1' : greatestRep G (insert y (X : Finset α)) ≤ greatestRep G (X : Finset α) := by
      simp only [greatestRep_def]
      exact_mod_cast hle1
    exact le_antisymm hle1' hle2
  have hmem : y ∈ polymatroidSpanFn (greatestRep G) (X : Finset α) :=
    (mem_polymatroidSpanFn_iff (greatestRep G) (X : Finset α) y).mpr heq
  rwa [X.2] at hmem

/-- For every normal interval greedoid `G`, the flat lattice `G.Flat` is order-isomorphic to the
subposet `RawSpanFixed (greatestRep G)` of sets fixed by the raw span map `σ_{ρ^∨}`, regardless of
whether `ρ^∨` is submodular. -/
noncomputable def flatOrderIsoRawSpanFixed_greatestRep [Fintype α] {G : LanguageGreedoid α}
    (hN : G.IsNormal) (hI : G.IsInterval) :
    G.Flat ≃o RawSpanFixed (greatestRep G) where
  toFun F := ⟨G.flatKappa F, polymatroidSpanFn_greatestRep_flatKappa hN hI F⟩
  invFun X := hI.kappaInv (X : Finset α)
  left_inv F := hI.kappaInv_flatKappa F
  right_inv X := by
    obtain ⟨F, hF⟩ := exists_flatKappa_eq_of_mem_rawSpanFixed_greatestRep hN X
    apply Subtype.ext
    change G.flatKappa (hI.kappaInv (X : Finset α)) = (X : Finset α)
    rw [hF, hI.kappaInv_flatKappa]
  map_rel_iff' := hI.flat_le_iff_flatKappa_subset.symm

/-- Counterexample showing that for a normal, optimistic, interval greedoid `G`, an order
isomorphism between `G.Flat` and the raw `σ_{ρ^∨}`-fixed sets does not imply that flat supports are
closed under intersection, that `G` is a strong polymatroid greedoid, or that `ρ^∨` is a
polymatroid rank function. -/
theorem mainResult3_cond4_literal_counterexample :
    ∃ (G : LanguageGreedoid cycle5Graph.edgeSet),
      G.IsNormal ∧ G.IsInterval ∧ IsOptimistic G ∧
      Nonempty (G.Flat ≃o RawSpanFixed (greatestRep G)) ∧
      ¬ FlatSupportsClosedUnderInter G ∧
      ¬ IsStrongPolymatroidGreedoid G ∧
      ¬ IsPolymatroidFn (greatestRep G) :=
  ⟨cycle5Greedoid, cycle5Greedoid_isNormal, cycle5Greedoid_isInterval,
    cycle5Greedoid_isOptimistic,
    ⟨flatOrderIsoRawSpanFixed_greatestRep cycle5Greedoid_isNormal cycle5Greedoid_isInterval⟩,
    cycle5Greedoid_not_flatSupportsClosedUnderInter,
    cycle5Greedoid_not_isStrong,
    cycle5Greedoid_greatestRep_not_submodular⟩

end RawSpanFixedCounterexample

end Papers.arxiv_2411_15363

end
