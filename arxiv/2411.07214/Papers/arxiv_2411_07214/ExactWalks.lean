module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Vishnupriya, R. Rajkumar, "New matrices
   for spectral hypergraph theory, I", arXiv:2411.07214, https://arxiv.org/abs/2411.07214.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import Papers.arxiv_2411_07214.UnifiedDegree

/-!
# Exact Walks, Exact Cycles, Exact Girth, and Unified Paths and Cycles

Formalizes Subsections 5.1--5.2 of R. Vishnupriya and R. Rajkumar,
"New matrices for spectral hypergraph theory, I" (`arXiv:2411.07214v1`), over `MultiHypergraph V E`:

1. **Exact walks, trails, paths, and cycles**: `ExactWalk`, `ExactWalk.IsExactTrail`,
   `ExactWalk.IsExactPath`, `ExactWalk.IsExactCycle`, the three-distinct-edge theorem
   `ExactWalk.three_le_card_distinct_inc_of_closed_nodup_tail`, associated-graph walk equivalences
   `exactWalkToAssocWalk`, `assocWalkToExactWalk`, `exactWalkEquivAssocWalk` (`IsSimple H`),
   unoriented `ExactCycle` with `exactCycleEquivSimpleCycle`, `exactCyclesOfLength`, and
   `exactTriangleCount`.
2. **Exact girth, odd exact girth, unified paths and cycles, and uniqueness**: `exactGirth`,
   `oddExactGirth`, agreement with `(assocGraph H).egirth` and `(assocGraph H).eoddGirth`,
   `IsUnifiedPathArrangement`, `IsUnifiedCycleArrangement`, `IsUnifiedPath`, `IsUnifiedCycle`, and
   `isUnifiedPathArrangement_eq_or_eq_reverse` (Lemma 5.1).

All results are proved in Lean with standard axioms.

## Source correspondence

- `Part1.tex` (`arXiv:2411.07214v1`), Section 5 (`\label{sec5}`,
  lines 278--340): `ExactWalk`, `ExactCycle`, `exactGirth`, `oddExactGirth`, `IsUnifiedPath`,
  `IsUnifiedCycle`, and Lemma 5.1 (`\label{pathlem}`, `isUnifiedPathArrangement_eq_or_eq_reverse`).

## Formalization Notes

None for Subsections 5.1--5.2.
-/

@[expose] public section

open scoped Finset BigOperators

namespace Papers.arxiv_2411_07214

/-! ### Subsection 5.1: Exact walks, trails, paths, and cycles -/

section ExactWalks

variable {V E : Type*}

/-- An *exact walk* in `H : MultiHypergraph V E` from `S` to `S'` in `unifiedIndex H`: each step
specifies an active hyperedge `e ∈ H.edges` and a disjoint $2$-partition `{S₀, S₁}` of `H.inc e`. -/
inductive ExactWalk (H : MultiHypergraph V E) : unifiedIndex H → unifiedIndex H → Type _ where
  | nil {S : unifiedIndex H} : ExactWalk H S S
  | cons {S₀ S₁ S₂ : unifiedIndex H} (e : E) (he : e ∈ H.edges) (hdisj : Disjoint S₀.1 S₁.1)
      (hunion : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e)
      (rest : ExactWalk H S₁ S₂) : ExactWalk H S₀ S₂

namespace ExactWalk

variable {H : MultiHypergraph V E} {S S' S₀ S₁ S₂ S₃ : unifiedIndex H}

/-- Smart constructor for `ExactWalk.cons` using any ambient `[DecidableEq V]` instance. -/
def consOfUnion [DecidableEq V] (e : E) (he : e ∈ H.edges) (hdisj : Disjoint S₀.1 S₁.1)
    (hunion : S₀.1 ∪ S₁.1 = H.inc e) (rest : ExactWalk H S₁ S₂) : ExactWalk H S₀ S₂ :=
  cons e he hdisj (by rw [Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›]; exact hunion) rest

lemma consOfUnion_def [DecidableEq V] (e : E) (he : e ∈ H.edges) (hdisj : Disjoint S₀.1 S₁.1)
    (hunion : S₀.1 ∪ S₁.1 = H.inc e) (rest : ExactWalk H S₁ S₂) :
    consOfUnion e he hdisj hunion rest =
      cons e he hdisj (by rw [Subsingleton.elim (Classical.decEq V) ‹DecidableEq V›]; exact hunion)
        rest := rfl

/-- The length $l(EW)$ (number of hyperedge steps) of an exact walk. -/
def length : ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → ℕ
  | _, _, nil => 0
  | _, _, cons _ _ _ _ rest => rest.length + 1

@[simp, grind =] lemma length_nil : (nil : ExactWalk H S S).length = 0 := rfl
@[simp, grind =] lemma length_cons (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) (r : ExactWalk H S₁ S₂) :
    (cons e he hd hu r).length = r.length + 1 := rfl
@[simp, grind =] lemma length_consOfUnion [DecidableEq V] (e : E) (he : e ∈ H.edges)
    (hdisj : Disjoint S₀.1 S₁.1) (hunion : S₀.1 ∪ S₁.1 = H.inc e)
    (rest : ExactWalk H S₁ S₂) :
    (consOfUnion e he hdisj hunion rest).length = rest.length + 1 := rfl

/-- The ordered list of parts `[S₀, S₁, ..., Sₙ]` visited by an exact walk. -/
def parts : ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → List (unifiedIndex H)
  | S, _, nil => [S]
  | S₀, _, cons _ _ _ _ rest => S₀ :: rest.parts

@[simp, grind =] lemma parts_nil : (nil : ExactWalk H S S).parts = [S] := rfl
@[simp, grind =] lemma parts_cons (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) (r : ExactWalk H S₁ S₂) :
    (cons e he hd hu r).parts = S₀ :: r.parts := rfl
@[simp, grind =] lemma length_parts (w : ExactWalk H S S') : w.parts.length = w.length + 1 := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]

lemma parts_ne_nil (w : ExactWalk H S S') : w.parts ≠ [] := by cases w <;> simp
lemma start_mem_parts (w : ExactWalk H S S') : S ∈ w.parts := by cases w <;> simp
lemma end_mem_parts (w : ExactWalk H S S') : S' ∈ w.parts := by
  induction w with | nil => simp | cons _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The finite set (cover) of all parts occurring in an exact walk. -/
noncomputable def cover (w : ExactWalk H S S') : Finset (unifiedIndex H) :=
  let _ := Classical.decEq (unifiedIndex H); w.parts.toFinset

lemma cover_def (w : ExactWalk H S S') :
    w.cover = (let _ := Classical.decEq (unifiedIndex H); w.parts.toFinset) := rfl

@[simp, grind =] lemma mem_cover_iff {w : ExactWalk H S S'} {A : unifiedIndex H} :
    A ∈ w.cover ↔ A ∈ w.parts := by
  classical
  rw [cover_def, Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    List.mem_toFinset]

/-- The ordered list `[e₁, ..., eₙ]` of active hyperedge indices traversed by an exact walk. -/
def edgeList : ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → List E
  | _, _, nil => []
  | _, _, cons e _ _ _ rest => e :: rest.edgeList

@[simp, grind =] lemma edgeList_nil : (nil : ExactWalk H S S).edgeList = [] := rfl
@[simp, grind =] lemma edgeList_cons (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) (r : ExactWalk H S₁ S₂) :
    (cons e he hd hu r).edgeList = e :: r.edgeList := rfl
@[simp, grind =] lemma length_edgeList (w : ExactWalk H S S') : w.edgeList.length = w.length := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]

lemma mem_edges_of_mem_edgeList {w : ExactWalk H S S'} {e : E} (he : e ∈ w.edgeList) :
    e ∈ H.edges := by
  induction w with
  | nil => simp at he
  | cons _ he' _ _ _ ih => exact (List.mem_cons.mp he).elim (· ▸ he') ih

/-- The ordered list of unordered $2$-partition part pairs `[s(S₀, S₁), ..., s(Sₙ₋₁, Sₙ)]`. -/
def partPairs : ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → List (Sym2 (unifiedIndex H))
  | _, _, nil => []
  | S₀, _, @cons _ _ _ _ S₁ _ _ _ _ _ rest => s(S₀, S₁) :: rest.partPairs

@[simp, grind =] lemma partPairs_nil : (nil : ExactWalk H S S).partPairs = [] := rfl
@[simp, grind =] lemma partPairs_cons (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) (r : ExactWalk H S₁ S₂) :
    (cons e he hd hu r).partPairs = s(S₀, S₁) :: r.partPairs := rfl
@[simp, grind =] lemma length_partPairs (w : ExactWalk H S S') : w.partPairs.length = w.length := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]

/-- Concatenation of two compatible exact walks. -/
def append : ∀ {S₀ S₁ S₂ : unifiedIndex H},
    ExactWalk H S₀ S₁ → ExactWalk H S₁ S₂ → ExactWalk H S₀ S₂
  | _, _, _, nil, w₂ => w₂
  | _, _, _, cons e he hdisj hunion rest, w₂ => cons e he hdisj hunion (rest.append w₂)

@[simp, grind =] lemma nil_append (w : ExactWalk H S₀ S₁) : nil.append w = w := rfl
@[simp, grind =] lemma cons_append (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e)
    (r : ExactWalk H S₁ S₂) (w₂ : ExactWalk H S₂ S₃) :
    (cons e he hd hu r).append w₂ = cons e he hd hu (r.append w₂) := rfl
@[simp, grind =] lemma append_nil (w : ExactWalk H S₀ S₁) : w.append nil = w := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]
lemma append_assoc (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) (w₃ : ExactWalk H S₂ S₃) :
    (w₁.append w₂).append w₃ = w₁.append (w₂.append w₃) := by
  induction w₁ with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma length_append (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    (w₁.append w₂).length = w₁.length + w₂.length := by
  induction w₁ with | nil => simp | cons _ _ _ _ _ ih => simp [ih, Nat.succ_add]
@[simp, grind =] lemma edgeList_append (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    (w₁.append w₂).edgeList = w₁.edgeList ++ w₂.edgeList := by
  induction w₁ with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]
@[simp, grind =] lemma partPairs_append (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    (w₁.append w₂).partPairs = w₁.partPairs ++ w₂.partPairs := by
  induction w₁ with | nil => rfl | cons _ _ _ _ _ ih => simp [ih]
lemma parts_append (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    (w₁.append w₂).parts = w₁.parts ++ w₂.parts.tail := by
  induction w₁ with | nil => cases w₂ <;> rfl | cons _ _ _ _ _ ih => simp [ih]

lemma union_symm_eq {A B C : Finset V} (h : (let _ := Classical.decEq V; A ∪ B) = C) :
    (let _ := Classical.decEq V; B ∪ A) = C := by
  classical rw [Subsingleton.elim (Classical.decEq V) inferInstance] at h ⊢; rwa [Finset.union_comm]

/-- Reversal of an exact walk. -/
def reverse : ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → ExactWalk H S' S
  | _, _, nil => nil
  | _, _, cons e he hd hu rest => rest.reverse.append (cons e he hd.symm (union_symm_eq hu) nil)

@[simp, grind =] lemma reverse_nil : (nil : ExactWalk H S S).reverse = nil := rfl
lemma reverse_cons (e : E) (he : e ∈ H.edges) (hd : Disjoint S₀.1 S₁.1)
    (hu : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) (r : ExactWalk H S₁ S₂) :
    (cons e he hd hu r).reverse = r.reverse.append (cons e he hd.symm (union_symm_eq hu) nil) := rfl
lemma reverse_append (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    (w₁.append w₂).reverse = w₂.reverse.append w₁.reverse := by
  induction w₁ with | nil => simp | cons _ _ _ _ _ ih => simp [reverse_cons, ih, append_assoc]
@[simp, grind =] lemma reverse_reverse (w : ExactWalk H S S') : w.reverse.reverse = w := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    rw [reverse_cons, reverse_append, reverse_cons, reverse_nil, nil_append, ih]; rfl
@[simp, grind =] lemma length_reverse (w : ExactWalk H S S') : w.reverse.length = w.length := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [reverse_cons, ih]
@[simp, grind =] lemma edgeList_reverse (w : ExactWalk H S S') :
    w.reverse.edgeList = w.edgeList.reverse := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [reverse_cons, ih]
@[simp, grind =] lemma parts_reverse (w : ExactWalk H S S') :
    w.reverse.parts = w.parts.reverse := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ r ih =>
    rw [reverse_cons, parts_append, ih, parts_cons, parts_nil, List.tail_cons, parts_cons,
      List.reverse_cons]
@[simp, grind =] lemma partPairs_reverse (w : ExactWalk H S S') :
    w.reverse.partPairs = w.partPairs.reverse := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [reverse_cons, ih, Sym2.eq_swap]
@[simp, grind =] lemma cover_reverse (w : ExactWalk H S S') : w.reverse.cover = w.cover := by
  ext A; simp [mem_cover_iff]

/-- An exact walk is an *exact trail* if no unordered $2$-partition `{S_{i-1}, S_i}` is repeated. -/
def IsExactTrail (w : ExactWalk H S S') : Prop := w.partPairs.Nodup
lemma isExactTrail_def (w : ExactWalk H S S') : w.IsExactTrail = w.partPairs.Nodup := rfl

/-- An exact walk is an *exact path* if all of its visited parts are distinct. -/
def IsExactPath (w : ExactWalk H S S') : Prop := w.parts.Nodup
lemma isExactPath_def (w : ExactWalk H S S') : w.IsExactPath = w.parts.Nodup := rfl
@[simp] lemma isExactPath_nil : (nil : ExactWalk H S S).IsExactPath := by simp [IsExactPath]
@[simp, grind =] lemma isExactPath_reverse_iff {w : ExactWalk H S S'} :
    w.reverse.IsExactPath ↔ w.IsExactPath := by
  rw [isExactPath_def, isExactPath_def, parts_reverse, List.nodup_reverse]

lemma IsExactPath.one_le_length_iff_ne {w : ExactWalk H S S'} (hw : w.IsExactPath) :
    1 ≤ w.length ↔ S ≠ S' := by
  cases w with
  | nil => simp
  | cons _ _ _ _ rest =>
    simp only [length_cons, Nat.le_add_left, true_iff]
    rintro rfl; exact (List.nodup_cons.mp hw).1 rest.end_mem_parts

/-- A closed exact walk `w : ExactWalk H S S` is an *exact cycle* if it traverses at least `3`
distinct active hyperedge indices and all internal parts (`w.parts.tail`) are distinct. -/
def IsExactCycle (w : ExactWalk H S S) : Prop :=
  (let _ := Classical.decEq E; 3 ≤ w.edgeList.dedup.length) ∧ w.parts.tail.Nodup

lemma isExactCycle_def (w : ExactWalk H S S) :
    w.IsExactCycle =
      ((let _ := Classical.decEq E; 3 ≤ w.edgeList.dedup.length) ∧ w.parts.tail.Nodup) := rfl

lemma IsExactCycle.three_le_length {w : ExactWalk H S S} (hw : w.IsExactCycle) : 3 ≤ w.length := by
  classical
  have h3 := hw.1; rw [Subsingleton.elim (Classical.decEq E) inferInstance] at h3
  exact h3.trans ((List.Sublist.length_le (List.dedup_sublist w.edgeList)).trans
    w.length_edgeList.le)

private lemma exists_last_step {A B : unifiedIndex H} (w : ExactWalk H A B) (hw : 1 ≤ w.length) :
    ∃ (C : unifiedIndex H) (e : E) (p : List (unifiedIndex H)),
      e ∈ w.edgeList ∧ w.parts = p ++ [C, B] ∧ Disjoint C.1 B.1 ∧
        (let _ := Classical.decEq V; C.1 ∪ B.1) = H.inc e := by
  induction w with
  | nil => simp at hw
  | @cons X₀ X₁ X₂ e₀ _ hd₀ hu₀ rest ih =>
    cases rest with
    | nil => exact ⟨X₀, e₀, [], List.mem_cons_self, rfl, hd₀, hu₀⟩
    | cons _ _ _ _ _ =>
      obtain ⟨C, e, p, he_mem, hp_eq, hdC, huC⟩ := ih (by simp)
      exact ⟨C, e, X₀ :: p, List.mem_cons_of_mem _ he_mem,
        by rw [parts_cons, hp_eq, List.cons_append], hdC, huC⟩

/-- **Three-Distinct-Edges Lemma**: every closed exact walk `w : ExactWalk H S S` of length at least
`3` with `w.parts.tail.Nodup` visits at least `3` distinct hyperedge vertex-sets `H.inc e`. -/
theorem three_le_card_distinct_inc_of_closed_nodup_tail
    (w : ExactWalk H S S) (hlen : 3 ≤ w.length) (hnodup : w.parts.tail.Nodup) :
    let _ := Classical.decEq (Finset V); 3 ≤ #((w.edgeList.map H.inc).toFinset) := by
  classical
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance]
  rcases w with _ | @⟨_, S₁, _, e₀, he₀, hd₀, hu₀, w₁⟩; · simp at hlen
  rcases w₁ with _ | @⟨_, S₂, _, e₁, he₁, hd₁, hu₁, w₂⟩; · simp at hlen
  rcases w₂ with _ | @⟨_, S₃, _, e₂, he₂, hd₂, hu₂, rest⟩; · simp at hlen
  let tailWalk : ExactWalk H S₂ S := cons e₂ he₂ hd₂ hu₂ rest
  obtain ⟨S_last, e_last, mid, helast_mem, hparts_tail, hd_last, hu_last⟩ :=
    exists_last_step tailWalk (by simp [tailWalk])
  have hu₀' : S.1 ∪ S₁.1 = H.inc e₀ := by
    rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at hu₀
  have hu₁' : S₁.1 ∪ S₂.1 = H.inc e₁ := by
    rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at hu₁
  have hu₂' : S₂.1 ∪ S₃.1 = H.inc e₂ := by
    rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at hu₂
  have hu_last' : S_last.1 ∪ S.1 = H.inc e_last := by
    rwa [Subsingleton.elim (Classical.decEq V) inferInstance] at hu_last
  obtain ⟨hS₁_not, hnd2⟩ := List.nodup_cons.mp (by simpa using hnodup : (S₁ :: S₂ :: _).Nodup)
  obtain ⟨hS₂_not, _⟩ := List.nodup_cons.mp hnd2
  have hS_ne_S₂ : S ≠ S₂ := fun h ↦ hS₂_not (h ▸ rest.end_mem_parts)
  have hS₁_ne_S₃ : S₁ ≠ S₃ := fun h ↦ hS₁_not (List.mem_cons_of_mem _ (h ▸ rest.start_mem_parts))
  have hS_last_ne_S₁ : S_last ≠ S₁ := fun h ↦ hS₁_not <| by
    have hmem : S_last ∈ tailWalk.parts := by rw [hparts_tail]; simp
    simpa [tailWalk, h] using hmem
  have hE₀_ne_E₁ : H.inc e₀ ≠ H.inc e₁ := fun heq ↦ hS_ne_S₂ <| Subtype.ext <| by
    rw [show S.1 = H.inc e₀ \ S₁.1 by rw [← hu₀', Finset.union_sdiff_cancel_right hd₀],
      show S₂.1 = H.inc e₁ \ S₁.1 by rw [← hu₁', Finset.union_sdiff_cancel_left hd₁], heq]
  have hE₂_ne_E₁ : H.inc e₂ ≠ H.inc e₁ := fun heq ↦ hS₁_ne_S₃ <| Subtype.ext <| by
    rw [show S₁.1 = H.inc e₁ \ S₂.1 by rw [← hu₁', Finset.union_sdiff_cancel_right hd₁],
      show S₃.1 = H.inc e₂ \ S₂.1 by rw [← hu₂', Finset.union_sdiff_cancel_left hd₂], heq]
  have hElast_ne_E₀ : H.inc e_last ≠ H.inc e₀ := fun heq ↦ hS_last_ne_S₁ <| Subtype.ext <| by
    rw [show S_last.1 = H.inc e_last \ S.1 by
          rw [← hu_last', Finset.union_sdiff_cancel_right hd_last],
      show S₁.1 = H.inc e₀ \ S.1 by rw [← hu₀', Finset.union_sdiff_cancel_left hd₀], heq]
  set S_inc :=
    (((cons e₀ he₀ hd₀ hu₀ (cons e₁ he₁ hd₁ hu₁ tailWalk)).edgeList).map H.inc).toFinset
  have hm₀ : H.inc e₀ ∈ S_inc := by simp [S_inc]
  have hm₁ : H.inc e₁ ∈ S_inc := by simp [S_inc]
  have hm₂ : H.inc e₂ ∈ S_inc := by simp [S_inc, tailWalk]
  have hml : H.inc e_last ∈ S_inc := List.mem_toFinset.mpr <|
    List.mem_map.mpr ⟨e_last, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ helast_mem), rfl⟩
  by_contra hlt3
  have hS_eq : S_inc = {H.inc e₀, H.inc e₁} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset hm₀ (Finset.singleton_subset_iff.mpr hm₁))
      (by rw [Finset.card_pair hE₀_ne_E₁]; exact Nat.le_of_lt_succ (Nat.not_le.mp hlt3))).symm
  have hE₂_eq : H.inc e₂ = H.inc e₀ := (by simpa [hS_eq] using hm₂ : _ ∨ _).resolve_right hE₂_ne_E₁
  have hEl_eq : H.inc e_last = H.inc e₁ :=
    (by simpa [hS_eq] using hml : _ ∨ _).resolve_left hElast_ne_E₀
  exact hE₀_ne_E₁ <| Finset.Subset.antisymm
    (hu₀' ▸ Finset.union_subset (hEl_eq ▸ hu_last' ▸ Finset.subset_union_right)
      (hu₁' ▸ Finset.subset_union_left))
    (hu₁' ▸ Finset.union_subset (hu₀' ▸ Finset.subset_union_right)
      (hE₂_eq ▸ hu₂' ▸ Finset.subset_union_left))

/-- Every closed exact walk of length at least `3` with `w.parts.tail.Nodup` uses at least `3`
distinct edge indices. -/
theorem three_le_dedup_edgeList_of_closed_nodup_tail
    (w : ExactWalk H S S) (hlen : 3 ≤ w.length) (hnodup : w.parts.tail.Nodup) :
    let _ := Classical.decEq E; 3 ≤ w.edgeList.dedup.length := by
  classical
  rw [Subsingleton.elim (Classical.decEq E) inferInstance]
  have h3 := three_le_card_distinct_inc_of_closed_nodup_tail w hlen hnodup
  rw [Subsingleton.elim (Classical.decEq (Finset V)) inferInstance] at h3
  have himg : (w.edgeList.map H.inc).toFinset = w.edgeList.dedup.toFinset.image H.inc := by
    ext A; simp
  exact h3.trans <| by
    rw [himg, ← List.toFinset_card_of_nodup (List.nodup_dedup w.edgeList)]
    exact Finset.card_image_le

/-- Characterization of `IsExactCycle` solely in terms of `3 ≤ w.length` and `w.parts.tail.Nodup`.
-/
theorem isExactCycle_iff_three_le_length_and_nodup_tail {w : ExactWalk H S S} :
    w.IsExactCycle ↔ 3 ≤ w.length ∧ w.parts.tail.Nodup :=
  ⟨fun hw ↦ ⟨hw.three_le_length, hw.2⟩,
    fun ⟨hlen, hnd⟩ ↦ ⟨three_le_dedup_edgeList_of_closed_nodup_tail w hlen hnd, hnd⟩⟩

/-- Two exact walks are *disjoint* if their part covers are disjoint. -/
protected def Disjoint {S₁ S₁' S₂ S₂' : unifiedIndex H}
    (w₁ : ExactWalk H S₁ S₁') (w₂ : ExactWalk H S₂ S₂') : Prop :=
  _root_.Disjoint w₁.cover w₂.cover

lemma disjoint_def {S₁ S₁' S₂ S₂' : unifiedIndex H}
    (w₁ : ExactWalk H S₁ S₁') (w₂ : ExactWalk H S₂ S₂') :
    w₁.Disjoint w₂ = _root_.Disjoint w₁.cover w₂.cover := rfl

@[simp, grind =] lemma disjoint_iff {S₁ S₁' S₂ S₂' : unifiedIndex H}
    {w₁ : ExactWalk H S₁ S₁'} {w₂ : ExactWalk H S₂ S₂'} :
    w₁.Disjoint w₂ ↔ ∀ A : unifiedIndex H, A ∈ w₁.parts → A ∈ w₂.parts → False := by
  rw [disjoint_def, Finset.disjoint_left]; simp_rw [mem_cover_iff]

end ExactWalk

lemma assocGraph_adj_of_step {H : MultiHypergraph V E} {S₀ S₁ : unifiedIndex H} {e : E}
    (he : e ∈ H.edges) (hdisj : Disjoint S₀.1 S₁.1)
    (hunion : (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) = H.inc e) :
    (assocGraph H).Adj S₀ S₁ := by
  classical
  rw [assocGraph_adj_iff, partAdj_iff, Subsingleton.elim (Classical.decEq V) inferInstance]
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hunion
  exact ⟨S₀.2, S₁.2, hdisj, Nat.succ_le_of_lt (mem_distinctEdges_iff_edgeMult_pos.mp
    (mem_distinctEdges_iff.mpr ⟨e, he, hunion.symm⟩))⟩

/-- Canonical projection from `ExactWalk H S S'` to `(assocGraph H).Walk S S'`. -/
def exactWalkToAssocWalk {H : MultiHypergraph V E} :
    ∀ {S S' : unifiedIndex H}, ExactWalk H S S' → (assocGraph H).Walk S S'
  | _, _, .nil => .nil
  | _, _, .cons _ he hdisj hunion rest =>
    .cons (assocGraph_adj_of_step he hdisj hunion) (exactWalkToAssocWalk rest)

@[simp, grind =] lemma length_exactWalkToAssocWalk {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    (exactWalkToAssocWalk w).length = w.length := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [exactWalkToAssocWalk, ih]

@[simp, grind =] lemma support_exactWalkToAssocWalk {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    (exactWalkToAssocWalk w).support = w.parts := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [exactWalkToAssocWalk, ih]

@[simp, grind =] lemma edges_exactWalkToAssocWalk {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    (exactWalkToAssocWalk w).edges = w.partPairs := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => simp [exactWalkToAssocWalk, ih]

@[simp, grind =] lemma isTrail_exactWalkToAssocWalk_iff {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} {w : ExactWalk H S S'} :
    (exactWalkToAssocWalk w).IsTrail ↔ w.IsExactTrail := by
  rw [SimpleGraph.Walk.isTrail_def, edges_exactWalkToAssocWalk, ExactWalk.isExactTrail_def]

@[simp, grind =] lemma isPath_exactWalkToAssocWalk_iff {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} {w : ExactWalk H S S'} :
    (exactWalkToAssocWalk w).IsPath ↔ w.IsExactPath := by
  rw [SimpleGraph.Walk.isPath_def, support_exactWalkToAssocWalk, ExactWalk.isExactPath_def]

lemma ExactWalk.IsExactPath.isExactTrail {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    {w : ExactWalk H S S'} (hw : w.IsExactPath) : w.IsExactTrail :=
  isTrail_exactWalkToAssocWalk_iff.mp (isPath_exactWalkToAssocWalk_iff.mpr hw).isTrail

private lemma simpleGraph_walk_isCycle_iff_three_le_and_nodup_tail {α : Type*} {G : SimpleGraph α}
    {u : α} {c : G.Walk u u} :
    c.IsCycle ↔ 3 ≤ c.length ∧ c.support.tail.Nodup := by
  refine ⟨fun hc ↦ ⟨hc.three_le_length, hc.support_nodup⟩, fun ⟨h3, hnd⟩ ↦ ?_⟩
  cases c with
  | nil => simp at h3
  | @cons _ x _ h₁ q =>
    have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa using hnd)
    refine (SimpleGraph.Walk.cons_isCycle_iff q h₁).mpr ⟨hqpath, fun hmem ↦ ?_⟩
    cases q with
    | nil => exact G.irrefl h₁
    | @cons _ y _ h₂ q' =>
      cases q' with
      | nil => simp at h3
      | @cons _ z _ h₃ q'' =>
        rcases List.mem_cons.mp hmem with heq | hmem'
        · rcases Sym2.eq_iff.mp heq with ⟨hux, _⟩ | ⟨huy, _⟩
          · exact G.ne_of_adj h₁ hux
          · exact (List.nodup_cons.mp (List.nodup_cons.mp hqpath.support_nodup).2).1
              (huy ▸ q''.end_mem_support)
        · exact (List.nodup_cons.mp hqpath.support_nodup).1
            (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ hmem')

@[simp, grind =] lemma isCycle_exactWalkToAssocWalk_iff {H : MultiHypergraph V E}
    {S : unifiedIndex H} {w : ExactWalk H S S} :
    (exactWalkToAssocWalk w).IsCycle ↔ w.IsExactCycle := by
  rw [simpleGraph_walk_isCycle_iff_three_le_and_nodup_tail,
    ExactWalk.isExactCycle_iff_three_le_length_and_nodup_tail, length_exactWalkToAssocWalk,
    support_exactWalkToAssocWalk]

lemma exactWalkToAssocWalk_append {H : MultiHypergraph V E} {S₀ S₁ S₂ : unifiedIndex H}
    (w₁ : ExactWalk H S₀ S₁) (w₂ : ExactWalk H S₁ S₂) :
    exactWalkToAssocWalk (w₁.append w₂) =
      (exactWalkToAssocWalk w₁).append (exactWalkToAssocWalk w₂) := by
  induction w₁ with | nil => rfl | cons _ _ _ _ _ ih => simp [exactWalkToAssocWalk, ih]

@[simp, grind =] lemma exactWalkToAssocWalk_reverse {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    exactWalkToAssocWalk w.reverse = (exactWalkToAssocWalk w).reverse := by
  induction w with
  | nil => rfl
  | cons _ _ _ _ _ ih =>
    simp [ExactWalk.reverse_cons, exactWalkToAssocWalk_append, exactWalkToAssocWalk, ih,
      SimpleGraph.Walk.reverse_cons]

@[simp, grind =] lemma ExactWalk.isExactCycle_reverse_iff {H : MultiHypergraph V E}
    {S : unifiedIndex H} {w : ExactWalk H S S} :
    w.reverse.IsExactCycle ↔ w.IsExactCycle := by
  rw [← isCycle_exactWalkToAssocWalk_iff, ← isCycle_exactWalkToAssocWalk_iff,
    exactWalkToAssocWalk_reverse]
  exact ⟨fun h ↦ by simpa using h.reverse, SimpleGraph.Walk.IsCycle.reverse⟩

lemma exists_edge_of_assocGraph_adj {H : MultiHypergraph V E} {S₀ S₁ : unifiedIndex H}
    (hadj : (assocGraph H).Adj S₀ S₁) :
    Disjoint S₀.1 S₁.1 ∧
      ∃ e, e ∈ H.edges ∧ H.inc e = (let _ := Classical.decEq V; S₀.1 ∪ S₁.1) := by
  classical
  have hp := (partAdj_iff (H := H) (S := S₀.1) (S' := S₁.1)).mp hadj
  rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hp ⊢
  exact ⟨hp.2.2.1, mem_distinctEdges_iff.mp
    (mem_distinctEdges_iff_edgeMult_pos.mpr (Nat.zero_lt_of_lt hp.2.2.2))⟩

/-- Noncomputable section lifting any walk in `assocGraph H` to an `ExactWalk` in `H`. -/
noncomputable def assocWalkToExactWalk {H : MultiHypergraph V E} :
    ∀ {S S' : unifiedIndex H}, (assocGraph H).Walk S S' → ExactWalk H S S'
  | _, _, .nil => .nil
  | _, _, .cons hadj rest =>
    let hex := (exists_edge_of_assocGraph_adj hadj).2
    ExactWalk.cons (Classical.choose hex) (Classical.choose_spec hex).1
      (exists_edge_of_assocGraph_adj hadj).1 (Classical.choose_spec hex).2.symm
      (assocWalkToExactWalk rest)

@[simp, grind =] lemma exactWalkToAssocWalk_assocWalkToExactWalk {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (p : (assocGraph H).Walk S S') :
    exactWalkToAssocWalk (assocWalkToExactWalk p) = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [assocWalkToExactWalk, exactWalkToAssocWalk, ih]

/-- Loop-erasure (bypass) of an exact walk via `assocGraph H`. -/
noncomputable def ExactWalk.bypass {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : ExactWalk H S S' :=
  assocWalkToExactWalk (@SimpleGraph.Walk.bypass _ _ (Classical.decEq _) _ _
    (exactWalkToAssocWalk w))

lemma ExactWalk.bypass_isExactPath {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : w.bypass.IsExactPath := by
  classical
  rw [← isPath_exactWalkToAssocWalk_iff, ExactWalk.bypass,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    exactWalkToAssocWalk_assocWalkToExactWalk]
  exact SimpleGraph.Walk.bypass_isPath _

lemma ExactWalk.length_bypass_le {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : w.bypass.length ≤ w.length := by
  classical
  rw [← length_exactWalkToAssocWalk w.bypass, ← length_exactWalkToAssocWalk w, ExactWalk.bypass,
    Subsingleton.elim (Classical.decEq (unifiedIndex H)) inferInstance,
    exactWalkToAssocWalk_assocWalkToExactWalk]
  exact SimpleGraph.Walk.length_bypass_le_length _

/-- When `H` is a simple hypergraph, exact walks in `H` between `S` and `S'` are in canonical
bijection with graph walks in `assocGraph H` between `S` and `S'`. -/
noncomputable def exactWalkEquivAssocWalk {H : MultiHypergraph V E} (hH : IsSimple H)
    (S S' : unifiedIndex H) : ExactWalk H S S' ≃ (assocGraph H).Walk S S' where
  toFun := exactWalkToAssocWalk
  invFun := assocWalkToExactWalk
  left_inv w := by
    induction w with
    | nil => rfl
    | @cons S₀ S₁ S₂ e he hdisj hunion rest ih =>
      dsimp only [exactWalkToAssocWalk, assocWalkToExactWalk]
      set hex := (exists_edge_of_assocGraph_adj (assocGraph_adj_of_step he hdisj hunion)).2
      have hspec := Classical.choose_spec hex
      have he_eq : Classical.choose hex = e := hH.2 hspec.1 he (hspec.2.trans hunion)
      congr 1
  right_inv := exactWalkToAssocWalk_assocWalkToExactWalk

@[simp, grind =] lemma exactWalkEquivAssocWalk_apply {H : MultiHypergraph V E} (hH : IsSimple H)
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    exactWalkEquivAssocWalk hH S S' w = exactWalkToAssocWalk w := rfl
@[grind =] lemma length_exactWalkEquivAssocWalk {H : MultiHypergraph V E} (hH : IsSimple H)
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    (exactWalkEquivAssocWalk hH S S' w).length = w.length := length_exactWalkToAssocWalk w
@[grind =] lemma support_exactWalkEquivAssocWalk {H : MultiHypergraph V E} (hH : IsSimple H)
    {S S' : unifiedIndex H} (w : ExactWalk H S S') :
    (exactWalkEquivAssocWalk hH S S' w).support = w.parts := support_exactWalkToAssocWalk w
@[grind =] lemma isTrail_exactWalkEquivAssocWalk_iff {H : MultiHypergraph V E}
    (hH : IsSimple H) {S S' : unifiedIndex H} {w : ExactWalk H S S'} :
    (exactWalkEquivAssocWalk hH S S' w).IsTrail ↔ w.IsExactTrail := isTrail_exactWalkToAssocWalk_iff
@[grind =] lemma isPath_exactWalkEquivAssocWalk_iff {H : MultiHypergraph V E}
    (hH : IsSimple H) {S S' : unifiedIndex H} {w : ExactWalk H S S'} :
    (exactWalkEquivAssocWalk hH S S' w).IsPath ↔ w.IsExactPath := isPath_exactWalkToAssocWalk_iff
@[grind =] lemma isCycle_exactWalkEquivAssocWalk_iff {H : MultiHypergraph V E}
    (hH : IsSimple H) {S : unifiedIndex H} {w : ExactWalk H S S} :
    (exactWalkEquivAssocWalk hH S S w).IsCycle ↔ w.IsExactCycle := isCycle_exactWalkToAssocWalk_iff

/-- Predicate asserting that `P : Finset (Sym2 (unifiedIndex H))` is the unordered set of
$2$-partition steps of some closed exact cycle walk in `H`. -/
def IsExactCyclePartPairSet (H : MultiHypergraph V E)
    (P : Finset (Sym2 (unifiedIndex H))) : Prop :=
  ∃ (S : unifiedIndex H) (w : ExactWalk H S S), w.IsExactCycle ∧ ∀ p, p ∈ P ↔ p ∈ w.partPairs

lemma isExactCyclePartPairSet_iff_isSimpleCycleEdgeSet {H : MultiHypergraph V E}
    {P : Finset (Sym2 (unifiedIndex H))} :
    IsExactCyclePartPairSet H P ↔ (assocGraph H).IsSimpleCycleEdgeSet P := by
  refine ⟨fun ⟨S, w, hw, hp⟩ ↦ ⟨S, exactWalkToAssocWalk w, isCycle_exactWalkToAssocWalk_iff.mpr hw,
    fun p ↦ by rw [hp p, edges_exactWalkToAssocWalk]⟩, fun ⟨S, c, hc, hp⟩ ↦ ?_⟩
  refine ⟨S, assocWalkToExactWalk c, ?_, fun p ↦ ?_⟩
  · rwa [← isCycle_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
  · rw [hp p, ← edges_exactWalkToAssocWalk (assocWalkToExactWalk c),
      exactWalkToAssocWalk_assocWalkToExactWalk]

/-- An unoriented *exact cycle* in `H`, represented canonically by its unordered set of
$2$-partition part pairs in `Finset (Sym2 (unifiedIndex H))`. -/
def ExactCycle (H : MultiHypergraph V E) : Type _ :=
  {P : Finset (Sym2 (unifiedIndex H)) // IsExactCyclePartPairSet H P}

namespace ExactCycle

variable {H : MultiHypergraph V E}

/-- The unordered finset of $2$-partition part pairs forming an exact cycle `γ`. -/
def partPairSet (γ : ExactCycle H) : Finset (Sym2 (unifiedIndex H)) := γ.1
lemma partPairSet_def (γ : ExactCycle H) : γ.partPairSet = γ.1 := rfl
@[ext] lemma ext {γ₁ γ₂ : ExactCycle H} (h : γ₁.partPairSet = γ₂.partPairSet) : γ₁ = γ₂ :=
  Subtype.ext h

noncomputable instance instFintype (H : MultiHypergraph V E) : Fintype (ExactCycle H) :=
  have : Finite (ExactCycle H) := Finite.of_injective partPairSet fun _ _ ↦ ext
  Fintype.ofFinite _

/-- The length $l(C)$ (number of $2$-partition steps) of an unoriented exact cycle. -/
def length (γ : ExactCycle H) : ℕ := #γ.partPairSet
lemma length_def (γ : ExactCycle H) : γ.length = #γ.partPairSet := rfl

/-- The cover (set of visited parts in `unifiedIndex H`) of an unoriented exact cycle `γ`. -/
noncomputable def cover (γ : ExactCycle H) : Finset (unifiedIndex H) :=
  @Finset.filter (unifiedIndex H) (fun A ↦ ∃ p ∈ γ.partPairSet, A ∈ p)
    (Classical.decPred _) Finset.univ

lemma cover_def (γ : ExactCycle H) :
    γ.cover = @Finset.filter (unifiedIndex H) (fun A ↦ ∃ p ∈ γ.partPairSet, A ∈ p)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_cover_iff (γ : ExactCycle H) (A : unifiedIndex H) :
    A ∈ γ.cover ↔ ∃ p ∈ γ.partPairSet, A ∈ p := by
  classical
  rw [cover_def, Subsingleton.elim (Classical.decPred _) inferInstance, Finset.mem_filter]; simp

/-- The finset of active hyperedge indices in `H.edges` realizing at least one $2$-partition step of
`γ`. -/
noncomputable def edgesUsed (γ : ExactCycle H) : Finset E :=
  @Finset.filter E (fun e ↦ ∃ A B : unifiedIndex H, s(A, B) ∈ γ.partPairSet ∧
    (let _ := Classical.decEq V; A.1 ∪ B.1) = H.inc e) (Classical.decPred _) H.edges

lemma edgesUsed_subset_edges (γ : ExactCycle H) : γ.edgesUsed ⊆ H.edges := by
  classical
  intro e he; rw [edgesUsed, Subsingleton.elim (Classical.decPred _) inferInstance] at he
  exact (Finset.mem_filter.mp he).1

end ExactCycle

/-- Canonical equivalence between unoriented exact cycles of `H` and unoriented simple cycles of
`assocGraph H` when `IsSimple H`. -/
def exactCycleEquivSimpleCycle {H : MultiHypergraph V E} (_hH : IsSimple H) :
    ExactCycle H ≃ SimpleGraph.SimpleCycle (assocGraph H) where
  toFun γ := ⟨γ.1, isExactCyclePartPairSet_iff_isSimpleCycleEdgeSet.mp γ.2⟩
  invFun γ := ⟨γ.1, isExactCyclePartPairSet_iff_isSimpleCycleEdgeSet.mpr γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] lemma edges_exactCycleEquivSimpleCycle {H : MultiHypergraph V E} (hH : IsSimple H)
    (γ : ExactCycle H) : (exactCycleEquivSimpleCycle hH γ).edges = γ.partPairSet := rfl
@[simp, grind =] lemma length_exactCycleEquivSimpleCycle {H : MultiHypergraph V E} (hH : IsSimple H)
    (γ : ExactCycle H) : (exactCycleEquivSimpleCycle hH γ).length = γ.length := rfl
lemma mem_cover_iff_exists_mem_edges_exactCycleEquivSimpleCycle {H : MultiHypergraph V E}
    (hH : IsSimple H) (γ : ExactCycle H) (A : unifiedIndex H) :
    A ∈ γ.cover ↔ ∃ p ∈ (exactCycleEquivSimpleCycle hH γ).edges, A ∈ p :=
  γ.mem_cover_iff A

/-- The finset of all unoriented exact cycles in `H`. -/
noncomputable def allExactCycles (H : MultiHypergraph V E) : Finset (ExactCycle H) := Finset.univ

/-- The finset of all unoriented exact cycles of length `d` in `H`. -/
noncomputable def exactCyclesOfLength (H : MultiHypergraph V E) (d : ℕ) : Finset (ExactCycle H) :=
  (allExactCycles H).filter fun γ ↦ γ.length = d

lemma exactCyclesOfLength_def (H : MultiHypergraph V E) (d : ℕ) :
    exactCyclesOfLength H d = (allExactCycles H).filter fun γ ↦ γ.length = d := rfl

@[simp, grind =] lemma mem_exactCyclesOfLength_iff {H : MultiHypergraph V E} {d : ℕ}
    {γ : ExactCycle H} : γ ∈ exactCyclesOfLength H d ↔ γ.length = d := by
  simp [exactCyclesOfLength_def, allExactCycles]

/-- The number of unoriented $e$-triangles (exact cycles of length `3`) in `H`. -/
noncomputable def exactTriangleCount (H : MultiHypergraph V E) : ℕ := #(exactCyclesOfLength H 3)
lemma exactTriangleCount_def (H : MultiHypergraph V E) :
    exactTriangleCount H = #(exactCyclesOfLength H 3) := rfl

/-- For a simple hypergraph `H`, `#(exactCyclesOfLength H d) = (assocGraph H).cycleCount d`. -/
theorem card_exactCyclesOfLength_eq_cycleCount {H : MultiHypergraph V E} (hH : IsSimple H)
    (d : ℕ) : #(exactCyclesOfLength H d) = (assocGraph H).cycleCount d := by
  rw [SimpleGraph.cycleCount_def]
  exact Finset.card_bij (fun γ _ ↦ exactCycleEquivSimpleCycle hH γ)
    (fun γ hγ ↦ (SimpleGraph.mem_cyclesOfLength _ _ _).mpr (mem_exactCyclesOfLength_iff.mp hγ))
    (fun _ _ _ _ h ↦ (exactCycleEquivSimpleCycle hH).injective h)
    (fun c hc ↦ ⟨(exactCycleEquivSimpleCycle hH).symm c,
      mem_exactCyclesOfLength_iff.mpr ((SimpleGraph.mem_cyclesOfLength _ _ _).mp hc),
      (exactCycleEquivSimpleCycle hH).apply_symm_apply c⟩)

/-- For a simple hypergraph `H`, `exactTriangleCount H = (assocGraph H).cycleCount 3`. -/
theorem exactTriangleCount_eq_cycleCount_three {H : MultiHypergraph V E} (hH : IsSimple H) :
    exactTriangleCount H = (assocGraph H).cycleCount 3 :=
  card_exactCyclesOfLength_eq_cycleCount hH 3

end ExactWalks

/-! ### Subsection 5.2: Exact girth, odd exact girth, unified paths and cycles, and Lemma 5.1 -/

section GirthAndUnifiedPaths

variable {V E : Type*}

/-- The *exact girth* $egr(H)$ of `H` in `ℕ∞` (`⊤` if `H` has no exact cycles). -/
noncomputable def exactGirth (H : MultiHypergraph V E) : ℕ∞ :=
  ⨅ (S : unifiedIndex H) (w : ExactWalk H S S) (_ : w.IsExactCycle), (w.length : ℕ∞)

lemma exactGirth_def (H : MultiHypergraph V E) :
    exactGirth H =
      ⨅ (S : unifiedIndex H) (w : ExactWalk H S S) (_ : w.IsExactCycle), (w.length : ℕ∞) := rfl

/-- The *odd exact girth* $oegr(H)$ of `H` in `ℕ∞` (`⊤` if `H` has no odd exact cycles). -/
noncomputable def oddExactGirth (H : MultiHypergraph V E) : ℕ∞ :=
  ⨅ (S : unifiedIndex H) (w : ExactWalk H S S) (_ : w.IsExactCycle) (_ : Odd w.length),
    (w.length : ℕ∞)

lemma oddExactGirth_def (H : MultiHypergraph V E) :
    oddExactGirth H =
      ⨅ (S : unifiedIndex H) (w : ExactWalk H S S) (_ : w.IsExactCycle) (_ : Odd w.length),
        (w.length : ℕ∞) := rfl

/-- `exactGirth H` agrees with `(assocGraph H).egirth`. -/
theorem exactGirth_eq_egirth_assocGraph (H : MultiHypergraph V E) :
    exactGirth H = (assocGraph H).egirth := by
  refine le_antisymm (SimpleGraph.le_egirth.mpr fun S c hc ↦ ?_)
    (le_iInf fun S ↦ le_iInf fun w ↦ le_iInf fun hw ↦ ?_)
  · have hw : (assocWalkToExactWalk c).IsExactCycle := by
      rwa [← isCycle_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
    have hlen : (assocWalkToExactWalk c).length = c.length := by
      rw [← length_exactWalkToAssocWalk (assocWalkToExactWalk c),
        exactWalkToAssocWalk_assocWalkToExactWalk]
    exact iInf_le_of_le S (iInf_le_of_le _ (iInf_le_of_le hw (by rw [hlen])))
  · rw [← length_exactWalkToAssocWalk w]
    exact (isCycle_exactWalkToAssocWalk_iff.mpr hw).egirth_le_length

/-- `oddExactGirth H` agrees with `(assocGraph H).eoddGirth`. -/
theorem oddExactGirth_eq_eoddGirth_assocGraph (H : MultiHypergraph V E) :
    oddExactGirth H = (assocGraph H).eoddGirth := by
  refine le_antisymm (SimpleGraph.le_eoddGirth.mpr fun S c hc hodd ↦ ?_)
    (le_iInf fun S ↦ le_iInf fun w ↦ le_iInf fun hw ↦ le_iInf fun hodd ↦ ?_)
  · have hw : (assocWalkToExactWalk c).IsExactCycle := by
      rwa [← isCycle_exactWalkToAssocWalk_iff, exactWalkToAssocWalk_assocWalkToExactWalk]
    have hlen : (assocWalkToExactWalk c).length = c.length := by
      rw [← length_exactWalkToAssocWalk (assocWalkToExactWalk c),
        exactWalkToAssocWalk_assocWalkToExactWalk]
    exact iInf_le_of_le S (iInf_le_of_le _ (iInf_le_of_le hw
      (iInf_le_of_le (hlen.symm ▸ hodd) (by rw [hlen]))))
  · rw [← length_exactWalkToAssocWalk w]
    exact (isCycle_exactWalkToAssocWalk_iff.mpr hw).eoddGirth_le_length
      (by rwa [length_exactWalkToAssocWalk])

theorem three_le_exactGirth (H : MultiHypergraph V E) : 3 ≤ exactGirth H := by
  rw [exactGirth_eq_egirth_assocGraph]; exact SimpleGraph.three_le_egirth

theorem exactGirth_le_oddExactGirth (H : MultiHypergraph V E) :
    exactGirth H ≤ oddExactGirth H := by
  rw [exactGirth_eq_egirth_assocGraph, oddExactGirth_eq_eoddGirth_assocGraph]
  exact SimpleGraph.egirth_le_eoddGirth

@[simp, grind =] theorem exactGirth_ofSimpleGraph [Fintype V] (G : SimpleGraph V) :
    exactGirth (ofSimpleGraph G) = G.egirth := by
  rw [exactGirth_eq_egirth_assocGraph]; exact (assocGraphOfSimpleGraphIso G).egirth_eq

/-- Predicate asserting that `w : ExactWalk H S S'` arranges `H` as a *unified path*. -/
def IsUnifiedPathArrangement (H : MultiHypergraph V E) {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : Prop :=
  2 ≤ w.length ∧ w.IsExactPath ∧ w.parts.Pairwise (fun A B ↦ Disjoint A.1 B.1) ∧
    w.edgeList.Nodup ∧ (∀ e, e ∈ w.edgeList ↔ e ∈ H.edges) ∧
    (∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e)

/-- Predicate asserting that `w : ExactWalk H S S` arranges `H` as a *unified cycle*. -/
def IsUnifiedCycleArrangement (H : MultiHypergraph V E) {S : unifiedIndex H}
    (w : ExactWalk H S S) : Prop :=
  w.IsExactCycle ∧ w.parts.tail.Pairwise (fun A B ↦ Disjoint A.1 B.1) ∧
    w.edgeList.Nodup ∧ (∀ e, e ∈ w.edgeList ↔ e ∈ H.edges) ∧
    (∀ v ∈ H.verts, ∃ e ∈ H.edges, v ∈ H.inc e)

/-- A multi-hypergraph `H` is a *unified path* if it admits a `IsUnifiedPathArrangement`. -/
def IsUnifiedPath (H : MultiHypergraph V E) : Prop :=
  ∃ (S S' : unifiedIndex H) (w : ExactWalk H S S'), IsUnifiedPathArrangement H w

/-- A multi-hypergraph `H` is a *unified cycle* if it admits a `IsUnifiedCycleArrangement`. -/
def IsUnifiedCycle (H : MultiHypergraph V E) : Prop :=
  ∃ (S : unifiedIndex H) (w : ExactWalk H S S), IsUnifiedCycleArrangement H w

lemma IsUnifiedPathArrangement.reverse {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    {w : ExactWalk H S S'} (hw : IsUnifiedPathArrangement H w) :
    IsUnifiedPathArrangement H w.reverse := by
  rcases hw with ⟨hlen, hpath, hpw, hnd, hedges, hverts⟩
  refine ⟨by rw [ExactWalk.length_reverse]; exact hlen,
    ExactWalk.isExactPath_reverse_iff.mpr hpath, ?_, ?_, ?_, hverts⟩
  · rw [ExactWalk.parts_reverse, List.pairwise_reverse]; exact hpw.imp fun h ↦ h.symm
  · rw [ExactWalk.edgeList_reverse, List.nodup_reverse]; exact hnd
  · intro e; rw [ExactWalk.edgeList_reverse, List.mem_reverse]; exact hedges e

private def partSetAt {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') (i : ℕ) : Finset V := (w.parts[i]?.map Subtype.val).getD ∅
private def incSetAt {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') (i : ℕ) : Finset V := (w.edgeList[i]?.map H.inc).getD ∅
private lemma partSetAt_eq_getElem {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') {i : ℕ} (hi : i < w.parts.length) :
    partSetAt w i = (w.parts[i]).1 := by simp [partSetAt, List.getElem?_eq_getElem hi]
private lemma incSetAt_eq_getElem {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') {i : ℕ} (hi : i < w.edgeList.length) :
    incSetAt w i = H.inc (w.edgeList[i]) := by simp [incSetAt, List.getElem?_eq_getElem hi]
private lemma partSetAt_zero {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : partSetAt w 0 = S.1 := by cases w <;> rfl
private lemma partSetAt_length {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') : partSetAt w w.length = S'.1 := by
  induction w with | nil => rfl | cons _ _ _ _ _ ih => exact ih

private lemma partSetAt_nonempty {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') {i : ℕ} (hi : i ≤ w.length) : (partSetAt w i).Nonempty := by
  have hi' : i < w.parts.length := by rw [ExactWalk.length_parts]; omega
  rw [partSetAt_eq_getElem w hi']; exact nonempty_of_mem_unifiedIndex (w.parts[i]'hi').2

private lemma step_partSetAt_spec {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    (w : ExactWalk H S S') {i : ℕ} (hi : i < w.length) :
    Disjoint (partSetAt w i) (partSetAt w (i + 1)) ∧
      (let _ := Classical.decEq V; partSetAt w i ∪ partSetAt w (i + 1)) = incSetAt w i := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons S₀ S₁ S₂ e₀ he₀ hd₀ hu₀ rest ih =>
    cases i with
    | zero =>
      have hp1 : partSetAt (ExactWalk.cons e₀ he₀ hd₀ hu₀ rest) 1 = S₁.1 := partSetAt_zero rest
      rw [partSetAt_zero, hp1]; exact ⟨hd₀, hu₀⟩
    | succ _ => exact ih (Nat.lt_of_succ_lt_succ hi)

private lemma partSetAt_pairwise_disjoint {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    {w : ExactWalk H S S'} (hpw : w.parts.Pairwise (fun A B ↦ Disjoint A.1 B.1))
    {i j : ℕ} (hi : i ≤ w.length) (hj : j ≤ w.length) (hij : i ≠ j) :
    Disjoint (partSetAt w i) (partSetAt w j) := by
  have hi' : i < w.parts.length := by rw [ExactWalk.length_parts]; omega
  have hj' : j < w.parts.length := by rw [ExactWalk.length_parts]; omega
  rw [partSetAt_eq_getElem w hi', partSetAt_eq_getElem w hj']
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hpw i j hi' hj' hlt
  · exact (List.pairwise_iff_getElem.mp hpw j i hj' hi' hgt).symm

/-- Every unified path is a simple multi-hypergraph. -/
theorem IsUnifiedPathArrangement.isSimple {H : MultiHypergraph V E} {S S' : unifiedIndex H}
    {w : ExactWalk H S S'} (hw : IsUnifiedPathArrangement H w) : IsSimple H := by
  classical
  rcases hw with ⟨_, _, hpw, _, hedges, _⟩
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hedges e).mpr he)
    have hi' : i < w.length := by rwa [ExactWalk.length_edgeList] at hi
    have hsp := step_partSetAt_spec w hi'
    rw [Subsingleton.elim (Classical.decEq V) inferInstance, incSetAt_eq_getElem w hi] at hsp
    rw [← hsp.2, Finset.card_union_of_disjoint hsp.1]
    exact Nat.add_le_add (Finset.card_pos.mpr (partSetAt_nonempty w hi'.le))
      (Finset.card_pos.mpr (partSetAt_nonempty w (Nat.succ_le_of_lt hi')))
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((hedges e₁).mpr he₁)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((hedges e₂).mpr he₂)
    by_contra hij_ne
    have hsep : ∀ a b : ℕ, (ha : a < w.edgeList.length) → (hb : b < w.edgeList.length) →
        a < b → H.inc w.edgeList[a] ≠ H.inc w.edgeList[b] := by
      intro a b ha hb hab heq_ab
      have ha' : a < w.length := by rwa [ExactWalk.length_edgeList] at ha
      have hb' : b < w.length := by rwa [ExactWalk.length_edgeList] at hb
      have hsa := step_partSetAt_spec w ha'; have hsb := step_partSetAt_spec w hb'
      rw [Subsingleton.elim (Classical.decEq V) inferInstance, incSetAt_eq_getElem w ha] at hsa
      rw [Subsingleton.elim (Classical.decEq V) inferInstance, incSetAt_eq_getElem w hb] at hsb
      have hd : Disjoint (partSetAt w a) (partSetAt w b ∪ partSetAt w (b + 1)) :=
        Finset.disjoint_union_right.mpr
          ⟨partSetAt_pairwise_disjoint hpw ha'.le hb'.le (by omega),
           partSetAt_pairwise_disjoint hpw ha'.le (Nat.succ_le_of_lt hb') (by omega)⟩
      rw [hsb.2, ← heq_ab, ← hsa.2] at hd
      obtain ⟨x, hx⟩ := partSetAt_nonempty w ha'.le
      exact Finset.disjoint_left.mp hd hx (Finset.subset_union_left hx)
    rcases lt_or_gt_of_ne (fun h : i = j ↦ hij_ne (by subst h; rfl)) with hlt | hgt
    · exact hsep i j hi hj hlt heq
    · exact hsep j i hj hi hgt heq.symm

private lemma fin_perm_eq_id_or_rev {n : ℕ} (hn : 2 ≤ n) (σ : Fin n ≃ Fin n)
    (hadj : ∀ k : ℕ, (hk : k + 1 < n) →
      (σ ⟨k, by omega⟩ : ℕ) + 1 = (σ ⟨k + 1, hk⟩ : ℕ) ∨
      (σ ⟨k + 1, hk⟩ : ℕ) + 1 = (σ ⟨k, by omega⟩ : ℕ)) :
    (∀ i : Fin n, σ i = i) ∨ (∀ i : Fin n, σ i = Fin.rev i) := by
  have hid_of_zero : ∀ (τ : Fin n ≃ Fin n),
      (∀ k : ℕ, (hk : k + 1 < n) →
        (τ ⟨k, by omega⟩ : ℕ) + 1 = (τ ⟨k + 1, hk⟩ : ℕ) ∨
        (τ ⟨k + 1, hk⟩ : ℕ) + 1 = (τ ⟨k, by omega⟩ : ℕ)) →
      (τ ⟨0, by omega⟩ : ℕ) = 0 → ∀ i : Fin n, τ i = i := by
    intro τ hτ h0 ⟨m, hm⟩
    induction m using Nat.strongRecOn with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm0; · exact Fin.ext h0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hk_eq : (τ ⟨k, by omega⟩ : ℕ) = k :=
        congrArg Fin.val (ih k (Nat.lt_succ_self k) (by omega))
      rcases hτ k hm with hup | hdn
      · exact Fin.ext (by rw [← hup, hk_eq])
      · exfalso; rcases eq_or_ne k 0 with rfl | hk0; · omega
        have hkprev : (τ ⟨k - 1, by omega⟩ : ℕ) = k - 1 :=
          congrArg Fin.val (ih (k - 1) (by omega) (by omega))
        have : k + 1 = k - 1 := congrArg Fin.val
          (τ.injective (Fin.ext (by omega : (τ ⟨k + 1, hm⟩ : ℕ) = τ ⟨k - 1, _⟩)))
        omega
  obtain ⟨m₀, hm₀, hm₀_eq⟩ : ∃ m₀ : ℕ, ∃ hm₀ : m₀ < n, (σ ⟨m₀, hm₀⟩ : ℕ) = 0 :=
    ⟨(σ.symm ⟨0, by omega⟩).val, (σ.symm ⟨0, by omega⟩).isLt, by simp⟩
  by_cases hm0 : m₀ = 0; · subst hm0; exact Or.inl (hid_of_zero σ hadj hm₀_eq)
  by_cases hmlast : m₀ = n - 1
  · right
    let revEquiv : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
    let τ : Fin n ≃ Fin n := revEquiv.trans σ
    have hτ_adj : ∀ k : ℕ, (hk : k + 1 < n) →
        (τ ⟨k, by omega⟩ : ℕ) + 1 = (τ ⟨k + 1, hk⟩ : ℕ) ∨
        (τ ⟨k + 1, hk⟩ : ℕ) + 1 = (τ ⟨k, by omega⟩ : ℕ) := fun k hk ↦ by
      have h := hadj (n - 2 - k) (by omega)
      rw [show (⟨n - 2 - k, by omega⟩ : Fin n) = Fin.rev ⟨k + 1, hk⟩ by ext; simp [Fin.rev]; omega,
        show (⟨n - 2 - k + 1, by omega⟩ : Fin n) = Fin.rev ⟨k, by omega⟩ by
          ext; simp [Fin.rev]; omega] at h
      exact h.symm
    have hτ0 : (τ ⟨0, by omega⟩ : ℕ) = 0 := by
      have hr0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨m₀, hm₀⟩ := by ext; simp [Fin.rev, hmlast]
      simpa [τ, revEquiv, hr0] using hm₀_eq
    exact fun i ↦ by simpa [τ, revEquiv] using hid_of_zero τ hτ_adj hτ0 (Fin.rev i)
  · exfalso
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hprev := hadj p (by omega); have hnext := hadj (p + 1) (by omega)
    rw [hm₀_eq] at hprev hnext
    have hv1 : (σ ⟨p, by omega⟩ : ℕ) = 1 := by omega
    have hv2 : (σ ⟨p + 1 + 1, by omega⟩ : ℕ) = 1 := by omega
    have : p = p + 1 + 1 := congrArg Fin.val (σ.injective (Fin.ext (hv1.trans hv2.symm)))
    omega

private lemma exactWalk_eq_of_parts_eq_and_edgeList_eq {H : MultiHypergraph V E}
    {S S' : unifiedIndex H} (w₁ w₂ : ExactWalk H S S')
    (hp : w₁.parts = w₂.parts) (he : w₁.edgeList = w₂.edgeList) : w₁ = w₂ := by
  induction w₁ with
  | nil => cases w₂ with | nil => rfl | cons _ _ _ _ _ => simp at he
  | @cons S₀ S₁ S₂ e₁ he₁ hd₁ hu₁ r₁ ih =>
    cases w₂ with
    | nil => simp at he
    | @cons _ T₁ _ e₂ he₂ hd₂ hu₂ r₂ =>
      rcases List.cons.inj he with ⟨rfl, he_rest⟩
      have htail : r₁.parts = r₂.parts := (List.cons.inj hp).2
      have hS₁ : S₁ = T₁ := by
        have h1 : r₁.parts.head r₁.parts_ne_nil = S₁ := by cases r₁ <;> rfl
        have h2 : r₂.parts.head r₂.parts_ne_nil = T₁ := by cases r₂ <;> rfl
        rw [← h1, ← h2]; congr 1
      subst hS₁; rw [ih r₂ htail he_rest]

/-- **Uniqueness of Unified-Path Arrangements (Lemma 5.1)**: if `w₁` and `w₂` are two
unified-path arrangements of the same hypergraph `H`, then `w₂` equals either `w₁` or `w₁.reverse`.
-/
theorem isUnifiedPathArrangement_eq_or_eq_reverse {H : MultiHypergraph V E}
    {S₁ S₁' S₂ S₂' : unifiedIndex H} {w₁ : ExactWalk H S₁ S₁'} {w₂ : ExactWalk H S₂ S₂'}
    (hw₁ : IsUnifiedPathArrangement H w₁) (hw₂ : IsUnifiedPathArrangement H w₂) :
    (∃ (h : S₁ = S₂) (h' : S₁' = S₂'), h ▸ h' ▸ w₁ = w₂) ∨
      (∃ (h : S₁' = S₂) (h' : S₁ = S₂'), h ▸ h' ▸ w₁.reverse = w₂) := by
  classical
  have hsame_edges : ∀ {A₁ A₁' A₂ A₂' : unifiedIndex H}
      (p₁ : ExactWalk H A₁ A₁') (p₂ : ExactWalk H A₂ A₂'),
      IsUnifiedPathArrangement H p₁ → IsUnifiedPathArrangement H p₂ →
      p₁.edgeList = p₂.edgeList → ∃ (h : A₁ = A₂) (h' : A₁' = A₂'), h ▸ h' ▸ p₁ = p₂ := by
    intro A₁ A₁' A₂ A₂' p₁ p₂ hp₁ hp₂ hedges_eq
    have hlen : p₁.length = p₂.length := by
      rw [← ExactWalk.length_edgeList p₁, ← ExactWalk.length_edgeList p₂, hedges_eq]
    have hinc_eq : ∀ i : ℕ, incSetAt p₁ i = incSetAt p₂ i := fun i ↦ by simp [incSetAt, hedges_eq]
    have hinter_one : ∀ {B B' : unifiedIndex H} (q : ExactWalk H B B'),
        2 ≤ q.length → q.parts.Pairwise (fun A C ↦ Disjoint A.1 C.1) →
        incSetAt q 0 ∩ incSetAt q 1 = partSetAt q 1 := by
      intro B B' q hq2 hqpw
      have hs0 := step_partSetAt_spec q (by omega : 0 < q.length)
      have hs1 := step_partSetAt_spec q (by omega : 1 < q.length)
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hs0 hs1
      have hd02 := partSetAt_pairwise_disjoint hqpw (by omega) (by omega) (by decide : 0 ≠ 2)
      rw [← hs0.2, ← hs1.2]; ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h01, h12⟩ ↦ h01.elim (fun h0 ↦ h12.elim id fun h2 ↦
          (Finset.disjoint_left.mp hd02 h0 h2).elim) id, fun h1 ↦ ⟨Or.inr h1, Or.inl h1⟩⟩
    have hpart1 : partSetAt p₁ 1 = partSetAt p₂ 1 := by
      rw [← hinter_one p₁ hp₁.1 hp₁.2.2.1, ← hinter_one p₂ (hlen ▸ hp₁.1) hp₂.2.2.1,
        hinc_eq 0, hinc_eq 1]
    have hpart0 : partSetAt p₁ 0 = partSetAt p₂ 0 := by
      have hp1_pos : 0 < p₁.length := lt_of_lt_of_le (by decide) hp₁.1
      have hp2_pos : 0 < p₂.length := hlen ▸ hp1_pos
      have hs1 := step_partSetAt_spec p₁ hp1_pos
      have hs2 := step_partSetAt_spec p₂ hp2_pos
      rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hs1 hs2
      rw [show partSetAt p₁ 0 = incSetAt p₁ 0 \ partSetAt p₁ 1 by
            rw [← hs1.2, Finset.union_sdiff_cancel_right hs1.1],
        show partSetAt p₂ 0 = incSetAt p₂ 0 \ partSetAt p₂ 1 by
            rw [← hs2.2, Finset.union_sdiff_cancel_right hs2.1], hinc_eq 0, hpart1]
    have hparts_all : ∀ k ≤ p₁.length, partSetAt p₁ k = partSetAt p₂ k := by
      intro k hk; induction k with
      | zero => exact hpart0
      | succ m ihm =>
        have hs1 := step_partSetAt_spec p₁ (by omega : m < p₁.length)
        have hs2 := step_partSetAt_spec p₂ (by omega : m < p₂.length)
        rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hs1 hs2
        rw [show partSetAt p₁ (m + 1) = incSetAt p₁ m \ partSetAt p₁ m by
              rw [← hs1.2, Finset.union_sdiff_cancel_left hs1.1],
          show partSetAt p₂ (m + 1) = incSetAt p₂ m \ partSetAt p₂ m by
              rw [← hs2.2, Finset.union_sdiff_cancel_left hs2.1],
          hinc_eq m, ihm (by omega)]
    have hA : A₁ = A₂ := Subtype.ext (by simpa [partSetAt_zero] using hparts_all 0 (Nat.zero_le _))
    have hA' : A₁' = A₂' := Subtype.ext <| by
      have h := hparts_all p₁.length le_rfl; rwa [partSetAt_length, hlen, partSetAt_length] at h
    subst hA hA'
    refine ⟨rfl, rfl, exactWalk_eq_of_parts_eq_and_edgeList_eq p₁ p₂ ?_ hedges_eq⟩
    refine List.ext_getElem (by rw [ExactWalk.length_parts, ExactWalk.length_parts, hlen])
      fun k hk1 hk2 ↦ Subtype.ext ?_
    have h := hparts_all k (by rw [ExactWalk.length_parts] at hk1; omega)
    rwa [partSetAt_eq_getElem p₁ hk1, partSetAt_eq_getElem p₂ hk2] at h
  have hlen12 : w₁.length = w₂.length := by
    have hc1 : #w₁.edgeList.toFinset = #H.edges := by
      congr 1; ext e; rw [List.mem_toFinset]; exact hw₁.2.2.2.2.1 e
    have hc2 : #w₂.edgeList.toFinset = #H.edges := by
      congr 1; ext e; rw [List.mem_toFinset]; exact hw₂.2.2.2.2.1 e
    rw [List.toFinset_card_of_nodup hw₁.2.2.2.1, ExactWalk.length_edgeList] at hc1
    rw [List.toFinset_card_of_nodup hw₂.2.2.2.1, ExactWalk.length_edgeList] at hc2
    exact hc1.trans hc2.symm
  have hlen_el1 : w₁.edgeList.length = w₁.length := w₁.length_edgeList
  have hlen_el2 : w₂.edgeList.length = w₁.length := w₂.length_edgeList.trans hlen12.symm
  have hmem1 : ∀ k : Fin w₁.length, w₂.edgeList[k.val]'(by omega) ∈ w₁.edgeList := fun k ↦
    (hw₁.2.2.2.2.1 _).mpr ((hw₂.2.2.2.2.1 _).mp (List.getElem_mem _))
  let f : Fin w₁.length → Fin w₁.length := fun k ↦
    ⟨w₁.edgeList.idxOf (w₂.edgeList[k.val]'(by omega)),
      by have := List.idxOf_lt_length_of_mem (hmem1 k); omega⟩
  have hf_spec : ∀ k : Fin w₁.length,
      w₁.edgeList[(f k).val]'(by omega) = w₂.edgeList[k.val]'(by omega) :=
    fun k ↦ List.getElem_idxOf _
  have hf_inj : Function.Injective f := fun k₁ k₂ hfk ↦ Fin.ext <|
    (hw₂.2.2.2.1.getElem_inj_iff (hi := by omega) (hj := by omega)).mp <| by
      rw [← hf_spec k₁, ← hf_spec k₂]; simp [hfk]
  let σ : Fin w₁.length ≃ Fin w₁.length :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ_adj : ∀ k : ℕ, (hk : k + 1 < w₁.length) →
      (σ ⟨k, by omega⟩ : ℕ) + 1 = (σ ⟨k + 1, hk⟩ : ℕ) ∨
      (σ ⟨k + 1, hk⟩ : ℕ) + 1 = (σ ⟨k, by omega⟩ : ℕ) := by
    intro k hk
    have hs2_k := step_partSetAt_spec w₂ (by omega : k < w₂.length)
    have hs2_k1 := step_partSetAt_spec w₂ (by omega : k + 1 < w₂.length)
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hs2_k hs2_k1
    obtain ⟨x, hx⟩ := partSetAt_nonempty w₂ (by omega : k + 1 ≤ w₂.length)
    set i := (σ ⟨k, by omega⟩ : ℕ); set j := (σ ⟨k + 1, hk⟩ : ℕ)
    have hi_lt : i < w₁.length := (σ ⟨k, by omega⟩).isLt
    have hj_lt : j < w₁.length := (σ ⟨k + 1, hk⟩).isLt
    have hij_ne : i ≠ j := fun h ↦ by
      have : k = k + 1 := congrArg Fin.val (σ.injective (Fin.ext h)); omega
    have hsi := step_partSetAt_spec w₁ hi_lt; have hsj := step_partSetAt_spec w₁ hj_lt
    rw [Subsingleton.elim (Classical.decEq V) inferInstance] at hsi hsj
    have hxi : x ∈ partSetAt w₁ i ∪ partSetAt w₁ (i + 1) := by
      have hinc_i : H.inc (w₁.edgeList[i]'(by omega)) = H.inc (w₂.edgeList[k]'(by omega)) :=
        congrArg H.inc (hf_spec ⟨k, by omega⟩)
      rw [hsi.2, incSetAt_eq_getElem w₁ (by omega), hinc_i,
        ← incSetAt_eq_getElem w₂ (by omega), ← hs2_k.2]
      exact Finset.subset_union_right hx
    have hxj : x ∈ partSetAt w₁ j ∪ partSetAt w₁ (j + 1) := by
      have hinc_j : H.inc (w₁.edgeList[j]'(by omega)) = H.inc (w₂.edgeList[k + 1]'(by omega)) :=
        congrArg H.inc (hf_spec ⟨k + 1, hk⟩)
      rw [hsj.2, incSetAt_eq_getElem w₁ (by omega), hinc_j,
        ← incSetAt_eq_getElem w₂ (by omega), ← hs2_k1.2]
      exact Finset.subset_union_left hx
    by_contra hnot; push Not at hnot
    exact Finset.disjoint_left.mp (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr
        ⟨partSetAt_pairwise_disjoint hw₁.2.2.1 hi_lt.le hj_lt.le hij_ne,
         partSetAt_pairwise_disjoint hw₁.2.2.1 hi_lt.le (by omega) hnot.2.symm⟩,
       Finset.disjoint_union_right.mpr
        ⟨partSetAt_pairwise_disjoint hw₁.2.2.1 (by omega) hj_lt.le hnot.1,
         partSetAt_pairwise_disjoint hw₁.2.2.1 (by omega) (by omega) (by omega)⟩⟩) hxi hxj
  rcases fin_perm_eq_id_or_rev hw₁.1 σ hσ_adj with hid | hrev
  · left; refine hsame_edges w₁ w₂ hw₁ hw₂ (List.ext_getElem (hlen_el1.trans hlen_el2.symm) ?_)
    intro k hk1 hk2
    have hfk : (f ⟨k, by omega⟩).val = k := by
      have := congrArg Fin.val (hid ⟨k, by omega⟩)
      simpa [σ, Equiv.ofBijective_apply] using this
    simpa [hfk] using hf_spec ⟨k, by omega⟩
  · right
    refine hsame_edges w₁.reverse w₂ hw₁.reverse hw₂
      (List.ext_getElem (by rw [ExactWalk.length_edgeList, ExactWalk.length_reverse, hlen_el2]) ?_)
    intro k hk1 hk2
    have hrevk : (f ⟨k, by omega⟩).val = w₁.length - 1 - k := by
      have := congrArg Fin.val (hrev ⟨k, by omega⟩)
      simp only [σ, Equiv.ofBijective_apply, Fin.val_rev] at this; omega
    have hget_rev : w₁.reverse.edgeList[k]'hk1 = w₁.edgeList[w₁.length - 1 - k]'(by omega) := by
      simp only [ExactWalk.edgeList_reverse, List.getElem_reverse, hlen_el1]
    rw [hget_rev]; simpa [hrevk] using hf_spec ⟨k, by omega⟩

end GirthAndUnifiedPaths

end Papers.arxiv_2411_07214
