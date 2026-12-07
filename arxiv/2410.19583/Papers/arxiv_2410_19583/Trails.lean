module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Hindrance from a wasteful
   partial linkage", arXiv:2410.19583v2, https://arxiv.org/abs/2410.19583. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic

import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Strict In-Neighbourhoods, Directed Trails, Paths, and Trail Families

Core definitions and APIs for strict set in-neighbourhoods, directed trails, paths, endpoint
restrictions, initial-segment truncations, and disjoint / $v$-joint trail families for Attila Joó,
*Hindrance from a wasteful partial linkage* (`arXiv:2410.19583v2`, Section 2), formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_19583.strictInNeigh`: strict set in-neighbourhood $N^-_D(U)$.
- `Papers.arxiv_2410_19583.Trail`: nonempty finite vertex sequence representing a trail,
  with `verts`, `ofList`, `trivial`, `inVert`, `terVert`, `IsTrivial`, `arcList`, `vertSet`,
  `arcSet`, `interiorVerts`, `snoc`, `prefixUpTo`, `firstIndexIn`, and `initialSegmentTo`.
- `Papers.arxiv_2410_19583.IsNontrivialTrail`, `IsTrail`, `IsXYTrail`, `IsPath`, `IsXYPath`:
  digraph trail and path predicates with prefix, truncation, monotonicity, and extension lemmas.
- `Papers.arxiv_2410_19583.inSet`, `terSet`, `trailVertSet`, `trailArcSet`, `AreDisjoint`,
  `IsVJoint`, `LinksOnto`: operations and disjointness predicates on sets of trails.

## Source correspondence

- Section 2 (`arXiv:2410.19583v2`): strict in-neighbourhood (`strictInNeigh`), trails and paths
  (`Trail`, `IsNontrivialTrail`, `IsTrail`, `IsXYTrail`, `IsPath`, `IsXYPath`), initial
  segments (`Trail.initialSegmentTo`), and trail families (`inSet`, `terSet`, `trailVertSet`,
  `trailArcSet`, `AreDisjoint`, `IsVJoint`, `LinksOnto`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_19583

open Cardinal Set

universe u

/-! ### 1. Strict Set In-Neighbourhood -/

section StrictInNeigh

variable {V : Type u}

/-- The strict set in-neighbourhood $N^-_D(U) := \{v \in V \setminus U \mid \exists w \in U,
D.\mathrm{Adj}\ v\ w\}$ of a vertex set `U` in a digraph `D`. -/
def strictInNeigh (D : Digraph V) (U : Set V) : Set V :=
  {v : V | v ∉ U ∧ ∃ w ∈ U, D.Adj v w}

/-- Definitional unfolding of `strictInNeigh`. -/
lemma strictInNeigh_def (D : Digraph V) (U : Set V) :
    strictInNeigh D U = {v : V | v ∉ U ∧ ∃ w ∈ U, D.Adj v w} := rfl

/-- Membership characterization for `strictInNeigh`. -/
@[simp, grind =] theorem mem_strictInNeigh_iff {D : Digraph V} {U : Set V} {v : V} :
    v ∈ strictInNeigh D U ↔ v ∉ U ∧ ∃ w ∈ U, D.Adj v w := Iff.rfl

/-- `strictInNeigh D U` is disjoint from `U`. -/
theorem strictInNeigh_disjoint (D : Digraph V) (U : Set V) : Disjoint (strictInNeigh D U) U :=
  Set.disjoint_left.mpr fun _ hv ↦ hv.1

/-- Any vertex in `strictInNeigh D U` does not belong to `U`. -/
theorem notMem_of_mem_strictInNeigh {D : Digraph V} {U : Set V} {v : V}
    (hv : v ∈ strictInNeigh D U) : v ∉ U := hv.1

/-- `strictInNeigh` is monotone in the digraph `D`. -/
theorem strictInNeigh_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (U : Set V) :
    strictInNeigh D₁ U ⊆ strictInNeigh D₂ U :=
  fun _ ⟨hn, w, hw, hadj⟩ ↦ ⟨hn, w, hw, hle hadj⟩

/-- The strict in-neighbourhood of `∅` is empty. -/
@[simp] theorem strictInNeigh_empty (D : Digraph V) : strictInNeigh D ∅ = ∅ := by
  ext v; simp

end StrictInNeigh

/-! ### 2. Trails, Paths, Endpoints, and Trail Families -/

section Trails

/-- A finite nonempty sequence of vertices $(v_0, v_1, \dots, v_n)$ representing a candidate
directed trail (either trivial when `tail = []`, or non-trivial when `tail ≠ []`). -/
@[ext]
structure Trail (V : Type u) where
  /-- The initial vertex $v_0$ of the trail. -/
  head : V
  /-- The remaining vertices $(v_1, \dots, v_n)$ of the trail. -/
  tail : List V := []

namespace Trail

variable {V : Type u}

/-- The underlying nonempty list of vertices `T.head :: T.tail` of a trail `T`. -/
def verts (T : Trail V) : List V := T.head :: T.tail

/-- Definitional unfolding of `Trail.verts`. -/
lemma verts_def (T : Trail V) : T.verts = T.head :: T.tail := rfl

/-- The vertex list of any trail is nonempty. -/
@[simp] theorem verts_ne_nil (T : Trail V) : T.verts ≠ [] := List.cons_ne_nil _ _

/-- Every trail has at least one vertex. -/
@[simp] theorem verts_pos_length (T : Trail V) : 0 < T.verts.length := by
  simp [verts_def]

/-- Two trails are equal if and only if they have the same vertex list. -/
theorem ext_verts {T₁ T₂ : Trail V} (h : T₁.verts = T₂.verts) : T₁ = T₂ := by
  rcases T₁ with ⟨h₁, t₁⟩
  rcases T₂ with ⟨h₂, t₂⟩
  simp only [verts_def, List.cons.injEq] at h
  exact congrArg₂ Trail.mk h.1 h.2

/-- Equality of trails reduces to equality of their vertex lists. -/
@[simp] theorem verts_inj {T₁ T₂ : Trail V} : T₁.verts = T₂.verts ↔ T₁ = T₂ :=
  ⟨ext_verts, congrArg verts⟩

/-- Construct a `Trail V` from a nonempty vertex list `l`. -/
def ofList (l : List V) (hl : l ≠ []) : Trail V := ⟨l.head hl, l.tail⟩

/-- Definitional unfolding of `Trail.ofList`. -/
lemma ofList_def (l : List V) (hl : l ≠ []) : ofList l hl = ⟨l.head hl, l.tail⟩ := rfl

/-- The vertex list of `Trail.ofList l hl` is `l`. -/
@[simp] theorem verts_ofList (l : List V) (hl : l ≠ []) : (ofList l hl).verts = l := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a t => rfl

/-- Rebuilding a trail from `T.verts` recovers `T`. -/
@[simp] theorem ofList_verts (T : Trail V) : ofList T.verts T.verts_ne_nil = T := rfl

/-- The trivial single-vertex trail at `v`. -/
def trivial (v : V) : Trail V := ⟨v, []⟩

/-- Definitional unfolding of `Trail.trivial`. -/
lemma trivial_def (v : V) : trivial v = ⟨v, []⟩ := rfl

/-- The vertex list of `Trail.trivial v` is `[v]`. -/
@[simp] theorem verts_trivial (v : V) : (trivial v).verts = [v] := rfl

/-- `Trail.trivial` is injective. -/
theorem trivial_injective : Function.Injective (trivial (V := V)) := by
  intro u v h; exact congrArg Trail.head h

/-- Two trivial trails are equal iff their vertices are equal. -/
@[simp] theorem trivial_inj {u v : V} : trivial u = trivial v ↔ u = v :=
  trivial_injective.eq_iff

/-- The initial vertex $\mathsf{in}(T) = v_0$ of a trail `T`. -/
def inVert (T : Trail V) : V := T.head

/-- Definitional unfolding of `Trail.inVert`. -/
lemma inVert_def (T : Trail V) : T.inVert = T.head := rfl

/-- `T.inVert` equals the head of `T.verts`. -/
theorem inVert_eq_head (T : Trail V) : T.inVert = T.verts.head T.verts_ne_nil := rfl

/-- `T.inVert` equals `T.verts[0]`. -/
theorem inVert_eq_verts_zero (T : Trail V) : T.inVert = T.verts[0]'(T.verts_pos_length) := rfl

/-- The initial vertex of `Trail.trivial v` is `v`. -/
@[simp, grind =] theorem inVert_trivial (v : V) : (trivial v).inVert = v := rfl

/-- The terminal vertex $\mathsf{ter}(T) = v_n$ of a trail `T`. -/
def terVert (T : Trail V) : V := T.verts.getLast T.verts_ne_nil

/-- Definitional unfolding of `Trail.terVert`. -/
lemma terVert_def (T : Trail V) : T.terVert = T.verts.getLast T.verts_ne_nil := rfl

/-- The terminal vertex of `Trail.trivial v` is `v`. -/
@[simp, grind =] theorem terVert_trivial (v : V) : (trivial v).terVert = v := rfl

/-- `T.terVert` equals `T.verts[T.verts.length - 1]`. -/
theorem terVert_eq_getLast_idx (T : Trail V) :
    T.terVert = T.verts[T.verts.length - 1]'(Nat.sub_lt T.verts_pos_length Nat.one_pos) := by
  rw [terVert_def, List.getLast_eq_getElem]

/-- A trail `T` is trivial if it consists of a single vertex (`T.verts.length = 1`). -/
def IsTrivial (T : Trail V) : Prop := T.verts.length = 1

/-- Definitional unfolding of `Trail.IsTrivial`. -/
lemma isTrivial_def (T : Trail V) : T.IsTrivial = (T.verts.length = 1) := rfl

/-- A trail is trivial iff its tail is empty. -/
theorem isTrivial_iff_tail_nil (T : Trail V) : T.IsTrivial ↔ T.tail = [] := by
  simp [IsTrivial, verts_def]

/-- A trail is trivial iff it equals `Trail.trivial v` for some `v`. -/
theorem isTrivial_iff_exists (T : Trail V) : T.IsTrivial ↔ ∃ v : V, T = trivial v := by
  rw [isTrivial_iff_tail_nil]
  constructor
  · intro ht; exact ⟨T.head, Trail.ext rfl ht⟩
  · rintro ⟨v, rfl⟩; rfl

/-- Every `Trail.trivial v` is trivial. -/
theorem isTrivial_trivial (v : V) : (trivial v).IsTrivial := rfl

/-- For a trivial trail, initial and terminal vertices coincide. -/
theorem inVert_eq_terVert_of_isTrivial {T : Trail V} (h : T.IsTrivial) : T.inVert = T.terVert := by
  obtain ⟨v, rfl⟩ := (isTrivial_iff_exists T).mp h
  rfl

/-- The sequence of consecutive directed arcs $(v_0 v_1, \dots, v_{n-1} v_n)$ of `T`. -/
def arcList (T : Trail V) : List (V × V) := T.verts.zip T.verts.tail

/-- Definitional unfolding of `Trail.arcList`. -/
lemma arcList_def (T : Trail V) : T.arcList = T.verts.zip T.verts.tail := rfl

/-- A trivial trail has empty arc list. -/
@[simp] theorem arcList_trivial (v : V) : (trivial v).arcList = [] := rfl

/-- The vertex set $V(T)$ of a trail `T`. -/
def vertSet (T : Trail V) : Set V := {x : V | x ∈ T.verts}

/-- Definitional unfolding of `Trail.vertSet`. -/
lemma vertSet_def (T : Trail V) : T.vertSet = {x : V | x ∈ T.verts} := rfl

/-- Membership characterization for `Trail.vertSet`. -/
@[simp, grind =] theorem mem_vertSet_iff {T : Trail V} {x : V} : x ∈ T.vertSet ↔ x ∈ T.verts :=
  Iff.rfl

/-- The vertex set of `Trail.trivial v` is `{v}`. -/
@[simp] theorem vertSet_trivial (v : V) : (trivial v).vertSet = {v} := by
  ext x; simp [verts_trivial]

/-- The initial vertex of `T` belongs to `T.vertSet`. -/
theorem inVert_mem_vertSet (T : Trail V) : T.inVert ∈ T.vertSet := by
  rw [mem_vertSet_iff, inVert_def, verts_def]; exact List.mem_cons_self

/-- The terminal vertex of `T` belongs to `T.vertSet`. -/
theorem terVert_mem_vertSet (T : Trail V) : T.terVert ∈ T.vertSet := by
  rw [mem_vertSet_iff, terVert_def]; exact List.getLast_mem _

/-- The arc set $E(T)$ of a trail `T`. -/
def arcSet (T : Trail V) : Set (V × V) := {e : V × V | e ∈ T.arcList}

/-- Definitional unfolding of `Trail.arcSet`. -/
lemma arcSet_def (T : Trail V) : T.arcSet = {e : V × V | e ∈ T.arcList} := rfl

/-- Membership characterization for `Trail.arcSet`. -/
@[simp, grind =] theorem mem_arcSet_iff {T : Trail V} {e : V × V} : e ∈ T.arcSet ↔ e ∈ T.arcList :=
  Iff.rfl

/-- The arc set of `Trail.trivial v` is empty. -/
@[simp] theorem arcSet_trivial (v : V) : (trivial v).arcSet = ∅ := by
  ext e; simp [arcSet_def]

/-- Every endpoint of an arc in `T.arcSet` belongs to `T.vertSet`. -/
theorem vertSet_of_mem_arcSet {T : Trail V} {e : V × V} (he : e ∈ T.arcSet) :
    e.1 ∈ T.vertSet ∧ e.2 ∈ T.vertSet := by
  rw [mem_arcSet_iff, arcList_def] at he
  have h1 := List.of_mem_zip he
  exact ⟨h1.1, List.mem_of_mem_tail h1.2⟩

/-- The list of strictly interior vertices $(v_1, \dots, v_{n-1})$ of a trail `T`. -/
def interiorVerts (T : Trail V) : List V := T.tail.dropLast

/-- Definitional unfolding of `Trail.interiorVerts`. -/
lemma interiorVerts_def (T : Trail V) : T.interiorVerts = T.tail.dropLast := rfl

/-- A trivial trail has no interior vertices. -/
@[simp] theorem interiorVerts_trivial (v : V) : (trivial v).interiorVerts = [] := rfl

private lemma mem_dropLast_iff_exists_getElem {l : List V} {x : V} :
    x ∈ l.dropLast ↔ ∃ (j : ℕ) (hj : j + 1 < l.length), l[j] = x := by
  rw [List.dropLast_eq_take, List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, hxj⟩
    have hj' : j + 1 < l.length := by omega
    exact ⟨j, hj', hxj⟩
  · rintro ⟨j, hj, hxj⟩
    exact ⟨j, by omega, hxj⟩

/-- Index characterization of membership in `T.interiorVerts`: `x ∈ T.interiorVerts` iff `x`
appears at some strictly interior index `0 < i` with `i + 1 < T.verts.length`. -/
theorem mem_interiorVerts_iff {T : Trail V} {x : V} :
    x ∈ T.interiorVerts ↔
      ∃ (i : ℕ), 0 < i ∧ ∃ (_ : i + 1 < T.verts.length), T.verts[i] = x := by
  rw [interiorVerts_def, mem_dropLast_iff_exists_getElem]
  constructor
  · rintro ⟨j, hj, hxj⟩
    refine ⟨j + 1, Nat.succ_pos j, ?_, ?_⟩
    · simpa [verts_def] using hj
    · simpa [verts_def] using hxj
  · rintro ⟨i, hi, hi', hxi⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    refine ⟨j, ?_, ?_⟩
    · simp only [verts_def, List.length_cons] at hi'; omega
    · simpa [verts_def] using hxi

/-- Every interior vertex of `T` belongs to `T.verts`. -/
theorem interiorVerts_subset_verts {T : Trail V} {x : V} (hx : x ∈ T.interiorVerts) :
    x ∈ T.verts := by
  rw [verts_def]
  exact List.mem_cons_of_mem _ (List.dropLast_subset _ hx)

/-- Extend a trail `T` forward by appending one vertex `v`. -/
def snoc (T : Trail V) (v : V) : Trail V := ⟨T.head, T.tail ++ [v]⟩

/-- The vertex list of `T.snoc v` is `T.verts ++ [v]`. -/
@[simp] theorem verts_snoc (T : Trail V) (v : V) : (T.snoc v).verts = T.verts ++ [v] := rfl

/-- Extending a trail preserves its initial vertex. -/
@[simp] theorem inVert_snoc (T : Trail V) (v : V) : (T.snoc v).inVert = T.inVert := rfl

/-- The terminal vertex of `T.snoc v` is `v`. -/
@[simp] theorem terVert_snoc (T : Trail V) (v : V) : (T.snoc v).terVert = v := by
  simp [terVert_def, verts_snoc]

/-- The vertex set of `T.snoc v` is `insert v T.vertSet`. -/
theorem vertSet_snoc (T : Trail V) (v : V) : (T.snoc v).vertSet = insert v T.vertSet := by
  ext x; simp [mem_vertSet_iff, verts_snoc, or_comm]

private lemma zip_tail_append_singleton (l : List V) (hl : l ≠ []) (v : V) :
    (l ++ [v]).zip (l ++ [v]).tail = l.zip l.tail ++ [(l.getLast hl, v)] := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.getLast_cons hne]
      rw [← List.cons_append]
      congr 1
      exact ih hne

/-- The arc list of `T.snoc v` appends `(T.terVert, v)` to `T.arcList`. -/
theorem arcList_snoc (T : Trail V) (v : V) :
    (T.snoc v).arcList = T.arcList ++ [(T.terVert, v)] := by
  simpa [arcList_def, verts_snoc, terVert_def] using
    zip_tail_append_singleton T.verts T.verts_ne_nil v

/-- The arc set of `T.snoc v` inserts `(T.terVert, v)` into `T.arcSet`. -/
theorem arcSet_snoc (T : Trail V) (v : V) :
    (T.snoc v).arcSet = insert (T.terVert, v) T.arcSet := by
  ext e; simp [mem_arcSet_iff, arcList_snoc, or_comm]

/-- The prefix of `T` consisting of its first `k + 1` vertices (`T.verts.take (k + 1)`). -/
def prefixUpTo (T : Trail V) (k : ℕ) : Trail V :=
  ofList (T.verts.take (k + 1)) (by simp [verts_def])

/-- The vertex list of `T.prefixUpTo k` is `T.verts.take (k + 1)`. -/
@[simp] theorem verts_prefixUpTo (T : Trail V) (k : ℕ) :
    (T.prefixUpTo k).verts = T.verts.take (k + 1) :=
  verts_ofList _ _

/-- Any prefix `T.prefixUpTo k` has the same initial vertex as `T`. -/
@[simp] theorem inVert_prefixUpTo (T : Trail V) (k : ℕ) : (T.prefixUpTo k).inVert = T.inVert := by
  simp [prefixUpTo, ofList_def, inVert_def, verts_def]

/-- For `k < T.verts.length`, the terminal vertex of `T.prefixUpTo k` is `T.verts[k]`. -/
theorem terVert_prefixUpTo (T : Trail V) {k : ℕ} (hk : k < T.verts.length) :
    (T.prefixUpTo k).terVert = T.verts[k] := by
  rw [terVert_eq_getLast_idx]
  simp [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hk), verts_prefixUpTo]

/-- The vertex list of `T.prefixUpTo k` is a prefix of `T.verts`. -/
theorem verts_prefixUpTo_isPrefix (T : Trail V) (k : ℕ) : (T.prefixUpTo k).verts <+: T.verts := by
  rw [verts_prefixUpTo]; exact List.take_prefix _ _

/-- Every vertex of `T.prefixUpTo k` belongs to `T.vertSet`. -/
theorem vertSet_prefixUpTo_subset (T : Trail V) (k : ℕ) :
    (T.prefixUpTo k).vertSet ⊆ T.vertSet := by
  intro x hx
  rw [mem_vertSet_iff] at hx ⊢
  exact (verts_prefixUpTo_isPrefix T k).subset hx

private lemma take_zip_tail_subset {l : List V} {m : ℕ} :
    (l.take m).zip (l.take m).tail ⊆ l.zip l.tail := by
  intro e he
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he
  have hm : i < (l.take m).length ∧ i < (l.take m).tail.length := by
    rw [List.length_zip] at hi; omega
  have hi1 : i + 1 < (l.take m).length := by rw [List.length_tail] at hm; omega
  have htake_le : (l.take m).length ≤ l.length := List.length_take_le' m l
  have hil : i + 1 < l.length := hi1.trans_le htake_le
  have h1 : (l.take m)[i] = l[i] := List.getElem_take
  have h2 : (l.take m).tail[i]'(hm.2) = l.tail[i]'(by rw [List.length_tail]; omega) := by
    rw [List.getElem_tail, List.getElem_tail, List.getElem_take]
  have hpair : e = (l[i], l.tail[i]'(by rw [List.length_tail]; omega)) := by
    simpa [List.getElem_zip, h1, h2] using hei.symm
  rw [hpair]
  have hi_zip : i < (l.zip l.tail).length := by rw [List.length_zip, List.length_tail]; omega
  simpa [List.getElem_zip] using List.getElem_mem hi_zip

/-- Every arc of `T.prefixUpTo k` belongs to `T.arcSet`. -/
theorem arcSet_prefixUpTo_subset (T : Trail V) (k : ℕ) :
    (T.prefixUpTo k).arcSet ⊆ T.arcSet := by
  intro e he
  rw [mem_arcSet_iff, arcList_def, verts_prefixUpTo] at he
  exact take_zip_tail_subset he

/-- When `T.vertSet` meets `S`, the index of the first vertex of `T` in `S`. -/
noncomputable def firstIndexIn (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty) : ℕ := by
  classical
  have hex : ∃ k : ℕ, ∃ _ : k < T.verts.length, T.verts[k] ∈ S := by
    rcases h with ⟨x, hxT, hxS⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxT
    exact ⟨k, hk, hkx ▸ hxS⟩
  exact Nat.find hex

/-- `T.firstIndexIn S h` is strictly less than `T.verts.length`. -/
theorem firstIndexIn_lt (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty) :
    T.firstIndexIn S h < T.verts.length := by
  classical
  have hex : ∃ k : ℕ, ∃ _ : k < T.verts.length, T.verts[k] ∈ S := by
    rcases h with ⟨x, hxT, hxS⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxT
    exact ⟨k, hk, hkx ▸ hxS⟩
  exact (Nat.find_spec hex).1

/-- The vertex at `T.firstIndexIn S h` lies in `S`. -/
theorem verts_firstIndexIn_mem (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty) :
    T.verts[T.firstIndexIn S h]'(T.firstIndexIn_lt S h) ∈ S := by
  classical
  have hex : ∃ k : ℕ, ∃ _ : k < T.verts.length, T.verts[k] ∈ S := by
    rcases h with ⟨x, hxT, hxS⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxT
    exact ⟨k, hk, hkx ▸ hxS⟩
  exact (Nat.find_spec hex).2

/-- No vertex of `T` strictly before `T.firstIndexIn S h` lies in `S`. -/
theorem verts_notMem_of_lt_firstIndexIn (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty)
    {i : ℕ} (hi : i < T.firstIndexIn S h) :
    T.verts[i]'(hi.trans (T.firstIndexIn_lt S h)) ∉ S := by
  classical
  have hex : ∃ k : ℕ, ∃ _ : k < T.verts.length, T.verts[k] ∈ S := by
    rcases h with ⟨x, hxT, hxS⟩
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxT
    exact ⟨k, hk, hkx ▸ hxS⟩
  intro hmem
  exact Nat.find_min hex hi ⟨hi.trans (T.firstIndexIn_lt S h), hmem⟩

/-- The initial segment of `T` up to its first vertex in `S`. -/
noncomputable def initialSegmentTo (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty) :
    Trail V :=
  T.prefixUpTo (T.firstIndexIn S h)

/-- Definitional unfolding of `Trail.initialSegmentTo`. -/
lemma initialSegmentTo_def (T : Trail V) (S : Set V) (h : (T.vertSet ∩ S).Nonempty) :
    T.initialSegmentTo S h = T.prefixUpTo (T.firstIndexIn S h) := rfl

/-- The initial vertex of `T.initialSegmentTo S h` is `T.inVert`. -/
@[simp] theorem inVert_initialSegmentTo (T : Trail V) (S : Set V)
    (h : (T.vertSet ∩ S).Nonempty) : (T.initialSegmentTo S h).inVert = T.inVert :=
  T.inVert_prefixUpTo _

/-- The terminal vertex of `T.initialSegmentTo S h` lies in `S`. -/
theorem terVert_initialSegmentTo_mem (T : Trail V) (S : Set V)
    (h : (T.vertSet ∩ S).Nonempty) : (T.initialSegmentTo S h).terVert ∈ S := by
  rw [initialSegmentTo_def, terVert_prefixUpTo T (T.firstIndexIn_lt S h)]
  exact T.verts_firstIndexIn_mem S h

/-- The vertex set of `T.initialSegmentTo S h` is contained in `T.vertSet`. -/
theorem vertSet_initialSegmentTo_subset (T : Trail V) (S : Set V)
    (h : (T.vertSet ∩ S).Nonempty) : (T.initialSegmentTo S h).vertSet ⊆ T.vertSet :=
  T.vertSet_prefixUpTo_subset _

/-- The arc set of `T.initialSegmentTo S h` is contained in `T.arcSet`. -/
theorem arcSet_initialSegmentTo_subset (T : Trail V) (S : Set V)
    (h : (T.vertSet ∩ S).Nonempty) : (T.initialSegmentTo S h).arcSet ⊆ T.arcSet :=
  T.arcSet_prefixUpTo_subset _

/-- `T.initialSegmentTo S h` meets `S` solely at its terminal vertex. -/
theorem vertSet_initialSegmentTo_inter (T : Trail V) (S : Set V)
    (h : (T.vertSet ∩ S).Nonempty) :
    (T.initialSegmentTo S h).vertSet ∩ S = {(T.initialSegmentTo S h).terVert} := by
  ext x
  simp only [Set.mem_inter_iff, mem_vertSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxV, hxS⟩
    rw [initialSegmentTo_def, verts_prefixUpTo, List.mem_take_iff_getElem] at hxV
    obtain ⟨i, hi, hix⟩ := hxV
    have hik : i ≤ T.firstIndexIn S h := by
      have : i < min (T.firstIndexIn S h + 1) T.verts.length := hi
      omega
    rcases hik.eq_or_lt with rfl | hlt'
    · rw [← hix, initialSegmentTo_def, terVert_prefixUpTo T (T.firstIndexIn_lt S h)]
    · exact ((T.verts_notMem_of_lt_firstIndexIn S h hlt') (hix ▸ hxS)).elim
  · rintro rfl
    exact ⟨terVert_mem_vertSet _, terVert_initialSegmentTo_mem T S h⟩

end Trail

/-! #### Digraph Trails, Paths, and Endpoint-Restricted Trails -/

section DigraphTrails

variable {V : Type u}

/-- A non-trivial trail $(v_0 v_1, \dots, v_{n-1} v_n)$ ($n \ge 1$) in a digraph `D`:
`2 ≤ T.verts.length`, consecutive vertices are adjacent in `D`, and arcs do not repeat. -/
def IsNontrivialTrail (D : Digraph V) (T : Trail V) : Prop :=
  2 ≤ T.verts.length ∧ T.verts.IsChain D.Adj ∧ T.arcList.Nodup

/-- Definitional unfolding of `IsNontrivialTrail`. -/
lemma isNontrivialTrail_def (D : Digraph V) (T : Trail V) :
    IsNontrivialTrail D T =
      (2 ≤ T.verts.length ∧ T.verts.IsChain D.Adj ∧ T.arcList.Nodup) := rfl

/-- A trail (either trivial or non-trivial) in a digraph `D`. -/
def IsTrail (D : Digraph V) (T : Trail V) : Prop :=
  T.verts.IsChain D.Adj ∧ T.arcList.Nodup

/-- Definitional unfolding of `IsTrail`. -/
lemma isTrail_def (D : Digraph V) (T : Trail V) :
    IsTrail D T = (T.verts.IsChain D.Adj ∧ T.arcList.Nodup) := rfl

/-- `IsTrail D T` holds iff `T` is either trivial or a non-trivial trail in `D`. -/
theorem isTrail_iff_trivial_or_nontrivial (D : Digraph V) (T : Trail V) :
    IsTrail D T ↔ T.IsTrivial ∨ IsNontrivialTrail D T := by
  constructor
  · intro ⟨hch, hnd⟩
    have hpos := T.verts_pos_length
    rcases Nat.eq_or_lt_of_le hpos with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr ⟨h2, hch, hnd⟩
  · rintro (ht | ⟨_, hch, hnd⟩)
    · obtain ⟨v, rfl⟩ := (Trail.isTrivial_iff_exists T).mp ht
      simp [IsTrail, Trail.verts_trivial, Trail.arcList_trivial]
    · exact ⟨hch, hnd⟩

/-- Every trivial trail is a trail in any digraph `D`. -/
@[simp] theorem isTrail_trivial (D : Digraph V) (v : V) : IsTrail D (Trail.trivial v) := by
  simp [IsTrail, Trail.verts_trivial, Trail.arcList_trivial]

/-- Trails are monotone with respect to spanning subdigraph inclusion. -/
theorem IsTrail.mono {D₁ D₂ : Digraph V} {T : Trail V} (hle : D₁ ≤ D₂) (h : IsTrail D₁ T) :
    IsTrail D₂ T :=
  ⟨h.1.imp @hle, h.2⟩

/-- Every arc of a `D`-trail is an arc of `D`. -/
theorem IsTrail.adj_of_mem_arcSet {D : Digraph V} {T : Trail V} (h : IsTrail D T)
    {e : V × V} (he : e ∈ T.arcSet) : D.Adj e.1 e.2 := by
  rw [Trail.mem_arcSet_iff, Trail.arcList_def] at he
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp he
  rw [List.length_zip, List.length_tail] at hi
  have hi1 : i + 1 < T.verts.length := by omega
  have hget : T.verts[i] = e.1 ∧ T.verts[i + 1] = e.2 := by
    have hzip : (T.verts.zip T.verts.tail)[i] =
        (T.verts[i]'(by omega), T.verts.tail[i]'(by rw [List.length_tail]; omega)) :=
      List.getElem_zip
    rw [hzip, List.getElem_tail] at hei
    exact Prod.ext_iff.mp hei
  rw [← hget.1, ← hget.2]
  exact List.isChain_iff_getElem.mp h.1 i hi1

private lemma isChain_take {l : List V} {R : V → V → Prop} (h : l.IsChain R) (m : ℕ) :
    (l.take m).IsChain R := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  rw [List.length_take] at hi
  have hi' : i + 1 < l.length := by omega
  simpa [List.getElem_take] using h i hi'

private lemma nodup_zip_tail_take {l : List V} (h : (l.zip l.tail).Nodup) (m : ℕ) :
    ((l.take m).zip (l.take m).tail).Nodup := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    cases l with
    | nil => simp
    | cons a t =>
      cases t with
      | nil => simp
      | cons b bs =>
        cases m with
        | zero => simp
        | succ m =>
          simp only [List.take_succ_cons, List.tail_cons, List.zip_cons_cons] at h ⊢
          rw [List.nodup_cons] at h ⊢
          exact ⟨fun hmem ↦ h.1 (Trail.take_zip_tail_subset (l := b :: bs) (m := m + 1) hmem),
            ih h.2⟩

/-- Any prefix `T.prefixUpTo k` of a `D`-trail is again a `D`-trail. -/
theorem IsTrail.prefixUpTo {D : Digraph V} {T : Trail V} (h : IsTrail D T) (k : ℕ) :
    IsTrail D (T.prefixUpTo k) :=
  ⟨isChain_take h.1 (k + 1), nodup_zip_tail_take h.2 (k + 1)⟩

/-- Any initial segment `T.initialSegmentTo S hne` of a `D`-trail is again a `D`-trail. -/
theorem IsTrail.initialSegmentTo {D : Digraph V} {T : Trail V} (h : IsTrail D T)
    {S : Set V} (hne : (T.vertSet ∩ S).Nonempty) : IsTrail D (T.initialSegmentTo S hne) :=
  h.prefixUpTo _

/-- Extending a `D`-trail `T` by a fresh arc `(T.terVert, v)` yields a `D`-trail. -/
theorem IsTrail.snoc {D : Digraph V} {T : Trail V} (h : IsTrail D T) {v : V}
    (hadj : D.Adj T.terVert v) (hfresh : (T.terVert, v) ∉ T.arcSet) :
    IsTrail D (T.snoc v) := by
  refine ⟨?_, ?_⟩
  · rw [Trail.verts_snoc, List.isChain_iff_getElem]
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hi' : i + 1 < T.verts.length
    · simpa [List.getElem_append_left hi', List.getElem_append_left (by omega : i < T.verts.length)]
        using List.isChain_iff_getElem.mp h.1 i hi'
    · have hieq : i = T.verts.length - 1 := by
        have := T.verts_pos_length; omega
      subst hieq
      have hlen : T.verts.length - 1 < T.verts.length :=
        Nat.sub_lt T.verts_pos_length Nat.one_pos
      have h1 : (T.verts ++ [v])[T.verts.length - 1] = T.terVert := by
        rw [List.getElem_append_left hlen, Trail.terVert_eq_getLast_idx]
      have h2 : (T.verts ++ [v])[T.verts.length - 1 + 1] = v := by
        have hidx : T.verts.length - 1 + 1 = T.verts.length := by
          have := T.verts_pos_length; omega
        simp [hidx]
      rw [h1, h2]
      exact hadj
  · rw [Trail.arcList_snoc, List.nodup_append]
    refine ⟨h.2, List.nodup_singleton _, fun e he1 e2 he2 hne ↦ ?_⟩
    rw [List.mem_singleton] at he2
    subst he2 hne
    exact hfresh he1

/-- An $XY$-trail in a digraph `D`: `T` is a `D`-trail starting in `X`, ending in `Y`, with no
strictly interior vertex in `X ∪ Y`. -/
def IsXYTrail (D : Digraph V) (X Y : Set V) (T : Trail V) : Prop :=
  IsTrail D T ∧ T.inVert ∈ X ∧ T.terVert ∈ Y ∧ ∀ x ∈ T.interiorVerts, x ∉ X ∪ Y

/-- Definitional unfolding of `IsXYTrail`. -/
lemma isXYTrail_def (D : Digraph V) (X Y : Set V) (T : Trail V) :
    IsXYTrail D X Y T =
      (IsTrail D T ∧ T.inVert ∈ X ∧ T.terVert ∈ Y ∧ ∀ x ∈ T.interiorVerts, x ∉ X ∪ Y) := rfl

/-- Explicit trivial vs. non-trivial characterization of an $XY$-trail. -/
theorem isXYTrail_iff_trivial_or_nontrivial (D : Digraph V) (X Y : Set V) (T : Trail V) :
    IsXYTrail D X Y T ↔
      (T.IsTrivial ∧ T.inVert ∈ X ∩ Y) ∨
        (IsNontrivialTrail D T ∧ T.inVert ∈ X ∧ T.terVert ∈ Y ∧
          ∀ x ∈ T.interiorVerts, x ∉ X ∪ Y) := by
  constructor
  · rintro ⟨hT, hin, hter, hint⟩
    rcases (isTrail_iff_trivial_or_nontrivial D T).mp hT with htriv | hnt
    · left
      refine ⟨htriv, hin, ?_⟩
      rwa [Trail.inVert_eq_terVert_of_isTrivial htriv]
    · exact Or.inr ⟨hnt, hin, hter, hint⟩
  · rintro (⟨htriv, hin, hter⟩ | ⟨hnt, hin, hter, hint⟩)
    · obtain ⟨v, rfl⟩ := (Trail.isTrivial_iff_exists T).mp htriv
      exact ⟨isTrail_trivial D v, hin, hter, fun x hx ↦ by simp at hx⟩
    · exact ⟨(isTrail_iff_trivial_or_nontrivial D T).mpr (Or.inr hnt), hin, hter, hint⟩

private lemma nodup_zip_tail_of_nodup {l : List V} (h : l.Nodup) : (l.zip l.tail).Nodup := by
  cases l with
  | nil => simp
  | cons a t =>
    rw [List.nodup_cons] at h
    refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i j hij hlt ↦ ?_
    simp only [List.length_zip, List.length_tail, List.length_cons,
      Nat.add_one_sub_one] at hlt
    have hi : i < (a :: t).length := by simp only [List.length_cons]; omega
    have hj : j < (a :: t).length := by simp only [List.length_cons]; omega
    have hzip_i : ((a :: t).zip t)[i]'(by simp; omega) = ((a :: t)[i], t[i]'(by omega)) :=
      List.getElem_zip
    have hzip_j : ((a :: t).zip t)[j]'(by simp; omega) = ((a :: t)[j], t[j]'(by omega)) :=
      List.getElem_zip
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    intro heq
    have hprod : ((a :: t).zip t)[i]'(by simp; omega) = ((a :: t).zip t)[j]'(by simp; omega) :=
      Option.some.inj heq
    rw [hzip_i, hzip_j, Prod.mk.injEq] at hprod
    have hnd : (a :: t).Nodup := List.nodup_cons.mpr h
    have heqij : (⟨i, hi⟩ : Fin (a :: t).length) = ⟨j, hj⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) hprod.1
    exact (Nat.ne_of_lt hij) (Fin.mk.inj heqij)

/-- A directed path in `D`: a `D`-trail without repeated vertices. -/
def IsPath (D : Digraph V) (P : Trail V) : Prop :=
  IsTrail D P ∧ P.verts.Nodup

/-- Definitional unfolding of `IsPath`. -/
lemma isPath_def (D : Digraph V) (P : Trail V) :
    IsPath D P = (IsTrail D P ∧ P.verts.Nodup) := rfl

/-- `IsPath D P` holds iff consecutive vertices of `P` are adjacent in `D` and `P.verts.Nodup`. -/
theorem isPath_iff {D : Digraph V} {P : Trail V} :
    IsPath D P ↔ P.verts.IsChain D.Adj ∧ P.verts.Nodup :=
  ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, nodup_zip_tail_of_nodup h.2⟩, h.2⟩⟩

/-- Every trivial trail is a path in any digraph `D`. -/
@[simp] theorem isPath_trivial (D : Digraph V) (v : V) : IsPath D (Trail.trivial v) := by
  simp [isPath_iff, Trail.verts_trivial]

/-- Paths are monotone with respect to spanning subdigraph inclusion. -/
theorem IsPath.mono {D₁ D₂ : Digraph V} {P : Trail V} (hle : D₁ ≤ D₂) (h : IsPath D₁ P) :
    IsPath D₂ P :=
  ⟨h.1.mono hle, h.2⟩

/-- Every prefix `P.prefixUpTo k` of a `D`-path is again a `D`-path. -/
theorem IsPath.prefixUpTo {D : Digraph V} {P : Trail V} (h : IsPath D P) (k : ℕ) :
    IsPath D (P.prefixUpTo k) :=
  ⟨h.1.prefixUpTo k, by rw [Trail.verts_prefixUpTo]; exact h.2.sublist (List.take_sublist _ _)⟩

/-- Any initial segment `P.initialSegmentTo S hne` of a `D`-path is again a `D`-path. -/
theorem IsPath.initialSegmentTo {D : Digraph V} {P : Trail V} (h : IsPath D P)
    {S : Set V} (hne : (P.vertSet ∩ S).Nonempty) : IsPath D (P.initialSegmentTo S hne) :=
  h.prefixUpTo _

/-- An $XY$-path in a digraph `D`: a `D`-path that is also an $XY$-trail. -/
def IsXYPath (D : Digraph V) (X Y : Set V) (P : Trail V) : Prop :=
  IsPath D P ∧ IsXYTrail D X Y P

/-- Definitional unfolding of `IsXYPath`. -/
lemma isXYPath_def (D : Digraph V) (X Y : Set V) (P : Trail V) :
    IsXYPath D X Y P = (IsPath D P ∧ IsXYTrail D X Y P) := rfl

/-- Equivalent characterization of `IsXYPath D X Y P`. -/
theorem isXYPath_iff {D : Digraph V} {X Y : Set V} {P : Trail V} :
    IsXYPath D X Y P ↔
      IsPath D P ∧ P.inVert ∈ X ∧ P.terVert ∈ Y ∧ ∀ x ∈ P.interiorVerts, x ∉ X ∪ Y :=
  ⟨fun ⟨hp, ht⟩ ↦ ⟨hp, ht.2.1, ht.2.2.1, ht.2.2.2⟩,
    fun ⟨hp, hin, hter, hint⟩ ↦ ⟨hp, hp.1, hin, hter, hint⟩⟩

/-- $XY$-paths are monotone with respect to spanning subdigraph inclusion. -/
theorem IsXYPath.mono {D₁ D₂ : Digraph V} {X Y : Set V} {P : Trail V}
    (hle : D₁ ≤ D₂) (h : IsXYPath D₁ X Y P) : IsXYPath D₂ X Y P :=
  ⟨h.1.mono hle, h.2.1.mono hle, h.2.2⟩

/-- Truncating an $X$-initial path `P` (with no later vertex in `X`) at its first vertex in `Y`
yields an $XY$-path. -/
theorem IsPath.initialSegmentTo_isXYPath {D : Digraph V} {X Y : Set V} {P : Trail V}
    (hP : IsPath D P) (hin : P.inVert ∈ X)
    (hnoX : ∀ (i : ℕ), 0 < i → ∀ _ : i < P.verts.length, P.verts[i] ∉ X)
    (hne : (P.vertSet ∩ Y).Nonempty) :
    IsXYPath D X Y (P.initialSegmentTo Y hne) := by
  refine isXYPath_iff.mpr ⟨hP.initialSegmentTo hne, by simpa using hin,
    Trail.terVert_initialSegmentTo_mem P Y hne, fun x hx ↦ ?_⟩
  rw [Trail.mem_interiorVerts_iff] at hx
  obtain ⟨i, hi0, hilt, hix⟩ := hx
  rw [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.length_take] at hilt
  have hk_lt : P.firstIndexIn Y hne < P.verts.length := P.firstIndexIn_lt Y hne
  have hik : i < P.firstIndexIn Y hne := by omega
  have hiP : i < P.verts.length := hik.trans hk_lt
  have hget : (P.initialSegmentTo Y hne).verts[i] = P.verts[i] := by
    simp [Trail.initialSegmentTo_def, Trail.verts_prefixUpTo, List.getElem_take]
  rw [← hix, hget]
  rintro (hxX | hxY)
  · exact hnoX i hi0 hiP hxX
  · exact P.verts_notMem_of_lt_firstIndexIn Y hne hik hxY

end DigraphTrails

/-! #### Trail-Set Operations -/

section TrailSets

variable {V : Type u}

/-- The set $\mathsf{in}(\mathcal{T})$ of initial vertices of trails in `𝒯`. -/
def inSet (𝒯 : Set (Trail V)) : Set V := Trail.inVert '' 𝒯

/-- Definitional unfolding of `inSet`. -/
lemma inSet_def (𝒯 : Set (Trail V)) : inSet 𝒯 = Trail.inVert '' 𝒯 := rfl

/-- Membership characterization for `inSet`. -/
@[simp, grind =] theorem mem_inSet_iff {𝒯 : Set (Trail V)} {v : V} :
    v ∈ inSet 𝒯 ↔ ∃ T ∈ 𝒯, T.inVert = v := Iff.rfl

/-- The set $\mathsf{ter}(\mathcal{T})$ of terminal vertices of trails in `𝒯`. -/
def terSet (𝒯 : Set (Trail V)) : Set V := Trail.terVert '' 𝒯

/-- Definitional unfolding of `terSet`. -/
lemma terSet_def (𝒯 : Set (Trail V)) : terSet 𝒯 = Trail.terVert '' 𝒯 := rfl

/-- Membership characterization for `terSet`. -/
@[simp, grind =] theorem mem_terSet_iff {𝒯 : Set (Trail V)} {v : V} :
    v ∈ terSet 𝒯 ↔ ∃ T ∈ 𝒯, T.terVert = v := Iff.rfl

/-- The total vertex set $V(\mathcal{T}) = \bigcup_{T \in \mathcal{T}} V(T)$. -/
def trailVertSet (𝒯 : Set (Trail V)) : Set V := ⋃ T ∈ 𝒯, T.vertSet

/-- Definitional unfolding of `trailVertSet`. -/
lemma trailVertSet_def (𝒯 : Set (Trail V)) : trailVertSet 𝒯 = ⋃ T ∈ 𝒯, T.vertSet := rfl

/-- Membership characterization for `trailVertSet`. -/
@[simp, grind =] theorem mem_trailVertSet_iff {𝒯 : Set (Trail V)} {v : V} :
    v ∈ trailVertSet 𝒯 ↔ ∃ T ∈ 𝒯, v ∈ T.vertSet := by
  simp [trailVertSet_def]

/-- The total arc set $E(\mathcal{T}) = \bigcup_{T \in \mathcal{T}} E(T)$. -/
def trailArcSet (𝒯 : Set (Trail V)) : Set (V × V) := ⋃ T ∈ 𝒯, T.arcSet

/-- Definitional unfolding of `trailArcSet`. -/
lemma trailArcSet_def (𝒯 : Set (Trail V)) : trailArcSet 𝒯 = ⋃ T ∈ 𝒯, T.arcSet := rfl

/-- Membership characterization for `trailArcSet`. -/
@[simp, grind =] theorem mem_trailArcSet_iff {𝒯 : Set (Trail V)} {e : V × V} :
    e ∈ trailArcSet 𝒯 ↔ ∃ T ∈ 𝒯, e ∈ T.arcSet := by
  simp [trailArcSet_def]

/-- A set `𝒯` of trails is pairwise vertex-disjoint if distinct trails in `𝒯` have disjoint
vertex sets. -/
def AreDisjoint (𝒯 : Set (Trail V)) : Prop :=
  𝒯.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet

/-- Definitional unfolding of `AreDisjoint`. -/
lemma areDisjoint_def (𝒯 : Set (Trail V)) :
    AreDisjoint 𝒯 = 𝒯.Pairwise fun R T ↦ Disjoint R.vertSet T.vertSet := rfl

/-- Subsets of pairwise disjoint trail sets are pairwise disjoint. -/
theorem AreDisjoint.mono {𝒯₁ 𝒯₂ : Set (Trail V)} (h : AreDisjoint 𝒯₂) (hsub : 𝒯₁ ⊆ 𝒯₂) :
    AreDisjoint 𝒯₁ :=
  Set.Pairwise.mono hsub h

/-- `inSet 𝒯` is contained in `trailVertSet 𝒯`. -/
theorem inSet_subset_trailVertSet (𝒯 : Set (Trail V)) : inSet 𝒯 ⊆ trailVertSet 𝒯 := by
  rintro v ⟨T, hT, rfl⟩
  exact mem_trailVertSet_iff.mpr ⟨T, hT, T.inVert_mem_vertSet⟩

/-- `terSet 𝒯` is contained in `trailVertSet 𝒯`. -/
theorem terSet_subset_trailVertSet (𝒯 : Set (Trail V)) : terSet 𝒯 ⊆ trailVertSet 𝒯 := by
  rintro v ⟨T, hT, rfl⟩
  exact mem_trailVertSet_iff.mpr ⟨T, hT, T.terVert_mem_vertSet⟩

/-- On a pairwise disjoint trail set `𝒯`, `Trail.inVert` is injective on `𝒯`. -/
theorem AreDisjoint.inVert_injOn {𝒯 : Set (Trail V)} (h : AreDisjoint 𝒯) :
    Set.InjOn Trail.inVert 𝒯 := by
  intro R hR T hT hin
  by_contra hne
  exact (Set.disjoint_left.mp (h hR hT hne) R.inVert_mem_vertSet) (hin ▸ T.inVert_mem_vertSet)

/-- On a pairwise disjoint trail set `𝒯`, `Trail.terVert` is injective on `𝒯`. -/
theorem AreDisjoint.terVert_injOn {𝒯 : Set (Trail V)} (h : AreDisjoint 𝒯) :
    Set.InjOn Trail.terVert 𝒯 := by
  intro R hR T hT hter
  by_contra hne
  exact (Set.disjoint_left.mp (h hR hT hne) R.terVert_mem_vertSet) (hter ▸ T.terVert_mem_vertSet)

/-- For a pairwise disjoint trail set `𝒯`, `#↥(inSet 𝒯) = #↥𝒯`. -/
theorem AreDisjoint.card_inSet_eq {𝒯 : Set (Trail V)} (h : AreDisjoint 𝒯) :
    #(↥(inSet 𝒯)) = #↥𝒯 :=
  Cardinal.mk_image_eq_of_injOn _ _ h.inVert_injOn

/-- For a pairwise disjoint trail set `𝒯`, `#↥(terSet 𝒯) = #↥𝒯`. -/
theorem AreDisjoint.card_terSet_eq {𝒯 : Set (Trail V)} (h : AreDisjoint 𝒯) :
    #(↥(terSet 𝒯)) = #↥𝒯 :=
  Cardinal.mk_image_eq_of_injOn _ _ h.terVert_injOn

/-- A set `𝒯` of trails is $v$-joint if every trail in `𝒯` terminates at `v` and any two distinct
trails in `𝒯` intersect precisely at `{v}`. -/
def IsVJoint (v : V) (𝒯 : Set (Trail V)) : Prop :=
  (∀ T ∈ 𝒯, T.terVert = v) ∧ 𝒯.Pairwise fun R T ↦ R.vertSet ∩ T.vertSet = {v}

/-- Definitional unfolding of `IsVJoint`. -/
lemma isVJoint_def (v : V) (𝒯 : Set (Trail V)) :
    IsVJoint v 𝒯 =
      ((∀ T ∈ 𝒯, T.terVert = v) ∧ 𝒯.Pairwise fun R T ↦ R.vertSet ∩ T.vertSet = {v}) := rfl

/-- Subsets of a $v$-joint trail family remain $v$-joint. -/
theorem IsVJoint.mono {v : V} {𝒯₁ 𝒯₂ : Set (Trail V)} (h : IsVJoint v 𝒯₂) (hsub : 𝒯₁ ⊆ 𝒯₂) :
    IsVJoint v 𝒯₁ :=
  ⟨fun T hT ↦ h.1 T (hsub hT), Set.Pairwise.mono hsub h.2⟩

/-- A set `P` of disjoint `D`-paths links `X` onto `Y` if `inSet P = X` and `terSet P = Y`. -/
def LinksOnto (D : Digraph V) (P : Set (Trail V)) (X Y : Set V) : Prop :=
  (∀ T ∈ P, IsPath D T) ∧ AreDisjoint P ∧ inSet P = X ∧ terSet P = Y

/-- Definitional unfolding of `LinksOnto`. -/
lemma linksOnto_def (D : Digraph V) (P : Set (Trail V)) (X Y : Set V) :
    LinksOnto D P X Y =
      ((∀ T ∈ P, IsPath D T) ∧ AreDisjoint P ∧ inSet P = X ∧ terSet P = Y) := rfl

end TrailSets

end Trails

end Papers.arxiv_2410_19583
