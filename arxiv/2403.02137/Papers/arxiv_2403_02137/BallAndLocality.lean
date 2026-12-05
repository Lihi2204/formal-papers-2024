module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.Defs
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Rooted Digraphs, Pointed Isomorphisms, and Forward-Backward Balls

This module formalizes rooted digraphs, pointed digraph isomorphisms, and forward-backward /
directional neighborhoods with their distance-localization and restriction properties from
`arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der Hofstad
and Manish Pandey):

1. **Rooted digraphs and pointed isomorphisms** (`def-dir-isomorphisms`,
   `def-rooted-dir-isomorphisms`, `def: rooted digraphs`): `RootedDigraph` (`RootedDigraph.of`,
   `RootedDigraph.Iso`, `RootedDigraph.IsIso`, `RootedDigraph.fbBall`), `PointedDigraphIso`, and
   `IsPointedDigraphIso`.
2. **Forward-backward neighborhoods, directional neighborhoods, and boundaries**
   (`def-forward-backward-nbd`, `def: In and out neighbourhoods`): `fbBallSet`, `fbBallDigraph`,
   `fbBallRoot`, `inBallSet`, `outBallSet`, `inBallBoundary`, `outBallBoundary`.
3. **Walk & distance localization**: exact agreement of shortest-path distances inside
   `fbBallDigraph D v r` (`edist_fbBallDigraph_root_eq_coe_iff`,
   `edist_root_fbBallDigraph_eq_coe_iff`), nested ball identification `nestedFBBallIso`, and
   restriction `PointedDigraphIso.restrictFBBall` / `IsPointedDigraphIso.fbBall_of_le`.

## Main declarations

- `Papers.«arxiv-2403.02137».RootedDigraph`, `Papers.«arxiv-2403.02137».RootedDigraph.fbBall`,
  `Papers.«arxiv-2403.02137».RootedDigraph.IsIso`,
  `Papers.«arxiv-2403.02137».PointedDigraphIso`,
  `Papers.«arxiv-2403.02137».IsPointedDigraphIso`
- `Papers.«arxiv-2403.02137».fbBallSet`, `Papers.«arxiv-2403.02137».fbBallDigraph`,
  `Papers.«arxiv-2403.02137».fbBallRoot`, `Papers.«arxiv-2403.02137».inBallSet`,
  `Papers.«arxiv-2403.02137».outBallSet`, `Papers.«arxiv-2403.02137».inBallBoundary`,
  `Papers.«arxiv-2403.02137».outBallBoundary`
- `Papers.«arxiv-2403.02137».edist_fbBallDigraph_root_eq_coe_iff`,
  `Papers.«arxiv-2403.02137».edist_root_fbBallDigraph_eq_coe_iff`,
  `Papers.«arxiv-2403.02137».nestedFBBallIso`,
  `Papers.«arxiv-2403.02137».IsPointedDigraphIso.fbBall_of_le`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - `def-forward-backward-nbd` (lines 270-277): `fbBallSet`, `fbBallDigraph`, `fbBallRoot`,
    `RootedDigraph.fbBall`.
  - `def-dir-isomorphisms`, `def-rooted-dir-isomorphisms` (lines 279-287): `Digraph.Iso`,
    `PointedDigraphIso`, `IsPointedDigraphIso`, `RootedDigraph.Iso`, `RootedDigraph.IsIso`.
  - `def: rooted digraphs` (lines 483-486): `RootedDigraph`, `RootedDigraph.of`.
  - `def: In and out neighbourhoods` (lines 1108-1118): `inBallSet`, `outBallSet`, `inBallDigraph`,
    `outBallDigraph`, `inBallBoundary`, `outBallBoundary`.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2403_02137

section RootedAndIso

/-- A rooted digraph `(G, o)` consisting of a vertex type `V`, a digraph `digraph : Digraph V`, and
a distinguished root `root : V` (`def: rooted digraphs`). -/
structure RootedDigraph.{u} where
  /-- The vertex type of the rooted digraph. -/
  V : Type u
  /-- The underlying digraph on `V`. -/
  digraph : Digraph V
  /-- The distinguished root vertex. -/
  root : V

/-- A root-preserving digraph isomorphism between `(D, v)` and `(E, w)`
(`def-rooted-dir-isomorphisms`). -/
@[ext] structure PointedDigraphIso {V W : Type*} (D : Digraph V) (v : V) (E : Digraph W)
    (w : W) where
  /-- The underlying digraph isomorphism. -/
  toIso : D.Iso E
  /-- Root preservation condition. -/
  map_root' : toIso v = w

namespace PointedDigraphIso
variable {V W X : Type*} {D : Digraph V} {v : V} {E : Digraph W} {w : W} {F : Digraph X} {z : X}

instance instFunLike : FunLike (PointedDigraphIso D v E w) V W where
  coe e := e.toIso
  coe_injective _ _ h := PointedDigraphIso.ext (DFunLike.coe_injective h)

@[simp] theorem coe_toIso (e : PointedDigraphIso D v E w) (x : V) : e.toIso x = e x := by rfl

@[simp, grind =] theorem map_root (e : PointedDigraphIso D v E w) : e v = w := e.map_root'

@[simp] theorem map_adj_iff (e : PointedDigraphIso D v E w) {x y : V} :
    E.Adj (e x) (e y) ↔ D.Adj x y := e.toIso.map_rel_iff

theorem injective (e : PointedDigraphIso D v E w) : Function.Injective e := e.toIso.injective

theorem surjective (e : PointedDigraphIso D v E w) : Function.Surjective e := e.toIso.surjective

/-- Identity pointed digraph isomorphism. -/
def refl (D : Digraph V) (v : V) : PointedDigraphIso D v D v := ⟨RelIso.refl _, rfl⟩

@[simp, grind =] theorem refl_apply (D : Digraph V) (v x : V) : refl D v x = x := by rfl

/-- Inverse of a pointed digraph isomorphism. -/
def symm (e : PointedDigraphIso D v E w) : PointedDigraphIso E w D v :=
  ⟨e.toIso.symm, e.toIso.symm_apply_eq.mpr e.map_root'.symm⟩

@[simp, grind =] theorem symm_apply_apply (e : PointedDigraphIso D v E w) (x : V) :
    e.symm (e x) = x := e.toIso.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : PointedDigraphIso D v E w) (y : W) :
    e (e.symm y) = y := e.toIso.apply_symm_apply y

@[simp] theorem symm_symm (e : PointedDigraphIso D v E w) : e.symm.symm = e :=
  PointedDigraphIso.ext (RelIso.symm_symm e.toIso)

/-- Composition of pointed digraph isomorphisms. -/
def trans (e₁ : PointedDigraphIso D v E w) (e₂ : PointedDigraphIso E w F z) :
    PointedDigraphIso D v F z :=
  ⟨e₁.toIso.trans e₂.toIso, by change e₂.toIso (e₁.toIso v) = z; rw [e₁.map_root', e₂.map_root']⟩

@[simp, grind =] theorem trans_apply (e₁ : PointedDigraphIso D v E w)
    (e₂ : PointedDigraphIso E w F z) (x : V) : (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Reverse all arcs of a pointed digraph isomorphism. -/
def reverse (e : PointedDigraphIso D v E w) :
    PointedDigraphIso D.reverse v E.reverse w :=
  ⟨e.toIso.reverse, e.map_root'⟩

@[simp, grind =] theorem reverse_apply (e : PointedDigraphIso D v E w) (x : V) :
    e.reverse x = e x := by rfl

@[simp, grind =] theorem reverse_symm_apply (e : PointedDigraphIso D v E w) (y : W) :
    e.reverse.symm y = e.symm y := by rfl

theorem edist_eq (e : PointedDigraphIso D v E w) (x y : V) : E.edist (e x) (e y) = D.edist x y :=
  e.toIso.edist_eq x y

theorem edist_root_right (e : PointedDigraphIso D v E w) (x : V) :
    E.edist (e x) w = D.edist x v := by
  have h := e.edist_eq x v; rwa [e.map_root] at h

theorem edist_root_left (e : PointedDigraphIso D v E w) (x : V) :
    E.edist w (e x) = D.edist v x := by
  have h := e.edist_eq v x; rwa [e.map_root] at h

end PointedDigraphIso

/-- Propositional existence of a pointed digraph isomorphism `(D, v) ≅ (E, w)`. -/
def IsPointedDigraphIso {V W : Type*} (D : Digraph V) (v : V) (E : Digraph W) (w : W) : Prop :=
  Nonempty (PointedDigraphIso D v E w)

lemma isPointedDigraphIso_def {V W : Type*} (D : Digraph V) (v : V) (E : Digraph W) (w : W) :
    IsPointedDigraphIso D v E w ↔ Nonempty (PointedDigraphIso D v E w) := by rfl

@[simp, grind =]
theorem isPointedDigraphIso_iff {V W : Type*} {D : Digraph V} {v : V} {E : Digraph W} {w : W} :
    IsPointedDigraphIso D v E w ↔ Nonempty (PointedDigraphIso D v E w) := Iff.rfl

theorem IsPointedDigraphIso.refl {V : Type*} (D : Digraph V) (v : V) :
    IsPointedDigraphIso D v D v := ⟨PointedDigraphIso.refl D v⟩

theorem IsPointedDigraphIso.symm {V W : Type*} {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (h : IsPointedDigraphIso D v E w) : IsPointedDigraphIso E w D v :=
  h.elim fun e ↦ ⟨e.symm⟩

theorem IsPointedDigraphIso.trans {V W X : Type*} {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    {F : Digraph X} {z : X} (h₁ : IsPointedDigraphIso D v E w)
    (h₂ : IsPointedDigraphIso E w F z) : IsPointedDigraphIso D v F z :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

theorem IsPointedDigraphIso.reverse {V W : Type*} {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (h : IsPointedDigraphIso D v E w) : IsPointedDigraphIso D.reverse v E.reverse w :=
  h.elim fun e ↦ ⟨e.reverse⟩

end RootedAndIso

section BallsAndBoundaries
variable {V W : Type*}

/-- Vertex set `{u : V | min (D.edist u v) (D.edist v u) < r}` of the forward-backward
`r`-neighborhood `B_r^{(D)}(v)` (`def-forward-backward-nbd`). -/
def fbBallSet (D : Digraph V) (v : V) (r : ℕ) : Set V :=
  {u : V | min (D.edist u v) (D.edist v u) < r}

lemma fbBallSet_def (D : Digraph V) (v : V) (r : ℕ) :
    fbBallSet D v r = {u : V | min (D.edist u v) (D.edist v u) < r} := by rfl

@[simp, grind =]
theorem mem_fbBallSet_iff {D : Digraph V} {v u : V} {r : ℕ} :
    u ∈ fbBallSet D v r ↔ min (D.edist u v) (D.edist v u) < r := by rfl

/-- Vertex set `{u : V | D.edist u v < k}` of `B_k^-(v)` (`def: In and out neighbourhoods`). -/
def inBallSet (D : Digraph V) (v : V) (k : ℕ) : Set V := {u : V | D.edist u v < k}

lemma inBallSet_def (D : Digraph V) (v : V) (k : ℕ) :
    inBallSet D v k = {u : V | D.edist u v < k} := by rfl

@[simp, grind =]
theorem mem_inBallSet_iff {D : Digraph V} {v u : V} {k : ℕ} :
    u ∈ inBallSet D v k ↔ D.edist u v < k := by rfl

/-- Vertex set `{u : V | D.edist v u < k}` of `B_k^+(v)` (`def: In and out neighbourhoods`). -/
def outBallSet (D : Digraph V) (v : V) (k : ℕ) : Set V := {u : V | D.edist v u < k}

lemma outBallSet_def (D : Digraph V) (v : V) (k : ℕ) :
    outBallSet D v k = {u : V | D.edist v u < k} := by rfl

@[simp, grind =]
theorem mem_outBallSet_iff {D : Digraph V} {v u : V} {k : ℕ} :
    u ∈ outBallSet D v k ↔ D.edist v u < k := by rfl

/-- Boundary `∂B_k^-(v) = {u : V | D.edist u v = k}` (`def: In and out neighbourhoods`). -/
def inBallBoundary (D : Digraph V) (v : V) (k : ℕ) : Set V := {u : V | D.edist u v = k}

lemma inBallBoundary_def (D : Digraph V) (v : V) (k : ℕ) :
    inBallBoundary D v k = {u : V | D.edist u v = k} := by rfl

@[simp, grind =]
theorem mem_inBallBoundary_iff {D : Digraph V} {v u : V} {k : ℕ} :
    u ∈ inBallBoundary D v k ↔ D.edist u v = k := by rfl

/-- Boundary `∂B_k^+(v) = {u : V | D.edist v u = k}` (`def: In and out neighbourhoods`). -/
def outBallBoundary (D : Digraph V) (v : V) (k : ℕ) : Set V := {u : V | D.edist v u = k}

lemma outBallBoundary_def (D : Digraph V) (v : V) (k : ℕ) :
    outBallBoundary D v k = {u : V | D.edist v u = k} := by rfl

@[simp, grind =]
theorem mem_outBallBoundary_iff {D : Digraph V} {v u : V} {k : ℕ} :
    u ∈ outBallBoundary D v k ↔ D.edist v u = k := by rfl

/-- Induced digraph `B_r^{(D)}(v)` on `fbBallSet D v r`. -/
abbrev fbBallDigraph (D : Digraph V) (v : V) (r : ℕ) : Digraph (fbBallSet D v r) :=
  D.induce (fbBallSet D v r)

/-- Induced in-neighborhood digraph `B_k^-(v)` on `inBallSet D v k`. -/
abbrev inBallDigraph (D : Digraph V) (v : V) (k : ℕ) : Digraph (inBallSet D v k) :=
  D.induce (inBallSet D v k)

/-- Induced out-neighborhood digraph `B_k^+(v)` on `outBallSet D v k`. -/
abbrev outBallDigraph (D : Digraph V) (v : V) (k : ℕ) : Digraph (outBallSet D v k) :=
  D.induce (outBallSet D v k)

theorem fbBallSet_eq_inBallSet_union_outBallSet (D : Digraph V) (v : V) (r : ℕ) :
    fbBallSet D v r = inBallSet D v r ∪ outBallSet D v r := by
  ext u; simp [min_lt_iff]

@[simp]
theorem fbBallSet_reverse (D : Digraph V) (v : V) (r : ℕ) :
    fbBallSet D.reverse v r = fbBallSet D v r := by
  ext u; simp [Digraph.edist_reverse, min_comm]

@[simp]
theorem inBallSet_reverse (D : Digraph V) (v : V) (k : ℕ) :
    inBallSet D.reverse v k = outBallSet D v k := by
  ext u; simp [Digraph.edist_reverse]

@[simp]
theorem outBallSet_reverse (D : Digraph V) (v : V) (k : ℕ) :
    outBallSet D.reverse v k = inBallSet D v k := by
  ext u; simp [Digraph.edist_reverse]

@[simp]
theorem inBallBoundary_reverse (D : Digraph V) (v : V) (k : ℕ) :
    inBallBoundary D.reverse v k = outBallBoundary D v k := by
  ext u; simp [Digraph.edist_reverse]

@[simp]
theorem outBallBoundary_reverse (D : Digraph V) (v : V) (k : ℕ) :
    outBallBoundary D.reverse v k = inBallBoundary D v k := by
  ext u; simp [Digraph.edist_reverse]

@[simp]
theorem fbBallSet_zero (D : Digraph V) (v : V) : fbBallSet D v 0 = ∅ := by
  ext u; simp

@[simp]
theorem inBallSet_zero (D : Digraph V) (v : V) : inBallSet D v 0 = ∅ := by
  ext u; simp

@[simp]
theorem outBallSet_zero (D : Digraph V) (v : V) : outBallSet D v 0 = ∅ := by
  ext u; simp

theorem self_mem_inBallSet {D : Digraph V} {v : V} {k : ℕ} (hk : 1 ≤ k) :
    v ∈ inBallSet D v k := by
  rw [mem_inBallSet_iff, Digraph.edist_self]; exact_mod_cast hk

theorem self_mem_outBallSet {D : Digraph V} {v : V} {k : ℕ} (hk : 1 ≤ k) :
    v ∈ outBallSet D v k := by
  rw [mem_outBallSet_iff, Digraph.edist_self]; exact_mod_cast hk

theorem self_mem_fbBallSet {D : Digraph V} {v : V} {r : ℕ} (hr : 1 ≤ r) :
    v ∈ fbBallSet D v r := by
  rw [mem_fbBallSet_iff, Digraph.edist_self, min_self]; exact_mod_cast hr

/-- Root `v` viewed as a vertex of `fbBallSet D v r` when `1 ≤ r`. -/
def fbBallRoot (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) : fbBallSet D v r :=
  ⟨v, self_mem_fbBallSet hr⟩

@[simp, grind =]
theorem fbBallRoot_coe (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    (fbBallRoot D v hr : V) = v := by rfl

/-- Canonical identification between `(fbBallDigraph D v r).reverse` and
`fbBallDigraph D.reverse v r`. -/
def fbBallDigraphReverseIso (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r) :
    PointedDigraphIso (fbBallDigraph D v r).reverse (fbBallRoot D v hr)
      (fbBallDigraph D.reverse v r) (fbBallRoot D.reverse v hr) where
  toIso :=
    { toFun := fun u ↦ ⟨u.1, (fbBallSet_reverse D v r).symm ▸ u.2⟩
      invFun := fun u ↦ ⟨u.1, (fbBallSet_reverse D v r) ▸ u.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by intro _ _; simp [Digraph.reverse_adj, Digraph.induce_adj] }
  map_root' := Subtype.ext rfl

@[simp]
theorem fbBallDigraphReverseIso_coe (D : Digraph V) (v : V) {r : ℕ} (hr : 1 ≤ r)
    (u : fbBallSet D v r) :
    ((fbBallDigraphReverseIso D v hr u : fbBallSet D.reverse v r) : V) = u.1 := by rfl

theorem fbBallSet_mono (D : Digraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    fbBallSet D v k ⊆ fbBallSet D v r :=
  fun _ hu ↦ mem_fbBallSet_iff.mpr (lt_of_lt_of_le (mem_fbBallSet_iff.mp hu) (Nat.cast_le.mpr hkr))

theorem inBallSet_mono (D : Digraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    inBallSet D v k ⊆ inBallSet D v r :=
  fun _ hu ↦ mem_inBallSet_iff.mpr (lt_of_lt_of_le (mem_inBallSet_iff.mp hu) (Nat.cast_le.mpr hkr))

theorem outBallSet_mono (D : Digraph V) (v : V) {k r : ℕ} (hkr : k ≤ r) :
    outBallSet D v k ⊆ outBallSet D v r :=
  fun _ hu ↦
    mem_outBallSet_iff.mpr (lt_of_lt_of_le (mem_outBallSet_iff.mp hu) (Nat.cast_le.mpr hkr))

theorem inBallSet_subset_fbBallSet (D : Digraph V) (v : V) (k : ℕ) :
    inBallSet D v k ⊆ fbBallSet D v k :=
  fun _ hu ↦ mem_fbBallSet_iff.mpr (min_lt_of_left_lt (mem_inBallSet_iff.mp hu))

theorem outBallSet_subset_fbBallSet (D : Digraph V) (v : V) (k : ℕ) :
    outBallSet D v k ⊆ fbBallSet D v k :=
  fun _ hu ↦ mem_fbBallSet_iff.mpr (min_lt_of_right_lt (mem_outBallSet_iff.mp hu))

theorem inBallBoundary_subset_fbBallSet_succ (D : Digraph V) (v : V) (k : ℕ) :
    inBallBoundary D v k ⊆ fbBallSet D v (k + 1) := by
  intro u hu
  rw [mem_fbBallSet_iff, mem_inBallBoundary_iff.mp hu]
  exact min_lt_of_left_lt (by exact_mod_cast Nat.lt_succ_self k)

theorem outBallBoundary_subset_fbBallSet_succ (D : Digraph V) (v : V) (k : ℕ) :
    outBallBoundary D v k ⊆ fbBallSet D v (k + 1) := by
  intro u hu
  rw [mem_fbBallSet_iff, mem_outBallBoundary_iff.mp hu]
  exact min_lt_of_right_lt (by exact_mod_cast Nat.lt_succ_self k)

theorem inBallSet_subset_inCompSet (D : Digraph V) (v : V) (k : ℕ) :
    inBallSet D v k ⊆ inCompSet D v :=
  fun _ hu ↦ mem_inCompSet_iff.mpr (lt_of_lt_of_le (mem_inBallSet_iff.mp hu) le_top)

theorem outBallSet_subset_outCompSet (D : Digraph V) (v : V) (k : ℕ) :
    outBallSet D v k ⊆ outCompSet D v :=
  fun _ hu ↦ mem_outCompSet_iff.mpr (lt_of_lt_of_le (mem_outBallSet_iff.mp hu) le_top)

theorem outNeighborSet_subset_fbBallSet_two (D : Digraph V) (v : V) :
    D.outNeighborSet v ⊆ fbBallSet D v 2 := by
  intro w hw
  rw [mem_fbBallSet_iff]
  exact min_lt_of_right_lt ((D.edist_le_of_adj hw).trans_lt (by norm_num))

theorem inNeighborSet_subset_fbBallSet_two (D : Digraph V) (v : V) :
    D.inNeighborSet v ⊆ fbBallSet D v 2 := by
  intro u hu
  rw [mem_fbBallSet_iff]
  exact min_lt_of_left_lt ((D.edist_le_of_adj hu).trans_lt (by norm_num))

theorem start_mem_arrowWalk_vertices {D : Digraph V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), u ∈ p.vertices
  | u, _, .nil _ => by simp
  | _, _, .cons q _ => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl (start_mem_arrowWalk_vertices q)

theorem end_mem_arrowWalk_vertices {D : Digraph V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v), v ∈ p.vertices
  | u, _, .nil _ => by simp
  | _, v, .cons q _ => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    exact Or.inr rfl

theorem arrowWalk_edist_end_le_length {D : Digraph V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) {x : V},
      x ∈ p.vertices → D.edist x v ≤ p.length
  | u, _, .nil _, x, hx => by
    have : x = u := by simpa using hx
    subst this; simp
  | _, _, .cons q e, x, hx => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hq | rfl
    · have hlen : (q.length : ℕ∞) + 1 = ((q.cons e).length : ℕ∞) := by
        change ((q.length : ℕ∞) + 1) = ((q.length + 1 : ℕ) : ℕ∞)
        push_cast; rfl
      exact ((D.edist_triangle x _ _).trans (add_le_add
        (arrowWalk_edist_end_le_length q hq) (D.edist_le_of_adj e.down))).trans_eq hlen
    · simp

theorem arrowWalk_edist_start_le_length {D : Digraph V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) {x : V},
      x ∈ p.vertices → D.edist u x ≤ p.length
  | u, _, .nil _, x, hx => by
    have : x = u := by simpa using hx
    subst this; simp
  | u, _, .cons q e, x, hx => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hq | rfl
    · have hlen : (q.length : ℕ∞) ≤ ((q.cons e).length : ℕ∞) := by
        change (q.length : ℕ∞) ≤ ((q.length + 1 : ℕ) : ℕ∞)
        exact_mod_cast Nat.le_succ q.length
      exact (arrowWalk_edist_start_le_length q hq).trans hlen
    · exact D.edist_le_length (q.cons e)

theorem arrowWalk_mem_vertices_reflTransGen {D : Digraph V} :
    ∀ {a b : V} (p : TauCeti.ArrowWalk D.AdjHom a b) {y : V},
      y ∈ p.vertices → ReflTransGen D.Adj a y ∧ ReflTransGen D.Adj y b
  | a, _, .nil _, y, hy => by
    have : y = a := by simpa using hy
    subst this; exact ⟨.refl, .refl⟩
  | _, _, .cons q e, y, hy => by
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hy
    rcases hy with hq | rfl
    · obtain ⟨h1, h2⟩ := arrowWalk_mem_vertices_reflTransGen q hq
      exact ⟨h1, h2.tail e.down⟩
    · exact ⟨(Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩).tail e.down, .refl⟩

/-- Lift an arrow walk whose vertices lie in `S` to the induced subdigraph `D.induce S`. -/
def liftArrowWalkInduce {D : Digraph V} {S : Set V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : ∀ x ∈ p.vertices, x ∈ S),
      TauCeti.ArrowWalk (D.induce S).AdjHom
        ⟨u, hp u (start_mem_arrowWalk_vertices p)⟩
        ⟨v, hp v (end_mem_arrowWalk_vertices p)⟩
  | _, _, .nil _, _ => TauCeti.ArrowWalk.nil _
  | _, _, .cons q e, hp =>
    (liftArrowWalkInduce q fun x hx ↦ hp x (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hx)).cons ⟨Digraph.induce_adj.mpr e.down⟩

theorem length_liftArrowWalkInduce {D : Digraph V} {S : Set V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : ∀ x ∈ p.vertices, x ∈ S),
      (liftArrowWalkInduce p hp).length = p.length
  | _, _, .nil _, _ => by simp [liftArrowWalkInduce]
  | _, _, .cons q _, hp => by
    rw [liftArrowWalkInduce]
    change TauCeti.ArrowWalk.length ((liftArrowWalkInduce q _).cons _) =
      TauCeti.ArrowWalk.length q + 1
    exact congrArg Nat.succ (length_liftArrowWalkInduce q fun x hx ↦ hp x (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hx))

private lemma arrowWalk_exists_vertex_split {D : Digraph V} :
    ∀ {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) {j : ℕ}, j ≤ p.length →
      ∃ z ∈ p.vertices, D.edist u z ≤ ((p.length - j : ℕ) : ℕ∞) ∧ D.edist z v ≤ j
  | u, _, .nil _, j, hj => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact ⟨u, by simp, by simp, by simp⟩
  | _, v, .cons q e, 0, _ => by
    refine ⟨v, end_mem_arrowWalk_vertices (q.cons e), ?_, by simp⟩
    simpa using D.edist_le_length (q.cons e)
  | u, v, .cons q e, j + 1, hj => by
    have hjq : j ≤ q.length := by
      change j + 1 ≤ q.length + 1 at hj; omega
    obtain ⟨z, hz, huz, hzb⟩ := arrowWalk_exists_vertex_split q hjq
    refine ⟨z, ?_, ?_, ?_⟩
    · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hz
    · change D.edist u z ≤ (((q.length + 1) - (j + 1) : ℕ) : ℕ∞)
      rwa [Nat.succ_sub_succ]
    · calc D.edist z v ≤ D.edist z _ + D.edist _ v := D.edist_triangle z _ v
        _ ≤ (j : ℕ∞) + 1 := add_le_add hzb (D.edist_le_of_adj e.down)
        _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl

theorem exists_vertex_edist_eq_of_le {D : Digraph V} {u v : V} {m j : ℕ}
    (hm : D.edist u v = m) (hj : j ≤ m) :
    ∃ z : V, D.edist u z = (m - j : ℕ) ∧ D.edist z v = j := by
  obtain ⟨p, -, hp⟩ := D.exists_isPath_length_eq_of_edist_eq_coe hm
  obtain ⟨z, -, huz, hzv⟩ := arrowWalk_exists_vertex_split p (hp.symm ▸ hj)
  rw [hp] at huz
  have h1 : (D.edist u z).toNat ≤ m - j := ENat.toNat_le_of_le_natCast huz
  have h2 : (D.edist z v).toNat ≤ j := ENat.toNat_le_of_le_natCast hzv
  have hne1 : D.edist u z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) huz
  have hne2 : D.edist z v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hzv
  have htri := D.edist_triangle u z v
  rw [hm, ← ENat.natCast_toNat hne1, ← ENat.natCast_toNat hne2, ← Nat.cast_add, Nat.cast_le]
    at htri
  have heq1 : (D.edist u z).toNat = m - j := by omega
  have heq2 : (D.edist z v).toNat = j := by omega
  exact ⟨z, by rw [← ENat.natCast_toNat hne1, heq1], by rw [← ENat.natCast_toNat hne2, heq2]⟩

private lemma edist_fbBallDigraph_root_le_of_edist_lt {D : Digraph V} {v : V} {r : ℕ}
    (hr : 1 ≤ r) (x : fbBallSet D v r) (hx : D.edist x.1 v < r) :
    (fbBallDigraph D v r).edist x (fbBallRoot D v hr) ≤ D.edist x.1 v := by
  have hne : D.edist x.1 v ≠ ⊤ := hx.ne_top
  obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top hne
  have hsupp : ∀ y ∈ p.vertices, y ∈ fbBallSet D v r := fun y hy ↦ by
    rw [mem_fbBallSet_iff]
    exact min_lt_of_left_lt (((arrowWalk_edist_end_le_length p hy).trans_eq hp).trans_lt hx)
  have hle := (fbBallDigraph D v r).edist_le_length (liftArrowWalkInduce p hsupp)
  rw [length_liftArrowWalkInduce, hp] at hle
  exact hle

/-- Inside `fbBallDigraph D v r`, distance to the root agrees with ambient distance whenever either
is `< r`. -/
theorem edist_fbBallDigraph_root_eq_coe_iff {D : Digraph V} {v : V} {r m : ℕ} (hr : 1 ≤ r)
    (hm : m < r) (x : fbBallSet D v r) :
    (fbBallDigraph D v r).edist x (fbBallRoot D v hr) = m ↔ D.edist x.1 v = m := by
  have hhom : D.edist x.1 v ≤ (fbBallDigraph D v r).edist x (fbBallRoot D v hr) := by
    simpa using Digraph.Hom.edist_le
      ({ toFun := Subtype.val, map_rel' := fun h ↦ Digraph.induce_adj.mp h } :
        (fbBallDigraph D v r).Hom D) x (fbBallRoot D v hr)
  constructor
  · intro h
    have hlt : D.edist x.1 v < r := (hhom.trans_eq h).trans_lt (by exact_mod_cast hm)
    exact le_antisymm (hhom.trans_eq h) (h ▸ edist_fbBallDigraph_root_le_of_edist_lt hr x hlt)
  · intro h
    have hlt : D.edist x.1 v < r := h.symm ▸ (by exact_mod_cast hm)
    exact le_antisymm ((edist_fbBallDigraph_root_le_of_edist_lt hr x hlt).trans_eq h) (h ▸ hhom)

/-- Dual distance localization from the root inside `fbBallDigraph D v r`. -/
theorem edist_root_fbBallDigraph_eq_coe_iff {D : Digraph V} {v : V} {r m : ℕ} (hr : 1 ≤ r)
    (hm : m < r) (x : fbBallSet D v r) :
    (fbBallDigraph D v r).edist (fbBallRoot D v hr) x = m ↔ D.edist v x.1 = m := by
  have h1 := (fbBallDigraphReverseIso D v hr).edist_root_right x
  rw [Digraph.edist_reverse] at h1
  have hrev := edist_fbBallDigraph_root_eq_coe_iff (D := D.reverse) (v := v) (r := r) (m := m)
    hr hm (fbBallDigraphReverseIso D v hr x)
  rw [Digraph.edist_reverse, fbBallDigraphReverseIso_coe] at hrev
  rw [← h1]
  exact hrev

theorem edist_fbBallDigraph_root_lt_iff {D : Digraph V} {v : V} {r k : ℕ} (hr : 1 ≤ r)
    (hkr : k ≤ r) (x : fbBallSet D v r) :
    (fbBallDigraph D v r).edist x (fbBallRoot D v hr) < k ↔ D.edist x.1 v < k := by
  constructor <;> intro h
  · set m := ((fbBallDigraph D v r).edist x (fbBallRoot D v hr)).toNat
    have hm : (fbBallDigraph D v r).edist x (fbBallRoot D v hr) = m :=
      (ENat.natCast_toNat h.ne_top).symm
    have hmk : m < k := Nat.cast_lt.mp (hm ▸ h)
    rw [(edist_fbBallDigraph_root_eq_coe_iff hr (hmk.trans_le hkr) x).mp hm]
    exact_mod_cast hmk
  · set m := (D.edist x.1 v).toNat
    have hm : D.edist x.1 v = m := (ENat.natCast_toNat h.ne_top).symm
    have hmk : m < k := Nat.cast_lt.mp (hm ▸ h)
    rw [(edist_fbBallDigraph_root_eq_coe_iff hr (hmk.trans_le hkr) x).mpr hm]
    exact_mod_cast hmk

theorem edist_root_fbBallDigraph_lt_iff {D : Digraph V} {v : V} {r k : ℕ} (hr : 1 ≤ r)
    (hkr : k ≤ r) (x : fbBallSet D v r) :
    (fbBallDigraph D v r).edist (fbBallRoot D v hr) x < k ↔ D.edist v x.1 < k := by
  have h1 := (fbBallDigraphReverseIso D v hr).edist_root_right x
  rw [Digraph.edist_reverse] at h1
  have hrev := edist_fbBallDigraph_root_lt_iff (D := D.reverse) (v := v) (r := r) (k := k)
    hr hkr (fbBallDigraphReverseIso D v hr x)
  rw [Digraph.edist_reverse, fbBallDigraphReverseIso_coe] at hrev
  rw [← h1]
  exact hrev

theorem mem_fbBallSet_fbBallDigraph_iff {D : Digraph V} {v : V} {r k : ℕ} (hr : 1 ≤ r)
    (hkr : k ≤ r) (x : fbBallSet D v r) :
    x ∈ fbBallSet (fbBallDigraph D v r) (fbBallRoot D v hr) k ↔ x.1 ∈ fbBallSet D v k := by
  simp only [mem_fbBallSet_iff, min_lt_iff,
    edist_fbBallDigraph_root_lt_iff hr hkr x, edist_root_fbBallDigraph_lt_iff hr hkr x]

/-- For `1 ≤ k ≤ r`, taking the `k`-ball inside `B_r^{(D)}(v)` is pointed-isomorphic to
`B_k^{(D)}(v)`. -/
def nestedFBBallIso (D : Digraph V) (v : V) {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r) :
    PointedDigraphIso
      (fbBallDigraph (fbBallDigraph D v r) (fbBallRoot D v (hk.trans hkr)) k)
      (fbBallRoot (fbBallDigraph D v r) (fbBallRoot D v (hk.trans hkr)) hk)
      (fbBallDigraph D v k)
      (fbBallRoot D v hk) where
  toIso :=
    { toFun := fun u ↦ ⟨u.1.1, (mem_fbBallSet_fbBallDigraph_iff (hk.trans hkr) hkr u.1).mp u.2⟩
      invFun := fun u ↦ ⟨⟨u.1, fbBallSet_mono D v hkr u.2⟩,
        (mem_fbBallSet_fbBallDigraph_iff (hk.trans hkr) hkr _).mpr u.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by intro _ _; simp }
  map_root' := Subtype.ext rfl

/-- Restrict a pointed digraph isomorphism `(D, v) ≅ (E, w)` to `fbBallDigraph` at radius `r ≥ 1`.
-/
def PointedDigraphIso.restrictFBBall {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    (e : PointedDigraphIso D v E w) {r : ℕ} (hr : 1 ≤ r) :
    PointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v hr)
      (fbBallDigraph E w r) (fbBallRoot E w hr) where
  toIso :=
    { toFun := fun x ↦ ⟨e x.1, mem_fbBallSet_iff.mpr (by
        rw [e.edist_root_right, e.edist_root_left]; exact mem_fbBallSet_iff.mp x.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, mem_fbBallSet_iff.mpr (by
        rw [e.symm.edist_root_right, e.symm.edist_root_left]; exact mem_fbBallSet_iff.mp y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := by intro _ _; simp }
  map_root' := Subtype.ext e.map_root'

theorem IsPointedDigraphIso.fbBall_of_le {D : Digraph V} {v : V} {E : Digraph W} {w : W}
    {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    (h : IsPointedDigraphIso (fbBallDigraph D v r) (fbBallRoot D v (hk.trans hkr))
      (fbBallDigraph E w r) (fbBallRoot E w (hk.trans hkr))) :
    IsPointedDigraphIso (fbBallDigraph D v k) (fbBallRoot D v hk)
      (fbBallDigraph E w k) (fbBallRoot E w hk) :=
  h.elim fun e ↦ ⟨(nestedFBBallIso D v hk hkr).symm.trans
    ((e.restrictFBBall hk).trans (nestedFBBallIso E w hk hkr))⟩

end BallsAndBoundaries

namespace RootedDigraph

/-- Construct a `RootedDigraph` from a digraph `D` and root `v`. -/
@[expose] def of {V : Type*} (D : Digraph V) (v : V) : RootedDigraph :=
  ⟨V, D, v⟩

/-- Pointed digraph isomorphism between two `RootedDigraph`s. -/
abbrev Iso (g₁ g₂ : RootedDigraph) : Type _ :=
  PointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root

/-- Existence of a pointed digraph isomorphism between two `RootedDigraph`s. -/
def IsIso (g₁ g₂ : RootedDigraph) : Prop :=
  IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root

@[simp] theorem isIso_iff (g₁ g₂ : RootedDigraph) :
    g₁.IsIso g₂ ↔ IsPointedDigraphIso g₁.digraph g₁.root g₂.digraph g₂.root := by rfl

theorem IsIso.refl (g : RootedDigraph) : g.IsIso g :=
  IsPointedDigraphIso.refl g.digraph g.root

theorem IsIso.symm {g₁ g₂ : RootedDigraph} (h : g₁.IsIso g₂) : g₂.IsIso g₁ :=
  IsPointedDigraphIso.symm h

theorem IsIso.trans {g₁ g₂ g₃ : RootedDigraph} (h₁ : g₁.IsIso g₂) (h₂ : g₂.IsIso g₃) :
    g₁.IsIso g₃ :=
  IsPointedDigraphIso.trans h₁ h₂

/-- Forward-backward `r`-neighborhood `B_r^{(G)}(o)` (`def-forward-backward-nbd`) as a
`RootedDigraph` for `r ≥ 1`. -/
@[expose] def fbBall (g : RootedDigraph) (r : ℕ) (hr : 1 ≤ r) : RootedDigraph :=
  ⟨fbBallSet g.digraph g.root r, fbBallDigraph g.digraph g.root r,
    fbBallRoot g.digraph g.root hr⟩

theorem fbBall_isIso_of_le {g₁ g₂ : RootedDigraph} {k r : ℕ} (hk : 1 ≤ k) (hkr : k ≤ r)
    (h : (g₁.fbBall r (hk.trans hkr)).IsIso (g₂.fbBall r (hk.trans hkr))) :
    (g₁.fbBall k hk).IsIso (g₂.fbBall k hk) :=
  IsPointedDigraphIso.fbBall_of_le hk hkr h

end RootedDigraph

end Papers.arxiv_2403_02137
