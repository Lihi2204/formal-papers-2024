module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Hennessey,
   "Tree and Tripod Nim", arXiv:2401.07943 (v1),
   https://arxiv.org/abs/2401.07943v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2401_07943/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2401_07943.PCompletion

import Mathlib.Data.Fintype.Card

/-!
# Worlds, Lattice Maps, Barriers, Shadows, and Barrier Isomorphism Theorems

This module formalizes Section 3 (and its Section 5 forest world extension) of Aidan Hennessey,
*Tree and Tripod Nim* (`arXiv:2401.07943v1`), excluding the misère Nim application (placed in
`MisereNim.lean`):

1. **Worlds & Lattice Representation (Definitions 3.1–3.4)**:
   - `AtMostOneZero d` and `LatticeCoords d`: `d`-tuples of natural numbers with at most one zero.
   - `NimWorld U d`: an acyclic graph `graph : SimpleGraph U` on `[Fintype U]` with fixed positive
     inner stack sizes `innerSize` and leaf enumeration `leafEquiv : Fin d ≃ {u // Subsingleton
     (graph.neighborSet u)}` (`IsTreeWorld` when `graph.IsTree`).
   - `NimWorld.interior`, `NimWorld.world` (interior positions together with all positions they
     see), `NimWorld.exterior`, `NimWorld.dimension`, bijection `NimWorld.latticeMap : W.world ≃
     LatticeCoords d`, `NimWorld.latticeRepr`, and ray bijection `NimWorld.rayEquiv : {R :
     ForestRay U // ∀ n, R.seq n ∈ W.world} ≃ LatticeRay d`.
   - `normalNimWorld d`: canonical `d`-stack normal Nim world on `Fin d` (`graph = ⊥`), with
     P-position equivalence to `nimDigraph d`.
2. **Barriers, Shadows, Middle Sets & Isomorphisms (Definitions 3.5–3.9, Theorems 2 & 4)**:
   - `Barrier W`, union/intersection closure (`Barrier.sup`, `Barrier.inf`), `Barrier.lower`,
     `Barrier.IsShadowed`, `Barrier.shadow`, and `Barrier.IsCorner` (`isN_iff_exists_shadowed` for
     corners).
   - `Barrier.IsMiddleSet`, `IsPartialBarrierIsometry`, and **Theorem 4**
     (`IsPartialBarrierIsometry.isP_iff`, Partial Barrier Isomorphism Theorem).
   - `IsBarrierIsometry` and **Theorem 2** (`IsBarrierIsometry.isP_iff`, Barrier Isomorphism
     Theorem).

## Main declarations

- `AtMostOneZero`, `LatticeCoords`, `LatticeRay`, `NimWorld`, `NimWorld.world`,
  `NimWorld.interior`, `NimWorld.exterior`, `NimWorld.latticeMap`, `NimWorld.rayOf`,
  `NimWorld.rayEquiv`, `normalNimWorld`
- `Barrier`, `Barrier.lower`, `Barrier.IsShadowed`, `Barrier.shadow`, `Barrier.IsCorner`,
  `Barrier.IsMiddleSet`
- `IsPartialBarrierIsometry`, `IsPartialBarrierIsometry.isP_iff`
- `IsBarrierIsometry`, `IsBarrierIsometry.isP_iff`

## Source correspondence

- Section 3 (`main.tex`, lines 361–525, 549–568, `arXiv:2401.07943v1`): Definitions 3.1–3.9,
  Theorem 2 (Barrier Isomorphism Theorem), and Theorem 4 (Partial Barrier Isomorphism Theorem).
- Section 5 (`main.tex`, line 662): extension of worlds and barriers to Forest Nim.

## Formalization Notes

None.
-/

public section

open Function Set SimpleGraph

namespace Papers.arxiv_2401_07943

/-! ### 1. Lattice Coordinates and Lattice Rays -/

/-- Tuples in `Fin d → ℕ` having `0` in at most one coordinate. -/
def AtMostOneZero (d : ℕ) : Set (Fin d → ℕ) :=
  {x | ∀ i j : Fin d, x i = 0 → x j = 0 → i = j}

theorem mem_atMostOneZero_iff {d : ℕ} {x : Fin d → ℕ} :
    x ∈ AtMostOneZero d ↔ ∀ i j : Fin d, x i = 0 → x j = 0 → i = j := by rfl

/-- Subtype of `d`-tuples in `ℕ^d` with at most one `0`, target of the lattice map `l_W`. -/
abbrev LatticeCoords (d : ℕ) := {x : Fin d → ℕ // x ∈ AtMostOneZero d}

theorem atMostOneZero_of_pos {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i : Fin d, 0 < x i) :
    x ∈ AtMostOneZero d :=
  fun i _ hi _ ↦ absurd hi (Nat.ne_of_gt (hx i))

theorem atMostOneZero_update {d : ℕ} {x : Fin d → ℕ} (hx : ∀ i : Fin d, 0 < x i)
    (i : Fin d) (m : ℕ) : Function.update x i m ∈ AtMostOneZero d := by
  intro a b ha hb
  have hai : a = i := by
    by_contra hne
    rw [Function.update_of_ne hne] at ha
    exact Nat.ne_of_gt (hx a) ha
  have hbi : b = i := by
    by_contra hne
    rw [Function.update_of_ne hne] at hb
    exact Nat.ne_of_gt (hx b) hb
  exact hai.trans hbi.symm

/-- A ray in `ℕ^d` parallel to coordinate axis `axis`, with positive fixed coordinates at `j ≠
axis` and normalized `coords axis = 0`. -/
@[ext]
structure LatticeRay (d : ℕ) where
  /-- Variable coordinate index. -/
  axis : Fin d
  /-- Base tuple (`0` at `axis`, strictly positive elsewhere). -/
  coords : Fin d → ℕ
  /-- Normalization at `axis`. -/
  coords_axis : coords axis = 0
  /-- Non-axis coordinates are strictly positive. -/
  coords_pos : ∀ j : Fin d, j ≠ axis → 0 < coords j

namespace LatticeRay

variable {d : ℕ}

/-- The `n`-th lattice point along `L`. -/
def point (L : LatticeRay d) (n : ℕ) : LatticeCoords d :=
  ⟨Function.update L.coords L.axis n, fun a b ha hb ↦ by
    have hai : a = L.axis := by
      by_contra hne
      rw [Function.update_of_ne hne] at ha
      exact Nat.ne_of_gt (L.coords_pos a hne) ha
    have hbi : b = L.axis := by
      by_contra hne
      rw [Function.update_of_ne hne] at hb
      exact Nat.ne_of_gt (L.coords_pos b hne) hb
    exact hai.trans hbi.symm⟩

theorem point_val (L : LatticeRay d) (n : ℕ) :
    (L.point n).1 = Function.update L.coords L.axis n := by rfl

@[simp]
theorem point_apply_axis (L : LatticeRay d) (n : ℕ) :
    (L.point n).1 L.axis = n := by
  simp [point]

theorem point_apply_of_ne (L : LatticeRay d) {j : Fin d} (hj : j ≠ L.axis) (n : ℕ) :
    (L.point n).1 j = L.coords j := by
  simp [point, hj]

@[simp]
theorem point_zero_val (L : LatticeRay d) : (L.point 0).1 = L.coords := by
  ext j
  by_cases hj : j = L.axis
  · subst hj; simp [L.coords_axis]
  · exact L.point_apply_of_ne hj 0

theorem point_pos_of_pos (L : LatticeRay d) {n : ℕ} (hn : 0 < n) (j : Fin d) :
    0 < (L.point n).1 j := by
  by_cases hj : j = L.axis
  · subst hj; simpa using hn
  · rw [L.point_apply_of_ne hj]; exact L.coords_pos j hj

/-- Construct the lattice ray passing through tuple `x` (positive off `i`) along axis `i`. -/
def through (i : Fin d) (x : Fin d → ℕ) (hx : ∀ j : Fin d, j ≠ i → 0 < x j) : LatticeRay d where
  axis := i
  coords := Function.update x i 0
  coords_axis := Function.update_self i 0 x
  coords_pos j hj := by rw [Function.update_of_ne hj]; exact hx j hj

@[simp]
theorem through_axis (i : Fin d) (x : Fin d → ℕ) (hx : ∀ j : Fin d, j ≠ i → 0 < x j) :
    (through i x hx).axis = i := by rfl

theorem through_coords (i : Fin d) (x : Fin d → ℕ) (hx : ∀ j : Fin d, j ≠ i → 0 < x j) :
    (through i x hx).coords = Function.update x i 0 := by rfl

@[simp]
theorem through_point_val (i : Fin d) (x : Fin d → ℕ) (hx : ∀ j : Fin d, j ≠ i → 0 < x j)
    (n : ℕ) : ((through i x hx).point n).1 = Function.update x i n := by
  simp [through, point]

/-- Affine `ℤ^d` translation relation `y = x + t` between two `ℕ^d` tuples. -/
def ShiftCoords (t : Fin d → ℤ) (x y : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, (y i : ℤ) = (x i : ℤ) + t i

theorem shiftCoords_iff {t : Fin d → ℤ} {x y : Fin d → ℕ} :
    ShiftCoords t x y ↔ ∀ i : Fin d, (y i : ℤ) = (x i : ℤ) + t i := by rfl

/-- Affine `ℤ^d` translation relation between two lattice rays (`L₂ = L₁ + t` as `ℤ`-lines). -/
def IsShift (t : Fin d → ℤ) (L₁ L₂ : LatticeRay d) : Prop :=
  L₁.axis = L₂.axis ∧ ∀ j : Fin d, j ≠ L₁.axis → (L₂.coords j : ℤ) = (L₁.coords j : ℤ) + t j

theorem isShift_iff {t : Fin d → ℤ} {L₁ L₂ : LatticeRay d} :
    IsShift t L₁ L₂ ↔
      L₁.axis = L₂.axis ∧
        ∀ j : Fin d, j ≠ L₁.axis → (L₂.coords j : ℤ) = (L₁.coords j : ℤ) + t j := by rfl

theorem isShift_symm {t : Fin d → ℤ} {L₁ L₂ : LatticeRay d} (h : IsShift t L₁ L₂) :
    IsShift (-t) L₂ L₁ := by
  refine ⟨h.1.symm, fun j hj ↦ ?_⟩
  have := h.2 j (h.1 ▸ hj)
  simp only [Pi.neg_apply]
  omega

theorem isShift_zero_iff {L₁ L₂ : LatticeRay d} : IsShift 0 L₁ L₂ ↔ L₁ = L₂ := by
  constructor
  · rintro ⟨hax, hcoords⟩
    ext : 1
    · exact hax
    · ext j
      by_cases hj : j = L₁.axis
      · rw [hj, L₁.coords_axis, hax, L₂.coords_axis]
      · have := hcoords j hj
        simp only [Pi.zero_apply, add_zero, Nat.cast_inj] at this
        exact this.symm
  · rintro rfl
    exact ⟨rfl, fun j _ ↦ by simp⟩

end LatticeRay

/-! ### 2. Worlds, Interior/Exterior, Lattice Map, and World Rays -/

/-- A **`d`-dimensional Nim world** on finite vertex set `U`: an acyclic graph `graph`, fixed
positive sizes `innerSize` for non-leaf vertices, and an enumeration `leafEquiv` of the `d` leaves
(degree `≤ 1` vertices of `graph`). -/
structure NimWorld (U : Type*) [Fintype U] (d : ℕ) where
  /-- Underlying forest (or tree) structure. -/
  graph : SimpleGraph U
  /-- Underlying graph is acyclic. -/
  acyclic : graph.IsAcyclic
  /-- Fixed positive stack sizes on non-leaf vertices. -/
  innerSize : U → ℕ
  /-- Every non-leaf vertex of `graph` has positive `innerSize`. -/
  innerSize_pos : ∀ u : U, ¬ (graph.neighborSet u).Subsingleton → 0 < innerSize u
  /-- Bijection indexing the `d` leaves of `graph`. -/
  leafEquiv : Fin d ≃ {u : U // (graph.neighborSet u).Subsingleton}

namespace NimWorld

section WorldAPI

variable {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d)

/-- `W` is a **Tree Nim world** if `W.graph` is a connected tree (`SimpleGraph.IsTree`). -/
def IsTreeWorld : Prop := W.graph.IsTree

theorem isTreeWorld_iff : W.IsTreeWorld ↔ W.graph.IsTree := by rfl

/-- The dimension of `W` is `d` (the number of leaves of `W.graph`). -/
def dimension (_ : NimWorld U d) : ℕ := d

@[simp]
theorem dimension_eq : W.dimension = d := by rfl

/-- The `i`-th leaf vertex of `W`. -/
def leaf (i : Fin d) : U := (W.leafEquiv i).1

theorem leaf_def (i : Fin d) : W.leaf i = (W.leafEquiv i).1 := by rfl

theorem leaf_injective : Injective W.leaf :=
  Subtype.val_injective.comp W.leafEquiv.injective

theorem subsingleton_neighborSet_leaf (i : Fin d) :
    (W.graph.neighborSet (W.leaf i)).Subsingleton :=
  (W.leafEquiv i).2

/-- Vertex stack-size function determined by leaf tuple `x : Fin d → ℕ`. -/
noncomputable def sizeFn (x : Fin d → ℕ) (u : U) : ℕ := by
  classical
  exact if h : (W.graph.neighborSet u).Subsingleton then x (W.leafEquiv.symm ⟨u, h⟩)
    else W.innerSize u

@[simp]
theorem sizeFn_leaf (x : Fin d → ℕ) (i : Fin d) : W.sizeFn x (W.leaf i) = x i := by
  classical
  have h := W.subsingleton_neighborSet_leaf i
  have heq : (⟨W.leaf i, h⟩ : {u : U // (W.graph.neighborSet u).Subsingleton}) = W.leafEquiv i :=
    Subtype.ext rfl
  simp [sizeFn, h, heq]

theorem sizeFn_of_not_subsingleton (x : Fin d → ℕ) {u : U}
    (hu : ¬ (W.graph.neighborSet u).Subsingleton) : W.sizeFn x u = W.innerSize u := by
  classical simp [sizeFn, hu]

/-- Construct the `ForestNimPos U` with leaf coordinates `x : LatticeCoords d`. -/
noncomputable def posOf (x : LatticeCoords d) : ForestNimPos U := by
  classical
  exact
    { size := Finsupp.onFinset Finset.univ (W.sizeFn x.1) fun _ _ ↦ Finset.mem_univ _
      graph := if h0 : ∃ i : Fin d, x.1 i = 0 then
          W.graph.deleteIncidenceSet (W.leaf h0.choose)
        else W.graph
      adj_mem := by
        intro u w hadj
        simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq]
        split_ifs at hadj with h0
        · rw [deleteIncidenceSet_adj] at hadj
          obtain ⟨_, hu_ne, hw_ne⟩ := hadj
          have hpos : ∀ z : U, z ≠ W.leaf h0.choose → W.sizeFn x.1 z ≠ 0 := by
            intro z hz
            by_cases hsub : (W.graph.neighborSet z).Subsingleton
            · let j := W.leafEquiv.symm ⟨z, hsub⟩
              have hleaf_j : W.leaf j = z := by
                change (W.leafEquiv (W.leafEquiv.symm ⟨z, hsub⟩)).1 = z
                simp
              have hj_ne : j ≠ h0.choose := fun h ↦ hz (h ▸ hleaf_j).symm
              rw [← hleaf_j, W.sizeFn_leaf]
              exact fun hxj ↦ hj_ne (x.2 j h0.choose hxj h0.choose_spec)
            · rw [W.sizeFn_of_not_subsingleton x.1 hsub]
              exact Nat.ne_of_gt (W.innerSize_pos z hsub)
          exact ⟨hpos u hu_ne, hpos w hw_ne⟩
        · push Not at h0
          have hpos : ∀ z : U, W.sizeFn x.1 z ≠ 0 := by
            intro z
            by_cases hsub : (W.graph.neighborSet z).Subsingleton
            · let j := W.leafEquiv.symm ⟨z, hsub⟩
              have hleaf_j : W.leaf j = z := by
                change (W.leafEquiv (W.leafEquiv.symm ⟨z, hsub⟩)).1 = z
                simp
              rw [← hleaf_j, W.sizeFn_leaf]
              exact h0 j
            · rw [W.sizeFn_of_not_subsingleton x.1 hsub]
              exact Nat.ne_of_gt (W.innerSize_pos z hsub)
          exact ⟨hpos u, hpos w⟩
      acyclic := by
        split_ifs with h0
        · exact W.acyclic.anti (W.graph.deleteIncidenceSet_le _)
        · exact W.acyclic }

@[simp]
theorem posOf_size_apply (x : LatticeCoords d) (u : U) :
    (W.posOf x).size u = W.sizeFn x.1 u := by
  simp [posOf]

theorem posOf_size_leaf (x : LatticeCoords d) (i : Fin d) :
    (W.posOf x).size (W.leaf i) = x.1 i := by
  rw [posOf_size_apply, sizeFn_leaf]

theorem posOf_graph_of_pos {x : LatticeCoords d} (hx : ∀ i : Fin d, 0 < x.1 i) :
    (W.posOf x).graph = W.graph := by
  have hnot : ¬ ∃ i : Fin d, x.1 i = 0 := fun ⟨i, hi⟩ ↦ Nat.ne_of_gt (hx i) hi
  simp [posOf, hnot]

theorem posOf_graph_of_eq_zero {x : LatticeCoords d} {i : Fin d} (hi : x.1 i = 0) :
    (W.posOf x).graph = W.graph.deleteIncidenceSet (W.leaf i) := by
  classical
  dsimp [posOf]
  split_ifs with h0
  · have hch : h0.choose = i := x.2 h0.choose i h0.choose_spec hi
    rw [hch]
  · exact (h0 ⟨i, hi⟩).elim

theorem posOf_injective : Injective W.posOf := by
  intro x y hxy
  ext i
  have := congrArg (fun p : ForestNimPos U ↦ p.size (W.leaf i)) hxy
  simpa using this

/-- The **interior** of `W`: positions with graph `W.graph`, all vertices active, and non-leaf
sizes equal to `W.innerSize`. -/
def interior : Set (ForestNimPos U) :=
  {p | p.graph = W.graph ∧ (∀ u : U, 0 < p.size u) ∧
    ∀ u : U, ¬ (W.graph.neighborSet u).Subsingleton → p.size u = W.innerSize u}

theorem mem_interior_iff {p : ForestNimPos U} :
    p ∈ W.interior ↔ p.graph = W.graph ∧ (∀ u : U, 0 < p.size u) ∧
      ∀ u : U, ¬ (W.graph.neighborSet u).Subsingleton → p.size u = W.innerSize u := by rfl

theorem mem_interior_iff_exists_pos {p : ForestNimPos U} :
    p ∈ W.interior ↔ ∃ (x : LatticeCoords d), (∀ i : Fin d, 0 < x.1 i) ∧ W.posOf x = p := by
  constructor
  · rintro ⟨hgraph, hpos, hinner⟩
    let x : LatticeCoords d := ⟨fun i ↦ p.size (W.leaf i), atMostOneZero_of_pos fun i ↦ hpos _⟩
    refine ⟨x, fun i ↦ hpos (W.leaf i), ?_⟩
    ext u w
    · rw [posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · let j := W.leafEquiv.symm ⟨u, hsub⟩
        have hj : W.leaf j = u := by
          change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u
          simp
        rw [← hj, W.sizeFn_leaf]
      · rw [W.sizeFn_of_not_subsingleton _ hsub, hinner u hsub]
    · rw [posOf_graph_of_pos W fun i ↦ hpos (W.leaf i), hgraph]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨posOf_graph_of_pos W hx, fun u ↦ ?_, fun u hu ↦ ?_⟩
    · rw [posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · let j := W.leafEquiv.symm ⟨u, hsub⟩
        have hj : W.leaf j = u := by
          change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u
          simp
        rw [← hj, W.sizeFn_leaf]; exact hx j
      · rw [W.sizeFn_of_not_subsingleton _ hsub]; exact W.innerSize_pos u hsub
    · rw [posOf_size_apply, W.sizeFn_of_not_subsingleton _ hu]

@[simp]
theorem posOf_mem_interior_iff {x : LatticeCoords d} :
    W.posOf x ∈ W.interior ↔ ∀ i : Fin d, 0 < x.1 i := by
  rw [mem_interior_iff_exists_pos]
  exact ⟨fun ⟨y, hy, heq⟩ ↦ W.posOf_injective heq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

theorem isPlayable_posOf_iff_of_pos {x : LatticeCoords d} (hx : ∀ i : Fin d, 0 < x.1 i) (u : U) :
    (W.posOf x).IsPlayable u ↔ ∃ i : Fin d, W.leaf i = u := by
  rw [ForestNimPos.isPlayable_iff, W.posOf_graph_of_pos hx]
  have hmem : u ∈ (W.posOf x).verts := by
    rw [ForestNimPos.mem_verts_iff]
    exact ((W.mem_interior_iff_exists_pos.mpr ⟨x, hx, rfl⟩).2.1) u
  simp only [hmem, true_and]
  exact ⟨fun hsub ↦ ⟨W.leafEquiv.symm ⟨u, hsub⟩, by
    change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u; simp⟩,
    fun ⟨i, hi⟩ ↦ hi ▸ W.subsingleton_neighborSet_leaf i⟩

theorem move_posOf_leaf_of_pos {x : LatticeCoords d} (hx : ∀ i : Fin d, 0 < x.1 i)
    (i : Fin d) (m : ℕ) :
    (W.posOf x).move (W.leaf i) m =
      W.posOf ⟨Function.update x.1 i m, atMostOneZero_update hx i m⟩ := by
  classical
  ext u w
  · simp only [ForestNimPos.move_size, Finsupp.update_apply, posOf_size_apply]
    by_cases hu : u = W.leaf i
    · subst hu; simp
    · simp only [hu, ↓reduceIte]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · let j := W.leafEquiv.symm ⟨u, hsub⟩
        have hj : W.leaf j = u := by
          change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u; simp
        have hji : j ≠ i := fun h ↦ hu (hj.symm.trans (congrArg W.leaf h))
        rw [← hj, W.sizeFn_leaf, W.sizeFn_leaf, Function.update_of_ne hji]
      · rw [W.sizeFn_of_not_subsingleton _ hsub, W.sizeFn_of_not_subsingleton _ hsub]
  · rw [ForestNimPos.move_graph, W.posOf_graph_of_pos hx]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [↓reduceIte]
      rw [W.posOf_graph_of_eq_zero (i := i) (by simp)]
    · simp only [Nat.ne_of_gt hm_pos, ↓reduceIte]
      rw [W.posOf_graph_of_pos fun j ↦ by
        change 0 < Function.update x.1 i m j
        by_cases hji : j = i
        · subst hji; simpa using hm_pos
        · rw [Function.update_of_ne hji]; exact hx j]

/-- Legal moves from an interior position `W.posOf x` correspond 1-to-1 to single-leaf
decrements. -/
theorem adj_posOf_iff_of_pos {x : LatticeCoords d} (hx : ∀ i : Fin d, 0 < x.1 i)
    {q : ForestNimPos U} :
    (forestNimDigraph U).Adj (W.posOf x) q ↔
      ∃ (i : Fin d) (m : ℕ), m < x.1 i ∧
        q = W.posOf ⟨Function.update x.1 i m, atMostOneZero_update hx i m⟩ := by
  rw [forestNimDigraph_adj]
  constructor
  · rintro ⟨u, hu_play, m, hm, rfl⟩
    obtain ⟨i, rfl⟩ := (W.isPlayable_posOf_iff_of_pos hx u).mp hu_play
    rw [W.posOf_size_leaf] at hm
    exact ⟨i, m, hm, W.move_posOf_leaf_of_pos hx i m⟩
  · rintro ⟨i, m, hm, rfl⟩
    exact ⟨W.leaf i, (W.isPlayable_posOf_iff_of_pos hx _).mpr ⟨i, rfl⟩, m,
      by simpa using hm, (W.move_posOf_leaf_of_pos hx i m).symm⟩

/-- The **world** of `W`: interior positions of `W` together with all positions they see. -/
def world : Set (ForestNimPos U) :=
  W.interior ∪ {q | ∃ p ∈ W.interior, (forestNimDigraph U).Adj p q}

theorem mem_world_iff {p : ForestNimPos U} :
    p ∈ W.world ↔ p ∈ W.interior ∨ ∃ q ∈ W.interior, (forestNimDigraph U).Adj q p := by rfl

/-- `W.world` coincides with `Set.range W.posOf`. -/
theorem world_eq_range_posOf : W.world = Set.range W.posOf := by
  ext q
  change (q ∈ W.interior ∨ ∃ p ∈ W.interior, (forestNimDigraph U).Adj p q) ↔ q ∈ Set.range W.posOf
  rw [mem_range]
  constructor
  · rintro (hq | ⟨p, hp, hadj⟩)
    · obtain ⟨x, _, rfl⟩ := W.mem_interior_iff_exists_pos.mp hq
      exact ⟨x, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := W.mem_interior_iff_exists_pos.mp hp
      obtain ⟨i, m, _, rfl⟩ := (W.adj_posOf_iff_of_pos hx).mp hadj
      exact ⟨_, rfl⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : ∀ i : Fin d, 0 < x.1 i
    · exact Or.inl (W.posOf_mem_interior_iff.mpr hx)
    · push Not at hx
      obtain ⟨i₀, hi₀⟩ := hx
      have hi₀' : x.1 i₀ = 0 := by omega
      have hy_pos : ∀ j : Fin d, 0 < Function.update x.1 i₀ 1 j := by
        intro j
        by_cases hji : j = i₀
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          exact Nat.pos_of_ne_zero fun h0 ↦ hji (x.2 j i₀ h0 hi₀')
      let y : LatticeCoords d := ⟨Function.update x.1 i₀ 1, atMostOneZero_of_pos hy_pos⟩
      refine Or.inr ⟨W.posOf y, W.posOf_mem_interior_iff.mpr hy_pos, ?_⟩
      rw [W.adj_posOf_iff_of_pos hy_pos]
      refine ⟨i₀, 0, by simp [y], ?_⟩
      congr 1
      ext j
      by_cases hji : j = i₀
      · subst hji; simp [y, hi₀']
      · simp [y, hji]

@[simp]
theorem posOf_mem_world (x : LatticeCoords d) : W.posOf x ∈ W.world := by
  rw [world_eq_range_posOf]; exact ⟨x, rfl⟩

/-- The **exterior** of `W`: `W.world \ W.interior`. -/
def exterior : Set (ForestNimPos U) := W.world \ W.interior

theorem exterior_subset_world : W.exterior ⊆ W.world := Set.sdiff_subset

theorem mem_exterior_iff {p : ForestNimPos U} :
    p ∈ W.exterior ↔ p ∈ W.world ∧ p ∉ W.interior := by rfl

@[simp]
theorem posOf_mem_exterior_iff {x : LatticeCoords d} :
    W.posOf x ∈ W.exterior ↔ ∃ i : Fin d, x.1 i = 0 := by
  simp only [exterior, mem_sdiff, posOf_mem_world, posOf_mem_interior_iff, true_and]
  push Not
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩

theorem card_verts_posOf_of_pos {x : LatticeCoords d} (hx : ∀ i : Fin d, 0 < x.1 i) :
    (W.posOf x).verts.card = Fintype.card U := by
  have h : (W.posOf x).verts = Finset.univ := by
    ext u
    simp only [ForestNimPos.mem_verts_iff, Finset.mem_univ, iff_true]
    exact (W.mem_interior_iff_exists_pos.mpr ⟨x, hx, rfl⟩).2.1 u
  rw [h, Finset.card_univ]

theorem card_verts_posOf_of_eq_zero {x : LatticeCoords d} {i : Fin d} (hi : x.1 i = 0) :
    (W.posOf x).verts.card + 1 = Fintype.card U := by
  classical
  have h : (W.posOf x).verts = Finset.univ.erase (W.leaf i) := by
    ext u
    simp only [ForestNimPos.mem_verts_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hpos heq
      subst heq
      rw [posOf_size_leaf, hi] at hpos
      exact Nat.lt_irrefl 0 hpos
    · intro hne
      rw [posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet u).Subsingleton
      · let j := W.leafEquiv.symm ⟨u, hsub⟩
        have hj : W.leaf j = u := by
          change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u; simp
        have hji : j ≠ i := fun h ↦ hne (hj.symm.trans (congrArg W.leaf h))
        rw [← hj, W.sizeFn_leaf]
        exact Nat.pos_of_ne_zero fun h0 ↦ hji (x.2 j i h0 hi)
      · rw [W.sizeFn_of_not_subsingleton _ hsub]
        exact W.innerSize_pos u hsub
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨W.leaf i⟩
  omega

/-- The **lattice map** `l_W`: bijection sending each position in `W.world` to its tuple of leaf
sizes. -/
noncomputable def latticeMap : W.world ≃ LatticeCoords d := by
  refine Equiv.symm (Equiv.ofBijective (fun x ↦ ⟨W.posOf x, W.posOf_mem_world x⟩) ⟨?_, ?_⟩)
  · intro x₁ x₂ h
    exact W.posOf_injective (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    have hmem : p ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ hp
    obtain ⟨x, rfl⟩ := hmem
    exact ⟨x, rfl⟩

@[simp]
theorem latticeMap_symm_val (x : LatticeCoords d) :
    (W.latticeMap.symm x).1 = W.posOf x := by
  simp [latticeMap]
  rfl

@[simp]
theorem latticeMap_apply_val (p : W.world) (i : Fin d) :
    (W.latticeMap p).1 i = p.1.size (W.leaf i) := by
  have hmem : p.1 ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ p.2
  obtain ⟨x, hx⟩ := hmem
  have hp : p = W.latticeMap.symm x := Subtype.ext (by simp [hx])
  rw [hp, Equiv.apply_symm_apply, latticeMap_symm_val, posOf_size_leaf]

/-- The **lattice representation** `L(W)`: image of the P-positions of `W` under `latticeMap`. -/
def latticeRepr : Set (Fin d → ℕ) :=
  {x | ∃ hx : x ∈ AtMostOneZero d, (W.posOf ⟨x, hx⟩).IsP}

theorem mem_latticeRepr_iff {x : Fin d → ℕ} :
    x ∈ W.latticeRepr ↔ ∃ hx : x ∈ AtMostOneZero d, (W.posOf ⟨x, hx⟩).IsP := by rfl

/-- The `ForestRay U` inside `W` corresponding to a `LatticeRay d`. -/
noncomputable def rayOf (L : LatticeRay d) : ForestRay U :=
  ForestRay.ofPlayable (W.posOf (L.point 1)) (W.leaf L.axis)

@[simp]
theorem rayOf_seq (L : LatticeRay d) (n : ℕ) :
    (W.rayOf L).seq n = W.posOf (L.point n) := by
  have h1 : ∀ j : Fin d, 0 < (L.point 1).1 j := L.point_pos_of_pos Nat.one_pos
  have hplay : (W.posOf (L.point 1)).IsPlayable (W.leaf L.axis) :=
    (W.isPlayable_posOf_iff_of_pos h1 _).mpr ⟨L.axis, rfl⟩
  rw [rayOf, ForestRay.ofPlayable_seq hplay, W.move_posOf_leaf_of_pos h1]
  congr 1
  ext j
  simp [LatticeRay.point]

@[simp]
theorem rayOf_varLeaf (L : LatticeRay d) : (W.rayOf L).varLeaf = W.leaf L.axis := by
  set u := (W.rayOf L).varLeaf
  have h0 : ((W.rayOf L).seq 0).size u = 0 := (W.rayOf L).size_seq_varLeaf 0
  rw [W.rayOf_seq, W.posOf_size_apply] at h0
  by_cases hsub : (W.graph.neighborSet u).Subsingleton
  · let j := W.leafEquiv.symm ⟨u, hsub⟩
    have hj : W.leaf j = u := by
      change (W.leafEquiv (W.leafEquiv.symm ⟨u, hsub⟩)).1 = u; simp
    rw [← hj, W.sizeFn_leaf, LatticeRay.point_zero_val] at h0
    have hj_eq : j = L.axis := by
      by_contra hne
      exact Nat.ne_of_gt (L.coords_pos j hne) h0
    rw [← hj, hj_eq]
  · rw [W.sizeFn_of_not_subsingleton _ hsub] at h0
    exact absurd h0 (Nat.ne_of_gt (W.innerSize_pos u hsub))

theorem rayOf_seq_mem_world (L : LatticeRay d) (n : ℕ) :
    (W.rayOf L).seq n ∈ W.world := by
  rw [rayOf_seq]; exact W.posOf_mem_world _

theorem rayOf_injective : Injective W.rayOf := by
  intro L₁ L₂ h
  have hleaf := congrArg ForestRay.varLeaf h
  rw [rayOf_varLeaf, rayOf_varLeaf] at hleaf
  have hax : L₁.axis = L₂.axis := W.leaf_injective hleaf
  have h0 := congrArg (fun R : ForestRay U ↦ R.seq 0) h
  rw [rayOf_seq, rayOf_seq] at h0
  have hpt := congrArg Subtype.val (W.posOf_injective h0)
  rw [LatticeRay.point_zero_val, LatticeRay.point_zero_val] at hpt
  exact LatticeRay.ext hax hpt

/-- Bijection `l_W^*` between rays contained in `W.world` and `LatticeRay d`. -/
noncomputable def rayEquiv :
    {R : ForestRay U // ∀ n : ℕ, R.seq n ∈ W.world} ≃ LatticeRay d := by
  refine Equiv.symm (Equiv.ofBijective (fun L ↦ ⟨W.rayOf L, W.rayOf_seq_mem_world L⟩) ⟨?_, ?_⟩)
  · intro L₁ L₂ h
    exact W.rayOf_injective (congrArg Subtype.val h)
  · rintro ⟨R, hR⟩
    have hm0 : R.seq 0 ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ hR 0
    have hm1 : R.seq 1 ∈ Set.range W.posOf := W.world_eq_range_posOf ▸ hR 1
    obtain ⟨x₀, hx₀⟩ := hm0
    obtain ⟨x₁, hx₁⟩ := hm1
    have hcard_rel := R.card_verts_seq_of_pos Nat.one_pos
    rw [← R.seq_zero, ← hx₀, ← hx₁] at hcard_rel
    have hx₀_ext : ∃ i : Fin d, x₀.1 i = 0 := by
      by_contra hno
      push Not at hno
      have hx₀_pos : ∀ i : Fin d, 0 < x₀.1 i := fun i ↦ Nat.pos_of_ne_zero (hno i)
      rw [W.card_verts_posOf_of_pos hx₀_pos] at hcard_rel
      by_cases hx₁_pos : ∀ i : Fin d, 0 < x₁.1 i
      · rw [W.card_verts_posOf_of_pos hx₁_pos] at hcard_rel; omega
      · push Not at hx₁_pos
        obtain ⟨j, hj⟩ := hx₁_pos
        have := W.card_verts_posOf_of_eq_zero (x := x₁) (i := j) (by omega)
        omega
    obtain ⟨i₀, hi₀⟩ := hx₀_ext
    let L : LatticeRay d :=
      { axis := i₀
        coords := x₀.1
        coords_axis := hi₀
        coords_pos := fun j hj ↦ Nat.pos_of_ne_zero fun h0 ↦ hj (x₀.2 j i₀ h0 hi₀) }
    refine ⟨L, Subtype.ext ?_⟩
    have hvar : R.varLeaf = W.leaf i₀ := by
      have hv0 : R.varLeaf ∉ (W.posOf x₀).verts := by
        rw [hx₀, R.seq_zero]; exact R.varLeaf_notMem
      by_contra hne
      apply hv0
      rw [ForestNimPos.mem_verts_iff, posOf_size_apply]
      by_cases hsub : (W.graph.neighborSet R.varLeaf).Subsingleton
      · let j := W.leafEquiv.symm ⟨R.varLeaf, hsub⟩
        have hj : W.leaf j = R.varLeaf := by
          change (W.leafEquiv (W.leafEquiv.symm ⟨R.varLeaf, hsub⟩)).1 = R.varLeaf; simp
        have hji : j ≠ i₀ := fun h ↦ hne (hj.symm.trans (congrArg W.leaf h))
        rw [← hj, W.sizeFn_leaf]
        exact L.coords_pos j hji
      · rw [W.sizeFn_of_not_subsingleton _ hsub]
        exact W.innerSize_pos _ hsub
    have hseq1 : (W.rayOf L).seq 1 = R.seq 1 := by
      rw [W.rayOf_seq, ← hx₁]
      congr 1
      ext j
      by_cases hj : j = i₀
      · subst hj
        have hsz : (R.seq 1).size R.varLeaf = 1 := R.size_seq_varLeaf 1
        rw [← hx₁, hvar, W.posOf_size_leaf] at hsz
        have hpt1 : (L.point 1).1 j = 1 := L.point_apply_axis 1
        rw [hpt1]
        exact hsz.symm
      · have hne_u : W.leaf j ≠ R.varLeaf := hvar ▸ W.leaf_injective.ne hj
        have hsz := R.size_seq_of_ne hne_u 1
        rw [← R.seq_zero, ← hx₁, ← hx₀, W.posOf_size_leaf, W.posOf_size_leaf] at hsz
        have hpt1 : (L.point 1).1 j = x₀.1 j := L.point_apply_of_ne hj 1
        rw [hpt1]
        exact hsz.symm
    exact ForestRay.eq_of_seq_eq_of_pos Nat.one_pos hseq1 (by rw [W.rayOf_varLeaf, hvar])

end WorldAPI

end NimWorld

/-! ### 3. Normal Nim World -/

/-- Embed a `d`-stack Nim position `s : Fin d → ℕ` as an edgeless `ForestNimPos (Fin d)`. -/
noncomputable def ofNimStacks {d : ℕ} (s : Fin d → ℕ) : ForestNimPos (Fin d) where
  size := Finsupp.onFinset Finset.univ s fun _ _ ↦ Finset.mem_univ _
  graph := ⊥
  adj_mem _ _ h := h.elim
  acyclic := SimpleGraph.isAcyclic_bot

@[simp]
theorem ofNimStacks_size {d : ℕ} (s : Fin d → ℕ) (i : Fin d) :
    (ofNimStacks s).size i = s i := by simp [ofNimStacks]

@[simp]
theorem ofNimStacks_graph {d : ℕ} (s : Fin d → ℕ) :
    (ofNimStacks s).graph = ⊥ := by rfl

theorem ofNimStacks_move {d : ℕ} (s : Fin d → ℕ) (i : Fin d) (m : ℕ) :
    (ofNimStacks s).move i m = ofNimStacks (Function.update s i m) := by
  classical
  ext j k
  · simp [ofNimStacks, Finsupp.update_apply, Function.update_apply]
  · simp only [ForestNimPos.move_graph, ofNimStacks]
    split_ifs <;> simp [deleteIncidenceSet_adj]

/-- `ofNimStacks s` is a P-position in `ForestNimPos (Fin d)` iff `s` is a P-position in
`nimDigraph d`. -/
@[simp]
theorem isP_ofNimStacks_iff {d : ℕ} (s : Fin d → ℕ) :
    (ofNimStacks s).IsP ↔ (nimDigraph d).IsPPosition (wellFounded_nimDigraph d) s := by
  induction s using (wellFounded_nimDigraph d).induction with
  | h s ih =>
    rw [ForestNimPos.isP_iff, Digraph.isPPosition_iff]
    constructor
    · intro h t hst
      obtain ⟨i, hlt, heq⟩ := nimDigraph_adj.mp hst
      have ht_eq : t = Function.update s i (t i) := by
        ext j
        by_cases hj : j = i
        · subst hj; simp
        · rw [heq j hj, Function.update_of_ne hj]
      have hplay : (ofNimStacks s).IsPlayable i := by
        rw [ForestNimPos.isPlayable_iff, ForestNimPos.mem_verts_iff, ofNimStacks_size,
          ofNimStacks_graph]
        exact ⟨lt_of_le_of_lt (Nat.zero_le _) hlt, by simp⟩
      have hadj : (forestNimDigraph (Fin d)).Adj (ofNimStacks s) (ofNimStacks t) := by
        rw [forestNimDigraph_adj]
        exact ⟨i, hplay, t i, by simpa using hlt,
          by rw [ofNimStacks_move, ← ht_eq]⟩
      exact (ih t hst).not.mp (h _ hadj)
    · intro h q hadj
      obtain ⟨i, _, m, hm, rfl⟩ := forestNimDigraph_adj.mp hadj
      rw [ofNimStacks_size] at hm
      rw [ofNimStacks_move]
      have hst : (nimDigraph d).Adj s (Function.update s i m) := nimDigraph_adj_update s i hm
      exact (ih _ hst).not.mpr (h _ hst)

/-- Canonical `d`-dimensional normal Nim world on `Fin d` (`graph = ⊥`). -/
def normalNimWorld (d : ℕ) : NimWorld (Fin d) d where
  graph := ⊥
  acyclic := SimpleGraph.isAcyclic_bot
  innerSize _ := 1
  innerSize_pos _ h := (h (by simp)).elim
  leafEquiv :=
    { toFun := fun i ↦ ⟨i, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem normalNimWorld_graph (d : ℕ) : (normalNimWorld d).graph = ⊥ := by rfl

@[simp]
theorem normalNimWorld_leaf (d : ℕ) (i : Fin d) : (normalNimWorld d).leaf i = i := by rfl

@[simp]
theorem normalNimWorld_posOf {d : ℕ} (x : LatticeCoords d) :
    (normalNimWorld d).posOf x = ofNimStacks x.1 := by
  ext i j
  · simp [normalNimWorld, NimWorld.posOf, NimWorld.sizeFn, ofNimStacks]
  · dsimp only [normalNimWorld, NimWorld.posOf, ofNimStacks]
    split_ifs <;> simp [deleteIncidenceSet_adj]

/-! ### 4. Barriers, Shadows, Corners, Middle Sets, and Barrier Isomorphism Theorems -/

/-- A **barrier** in `W`: a subset `upper ⊆ W.world` containing `W.exterior` and closed under legal
moves within `W.world`, partitioning `W.world = upper ⊔ lower`. -/
structure Barrier {U : Type*} [Fintype U] {d : ℕ} (W : NimWorld U d) where
  /-- Upper set `U_B`. -/
  upper : Set (ForestNimPos U)
  /-- `upper` is contained in `W.world`. -/
  upper_subset : upper ⊆ W.world
  /-- Barrier axiom 1: `upper` contains all exterior positions of `W`. -/
  exterior_subset : W.exterior ⊆ upper
  /-- Barrier axiom 2: if `p ∈ upper` sees `q ∈ W.world`, then `q ∈ upper`. -/
  adj_mem_upper : ∀ ⦃p q : ForestNimPos U⦄, p ∈ upper → q ∈ W.world →
    (forestNimDigraph U).Adj p q → q ∈ upper

namespace Barrier

variable {U : Type*} [Fintype U] {d : ℕ} {W : NimWorld U d}

/-- Lower set `L_B = W \ U_B` below the barrier. -/
def lower (B : Barrier W) : Set (ForestNimPos U) := W.world \ B.upper

@[simp]
theorem mem_lower_iff (B : Barrier W) {p : ForestNimPos U} :
    p ∈ B.lower ↔ p ∈ W.world ∧ p ∉ B.upper := by rfl

theorem lower_subset_interior (B : Barrier W) : B.lower ⊆ W.interior := by
  intro p ⟨hp_world, hp_not_up⟩
  by_contra hp_not_int
  exact hp_not_up (B.exterior_subset ⟨hp_world, hp_not_int⟩)

theorem upper_union_lower (B : Barrier W) : B.upper ∪ B.lower = W.world :=
  Set.union_sdiff_cancel B.upper_subset

theorem disjoint_upper_lower (B : Barrier W) : Disjoint B.upper B.lower :=
  disjoint_sdiff_self_right

/-- Union of two barriers' upper sets forms a barrier. -/
def sup (B₁ B₂ : Barrier W) : Barrier W where
  upper := B₁.upper ∪ B₂.upper
  upper_subset := Set.union_subset B₁.upper_subset B₂.upper_subset
  exterior_subset := B₁.exterior_subset.trans Set.subset_union_left
  adj_mem_upper _ _ hp hq hadj :=
    hp.elim (fun h ↦ Or.inl (B₁.adj_mem_upper h hq hadj))
      (fun h ↦ Or.inr (B₂.adj_mem_upper h hq hadj))

@[simp]
theorem sup_upper (B₁ B₂ : Barrier W) : (B₁.sup B₂).upper = B₁.upper ∪ B₂.upper := by rfl

theorem sup_lower (B₁ B₂ : Barrier W) : (B₁.sup B₂).lower = B₁.lower ∩ B₂.lower := by
  ext p; simp only [mem_lower_iff, sup_upper, mem_union, mem_inter_iff]; tauto

/-- Intersection of two barriers' upper sets forms a barrier. -/
def inf (B₁ B₂ : Barrier W) : Barrier W where
  upper := B₁.upper ∩ B₂.upper
  upper_subset := Set.inter_subset_left.trans B₁.upper_subset
  exterior_subset _ hx := ⟨B₁.exterior_subset hx, B₂.exterior_subset hx⟩
  adj_mem_upper _ _ hp hq hadj :=
    ⟨B₁.adj_mem_upper hp.1 hq hadj, B₂.adj_mem_upper hp.2 hq hadj⟩

@[simp]
theorem inf_upper (B₁ B₂ : Barrier W) : (B₁.inf B₂).upper = B₁.upper ∩ B₂.upper := by rfl

/-- Along any world ray `W.rayOf L`, `B.upper` is downward closed. -/
theorem seq_mem_upper_of_lt (B : Barrier W) (L : LatticeRay d) {m n : ℕ} (hmn : m < n)
    (hn : (W.rayOf L).seq n ∈ B.upper) : (W.rayOf L).seq m ∈ B.upper :=
  B.adj_mem_upper hn (W.rayOf_seq_mem_world L m) ((W.rayOf L).adj_seq_iff.mpr hmn)

/-- Along any world ray `W.rayOf L`, `B.lower` is upward closed. -/
theorem seq_mem_lower_of_le (B : Barrier W) (L : LatticeRay d) {m n : ℕ} (hmn : m ≤ n)
    (hm : (W.rayOf L).seq m ∈ B.lower) : (W.rayOf L).seq n ∈ B.lower := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · exact hm
  · exact ⟨W.rayOf_seq_mem_world L n, fun hn ↦ hm.2 (B.seq_mem_upper_of_lt L hlt hn)⟩

/-- A world ray `L` is **shadowed** by `B` if `L` intersects `B.lower` and
`(W.rayOf L).pCompletion` is strictly less than the least `n` with `(W.rayOf L).seq n ∈ B.lower`. -/
def IsShadowed (B : Barrier W) (L : LatticeRay d) : Prop := by
  classical
  exact ∃ h : ∃ n : ℕ, (W.rayOf L).seq n ∈ B.lower, (W.rayOf L).pCompletion < Nat.find h

/-- The **shadow** `S(B)` of `B`: the set of shadowed world rays. -/
def shadow (B : Barrier W) : Set (LatticeRay d) := {L | B.IsShadowed L}

@[simp]
theorem mem_shadow_iff (B : Barrier W) {L : LatticeRay d} :
    L ∈ B.shadow ↔ B.IsShadowed L := by rfl

/-- `Nat.find`-free characterization of `B.IsShadowed L`. -/
theorem isShadowed_iff (B : Barrier W) (L : LatticeRay d) :
    B.IsShadowed L ↔
      (∃ n : ℕ, (W.rayOf L).seq n ∈ B.lower) ∧
        (W.rayOf L).seq (W.rayOf L).pCompletion ∈ B.upper := by
  classical
  constructor
  · rintro ⟨h, hlt⟩
    refine ⟨h, ?_⟩
    by_contra hnot_up
    have hlow : (W.rayOf L).seq (W.rayOf L).pCompletion ∈ B.lower :=
      ⟨W.rayOf_seq_mem_world L _, hnot_up⟩
    exact absurd (Nat.find_min' h hlow) (not_le_of_gt hlt)
  · rintro ⟨h, hup⟩
    refine ⟨h, ?_⟩
    by_contra hge
    have hle : Nat.find h ≤ (W.rayOf L).pCompletion := by omega
    have hlow := B.seq_mem_lower_of_le L hle (Nat.find_spec h)
    exact hlow.2 hup

/-- Corner position of `B`: a lower position whose legal options in `W.world` all lie in
`B.upper`. -/
def IsCorner (B : Barrier W) (p : ForestNimPos U) : Prop :=
  p ∈ B.lower ∧ ∀ q ∈ W.world, (forestNimDigraph U).Adj p q → q ∈ B.upper

theorem isCorner_iff (B : Barrier W) {p : ForestNimPos U} :
    B.IsCorner p ↔ p ∈ B.lower ∧ ∀ q ∈ W.world, (forestNimDigraph U).Adj p q → q ∈ B.upper := by
  rfl

/-- A corner position `p = W.posOf x` of `B` is an N-position if and only if it lies on a shadowed
world ray. -/
theorem isN_iff_exists_shadowed_of_isCorner {B : Barrier W} {x : LatticeCoords d}
    (hcorner : B.IsCorner (W.posOf x)) :
    (W.posOf x).IsN ↔ ∃ L : LatticeRay d, W.posOf x ∈ W.rayOf L ∧ B.IsShadowed L := by
  have hx_pos : ∀ i : Fin d, 0 < x.1 i :=
    W.posOf_mem_interior_iff.mp (B.lower_subset_interior hcorner.1)
  constructor
  · intro hisN
    obtain ⟨q, hadj, hqP⟩ := ForestNimPos.isN_iff.mp hisN
    obtain ⟨i, m, hm, rfl⟩ := (W.adj_posOf_iff_of_pos hx_pos).mp hadj
    let L := LatticeRay.through i x.1 fun j _ ↦ hx_pos j
    have hp_seq : (W.rayOf L).seq (x.1 i) = W.posOf x := by
      rw [W.rayOf_seq]
      congr 1; ext j; simp [L]
    have hq_seq : (W.rayOf L).seq m = W.posOf ⟨Function.update x.1 i m,
        atMostOneZero_update hx_pos i m⟩ := by
      rw [W.rayOf_seq]
      congr 1; ext j; simp [L]
    have hm_eq : m = (W.rayOf L).pCompletion :=
      ((W.rayOf L).isP_seq_iff_eq_pCompletion).mp (hq_seq ▸ hqP)
    refine ⟨L, ⟨x.1 i, hp_seq⟩, (B.isShadowed_iff L).mpr ⟨⟨x.1 i, hp_seq ▸ hcorner.1⟩, ?_⟩⟩
    rw [← hm_eq, hq_seq]
    exact hcorner.2 _ (W.posOf_mem_world _) hadj
  · rintro ⟨L, ⟨n, hn_eq⟩, hshad⟩
    obtain ⟨_, hup⟩ := (B.isShadowed_iff L).mp hshad
    have hlt : (W.rayOf L).pCompletion < n := by
      by_contra hge
      have hlow := B.seq_mem_lower_of_le L (by omega : n ≤ (W.rayOf L).pCompletion)
        (hn_eq ▸ hcorner.1)
      exact hlow.2 hup
    exact ForestNimPos.isN_iff.mpr
      ⟨(W.rayOf L).seq (W.rayOf L).pCompletion,
        hn_eq ▸ (W.rayOf L).adj_seq_iff.mpr hlt, (W.rayOf L).isP_seq_pCompletion⟩

/-- A **middle set** for `B`: a subset `M ⊆ B.lower` such that every option of `p ∈ M` in
`W.world` lies in `B.upper ∪ M`. -/
def IsMiddleSet (B : Barrier W) (M : Set (ForestNimPos U)) : Prop :=
  M ⊆ B.lower ∧ ∀ ⦃p q : ForestNimPos U⦄, p ∈ M → q ∈ W.world →
    (forestNimDigraph U).Adj p q → q ∈ B.upper ∪ M

theorem isMiddleSet_iff (B : Barrier W) {M : Set (ForestNimPos U)} :
    B.IsMiddleSet M ↔
      M ⊆ B.lower ∧ ∀ ⦃p q : ForestNimPos U⦄, p ∈ M → q ∈ W.world →
        (forestNimDigraph U).Adj p q → q ∈ B.upper ∪ M := by rfl

theorem isMiddleSet_lower (B : Barrier W) : B.IsMiddleSet B.lower :=
  ⟨Subset.rfl, fun _ _ _ hq _ ↦ B.upper_union_lower ▸ hq⟩

end Barrier

/-! ### 5. Partial and Full Barrier Isomorphism Theorems -/

section Isomorphism

variable {U₁ U₂ : Type*} [Fintype U₁] [Fintype U₂] {d : ℕ}
variable {W₁ : NimWorld U₁ d} {W₂ : NimWorld U₂ d}

/-- **Partial isomorphism (isometry) of barriers** with translation `t : Fin d → ℤ` sending
`W₁`-coordinates of `M₁` onto `W₂`-coordinates of `M₂`. -/
structure IsPartialBarrierIsometry (B₁ : Barrier W₁) (M₁ : Set (ForestNimPos U₁))
    (B₂ : Barrier W₂) (M₂ : Set (ForestNimPos U₂)) (t : Fin d → ℤ) : Prop where
  /-- `M₁` is a middle set for `B₁`. -/
  middle₁ : B₁.IsMiddleSet M₁
  /-- `M₂` is a middle set for `B₂`. -/
  middle₂ : B₂.IsMiddleSet M₂
  /-- Forward congruence: every `p ∈ M₁` shifts by `t` to a position in `M₂`. -/
  map_fwd : ∀ x₁ : LatticeCoords d, W₁.posOf x₁ ∈ M₁ →
    ∃ x₂ : LatticeCoords d, W₂.posOf x₂ ∈ M₂ ∧ LatticeRay.ShiftCoords t x₁.1 x₂.1
  /-- Backward congruence: every `q ∈ M₂` is the `t`-shift of a position in `M₁`. -/
  map_bwd : ∀ x₂ : LatticeCoords d, W₂.posOf x₂ ∈ M₂ →
    ∃ x₁ : LatticeCoords d, W₁.posOf x₁ ∈ M₁ ∧ LatticeRay.ShiftCoords t x₁.1 x₂.1
  /-- Shadow preservation on all world rays intersecting `M₁`. -/
  shadow_iff : ∀ L₁ L₂ : LatticeRay d, (∃ n : ℕ, (W₁.rayOf L₁).seq n ∈ M₁) →
    LatticeRay.IsShift t L₁ L₂ → (B₁.IsShadowed L₁ ↔ B₂.IsShadowed L₂)

theorem IsPartialBarrierIsometry.symm {B₁ : Barrier W₁} {M₁ : Set (ForestNimPos U₁)}
    {B₂ : Barrier W₂} {M₂ : Set (ForestNimPos U₂)} {t : Fin d → ℤ}
    (h : IsPartialBarrierIsometry B₁ M₁ B₂ M₂ t) :
    IsPartialBarrierIsometry B₂ M₂ B₁ M₁ (-t) where
  middle₁ := h.middle₂
  middle₂ := h.middle₁
  map_fwd x₂ hx₂ := by
    obtain ⟨x₁, hx₁, hsh⟩ := h.map_bwd x₂ hx₂
    exact ⟨x₁, hx₁, fun i ↦ by have := hsh i; simp only [Pi.neg_apply]; omega⟩
  map_bwd x₁ hx₁ := by
    obtain ⟨x₂, hx₂, hsh⟩ := h.map_fwd x₁ hx₁
    exact ⟨x₂, hx₂, fun i ↦ by have := hsh i; simp only [Pi.neg_apply]; omega⟩
  shadow_iff L₂ L₁ hex hsh := by
    obtain ⟨n, hn⟩ := hex
    rw [W₂.rayOf_seq] at hn
    obtain ⟨x₁, hx₁, hpt⟩ := h.map_bwd (L₂.point n) hn
    have hax : L₁.axis = L₂.axis := hsh.1.symm
    have hseq₁ : (W₁.rayOf L₁).seq (x₁.1 L₁.axis) = W₁.posOf x₁ := by
      rw [W₁.rayOf_seq]
      congr 1; ext j
      by_cases hj : j = L₁.axis
      · subst hj; simp
      · rw [L₁.point_apply_of_ne hj]
        have h1 := hsh.2 j (hax ▸ hj)
        have h2 := hpt j
        rw [L₂.point_apply_of_ne (hax ▸ hj)] at h2
        simp only [Pi.neg_apply] at h1
        omega
    have hsh' : LatticeRay.IsShift t L₁ L₂ := by
      simpa using LatticeRay.isShift_symm hsh
    exact (h.shadow_iff L₁ L₂ ⟨x₁.1 L₁.axis, hseq₁.symm ▸ hx₁⟩ hsh').symm

private lemma isN_imp_of_partialBarrierIsometry {B₁ : Barrier W₁} {M₁ : Set (ForestNimPos U₁)}
    {B₂ : Barrier W₂} {M₂ : Set (ForestNimPos U₂)} {t : Fin d → ℤ} {S : ℕ}
    (h : IsPartialBarrierIsometry B₁ M₁ B₂ M₂ t)
    (ih : ∀ (x₁ y₁ : LatticeCoords d),
      (∑ i : Fin d, x₁.1 i) < S →
      W₁.posOf x₁ ∈ M₁ → W₂.posOf y₁ ∈ M₂ → LatticeRay.ShiftCoords t x₁.1 y₁.1 →
      ((W₁.posOf x₁).IsP ↔ (W₂.posOf y₁).IsP))
    {x : LatticeCoords d} {y : LatticeCoords d} (hsum : (∑ i : Fin d, x.1 i) = S)
    (hx : W₁.posOf x ∈ M₁) (hy : W₂.posOf y ∈ M₂) (hxy : LatticeRay.ShiftCoords t x.1 y.1)
    (hisN : (W₁.posOf x).IsN) : (W₂.posOf y).IsN := by
  have hx_pos : ∀ i : Fin d, 0 < x.1 i :=
    W₁.posOf_mem_interior_iff.mp (B₁.lower_subset_interior (h.middle₁.1 hx))
  have hy_pos : ∀ i : Fin d, 0 < y.1 i :=
    W₂.posOf_mem_interior_iff.mp (B₂.lower_subset_interior (h.middle₂.1 hy))
  obtain ⟨p₀, hadj, hp₀P⟩ := ForestNimPos.isN_iff.mp hisN
  obtain ⟨i, k, hk, rfl⟩ := (W₁.adj_posOf_iff_of_pos hx_pos).mp hadj
  set x' : LatticeCoords d := ⟨Function.update x.1 i k, atMostOneZero_update hx_pos i k⟩
  have hmem_or : W₁.posOf x' ∈ B₁.upper ∪ M₁ :=
    h.middle₁.2 hx (W₁.posOf_mem_world x') hadj
  rcases hmem_or with hup | hm₁
  · let L₁ := LatticeRay.through i x.1 fun j _ ↦ hx_pos j
    let L₂ := LatticeRay.through i y.1 fun j _ ↦ hy_pos j
    have hp_seq : (W₁.rayOf L₁).seq (x.1 i) = W₁.posOf x := by
      rw [W₁.rayOf_seq]; congr 1; ext j; simp [L₁]
    have hp₀_seq : (W₁.rayOf L₁).seq k = W₁.posOf x' := by
      rw [W₁.rayOf_seq]; congr 1; ext j; simp [L₁, x']
    have hq_seq : (W₂.rayOf L₂).seq (y.1 i) = W₂.posOf y := by
      rw [W₂.rayOf_seq]; congr 1; ext j; simp [L₂]
    have hk_comp : k = (W₁.rayOf L₁).pCompletion :=
      ((W₁.rayOf L₁).isP_seq_iff_eq_pCompletion).mp (hp₀_seq ▸ hp₀P)
    have hshad₁ : B₁.IsShadowed L₁ :=
      (B₁.isShadowed_iff L₁).mpr ⟨⟨x.1 i, hp_seq ▸ h.middle₁.1 hx⟩, hk_comp ▸ hp₀_seq ▸ hup⟩
    have hshift : LatticeRay.IsShift t L₁ L₂ := by
      refine ⟨rfl, fun j hj ↦ ?_⟩
      have hj' : j ≠ i := hj
      change (Function.update y.1 i 0 j : ℤ) = (Function.update x.1 i 0 j : ℤ) + t j
      rw [Function.update_of_ne hj', Function.update_of_ne hj']
      exact hxy j
    have hshad₂ : B₂.IsShadowed L₂ :=
      (h.shadow_iff L₁ L₂ ⟨x.1 i, hp_seq ▸ hx⟩ hshift).mp hshad₁
    obtain ⟨_, hup₂⟩ := (B₂.isShadowed_iff L₂).mp hshad₂
    have hlt₂ : (W₂.rayOf L₂).pCompletion < y.1 i := by
      by_contra hge
      have hlow := B₂.seq_mem_lower_of_le L₂ (by omega : y.1 i ≤ (W₂.rayOf L₂).pCompletion)
        (hq_seq ▸ h.middle₂.1 hy)
      exact hlow.2 hup₂
    exact ForestNimPos.isN_iff.mpr
      ⟨(W₂.rayOf L₂).seq (W₂.rayOf L₂).pCompletion,
        hq_seq ▸ (W₂.rayOf L₂).adj_seq_iff.mpr hlt₂, (W₂.rayOf L₂).isP_seq_pCompletion⟩
  · obtain ⟨y', hy', hsh'⟩ := h.map_fwd x' hm₁
    have hy'_eq :
        y' = ⟨Function.update y.1 i (y'.1 i), atMostOneZero_update hy_pos i (y'.1 i)⟩ := by
      ext j
      change y'.1 j = Function.update y.1 i (y'.1 i) j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]
        have h1 := hsh' j
        have h2 := hxy j
        have h3 : x'.1 j = x.1 j := Function.update_of_ne hj k x.1
        rw [h3] at h1
        omega
    have hy'_lt : y'.1 i < y.1 i := by
      have h1 := hsh' i
      have h2 := hxy i
      have h3 : x'.1 i = k := Function.update_self i k x.1
      rw [h3] at h1
      omega
    have hsum_lt : (∑ j : Fin d, x'.1 j) < S := by
      rw [← hsum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp [x']; omega
        · simp [x', hj]
      · simp [x', hk]
    have hy'P : (W₂.posOf y').IsP := (ih x' y' hsum_lt hm₁ hy' hsh').mp hp₀P
    have hadj₂ : (forestNimDigraph U₂).Adj (W₂.posOf y) (W₂.posOf y') := by
      rw [W₂.adj_posOf_iff_of_pos hy_pos]
      exact ⟨i, y'.1 i, hy'_lt, congrArg W₂.posOf hy'_eq⟩
    exact ForestNimPos.isN_iff.mpr ⟨W₂.posOf y', hadj₂, hy'P⟩

/-- **Partial Barrier Isomorphism Theorem**: if `(W₁, B₁, M₁)` and `(W₂, B₂, M₂)` are partially
isometric with translation `t`, then corresponding positions in `M₁` and `M₂` have the same
P-position status. -/
theorem IsPartialBarrierIsometry.isP_iff {B₁ : Barrier W₁} {M₁ : Set (ForestNimPos U₁)}
    {B₂ : Barrier W₂} {M₂ : Set (ForestNimPos U₂)} {t : Fin d → ℤ}
    (h : IsPartialBarrierIsometry B₁ M₁ B₂ M₂ t)
    {x : LatticeCoords d} {y : LatticeCoords d}
    (hx : W₁.posOf x ∈ M₁) (hy : W₂.posOf y ∈ M₂) (hxy : LatticeRay.ShiftCoords t x.1 y.1) :
    (W₁.posOf x).IsP ↔ (W₂.posOf y).IsP := by
  suffices ∀ S : ℕ, ∀ (x₁ y₁ : LatticeCoords d), (∑ i : Fin d, x₁.1 i) = S →
      W₁.posOf x₁ ∈ M₁ → W₂.posOf y₁ ∈ M₂ → LatticeRay.ShiftCoords t x₁.1 y₁.1 →
      ((W₁.posOf x₁).IsP ↔ (W₂.posOf y₁).IsP) from
    this _ x y rfl hx hy hxy
  intro S
  induction S using Nat.strongRecOn with
  | ind S ih =>
    intro x₁ y₁ hsum hx₁ hy₁ hsh
    have ih' : ∀ (a b : LatticeCoords d), (∑ i : Fin d, a.1 i) < S →
        W₁.posOf a ∈ M₁ → W₂.posOf b ∈ M₂ → LatticeRay.ShiftCoords t a.1 b.1 →
        ((W₁.posOf a).IsP ↔ (W₂.posOf b).IsP) :=
      fun a b hlt ha hb hab ↦ ih _ hlt a b rfl ha hb hab
    have ih_symm : ∀ (b a : LatticeCoords d), (∑ i : Fin d, b.1 i) < ∑ i : Fin d, y₁.1 i →
        W₂.posOf b ∈ M₂ → W₁.posOf a ∈ M₁ → LatticeRay.ShiftCoords (-t) b.1 a.1 →
        ((W₂.posOf b).IsP ↔ (W₁.posOf a).IsP) := by
      intro b a hlt hb ha hba
      have hlt_S : (∑ i : Fin d, a.1 i) < S := by
        have hdiff : ((∑ i : Fin d, b.1 i : ℕ) : ℤ) - ((∑ i : Fin d, a.1 i : ℕ) : ℤ) =
            ((∑ i : Fin d, y₁.1 i : ℕ) : ℤ) - ((∑ i : Fin d, x₁.1 i : ℕ) : ℤ) := by
          push_cast
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 := hba i
          have h2 := hsh i
          simp only [Pi.neg_apply] at h1
          omega
        rw [← hsum]
        omega
      have hab : LatticeRay.ShiftCoords t a.1 b.1 := fun i ↦ by
        have := hba i; simp only [Pi.neg_apply] at this; omega
      exact (ih' a b hlt_S ha hb hab).symm
    rw [← not_iff_not, ← ForestNimPos.isN_iff_not_isP, ← ForestNimPos.isN_iff_not_isP]
    exact ⟨isN_imp_of_partialBarrierIsometry h ih' hsum hx₁ hy₁ hsh,
      isN_imp_of_partialBarrierIsometry h.symm ih_symm rfl hy₁ hx₁ fun i ↦ by
        have := hsh i; simp only [Pi.neg_apply]; omega⟩

/-- **Isomorphism (isometry) of barriers** with translation `t : Fin d → ℤ` relating `(W₁, B₁)`
and `(W₂, B₂)`. -/
structure IsBarrierIsometry (B₁ : Barrier W₁) (B₂ : Barrier W₂) (t : Fin d → ℤ) : Prop where
  /-- Forward congruence of lower sets: `t(l_{W₁}(L_{B₁})) ⊆ l_{W₂}(L_{B₂})`. -/
  map_fwd : ∀ x₁ : LatticeCoords d, W₁.posOf x₁ ∈ B₁.lower →
    ∃ x₂ : LatticeCoords d, W₂.posOf x₂ ∈ B₂.lower ∧ LatticeRay.ShiftCoords t x₁.1 x₂.1
  /-- Backward congruence of lower sets: `l_{W₂}(L_{B₂}) ⊆ t(l_{W₁}(L_{B₁}))`. -/
  map_bwd : ∀ x₂ : LatticeCoords d, W₂.posOf x₂ ∈ B₂.lower →
    ∃ x₁ : LatticeCoords d, W₁.posOf x₁ ∈ B₁.lower ∧ LatticeRay.ShiftCoords t x₁.1 x₂.1
  /-- Corresponding rays have equal shadowedness. -/
  shadow_iff : ∀ L₁ L₂ : LatticeRay d, LatticeRay.IsShift t L₁ L₂ →
    (B₁.IsShadowed L₁ ↔ B₂.IsShadowed L₂)

theorem IsBarrierIsometry.toIsPartialBarrierIsometry {B₁ : Barrier W₁} {B₂ : Barrier W₂}
    {t : Fin d → ℤ} (h : IsBarrierIsometry B₁ B₂ t) :
    IsPartialBarrierIsometry B₁ B₁.lower B₂ B₂.lower t where
  middle₁ := B₁.isMiddleSet_lower
  middle₂ := B₂.isMiddleSet_lower
  map_fwd := h.map_fwd
  map_bwd := h.map_bwd
  shadow_iff L₁ L₂ _ hsh := h.shadow_iff L₁ L₂ hsh

/-- **Barrier Isomorphism Theorem**: if `(W₁, B₁)` and `(W₂, B₂)` are isometric with translation
`t`, then corresponding lower positions have the same P-position status. -/
theorem IsBarrierIsometry.isP_iff {B₁ : Barrier W₁} {B₂ : Barrier W₂} {t : Fin d → ℤ}
    (h : IsBarrierIsometry B₁ B₂ t) {x : LatticeCoords d} {y : LatticeCoords d}
    (hx : W₁.posOf x ∈ B₁.lower) (hy : W₂.posOf y ∈ B₂.lower)
    (hxy : LatticeRay.ShiftCoords t x.1 y.1) :
    (W₁.posOf x).IsP ↔ (W₂.posOf y).IsP :=
  h.toIsPartialBarrierIsometry.isP_iff hx hy hxy

end Isomorphism

end Papers.arxiv_2401_07943
