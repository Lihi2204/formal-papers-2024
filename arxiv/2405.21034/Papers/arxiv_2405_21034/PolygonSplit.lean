module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. B. Mitchell, Linh Nguyen,
   "Multirobot Watchman Routes in a Simple Polygon", arXiv:2405.21034,
   https://arxiv.org/abs/2405.21034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_21034.PolygonDecomp

import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition

/-!
# Diagonal Splitting and Inductive Triangulation Trees of Simple Polygons

Using the internal diagonal existence theorem `exists_internal_diagonal` from `PolygonDecomp.lean`,
this module splits any simple `n`-gon (`4 ≤ n`) into two strictly smaller simple polygons via
`Path.IsCrosscut` decomposition, and builds an inductive binary triangulation tree `PolygonDecomp`
of `polygonRegion P` into `n - 2` nondegenerate triangles.

## Main definitions
* `rotateN`: iterates `SimplePolygon.rotate` to shift a chosen vertex to index `0`.
* `PolygonDecomp`: binary triangulation tree of a planar region into nondegenerate triangles glued
  along boundary chords.
* `PolygonDecomp.SegInLeaf`: predicate stating that a closed line segment lies inside a single leaf
  triangle of a triangulation tree.
* `PolygonDecomp.ChordInLeaves`: invariant stating that every split chord lies in a single leaf of
  each child subtree.
* `PolygonDecomp.ForallLeaves`: lifts a predicate on sets to all leaf triangles of a tree.

## Main results
* `splitSimplePolygon`: splits any simple `n`-gon (`4 ≤ n`) along an internal diagonal into two
  simple polygons whose regions union to `polygonRegion P` and intersect along the diagonal.
* `exists_polygonDecomp`: every simple `n`-gon admits a `PolygonDecomp` of `n - 2` leaf triangles
  satisfying `ChordInLeaves` and containing every boundary edge of `P` in a single leaf.
-/

namespace Papers.arxiv_2405_21034

open Set Metric Filter Topology TauCeti
open scoped unitInterval

public section

/-! ### Part 1: Polygon Rotation and Diagonal Splitting -/

/-- Iterated vertex rotation of a simple polygon. -/
noncomputable def rotateN (P : SimplePolygon ℝ ℂ) : ℕ → SimplePolygon ℝ ℂ
  | 0 => P
  | k + 1 => (rotateN P k).rotate

/-- Iterated rotation preserves the number of vertices. -/
theorem rotateN_numVertices (P : SimplePolygon ℝ ℂ) (k : ℕ) :
    (rotateN P k).numVertices = P.numVertices := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rotateN, SimplePolygon.rotate_numVertices, ih]

/-- Iterated rotation preserves the polygon boundary. -/
theorem polygonBoundary_rotateN (P : SimplePolygon ℝ ℂ) (k : ℕ) :
    polygonBoundary (rotateN P k) = polygonBoundary P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rotateN, polygonBoundary_eq_boundary]
    change Polygon.boundary ℝ (rotateN P k).toPolygon.rotate = polygonBoundary P
    rw [Polygon.boundary_rotate, ← polygonBoundary_eq_boundary, ih]

/-- Iterated rotation preserves the filled polygon region. -/
theorem polygonRegion_rotateN (P : SimplePolygon ℝ ℂ) (k : ℕ) :
    polygonRegion (rotateN P k) = polygonRegion P := by
  rw [polygonRegion_eq_filledHull, polygonRegion_eq_filledHull, polygonBoundary_rotateN]

/-- Iterated rotation preserves the polygon interior. -/
theorem polygonInterior_rotateN (P : SimplePolygon ℝ ℂ) (k : ℕ) :
    polygonInterior (rotateN P k) = polygonInterior P := by
  rw [polygonInterior_eq_sdiff, polygonInterior_eq_sdiff, polygonRegion_rotateN,
    polygonBoundary_rotateN]

private lemma finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [coe_finRotate]
    split_ifs with h
    · have hi : i.val = m := by simpa [Fin.ext_iff] using h
      rw [hi, Nat.mod_self]
    · have hi : i.val < m := by
        have hlt := i.isLt
        have hne : i.val ≠ m := fun heq ↦ h (Fin.ext heq)
        omega
      exact (Nat.mod_eq_of_lt (by omega)).symm

private lemma finRotate_val_eq {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  rw [finRotate_val_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hi := i.isLt
    have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

private lemma rotateN_vertex_val (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] (k : ℕ)
    (i : Fin (rotateN P k).numVertices) :
    (rotateN P k).toPolygon i =
      P.toPolygon ⟨(i.val + k) % P.numVertices, Nat.mod_lt _ (NeZero.pos P.numVertices)⟩ := by
  induction k with
  | zero =>
    simp only [rotateN, add_zero]
    congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    have hnv : (rotateN P k).numVertices = P.numVertices := rotateN_numVertices P k
    have hnv1 : (rotateN P (k + 1)).numVertices = P.numVertices := rotateN_numVertices P (k + 1)
    let i' : Fin (rotateN P k).numVertices := ⟨i.val, by have := i.isLt; omega⟩
    have hstep : (rotateN P (k + 1)).toPolygon i = (rotateN P k).toPolygon.rotate i' := by rfl
    rw [hstep, Polygon.rotate_apply, ih (finRotate (rotateN P k).numVertices i')]
    congr 1; apply Fin.ext
    change ((finRotate (rotateN P k).numVertices i').val + k) % P.numVertices =
      (i.val + (k + 1)) % P.numVertices
    rw [finRotate_val_mod]
    have hi' : i'.val = i.val := rfl
    rw [hi', hnv, Nat.mod_add_mod]
    congr 1; ring

private lemma rotateN_edgeSet_eq (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] (k : ℕ)
    (i : Fin (rotateN P k).numVertices) :
    (rotateN P k).toPolygon.edgeSet ℝ i =
      P.toPolygon.edgeSet ℝ
        ⟨(i.val + k) % P.numVertices, Nat.mod_lt _ (NeZero.pos P.numVertices)⟩ := by
  induction k with
  | zero =>
    simp only [rotateN, add_zero]
    congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ k ih =>
    have hnv : (rotateN P k).numVertices = P.numVertices := rotateN_numVertices P k
    have hnv1 : (rotateN P (k + 1)).numVertices = P.numVertices := rotateN_numVertices P (k + 1)
    let i' : Fin (rotateN P k).numVertices := ⟨i.val, by have := i.isLt; omega⟩
    have hstep : (rotateN P (k + 1)).toPolygon.edgeSet ℝ i =
        (rotateN P k).toPolygon.rotate.edgeSet ℝ i' := by rfl
    rw [hstep, Polygon.edgeSet_rotate, ih (finRotate (rotateN P k).numVertices i')]
    congr 1; apply Fin.ext
    change ((finRotate (rotateN P k).numVertices i').val + k) % P.numVertices =
      (i.val + (k + 1)) % P.numVertices
    rw [finRotate_val_mod]
    have hi' : i'.val = i.val := rfl
    rw [hi', hnv, Nat.mod_add_mod]
    congr 1; ring

private lemma simplePolygon_vertex_injective (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    Function.Injective P.toPolygon := by
  intro a b hab
  by_contra hne
  have ha_param : P.toPolygon.boundaryParam (a.val : ℝ) = P.toPolygon a :=
    Polygon.boundaryParam_natCast P.toPolygon a
  have hb_param : P.toPolygon.boundaryParam (b.val : ℝ) = P.toPolygon b :=
    Polygon.boundaryParam_natCast P.toPolygon b
  have ha_mem : (a.val : ℝ) ∈ Ico (0 : ℝ) P.numVertices :=
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr a.isLt⟩
  have hb_mem : (b.val : ℝ) ∈ Ico (0 : ℝ) P.numVertices :=
    ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr b.isLt⟩
  have heq : (a.val : ℝ) = (b.val : ℝ) :=
    P.isSimple.injOn_boundaryParam ha_mem hb_mem (ha_param.trans (hab.trans hb_param.symm))
  exact hne (Fin.ext (Nat.cast_injective heq))

private lemma seg_end_of_bd_of_open_sub {Q : SimplePolygon ℝ ℂ}
    {u v x : ℂ} (hdiag : openSegment ℝ u v ⊆ polygonInterior Q)
    (hxb : x ∈ polygonBoundary Q) (hxseg : x ∈ segment ℝ u v) : x = u ∨ x = v := by
  have hnot : x ∉ openSegment ℝ u v := fun ho ↦ (polygonInterior_eq_sdiff Q ▸ hdiag ho).2 hxb
  rcases hxseg with ⟨s, t, hs, ht, hst, rfl⟩
  by_cases hs0 : s = 0
  · right; have ht1 : t = 1 := by linarith
    rw [hs0, ht1, zero_smul, one_smul, zero_add]
  · by_cases ht0 : t = 0
    · left; have hs1 : s = 1 := by linarith
      rw [hs1, ht0, one_smul, zero_smul, add_zero]
    · exact False.elim (hnot ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0),
        lt_of_le_of_ne ht (Ne.symm ht0), hst, rfl⟩)

/-- Left subpolygon `0, 1, ..., d` of `Q` along internal diagonal `(0, d)` is simple. -/
private lemma splitLeft_isSimple (Q : SimplePolygon ℝ ℂ) [NeZero Q.numVertices]
    (h4 : 4 ≤ Q.numVertices) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ Q.numVertices)
    (hdiag : openSegment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
      polygonInterior Q) :
    let f₁ : Fin (d + 1) → Fin Q.numVertices := fun k ↦ ⟨k.val, by have := k.isLt; omega⟩
    let poly1 : Polygon ℂ (d + 1) := ⟨fun k ↦ Q.toPolygon (f₁ k)⟩
    poly1.IsSimple ℝ ∧
    (∀ k : Fin (d + 1), k.val < d → poly1.edgeSet ℝ k = Q.toPolygon.edgeSet ℝ (f₁ k)) ∧
    poly1.edgeSet ℝ ⟨d, Nat.lt_succ_self d⟩ =
      affineSegment ℝ (Q.toPolygon ⟨d, by omega⟩) (Q.toPolygon ⟨0, by omega⟩) := by
  intro f₁ poly1
  let idx0 : Fin Q.numVertices := ⟨0, by omega⟩
  let idxd : Fin Q.numVertices := ⟨d, by omega⟩
  have huv : Q.toPolygon idx0 ≠ Q.toPolygon idxd := fun h ↦ by
    have := congrArg Fin.val (simplePolygon_vertex_injective Q h)
    dsimp only [idx0, idxd] at this; omega
  have hf₁_rot : ∀ k : Fin (d + 1), k.val < d →
    f₁ (finRotate (d + 1) k) = finRotate Q.numVertices (f₁ k) := by
    intro k hk; apply Fin.ext
    change (finRotate (d + 1) k).val = (finRotate Q.numVertices (f₁ k)).val
    rw [finRotate_val_eq, finRotate_val_eq]
    dsimp only [f₁]; split_ifs <;> omega
  have hrot_last : finRotate (d + 1) ⟨d, Nat.lt_succ_self d⟩ = ⟨0, Nat.zero_lt_succ d⟩ := by
    apply Fin.ext; rw [finRotate_val_eq]; simp
  have hedge_lt : ∀ k : Fin (d + 1), k.val < d →
    poly1.edgeSet ℝ k = Q.toPolygon.edgeSet ℝ (f₁ k) := by
    intro k hk
    change affineSegment ℝ (Q.toPolygon (f₁ k)) (Q.toPolygon (f₁ (finRotate (d + 1) k))) = _
    rw [hf₁_rot k hk]; rfl
  have hedge_last : poly1.edgeSet ℝ ⟨d, Nat.lt_succ_self d⟩ =
      affineSegment ℝ (Q.toPolygon idxd) (Q.toPolygon idx0) := by
    change affineSegment ℝ (Q.toPolygon (f₁ ⟨d, _⟩))
      (Q.toPolygon (f₁ (finRotate (d + 1) ⟨d, _⟩))) = _
    rw [hrot_last]
  refine ⟨⟨?_, ?_⟩, hedge_lt, hedge_last⟩
  · intro k
    by_cases hk : k.val < d
    · change Q.toPolygon (f₁ k) ≠ Q.toPolygon (f₁ (finRotate (d + 1) k))
      rw [hf₁_rot k hk]
      exact Q.isSimple.hasNondegenerateEdges (f₁ k)
    · have hkd : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by change k.val = d; have := k.isLt; omega)
      rw [hkd]
      change Q.toPolygon (f₁ ⟨d, _⟩) ≠ Q.toPolygon (f₁ (finRotate (d + 1) ⟨d, _⟩))
      rw [hrot_last]; exact huv.symm
  · intro a b x hab hxa hxb
    have hcase_lt_last : ∀ (k : Fin (d + 1)) (hk : k.val < d),
        x ∈ poly1.edgeSet ℝ k → x ∈ poly1.edgeSet ℝ ⟨d, Nat.lt_succ_self d⟩ →
        (k = finRotate (d + 1) ⟨d, Nat.lt_succ_self d⟩ ∧ x = poly1 k) ∨
        (⟨d, Nat.lt_succ_self d⟩ = finRotate (d + 1) k ∧ x = poly1 ⟨d, Nat.lt_succ_self d⟩) := by
      intro k hk hxk hxd
      rw [hedge_lt k hk] at hxk
      rw [hedge_last, affineSegment_eq_segment, segment_symm] at hxd
      have hx_bd : x ∈ polygonBoundary Q := edgeSet_subset_polygonBoundary Q (f₁ k) hxk
      rcases seg_end_of_bd_of_open_sub hdiag hx_bd hxd with rfl | rfl
      · have hk0 : k.val = 0 := by
          by_contra hne
          have h1 : idx0 ≠ f₁ k := fun h ↦ hne (congrArg Fin.val h).symm
          have h2 : idx0 ≠ finRotate Q.numVertices (f₁ k) := by
            intro h; have := congrArg Fin.val h
            rw [finRotate_val_eq] at this; dsimp only [idx0, f₁] at this
            split_ifs at this; omega
          exact Q.isSimple.apply_notMem_edgeSet h1 h2 hxk
        have hkeq : k = ⟨0, Nat.zero_lt_succ d⟩ := Fin.ext hk0
        left; rw [hrot_last, hkeq]; exact ⟨rfl, rfl⟩
      · have hk1 : k.val + 1 = d := by
          by_contra hne
          have h1 : idxd ≠ f₁ k := fun h ↦ by
            have := congrArg Fin.val h; dsimp only [idxd, f₁] at this; omega
          have h2 : idxd ≠ finRotate Q.numVertices (f₁ k) := by
            intro h; have := congrArg Fin.val h
            rw [finRotate_val_eq] at this; dsimp only [idxd, f₁] at this
            split_ifs at this <;> omega
          exact Q.isSimple.apply_notMem_edgeSet h1 h2 hxk
        right
        refine ⟨Fin.ext ?_, rfl⟩
        change d = (finRotate (d + 1) k).val
        rw [finRotate_val_eq]; split_ifs <;> omega
    by_cases ha : a.val < d <;> by_cases hb : b.val < d
    · rw [hedge_lt a ha] at hxa; rw [hedge_lt b hb] at hxb
      have hfab : f₁ a ≠ f₁ b := fun h ↦ hab (Fin.ext (by simpa [f₁] using congrArg Fin.val h))
      rcases Q.isSimple.eq_vertex_of_mem_edgeSet hfab hxa hxb with ⟨h1, hx⟩ | ⟨h1, hx⟩
      · left
        have h2 : f₁ b = f₁ (finRotate (d + 1) a) := h1.trans (hf₁_rot a ha).symm
        exact ⟨Fin.ext (by simpa [f₁] using congrArg Fin.val h2), hx⟩
      · right
        have h2 : f₁ a = f₁ (finRotate (d + 1) b) := h1.trans (hf₁_rot b hb).symm
        exact ⟨Fin.ext (by simpa [f₁] using congrArg Fin.val h2), hx⟩
    · have hbd : b = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by change b.val = d; have := b.isLt; omega)
      rw [hbd] at hxb ⊢
      rcases hcase_lt_last a ha hxa hxb with h | h
      · exact Or.inr h
      · exact Or.inl h
    · have had : a = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by change a.val = d; have := a.isLt; omega)
      rw [had] at hxa ⊢
      exact hcase_lt_last b hb hxb hxa
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      exact False.elim (hab (Fin.ext (by omega)))

/-- Right subpolygon `d, d + 1, ..., n - 1, 0` of `Q` along internal diagonal `(0, d)` is simple. -/
private lemma splitRight_isSimple (Q : SimplePolygon ℝ ℂ) [NeZero Q.numVertices]
    (h4 : 4 ≤ Q.numVertices) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ Q.numVertices)
    (hdiag : openSegment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
      polygonInterior Q) :
    let f₂ : Fin (Q.numVertices - d + 1) → Fin Q.numVertices := fun k ↦
      if h : k.val < Q.numVertices - d then ⟨d + k.val, by omega⟩ else ⟨0, by omega⟩
    let poly2 : Polygon ℂ (Q.numVertices - d + 1) := ⟨fun k ↦ Q.toPolygon (f₂ k)⟩
    poly2.IsSimple ℝ ∧
    (∀ k : Fin (Q.numVertices - d + 1), k.val < Q.numVertices - d →
      poly2.edgeSet ℝ k = Q.toPolygon.edgeSet ℝ (f₂ k)) ∧
    poly2.edgeSet ℝ ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ =
      affineSegment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) := by
  intro f₂ poly2
  let idx0 : Fin Q.numVertices := ⟨0, by omega⟩
  let idxd : Fin Q.numVertices := ⟨d, by omega⟩
  have huv : Q.toPolygon idx0 ≠ Q.toPolygon idxd := fun h ↦ by
    have := congrArg Fin.val (simplePolygon_vertex_injective Q h)
    dsimp only [idx0, idxd] at this; omega
  have hf₂_rot : ∀ k : Fin (Q.numVertices - d + 1), k.val < Q.numVertices - d →
      f₂ (finRotate (Q.numVertices - d + 1) k) = finRotate Q.numVertices (f₂ k) := by
    intro k hk; apply Fin.ext
    have hrot2 : (finRotate (Q.numVertices - d + 1) k).val = k.val + 1 := by
      rw [finRotate_val_eq]; split_ifs <;> omega
    have hrotQ : (finRotate Q.numVertices (f₂ k)).val =
        if d + k.val + 1 < Q.numVertices then d + k.val + 1 else 0 := by
      rw [finRotate_val_eq]; simp only [f₂, hk, ↓reduceDIte]
    change (f₂ (finRotate (Q.numVertices - d + 1) k)).val = (finRotate Q.numVertices (f₂ k)).val
    rw [hrotQ]
    by_cases hlast : k.val + 1 < Q.numVertices - d
    · have hlt : d + k.val + 1 < Q.numVertices := by omega
      simp only [f₂, hrot2, hlast, ↓reduceDIte, hlt, ↓reduceIte]; omega
    · have hge : ¬ (d + k.val + 1 < Q.numVertices) := by omega
      simp only [f₂, hrot2, hlast, ↓reduceDIte, hge, ↓reduceIte]
  have hrot_last : finRotate (Q.numVertices - d + 1) ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ =
      ⟨0, Nat.zero_lt_succ _⟩ := by
    apply Fin.ext; rw [finRotate_val_eq]; simp
  have hf₂_last : f₂ ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ = idx0 := by
    apply Fin.ext; simp [f₂, idx0]
  have hf₂_zero : f₂ ⟨0, Nat.zero_lt_succ _⟩ = idxd := by
    have h0lt : 0 < Q.numVertices - d := by omega
    apply Fin.ext; simp only [f₂, idxd, h0lt, ↓reduceDIte]; omega
  have hedge_lt : ∀ k : Fin (Q.numVertices - d + 1), k.val < Q.numVertices - d →
      poly2.edgeSet ℝ k = Q.toPolygon.edgeSet ℝ (f₂ k) := by
    intro k hk
    change affineSegment ℝ (Q.toPolygon (f₂ k))
      (Q.toPolygon (f₂ (finRotate (Q.numVertices - d + 1) k))) = _
    rw [hf₂_rot k hk]; rfl
  have hedge_last : poly2.edgeSet ℝ ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ =
      affineSegment ℝ (Q.toPolygon idx0) (Q.toPolygon idxd) := by
    change affineSegment ℝ (Q.toPolygon (f₂ ⟨Q.numVertices - d, _⟩))
      (Q.toPolygon (f₂ (finRotate (Q.numVertices - d + 1) ⟨Q.numVertices - d, _⟩))) = _
    rw [hrot_last, hf₂_last, hf₂_zero]
  refine ⟨⟨?_, ?_⟩, hedge_lt, hedge_last⟩
  · intro k
    by_cases hk : k.val < Q.numVertices - d
    · change Q.toPolygon (f₂ k) ≠ Q.toPolygon (f₂ (finRotate (Q.numVertices - d + 1) k))
      rw [hf₂_rot k hk]
      exact Q.isSimple.hasNondegenerateEdges (f₂ k)
    · have hkd : k = ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change k.val = Q.numVertices - d; have := k.isLt; omega)
      rw [hkd]
      change Q.toPolygon (f₂ ⟨Q.numVertices - d, _⟩) ≠
        Q.toPolygon (f₂ (finRotate (Q.numVertices - d + 1) ⟨Q.numVertices - d, _⟩))
      rw [hrot_last, hf₂_last, hf₂_zero]; exact huv
  · intro a b x hab hxa hxb
    have hcase_lt_last : ∀ (k : Fin (Q.numVertices - d + 1)) (hk : k.val < Q.numVertices - d),
        x ∈ poly2.edgeSet ℝ k → x ∈ poly2.edgeSet ℝ ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ →
        (k = finRotate (Q.numVertices - d + 1) ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ ∧
          x = poly2 k) ∨
        (⟨Q.numVertices - d, Nat.lt_succ_self _⟩ = finRotate (Q.numVertices - d + 1) k ∧
          x = poly2 ⟨Q.numVertices - d, Nat.lt_succ_self _⟩) := by
      intro k hk hxk hxd
      rw [hedge_lt k hk] at hxk
      rw [hedge_last, affineSegment_eq_segment] at hxd
      have hx_bd : x ∈ polygonBoundary Q := edgeSet_subset_polygonBoundary Q (f₂ k) hxk
      rcases seg_end_of_bd_of_open_sub hdiag hx_bd hxd with rfl | rfl
      · have hk1 : k.val + 1 = Q.numVertices - d := by
          by_contra hne
          have h1 : idx0 ≠ f₂ k := fun h ↦ by
            have := congrArg Fin.val h; simp only [idx0, f₂, hk, ↓reduceDIte] at this; omega
          have h2 : idx0 ≠ finRotate Q.numVertices (f₂ k) := by
            intro h; have := congrArg Fin.val h
            rw [finRotate_val_eq] at this; simp only [idx0, f₂, hk, ↓reduceDIte] at this
            split_ifs at this; omega
          exact Q.isSimple.apply_notMem_edgeSet h1 h2 hxk
        right
        refine ⟨Fin.ext ?_, ?_⟩
        · change Q.numVertices - d = (finRotate (Q.numVertices - d + 1) k).val
          rw [finRotate_val_eq]; split_ifs <;> omega
        · change Q.toPolygon idx0 = Q.toPolygon (f₂ ⟨Q.numVertices - d, _⟩)
          rw [hf₂_last]
      · have hk0 : k.val = 0 := by
          by_contra hne
          have h1 : idxd ≠ f₂ k := fun h ↦ by
            have := congrArg Fin.val h; simp only [idxd, f₂, hk, ↓reduceDIte] at this; omega
          have h2 : idxd ≠ finRotate Q.numVertices (f₂ k) := by
            intro h; have := congrArg Fin.val h
            rw [finRotate_val_eq] at this; simp only [idxd, f₂, hk, ↓reduceDIte] at this
            split_ifs at this <;> omega
          exact Q.isSimple.apply_notMem_edgeSet h1 h2 hxk
        have hkeq : k = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hk0
        left; rw [hrot_last, hkeq]
        refine ⟨rfl, ?_⟩
        change Q.toPolygon idxd = Q.toPolygon (f₂ ⟨0, _⟩)
        rw [hf₂_zero]
    by_cases ha : a.val < Q.numVertices - d <;> by_cases hb : b.val < Q.numVertices - d
    · rw [hedge_lt a ha] at hxa; rw [hedge_lt b hb] at hxb
      have hfab : f₂ a ≠ f₂ b := fun h ↦ by
        have := congrArg Fin.val h; simp only [f₂, ha, hb, ↓reduceDIte] at this
        exact hab (Fin.ext (by omega))
      rcases Q.isSimple.eq_vertex_of_mem_edgeSet hfab hxa hxb with ⟨h1, hx⟩ | ⟨h1, hx⟩
      · left
        have h2 : f₂ b = f₂ (finRotate (Q.numVertices - d + 1) a) := h1.trans (hf₂_rot a ha).symm
        have hrot2 : (finRotate (Q.numVertices - d + 1) a).val = a.val + 1 := by
          rw [finRotate_val_eq]; split_ifs <;> omega
        have h2v := congrArg Fin.val h2
        by_cases hal : a.val + 1 < Q.numVertices - d
        · simp only [f₂, hb, hrot2, hal, ↓reduceDIte] at h2v
          exact ⟨Fin.ext (by omega), hx⟩
        · simp only [f₂, hb, hrot2, hal, ↓reduceDIte] at h2v; omega
      · right
        have h2 : f₂ a = f₂ (finRotate (Q.numVertices - d + 1) b) := h1.trans (hf₂_rot b hb).symm
        have hrot2 : (finRotate (Q.numVertices - d + 1) b).val = b.val + 1 := by
          rw [finRotate_val_eq]; split_ifs <;> omega
        have h2v := congrArg Fin.val h2
        by_cases hbl : b.val + 1 < Q.numVertices - d
        · simp only [f₂, ha, hrot2, hbl, ↓reduceDIte] at h2v
          exact ⟨Fin.ext (by omega), hx⟩
        · simp only [f₂, ha, hrot2, hbl, ↓reduceDIte] at h2v; omega
    · have hbd : b = ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change b.val = Q.numVertices - d; have := b.isLt; omega)
      rw [hbd] at hxb ⊢
      rcases hcase_lt_last a ha hxa hxb with h | h
      · exact Or.inr h
      · exact Or.inl h
    · have had : a = ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change a.val = Q.numVertices - d; have := a.isLt; omega)
      rw [had] at hxa ⊢
      exact hcase_lt_last b hb hxb hxa
    · have ha_lt := a.isLt; have hb_lt := b.isLt
      exact False.elim (hab (Fin.ext (by omega)))

private lemma splitSimplePolygon_zero (Q : SimplePolygon ℝ ℂ) [NeZero Q.numVertices]
    (h4 : 4 ≤ Q.numVertices) {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ Q.numVertices)
    (hdiag : openSegment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
      polygonInterior Q) :
    ∃ (P₁ P₂ : SimplePolygon ℝ ℂ) (_ : NeZero P₁.numVertices) (_ : NeZero P₂.numVertices),
      P₁.numVertices = d + 1 ∧
      P₂.numVertices = Q.numVertices - d + 1 ∧
      polygonRegion P₁ ∪ polygonRegion P₂ = polygonRegion Q ∧
      polygonRegion P₁ ∩ polygonRegion P₂ =
        segment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ∧
      segment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
        polygonBoundary P₁ ∧
      segment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
        polygonBoundary P₂ ∧
      (∀ k : Fin Q.numVertices,
        (∃ k₁ : Fin P₁.numVertices,
          segment ℝ (Q.toPolygon k) (Q.toPolygon (finRotate Q.numVertices k)) =
            segment ℝ (P₁.toPolygon k₁) (P₁.toPolygon (finRotate P₁.numVertices k₁))) ∨
        (∃ k₂ : Fin P₂.numVertices,
          segment ℝ (Q.toPolygon k) (Q.toPolygon (finRotate Q.numVertices k)) =
            segment ℝ (P₂.toPolygon k₂) (P₂.toPolygon (finRotate P₂.numVertices k₂)))) ∧
      (∃ k₁ : Fin P₁.numVertices,
        segment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) =
          segment ℝ (P₁.toPolygon k₁) (P₁.toPolygon (finRotate P₁.numVertices k₁))) ∧
      (∃ k₂ : Fin P₂.numVertices,
        segment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) =
          segment ℝ (P₂.toPolygon k₂) (P₂.toPolygon (finRotate P₂.numVertices k₂))) := by
  let idx0 : Fin Q.numVertices := ⟨0, by omega⟩
  let idxd : Fin Q.numVertices := ⟨d, by omega⟩
  let u : ℂ := Q.toPolygon idx0
  let v : ℂ := Q.toPolygon idxd
  have huv : u ≠ v := fun h ↦ by
    have := congrArg Fin.val (simplePolygon_vertex_injective Q h)
    dsimp only [idx0, idxd] at this; omega
  let f₁ : Fin (d + 1) → Fin Q.numVertices := fun k ↦ ⟨k.val, by have := k.isLt; omega⟩
  let poly1 : Polygon ℂ (d + 1) := ⟨fun k ↦ Q.toPolygon (f₁ k)⟩
  obtain ⟨hpoly1_simple, hpoly1_edge_lt, hpoly1_edge_last⟩ :=
    splitLeft_isSimple Q h4 hd2 hdn hdiag
  let f₂ : Fin (Q.numVertices - d + 1) → Fin Q.numVertices := fun k ↦
    if h : k.val < Q.numVertices - d then ⟨d + k.val, by omega⟩ else ⟨0, by omega⟩
  let poly2 : Polygon ℂ (Q.numVertices - d + 1) := ⟨fun k ↦ Q.toPolygon (f₂ k)⟩
  obtain ⟨hpoly2_simple, hpoly2_edge_lt, hpoly2_edge_last⟩ :=
    splitRight_isSimple Q h4 hd2 hdn hdiag
  let P₁ : SimplePolygon ℝ ℂ := ⟨d + 1, poly1, hpoly1_simple⟩
  let P₂ : SimplePolygon ℝ ℂ := ⟨Q.numVertices - d + 1, poly2, hpoly2_simple⟩
  have hnz1 : NeZero P₁.numVertices := ⟨Nat.succ_ne_zero d⟩
  have hnz2 : NeZero P₂.numVertices := ⟨Nat.succ_ne_zero _⟩
  let τ : Path u v :=
    { toFun := fun t ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hτ_range : range τ = segment ℝ u v := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      exact ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.mpr t.2.2, t.2.1, by ring, rfl⟩
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨⟨b, hb, by linarith⟩, ?_⟩
      change (1 - b) • u + b • v = a • u + b • v
      rw [show 1 - b = a by linarith]
  have hτ_inj : Function.Injective τ := by
    intro s t hst
    have hsub : ((s : ℝ) - (t : ℝ)) • (v - u) = 0 := by
      have h1 : (1 - (s : ℝ)) • u + (s : ℝ) • v - ((1 - (t : ℝ)) • u + (t : ℝ) • v) = 0 :=
        sub_eq_zero.mpr hst
      rw [← h1]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;> ring
    rcases smul_eq_zero.mp hsub with h0 | hvu
    · exact Subtype.ext (sub_eq_zero.mp h0)
    · exact False.elim (huv (sub_eq_zero.mp hvu).symm)
  have hτ_cross : τ.IsCrosscut (polygonInterior Q) := by
    rw [Path.isCrosscut_def]
    refine ⟨hτ_inj, ?_, ?_, ?_⟩
    · rw [frontier_polygonInterior, polygonBoundary_eq_boundary]
      exact Polygon.apply_mem_boundary (R := ℝ) (poly := Q.toPolygon) (i := idx0)
    · rw [frontier_polygonInterior, polygonBoundary_eq_boundary]
      exact Polygon.apply_mem_boundary (R := ℝ) (poly := Q.toPolygon) (i := idxd)
    · intro t ht
      exact hdiag ⟨1 - (t : ℝ), (t : ℝ), sub_pos.mpr ht.2, ht.1, by ring, rfl⟩
  have hbp0 : Q.toPolygon.boundaryParam 0 = u := by
    simpa [u, idx0] using Polygon.boundaryParam_natCast Q.toPolygon idx0
  have hbpd : Q.toPolygon.boundaryParam (d : ℝ) = v := by
    simpa [v, idxd] using Polygon.boundaryParam_natCast Q.toPolygon idxd
  let α : Path u v :=
    { toFun := fun t ↦ Q.toPolygon.boundaryParam ((t : ℝ) * (d : ℝ))
      continuous_toFun := Q.toPolygon.continuous_boundaryParam.comp (by fun_prop)
      source' := by simpa using hbp0
      target' := by simpa using hbpd }
  let β : Path u v :=
    { toFun := fun t ↦
        Q.toPolygon.boundaryParam ((Q.numVertices : ℝ) - (t : ℝ) * ((Q.numVertices - d : ℕ) : ℝ))
      continuous_toFun := Q.toPolygon.continuous_boundaryParam.comp (by fun_prop)
      source' := by
        simp only [Set.Icc.coe_zero, zero_mul, sub_zero]
        have hper := Q.toPolygon.periodic_boundaryParam 0
        rw [zero_add] at hper
        exact hper.trans hbp0
      target' := by
        simp only [Set.Icc.coe_one, one_mul]
        have hsub : (Q.numVertices : ℝ) - ((Q.numVertices - d : ℕ) : ℝ) = (d : ℝ) := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [hsub]; exact hbpd }
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd_pos : (0 : ℝ) < ((Q.numVertices - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_lt_n : (d : ℝ) < (Q.numVertices : ℝ) := Nat.cast_lt.mpr (by omega)
  have hcast_nd : ((Q.numVertices - d : ℕ) : ℝ) = (Q.numVertices : ℝ) - (d : ℝ) :=
    Nat.cast_sub (by omega)
  have hα_inj : Function.Injective α := by
    intro s t hst
    have hs : (s : ℝ) * (d : ℝ) ∈ Ico (0 : ℝ) Q.numVertices :=
      ⟨mul_nonneg s.2.1 hd_pos.le, by nlinarith [s.2.2]⟩
    have ht : (t : ℝ) * (d : ℝ) ∈ Ico (0 : ℝ) Q.numVertices :=
      ⟨mul_nonneg t.2.1 hd_pos.le, by nlinarith [t.2.2]⟩
    exact Subtype.ext (mul_right_cancel₀ hd_pos.ne' (Q.isSimple.injOn_boundaryParam hs ht hst))
  have hβ_inj : Function.Injective β := by
    intro s t hst
    have hmem_Ico : ∀ r : I, (0 : ℝ) < r →
        (Q.numVertices : ℝ) - (r : ℝ) * ((Q.numVertices - d : ℕ) : ℝ) ∈ Ico (0 : ℝ) Q.numVertices :=
      fun r hr ↦ ⟨by rw [hcast_nd]; nlinarith [r.2.2], by nlinarith⟩
    by_cases hs0 : (s : ℝ) = 0 <;> by_cases ht0 : (t : ℝ) = 0
    · exact Subtype.ext (hs0.trans ht0.symm)
    · have ht_pos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have h0 : β s = Q.toPolygon.boundaryParam 0 := by
        have : s = 0 := Subtype.ext hs0; rw [this, β.source, hbp0]
      have heq := Q.isSimple.injOn_boundaryParam ⟨le_rfl, by linarith⟩ (hmem_Ico t ht_pos)
        (h0.symm.trans hst)
      rw [hcast_nd] at heq; nlinarith [t.2.2]
    · have hs_pos : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have h0 : β t = Q.toPolygon.boundaryParam 0 := by
        have : t = 0 := Subtype.ext ht0; rw [this, β.source, hbp0]
      have heq := Q.isSimple.injOn_boundaryParam (hmem_Ico s hs_pos) ⟨le_rfl, by linarith⟩
        (hst.trans h0)
      rw [hcast_nd] at heq; nlinarith [s.2.2]
    · have hs_pos : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
      have ht_pos : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have heq := Q.isSimple.injOn_boundaryParam (hmem_Ico s hs_pos) (hmem_Ico t ht_pos) hst
      exact Subtype.ext (mul_right_cancel₀ hnd_pos.ne' (by linarith))
  have hα_range :
      range α = ⋃ k : Fin d, Q.toPolygon.edgeSet ℝ ⟨k.val, by have := k.isLt; omega⟩ := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      by_cases ht1 : (t : ℝ) = 1
      · refine mem_iUnion.mpr ⟨⟨d - 1, by omega⟩, ?_⟩
        have hrot : finRotate Q.numVertices ⟨d - 1, by omega⟩ = idxd := by
          apply Fin.ext; rw [finRotate_val_eq]; simp only [idxd]; split_ifs <;> omega
        have hv_mem : Q.toPolygon idxd ∈ Q.toPolygon.edgeSet ℝ ⟨d - 1, by omega⟩ := by
          rw [← hrot]
          exact Polygon.apply_finRotate_mem_edgeSet (R := ℝ) (poly := Q.toPolygon) ⟨d - 1, by omega⟩
        have h1 : α t = Q.toPolygon idxd := by
          have : t = 1 := Subtype.ext ht1; rw [this, α.target]
        rwa [h1]
      · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        let k : ℕ := Nat.floor ((t : ℝ) * (d : ℝ))
        have hk_lt : k < d := (Nat.floor_lt (mul_nonneg t.2.1 hd_pos.le)).mpr (by nlinarith)
        have hfr : (t : ℝ) * (d : ℝ) - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg t.2.1 hd_pos.le)),
           by linarith [Nat.lt_floor_add_one ((t : ℝ) * (d : ℝ))]⟩
        have hparam : Q.toPolygon.boundaryParam ((t : ℝ) * (d : ℝ)) =
            Q.toPolygon.edgePath ℝ ⟨k, by omega⟩ ((t : ℝ) * (d : ℝ) - k) := by
          have := Polygon.boundaryParam_natCast_add Q.toPolygon ⟨k, by omega⟩ hfr
          simpa [add_sub_cancel] using this
        refine mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
        change Q.toPolygon.boundaryParam ((t : ℝ) * (d : ℝ)) ∈ _
        rw [hparam]
        exact Polygon.edgePath_mem_edgeSet (poly := Q.toPolygon) ⟨k, by omega⟩ hfr
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      rw [Polygon.edgeSet_eq_image_edgePath] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      let r : ℝ := ((k.val : ℝ) + s) / (d : ℝ)
      have hr : r ∈ I := by
        refine ⟨div_nonneg (by linarith [hs.1, Nat.cast_nonneg (α := ℝ) k.val]) hd_pos.le,
          (div_le_one hd_pos).mpr ?_⟩
        have hk1 : (k.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast k.isLt
        linarith [hs.2]
      refine ⟨⟨r, hr⟩, ?_⟩
      change Q.toPolygon.boundaryParam (r * (d : ℝ)) = _
      rw [show r * (d : ℝ) = (k.val : ℝ) + s from div_mul_cancel₀ _ hd_pos.ne']
      exact Polygon.boundaryParam_natCast_add Q.toPolygon ⟨k.val, by have := k.isLt; omega⟩ hs
  have hβ_range : range β =
      ⋃ k : Fin (Q.numVertices - d),
        Q.toPolygon.edgeSet ℝ ⟨d + k.val, by have := k.isLt; omega⟩ := by
    ext z; constructor
    · rintro ⟨t, rfl⟩
      by_cases ht0 : (t : ℝ) = 0
      · refine mem_iUnion.mpr ⟨⟨Q.numVertices - d - 1, by omega⟩, ?_⟩
        have hrot : finRotate Q.numVertices ⟨d + (Q.numVertices - d - 1), by omega⟩ = idx0 := by
          apply Fin.ext; rw [finRotate_val_eq]; simp only [idx0]; split_ifs <;> omega
        have hu_mem : Q.toPolygon idx0 ∈
            Q.toPolygon.edgeSet ℝ ⟨d + (Q.numVertices - d - 1), by omega⟩ := by
          rw [← hrot]
          exact Polygon.apply_finRotate_mem_edgeSet (R := ℝ) (poly := Q.toPolygon)
            ⟨d + (Q.numVertices - d - 1), by omega⟩
        have h0 : β t = Q.toPolygon idx0 := by
          have : t = 0 := Subtype.ext ht0; rw [this, β.source]
        rwa [h0]
      · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        let x : ℝ := (Q.numVertices : ℝ) - (t : ℝ) * ((Q.numVertices - d : ℕ) : ℝ)
        have hx_lt : x < (Q.numVertices : ℝ) := by dsimp only [x]; nlinarith
        have hx_ge : (d : ℝ) ≤ x := by dsimp only [x]; rw [hcast_nd]; nlinarith [t.2.2]
        let j : ℕ := Nat.floor x
        have hj_ge : d ≤ j := Nat.le_floor hx_ge
        have hj_lt : j < Q.numVertices := (Nat.floor_lt (by linarith)).mpr hx_lt
        have hfr : x - (j : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Nat.floor_le (by linarith)), by linarith [Nat.lt_floor_add_one x]⟩
        have hparam : Q.toPolygon.boundaryParam x =
            Q.toPolygon.edgePath ℝ ⟨j, hj_lt⟩ (x - j) := by
          have := Polygon.boundaryParam_natCast_add Q.toPolygon ⟨j, hj_lt⟩ hfr
          simpa [add_sub_cancel] using this
        refine mem_iUnion.mpr ⟨⟨j - d, by omega⟩, ?_⟩
        change Q.toPolygon.boundaryParam x ∈ _
        have hidx : (⟨d + (j - d), by omega⟩ : Fin Q.numVertices) = ⟨j, hj_lt⟩ :=
          Fin.ext (by change d + (j - d) = j; omega)
        rw [hidx, hparam]
        exact Polygon.edgePath_mem_edgeSet (poly := Q.toPolygon) ⟨j, hj_lt⟩ hfr
    · intro hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      rw [Polygon.edgeSet_eq_image_edgePath] at hk
      obtain ⟨s, hs, rfl⟩ := hk
      have hklt := k.isLt
      let x : ℝ := ((d + k.val : ℕ) : ℝ) + s
      let r : ℝ := ((Q.numVertices : ℝ) - x) / ((Q.numVertices - d : ℕ) : ℝ)
      have hr : r ∈ I := by
        have hk1 : (d + k.val : ℝ) + 1 ≤ (Q.numVertices : ℝ) := by
          have : d + k.val + 1 ≤ Q.numVertices := by omega
          exact_mod_cast this
        refine ⟨div_nonneg (by dsimp only [x]; push_cast; linarith [hs.2]) hnd_pos.le,
          (div_le_one hnd_pos).mpr ?_⟩
        dsimp only [x]; rw [hcast_nd]; push_cast; linarith [hs.1, Nat.cast_nonneg (α := ℝ) k.val]
      refine ⟨⟨r, hr⟩, ?_⟩
      change Q.toPolygon.boundaryParam ((Q.numVertices : ℝ) - r * ((Q.numVertices - d : ℕ) : ℝ)) = _
      have hmul : (Q.numVertices : ℝ) - r * ((Q.numVertices - d : ℕ) : ℝ) = x := by
        dsimp only [r]; rw [div_mul_cancel₀ _ hnd_pos.ne']; ring
      rw [hmul]
      exact Polygon.boundaryParam_natCast_add Q.toPolygon ⟨d + k.val, by omega⟩ hs
  have hα_sub : range α ⊆ frontier (polygonInterior Q) := by
    rw [frontier_polygonInterior, polygonBoundary_eq_boundary]
    rintro _ ⟨t, rfl⟩; exact Polygon.boundaryParam_mem_boundary _ _
  have hβ_sub : range β ⊆ frontier (polygonInterior Q) := by
    rw [frontier_polygonInterior, polygonBoundary_eq_boundary]
    rintro _ ⟨t, rfl⟩; exact Polygon.boundaryParam_mem_boundary _ _
  have hαβ_inter : range α ∩ range β = {u, v} := by
    ext z; constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
      by_cases ht0 : (t : ℝ) = 0
      · left; have : t = 0 := Subtype.ext ht0; rw [← hst, this, β.source]
      · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hs_mem : (s : ℝ) * (d : ℝ) ∈ Ico (0 : ℝ) Q.numVertices :=
          ⟨mul_nonneg s.2.1 hd_pos.le, by nlinarith [s.2.2]⟩
        have ht_mem : (Q.numVertices : ℝ) - (t : ℝ) * ((Q.numVertices - d : ℕ) : ℝ) ∈
            Ico (0 : ℝ) Q.numVertices :=
          ⟨by rw [hcast_nd]; nlinarith [t.2.2], by nlinarith⟩
        have heq := Q.isSimple.injOn_boundaryParam hs_mem ht_mem hst.symm
        have hsd : (s : ℝ) * (d : ℝ) = (d : ℝ) := by rw [hcast_nd] at heq; nlinarith [s.2.2, t.2.2]
        right
        change Q.toPolygon.boundaryParam ((s : ℝ) * (d : ℝ)) = v
        rw [hsd]; exact hbpd
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, β.target⟩⟩
  have hbd1 : polygonBoundary P₁ = range τ ∪ range α := by
    rw [polygonBoundary_eq_boundary, Polygon.boundary, hτ_range, hα_range]
    ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hlt : k.val < d
      · right; refine ⟨⟨k.val, hlt⟩, ?_⟩
        change z ∈ poly1.edgeSet ℝ k at hk
        rw [hpoly1_edge_lt k hlt] at hk; exact hk
      · left
        have hkd : k = ⟨d, Nat.lt_succ_self d⟩ :=
          Fin.ext (by change k.val = d; have := k.isLt; dsimp only [P₁] at this; omega)
        change z ∈ poly1.edgeSet ℝ k at hk
        rw [hkd, hpoly1_edge_last, affineSegment_eq_segment, segment_symm] at hk
        exact hk
    · rintro (hz | ⟨k, hk⟩)
      · refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_⟩
        change z ∈ poly1.edgeSet ℝ ⟨d, Nat.lt_succ_self d⟩
        rw [hpoly1_edge_last, affineSegment_eq_segment, segment_symm]; exact hz
      · refine ⟨⟨k.val, show k.val < d + 1 by have := k.isLt; omega⟩, ?_⟩
        change z ∈ poly1.edgeSet ℝ ⟨k.val, by have := k.isLt; omega⟩
        rw [hpoly1_edge_lt ⟨k.val, by have := k.isLt; omega⟩ k.isLt]; exact hk
  have hbd2 : polygonBoundary P₂ = range τ ∪ range β := by
    rw [polygonBoundary_eq_boundary, Polygon.boundary, hτ_range, hβ_range]
    ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨k, hk⟩
      by_cases hlt : k.val < Q.numVertices - d
      · right; refine ⟨⟨k.val, hlt⟩, ?_⟩
        change z ∈ poly2.edgeSet ℝ k at hk
        rw [hpoly2_edge_lt k hlt] at hk
        simpa only [f₂, hlt, ↓reduceDIte] using hk
      · left
        have hkd : k = ⟨Q.numVertices - d, Nat.lt_succ_self _⟩ := by
          apply Fin.ext
          change k.val = Q.numVertices - d
          have := k.isLt; dsimp only [P₂] at this; omega
        change z ∈ poly2.edgeSet ℝ k at hk
        rw [hkd, hpoly2_edge_last, affineSegment_eq_segment] at hk
        exact hk
    · rintro (hz | ⟨k, hk⟩)
      · refine ⟨⟨Q.numVertices - d, Nat.lt_succ_self _⟩, ?_⟩
        change z ∈ poly2.edgeSet ℝ ⟨Q.numVertices - d, Nat.lt_succ_self _⟩
        rw [hpoly2_edge_last, affineSegment_eq_segment]; exact hz
      · refine ⟨⟨k.val, show k.val < Q.numVertices - d + 1 by have := k.isLt; omega⟩, ?_⟩
        change z ∈ poly2.edgeSet ℝ ⟨k.val, by have := k.isLt; omega⟩
        rw [hpoly2_edge_lt ⟨k.val, by have := k.isLt; omega⟩ k.isLt]
        simpa only [f₂, k.isLt, ↓reduceDIte] using hk
  have hU_open : IsOpen (polygonInterior Q) := isOpen_polygonInterior Q
  have hU_bdd : Bornology.IsBounded (polygonInterior Q) := isBounded_polygonInterior Q
  have hU_JC : IsJordanCurve (frontier (polygonInterior Q)) := by
    rw [frontier_polygonInterior]; exact isJordanCurve_polygonBoundary Q
  have hunion : polygonRegion P₁ ∪ polygonRegion P₂ = polygonRegion Q := by
    rw [polygonRegion_eq_filledHull, polygonRegion_eq_filledHull, hbd1, hbd2,
      hτ_cross.filledHull_union_filledHull_eq_closure hU_open hU_bdd hU_JC hα_inj hβ_inj
        hα_sub hβ_sub hαβ_inter,
      closure_polygonInterior]
  have hinter : polygonRegion P₁ ∩ polygonRegion P₂ = segment ℝ u v := by
    rw [polygonRegion_eq_filledHull, polygonRegion_eq_filledHull, hbd1, hbd2,
      hτ_cross.filledHull_inter_filledHull_eq_range hU_open hU_bdd hU_JC hα_inj hβ_inj
        hα_sub hβ_sub hαβ_inter,
      hτ_range]
  refine ⟨P₁, P₂, hnz1, hnz2, rfl, rfl, hunion, hinter, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbd1, hτ_range]; exact subset_union_left
  · rw [hbd2, hτ_range]; exact subset_union_left
  · intro k
    have hklt := k.isLt
    by_cases hk : k.val < d
    · left
      refine ⟨⟨k.val, show k.val < d + 1 by omega⟩, ?_⟩
      have he := hpoly1_edge_lt ⟨k.val, by omega⟩ hk
      rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment,
        affineSegment_eq_segment] at he
      exact he.symm
    · right
      have hk2 : k.val - d < Q.numVertices - d := by omega
      refine ⟨⟨k.val - d, show k.val - d < Q.numVertices - d + 1 by omega⟩, ?_⟩
      have he : poly2.edgeSet ℝ ⟨k.val - d, by omega⟩ =
          Q.toPolygon.edgeSet ℝ (f₂ ⟨k.val - d, by omega⟩) :=
        hpoly2_edge_lt ⟨k.val - d, by omega⟩ hk2
      have hf2k : f₂ ⟨k.val - d, by omega⟩ = k := by
        apply Fin.ext; simp only [f₂, hk2, ↓reduceDIte]; omega
      rw [hf2k, Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment,
        affineSegment_eq_segment] at he
      exact he.symm
  · refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_⟩
    have he := hpoly1_edge_last
    rw [Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment] at he
    rw [segment_symm]
    exact he.symm
  · refine ⟨⟨Q.numVertices - d, Nat.lt_succ_self _⟩, ?_⟩
    have he := hpoly2_edge_last
    rw [Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment] at he
    exact he.symm

/-- Splitting an arbitrary simple `n`-gon (`4 ≤ n`) along an internal diagonal `(i, j)`. -/
theorem splitSimplePolygon (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices]
    (h4 : 4 ≤ P.numVertices) {i j : Fin P.numVertices}
    (hij : i ≠ j) (hni : finRotate P.numVertices i ≠ j) (hnj : finRotate P.numVertices j ≠ i)
    (hdiag : openSegment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ polygonInterior P) :
    ∃ (P₁ P₂ : SimplePolygon ℝ ℂ) (_ : NeZero P₁.numVertices) (_ : NeZero P₂.numVertices),
      3 ≤ P₁.numVertices ∧
      3 ≤ P₂.numVertices ∧
      P₁.numVertices + P₂.numVertices = P.numVertices + 2 ∧
      polygonRegion P₁ ∪ polygonRegion P₂ = polygonRegion P ∧
      polygonRegion P₁ ∩ polygonRegion P₂ = segment ℝ (P.toPolygon i) (P.toPolygon j) ∧
      segment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ polygonBoundary P₁ ∧
      segment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ polygonBoundary P₂ ∧
      (∀ k : Fin P.numVertices,
        (∃ k₁ : Fin P₁.numVertices,
          segment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) =
            segment ℝ (P₁.toPolygon k₁) (P₁.toPolygon (finRotate P₁.numVertices k₁))) ∨
        (∃ k₂ : Fin P₂.numVertices,
          segment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) =
            segment ℝ (P₂.toPolygon k₂) (P₂.toPolygon (finRotate P₂.numVertices k₂)))) ∧
      (∃ k₁ : Fin P₁.numVertices,
        segment ℝ (P.toPolygon i) (P.toPolygon j) =
          segment ℝ (P₁.toPolygon k₁) (P₁.toPolygon (finRotate P₁.numVertices k₁))) ∧
      (∃ k₂ : Fin P₂.numVertices,
        segment ℝ (P.toPolygon i) (P.toPolygon j) =
          segment ℝ (P₂.toPolygon k₂) (P₂.toPolygon (finRotate P₂.numVertices k₂))) := by
  let Q := rotateN P i.val
  have hQ_nv : Q.numVertices = P.numVertices := rotateN_numVertices P i.val
  have hnzQ : NeZero Q.numVertices := ⟨by omega⟩
  have hQ4 : 4 ≤ Q.numVertices := by omega
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  let d : ℕ := (j.val + P.numVertices - i.val) % P.numVertices
  have hd_lt : d < P.numVertices := Nat.mod_lt _ (by omega)
  have hd_add : (d + i.val) % P.numVertices = j.val := by
    dsimp only [d]
    rw [Nat.mod_add_mod]
    have hadd : j.val + P.numVertices - i.val + i.val = j.val + P.numVertices := by omega
    rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_add, Nat.mod_eq_of_lt hi_lt] at hd_add
    exact hij (Fin.ext hd_add)
  have hd_ne1 : d ≠ 1 := by
    intro h1
    apply hni; apply Fin.ext
    rw [finRotate_val_mod]
    rw [h1, add_comm] at hd_add; exact hd_add
  have hd_ne_sub1 : d ≠ P.numVertices - 1 := by
    intro h1
    apply hnj; apply Fin.ext
    rw [finRotate_val_mod]
    rw [h1] at hd_add
    have h3 : (j.val + 1) % P.numVertices = ((P.numVertices - 1 + i.val) % P.numVertices + 1) %
        P.numVertices := by rw [hd_add]
    rw [Nat.mod_add_mod] at h3
    have h4' : P.numVertices - 1 + i.val + 1 = i.val + P.numVertices := by omega
    rw [h4', Nat.add_mod_right, Nat.mod_eq_of_lt hi_lt] at h3
    exact h3
  have hd2 : 2 ≤ d := by omega
  have hdn : d + 2 ≤ Q.numVertices := by omega
  have hQ0 : Q.toPolygon ⟨0, by omega⟩ = P.toPolygon i := by
    rw [rotateN_vertex_val]
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt hi_lt]
  have hQd : Q.toPolygon ⟨d, by omega⟩ = P.toPolygon j := by
    rw [rotateN_vertex_val]
    congr 1; exact Fin.ext hd_add
  have hdiagQ : openSegment ℝ (Q.toPolygon ⟨0, by omega⟩) (Q.toPolygon ⟨d, by omega⟩) ⊆
      polygonInterior Q := by
    rw [hQ0, hQd, polygonInterior_rotateN]; exact hdiag
  obtain ⟨P₁, P₂, hnz1, hnz2, hm1, hm2, hun, hin, hbd1, hbd2, hedges, hseg1, hseg2⟩ :=
    splitSimplePolygon_zero Q hQ4 hd2 hdn hdiagQ
  refine ⟨P₁, P₂, hnz1, hnz2, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [polygonRegion_rotateN] at hun
  · rwa [hQ0, hQd] at hin
  · rwa [hQ0, hQd] at hbd1
  · rwa [hQ0, hQd] at hbd2
  · intro k
    have hk_lt := k.isLt
    let k' : Fin Q.numVertices :=
      ⟨(k.val + P.numVertices - i.val) % P.numVertices, by
        have := Nat.mod_lt (k.val + P.numVertices - i.val) (by omega : 0 < P.numVertices)
        omega⟩
    have hQk : Q.toPolygon.edgeSet ℝ k' = P.toPolygon.edgeSet ℝ k := by
      rw [rotateN_edgeSet_eq]
      congr 1; apply Fin.ext
      dsimp only [k']
      rw [Nat.mod_add_mod]
      have hadd : k.val + P.numVertices - i.val + i.val = k.val + P.numVertices := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
    have hseg_eq : segment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) =
        segment ℝ (Q.toPolygon k') (Q.toPolygon (finRotate Q.numVertices k')) := by
      rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment,
        affineSegment_eq_segment] at hQk
      exact hQk.symm
    rw [hseg_eq]
    exact hedges k'
  · rwa [hQ0, hQd] at hseg1
  · rwa [hQ0, hQd] at hseg2

/-! ### Part 2: Inductive Triangulation Trees (`PolygonDecomp`) -/

/-- A binary triangulation tree decomposing a planar region `R ⊆ ℂ` into `m` nondegenerate closed
triangles glued along boundary chords,
  where each split chord lies on the frontier of both halves. -/
inductive PolygonDecomp : Set ℂ → ℕ → Type
  | leaf (a b c : ℂ) (hnc : cross2D (b - a) (c - a) ≠ 0) :
      PolygonDecomp (convexHull ℝ ({a, b, c} : Set ℂ)) 1
  | split {R₁ R₂ : Set ℂ} {m₁ m₂ : ℕ} (u v : ℂ)
      (d₁ : PolygonDecomp R₁ m₁) (d₂ : PolygonDecomp R₂ m₂)
      (hinter : R₁ ∩ R₂ = segment ℝ u v)
      (hfront₁ : segment ℝ u v ⊆ frontier R₁)
      (hfront₂ : segment ℝ u v ⊆ frontier R₂) :
      PolygonDecomp (R₁ ∪ R₂) (m₁ + m₂)

/-- Predicate stating that `segment ℝ u v` is contained in a single leaf triangle of `d`. -/
def PolygonDecomp.SegInLeaf : ∀ {R : Set ℂ} {m : ℕ}, PolygonDecomp R m → ℂ → ℂ → Prop
  | _, _, .leaf a b c _, u, v => segment ℝ u v ⊆ convexHull ℝ ({a, b, c} : Set ℂ)
  | _, _, .split _ _ d₁ d₂ _ _ _, u, v => d₁.SegInLeaf u v ∨ d₂.SegInLeaf u v

/-- Unfolding `SegInLeaf` on a leaf triangle. -/
theorem PolygonDecomp.segInLeaf_leaf_iff {a b c u v : ℂ} {hnc : cross2D (b - a) (c - a) ≠ 0} :
    (PolygonDecomp.leaf a b c hnc).SegInLeaf u v ↔
      segment ℝ u v ⊆ convexHull ℝ ({a, b, c} : Set ℂ) := by
  rfl

/-- Unfolding `SegInLeaf` on a split node. -/
theorem PolygonDecomp.segInLeaf_split_iff {R₁ R₂ : Set ℂ} {m₁ m₂ : ℕ} {u₀ v₀ u v : ℂ}
    {d₁ : PolygonDecomp R₁ m₁} {d₂ : PolygonDecomp R₂ m₂}
    {hi : R₁ ∩ R₂ = segment ℝ u₀ v₀} {hf₁ : segment ℝ u₀ v₀ ⊆ frontier R₁}
    {hf₂ : segment ℝ u₀ v₀ ⊆ frontier R₂} :
    (PolygonDecomp.split u₀ v₀ d₁ d₂ hi hf₁ hf₂).SegInLeaf u v ↔
      d₁.SegInLeaf u v ∨ d₂.SegInLeaf u v := by
  rfl

/-- Predicate stating that every split chord in `d` lies inside a single leaf of each child. -/
def PolygonDecomp.ChordInLeaves : ∀ {R : Set ℂ} {m : ℕ}, PolygonDecomp R m → Prop
  | _, _, .leaf _ _ _ _ => True
  | _, _, .split u v d₁ d₂ _ _ _ =>
      d₁.SegInLeaf u v ∧ d₂.SegInLeaf u v ∧ d₁.ChordInLeaves ∧ d₂.ChordInLeaves

/-- Every leaf trivially satisfies `ChordInLeaves`. -/
theorem PolygonDecomp.chordInLeaves_leaf {a b c : ℂ} {hnc : cross2D (b - a) (c - a) ≠ 0} :
    (PolygonDecomp.leaf a b c hnc).ChordInLeaves := by
  trivial

/-- Unfolding `ChordInLeaves` on a split node. -/
theorem PolygonDecomp.chordInLeaves_split_iff {R₁ R₂ : Set ℂ} {m₁ m₂ : ℕ} {u v : ℂ}
    {d₁ : PolygonDecomp R₁ m₁} {d₂ : PolygonDecomp R₂ m₂}
    {hi : R₁ ∩ R₂ = segment ℝ u v} {hf₁ : segment ℝ u v ⊆ frontier R₁}
    {hf₂ : segment ℝ u v ⊆ frontier R₂} :
    (PolygonDecomp.split u v d₁ d₂ hi hf₁ hf₂).ChordInLeaves ↔
      d₁.SegInLeaf u v ∧ d₂.SegInLeaf u v ∧ d₁.ChordInLeaves ∧ d₂.ChordInLeaves := by
  rfl

/-- A segment contained in a leaf of `d` is contained in the region `R`. -/
theorem PolygonDecomp.segInLeaf_subset {R : Set ℂ} {m : ℕ} {d : PolygonDecomp R m} {u v : ℂ}
    (h : d.SegInLeaf u v) : segment ℝ u v ⊆ R := by
  induction d with
  | leaf _ _ _ _ => exact h
  | split _ _ d₁ d₂ _ _ _ ih₁ ih₂ =>
    rcases h with h₁ | h₂
    · exact (ih₁ h₁).trans subset_union_left
    · exact (ih₂ h₂).trans subset_union_right

/-- Every region carrying a `PolygonDecomp` is compact. -/
theorem PolygonDecomp.isCompact {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m) : IsCompact R := by
  induction d with
  | leaf a b c _ =>
    exact ((Set.toFinite ({a, b, c} : Set ℂ)).isCompact_convexHull (𝕜 := ℝ))
  | split _ _ _ _ _ _ _ ih₁ ih₂ => exact ih₁.union ih₂

/-- Every region carrying a `PolygonDecomp` is closed. -/
theorem PolygonDecomp.isClosed {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m) : IsClosed R :=
  d.isCompact.isClosed

/-- Every point of a `PolygonDecomp` region lies in a single leaf triangle (as a singleton segment).
-/
theorem PolygonDecomp.mem_segInLeaf_self {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m) {x : ℂ}
    (hx : x ∈ R) : d.SegInLeaf x x := by
  induction d with
  | leaf a b c _ =>
    simpa [PolygonDecomp.SegInLeaf, segment_same] using hx
  | split _ _ d₁ d₂ _ _ _ ih₁ ih₂ =>
    rcases hx with hx₁ | hx₂
    · exact Or.inl (ih₁ hx₁)
    · exact Or.inr (ih₂ hx₂)

/-- Predicate asserting a property `Q` on every leaf triangle of `d`. -/
def PolygonDecomp.ForallLeaves (Q : Set ℂ → Prop) :
    ∀ {R : Set ℂ} {m : ℕ}, PolygonDecomp R m → Prop
  | _, _, .leaf a b c _ => Q (convexHull ℝ ({a, b, c} : Set ℂ))
  | _, _, .split _ _ d₁ d₂ _ _ _ => d₁.ForallLeaves Q ∧ d₂.ForallLeaves Q

/-- Unfolding `ForallLeaves` on a leaf triangle. -/
theorem PolygonDecomp.forallLeaves_leaf_iff {Q : Set ℂ → Prop} {a b c : ℂ}
    {hnc : cross2D (b - a) (c - a) ≠ 0} :
    (PolygonDecomp.leaf a b c hnc).ForallLeaves Q ↔ Q (convexHull ℝ ({a, b, c} : Set ℂ)) := by
  rfl

/-- Unfolding `ForallLeaves` on a split node. -/
theorem PolygonDecomp.forallLeaves_split_iff {Q : Set ℂ → Prop} {R₁ R₂ : Set ℂ} {m₁ m₂ : ℕ}
    {u v : ℂ} {d₁ : PolygonDecomp R₁ m₁} {d₂ : PolygonDecomp R₂ m₂}
    {hi : R₁ ∩ R₂ = segment ℝ u v} {hf₁ : segment ℝ u v ⊆ frontier R₁}
    {hf₂ : segment ℝ u v ⊆ frontier R₂} :
    (PolygonDecomp.split u v d₁ d₂ hi hf₁ hf₂).ForallLeaves Q ↔
      d₁.ForallLeaves Q ∧ d₂.ForallLeaves Q := by
  rfl

/-- If `d.SegInLeaf u v` and `Q` holds on every leaf, then some leaf `T ⊆ R` satisfies
`segment ℝ u v ⊆ T ∧ Q T`. -/
theorem PolygonDecomp.exists_leaf_of_segInLeaf {R : Set ℂ} {m : ℕ} {d : PolygonDecomp R m}
    {Q : Set ℂ → Prop} (hQ : d.ForallLeaves Q) {u v : ℂ} (hs : d.SegInLeaf u v) :
    ∃ T : Set ℂ, T ⊆ R ∧ segment ℝ u v ⊆ T ∧ Q T := by
  induction d with
  | leaf a b c _ => exact ⟨_, Subset.rfl, hs, hQ⟩
  | split _ _ d₁ d₂ _ _ _ ih₁ ih₂ =>
    rcases hs with h₁ | h₂
    · obtain ⟨T, hTR, hsub, hQT⟩ := ih₁ hQ.1 h₁
      exact ⟨T, hTR.trans subset_union_left, hsub, hQT⟩
    · obtain ⟨T, hTR, hsub, hQT⟩ := ih₂ hQ.2 h₂
      exact ⟨T, hTR.trans subset_union_right, hsub, hQT⟩

/-- **Simple Polygon Triangulation Theorem**: every simple `n`-gon `P` admits a binary
triangulation tree `PolygonDecomp (polygonRegion P) (P.numVertices - 2)` in which every split
chord and every boundary edge of `P` lies inside a single leaf triangle. -/
theorem exists_polygonDecomp (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices] :
    ∃ d : PolygonDecomp (polygonRegion P) (P.numVertices - 2),
      d.ChordInLeaves ∧
      ∀ k : Fin P.numVertices,
        d.SegInLeaf (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) := by
  suffices h : ∀ n : ℕ, ∀ (P : SimplePolygon ℝ ℂ) [NeZero P.numVertices],
      P.numVertices = n →
      ∃ d : PolygonDecomp (polygonRegion P) (n - 2),
        d.ChordInLeaves ∧
        ∀ k : Fin P.numVertices,
          d.SegInLeaf (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) by
    exact h P.numVertices P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hnz hn
    have h3 : 3 ≤ P.numVertices := P.isSimple.three_le
    by_cases h3eq : P.numVertices = 3
    · have hn3 : n - 2 = 1 := by omega
      obtain ⟨hnc, hreg⟩ := polygonRegion_eq_convexHull_of_three P h3eq
      let d0 : PolygonDecomp (convexHull ℝ ({P.toPolygon ⟨0, by omega⟩,
          P.toPolygon ⟨1, by omega⟩, P.toPolygon ⟨2, by omega⟩} : Set ℂ)) 1 :=
        PolygonDecomp.leaf _ _ _ hnc
      have hd : ∃ d : PolygonDecomp (polygonRegion P) (n - 2),
          d.ChordInLeaves ∧
          ∀ k : Fin P.numVertices,
            d.SegInLeaf (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) := by
        rw [hreg, hn3]
        refine ⟨d0, trivial, fun k ↦ ?_⟩
        have hsub : segment ℝ (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) ⊆
            polygonRegion P :=
          (edge_segment_subset_polygonBoundary P k).trans (polygonBoundary_subset_polygonRegion P)
        simpa [d0, PolygonDecomp.SegInLeaf, hreg] using hsub
      exact hd
    · have h4 : 4 ≤ P.numVertices := by omega
      obtain ⟨i, j, hij, hni, hnj, hdiag⟩ := exists_internal_diagonal P h4
      obtain ⟨P₁, P₂, hnz1, hnz2, h31, h32, hsum, hun, hin, hbd1, hbd2, hedges, hseg1, hseg2⟩ :=
        splitSimplePolygon P h4 hij.symm hni.symm hnj.symm hdiag
      have hm1_lt : P₁.numVertices < n := by omega
      have hm2_lt : P₂.numVertices < n := by omega
      obtain ⟨d₁, hch1, he1⟩ := ih P₁.numVertices hm1_lt P₁ rfl
      obtain ⟨d₂, hch2, he2⟩ := ih P₂.numVertices hm2_lt P₂ rfl
      have hcount : (P₁.numVertices - 2) + (P₂.numVertices - 2) = n - 2 := by omega
      have hfr1 : segment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ frontier (polygonRegion P₁) := by
        rw [frontier_polygonRegion]; exact hbd1
      have hfr2 : segment ℝ (P.toPolygon i) (P.toPolygon j) ⊆ frontier (polygonRegion P₂) := by
        rw [frontier_polygonRegion]; exact hbd2
      let d_raw : PolygonDecomp (polygonRegion P₁ ∪ polygonRegion P₂)
          ((P₁.numVertices - 2) + (P₂.numVertices - 2)) :=
        PolygonDecomp.split (P.toPolygon i) (P.toPolygon j) d₁ d₂ hin hfr1 hfr2
      have hseg_transport : ∀ {R : Set ℂ} {m : ℕ} (d : PolygonDecomp R m) {a b c e : ℂ},
          segment ℝ a b = segment ℝ c e → d.SegInLeaf c e → d.SegInLeaf a b := by
        intro R m d a b c e heq hs
        induction d with
        | leaf _ _ _ _ => simpa [PolygonDecomp.SegInLeaf, heq] using hs
        | split _ _ _ _ _ _ _ iha ihb =>
          rcases hs with hl | hr
          · exact Or.inl (iha hl)
          · exact Or.inr (ihb hr)
      have hseg_d1 : d₁.SegInLeaf (P.toPolygon i) (P.toPolygon j) := by
        obtain ⟨k₁, hk₁⟩ := hseg1
        exact hseg_transport d₁ hk₁ (he1 k₁)
      have hseg_d2 : d₂.SegInLeaf (P.toPolygon i) (P.toPolygon j) := by
        obtain ⟨k₂, hk₂⟩ := hseg2
        exact hseg_transport d₂ hk₂ (he2 k₂)
      have hed_raw : ∀ k : Fin P.numVertices,
          d_raw.SegInLeaf (P.toPolygon k) (P.toPolygon (finRotate P.numVertices k)) := by
        intro k
        rcases hedges k with ⟨k₁, hk₁⟩ | ⟨k₂, hk₂⟩
        · exact Or.inl (hseg_transport d₁ hk₁ (he1 k₁))
        · exact Or.inr (hseg_transport d₂ hk₂ (he2 k₂))
      have hch_raw : d_raw.ChordInLeaves := ⟨hseg_d1, hseg_d2, hch1, hch2⟩
      rw [← hun, ← hcount]
      exact ⟨d_raw, hch_raw, hed_raw⟩

end

end Papers.arxiv_2405_21034
