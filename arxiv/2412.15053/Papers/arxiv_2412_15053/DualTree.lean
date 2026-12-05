module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Anil Maheshwari, Joseph S. B.
   Mitchell, Saeed Odak, Valentin Polishchuk, Thomas Shermer, "Contiguous Boundary Guarding",
   arXiv:2412.15053, https://arxiv.org/abs/2412.15053. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2412_15053.Triangulation

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Polygon triangulations and dual trees

This module proves that every simple polygon `poly : Polygon ℂ n` with `n ≥ 3` vertices admits a
triangulation `PolygonTriangulation poly` into `n - 2` triangles contained in `polyRegion poly`,
whose dual graph is a tree on `n - 2` vertices satisfying `deg(t) + owned(t) = 3` and the
outerplanar cut-arc correspondence between dual edges and contiguous cyclic arcs of boundary edges.

## Main definitions

* `Papers.arxiv_2412_15053.PolygonTriangulation`: bundled triangulation of a simple `n`-gon
  (`n ≥ 3`) with `n - 2` triangles, boundary-edge ownership, dual tree, degree identity, and
  outerplanar cut-arc property.

## Main results

* `Papers.arxiv_2412_15053.PolygonTriangulation.sees_of_mem_verts`: any vertex belonging to a
  triangle `t` sees every point on every boundary edge owned by `t`.
* `Papers.arxiv_2412_15053.exists_polygonTriangulation`: every simple polygon with `n ≥ 3`
  vertices admits a `PolygonTriangulation`.
-/

public section

namespace Papers.arxiv_2412_15053

open Set

/-! ### Splitting a simple polygon along an internal diagonal -/

/-- Forward cyclic distance from `a` to `b` in `Fin n`. -/
private def cyclicDist {n : ℕ} (a b : Fin n) : ℕ :=
  (b.val + n - a.val) % n

private theorem shiftFin_cyclicDist {n : ℕ} [NeZero n] (a b : Fin n) :
    shiftFin a (cyclicDist a b) = b := by
  ext
  simp only [shiftFin_eq, cyclicDist]
  have ha : a.val < n := a.isLt
  have hb : b.val < n := b.isLt
  by_cases h : a.val ≤ b.val
  · have h1 : (b.val + n - a.val) % n = b.val - a.val := by
      rw [show b.val + n - a.val = (b.val - a.val) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt hb]
  · have h1 : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a.val + (b.val + n - a.val) = b.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem shiftFin_self_n {n : ℕ} [NeZero n] (a : Fin n) : shiftFin a n = a := by
  ext
  simp [shiftFin_eq, Nat.mod_eq_of_lt a.isLt]

private theorem cyclicDist_bounds_of_diag {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {a b : Fin n}
    (hdiag : IsInternalDiagonal poly a b) :
    2 ≤ cyclicDist a b ∧ cyclicDist a b + 2 ≤ n := by
  obtain ⟨hab, hba, hab', _⟩ := isInternalDiagonal_iff.mp hdiag
  have hlt : cyclicDist a b < n := Nat.mod_lt _ (NeZero.pos n)
  have h0 : cyclicDist a b ≠ 0 := by
    intro h
    have := shiftFin_cyclicDist a b
    rw [h, shiftFin_zero] at this
    exact hab this
  have h1 : cyclicDist a b ≠ 1 := by
    intro h
    have := shiftFin_cyclicDist a b
    rw [h, shiftFin_one] at this
    exact hba this.symm
  have hm1 : cyclicDist a b ≠ n - 1 := by
    intro h
    have hshift : nextVertex b = a := by
      rw [← shiftFin_cyclicDist a b, h, ← shiftFin_succ, show n - 1 + 1 = n by omega,
        shiftFin_self_n]
    exact hab' hshift.symm
  omega

private theorem mem_segment_iff_openSegment_or_endpoints {p q z : ℂ} (hz : z ∈ segment ℝ p q) :
    z ∈ openSegment ℝ p q ∨ z = p ∨ z = q := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  by_cases hs0 : s = 0
  · subst hs0; have ht1 : t = 1 := by linarith
    subst ht1; exact Or.inr (Or.inr (by simp))
  by_cases ht0 : t = 0
  · subst ht0; have hs1 : s = 1 := by linarith
    subst hs1; exact Or.inr (Or.inl (by simp))
  exact Or.inl ⟨s, t, lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht (Ne.symm ht0), hst, rfl⟩

private theorem finRotate_val_lt {d : ℕ} (k : Fin (d + 1)) (hk : k.val < d) :
    (finRotate (d + 1) k).val = k.val + 1 := by
  have h1 : (1 : Fin (d + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [finRotate_apply, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]

private theorem finRotate_last {d : ℕ} (hd : 1 ≤ d) :
    finRotate (d + 1) ⟨d, Nat.lt_succ_self d⟩ = ⟨0, Nat.succ_pos d⟩ := by
  ext
  have h1 : (1 : Fin (d + 1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [finRotate_apply, Fin.val_add, h1, Nat.mod_self]

/-- Sub-polygon formed by taking the `d + 1` vertices `a, a + 1, ..., shiftFin a d` of `poly` and
closing with the diagonal edge back to `a`. -/
private def subPoly {n : ℕ} [NeZero n] (poly : Polygon ℂ n) (a : Fin n) (d : ℕ) :
    Polygon ℂ (d + 1) :=
  ⟨fun k => poly (shiftFin a k.val)⟩

private theorem subPoly_edgeSet_lt {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {a : Fin n} {d : ℕ}
    (k : Fin (d + 1)) (hk : k.val < d) :
    (subPoly poly a d).edgeSet ℝ k = poly.edgeSet ℝ (shiftFin a k.val) := by
  have hnext : (subPoly poly a d) (finRotate (d + 1) k) =
      poly (finRotate n (shiftFin a k.val)) := by
    dsimp only [subPoly]
    rw [finRotate_val_lt k hk, shiftFin_succ, nextVertex_eq_finRotate]
  simp only [Polygon.edgeSet, hnext]
  rfl

private theorem subPoly_edgeSet_last {n : ℕ} [NeZero n] {poly : Polygon ℂ n} {a : Fin n} {d : ℕ}
    (hd : 1 ≤ d) :
    (subPoly poly a d).edgeSet ℝ ⟨d, Nat.lt_succ_self d⟩ =
      segment ℝ (poly (shiftFin a d)) (poly a) := by
  simp only [Polygon.edgeSet, affineSegment_eq_segment, subPoly, finRotate_last hd, shiftFin_zero]

private theorem shiftFin_inj_lt {n : ℕ} [NeZero n] (a : Fin n) {j k : ℕ}
    (hj : j < n) (hk : k < n) (heq : shiftFin a j = shiftFin a k) : j = k := by
  have hval : (a.val + j) % n = (a.val + k) % n := congrArg Fin.val heq
  have hsub : ∀ m < n, ((a.val + m) % n + n - a.val) % n = m := by
    intro m hm
    have ha : a.val < n := a.isLt
    by_cases h : a.val + m < n
    · have hmod : (a.val + m) % n = a.val + m := Nat.mod_eq_of_lt h
      rw [hmod, show a.val + m + n - a.val = m + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · have hmod : (a.val + m) % n = a.val + m - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show a.val + m - n + n - a.val = m by omega, Nat.mod_eq_of_lt hm]
  rw [← hsub j hj, hval, hsub k hk]

/-- Splitting a simple polygon along an internal diagonal `(a, shiftFin a d)` produces a simple
sub-polygon `subPoly poly a d`. -/
private theorem subPoly_isSimple {n : ℕ} [NeZero n] {poly : Polygon ℂ n} (hs : poly.IsSimple ℝ)
    {a : Fin n} {d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ n)
    (hopen : openSegment ℝ (poly a) (poly (shiftFin a d)) ⊆ polyInterior poly) :
    (subPoly poly a d).IsSimple ℝ := by
  have hopen_disj : Disjoint (openSegment ℝ (poly a) (poly (shiftFin a d))) (poly.boundary ℝ) := by
    refine Set.disjoint_left.mpr fun z hz => ?_
    have hzint := hopen hz
    rw [polyInterior_eq_sdiff hs] at hzint
    exact hzint.2
  have hba_ne : poly (shiftFin a d) ≠ poly a := by
    intro heq
    have hshift_ne : shiftFin a d ≠ a := fun h => by
      have := shiftFin_inj_lt a (by omega) (NeZero.pos n) (h.trans (shiftFin_zero a).symm)
      omega
    have hnext_ne : shiftFin a d ≠ nextVertex a := fun h => by
      have := shiftFin_inj_lt a (by omega) (by omega) (h.trans (shiftFin_one a).symm)
      omega
    exact hs.apply_notMem_edgeSet hshift_ne hnext_ne
      (heq ▸ poly.apply_mem_edgeSet_self ℝ a)
  constructor
  · intro k
    by_cases hk : k.val < d
    · dsimp only [subPoly]
      rw [finRotate_val_lt k hk, shiftFin_succ, nextVertex_eq_finRotate]
      exact hs.hasNondegenerateEdges (shiftFin a k.val)
    · have hkd : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; omega)
      subst hkd
      dsimp only [subPoly]
      rw [finRotate_last (by omega), shiftFin_zero]
      exact hba_ne
  · intro i j x hij hxi hxj
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · rw [subPoly_edgeSet_lt i hi] at hxi
      rw [subPoly_edgeSet_lt j hj] at hxj
      have hne_s : shiftFin a i.val ≠ shiftFin a j.val := fun h =>
        hij (Fin.ext (shiftFin_inj_lt a (by omega) (by omega) h))
      rcases hs.eq_vertex_of_mem_edgeSet hne_s hxi hxj with ⟨hrot, hx⟩ | ⟨hrot, hx⟩
      · left
        have hj_eq : j.val = i.val + 1 :=
          shiftFin_inj_lt a (by omega) (by omega) (hrot.trans (shiftFin_succ a i.val).symm)
        exact ⟨Fin.ext (by rw [finRotate_val_lt i hi, hj_eq]), hx⟩
      · right
        have hi_eq : i.val = j.val + 1 :=
          shiftFin_inj_lt a (by omega) (by omega) (hrot.trans (shiftFin_succ a j.val).symm)
        exact ⟨Fin.ext (by rw [finRotate_val_lt j hj, hi_eq]), hx⟩
    · have hjd : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; omega)
      subst hjd
      rw [subPoly_edgeSet_lt i hi] at hxi
      rw [subPoly_edgeSet_last (by omega)] at hxj
      have hxbd : x ∈ poly.boundary ℝ := mem_iUnion.mpr ⟨shiftFin a i.val, hxi⟩
      have hx_end : x = poly (shiftFin a d) ∨ x = poly a := by
        rw [segment_symm] at hxj
        rcases mem_segment_iff_openSegment_or_endpoints hxj with hxopen | hxpair
        · exact False.elim (Set.disjoint_left.mp hopen_disj hxopen hxbd)
        · exact Or.symm hxpair
      rcases hx_end with rfl | rfl
      · left
        have hnot1 : shiftFin a d ≠ shiftFin a i.val := fun h => by
          have := shiftFin_inj_lt a (by omega) (by omega) h; omega
        have hEq : shiftFin a d = finRotate n (shiftFin a i.val) := by
          by_contra hne
          exact hs.apply_notMem_edgeSet hnot1 hne hxi
        have hi1 : d = i.val + 1 :=
          shiftFin_inj_lt a (by omega) (by omega) (hEq.trans (shiftFin_succ a i.val).symm)
        exact ⟨Fin.ext (by rw [finRotate_val_lt i hi]; exact hi1), rfl⟩
      · right
        have hnot2 : a ≠ finRotate n (shiftFin a i.val) := fun h => by
          have := shiftFin_inj_lt a (NeZero.pos n) (by omega)
            ((shiftFin_zero a).trans (h.trans (shiftFin_succ a i.val).symm))
          omega
        have hEq : a = shiftFin a i.val := by
          by_contra hne
          exact hs.apply_notMem_edgeSet hne hnot2 hxi
        have hi0 : i.val = 0 :=
          (shiftFin_inj_lt a (NeZero.pos n) (by omega) ((shiftFin_zero a).trans hEq)).symm
        refine ⟨Fin.ext (by rw [finRotate_last (by omega)]; exact hi0), ?_⟩
        dsimp only [subPoly]; rw [hi0, shiftFin_zero]
    · have hid : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; omega)
      subst hid
      rw [subPoly_edgeSet_last (by omega)] at hxi
      rw [subPoly_edgeSet_lt j hj] at hxj
      have hxbd : x ∈ poly.boundary ℝ := mem_iUnion.mpr ⟨shiftFin a j.val, hxj⟩
      have hx_end : x = poly (shiftFin a d) ∨ x = poly a := by
        rw [segment_symm] at hxi
        rcases mem_segment_iff_openSegment_or_endpoints hxi with hxopen | hxpair
        · exact False.elim (Set.disjoint_left.mp hopen_disj hxopen hxbd)
        · exact Or.symm hxpair
      rcases hx_end with rfl | rfl
      · right
        have hnot1 : shiftFin a d ≠ shiftFin a j.val := fun h => by
          have := shiftFin_inj_lt a (by omega) (by omega) h; omega
        have hEq : shiftFin a d = finRotate n (shiftFin a j.val) := by
          by_contra hne
          exact hs.apply_notMem_edgeSet hnot1 hne hxj
        have hj1 : d = j.val + 1 :=
          shiftFin_inj_lt a (by omega) (by omega) (hEq.trans (shiftFin_succ a j.val).symm)
        exact ⟨Fin.ext (by rw [finRotate_val_lt j hj]; exact hj1), rfl⟩
      · left
        have hnot2 : a ≠ finRotate n (shiftFin a j.val) := fun h => by
          have := shiftFin_inj_lt a (NeZero.pos n) (by omega)
            ((shiftFin_zero a).trans (h.trans (shiftFin_succ a j.val).symm))
          omega
        have hEq : a = shiftFin a j.val := by
          by_contra hne
          exact hs.apply_notMem_edgeSet hne hnot2 hxj
        have hj0 : j.val = 0 :=
          (shiftFin_inj_lt a (NeZero.pos n) (by omega) ((shiftFin_zero a).trans hEq)).symm
        refine ⟨Fin.ext (by rw [finRotate_last (by omega)]; exact hj0), ?_⟩
        dsimp only [subPoly]; rw [hj0, shiftFin_zero]
    · exfalso; exact hij (Fin.ext (by omega))

/-- The closed region of `subPoly poly a d` lies inside `polyRegion poly`. -/
private theorem polyRegion_subPoly_subset {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (hs : poly.IsSimple ℝ) {a : Fin n} {d : ℕ} (hd : 1 ≤ d)
    (hopen : openSegment ℝ (poly a) (poly (shiftFin a d)) ⊆ polyInterior poly) :
    polyRegion (subPoly poly a d) ⊆ polyRegion poly := by
  rw [polyRegion_eq]
  apply filledHull_subset_polyRegion
  intro z hz
  obtain ⟨k, hzk⟩ := mem_iUnion.mp hz
  by_cases hk : k.val < d
  · rw [subPoly_edgeSet_lt k hk] at hzk
    exact boundary_subset_polyRegion poly (mem_iUnion.mpr ⟨shiftFin a k.val, hzk⟩)
  · have hkd : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp only; omega)
    subst hkd
    rw [subPoly_edgeSet_last hd, segment_symm] at hzk
    rcases mem_segment_iff_openSegment_or_endpoints hzk with hxopen | rfl | rfl
    · have hzint := hopen hxopen
      rw [polyInterior_eq_sdiff hs] at hzint
      exact hzint.1
    · exact boundary_subset_polyRegion poly (poly.apply_mem_boundary ℝ a)
    · exact boundary_subset_polyRegion poly (poly.apply_mem_boundary ℝ (shiftFin a d))

/-! ### Gluing two trees across a bridge edge -/

/-- Disjoint union of two simple graphs on `α ⊕ β`. -/
private def disjointUnion {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) :
    SimpleGraph (α ⊕ β) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => G₁.Adj u v
    | .inr u, .inr v => G₂.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> first | exact h.symm | exact h.elim⟩
  loopless := ⟨fun x h => by
    cases x with
    | inl u => exact G₁.loopless.irrefl u h
    | inr v => exact G₂.loopless.irrefl v h⟩

/-- Gluing `G₁` and `G₂` by adding a single bridge edge between `.inl a₀` and `.inr b₀`. -/
private def glueGraph {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (a₀ : α) (b₀ : β) : SimpleGraph (α ⊕ β) :=
  disjointUnion G₁ G₂ ⊔ SimpleGraph.edge (.inl a₀) (.inr b₀)

private theorem walk_invariant {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    (hstep : ∀ ⦃x y : V⦄, G.Adj x y → P x → P y) {x y : V} (p : G.Walk x y) :
    P x → P y := by
  induction p with
  | nil => exact id
  | cons hadj _ ih => exact fun hx => ih (hstep hadj hx)

private theorem disjointUnion_not_reachable {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (u : α) (v : β) : ¬ (disjointUnion G₁ G₂).Reachable (.inl u) (.inr v) := by
  rintro ⟨p⟩
  have h := walk_invariant (P := fun z => z.isLeft = true) (by
    rintro (a | a) (b | b) hadj _ <;> simp_all [disjointUnion]) p rfl
  simp at h

private theorem disjointUnion_isAcyclic {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) : (disjointUnion G₁ G₂).IsAcyclic := by
  intro x c hc
  have liftL : ∀ {u v : α} (p : (disjointUnion G₁ G₂).Walk (.inl u) (.inl v)),
      ∃ q : G₁.Walk u v, q.support.map Sum.inl = p.support ∧
        q.edges.map (Sym2.map Sum.inl) = p.edges ∧ q.length = p.length := by
    intro u v p
    generalize hx : (Sum.inl u : α ⊕ β) = x at p
    generalize hy : (Sum.inl v : α ⊕ β) = y at p
    induction p generalizing u v with
    | nil =>
      subst hy
      cases Sum.inl.inj hx
      exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x z y hadj tail ih =>
      subst hx
      cases z with
      | inr w => exact hadj.elim
      | inl w =>
        change G₁.Adj u w at hadj
        obtain ⟨q, hsupp, hedges, hlen⟩ := ih rfl hy
        refine ⟨.cons hadj q, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]; rfl
        · rw [SimpleGraph.Walk.edges_cons, List.map_cons, hedges]; rfl
        · rw [SimpleGraph.Walk.length_cons, hlen]; rfl
  have liftR : ∀ {u v : β} (p : (disjointUnion G₁ G₂).Walk (.inr u) (.inr v)),
      ∃ q : G₂.Walk u v, q.support.map Sum.inr = p.support ∧
        q.edges.map (Sym2.map Sum.inr) = p.edges ∧ q.length = p.length := by
    intro u v p
    generalize hx : (Sum.inr u : α ⊕ β) = x at p
    generalize hy : (Sum.inr v : α ⊕ β) = y at p
    induction p generalizing u v with
    | nil =>
      subst hy
      cases Sum.inr.inj hx
      exact ⟨.nil, rfl, rfl, rfl⟩
    | @cons x z y hadj tail ih =>
      subst hx
      cases z with
      | inl w => exact hadj.elim
      | inr w =>
        change G₂.Adj u w at hadj
        obtain ⟨q, hsupp, hedges, hlen⟩ := ih rfl hy
        refine ⟨.cons hadj q, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.support_cons, List.map_cons, hsupp]; rfl
        · rw [SimpleGraph.Walk.edges_cons, List.map_cons, hedges]; rfl
        · rw [SimpleGraph.Walk.length_cons, hlen]; rfl
  have h3c : 3 ≤ c.length := hc.three_le_length
  have hnodupc : c.support.tail.Nodup := hc.support_nodup
  have hedgesc : c.edges.Nodup := hc.edges_nodup
  cases x with
  | inl u =>
    obtain ⟨q, hsupp, hedges, hlen⟩ := liftL c
    refine h₁ q ?_
    have hnodup : q.support.tail.Nodup := by
      have htail : (q.support.tail).map Sum.inl = c.support.tail := by
        rw [List.map_tail, hsupp]
      exact List.Nodup.of_map Sum.inl (htail ▸ hnodupc)
    have h3 : 3 ≤ q.length := hlen.symm ▸ h3c
    have hne_nil : q ≠ .nil := fun h => by subst h; simp at h3
    rw [q.isCycle_def]
    exact ⟨q.isTrail_def.mpr (List.Nodup.of_map (Sym2.map Sum.inl) (hedges ▸ hedgesc)),
      hne_nil, hnodup⟩
  | inr u =>
    obtain ⟨q, hsupp, hedges, hlen⟩ := liftR c
    refine h₂ q ?_
    have hnodup : q.support.tail.Nodup := by
      have htail : (q.support.tail).map Sum.inr = c.support.tail := by
        rw [List.map_tail, hsupp]
      exact List.Nodup.of_map Sum.inr (htail ▸ hnodupc)
    have h3 : 3 ≤ q.length := hlen.symm ▸ h3c
    have hne_nil : q ≠ .nil := fun h => by subst h; simp at h3
    rw [q.isCycle_def]
    exact ⟨q.isTrail_def.mpr (List.Nodup.of_map (Sym2.map Sum.inr) (hedges ▸ hedgesc)),
      hne_nil, hnodup⟩

private theorem glueGraph_isTree {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (a₀ : α) (b₀ : β) :
    (glueGraph G₁ G₂ a₀ b₀).IsTree := by
  let homL : G₁ →g glueGraph G₁ G₂ a₀ b₀ := ⟨Sum.inl, fun hadj => Or.inl hadj⟩
  let homR : G₂ →g glueGraph G₁ G₂ a₀ b₀ := ⟨Sum.inr, fun hadj => Or.inl hadj⟩
  have hbridge : (glueGraph G₁ G₂ a₀ b₀).Adj (.inl a₀) (.inr b₀) :=
    Or.inr (by simp [SimpleGraph.edge_adj])
  have : Nonempty (α ⊕ β) := ⟨.inl a₀⟩
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · have reachL : ∀ u v : α, (glueGraph G₁ G₂ a₀ b₀).Reachable (.inl u) (.inl v) := fun u v =>
      (h₁.connected u v).map homL
    have reachR : ∀ u v : β, (glueGraph G₁ G₂ a₀ b₀).Reachable (.inr u) (.inr v) := fun u v =>
      (h₂.connected u v).map homR
    cases x with
    | inl u =>
      cases y with
      | inl v => exact reachL u v
      | inr v => exact ((reachL u a₀).trans hbridge.reachable).trans (reachR b₀ v)
    | inr u =>
      cases y with
      | inl v => exact ((reachR u b₀).trans hbridge.symm.reachable).trans (reachL a₀ v)
      | inr v => exact reachR u v
  · exact (disjointUnion_isAcyclic h₁.isAcyclic h₂.isAcyclic).sup_edge_of_not_reachable
      (disjointUnion_not_reachable a₀ b₀)

private theorem glueGraph_deleteBridge {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (a₀ : α) (b₀ : β) :
    (glueGraph G₁ G₂ a₀ b₀).deleteEdges {s(.inl a₀, .inr b₀)} = disjointUnion G₁ G₂ := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, glueGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  cases x <;> cases y <;> simp [disjointUnion]

private theorem glueGraph_deleteLeft {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (a₀ : α) (b₀ : β) (t u : α) :
    (glueGraph G₁ G₂ a₀ b₀).deleteEdges {s(.inl t, .inl u)} =
      glueGraph (G₁.deleteEdges {s(t, u)}) G₂ a₀ b₀ := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, glueGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  cases x <;> cases y <;> simp [disjointUnion]

private theorem glueGraph_deleteRight {α β : Type*} (G₁ : SimpleGraph α) (G₂ : SimpleGraph β)
    (a₀ : α) (b₀ : β) (t u : β) :
    (glueGraph G₁ G₂ a₀ b₀).deleteEdges {s(.inr t, .inr u)} =
      glueGraph G₁ (G₂.deleteEdges {s(t, u)}) a₀ b₀ := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, glueGraph, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
    Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  cases x <;> cases y <;> simp [disjointUnion]

private theorem glueGraph_reachable_from_inl {α β : Type*} {H₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} (hG₂ : G₂.Connected) (a₀ : α) (b₀ : β) (u : α) (w : α ⊕ β) :
    (glueGraph H₁ G₂ a₀ b₀).Reachable (.inl u) w ↔
      match w with
      | .inl x => H₁.Reachable u x
      | .inr _ => H₁.Reachable u a₀ := by
  let homL : H₁ →g glueGraph H₁ G₂ a₀ b₀ := ⟨Sum.inl, fun h => Or.inl h⟩
  let homR : G₂ →g glueGraph H₁ G₂ a₀ b₀ := ⟨Sum.inr, fun h => Or.inl h⟩
  have hbr : (glueGraph H₁ G₂ a₀ b₀).Adj (.inl a₀) (.inr b₀) :=
    Or.inr (by simp [SimpleGraph.edge_adj])
  constructor
  · rintro ⟨p⟩
    refine walk_invariant (P := fun z => match z with
      | .inl x => H₁.Reachable u x | .inr _ => H₁.Reachable u a₀) ?_ p (.refl u)
    rintro (x | x) (y | y) hadj hPx
    · rcases hadj with h1 | h2
      · change H₁.Adj x y at h1
        exact hPx.trans h1.reachable
      · simp [SimpleGraph.edge_adj] at h2
    · rcases hadj with h1 | h2
      · exact h1.elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
          or_false, ne_eq, not_false_eq_true, and_true] at h2
        exact h2.1 ▸ hPx
    · rcases hadj with h1 | h2
      · exact h1.elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
          false_or, ne_eq, not_false_eq_true, and_true] at h2
        exact h2.2 ▸ hPx
    · exact hPx
  · cases w with
    | inl x => exact fun h => h.map homL
    | inr y =>
      intro h
      have h1 : (glueGraph H₁ G₂ a₀ b₀).Reachable (.inl u) (.inl a₀) := h.map homL
      have h2 : (glueGraph H₁ G₂ a₀ b₀).Reachable (.inr b₀) (.inr y) := (hG₂ b₀ y).map homR
      exact (h1.trans hbr.reachable).trans h2

private theorem glueGraph_reachable_from_inr {α β : Type*} {G₁ : SimpleGraph α}
    {H₂ : SimpleGraph β} (hG₁ : G₁.Connected) (a₀ : α) (b₀ : β) (u : β) (w : α ⊕ β) :
    (glueGraph G₁ H₂ a₀ b₀).Reachable (.inr u) w ↔
      match w with
      | .inl _ => H₂.Reachable u b₀
      | .inr y => H₂.Reachable u y := by
  let homL : G₁ →g glueGraph G₁ H₂ a₀ b₀ := ⟨Sum.inl, fun h => Or.inl h⟩
  let homR : H₂ →g glueGraph G₁ H₂ a₀ b₀ := ⟨Sum.inr, fun h => Or.inl h⟩
  have hbr : (glueGraph G₁ H₂ a₀ b₀).Adj (.inr b₀) (.inl a₀) :=
    Or.inr (by simp [SimpleGraph.edge_adj])
  constructor
  · rintro ⟨p⟩
    refine walk_invariant (P := fun z => match z with
      | .inl _ => H₂.Reachable u b₀ | .inr y => H₂.Reachable u y) ?_ p (.refl u)
    rintro (x | x) (y | y) hadj hPx
    · exact hPx
    · rcases hadj with h1 | h2
      · exact h1.elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
          or_false, ne_eq, not_false_eq_true, and_true] at h2
        exact h2.2 ▸ hPx
    · rcases hadj with h1 | h2
      · exact h1.elim
      · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
          false_or, ne_eq, not_false_eq_true, and_true] at h2
        exact h2.1 ▸ hPx
    · rcases hadj with h1 | h2
      · change H₂.Adj x y at h1
        exact hPx.trans h1.reachable
      · simp [SimpleGraph.edge_adj] at h2
  · cases w with
    | inl x =>
      intro h
      have h1 : (glueGraph G₁ H₂ a₀ b₀).Reachable (.inr u) (.inr b₀) := h.map homR
      have h2 : (glueGraph G₁ H₂ a₀ b₀).Reachable (.inl a₀) (.inl x) := (hG₁ a₀ x).map homL
      exact (h1.trans hbr.reachable).trans h2
    | inr y => exact fun h => h.map homR

private theorem disjointUnion_reachable_inl {α β : Type*} {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} (hG₁ : G₁.Connected) (u : α) (w : α ⊕ β) :
    (disjointUnion G₁ G₂).Reachable (.inl u) w ↔ ∃ x : α, w = .inl x := by
  constructor
  · rintro ⟨p⟩
    have hL := walk_invariant (P := fun z => z.isLeft = true)
      (by rintro (a | a) (b | b) h _ <;> simp_all [disjointUnion]) p rfl
    cases w with
    | inl x => exact ⟨x, rfl⟩
    | inr _ => simp at hL
  · rintro ⟨x, rfl⟩
    exact (hG₁ u x).map ⟨Sum.inl, fun h => h⟩

private theorem disjointUnion_reachable_inr {α β : Type*} {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} (hG₂ : G₂.Connected) (u : β) (w : α ⊕ β) :
    (disjointUnion G₁ G₂).Reachable (.inr u) w ↔ ∃ y : β, w = .inr y := by
  constructor
  · rintro ⟨p⟩
    have hR := walk_invariant (P := fun z => z.isRight = true)
      (by rintro (a | a) (b | b) h _ <;> simp_all [disjointUnion]) p rfl
    cases w with
    | inl _ => simp at hR
    | inr y => exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact (hG₂ u y).map ⟨Sum.inr, fun h => h⟩

private theorem glueGraph_degree_inl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (a₀ : α) (b₀ : β) (u : α) :
    let _ := Classical.decRel (glueGraph G₁ G₂ a₀ b₀).Adj
    let _ := Classical.decRel G₁.Adj
    (glueGraph G₁ G₂ a₀ b₀).degree (.inl u) = G₁.degree u + if u = a₀ then 1 else 0 := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
  have h1 : (Finset.univ.filter fun w : α ⊕ β => (glueGraph G₁ G₂ a₀ b₀).Adj (.inl u) w) =
      (Finset.univ.filter fun v : α => G₁.Adj u v).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        if u = a₀ then {Sum.inr b₀} else ∅ := by
    ext (v | v)
    · split_ifs <;> simp [glueGraph, disjointUnion, SimpleGraph.edge_adj]
    · split_ifs with h <;>
        simp [glueGraph, disjointUnion, SimpleGraph.edge_adj, h, Ne.symm, eq_comm]
  have hdisj : Disjoint
      ((Finset.univ.filter fun v : α => G₁.Adj u v).map ⟨Sum.inl, Sum.inl_injective⟩)
      (if u = a₀ then ({Sum.inr b₀} : Finset (α ⊕ β)) else ∅) := by
    split_ifs <;> simp
  have hcard_eq : ((glueGraph G₁ G₂ a₀ b₀).neighborSet (.inl u)).toFinset =
      Finset.univ.filter fun w : α ⊕ β => (glueGraph G₁ G₂ a₀ b₀).Adj (.inl u) w := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  have hcard_eq1 : (G₁.neighborSet u).toFinset =
      Finset.univ.filter fun v : α => G₁.Adj u v := by
    ext v; simp [SimpleGraph.mem_neighborSet]
  rw [hcard_eq, hcard_eq1, h1, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs <;> simp

private theorem glueGraph_degree_inr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (G₁ : SimpleGraph α) (G₂ : SimpleGraph β) (a₀ : α) (b₀ : β) (v : β) :
    let _ := Classical.decRel (glueGraph G₁ G₂ a₀ b₀).Adj
    let _ := Classical.decRel G₂.Adj
    (glueGraph G₁ G₂ a₀ b₀).degree (.inr v) = G₂.degree v + if v = b₀ then 1 else 0 := by
  classical
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset]
  have h1 : (Finset.univ.filter fun w : α ⊕ β => (glueGraph G₁ G₂ a₀ b₀).Adj (.inr v) w) =
      (Finset.univ.filter fun y : β => G₂.Adj v y).map ⟨Sum.inr, Sum.inr_injective⟩ ∪
        if v = b₀ then {Sum.inl a₀} else ∅ := by
    ext (x | x)
    · split_ifs with h <;>
        simp [glueGraph, disjointUnion, SimpleGraph.edge_adj, h, Ne.symm, eq_comm]
    · split_ifs <;> simp [glueGraph, disjointUnion, SimpleGraph.edge_adj]
  have hdisj : Disjoint
      ((Finset.univ.filter fun y : β => G₂.Adj v y).map ⟨Sum.inr, Sum.inr_injective⟩)
      (if v = b₀ then ({Sum.inl a₀} : Finset (α ⊕ β)) else ∅) := by
    split_ifs <;> simp
  have hcard_eq : ((glueGraph G₁ G₂ a₀ b₀).neighborSet (.inr v)).toFinset =
      Finset.univ.filter fun w : α ⊕ β => (glueGraph G₁ G₂ a₀ b₀).Adj (.inr v) w := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  have hcard_eq2 : (G₂.neighborSet v).toFinset =
      Finset.univ.filter fun y : β => G₂.Adj v y := by
    ext y; simp [SimpleGraph.mem_neighborSet]
  rw [hcard_eq, hcard_eq2, h1, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs <;> simp

/-! ### Polygon triangulation structure and existence -/

/-- A triangulation of a simple `n`-gon (`n ≥ 3`) into `n - 2` triangles contained in
`polyRegion poly`, together with its dual tree, boundary-edge ownership, degree identity
`deg(t) + owned(t) = 3`, and outerplanar cut-arc correspondence. -/
structure PolygonTriangulation {n : ℕ} [NeZero n] (poly : Polygon ℂ n) where
  /-- The 3 vertices of each triangle. -/
  verts : Fin (n - 2) → Finset (Fin n)
  /-- Every triangle has cardinality 3. -/
  card_verts : ∀ t, (verts t).card = 3
  /-- The closed convex hull of each triangle lies inside `polyRegion poly`. -/
  tri_hull_subset : ∀ t, convexHull ℝ (poly '' (verts t : Set (Fin n))) ⊆ polyRegion poly
  /-- Each boundary edge `e : Fin n` is owned by a unique triangle `edgeOwner e`. -/
  edgeOwner : Fin n → Fin (n - 2)
  /-- Both endpoints of a boundary edge belong to its owning triangle. -/
  edge_endpoints_in_owner : ∀ e : Fin n,
    e ∈ verts (edgeOwner e) ∧ nextVertex e ∈ verts (edgeOwner e)
  /-- The dual graph on the `n - 2` triangles. -/
  dual : SimpleGraph (Fin (n - 2))
  /-- The dual graph is a tree. -/
  dual_isTree : dual.IsTree
  /-- Every triangle satisfies `deg(t) + owned(t) = 3`. -/
  degree_add_owned : ∀ t : Fin (n - 2),
    let _ := Classical.decRel dual.Adj
    dual.degree t + (Finset.univ.filter fun e : Fin n => edgeOwner e = t).card = 3
  /-- Outerplanar cut-arc correspondence: deleting any dual edge `{t, u}` splits the dual tree so
  that the `u`-side component `S` owns a contiguous cyclic arc `cyclicEdgeArc n start len` with
  `2 ≤ len ≤ n - 2`, `S.card + 1 = len`, and both arc endpoints `start`, `shiftFin start len`
  belonging to `verts t ∩ verts u`. -/
  cut_arc : ∀ ⦃t u : Fin (n - 2)⦄, dual.Adj t u →
    ∃ (start : Fin n) (len : ℕ),
      2 ≤ len ∧ len + 2 ≤ n ∧
      (∀ e : Fin n, (dual.deleteEdges {s(t, u)}).Reachable u (edgeOwner e) ↔
        e ∈ cyclicEdgeArc n start len) ∧
      (@Finset.filter _ ((dual.deleteEdges {s(t, u)}).Reachable u)
        (Classical.decPred _) Finset.univ).card + 1 = len ∧
      start ∈ verts t ∧ start ∈ verts u ∧
      shiftFin start len ∈ verts t ∧ shiftFin start len ∈ verts u

/-- Any vertex `v` of a triangle `t` sees every point on every boundary edge owned by `t`. -/
theorem PolygonTriangulation.sees_of_mem_verts {n : ℕ} [NeZero n] {poly : Polygon ℂ n}
    (T : PolygonTriangulation poly) {t : Fin (n - 2)} {v e : Fin n}
    (hv : v ∈ T.verts t) (he : T.edgeOwner e = t) {x : ℂ} (hx : x ∈ poly.edgeSet ℝ e) :
    Sees poly (poly v) x := by
  have hend := T.edge_endpoints_in_owner e
  rw [he] at hend
  have hv_mem : poly v ∈ convexHull ℝ (poly '' (T.verts t : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨v, hv, rfl⟩
  have he1_mem : poly e ∈ convexHull ℝ (poly '' (T.verts t : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨e, hend.1, rfl⟩
  have he2_mem : poly (nextVertex e) ∈ convexHull ℝ (poly '' (T.verts t : Set (Fin n))) :=
    subset_convexHull ℝ _ ⟨nextVertex e, hend.2, rfl⟩
  have hx_mem : x ∈ convexHull ℝ (poly '' (T.verts t : Set (Fin n))) := by
    rw [Polygon.edgeSet, affineSegment_eq_segment] at hx
    exact (convex_convexHull ℝ _).segment_subset he1_mem he2_mem hx
  exact sees_iff.mpr (((convex_convexHull ℝ _).segment_subset hv_mem hx_mem).trans
    (T.tri_hull_subset t))

/-- Helper: mapping a cyclic edge arc of `Fin (d + 1)` that avoids the diagonal edge `⟨d, _⟩`
into `Fin n` via `mapL k = shiftFin a k.val`. -/
private theorem subPoly_arc_map_avoid_diag {n : ℕ} [NeZero n] (a : Fin n) {d : ℕ}
    (_hd2 : 2 ≤ d) (hdn : d + 2 ≤ n) (start₁ : Fin (d + 1)) (len₁ : ℕ)
    (_hlen₁ : len₁ ≤ d + 1)
    (havoid : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) ∉ cyclicEdgeArc (d + 1) start₁ len₁) :
    start₁.val + len₁ ≤ d ∧
    shiftFin a (shiftFin start₁ len₁).val = shiftFin (shiftFin a start₁.val) len₁ ∧
    (∀ k (hk : k < d), shiftFin a k ∈ cyclicEdgeArc n (shiftFin a start₁.val) len₁ ↔
      (⟨k, by omega⟩ : Fin (d + 1)) ∈ cyclicEdgeArc (d + 1) start₁ len₁) ∧
    (∀ e ∈ cyclicEdgeArc n (shiftFin a start₁.val) len₁, e ∈ cyclicEdgeArc n a d) := by
  have hle : start₁.val + len₁ ≤ d := by
    by_contra hgt
    push Not at hgt
    apply havoid
    rw [mem_cyclicEdgeArc_iff]
    refine ⟨d - start₁.val, by omega, Fin.ext ?_⟩
    simp only [shiftFin_eq]
    rw [show start₁.val + (d - start₁.val) = d by omega, Nat.mod_eq_of_lt (by omega)]
  have hshift_end : shiftFin a (shiftFin start₁ len₁).val =
      shiftFin (shiftFin a start₁.val) len₁ := by
    have hval : (shiftFin start₁ len₁).val = start₁.val + len₁ := by
      simp only [shiftFin_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [hval, ← shiftFin_add]
  have hiff : ∀ k (hk : k < d), shiftFin a k ∈ cyclicEdgeArc n (shiftFin a start₁.val) len₁ ↔
      (⟨k, by omega⟩ : Fin (d + 1)) ∈ cyclicEdgeArc (d + 1) start₁ len₁ := by
    intro k hk
    simp only [mem_cyclicEdgeArc_iff, shiftFin_add]
    constructor
    · rintro ⟨j, hj, hjeq⟩
      have hkj : start₁.val + j = k :=
        shiftFin_inj_lt a (by omega) (by omega) hjeq
      refine ⟨j, hj, Fin.ext ?_⟩
      simp only [shiftFin_eq]
      rw [Nat.mod_eq_of_lt (by omega), hkj]
    · rintro ⟨j, hj, hjeq⟩
      have hval := congrArg Fin.val hjeq
      simp only [shiftFin_eq] at hval
      rw [Nat.mod_eq_of_lt (by omega)] at hval
      exact ⟨j, hj, by rw [hval]⟩
  have hsub : ∀ e ∈ cyclicEdgeArc n (shiftFin a start₁.val) len₁,
      e ∈ cyclicEdgeArc n a d := by
    intro e he
    rw [mem_cyclicEdgeArc_iff] at he ⊢
    obtain ⟨j, hj, rfl⟩ := he
    rw [shiftFin_add]
    exact ⟨start₁.val + j, by omega, rfl⟩
  exact ⟨hle, hshift_end, hiff, hsub⟩

/-- Helper: transport a `SimpleGraph` structure across an equivalence `e : α ≃ β` while preserving
`IsTree`, degrees, and `deleteEdges` reachability. -/
private theorem map_deleteEdges_reachable {α β : Type*} (G : SimpleGraph α) (e : α ≃ β)
    (t u w : α) :
    ((G.map e.toEmbedding).deleteEdges {s(e t, e u)}).Reachable (e u) (e w) ↔
      (G.deleteEdges {s(t, u)}).Reachable u w := by
  let iso : (G.deleteEdges {s(t, u)}) ≃g (G.map e.toEmbedding).deleteEdges {s(e t, e u)} :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.deleteEdges_adj, Equiv.coe_toEmbedding,
          Set.mem_singleton_iff, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
          EmbeddingLike.apply_eq_iff_eq]
        constructor
        · rintro ⟨⟨_, x', y', hxy, hx, hy⟩, hne⟩
          have hx' : x' = x := e.injective hx
          have hy' : y' = y := e.injective hy
          subst hx'; subst hy'
          exact ⟨hxy, hne⟩
        · rintro ⟨hxy, hne⟩
          exact ⟨⟨fun h => hxy.ne (e.injective h), x, y, hxy, rfl, rfl⟩, hne⟩ }
  exact ⟨fun h => by
    have := h.map iso.symm.toHom
    simpa [iso] using this, fun h => h.map iso.toHom⟩

/-- **Existence of a polygon triangulation (`main.tex:140`)**: every simple polygon with `n ≥ 3`
vertices admits a `PolygonTriangulation`. -/
theorem exists_polygonTriangulation :
    ∀ (n : ℕ) [NeZero n] (poly : Polygon ℂ n), poly.IsSimple ℝ → 3 ≤ n →
      Nonempty (PolygonTriangulation poly) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro inst poly hs hn
    by_cases hn3 : n = 3
    · -- Base case: `n = 3` (a single triangle, dual graph `⊥` on `Fin 1`).
      subst hn3
      have : Subsingleton (Fin (3 - 2)) := inferInstanceAs (Subsingleton (Fin 1))
      refine ⟨{
        verts := fun _ => Finset.univ
        card_verts := fun _ => by decide
        tri_hull_subset := fun _ => by
          rw [Finset.coe_univ, image_univ]
          have hrange : Set.range poly = ({poly 0, poly 1, poly 2} : Set ℂ) := by
            ext z
            simp only [mem_range, mem_insert_iff, mem_singleton_iff]
            constructor
            · rintro ⟨i, rfl⟩; fin_cases i <;> simp
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
          rw [hrange]
          have h01 : Sees poly (poly 0) (poly 1) := sees_iff.mpr (by
            have hsub : segment ℝ (poly 0) (poly 1) = poly.edgeSet ℝ 0 := by
              simp [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
            rw [hsub]
            exact (subset_iUnion (fun j : Fin 3 => poly.edgeSet ℝ j) 0).trans
              (boundary_subset_polyRegion poly))
          have h12 : Sees poly (poly 1) (poly 2) := sees_iff.mpr (by
            have hsub : segment ℝ (poly 1) (poly 2) = poly.edgeSet ℝ 1 := by
              simp [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
            rw [hsub]
            exact (subset_iUnion (fun j : Fin 3 => poly.edgeSet ℝ j) 1).trans
              (boundary_subset_polyRegion poly))
          have h20 : Sees poly (poly 2) (poly 0) := sees_iff.mpr (by
            have hsub : segment ℝ (poly 2) (poly 0) = poly.edgeSet ℝ 2 := by
              simp [Polygon.edgeSet, affineSegment_eq_segment, finRotate_apply]
            rw [hsub]
            exact (subset_iUnion (fun j : Fin 3 => poly.edgeSet ℝ j) 2).trans
              (boundary_subset_polyRegion poly))
          exact convexHull_triangle_subset_polyRegion h01 h12 h20
        edgeOwner := fun _ => 0
        edge_endpoints_in_owner := fun e => ⟨Finset.mem_univ e, Finset.mem_univ _⟩
        dual := ⊥
        dual_isTree := SimpleGraph.IsTree.of_subsingleton
        degree_add_owned := fun t => by
          fin_cases t
          classical
          simp [SimpleGraph.degree]
        cut_arc := fun t u h => False.elim h
      }⟩
    · -- Inductive step: `n ≥ 4`. Find an internal diagonal `(a, b)` and split into two polygons.
      have hn4 : 4 ≤ n := by omega
      obtain ⟨a, b, hdiag⟩ := exists_internal_diagonal hs hn4
      set d₁ := cyclicDist a b
      have ⟨hd₁_2, hd₁_n⟩ := cyclicDist_bounds_of_diag hdiag
      set d₂ := n - d₁
      have hd₂_2 : 2 ≤ d₂ := by omega
      have hd₂_n : d₂ + 2 ≤ n := by omega
      have hshift_ab : shiftFin a d₁ = b := shiftFin_cyclicDist a b
      have hshift_ba : shiftFin b d₂ = a := by
        rw [← hshift_ab, shiftFin_add, show d₁ + d₂ = n by omega, shiftFin_self_n]
      have hopenL : openSegment ℝ (poly a) (poly (shiftFin a d₁)) ⊆ polyInterior poly := by
        rw [hshift_ab]; exact (isInternalDiagonal_iff.mp hdiag).2.2.2
      have hopenR : openSegment ℝ (poly b) (poly (shiftFin b d₂)) ⊆ polyInterior poly := by
        rw [hshift_ba, openSegment_symm]; exact (isInternalDiagonal_iff.mp hdiag).2.2.2
      let polyL : Polygon ℂ (d₁ + 1) := subPoly poly a d₁
      let polyR : Polygon ℂ (d₂ + 1) := subPoly poly b d₂
      have hsL : polyL.IsSimple ℝ := subPoly_isSimple hs hd₁_2 hd₁_n hopenL
      have hsR : polyR.IsSimple ℝ := subPoly_isSimple hs hd₂_2 hd₂_n hopenR
      have hregL : polyRegion polyL ⊆ polyRegion poly :=
        polyRegion_subPoly_subset hs (by omega) hopenL
      have hregR : polyRegion polyR ⊆ polyRegion poly :=
        polyRegion_subPoly_subset hs (by omega) hopenR
      obtain ⟨TL⟩ := ih (d₁ + 1) (by omega) polyL hsL (by omega)
      obtain ⟨TR⟩ := ih (d₂ + 1) (by omega) polyR hsR (by omega)
      -- Bridge triangles owning the shared diagonal edge in `TL` and `TR`.
      let eDiagL : Fin (d₁ + 1) := ⟨d₁, Nat.lt_succ_self d₁⟩
      let eDiagR : Fin (d₂ + 1) := ⟨d₂, Nat.lt_succ_self d₂⟩
      let tL : Fin (d₁ + 1 - 2) := TL.edgeOwner eDiagL
      let tR : Fin (d₂ + 1 - 2) := TR.edgeOwner eDiagR
      let mapL : Fin (d₁ + 1) → Fin n := fun k => shiftFin a k.val
      let mapR : Fin (d₂ + 1) → Fin n := fun k => shiftFin b k.val
      have hmapL_inj : Function.Injective mapL := fun x y hxy =>
        Fin.ext (shiftFin_inj_lt a (by omega) (by omega) hxy)
      have hmapR_inj : Function.Injective mapR := fun x y hxy =>
        Fin.ext (shiftFin_inj_lt b (by omega) (by omega) hxy)
      have hcard_sum : (d₁ + 1 - 2) + (d₂ + 1 - 2) = n - 2 := by omega
      let eqv : Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2) ≃ Fin (n - 2) :=
        finSumFinEquiv.trans (finCongr hcard_sum)
      let Gsum : SimpleGraph (Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2)) :=
        glueGraph TL.dual TR.dual tL tR
      have hGsum_tree : Gsum.IsTree := glueGraph_isTree TL.dual_isTree TR.dual_isTree tL tR
      let G : SimpleGraph (Fin (n - 2)) := Gsum.map eqv.toEmbedding
      let hG_iso : Gsum ≃g G := SimpleGraph.Iso.map eqv Gsum
      have hG_tree : G.IsTree := hG_iso.isTree_iff.mp hGsum_tree
      -- Partition of `Fin n` into `arcL = cyclicEdgeArc n a d₁` and `arcR = cyclicEdgeArc n b d₂`.
      have harc_compl : (cyclicEdgeArc n a d₁)ᶜ = cyclicEdgeArc n b d₂ := by
        rw [cyclicEdgeArc_compl a (by omega), hshift_ab]
      let idxOf : Fin n → Fin (d₁ + 1) ⊕ Fin (d₂ + 1) := fun e =>
        if h : cyclicDist a e < d₁ then .inl ⟨cyclicDist a e, by omega⟩
        else .inr ⟨cyclicDist a e - d₁, by
          have hlt : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
          have hd2eq : d₂ = n - d₁ := rfl
          omega⟩
      have hidx_L : ∀ (e : Fin n) (_ : cyclicDist a e < d₁),
          mapL ⟨cyclicDist a e, by omega⟩ = e := fun e _ => shiftFin_cyclicDist a e
      have hidx_R : ∀ e : Fin n, ¬ cyclicDist a e < d₁ →
          mapR ⟨cyclicDist a e - d₁, by
            have hlt : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
            have hd2eq : d₂ = n - d₁ := rfl
            omega⟩ = e := by
        intro e hge
        dsimp only [mapR]
        rw [← hshift_ab, shiftFin_add, show d₁ + (cyclicDist a e - d₁) = cyclicDist a e by omega,
          shiftFin_cyclicDist]
      have hmem_arcL_iff : ∀ e : Fin n, e ∈ cyclicEdgeArc n a d₁ ↔ cyclicDist a e < d₁ := by
        intro e
        rw [mem_cyclicEdgeArc_iff]
        constructor
        · rintro ⟨k, hk, rfl⟩
          have heq : cyclicDist a (shiftFin a k) = k :=
            shiftFin_inj_lt a (Nat.mod_lt _ (NeZero.pos n)) (by omega)
              (shiftFin_cyclicDist a (shiftFin a k))
          omega
        · intro hlt
          exact ⟨cyclicDist a e, hlt, shiftFin_cyclicDist a e⟩
      let ownerSum : Fin n → Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2) := fun e =>
        match idxOf e with
        | .inl k => .inl (TL.edgeOwner k)
        | .inr k => .inr (TR.edgeOwner k)
      let vertsSum : Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2) → Finset (Fin n) := fun t =>
        match t with
        | .inl t₁ => (TL.verts t₁).image mapL
        | .inr t₂ => (TR.verts t₂).image mapR
      -- Owned edges in `Fin n` vs owned edges in `TL` / `TR`.
      have howner_L : ∀ (t₁ : Fin (d₁ + 1 - 2)),
          (Finset.univ.filter fun e : Fin n => ownerSum e = .inl t₁).card +
            (if t₁ = tL then 1 else 0) =
          (Finset.univ.filter fun k : Fin (d₁ + 1) => TL.edgeOwner k = t₁).card := by
        intro t₁
        have hbij : (Finset.univ.filter fun e : Fin n => ownerSum e = .inl t₁).card =
            ((Finset.univ.filter fun k : Fin (d₁ + 1) =>
              TL.edgeOwner k = t₁).erase eDiagL).card := by
          refine Finset.card_bij (fun e he => ⟨cyclicDist a e, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf] at he
            split_ifs at he with hlt
            omega⟩) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf] at he
            split_ifs at he with hlt
            · simp only [Sum.inl.injEq] at he
              refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [eDiagL]; omega),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          · intro e₁ he₁ e₂ he₂ heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            rw [← shiftFin_cyclicDist a e₁, ← shiftFin_cyclicDist a e₂, hval]
          · intro k hk
            obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
            have hkt : TL.edgeOwner k = t₁ := (Finset.mem_filter.mp hk').2
            have hklt : k.val < d₁ := by
              have : k.val ≠ d₁ := fun h => hne (Fin.ext h)
              omega
            refine ⟨mapL k, ?_, Fin.ext ?_⟩
            · have hdist : cyclicDist a (mapL k) = k.val :=
                shiftFin_inj_lt a (Nat.mod_lt _ (NeZero.pos n)) (by omega)
                  (shiftFin_cyclicDist a (mapL k))
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf, hdist,
                hklt, dite_true, Sum.inl.injEq]
              exact hkt
            · exact shiftFin_inj_lt a (Nat.mod_lt _ (NeZero.pos n)) (by omega)
                (shiftFin_cyclicDist a (mapL k))
        rw [hbij]
        by_cases h : t₁ = tL
        · subst h
          have hmem : eDiagL ∈ Finset.univ.filter fun k : Fin (d₁ + 1) => TL.edgeOwner k = tL :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          simp [Finset.card_erase_of_mem hmem,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨eDiagL, hmem⟩)]
        · have hnot : eDiagL ∉ Finset.univ.filter fun k : Fin (d₁ + 1) => TL.edgeOwner k = t₁ := by
            simp [tL, eq_comm, h]
          simp [Finset.erase_eq_of_notMem hnot, h]
      have howner_R : ∀ (t₂ : Fin (d₂ + 1 - 2)),
          (Finset.univ.filter fun e : Fin n => ownerSum e = .inr t₂).card +
            (if t₂ = tR then 1 else 0) =
          (Finset.univ.filter fun k : Fin (d₂ + 1) => TR.edgeOwner k = t₂).card := by
        intro t₂
        have hbij : (Finset.univ.filter fun e : Fin n => ownerSum e = .inr t₂).card =
            ((Finset.univ.filter fun k : Fin (d₂ + 1) =>
              TR.edgeOwner k = t₂).erase eDiagR).card := by
          refine Finset.card_bij (fun e _ => ⟨cyclicDist a e - d₁, by
            have : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n); omega⟩) ?_ ?_ ?_
          · intro e he
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf] at he
            split_ifs at he with hlt
            · simp only [Sum.inr.injEq] at he
              have hlt_n : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
              refine Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp [eDiagR]; omega),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
          · intro e₁ he₁ e₂ he₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf] at he₁ he₂
            split_ifs at he₁ with h1
            split_ifs at he₂ with h2
            have hval : cyclicDist a e₁ - d₁ = cyclicDist a e₂ - d₁ := congrArg Fin.val heq
            have hdeq : cyclicDist a e₁ = cyclicDist a e₂ := by omega
            rw [← shiftFin_cyclicDist a e₁, ← shiftFin_cyclicDist a e₂, hdeq]
          · intro k hk
            obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
            have hkt : TR.edgeOwner k = t₂ := (Finset.mem_filter.mp hk').2
            have hklt : k.val < d₂ := by
              have : k.val ≠ d₂ := fun h => hne (Fin.ext h)
              omega
            refine ⟨mapR k, ?_, Fin.ext ?_⟩
            · have hmap_eq : mapR k = shiftFin a (d₁ + k.val) := by
                dsimp only [mapR]; rw [← hshift_ab, shiftFin_add]
              have hdist : cyclicDist a (mapR k) = d₁ + k.val := by
                rw [hmap_eq]
                exact shiftFin_inj_lt a (Nat.mod_lt _ (NeZero.pos n)) (by omega)
                  (shiftFin_cyclicDist a (shiftFin a (d₁ + k.val)))
              have hnotlt : ¬ cyclicDist a (mapR k) < d₁ := by omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownerSum, idxOf,
                hnotlt, dite_false, Sum.inr.injEq]
              convert hkt using 2
              ext; dsimp only; omega
            · have hmap_eq : mapR k = shiftFin a (d₁ + k.val) := by
                dsimp only [mapR]; rw [← hshift_ab, shiftFin_add]
              have hdist : cyclicDist a (mapR k) = d₁ + k.val := by
                rw [hmap_eq]
                exact shiftFin_inj_lt a (Nat.mod_lt _ (NeZero.pos n)) (by omega)
                  (shiftFin_cyclicDist a (shiftFin a (d₁ + k.val)))
              dsimp only; omega
        rw [hbij]
        by_cases h : t₂ = tR
        · subst h
          have hmem : eDiagR ∈ Finset.univ.filter fun k : Fin (d₂ + 1) => TR.edgeOwner k = tR :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          simp [Finset.card_erase_of_mem hmem,
            Nat.sub_add_cancel (Finset.card_pos.mpr ⟨eDiagR, hmem⟩)]
        · have hnot : eDiagR ∉ Finset.univ.filter fun k : Fin (d₂ + 1) => TR.edgeOwner k = t₂ := by
            simp [tR, eq_comm, h]
          simp [Finset.erase_eq_of_notMem hnot, h]
      -- Construct the glued `PolygonTriangulation poly`.
      refine ⟨{
        verts := fun t => vertsSum (eqv.symm t)
        card_verts := fun t => by
          cases h : eqv.symm t with
          | inl t₁ =>
            dsimp only [vertsSum]
            rw [Finset.card_image_of_injective _ hmapL_inj, TL.card_verts]
          | inr t₂ =>
            dsimp only [vertsSum]
            rw [Finset.card_image_of_injective _ hmapR_inj, TR.card_verts]
        tri_hull_subset := fun t => by
          cases h : eqv.symm t with
          | inl t₁ =>
            dsimp only [vertsSum]
            have himg : poly '' ((TL.verts t₁).image mapL : Set (Fin n)) =
                polyL '' (TL.verts t₁ : Set (Fin (d₁ + 1))) := by
              ext z; simp [polyL, subPoly, mapL]
            rw [himg]
            exact (TL.tri_hull_subset t₁).trans hregL
          | inr t₂ =>
            dsimp only [vertsSum]
            have himg : poly '' ((TR.verts t₂).image mapR : Set (Fin n)) =
                polyR '' (TR.verts t₂ : Set (Fin (d₂ + 1))) := by
              ext z; simp [polyR, subPoly, mapR]
            rw [himg]
            exact (TR.tri_hull_subset t₂).trans hregR
        edgeOwner := fun e => eqv (ownerSum e)
        edge_endpoints_in_owner := fun e => by
          rw [Equiv.symm_apply_apply]
          dsimp only [ownerSum, idxOf]
          split_ifs with hlt
          · dsimp only [vertsSum]
            set k : Fin (d₁ + 1) := ⟨cyclicDist a e, by omega⟩
            have hend := TL.edge_endpoints_in_owner k
            have hnext_map : mapL (nextVertex k) = nextVertex e := by
              simp only [mapL, nextVertex_eq_finRotate]
              rw [finRotate_val_lt k hlt, shiftFin_succ]
              exact congrArg nextVertex (shiftFin_cyclicDist a e)
            exact ⟨Finset.mem_image.mpr ⟨k, hend.1, shiftFin_cyclicDist a e⟩,
              Finset.mem_image.mpr ⟨nextVertex k, hend.2, hnext_map⟩⟩
          · dsimp only [vertsSum]
            have hlt_n : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
            set k : Fin (d₂ + 1) := ⟨cyclicDist a e - d₁, by omega⟩
            have hend := TR.edge_endpoints_in_owner k
            have hmap_e : mapR k = e := hidx_R e hlt
            have hnext_map : mapR (nextVertex k) = nextVertex e := by
              simp only [mapR, nextVertex_eq_finRotate]
              rw [finRotate_val_lt k (by dsimp [k]; omega), shiftFin_succ]
              exact congrArg nextVertex hmap_e
            exact ⟨Finset.mem_image.mpr ⟨k, hend.1, hmap_e⟩,
              Finset.mem_image.mpr ⟨nextVertex k, hend.2, hnext_map⟩⟩
        dual := G
        dual_isTree := hG_tree
        degree_add_owned := fun t => by
          let _ := Classical.decRel G.Adj
          let _ := Classical.decRel Gsum.Adj
          have hcoe : ∀ z, hG_iso z = eqv z := fun _ => rfl
          have hdeg : G.degree t = Gsum.degree (eqv.symm t) := by
            have h1 := hG_iso.degree_eq (eqv.symm t)
            rw [hcoe, eqv.apply_symm_apply] at h1
            exact h1
          have hfilt : (Finset.univ.filter fun e : Fin n => eqv (ownerSum e) = t) =
              Finset.univ.filter fun e : Fin n => ownerSum e = eqv.symm t := by
            ext e; simp [Equiv.eq_symm_apply]
          dsimp only
          rw [hdeg, hfilt]
          cases h : eqv.symm t with
          | inl t₁ =>
            have hd := glueGraph_degree_inl TL.dual TR.dual tL tR t₁
            have ho := howner_L t₁
            have h3 := TL.degree_add_owned t₁
            change Gsum.degree (.inl t₁) + _ = 3
            dsimp only [Gsum]
            omega
          | inr t₂ =>
            have hd := glueGraph_degree_inr TL.dual TR.dual tL tR t₂
            have ho := howner_R t₂
            have h3 := TR.degree_add_owned t₂
            change Gsum.degree (.inr t₂) + _ = 3
            dsimp only [Gsum]
            omega
        cut_arc := fun t u hadj => by
          generalize hx_eq : eqv.symm t = x
          generalize hy_eq : eqv.symm u = y
          have ht_eq : t = eqv x := by rw [← hx_eq, eqv.apply_symm_apply]
          have hu_eq : u = eqv y := by rw [← hy_eq, eqv.apply_symm_apply]
          have hcoe : ∀ z, hG_iso z = eqv z := fun _ => rfl
          have hadj_sum : Gsum.Adj x y := by
            refine (hG_iso.map_rel_iff (a := x) (b := y)).mp ?_
            rw [hcoe, hcoe, ← ht_eq, ← hu_eq]
            exact hadj
          have hreach_iff : ∀ w : Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2),
              (G.deleteEdges {s(t, u)}).Reachable u (eqv w) ↔
                (Gsum.deleteEdges {s(x, y)}).Reachable y w := fun w => by
            rw [ht_eq, hu_eq]
            exact map_deleteEdges_reachable Gsum eqv x y w
          have hcard_eq :
              (@Finset.filter _ ((G.deleteEdges {s(t, u)}).Reachable u)
                (Classical.decPred _) Finset.univ).card =
              (@Finset.filter _ ((Gsum.deleteEdges {s(x, y)}).Reachable y)
                (Classical.decPred _) Finset.univ).card := by
            classical
            refine Finset.card_bij (fun z _ => eqv.symm z) ?_ ?_ ?_
            · intro z hz
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              exact (hreach_iff (eqv.symm z)).mp (by simpa using hz)
            · intro z₁ _ z₂ _ h; exact eqv.symm.injective h
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
              exact ⟨eqv w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hreach_iff w).mpr hw⟩,
                eqv.symm_apply_apply w⟩
          have ha_tL : a ∈ vertsSum (.inl tL) :=
            Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos d₁⟩,
              (finRotate_last (d := d₁) (by omega)) ▸ (TL.edge_endpoints_in_owner eDiagL).2,
              shiftFin_zero a⟩
          have hb_tL : b ∈ vertsSum (.inl tL) :=
            Finset.mem_image.mpr ⟨eDiagL, (TL.edge_endpoints_in_owner eDiagL).1, hshift_ab⟩
          have hb_tR : b ∈ vertsSum (.inr tR) :=
            Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos d₂⟩,
              (finRotate_last (d := d₂) (by omega)) ▸ (TR.edge_endpoints_in_owner eDiagR).2,
              shiftFin_zero b⟩
          have ha_tR : a ∈ vertsSum (.inr tR) :=
            Finset.mem_image.mpr ⟨eDiagR, (TR.edge_endpoints_in_owner eDiagR).1, hshift_ba⟩
          cases x with
          | inl x₁ =>
            cases y with
            | inr y₂ =>
              have hbr : x₁ = tL ∧ y₂ = tR := by
                rcases hadj_sum with h1 | h2
                · exact h1.elim
                · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                    false_and, or_false, ne_eq, not_false_eq_true, and_true] at h2
                  exact h2
              rcases hbr with ⟨rfl, rfl⟩
              refine ⟨b, d₂, hd₂_2, hd₂_n, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro e
                rw [hreach_iff]
                dsimp only [Gsum]
                rw [glueGraph_deleteBridge, disjointUnion_reachable_inr TR.dual_isTree.connected]
                rw [← harc_compl, Finset.mem_compl, hmem_arcL_iff]
                dsimp only [ownerSum, idxOf]
                split_ifs with hlt <;> simp [hlt]
              · classical
                rw [hcard_eq]
                have hfilt : (Finset.univ.filter
                    ((Gsum.deleteEdges {s(.inl tL, .inr tR)}).Reachable (.inr tR))) =
                    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
                  ext w
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  dsimp only [Gsum]
                  rw [glueGraph_deleteBridge, disjointUnion_reachable_inr TR.dual_isTree.connected]
                  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
                rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
                omega
              · exact hb_tL
              · exact hb_tR
              · rw [hshift_ba]; exact ha_tL
              · rw [hshift_ba]; exact ha_tR
            | inl y₁ =>
              -- Case C: Internal left edge `(inl x₁, inl y₁)`.
              have hadjL : TL.dual.Adj x₁ y₁ := by
                rcases hadj_sum with h1 | h2
                · exact h1
                · simp [SimpleGraph.edge_adj] at h2
              obtain ⟨s₁, len₁, hlen2, hlenN, hiff₁, hcard₁, hs_x, hs_y, he_x, he_y⟩ :=
                TL.cut_arc hadjL
              have hreach_L : ∀ w, (Gsum.deleteEdges {s(.inl x₁, .inl y₁)}).Reachable (.inl y₁) w ↔
                  match w with
                  | .inl z => (TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁ z
                  | .inr _ => (TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁ tL := fun w => by
                dsimp only [Gsum]
                rw [glueGraph_deleteLeft]
                cases w <;>
                  exact glueGraph_reachable_from_inl (H₁ := TL.dual.deleteEdges {s(x₁, y₁)})
                    TR.dual_isTree.connected tL tR y₁ _
              by_cases hdiag_in : (TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁ tL
              · -- Subcase C2: `tL` is on the `y₁`-side, so `eDiagL ∈ arc₁`. Use the complement!
                set s₁' := shiftFin s₁ len₁
                set len₁' := d₁ + 1 - len₁
                have hcompl₁ : (cyclicEdgeArc (d₁ + 1) s₁ len₁)ᶜ =
                    cyclicEdgeArc (d₁ + 1) s₁' len₁' :=
                  cyclicEdgeArc_compl s₁ (by omega)
                have havoid' : eDiagL ∉ cyclicEdgeArc (d₁ + 1) s₁' len₁' := by
                  rw [← hcompl₁, Finset.mem_compl, not_not, ← hiff₁]
                  exact hdiag_in
                obtain ⟨hle', hshift_end', hiff_map', hsub_L'⟩ :=
                  subPoly_arc_map_avoid_diag a hd₁_2 hd₁_n s₁' len₁' (by omega) havoid'
                have hs₁'_end : shiftFin s₁' len₁' = s₁ := by
                  dsimp only [s₁', len₁']
                  rw [shiftFin_add, show len₁ + (d₁ + 1 - len₁) = d₁ + 1 by omega, shiftFin_self_n]
                have hmap_end' : shiftFin (mapL s₁') len₁' = mapL s₁ := by
                  dsimp only [mapL]; rw [← hshift_end', hs₁'_end]
                have hcompl_n : (cyclicEdgeArc n (mapL s₁') len₁')ᶜ =
                    cyclicEdgeArc n (mapL s₁) (n - len₁') := by
                  rw [cyclicEdgeArc_compl (mapL s₁') (by omega), hmap_end']
                refine ⟨mapL s₁, n - len₁', by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro e
                  rw [hreach_iff, hreach_L, ← hcompl_n, Finset.mem_compl]
                  dsimp only [ownerSum, idxOf]
                  split_ifs with hlt
                  · conv_rhs => rw [← hidx_L e hlt]
                    rw [hiff_map' (cyclicDist a e) hlt, ← hcompl₁, Finset.mem_compl, not_not,
                      ← hiff₁]
                  · simp only [hdiag_in, true_iff]
                    intro hmem
                    exact hlt ((hmem_arcL_iff e).mp (hsub_L' e hmem))
                · rw [hcard_eq]
                  let _ := Classical.decPred ((TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁)
                  let _ := Classical.decPred
                    ((Gsum.deleteEdges {s(.inl x₁, .inl y₁)}).Reachable (.inl y₁))
                  have hfilt : (Finset.univ.filter
                      ((Gsum.deleteEdges {s(.inl x₁, .inl y₁)}).Reachable (.inl y₁))) =
                      (Finset.univ.filter ((TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁)).map
                        ⟨Sum.inl, Sum.inl_injective⟩ ∪
                        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
                    ext (z | z) <;> simp [hreach_L, hdiag_in]
                  have hdisj : Disjoint
                      ((Finset.univ.filter ((TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁)).map
                        ⟨Sum.inl, Sum.inl_injective⟩)
                      ((Finset.univ : Finset (Fin (d₂ + 1 - 2))).map
                        ⟨Sum.inr, Sum.inr_injective⟩) :=
                    Finset.disjoint_left.mpr (by simp)
                  rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
                    Finset.card_univ, Fintype.card_fin]
                  have hlen1' : len₁' = d₁ + 1 - len₁ := rfl
                  have hd2eq : d₂ = n - d₁ := rfl
                  omega
                · simpa [vertsSum] using Finset.mem_image_of_mem mapL hs_x
                · simpa [vertsSum] using Finset.mem_image_of_mem mapL hs_y
                · have hsh : shiftFin (mapL s₁) (n - len₁') = mapL s₁' := by
                    rw [← hmap_end', shiftFin_add, show len₁' + (n - len₁') = n by omega,
                      shiftFin_self_n]
                  rw [hsh]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapL he_x
                · have hsh : shiftFin (mapL s₁) (n - len₁') = mapL s₁' := by
                    rw [← hmap_end', shiftFin_add, show len₁' + (n - len₁') = n by omega,
                      shiftFin_self_n]
                  rw [hsh]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapL he_y
              · -- Subcase C1: `tL` is NOT on the `y₁`-side, so `eDiagL ∉ arc₁`.
                have havoid : eDiagL ∉ cyclicEdgeArc (d₁ + 1) s₁ len₁ := by
                  rw [← hiff₁]; exact hdiag_in
                obtain ⟨hle, hshift_end, hiff_map, hsub_L⟩ :=
                  subPoly_arc_map_avoid_diag a hd₁_2 hd₁_n s₁ len₁ (by omega) havoid
                refine ⟨mapL s₁, len₁, hlen2, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro e
                  rw [hreach_iff, hreach_L]
                  dsimp only [ownerSum, idxOf]
                  split_ifs with hlt
                  · conv_rhs => rw [← hidx_L e hlt]
                    rw [hiff_map (cyclicDist a e) hlt, ← hiff₁]
                  · simp only [hdiag_in, false_iff]
                    intro hmem
                    exact hlt ((hmem_arcL_iff e).mp (hsub_L e hmem))
                · classical
                  rw [hcard_eq]
                  have hfilt : (Finset.univ.filter
                      ((Gsum.deleteEdges {s(.inl x₁, .inl y₁)}).Reachable (.inl y₁))) =
                      (Finset.univ.filter ((TL.dual.deleteEdges {s(x₁, y₁)}).Reachable y₁)).map
                        ⟨Sum.inl, Sum.inl_injective⟩ := by
                    ext (z | z) <;> simp [hreach_L, hdiag_in]
                  rw [hfilt, Finset.card_map]
                  exact hcard₁
                · simpa [vertsSum] using Finset.mem_image_of_mem mapL hs_x
                · simpa [vertsSum] using Finset.mem_image_of_mem mapL hs_y
                · rw [← hshift_end]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapL he_x
                · rw [← hshift_end]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapL he_y
          | inr x₂ =>
            cases y with
            | inl y₁ =>
              -- Case B: Reverse bridge edge `(inr tR, inl tL)`.
              have hbr : y₁ = tL ∧ x₂ = tR := by
                rcases hadj_sum with h1 | h2
                · exact h1.elim
                · simp only [SimpleGraph.edge_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
                    false_and, false_or, ne_eq, not_false_eq_true, and_true] at h2
                  exact ⟨h2.2, h2.1⟩
              rcases hbr with ⟨rfl, rfl⟩
              have hsym : s((Sum.inr tR : Fin (d₁ + 1 - 2) ⊕ Fin (d₂ + 1 - 2)), Sum.inl tL) =
                  s(.inl tL, .inr tR) := Sym2.eq_swap
              refine ⟨a, d₁, hd₁_2, hd₁_n, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro e
                rw [hreach_iff, hsym]
                dsimp only [Gsum]
                rw [glueGraph_deleteBridge, disjointUnion_reachable_inl TL.dual_isTree.connected,
                  hmem_arcL_iff]
                dsimp only [ownerSum, idxOf]
                split_ifs with hlt <;> simp [hlt]
              · classical
                rw [hcard_eq]
                have hfilt : (Finset.univ.filter
                    ((Gsum.deleteEdges {s(.inr tR, .inl tL)}).Reachable (.inl tL))) =
                    Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
                  ext w
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                    Function.Embedding.coeFn_mk]
                  rw [hsym]
                  dsimp only [Gsum]
                  rw [glueGraph_deleteBridge, disjointUnion_reachable_inl TL.dual_isTree.connected]
                  exact ⟨fun ⟨x, hx⟩ => ⟨x, hx.symm⟩, fun ⟨x, hx⟩ => ⟨x, hx.symm⟩⟩
                rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin]
                omega
              · exact ha_tR
              · exact ha_tL
              · rw [hshift_ab]; exact hb_tR
              · rw [hshift_ab]; exact hb_tL
            | inr y₂ =>
              -- Case D: Internal right edge `(inr x₂, inr y₂)`.
              have hadjR : TR.dual.Adj x₂ y₂ := by
                rcases hadj_sum with h1 | h2
                · exact h1
                · simp [SimpleGraph.edge_adj] at h2
              obtain ⟨s₂, len₂, hlen2, hlenN, hiff₂, hcard₂, hs_x, hs_y, he_x, he_y⟩ :=
                TR.cut_arc hadjR
              have hreach_R : ∀ w, (Gsum.deleteEdges {s(.inr x₂, .inr y₂)}).Reachable (.inr y₂) w ↔
                  match w with
                  | .inl _ => (TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂ tR
                  | .inr z => (TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂ z := fun w => by
                dsimp only [Gsum]
                rw [glueGraph_deleteRight]
                cases w <;>
                  exact glueGraph_reachable_from_inr (H₂ := TR.dual.deleteEdges {s(x₂, y₂)})
                    TL.dual_isTree.connected tL tR y₂ _
              have hmem_arcR_iff : ∀ e : Fin n, e ∈ cyclicEdgeArc n b d₂ ↔ ¬ cyclicDist a e < d₁ :=
                fun e => by rw [← harc_compl, Finset.mem_compl, hmem_arcL_iff]
              by_cases hdiag_in : (TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂ tR
              · -- Subcase D2: `tR` is on the `y₂`-side. Use the complement!
                set s₂' := shiftFin s₂ len₂
                set len₂' := d₂ + 1 - len₂
                have hcompl₂ : (cyclicEdgeArc (d₂ + 1) s₂ len₂)ᶜ =
                    cyclicEdgeArc (d₂ + 1) s₂' len₂' :=
                  cyclicEdgeArc_compl s₂ (by omega)
                have havoid' : eDiagR ∉ cyclicEdgeArc (d₂ + 1) s₂' len₂' := by
                  rw [← hcompl₂, Finset.mem_compl, not_not, ← hiff₂]
                  exact hdiag_in
                obtain ⟨hle', hshift_end', hiff_map', hsub_R'⟩ :=
                  subPoly_arc_map_avoid_diag b hd₂_2 hd₂_n s₂' len₂' (by omega) havoid'
                have hs₂'_end : shiftFin s₂' len₂' = s₂ := by
                  dsimp only [s₂', len₂']
                  rw [shiftFin_add, show len₂ + (d₂ + 1 - len₂) = d₂ + 1 by omega, shiftFin_self_n]
                have hmap_end' : shiftFin (mapR s₂') len₂' = mapR s₂ := by
                  dsimp only [mapR]; rw [← hshift_end', hs₂'_end]
                have hcompl_n : (cyclicEdgeArc n (mapR s₂') len₂')ᶜ =
                    cyclicEdgeArc n (mapR s₂) (n - len₂') := by
                  rw [cyclicEdgeArc_compl (mapR s₂') (by omega), hmap_end']
                refine ⟨mapR s₂, n - len₂', by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro e
                  rw [hreach_iff, hreach_R, ← hcompl_n, Finset.mem_compl]
                  dsimp only [ownerSum, idxOf]
                  split_ifs with hlt
                  · simp only [hdiag_in, true_iff]
                    intro hmem
                    exact (hmem_arcR_iff e).mp (hsub_R' e hmem) hlt
                  · have hlt_n : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
                    have hlt_d2 : cyclicDist a e - d₁ < d₂ := by omega
                    conv_rhs => rw [← hidx_R e hlt]
                    rw [hiff_map' (cyclicDist a e - d₁) hlt_d2, ← hcompl₂, Finset.mem_compl,
                      not_not, ← hiff₂]
                · rw [hcard_eq]
                  let _ := Classical.decPred ((TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂)
                  let _ := Classical.decPred
                    ((Gsum.deleteEdges {s(.inr x₂, .inr y₂)}).Reachable (.inr y₂))
                  have hfilt : (Finset.univ.filter
                      ((Gsum.deleteEdges {s(.inr x₂, .inr y₂)}).Reachable (.inr y₂))) =
                      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
                        (Finset.univ.filter ((TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂)).map
                          ⟨Sum.inr, Sum.inr_injective⟩ := by
                    ext (z | z) <;> simp [hreach_R, hdiag_in]
                  have hdisj : Disjoint
                      ((Finset.univ : Finset (Fin (d₁ + 1 - 2))).map ⟨Sum.inl, Sum.inl_injective⟩)
                      ((Finset.univ.filter ((TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂)).map
                        ⟨Sum.inr, Sum.inr_injective⟩) :=
                    Finset.disjoint_left.mpr (by simp)
                  rw [hfilt, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
                    Finset.card_univ, Fintype.card_fin]
                  have hlen2' : len₂' = d₂ + 1 - len₂ := rfl
                  have hd2eq : d₂ = n - d₁ := rfl
                  omega
                · simpa [vertsSum] using Finset.mem_image_of_mem mapR hs_x
                · simpa [vertsSum] using Finset.mem_image_of_mem mapR hs_y
                · have hsh : shiftFin (mapR s₂) (n - len₂') = mapR s₂' := by
                    rw [← hmap_end', shiftFin_add, show len₂' + (n - len₂') = n by omega,
                      shiftFin_self_n]
                  rw [hsh]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapR he_x
                · have hsh : shiftFin (mapR s₂) (n - len₂') = mapR s₂' := by
                    rw [← hmap_end', shiftFin_add, show len₂' + (n - len₂') = n by omega,
                      shiftFin_self_n]
                  rw [hsh]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapR he_y
              · -- Subcase D1: `tR` is NOT on the `y₂`-side.
                have havoid : eDiagR ∉ cyclicEdgeArc (d₂ + 1) s₂ len₂ := by
                  rw [← hiff₂]; exact hdiag_in
                obtain ⟨hle, hshift_end, hiff_map, hsub_R⟩ :=
                  subPoly_arc_map_avoid_diag b hd₂_2 hd₂_n s₂ len₂ (by omega) havoid
                refine ⟨mapR s₂, len₂, hlen2, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · intro e
                  rw [hreach_iff, hreach_R]
                  dsimp only [ownerSum, idxOf]
                  split_ifs with hlt
                  · simp only [hdiag_in, false_iff]
                    intro hmem
                    exact (hmem_arcR_iff e).mp (hsub_R e hmem) hlt
                  · have hlt_n : cyclicDist a e < n := Nat.mod_lt _ (NeZero.pos n)
                    have hlt_d2 : cyclicDist a e - d₁ < d₂ := by omega
                    conv_rhs => rw [← hidx_R e hlt]
                    rw [hiff_map (cyclicDist a e - d₁) hlt_d2, ← hiff₂]
                · classical
                  rw [hcard_eq]
                  have hfilt : (Finset.univ.filter
                      ((Gsum.deleteEdges {s(.inr x₂, .inr y₂)}).Reachable (.inr y₂))) =
                      (Finset.univ.filter ((TR.dual.deleteEdges {s(x₂, y₂)}).Reachable y₂)).map
                        ⟨Sum.inr, Sum.inr_injective⟩ := by
                    ext (z | z) <;> simp [hreach_R, hdiag_in]
                  rw [hfilt, Finset.card_map]
                  exact hcard₂
                · simpa [vertsSum] using Finset.mem_image_of_mem mapR hs_x
                · simpa [vertsSum] using Finset.mem_image_of_mem mapR hs_y
                · rw [← hshift_end]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapR he_x
                · rw [← hshift_end]
                  simpa [vertsSum] using Finset.mem_image_of_mem mapR he_y
      }⟩

end Papers.arxiv_2412_15053
