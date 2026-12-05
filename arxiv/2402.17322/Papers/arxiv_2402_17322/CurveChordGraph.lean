module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.CirculationLPBounded
public import Papers.arxiv_2402_17322.CurveCycleOps
public import Papers.arxiv_2402_17322.FlowRounding

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curve Chord Digraph and Spanning-Forest Coboundary Winding Bound

This module builds the paired directed chord graph `curveChordGraph` on the arrangement vertices of
an `s`-intersecting family of `PlanarCurve`s, together with an unconditional spanning-forest
coboundary potential `exists_elem_spanning_potential` that shifts every chord's integer winding
weight to magnitude at most `|curveArrVerts| + 1` while preserving all circulation and cycle
winding sums verbatim.

## Main definitions

- `curveChordEdgeSet`, `curveChordGraph`: paired directed graph of all vertex-to-vertex
  `CurveSubarc`s on an `s`-intersecting curve family.

## Main results

- `mem_curveChordEdgeSet_of_verts`: any `CurveSubarc` whose host lies in `S` and whose endpoints
  lie in `curveArrVerts S curve hpw` belongs to `curveChordEdgeSet S curve hpw`.
- `card_curveChordEdgeSet_le`: `(curveChordEdgeSet S curve hpw).card ≤ 2 * S.card * |V|^2`.
- `curveChordGraph_cycle_isClosed`: every `DirectedCycle` of `curveChordGraph` defines an
  `IsClosedCurveCycle`.
- `exists_elem_spanning_potential`: for any target point `q` avoiding `S`, constructs a vertex
  potential `φ : ℂ → ℤ` whose coboundary-shifted winding is antisymmetric, bounded in magnitude by
  `|V| + 1` on every chord, and equal to raw `arcIntWind` on every circulation and every directed
  cycle.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Finset Set

/-! ### Curve chord edge set and paired digraph -/

section CurveChordDigraph

/-- Reverse the traversal direction of a `CurveSubarc`. -/
def CurveSubarc.rev {ι : Type*} (ch : CurveSubarc ι) : CurveSubarc ι where
  idx := ch.idx
  dir := !ch.dir
  a := ch.a
  b := ch.b
  ha := ch.ha
  hab := ch.hab
  hb := ch.hb

theorem CurveSubarc.rev_rev {ι : Type*} (ch : CurveSubarc ι) : ch.rev.rev = ch := by
  ext <;> simp [CurveSubarc.rev]

theorem CurveSubarc.rev_ne {ι : Type*} (ch : CurveSubarc ι) : ch.rev ≠ ch := fun h ↦ by
  have := congrArg CurveSubarc.dir h
  simp [CurveSubarc.rev] at this

theorem CurveSubarc.src_rev {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.rev.src curve = ch.dst curve := by
  rw [CurveSubarc.src_eq, CurveSubarc.dst_eq]
  cases h : ch.dir <;> simp [CurveSubarc.rev, h]

theorem CurveSubarc.dst_rev {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.rev.dst curve = ch.src curve := by
  rw [CurveSubarc.src_eq, CurveSubarc.dst_eq]
  cases h : ch.dir <;> simp [CurveSubarc.rev, h]

theorem CurveSubarc.toPlanarCurve_rev {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι) :
    ch.rev.toPlanarCurve curve = (ch.toPlanarCurve curve).reverse := by
  rw [CurveSubarc.toPlanarCurve_eq, CurveSubarc.toPlanarCurve_eq]
  cases hdir : ch.dir
  · simp only [CurveSubarc.rev, hdir, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    have hmk : ∀ a b : PlanarCurve, a.gamma = b.gamma → a = b := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
      cases h; rfl
    exact hmk _ _ (by ext t; simp [PlanarCurve.reverse_gamma])
  · simp [CurveSubarc.rev, hdir]

theorem CurveSubarc.arcIntWind_rev {ι : Type*} (curve : ι → PlanarCurve) (ch : CurveSubarc ι)
    {z : ℂ} (hz : z ∉ (ch.toPlanarCurve curve).toSet) :
    arcIntWind (ch.rev.toPlanarCurve curve).gamma 0 1 z =
      -arcIntWind (ch.toPlanarCurve curve).gamma 0 1 z := by
  rw [CurveSubarc.toPlanarCurve_rev, arcIntWind_reverse _ hz]

/-- Every `elemPts` list has length at most `(curveArrVerts S curve hpw).card`. -/
theorem length_elemPts_le_card_verts {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) (i : ι) :
    (elemPts S curve hpw i).length ≤ (curveArrVerts S curve hpw).card := by
  classical
  let f : Fin (elemPts S curve hpw i).length → ℂ := fun k ↦
    (curve i).gamma ((elemPts S curve hpw i)[k.1]'k.2)
  have hmaps : ∀ k : Fin (elemPts S curve hpw i).length, f k ∈ curveArrVerts S curve hpw :=
    fun k ↦ (elemPts_mem_Icc hpw i k.2).2
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    have ht := (curve i).inj (elemPts_mem_Icc hpw i k₁.2).1 (elemPts_mem_Icc hpw i k₂.2).1 heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (elemPts_strict hpw i k₁.2 k₂.2 hlt).ne ht
    · exact (elemPts_strict hpw i k₂.2 k₁.2 hgt).ne' ht
  have hcard : (Finset.univ.image f).card ≤ (curveArrVerts S curve hpw).card :=
    Finset.card_le_card fun z hz ↦ by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
      exact hmaps k
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Finite set of all vertex-to-vertex directed `CurveSubarc`s on `(S, curve, hpw)`. -/
noncomputable def curveChordEdgeSet {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve) :
    Finset (CurveSubarc ι) := by
  classical
  exact S.biUnion fun i ↦
    let pts := elemPts S curve hpw i
    let triples := (Finset.univ : Finset Bool) ×ˢ
      (Finset.range pts.length ×ˢ Finset.range pts.length)
    triples.attach.biUnion
      fun ⟨⟨dir, aIdx, bIdx⟩, hmem⟩ ↦
        if hlt : aIdx < bIdx then
          have ha_lt : aIdx < pts.length :=
            Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
          have hb_lt : bIdx < pts.length :=
            Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
          {⟨i, dir, pts[aIdx]'ha_lt, pts[bIdx]'hb_lt,
            (elemPts_mem_Icc hpw i ha_lt).1.1,
            elemPts_strict hpw i ha_lt hb_lt hlt,
            (elemPts_mem_Icc hpw i hb_lt).1.2⟩}
        else ∅

/-- Membership characterization for `curveChordEdgeSet`. -/
theorem mem_curveChordEdgeSet_iff {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) {ch : CurveSubarc ι} :
    ch ∈ curveChordEdgeSet S curve hpw ↔
      ch.idx ∈ S ∧
      ∃ (aIdx bIdx : ℕ) (ha : aIdx < (elemPts S curve hpw ch.idx).length)
        (hb : bIdx < (elemPts S curve hpw ch.idx).length),
        aIdx < bIdx ∧
        ch.a = (elemPts S curve hpw ch.idx)[aIdx]'ha ∧
        ch.b = (elemPts S curve hpw ch.idx)[bIdx]'hb := by
  classical
  unfold curveChordEdgeSet
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨i, hi, ⟨dir, aIdx, bIdx⟩, hmem, hch⟩
    split_ifs at hch with hlt
    · rw [Finset.mem_singleton] at hch
      subst hch
      have ha_lt : aIdx < (elemPts S curve hpw i).length :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).1
      have hb_lt : bIdx < (elemPts S curve hpw i).length :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2
      exact ⟨hi, aIdx, bIdx, ha_lt, hb_lt, hlt, rfl, rfl⟩
    · simp at hch
  · rintro ⟨hi, aIdx, bIdx, ha, hb, hlt, ha_eq, hb_eq⟩
    refine ⟨ch.idx, hi, ⟨ch.dir, aIdx, bIdx⟩,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr hb⟩⟩, ?_⟩
    rw [dite_eq_left hlt, Finset.mem_singleton]
    ext
    · rfl
    · rfl
    · exact ha_eq
    · exact hb_eq

/-- Any `CurveSubarc` on `S` whose endpoints lie in `curveArrVerts S curve hpw` belongs to
`curveChordEdgeSet S curve hpw`. -/
theorem mem_curveChordEdgeSet_of_verts {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) {ch : CurveSubarc ι}
    (hi : ch.idx ∈ S) (hsrc : ch.src curve ∈ curveArrVerts S curve hpw)
    (hdst : ch.dst curve ∈ curveArrVerts S curve hpw) :
    ch ∈ curveChordEdgeSet S curve hpw := by
  have ha_v : (curve ch.idx).gamma ch.a ∈ curveArrVerts S curve hpw := by
    rw [CurveSubarc.src_eq] at hsrc; rw [CurveSubarc.dst_eq] at hdst
    cases h : ch.dir <;> simp [h] at hsrc hdst <;> assumption
  have hb_v : (curve ch.idx).gamma ch.b ∈ curveArrVerts S curve hpw := by
    rw [CurveSubarc.src_eq] at hsrc; rw [CurveSubarc.dst_eq] at hdst
    cases h : ch.dir <;> simp [h] at hsrc hdst <;> assumption
  have ha_mem : ch.a ∈ elemPts S curve hpw ch.idx :=
    (mem_elemPts_iff hpw ch.idx).mpr ⟨⟨ch.ha, ch.hab.le.trans ch.hb⟩, ha_v⟩
  have hb_mem : ch.b ∈ elemPts S curve hpw ch.idx :=
    (mem_elemPts_iff hpw ch.idx).mpr ⟨⟨ch.ha.trans ch.hab.le, ch.hb⟩, hb_v⟩
  obtain ⟨aIdx, ha_lt, ha_eq⟩ := List.mem_iff_getElem.mp ha_mem
  obtain ⟨bIdx, hb_lt, hb_eq⟩ := List.mem_iff_getElem.mp hb_mem
  have hab_lt : aIdx < bIdx := by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
    · linarith [ch.hab, ha_eq, hb_eq]
    · have := elemPts_strict hpw ch.idx hb_lt ha_lt hgt
      linarith [ch.hab, ha_eq, hb_eq]
  exact (mem_curveChordEdgeSet_iff hpw).mpr ⟨hi, aIdx, bIdx, ha_lt, hb_lt, hab_lt,
    ha_eq.symm, hb_eq.symm⟩

theorem curveChordEdgeSet_endpoints_mem {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) {ch : CurveSubarc ι}
    (hch : ch ∈ curveChordEdgeSet S curve hpw) :
    ch.idx ∈ S ∧
    ch.src curve ∈ curveArrVerts S curve hpw ∧
    ch.dst curve ∈ curveArrVerts S curve hpw := by
  obtain ⟨hi, aIdx, bIdx, ha, hb, -, ha_eq, hb_eq⟩ := (mem_curveChordEdgeSet_iff hpw).mp hch
  have ha_v : (curve ch.idx).gamma ch.a ∈ curveArrVerts S curve hpw := by
    rw [ha_eq]; exact (elemPts_mem_Icc hpw ch.idx ha).2
  have hb_v : (curve ch.idx).gamma ch.b ∈ curveArrVerts S curve hpw := by
    rw [hb_eq]; exact (elemPts_mem_Icc hpw ch.idx hb).2
  refine ⟨hi, ?_, ?_⟩
  · rw [CurveSubarc.src_eq]; cases ch.dir <;> simpa
  · rw [CurveSubarc.dst_eq]; cases ch.dir <;> simpa

theorem curveChordEdgeSet_rev_mem {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) {ch : CurveSubarc ι}
    (hch : ch ∈ curveChordEdgeSet S curve hpw) :
    ch.rev ∈ curveChordEdgeSet S curve hpw := by
  obtain ⟨hi, aIdx, bIdx, ha, hb, hlt, ha_eq, hb_eq⟩ := (mem_curveChordEdgeSet_iff hpw).mp hch
  exact (mem_curveChordEdgeSet_iff hpw).mpr ⟨hi, aIdx, bIdx, ha, hb, hlt, ha_eq, hb_eq⟩

/-- Polynomial cardinality bound on `curveChordEdgeSet`. -/
theorem card_curveChordEdgeSet_le {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve) :
    (curveChordEdgeSet S curve hpw).card ≤ 2 * S.card * (curveArrVerts S curve hpw).card ^ 2 := by
  classical
  unfold curveChordEdgeSet
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ i ∈ S,
        ((((Finset.univ : Finset Bool) ×ˢ
          (Finset.range (elemPts S curve hpw i).length ×ˢ
            Finset.range (elemPts S curve hpw i).length)).attach.biUnion _).card)
      ≤ ∑ i ∈ S, 2 * (curveArrVerts S curve hpw).card ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine Finset.card_biUnion_le.trans ?_
        have h1 : ∀ x ∈ ((Finset.univ : Finset Bool) ×ˢ
            (Finset.range (elemPts S curve hpw i).length ×ˢ
              Finset.range (elemPts S curve hpw i).length)).attach,
            (if hlt : x.1.2.1 < x.1.2.2 then
              ({⟨i, x.1.1,
                (elemPts S curve hpw i)[x.1.2.1]'(Finset.mem_range.mp
                  (Finset.mem_product.mp (Finset.mem_product.mp x.2).2).1),
                (elemPts S curve hpw i)[x.1.2.2]'(Finset.mem_range.mp
                  (Finset.mem_product.mp (Finset.mem_product.mp x.2).2).2),
                (elemPts_mem_Icc hpw i _).1.1,
                elemPts_strict hpw i _ _ hlt,
                (elemPts_mem_Icc hpw i _).1.2⟩} : Finset (CurveSubarc ι))
             else ∅).card ≤ 1 := fun x _ ↦ by
          split_ifs <;> simp
        refine (Finset.sum_le_sum h1).trans ?_
        simp only [Finset.sum_const, Finset.card_attach, Finset.card_product, Finset.card_univ,
          Fintype.card_bool, Finset.card_range, smul_eq_mul, mul_one]
        have hlen := length_elemPts_le_card_verts hpw i
        have hsq : (elemPts S curve hpw i).length * (elemPts S curve hpw i).length ≤
            (curveArrVerts S curve hpw).card ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hlen hlen
        exact Nat.mul_le_mul_left 2 hsq
    _ = 2 * S.card * (curveArrVerts S curve hpw).card ^ 2 := by
        simp only [Finset.sum_const, smul_eq_mul]; ring

/-- Paired directed chord graph on `(curveArrVerts S curve hpw, curveChordEdgeSet S curve hpw)`. -/
noncomputable def curveChordGraph {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve) :
    PairedDigraph ↥(curveArrVerts S curve hpw) ↥(curveChordEdgeSet S curve hpw) where
  src e := ⟨e.1.src curve, (curveChordEdgeSet_endpoints_mem hpw e.2).2.1⟩
  dst e := ⟨e.1.dst curve, (curveChordEdgeSet_endpoints_mem hpw e.2).2.2⟩
  rev :=
    { toFun := fun e ↦ ⟨e.1.rev, curveChordEdgeSet_rev_mem hpw e.2⟩
      invFun := fun e ↦ ⟨e.1.rev, curveChordEdgeSet_rev_mem hpw e.2⟩
      left_inv := fun ⟨ch, _⟩ ↦ Subtype.ext ch.rev_rev
      right_inv := fun ⟨ch, _⟩ ↦ Subtype.ext ch.rev_rev }
  rev_rev := fun ⟨ch, _⟩ ↦ Subtype.ext ch.rev_rev
  rev_ne := fun e h ↦ e.1.rev_ne (congrArg Subtype.val h)
  src_rev := fun e ↦ Subtype.ext (e.1.src_rev curve)
  dst_rev := fun e ↦ Subtype.ext (e.1.dst_rev curve)

theorem curveChordGraph_src_val {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve)
    (e : ↥(curveChordEdgeSet S curve hpw)) :
    ((curveChordGraph S curve hpw).src e).1 = e.1.src curve := by
  rfl

theorem curveChordGraph_dst_val {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve)
    (e : ↥(curveChordEdgeSet S curve hpw)) :
    ((curveChordGraph S curve hpw).dst e).1 = e.1.dst curve := by
  rfl

theorem curveChordGraph_rev_val {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve)
    (e : ↥(curveChordEdgeSet S curve hpw)) :
    ((curveChordGraph S curve hpw).rev e).1 = e.1.rev := by
  rfl

private theorem isDirectedWalk_src_zero {V E : Type*} {G : PairedDigraph V E}
    {u v : V} {es : List E} (hw : G.IsDirectedWalk u v es) (h0 : 0 < es.length) :
    G.src (es[0]'h0) = u := by
  cases hw with
  | nil _ => simp at h0
  | cons hs _ => exact hs

private theorem isDirectedWalk_dst_getElem {V E : Type*} {G : PairedDigraph V E}
    {u v : V} {es : List E} (hw : G.IsDirectedWalk u v es) :
    ∀ i (hi : i < es.length),
      G.dst (es[i]'hi) =
        if h : i + 1 < es.length then G.src (es[i + 1]'h) else v := by
  induction hw with
  | nil _ => intro i hi; simp at hi
  | @cons u v e rest hs hrest ih =>
    intro i hi
    cases i with
    | zero =>
      cases hrest with
      | nil _ => simp
      | cons hs' _ => simp [hs']
    | succ i' =>
      simp only [List.length_cons, List.getElem_cons_succ]
      have h1 := ih i' (by simpa using hi)
      by_cases hlt : i' + 1 < rest.length
      · have hlt' : i' + 1 + 1 < rest.length + 1 := by omega
        rw [dite_eq_left hlt']; rw [dite_eq_left hlt] at h1; exact h1
      · have hlt' : ¬ (i' + 1 + 1 < rest.length + 1) := by omega
        rw [dite_eq_right hlt']; rw [dite_eq_right hlt] at h1; exact h1

/-- Every `DirectedCycle` in `curveChordGraph` yields an `IsClosedCurveCycle` on `curve`. -/
theorem curveChordGraph_cycle_isClosed {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve)
    (C : (curveChordGraph S curve hpw).DirectedCycle) :
    IsClosedCurveCycle curve (C.edges.map Subtype.val) := by
  rw [isClosedCurveCycle_iff]
  refine ⟨mt List.map_eq_nil_iff.mp C.nonempty, ?_, ?_⟩
  · rw [isCurveChain_iff]
    intro i hi
    have hi' : i + 1 < C.edges.length := by simpa using hi
    have hstep := isDirectedWalk_dst_getElem C.isWalk i (by omega)
    rw [dite_eq_left hi'] at hstep
    have hval := congrArg Subtype.val hstep
    simpa [List.getElem_map, curveChordGraph, CurveSubarc.gamma_one_eq_dst,
      CurveSubarc.gamma_zero_eq_src] using hval
  · intro h0
    have hpos : 0 < C.edges.length := by simpa using h0
    have hlast := isDirectedWalk_dst_getElem C.isWalk (C.edges.length - 1) (by omega)
    rw [dite_eq_right (by omega)] at hlast
    have hfirst := isDirectedWalk_src_zero C.isWalk hpos
    have hval := congrArg Subtype.val (hlast.trans hfirst.symm)
    simpa [List.getElem_map, curveChordGraph] using hval

end CurveChordDigraph

/-! ### Unconditional spanning-forest coboundary potential (`|w'| ≤ |V| + 1`) -/

section SpanningPotential

private def elemAdj {ι : Type*} (T : Finset (ι × ℕ)) (arc : ι × ℕ → PlanarCurve) (u v : ℂ) :
    Prop :=
  ∃ e ∈ T, ((arc e).gamma 0 = u ∧ (arc e).gamma 1 = v) ∨ ((arc e).gamma 1 = u ∧ (arc e).gamma 0 = v)

private theorem elemAdj_symm {ι : Type*} {T : Finset (ι × ℕ)} {arc : ι × ℕ → PlanarCurve}
    {u v : ℂ} (h : elemAdj T arc u v) : elemAdj T arc v u := by
  obtain ⟨e, he, h1 | h2⟩ := h
  · exact ⟨e, he, Or.inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨e, he, Or.inl ⟨h2.2, h2.1⟩⟩

private theorem elemReach_symm {ι : Type*} {T : Finset (ι × ℕ)} {arc : ι × ℕ → PlanarCurve}
    {u v : ℂ} (h : Relation.ReflTransGen (elemAdj T arc) u v) :
    Relation.ReflTransGen (elemAdj T arc) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (elemAdj_symm hstep) ih

private def orientElem {ι : Type*} (arc : ι × ℕ → PlanarCurve) (p : (ι × ℕ) × Bool) : PlanarCurve :=
  if p.2 then arc p.1 else (arc p.1).reverse

/-- Shortest vertex-simple oriented path between distinct reachable vertices in an elementary arc
forest `T`. -/
private theorem exists_simple_elemPath {ι : Type*} {T : Finset (ι × ℕ)}
    {arc : ι × ℕ → PlanarCurve} {u v : ℂ}
    (hreach : Relation.ReflTransGen (elemAdj T arc) u v) (huv : u ≠ v) :
    ∃ P : List ((ι × ℕ) × Bool),
      P ≠ [] ∧
      (∀ p ∈ P, p.1 ∈ T) ∧
      (P.map Prod.fst).Nodup ∧
      IsCurveChain (P.map (orientElem arc)) ∧
      (∀ h0 : 0 < P.length, (orientElem arc (P[0]'h0)).gamma 0 = u) ∧
      (∀ hl : P.length - 1 < P.length, (orientElem arc (P[P.length - 1]'hl)).gamma 1 = v) ∧
      (P.map fun p ↦ (orientElem arc p).gamma 0).Nodup ∧
      ∀ p ∈ P, (orientElem arc p).gamma 0 ≠ v := by
  classical
  have hex_walk : ∃ P : List ((ι × ℕ) × Bool),
      P ≠ [] ∧ (∀ p ∈ P, p.1 ∈ T) ∧
      IsCurveChain (P.map (orientElem arc)) ∧
      (∀ h0 : 0 < P.length, (orientElem arc (P[0]'h0)).gamma 0 = u) ∧
      (∀ hl : P.length - 1 < P.length, (orientElem arc (P[P.length - 1]'hl)).gamma 1 = v) := by
    induction hreach with
    | refl => exact absurd rfl huv
    | @tail w y hruw hwy ih =>
      obtain ⟨e, he, hdir⟩ := hwy
      set step : (ι × ℕ) × Bool :=
        if (arc e).gamma 0 = w ∧ (arc e).gamma 1 = y then (e, true) else (e, false)
      have hstep0 : (orientElem arc step).gamma 0 = w := by
        dsimp only [step]
        by_cases h : (arc e).gamma 0 = w ∧ (arc e).gamma 1 = y
        · rw [ite_eq_left h]; exact h.1
        · rw [ite_eq_right h]; simpa [orientElem] using (hdir.resolve_left h).1
      have hstep1 : (orientElem arc step).gamma 1 = y := by
        dsimp only [step]
        by_cases h : (arc e).gamma 0 = w ∧ (arc e).gamma 1 = y
        · rw [ite_eq_left h]; exact h.2
        · rw [ite_eq_right h]; simpa [orientElem] using (hdir.resolve_left h).2
      have hstep_mem : step.1 ∈ T := by dsimp only [step]; split_ifs <;> exact he
      by_cases huw : u = w
      · subst huw
        refine ⟨[step], by simp, by simpa using hstep_mem, ?_, ?_, ?_⟩
        · rw [isCurveChain_iff]; intro k hk; simp at hk
        · intro _; simpa using hstep0
        · intro _; simpa using hstep1
      · obtain ⟨P, hPne, hPT, hPch, hP0, hPl⟩ := ih huw
        have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
        refine ⟨P ++ [step], by simp, ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hPT p h
          · rw [List.mem_singleton.mp h]; exact hstep_mem
        · rw [isCurveChain_iff]
          intro k hk
          simp only [List.map_append, List.map_singleton, List.length_append, List.length_map,
            List.length_singleton] at hk
          simp only [List.map_append, List.map_singleton]
          by_cases hk1 : k + 1 < P.length
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            exact (isCurveChain_iff _).mp hPch k (by simp; omega)
          · have hkeq : k = P.length - 1 := by omega
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_map, List.getElem_singleton]
            have h1 : (orientElem arc (P[k]'(by omega))).gamma 1 = w := by
              simpa [hkeq] using hPl (by omega)
            rw [h1, hstep0]
        · intro _; rw [List.getElem_append_left hPpos]; exact hP0 hPpos
        · intro _; rw [List.getElem_append_right (by simp)]; simp [hstep1]
  let Good (P : List ((ι × ℕ) × Bool)) : Prop :=
    P ≠ [] ∧ (∀ p ∈ P, p.1 ∈ T) ∧ IsCurveChain (P.map (orientElem arc)) ∧
    (∀ h0 : 0 < P.length, (orientElem arc (P[0]'h0)).gamma 0 = u) ∧
    (∀ hl : P.length - 1 < P.length, (orientElem arc (P[P.length - 1]'hl)).gamma 1 = v)
  have hex_n : ∃ n : ℕ, ∃ P, Good P ∧ P.length = n := by
    obtain ⟨P, hP⟩ := hex_walk; exact ⟨P.length, P, hP, rfl⟩
  let nMin := Nat.find hex_n
  obtain ⟨P, hGood, hPlen⟩ := Nat.find_spec hex_n
  have hmin : ∀ Q, Good Q → P.length ≤ Q.length := fun Q hQ ↦
    hPlen.symm ▸ Nat.find_min' hex_n ⟨Q, hQ, rfl⟩
  obtain ⟨hPne, hPT, hPch, hP0, hPl⟩ := hGood
  have hP_start_nodup : (P.map fun p ↦ (orientElem arc p).gamma 0).Nodup := by
    have hno_lt : ∀ a b (ha : a < P.length) (hb : b < P.length), a < b →
        (orientElem arc (P[a]'ha)).gamma 0 = (orientElem arc (P[b]'hb)).gamma 0 → False := by
      intro a b ha hb hlt heq
      let Q := P.take a ++ P.drop b
      have hQlen : Q.length = a + (P.length - b) := by
        simp [Q, List.length_take_of_le (by omega : a ≤ P.length), List.length_drop]
      have hQgood : Good Q := by
        refine ⟨by intro h; have := congrArg List.length h; simp [hQlen] at this; omega,
          ?_, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with h | h
          · exact hPT p (List.mem_of_mem_take h)
          · exact hPT p (List.mem_of_mem_drop h)
        · rw [isCurveChain_iff]
          intro k hk
          have hk' : k + 1 < Q.length := by simpa using hk
          simp only [List.getElem_map]
          by_cases hka : k + 1 < a
          · have h1 : Q[k]'(by omega) = P[k]'(by omega) := by
              dsimp only [Q]
              rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            have h2 : Q[k + 1]'hk' = P[k + 1]'(by omega) := by
              dsimp only [Q]
              rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [h1, h2]
            have := (isCurveChain_iff _).mp hPch k (by simp; omega)
            simpa using this
          · by_cases hka' : k + 1 = a
            · have h1 : Q[k]'(by omega) = P[k]'(by omega) := by
                dsimp only [Q]
                rw [List.getElem_append_left (by simp; omega), List.getElem_take]
              have h2 : Q[k + 1]'hk' = P[b]'hb := by
                dsimp only [Q]
                rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                simp only [List.length_take_of_le (by omega : a ≤ P.length)]
                congr 1; omega
              rw [h1, h2]
              have hstep := (isCurveChain_iff _).mp hPch k (by simp; omega)
              simp only [List.getElem_map] at hstep
              have hk_eq : k + 1 = a := hka'
              simp only [hk_eq] at hstep
              exact hstep.trans heq
            · have h1 : Q[k]'(by omega) = P[b + (k - a)]'(by omega) := by
                dsimp only [Q]
                rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                simp only [List.length_take_of_le (by omega : a ≤ P.length)]
              have h2 : Q[k + 1]'hk' = P[b + (k - a) + 1]'(by omega) := by
                dsimp only [Q]
                rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
                simp only [List.length_take_of_le (by omega : a ≤ P.length)]
                congr 1; omega
              rw [h1, h2]
              have := (isCurveChain_iff _).mp hPch (b + (k - a)) (by simp; omega)
              simpa using this
        · intro h0
          by_cases ha0 : a = 0
          · subst ha0
            have : Q[0]'h0 = P[b]'hb := by simp [Q]
            rw [this, ← heq]; exact hP0 (by omega)
          · have : Q[0]'h0 = P[0]'(by omega) := by
              dsimp only [Q]
              rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            rw [this]; exact hP0 (by omega)
        · intro hl
          have : Q[Q.length - 1]'hl = P[P.length - 1]'(by omega) := by
            dsimp only [Q]
            rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
            simp only [List.length_take_of_le (by omega : a ≤ P.length)]
            congr 1
            have : (P.take a ++ P.drop b).length = a + (P.length - b) := hQlen
            omega
          rw [this]; exact hPl (by omega)
      have := hmin Q hQgood
      omega
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [List.length_map] at ha hb; simp only [List.getElem_map] at heq
    suffices a = b by exact Fin.ext this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_lt a b ha hb hlt heq
    · exact hno_lt b a hb ha hgt heq.symm
  have hP_avoid_v : ∀ p ∈ P, (orientElem arc p).gamma 0 ≠ v := by
    intro p hp hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    by_cases hk0 : k = 0
    · subst hk0; exact huv ((hP0 hk).symm.trans hv)
    · let Q := P.take k
      have hQlen : Q.length = k := List.length_take_of_le hk.le
      have hQgood : Good Q := by
        refine ⟨by intro h; have := congrArg List.length h; simp [hQlen] at this; omega,
          fun q hq ↦ hPT q (List.mem_of_mem_take hq), ?_, ?_, ?_⟩
        · rw [isCurveChain_iff]
          intro j hj
          have hj' : j + 1 < k := by simpa [hQlen] using hj
          simp only [Q, List.getElem_map, List.getElem_take]
          have := (isCurveChain_iff _).mp hPch j (by simp; omega)
          simpa using this
        · intro h0
          simp only [Q, List.getElem_take]
          exact hP0 (by omega)
        · intro hl
          simp only [Q, List.getElem_take, hQlen]
          have hstep := (isCurveChain_iff _).mp hPch (k - 1) (by simp; omega)
          simp only [List.getElem_map, show k - 1 + 1 = k by omega] at hstep
          exact hstep.trans hv
      have := hmin Q hQgood
      omega
  have hP_fst_nodup : (P.map Prod.fst).Nodup := by
    have hno_lt : ∀ a b (ha : a < P.length) (hb : b < P.length), a < b →
        (P[a]'ha).1 = (P[b]'hb).1 → False := by
      intro a b ha hb hlt heq
      have hne : a ≠ b := hlt.ne
      have hdir_ne : (P[a]'ha).2 ≠ (P[b]'hb).2 := fun hdir ↦ by
        have hpeq : P[a]'ha = P[b]'hb := Prod.ext heq hdir
        have hinj := List.nodup_iff_injective_getElem.mp hP_start_nodup
        have hfin := hinj (a₁ := ⟨a, by simpa using ha⟩) (a₂ := ⟨b, by simpa using hb⟩)
          (by simp [hpeq])
        exact absurd (congrArg Fin.val hfin) hne
      have hswap : (orientElem arc (P[a]'ha)).gamma 0 = (orientElem arc (P[b]'hb)).gamma 1 := by
        cases hda : (P[a]'ha).2 <;> cases hdb : (P[b]'hb).2
        · exact absurd (hda.trans hdb.symm) hdir_ne
        · simp [orientElem, hda, hdb, heq]
        · simp [orientElem, hda, hdb, heq]
        · exact absurd (hda.trans hdb.symm) hdir_ne
      by_cases hb_last : b + 1 < P.length
      · have hstep := (isCurveChain_iff _).mp hPch b (by simp; omega)
        simp only [List.getElem_map] at hstep
        have hinj := List.nodup_iff_injective_getElem.mp hP_start_nodup
        have hfin := hinj (a₁ := ⟨a, by simpa using ha⟩) (a₂ := ⟨b + 1, by simp; omega⟩)
          (by simpa using hswap.trans hstep)
        have : a = b + 1 := congrArg Fin.val hfin
        omega
      · have hbl : b = P.length - 1 := by omega
        have hv_eq : (orientElem arc (P[a]'ha)).gamma 0 = v := by
          rw [hswap]; simpa [hbl] using hPl (by omega)
        exact hP_avoid_v (P[a]'ha) (List.getElem_mem ha) hv_eq
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ heq
    simp only [List.length_map] at ha hb; simp only [List.getElem_map] at heq
    suffices a = b by exact Fin.ext this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno_lt a b ha hb hlt heq
    · exact hno_lt b a hb ha hgt heq.symm
  exact ⟨P, hPne, hPT, hP_fst_nodup, hPch, hP0, hPl, hP_start_nodup, hP_avoid_v⟩

/-- Greedy spanning forest and vertex potential on any subset `F` of elementary arcs. -/
private theorem exists_spanning_forest_potential {ι : Type*} (arc : ι × ℕ → PlanarCurve)
    (q : ℂ) (F : Finset (ι × ℕ)) :
    ∃ (T : Finset (ι × ℕ)) (φ : ℂ → ℤ),
      T ⊆ F ∧
      (∀ e ∈ T, arcIntWind (arc e).gamma 0 1 q + φ ((arc e).gamma 0) - φ ((arc e).gamma 1) = 0) ∧
      (∀ e ∈ F, Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 0) ((arc e).gamma 1)) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, fun _ ↦ 0, Finset.Subset.rfl, by simp, by simp⟩
  | @insert e F heF ih =>
    obtain ⟨T, φ, hTF, hzero, hreach⟩ := ih
    by_cases hconn : Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 0) ((arc e).gamma 1)
    · refine ⟨T, φ, hTF.trans (Finset.subset_insert e F), hzero, fun e' he' ↦ ?_⟩
      rcases Finset.mem_insert.mp he' with rfl | he'F
      · exact hconn
      · exact hreach e' he'F
    · let δ : ℤ := arcIntWind (arc e).gamma 0 1 q + φ ((arc e).gamma 0) - φ ((arc e).gamma 1)
      let φ' : ℂ → ℤ := fun v ↦
        if Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) v then φ v + δ else φ v
      refine ⟨insert e T, φ', Finset.insert_subset_insert e hTF, ?_, ?_⟩
      · intro e' he'
        rcases Finset.mem_insert.mp he' with h_eq | he'T
        · subst e'
          have hnot0 : ¬ Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1)
              ((arc e).gamma 0) := fun hr ↦ hconn (elemReach_symm hr)
          have h1 : Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) ((arc e).gamma 1) :=
            Relation.ReflTransGen.refl
          simp only [φ', ite_eq_right hnot0, ite_eq_left h1, δ]
          ring
        · have hadj : elemAdj T arc ((arc e').gamma 0) ((arc e').gamma 1) :=
            ⟨e', he'T, Or.inl ⟨rfl, rfl⟩⟩
          have hiff : Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) ((arc e').gamma 0) ↔
              Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) ((arc e').gamma 1) :=
            ⟨fun hr ↦ hr.tail hadj, fun hr ↦ hr.tail (elemAdj_symm hadj)⟩
          dsimp only [φ']
          by_cases hr0 : Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) ((arc e').gamma 0)
          · have hr1 := hiff.mp hr0
            rw [ite_eq_left hr0, ite_eq_left hr1]
            linarith [hzero e' he'T]
          · have hr1 : ¬ Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1)
                ((arc e').gamma 1) := fun h ↦ hr0 (hiff.mpr h)
            rw [ite_eq_right hr0, ite_eq_right hr1]
            exact hzero e' he'T
      · intro e' he'
        rcases Finset.mem_insert.mp he' with h_eq | he'F
        · subst e'
          exact Relation.ReflTransGen.single ⟨e, Finset.mem_insert_self e T, Or.inl ⟨rfl, rfl⟩⟩
        · have hlift : ∀ {u v : ℂ}, Relation.ReflTransGen (elemAdj T arc) u v →
              Relation.ReflTransGen (elemAdj (insert e T) arc) u v := fun h ↦ by
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hstep ih' =>
              obtain ⟨e'', he'', h⟩ := hstep
              exact ih'.tail ⟨e'', Finset.mem_insert_of_mem he'', h⟩
          exact hlift (hreach e' he'F)

/-- Convert an elementary edge `(i, k) ∈ elemG` with orientation `dir` to a `CurveSubarc`. -/
private noncomputable def elemToSubarc {ι : Type*} {s : ℕ} {S : Finset ι} {curve : ι → PlanarCurve}
    (hpw : PairwiseInterBound s S curve) (e : ι × ℕ) (he : e ∈ elemG S curve hpw)
    (dir : Bool) : CurveSubarc ι where
  idx := e.1
  dir := dir
  a := elemA S curve hpw e
  b := elemB S curve hpw e
  ha := (elem_valid hpw he).1
  hab := (elem_valid hpw he).2.1
  hb := (elem_valid hpw he).2.2

private theorem elemToSubarc_toPlanarCurve {ι : Type*} {s : ℕ} {S : Finset ι}
    {curve : ι → PlanarCurve} (hpw : PairwiseInterBound s S curve) (e : ι × ℕ)
    (he : e ∈ elemG S curve hpw) (dir : Bool) :
    (elemToSubarc hpw e he dir).toPlanarCurve curve =
      orientElem (elemArc S curve hpw) (e, dir) := by
  have harc : elemArc S curve hpw e =
      (curve e.1).subarc (elem_valid hpw he).1 (elem_valid hpw he).2.1
        (elem_valid hpw he).2.2 := elemArc_of_mem hpw he
  rw [CurveSubarc.toPlanarCurve_eq]
  cases dir <;> simp [elemToSubarc, orientElem, harc]

/-- **Unconditional spanning-forest coboundary potential (`|w'| ≤ |V| + 1`)**:
for any `s`-intersecting curve family `(S, curve, hpw)` and any point `q` avoiding every curve in
`S`, there exists a vertex potential `φ : ℂ → ℤ` such that the coboundary-shifted integer winding
`ch ↦ arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q + φ (ch.src curve) - φ (ch.dst curve)`
has magnitude at most `(curveArrVerts S curve hpw).card + 1` on every chord in
`curveChordEdgeSet S curve hpw`. -/
theorem exists_elem_spanning_potential {ι : Type*} {s : ℕ} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s S curve)
    {q : ℂ} (hq : ∀ i ∈ S, q ∉ (curve i).toSet) :
    ∃ φ : ℂ → ℤ,
      ∀ ch ∈ curveChordEdgeSet S curve hpw,
        |arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q +
          φ (ch.src curve) - φ (ch.dst curve)| ≤
          ((curveArrVerts S curve hpw).card : ℤ) + 1 := by
  classical
  let E_elem := elemG S curve hpw
  let arc := elemArc S curve hpw
  have harr : IsArcArrangement E_elem arc := isArcArrangement_elemArc S curve hpw
  obtain ⟨T, φ, hTE, hT_zero, hE_reach⟩ := exists_spanning_forest_potential arc q E_elem
  have hq_elem : ∀ e ∈ E_elem, q ∉ (arc e).toSet := fun e he hm ↦ by
    have hi : e.1 ∈ S := ((mem_elemG_iff hpw).mp he).1
    have hsub : (arc e).toSet ⊆ (curve e.1).toSet := by
      have he' : e ∈ elemG S curve hpw := he
      have harc : arc e =
          (curve e.1).subarc (elem_valid hpw he).1 (elem_valid hpw he).2.1
            (elem_valid hpw he).2.2 := elemArc_of_mem hpw he'
      rw [harc, PlanarCurve.subarc_toSet, PlanarCurve.toSet_eq]
      exact Set.image_mono (Set.Icc_subset_Icc (elem_valid hpw he).1 (elem_valid hpw he).2.2)
    exact hq e.1 hi (hsub hm)
  -- Step 1: Every elementary edge `e ∈ E_elem` has `|w_elem e| ≤ 1`.
  have helem_bound : ∀ e ∈ E_elem,
      |arcIntWind (arc e).gamma 0 1 q + φ ((arc e).gamma 0) - φ ((arc e).gamma 1)| ≤ 1 := by
    intro e he
    by_cases heT : e ∈ T
    · rw [hT_zero e heT]; simp
    · have hreach10 : Relation.ReflTransGen (elemAdj T arc) ((arc e).gamma 1) ((arc e).gamma 0) :=
        elemReach_symm (hE_reach e he)
      obtain ⟨P, hPne, hPT, hPfst, hPch, hP0, hPl, hPsrc_nd, hPavoid⟩ :=
        exists_simple_elemPath hreach10 (arc e).start_ne_end.symm
      -- Build the simple closed `CurveSubarc` cycle `C_sub` from `e` followed by `P`.
      let subE : CurveSubarc ι := elemToSubarc hpw e he true
      let subP : List (CurveSubarc ι) := P.attach.map fun ⟨p, hp⟩ ↦
        elemToSubarc hpw p.1 (hTE (hPT p hp)) p.2
      let C_sub : List (CurveSubarc ι) := subE :: subP
      have hsubP_len : subP.length = P.length := by simp [subP]
      have hsubE_curve : subE.toPlanarCurve curve = arc e := by
        simpa [subE, orientElem] using elemToSubarc_toPlanarCurve hpw e he true
      have hsubP_curve : ∀ k (hk : k < subP.length),
          (subP[k]'hk).toPlanarCurve curve = orientElem arc (P[k]'(by omega)) := fun k hk ↦ by
        simp only [subP, List.getElem_map, List.getElem_attach]
        exact elemToSubarc_toPlanarCurve hpw (P[k]'(by omega)).1 _ (P[k]'(by omega)).2
      have hC_map : C_sub.map (·.toPlanarCurve curve) = arc e :: P.map (orientElem arc) := by
        simp only [C_sub, List.map_cons, hsubE_curve]
        congr 1
        refine List.ext_getElem (by simp [hsubP_len]) fun k hk1 hk2 ↦ ?_
        simp only [List.getElem_map]
        exact hsubP_curve k (by simpa using hk1)
      have hC_cl : IsClosedCurveCycle curve C_sub := by
        rw [isClosedCurveCycle_iff]
        refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
        · rw [hC_map, isCurveChain_iff]
          intro k hk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map]
            exact (hP0 (List.length_pos_of_ne_nil hPne)).symm
          | succ k' =>
            simp only [List.getElem_cons_succ]
            exact (isCurveChain_iff _).mp hPch k' (by simpa using hk)
        · intro _
          have hPpos : 0 < P.length := List.length_pos_of_ne_nil hPne
          have hlen1 : C_sub.length - 1 = (P.length - 1) + 1 := by simp [C_sub, hsubP_len]; omega
          have hlast_eq : C_sub[C_sub.length - 1]'(by simp [C_sub]) =
              subP[P.length - 1]'(by omega) := by
            simp only [hlen1, C_sub, List.getElem_cons_succ]
          rw [← CurveSubarc.gamma_one_eq_dst, ← CurveSubarc.gamma_zero_eq_src, hlast_eq,
            hsubP_curve (P.length - 1) (by omega), hPl (by omega)]
          simp only [C_sub, List.getElem_cons_zero, hsubE_curve]
      have hC_simp : IsSimpleCurveCycle curve C_sub := by
        rw [isSimpleCurveCycle_iff]
        refine ⟨hC_cl, ?_, ?_⟩
        · have hsrc_map : C_sub.map (·.src curve) =
              (arc e).gamma 0 :: P.map (fun p ↦ (orientElem arc p).gamma 0) := by
            have h1 : C_sub.map (·.src curve) =
                (C_sub.map (·.toPlanarCurve curve)).map (fun g ↦ g.gamma 0) := by
              rw [List.map_map]
              refine List.map_congr_left fun x _ ↦ (CurveSubarc.gamma_zero_eq_src curve x).symm
            rw [h1, hC_map, List.map_cons, List.map_map]; rfl
          rw [hsrc_map, List.nodup_cons]
          refine ⟨fun hm ↦ ?_, hPsrc_nd⟩
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          exact hPavoid p hp hpeq
        · intro i hi j hj hij
          have hcurve_elem : ∀ k (hk : k < C_sub.length),
              ∃ e' ∈ E_elem,
                ((C_sub[k]'hk).toPlanarCurve curve).openInterior = (arc e').openInterior ∧
                ((C_sub[k]'hk).toPlanarCurve curve).toSet = (arc e').toSet ∧
                (k = 0 → e' = e) ∧
                (∀ k' (h : k = k' + 1),
                  e' = (P[k']'(by simp [C_sub, hsubP_len] at hk; omega)).1) := by
            intro k hk
            cases k with
            | zero =>
              refine ⟨e, he, by simp [C_sub, hsubE_curve], by simp [C_sub, hsubE_curve],
                fun _ ↦ rfl, fun _ h ↦ by omega⟩
            | succ k' =>
              have hk' : k' < P.length := by simp [C_sub, hsubP_len] at hk; omega
              have hmem_k : (P[k']'hk').1 ∈ E_elem := hTE (hPT _ (List.getElem_mem hk'))
              refine ⟨(P[k']'hk').1, hmem_k, ?_, ?_, fun h ↦ by omega, fun k'' heq ↦ ?_⟩
              · simp only [C_sub, List.getElem_cons_succ]
                rw [hsubP_curve k' (by omega)]
                dsimp only [orientElem]; split_ifs <;> simp
              · simp only [C_sub, List.getElem_cons_succ]
                rw [hsubP_curve k' (by omega)]
                dsimp only [orientElem]; split_ifs <;> simp
              · have hk_eq : k' = k'' := by omega
                subst hk_eq; rfl
          obtain ⟨ei, hei, hoi, -, hi0, his⟩ := hcurve_elem i hi
          obtain ⟨ej, hej, -, htj, hj0, hjs⟩ := hcurve_elem j hj
          rw [hoi, htj]
          refine (isArcArrangement_iff.mp harr) ei hei ej hej ?_
          cases i with
          | zero =>
            cases j with
            | zero => exact absurd rfl hij
            | succ j' =>
              rw [hi0 rfl, hjs j' rfl]
              intro heq; rw [heq] at heT
              exact heT (hPT _ (List.getElem_mem (by simp [C_sub, hsubP_len] at hj; omega)))
          | succ i' =>
            cases j with
            | zero =>
              rw [his i' rfl, hj0 rfl]
              intro heq; rw [← heq] at heT
              exact heT (hPT _ (List.getElem_mem (by simp [C_sub, hsubP_len] at hi; omega)))
            | succ j' =>
              rw [his i' rfl, hjs j' rfl]
              intro heq
              have hinj := List.nodup_iff_injective_getElem.mp hPfst
              have hfin := hinj (a₁ := ⟨i', by simp [C_sub, hsubP_len] at hi ⊢; omega⟩)
                (a₂ := ⟨j', by simp [C_sub, hsubP_len] at hj ⊢; omega⟩) (by simpa using heq)
              have : i' = j' := congrArg Fin.val hfin
              omega
      have hq_not_C : q ∉ curveCycleTrace curve C_sub := by
        intro hm
        obtain ⟨ch, hch, hqch⟩ := mem_curveCycleTrace_iff.mp hm
        rcases List.mem_cons.mp hch with rfl | hch'
        · rw [hsubE_curve] at hqch; exact hq_elem e he hqch
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hch'
          rw [hsubP_curve k hk] at hqch
          have hmem_k : (P[k]'(by omega)).1 ∈ E_elem := hTE (hPT _ (List.getElem_mem (by omega)))
          dsimp only [orientElem] at hqch
          split_ifs at hqch
          · exact hq_elem _ hmem_k hqch
          · exact hq_elem _ hmem_k (by simpa using hqch)
      have habs_C := hC_simp.abs_curveCycleWind_le_one hq_not_C
      -- Compute `curveCycleWind curve C_sub q = arcIntWind (arc e) + φ(start e) - φ(end e)`.
      have hP_sum : ∀ (L : List ((ι × ℕ) × Bool)),
          (∀ p ∈ L, p.1 ∈ T) →
          IsCurveChain (L.map (orientElem arc)) →
          ∀ hL : L ≠ [],
            (L.map fun p ↦ arcIntWind (orientElem arc p).gamma 0 1 q).sum =
              φ ((orientElem arc
                (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL) Nat.one_pos))).gamma 1)
              - φ ((orientElem arc (L[0]'(List.length_pos_of_ne_nil hL))).gamma 0) := by
        intro L
        induction L with
        | nil => intro _ _ h; exact absurd rfl h
        | cons p ps ih =>
          intro hLT hLch _
          have hp_wind : arcIntWind (orientElem arc p).gamma 0 1 q =
              φ ((orientElem arc p).gamma 1) - φ ((orientElem arc p).gamma 0) := by
            have hpT : p.1 ∈ T := hLT p List.mem_cons_self
            have hz := hT_zero p.1 hpT
            cases hp2 : p.2
            · simp only [orientElem, hp2, Bool.false_eq_true, ↓reduceIte,
                PlanarCurve.reverse_gamma, sub_zero, sub_self]
              rw [arcIntWind_reverse _ (hq_elem p.1 (hTE hpT))]
              linarith
            · simp only [orientElem, hp2, ↓reduceIte]
              linarith
          cases ps with
          | nil => simpa using hp_wind
          | cons p' ps' =>
            have hps_ch : IsCurveChain ((p' :: ps').map (orientElem arc)) := by
              rw [isCurveChain_iff]
              intro k hk
              have := (isCurveChain_iff _).mp hLch (k + 1) (by simpa using hk)
              simpa using this
            have hlink : (orientElem arc p).gamma 1 = (orientElem arc p').gamma 0 := by
              have := (isCurveChain_iff _).mp hLch 0 (by simp)
              simpa using this
            have ih' := ih (fun x hx ↦ hLT x (List.mem_cons_of_mem _ hx)) hps_ch
              (List.cons_ne_nil _ _)
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              List.getElem_cons_zero] at ih' ⊢
            have hlast_eq : (p :: p' :: ps')[ps'.length + 1 + 1 - 1]'(by simp) =
                (p' :: ps')[ps'.length + 1 - 1]'(by simp) := by
              simp
            rw [hlast_eq, hp_wind, ih', hlink]
            ring
      have hC_wind_eq : curveCycleWind curve C_sub q =
          arcIntWind (arc e).gamma 0 1 q + φ ((arc e).gamma 0) - φ ((arc e).gamma 1) := by
        rw [show C_sub = subE :: subP from rfl, curveCycleWind_cons, hsubE_curve]
        have hsubP_wind : curveCycleWind curve subP q =
            (P.map fun p ↦ arcIntWind (orientElem arc p).gamma 0 1 q).sum := by
          have hmap_eq : subP.map (fun ch ↦ arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q) =
              P.map (fun p ↦ arcIntWind (orientElem arc p).gamma 0 1 q) := by
            refine List.ext_getElem (by simp [hsubP_len]) fun k hk1 hk2 ↦ ?_
            simp only [List.getElem_map]
            rw [hsubP_curve k (by simpa using hk1)]
          have hcw : ∀ xs : List (CurveSubarc ι),
              curveCycleWind curve xs q =
                (xs.map fun ch ↦ arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q).sum := fun xs ↦ by
            induction xs with
            | nil => rw [curveCycleWind_nil]; rfl
            | cons x t ihx => rw [curveCycleWind_cons, List.map_cons, List.sum_cons, ihx]
          rw [hcw subP, hmap_eq]
        rw [hsubP_wind, hP_sum P hPT hPch hPne, hP0 (List.length_pos_of_ne_nil hPne),
          hPl (by have := List.length_pos_of_ne_nil hPne; omega)]
        ring
      rwa [hC_wind_eq] at habs_C
  -- Step 2: Decompose any chord `ch ∈ curveChordEdgeSet` into elementary subarcs along `elemPts`.
  refine ⟨φ, fun ch hch ↦ ?_⟩
  obtain ⟨hi, aIdx, bIdx, ha_lt, hb_lt, hab_lt, ha_eq, hb_eq⟩ :=
    (mem_curveChordEdgeSet_iff hpw).mp hch
  set pts := elemPts S curve hpw ch.idx
  have hq_i : q ∉ (curve ch.idx).toSet := hq ch.idx hi
  have hq_uIcc : q ∉ (curve ch.idx).gamma '' uIcc (0 : ℝ) 1 := by
    rwa [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
  have hsum_elem : ∀ b (hb : b < pts.length), aIdx ≤ b →
      arcIntWind (curve ch.idx).gamma (pts[aIdx]'ha_lt) (pts[b]'hb) q +
        φ ((curve ch.idx).gamma (pts[aIdx]'ha_lt)) -
        φ ((curve ch.idx).gamma (pts[b]'hb)) =
      ∑ k ∈ Finset.Ico aIdx b,
        if hk : k + 1 < pts.length then
          arcIntWind (arc (ch.idx, k)).gamma 0 1 q +
            φ ((arc (ch.idx, k)).gamma 0) - φ ((arc (ch.idx, k)).gamma 1)
        else 0 := by
    intro b
    induction b with
    | zero =>
      intro hb hle
      have ha0 : aIdx = 0 := by omega
      subst ha0
      have hself : arcIntWind (curve ch.idx).gamma (pts[0]'hb) (pts[0]'hb) q = 0 := by
        have hsub : uIcc (pts[0]'hb) (pts[0]'hb) ⊆ uIcc (0 : ℝ) 1 := by
          rw [Set.uIcc_self, Set.uIcc_of_le (zero_le_one' ℝ)]
          exact Set.singleton_subset_iff.mpr (elemPts_mem_Icc hpw ch.idx hb).1
        have hsym := arcIntWind_symm ((curve ch.idx).ac.mono hsub)
          (fun h ↦ hq_uIcc (Set.image_mono hsub h))
        omega
      simp [hself]
    | succ b' ih =>
      intro hb hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hself : arcIntWind (curve ch.idx).gamma (pts[b' + 1]'hb) (pts[b' + 1]'hb) q = 0 := by
          have hsub : uIcc (pts[b' + 1]'hb) (pts[b' + 1]'hb) ⊆ uIcc (0 : ℝ) 1 := by
            rw [Set.uIcc_self, Set.uIcc_of_le (zero_le_one' ℝ)]
            exact Set.singleton_subset_iff.mpr (elemPts_mem_Icc hpw ch.idx hb).1
          have hsym := arcIntWind_symm ((curve ch.idx).ac.mono hsub)
            (fun h ↦ hq_uIcc (Set.image_mono hsub h))
          omega
        simp [hself]
      · have hle' : aIdx ≤ b' := by omega
        have hb' : b' < pts.length := by omega
        have hsub1 : uIcc (pts[aIdx]'ha_lt) (pts[b']'hb') ⊆ uIcc (0 : ℝ) 1 := by
          have ha_le_b : pts[aIdx]'ha_lt ≤ pts[b']'hb' := by
            rcases eq_or_lt_of_le hle' with rfl | hlt'
            · exact le_rfl
            · exact (elemPts_strict hpw ch.idx ha_lt hb' hlt').le
          rw [Set.uIcc_of_le ha_le_b, Set.uIcc_of_le (zero_le_one' ℝ)]
          exact Set.Icc_subset_Icc (elemPts_mem_Icc hpw ch.idx ha_lt).1.1
            (elemPts_mem_Icc hpw ch.idx hb').1.2
        have hsub2 : uIcc (pts[b']'hb') (pts[b' + 1]'hb) ⊆ uIcc (0 : ℝ) 1 := by
          rw [Set.uIcc_of_le (elemPts_strict hpw ch.idx hb' hb (by omega)).le,
            Set.uIcc_of_le (zero_le_one' ℝ)]
          exact Set.Icc_subset_Icc (elemPts_mem_Icc hpw ch.idx hb').1.1
            (elemPts_mem_Icc hpw ch.idx hb).1.2
        have hcat := arcIntWind_concat ((curve ch.idx).ac.mono hsub1) ((curve ch.idx).ac.mono hsub2)
          (fun h ↦ hq_uIcc (Set.image_mono hsub1 h)) (fun h ↦ hq_uIcc (Set.image_mono hsub2 h))
        have he_b' : (ch.idx, b') ∈ E_elem := (mem_elemG_iff hpw).mpr ⟨hi, hb⟩
        have hA_b' : elemA S curve hpw (ch.idx, b') = pts[b']'hb' :=
          elemA_of_lt hpw (show b' + 1 < (elemPts S curve hpw ch.idx).length from hb)
        have hB_b' : elemB S curve hpw (ch.idx, b') = pts[b' + 1]'hb :=
          elemB_of_lt hpw (show b' + 1 < (elemPts S curve hpw ch.idx).length from hb)
        have hstep_wind : arcIntWind (arc (ch.idx, b')).gamma 0 1 q =
            arcIntWind (curve ch.idx).gamma (pts[b']'hb') (pts[b' + 1]'hb) q := by
          have he_b'' : (ch.idx, b') ∈ elemG S curve hpw := he_b'
          have harc : arc (ch.idx, b') =
              (curve ch.idx).subarc (elem_valid hpw he_b').1 (elem_valid hpw he_b').2.1
                (elem_valid hpw he_b').2.2 := elemArc_of_mem hpw he_b''
          rw [harc, arcIntWind_subarc _ _ _ _ (fun h ↦ hq_i (by
            rw [PlanarCurve.toSet_eq]
            exact Set.image_mono (Set.Icc_subset_Icc (elem_valid hpw he_b').1
              (elem_valid hpw he_b').2.2) h)), hA_b', hB_b']
        have hg0_b' : (arc (ch.idx, b')).gamma 0 = (curve ch.idx).gamma (pts[b']'hb') := by
          rw [elemArc_gamma hpw he_b', AffineMap.lineMap_apply_zero, hA_b']
        have hg1_b' : (arc (ch.idx, b')).gamma 1 = (curve ch.idx).gamma (pts[b' + 1]'hb) := by
          rw [elemArc_gamma hpw he_b', AffineMap.lineMap_apply_one, hB_b']
        rw [Finset.sum_Ico_succ_top hle', dite_eq_left hb, ← ih hb' hle', hcat, hstep_wind,
          hg0_b', hg1_b']
        ring
  have hfwd_bound : |arcIntWind (curve ch.idx).gamma (pts[aIdx]'ha_lt) (pts[bIdx]'hb_lt) q +
      φ ((curve ch.idx).gamma (pts[aIdx]'ha_lt)) -
      φ ((curve ch.idx).gamma (pts[bIdx]'hb_lt))| ≤ ((curveArrVerts S curve hpw).card : ℤ) + 1 := by
    rw [hsum_elem bIdx hb_lt hab_lt.le]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hle1 : ∀ k ∈ Finset.Ico aIdx bIdx,
        |if hk : k + 1 < pts.length then
          arcIntWind (arc (ch.idx, k)).gamma 0 1 q +
            φ ((arc (ch.idx, k)).gamma 0) - φ ((arc (ch.idx, k)).gamma 1)
         else 0| ≤ (1 : ℤ) := fun k _ ↦ by
      split_ifs with hk
      · exact helem_bound (ch.idx, k) ((mem_elemG_iff hpw).mpr ⟨hi, hk⟩)
      · simp
    refine (Finset.sum_le_sum hle1).trans ?_
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hlen_le := length_elemPts_le_card_verts hpw ch.idx
    exact_mod_cast (show bIdx - aIdx ≤ (curveArrVerts S curve hpw).card + 1 by omega)
  have hq_ch : q ∉ (ch.toPlanarCurve curve).toSet := fun h ↦
    hq_i (CurveSubarc.toSet_subset curve ch h)
  have hsub_ab : uIcc ch.a ch.b ⊆ uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ch.hab.le, Set.uIcc_of_le (zero_le_one' ℝ)]
    exact Set.Icc_subset_Icc ch.ha ch.hb
  have hq_ab : q ∉ (curve ch.idx).gamma '' Set.Icc ch.a ch.b := fun h ↦
    hq_i (by rw [PlanarCurve.toSet_eq]; exact Set.image_mono (Set.Icc_subset_Icc ch.ha ch.hb) h)
  rw [CurveSubarc.src_eq, CurveSubarc.dst_eq, CurveSubarc.toPlanarCurve_eq]
  cases hdir : ch.dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hq_sub : q ∉ ((curve ch.idx).subarc ch.ha ch.hab ch.hb).toSet := by
      rwa [PlanarCurve.subarc_toSet]
    rw [arcIntWind_reverse _ hq_sub, arcIntWind_subarc _ ch.ha ch.hab ch.hb hq_ab,
      show -arcIntWind (curve ch.idx).gamma ch.a ch.b q +
          φ ((curve ch.idx).gamma ch.b) - φ ((curve ch.idx).gamma ch.a) =
        -(arcIntWind (curve ch.idx).gamma ch.a ch.b q +
          φ ((curve ch.idx).gamma ch.a) - φ ((curve ch.idx).gamma ch.b)) by ring,
      abs_neg, ha_eq, hb_eq]
    exact hfwd_bound
  · simp only [↓reduceIte]
    rw [arcIntWind_subarc _ ch.ha ch.hab ch.hb hq_ab, ha_eq, hb_eq]
    exact hfwd_bound

/-- Coboundary cancellation on any vertex-balanced circulation `x : E → ℝ` (`G.div x = 0`). -/
theorem sum_coboundary_eq_zero_of_div_zero {V E : Type*} [Finite V] [DecidableEq V] [Fintype E]
    (G : PairedDigraph V E) (φ : V → ℤ) {x : E → ℝ} (hdiv : ∀ v : V, G.div x v = 0) :
    ∑ e : E, ((φ (G.src e) - φ (G.dst e) : ℤ) : ℝ) * x e = 0 := by
  have : Fintype V := Fintype.ofFinite V
  have hterm : ∀ e : E, ((φ (G.src e) - φ (G.dst e) : ℤ) : ℝ) * x e =
      ∑ v : V, (φ v : ℝ) * (G.divVec v e * x e) := by
    intro e
    simp only [PairedDigraph.divVec_apply, sub_mul, ite_mul, one_mul, zero_mul, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.mul_sum]
  have hd : ∑ e : E, G.divVec v e * x e = 0 := by
    change G.divVec v ⬝ᵥ x = 0
    rw [← G.div_eq_dotProduct]
    exact hdiv v
  rw [hd, mul_zero]

/-- Coboundary cancellation on any `DirectedCycle` of `G`. -/
theorem sum_coboundary_cycle_eq_zero {V E : Type*} {G : PairedDigraph V E} (φ : V → ℤ)
    (C : G.DirectedCycle) :
    (C.edges.map fun e ↦ φ (G.src e) - φ (G.dst e)).sum = 0 := by
  have hwalk : ∀ {u v : V} (es : List E), G.IsDirectedWalk u v es →
      (es.map fun e ↦ φ (G.src e) - φ (G.dst e)).sum = φ u - φ v := by
    intro u v es hw
    induction hw with
    | nil _ => simp
    | @cons u v e rest hs hrest ih =>
      simp only [List.map_cons, List.sum_cons, hs, ih]; ring
  rw [hwalk C.edges C.isWalk, sub_self]

end SpanningPotential

end Papers.arxiv_2402_17322
