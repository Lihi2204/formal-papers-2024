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

public import Papers.arxiv_2402_17322.CurveArrangement

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Papers.arxiv_2402_17322.FlowRounding
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Continuity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Topology.ConnectedComponents

/-!
# Euler's Inequality and Edge Bounds for Planar Arc Arrangements

This module proves Euler's inequality (`|E| + 2 ≤ |V| + |F|`) and the classical planar edge bounds
for simple (`|E| ≤ 3|V| - 6`) and bipartite simple (`|E| ≤ 2|V| - 4`) planar arc arrangements
embedded in `ℂ` via `PlanarCurve`s with pairwise disjoint open interiors (`IsArcArrangement`),
unconditionally under standard Lean axioms.

## Main definitions

- `IsSimpleArcArrangement`: a topological arc arrangement in which no two distinct arcs share the
  same unordered pair of endpoints.

## Main results

- `euler_inequality_planar_arrangement`: for any finite nonempty vertex set `V` and arc arrangement
  `E` with endpoints in `V`, `E.card + 2 ≤ V.card + Nat.card (ConnectedComponents ↥Kᶜ)`.
- `card_edges_le_three_mul_sub_six`: for any simple planar arc arrangement with `3 ≤ V.card`,
  `E.card ≤ 3 * V.card - 6`.
- `card_edges_le_two_mul_sub_four_of_bipartite`: for any bipartite simple planar arc arrangement
  with `3 ≤ V.card`, `E.card ≤ 2 * V.card - 4`.
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Filter Metric Set Topology
open TauCeti TauCeti.Contour

section PlanarBounds

/-- A topological arc arrangement is **simple** if no two distinct arcs share the same unordered
pair of endpoints (self-loops are automatically excluded by `PlanarCurve.start_ne_end`). -/
def IsSimpleArcArrangement {ι : Type*} (E : Finset ι) (arc : ι → PlanarCurve) : Prop :=
  IsArcArrangement E arc ∧
  ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    ({(arc e₁).gamma 0, (arc e₁).gamma 1} : Finset ℂ) ≠ {(arc e₂).gamma 0, (arc e₂).gamma 1}

theorem isSimpleArcArrangement_iff {ι : Type*} {E : Finset ι} {arc : ι → PlanarCurve} :
    IsSimpleArcArrangement E arc ↔
      IsArcArrangement E arc ∧
      ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
        ({(arc e₁).gamma 0, (arc e₁).gamma 1} : Finset ℂ) ≠ {(arc e₂).gamma 0, (arc e₂).gamma 1} :=
  Iff.rfl

/-- Paired directed graph associated with a finite arc arrangement with endpoints in `V`. -/
private def arcPairedDigraph {ι : Type*} (V : Finset ℂ) (E : Finset ι) (arc : ι → PlanarCurve)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V) :
    PairedDigraph ↥V (↥E × Bool) where
  src p := if p.2 then ⟨(arc p.1.1).gamma 0, (hend p.1.1 p.1.2).1⟩
           else ⟨(arc p.1.1).gamma 1, (hend p.1.1 p.1.2).2⟩
  dst p := if p.2 then ⟨(arc p.1.1).gamma 1, (hend p.1.1 p.1.2).2⟩
           else ⟨(arc p.1.1).gamma 0, (hend p.1.1 p.1.2).1⟩
  rev :=
    { toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨e, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨e, b⟩ ↦ by cases b <;> rfl }
  rev_rev := fun ⟨e, b⟩ ↦ by cases b <;> rfl
  rev_ne := fun ⟨e, b⟩ ↦ by cases b <;> simp
  src_rev := fun ⟨e, b⟩ ↦ by cases b <;> rfl
  dst_rev := fun ⟨e, b⟩ ↦ by cases b <;> rfl

/-- Oriented `PlanarCurve` corresponding to a directed edge `(e, b)` of `arcPairedDigraph`. -/
private def dirArc {ι : Type*} {E : Finset ι} (arc : ι → PlanarCurve) (p : ↥E × Bool) :
    PlanarCurve :=
  if p.2 then arc p.1.1 else (arc p.1.1).reverse

private theorem dirArc_gamma_zero {ι : Type*} {V : Finset ℂ} {E : Finset ι}
    {arc : ι → PlanarCurve} {hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V}
    (p : ↥E × Bool) :
    (dirArc arc p).gamma 0 = ((arcPairedDigraph V E arc hend).src p).1 := by
  cases hb : p.2 <;> simp [dirArc, arcPairedDigraph, hb]

private theorem dirArc_gamma_one {ι : Type*} {V : Finset ℂ} {E : Finset ι}
    {arc : ι → PlanarCurve} {hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V}
    (p : ↥E × Bool) :
    (dirArc arc p).gamma 1 = ((arcPairedDigraph V E arc hend).dst p).1 := by
  cases hb : p.2 <;> simp [dirArc, arcPairedDigraph, hb]

private theorem dirArc_toSet {ι : Type*} {E : Finset ι} (arc : ι → PlanarCurve) (p : ↥E × Bool) :
    (dirArc arc p).toSet = (arc p.1.1).toSet := by
  cases hb : p.2 <;> simp [dirArc, hb]

private theorem walk_chain_and_ends {V E : Type*} {G : PairedDigraph V E} {u v : V}
    {es : List E} (hw : G.IsDirectedWalk u v es) :
    (∀ i (hi : i + 1 < es.length), G.dst (es[i]'(by omega)) = G.src (es[i + 1]'hi)) ∧
    (∀ h0 : 0 < es.length, G.src (es[0]'h0) = u) ∧
    (∀ hl : es.length - 1 < es.length, G.dst (es[es.length - 1]'hl) = v) := by
  induction hw with
  | nil _ => exact ⟨fun _ hi ↦ by simp at hi, fun h0 ↦ by simp at h0, fun hl ↦ by simp at hl⟩
  | @cons u v e rest hs hrest ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        cases hrest with
        | nil _ => simp at hi
        | cons hs' _ => simpa using hs'.symm
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact ih.1 i' (by simpa using hi)
    · intro _; simpa using hs
    · intro hl
      cases rest with
      | nil =>
        cases hrest
        simp
      | cons e' rest' =>
        have hlen : (e :: e' :: rest').length - 1 = (e' :: rest').length - 1 + 1 := by simp
        simp only [hlen, List.getElem_cons_succ]
        exact ih.2.2 (by simp)

/-- For any real vertex-balanced circulation `c : ↥E → ℝ` on an arc arrangement, the real winding
combination `z ↦ ∑ e, c e * Re(windingNumber (arc e) z)` is constant on every connected component
of `Kᶜ` and vanishes on the outer face of `K`. -/
private theorem real_circ_winding_const_and_outer_zero {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V)
    (c : ↥E → ℝ)
    (hdiv : ∀ u : ↥V, ∑ e : ↥E,
      ((if (arc e.1).gamma 0 = u.1 then c e else 0) -
       (if (arc e.1).gamma 1 = u.1 then c e else 0)) = 0) :
    let K := unionObjects (fun e ↦ (arc e).toSet) E
    have hK_comp : IsCompact K := isCompact_unionObjects fun e _ ↦ (arc e).isCompact_toSet
    (∀ z₁ z₂ : ℂ, z₁ ∈ Kᶜ → z₂ ∈ connectedComponentIn Kᶜ z₁ →
      ∑ e : ↥E, c e * (windingNumber (arc e.1).gamma 0 1 z₁).re =
        ∑ e : ↥E, c e * (windingNumber (arc e.1).gamma 0 1 z₂).re) ∧
    (∀ z : ℂ, z ∈ faceSet (outerFace K hK_comp) →
      ∑ e : ↥E, c e * (windingNumber (arc e.1).gamma 0 1 z).re = 0) := by
  classical
  intro K hK_comp
  let D := arcPairedDigraph V E arc hend
  let x : ↥E × Bool → ℝ := fun p ↦ if p.2 then max (c p.1) 0 else max (-c p.1) 0
  have hx_diff : ∀ e : ↥E, x (e, true) - x (e, false) = c e := fun e ↦ by
    dsimp only [x]; simp only [↓reduceIte, Bool.false_eq_true]
    rcases le_total 0 (c e) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hx_circ : D.IsCirculation x := by
    rw [PairedDigraph.isCirculation_iff]
    refine ⟨fun p ↦ by dsimp only [x]; split_ifs <;> exact le_max_right _ _, fun u ↦ ?_⟩
    rw [D.div_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
    have hterm : ∀ e : ↥E, ∑ b : Bool, D.divVec u (e, b) * x (e, b) =
        (if (arc e.1).gamma 0 = u.1 then c e else 0) -
        (if (arc e.1).gamma 1 = u.1 then c e else 0) := fun e ↦ by
      rw [Fintype.sum_bool]
      have hsrcT : D.src (e, true) = u ↔ (arc e.1).gamma 0 = u.1 := Subtype.ext_iff
      have hdstT : D.dst (e, true) = u ↔ (arc e.1).gamma 1 = u.1 := Subtype.ext_iff
      have hsrcF : D.src (e, false) = u ↔ (arc e.1).gamma 1 = u.1 := Subtype.ext_iff
      have hdstF : D.dst (e, false) = u ↔ (arc e.1).gamma 0 = u.1 := Subtype.ext_iff
      simp only [PairedDigraph.divVec_apply, hsrcT, hdstT, hsrcF, hdstF]
      have hd := hx_diff e
      split_ifs <;> linarith
    simp_rw [hterm]
    exact hdiv u
  obtain ⟨decomp, -, -, -, -, hlin⟩ := D.exists_flowDecompose hx_circ
  have hsum_decomp : ∀ z : ℂ, z ∈ Kᶜ →
      ∑ e : ↥E, c e * (windingNumber (arc e.1).gamma 0 1 z).re =
        (decomp.map fun q ↦ q.2 *
          (windingNumber (concatCurve (q.1.edges.map (dirArc arc)))
            0 ((q.1.edges.map (dirArc arc)).length : ℝ) z).re).sum := by
    intro z hz
    let f : ↥E × Bool → ℝ := fun p ↦
      (if p.2 then 1 else -1) * (windingNumber (arc p.1.1).gamma 0 1 z).re
    have hlhs : ∑ p : ↥E × Bool, f p * x p =
        ∑ e : ↥E, c e * (windingNumber (arc e.1).gamma 0 1 z).re := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Fintype.sum_bool]
      dsimp only [f]
      have hd := hx_diff e
      simp only [↓reduceIte, Bool.false_eq_true]
      linear_combination (windingNumber (arc e.1).gamma 0 1 z).re * hd
    rw [← hlhs, ← hlin f]
    congr 1
    refine List.map_congr_left fun q _ ↦ ?_
    congr 1
    have hwe := walk_chain_and_ends q.1.isWalk
    have hch : IsCurveChain (q.1.edges.map (dirArc arc)) := by
      rw [isCurveChain_iff]
      intro i hi
      simp only [List.getElem_map, dirArc_gamma_one (hend := hend),
        dirArc_gamma_zero (hend := hend)]
      exact congrArg Subtype.val (hwe.1 i (by simpa using hi))
    have havoid : ∀ g ∈ q.1.edges.map (dirArc arc), z ∉ g.toSet := by
      intro g hg
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      rw [dirArc_toSet]
      exact fun hm ↦ hz (mem_unionObjects_iff.mpr ⟨p.1.1, p.1.2, hm⟩)
    rw [windingNumber_concatCurve hch havoid, List.map_map]
    have hre_sum : ∀ L : List ℂ, L.sum.re = (L.map Complex.re).sum := fun L ↦ by
      induction L with
      | nil => simp
      | cons a t ih => simp [ih]
    rw [hre_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    dsimp only [Function.comp_def, f, dirArc]
    have hz_not : z ∉ (arc p.1.1).toSet := fun hm ↦ hz (mem_unionObjects_iff.mpr ⟨p.1.1, p.1.2, hm⟩)
    cases hb : p.2
    · simp only [Bool.false_eq_true, ↓reduceIte, PlanarCurve.windingNumber_reverse _ hz_not,
        Complex.neg_re]; ring
    · simp only [↓reduceIte, one_mul]
  have hcycle_props : ∀ C : D.DirectedCycle,
      let L := C.edges.map (dirArc arc)
      IsCurveChain L ∧ L ≠ [] ∧
      concatCurve L 0 = concatCurve L (L.length : ℝ) ∧
      concatCurve L '' uIcc 0 (L.length : ℝ) ⊆ K := by
    intro C L
    have hwe := walk_chain_and_ends C.isWalk
    have hch : IsCurveChain L := by
      rw [isCurveChain_iff]
      intro i hi
      simp only [L, List.getElem_map, dirArc_gamma_one (hend := hend),
        dirArc_gamma_zero (hend := hend)]
      exact congrArg Subtype.val (hwe.1 i (by simpa [L] using hi))
    have hne : L ≠ [] := mt List.map_eq_nil_iff.mp C.nonempty
    have hpos : 0 < C.edges.length := List.length_pos_of_ne_nil C.nonempty
    have hcl : concatCurve L 0 = concatCurve L (L.length : ℝ) := by
      rw [concatCurve_zero hne, concatCurve_length hch hne]
      simp only [L, List.length_map, List.getElem_map, dirArc_gamma_zero (hend := hend),
        dirArc_gamma_one (hend := hend)]
      rw [hwe.2.1 hpos, hwe.2.2 (by omega)]
    have hsub : concatCurve L '' uIcc 0 (L.length : ℝ) ⊆ K := by
      rw [image_concatCurve hch hne]
      intro w hw
      obtain ⟨_, ⟨g, rfl⟩, _, ⟨hg, rfl⟩, hwg⟩ := hw
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hg
      rw [dirArc_toSet] at hwg
      exact mem_unionObjects_iff.mpr ⟨p.1.1, p.1.2, hwg⟩
    exact ⟨hch, hne, hcl, hsub⟩
  constructor
  · intro z₁ z₂ hz₁ hconn
    have hz₂ : z₂ ∈ Kᶜ := connectedComponentIn_subset Kᶜ z₁ hconn
    rw [hsum_decomp z₁ hz₁, hsum_decomp z₂ hz₂]
    congr 1
    refine List.map_congr_left fun q _ ↦ ?_
    congr 2
    obtain ⟨hch, -, hcl, hsub⟩ := hcycle_props q.1
    have hconn' : z₂ ∈ connectedComponentIn
        (concatCurve (q.1.edges.map (dirArc arc)) ''
          uIcc 0 ((q.1.edges.map (dirArc arc)).length : ℝ))ᶜ z₁ :=
      connectedComponentIn_mono z₁ (Set.compl_subset_compl.mpr hsub) hconn
    exact ((ac_concatCurve hch).windingNumber_eq_of_mem_connectedComponentIn hcl hconn').symm
  · intro z hz
    have hzK : z ∈ Kᶜ := faceSet_subset_compl _ hz
    have hz_not_hull : z ∉ filledHull K := by
      rwa [faceSet_outerFace K hK_comp] at hz
    rw [hsum_decomp z hzK]
    refine List.sum_eq_zero fun r hr ↦ ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hch, -, hcl, hsub⟩ := hcycle_props q.1
    have hz_not_c : z ∉ filledHull (concatCurve (q.1.edges.map (dirArc arc)) ''
        uIcc 0 ((q.1.edges.map (dirArc arc)).length : ℝ)) :=
      fun hm ↦ hz_not_hull (filledHull_mono hsub hm)
    rw [(ac_concatCurve hch).windingNumber_eq_zero_of_notMem_filledHull hcl hz_not_c,
      Complex.zero_re, mul_zero]

/-- **Euler's inequality for planar arc arrangements**:
for any nonempty finite vertex set `V` and topological arc arrangement `E` with endpoints in `V`,
`E.card + 2 ≤ V.card + Nat.card (ConnectedComponents ↥Kᶜ)`. -/
theorem euler_inequality_planar_arrangement {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (hV : V.Nonempty) (harr : IsArcArrangement E arc)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V) :
    let K := unionObjects (fun e ↦ (arc e).toSet) E
    E.card + 2 ≤ V.card + Nat.card (ConnectedComponents ↥Kᶜ) := by
  classical
  intro K
  have hK_comp : IsCompact K := isCompact_unionObjects fun e _ ↦ (arc e).isCompact_toSet
  obtain ⟨hfinF, leftF, rightF, hreg, -⟩ := exists_curveArrangement_faces E arc harr
  let F := ConnectedComponents ↥Kᶜ
  have : Fintype F := Fintype.ofFinite F
  let F_out : F := outerFace K hK_comp
  have hcardF_eq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  -- Boundary map `∂ : (↥E → ℝ) →ₗ[ℝ] (↥V → ℝ)`.
  let bdy : (↥E → ℝ) →ₗ[ℝ] (↥V → ℝ) :=
    { toFun := fun c u ↦ ∑ e : ↥E,
        ((if (arc e.1).gamma 0 = u.1 then c e else 0) -
         (if (arc e.1).gamma 1 = u.1 then c e else 0))
      map_add' := fun c₁ c₂ ↦ by
        ext u; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
      map_smul' := fun r c ↦ by
        ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring }
  -- Augmentation functional `aug : (↥V → ℝ) →ₗ[ℝ] ℝ`, `y ↦ ∑ u, y u`.
  let aug : (↥V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ u : ↥V, y u
      map_add' := fun y₁ y₂ ↦ Finset.sum_add_distrib
      map_smul' := fun r y ↦ by simp [Finset.mul_sum] }
  have hrange_le : LinearMap.range bdy ≤ LinearMap.ker aug := by
    rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ u : ↥V, ∑ e : ↥E,
      ((if (arc e.1).gamma 0 = u.1 then c e else 0) -
       (if (arc e.1).gamma 1 = u.1 then c e else 0)) = 0
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    have h0 : ∑ u : ↥V, (if (arc e.1).gamma 0 = u.1 then c e else 0) = c e := by
      let u₀ : ↥V := ⟨(arc e.1).gamma 0, (hend e.1 e.2).1⟩
      rw [Finset.sum_eq_single u₀]
      · simp [u₀]
      · intro u _ hne
        have hne' : (arc e.1).gamma 0 ≠ u.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hne']
      · intro hn; exact absurd (Finset.mem_univ u₀) hn
    have h1 : ∑ u : ↥V, (if (arc e.1).gamma 1 = u.1 then c e else 0) = c e := by
      let u₁ : ↥V := ⟨(arc e.1).gamma 1, (hend e.1 e.2).2⟩
      rw [Finset.sum_eq_single u₁]
      · simp [u₁]
      · intro u _ hne
        have hne' : (arc e.1).gamma 1 ≠ u.1 := fun h ↦ hne (Subtype.ext h.symm)
        simp [hne']
      · intro hn; exact absurd (Finset.mem_univ u₁) hn
    rw [h0, h1, sub_self]
  have haug_surj : LinearMap.range aug = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    obtain ⟨v₀, hv₀⟩ := hV
    let u₀ : ↥V := ⟨v₀, hv₀⟩
    refine ⟨fun u ↦ if u = u₀ then r else 0, ?_⟩
    change ∑ u : ↥V, (if u = u₀ then r else 0) = r
    simp
  have hrank_bdy : Module.finrank ℝ (LinearMap.range bdy) ≤ V.card - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker aug
    rw [haug_surj, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_coe] at hrk
    have hmono := Submodule.finrank_mono hrange_le
    omega
  -- Winding map `Ψ : LinearMap.ker bdy →ₗ[ℝ] ({f : F // f ≠ F_out} → ℝ)`.
  let rep : F → ℂ := fun f ↦ (Quotient.out f).1
  have hrep_mem : ∀ f : F, rep f ∈ faceSet f := fun f ↦
    mem_faceSet_iff.mpr ⟨(Quotient.out f).2, Quotient.out_eq f⟩
  let Ψ : LinearMap.ker bdy →ₗ[ℝ] ({f : F // f ≠ F_out} → ℝ) :=
    { toFun := fun c f ↦ ∑ e : ↥E, c.1 e * (windingNumber (arc e.1).gamma 0 1 (rep f.1)).re
      map_add' := fun c₁ c₂ ↦ by
        ext f; simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext f; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc_div : ∀ u : ↥V, ∑ e : ↥E,
        ((if (arc e.1).gamma 0 = u.1 then c.1 e else 0) -
         (if (arc e.1).gamma 1 = u.1 then c.1 e else 0)) = 0 := fun u ↦ by
      have h := congrFun (LinearMap.mem_ker.mp c.2) u
      simpa [bdy] using h
    obtain ⟨hconst, houter⟩ := real_circ_winding_const_and_outer_zero V E arc hend c.1 hc_div
    have hzero_all : ∀ z : ℂ, z ∈ Kᶜ →
        ∑ e : ↥E, c.1 e * (windingNumber (arc e.1).gamma 0 1 z).re = 0 := by
      intro z hz
      set f : F := ConnectedComponents.mk ⟨z, hz⟩
      have hz_conn : z ∈ connectedComponentIn Kᶜ (rep f) := by
        have hmk : ConnectedComponents.mk (⟨rep f, faceSet_subset_compl f (hrep_mem f)⟩ : ↥Kᶜ) =
            ConnectedComponents.mk ⟨z, hz⟩ := (mem_faceSet_iff.mp (hrep_mem f)).2
        exact ConnectedComponents.mk_eq_mk_iff_mem_connectedComponentIn.mp hmk.symm
      rw [← hconst (rep f) z (faceSet_subset_compl f (hrep_mem f)) hz_conn]
      by_cases hf : f = F_out
      · rw [hf]; exact houter (rep F_out) (hrep_mem F_out)
      · exact congrFun hc ⟨f, hf⟩
    ext e₀
    obtain ⟨t₀, ht₀, v, hv, hd⟩ := (arc e₀.1).exists_regular_pt
    have hev_sides := hreg e₀.1 e₀.2 t₀ ht₀ v hv hd
    let zL : ℝ → ℂ := fun h ↦ (arc e₀.1).gamma t₀ + h • (Complex.I * v)
    let zR : ℝ → ℂ := fun h ↦ (arc e₀.1).gamma t₀ - h • (Complex.I * v)
    have hdiff_zero : ∀ᶠ h : ℝ in 𝓝[>] 0,
        ∑ e : ↥E, c.1 e *
          ((windingNumber (arc e.1).gamma 0 1 (zL h)).re -
           (windingNumber (arc e.1).gamma 0 1 (zR h)).re) = 0 := by
      filter_upwards [hev_sides] with h ⟨hL, hR⟩
      have h1 := hzero_all (zL h) (faceSet_subset_compl _ hL)
      have h2 := hzero_all (zR h) (faceSet_subset_compl _ hR)
      calc ∑ e : ↥E, c.1 e *
            ((windingNumber (arc e.1).gamma 0 1 (zL h)).re -
             (windingNumber (arc e.1).gamma 0 1 (zR h)).re)
          = (∑ e : ↥E, c.1 e * (windingNumber (arc e.1).gamma 0 1 (zL h)).re) -
            (∑ e : ↥E, c.1 e * (windingNumber (arc e.1).gamma 0 1 (zR h)).re) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = 0 - 0 := by rw [h1, h2]
        _ = 0 := sub_self 0
    have htend_sum : ∀ (S : Finset ↥E) (F' : ↥E → ℝ → ℝ) (L' : ↥E → ℝ),
        (∀ e ∈ S, Tendsto (F' e) (𝓝[>] 0) (𝓝 (L' e))) →
        Tendsto (fun h ↦ ∑ e ∈ S, F' e h) (𝓝[>] 0) (𝓝 (∑ e ∈ S, L' e)) := by
      intro S F' L' hF'
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 := hF' a (Finset.mem_insert_self _ _)
        have h2 := ih fun e he ↦ hF' e (Finset.mem_insert_of_mem he)
        simpa [Finset.sum_insert ha] using h1.add h2
    have htend : Tendsto (fun h : ℝ ↦ ∑ e : ↥E, c.1 e *
        ((windingNumber (arc e.1).gamma 0 1 (zL h)).re -
         (windingNumber (arc e.1).gamma 0 1 (zR h)).re))
        (𝓝[>] 0) (𝓝 (∑ e : ↥E, if e = e₀ then c.1 e₀ else 0)) := by
      refine htend_sum Finset.univ _ _ fun e _ ↦ ?_
      by_cases he : e = e₀
      · subst he
        simp only [↓reduceIte]
        have huniq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            (arc e.1).gamma t = (arc e.1).gamma t₀ → t = t₀ :=
          fun t ht h ↦ (arc e.1).inj ht ⟨ht₀.1.le, ht₀.2.le⟩ h
        have hj := ((arc e.1).ac.tendsto_windingNumber_add_I_mul_sub zero_lt_one ht₀ hd hv huniq).2
        have hre : Tendsto (fun h : ℝ ↦
            (windingNumber (arc e.1).gamma 0 1 (zL h)).re -
            (windingNumber (arc e.1).gamma 0 1 (zR h)).re) (𝓝[>] 0) (𝓝 1) := by
          simpa [zL, zR, Function.comp_def, Complex.sub_re] using
            (Complex.continuous_re.tendsto 1).comp hj
        simpa using hre.const_mul (c.1 e)
      · simp only [he, ↓reduceIte]
        have hnot : (arc e₀.1).gamma t₀ ∉ (arc e.1).gamma '' uIcc 0 1 := by
          rw [Set.uIcc_of_le (zero_le_one' ℝ), ← PlanarCurve.toSet_eq]
          exact Set.disjoint_left.mp
            ((isArcArrangement_iff.mp harr) e₀.1 e₀.2 e.1 e.2 (fun h ↦ he (Subtype.ext h.symm)))
            ((arc e₀.1).mem_openInterior ht₀)
        have hc0 := ((arc e.1).ac.tendsto_windingNumber_add_smul_sub hnot (Complex.I * v)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
        have hre : Tendsto (fun h : ℝ ↦
            (windingNumber (arc e.1).gamma 0 1 (zL h)).re -
            (windingNumber (arc e.1).gamma 0 1 (zR h)).re) (𝓝[>] 0) (𝓝 0) := by
          simpa [zL, zR, Function.comp_def, Complex.sub_re] using
            (Complex.continuous_re.tendsto 0).comp hc0
        simpa using hre.const_mul (c.1 e)
    have htend0 : Tendsto (fun h : ℝ ↦ ∑ e : ↥E, c.1 e *
        ((windingNumber (arc e.1).gamma 0 1 (zL h)).re -
         (windingNumber (arc e.1).gamma 0 1 (zR h)).re)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hdiff_zero.mono fun _ h ↦ h.symm)
    have huniq_lim := tendsto_nhds_unique htend htend0
    simpa using huniq_lim
  have hker_le : Module.finrank ℝ (LinearMap.ker bdy) ≤ Fintype.card F - 1 := by
    have hinj_le := LinearMap.finrank_le_finrank_of_injective hΨ_inj
    rw [Module.finrank_pi] at hinj_le
    have hcard_sub : Fintype.card {f : F // f ≠ F_out} = Fintype.card F - 1 := by
      have h1 : Fintype.card {f : F // f ≠ F_out} = (Finset.univ.erase F_out).card := by
        rw [Fintype.card_subtype]
        congr 1; ext f; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ F_out), Finset.card_univ]
    omega
  have hrn := LinearMap.finrank_range_add_finrank_ker bdy
  rw [Module.finrank_pi, Fintype.card_coe] at hrn
  have hV_pos : 1 ≤ V.card := Finset.card_pos.mpr hV
  have hF_pos : 1 ≤ Fintype.card F := Fintype.card_pos_iff.mpr ⟨F_out⟩
  rw [hcardF_eq]
  omega

/-- Common face-girth lower bound: if every simple cycle in a simple arc arrangement has length at
least `g` (e.g. `g = 3` in general, `g = 4` when bipartite), and `Kᶜ` has at least two faces, then
`g * Nat.card (ConnectedComponents ↥Kᶜ) ≤ 2 * E.card`. -/
private theorem girth_mul_faces_le_two_mul_edges {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (harr : IsArcArrangement E arc)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V)
    {g : ℕ}
    (hgirth : ∀ C : (arcPairedDigraph V E arc hend).DirectedCycle,
      (C.edges.map fun p ↦ p.1.1).Nodup → g ≤ C.edges.length) :
    let K := unionObjects (fun e ↦ (arc e).toSet) E
    2 ≤ Nat.card (ConnectedComponents ↥Kᶜ) →
      g * Nat.card (ConnectedComponents ↥Kᶜ) ≤ 2 * E.card := by
  classical
  intro K hF2
  have hK_comp : IsCompact K := isCompact_unionObjects fun e _ ↦ (arc e).isCompact_toSet
  obtain ⟨hfinF, leftF, rightF, -, hcirc⟩ := exists_curveArrangement_faces E arc harr
  let F := ConnectedComponents ↥Kᶜ
  have : Fintype F := Fintype.ofFinite F
  let F_out : F := outerFace K hK_comp
  have hcardF_eq : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  rw [hcardF_eq] at hF2 ⊢
  let D := arcPairedDigraph V E arc hend
  let inc (f : F) : Finset ι := E.filter fun e ↦ leftF e ≠ rightF e ∧ (leftF e = f ∨ rightF e = f)
  have hface_lb : ∀ f : F, g ≤ (inc f).card := by
    intro f
    let χ : F → ℤ :=
      if f = F_out then (fun h ↦ if h = F_out then 0 else 1)
      else (fun h ↦ if h = f then 1 else 0)
    have hχ_out : χ F_out = 0 := by
      dsimp only [χ]
      by_cases hf : f = F_out
      · simp [hf]
      · simp [hf, Ne.symm hf]
    obtain ⟨hdiv, hwind⟩ := hcirc χ hχ_out
    let c : ι → ℤ := fun e ↦ χ (leftF e) - χ (rightF e)
    have hc_vals : ∀ e : ι, c e = 0 ∨ c e = 1 ∨ c e = -1 := fun e ↦ by
      dsimp only [c, χ]
      by_cases hf : f = F_out <;> simp only [hf, ↓reduceIte] <;> split_ifs <;> omega
    have hc_supp : ∀ e ∈ E, c e ≠ 0 → e ∈ inc f := fun e he hne ↦ by
      refine Finset.mem_filter.mpr ⟨he, ?_, ?_⟩
      · intro heq; exact hne (by dsimp only [c]; rw [heq, sub_self])
      · dsimp only [c, χ] at hne
        by_cases hf : f = F_out
        · subst hf; simp only [↓reduceIte] at hne
          by_cases hL : leftF e = F_out <;> by_cases hR : rightF e = F_out <;> simp_all
        · simp only [hf, ↓reduceIte] at hne
          by_cases hL : leftF e = f <;> by_cases hR : rightF e = f <;> simp_all
    have hex_nz : ∃ e ∈ E, c e ≠ 0 := by
      have hex_g : ∃ h : F, χ h = 1 := by
        by_cases hf : f = F_out
        · subst hf
          have hne_sub : ∃ h : F, h ≠ F_out := by
            by_contra hall; push Not at hall
            have : Fintype.card F ≤ 1 := by
              have : (Finset.univ : Finset F) ⊆ {F_out} := fun x _ ↦
                Finset.mem_singleton.mpr (hall x)
              exact (Finset.card_le_card this).trans (by simp)
            omega
          obtain ⟨h, hh⟩ := hne_sub
          exact ⟨h, by simp [χ, hh]⟩
        · exact ⟨f, by simp [χ, hf]⟩
      obtain ⟨h, hh⟩ := hex_g
      obtain ⟨⟨z, hz⟩, hmk⟩ := Quotient.exists_rep h
      have hmk' : ConnectedComponents.mk (⟨z, hz⟩ : ↥Kᶜ) = h := hmk
      have hw := hwind z hz
      rw [hmk', hh] at hw
      by_contra hall; push Not at hall
      have h0 : ∑ e ∈ E, (c e : ℂ) * windingNumber (arc e).gamma 0 1 z = 0 :=
        Finset.sum_eq_zero fun e he ↦ by rw [hall e he]; simp
      rw [h0] at hw; norm_num at hw
    let x : ↥E × Bool → ℝ := fun p ↦
      if p.2 then (if c p.1.1 = 1 then 1 else 0) else (if c p.1.1 = -1 then 1 else 0)
    have hx_diff : ∀ e : ↥E, x (e, true) - x (e, false) = (c e.1 : ℝ) := fun e ↦ by
      dsimp only [x]; simp only [↓reduceIte, Bool.false_eq_true]
      rcases hc_vals e.1 with h | h | h <;> simp [h]
    have hx_circ : D.IsCirculation x := by
      rw [PairedDigraph.isCirculation_iff]
      refine ⟨fun p ↦ by dsimp only [x]; split_ifs <;> norm_num, fun u ↦ ?_⟩
      rw [D.div_eq_dotProduct, dotProduct, Fintype.sum_prod_type]
      have hterm : ∀ e : ↥E, ∑ b : Bool, D.divVec u (e, b) * x (e, b) =
          ((if (arc e.1).gamma 0 = u.1 then c e.1 else 0) -
           (if (arc e.1).gamma 1 = u.1 then c e.1 else 0) : ℤ) := fun e ↦ by
        rw [Fintype.sum_bool]
        have hsrcT : D.src (e, true) = u ↔ (arc e.1).gamma 0 = u.1 := Subtype.ext_iff
        have hdstT : D.dst (e, true) = u ↔ (arc e.1).gamma 1 = u.1 := Subtype.ext_iff
        have hsrcF : D.src (e, false) = u ↔ (arc e.1).gamma 1 = u.1 := Subtype.ext_iff
        have hdstF : D.dst (e, false) = u ↔ (arc e.1).gamma 0 = u.1 := Subtype.ext_iff
        simp only [PairedDigraph.divVec_apply, hsrcT, hdstT, hsrcF, hdstF]
        have hd := hx_diff e
        push_cast
        split_ifs <;> linarith
      simp_rw [hterm]
      have hd_cast := congrArg (Int.cast (R := ℝ)) (hdiv u.1)
      rw [Int.cast_zero, Int.cast_sum] at hd_cast
      exact (Finset.sum_coe_sort E (fun e ↦
        (((if (arc e).gamma 0 = u.1 then c e else 0) -
          (if (arc e).gamma 1 = u.1 then c e else 0) : ℤ) : ℝ))).trans hd_cast
    obtain ⟨decomp, -, hpos, hpoint, -, -⟩ := D.exists_flowDecompose hx_circ
    obtain ⟨e₀, he₀, hc₀⟩ := hex_nz
    have hex_p : ∃ p : ↥E × Bool, 0 < x p := by
      rcases hc_vals e₀ with h0 | h1 | hn1
      · exact absurd h0 hc₀
      · exact ⟨(⟨e₀, he₀⟩, true), by simp [x, h1]⟩
      · exact ⟨(⟨e₀, he₀⟩, false), by simp [x, hn1]⟩
    obtain ⟨p₀, hp₀⟩ := hex_p
    have hdec_ne : decomp ≠ [] := by
      intro hnil
      have h1 := hpoint p₀
      rw [hnil] at h1; simp at h1; linarith
    obtain ⟨⟨C, w⟩, hmem_dec⟩ := List.exists_mem_of_ne_nil decomp hdec_ne
    have hw_pos : 0 < w := hpos (C, w) hmem_dec
    have hC_pos : ∀ p ∈ C.edges, 0 < x p := by
      intro p hp
      have h1 := hpoint p
      have hle : w * (if p ∈ C.edges then (1 : ℝ) else 0) ≤
          (decomp.map fun q ↦ q.2 * (if p ∈ q.1.edges then 1 else 0)).sum :=
        List.single_le_sum
          (fun r hr ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            exact mul_nonneg (hpos q hq).le (by split_ifs <;> norm_num))
          _ (List.mem_map.mpr ⟨(C, w), hmem_dec, rfl⟩)
      simp only [hp, ↓reduceIte, mul_one] at hle
      rw [h1]
      have hle' : w ≤ (decomp.map fun q ↦ q.2 * (if p ∈ q.1.edges then 1 else 0)).sum := hle
      exact lt_of_lt_of_le hw_pos (by convert hle')
    have hC_nodup_e : (C.edges.map fun p ↦ p.1.1).Nodup := by
      rw [List.nodup_map_iff_inj_on C.nodup]
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 := hC_pos p₁ hp₁
      have h2 := hC_pos p₂ hp₂
      have hsub : p₁.1 = p₂.1 := Subtype.ext heq
      have hb : p₁.2 = p₂.2 := by
        dsimp only [x] at h1 h2
        rw [heq] at h1
        cases hb₁ : p₁.2 <;> cases hb₂ : p₂.2 <;> simp [hb₁, hb₂] at h1 h2
        · rfl
        · exfalso
          by_cases hc1 : c p₂.1.1 = -1
          · simp [hc1] at h2
          · simp [hc1] at h1
        · exfalso
          by_cases hc1 : c p₂.1.1 = 1
          · simp [hc1] at h2
          · simp [hc1] at h1
        · rfl
      exact Prod.ext hsub hb
    have hC_sub_inc : (C.edges.map fun p ↦ p.1.1).toFinset ⊆ inc f := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have hxp := hC_pos p hp
      refine hc_supp p.1.1 p.1.2 fun h0 ↦ ?_
      dsimp only [x] at hxp
      cases hb : p.2 <;> simp [hb, h0] at hxp
    calc g ≤ C.edges.length := hgirth C hC_nodup_e
      _ = (C.edges.map fun p ↦ p.1.1).length := by simp
      _ = (C.edges.map fun p ↦ p.1.1).toFinset.card :=
          (List.toFinset_card_of_nodup hC_nodup_e).symm
      _ ≤ (inc f).card := Finset.card_le_card hC_sub_inc
  have hsum_inc : ∑ f : F, (inc f).card ≤ 2 * E.card := by
    have hrw : ∀ f : F, (inc f).card =
        ∑ e ∈ E, if leftF e ≠ rightF e ∧ (leftF e = f ∨ rightF e = f) then 1 else 0 := fun f ↦ by
      simp only [inc, Finset.card_filter]
    simp_rw [hrw]
    rw [Finset.sum_comm]
    calc ∑ e ∈ E, ∑ f : F, (if leftF e ≠ rightF e ∧ (leftF e = f ∨ rightF e = f) then 1 else 0)
        ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ ↦ by
          by_cases hne : leftF e ≠ rightF e
          · have hfilt : (∑ f : F, if leftF e ≠ rightF e ∧
            (leftF e = f ∨ rightF e = f) then 1 else 0) =
                (Finset.univ.filter fun f : F ↦ leftF e = f ∨ rightF e = f).card := by
              rw [Finset.card_filter]
              exact Finset.sum_congr rfl fun f _ ↦ by simp [hne]
            rw [hfilt]
            have hsub : (Finset.univ.filter fun f : F ↦ leftF e = f ∨ rightF e = f) ⊆
                {leftF e, rightF e} := by
              intro f hf
              rcases (Finset.mem_filter.mp hf).2 with h | h <;> simp [h]
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · simp only [hne, false_and, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
      _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_lb : g * Fintype.card F ≤ ∑ f : F, (inc f).card := by
    calc g * Fintype.card F = ∑ _f : F, g := by simp [mul_comm]
      _ ≤ ∑ f : F, (inc f).card := Finset.sum_le_sum fun f _ ↦ hface_lb f
  exact hsum_lb.trans hsum_inc

/-- Every directed cycle in a simple arc arrangement with distinct underlying edges has length at
least `3`. -/
private theorem simple_cycle_length_ge_three {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (hsimp : IsSimpleArcArrangement E arc)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V)
    (C : (arcPairedDigraph V E arc hend).DirectedCycle)
    (hnd : (C.edges.map fun p ↦ p.1.1).Nodup) :
    3 ≤ C.edges.length := by
  have hwe := walk_chain_and_ends C.isWalk
  cases hce : C.edges with
  | nil => exact absurd hce C.nonempty
  | cons p₁ rest =>
    cases rest with
    | nil =>
      exfalso
      have h0 := hwe.2.1 (by simp [hce])
      have h1 := hwe.2.2 (by simp [hce])
      simp only [hce, List.length_cons, List.length_nil, Nat.sub_self,
        List.getElem_cons_zero] at h0 h1
      have heq : (dirArc arc p₁).gamma 0 = (dirArc arc p₁).gamma 1 := by
        rw [dirArc_gamma_zero (hend := hend), dirArc_gamma_one (hend := hend), h0, h1]
      exact (dirArc arc p₁).start_ne_end heq
    | cons p₂ rest' =>
      cases rest' with
      | nil =>
        exfalso
        have hlink := hwe.1 0 (by simp [hce])
        have h0 := hwe.2.1 (by simp [hce])
        have h1 := hwe.2.2 (by simp [hce])
        simp only [hce, List.length_cons, List.length_nil, List.getElem_cons_zero,
          List.getElem_cons_succ] at hlink h0 h1
        have hne : p₁.1.1 ≠ p₂.1.1 := by
          rw [hce] at hnd; simpa using hnd
        have hpair : ({(arc p₁.1.1).gamma 0, (arc p₁.1.1).gamma 1} : Finset ℂ) =
            {(arc p₂.1.1).gamma 0, (arc p₂.1.1).gamma 1} := by
          have ha : ((arcPairedDigraph V E arc hend).dst p₁).1 =
              ((arcPairedDigraph V E arc hend).src p₂).1 := congrArg Subtype.val hlink
          have hb : ((arcPairedDigraph V E arc hend).src p₁).1 =
              ((arcPairedDigraph V E arc hend).dst p₂).1 := congrArg Subtype.val (h0.trans h1.symm)
          cases hb1 : p₁.2 <;> cases hb2 : p₂.2 <;>
            simp only [arcPairedDigraph, hb1, hb2, ↓reduceIte, Bool.false_eq_true] at ha hb
          · rw [ha, hb, Finset.pair_comm]
          · rw [ha, hb]
          · rw [ha, hb]
          · rw [ha, hb, Finset.pair_comm]
        exact hsimp.2 p₁.1.1 p₁.1.2 p₂.1.1 p₂.1.2 hne hpair
      | cons _ _ => simp

/-- **Planar simple graph edge bound**: for any simple planar arc arrangement on `V` with
`3 ≤ V.card`, `E.card ≤ 3 * V.card - 6`. -/
theorem card_edges_le_three_mul_sub_six {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (hV3 : 3 ≤ V.card) (hsimp : IsSimpleArcArrangement E arc)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V) :
    E.card ≤ 3 * V.card - 6 := by
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have heuler := euler_inequality_planar_arrangement V E arc hVne hsimp.1 hend
  set K := unionObjects (fun e ↦ (arc e).toSet) E
  by_cases hF2 : 2 ≤ Nat.card (ConnectedComponents ↥Kᶜ)
  · have hg := girth_mul_faces_le_two_mul_edges V E arc hsimp.1 hend
      (simple_cycle_length_ge_three V E arc hsimp hend) hF2
    dsimp only [K] at heuler hg hF2
    omega
  · dsimp only [K] at heuler hF2
    omega

/-- **Planar bipartite simple graph edge bound**: for any bipartite simple planar arc arrangement
on `V` with `3 ≤ V.card`, `E.card ≤ 2 * V.card - 4`. -/
theorem card_edges_le_two_mul_sub_four_of_bipartite {ι : Type*} (V : Finset ℂ) (E : Finset ι)
    (arc : ι → PlanarCurve) (hV3 : 3 ≤ V.card) (hsimp : IsSimpleArcArrangement E arc)
    (hend : ∀ e ∈ E, (arc e).gamma 0 ∈ V ∧ (arc e).gamma 1 ∈ V)
    (col : ℂ → Bool) (hbip : ∀ e ∈ E, col ((arc e).gamma 0) ≠ col ((arc e).gamma 1)) :
    E.card ≤ 2 * V.card - 4 := by
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have heuler := euler_inequality_planar_arrangement V E arc hVne hsimp.1 hend
  set K := unionObjects (fun e ↦ (arc e).toSet) E
  by_cases hF2 : 2 ≤ Nat.card (ConnectedComponents ↥Kᶜ)
  · have hg : 4 * Nat.card (ConnectedComponents ↥Kᶜ) ≤ 2 * E.card := by
      refine girth_mul_faces_le_two_mul_edges V E arc hsimp.1 hend (fun C hnd ↦ ?_) hF2
      have h3 := simple_cycle_length_ge_three V E arc hsimp hend C hnd
      have heven : Even C.edges.length := by
        have hstep : ∀ {u v : ↥V} {es : List (↥E × Bool)},
            (arcPairedDigraph V E arc hend).IsDirectedWalk u v es →
            (col v.1 = col u.1 ↔ Even es.length) := by
          intro u v es hw
          induction hw with
          | nil _ => simp
          | @cons u v p rest hs hrest ih =>
            have hflip : col ((arcPairedDigraph V E arc hend).dst p).1 = !col u.1 := by
              rw [← hs]
              have hne := hbip p.1.1 p.1.2
              cases hb : p.2 <;> simp only [arcPairedDigraph, hb, ↓reduceIte, Bool.false_eq_true]
              · cases h0 : col ((arc p.1.1).gamma 0) <;>
                  cases h1 : col ((arc p.1.1).gamma 1) <;> simp_all
              · cases h0 : col ((arc p.1.1).gamma 0) <;>
                  cases h1 : col ((arc p.1.1).gamma 1) <;> simp_all
            rw [List.length_cons, Nat.even_add_one, ← ih, hflip]
            cases col v.1 <;> cases col u.1 <;> simp
        exact (hstep C.isWalk).mp rfl
      obtain ⟨k, hk⟩ := heven
      omega
    dsimp only [K] at heuler hg hF2
    omega
  · dsimp only [K] at heuler hF2
    omega

end PlanarBounds

end Papers.arxiv_2402_17322
