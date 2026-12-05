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
public import Papers.arxiv_2402_17322.CurveChordGraph
public import Papers.arxiv_2402_17322.CurveUnwinding
public import Papers.arxiv_2402_17322.DiskGeometry
public import Papers.arxiv_2402_17322.OuterFaceComplexity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Polynomial-Time `O((λ_{s+2}(n) / n) log n)`-Approximation for Enclosing Points with Curves

This module assembles the Appendix B LP-rounding pipeline for `s`-intersecting families of planar
curves of Chan, He, and Xue, *Enclosing Points with Geometric Objects* (`arXiv:2402.17322`,
`main.tex:531-551`), unconditionally under standard Lean axioms:

1. **Coboundary-shifted curve chord-graph LP (`enclosingCurvesAlg`)**: filters valid curves
   avoiding `X`, builds `curveChordGraph`, shifts `arcIntWind` by a spanning-forest vertex potential
   `φ_q` (`exists_elem_spanning_potential`) so every edge weight has magnitude at most `W = |V| + 1`
   while preserving total winding on every circulation (`sum_coboundary_eq_zero_of_div_zero`) and
   every directed cycle (`sum_coboundary_cycle_eq_zero`), and solves the circulation LP via
   `solveCirculationLPBounded`.
2. **LP feasibility & `O((λ_{s+2}(n) / n) · OPT)` bound**: embeds the Guibas–Sharir–Sifrony
   outer-face circulation (`exists_outerFace_chord_circulation`, cardinality
   `≤ 2 * dsMax (s + 2) (4 * |S*|)`), scales via `exists_dsMax_mul_four_le` and
   `dsMax_mul_le_two_mul`, and handles the `s = 0` disjoint-arcs case unconditionally via
   `TauCeti.janiszewski`.
3. **Flow decomposition, curve unwinding (`exists_unwindCurveCycle`), and derandomized rounding
   (`derandomizedRound`)**: decomposes the LP circulation into simple Jordan curve cycles (at most
   `12 * (s + 1)` length blowup) and rounds deterministically via Raghavan's pessimistic estimator.
4. **Headline Theorem 3 (`thm_enclosing_curves`, `main.tex:548-551`)**: proves feasibility, the
   `O((λ_{s+2}(n) / n) log n)` approximation guarantee, and the polynomial step bound
   `enclosingCurvesSteps ≤ curvePolySteps s (X.card + 𝒪.card)`, together with an unconditional
   non-degenerate 2-semicircle witness (`witness_enclosing_curves`).
-/

public section

namespace Papers.arxiv_2402_17322

open Bornology Complex Finset Metric Set
open TauCeti

section CurveAlgorithm

/-- Curves in `𝒪` that avoid every point in `X`. -/
noncomputable def validCurves {ι : Type*} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) : Finset ι := by
  classical
  exact 𝒪.filter fun i ↦ ∀ x ∈ X, x ∉ (curve i).toSet

private theorem validCurves_subset {ι : Type*} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) : validCurves X 𝒪 curve ⊆ 𝒪 := by
  classical
  exact Finset.filter_subset _ _

private theorem validCurves_avoid {ι : Type*} {X : Finset ℂ} {𝒪 : Finset ι}
    {curve : ι → PlanarCurve} {i : ι} (hi : i ∈ validCurves X 𝒪 curve) :
    ∀ x ∈ X, x ∉ (curve i).toSet := by
  classical
  exact (Finset.mem_filter.mp hi).2

private theorem mem_validCurves_of {ι : Type*} {X : Finset ℂ} {𝒪 : Finset ι}
    {curve : ι → PlanarCurve} {i : ι} (hi : i ∈ 𝒪) (hav : ∀ x ∈ X, x ∉ (curve i).toSet) :
    i ∈ validCurves X 𝒪 curve := by
  classical
  exact Finset.mem_filter.mpr ⟨hi, hav⟩

/-- Constant factor (depending solely on `s`) in the `O((λ_{s+2}(n) / n) log n)` approximation
bound of Theorem 3 (`main.tex:548-551`). -/
noncomputable def curveApproxConst (s : ℕ) : ℕ :=
  48 * (s + 1) *
    (16 * Classical.choose (exists_dsMax_mul_four_le (show 1 ≤ s + 2 by omega)) + 4)

/-- Explicit polynomial upper bound on the step count of `enclosingCurvesAlg` in terms of
`n = |X| + |𝒪|` for fixed `s = O(1)`. -/
def curvePolySteps (s n : ℕ) : ℕ :=
  130000 * ((s + 2) * (n + 2) ^ 2) ^ 21

/-- Collect the distinct host curve indices used by a list of `CurveSubarc`s. -/
noncomputable def curvesOfCycle {ι : Type*} (P : List (CurveSubarc ι)) : Finset ι := by
  classical
  exact (P.map CurveSubarc.idx).toFinset

private theorem card_curvesOfCycle_le {ι : Type*} (P : List (CurveSubarc ι)) :
    (curvesOfCycle P).card ≤ P.length := by
  classical
  unfold curvesOfCycle
  exact (List.toFinset_card_le _).trans (by simp)

private theorem curvesOfCycle_subset {ι : Type*} {L : Finset ι} {P : List (CurveSubarc ι)}
    (hP : ∀ ch ∈ P, ch.idx ∈ L) : curvesOfCycle P ⊆ L := by
  classical
  intro i hi
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  exact hP ch hch

private theorem curveCycleTrace_subset_curvesOfCycle {ι : Type*} (curve : ι → PlanarCurve)
    (P : List (CurveSubarc ι)) :
    curveCycleTrace curve P ⊆ unionObjects (fun i ↦ (curve i).toSet) (curvesOfCycle P) := by
  classical
  intro z hz
  obtain ⟨ch, hch, hzch⟩ := mem_curveCycleTrace_iff.mp hz
  refine mem_unionObjects_iff.mpr ⟨ch.idx, ?_, CurveSubarc.toSet_subset curve ch hzch⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ch, hch, rfl⟩)

private theorem pairwiseInterBound_subset {ι : Type*} {s : ℕ} {S₁ S₂ : Finset ι}
    {curve : ι → PlanarCurve} (hsub : S₁ ⊆ S₂) (hpw : PairwiseInterBound s S₂ curve) :
    PairwiseInterBound s S₁ curve :=
  pairwiseInterBound_iff.mpr fun i hi j hj hne ↦
    pairwiseInterBound_iff.mp hpw i (hsub hi) j (hsub hj) hne

private theorem curveArrVerts_mono_c {ι : Type*} {s : ℕ} {S₁ S₂ : Finset ι}
    {curve : ι → PlanarCurve} (hsub : S₁ ⊆ S₂) (hpw₁ : PairwiseInterBound s S₁ curve)
    (hpw₂ : PairwiseInterBound s S₂ curve) :
    curveArrVerts S₁ curve hpw₁ ⊆ curveArrVerts S₂ curve hpw₂ := by
  intro z hz
  rw [mem_curveArrVerts_iff hpw₂]
  rcases (mem_curveArrVerts_iff hpw₁).mp hz with
    ⟨i, hi, hend⟩ | ⟨i, hi, j, hj, hne, hmem⟩
  · exact Or.inl ⟨i, hsub hi, hend⟩
  · exact Or.inr ⟨i, hsub hi, j, hsub hj, hne, hmem⟩

/-- Spanning-forest vertex potential `φ_q : ℂ → ℤ` for a target point `q ∈ X` on `validCurves`. -/
private noncomputable def curvePotential {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) (q : ↥X) : ℂ → ℤ :=
  let L := validCurves X 𝒪 curve
  let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
  have hq : ∀ i ∈ L, q.1 ∉ (curve i).toSet := fun _ hi ↦ validCurves_avoid hi q.1 q.2
  Classical.choose (exists_elem_spanning_potential L curve hpwL hq)

private theorem curvePotential_spec {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) (q : ↥X) :
    let L := validCurves X 𝒪 curve
    let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    ∀ ch ∈ curveChordEdgeSet L curve hpwL,
      |arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q.1 +
        curvePotential X 𝒪 curve hpw q (ch.src curve) -
        curvePotential X 𝒪 curve hpw q (ch.dst curve)| ≤
        ((curveArrVerts L curve hpwL).card : ℤ) + 1 := by
  intro L hpwL
  have hq : ∀ i ∈ L, q.1 ∉ (curve i).toSet := fun _ hi ↦ validCurves_avoid hi q.1 q.2
  exact Classical.choose_spec (exists_elem_spanning_potential L curve hpwL hq)

/-- Coboundary-shifted integer winding weight on `curveChordGraph (validCurves X 𝒪 curve)`. -/
private noncomputable def curveShiftedWind {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve)
    (q : ↥X)
    (e : ↥(curveChordEdgeSet (validCurves X 𝒪 curve) curve
      (pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw))) : ℤ :=
  arcIntWind (e.1.toPlanarCurve curve).gamma 0 1 q.1 +
    curvePotential X 𝒪 curve hpw q (e.1.src curve) -
    curvePotential X 𝒪 curve hpw q (e.1.dst curve)

private theorem curveShiftedWind_bounded {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) :
    let L := validCurves X 𝒪 curve
    let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    (curveChordGraph L curve hpwL).IsBoundedAntisymmWinding
      ((curveArrVerts L curve hpwL).card + 1) (curveShiftedWind X 𝒪 curve hpw) := by
  intro L hpwL
  have havoid : ∀ (q : ↥X) (e : ↥(curveChordEdgeSet L curve hpwL)),
      q.1 ∉ (e.1.toPlanarCurve curve).toSet := by
    intro q e hmem
    have hi : e.1.idx ∈ L := (curveChordEdgeSet_endpoints_mem hpwL e.2).1
    exact validCurves_avoid hi q.1 q.2 (CurveSubarc.toSet_subset curve e.1 hmem)
  refine ⟨fun q e ↦ ?_, fun q e ↦ ?_⟩
  · unfold curveShiftedWind
    rw [curveChordGraph_rev_val, e.1.arcIntWind_rev curve (havoid q e), e.1.src_rev, e.1.dst_rev]
    ring
  · have h := curvePotential_spec X 𝒪 curve hpw q e.1 e.2
    push_cast
    exact h

/-- Deterministic polynomial-time `O((λ_{s+2}(n) / n) log n)`-approximation algorithm for
`Enclosing-All-Points` with `s`-intersecting planar curves (`main.tex:531-551`): solves the
coboundary-shifted circulation LP via `solveCirculationLPBounded`, decomposes into cycles
(`exists_flowDecompose`), unwinds each cycle into simple Jordan curve cycles
(`exists_unwindCurveCycle`), applies Raghavan pessimistic-estimator derandomized rounding
(`derandomizedRound`), and outputs the union of host curve indices. -/
noncomputable def enclosingCurvesAlg {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) : Finset ι := by
  classical
  exact if X = ∅ then ∅
  else
    let L := validCurves X 𝒪 curve
    let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    let G := curveChordGraph L curve hpwL
    let W := (curveArrVerts L curve hpwL).card + 1
    let wind := curveShiftedWind X 𝒪 curve hpw
    match G.solveCirculationLPBounded wind W with
    | none => ∅
    | some x =>
      if hx : G.IsCirculation x then
        let decomp := Classical.choose (G.exists_flowDecompose hx)
        let unwindCycle : G.DirectedCycle → List (List (CurveSubarc ι)) :=
          fun C ↦ Classical.choose (exists_unwindCurveCycle hpwL (C.edges.map Subtype.val)
            (fun ch hch ↦ by
              obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
              exact (curveChordEdgeSet_endpoints_mem hpwL e.2).1)
            (curveChordGraph_cycle_isClosed hpwL C))
        let items : List (List (CurveSubarc ι) × ℝ) :=
          (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
        let covers : ↥X → List (CurveSubarc ι) × ℝ → Prop :=
          fun q it ↦ curveCycleWind curve it.1 q.1 ≠ 0
        let chosen := derandomizedRound items (fun it ↦ it.2)
          (fun it ↦ ((curvesOfCycle it.1).card : ℝ)) covers
        chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅
      else ∅

/-- Total arithmetic / oracle step count performed by `enclosingCurvesAlg`: bounded-weight
ellipsoid LP steps (`solveCirculationLPBoundedSteps`), flow decomposition (`|E|`), curve-cycle
unwinding, and pessimistic-estimator derandomized rounding. -/
noncomputable def enclosingCurvesSteps {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) : ℕ := by
  classical
  exact if X = ∅ then 0
  else
    let L := validCurves X 𝒪 curve
    let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    let V := ↥(curveArrVerts L curve hpwL)
    let E := ↥(curveChordEdgeSet L curve hpwL)
    let W := (curveArrVerts L curve hpwL).card + 1
    PairedDigraph.solveCirculationLPBoundedSteps V E W + Fintype.card E +
      12 * (s + 1) * Fintype.card E * Fintype.card V * (X.card + 1)

private theorem list_sum_map_intCast_c {α : Type*} (L : List α) (f : α → ℤ) :
    (L.map fun a ↦ (f a : ℝ)).sum = ((L.map f).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_map_le_c {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private theorem card_foldr_union_le_c {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ L : List α, (L.foldr (fun a acc ↦ f a ∪ acc) ∅).card ≤ (L.map fun a ↦ (f a).card).sum
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_foldr_union_le_c f t) _)

private theorem foldr_union_subset_c {α β : Type*} [DecidableEq β] {f : α → Finset β}
    {B : Finset β} :
    ∀ L : List α, (∀ a ∈ L, f a ⊆ B) → L.foldr (fun a acc ↦ f a ∪ acc) ∅ ⊆ B
  | [], _ => Finset.empty_subset _
  | a :: t, h => by
    simp only [List.foldr_cons]
    exact Finset.union_subset (h a List.mem_cons_self)
      (foldr_union_subset_c t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem subset_foldr_union_of_mem_c {α β : Type*} [DecidableEq β] {f : α → Finset β} :
    ∀ {L : List α} {a : α}, a ∈ L → f a ⊆ L.foldr (fun x acc ↦ f x ∪ acc) ∅
  | [], _, h => by simp at h
  | b :: t, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Finset.subset_union_left
    · exact (subset_foldr_union_of_mem_c ht).trans Finset.subset_union_right

private theorem sum_flatten_map_real_c {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.map g).flatten.map f).sum = (L.map fun a ↦ ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih,
      List.sum_cons]

/-- A finite family of pairwise disjoint simple planar arcs (`PairwiseInterBound 0`) cannot enclose
any point of `ℂ` (by induction via `TauCeti.janiszewski`). -/
private theorem not_isEnclosed_of_pairwiseInterBound_zero {ι : Type*} (S : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound 0 S curve) (x : ℂ) :
    ¬ IsEnclosed (unionObjects (fun i ↦ (curve i).toSet) S) x := by
  classical
  have hconn : ∀ T : Finset ι, PairwiseInterBound 0 T curve →
      ∀ a b : ℂ, a ∉ unionObjects (fun i ↦ (curve i).toSet) T →
        b ∉ unionObjects (fun i ↦ (curve i).toSet) T →
        b ∈ connectedComponentIn (unionObjects (fun i ↦ (curve i).toSet) T)ᶜ a := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ a b _ _
      have hemp : unionObjects (fun i ↦ (curve i).toSet) (∅ : Finset ι) = ∅ := by
        ext z; simp
      rw [hemp, Set.compl_empty]
      exact (isConnected_univ.isPreconnected.subset_connectedComponentIn (Set.mem_univ a)
        Set.Subset.rfl) (Set.mem_univ b)
    | @insert i T hiT ih =>
      intro hpwT a b ha hb
      have hpw_sub : PairwiseInterBound 0 T curve :=
        pairwiseInterBound_subset (Finset.subset_insert i T) hpwT
      have hunion : unionObjects (fun j ↦ (curve j).toSet) (insert i T) =
          (curve i).toSet ∪ unionObjects (fun j ↦ (curve j).toSet) T := by
        ext z
        simp only [mem_unionObjects_iff, Finset.mem_insert, Set.mem_union]
        exact ⟨fun ⟨j, hj, hz⟩ ↦ hj.elim (fun h ↦ Or.inl (h ▸ hz)) (fun h ↦ Or.inr ⟨j, h, hz⟩),
          fun h ↦ h.elim (fun hz ↦ ⟨i, Or.inl rfl, hz⟩)
            (fun ⟨j, hj, hz⟩ ↦ ⟨j, Or.inr hj, hz⟩)⟩
      rw [hunion] at ha hb ⊢
      have hdisj : (curve i).toSet ∩ unionObjects (fun j ↦ (curve j).toSet) T = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, mem_unionObjects_iff, Set.mem_empty_iff_false, iff_false,
          not_and, not_exists]
        intro hzi j hjT hzj
        have hne : i ≠ j := fun h ↦ hiT (h ▸ hjT)
        obtain ⟨hfin, hcard⟩ := (pairwiseInterBound_iff.mp hpwT) i (Finset.mem_insert_self i T)
          j (Finset.mem_insert_of_mem hjT) hne
        have hpos : 0 < ((curve i).toSet ∩ (curve j).toSet).ncard :=
          Set.ncard_pos hfin |>.mpr ⟨z, hzi, hzj⟩
        omega
      have hS_comp : IsCompact (curve i).toSet := (curve i).isCompact_toSet
      have hT_comp : IsCompact (unionObjects (fun j ↦ (curve j).toSet) T) :=
        isCompact_unionObjects fun j _ ↦ (curve j).isCompact_toSet
      have hSsep : b ∈ connectedComponentIn (curve i).toSetᶜ a :=
        ((curve i).isConnected_compl_toSet.isPreconnected.subset_connectedComponentIn
          (show a ∈ (curve i).toSetᶜ from fun h ↦ ha (Or.inl h)) Set.Subset.rfl)
          (show b ∈ (curve i).toSetᶜ from fun h ↦ hb (Or.inl h))
      have hTsep : b ∈ connectedComponentIn (unionObjects (fun j ↦ (curve j).toSet) T)ᶜ a :=
        ih hpw_sub a b (fun h ↦ ha (Or.inr h)) (fun h ↦ hb (Or.inr h))
      exact TauCeti.janiszewski hS_comp.isClosed hT_comp.isClosed hS_comp.isBounded
        hT_comp.isBounded (hdisj ▸ isPreconnected_empty) hSsep hTsep
  intro hencl
  have hx_not : x ∉ unionObjects (fun i ↦ (curve i).toSet) S := hencl.notMem
  have hcomp : IsCompact (unionObjects (fun i ↦ (curve i).toSet) S) :=
    isCompact_unionObjects fun i _ ↦ (curve i).isCompact_toSet
  have hbd : IsBounded (connectedComponentIn (unionObjects (fun i ↦ (curve i).toSet) S)ᶜ x) :=
    ((isEnclosed_iff_isBounded_connectedComponentIn _ _).mp hencl).1
  obtain ⟨R₁, hR₁⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R₂, hR₂⟩ := hbd.subset_closedBall (0 : ℂ)
  let R : ℝ := max (max R₁ R₂) 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right (max R₁ R₂) 0]
  have hR_gt1 : R₁ < R := by
    dsimp only [R]
    linarith [le_trans (le_max_left R₁ R₂) (le_max_left (max R₁ R₂) 0)]
  have hR_gt2 : R₂ < R := by
    dsimp only [R]
    linarith [le_trans (le_max_right R₁ R₂) (le_max_left (max R₁ R₂) 0)]
  have hR_not_U : (R : ℂ) ∉ unionObjects (fun i ↦ (curve i).toSet) S := fun hm ↦ by
    have hd := Metric.mem_closedBall.mp (hR₁ hm)
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hd
    linarith
  have hR_in_cc : (R : ℂ) ∈ connectedComponentIn (unionObjects (fun i ↦ (curve i).toSet) S)ᶜ x :=
    hconn S hpw x (R : ℂ) hx_not hR_not_U
  have hd2 := Metric.mem_closedBall.mp (hR₂ hR_in_cc)
  rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR_pos.le] at hd2
  linarith

private theorem curveSteps_arith (B s V E W X : ℕ) (hB : 8 ≤ B) (hs : s + 1 ≤ B) (hV : V ≤ B)
    (hE : E ≤ 2 * B ^ 3) (hW : W ≤ 2 * B) (hX : X + 1 ≤ B) :
    (Nat.log 2 E + 3) * (2 * E * (E + 1) * (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2)) +
      E + 12 * (s + 1) * E * V * (X + 1) ≤ 130000 * B ^ 21 := by
  have hB3_ge : 512 ≤ B ^ 3 := by
    calc (512 : ℕ) = 8 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have hE1 : E + 1 ≤ 3 * B ^ 3 := by omega
  have hV1 : V + 1 ≤ 2 * B := by omega
  have hA : Nat.log 2 E + 3 ≤ 3 * B ^ 3 := by
    have := (Nat.log_le_self 2 E).trans hE; omega
  have hB2 : 2 * E * (E + 1) ≤ 12 * B ^ 6 := by
    calc 2 * E * (E + 1)
        ≤ 2 * (2 * B ^ 3) * (3 * B ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hE) hE1
      _ = 12 * B ^ 6 := by ring
  have hM : 16 * (E + 1) ^ 3 * (V + 1) * W ^ 2 ≤ 3456 * B ^ 12 := by
    calc 16 * (E + 1) ^ 3 * (V + 1) * W ^ 2
        ≤ 16 * (3 * B ^ 3) ^ 3 * (2 * B) * (2 * B) ^ 2 :=
          Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hE1 3)) hV1)
            (Nat.pow_le_pow_left hW 2)
      _ = 3456 * B ^ 12 := by ring
  have hC : Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2 ≤ 3457 * B ^ 12 := by
    have h12 : 2 ≤ B ^ 12 := le_trans (by omega) (Nat.le_self_pow (by omega) B)
    have hlog := (Nat.log_le_self 2 _).trans hM
    calc Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2
        ≤ 3456 * B ^ 12 + B ^ 12 := Nat.add_le_add hlog h12
      _ = 3457 * B ^ 12 := by ring
  have hlp : (Nat.log 2 E + 3) * (2 * E * (E + 1) *
      (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2)) ≤ 125000 * B ^ 21 := by
    calc (Nat.log 2 E + 3) * (2 * E * (E + 1) *
          (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2))
        ≤ (3 * B ^ 3) * (12 * B ^ 6 * (3457 * B ^ 12)) :=
          Nat.mul_le_mul hA (Nat.mul_le_mul hB2 hC)
      _ = 124452 * B ^ 21 := by ring
      _ ≤ 125000 * B ^ 21 := Nat.mul_le_mul_right (B ^ 21) (by omega)
  have htail : E + 12 * (s + 1) * E * V * (X + 1) ≤ 5000 * B ^ 21 := by
    have h1 : 12 * (s + 1) * E * V * (X + 1) ≤ 24 * B ^ 6 := by
      calc 12 * (s + 1) * E * V * (X + 1)
          ≤ 12 * B * (2 * B ^ 3) * B * B :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12 hs) hE) hV) hX
        _ = 24 * B ^ 6 := by ring
    have hpow3 : B ^ 3 ≤ B ^ 21 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow6 : B ^ 6 ≤ B ^ 21 := Nat.pow_le_pow_right (by omega) (by omega)
    calc E + 12 * (s + 1) * E * V * (X + 1)
        ≤ 2 * B ^ 3 + 24 * B ^ 6 := Nat.add_le_add hE h1
      _ ≤ 2 * B ^ 21 + 24 * B ^ 21 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hpow3) (Nat.mul_le_mul_left 24 hpow6)
      _ = 26 * B ^ 21 := by ring
      _ ≤ 5000 * B ^ 21 := Nat.mul_le_mul_right (B ^ 21) (by omega)
  calc (Nat.log 2 E + 3) * (2 * E * (E + 1) *
        (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2)) +
        E + 12 * (s + 1) * E * V * (X + 1)
      = (Nat.log 2 E + 3) * (2 * E * (E + 1) *
        (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1) * W ^ 2) + 2)) +
        (E + 12 * (s + 1) * E * V * (X + 1)) := by ring
    _ ≤ 125000 * B ^ 21 + 5000 * B ^ 21 := Nat.add_le_add hlp htail
    _ = 130000 * B ^ 21 := by ring

private theorem enclosingCurvesSteps_le {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve) :
    enclosingCurvesSteps X 𝒪 curve hpw ≤ curvePolySteps s (X.card + 𝒪.card) := by
  classical
  unfold enclosingCurvesSteps curvePolySteps
  split_ifs with hX
  · exact Nat.zero_le _
  · set L := validCurves X 𝒪 curve
    set hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    set n := X.card + 𝒪.card
    set B := (s + 2) * (n + 2) ^ 2
    have hB_ge : 8 ≤ B := by
      have h1 : 2 ≤ s + 2 := by omega
      have h2 : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      dsimp only [B]; nlinarith
    have hL_le : L.card ≤ n :=
      (Finset.card_le_card (validCurves_subset X 𝒪 curve)).trans (Nat.le_add_left _ _)
    have hV_le : Fintype.card ↥(curveArrVerts L curve hpwL) ≤ B := by
      rw [Fintype.card_coe]
      have h1 := card_curveArrVerts_le L curve hpwL
      have h2 : L.card ^ 2 ≤ (n + 2) ^ 2 := by rw [sq, sq]; nlinarith
      have h3 : 2 * L.card ≤ 2 * (n + 2) ^ 2 := by rw [sq]; nlinarith
      have h4 : s * L.card ^ 2 ≤ s * (n + 2) ^ 2 := Nat.mul_le_mul_left s h2
      dsimp only [B]; nlinarith
    have hE_le : Fintype.card ↥(curveChordEdgeSet L curve hpwL) ≤ 2 * B ^ 3 := by
      rw [Fintype.card_coe]
      have h1 := card_curveChordEdgeSet_le L curve hpwL
      have hV' : (curveArrVerts L curve hpwL).card ≤ B := by
        simpa [Fintype.card_coe] using hV_le
      have hL_B : L.card ≤ B := by
        have h1' : 2 ≤ s + 2 := by omega
        have h2' : L.card ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
        dsimp only [B]; nlinarith
      calc (curveChordEdgeSet L curve hpwL).card
          ≤ 2 * L.card * (curveArrVerts L curve hpwL).card ^ 2 := h1
        _ ≤ 2 * B * B ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL_B) (Nat.pow_le_pow_left hV' 2)
        _ = 2 * B ^ 3 := by ring
    set W := (curveArrVerts L curve hpwL).card + 1
    have hW_le : W ≤ 2 * B := by
      have : (curveArrVerts L curve hpwL).card ≤ B := by simpa [Fintype.card_coe] using hV_le
      dsimp only [W]; omega
    have hX1_le : X.card + 1 ≤ B := by
      have h1 : 2 ≤ s + 2 := by omega
      have h2 : X.card + 1 ≤ (n + 2) ^ 2 := by rw [sq]; dsimp only [n]; nlinarith
      dsimp only [B]; nlinarith
    have hs1_le : s + 1 ≤ B := by
      have h2 : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      dsimp only [B]; nlinarith
    dsimp only
    rw [PairedDigraph.solveCirculationLPBoundedSteps_eq]
    exact curveSteps_arith B s _ _ W X.card hB_ge hs1_le hV_le hE_le hW_le hX1_le

/-- **Headline Theorem 3 (`main.tex:548-551`)**:
For every `s : ℕ`, finite point set `X ⊆ ℂ`, and finite family `𝒪` of simple planar curves
(`PlanarCurve`) pairwise intersecting at most `s` times (`PairwiseInterBound s 𝒪 curve`), if some
subset of `𝒪` encloses all points of `X`, then `enclosingCurvesAlg X 𝒪 curve hpw` returns a
feasible subset `S_out ⊆ 𝒪` enclosing all points of `X` with cardinality at most
`curveApproxConst s * (dsMax (s + 2) n / n) * Real.log (n + 2) * enclosingOpt` (where
`n = X.card + 𝒪.card`), running in at most `curvePolySteps s n` steps. -/
theorem thm_enclosing_curves {ι : Type*} {s : ℕ} (X : Finset ℂ) (𝒪 : Finset ι)
    (curve : ι → PlanarCurve) (hpw : PairwiseInterBound s 𝒪 curve)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X (fun i ↦ (curve i).toSet) S) :
    let S_out := enclosingCurvesAlg X 𝒪 curve hpw
    S_out ⊆ 𝒪 ∧
    EnclosesAll X (fun i ↦ (curve i).toSet) S_out ∧
    (S_out.card : ℝ) ≤
      (curveApproxConst s : ℝ) *
        ((dsMax (s + 2) (X.card + 𝒪.card) : ℝ) / ((X.card + 𝒪.card : ℕ) : ℝ)) *
        Real.log ((X.card + 𝒪.card : ℝ) + 2) *
        (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) ∧
    enclosingCurvesSteps X 𝒪 curve hpw ≤ curvePolySteps s (X.card + 𝒪.card) := by
  classical
  dsimp only
  by_cases hX : X = ∅
  · subst hX
    have halg : enclosingCurvesAlg ∅ 𝒪 curve hpw = ∅ := by unfold enclosingCurvesAlg; simp
    rw [halg]
    refine ⟨Finset.empty_subset _, by rw [enclosesAll_iff]; simp, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hlog : 0 ≤ Real.log ((0 + 𝒪.card : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) 𝒪.card])
      positivity
    · exact enclosingCurvesSteps_le ∅ 𝒪 curve hpw
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    -- Step 1: Optimal subset `Sstar ⊆ 𝒪`, and exclude `s = 0` via Janiszewski.
    obtain ⟨Sstar, hSstar_sub, hSstar_encl, hSstar_card⟩ := exists_enclosingOpt_witness hfeas
    have hs : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      subst hs0
      obtain ⟨x, hx⟩ := hXne
      exact not_isEnclosed_of_pairwiseInterBound_zero Sstar curve
        (pairwiseInterBound_subset hSstar_sub hpw) x ((enclosesAll_iff.mp hSstar_encl) x hx)
    let L := validCurves X 𝒪 curve
    let hpwL := pairwiseInterBound_subset (validCurves_subset X 𝒪 curve) hpw
    let G := curveChordGraph L curve hpwL
    let W := (curveArrVerts L curve hpwL).card + 1
    let wind := curveShiftedWind X 𝒪 curve hpw
    have hL_sub_𝒪 : L ⊆ 𝒪 := validCurves_subset X 𝒪 curve
    have hL_avoid : ∀ i ∈ L, ∀ x ∈ X, x ∉ (curve i).toSet := fun _ hi ↦ validCurves_avoid hi
    have hSstar_L : Sstar ⊆ L := fun i hi ↦ mem_validCurves_of (hSstar_sub hi) fun x hx hxi ↦
      ((enclosesAll_iff.mp hSstar_encl) x hx).notMem (mem_unionObjects_iff.mpr ⟨i, hi, hxi⟩)
    -- Step 2: Embed the `≤ 2 * dsMax (s + 2) (4 * |Sstar|)` outer-face circulation into `G`.
    let hpwS := pairwiseInterBound_subset hSstar_L hpwL
    obtain ⟨chords, hch_spec, hch_card, _, hch_div, hch_wind⟩ :=
      exists_outerFace_chord_circulation Sstar curve hs hpwS
    have hVS_sub : curveArrVerts Sstar curve hpwS ⊆ curveArrVerts L curve hpwL :=
      curveArrVerts_mono_c hSstar_L hpwS hpwL
    have hch_in_E : ∀ ch ∈ chords, ch ∈ curveChordEdgeSet L curve hpwL := fun ch hch ↦
      mem_curveChordEdgeSet_of_verts hpwL (hSstar_L (hch_spec ch hch).1)
        (hVS_sub (hch_spec ch hch).2.1) (hVS_sub (hch_spec ch hch).2.2)
    let xStar : ↥(curveChordEdgeSet L curve hpwL) → ℝ := fun e ↦ if e.1 ∈ chords then 1 else 0
    have hxStar_sum : ∑ e : ↥(curveChordEdgeSet L curve hpwL), xStar e = (chords.card : ℝ) := by
      dsimp only [xStar]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun e _ ↦ e.1)
        (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ch hch ↦ ⟨⟨ch, hch_in_E ch hch⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩)
    have hxStar_div : ∀ v : ↥(curveArrVerts L curve hpwL), G.div xStar v = 0 := by
      intro v
      rw [G.div_eq_dotProduct]
      have hsum_cast : G.divVec v ⬝ᵥ xStar =
          ((∑ ch ∈ chords, ((if ch.src curve = v.1 then (1 : ℤ) else 0) -
            (if ch.dst curve = v.1 then 1 else 0)) : ℤ) : ℝ) := by
        have h1 : G.divVec v ⬝ᵥ xStar =
            ∑ e ∈ Finset.univ.filter (fun e : ↥(curveChordEdgeSet L curve hpwL) ↦
              e.1 ∈ chords), G.divVec v e := by
          rw [dotProduct, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ by dsimp only [xStar]; split_ifs <;> simp
        rw [h1, Int.cast_sum]
        refine Finset.sum_bij (fun e _ ↦ e.1)
          (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun ch hch ↦ ⟨⟨ch, hch_in_E ch hch⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩)
          (fun e _ ↦ by
            rw [PairedDigraph.divVec_apply]
            have hsrc : G.src e = v ↔ e.1.src curve = v.1 := by
              rw [Subtype.ext_iff, curveChordGraph_src_val]
            have hdst : G.dst e = v ↔ e.1.dst curve = v.1 := by
              rw [Subtype.ext_iff, curveChordGraph_dst_val]
            simp only [hsrc, hdst, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero])
      rw [hsum_cast, hch_div v.1, Int.cast_zero]
    have hxStar_feas : G.IsLPFeasible wind xStar := by
      rw [PairedDigraph.isLPFeasible_iff]
      refine ⟨fun e ↦ by dsimp only [xStar]; split_ifs <;> norm_num, hxStar_div, fun q ↦ ?_⟩
      have hcob := sum_coboundary_eq_zero_of_div_zero G
        (fun v : ↥(curveArrVerts L curve hpwL) ↦ curvePotential X 𝒪 curve hpw q v.1) hxStar_div
      have hsplit : ∑ e : ↥(curveChordEdgeSet L curve hpwL), (wind q e : ℝ) * xStar e =
          (∑ e : ↥(curveChordEdgeSet L curve hpwL),
            (arcIntWind (e.1.toPlanarCurve curve).gamma 0 1 q.1 : ℝ) * xStar e) +
          ∑ e : ↥(curveChordEdgeSet L curve hpwL),
            ((curvePotential X 𝒪 curve hpw q (G.src e).1 -
              curvePotential X 𝒪 curve hpw q (G.dst e).1 : ℤ) : ℝ) * xStar e := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [wind, curveShiftedWind, G]
        rw [curveChordGraph_src_val, curveChordGraph_dst_val]
        push_cast; ring
      have hw1 : ∑ e : ↥(curveChordEdgeSet L curve hpwL),
            (arcIntWind (e.1.toPlanarCurve curve).gamma 0 1 q.1 : ℝ) * xStar e =
          ((∑ ch ∈ chords, arcIntWind (ch.toPlanarCurve curve).gamma 0 1 q.1 : ℤ) : ℝ) := by
        have h1 : ∑ e : ↥(curveChordEdgeSet L curve hpwL),
              (arcIntWind (e.1.toPlanarCurve curve).gamma 0 1 q.1 : ℝ) * xStar e =
            ∑ e ∈ Finset.univ.filter (fun e : ↥(curveChordEdgeSet L curve hpwL) ↦
              e.1 ∈ chords), (arcIntWind (e.1.toPlanarCurve curve).gamma 0 1 q.1 : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ ↦ by dsimp only [xStar]; split_ifs <;> simp
        rw [h1, Int.cast_sum]
        refine Finset.sum_bij (fun e _ ↦ e.1)
          (fun e he ↦ (Finset.mem_filter.mp he).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun ch hch ↦ ⟨⟨ch, hch_in_E ch hch⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsplit, hcob, add_zero, hw1,
        (hch_wind q.1 ((enclosesAll_iff.mp hSstar_encl) q.1 q.2)).2, Int.cast_one]
    -- Step 3: Run bounded LP solver, flow decomposition, curve unwinding, and rounding.
    obtain ⟨x, hlp_eq, hx_circ, hx_wind, hx_cost⟩ :=
      G.solveCirculationLPBounded_spec (Nat.succ_pos _)
        (curveShiftedWind_bounded X 𝒪 curve hpw) hxStar_feas
    have halg_eq : enclosingCurvesAlg X 𝒪 curve hpw =
        let decomp := Classical.choose (G.exists_flowDecompose hx_circ)
        let unwindCycle : G.DirectedCycle → List (List (CurveSubarc ι)) :=
          fun C ↦ Classical.choose (exists_unwindCurveCycle hpwL (C.edges.map Subtype.val)
            (fun ch hch ↦ by
              obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
              exact (curveChordEdgeSet_endpoints_mem hpwL e.2).1)
            (curveChordGraph_cycle_isClosed hpwL C))
        let items : List (List (CurveSubarc ι) × ℝ) :=
          (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
        let covers : ↥X → List (CurveSubarc ι) × ℝ → Prop :=
          fun q it ↦ curveCycleWind curve it.1 q.1 ≠ 0
        let chosen := derandomizedRound items (fun it ↦ it.2)
          (fun it ↦ ((curvesOfCycle it.1).card : ℝ)) covers
        chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅ := by
      unfold enclosingCurvesAlg
      rw [ite_eq_right hX]
      dsimp only
      rw [hlp_eq]
      exact dite_eq_left hx_circ
    let decomp := Classical.choose (G.exists_flowDecompose hx_circ)
    obtain ⟨-, hdecomp_pos, -, hdecomp_cost, hdecomp_wind⟩ :=
      Classical.choose_spec (G.exists_flowDecompose hx_circ)
    let unwindCycle : G.DirectedCycle → List (List (CurveSubarc ι)) :=
      fun C ↦ Classical.choose (exists_unwindCurveCycle hpwL (C.edges.map Subtype.val)
        (fun ch hch ↦ by
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
          exact (curveChordEdgeSet_endpoints_mem hpwL e.2).1)
        (curveChordGraph_cycle_isClosed hpwL C))
    have hunwind_spec : ∀ C : G.DirectedCycle,
        (∀ P ∈ unwindCycle C, IsSimpleCurveCycle curve P) ∧
        (∀ P ∈ unwindCycle C, curveCycleTrace curve P ⊆
          curveCycleTrace curve (C.edges.map Subtype.val)) ∧
        (∀ P ∈ unwindCycle C, ∀ ch ∈ P, ch.idx ∈ (C.edges.map Subtype.val).map CurveSubarc.idx) ∧
        (∀ z, z ∉ curveCycleTrace curve (C.edges.map Subtype.val) →
          curveCycleWind curve (C.edges.map Subtype.val) z =
            ((unwindCycle C).map fun P ↦ curveCycleWind curve P z).sum) ∧
        ((unwindCycle C).map List.length).sum ≤ curveUnwindBound s (C.edges.map Subtype.val).length
        := fun C ↦ Classical.choose_spec (exists_unwindCurveCycle hpwL (C.edges.map Subtype.val)
          (fun ch hch ↦ by
            obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
            exact (curveChordEdgeSet_endpoints_mem hpwL e.2).1)
          (curveChordGraph_cycle_isClosed hpwL C))
    let items : List (List (CurveSubarc ι) × ℝ) :=
      (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
    let covers : ↥X → List (CurveSubarc ι) × ℝ → Prop :=
      fun q it ↦ curveCycleWind curve it.1 q.1 ≠ 0
    let chosen := derandomizedRound items (fun it ↦ it.2)
      (fun it ↦ ((curvesOfCycle it.1).card : ℝ)) covers
    have hitem_props : ∀ it ∈ items,
        0 < it.2 ∧ IsSimpleCurveCycle curve it.1 ∧ ∀ ch ∈ it.1, ch.idx ∈ L := by
      intro it hit
      obtain ⟨ys, hys, hit_ys⟩ := List.mem_flatten.mp hit
      obtain ⟨⟨C, w⟩, hCw, rfl⟩ := List.mem_map.mp hys
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hit_ys
      refine ⟨hdecomp_pos (C, w) hCw, (hunwind_spec C).1 P hP, fun ch hch ↦ ?_⟩
      have hidx := (hunwind_spec C).2.2.1 P hP ch hch
      obtain ⟨ch', hch', heq⟩ := List.mem_map.mp hidx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch'
      have hmem := (curveChordEdgeSet_endpoints_mem hpwL e.2).1
      rwa [heq] at hmem
    have hitems_cov : ∀ q : ↥X,
        (1 : ℝ) ≤ (items.map fun it ↦ if covers q it then it.2 else 0).sum := by
      intro q
      have hq_not_C : ∀ C : G.DirectedCycle,
          q.1 ∉ curveCycleTrace curve (C.edges.map Subtype.val) := by
        intro C hm
        obtain ⟨ch, hch, hqch⟩ := mem_curveCycleTrace_iff.mp hm
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
        exact hL_avoid e.1.idx (curveChordEdgeSet_endpoints_mem hpwL e.2).1 q.1 q.2
          (CurveSubarc.toSet_subset curve e.1 hqch)
      have h1 : (1 : ℝ) ≤ (decomp.map fun p ↦
          p.2 * (p.1.edges.map fun e ↦ (wind q e : ℝ)).sum).sum := by
        rw [hdecomp_wind (fun e ↦ (wind q e : ℝ))]
        exact hx_wind q
      refine h1.trans ?_
      rw [sum_flatten_map_real_c]
      refine list_sum_map_le_c decomp _ _ fun ⟨C, w⟩ hCw ↦ ?_
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      have hcw_eq : (C.edges.map fun e ↦ (wind q e : ℝ)).sum =
          (curveCycleWind curve (C.edges.map Subtype.val) q.1 : ℝ) := by
        rw [list_sum_map_intCast_c]
        congr 1
        have hsum_split : ∀ xs : List ↥(curveChordEdgeSet L curve hpwL),
            (xs.map fun e ↦ wind q e).sum =
              curveCycleWind curve (xs.map Subtype.val) q.1 +
              (xs.map fun e ↦ curvePotential X 𝒪 curve hpw q (G.src e).1 -
                curvePotential X 𝒪 curve hpw q (G.dst e).1).sum := fun xs ↦ by
          induction xs with
          | nil => simp only [List.map_nil, curveCycleWind_nil, List.sum_nil, add_zero]
          | cons e t iht =>
            rw [List.map_cons, List.sum_cons, List.map_cons, curveCycleWind_cons, List.map_cons,
              List.sum_cons, iht]
            dsimp only [wind, curveShiftedWind, G]
            rw [curveChordGraph_src_val, curveChordGraph_dst_val]
            ring
        rw [hsum_split C.edges, sum_coboundary_cycle_eq_zero
          (fun v : ↥(curveArrVerts L curve hpwL) ↦ curvePotential X 𝒪 curve hpw q v.1) C, add_zero]
      rw [hcw_eq, (hunwind_spec C).2.2.2.1 q.1 (hq_not_C C), ← list_sum_map_intCast_c,
        List.map_map]
      have hle_sum : (((unwindCycle C).map fun P ↦ (curveCycleWind curve P q.1 : ℝ)).sum) ≤
          ((unwindCycle C).map fun P ↦ if curveCycleWind curve P q.1 ≠ 0 then (1 : ℝ) else 0).sum
          := by
        refine list_sum_map_le_c (unwindCycle C) _ _ fun P hP ↦ ?_
        by_cases h0 : curveCycleWind curve P q.1 = 0
        · simp [h0]
        · rw [ite_eq_left h0]
          have hqP : q.1 ∉ curveCycleTrace curve P := fun h ↦
            hq_not_C C ((hunwind_spec C).2.1 P hP h)
          have habs := ((hunwind_spec C).1 P hP).abs_curveCycleWind_le_one hqP
          have hle1 : curveCycleWind curve P q.1 ≤ 1 := (abs_le.mp habs).2
          exact_mod_cast hle1
      have hmul : w * ((unwindCycle C).map fun P ↦
            if curveCycleWind curve P q.1 ≠ 0 then (1 : ℝ) else 0).sum =
          ((unwindCycle C).map fun P ↦ if covers q (P, w) then w else 0).sum := by
        rw [← List.sum_map_mul_left]
        congr 1; refine List.map_congr_left fun P _ ↦ by dsimp only [covers]; split_ifs <;> ring
      dsimp only [Function.comp_def]
      rw [← hmul]
      nlinarith
    have hitems_cost : (items.map fun it ↦ it.2 * ((curvesOfCycle it.1).card : ℝ)).sum ≤
        (12 * ((s : ℝ) + 1)) * ∑ e : ↥(curveChordEdgeSet L curve hpwL), x e := by
      rw [sum_flatten_map_real_c, ← hdecomp_cost, ← List.sum_map_mul_left]
      refine list_sum_map_le_c decomp _ _ fun ⟨C, w⟩ hCw ↦ ?_
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      rw [List.map_map]
      have hmul : ((unwindCycle C).map fun P ↦ w * ((curvesOfCycle P).card : ℝ)).sum =
          w * ((unwindCycle C).map fun P ↦ ((curvesOfCycle P).card : ℝ)).sum :=
        List.sum_map_mul_left _ _ _
      change ((unwindCycle C).map fun P ↦ w * ((curvesOfCycle P).card : ℝ)).sum ≤ _
      rw [hmul]
      have hcard_sum : ((unwindCycle C).map fun P ↦ ((curvesOfCycle P).card : ℝ)).sum ≤
          (((unwindCycle C).map List.length).sum : ℝ) := by
        have haux : ∀ Ps : List (List (CurveSubarc ι)),
            (Ps.map fun P ↦ ((curvesOfCycle P).card : ℝ)).sum ≤ ((Ps.map List.length).sum : ℝ) := by
          intro Ps
          induction Ps with
          | nil => simp
          | cons P t ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            have : ((curvesOfCycle P).card : ℝ) ≤ (P.length : ℝ) := by
              exact_mod_cast card_curvesOfCycle_le P
            linarith
        exact haux (unwindCycle C)
      have hunw_len : (((unwindCycle C).map List.length).sum : ℝ) ≤
          (12 * ((s : ℝ) + 1)) * (C.edges.length : ℝ) := by
        have hnat : ((unwindCycle C).map List.length).sum ≤ 12 * (s + 1) * C.edges.length :=
          (hunwind_spec C).2.2.2.2.trans (by
            simpa [List.length_map] using curveUnwindBound_le_mul s C.edges.length)
        have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
        simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hcast
        exact hcast
      nlinarith
    obtain ⟨hch_sub, hch_cov, hch_cost⟩ := derandomizedRound_spec items (fun it ↦ it.2)
      (fun it ↦ ((curvesOfCycle it.1).card : ℝ)) covers
      (fun it hit ↦ (hitem_props it hit).1.le) (fun _ _ ↦ Nat.cast_nonneg _) hitems_cov
    rw [halg_eq]
    have hfold_L : chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅ ⊆ L :=
      foldr_union_subset_c chosen fun it hit ↦
        curvesOfCycle_subset (hitem_props it (hch_sub it hit)).2.2
    refine ⟨hfold_L.trans hL_sub_𝒪, ?_, ?_, enclosingCurvesSteps_le X 𝒪 curve hpw⟩
    · rw [enclosesAll_iff]
      intro x hx
      obtain ⟨it, hit_ch, hcov_it⟩ := hch_cov ⟨x, hx⟩
      have hsimp := (hitem_props it (hch_sub it hit_ch)).2.1
      have htr_sub : curveCycleTrace curve it.1 ⊆
          unionObjects (fun i ↦ (curve i).toSet)
            (chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅) :=
        (curveCycleTrace_subset_curvesOfCycle curve it.1).trans
          (unionObjects_mono (subset_foldr_union_of_mem_c
            (f := fun it : List (CurveSubarc ι) × ℝ ↦ curvesOfCycle it.1)
            (L := chosen) hit_ch))
      have hx_not_U : x ∉ unionObjects (fun i ↦ (curve i).toSet)
          (chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅) := fun hmem ↦ by
        obtain ⟨i, hi, hxi⟩ := mem_unionObjects_iff.mp hmem
        exact hL_avoid i (hfold_L hi) x hx hxi
      exact (hsimp.isClosed.isEnclosed_of_curveCycleWind_ne_zero
        (fun h ↦ hx_not_U (htr_sub h)) hcov_it).mono htr_sub hx_not_U
    · have hcard_fold :
          ((chosen.foldr (fun it acc ↦ curvesOfCycle it.1 ∪ acc) ∅).card : ℝ) ≤
          (chosen.map fun it ↦ ((curvesOfCycle it.1).card : ℝ)).sum := by
        have hnat := card_foldr_union_le_c
          (fun it : List (CurveSubarc ι) × ℝ ↦ curvesOfCycle it.1) chosen
        have hcast : (((chosen.map fun it ↦ (curvesOfCycle it.1).card).sum : ℕ) : ℝ) =
            (chosen.map fun it ↦ ((curvesOfCycle it.1).card : ℝ)).sum := by
          clear hnat; induction chosen with
          | nil => simp
          | cons a t ih => simp [ih]
        rw [← hcast]; exact_mod_cast hnat
      -- Combine `chords.card ≤ 2 * dsMax (s + 2) (4 * Sstar.card)` with `exists_dsMax_mul_four_le`
      -- and `dsMax_mul_le_two_mul`.
      set n := X.card + 𝒪.card
      set C4 := Classical.choose (exists_dsMax_mul_four_le (show 1 ≤ s + 2 by omega))
      have hC4_spec := Classical.choose_spec (exists_dsMax_mul_four_le (show 1 ≤ s + 2 by omega))
      have hopt1_nat : 1 ≤ Sstar.card := by
        rw [hSstar_card]; exact one_le_enclosingOpt_of_nonempty hXne hfeas
      have hSstar_le_n : Sstar.card ≤ n :=
        (Finset.card_le_card hSstar_sub).trans (Nat.le_add_left _ _)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hds_ratio_ge1 : (1 : ℝ) ≤ (dsMax (s + 2) n : ℝ) / (n : ℝ) := by
        rw [one_le_div hn_pos]
        exact_mod_cast le_dsMax_of_one_le (show 1 ≤ s + 2 by omega) n
      have hch_real : (chords.card : ℝ) ≤
          4 * (C4 : ℝ) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
            (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
        have h1 : chords.card ≤ 2 * C4 * dsMax (s + 2) Sstar.card := by
          calc chords.card
              ≤ 2 * dsMax (s + 2) (4 * Sstar.card) := hch_card
            _ ≤ 2 * (C4 * dsMax (s + 2) Sstar.card) :=
                Nat.mul_le_mul_left 2 (hC4_spec.2 Sstar.card hopt1_nat)
            _ = 2 * C4 * dsMax (s + 2) Sstar.card := by ring
        have h2 : dsMax (s + 2) Sstar.card * n ≤ 2 * dsMax (s + 2) n * Sstar.card :=
          dsMax_mul_le_two_mul (show 1 ≤ s + 2 by omega) hopt1_nat hSstar_le_n
        have h3 : chords.card * n ≤ 4 * C4 * dsMax (s + 2) n * Sstar.card := by
          calc chords.card * n
              ≤ (2 * C4 * dsMax (s + 2) Sstar.card) * n := Nat.mul_le_mul_right n h1
            _ = 2 * C4 * (dsMax (s + 2) Sstar.card * n) := by ring
            _ ≤ 2 * C4 * (2 * dsMax (s + 2) n * Sstar.card) := Nat.mul_le_mul_left _ h2
            _ = 4 * C4 * dsMax (s + 2) n * Sstar.card := by ring
        have h3r : (chords.card : ℝ) * (n : ℝ) ≤
            4 * (C4 : ℝ) * (dsMax (s + 2) n : ℝ) *
              (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
          rw [← hSstar_card]; exact_mod_cast h3
        rw [show 4 * (C4 : ℝ) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
              (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) =
            (4 * (C4 : ℝ) * (dsMax (s + 2) n : ℝ) *
              (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ)) / (n : ℝ) by ring,
          le_div_iff₀ hn_pos]
        exact h3r
      have hopt1 : (1 : ℝ) ≤ (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
        rw [← hSstar_card]; exact_mod_cast hopt1_nat
      have hprod_ge1 : (1 : ℝ) ≤ ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
          (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
        nlinarith
      have hx_le : ∑ e : ↥(curveChordEdgeSet L curve hpwL), x e ≤
          (16 * (C4 : ℝ) + 4) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
            (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
        rw [hxStar_sum] at hx_cost
        nlinarith
      have hitems_le : (items.map fun it ↦ it.2 * ((curvesOfCycle it.1).card : ℝ)).sum ≤
          (12 * ((s : ℝ) + 1)) * (16 * (C4 : ℝ) + 4) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
            (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by
        have hs_pos : (0 : ℝ) ≤ 12 * ((s : ℝ) + 1) := by positivity
        calc (items.map fun it ↦ it.2 * ((curvesOfCycle it.1).card : ℝ)).sum
            ≤ (12 * ((s : ℝ) + 1)) * ∑ e : ↥(curveChordEdgeSet L curve hpwL), x e := hitems_cost
          _ ≤ (12 * ((s : ℝ) + 1)) * ((16 * (C4 : ℝ) + 4) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
                (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ)) :=
              mul_le_mul_of_nonneg_left hx_le hs_pos
          _ = (12 * ((s : ℝ) + 1)) * (16 * (C4 : ℝ) + 4) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
                (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ) := by ring
      have hitems_nn : 0 ≤ (items.map fun it ↦ it.2 * ((curvesOfCycle it.1).card : ℝ)).sum := by
        apply List.sum_nonneg
        intro y hy
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hy
        exact mul_nonneg (hitem_props it hit).1.le (Nat.cast_nonneg _)
      have hlog_bound : Real.log (2 * (Fintype.card ↥X : ℝ) + 2) ≤
          2 * Real.log ((X.card + 𝒪.card : ℝ) + 2) := by
        rw [Fintype.card_coe]
        have h1x : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        have h2o : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _
        have hsq : 2 * (X.card : ℝ) + 2 ≤ ((X.card + 𝒪.card : ℝ) + 2) ^ 2 := by nlinarith
        have h1 := Real.log_le_log (by linarith) hsq
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        exact h1
      have hlog_pos : 0 ≤ Real.log ((X.card + 𝒪.card : ℝ) + 2) := by
        have h1x : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
        have h2o : (0 : ℝ) ≤ 𝒪.card := Nat.cast_nonneg _
        exact Real.log_nonneg (by linarith)
      have hconst_cast : (curveApproxConst s : ℝ) =
          48 * ((s : ℝ) + 1) * (16 * (C4 : ℝ) + 4) := by
        unfold curveApproxConst
        dsimp only [C4]
        push_cast; ring
      rw [hconst_cast]
      have hstep1 := hcard_fold.trans hch_cost
      have hstep2 : 2 * Real.log (2 * (Fintype.card ↥X : ℝ) + 2) *
          (items.map fun it ↦ it.2 * ((curvesOfCycle it.1).card : ℝ)).sum ≤
          4 * Real.log ((X.card + 𝒪.card : ℝ) + 2) *
          ((12 * ((s : ℝ) + 1)) * (16 * (C4 : ℝ) + 4) * ((dsMax (s + 2) n : ℝ) / (n : ℝ)) *
            (enclosingOpt X (fun i ↦ (curve i).toSet) 𝒪 : ℝ)) :=
        mul_le_mul (by linarith) hitems_le hitems_nn (by linarith)
      exact (hstep1.trans hstep2).trans_eq (by ring)

end CurveAlgorithm

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section CurveWitness

/-- Unconditional non-degenerate witness for `thm_enclosing_curves`: the right and left semicircles
of the unit circle (`s = 2`) pairwise intersect in `2` points (`±i`), avoid and enclose the origin
`0`, and satisfy `1 ≤ enclosingOpt`. -/
theorem witness_enclosing_curves :
    ∃ (X : Finset ℂ) (𝒪 : Finset (ClosedDisk × Bool)),
      X.Nonempty ∧
      𝒪.card = 2 ∧
      PairwiseInterBound 2 𝒪 diskSemi ∧
      EnclosesAll X (fun p ↦ (diskSemi p).toSet) 𝒪 ∧
      1 ≤ enclosingOpt X (fun p ↦ (diskSemi p).toSet) 𝒪 := by
  classical
  let d : ClosedDisk := ⟨0, 1, zero_lt_one⟩
  let 𝒪 : Finset (ClosedDisk × Bool) := ({d} : Finset ClosedDisk) ×ˢ (Finset.univ : Finset Bool)
  let X : Finset ℂ := {0}
  have hcard : 𝒪.card = 2 := by
    simp [𝒪]
  have hpw : PairwiseInterBound 2 𝒪 diskSemi :=
    diskSemi_pairwiseInterBound {d} (by
      intro a ha b hb _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])
  have hunion : unionObjects (fun p ↦ (diskSemi p).toSet) 𝒪 = Metric.sphere (0 : ℂ) 1 := by
    ext z
    simp only [mem_unionObjects_iff, 𝒪, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨d', b⟩, hd', hz⟩
      subst hd'
      exact diskSemi_toSet_subset_sphere (d, b) hz
    · intro hz
      have hmem : z ∈ d.rightSemicircle.toSet ∪ d.leftSemicircle.toSet := by
        rw [d.rightSemicircle_union_leftSemicircle]; exact hz
      rcases hmem with hr | hl
      · exact ⟨(d, true), rfl, by simpa [diskSemi_true] using hr⟩
      · exact ⟨(d, false), rfl, by simpa [diskSemi_false] using hl⟩
  have hencl : EnclosesAll X (fun p ↦ (diskSemi p).toSet) 𝒪 := by
    rw [enclosesAll_iff]
    intro x hx
    rw [Finset.mem_singleton.mp hx, hunion, isEnclosed_iff_mem_filledHull,
      TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    exact ⟨Metric.mem_closedBall_self zero_le_one, by simp⟩
  exact ⟨X, 𝒪, ⟨0, Finset.mem_singleton_self 0⟩, hcard, hpw, hencl,
    one_le_enclosingOpt_of_nonempty ⟨0, Finset.mem_singleton_self 0⟩ ⟨𝒪, Finset.Subset.rfl, hencl⟩⟩

end CurveWitness

end Papers.arxiv_2402_17322
