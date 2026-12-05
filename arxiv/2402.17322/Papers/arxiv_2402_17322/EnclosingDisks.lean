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

public import Papers.arxiv_2402_17322.CurveChordGraph
public import Papers.arxiv_2402_17322.CurveUnwinding
public import Papers.arxiv_2402_17322.DiskUnionComplexity

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2402_17322.PolygonalWinding

/-!
# Polynomial-Time `O(log n)`-Approximation for Enclosing Points with Disks

This module assembles the Appendix B LP-rounding pipeline for planar disks of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`, `main.tex:553-558`), unconditionally
under standard Lean axioms:

1. **Non-redundant disk semicircle chord graph**: filters valid disks avoiding `X`, deduplicates
   inclusion-redundant disks (`nonRedundantDisks`), and forms `curveChordGraph` on the
   `2`-intersecting semicircle family `diskSemi`, where `|arcIntWind| ≤ 1` uniformly
   (`abs_arcIntWind_diskSemi_subarc_le_one`).
2. **LP feasibility & `O(OPT)` bound**: replaces any optimal disk subset `S*` by maximal disks in
   `nonRedundantDisks (validDisks X 𝒪)` and embeds the `≤ 16 |S*|` outer-face semicircle
   circulation (`exists_disk_outerFace_circulation`).
3. **Flow decomposition, curve unwinding (`s = 2`), and derandomized rounding
   (`enclosingDisksAlg`)**: runs `solveCirculationLP`, decomposes into cycles
   (`exists_flowDecompose`), unwinds into simple Jordan curve cycles (`exists_unwindCurveCycle`),
   and rounds deterministically via `derandomizedRound` (`Cslib.PessimisticEstimator.greedy`).
4. **Headline Theorem 4 (`thm_enclosing_disks`, `main.tex:555-558`)**: proves feasibility, the
   `O(log n)` approximation guarantee, and the polynomial step bound `enclosingDisksSteps ≤
   diskPolySteps (X.card + 𝒪.card)`, together with an unconditional non-degenerate 4-disk witness
   (`witness_enclosing_disks`).
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Finset Set

section DiskAlgorithm

/-- Disks in `𝒪` that avoid every point in `X`. -/
noncomputable def validDisks (X : Finset ℂ) (𝒪 : Finset ClosedDisk) : Finset ClosedDisk := by
  classical
  exact 𝒪.filter fun d ↦ ∀ x ∈ X, x ∉ d.toSet

/-- Constant factor in the `O(log n)` approximation bound of Theorem 4 (`main.tex:555-558`). -/
def diskApproxConst : ℕ := 9792

/-- Explicit polynomial upper bound on the step count of `enclosingDisksAlg` in terms of
`n = |X| + |𝒪|`. -/
def diskPolySteps (n : ℕ) : ℕ := 200000 * (12 * (n + 2) ^ 2) ^ 19

/-- Collect the distinct host disks used by a list of semicircle `CurveSubarc`s. -/
noncomputable def disksOfCycle (P : List (CurveSubarc (ClosedDisk × Bool)))
    : Finset ClosedDisk := by
  classical
  exact (P.map fun ch ↦ ch.idx.1).toFinset

private theorem card_disksOfCycle_le (P : List (CurveSubarc (ClosedDisk × Bool))) :
    (disksOfCycle P).card ≤ P.length := by
  classical
  unfold disksOfCycle
  exact (List.toFinset_card_le _).trans (by simp)

private theorem disksOfCycle_subset {L₀ : Finset ClosedDisk}
    {P : List (CurveSubarc (ClosedDisk × Bool))} (hP : ∀ ch ∈ P, ch.idx.1 ∈ L₀) :
    disksOfCycle P ⊆ L₀ := by
  classical
  intro d hd
  obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  exact hP ch hch

private theorem curveCycleTrace_subset_disksOfCycle (P : List (CurveSubarc (ClosedDisk × Bool))) :
    curveCycleTrace diskSemi P ⊆ unionObjects ClosedDisk.toSet (disksOfCycle P) := by
  classical
  intro z hz
  obtain ⟨ch, hch, hzch⟩ := mem_curveCycleTrace_iff.mp hz
  refine mem_unionObjects_iff.mpr ⟨ch.idx.1, ?_,
    diskSemi_toSet_subset_disk ch.idx (CurveSubarc.toSet_subset diskSemi ch hzch)⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨ch, hch, rfl⟩)

private theorem curveArrVerts_mono {ι : Type*} {s : ℕ} {S₁ S₂ : Finset ι}
    {curve : ι → PlanarCurve} (hsub : S₁ ⊆ S₂) (hpw₁ : PairwiseInterBound s S₁ curve)
    (hpw₂ : PairwiseInterBound s S₂ curve) :
    curveArrVerts S₁ curve hpw₁ ⊆ curveArrVerts S₂ curve hpw₂ := by
  intro z hz
  rw [mem_curveArrVerts_iff hpw₂]
  rcases (mem_curveArrVerts_iff hpw₁).mp hz with
    ⟨i, hi, hend⟩ | ⟨i, hi, j, hj, hne, hmem⟩
  · exact Or.inl ⟨i, hsub hi, hend⟩
  · exact Or.inr ⟨i, hsub hi, j, hsub hj, hne, hmem⟩

private theorem disk_wind_antisymm (X : Finset ℂ) (𝒪 : Finset ClosedDisk) :
    let L₀ := nonRedundantDisks (validDisks X 𝒪)
    let S_semi := L₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw := diskSemi_pairwiseInterBound L₀ (nonRedundantDisks_center_injOn (validDisks X 𝒪))
    (curveChordGraph S_semi diskSemi hpw).IsAntisymmWinding
      (fun (q : ↥X) (e : ↥(curveChordEdgeSet S_semi diskSemi hpw)) ↦
        arcIntWind (e.1.toPlanarCurve diskSemi).gamma 0 1 q.1) := by
  classical
  intro L₀ S_semi hpw
  have havoid : ∀ (q : ↥X) (e : ↥(curveChordEdgeSet S_semi diskSemi hpw)),
      q.1 ∉ (e.1.toPlanarCurve diskSemi).toSet := by
    intro q e hmem
    have hidx : e.1.idx ∈ S_semi := (curveChordEdgeSet_endpoints_mem hpw e.2).1
    have hd_L0 : e.1.idx.1 ∈ L₀ := (Finset.mem_product.mp hidx).1
    have hd_val : e.1.idx.1 ∈ validDisks X 𝒪 := nonRedundantDisks_subset _ hd_L0
    have hnot := (Finset.mem_filter.mp hd_val).2 q.1 q.2
    exact hnot (diskSemi_toSet_subset_disk e.1.idx (CurveSubarc.toSet_subset diskSemi e.1 hmem))
  exact
    { rev_neg := fun q e ↦ by
        rw [curveChordGraph_rev_val]
        exact e.1.arcIntWind_rev diskSemi (havoid q e)
      abs_le_one := fun q e ↦ abs_arcIntWind_diskSemi_subarc_le_one e.1 (havoid q e) }

/-- Deterministic polynomial-time `O(log n)`-approximation algorithm for `Enclosing-All-Points`
with planar disks (`main.tex:553-558`): solves the semicircle chord-circulation LP via
`solveCirculationLP`, decomposes into cycles (`exists_flowDecompose`), unwinds each cycle into
simple Jordan curve cycles (`exists_unwindCurveCycle`), applies Raghavan pessimistic-estimator
derandomized rounding (`derandomizedRound`), and outputs the union of host disks. -/
noncomputable def enclosingDisksAlg (X : Finset ℂ) (𝒪 : Finset ClosedDisk) : Finset ClosedDisk := by
  classical
  exact if X = ∅ then ∅
  else
    let L₀ := nonRedundantDisks (validDisks X 𝒪)
    let S_semi := L₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw := diskSemi_pairwiseInterBound L₀ (nonRedundantDisks_center_injOn (validDisks X 𝒪))
    let G := curveChordGraph S_semi diskSemi hpw
    let wind : ↥X → ↥(curveChordEdgeSet S_semi diskSemi hpw) → ℤ :=
      fun q e ↦ arcIntWind (e.1.toPlanarCurve diskSemi).gamma 0 1 q.1
    match G.solveCirculationLP wind with
    | none => ∅
    | some x =>
      if hx : G.IsCirculation x then
        let decomp := Classical.choose (G.exists_flowDecompose hx)
        let unwindCycle : G.DirectedCycle → List (List (CurveSubarc (ClosedDisk × Bool))) :=
          fun C ↦ Classical.choose (exists_unwindCurveCycle hpw (C.edges.map Subtype.val)
            (fun ch hch ↦ by
              obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
              exact (curveChordEdgeSet_endpoints_mem hpw e.2).1)
            (curveChordGraph_cycle_isClosed hpw C))
        let items : List (List (CurveSubarc (ClosedDisk × Bool)) × ℝ) :=
          (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
        let covers : ↥X → List (CurveSubarc (ClosedDisk × Bool)) × ℝ → Prop :=
          fun q it ↦ curveCycleWind diskSemi it.1 q.1 ≠ 0
        let chosen := derandomizedRound items (fun it ↦ it.2)
          (fun it ↦ ((disksOfCycle it.1).card : ℝ)) covers
        chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅
      else ∅

/-- Total arithmetic / oracle step count performed by `enclosingDisksAlg`: ellipsoid LP steps
(`solveCirculationLPSteps`), flow decomposition (`|E|`), cycle unwinding (`36 |E| |V|`), and
pessimistic-estimator derandomized rounding (`36 |E| |V| |X|`). -/
noncomputable def enclosingDisksSteps (X : Finset ℂ) (𝒪 : Finset ClosedDisk) : ℕ := by
  classical
  exact if X = ∅ then 0
  else
    let L₀ := nonRedundantDisks (validDisks X 𝒪)
    let S_semi := L₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw := diskSemi_pairwiseInterBound L₀ (nonRedundantDisks_center_injOn (validDisks X 𝒪))
    let V := ↥(curveArrVerts S_semi diskSemi hpw)
    let E := ↥(curveChordEdgeSet S_semi diskSemi hpw)
    PairedDigraph.solveCirculationLPSteps V E + Fintype.card E +
      36 * Fintype.card E * Fintype.card V * (X.card + 1)

private theorem list_sum_map_intCast_d {α : Type*} (L : List α) (f : α → ℤ) :
    (L.map fun a ↦ (f a : ℝ)).sum = ((L.map f).sum : ℝ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem list_sum_map_le_d {α : Type*} (L : List α) (f g : α → ℝ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith [h a List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)]

private theorem card_foldr_union_le_d {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ L : List α, (L.foldr (fun a acc ↦ f a ∪ acc) ∅).card ≤ (L.map fun a ↦ (f a).card).sum
  | [] => by simp
  | a :: t => by
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_foldr_union_le_d f t) _)

private theorem foldr_union_subset_d {α β : Type*} [DecidableEq β] {f : α → Finset β}
    {B : Finset β} :
    ∀ L : List α, (∀ a ∈ L, f a ⊆ B) → L.foldr (fun a acc ↦ f a ∪ acc) ∅ ⊆ B
  | [], _ => Finset.empty_subset _
  | a :: t, h => by
    simp only [List.foldr_cons]
    exact Finset.union_subset (h a List.mem_cons_self)
      (foldr_union_subset_d t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem subset_foldr_union_of_mem_d {α β : Type*} [DecidableEq β] {f : α → Finset β} :
    ∀ {L : List α} {a : α}, a ∈ L → f a ⊆ L.foldr (fun x acc ↦ f x ∪ acc) ∅
  | [], _, h => by simp at h
  | b :: t, a, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact Finset.subset_union_left
    · exact (subset_foldr_union_of_mem_d ht).trans Finset.subset_union_right

private theorem sum_flatten_map_real_d {α β : Type*} (L : List α) (g : α → List β) (f : β → ℝ) :
    ((L.map g).flatten.map f).sum = (L.map fun a ↦ ((g a).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih,
      List.sum_cons]

private theorem diskSteps_arith (B V E X : ℕ) (hB : 48 ≤ B) (hV : V ≤ B) (hE : E ≤ 2 * B ^ 3)
    (hX : X + 1 ≤ B) :
    (Nat.log 2 E + 3) * (2 * E * (E + 1) * (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2)) +
      E + 36 * E * V * (X + 1) ≤ 200000 * B ^ 19 := by
  have hB3_ge : 3 ≤ B ^ 3 := by
    calc (3 : ℕ) ≤ 48 ^ 3 := by norm_num
      _ ≤ B ^ 3 := Nat.pow_le_pow_left hB 3
  have hE1 : E + 1 ≤ 3 * B ^ 3 := by omega
  have hV1 : V + 1 ≤ 2 * B := by omega
  have hA : Nat.log 2 E + 3 ≤ 3 * B ^ 3 := by
    have := (Nat.log_le_self 2 E).trans hE; omega
  have hB2 : 2 * E * (E + 1) ≤ 12 * B ^ 6 := by
    calc 2 * E * (E + 1)
        ≤ 2 * (2 * B ^ 3) * (3 * B ^ 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hE) hE1
      _ = 12 * B ^ 6 := by ring
  have hM : 16 * (E + 1) ^ 3 * (V + 1) ≤ 864 * B ^ 10 := by
    calc 16 * (E + 1) ^ 3 * (V + 1)
        ≤ 16 * (3 * B ^ 3) ^ 3 * (2 * B) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hE1 3)) hV1
      _ = 864 * B ^ 10 := by ring
  have hC : Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2 ≤ 865 * B ^ 10 := by
    have h10 : 2 ≤ B ^ 10 := le_trans (by omega) (Nat.le_self_pow (by omega) B)
    have hlog := (Nat.log_le_self 2 _).trans hM
    calc Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2
        ≤ 864 * B ^ 10 + B ^ 10 := Nat.add_le_add hlog h10
      _ = 865 * B ^ 10 := by ring
  have hlp : (Nat.log 2 E + 3) * (2 * E * (E + 1) *
      (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2)) ≤ 190000 * B ^ 19 := by
    calc (Nat.log 2 E + 3) * (2 * E * (E + 1) * (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2))
        ≤ (3 * B ^ 3) * (12 * B ^ 6 * (865 * B ^ 10)) :=
          Nat.mul_le_mul hA (Nat.mul_le_mul hB2 hC)
      _ = 31140 * B ^ 19 := by ring
      _ ≤ 190000 * B ^ 19 := Nat.mul_le_mul_right (B ^ 19) (by omega)
  have htail : E + 36 * E * V * (X + 1) ≤ 10000 * B ^ 19 := by
    have h1 : 36 * E * V * (X + 1) ≤ 72 * B ^ 5 := by
      calc 36 * E * V * (X + 1)
          ≤ 36 * (2 * B ^ 3) * B * B :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 36 hE) hV) hX
        _ = 72 * B ^ 5 := by ring
    have hpow3 : B ^ 3 ≤ B ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow5 : B ^ 5 ≤ B ^ 19 := Nat.pow_le_pow_right (by omega) (by omega)
    calc E + 36 * E * V * (X + 1)
        ≤ 2 * B ^ 3 + 72 * B ^ 5 := Nat.add_le_add hE h1
      _ ≤ 2 * B ^ 19 + 72 * B ^ 19 :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hpow3) (Nat.mul_le_mul_left 72 hpow5)
      _ = 74 * B ^ 19 := by ring
      _ ≤ 10000 * B ^ 19 := Nat.mul_le_mul_right (B ^ 19) (by omega)
  calc (Nat.log 2 E + 3) * (2 * E * (E + 1) * (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2)) +
        E + 36 * E * V * (X + 1)
      = (Nat.log 2 E + 3) * (2 * E * (E + 1) * (Nat.log 2 (16 * (E + 1) ^ 3 * (V + 1)) + 2)) +
        (E + 36 * E * V * (X + 1)) := by ring
    _ ≤ 190000 * B ^ 19 + 10000 * B ^ 19 := Nat.add_le_add hlp htail
    _ = 200000 * B ^ 19 := by ring

private theorem enclosingDisksSteps_le (X : Finset ℂ) (𝒪 : Finset ClosedDisk) :
    enclosingDisksSteps X 𝒪 ≤ diskPolySteps (X.card + 𝒪.card) := by
  classical
  unfold enclosingDisksSteps diskPolySteps
  split_ifs with hX
  · exact Nat.zero_le _
  · set L₀ := nonRedundantDisks (validDisks X 𝒪)
    set S_semi := L₀ ×ˢ (Finset.univ : Finset Bool)
    set hpw := diskSemi_pairwiseInterBound L₀ (nonRedundantDisks_center_injOn (validDisks X 𝒪))
    set n := X.card + 𝒪.card
    set B := 12 * (n + 2) ^ 2
    have hB_ge : 48 ≤ B := by
      have hsq : 4 ≤ (n + 2) ^ 2 := by rw [sq]; nlinarith
      dsimp only [B]; omega
    have hL₀_le : L₀.card ≤ n :=
      ((Finset.card_le_card (nonRedundantDisks_subset _)).trans (Finset.card_filter_le _ _)).trans
        (Nat.le_add_left _ _)
    have hS_le : S_semi.card ≤ 2 * n := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]; omega
    have hV_le : Fintype.card ↥(curveArrVerts S_semi diskSemi hpw) ≤ B := by
      rw [Fintype.card_coe]
      have h1 := card_curveArrVerts_le S_semi diskSemi hpw
      have h2 : S_semi.card ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hS_le 2
      have h3 : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
      have h4 : n ^ 2 ≤ (n + 2) ^ 2 := by rw [sq, sq]; nlinarith
      have h5 : 2 * S_semi.card ≤ 4 * (n + 2) ^ 2 := by rw [sq]; nlinarith
      dsimp only [B]; nlinarith
    have hE_le : Fintype.card ↥(curveChordEdgeSet S_semi diskSemi hpw) ≤ 2 * B ^ 3 := by
      rw [Fintype.card_coe]
      have h1 := card_curveChordEdgeSet_le S_semi diskSemi hpw
      have hV' : (curveArrVerts S_semi diskSemi hpw).card ≤ B := by
        simpa [Fintype.card_coe] using hV_le
      have hS_B : S_semi.card ≤ B := by
        have : 2 * n ≤ 12 * (n + 2) ^ 2 := by rw [sq]; nlinarith
        dsimp only [B]; omega
      calc (curveChordEdgeSet S_semi diskSemi hpw).card
          ≤ 2 * S_semi.card * (curveArrVerts S_semi diskSemi hpw).card ^ 2 := h1
        _ ≤ 2 * B * B ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hS_B) (Nat.pow_le_pow_left hV' 2)
        _ = 2 * B ^ 3 := by ring
    have hX1_le : X.card + 1 ≤ B := by
      have : X.card + 1 ≤ 12 * (n + 2) ^ 2 := by rw [sq]; dsimp only [n]; nlinarith
      dsimp only [B]; omega
    dsimp only
    rw [PairedDigraph.solveCirculationLPSteps_eq]
    exact diskSteps_arith B _ _ X.card hB_ge hV_le hE_le hX1_le

/-- **Headline Theorem 4 (`main.tex:555-558`)**:
For every finite point set `X ⊆ ℂ` and finite family `𝒪` of closed Euclidean disks in the plane, if
some subset of `𝒪` encloses all points of `X`, then `enclosingDisksAlg X 𝒪` returns a feasible
subset `S_out ⊆ 𝒪` enclosing all points of `X` with cardinality at most
`diskApproxConst * Real.log (X.card + 𝒪.card + 2) * enclosingOpt X ClosedDisk.toSet 𝒪`, running in
at most `diskPolySteps (X.card + 𝒪.card)` steps. -/
theorem thm_enclosing_disks (X : Finset ℂ) (𝒪 : Finset ClosedDisk)
    (hfeas : ∃ S ⊆ 𝒪, EnclosesAll X ClosedDisk.toSet S) :
    let S_out := enclosingDisksAlg X 𝒪
    S_out ⊆ 𝒪 ∧
    EnclosesAll X ClosedDisk.toSet S_out ∧
    (S_out.card : ℝ) ≤
      (diskApproxConst : ℝ) * Real.log ((X.card + 𝒪.card : ℝ) + 2) *
        (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ) ∧
    enclosingDisksSteps X 𝒪 ≤ diskPolySteps (X.card + 𝒪.card) := by
  classical
  dsimp only
  by_cases hX : X = ∅
  · subst hX
    have halg : enclosingDisksAlg ∅ 𝒪 = ∅ := by unfold enclosingDisksAlg; simp
    rw [halg]
    refine ⟨Finset.empty_subset _, by rw [enclosesAll_iff]; simp, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      have hlog : 0 ≤ Real.log ((0 + 𝒪.card : ℝ) + 2) :=
        Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) 𝒪.card])
      positivity
    · exact enclosingDisksSteps_le ∅ 𝒪
  · have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX
    -- Step 1: Optimal subset `Sstar ⊆ 𝒪`, lifted to maximal disks `Sstar' ⊆ L₀`.
    obtain ⟨Sstar, hSstar_sub, hSstar_encl, hSstar_card⟩ := exists_enclosingOpt_witness hfeas
    let L := validDisks X 𝒪
    let L₀ := nonRedundantDisks L
    let S_semi := L₀ ×ˢ (Finset.univ : Finset Bool)
    let hpw : PairwiseInterBound 2 S_semi diskSemi :=
      diskSemi_pairwiseInterBound L₀ (nonRedundantDisks_center_injOn L)
    let G := curveChordGraph S_semi diskSemi hpw
    let wind : ↥X → ↥(curveChordEdgeSet S_semi diskSemi hpw) → ℤ :=
      fun q e ↦ arcIntWind (e.1.toPlanarCurve diskSemi).gamma 0 1 q.1
    have hL_sub_𝒪 : L ⊆ 𝒪 := Finset.filter_subset _ _
    have hL₀_sub_L : L₀ ⊆ L := nonRedundantDisks_subset L
    have hL_avoid : ∀ d ∈ L, ∀ x ∈ X, x ∉ d.toSet := fun d hd ↦ (Finset.mem_filter.mp hd).2
    have hSstar_L : Sstar ⊆ L := fun d hd ↦ Finset.mem_filter.mpr ⟨hSstar_sub hd, fun x hx hxd ↦
      ((enclosesAll_iff.mp hSstar_encl) x hx).notMem (mem_unionObjects_iff.mpr ⟨d, hd, hxd⟩)⟩
    -- Lift each `d ∈ Sstar` to a maximal disk `f d ∈ L₀` with `d.toSet ⊆ (f d).toSet`.
    let f : ClosedDisk → ClosedDisk := fun d ↦
      if h : d ∈ L then Classical.choose (exists_mem_nonRedundantDisks_supset h) else d
    have hf_spec : ∀ d ∈ Sstar, f d ∈ L₀ ∧ d.toSet ⊆ (f d).toSet := fun d hd ↦ by
      have hdL : d ∈ L := hSstar_L hd
      simpa only [f, dite_eq_left hdL] using
        Classical.choose_spec (exists_mem_nonRedundantDisks_supset hdL)
    let Sstar' : Finset ClosedDisk := Sstar.image f
    have hSstar'_L₀ : Sstar' ⊆ L₀ := fun d hd ↦ by
      obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
      exact (hf_spec d₀ hd₀).1
    have hSstar'_card : Sstar'.card ≤ Sstar.card := Finset.card_image_le
    have hSstar'_encl : EnclosesAll X ClosedDisk.toSet Sstar' := by
      rw [enclosesAll_iff]
      intro x hx
      have hsub : unionObjects ClosedDisk.toSet Sstar ⊆ unionObjects ClosedDisk.toSet Sstar' := by
        intro z hz
        obtain ⟨d, hd, hzd⟩ := mem_unionObjects_iff.mp hz
        exact mem_unionObjects_iff.mpr ⟨f d, Finset.mem_image_of_mem f hd, (hf_spec d hd).2 hzd⟩
      have hnot : x ∉ unionObjects ClosedDisk.toSet Sstar' := fun hm ↦ by
        obtain ⟨d, hd, hxd⟩ := mem_unionObjects_iff.mp hm
        exact hL_avoid d (hL₀_sub_L (hSstar'_L₀ hd)) x hx hxd
      exact ((enclosesAll_iff.mp hSstar_encl) x hx).mono hsub hnot
    -- Step 2: Embed the `≤ 16 |Sstar'|` disk outer-face circulation into `G`.
    obtain ⟨chords, hch_spec, hch_card, hch_div, hch_wind⟩ :=
      exists_disk_outerFace_circulation Sstar'
    let S₀' := nonRedundantDisks Sstar'
    let S_semi' := S₀' ×ˢ (Finset.univ : Finset Bool)
    let hpw' := diskSemi_pairwiseInterBound S₀' (nonRedundantDisks_center_injOn Sstar')
    have hS_semi'_sub : S_semi' ⊆ S_semi :=
      Finset.product_subset_product_left ((nonRedundantDisks_subset Sstar').trans hSstar'_L₀)
    have hV'_sub : curveArrVerts S_semi' diskSemi hpw' ⊆ curveArrVerts S_semi diskSemi hpw :=
      curveArrVerts_mono hS_semi'_sub hpw' hpw
    have hch_in_E : ∀ ch ∈ chords, ch ∈ curveChordEdgeSet S_semi diskSemi hpw := fun ch hch ↦
      mem_curveChordEdgeSet_of_verts hpw (hS_semi'_sub (hch_spec ch hch).1)
        (hV'_sub (hch_spec ch hch).2.1) (hV'_sub (hch_spec ch hch).2.2)
    let xStar : ↥(curveChordEdgeSet S_semi diskSemi hpw) → ℝ :=
      fun e ↦ if e.1 ∈ chords then 1 else 0
    have hxStar_sum : ∑ e : ↥(curveChordEdgeSet S_semi diskSemi hpw), xStar e =
        (chords.card : ℝ) := by
      dsimp only [xStar]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      refine Finset.card_bij (fun e _ ↦ e.1)
        (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ch hch ↦ ⟨⟨ch, hch_in_E ch hch⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩)
    have hxStar_feas : G.IsLPFeasible wind xStar := by
      rw [PairedDigraph.isLPFeasible_iff]
      refine ⟨fun e ↦ by dsimp only [xStar]; split_ifs <;> norm_num, ?_, ?_⟩
      · intro v
        rw [G.div_eq_dotProduct]
        have hsum_cast : G.divVec v ⬝ᵥ xStar =
            ((∑ ch ∈ chords, ((if ch.src diskSemi = v.1 then (1 : ℤ) else 0) -
              (if ch.dst diskSemi = v.1 then 1 else 0)) : ℤ) : ℝ) := by
          have h1 : G.divVec v ⬝ᵥ xStar =
              ∑ e ∈ Finset.univ.filter (fun e : ↥(curveChordEdgeSet S_semi diskSemi hpw) ↦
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
              have hsrc : G.src e = v ↔ e.1.src diskSemi = v.1 := by
                rw [Subtype.ext_iff, curveChordGraph_src_val]
              have hdst : G.dst e = v ↔ e.1.dst diskSemi = v.1 := by
                rw [Subtype.ext_iff, curveChordGraph_dst_val]
              simp only [hsrc, hdst, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero])
        rw [hsum_cast, hch_div v.1, Int.cast_zero]
      · intro q
        have hw1 : ∑ e : ↥(curveChordEdgeSet S_semi diskSemi hpw), (wind q e : ℝ) * xStar e =
            ((∑ ch ∈ chords, arcIntWind (ch.toPlanarCurve diskSemi).gamma 0 1 q.1 : ℤ) : ℝ) := by
          have h1 : ∑ e : ↥(curveChordEdgeSet S_semi diskSemi hpw), (wind q e : ℝ) * xStar e =
              ∑ e ∈ Finset.univ.filter (fun e : ↥(curveChordEdgeSet S_semi diskSemi hpw) ↦
                e.1 ∈ chords), (wind q e : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ ↦ by dsimp only [xStar]; split_ifs <;> simp
          rw [h1, Int.cast_sum]
          refine Finset.sum_bij (fun e _ ↦ e.1)
            (fun e he ↦ (Finset.mem_filter.mp he).2)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun ch hch ↦ ⟨⟨ch, hch_in_E ch hch⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hch⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hw1, hch_wind q.1 ((enclosesAll_iff.mp hSstar'_encl) q.1 q.2), Int.cast_one]
    -- Step 3: Run LP solver, flow decomposition, curve unwinding (`s = 2`), and rounding.
    obtain ⟨x, hlp_eq, hx_circ, hx_wind, hx_cost⟩ :=
      G.solveCirculationLP_spec (disk_wind_antisymm X 𝒪) hxStar_feas
    have halg_eq : enclosingDisksAlg X 𝒪 =
        let decomp := Classical.choose (G.exists_flowDecompose hx_circ)
        let unwindCycle : G.DirectedCycle → List (List (CurveSubarc (ClosedDisk × Bool))) :=
          fun C ↦ Classical.choose (exists_unwindCurveCycle hpw (C.edges.map Subtype.val)
            (fun ch hch ↦ by
              obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
              exact (curveChordEdgeSet_endpoints_mem hpw e.2).1)
            (curveChordGraph_cycle_isClosed hpw C))
        let items : List (List (CurveSubarc (ClosedDisk × Bool)) × ℝ) :=
          (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
        let covers : ↥X → List (CurveSubarc (ClosedDisk × Bool)) × ℝ → Prop :=
          fun q it ↦ curveCycleWind diskSemi it.1 q.1 ≠ 0
        let chosen := derandomizedRound items (fun it ↦ it.2)
          (fun it ↦ ((disksOfCycle it.1).card : ℝ)) covers
        chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅ := by
      unfold enclosingDisksAlg
      simp only [ite_eq_right hX, L, L₀, S_semi, G, hlp_eq, dite_eq_left hx_circ]
    let decomp := Classical.choose (G.exists_flowDecompose hx_circ)
    obtain ⟨-, hdecomp_pos, -, hdecomp_cost, hdecomp_wind⟩ :=
      Classical.choose_spec (G.exists_flowDecompose hx_circ)
    let unwindCycle : G.DirectedCycle → List (List (CurveSubarc (ClosedDisk × Bool))) :=
      fun C ↦ Classical.choose (exists_unwindCurveCycle hpw (C.edges.map Subtype.val)
        (fun ch hch ↦ by
          obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
          exact (curveChordEdgeSet_endpoints_mem hpw e.2).1)
        (curveChordGraph_cycle_isClosed hpw C))
    have hunwind_spec : ∀ C : G.DirectedCycle,
        (∀ P ∈ unwindCycle C, IsSimpleCurveCycle diskSemi P) ∧
        (∀ P ∈ unwindCycle C, curveCycleTrace diskSemi P ⊆
          curveCycleTrace diskSemi (C.edges.map Subtype.val)) ∧
        (∀ P ∈ unwindCycle C, ∀ ch ∈ P, ch.idx ∈ (C.edges.map Subtype.val).map CurveSubarc.idx) ∧
        (∀ z, z ∉ curveCycleTrace diskSemi (C.edges.map Subtype.val) →
          curveCycleWind diskSemi (C.edges.map Subtype.val) z =
            ((unwindCycle C).map fun P ↦ curveCycleWind diskSemi P z).sum) ∧
        ((unwindCycle C).map List.length).sum ≤ curveUnwindBound 2 (C.edges.map Subtype.val).length
        := fun C ↦ Classical.choose_spec (exists_unwindCurveCycle hpw (C.edges.map Subtype.val)
          (fun ch hch ↦ by
            obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
            exact (curveChordEdgeSet_endpoints_mem hpw e.2).1)
          (curveChordGraph_cycle_isClosed hpw C))
    let items : List (List (CurveSubarc (ClosedDisk × Bool)) × ℝ) :=
      (decomp.map fun p ↦ (unwindCycle p.1).map fun P ↦ (P, p.2)).flatten
    let covers : ↥X → List (CurveSubarc (ClosedDisk × Bool)) × ℝ → Prop :=
      fun q it ↦ curveCycleWind diskSemi it.1 q.1 ≠ 0
    let chosen := derandomizedRound items (fun it ↦ it.2)
      (fun it ↦ ((disksOfCycle it.1).card : ℝ)) covers
    have hitem_props : ∀ it ∈ items,
        0 < it.2 ∧ IsSimpleCurveCycle diskSemi it.1 ∧ ∀ ch ∈ it.1, ch.idx.1 ∈ L₀ := by
      intro it hit
      obtain ⟨ys, hys, hit_ys⟩ := List.mem_flatten.mp hit
      obtain ⟨⟨C, w⟩, hCw, rfl⟩ := List.mem_map.mp hys
      obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hit_ys
      refine ⟨hdecomp_pos (C, w) hCw, (hunwind_spec C).1 P hP, fun ch hch ↦ ?_⟩
      have hidx := (hunwind_spec C).2.2.1 P hP ch hch
      obtain ⟨ch', hch', heq⟩ := List.mem_map.mp hidx
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch'
      have hmem := (curveChordEdgeSet_endpoints_mem hpw e.2).1
      rw [heq] at hmem
      exact (Finset.mem_product.mp hmem).1
    have hitems_cov : ∀ q : ↥X,
        (1 : ℝ) ≤ (items.map fun it ↦ if covers q it then it.2 else 0).sum := by
      intro q
      have hq_not_C : ∀ C : G.DirectedCycle,
          q.1 ∉ curveCycleTrace diskSemi (C.edges.map Subtype.val) := by
        intro C hm
        obtain ⟨ch, hch, hqch⟩ := mem_curveCycleTrace_iff.mp hm
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hch
        have hmem := (curveChordEdgeSet_endpoints_mem hpw e.2).1
        exact hL_avoid e.1.idx.1 (hL₀_sub_L (Finset.mem_product.mp hmem).1) q.1 q.2
          (diskSemi_toSet_subset_disk e.1.idx (CurveSubarc.toSet_subset diskSemi e.1 hqch))
      have h1 : (1 : ℝ) ≤ (decomp.map fun p ↦
          p.2 * (p.1.edges.map fun e ↦ (wind q e : ℝ)).sum).sum := by
        rw [hdecomp_wind (fun e ↦ (wind q e : ℝ))]
        exact hx_wind q
      refine h1.trans ?_
      rw [sum_flatten_map_real_d]
      refine list_sum_map_le_d decomp _ _ fun ⟨C, w⟩ hCw ↦ ?_
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      have hcw_eq : (C.edges.map fun e ↦ (wind q e : ℝ)).sum =
          (curveCycleWind diskSemi (C.edges.map Subtype.val) q.1 : ℝ) := by
        rw [list_sum_map_intCast_d]
        congr 1
        have hcw : ∀ xs : List ↥(curveChordEdgeSet S_semi diskSemi hpw),
            curveCycleWind diskSemi (xs.map Subtype.val) q.1 = (xs.map fun e ↦ wind q e).sum :=
          fun xs ↦ by
            induction xs with
            | nil => rw [List.map_nil, curveCycleWind_nil]; rfl
            | cons e t iht =>
              rw [List.map_cons, curveCycleWind_cons, List.map_cons, List.sum_cons, iht]
        exact (hcw C.edges).symm
      rw [hcw_eq, (hunwind_spec C).2.2.2.1 q.1 (hq_not_C C), ← list_sum_map_intCast_d,
        List.map_map]
      have hle_sum : (((unwindCycle C).map fun P ↦ (curveCycleWind diskSemi P q.1 : ℝ)).sum) ≤
          ((unwindCycle C).map fun P ↦ if curveCycleWind diskSemi P q.1 ≠ 0 then (1 : ℝ) else 0).sum
          := by
        refine list_sum_map_le_d (unwindCycle C) _ _ fun P hP ↦ ?_
        by_cases h0 : curveCycleWind diskSemi P q.1 = 0
        · simp [h0]
        · rw [ite_eq_left h0]
          have hqP : q.1 ∉ curveCycleTrace diskSemi P := fun h ↦
            hq_not_C C ((hunwind_spec C).2.1 P hP h)
          have habs := ((hunwind_spec C).1 P hP).abs_curveCycleWind_le_one hqP
          have hle1 : curveCycleWind diskSemi P q.1 ≤ 1 := (abs_le.mp habs).2
          exact_mod_cast hle1
      have hmul : w * ((unwindCycle C).map fun P ↦
            if curveCycleWind diskSemi P q.1 ≠ 0 then (1 : ℝ) else 0).sum =
          ((unwindCycle C).map fun P ↦ if covers q (P, w) then w else 0).sum := by
        rw [← List.sum_map_mul_left]
        congr 1; refine List.map_congr_left fun P _ ↦ by dsimp only [covers]; split_ifs <;> ring
      dsimp only [Function.comp_def]
      rw [← hmul]
      nlinarith
    have hitems_cost : (items.map fun it ↦ it.2 * ((disksOfCycle it.1).card : ℝ)).sum ≤
        36 * ∑ e : ↥(curveChordEdgeSet S_semi diskSemi hpw), x e := by
      rw [sum_flatten_map_real_d, ← hdecomp_cost, ← List.sum_map_mul_left]
      refine list_sum_map_le_d decomp _ _ fun ⟨C, w⟩ hCw ↦ ?_
      have hw_pos : 0 < w := hdecomp_pos (C, w) hCw
      rw [List.map_map]
      have hmul : ((unwindCycle C).map fun P ↦ w * ((disksOfCycle P).card : ℝ)).sum =
          w * ((unwindCycle C).map fun P ↦ ((disksOfCycle P).card : ℝ)).sum :=
        List.sum_map_mul_left _ _ _
      change ((unwindCycle C).map fun P ↦ w * ((disksOfCycle P).card : ℝ)).sum ≤ _
      rw [hmul]
      have hcard_sum : ((unwindCycle C).map fun P ↦ ((disksOfCycle P).card : ℝ)).sum ≤
          (((unwindCycle C).map List.length).sum : ℝ) := by
        have haux : ∀ Ps : List (List (CurveSubarc (ClosedDisk × Bool))),
            (Ps.map fun P ↦ ((disksOfCycle P).card : ℝ)).sum ≤ ((Ps.map List.length).sum : ℝ) := by
          intro Ps
          induction Ps with
          | nil => simp
          | cons P t ih =>
            simp only [List.map_cons, List.sum_cons, Nat.cast_add]
            have : ((disksOfCycle P).card : ℝ) ≤ (P.length : ℝ) := by
              exact_mod_cast card_disksOfCycle_le P
            linarith
        exact haux (unwindCycle C)
      have hunw_len : (((unwindCycle C).map List.length).sum : ℝ) ≤ 36 * (C.edges.length : ℝ) := by
        have hnat : ((unwindCycle C).map List.length).sum ≤ 36 * C.edges.length :=
          (hunwind_spec C).2.2.2.2.trans (by
            simpa [List.length_map] using curveUnwindBound_le_mul 2 C.edges.length)
        exact_mod_cast hnat
      nlinarith
    obtain ⟨hch_sub, hch_cov, hch_cost⟩ := derandomizedRound_spec items (fun it ↦ it.2)
      (fun it ↦ ((disksOfCycle it.1).card : ℝ)) covers
      (fun it hit ↦ (hitem_props it hit).1.le) (fun _ _ ↦ Nat.cast_nonneg _) hitems_cov
    rw [halg_eq]
    have hfold_L₀ : chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅ ⊆ L₀ :=
      foldr_union_subset_d chosen fun it hit ↦
        disksOfCycle_subset (hitem_props it (hch_sub it hit)).2.2
    refine ⟨hfold_L₀.trans (hL₀_sub_L.trans hL_sub_𝒪), ?_, ?_, enclosingDisksSteps_le X 𝒪⟩
    · rw [enclosesAll_iff]
      intro x hx
      obtain ⟨it, hit_ch, hcov_it⟩ := hch_cov ⟨x, hx⟩
      have hsimp := (hitem_props it (hch_sub it hit_ch)).2.1
      have htr_sub : curveCycleTrace diskSemi it.1 ⊆
          unionObjects ClosedDisk.toSet (chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅) :=
        (curveCycleTrace_subset_disksOfCycle it.1).trans
          (unionObjects_mono (subset_foldr_union_of_mem_d
            (f := fun it : List (CurveSubarc (ClosedDisk × Bool)) × ℝ ↦ disksOfCycle it.1)
            (L := chosen) hit_ch))
      have hx_not_U : x ∉ unionObjects ClosedDisk.toSet
          (chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅) := fun hmem ↦ by
        obtain ⟨d, hd, hxd⟩ := mem_unionObjects_iff.mp hmem
        exact hL_avoid d (hL₀_sub_L (hfold_L₀ hd)) x hx hxd
      exact (hsimp.isClosed.isEnclosed_of_curveCycleWind_ne_zero
        (fun h ↦ hx_not_U (htr_sub h)) hcov_it).mono htr_sub hx_not_U
    · have hcard_fold :
          ((chosen.foldr (fun it acc ↦ disksOfCycle it.1 ∪ acc) ∅).card : ℝ) ≤
          (chosen.map fun it ↦ ((disksOfCycle it.1).card : ℝ)).sum := by
        have hnat := card_foldr_union_le_d
          (fun it : List (CurveSubarc (ClosedDisk × Bool)) × ℝ ↦ disksOfCycle it.1) chosen
        have hcast : (((chosen.map fun it ↦ (disksOfCycle it.1).card).sum : ℕ) : ℝ) =
            (chosen.map fun it ↦ ((disksOfCycle it.1).card : ℝ)).sum := by
          clear hnat; induction chosen with
          | nil => simp
          | cons a t ih => simp [ih]
        rw [← hcast]; exact_mod_cast hnat
      have hopt1 : (1 : ℝ) ≤ (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ) := by
        exact_mod_cast one_le_enclosingOpt_of_nonempty hXne hfeas
      have hch_real : (chords.card : ℝ) ≤ 16 * (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ) := by
        have h1 : chords.card ≤ 16 * enclosingOpt X ClosedDisk.toSet 𝒪 :=
          hch_card.trans (Nat.mul_le_mul_left 16 (hSstar'_card.trans hSstar_card.le))
        exact_mod_cast h1
      have hx_le : ∑ e : ↥(curveChordEdgeSet S_semi diskSemi hpw), x e ≤
          68 * (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ) := by
        rw [hxStar_sum] at hx_cost
        linarith
      have hitems_le : (items.map fun it ↦ it.2 * ((disksOfCycle it.1).card : ℝ)).sum ≤
          2448 * (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ) := by linarith
      have hitems_nn : 0 ≤ (items.map fun it ↦ it.2 * ((disksOfCycle it.1).card : ℝ)).sum := by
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
      have hconst_cast : (diskApproxConst : ℝ) = 9792 := by unfold diskApproxConst; norm_num
      rw [hconst_cast]
      have hstep1 := hcard_fold.trans hch_cost
      have hstep2 : 2 * Real.log (2 * (Fintype.card ↥X : ℝ) + 2) *
          (items.map fun it ↦ it.2 * ((disksOfCycle it.1).card : ℝ)).sum ≤
          4 * Real.log ((X.card + 𝒪.card : ℝ) + 2) *
          (2448 * (enclosingOpt X ClosedDisk.toSet 𝒪 : ℝ)) := by
        exact mul_le_mul (by linarith) hitems_le hitems_nn (by linarith)
      exact (hstep1.trans hstep2).trans_eq (by ring)

end DiskAlgorithm

/-! ### Unconditional non-degenerate joint-hypothesis witness -/

section DiskWitness

/-- Unconditional non-degenerate witness for `thm_enclosing_disks`: four closed disks of radius
`5 / 4` centered at `(±1, ±1)` strictly avoid and enclose the origin `0`, with `1 ≤
  enclosingOpt`. -/
theorem witness_enclosing_disks :
    ∃ (X : Finset ℂ) (𝒪 : Finset ClosedDisk),
      X.Nonempty ∧
      𝒪.card = 4 ∧
      EnclosesAll X ClosedDisk.toSet 𝒪 ∧
      1 ≤ enclosingOpt X ClosedDisk.toSet 𝒪 := by
  classical
  let v0 : ℂ := ⟨1, -1⟩
  let v1 : ℂ := ⟨1, 1⟩
  let v2 : ℂ := ⟨-1, 1⟩
  let v3 : ℂ := ⟨-1, -1⟩
  let d0 : ClosedDisk := ⟨v0, 5 / 4, by norm_num⟩
  let d1 : ClosedDisk := ⟨v1, 5 / 4, by norm_num⟩
  let d2 : ClosedDisk := ⟨v2, 5 / 4, by norm_num⟩
  let d3 : ClosedDisk := ⟨v3, 5 / 4, by norm_num⟩
  let 𝒪 : Finset ClosedDisk := {d0, d1, d2, d3}
  let X : Finset ℂ := {0}
  have hcard : 𝒪.card = 4 := by
    have h01 : d0 ≠ d1 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.im) h; simp [d0, d1, v0, v1] at this; linarith
    have h02 : d0 ≠ d2 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.re) h; simp [d0, d2, v0, v2] at this; linarith
    have h03 : d0 ≠ d3 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.re) h; simp [d0, d3, v0, v3] at this; linarith
    have h12 : d1 ≠ d2 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.re) h; simp [d1, d2, v1, v2] at this; linarith
    have h13 : d1 ≠ d3 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.im) h; simp [d1, d3, v1, v3] at this; linarith
    have h23 : d2 ≠ d3 := fun h ↦ by
      have := congrArg (fun d ↦ d.center.im) h; simp [d2, d3, v2, v3] at this; linarith
    simp [𝒪, h01, h02, h03, h12, h13, h23]
  have h0_not : (0 : ℂ) ∉ unionObjects ClosedDisk.toSet 𝒪 := by
    intro hm
    obtain ⟨d, hd, h0d⟩ := mem_unionObjects_iff.mp hm
    rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq] at h0d
    have hsq : Complex.normSq (0 - d.center) ≤ d.radius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg (0 - d.center), d.radius_pos]) h0d
    simp only [𝒪, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;>
      (simp [d0, d1, d2, d3, v0, v1, v2, v3, Complex.normSq_apply] at hsq; norm_num at hsq)
  let vs : List ℂ := [v0, v1, v2, v3]
  have htr_sub : polyTrace vs ⊆ unionObjects ClosedDisk.toSet 𝒪 := by
    intro z hz
    rw [polyTrace_eq_biUnion_polyEdges] at hz
    obtain ⟨e, he, hze⟩ := Set.mem_iUnion₂.mp hz
    simp only [vs, polyEdges_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
    rw [segment_eq_image] at hze
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hze
    have hmem_ball : ∀ (d : ClosedDisk) (hd : d ∈ 𝒪),
        Complex.normSq (((1 - t) • e.1 + t • e.2) - d.center) ≤ (5 / 4 : ℝ) ^ 2 →
        (1 - t) • e.1 + t • e.2 ∈ unionObjects ClosedDisk.toSet 𝒪 := fun d hd hsq ↦ by
      refine mem_unionObjects_iff.mpr ⟨d, hd, ?_⟩
      rw [ClosedDisk.toSet_eq, Metric.mem_closedBall, Complex.dist_eq]
      have hrad : d.radius = 5 / 4 := by
        simp only [𝒪, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> rfl
      rw [hrad]
      rw [Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg (((1 - t) • e.1 + t • e.2) - d.center)]
    rcases he with rfl | rfl | rfl | rfl
    · by_cases ht : t ≤ 1 / 2
      · refine hmem_ball d0 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d0, v0, v1]; nlinarith
      · refine hmem_ball d1 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d1, v0, v1]; nlinarith
    · by_cases ht : t ≤ 1 / 2
      · refine hmem_ball d1 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d1, v1, v2]; nlinarith
      · refine hmem_ball d2 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d2, v1, v2]; nlinarith
    · by_cases ht : t ≤ 1 / 2
      · refine hmem_ball d2 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d2, v2, v3]; nlinarith
      · refine hmem_ball d3 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d3, v2, v3]; nlinarith
    · by_cases ht : t ≤ 1 / 2
      · refine hmem_ball d3 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d3, v3, v0]; nlinarith
      · refine hmem_ball d0 (by simp [𝒪]) ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, d0, v3, v0]; nlinarith
  have hwind : polySignedWind vs 0 = 1 := by
    rw [polySignedWind_eq_sum_map, polyEdges_cons]
    simp only [List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hw01 : signedRayCross v0 v1 0 = 1 := by
      refine signedRayCross_of_rayCrosses_of_lt ?_ (by simp [v0, v1])
      refine (rayCrosses_iff_exists_Ioo_of_im_ne (by simp [v0]) (by simp [v1])).mpr
        ⟨1 / 2, by norm_num, ?_, ?_⟩
      · rw [AffineMap.lineMap_apply_module]; simp [v0, v1]; norm_num
      · rw [AffineMap.lineMap_apply_module]; simp [v0, v1]
    have hw12 : signedRayCross v1 v2 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [v1,
        v2]) 0)
    have hw23 : signedRayCross v2 v3 0 = 0 :=
      signedRayCross_eq_zero_of_max_re_le (by simp [v2, v3])
    have hw30 : signedRayCross v3 v0 0 = 0 :=
      signedRayCross_of_not_rayCrosses (Cslib.Polygonal.not_rayCrosses_of_im_eq (by simp [v3,
        v0]) 0)
    rw [hw01, hw12, hw23, hw30]; norm_num
  have hencl : EnclosesAll X ClosedDisk.toSet 𝒪 := by
    rw [enclosesAll_iff]
    intro x hx; rw [Finset.mem_singleton.mp hx]
    exact (isEnclosed_of_polySignedWind_ne_zero vs (fun h ↦ h0_not (htr_sub h))
      (by rw [hwind]; decide)).mono htr_sub h0_not
  exact ⟨X, 𝒪, ⟨0, Finset.mem_singleton_self 0⟩, hcard, hencl,
    one_le_enclosingOpt_of_nonempty ⟨0, Finset.mem_singleton_self 0⟩ ⟨𝒪, Finset.Subset.rfl, hencl⟩⟩

end DiskWitness

end Papers.arxiv_2402_17322
