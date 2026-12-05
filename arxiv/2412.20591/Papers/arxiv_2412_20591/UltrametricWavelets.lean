module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, "Local ultrametric
   approximation of graph distance based Laplacian diffusion", arXiv:2412.20591,
   https://arxiv.org/abs/2412.20591. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2412_20591.PatchWaveletBasis
public import Papers.arxiv_2412_20591.VietorisRipsPartition

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ultrametric Wavelets and Locally Ultrametric Spectral Decomposition

This module formalizes the rooted-tree wavelet dimension identity, the locally ultrametric Radon
measure extension, Kozyrev ultrametric wavelets, and Theorem 3.7 of Patrick Erik Bradley, *Local
ultrametric approximation of graph distance based Laplacian diffusion* (`arXiv:2412.20591v1`), under
standard Lean axioms:

- Finite rooted tree child/leaf degree identities (`sum_treeChildren_card_eq_card_sub_one` and
  `sum_internal_treeChildren_sub_one_eq_leaves_sub_one`).
- The locally ultrametric / $p$-adic Radon measure extension `(Z, ν)` partitioned into vertex discs
  `ballOf : V → Set Z`, the induced vertex measure `inducedVertexMeasure`, cluster measures
  `clusterMeasure`, quotient measure Laplacian `quotientMeasureLaplacian` (and its weight-indexed
  form `quotientMeasureLaplacianOfWeights`), and ultrametric integral operators
  `ultrametricIntegralOp`, `ultrametricExtensionOp`, and the unified operator
  `locallyUltrametricHepsOp` (`H_ε`) on `Σ C : VrCluster G w ε, Z C`.
- Kozyrev / Khrennikov–Kozyrev ultrametric wavelets (`kozyrevCoeffs`, `ultrametricWavelet`,
  `ultrametricWaveletLp`), their zero-mean, orthogonality, unit-$L^2$-norm, and eigenvalue
  identities (`ultrametricExtensionOp_wavelet_eigenvalue_eq`).
- Theorem 3.7 (`locallyUltrametricSpectrum_decomp`, `locallyUltrametricSpectrum_decomp_of_ballOf`)
  constructing a complete `HilbertBasis` of `MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)`
  composed of an orthonormal eigenbasis of the quotient measure Laplacian on `patchClusterSubspace`
  and the intra-cluster ultrametric wavelets `patchWaveletLp`, both diagonalizing the single unified
  operator `locallyUltrametricHepsOp`, together with a concrete non-vacuity witness
  (`locallyUltrametricSpectrum_nonvacuity`) on `Fin 2` with `2`-adic integer patches `ℤ_[2]`.

## Main declarations

- `Papers.arxiv_2412_20591.treeChildren`, `Papers.arxiv_2412_20591.treeLeaves`,
  `Papers.arxiv_2412_20591.sum_treeChildren_card_eq_card_sub_one`,
  `Papers.arxiv_2412_20591.sum_internal_treeChildren_sub_one_eq_leaves_sub_one`:
  rooted tree child/leaf counts and wavelet dimension identity.
- `Papers.arxiv_2412_20591.inducedVertexMeasure`, `Papers.arxiv_2412_20591.clusterMeasure`,
  `Papers.arxiv_2412_20591.quotientMeasureKernel`,
  `Papers.arxiv_2412_20591.quotientMeasureLaplacian`,
  `Papers.arxiv_2412_20591.quotientMeasureKernelOfWeights`,
  `Papers.arxiv_2412_20591.quotientMeasureLaplacianOfWeights`,
  `Papers.arxiv_2412_20591.locallyUltrametricHepsOp`,
  `Papers.arxiv_2412_20591.ultrametricIntegralOp`,
  `Papers.arxiv_2412_20591.ultrametricExtensionOp`:
  locally ultrametric Radon measure extension and quotient/integral Laplacian operators.
- `Papers.arxiv_2412_20591.kozyrevCoeffs`, `Papers.arxiv_2412_20591.ultrametricWavelet`,
  `Papers.arxiv_2412_20591.ultrametricWaveletLp`,
  `Papers.arxiv_2412_20591.ultrametricExtensionOp_wavelet_eigenvalue_eq`,
  `Papers.arxiv_2412_20591.clusterConstSubspace`,
  `Papers.arxiv_2412_20591.locallyUltrametricSpectrum_decomp`,
  `Papers.arxiv_2412_20591.locallyUltrametricSpectrum_decomp_of_ballOf`,
  `Papers.arxiv_2412_20591.locallyUltrametricSpectrum_nonvacuity`:
  Kozyrev ultrametric wavelets, Theorem 3.7 `HilbertBasis` spectral decomposition of
  `MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)`, and concrete non-vacuity witness.

## Source correspondence

Corresponds to `locUltraGraphs.tex`, Subsection 3.2 (lines 968–1056):
- Local $p$-adic Radon measure extension `(Z, ν)` and quotient kernel (lines 971–1004).
- Theorem 3.7 (`\label{locallyUltrametricSpectrum}`, lines 985–1012).
- Finite rooted tree dimension identity (lines 1051–1056).
-/

public section

namespace Papers.arxiv_2412_20591

open scoped Matrix InnerProductSpace PaperLib.MeasureTheory.IsEquityMeasure PaperLib.PadicInt
open PaperLib

/-! ### Finite rooted tree wavelet dimension formula -/

section RootedTreeCounting

variable {V : Type*}

/-- Children of `v` in a graph `T` rooted at `r`: neighbors `u` of `v` such that every simple
path from `u` to `r` passes through `v`. -/
@[expose] noncomputable def treeChildren [Fintype V] (T : SimpleGraph V) (r v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦
    T.Adj v u ∧ ∀ p : T.Walk u r, p.IsPath → v ∈ p.support

lemma treeChildren_def [Fintype V] (T : SimpleGraph V) (r v : V) :
    treeChildren T r v = by
      classical
      exact Finset.univ.filter fun u ↦
        T.Adj v u ∧ ∀ p : T.Walk u r, p.IsPath → v ∈ p.support := rfl

@[simp, grind =]
lemma mem_treeChildren_iff [Fintype V] {T : SimpleGraph V} {r v u : V} :
    u ∈ treeChildren T r v ↔ T.Adj v u ∧ ∀ p : T.Walk u r, p.IsPath → v ∈ p.support := by
  classical
  simp [treeChildren]

/-- Leaves of `T` rooted at `r`: vertices having no children. -/
@[expose] noncomputable def treeLeaves [Fintype V] (T : SimpleGraph V) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter fun v ↦ treeChildren T r v = ∅

lemma treeLeaves_def [Fintype V] (T : SimpleGraph V) (r : V) :
    treeLeaves T r = by
      classical
      exact Finset.univ.filter fun v ↦ treeChildren T r v = ∅ := rfl

@[simp, grind =]
lemma mem_treeLeaves_iff [Fintype V] {T : SimpleGraph V} {r v : V} :
    v ∈ treeLeaves T r ↔ treeChildren T r v = ∅ := by
  classical
  simp [treeLeaves]

private lemma notMem_support_dropUntil_of_ne [DecidableEq V] {T : SimpleGraph V}
    {a b : V} (q : T.Walk a b) (hq : q.IsPath) {x : V} (hx : x ∈ q.support) (hxa : x ≠ a) :
    a ∉ (q.dropUntil x hx).support := by
  have hnodup : ((q.takeUntil x hx).support ++ (q.dropUntil x hx).support.tail).Nodup := by
    rw [← SimpleGraph.Walk.support_append, q.take_spec hx]; exact hq.support_nodup
  have ha_take : a ∈ (q.takeUntil x hx).support := (q.takeUntil x hx).start_mem_support
  have hcons : ∀ {u v : V} (p : T.Walk u v), p.support = u :: p.support.tail
    | _, _, .nil => rfl | _, _, .cons _ _ => rfl
  rw [hcons (q.takeUntil x hx), hcons (q.dropUntil x hx)] at hnodup
  rw [hcons (q.takeUntil x hx)] at ha_take
  rw [hcons (q.dropUntil x hx), List.mem_cons]
  rintro (rfl | ha_tail)
  · exact hxa rfl
  · have hdisj := List.disjoint_of_nodup_append hnodup
    rw [List.tail_cons] at hdisj; exact hdisj ha_take ha_tail

/-- In a tree `T` rooted at `r`, a neighbor `u` of `v` is a child of `v` if and only if `u` does
not lie on the unique simple path from `v` to `r`. -/
theorem mem_treeChildren_iff_notMem_support [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r v u : V) :
    u ∈ treeChildren T r v ↔ T.Adj v u ∧ u ∉ (hT.existsUnique_path v r).choose.support := by
  classical
  rw [mem_treeChildren_iff]
  refine and_congr_right fun hadj ↦ ?_
  set pv := (hT.existsUnique_path v r).choose
  have hpv : pv.IsPath := (hT.existsUnique_path v r).choose_spec.1
  refine ⟨fun hall hu_mem ↦ notMem_support_dropUntil_of_ne pv hpv hu_mem hadj.ne'
      (hall (pv.dropUntil u hu_mem) (hpv.dropUntil hu_mem)), fun hu_not p hp ↦ ?_⟩
  rw [(hT.existsUnique_path u r).unique hp
      (SimpleGraph.Walk.IsPath.cons (h := hadj.symm) hpv hu_not),
    SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem u pv.start_mem_support

/-- Across every edge `{v, u}` of a tree `T` rooted at `r`, `u` is a child of `v` if and only if
`v` is not a child of `u`. -/
theorem mem_treeChildren_iff_not_mem_treeChildren_of_adj [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) {v u : V} (hadj : T.Adj v u) :
    u ∈ treeChildren T r v ↔ v ∉ treeChildren T r u := by
  classical
  rw [mem_treeChildren_iff_notMem_support hT, mem_treeChildren_iff_notMem_support hT]
  simp only [hadj, hadj.symm, true_and, not_not]
  set pv := (hT.existsUnique_path v r).choose
  set pu := (hT.existsUnique_path u r).choose
  have hpv : pv.IsPath := (hT.existsUnique_path v r).choose_spec.1
  have hpu : pu.IsPath := (hT.existsUnique_path u r).choose_spec.1
  refine ⟨fun hu_not ↦ ?_, fun hv_mem hu_mem ↦ ?_⟩
  · rw [(hT.existsUnique_path u r).unique hpu
        (SimpleGraph.Walk.IsPath.cons (h := hadj.symm) hpv hu_not),
      SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem u pv.start_mem_support
  · rw [(hT.existsUnique_path v r).unique hpv (hpu.dropUntil hv_mem)] at hu_mem
    exact notMem_support_dropUntil_of_ne pu hpu hv_mem hadj.ne hu_mem

/-- The sum of child counts over all vertices of a finite rooted tree equals `|V| - 1`. -/
theorem sum_treeChildren_card_eq_card_sub_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (r : V) :
    ∑ v : V, (treeChildren T r v).card = Fintype.card V - 1 := by
  classical
  have hdeg : ∀ v : V, T.degree v =
      (treeChildren T r v).card + (Finset.univ.filter fun u ↦ v ∈ treeChildren T r u).card :=
    fun v ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := T.neighborFinset v) (p := fun u ↦ u ∈ treeChildren T r v)
      have h1 : (T.neighborFinset v).filter (fun u ↦ u ∈ treeChildren T r v) =
          treeChildren T r v := by
        ext u; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_iff_right_iff_imp]
        exact fun hu ↦ (mem_treeChildren_iff.mp hu).1
      have h2 : (T.neighborFinset v).filter (fun u ↦ ¬ u ∈ treeChildren T r v) =
          Finset.univ.filter (fun u ↦ v ∈ treeChildren T r u) := by
        ext u
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hadj, hnot⟩ ↦
            (mem_treeChildren_iff_not_mem_treeChildren_of_adj hT r hadj.symm).mpr hnot,
          fun hu ↦ let hadj := (mem_treeChildren_iff.mp hu).1.symm
            ⟨hadj, fun hvu ↦
              (mem_treeChildren_iff_not_mem_treeChildren_of_adj hT r hadj).mp hvu hu⟩⟩
      rw [h1, h2] at hsplit; exact hsplit.symm
  have hswap : ∑ v : V, (Finset.univ.filter fun u ↦ v ∈ treeChildren T r u).card =
      ∑ v : V, (treeChildren T r v).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by congr 1; ext v; simp
  have hsum_deg : ∑ v : V, T.degree v = 2 * ∑ v : V, (treeChildren T r v).card := by
    simp_rw [hdeg, Finset.sum_add_distrib, hswap]; ring
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges T
  have htree := hT.card_edgeFinset
  omega

/-- Finite rooted tree wavelet dimension formula (`locUltraGraphs.tex`, lines 1051–1056):
`∑_{v ∈ V \ leaf(T)} (|Child(v)| - 1) = |leaf(T)| - 1`. -/
theorem sum_internal_treeChildren_sub_one_eq_leaves_sub_one [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∑ v ∈ Finset.univ \ treeLeaves T r, ((treeChildren T r v).card - 1) =
      (treeLeaves T r).card - 1 := by
  set I := Finset.univ \ treeLeaves T r
  set L := treeLeaves T r
  have hdisj : Disjoint I L := disjoint_sdiff_self_left
  have hunion : I ∪ L = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ L)
  have hsum_all : (∑ v ∈ I, (treeChildren T r v).card) + (∑ v ∈ L, (treeChildren T r v).card) =
      Fintype.card V - 1 := by
    rw [← Finset.sum_union hdisj, hunion, sum_treeChildren_card_eq_card_sub_one hT r]
  have hsum_L : ∑ v ∈ L, (treeChildren T r v).card = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [mem_treeLeaves_iff.mp hv]; rfl
  have hsum_I : ∑ v ∈ I, ((treeChildren T r v).card - 1 + 1) =
      ∑ v ∈ I, (treeChildren T r v).card := Finset.sum_congr rfl fun v hv ↦
    Nat.sub_add_cancel (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun hemp ↦
      (Finset.mem_sdiff.mp hv).2 (mem_treeLeaves_iff.mpr hemp)))
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_I
  have hcard_split : I.card + L.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

end RootedTreeCounting

/-! ### Locally ultrametric Radon measure extension and quotient/integral Laplacians -/

section RadonMeasureExtension

variable {Z V : Type*}

/-- Measurable subset `U_C = ⋃_{v ∈ C} B_v` of `Z` associated to a Vietoris–Rips cluster `C`. -/
@[expose] noncomputable def clusterRegion [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ballOf : V → Set Z) (C : VrCluster G w ε) : Set Z := by
  classical
  let _ := Fintype.ofFinite V
  exact ⋃ v ∈ C.supp.toFinset, ballOf v

lemma clusterRegion_def [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ballOf : V → Set Z) (C : VrCluster G w ε) :
    clusterRegion G w ε ballOf C = by
      classical
      let _ := Fintype.ofFinite V
      exact ⋃ v ∈ C.supp.toFinset, ballOf v := rfl

lemma pairwise_disjoint_clusterRegion [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ballOf : V → Set Z) (hdisj : Pairwise (Function.onFun Disjoint ballOf)) :
    Pairwise (Function.onFun Disjoint (clusterRegion G w ε ballOf)) := by
  classical
  let _ := Fintype.ofFinite V
  intro C₁ C₂ hne
  change Disjoint (clusterRegion G w ε ballOf C₁) (clusterRegion G w ε ballOf C₂)
  rw [clusterRegion_def, clusterRegion_def, Set.disjoint_iUnion_left]
  intro v₁; rw [Set.disjoint_iUnion_left]; intro hv₁
  rw [Set.disjoint_iUnion_right]; intro v₂; rw [Set.disjoint_iUnion_right]; intro hv₂
  exact hdisj fun h ↦ by subst h; rw [Set.mem_toFinset] at hv₁ hv₂; exact hne (hv₁.symm.trans hv₂)

variable [MeasurableSpace Z]

/-- Measure `μ(v) = ν(B_v)` on `V` induced by a measure `ν` on `Z` and vertex discs
`ballOf : V → Set Z`. -/
@[expose] noncomputable def inducedVertexMeasure (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (v : V) : ℝ := ν.real (ballOf v)

lemma inducedVertexMeasure_def (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (v : V) :
    inducedVertexMeasure ν ballOf v = ν.real (ballOf v) := rfl

lemma inducedVertexMeasure_nonneg (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (v : V) :
    0 ≤ inducedVertexMeasure ν ballOf v := MeasureTheory.measureReal_nonneg

/-- Full $p$-adic / locally ultrametric extension integral operator on `(Z, ν)` associated to an
extended ultrametric kernel `dZ : Z → Z → ℝ`. -/
@[expose] noncomputable def ultrametricExtensionOp (dZ : Z → Z → ℝ) (α : ℝ)
    (ν : MeasureTheory.Measure Z) (f : Z → ℂ) (x : Z) : ℂ :=
  ∫ y : Z, distPowerKernel dZ α x y • (f x - f y) ∂ν

lemma ultrametricExtensionOp_def (dZ : Z → Z → ℝ) (α : ℝ)
    (ν : MeasureTheory.Measure Z) (f : Z → ℂ) (x : Z) :
    ultrametricExtensionOp dZ α ν f x =
      ∫ y : Z, distPowerKernel dZ α x y • (f x - f y) ∂ν := rfl

lemma measurableSet_clusterRegion [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (C : VrCluster G w ε) : MeasurableSet (clusterRegion G w ε ballOf C) := by
  classical let _ := Fintype.ofFinite V; exact Finset.measurableSet_biUnion _ fun v _ ↦ hmeas v

/-- Total measure `ν(U_C) = ∑_{v ∈ C} ν(B_v)` of a Vietoris–Rips cluster `C`. -/
@[expose] noncomputable def clusterMeasure [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (C : VrCluster G w ε) : ℝ := by
  classical let _ := Fintype.ofFinite V; exact ∑ v ∈ C.supp.toFinset, ν.real (ballOf v)

lemma clusterMeasure_def [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (C : VrCluster G w ε) :
    clusterMeasure G w ε ν ballOf C = by
      classical let _ := Fintype.ofFinite V; exact ∑ v ∈ C.supp.toFinset, ν.real (ballOf v) :=
  rfl

lemma clusterMeasure_nonneg [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (C : VrCluster G w ε) :
    0 ≤ clusterMeasure G w ε ν ballOf C := by
  classical let _ := Fintype.ofFinite V
  exact Finset.sum_nonneg fun _ _ ↦ MeasureTheory.measureReal_nonneg

lemma clusterMeasure_pos [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (hpos : ∀ v : V, 0 < ν.real (ballOf v)) (C : VrCluster G w ε) :
    0 < clusterMeasure G w ε ν ballOf C := by
  classical
  let _ := Fintype.ofFinite V; obtain ⟨v₀, hv₀⟩ := C.nonempty_supp
  exact Finset.sum_pos (fun v _ ↦ hpos v) ⟨v₀, Set.mem_toFinset.mpr hv₀⟩

/-- `clusterMeasure` equals `ν.real (clusterRegion G w ε ballOf C)` when vertex discs are
measurable and pairwise disjoint under a finite measure `ν`. -/
theorem clusterMeasure_eq_measure_real_clusterRegion [Finite V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    (C : VrCluster G w ε) :
    clusterMeasure G w ε ν ballOf C = ν.real (clusterRegion G w ε ballOf C) := by
  classical let _ := Fintype.ofFinite V
  rw [clusterMeasure_def, clusterRegion_def, MeasureTheory.measureReal_biUnion_finset
    (fun u _ v _ huv ↦ hdisj huv) (fun v _ ↦ hmeas v)]

private lemma clusterMeasure_eq_sum_filter [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (C : VrCluster G w ε) :
    clusterMeasure G w ε ν ballOf C = by
      classical
      exact ∑ v ∈ Finset.univ.filter (fun v : V ↦ vrClusterMk G w ε v = C), ν.real (ballOf v) := by
  classical rw [clusterMeasure_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
    SimpleGraph.ConnectedComponent.mem_supp_iff]; rfl

/-- The cluster measures sum to `ν.real Set.univ` when `ballOf` partitions `Z`. -/
theorem sum_clusterMeasure_eq_measure_real_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    (hpart : ⋃ v : V, ballOf v = Set.univ) :
    ∑ C : VrCluster G w ε, clusterMeasure G w ε ν ballOf C = ν.real Set.univ := by
  classical
  simp_rw [clusterMeasure_eq_sum_filter]
  rw [Finset.sum_fiberwise_of_maps_to (g := vrClusterMk G w ε) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _),
    ← MeasureTheory.measureReal_iUnion_fintype hdisj hmeas, hpart]

/-- Weighted inter-cluster kernel `ν(U_{C'}) d_ε(C, C')^{-α}` (`0` on the diagonal), matching
`locUltraGraphs.tex` line 992. -/
@[expose] noncomputable def quotientMeasureKernel [Finite V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) :
    Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ := by
  classical
  exact Matrix.of fun C C' ↦
    if C = C' then 0 else clusterMeasure G w ε ν ballOf C' * (quotientDist G w ε C C') ^ (-α)

lemma quotientMeasureKernel_def [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) :
    quotientMeasureKernel G w ε α ν ballOf = by
      classical
      exact Matrix.of fun C C' ↦ if C = C' then 0
        else clusterMeasure G w ε ν ballOf C' * (quotientDist G w ε C C') ^ (-α) := rfl

@[simp, grind =]
lemma quotientMeasureKernel_diag [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (C : VrCluster G w ε) :
    quotientMeasureKernel G w ε α ν ballOf C C = 0 := by
  classical simp [quotientMeasureKernel]

@[simp, grind =]
lemma quotientMeasureKernel_of_ne [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) {C C' : VrCluster G w ε} (hne : C ≠ C') :
    quotientMeasureKernel G w ε α ν ballOf C C' =
      clusterMeasure G w ε ν ballOf C' * (quotientDist G w ε C C') ^ (-α) := by
  classical simp [quotientMeasureKernel, hne]

/-- Quotient measure Laplacian matrix associated with `quotientMeasureKernel`, acting by
`(L f)(C) = ∑ C', ν(U_{C'}) d_ε(C, C')^{-α} (f(C) - f(C'))`. -/
@[expose] noncomputable def quotientMeasureLaplacian [Finite V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) :
    Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ :=
  kernelLaplacian fun C C' ↦ quotientMeasureKernel G w ε α ν ballOf C C'

lemma quotientMeasureLaplacian_def [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) :
    quotientMeasureLaplacian G w ε α ν ballOf =
      kernelLaplacian fun C C' ↦ quotientMeasureKernel G w ε α ν ballOf C C' := rfl

@[simp, grind =]
theorem quotientMeasureLaplacian_mulVec [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (f : VrCluster G w ε → ℝ)
    (C : VrCluster G w ε) :
    (quotientMeasureLaplacian G w ε α ν ballOf *ᵥ f) C =
      ∑ C' : VrCluster G w ε, quotientMeasureKernel G w ε α ν ballOf C C' * (f C - f C') :=
  kernelLaplacian_mulVec _ f C

/-- Ultrametric integral operator on `(Z, ν)` induced by `localUltrametric G w ε` across distinct
vertex discs `ballOf u` and `ballOf v`. -/
@[expose] noncomputable def ultrametricIntegralOp [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (f : Z → ℂ) (x : Z) : ℂ := by
  classical
  exact if hu : ∃ u : V, x ∈ ballOf u then
    ∑ v ∈ Finset.univ.erase hu.choose,
      ((localUltrametric G w ε hu.choose v) ^ (-α) : ℝ) • ∫ y in ballOf v, (f x - f y) ∂ν
  else 0

lemma ultrametricIntegralOp_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z) (f : Z → ℂ) (x : Z) :
    ultrametricIntegralOp G w ε α ν ballOf f x = by
      classical
      exact if hu : ∃ u : V, x ∈ ballOf u then
        ∑ v ∈ Finset.univ.erase hu.choose,
          ((localUltrametric G w ε hu.choose v) ^ (-α) : ℝ) • ∫ y in ballOf v, (f x - f y) ∂ν
      else 0 := rfl

/-- Pointwise evaluation of `ultrametricIntegralOp` when `x ∈ ballOf u` under pairwise disjoint
vertex discs `ballOf`. -/
theorem ultrametricIntegralOp_apply_of_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → V → ℝ) (ε α : ℝ) (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    (f : Z → ℂ) {u : V} {x : Z} (hx : x ∈ ballOf u) :
    ultrametricIntegralOp G w ε α ν ballOf f x =
      ∑ v ∈ Finset.univ.erase u,
        ((localUltrametric G w ε u v) ^ (-α) : ℝ) • ∫ y in ballOf v, (f x - f y) ∂ν := by
  classical
  have hu : ∃ u' : V, x ∈ ballOf u' := ⟨u, hx⟩
  have hchoose : hu.choose = u := by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hu.choose_spec hx
  simp only [ultrametricIntegralOp, hu, ↓reduceDIte, hchoose]

/-- On a cluster-constant function `f x = g (vrClusterMk G w ε u)` (`x ∈ ballOf u`),
`ultrametricIntegralOp` agrees with `quotientMeasureLaplacian`. -/
theorem ultrametricIntegralOp_clusterConst_eq_quotientMeasureLaplacian [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    (g : VrCluster G w ε → ℂ) {f : Z → ℂ}
    (hf : ∀ v : V, ∀ x ∈ ballOf v, f x = g (vrClusterMk G w ε v))
    {u : V} {x : Z} (hx : x ∈ ballOf u) :
    ultrametricIntegralOp G w ε α ν ballOf f x =
      ∑ C' : VrCluster G w ε,
        (quotientMeasureKernel G w ε α ν ballOf (vrClusterMk G w ε u) C' : ℂ) *
          (g (vrClusterMk G w ε u) - g C') := by
  classical
  rw [ultrametricIntegralOp_apply_of_mem G w ε α ν ballOf hdisj f hx]
  have hterm : ∀ v ∈ Finset.univ.erase u,
      ((localUltrametric G w ε u v) ^ (-α) : ℝ) • ∫ y in ballOf v, (f x - f y) ∂ν =
        ((ν.real (ballOf v) * (localUltrametric G w ε u v) ^ (-α) : ℝ) : ℂ) *
          (g (vrClusterMk G w ε u) - g (vrClusterMk G w ε v)) := fun v _ ↦ by
    rw [MeasureTheory.setIntegral_congr_fun (hmeas v)
        (g := fun _ ↦ g (vrClusterMk G w ε u) - g (vrClusterMk G w ε v))
        (fun y hy ↦ by rw [hf u x hx, hf v y hy]),
      MeasureTheory.setIntegral_const, Complex.real_smul, Complex.real_smul,
      Complex.ofReal_mul]; ring
  rw [Finset.sum_congr rfl hterm]
  have hadd_u : ((ν.real (ballOf u) * (localUltrametric G w ε u u) ^ (-α) : ℝ) : ℂ) *
      (g (vrClusterMk G w ε u) - g (vrClusterMk G w ε u)) = 0 := by simp
  rw [← add_zero (∑ v ∈ Finset.univ.erase u, _), ← hadd_u,
    Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  let Cu := vrClusterMk G w ε u
  rw [← Finset.sum_fiberwise_of_maps_to (g := vrClusterMk G w ε) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun C' _ ↦ ?_
  by_cases hC : Cu = C'
  · subst hC
    rw [quotientMeasureKernel_diag, Complex.ofReal_zero, zero_mul]
    exact Finset.sum_eq_zero fun v hv ↦ by simp [Cu, (Finset.mem_filter.mp hv).2]
  · rw [quotientMeasureKernel_of_ne G w ε α ν ballOf hC, clusterMeasure_eq_sum_filter,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_eq : vrClusterMk G w ε v = C' := (Finset.mem_filter.mp hv).2
    have hne_c : vrClusterMk G w ε u ≠ vrClusterMk G w ε v := by
      change Cu ≠ vrClusterMk G w ε v; rw [hv_eq]; exact hC
    rw [localUltrametric_of_ne_cluster hne_c, hv_eq, Complex.ofReal_mul]

end RadonMeasureExtension

/-! ### Kozyrev ultrametric wavelets and Theorem 3.7 -/

section KozyrevWavelets

/-- Kozyrev / Khrennikov–Kozyrev wavelet coefficients
`c_{m, ρ, j}(k) = (m ρ)^{-1/2} exp(2 π i j k / m)` for `j ∈ {1, ..., m - 1}`. -/
@[expose] noncomputable def kozyrevCoeffs (m : ℕ) (ρ : ℝ) (j k : Fin m) : ℂ :=
  ((Real.sqrt (m * ρ) : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (m : ℂ))

lemma kozyrevCoeffs_def (m : ℕ) (ρ : ℝ) (j k : Fin m) :
    kozyrevCoeffs m ρ j k =
      ((Real.sqrt (m * ρ) : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (m : ℂ)) := rfl

private lemma sum_exp_root_of_unity_eq_zero {m r : ℕ} (hm : 0 < m) (hr_pos : 0 < r)
    (hr_lt : r < m) :
    ∑ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.val : ℂ) / (m : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ))
  have hζ_ne : ζ ≠ 1 := fun h1 ↦ Nat.not_dvd_of_pos_of_lt hr_pos hr_lt
    ((Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hm.ne').mp h1)
  have hζ_pow : ζ ^ m = 1 := by
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    dsimp [ζ]; rw [← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) =
        (r : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm_ne],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom : (∑ k : Fin m, ζ ^ k.val) * (ζ - 1) = ζ ^ m - 1 := by
    rw [Fin.sum_univ_eq_sum_range]; exact geom_sum_mul ζ m
  simp_rw [show ∀ k : Fin m,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (k.val : ℂ) / (m : ℂ)) = ζ ^ k.val from
      fun k ↦ by dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring]
  rw [hζ_pow, sub_self, mul_eq_zero] at hgeom
  exact hgeom.resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Every non-principal Kozyrev wavelet coefficient vector (`1 ≤ j.val`) has zero sum. -/
theorem sum_kozyrevCoeffs_eq_zero {m : ℕ} (ρ : ℝ) {j : Fin m} (hj : 0 < j.val) :
    ∑ k : Fin m, kozyrevCoeffs m ρ j k = 0 := by
  simp_rw [kozyrevCoeffs_def, ← Finset.mul_sum]
  rw [sum_exp_root_of_unity_eq_zero (lt_trans hj j.isLt) hj j.isLt, mul_zero]

/-- Weighted squared norm `ρ * ∑ k, ‖kozyrevCoeffs m ρ j k‖ ^ 2 = 1` for `0 < m` and `0 < ρ`. -/
theorem norm_sq_sum_kozyrevCoeffs {m : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ) (j : Fin m) :
    ρ * ∑ k : Fin m, ‖kozyrevCoeffs m ρ j k‖ ^ 2 = 1 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnorm : ∀ k : Fin m, ‖kozyrevCoeffs m ρ j k‖ ^ 2 = ((m : ℝ) * ρ)⁻¹ := fun k ↦ by
    rw [kozyrevCoeffs_def, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      show (2 * Real.pi * Complex.I * (j.val : ℂ) * (k.val : ℂ) / (m : ℂ)) =
        ((2 * Real.pi * (j.val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, inv_pow, Real.sq_sqrt (mul_pos hm_pos hρ).le]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne', hρ.ne']

/-- Distinct Kozyrev wavelet coefficient vectors (`j₁ ≠ j₂`) are orthogonal. -/
theorem inner_kozyrevCoeffs_eq_zero {m : ℕ} (ρ : ℝ) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    ∑ k : Fin m, star (kozyrevCoeffs m ρ j₁ k) * kozyrevCoeffs m ρ j₂ k = 0 := by
  have hm : 0 < m := Fin.pos j₁
  wlog hlt : j₁.val < j₂.val generalizing j₁ j₂
  · have hsymm := this hne.symm
      (lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hne (Fin.ext h).symm)
    have hconj : star (∑ k : Fin m, star (kozyrevCoeffs m ρ j₂ k) * kozyrevCoeffs m ρ j₁ k) =
        ∑ k : Fin m, star (kozyrevCoeffs m ρ j₁ k) * kozyrevCoeffs m ρ j₂ k := by
      rw [star_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul, star_star, mul_comm]
    rw [← hconj, hsymm, star_zero]
  let c : ℂ := ((Real.sqrt (m * ρ) : ℝ) : ℂ)⁻¹
  have hterm : ∀ k : Fin m,
      star (kozyrevCoeffs m ρ j₁ k) * kozyrevCoeffs m ρ j₂ k =
        (star c * c) * Complex.exp
          (2 * Real.pi * Complex.I * ((j₂.val - j₁.val : ℕ) : ℂ) * (k.val : ℂ) / (m : ℂ)) :=
    fun k ↦ by
      have harg₁ : (2 * Real.pi * Complex.I * (j₁.val : ℂ) * (k.val : ℂ) / (m : ℂ)) =
          ((2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hconj_arg : star (((2 * Real.pi * (j₁.val : ℝ) * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          Complex.I) = -(2 * Real.pi * Complex.I * (j₁.val : ℂ) * (k.val : ℂ) / (m : ℂ)) := by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      rw [kozyrevCoeffs_def, kozyrevCoeffs_def, star_mul, harg₁, Complex.star_def,
        ← Complex.exp_conj, ← Complex.star_def, hconj_arg]
      rw [show Complex.exp (-(2 * Real.pi * Complex.I * (j₁.val : ℂ) * (k.val : ℂ) / (m : ℂ))) *
            star c * (c * Complex.exp (2 * Real.pi * Complex.I * (j₂.val : ℂ) * (k.val : ℂ) /
              (m : ℂ))) = (star c * c) *
            (Complex.exp (-(2 * Real.pi * Complex.I * (j₁.val : ℂ) * (k.val : ℂ) / (m : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (j₂.val : ℂ) * (k.val : ℂ) / (m : ℂ))) by
          ring,
        ← Complex.exp_add]
      congr 2; rw [Nat.cast_sub hlt.le]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_exp_root_of_unity_eq_zero hm (Nat.sub_pos_of_lt hlt)
    (lt_of_le_of_lt (Nat.sub_le _ _) j₂.isLt), mul_zero]

/-- Local ultrametric wavelet `ψ(x) = ∑_{k} c_k 1_{B_k}(x)` on `Z` supported on pairwise disjoint
child sub-discs `child : Fin m → Set Z`. -/
@[expose] noncomputable def ultrametricWavelet {Z : Type*} {m : ℕ} (child : Fin m → Set Z)
    (c : Fin m → ℂ) (x : Z) : ℂ := by
  classical
  exact ∑ k : Fin m, (child k).indicator (fun _ ↦ c k) x

lemma ultrametricWavelet_def {Z : Type*} {m : ℕ} (child : Fin m → Set Z)
    (c : Fin m → ℂ) (x : Z) :
    ultrametricWavelet child c x = by
      classical
      exact ∑ k : Fin m, (child k).indicator (fun _ ↦ c k) x := rfl

/-- On child sub-disc `child i`, a wavelet with pairwise disjoint children takes value `c i`. -/
theorem ultrametricWavelet_apply_of_mem {Z : Type*} {m : ℕ} {child : Fin m → Set Z}
    (hdisj : Pairwise (Function.onFun Disjoint child)) (c : Fin m → ℂ) {i : Fin m} {x : Z}
    (hx : x ∈ child i) : ultrametricWavelet child c x = c i := by
  classical
  rw [ultrametricWavelet_def, Finset.sum_eq_single i]
  · simp [hx]
  · intro k _ hki
    have hnot : x ∉ child k := Set.disjoint_left.mp (hdisj hki.symm) hx
    simp [hnot]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Outside `⋃ k, child k`, `ultrametricWavelet child c x = 0`. -/
theorem ultrametricWavelet_apply_of_notMem {Z : Type*} {m : ℕ} (child : Fin m → Set Z)
    (c : Fin m → ℂ) {x : Z} (hx : x ∉ ⋃ k : Fin m, child k) :
    ultrametricWavelet child c x = 0 := by
  classical
  rw [ultrametricWavelet_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : x ∉ child k := fun h ↦ hx (Set.mem_iUnion.mpr ⟨k, h⟩)
  simp [hnot]

/-- Element of `MeasureTheory.Lp ℂ 2 ν` representing `ultrametricWavelet child c`. -/
@[expose] noncomputable def ultrametricWaveletLp {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    (child : Fin m → Set Z) (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (c : Fin m → ℂ) : MeasureTheory.Lp ℂ 2 ν :=
  ∑ k : Fin m,
    MeasureTheory.indicatorConstLp 2 (hmeas k) (MeasureTheory.measure_ne_top ν _) (c k)

lemma ultrametricWaveletLp_def {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    (child : Fin m → Set Z) (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (c : Fin m → ℂ) :
    ultrametricWaveletLp ν child hmeas c =
      ∑ k : Fin m,
        MeasureTheory.indicatorConstLp 2 (hmeas k) (MeasureTheory.measure_ne_top ν _) (c k) :=
  rfl

private lemma coeFn_finset_sum_lp {Z ι : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) (s : Finset ι) (f : ι → MeasureTheory.Lp ℂ 2 ν) :
    (⇑(∑ i ∈ s, f i) : Z → ℂ) =ᵐ[ν] fun x ↦ ∑ i ∈ s, (⇑(f i) : Z → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [MeasureTheory.Lp.coeFn_zero ℂ 2 ν] with x hx; simpa using hx
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ i ∈ s', f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma integrableOn_and_setIntegral_iUnion {Z : Type*} [MeasurableSpace Z]
    {ν : MeasureTheory.Measure Z} {m : ℕ} {child : Fin m → Set Z}
    (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (hdisj : Pairwise (Function.onFun Disjoint child))
    {f : Z → ℂ} (hf : ∀ k : Fin m, MeasureTheory.IntegrableOn f (child k) ν) :
    MeasureTheory.IntegrableOn f (⋃ k : Fin m, child k) ν ∧
      ∫ y in ⋃ k : Fin m, child k, f y ∂ν = ∑ k : Fin m, ∫ y in child k, f y ∂ν := by
  classical
  have hrec : ∀ s : Finset (Fin m),
      MeasureTheory.IntegrableOn f (⋃ k ∈ s, child k) ν ∧
        ∫ y in ⋃ k ∈ s, child k, f y ∂ν = ∑ k ∈ s, ∫ y in child k, f y ∂ν := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      have hdisj_a : Disjoint (child a) (⋃ k ∈ s', child k) :=
        Set.disjoint_iUnion_right.mpr fun k ↦
          Set.disjoint_iUnion_right.mpr fun hk ↦ hdisj (ne_of_mem_of_not_mem hk ha).symm
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, MeasureTheory.integrableOn_union,
        MeasureTheory.setIntegral_union hdisj_a
          (Finset.measurableSet_biUnion s' fun k _ ↦ hmeas k) (hf a) ih.1, ih.2]
      exact ⟨⟨hf a, ih.1⟩, rfl⟩
  simpa only [Finset.mem_univ, Set.iUnion_true] using hrec Finset.univ

/-- Almost-everywhere equality between `ultrametricWaveletLp` and `ultrametricWavelet`. -/
theorem ultrametricWaveletLp_coeFn {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    (child : Fin m → Set Z) (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (c : Fin m → ℂ) :
    (ultrametricWaveletLp ν child hmeas c : Z → ℂ) =ᵐ[ν] ultrametricWavelet child c := by
  classical
  have hsum := coeFn_finset_sum_lp ν Finset.univ fun k : Fin m ↦
    MeasureTheory.indicatorConstLp 2 (hmeas k) (MeasureTheory.measure_ne_top ν _) (c k)
  filter_upwards [hsum, Filter.eventually_all.mpr fun k : Fin m ↦
      MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := ν) (hs := hmeas k)
        (hμs := MeasureTheory.measure_ne_top ν _) (c := c k)] with x hx1 hx2
  rw [ultrametricWaveletLp_def, hx1, ultrametricWavelet_def]
  exact Finset.sum_congr rfl fun k _ ↦ hx2 k

/-- Every zero-sum equity-measure wavelet has zero `ν`-integral. -/
theorem integral_ultrametricWavelet_eq_zero {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    {child : Fin m → Set Z} (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    {ρ : ℝ} (hvol : ∀ k : Fin m, ν.real (child k) = ρ)
    {c : Fin m → ℂ} (hsum : ∑ k : Fin m, c k = 0) :
    ∫ x : Z, ultrametricWavelet child c x ∂ν = 0 := by
  have hinner : ∫ x : Z, ultrametricWavelet child c x ∂ν =
      ⟪MeasureTheory.Lp.const 2 ν (1 : ℂ), ultrametricWaveletLp ν child hmeas c⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ultrametricWaveletLp_coeFn ν child hmeas c,
      MeasureTheory.Lp.coeFn_const 2 ν (1 : ℂ)] with x hx h1
    rw [h1, hx]; simp
  rw [hinner, ultrametricWaveletLp_def, inner_sum]
  have hterm : ∀ k : Fin m,
      ⟪MeasureTheory.Lp.const 2 ν (1 : ℂ),
        MeasureTheory.indicatorConstLp 2 (hmeas k) (MeasureTheory.measure_ne_top ν _) (c k)⟫_ℂ =
        (ρ : ℂ) * c k := fun k ↦ by
    rw [MeasureTheory.L2.inner_def]
    have hae : (fun x : Z ↦ ⟪(MeasureTheory.Lp.const 2 ν (1 : ℂ) : Z → ℂ) x,
        (MeasureTheory.indicatorConstLp 2 (hmeas k)
          (MeasureTheory.measure_ne_top ν _) (c k) : Z → ℂ) x⟫_ℂ) =ᵐ[ν]
        (MeasureTheory.indicatorConstLp 2 (hmeas k)
          (MeasureTheory.measure_ne_top ν _) (c k) : Z → ℂ) := by
      filter_upwards [MeasureTheory.Lp.coeFn_const 2 ν (1 : ℂ)] with x h1; rw [h1]; simp
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicatorConstLp, hvol k,
      Complex.real_smul]
  simp_rw [hterm, ← Finset.mul_sum, hsum, mul_zero]

/-- Inner product of two wavelets on the same child partition in `MeasureTheory.Lp ℂ 2 ν`. -/
theorem inner_ultrametricWaveletLp_eq {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    {child : Fin m → Set Z} (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (hdisj : Pairwise (Function.onFun Disjoint child)) (c₁ c₂ : Fin m → ℂ) :
    ⟪ultrametricWaveletLp ν child hmeas c₁, ultrametricWaveletLp ν child hmeas c₂⟫_ℂ =
      ∑ k : Fin m, (ν.real (child k) : ℂ) * star (c₁ k) * c₂ k := by
  simp only [ultrametricWaveletLp_def, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Finset.sum_eq_single k₁]
  · rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hmeas k₁) (hmeas k₁)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      Set.inter_self, Complex.real_smul, RCLike.inner_apply, mul_comm (c₂ k₁), mul_assoc]; rfl
  · intro k₂ _ hk
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hmeas k₂) (hmeas k₁)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      (hdisj hk).inter_eq, MeasureTheory.measureReal_empty, zero_smul]
  · exact fun hk ↦ absurd (Finset.mem_univ k₁) hk

/-- Unit norm in `MeasureTheory.Lp ℂ 2 ν` for an equity-measure normalized wavelet. -/
theorem norm_ultrametricWaveletLp_eq_one {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m : ℕ}
    {child : Fin m → Set Z} (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (hdisj : Pairwise (Function.onFun Disjoint child)) {ρ : ℝ}
    (hvol : ∀ k : Fin m, ν.real (child k) = ρ) {c : Fin m → ℂ}
    (hnorm : ρ * ∑ k : Fin m, ‖c k‖ ^ 2 = 1) :
    ‖ultrametricWaveletLp ν child hmeas c‖ = 1 := by
  have hsq : ‖ultrametricWaveletLp ν child hmeas c‖ ^ 2 = 1 := by
    have hinner : ⟪ultrametricWaveletLp ν child hmeas c,
        ultrametricWaveletLp ν child hmeas c⟫_ℂ = 1 := by
      rw [inner_ultrametricWaveletLp_eq ν hmeas hdisj]; simp_rw [hvol]
      have hterm : ∀ k : Fin m, (ρ : ℂ) * star (c k) * c k = ((ρ * ‖c k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
        rw [mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_mul]
      simp_rw [hterm, ← Complex.ofReal_sum, ← Finset.mul_sum, hnorm, Complex.ofReal_one]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
    exact Complex.ofReal_injective (by norm_cast at hinner)
  nlinarith [norm_nonneg (ultrametricWaveletLp ν child hmeas c)]

/-- Orthogonality of wavelets supported on disjoint discs in `MeasureTheory.Lp ℂ 2 ν`. -/
theorem inner_ultrametricWaveletLp_of_disjoint {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m₁ m₂ : ℕ}
    {child₁ : Fin m₁ → Set Z} (hmeas₁ : ∀ k, MeasurableSet (child₁ k))
    {child₂ : Fin m₂ → Set Z} (hmeas₂ : ∀ k, MeasurableSet (child₂ k))
    (hdisj_supp : Disjoint (⋃ k, child₁ k) (⋃ k, child₂ k))
    (c₁ : Fin m₁ → ℂ) (c₂ : Fin m₂ → ℂ) :
    ⟪ultrametricWaveletLp ν child₁ hmeas₁ c₁, ultrametricWaveletLp ν child₂ hmeas₂ c₂⟫_ℂ = 0 := by
  simp only [ultrametricWaveletLp_def, sum_inner, inner_sum]
  refine Finset.sum_eq_zero fun k₂ _ ↦ Finset.sum_eq_zero fun k₁ _ ↦ ?_
  rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hmeas₁ k₁) (hmeas₂ k₂)
      (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
    (hdisj_supp.mono (Set.subset_iUnion _ k₁) (Set.subset_iUnion _ k₂)).inter_eq,
    MeasureTheory.measureReal_empty, zero_smul]

/-- Orthogonality of a zero-mean wavelet supported inside a single child of an ancestor wavelet. -/
theorem inner_ultrametricWaveletLp_of_subset_child {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] {m₁ m₂ : ℕ}
    {child₁ : Fin m₁ → Set Z} (hmeas₁ : ∀ k, MeasurableSet (child₁ k))
    {child₂ : Fin m₂ → Set Z} (hmeas₂ : ∀ k, MeasurableSet (child₂ k))
    (hdisj₂ : Pairwise (Function.onFun Disjoint child₂))
    {k₀ : Fin m₂} (hsub : (⋃ k, child₁ k) ⊆ child₂ k₀)
    {c₁ : Fin m₁ → ℂ} (hmean₁ : ∑ k, (ν.real (child₁ k) : ℂ) * c₁ k = 0)
    (c₂ : Fin m₂ → ℂ) :
    ⟪ultrametricWaveletLp ν child₁ hmeas₁ c₁, ultrametricWaveletLp ν child₂ hmeas₂ c₂⟫_ℂ = 0 := by
  simp only [ultrametricWaveletLp_def, sum_inner, inner_sum]
  refine Finset.sum_eq_zero fun k₂ _ ↦ ?_
  by_cases hk : k₂ = k₀
  · subst hk
    have hterm : ∀ k₁ : Fin m₁,
        ⟪MeasureTheory.indicatorConstLp 2 (hmeas₁ k₁) (MeasureTheory.measure_ne_top ν _) (c₁ k₁),
          MeasureTheory.indicatorConstLp 2 (hmeas₂ k₂) (MeasureTheory.measure_ne_top ν _)
            (c₂ k₂)⟫_ℂ = c₂ k₂ * ((ν.real (child₁ k₁) : ℂ) * star (c₁ k₁)) := fun k₁ ↦ by
      rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hmeas₁ k₁) (hmeas₂ k₂)
          (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
        Set.inter_eq_left.mpr ((Set.subset_iUnion _ k₁).trans hsub),
        Complex.real_smul, RCLike.inner_apply, starRingEnd_apply]; ring
    have hmean₁_star : ∑ k₁ : Fin m₁, (ν.real (child₁ k₁) : ℂ) * star (c₁ k₁) = 0 := by
      have hst := congrArg star hmean₁; rw [star_sum, star_zero] at hst
      exact (Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]).trans hst
    simp_rw [hterm, ← Finset.mul_sum, hmean₁_star, mul_zero]
  · refine Finset.sum_eq_zero fun k₁ _ ↦ ?_
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp (hmeas₁ k₁) (hmeas₂ k₂)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      ((hdisj₂ hk).symm.mono_left ((Set.subset_iUnion _ k₁).trans hsub)).inter_eq,
      MeasureTheory.measureReal_empty, zero_smul]

/-- Exact eigenvalue formula for a local ultrametric wavelet under the equity-measure condition
(`locUltraGraphs.tex`, Theorem 3.7, line 997):
`λ_B = ∫_{Z \ B} d_ε(B, y)^{-α} dν(y) + ν(B)^{1 - α}`. -/
theorem ultrametricExtensionOp_wavelet_eigenvalue_eq {Z : Type*} [MeasurableSpace Z]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (dZ : Z → Z → ℝ) (α : ℝ) {m : ℕ} (hm : 2 ≤ m)
    {child : Fin m → Set Z} (hmeas : ∀ k : Fin m, MeasurableSet (child k))
    (hdisj : Pairwise (Function.onFun Disjoint child)) {ρ : ℝ} (hρ : 0 < ρ)
    (hvol : ∀ k : Fin m, ν.real (child k) = ρ)
    {c : Fin m → ℂ} (hsum : ∑ k : Fin m, c k = 0)
    {dB : Z → ℝ}
    (hout_dist : ∀ y ∉ ⋃ k : Fin m, child k, ∀ x ∈ ⋃ k : Fin m, child k, dZ x y = dB y)
    (hout_symm : ∀ y ∉ ⋃ k : Fin m, child k, ∀ x ∈ ⋃ k : Fin m, child k, dZ y x = dB y)
    (hin_dist : ∀ i j : Fin m, i ≠ j → ∀ x ∈ child i, ∀ y ∈ child j,
      dZ x y = ν.real (⋃ k : Fin m, child k))
    (hint_out : MeasureTheory.IntegrableOn (fun y ↦ (dB y) ^ (-α))
      (Set.univ \ ⋃ k : Fin m, child k) ν) :
    let B := ⋃ k : Fin m, child k
    let lamB : ℝ := (∫ y in Set.univ \ B, (dB y) ^ (-α) ∂ν) + (ν.real B) ^ (1 - α)
    ∀ x : Z,
      ultrametricExtensionOp dZ α ν (ultrametricWavelet child c) x =
        (lamB : ℂ) * ultrametricWavelet child c x := by
  intro B lamB x
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hmeas
  have hB_diff_meas : MeasurableSet (Set.univ \ B) := MeasurableSet.univ.diff hB_meas
  have hB_vol : ν.real B = (m : ℝ) * ρ := by
    rw [MeasureTheory.measureReal_iUnion_fintype hdisj hmeas]
    simp_rw [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB_pos : 0 < ν.real B := by
    rw [hB_vol]; exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hm)) hρ
  have h_out_B : ∀ z : Z,
      (∫ y in Set.univ \ B, distPowerKernel dZ α z y •
        (ultrametricWavelet child c z - ultrametricWavelet child c y) ∂ν) =
      ((∫ y in Set.univ \ B, (dB y) ^ (-α) ∂ν : ℝ) : ℂ) * ultrametricWavelet child c z := fun z ↦ by
    by_cases hz : z ∈ B
    · rw [MeasureTheory.setIntegral_congr_fun hB_diff_meas (g := fun y ↦
          ((dB y) ^ (-α) : ℝ) • ultrametricWavelet child c z) fun y hy ↦ by
          have hzy : z ≠ y := fun h ↦ hy.2 (h ▸ hz)
          rw [distPowerKernel_of_ne dZ α hzy, hout_dist y hy.2 z hz,
            ultrametricWavelet_apply_of_notMem child c hy.2, sub_zero],
        integral_smul_const, Complex.real_smul]
    · rw [MeasureTheory.setIntegral_congr_fun hB_diff_meas (g := fun _ ↦ (0 : ℂ)) fun y hy ↦ by
          rw [ultrametricWavelet_apply_of_notMem child c hz,
            ultrametricWavelet_apply_of_notMem child c hy.2, sub_self, smul_zero],
        MeasureTheory.integral_zero, ultrametricWavelet_apply_of_notMem child c hz, mul_zero]
  by_cases hx : x ∈ B
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    have hψx : ultrametricWavelet child c x = c i := ultrametricWavelet_apply_of_mem hdisj c hxi
    have hchild_eq : ∀ k : Fin m, Set.EqOn
        (fun y ↦ distPowerKernel dZ α x y •
          (ultrametricWavelet child c x - ultrametricWavelet child c y))
        (fun _ ↦ if k = i then (0 : ℂ) else ((ν.real B) ^ (-α) : ℝ) • (c i - c k))
        (child k) := fun k y hy ↦ by
      by_cases hki : k = i
      · subst hki
        simp [ultrametricWavelet_apply_of_mem hdisj c hxi,
          ultrametricWavelet_apply_of_mem hdisj c hy]
      · have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp (hdisj hki) hy (h ▸ hxi)
        simp [B, hki, distPowerKernel_of_ne dZ α hxy, hin_dist i k (Ne.symm hki) x hxi y hy,
          ultrametricWavelet_apply_of_mem hdisj c hxi, ultrametricWavelet_apply_of_mem hdisj c hy]
    obtain ⟨hint_B, hset_B⟩ := integrableOn_and_setIntegral_iUnion hmeas hdisj fun k ↦
      (MeasureTheory.integrableOn_const
        (C := if k = i then (0 : ℂ) else ((ν.real B) ^ (-α) : ℝ) • (c i - c k))
        (hs := MeasureTheory.measure_ne_top ν _) (hC := eNorm_ne_top)).congr_fun
        (hchild_eq k).symm (hmeas k)
    have h_in_B : (∫ y in B, distPowerKernel dZ α x y •
        (ultrametricWavelet child c x - ultrametricWavelet child c y) ∂ν) =
        (((ν.real B) ^ (1 - α) : ℝ) : ℂ) * c i := by
      rw [hset_B]
      have hchild_int : ∀ k : Fin m,
          (∫ y in child k, distPowerKernel dZ α x y •
            (ultrametricWavelet child c x - ultrametricWavelet child c y) ∂ν) =
          ((ν.real B) ^ (-α) : ℝ) * ((ρ : ℂ) * (c i - c k)) := fun k ↦ by
        rw [MeasureTheory.setIntegral_congr_fun (hmeas k) (hchild_eq k),
          MeasureTheory.setIntegral_const, hvol k]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki, Complex.real_smul]; ring
      simp_rw [hchild_int, ← Finset.mul_sum]
      have hsum_diff : (ρ : ℂ) * ∑ k : Fin m, (c i - c k) = (ν.real B : ℂ) * c i := by
        rw [Finset.mul_sum]
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum, mul_zero, sub_zero,
          hB_vol, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
      have hrpow : ν.real B * (ν.real B) ^ (-α) = (ν.real B) ^ (1 - α) := by
        rw [sub_eq_add_neg, Real.rpow_add hB_pos, Real.rpow_one]
      rw [hsum_diff, ← mul_assoc, ← Complex.ofReal_mul, mul_comm (ν.real B ^ (-α)), hrpow]
    have hint_compl : MeasureTheory.IntegrableOn
        (fun y ↦ distPowerKernel dZ α x y •
          (ultrametricWavelet child c x - ultrametricWavelet child c y)) Bᶜ ν := by
      rw [Set.compl_eq_univ_sdiff]
      refine MeasureTheory.IntegrableOn.congr_fun
        (hint_out.smul_const (ultrametricWavelet child c x)) (fun y hy ↦ ?_) hB_diff_meas
      have hxy : x ≠ y := fun h ↦ hy.2 (h ▸ hx)
      rw [distPowerKernel_of_ne dZ α hxy, hout_dist y hy.2 x hx,
        ultrametricWavelet_apply_of_notMem child c hy.2, sub_zero]
    rw [ultrametricExtensionOp_def, ← MeasureTheory.setIntegral_univ, ← Set.union_compl_self B,
      MeasureTheory.setIntegral_union disjoint_compl_right hB_meas.compl hint_B hint_compl,
      Set.compl_eq_univ_sdiff, h_in_B, h_out_B x, hψx]
    dsimp [lamB]; push_cast; ring
  · have hψx : ultrametricWavelet child c x = 0 := ultrametricWavelet_apply_of_notMem child c hx
    have h_in_B : (∫ y in B, distPowerKernel dZ α x y •
        (ultrametricWavelet child c x - ultrametricWavelet child c y) ∂ν) = 0 := by
      rw [MeasureTheory.setIntegral_congr_fun hB_meas (g := fun y ↦
          (-((dB x) ^ (-α) : ℝ)) • ultrametricWavelet child c y) fun y hy ↦ by
          have hxy : x ≠ y := fun h ↦ hx (h ▸ hy)
          rw [distPowerKernel_of_ne dZ α hxy, hout_symm x hx y hy, hψx,
            zero_sub, smul_neg, ← neg_smul],
        MeasureTheory.integral_smul, ← MeasureTheory.integral_indicator hB_meas,
        MeasureTheory.integral_congr_ae (g := ultrametricWavelet child c)
          (Filter.Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ B
            · simp [hy]
            · simp [hy, ultrametricWavelet_apply_of_notMem child c hy]),
        integral_ultrametricWavelet_eq_zero ν hmeas hvol hsum, smul_zero]
    have hint_B : MeasureTheory.IntegrableOn
        (fun y ↦ distPowerKernel dZ α x y •
          (ultrametricWavelet child c x - ultrametricWavelet child c y)) B ν :=
      (integrableOn_and_setIntegral_iUnion hmeas hdisj fun k ↦
        (MeasureTheory.integrableOn_const (C := (-((dB x) ^ (-α) : ℝ)) • c k)
          (hs := MeasureTheory.measure_ne_top ν _) (hC := eNorm_ne_top)).congr_fun (fun y hy ↦ by
          have hyB : y ∈ B := Set.mem_iUnion.mpr ⟨k, hy⟩
          have hxy : x ≠ y := fun h ↦ hx (h ▸ hyB)
          rw [distPowerKernel_of_ne dZ α hxy, hout_symm x hx y hyB, hψx,
            zero_sub, ultrametricWavelet_apply_of_mem hdisj c hy, smul_neg, ← neg_smul])
          (hmeas k)).1
    have hint_compl : MeasureTheory.IntegrableOn
        (fun y ↦ distPowerKernel dZ α x y •
          (ultrametricWavelet child c x - ultrametricWavelet child c y)) Bᶜ ν := by
      rw [Set.compl_eq_univ_sdiff]
      exact (MeasureTheory.integrableOn_zero (μ := ν) (s := Set.univ \ B)).congr_fun
        (fun y hy ↦ by
          rw [hψx, ultrametricWavelet_apply_of_notMem child c hy.2, sub_self, smul_zero])
        hB_diff_meas
    rw [ultrametricExtensionOp_def, ← MeasureTheory.setIntegral_univ, ← Set.union_compl_self B,
      MeasureTheory.setIntegral_union disjoint_compl_right hB_meas.compl hint_B hint_compl,
      Set.compl_eq_univ_sdiff, h_in_B, h_out_B x, hψx]; simp

section ClusterSubspace

variable {Z V : Type*} [MeasurableSpace Z] [Finite V]

/-- Linear embedding of cluster-valued functions `VrCluster G w ε → ℂ` into
`MeasureTheory.Lp ℂ 2 ν` as functions constant on each cluster `clusterRegion G w ε ballOf C`. -/
@[expose] noncomputable def clusterConstEmbed (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v)) :
    (VrCluster G w ε → ℂ) →ₗ[ℂ] MeasureTheory.Lp ℂ 2 ν where
  toFun g := ∑ C : VrCluster G w ε,
    MeasureTheory.indicatorConstLp 2
      (measurableSet_clusterRegion G w ε ballOf hmeas C)
      (MeasureTheory.measure_ne_top ν _) (g C)
  map_add' g₁ g₂ := by
    simp only [Pi.add_apply, ← MeasureTheory.indicatorConstLp_add, Finset.sum_add_distrib]
  map_smul' a g := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ MeasureTheory.Lp.ext ?_
    filter_upwards [MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := ν)
        (hs := measurableSet_clusterRegion G w ε ballOf hmeas C)
        (hμs := MeasureTheory.measure_ne_top ν _) (c := a * g C),
      MeasureTheory.indicatorConstLp_coeFn (p := 2) (μ := ν)
        (hs := measurableSet_clusterRegion G w ε ballOf hmeas C)
        (hμs := MeasureTheory.measure_ne_top ν _) (c := g C),
      MeasureTheory.Lp.coeFn_smul a (MeasureTheory.indicatorConstLp 2
        (measurableSet_clusterRegion G w ε ballOf hmeas C)
        (MeasureTheory.measure_ne_top ν _) (g C))] with x h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
    by_cases hxC : x ∈ clusterRegion G w ε ballOf C <;> simp [hxC]

lemma clusterConstEmbed_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (g : VrCluster G w ε → ℂ) :
    clusterConstEmbed G w ε ν ballOf hmeas g =
      ∑ C : VrCluster G w ε,
        MeasureTheory.indicatorConstLp 2
          (measurableSet_clusterRegion G w ε ballOf hmeas C)
          (MeasureTheory.measure_ne_top ν _) (g C) := rfl

/-- Weighted inner-product identity for `clusterConstEmbed`. -/
theorem inner_clusterConstEmbed_eq (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    (g₁ g₂ : VrCluster G w ε → ℂ) :
    ⟪clusterConstEmbed G w ε ν ballOf hmeas g₁,
      clusterConstEmbed G w ε ν ballOf hmeas g₂⟫_ℂ =
      ∑ C : VrCluster G w ε,
        (clusterMeasure G w ε ν ballOf C : ℂ) * star (g₁ C) * g₂ C := by
  simp only [clusterConstEmbed_def, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
  rw [Finset.sum_eq_single C₁]
  · rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp
        (measurableSet_clusterRegion G w ε ballOf hmeas C₁)
        (measurableSet_clusterRegion G w ε ballOf hmeas C₁)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      Set.inter_self, ← clusterMeasure_eq_measure_real_clusterRegion G w ε ν ballOf hmeas hdisj C₁,
      Complex.real_smul, RCLike.inner_apply, mul_comm (g₂ C₁), mul_assoc]; rfl
  · intro C₂ _ hne
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp
        (measurableSet_clusterRegion G w ε ballOf hmeas C₂)
        (measurableSet_clusterRegion G w ε ballOf hmeas C₁)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      (pairwise_disjoint_clusterRegion G w ε ballOf hdisj hne).inter_eq,
      MeasureTheory.measureReal_empty, zero_smul]
  · exact fun hC ↦ absurd (Finset.mem_univ C₁) hC

/-- Subspace of `MeasureTheory.Lp ℂ 2 ν` consisting of functions constant on each cluster
`clusterRegion G w ε ballOf C`. -/
@[expose] noncomputable def clusterConstSubspace (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v)) :
    Submodule ℂ (MeasureTheory.Lp ℂ 2 ν) :=
  LinearMap.range (clusterConstEmbed G w ε ν ballOf hmeas)

lemma clusterConstSubspace_def (G : SimpleGraph V) (w : V → V → ℝ) (ε : ℝ)
    [Fintype (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν]
    (ballOf : V → Set Z) (hmeas : ∀ v : V, MeasurableSet (ballOf v)) :
    clusterConstSubspace G w ε ν ballOf hmeas =
      LinearMap.range (clusterConstEmbed G w ε ν ballOf hmeas) := rfl

/-- Every zero-mean local ultrametric wavelet supported inside a single cluster region
`clusterRegion G w ε ballOf C₀` lies in `(clusterConstSubspace G w ε ν ballOf hmeas)ᗮ`. -/
theorem ultrametricWaveletLp_mem_orthogonal_clusterConstSubspace (G : SimpleGraph V)
    (w : V → V → ℝ) (ε : ℝ) [Fintype (VrCluster G w ε)]
    (ν : MeasureTheory.Measure Z) [MeasureTheory.IsFiniteMeasure ν] (ballOf : V → Set Z)
    (hmeas : ∀ v : V, MeasurableSet (ballOf v))
    (hdisj : Pairwise (Function.onFun Disjoint ballOf))
    {m : ℕ} {child : Fin m → Set Z} (hmeas_c : ∀ k : Fin m, MeasurableSet (child k))
    {C₀ : VrCluster G w ε} (hsupp : (⋃ k : Fin m, child k) ⊆ clusterRegion G w ε ballOf C₀)
    {c : Fin m → ℂ} (hmean : ∑ k : Fin m, (ν.real (child k) : ℂ) * c k = 0) :
    ultrametricWaveletLp ν child hmeas_c c ∈
      (clusterConstSubspace G w ε ν ballOf hmeas)ᗮ := by
  rw [Submodule.mem_orthogonal]; rintro _ ⟨g, rfl⟩
  simp only [clusterConstEmbed_def, ultrametricWaveletLp_def, sum_inner, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun C _ ↦ ?_
  by_cases hC : C = C₀
  · subst hC
    have hterm : ∀ k : Fin m,
        ⟪MeasureTheory.indicatorConstLp 2
            (measurableSet_clusterRegion G w ε ballOf hmeas C)
            (MeasureTheory.measure_ne_top ν _) (g C),
          MeasureTheory.indicatorConstLp 2 (hmeas_c k)
            (MeasureTheory.measure_ne_top ν _) (c k)⟫_ℂ =
          star (g C) * ((ν.real (child k) : ℂ) * c k) := fun k ↦ by
      rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp
          (measurableSet_clusterRegion G w ε ballOf hmeas C) (hmeas_c k)
          (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
        Set.inter_eq_right.mpr ((Set.subset_iUnion _ k).trans hsupp),
        Complex.real_smul, RCLike.inner_apply, starRingEnd_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum, hmean, mul_zero]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MeasureTheory.L2.inner_indicatorConstLp_indicatorConstLp
        (measurableSet_clusterRegion G w ε ballOf hmeas C) (hmeas_c k)
        (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _),
      ((pairwise_disjoint_clusterRegion G w ε ballOf hdisj hC).mono_right
        ((Set.subset_iUnion _ k).trans hsupp)).inter_eq,
      MeasureTheory.measureReal_empty, zero_smul]

end ClusterSubspace

/-! ### Weight-indexed quotient Laplacian, unified operator `H_ε`, and Theorem 3.7 -/

section Theorem37

/-- Weight-indexed inter-cluster kernel `m C' * d_ε(C, C')^{-α}` (`0` on the diagonal). -/
noncomputable def quotientMeasureKernelOfWeights {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (m : VrCluster G w ε → ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ := by
  classical
  exact Matrix.of fun C C' ↦ if C = C' then 0 else m C' * (quotientDist G w ε C C') ^ (-α)

lemma quotientMeasureKernelOfWeights_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (m : VrCluster G w ε → ℝ) :
    quotientMeasureKernelOfWeights G w ε α m = by
      classical
      exact Matrix.of fun C C' ↦
        if C = C' then 0 else m C' * (quotientDist G w ε C C') ^ (-α) := by rfl

@[simp, grind =]
lemma quotientMeasureKernelOfWeights_diag {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (m : VrCluster G w ε → ℝ) (C : VrCluster G w ε) :
    quotientMeasureKernelOfWeights G w ε α m C C = 0 := by
  classical
  simp [quotientMeasureKernelOfWeights]

@[simp, grind =]
lemma quotientMeasureKernelOfWeights_of_ne {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) (m : VrCluster G w ε → ℝ) {C C' : VrCluster G w ε} (hne : C ≠ C') :
    quotientMeasureKernelOfWeights G w ε α m C C' = m C' * (quotientDist G w ε C C') ^ (-α) := by
  classical
  simp [quotientMeasureKernelOfWeights, hne]

/-- Quotient measure Laplacian matrix associated with cluster weights `m : VrCluster G w ε → ℝ`. -/
noncomputable def quotientMeasureLaplacianOfWeights {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℝ :=
  kernelLaplacian fun C C' ↦ quotientMeasureKernelOfWeights G w ε α m C C'

lemma quotientMeasureLaplacianOfWeights_def {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) :
    quotientMeasureLaplacianOfWeights G w ε α m =
      kernelLaplacian fun C C' ↦ quotientMeasureKernelOfWeights G w ε α m C C' := by rfl

@[simp, grind =]
theorem quotientMeasureLaplacianOfWeights_mulVec {V : Type*} (G : SimpleGraph V) (w : V → V → ℝ)
    (ε α : ℝ) [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (f : VrCluster G w ε → ℝ) (C : VrCluster G w ε) :
    (quotientMeasureLaplacianOfWeights G w ε α m *ᵥ f) C =
      ∑ C' : VrCluster G w ε, quotientMeasureKernelOfWeights G w ε α m C C' * (f C - f C') :=
  kernelLaplacian_mulVec _ f C

/-- When vertex discs `ballOf` satisfy `clusterMeasure G w ε ν ballOf C = m C` on every cluster,
`quotientMeasureLaplacian` equals `quotientMeasureLaplacianOfWeights`. -/
theorem quotientMeasureLaplacian_eq_ofWeights {Z V : Type*} [MeasurableSpace Z] [Finite V]
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ) [Fintype (VrCluster G w ε)]
    [DecidableEq (VrCluster G w ε)] (ν : MeasureTheory.Measure Z) (ballOf : V → Set Z)
    (m : VrCluster G w ε → ℝ) (hball : ∀ C, clusterMeasure G w ε ν ballOf C = m C) :
    quotientMeasureLaplacian G w ε α ν ballOf = quotientMeasureLaplacianOfWeights G w ε α m := by
  have hk : (fun C C' ↦ quotientMeasureKernel G w ε α ν ballOf C C') =
      (fun C C' ↦ quotientMeasureKernelOfWeights G w ε α m C C') := by
    ext C C'; by_cases h : C = C'
    · subst h; simp
    · simp [h, hball C']
  rw [quotientMeasureLaplacian_def, quotientMeasureLaplacianOfWeights_def, hk]

/-- The unified locally ultrametric operator `H_ε` on `Σ C : VrCluster G w ε, Z C` induced by
`quotientDist G w ε`, exponent `α`, and disjoint-union measure `clusterExtensionMeasure m μ`. -/
noncomputable def locallyUltrametricHepsOp {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    {ε : ℝ} {Z : VrCluster G w ε → Type*} [DecidableEq (VrCluster G w ε)]
    [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)] (α : ℝ)
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, MeasureTheory.Measure (Z C))
    (f : (Σ C : VrCluster G w ε, Z C) → ℂ) (p : Σ C : VrCluster G w ε, Z C) : ℂ :=
  locallyUltrametricOp (quotientDist G w ε) α (clusterExtensionMeasure m μ) f p

lemma locallyUltrametricHepsOp_def {V : Type*} {G : SimpleGraph V} {w : V → V → ℝ}
    {ε : ℝ} {Z : VrCluster G w ε → Type*} [DecidableEq (VrCluster G w ε)]
    [∀ C, Dist (Z C)] [∀ C, MeasurableSpace (Z C)] (α : ℝ)
    (m : VrCluster G w ε → ℝ) (μ : ∀ C, MeasureTheory.Measure (Z C))
    (f : (Σ C : VrCluster G w ε, Z C) → ℂ) (p : Σ C : VrCluster G w ε, Z C) :
    locallyUltrametricHepsOp α m μ f p =
      locallyUltrametricOp (quotientDist G w ε) α (clusterExtensionMeasure m μ) f p := by rfl

private noncomputable def symmetrizedQuotientLaplacianOfWeights {V : Type*}
    (G : SimpleGraph V) (w : V → V → ℝ) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) : Matrix (VrCluster G w ε) (VrCluster G w ε) ℂ :=
  Matrix.of fun C C' ↦
    ((Real.sqrt (m C) * (Real.sqrt (m C'))⁻¹ *
        quotientMeasureLaplacianOfWeights G w ε α m C C' : ℝ) : ℂ)

private lemma isHermitian_symmetrizedQuotientLaplacianOfWeights {V : Type*} [Finite V]
    {G : SimpleGraph V} {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    (m : VrCluster G w ε → ℝ) (hm : ∀ C, 0 < m C) :
    (symmetrizedQuotientLaplacianOfWeights G w ε α m).IsHermitian := by
  ext C C'
  rw [Matrix.conjTranspose_apply]
  dsimp [symmetrizedQuotientLaplacianOfWeights]
  rw [Complex.conj_ofReal]; congr 1
  by_cases hC : C = C'
  · subst hC; rfl
  · have hC' : C' ≠ C := Ne.symm hC
    have hL₁ : quotientMeasureLaplacianOfWeights G w ε α m C' C =
        -(m C * (quotientDist G w ε C' C) ^ (-α)) := by
      rw [quotientMeasureLaplacianOfWeights_def, kernelLaplacian_apply_of_ne _ hC',
        quotientMeasureKernelOfWeights_of_ne _ _ _ _ _ hC']
    have hL₂ : quotientMeasureLaplacianOfWeights G w ε α m C C' =
        -(m C' * (quotientDist G w ε C C') ^ (-α)) := by
      rw [quotientMeasureLaplacianOfWeights_def, kernelLaplacian_apply_of_ne _ hC,
        quotientMeasureKernelOfWeights_of_ne _ _ _ _ _ hC]
    have hdist : quotientDist G w ε C C' = quotientDist G w ε C' C :=
      SimpleGraph.weightedDist_symm (isPosEdgeWeight_quotientEdgeWeight hw ε).symm C C'
    rw [hL₁, hL₂, hdist]
    have hsC : Real.sqrt (m C) ≠ 0 := (Real.sqrt_pos.mpr (hm C)).ne'
    have hsC' : Real.sqrt (m C') ≠ 0 := (Real.sqrt_pos.mpr (hm C')).ne'
    field_simp [hsC, hsC']
    rw [Real.sq_sqrt (hm C).le, Real.sq_sqrt (hm C').le]
    ring

/-- **Theorem 3.7** (`\label{locallyUltrametricSpectrum}`, `locUltraGraphs.tex` lines 985–1012):
`MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)` admits a complete orthonormal `HilbertBasis`
of eigenfunctions of the single unified operator `locallyUltrametricHepsOp α m μ` (`H_ε`),
consisting of:
1. an orthonormal eigenbasis `{patchClusterEmbed m μ (g k)}` of `patchClusterSubspace m μ`
   diagonalizing both `quotientMeasureLaplacianOfWeights G w ε α m` and
   `locallyUltrametricHepsOp α m μ` with eigenvalues `eigval k`, and
2. all intra-cluster ultrametric wavelets `patchWaveletLp m μ C v j` lying in
   `(patchClusterSubspace m μ)ᗮ` whose pointwise representatives `patchWaveletFun m μ C v j`
   diagonalize the same unified operator `locallyUltrametricHepsOp α m μ` with eigenvalues
   `λ_{C, v} = (∫ y in Bᶜ, d_ε(⟨C, x₀⟩, y)^{-α} dν(y)) + ν(B)^{1 - α}`. -/
theorem locallyUltrametricSpectrum_decomp {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    {Z : VrCluster G w ε → Type*} [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
    [∀ C, Nonempty (Z C)] [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)]
    [∀ C, MeasurableSpace (Z C)] [∀ C, BorelSpace (Z C)]
    (m : VrCluster G w ε → ℝ) (hm : ∀ C, 0 < m C)
    (μ : ∀ C, MeasureTheory.Measure (Z C)) [∀ C, MeasureTheory.IsEquityMeasure (μ C)]
    (hcompat : ∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)), v.diam = m C * (μ C).real v.disc) :
    ∃ (b : HilbertBasis
        (VrCluster G w ε ⊕ Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1))
        ℂ (MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)))
      (eigval : VrCluster G w ε → ℝ) (g : VrCluster G w ε → VrCluster G w ε → ℂ),
      (∀ k : VrCluster G w ε, b (Sum.inl k) = patchClusterEmbed m μ (g k)) ∧
      (Submodule.span ℂ (Set.range (fun k ↦ b (Sum.inl k))) = patchClusterSubspace m μ) ∧
      (∀ (k C : VrCluster G w ε),
        ((quotientMeasureLaplacianOfWeights G w ε α m).map Complex.ofReal *ᵥ g k) C =
          (eigval k : ℂ) * g k C) ∧
      (∀ (k C : VrCluster G w ε) (x : Z C),
        locallyUltrametricHepsOp α m μ (fun p ↦ g k p.1) ⟨C, x⟩ = (eigval k : ℂ) * g k C) ∧
      (∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)) (j : Fin (v.branching - 1)),
        b (Sum.inr ⟨C, v, j⟩) = patchWaveletLp m μ C v j ∧
        b (Sum.inr ⟨C, v, j⟩) ∈ (patchClusterSubspace m μ)ᗮ ∧
        ∀ p : Σ C' : VrCluster G w ε, Z C',
          let ν := clusterExtensionMeasure m μ
          let B : Set (Σ C', Z C') := Sigma.mk C '' v.disc
          let x₀ : Z C := Classical.choose v.disc_nonempty
          locallyUltrametricHepsOp α m μ (patchWaveletFun m μ C v j) p =
            (((∫ y in Bᶜ,
                (locallyUltrametricExtensionDist (quotientDist G w ε) ⟨C, x₀⟩ y) ^ (-α) ∂ν) +
              (ν.real B) ^ (1 - α) : ℝ) : ℂ) * patchWaveletFun m μ C v j p) := by
  have hS := isHermitian_symmetrizedQuotientLaplacianOfWeights hw ε α m hm
  let bS := hS.eigenvectorBasis
  let eigval : VrCluster G w ε → ℝ := hS.eigenvalues
  let g : VrCluster G w ε → VrCluster G w ε → ℂ := fun k C ↦
    ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * (bS k).ofLp C
  let e : VrCluster G w ε → MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ) :=
    fun k ↦ patchClusterEmbed m μ (g k)
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]; intro k₁ k₂
    rw [inner_patchClusterEmbed_eq m μ (fun C ↦ (hm C).le)]
    have hterm : ∀ C : VrCluster G w ε,
        (m C : ℂ) * star (g k₁ C) * g k₂ C = star ((bS k₁).ofLp C) * (bS k₂).ofLp C := fun C ↦ by
      dsimp [g]
      have hs : (Real.sqrt (m C) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm C)).ne'
      have hmC : (m C : ℂ) = (Real.sqrt (m C) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (hm C).le]
      rw [map_mul, map_inv₀, Complex.conj_ofReal, hmC]; field_simp [hs]
    simp_rw [hterm]
    have horth := bS.inner_eq_ite k₁ k₂
    rw [PiLp.inner_apply] at horth
    simpa only [RCLike.inner_apply, starRingEnd_apply, mul_comm ((bS k₂).ofLp _)] using horth
  have he_span : Submodule.span ℂ (Set.range e) = patchClusterSubspace m μ := by
    refine le_antisymm (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦
        hk ▸ (mem_patchClusterSubspace_iff m μ _).mpr ⟨g k, rfl⟩) ?_
    intro u hu
    obtain ⟨φ, rfl⟩ := (mem_patchClusterSubspace_iff m μ u).mp hu
    let v : EuclideanSpace ℂ (VrCluster G w ε) :=
      WithLp.toLp 2 fun C ↦ ((Real.sqrt (m C) : ℝ) : ℂ) * φ C
    have hφ : φ = ∑ k : VrCluster G w ε, (bS.repr v k) • g k := by
      ext C
      have hC := congrFun (congrArg WithLp.ofLp (bS.sum_repr v).symm) C
      simp only [v, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hC
      have hs : (Real.sqrt (m C) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm C)).ne'
      calc φ C = ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * (((Real.sqrt (m C) : ℝ) : ℂ) * φ C) := by
            field_simp [hs]
        _ = ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ * ∑ k, bS.repr v k * (bS k).ofLp C := by rw [hC]
        _ = (∑ k, (bS.repr v k) • g k) C := by
            rw [Finset.mul_sum]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, g]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hφ, map_sum]
    exact Submodule.sum_mem _ fun k _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hL_eig : ∀ k C,
      ((quotientMeasureLaplacianOfWeights G w ε α m).map Complex.ofReal *ᵥ g k) C =
        (eigval k : ℂ) * g k C := fun k C ↦ by
    have heig_C := congrFun (hS.mulVec_eigenvectorBasis k) C
    simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_mul] at heig_C
    have hsC : (Real.sqrt (m C) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hm C)).ne'
    have hrow : ((quotientMeasureLaplacianOfWeights G w ε α m).map Complex.ofReal *ᵥ g k) C =
        ((Real.sqrt (m C) : ℝ) : ℂ)⁻¹ *
          ((symmetrizedQuotientLaplacianOfWeights G w ε α m *ᵥ (bS k).ofLp) C) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
        symmetrizedQuotientLaplacianOfWeights, Matrix.of_apply, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun C' _ ↦ by push_cast; field_simp [hsC]
    rw [hrow, heig_C]; dsimp [g, eigval]; ring
  let b := hilbertBasis_of_patchCluster_orthonormal m μ hm e he_orth he_span
  refine ⟨b, eigval, g,
    fun k ↦ hilbertBasis_of_patchCluster_orthonormal_inl m μ hm e he_orth he_span k,
    by simpa only [b, hilbertBasis_of_patchCluster_orthonormal_inl] using he_span,
    hL_eig, fun k C x ↦ ?_, fun C v j ↦ ?_⟩
  · rw [locallyUltrametricHepsOp_def, locallyUltrametricOp_clusterConst_eq (quotientDist G w ε) α
      m μ (fun C' ↦ (hm C').le) (fun _ _ ↦ rfl) C x, ← hL_eig k C]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C)]
    have hdiag : (quotientMeasureLaplacianOfWeights G w ε α m C C : ℂ) =
        ∑ C' ∈ Finset.univ.erase C,
          ((m C' * (quotientDist G w ε C C') ^ (-α) : ℝ) : ℂ) := by
      rw [quotientMeasureLaplacianOfWeights_def, kernelLaplacian_apply_diag, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun C' hC' ↦ by
        rw [quotientMeasureKernelOfWeights_of_ne _ _ _ _ _ (Finset.ne_of_mem_erase hC').symm]
    rw [hdiag, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun C' hC' ↦ ?_
    rw [quotientMeasureLaplacianOfWeights_def,
      kernelLaplacian_apply_of_ne _ (Finset.ne_of_mem_erase hC').symm,
      quotientMeasureKernelOfWeights_of_ne _ _ _ _ _ (Finset.ne_of_mem_erase hC').symm,
      Complex.ofReal_neg]; ring
  · refine ⟨hilbertBasis_of_patchCluster_orthonormal_inr m μ hm e he_orth he_span C v j, ?_,
      fun p ↦ ?_⟩
    · rw [hilbertBasis_of_patchCluster_orthonormal_inr]
      exact patchWaveletLp_mem_orthogonal_patchClusterSubspace m μ (fun C' ↦ (hm C').le) C v j
    · rw [locallyUltrametricHepsOp_def]
      exact locallyUltrametricOp_patchWavelet_eq_of_equity (quotientDist G w ε) α m μ hm C v
        (hcompat C v) j p

/-- Corollary of Theorem 3.7 connecting `locallyUltrametricSpectrum_decomp` directly to
`quotientMeasureLaplacian G w ε α ν ballOf` whenever vertex discs `ballOf` satisfy
`clusterMeasure G w ε (clusterExtensionMeasure m μ) ballOf C = m C` on every cluster. -/
theorem locallyUltrametricSpectrum_decomp_of_ballOf {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (ε α : ℝ)
    [Fintype (VrCluster G w ε)] [DecidableEq (VrCluster G w ε)]
    {Z : VrCluster G w ε → Type*} [∀ C, MetricSpace (Z C)] [∀ C, IsUltrametricDist (Z C)]
    [∀ C, Nonempty (Z C)] [∀ C, CompactSpace (Z C)] [∀ C, PerfectSpace (Z C)]
    [∀ C, MeasurableSpace (Z C)] [∀ C, BorelSpace (Z C)]
    (m : VrCluster G w ε → ℝ) (hm : ∀ C, 0 < m C)
    (μ : ∀ C, MeasureTheory.Measure (Z C)) [∀ C, MeasureTheory.IsEquityMeasure (μ C)]
    (hcompat : ∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)), v.diam = m C * (μ C).real v.disc)
    (ballOf : V → Set (Σ C : VrCluster G w ε, Z C))
    (hball : ∀ C, clusterMeasure G w ε (clusterExtensionMeasure m μ) ballOf C = m C) :
    ∃ (b : HilbertBasis
        (VrCluster G w ε ⊕ Σ (C : VrCluster G w ε) (v : MichonVertex (Z C)), Fin (v.branching - 1))
        ℂ (MeasureTheory.Lp ℂ 2 (clusterExtensionMeasure m μ)))
      (eigval : VrCluster G w ε → ℝ) (g : VrCluster G w ε → VrCluster G w ε → ℂ),
      (∀ k : VrCluster G w ε, b (Sum.inl k) = patchClusterEmbed m μ (g k)) ∧
      (Submodule.span ℂ (Set.range (fun k ↦ b (Sum.inl k))) = patchClusterSubspace m μ) ∧
      (∀ (k C : VrCluster G w ε),
        ((quotientMeasureLaplacian G w ε α (clusterExtensionMeasure m μ) ballOf).map
            Complex.ofReal *ᵥ g k) C = (eigval k : ℂ) * g k C) ∧
      (∀ (k C : VrCluster G w ε) (x : Z C),
        locallyUltrametricHepsOp α m μ (fun p ↦ g k p.1) ⟨C, x⟩ = (eigval k : ℂ) * g k C) ∧
      (∀ (C : VrCluster G w ε) (v : MichonVertex (Z C)) (j : Fin (v.branching - 1)),
        b (Sum.inr ⟨C, v, j⟩) = patchWaveletLp m μ C v j ∧
        b (Sum.inr ⟨C, v, j⟩) ∈ (patchClusterSubspace m μ)ᗮ ∧
        ∀ p : Σ C' : VrCluster G w ε, Z C',
          let ν := clusterExtensionMeasure m μ
          let B : Set (Σ C', Z C') := Sigma.mk C '' v.disc
          let x₀ : Z C := Classical.choose v.disc_nonempty
          locallyUltrametricHepsOp α m μ (patchWaveletFun m μ C v j) p =
            (((∫ y in Bᶜ,
                (locallyUltrametricExtensionDist (quotientDist G w ε) ⟨C, x₀⟩ y) ^ (-α) ∂ν) +
              (ν.real B) ^ (1 - α) : ℝ) : ℂ) * patchWaveletFun m μ C v j p) := by
  rw [quotientMeasureLaplacian_eq_ofWeights G w ε α (clusterExtensionMeasure m μ) ballOf m hball]
  exact locallyUltrametricSpectrum_decomp hw ε α m hm μ hcompat

private lemma padicInt_equityMeasure_disc_eq {p : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    (μ : MeasureTheory.Measure ℤ_[p]) [MeasureTheory.IsEquityMeasure μ] :
    ∀ (k : ℕ) (a : ZMod (p ^ k)),
      μ.real (PadicInt.michonVertexEquiv p ⟨k, a⟩).disc = (p : ℝ)⁻¹ ^ k := by
  intro k
  induction k with
  | zero =>
    intro a
    have hdisc : (PadicInt.michonVertexEquiv p ⟨0, a⟩).disc = Set.univ := by
      let _ : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
      ext x
      simp only [PadicInt.michonVertexEquiv_disc, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact Subsingleton.elim _ _
    rw [hdisc, MeasureTheory.probReal_univ, pow_zero]
  | succ k ih =>
    intro b
    let a : ZMod (p ^ k) := ZMod.cast b
    have hchild : PadicInt.michonVertexEquiv p ⟨k + 1, b⟩ ∈
        (PadicInt.michonVertexEquiv p ⟨k, a⟩).children :=
      (PadicInt.mem_children_michonVertexEquiv_iff (p := p)).mpr ⟨b, rfl, rfl⟩
    rw [MeasureTheory.IsEquityMeasure.measure_child _ hchild,
      PadicInt.michonVertexEquiv_branching, ih a, pow_succ']

/-- Non-vacuity witness for `locallyUltrametricSpectrum_decomp` and
`locallyUltrametricSpectrum_decomp_of_ballOf`: on the connected complete graph `⊤` on `Fin 2` with
uniform edge weight `2`, threshold `ε = 1`, `2`-adic integer patches `Z C = ℤ_[2]` with unit
weights `m C = 1`, and a `2`-adic equity measure `μ`, all hypotheses hold simultaneously with two
distinct Vietoris–Rips clusters. -/
theorem locallyUltrametricSpectrum_nonvacuity :
    ∃ (G : SimpleGraph (Fin 2)) (w : Fin 2 → Fin 2 → ℝ) (ε : ℝ)
      (_ : MeasurableSpace ℤ_[2]),
      BorelSpace ℤ_[2] ∧ G.Connected ∧ G.IsPosEdgeWeight w ∧ Nontrivial (VrCluster G w ε) ∧
      ∃ (m : VrCluster G w ε → ℝ) (μ : ∀ _ : VrCluster G w ε, MeasureTheory.Measure ℤ_[2]),
        (∀ C, 0 < m C) ∧ (∀ C, MeasureTheory.IsEquityMeasure (μ C)) ∧
        (∀ C (v : MichonVertex ℤ_[2]), v.diam = m C * (μ C).real v.disc) ∧
        ∃ ballOf : Fin 2 → Set (Σ _ : VrCluster G w ε, ℤ_[2]),
          ∀ C, clusterMeasure G w ε (clusterExtensionMeasure m μ) ballOf C = m C := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℤ_[2] := borel ℤ_[2]
  have hBorel : BorelSpace ℤ_[2] := ⟨rfl⟩
  let G : SimpleGraph (Fin 2) := ⊤
  let w : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)
  have hconn : G.Connected := SimpleGraph.connected_top
  have hw : G.IsPosEdgeWeight w := SimpleGraph.isPosEdgeWeight_const G (by norm_num : (0 : ℝ) < 2)
  have hne_clust : vrClusterMk G w 1 0 ≠ vrClusterMk G w 1 1 := by
    intro heq
    have hreach : (edgeThresholdGraph G w 1).Reachable 0 1 :=
      (vr_reachable_iff_edgeThreshold_reachable hconn hw 1 0 1).mp (vrClusterMk_eq_iff.mp heq)
    obtain ⟨p⟩ := hreach
    cases p with
    | @cons _ v _ hadj _ =>
      have hw1 : w 0 v ≤ 1 := ((edgeThresholdGraph_adj G w 1 0 v).mp hadj).2.1
      linarith [show w 0 v = 2 from rfl]
  obtain ⟨μ₀, hμ₀⟩ := MeasureTheory.exists_isEquityMeasure ℤ_[2]
  let m : VrCluster G w 1 → ℝ := fun _ ↦ 1
  let μ : ∀ _ : VrCluster G w 1, MeasureTheory.Measure ℤ_[2] := fun _ ↦ μ₀
  let ballOf : Fin 2 → Set (Σ _ : VrCluster G w 1, ℤ_[2]) := fun u ↦
    Set.range (Sigma.mk (β := fun _ : VrCluster G w 1 ↦ ℤ_[2]) (vrClusterMk G w 1 u))
  refine ⟨G, w, 1, borel ℤ_[2], hBorel, hconn, hw, ⟨⟨_, _, hne_clust⟩⟩, m, μ,
    fun _ ↦ one_pos, fun _ ↦ hμ₀, fun _ v ↦ ?_, ballOf, fun C ↦ ?_⟩
  · obtain ⟨⟨k, a⟩, rfl⟩ := (PadicInt.michonVertexEquiv 2).surjective v
    rw [PadicInt.michonVertexEquiv_diam, one_mul, padicInt_equityMeasure_disc_eq μ₀ k a]
  · classical
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      have hmem : ∀ v : Fin 2, vrClusterMk G w 1 v = vrClusterMk G w 1 u → v = u := fun v hv ↦ by
        fin_cases u <;> fin_cases v
        · rfl
        · exact absurd hv.symm hne_clust
        · exact absurd hv hne_clust
        · rfl
      rw [clusterMeasure_eq_sum_filter, Finset.sum_eq_single u]
      · exact clusterExtensionMeasure_real_range_sigmaMk m μ (vrClusterMk G w 1 u) zero_le_one
      · exact fun v hv hvu ↦ absurd (hmem v (Finset.mem_filter.mp hv).2) hvu
      · exact fun hu ↦ False.elim (hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩))

end Theorem37

end KozyrevWavelets

end Papers.arxiv_2412_20591
