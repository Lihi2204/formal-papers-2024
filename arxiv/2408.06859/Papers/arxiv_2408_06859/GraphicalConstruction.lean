module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.Defs
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2408_06859.DiscreteAveraging
public import Papers.arxiv_2408_06859.PoissonClock
public import Papers.arxiv_2408_06859.SubcriticalPercolation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Time Graphical Construction and Semigroup Composition

This module defines the single-slice chronological update operator `sliceUpdate`, the
continuous-time graphical averaging process `avgProcess`, and the dual Sharing-a-Drink (SAD)
transition kernel `sadKernel` on countable bounded-degree graphs `G = (V, E)`, together with
locality on sealed finite boxes, interval subdivision invariance, and almost-sure semigroup
composition under time addition.

## Main declarations

* `incidentEdgeFinset`, `mem_incidentEdgeFinset`, `incidentEdgeFinset_mono`: finite edge
  neighborhoods of finite vertex sets.
* `IsGoodSlice`, `IsEdgePoissonClocks.ae_isGoodSlice`, `sliceUpdate`, `IsSealedFinset`,
  `sliceUpdate_eq_applyUpdates_of_sealed`, `sliceUpdate_subdivide`: single-slice finite-cluster
  update operator and its locality and subdivision invariants.
* `avgProcessSteps`, `IsGoodAllSlices`, `IsEdgePoissonClocks.ae_isGoodAllSlices`, `avgProcess`,
  `sadKernel`, `sadKernel_eq_avgProcess_dirac`, `avgProcess_of_nonpos`, `sadKernel_of_nonpos`,
  `IsSealedAllSlices`, `avgProcess_eq_applyUpdates_of_sealed`, `avgProcess_add_ae`:
  continuous-time graphical averaging process and dual SAD kernel.

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Definition 1
  (`\label{basicdef}`, lines 131–149) and Section 2 graphical construction (lines 220–261).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section SliceUpdates

/-- The finite set of edges of `G` incident to at least one vertex in `B : Finset V`. -/
def incidentEdgeFinset {V : Type*} (G : SimpleGraph V)
    (hloc : ∀ x : V, (G.neighborSet x).Finite) (B : Finset V) : Finset G.edgeSet := by
  classical
  exact B.biUnion fun u ↦
    (hloc u).toFinset.attach.image fun w ↦
      ⟨s(u, w.1), (hloc u).mem_toFinset.mp w.2⟩

theorem mem_incidentEdgeFinset {V : Type*} {G : SimpleGraph V}
    {hloc : ∀ x : V, (G.neighborSet x).Finite} {B : Finset V} {e : G.edgeSet} :
    e ∈ incidentEdgeFinset G hloc B ↔ ∃ u ∈ B, u ∈ e.val := by
  classical
  constructor
  · intro he
    simp only [incidentEdgeFinset, Finset.mem_biUnion, Finset.mem_image] at he
    obtain ⟨u, hu, w, _, rfl⟩ := he
    exact ⟨u, hu, Sym2.mem_mk_left u w.1⟩
  · rintro ⟨u, hu, hue⟩
    rcases e with ⟨e_val, he⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at hue
      simp only [incidentEdgeFinset, Finset.mem_biUnion, Finset.mem_image]
      rcases hue with rfl | rfl
      · exact ⟨u, hu, ⟨y, (hloc u).mem_toFinset.mpr he⟩, Finset.mem_attach _ _, rfl⟩
      · refine ⟨u, hu, ⟨x, (hloc u).mem_toFinset.mpr he.symm⟩, Finset.mem_attach _ _, ?_⟩
        exact Subtype.ext Sym2.eq_swap

theorem incidentEdgeFinset_mono {V : Type*} {G : SimpleGraph V}
    {hloc : ∀ x : V, (G.neighborSet x).Finite} {B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) :
    incidentEdgeFinset G hloc B₁ ⊆ incidentEdgeFinset G hloc B₂ := by
  intro e he
  rw [mem_incidentEdgeFinset] at he ⊢
  obtain ⟨u, hu, hue⟩ := he
  exact ⟨u, hsub hu, hue⟩

/-- Good event on a single time slice `(a, b]`: `G` is locally finite, every slice percolation
cluster is finite, and every finite edge set carries a simple non-simultaneous configuration. -/
def IsGoodSlice {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ) (a b : ℝ) : Prop :=
  (∀ x : V, (G.neighborSet x).Finite) ∧
    (∀ v : V, (sliceCluster G M a b v).Finite) ∧
    (∀ F : Finset G.edgeSet, IsSimpleDisjointOn F M (Set.Ioc a b))

theorem isGoodSlice_iff {V : Type*} {G : SimpleGraph V} {M : G.edgeSet → Measure ℝ}
    {a b : ℝ} :
    IsGoodSlice G M a b ↔
      (∀ x : V, (G.neighborSet x).Finite) ∧
        (∀ v : V, (sliceCluster G M a b v).Finite) ∧
        (∀ F : Finset G.edgeSet, IsSimpleDisjointOn F M (Set.Ioc a b)) :=
  Iff.rfl

theorem IsGoodSlice.mono {V : Type*} {G : SimpleGraph V} {M : G.edgeSet → Measure ℝ}
    {a b a' b' : ℝ} (h : IsGoodSlice G M a b) (hsub : Set.Ioc a' b' ⊆ Set.Ioc a b) :
    IsGoodSlice G M a' b' :=
  ⟨h.1, fun v ↦ (h.2.1 v).subset (sliceCluster_mono G M hsub v),
    fun F ↦ (h.2.2 F).mono hsub⟩

theorem IsGoodSlice.restrict_of_subset {V : Type*} {G : SimpleGraph V}
    {M : G.edgeSet → Measure ℝ} {a b c d : ℝ} (hsub : Set.Ioc a b ⊆ Set.Ioc c d)
    (h : IsGoodSlice G M a b) :
    IsGoodSlice G (fun e ↦ (M e).restrict (Set.Ioc c d)) a b := by
  have hgraph : sliceGraph G (fun e ↦ (M e).restrict (Set.Ioc c d)) a b =
      sliceGraph G M a b := by
    ext x y
    refine ⟨fun h1 ↦ ⟨h1.1, ?_⟩, fun h1 ↦ ⟨h1.1, ?_⟩⟩
    · have h2 := h1.2
      rwa [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub] at h2
    · rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      exact h1.2
  refine ⟨h.1, fun v ↦ ?_, fun F ↦ ?_⟩
  · rw [sliceCluster_def, hgraph]
    exact h.2.1 v
  · refine ⟨fun e he ↦ ((h.2.2 F).1 e he).restrict,
      fun e he ↦ ?_, fun e he s hs ↦ ?_, fun e₁ he₁ e₂ he₂ hne s hs ↦ ?_⟩
    · rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
      exact (h.2.2 F).2.1 e he
    · exact (Measure.restrict_le_self _).trans ((h.2.2 F).2.2.1 e he s hs)
    · rcases (h.2.2 F).2.2.2 e₁ he₁ e₂ he₂ hne s hs with h0 | h0
      · left; exact le_antisymm ((Measure.restrict_le_self _).trans_eq h0) bot_le
      · right; exact le_antisymm ((Measure.restrict_le_self _).trans_eq h0) bot_le

theorem IsEdgePoissonClocks.ae_isGoodSlice {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r a b : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hab : a ≤ b)
    (hsub : r * (b - a) ≤ 1 / (2 * (d + 1 : ℝ))) :
    ∀ᵐ ω ∂P, IsGoodSlice G (fun e ↦ N e ω) a b := by
  have hclean_all : ∀ᵐ ω ∂P, ∀ F : Finset G.edgeSet,
      IsSimpleDisjointOn F (fun e ↦ N e ω) (Set.Ioc a b) := by
    rw [ae_all_iff]
    exact fun F ↦ hN.ae_isSimpleDisjointOn_Ioc hr ha hab F
  filter_upwards [hN.ae_finite_sliceCluster hG hr ha hab hsub, hclean_all] with ω hclus hclean
  exact ⟨hG.finite_neighborSet, hclus, hclean⟩

private theorem applyUpdates_filter_eq_of_sealed {V : Type*} {G : SimpleGraph V}
    {C : Finset V} {F' : Finset G.edgeSet} (inF' : G.edgeSet → Bool)
    (hinF' : ∀ e, inF' e = true ↔ e ∈ F') (L : List (ℝ × G.edgeSet))
    (hclosed : ∀ p ∈ L, p.2 ∈ F' → ∀ u ∈ p.2.val, u ∈ C)
    (hout : ∀ p ∈ L, p.2 ∉ F' → ∀ u ∈ p.2.val, u ∉ C)
    (μ : G.edgeSet → ℝ → ℝ) :
    ∀ {η₁ η₂ : V → ℝ}, (∀ v ∈ C, η₁ v = η₂ v) → ∀ v ∈ C,
      applyUpdates (L.map fun p ↦ (p.2.val, μ p.2 p.1)) η₁ v =
        applyUpdates ((L.filter fun p ↦ inF' p.2).map fun p ↦ (p.2.val, μ p.2 p.1))
          η₂ v := by
  induction L with
  | nil =>
    intro η₁ η₂ hη v hv
    exact hη v hv
  | cons p L ih =>
    intro η₁ η₂ hη v hv
    simp only [List.map_cons, applyUpdates_cons]
    by_cases hp : p.2 ∈ F'
    · have hp_b : inF' p.2 = true := (hinF' p.2).mpr hp
      rw [List.filter_cons_of_pos (p := fun q : ℝ × G.edgeSet ↦ inF' q.2) hp_b]
      simp only [List.map_cons, applyUpdates_cons]
      refine ih (fun q hq ↦ hclosed q (List.mem_cons_of_mem p hq))
        (fun q hq ↦ hout q (List.mem_cons_of_mem p hq)) (fun x hx ↦ ?_) v hv
      rcases p with ⟨s, ⟨e_val, he⟩⟩
      induction e_val using Sym2.ind with
      | _ u w =>
        by_cases huw : u = w
        · subst huw; simp [hη x hx]
        · have huC : u ∈ C := hclosed (s, ⟨s(u, w), he⟩) List.mem_cons_self hp u
            (Sym2.mem_mk_left u w)
          have hwC : w ∈ C := hclosed (s, ⟨s(u, w), he⟩) List.mem_cons_self hp w
            (Sym2.mem_mk_right u w)
          by_cases hxu : x = u
          · subst hxu
            simp only [edgeUpdate_sym2_left huw]
            rw [hη x huC, hη w hwC]
          · by_cases hxw : x = w
            · subst hxw
              simp only [edgeUpdate_sym2_right huw]
              rw [hη u huC, hη x hwC]
            · have hxe : x ∉ s(u, w) := by rw [Sym2.mem_iff]; push Not; exact ⟨hxu, hxw⟩
              simp only [edgeUpdate_of_notMem hxe]
              exact hη x hx
    · have hp_nb : inF' p.2 = false := Bool.eq_false_iff.mpr fun h ↦ hp ((hinF' p.2).mp h)
      rw [List.filter_cons_of_neg (p := fun q : ℝ × G.edgeSet ↦ inF' q.2) (by simp [hp_nb])]
      refine ih (fun q hq ↦ hclosed q (List.mem_cons_of_mem p hq))
        (fun q hq ↦ hout q (List.mem_cons_of_mem p hq)) (fun x hx ↦ ?_) v hv
      have hxe : x ∉ p.2.val := fun hmem ↦ hout p List.mem_cons_self hp x hmem hx
      rw [edgeUpdate_of_notMem hxe]
      exact hη x hx

/-- Locality of chronological edge updates on a sealed subgraph: restricting `F` to a subset `F'`
whose active edges stay inside `C` and whose complement `F \ F'` is disjoint from `C` preserves
`applyUpdates` on `C`. -/
theorem applyUpdates_chronologicalEdges_eq_of_sealed {V : Type*} {G : SimpleGraph V}
    {C : Finset V} {F' F : Finset G.edgeSet} (hsub : F' ⊆ F)
    {M : G.edgeSet → Measure ℝ} {a b : ℝ}
    (hclosed : ∀ e ∈ F', 0 < M e (Set.Ioc a b) → ∀ u ∈ e.val, u ∈ C)
    (hout : ∀ e ∈ F, e ∉ F' → ∀ u ∈ e.val, u ∉ C)
    (μ : G.edgeSet → ℝ → ℝ) {η₁ η₂ : V → ℝ} (hη : ∀ v ∈ C, η₁ v = η₂ v)
    {v : V} (hv : v ∈ C) :
    applyUpdates (chronologicalEdges F M a b μ) η₁ v =
      applyUpdates (chronologicalEdges F' M a b μ) η₂ v := by
  classical
  obtain ⟨L, hmem_L, hmapF, hmapF'⟩ :=
    chronologicalEdges_eq_of_filter_map hsub (fun e ↦ decide (e ∈ F'))
      (fun e ↦ decide_eq_true_iff) M a b μ
  rw [hmapF, hmapF']
  refine applyUpdates_filter_eq_of_sealed (fun e ↦ decide (e ∈ F'))
    (fun e ↦ decide_eq_true_iff) L ?_ ?_ μ hη v hv
  · intro p hp hpF' u hu
    exact hclosed p.2 hpF' (hmem_L p hp).2 u hu
  · intro p hp hpF' u hu
    exact hout p.2 (hmem_L p hp).1 hpF' u hu

/-- Single-slice graphical update operator on `(a, b]`: on good configurations, applies the
chronological edge updates on the finite slice cluster of `v`; defaults to `η v` otherwise. -/
def sliceUpdate {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (a b : ℝ) (η : V → ℝ) (v : V) : ℝ := by
  classical
  exact if h : IsGoodSlice G M a b then
    let C := (h.2.1 v).toFinset
    let F := incidentEdgeFinset G h.1 C
    applyUpdates (chronologicalEdges F M a b (fun e s ↦ μ e.val s)) η v
  else η v

/-- A finite vertex set `B` is sealed on `(a, b]` if it is closed under `sliceCluster G M a b`. -/
def IsSealedFinset {V : Type*} (G : SimpleGraph V) (M : G.edgeSet → Measure ℝ)
    (a b : ℝ) (B : Finset V) : Prop :=
  ∀ u ∈ B, sliceCluster G M a b u ⊆ (B : Set V)

/-- On any good slice and any sealed finite vertex set `B` containing `v`, `sliceUpdate` agrees
with applying chronological edge updates on all edges incident to `B`. -/
theorem sliceUpdate_eq_applyUpdates_of_sealed {V : Type*} {G : SimpleGraph V}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {a b : ℝ}
    (h : IsGoodSlice G M a b) {B : Finset V} (hB : IsSealedFinset G M a b B)
    {η : V → ℝ} {v : V} (hv : v ∈ B) :
    sliceUpdate G μ M a b η v =
      applyUpdates
        (chronologicalEdges (incidentEdgeFinset G h.1 B) M a b (fun e s ↦ μ e.val s)) η v := by
  have h_eq : sliceUpdate G μ M a b η v =
      applyUpdates (chronologicalEdges (incidentEdgeFinset G h.1 (h.2.1 v).toFinset) M a b
        (fun e s ↦ μ e.val s)) η v := by
    classical
    simp [sliceUpdate, h]
  rw [h_eq]
  let C := (h.2.1 v).toFinset
  have hCB : C ⊆ B := by
    intro u hu
    dsimp only [C] at hu
    rw [Set.Finite.mem_toFinset] at hu
    exact hB v hv hu
  have hvC : v ∈ C := (h.2.1 v).mem_toFinset.mpr (SimpleGraph.Reachable.refl v)
  refine (applyUpdates_chronologicalEdges_eq_of_sealed (incidentEdgeFinset_mono hCB)
    ?_ ?_ _ (fun _ _ ↦ rfl) hvC).symm
  · intro e he hpos u hu
    rw [mem_incidentEdgeFinset] at he
    obtain ⟨w, hwC, hwe⟩ := he
    dsimp only [C] at hwC ⊢
    rw [Set.Finite.mem_toFinset] at hwC ⊢
    rcases e with ⟨e_val, he_adj⟩
    induction e_val using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at hwe hu
      have hadj_s : (sliceGraph G M a b).Adj x y := ⟨he_adj, hpos⟩
      rcases hwe with rfl | rfl <;> rcases hu with rfl | rfl
      · exact hwC
      · exact hwC.trans hadj_s.reachable
      · exact hwC.trans hadj_s.symm.reachable
      · exact hwC
  · intro e _ he_not u hu hmem
    exact he_not (mem_incidentEdgeFinset.mpr ⟨u, hmem, hu⟩)

/-- Interval subdivision invariance for `sliceUpdate`: for `a ≤ c ≤ b` on a good slice `(a, b]`,
sequentially updating `(a, c]` then `(c, b]` equals updating `(a, b]`. -/
theorem sliceUpdate_subdivide {V : Type*} {G : SimpleGraph V}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (h : IsGoodSlice G M a b) (η : V → ℝ) (v : V) :
    sliceUpdate G μ M c b (sliceUpdate G μ M a c η) v = sliceUpdate G μ M a b η v := by
  have hac_good : IsGoodSlice G M a c := h.mono (Set.Ioc_subset_Ioc_right hcb)
  have hcb_good : IsGoodSlice G M c b := h.mono (Set.Ioc_subset_Ioc_left hac)
  let B := (h.2.1 v).toFinset
  have hvB : v ∈ B := (h.2.1 v).mem_toFinset.mpr (SimpleGraph.Reachable.refl v)
  have hB_ab : IsSealedFinset G M a b B := by
    intro u hu w hw
    change w ∈ B
    dsimp only [B] at hu ⊢
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact hu.trans hw
  have hB_ac : IsSealedFinset G M a c B := fun u hu ↦
    (sliceCluster_mono G M (Set.Ioc_subset_Ioc_right hcb) u).trans (hB_ab u hu)
  have hB_cb : IsSealedFinset G M c b B := fun u hu ↦
    (sliceCluster_mono G M (Set.Ioc_subset_Ioc_left hac) u).trans (hB_ab u hu)
  let F := incidentEdgeFinset G h.1 B
  have h_cb_eq : sliceUpdate G μ M c b (sliceUpdate G μ M a c η) v =
      applyUpdates (chronologicalEdges F M c b (fun e s ↦ μ e.val s))
        (sliceUpdate G μ M a c η) v :=
    sliceUpdate_eq_applyUpdates_of_sealed hcb_good hB_cb hvB
  have h_ac_agree : ∀ u ∈ B,
      sliceUpdate G μ M a c η u =
        applyUpdates (chronologicalEdges F M a c (fun e s ↦ μ e.val s)) η u := fun u hu ↦
    sliceUpdate_eq_applyUpdates_of_sealed hac_good hB_ac hu
  have h_cb_cong :
      applyUpdates (chronologicalEdges F M c b (fun e s ↦ μ e.val s))
        (sliceUpdate G μ M a c η) v =
      applyUpdates (chronologicalEdges F M c b (fun e s ↦ μ e.val s))
        (applyUpdates (chronologicalEdges F M a c (fun e s ↦ μ e.val s)) η) v := by
    refine applyUpdates_chronologicalEdges_eq_of_sealed Finset.Subset.rfl
      ?_ ?_ _ h_ac_agree hvB
    · intro e he hpos u hu
      rw [mem_incidentEdgeFinset] at he
      obtain ⟨w, hwB, hwe⟩ := he
      refine hB_cb w hwB ?_
      rcases e with ⟨e_val, he_adj⟩
      induction e_val using Sym2.ind with
      | _ x y =>
        rw [Sym2.mem_iff] at hwe hu
        have hadj_s : (sliceGraph G M c b).Adj x y := ⟨he_adj, hpos⟩
        rcases hwe with rfl | rfl <;> rcases hu with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact hadj_s.reachable
        · exact hadj_s.symm.reachable
        · exact SimpleGraph.Reachable.refl _
    · intro _ _ he_not _ _
      exact False.elim (he_not ‹_›)
  rw [h_cb_eq, h_cb_cong, ← applyUpdates_append,
    ← chronologicalEdges_append hac hcb (fun e _ ↦ (h.2.2 F).2.1 e ‹_›),
    ← sliceUpdate_eq_applyUpdates_of_sealed h hB_ab hvB]

/-- On an invalid slice configuration, `sliceUpdate` leaves the profile unchanged. -/
theorem sliceUpdate_of_not_good {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) {a b : ℝ} (h : ¬ IsGoodSlice G M a b)
    (η : V → ℝ) (v : V) :
    sliceUpdate G μ M a b η v = η v := by
  classical
  simp [sliceUpdate, h]

/-- Recursive `k`-step composition of `sliceUpdate` along subintervals of `(0, t]` of step size
`t / K`. -/
def avgProcessSteps {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (K : ℕ) : ℕ → (V → ℝ) → (V → ℝ)
  | 0, η => η
  | k + 1, η =>
    sliceUpdate G μ M ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))
      (avgProcessSteps G μ M t K k η)

@[simp]
theorem avgProcessSteps_zero {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (K : ℕ) (η : V → ℝ) :
    avgProcessSteps G μ M t K 0 η = η := rfl

@[simp]
theorem avgProcessSteps_succ {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (K k : ℕ) (η : V → ℝ) :
    avgProcessSteps G μ M t K (k + 1) η =
      sliceUpdate G μ M ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))
        (avgProcessSteps G μ M t K k η) := rfl

end SliceUpdates

section ContinuousTimeProcess

/-- Good global configuration on `(0, t]`: every subcritical slice `k < sliceCount d r t` is a
good slice. -/
def IsGoodAllSlices {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) : Prop :=
  ∀ k ∈ Finset.range (sliceCount d r t),
    IsGoodSlice G M ((k : ℝ) * (t / (sliceCount d r t : ℝ)))
      (((k : ℝ) + 1) * (t / (sliceCount d r t : ℝ)))

theorem isGoodAllSlices_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {M : G.edgeSet → Measure ℝ} {t : ℝ} :
    IsGoodAllSlices G d r M t ↔
      ∀ k ∈ Finset.range (sliceCount d r t),
        IsGoodSlice G M ((k : ℝ) * (t / (sliceCount d r t : ℝ)))
          (((k : ℝ) + 1) * (t / (sliceCount d r t : ℝ))) :=
  Iff.rfl

theorem IsEdgePoissonClocks.ae_isGoodAllSlices {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂P, IsGoodAllSlices G d r (fun e ↦ N e ω) t := by
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hstep_nonneg : 0 ≤ t / (K : ℝ) := div_nonneg ht hK_pos.le
  have hsub_step : r * (t / (K : ℝ)) ≤ 1 / (2 * (d + 1 : ℝ)) := mul_div_sliceCount_le hr ht
  have hall : ∀ k ∈ Finset.range K,
      ∀ᵐ ω ∂P, IsGoodSlice G (fun e ↦ N e ω) ((k : ℝ) * (t / (K : ℝ)))
        (((k : ℝ) + 1) * (t / (K : ℝ))) := by
    intro k _
    have ha : 0 ≤ (k : ℝ) * (t / (K : ℝ)) := mul_nonneg (Nat.cast_nonneg k) hstep_nonneg
    have hab : (k : ℝ) * (t / (K : ℝ)) ≤ ((k : ℝ) + 1) * (t / (K : ℝ)) := by nlinarith
    have hba : r * (((k : ℝ) + 1) * (t / (K : ℝ)) - (k : ℝ) * (t / (K : ℝ))) ≤
        1 / (2 * (d + 1 : ℝ)) := by
      have : ((k : ℝ) + 1) * (t / (K : ℝ)) - (k : ℝ) * (t / (K : ℝ)) = t / (K : ℝ) := by ring
      rwa [this]
    exact hN.ae_isGoodSlice hG hr ha hab hba
  have hs_sub : ∀ s : Finset ℕ,
      (∀ k ∈ s, ∀ᵐ ω ∂P, IsGoodSlice G (fun e ↦ N e ω)
        ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))) →
      ∀ᵐ ω ∂P, ∀ k ∈ s, IsGoodSlice G (fun e ↦ N e ω)
        ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact Filter.Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
    | @insert a s _ ih =>
      intro hs
      filter_upwards [hs a (Finset.mem_insert_self a s),
        ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)] with ω hpa hps k hk
      rcases Finset.mem_insert.mp hk with rfl | hks
      · exact hpa
      · exact hps k hks
  exact hs_sub (Finset.range K) hall

/-- Continuous-time graphical averaging process `η_t(v)` constructed by composing subcritical
slice updates on `(0, t]` (defaulting to `η₀ v` when `t ≤ 0` or on null bad configurations). -/
def avgProcess {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (η₀ : V → ℝ) (v : V) : ℝ := by
  classical
  let M₀ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 t)
  exact if t ≤ 0 then η₀ v
    else if IsGoodAllSlices G d r M₀ t then
      avgProcessSteps G μ M₀ t (sliceCount d r t) (sliceCount d r t) η₀ v
    else η₀ v

/-- Dual continuous-time Sharing-a-Drink (SAD) transition kernel `ξ_t(u, v)`, equal to the value
at `v` at time `t` of the averaging process started from unit point mass `δ_u`. -/
def sadKernel {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u v : V) : ℝ :=
  avgProcess G d r μ M t (diracProfile u) v

theorem sadKernel_eq_avgProcess_dirac {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t : ℝ) (u v : V) :
    sadKernel G d r μ M t u v = avgProcess G d r μ M t (diracProfile u) v :=
  rfl

theorem avgProcess_of_nonpos {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) {t : ℝ} (ht : t ≤ 0)
    (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M t η₀ v = η₀ v := by
  classical
  simp [avgProcess, ht]

theorem avgProcess_eq_steps_of_good {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {t : ℝ} (ht : 0 < t)
    (hgood : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M t η₀ v =
      avgProcessSteps G μ (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t
        (sliceCount d r t) (sliceCount d r t) η₀ v := by
  classical
  simp [avgProcess, not_le.mpr ht, hgood]

theorem avgProcess_of_not_good {V : Type*} {G : SimpleGraph V} {d : ℕ} {r : ℝ}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {t : ℝ}
    (hbad : ¬ IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    (η₀ : V → ℝ) (v : V) :
    avgProcess G d r μ M t η₀ v = η₀ v := by
  classical
  by_cases ht : t ≤ 0
  · simp [avgProcess, ht]
  · simp [avgProcess, ht, hbad]

theorem sadKernel_of_nonpos {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) {t : ℝ} (ht : t ≤ 0)
    (u v : V) :
    sadKernel G d r μ M t u v = diracProfile u v := by
  classical
  simp [sadKernel, avgProcess, ht]

/-- Contiguous list of `k` subintervals of length `step` starting at `a₀`. -/
def sliceIocs (a₀ step : ℝ) (k : ℕ) : List (ℝ × ℝ) :=
  (List.range k).map fun j : ℕ ↦ (a₀ + (j : ℝ) * step, a₀ + ((j : ℝ) + 1) * step)

private theorem mem_sliceIocs {a₀ step : ℝ} {K : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ sliceIocs a₀ step K) :
    ∃ k < K, (a₀ + (k : ℝ) * step, a₀ + ((k : ℝ) + 1) * step) = p := by
  induction K with
  | zero =>
    simp [sliceIocs] at hp
  | succ K ih =>
    simp only [sliceIocs, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · obtain ⟨k, hk, h_eq⟩ := ih hp
      exact ⟨k, Nat.lt_succ_of_lt hk, h_eq⟩
    · exact ⟨K, Nat.lt_succ_self K, rfl⟩

private def IsContig : ℝ → ℝ → List (ℝ × ℝ) → Prop
  | a, b, [] => a = b
  | a, b, p :: L => a = p.1 ∧ p.1 ≤ p.2 ∧ IsContig p.2 b L

private theorem IsContig.le {a b : ℝ} {L : List (ℝ × ℝ)} (h : IsContig a b L) : a ≤ b := by
  induction L generalizing a with
  | nil => exact le_of_eq h
  | cons p L ih =>
    rcases h with ⟨rfl, h12, hrest⟩
    exact h12.trans (ih hrest)

private theorem IsContig.append {a b c : ℝ} {L₁ L₂ : List (ℝ × ℝ)}
    (h1 : IsContig a b L₁) (h2 : IsContig b c L₂) : IsContig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil =>
    dsimp [IsContig] at h1
    subst h1
    exact h2
  | cons p L₁ ih =>
    rcases h1 with ⟨rfl, h12, hrest⟩
    exact ⟨rfl, h12, ih hrest⟩

private theorem isContig_sliceIocs {a₀ step : ℝ} (hstep : 0 ≤ step) (k : ℕ) :
    IsContig a₀ (a₀ + (k : ℝ) * step) (sliceIocs a₀ step k) := by
  induction k with
  | zero => simp [sliceIocs, IsContig]
  | succ k ih =>
    have hs : sliceIocs a₀ step (k + 1) =
        sliceIocs a₀ step k ++ [(a₀ + (k : ℝ) * step, a₀ + ((k : ℝ) + 1) * step)] := by
      simp [sliceIocs, List.range_succ]
    rw [hs]
    refine ih.append ?_
    dsimp only [IsContig]
    refine ⟨rfl, by nlinarith, ?_⟩
    push_cast
    ring

/-- Finite backward causal vertex set obtained by expanding `B₀` along the slice clusters of `L`
in reverse chronological order. -/
def backwardIocsFinset {V : Type*} {G : SimpleGraph V}
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ))
    (hfin : ∀ p ∈ L, ∀ u : V, (sliceCluster G M p.1 p.2 u).Finite)
    (B₀ : Finset V) : Finset V := by
  classical
  exact match L with
  | [] => B₀
  | p :: L =>
    (backwardIocsFinset M L (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) B₀).biUnion
      fun u ↦ (hfin p List.mem_cons_self u).toFinset

private theorem subset_backwardIocsFinset {V : Type*} {G : SimpleGraph V}
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ))
    (hfin : ∀ p ∈ L, ∀ u : V, (sliceCluster G M p.1 p.2 u).Finite)
    (B₀ : Finset V) :
    B₀ ⊆ backwardIocsFinset M L hfin B₀ := by
  classical
  induction L with
  | nil => simp [backwardIocsFinset]
  | cons p L ih =>
    intro x hx
    dsimp only [backwardIocsFinset]
    rw [Finset.mem_biUnion]
    refine ⟨x, ih (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) hx, ?_⟩
    exact (hfin p List.mem_cons_self x).mem_toFinset.mpr (SimpleGraph.Reachable.refl x)

private theorem backwardIocsFinset_mono {V : Type*} {G : SimpleGraph V}
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ))
    (hfin : ∀ p ∈ L, ∀ u : V, (sliceCluster G M p.1 p.2 u).Finite)
    {B₁ B₂ : Finset V} (hsub : B₁ ⊆ B₂) :
    backwardIocsFinset M L hfin B₁ ⊆ backwardIocsFinset M L hfin B₂ := by
  classical
  induction L with
  | nil => exact hsub
  | cons p L ih =>
    intro x hx
    dsimp only [backwardIocsFinset] at hx ⊢
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨u, hu, hxu⟩ := hx
    exact ⟨u, ih (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) hu, hxu⟩

private theorem isSealedFinset_backwardIocsFinset_cons {V : Type*} {G : SimpleGraph V}
    (M : G.edgeSet → Measure ℝ) (p : ℝ × ℝ) (L : List (ℝ × ℝ))
    (hfin : ∀ q ∈ p :: L, ∀ u : V, (sliceCluster G M q.1 q.2 u).Finite)
    (B₀ : Finset V) :
    IsSealedFinset G M p.1 p.2 (backwardIocsFinset M (p :: L) hfin B₀) := by
  classical
  intro u hu w hw
  change u ∈ backwardIocsFinset M (p :: L) hfin B₀ at hu
  change w ∈ backwardIocsFinset M (p :: L) hfin B₀
  dsimp only [backwardIocsFinset] at hu ⊢
  simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset] at hu ⊢
  obtain ⟨u₀, hu₀, hu_reach⟩ := hu
  exact ⟨u₀, hu₀, hu_reach.trans hw⟩

private def evalIocs {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (L : List (ℝ × ℝ)) (η : V → ℝ) : V → ℝ :=
  L.foldl (fun acc p ↦ sliceUpdate G μ M p.1 p.2 acc) η

private theorem evalIocs_append {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (L₁ L₂ : List (ℝ × ℝ)) (η : V → ℝ) :
    evalIocs G μ M (L₁ ++ L₂) η = evalIocs G μ M L₂ (evalIocs G μ M L₁ η) := by
  simp [evalIocs, List.foldl_append]

private theorem avgProcessSteps_eq_evalIocs {V : Type*} (G : SimpleGraph V) (μ : Sym2 V → ℝ → ℝ)
    (M : G.edgeSet → Measure ℝ) (t : ℝ) (K k : ℕ) (η : V → ℝ) :
    avgProcessSteps G μ M t K k η = evalIocs G μ M (sliceIocs 0 (t / (K : ℝ)) k) η := by
  induction k with
  | zero => simp [avgProcessSteps, evalIocs, sliceIocs]
  | succ k ih =>
    have hs : sliceIocs 0 (t / (K : ℝ)) (k + 1) =
        sliceIocs 0 (t / (K : ℝ)) k ++
          [((k : ℝ) * (t / (K : ℝ)), ((k : ℝ) + 1) * (t / (K : ℝ)))] := by
      simp [sliceIocs, List.range_succ]
    rw [avgProcessSteps, hs, evalIocs_append, ih]
    rfl

private theorem evalIocs_congr_of_backwardIocs {V : Type*} {G : SimpleGraph V}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {L : List (ℝ × ℝ)}
    (hgood : ∀ p ∈ L, IsGoodSlice G M p.1 p.2)
    (hfin : ∀ p ∈ L, ∀ u : V, (sliceCluster G M p.1 p.2 u).Finite)
    {B₀ : Finset V} {η₁ η₂ : V → ℝ}
    (hη : ∀ u ∈ backwardIocsFinset M L hfin B₀, η₁ u = η₂ u) :
    ∀ v ∈ B₀, evalIocs G μ M L η₁ v = evalIocs G μ M L η₂ v := by
  classical
  induction L generalizing η₁ η₂ with
  | nil =>
    intro v hv
    exact hη v hv
  | cons p L ih =>
    intro v hv
    simp only [evalIocs, List.foldl_cons]
    refine ih (fun q hq ↦ hgood q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) (fun u hu ↦ ?_) v hv
    have hp_good := hgood p List.mem_cons_self
    have h_eq1 : sliceUpdate G μ M p.1 p.2 η₁ u =
        applyUpdates (chronologicalEdges (incidentEdgeFinset G hp_good.1
          (hp_good.2.1 u).toFinset) M p.1 p.2 (fun e s ↦ μ e.val s)) η₁ u := by
      simp only [sliceUpdate, hp_good, ↓reduceDIte]
    have h_eq2 : sliceUpdate G μ M p.1 p.2 η₂ u =
        applyUpdates (chronologicalEdges (incidentEdgeFinset G hp_good.1
          (hp_good.2.1 u).toFinset) M p.1 p.2 (fun e s ↦ μ e.val s)) η₂ u := by
      simp only [sliceUpdate, hp_good, ↓reduceDIte]
    rw [h_eq1, h_eq2]
    refine applyUpdates_chronologicalEdges_eq_of_sealed Finset.Subset.rfl
      ?_ (fun _ _ hnot _ _ ↦ False.elim (hnot ‹_›)) _ (fun w hw ↦ hη w ?_)
      ((hp_good.2.1 u).mem_toFinset.mpr (SimpleGraph.Reachable.refl u))
    · intro e he hpos w hw
      rw [mem_incidentEdgeFinset] at he
      obtain ⟨x, hx, hxe⟩ := he
      rw [Set.Finite.mem_toFinset] at hx ⊢
      rcases e with ⟨e_val, he_adj⟩
      induction e_val using Sym2.ind with
      | _ y z =>
        rw [Sym2.mem_iff] at hxe hw
        have hadj_s : (sliceGraph G M p.1 p.2).Adj y z := ⟨he_adj, hpos⟩
        rcases hxe with rfl | rfl <;> rcases hw with rfl | rfl
        · exact hx
        · exact hx.trans hadj_s.reachable
        · exact hx.trans hadj_s.symm.reachable
        · exact hx
    · exact isSealedFinset_backwardIocsFinset_cons M p L hfin B₀ u
        (Finset.mem_biUnion.mpr ⟨u, hu,
          (hfin p List.mem_cons_self u).mem_toFinset.mpr (SimpleGraph.Reachable.refl u)⟩)
        ((hp_good.2.1 u).mem_toFinset.mp hw)

theorem chronologicalEdges_restrict_of_subset {V : Type*} {G : SimpleGraph V}
    (F : Finset G.edgeSet) (M : G.edgeSet → Measure ℝ) {a b c d : ℝ}
    (hsub : Set.Ioc a b ⊆ Set.Ioc c d) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F (fun e ↦ (M e).restrict (Set.Ioc c d)) a b μ =
      chronologicalEdges F M a b μ := by
  refine chronologicalEdges_congr (fun e _ s hs ↦ ?_) μ
  rw [Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_of_mem (hsub hs)]

theorem isGoodAllSlices_restrict_Ioc {V : Type*} {G : SimpleGraph V} {d : ℕ}
    {r t : ℝ} (ht : 0 ≤ t) {M : G.edgeSet → Measure ℝ} (hgood : IsGoodAllSlices G d r M t) :
    IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t := by
  intro k hk
  have hK_pos : (0 : ℝ) < (sliceCount d r t : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (sliceCount d r t : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  push_cast at hk1
  refine (hgood k hk).restrict_of_subset
    (Set.Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg k) (div_nonneg ht hK_pos.le)) ?_)
  calc ((k : ℝ) + 1) * (t / (sliceCount d r t : ℝ))
      ≤ (sliceCount d r t : ℝ) * (t / (sliceCount d r t : ℝ)) :=
        mul_le_mul_of_nonneg_right hk1 (div_nonneg ht hK_pos.le)
    _ = t := mul_div_cancel₀ t hK_pos.ne'

theorem subset_iUnion_sliceIoc {T : ℝ} {K : ℕ} (hK : 1 ≤ K) :
    Set.Ioc 0 T ⊆ ⋃ k ∈ Finset.range K,
      Set.Ioc ((k : ℝ) * (T / (K : ℝ))) (((k : ℝ) + 1) * (T / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hgen : ∀ m ≤ K, Set.Ioc 0 ((m : ℝ) * (T / (K : ℝ))) ⊆
      ⋃ k ∈ Finset.range m,
        Set.Ioc ((k : ℝ) * (T / (K : ℝ))) (((k : ℝ) + 1) * (T / (K : ℝ))) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm s hs
      have h0a : (0 : ℝ) ≤ (m : ℝ) * (T / (K : ℝ)) := by
        rcases le_total 0 T with hT | hT
        · exact mul_nonneg (Nat.cast_nonneg m) (div_nonneg hT hK_pos.le)
        · simp only [Nat.cast_add, Nat.cast_one] at hs
          have hnonpos : ((m : ℝ) + 1) * (T / (K : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (div_nonpos_of_nonpos_of_nonneg hT hK_pos.le)
          linarith [hs.1, hs.2]
      rcases le_or_gt s ((m : ℝ) * (T / (K : ℝ))) with hle | hgt
      · obtain ⟨k, hk, hsk⟩ := Set.mem_iUnion₂.mp (ih (by omega) ⟨hs.1, hle⟩)
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hsk⟩
      · refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hgt, ?_⟩
        push_cast at hs
        exact hs.2
  have hmul : (K : ℝ) * (T / (K : ℝ)) = T := mul_div_cancel₀ T hK_pos.ne'
  simpa [hmul] using hgen K le_rfl

private theorem evalIocs_eq_applyUpdates {V : Type*} {G : SimpleGraph V}
    {μ : Sym2 V → ℝ → ℝ} {M : G.edgeSet → Measure ℝ} {T a b : ℝ} {L : List (ℝ × ℝ)}
    (hcontig : IsContig a b L)
    (hgood : ∀ p ∈ L, IsGoodSlice G (fun e ↦ (M e).restrict (Set.Ioc 0 T)) p.1 p.2)
    (hfin : ∀ p ∈ L, ∀ u : V,
      (sliceCluster G (fun e ↦ (M e).restrict (Set.Ioc 0 T)) p.1 p.2 u).Finite)
    {hloc : ∀ x : V, (G.neighborSet x).Finite}
    {B₀ S : Finset V}
    (hsubS : backwardIocsFinset (fun e ↦ (M e).restrict (Set.Ioc 0 T)) L hfin B₀ ⊆ S)
    (hfin_ab : ∀ e ∈ incidentEdgeFinset G hloc S, M e (Set.Ioc a b) < ∞)
    (η : V → ℝ) {v : V} (hv : v ∈ B₀) :
    evalIocs G μ (fun e ↦ (M e).restrict (Set.Ioc 0 T)) L η v =
      applyUpdates (chronologicalEdges (incidentEdgeFinset G hloc S)
        (fun e ↦ (M e).restrict (Set.Ioc 0 T)) a b (fun e s ↦ μ e.val s)) η v := by
  classical
  let M₀ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 T)
  let F := incidentEdgeFinset G hloc S
  induction L generalizing a η with
  | nil =>
    dsimp [IsContig] at hcontig
    subst hcontig
    change evalIocs G μ M₀ [] η v =
      applyUpdates (chronologicalEdges F M₀ a a (fun e s ↦ μ e.val s)) η v
    rw [chronologicalEdges_self]
    rfl
  | cons p L ih =>
    rcases hcontig with ⟨rfl, h12, hrest⟩
    have hp_good := hgood p List.mem_cons_self
    let S_tail := backwardIocsFinset M₀ L (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) B₀
    let S_head := backwardIocsFinset M₀ (p :: L) hfin B₀
    have htail_head : S_tail ⊆ S_head := by
      intro u hu
      dsimp only [S_head, backwardIocsFinset]
      exact Finset.mem_biUnion.mpr ⟨u, hu,
        (hfin p List.mem_cons_self u).mem_toFinset.mpr (SimpleGraph.Reachable.refl u)⟩
    have hhead_S : S_head ⊆ S := hsubS
    have hsealed_head : IsSealedFinset G M₀ p.1 p.2 S_head :=
      isSealedFinset_backwardIocsFinset_cons M₀ p L hfin B₀
    have hagree_tail : ∀ u ∈ S_tail,
        sliceUpdate G μ M₀ p.1 p.2 η u =
          applyUpdates (chronologicalEdges F M₀ p.1 p.2 (fun e s ↦ μ e.val s)) η u := by
      intro u hu
      have hu_head : u ∈ S_head := htail_head hu
      rw [sliceUpdate_eq_applyUpdates_of_sealed hp_good hsealed_head hu_head]
      have hF_head_sub : incidentEdgeFinset G hp_good.1 S_head ⊆ F := by
        intro e he
        rw [mem_incidentEdgeFinset] at he ⊢
        obtain ⟨w, hw, hwe⟩ := he
        exact ⟨w, hhead_S hw, hwe⟩
      refine (applyUpdates_chronologicalEdges_eq_of_sealed hF_head_sub ?_ ?_ _ (fun _ _ ↦ rfl)
        hu_head).symm
      · intro e he hpos w hw
        rw [mem_incidentEdgeFinset] at he
        obtain ⟨x, hx, hxe⟩ := he
        refine hsealed_head x hx ?_
        rcases e with ⟨e_val, he_adj⟩
        induction e_val using Sym2.ind with
        | _ y z =>
          rw [Sym2.mem_iff] at hxe hw
          have hadj_s : (sliceGraph G M₀ p.1 p.2).Adj y z := ⟨he_adj, hpos⟩
          rcases hxe with rfl | rfl <;> rcases hw with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hadj_s.reachable
          · exact hadj_s.symm.reachable
          · exact SimpleGraph.Reachable.refl _
      · intro e _ he_not w hw hmem
        exact he_not (mem_incidentEdgeFinset.mpr ⟨w, hmem, hw⟩)
    change evalIocs G μ M₀ L (sliceUpdate G μ M₀ p.1 p.2 η) v =
      applyUpdates (chronologicalEdges F M₀ p.1 b (fun e s ↦ μ e.val s)) η v
    have hcongr := evalIocs_congr_of_backwardIocs (μ := μ)
      (fun q hq ↦ hgood q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq)) hagree_tail v hv
    have hfin_p2_b : ∀ e ∈ F, M e (Set.Ioc p.2 b) < ∞ := fun e he ↦
      (measure_mono (Set.Ioc_subset_Ioc_left h12)).trans_lt (hfin_ab e he)
    have hih := ih hrest (fun q hq ↦ hgood q (List.mem_cons_of_mem p hq))
      (fun q hq ↦ hfin q (List.mem_cons_of_mem p hq))
      (htail_head.trans hhead_S) hfin_p2_b
      (applyUpdates (chronologicalEdges F M₀ p.1 p.2 (fun e s ↦ μ e.val s)) η)
    have hfin_M₀_ab : ∀ e ∈ F, M₀ e (Set.Ioc p.1 b) < ∞ := fun e he ↦
      (Measure.restrict_le_self _).trans_lt (hfin_ab e he)
    rw [hcongr, hih, ← applyUpdates_append, ← chronologicalEdges_append h12 hrest.le hfin_M₀_ab]

/-- Finite backward causal hull of `B₀` across all `sliceCount d r t` subcritical slices of
`(0, t]`. -/
def causalFinsetOfGoodAllSlices {V : Type*} {G : SimpleGraph V} {d : ℕ} {r t : ℝ}
    {M : G.edgeSet → Measure ℝ} (hgood : IsGoodAllSlices G d r M t) (B₀ : Finset V) :
    Finset V :=
  backwardIocsFinset M (sliceIocs 0 (t / (sliceCount d r t : ℝ)) (sliceCount d r t)) (by
    intro p hp
    obtain ⟨k, hk, h_eq⟩ := mem_sliceIocs hp
    rw [← h_eq, zero_add, zero_add]
    exact (hgood k (Finset.mem_range.mpr hk)).2.1)
    B₀

theorem subset_causalFinsetOfGoodAllSlices {V : Type*} {G : SimpleGraph V} {d : ℕ} {r t : ℝ}
    {M : G.edgeSet → Measure ℝ} (hgood : IsGoodAllSlices G d r M t) (B₀ : Finset V) :
    B₀ ⊆ causalFinsetOfGoodAllSlices hgood B₀ := by
  dsimp only [causalFinsetOfGoodAllSlices]
  exact subset_backwardIocsFinset _ _ _ B₀

/-- On any good global configuration (`0 < t`) and any finite vertex set `S` containing the
backward causal hull of `{v}`, `avgProcess` at `v` equals applying the single chronological
edge-update sequence on `incidentEdgeFinset G hloc S` over `(0, t]`. -/
theorem avgProcess_eq_applyUpdates_of_sealed {V : Type*} {G : SimpleGraph V} {d : ℕ} {r t : ℝ}
    (ht : 0 < t) {M : G.edgeSet → Measure ℝ}
    (hgood : IsGoodAllSlices G d r (fun e ↦ (M e).restrict (Set.Ioc 0 t)) t)
    {v : V} {S : Finset V} (hS : causalFinsetOfGoodAllSlices hgood {v} ⊆ S)
    (μ : Sym2 V → ℝ → ℝ) (η : V → ℝ) :
    avgProcess G d r μ M t η v =
      applyUpdates
        (chronologicalEdges (incidentEdgeFinset G (hgood 0
          (Finset.mem_range.mpr (sliceCount_pos d r t))).1 S) M 0 t
          (fun e s ↦ μ e.val s)) η v := by
  let M₀ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 t)
  let K := sliceCount d r t
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast sliceCount_pos d r t
  have hstep : 0 ≤ t / (K : ℝ) := div_nonneg ht.le hK_pos.le
  have hloc := (hgood 0 (Finset.mem_range.mpr (sliceCount_pos d r t))).1
  let F := incidentEdgeFinset G hloc S
  have hmul : (K : ℝ) * (t / (K : ℝ)) = t := mul_div_cancel₀ t hK_pos.ne'
  have hcontig : IsContig 0 t (sliceIocs 0 (t / (K : ℝ)) K) := by
    simpa [hmul] using isContig_sliceIocs (a₀ := 0) hstep K
  have hgood_list : ∀ p ∈ sliceIocs 0 (t / (K : ℝ)) K, IsGoodSlice G M₀ p.1 p.2 := by
    intro p hp
    obtain ⟨k, hk, h_eq⟩ := mem_sliceIocs hp
    rw [← h_eq, zero_add, zero_add]
    exact hgood k (Finset.mem_range.mpr hk)
  have hfin_0t : ∀ e ∈ F, M e (Set.Ioc 0 t) < ∞ := by
    intro e he
    have hle : M e (Set.Ioc 0 t) ≤ ∑ k ∈ Finset.range K,
        M₀ e (Set.Ioc ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))) := by
      calc M e (Set.Ioc 0 t)
          = M₀ e (Set.Ioc 0 t) := by
            rw [Measure.restrict_apply measurableSet_Ioc, Set.inter_self]
        _ ≤ M₀ e (⋃ k ∈ Finset.range K,
              Set.Ioc ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))) :=
            measure_mono (subset_iUnion_sliceIoc (one_le_sliceCount d r t))
        _ ≤ ∑ k ∈ Finset.range K, M₀ e
              (Set.Ioc ((k : ℝ) * (t / (K : ℝ))) (((k : ℝ) + 1) * (t / (K : ℝ)))) :=
            measure_biUnion_finset_le _ _
    exact hle.trans_lt (ENNReal.sum_lt_top.mpr fun k hk ↦ (hgood k hk).2.2 F |>.2.1 e he)
  have h_avg : avgProcess G d r μ M t η v = avgProcessSteps G μ M₀ t K K η v := by
    classical
    simp [avgProcess, not_le.mpr ht, hgood, M₀, K]
  rw [h_avg, avgProcessSteps_eq_evalIocs]
  have heval := evalIocs_eq_applyUpdates (μ := μ) hcontig hgood_list
    (fun p hp ↦ (hgood_list p hp).2.1) (hloc := hloc) hS hfin_0t η (Finset.mem_singleton_self v)
  rw [heval, chronologicalEdges_restrict_of_subset F M Set.Subset.rfl]

private noncomputable def shiftClockMeasures {V : Type*} {G : SimpleGraph V} (t₁ : ℝ)
    (M : G.edgeSet → Measure ℝ) (e : G.edgeSet) : Measure ℝ :=
  ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0)

private theorem shiftClockMeasures_Ioc {V : Type*} {G : SimpleGraph V} {t₁ a b : ℝ}
    (ha : 0 ≤ a) (M : G.edgeSet → Measure ℝ) (e : G.edgeSet) :
    shiftClockMeasures t₁ M e (Set.Ioc a b) = M e (Set.Ioc (a + t₁) (b + t₁)) := by
  have hm_sub : Measurable (fun s : ℝ ↦ s - t₁) := measurable_id.sub measurable_const
  rw [shiftClockMeasures, Measure.restrict_apply measurableSet_Ioc,
    Measure.map_apply hm_sub (measurableSet_Ioc.inter measurableSet_Ioi)]
  congr 1
  ext s
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

private theorem chronologicalEdges_shiftClockMeasures {V : Type*} {G : SimpleGraph V}
    (F : Finset G.edgeSet) (M : G.edgeSet → Measure ℝ) {t₁ t₂ : ℝ}
    (hfin : ∀ e ∈ F, M e (Set.Ioc t₁ (t₁ + t₂)) < ∞) (μ : G.edgeSet → ℝ → ℝ) :
    chronologicalEdges F (shiftClockMeasures t₁ M) 0 t₂ (fun e s ↦ μ e (s + t₁)) =
      chronologicalEdges F M t₁ (t₁ + t₂) μ :=
  chronologicalEdges_shift_Ioc F M hfin μ

private theorem IsEdgePoissonClocks.shiftClockMeasures {V Ω : Type*} [MeasurableSpace Ω]
    {G : SimpleGraph V} {r t₁ : ℝ} {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ}
    (hN : IsEdgePoissonClocks G r P N) (ht₁ : 0 ≤ t₁) :
    IsEdgePoissonClocks G r P (fun e ω ↦ shiftClockMeasures t₁ (fun e' ↦ N e' ω) e) := by
  have hm_sub : Measurable (fun s : ℝ ↦ s - t₁) := measurable_id.sub measurable_const
  have hm_res : Measurable (fun m : Measure ℝ ↦ m.restrict (Set.Ioi 0)) :=
    Measure.measurable_measure.mpr fun A hA ↦ by
      simpa only [Measure.restrict_apply hA] using
        Measure.measurable_coe (hA.inter measurableSet_Ioi)
  refine ⟨fun e ↦ ?_, hN.iIndepFun.comp (fun _ m ↦ (m.map (fun s ↦ s - t₁)).restrict (Set.Ioi 0))
    (fun _ ↦ hm_res.comp (Measure.measurable_map _ hm_sub))⟩
  have h1 := ((hN.isPoissonRandomMeasure e).map hm_sub).restrict (s := Set.Ioi 0) measurableSet_Ioi
  have hloc_fin : IsLocallyFiniteMeasure
      (((edgeIntensity r).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0)) := by
    refine ⟨fun x ↦ ⟨Set.Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [Measure.restrict_apply measurableSet_Ioo,
      Measure.map_apply hm_sub (measurableSet_Ioo.inter measurableSet_Ioi),
      edgeIntensity_def, smul_apply,
      Measure.restrict_apply (hm_sub (measurableSet_Ioo.inter measurableSet_Ioi)),
      smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (t := Set.Ioo (x - 1 + t₁) (x + 1 + t₁)) fun s hs ↦
        ⟨by linarith [hs.1.1.1], by linarith [hs.1.1.2]⟩).trans_lt ?_)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hint_eq : ((edgeIntensity r).map (fun s ↦ s - t₁)).restrict (Set.Ioi 0) =
      edgeIntensity r := by
    refine Real.measure_ext_Ioo_rat fun p q ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ioo,
      Measure.map_apply hm_sub (measurableSet_Ioo.inter measurableSet_Ioi),
      edgeIntensity_def, smul_apply,
      Measure.restrict_apply (hm_sub (measurableSet_Ioo.inter measurableSet_Ioi)),
      smul_eq_mul]
    simp only [smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul]
    congr 1
    have hpre : ((fun s ↦ s - t₁) ⁻¹' (Set.Ioo (p : ℝ) (q : ℝ) ∩ Set.Ioi 0)) ∩ Set.Ioi 0 =
        Set.Ioo (max (p : ℝ) 0 + t₁) (max (q : ℝ) 0 + t₁) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨⟨hp, hq⟩, h0⟩, _⟩
        exact ⟨by linarith [max_lt hp h0],
          by linarith [hq.trans_le (le_max_left (q : ℝ) 0)]⟩
      · rintro ⟨hp, hq⟩
        have hp' : max (p : ℝ) 0 < s - t₁ := by linarith
        have hq' : s - t₁ < max (q : ℝ) 0 := by linarith
        have h0' : (0 : ℝ) < s - t₁ := (le_max_right _ _).trans_lt hp'
        have hq_max : max (q : ℝ) 0 = q := by
          rcases le_total (q : ℝ) 0 with hq0 | hq0
          · linarith [max_eq_right hq0]
          · exact max_eq_left hq0
        exact ⟨⟨⟨(le_max_left _ _).trans_lt hp', hq_max ▸ hq'⟩, h0'⟩,
          by linarith [ht₁]⟩
    have hrhs : Set.Ioo (p : ℝ) (q : ℝ) ∩ Set.Ioi 0 =
        Set.Ioo (max (p : ℝ) 0) (max (q : ℝ) 0) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨hp, hq⟩, h0⟩
        exact ⟨max_lt hp h0, hq.trans_le (le_max_left _ _)⟩
      · rintro ⟨hp, hq⟩
        have h0' : (0 : ℝ) < s := (le_max_right _ _).trans_lt hp
        have hq_max : max (q : ℝ) 0 = q := by
          rcases le_total (q : ℝ) 0 with hq0 | hq0
          · linarith [max_eq_right hq0]
          · exact max_eq_left hq0
        exact ⟨⟨(le_max_left _ _).trans_lt hp, hq_max ▸ hq⟩, h0'⟩
    rw [hpre, hrhs, Real.volume_Ioo, Real.volume_Ioo]
    congr 1
    ring
  rwa [hint_eq] at h1

private theorem avgProcess_shiftClockMeasures_eq {V : Type*} (G : SimpleGraph V) (d : ℕ) (r : ℝ)
    (μ : Sym2 V → ℝ → ℝ) (M : G.edgeSet → Measure ℝ) (t₁ t₂ : ℝ) (η : V → ℝ) (v : V) :
    avgProcess G d r μ (shiftClockMeasures t₁ M) t₂ η v =
      avgProcess G d r μ (fun e ↦ (M e).map (fun s ↦ s - t₁)) t₂ η v := by
  classical
  by_cases ht₂ : t₂ ≤ 0
  · simp [avgProcess, ht₂]
  · have hsub : Set.Ioc 0 t₂ ⊆ Set.Ioi 0 := fun _ hs ↦ hs.1
    have hres : (fun e : G.edgeSet ↦ (shiftClockMeasures t₁ M e).restrict (Set.Ioc 0 t₂)) =
        fun e ↦ ((M e).map (fun s ↦ s - t₁)).restrict (Set.Ioc 0 t₂) := by
      ext e s
      exact DFunLike.congr_fun (Measure.restrict_restrict_of_subset hsub) s
    simp only [avgProcess, ht₂, ↓reduceIte, hres]

/-- Almost-sure semigroup composition of `avgProcess` under time addition `t₁ + t₂` (`0 ≤ t₁`,
`0 ≤ t₂`): evolving for time `t₁ + t₂` agrees a.s. with evolving for `t₁` and then evolving for
`t₂` using the time-shifted edge clocks `s ↦ s - t₁`. -/
theorem avgProcess_add_ae {V Ω : Type*} [MeasurableSpace Ω] [Countable V]
    {G : SimpleGraph V} {d : ℕ} (hG : G.HasBoundedDegree d) {r t₁ t₂ : ℝ}
    {P : Measure Ω} {N : G.edgeSet → Ω → Measure ℝ} (hN : IsEdgePoissonClocks G r P N)
    (hr : 0 ≤ r) (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (μ : Sym2 V → ℝ → ℝ) (η₀ : V → ℝ) (v : V) :
    ∀ᵐ ω ∂P,
      avgProcess G d r μ (fun e ↦ N e ω) (t₁ + t₂) η₀ v =
        avgProcess G d r (fun e s ↦ μ e (s + t₁))
          (fun e ↦ (N e ω).map (fun s ↦ s - t₁)) t₂
          (avgProcess G d r μ (fun e ↦ N e ω) t₁ η₀) v := by
  classical
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · simp only [zero_add, add_zero]
    filter_upwards with ω
    have hmap : (fun e : G.edgeSet ↦ (N e ω).map (fun s ↦ s - 0)) = fun e ↦ N e ω := by
      ext e
      simp
    have hη0 : avgProcess G d r μ (fun e ↦ N e ω) 0 η₀ = η₀ := by
      funext u
      exact avgProcess_of_nonpos _ _ _ _ _ le_rfl _ _
    rw [hmap, hη0]
  · rcases eq_or_lt_of_le ht₂ with rfl | ht₂_pos
    · simp only [add_zero]
      filter_upwards with ω
      rw [avgProcess_of_nonpos _ _ _ _ _ le_rfl]
    · have hsh := hN.shiftClockMeasures ht₁
      filter_upwards [hN.ae_isGoodAllSlices hG hr (add_nonneg ht₁ ht₂),
        hN.ae_isGoodAllSlices hG hr ht₁,
        hsh.ae_isGoodAllSlices hG hr ht₂] with ω hg12 hg1 hg2
      let M := fun e ↦ N e ω
      let M₁₂ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 (t₁ + t₂))
      let M₁ : G.edgeSet → Measure ℝ := fun e ↦ (M e).restrict (Set.Ioc 0 t₁)
      let M₂ : G.edgeSet → Measure ℝ :=
        fun e ↦ (shiftClockMeasures t₁ M e).restrict (Set.Ioc 0 t₂)
      have hg12' : IsGoodAllSlices G d r M₁₂ (t₁ + t₂) :=
        isGoodAllSlices_restrict_Ioc (add_nonneg ht₁ ht₂) hg12
      have hg1' : IsGoodAllSlices G d r M₁ t₁ := isGoodAllSlices_restrict_Ioc ht₁ hg1
      have hg2' : IsGoodAllSlices G d r M₂ t₂ := isGoodAllSlices_restrict_Ioc ht₂ hg2
      let S₁₂ := causalFinsetOfGoodAllSlices hg12' {v}
      let S₂ := causalFinsetOfGoodAllSlices hg2' {v}
      let S₁ := causalFinsetOfGoodAllSlices hg1' S₂
      let S := S₁₂ ∪ S₁
      let F := incidentEdgeFinset G hG.finite_neighborSet S
      have hF12 : incidentEdgeFinset G (hg12' 0
          (Finset.mem_range.mpr (sliceCount_pos d r (t₁ + t₂)))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      have hF1 : incidentEdgeFinset G (hg1' 0
          (Finset.mem_range.mpr (sliceCount_pos d r t₁))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      have hF2 : incidentEdgeFinset G (hg2' 0
          (Finset.mem_range.mpr (sliceCount_pos d r t₂))).1 S = F := by
        ext e; simp only [F, mem_incidentEdgeFinset]
      rw [← avgProcess_shiftClockMeasures_eq,
        avgProcess_eq_applyUpdates_of_sealed (add_pos ht₁_pos ht₂_pos) hg12'
          Finset.subset_union_left _ _, hF12,
        avgProcess_eq_applyUpdates_of_sealed ht₂_pos hg2'
          ((subset_causalFinsetOfGoodAllSlices hg1' S₂).trans Finset.subset_union_right) _ _, hF2]
      have hagree1 : ∀ u ∈ S₂,
          avgProcess G d r μ M t₁ η₀ u =
            applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀ u := by
        intro u hu
        have hsub_u : causalFinsetOfGoodAllSlices hg1' {u} ⊆ S :=
          (backwardIocsFinset_mono _ _ _ (Finset.singleton_subset_iff.mpr hu)).trans
            Finset.subset_union_right
        rw [avgProcess_eq_applyUpdates_of_sealed ht₁_pos hg1' hsub_u _ _, hF1]
      have hfin_12 : ∀ e ∈ F, M e (Set.Ioc 0 (t₁ + t₂)) < ∞ := by
        intro e he
        let K₁₂ := sliceCount d r (t₁ + t₂)
        calc M e (Set.Ioc 0 (t₁ + t₂))
            ≤ M e (⋃ k ∈ Finset.range K₁₂,
                Set.Ioc ((k : ℝ) * ((t₁ + t₂) / (K₁₂ : ℝ)))
                  (((k : ℝ) + 1) * ((t₁ + t₂) / (K₁₂ : ℝ)))) :=
              measure_mono (subset_iUnion_sliceIoc (one_le_sliceCount d r (t₁ + t₂)))
          _ ≤ ∑ k ∈ Finset.range K₁₂, M e
                (Set.Ioc ((k : ℝ) * ((t₁ + t₂) / (K₁₂ : ℝ)))
                  (((k : ℝ) + 1) * ((t₁ + t₂) / (K₁₂ : ℝ)))) :=
              measure_biUnion_finset_le _ _
          _ < ∞ := ENNReal.sum_lt_top.mpr fun k hk ↦ (hg12 k hk).2.2 F |>.2.1 e he
      have hfin_2 : ∀ e ∈ F, shiftClockMeasures t₁ M e (Set.Ioc 0 t₂) < ∞ := by
        intro e he
        rw [shiftClockMeasures_Ioc le_rfl, zero_add, add_comm]
        exact (measure_mono (Set.Ioc_subset_Ioc_left ht₁)).trans_lt (hfin_12 e he)
      have hfin_2_M : ∀ e ∈ F, M e (Set.Ioc t₁ (t₁ + t₂)) < ∞ := fun e he ↦
        (measure_mono (Set.Ioc_subset_Ioc_left ht₁)).trans_lt (hfin_12 e he)
      let K₂ := sliceCount d r t₂
      have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := by exact_mod_cast sliceCount_pos d r t₂
      have hmul₂ : (K₂ : ℝ) * (t₂ / (K₂ : ℝ)) = t₂ := mul_div_cancel₀ t₂ hK₂_pos.ne'
      have hcontig₂ : IsContig 0 t₂ (sliceIocs 0 (t₂ / (K₂ : ℝ)) K₂) := by
        simpa [hmul₂] using isContig_sliceIocs (a₀ := 0) (div_nonneg ht₂_pos.le hK₂_pos.le) K₂
      have hgood₂_list : ∀ p ∈ sliceIocs 0 (t₂ / (K₂ : ℝ)) K₂, IsGoodSlice G M₂ p.1 p.2 := by
        intro p hp
        obtain ⟨k, hk, h_eq⟩ := mem_sliceIocs hp
        rw [← h_eq, zero_add, zero_add]
        exact hg2' k (Finset.mem_range.mpr hk)
      have hS₂_sub_S : S₂ ⊆ S :=
        (subset_causalFinsetOfGoodAllSlices hg1' S₂).trans Finset.subset_union_right
      have hstep1 := evalIocs_eq_applyUpdates (μ := fun e s ↦ μ e (s + t₁)) hcontig₂
        hgood₂_list (fun p hp ↦ (hgood₂_list p hp).2.1) (hloc := hG.finite_neighborSet)
        hS₂_sub_S hfin_2 (avgProcess G d r μ M t₁ η₀) (Finset.mem_singleton_self v)
      have hstep2 := evalIocs_congr_of_backwardIocs (μ := fun e s ↦ μ e (s + t₁)) hgood₂_list
        (fun p hp ↦ (hgood₂_list p hp).2.1) hagree1 v (Finset.mem_singleton_self v)
      have hstep3 := evalIocs_eq_applyUpdates (μ := fun e s ↦ μ e (s + t₁)) hcontig₂
        hgood₂_list (fun p hp ↦ (hgood₂_list p hp).2.1) (hloc := hG.finite_neighborSet)
        hS₂_sub_S hfin_2 (applyUpdates (chronologicalEdges F M 0 t₁ (fun e s ↦ μ e.val s)) η₀)
        (Finset.mem_singleton_self v)
      rw [chronologicalEdges_restrict_of_subset F (shiftClockMeasures t₁ M) Set.Subset.rfl]
        at hstep1 hstep3
      rw [← hstep1, hstep2, hstep3,
        chronologicalEdges_shiftClockMeasures F M hfin_2_M (fun e s ↦ μ e.val s),
        ← applyUpdates_append,
        ← chronologicalEdges_append ht₁ (le_add_of_nonneg_right ht₂) hfin_12]

end ContinuousTimeProcess

end Papers.arxiv_2408_06859
end
