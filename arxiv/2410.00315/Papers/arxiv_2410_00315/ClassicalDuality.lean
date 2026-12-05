module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ghrist, Julian Gould, Miguel Lopez,
   "Lattice-Valued Bottleneck Duality", arXiv:2410.00315, https://arxiv.org/abs/2410.00315.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00315.Defs
public import Mathlib.Basic.Real.Basic
public import PaperLib.Algebra.Universal.DuallyBrouwerian
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Classical Flow-Cut and Bottleneck Duality, and Lattice Background

Formalization of Section 1.1 (Classical Max-Flow Min-Cut and Classical Bottleneck Duality) and
Section 1.2 (Distributive and Modular Lattice Background) of *Lattice-Valued Bottleneck Duality*
(`arXiv:2410.00315` by Robert Ghrist, Julian Gould, and Miguel Lopez), developed under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_00315.RealFeasibleFlow`: real-valued feasible flows `ϕ : Arc D → ℝ` with
  both gross source outflow `grossVal` and net source outflow `netVal`, plus additive cut capacity
  `realCutCap`.
* `Papers.arxiv_2410_00315.classical_mfmc_net`,
  `Papers.arxiv_2410_00315.classical_mfmc_of_isSource`,
  `Papers.arxiv_2410_00315.classical_mfmc_flowNetwork`: classical Max-Flow Min-Cut theorems for
  net outflow on general finite digraphs and gross outflow when `D.IsSource s` (including every
  `FlowNetwork`).
* `Papers.arxiv_2410_00315.mfmcCounterDigraph`,
  `Papers.arxiv_2410_00315.counterexample_mfmc_gross_outflow`: strongly connected loopless
  oriented 4-vertex digraph counterexample showing that without `D.IsSource s`, circulating flow
  through `s` makes `grossVal` strictly exceed minimum cut capacity.
* `Papers.arxiv_2410_00315.classical_bottleneck_duality`,
  `Papers.arxiv_2410_00315.classical_bottleneck_duality_real`: classical bottleneck path-cut
  duality over any linear order `L` (and `ℝ`) with attainment by an optimal path and optimal cut.
* `Papers.arxiv_2410_00315.isModularLattice_of_isDistribLattice`,
  `Papers.arxiv_2410_00315.isDistribLattice_real`,
  `Papers.arxiv_2410_00315.isDistribLattice_set`,
  `Papers.arxiv_2410_00315.isDistribLattice_of_booleanAlgebra`: lattice theory background.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.00315`):
* Section 1.1: `RealFeasibleFlow`, `realCutCap`, `classical_mfmc_net`,
  `classical_mfmc_net_isGreatest`, `classical_mfmc_of_isSource`, `classical_mfmc_flowNetwork`,
  and `counterexample_mfmc_gross_outflow`.
* Section 1.1: `classical_bottleneck_duality`,
  `classical_bottleneck_duality_real`.
* Section 1.2: `isModularLattice_of_isDistribLattice`,
  `isDistribLattice_real`, `isDistribLattice_set`, `isDistribLattice_of_booleanAlgebra`.

## Formalization Notes

* `\label{thm:MFMC}` (`main.tex:75-97`) defines flow value as gross source outflow
  `∑_{(s,v) ∈ E} ϕ(s,v)` without requiring `s` to have no incoming arcs (`D.IsSource s`).
  `counterexample_mfmc_gross_outflow` exhibits a strongly connected loopless oriented 4-vertex
  digraph with strictly positive capacities where gross outflow exceeds minimum cut capacity;
  `classical_mfmc_net` (net outflow) and `classical_mfmc_of_isSource` (gross outflow under
  `D.IsSource s`) provide the sharp repairs. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_00315

open PaperLib Relation TauCeti

/-! ### Section 1.1: Classical Max-Flow Min-Cut -/

/-- A classical real-valued feasible flow `ϕ : E → ℝ` on `(D, s, t)` with capacity `c`, satisfying
`0 ≤ ϕ(e) ≤ c(e)` on every arc and additive conservation at every vertex `v ∉ {s, t}`. -/
@[ext]
structure RealFeasibleFlow {V : Type*} [Finite V] (D : Digraph V) (s t : V) (c : Arc D → ℝ) where
  /-- Flow assignment on directed arcs. -/
  toFun : Arc D → ℝ
  /-- Nonnegativity `0 ≤ ϕ(e)` on every arc. -/
  nonneg : ∀ e : Arc D, 0 ≤ toFun e
  /-- Capacity bound `ϕ(e) ≤ c(e)` on every arc. -/
  le_cap : ∀ e : Arc D, toFun e ≤ c e
  /-- Additive flow conservation at every intermediate vertex `v ∉ {s, t}`. -/
  conserve : ∀ v : V, v ≠ s → v ≠ t → ∑ e ∈ inArcs D v, toFun e = ∑ e ∈ outArcs D v, toFun e

namespace RealFeasibleFlow

variable {V : Type*} [Finite V] {D : Digraph V} {s t : V} {c : Arc D → ℝ}

instance instFunLike : FunLike (RealFeasibleFlow D s t c) (Arc D) ℝ where
  coe := RealFeasibleFlow.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem coe_mk (f : Arc D → ℝ) (hnonneg) (hcap) (hcons) :
    ⇑(RealFeasibleFlow.mk f hnonneg hcap hcons : RealFeasibleFlow D s t c) = f := by rfl

@[simp] theorem toFun_eq_coe (ϕ : RealFeasibleFlow D s t c) : ϕ.toFun = ⇑ϕ := by rfl

/-- The zero feasible flow when capacities are nonnegative. -/
def zero (hc : ∀ e : Arc D, 0 ≤ c e) : RealFeasibleFlow D s t c where
  toFun _ := 0
  nonneg _ := le_rfl
  le_cap := hc
  conserve _ _ _ := by simp

lemma zero_def (hc : ∀ e : Arc D, 0 ≤ c e) :
    zero (s := s) (t := t) hc = ⟨fun _ ↦ 0, fun _ ↦ le_rfl, hc, fun _ _ _ ↦ by simp⟩ := by rfl

@[simp] theorem zero_apply (hc : ∀ e : Arc D, 0 ≤ c e) (e : Arc D) :
    zero (s := s) (t := t) hc e = 0 := by rfl

/-- Gross outflow `∑_{(s, v) ∈ E} ϕ(s, v)` from the source `s`. -/
noncomputable def grossVal (ϕ : RealFeasibleFlow D s t c) : ℝ :=
  ∑ e ∈ outArcs D s, ϕ e

lemma grossVal_def (ϕ : RealFeasibleFlow D s t c) : ϕ.grossVal = ∑ e ∈ outArcs D s, ϕ e := by rfl

/-- Net outflow `(∑_{(s, v) ∈ E} ϕ(s, v)) - (∑_{(u, s) ∈ E} ϕ(u, s))` from the source `s`. -/
noncomputable def netVal (ϕ : RealFeasibleFlow D s t c) : ℝ :=
  (∑ e ∈ outArcs D s, ϕ e) - (∑ e ∈ inArcs D s, ϕ e)

lemma netVal_def (ϕ : RealFeasibleFlow D s t c) :
    ϕ.netVal = (∑ e ∈ outArcs D s, ϕ e) - (∑ e ∈ inArcs D s, ϕ e) := by rfl

@[simp] theorem grossVal_zero (hc : ∀ e : Arc D, 0 ≤ c e) :
    (zero (s := s) (t := t) hc).grossVal = 0 := by simp [grossVal]

@[simp] theorem netVal_zero (hc : ∀ e : Arc D, 0 ≤ c e) :
    (zero (s := s) (t := t) hc).netVal = 0 := by simp [netVal]

/-- When `s` has no incoming arcs (`D.IsSource s`), gross outflow and net outflow coincide. -/
theorem grossVal_eq_netVal_of_isSource (hs : D.IsSource s) (ϕ : RealFeasibleFlow D s t c) :
    ϕ.grossVal = ϕ.netVal := by
  have hin : inArcs D s = ∅ := by
    ext ⟨⟨u, v⟩, huv⟩
    simp only [mem_inArcs_iff, Finset.notMem_empty, iff_false]
    rintro rfl
    exact hs.not_adj u huv
  rw [grossVal_def, netVal_def, hin, Finset.sum_empty, sub_zero]

end RealFeasibleFlow

/-- Additive capacity `∑_{e ∈ C} c(e)` of an $s$-$t$ cut `C`. -/
noncomputable def realCutCap {V : Type*} [Finite V] {D : Digraph V} (c : Arc D → ℝ) {s t : V}
    (C : STCut D s t) : ℝ :=
  ∑ e ∈ C.arcs, c e

lemma realCutCap_def {V : Type*} [Finite V] {D : Digraph V} (c : Arc D → ℝ) {s t : V}
    (C : STCut D s t) : realCutCap c C = ∑ e ∈ C.arcs, c e := by rfl

/-! #### Bridge to `TauCeti.BoundedFlow` and Max-Flow Min-Cut -/

private def toAssignment {V : Type*} {D : Digraph V} (f : Arc D → ℝ) : Assignment D.AdjHom ℝ :=
  fun ⦃x y⦄ e ↦ f ⟨(x, y), e.down⟩

private def ofAssignment {V : Type*} {D : Digraph V} (g : Assignment D.AdjHom ℝ) : Arc D → ℝ :=
  fun e ↦ @g e.1.1 e.1.2 ⟨e.2⟩

private theorem sum_in_assignment_eq {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] (f : Arc D → ℝ) (v : V) :
    (∑ w : V, ∑ e : D.AdjHom w v, toAssignment f e) = ∑ e ∈ inArcs D v, f e := by
  classical
  have h1 : (∑ w : V, ∑ e : D.AdjHom w v, toAssignment f e) =
      ∑ p ∈ Finset.univ.sigma (fun w : V ↦ (Finset.univ : Finset (D.AdjHom w v))),
        f ⟨(p.1, v), p.2.down⟩ := by rw [Finset.sum_sigma']; rfl
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ (⟨(p.1, v), p.2.down⟩ : Arc D)) ?_ ?_ ?_ ?_
  · intro p _; exact mem_inArcs_iff.mpr rfl
  · rintro ⟨w₁, ⟨hw₁⟩⟩ _ ⟨w₂, ⟨hw₂⟩⟩ _ h
    have hw : w₁ = w₂ := (Prod.mk.inj (Subtype.mk.inj h)).1
    subst hw; rfl
  · intro e he
    have hev : e.1.2 = v := mem_inArcs_iff.mp he
    rcases e with ⟨⟨w, y⟩, hwy⟩
    dsimp at hev; subst hev
    exact ⟨⟨w, ⟨hwy⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

private theorem sum_out_assignment_eq {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] (f : Arc D → ℝ) (v : V) :
    (∑ w : V, ∑ e : D.AdjHom v w, toAssignment f e) = ∑ e ∈ outArcs D v, f e := by
  classical
  have h1 : (∑ w : V, ∑ e : D.AdjHom v w, toAssignment f e) =
      ∑ p ∈ Finset.univ.sigma (fun w : V ↦ (Finset.univ : Finset (D.AdjHom v w))),
        f ⟨(v, p.1), p.2.down⟩ := by rw [Finset.sum_sigma']; rfl
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ (⟨(v, p.1), p.2.down⟩ : Arc D)) ?_ ?_ ?_ ?_
  · intro p _; exact mem_outArcs_iff.mpr rfl
  · rintro ⟨w₁, ⟨hw₁⟩⟩ _ ⟨w₂, ⟨hw₂⟩⟩ _ h
    have hw : w₁ = w₂ := (Prod.mk.inj (Subtype.mk.inj h)).2
    subst hw; rfl
  · intro e he
    have hev : e.1.1 = v := mem_outArcs_iff.mp he
    rcases e with ⟨⟨x, w⟩, hxw⟩
    dsimp at hev; subst hev
    exact ⟨⟨w, ⟨hxw⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

private theorem arrowSum_toAssignment_eq_realCutCap {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [∀ x y, Fintype (D.AdjHom x y)] (c : Arc D → ℝ) {s t : V}
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    arrowSum (toAssignment c) S Sᶜ =
      realCutCap c (STCut.ofLeft D (S : Set V) hs ht) := by
  classical
  rw [arrowSum_def, realCutCap_def]
  have h1 : (∑ v ∈ S, ∑ w ∈ Sᶜ, ∑ e : D.AdjHom v w, toAssignment c e) =
      ∑ p ∈ (S ×ˢ Sᶜ).sigma (fun vw : V × V ↦ (Finset.univ : Finset (D.AdjHom vw.1 vw.2))),
        c ⟨(p.1.1, p.1.2), p.2.down⟩ := by
    rw [← Finset.sum_product', Finset.sum_sigma']; rfl
  rw [h1]
  refine Finset.sum_bij (fun p _ ↦ (⟨(p.1.1, p.1.2), p.2.down⟩ : Arc D)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_product.mp (Finset.mem_sigma.mp hp).1 with ⟨hp1, hp2⟩
    rw [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, STCut.ofLeft_left, STCut.ofLeft_right]
    exact ⟨hp1, Finset.mem_compl.mp hp2⟩
  · rintro ⟨⟨u₁, v₁⟩, ⟨h₁⟩⟩ _ ⟨⟨u₂, v₂⟩, ⟨h₂⟩⟩ _ h
    rcases Prod.mk.inj (Subtype.mk.inj h) with ⟨rfl, rfl⟩
    rfl
  · intro e he
    rw [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, STCut.ofLeft_left, STCut.ofLeft_right] at he
    rcases e with ⟨⟨u, v⟩, huv⟩
    refine ⟨⟨(u, v), ⟨huv⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
      ⟨he.1, Finset.mem_compl.mpr he.2⟩, Finset.mem_univ _⟩, rfl⟩
  · intro _ _; rfl

private noncomputable def toBoundedFlow {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] {s t : V} {c : Arc D → ℝ}
    (ϕ : RealFeasibleFlow D s t c) : BoundedFlow 0 (toAssignment c) s t where
  toFun := toAssignment ϕ
  mem_Icc := ⟨fun _ _ e ↦ ϕ.nonneg ⟨(_, _), e.down⟩, fun _ _ e ↦ ϕ.le_cap ⟨(_, _), e.down⟩⟩
  conserve v hvs hvt := by
    have hv := ϕ.conserve v hvs hvt
    rw [RealFeasibleFlow.toFun_eq_coe] at hv
    rw [excessAt_def, sum_in_assignment_eq, sum_out_assignment_eq, hv, sub_self]

private theorem toBoundedFlow_val {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] {s t : V} {c : Arc D → ℝ}
    (ϕ : RealFeasibleFlow D s t c) :
    (toBoundedFlow ϕ).val = ϕ.netVal := by
  have h := (toBoundedFlow ϕ).excessAt_source
  rw [excessAt_def] at h
  change (∑ w, ∑ e : D.AdjHom w s, toAssignment (⇑ϕ) e) -
      (∑ w, ∑ e : D.AdjHom s w, toAssignment (⇑ϕ) e) = -(toBoundedFlow ϕ).val at h
  rw [sum_in_assignment_eq, sum_out_assignment_eq] at h
  rw [RealFeasibleFlow.netVal_def]
  linarith

private noncomputable def ofBoundedFlow {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] {s t : V} {c : Arc D → ℝ}
    (f : BoundedFlow 0 (toAssignment c) s t) : RealFeasibleFlow D s t c where
  toFun := ofAssignment f.toFun
  nonneg e := by simpa [ofAssignment] using f.lower_le (x := e.1.1) (y := e.1.2) ⟨e.2⟩
  le_cap e := by simpa [ofAssignment, toAssignment] using f.le_upper (x := e.1.1) (y := e.1.2) ⟨e.2⟩
  conserve v hvs hvt := by
    have hv := f.conserve v hvs hvt
    have hto : toAssignment (ofAssignment f.toFun) = f.toFun := by funext x y e; rfl
    rw [← hto, excessAt_def, sum_in_assignment_eq, sum_out_assignment_eq] at hv
    exact sub_eq_zero.mp hv

private theorem ofBoundedFlow_netVal {V : Type*} [Fintype V] {D : Digraph V}
    [∀ x y, Fintype (D.AdjHom x y)] {s t : V} {c : Arc D → ℝ}
    (f : BoundedFlow 0 (toAssignment c) s t) :
    (ofBoundedFlow f).netVal = f.val := by
  have hto : toBoundedFlow (ofBoundedFlow f) = f := by ext x y e; rfl
  rw [← toBoundedFlow_val, hto]

/-- **Weak Duality for Classical Flows**: the net source outflow of any feasible flow is bounded
above by the capacity of any $s$-$t$ cut. -/
theorem RealFeasibleFlow.netVal_le_realCutCap {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    {c : Arc D → ℝ} (ϕ : RealFeasibleFlow D s t c) (C : STCut D s t) :
    ϕ.netVal ≤ realCutCap c C := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset V := C.left.toFinset
  have hs : s ∈ S := Set.mem_toFinset.mpr C.source_mem
  have ht : t ∉ S := by rw [Set.mem_toFinset]; exact C.sink_notMem_left
  have hC : STCut.ofLeft D (S : Set V) hs ht = C := by
    rw [STCut.left_ext_iff, STCut.ofLeft_left, Set.coe_toFinset]
  have hle := (toBoundedFlow ϕ).val_le_cutBound hs ht
  rw [toBoundedFlow_val, cutBound_zero_left, arrowSum_toAssignment_eq_realCutCap c S hs ht,
    hC] at hle
  exact hle

/-- **Classical Max-Flow Min-Cut Theorem (Net Outflow Form)**: on any finite digraph `(D, s, t)`
with `s ≠ t` and nonnegative capacities `c`, there exist a feasible flow `ϕ` maximizing `netVal`
and an $s$-$t$ cut `C` minimizing `realCutCap` with `ϕ.netVal = realCutCap c C`. -/
theorem classical_mfmc_net {V : Type*} [Finite V] (D : Digraph V) {s t : V} (hst : s ≠ t)
    (c : Arc D → ℝ) (hc : ∀ e : Arc D, 0 ≤ c e) :
    ∃ (ϕ : RealFeasibleFlow D s t c) (C : STCut D s t),
      (∀ ψ : RealFeasibleFlow D s t c, ψ.netVal ≤ ϕ.netVal) ∧
      (∀ C' : STCut D s t, realCutCap c C ≤ realCutCap c C') ∧
      ϕ.netVal = realCutCap c C := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨g, S, hs, ht, hg⟩ :=
    (toBoundedFlow (RealFeasibleFlow.zero (s := s) (t := t) hc)).exists_val_eq_cutBound hst
  let ϕ : RealFeasibleFlow D s t c := ofBoundedFlow g
  let C : STCut D s t := STCut.ofLeft D (S : Set V) hs ht
  have hval : ϕ.netVal = realCutCap c C := by
    rw [ofBoundedFlow_netVal, hg, cutBound_zero_left,
      arrowSum_toAssignment_eq_realCutCap c S hs ht]
  refine ⟨ϕ, C, ?_, ?_, hval⟩
  · intro ψ
    rw [hval]
    exact ψ.netVal_le_realCutCap C
  · intro C'
    rw [← hval]
    exact ϕ.netVal_le_realCutCap C'

/-- Set-extremum form of `classical_mfmc_net`: the minimum cut capacity is the greatest net flow
value over all feasible flows. -/
theorem classical_mfmc_net_isGreatest {V : Type*} [Finite V] (D : Digraph V) {s t : V}
    (hst : s ≠ t) (c : Arc D → ℝ) (hc : ∀ e : Arc D, 0 ≤ c e) :
    IsGreatest (RealFeasibleFlow.netVal '' (Set.univ : Set (RealFeasibleFlow D s t c)))
      ((stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (realCutCap c)) := by
  obtain ⟨ϕ, C, _, hCmin, hval⟩ := classical_mfmc_net D hst c hc
  have hinf : (stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (realCutCap c) =
      realCutCap c C :=
    le_antisymm (Finset.inf'_le (realCutCap c) (mem_stCutsFinset C))
      ((Finset.le_inf'_iff _ _).mpr fun C' _ ↦ hCmin C')
  rw [hinf]
  refine ⟨⟨ϕ, Set.mem_univ ϕ, hval⟩, ?_⟩
  rintro _ ⟨ψ, -, rfl⟩
  exact ψ.netVal_le_realCutCap C

/-- **Classical Max-Flow Min-Cut Theorem under `D.IsSource s` (Gross Outflow Form)**: when `s` has
no incoming arcs, the literal gross outflow `grossVal` attains its maximum at the minimum cut
capacity. -/
theorem classical_mfmc_of_isSource {V : Type*} [Finite V] {D : Digraph V} {s t : V}
    (hst : s ≠ t) (hs : D.IsSource s) (c : Arc D → ℝ) (hc : ∀ e : Arc D, 0 ≤ c e) :
    (∃ (ϕ : RealFeasibleFlow D s t c) (C : STCut D s t),
      (∀ ψ : RealFeasibleFlow D s t c, ψ.grossVal ≤ ϕ.grossVal) ∧
      (∀ C' : STCut D s t, realCutCap c C ≤ realCutCap c C') ∧
      ϕ.grossVal = realCutCap c C) ∧
    IsGreatest (RealFeasibleFlow.grossVal '' (Set.univ : Set (RealFeasibleFlow D s t c)))
      ((stCutsFinset D s t).inf' (stCutsFinset_nonempty D hst) (realCutCap c)) := by
  have heq : (RealFeasibleFlow.grossVal : RealFeasibleFlow D s t c → ℝ) =
      RealFeasibleFlow.netVal := by
    funext ψ; exact ψ.grossVal_eq_netVal_of_isSource hs
  refine ⟨?_, ?_⟩
  · obtain ⟨ϕ, C, hmax, hmin, hval⟩ := classical_mfmc_net D hst c hc
    refine ⟨ϕ, C, fun ψ ↦ ?_, hmin, ?_⟩
    · simpa [heq] using hmax ψ
    · simpa [heq] using hval
  · rw [heq]
    exact classical_mfmc_net_isGreatest D hst c hc

/-- **Classical Max-Flow Min-Cut on a `FlowNetwork`**: since `N.isSource_source` holds on every
`FlowNetwork`, the literal gross outflow `grossVal` satisfies Max-Flow Min-Cut. -/
theorem classical_mfmc_flowNetwork {V : Type*} [Finite V] (N : FlowNetwork V)
    (c : Arc N.digraph → ℝ) (hc : ∀ e : Arc N.digraph, 0 ≤ c e) :
    IsGreatest
      (RealFeasibleFlow.grossVal ''
        (Set.univ : Set (RealFeasibleFlow N.digraph N.source N.sink c)))
      (N.cuts.inf' N.cuts_nonempty (realCutCap c)) := by
  have hinf : N.cuts.inf' N.cuts_nonempty (realCutCap c) =
      (stCutsFinset N.digraph N.source N.sink).inf'
        (stCutsFinset_nonempty N.digraph N.source_ne_sink) (realCutCap c) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]; intro C _; exact Finset.inf'_le (realCutCap c) (N.mem_cuts C)
    · rw [Finset.le_inf'_iff]; intro C _; exact Finset.inf'_le (realCutCap c) (mem_stCutsFinset C)
  rw [hinf]
  exact (classical_mfmc_of_isSource N.source_ne_sink N.isSource_source c hc).2

/-! #### Genuine-Carrier Counterexample to Gross-Outflow MFMC Without `D.IsSource s` -/

/-- Explicit 4-vertex digraph on `Fin 4` (`s = 0`, `u = 1`, `w = 2`, `t = 3`) with directed edges
`(0, 1), (1, 2), (2, 0), (2, 3), (3, 1)`. -/
def mfmcCounterDigraph : Digraph (Fin 4) where
  Adj x y := (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1)

lemma mfmcCounterDigraph_def :
    mfmcCounterDigraph = ⟨fun x y ↦ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1)⟩ := by rfl

@[simp] theorem mfmcCounterDigraph_adj (x y : Fin 4) :
    mfmcCounterDigraph.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
        (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1) := by rfl

/-- `mfmcCounterDigraph` has no self-loops. -/
theorem mfmcCounterDigraph_isLoopless : mfmcCounterDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv
  fin_cases v <;> simp at hv

/-- `mfmcCounterDigraph` is oriented (no anti-parallel directed edges). -/
theorem mfmcCounterDigraph_isOriented : mfmcCounterDigraph.IsOriented := by
  intro u v huv hvu
  fin_cases u <;> fin_cases v <;> simp at huv hvu

/-- `mfmcCounterDigraph` is strongly connected. -/
theorem mfmcCounterDigraph_stronglyConnected (x y : Fin 4) :
    ReflTransGen mfmcCounterDigraph.Adj x y := by
  have h01 : mfmcCounterDigraph.Adj 0 1 := by simp
  have h12 : mfmcCounterDigraph.Adj 1 2 := by simp
  have h20 : mfmcCounterDigraph.Adj 2 0 := by simp
  have h23 : mfmcCounterDigraph.Adj 2 3 := by simp
  have h31 : mfmcCounterDigraph.Adj 3 1 := by simp
  have hx1 : ReflTransGen mfmcCounterDigraph.Adj x 1 := by
    fin_cases x
    · exact ReflTransGen.single h01
    · exact ReflTransGen.refl
    · exact (ReflTransGen.single h20).tail h01
    · exact ReflTransGen.single h31
  have h1y : ReflTransGen mfmcCounterDigraph.Adj 1 y := by
    fin_cases y
    · exact (ReflTransGen.single h12).tail h20
    · exact ReflTransGen.refl
    · exact ReflTransGen.single h12
    · exact (ReflTransGen.single h12).tail h23
  exact hx1.trans h1y

/-- The underlying undirected graph of `mfmcCounterDigraph` is connected. -/
theorem mfmcCounterDigraph_connected :
    mfmcCounterDigraph.toSimpleGraphInclusive.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨0⟩⟩
  induction mfmcCounterDigraph_stronglyConnected x y with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail u w _ huw ih =>
    have hne : u ≠ w := fun h ↦ mfmcCounterDigraph_isLoopless.not_adj_self u (h ▸ huw)
    have hadj : mfmcCounterDigraph.toSimpleGraphInclusive.Adj u w := ⟨hne, Or.inl huw⟩
    exact ih.trans hadj.reachable

/-- Strictly positive capacity function on `mfmcCounterDigraph`: capacity `2` on the 3-cycle
`0 → 1 → 2 → 0` and capacity `1` on `(2, 3)` and `(3, 1)`. -/
def mfmcCounterCap (e : Arc mfmcCounterDigraph) : ℝ :=
  if e.1 = (2, 3) ∨ e.1 = (3, 1) then 1 else 2

lemma mfmcCounterCap_def :
    mfmcCounterCap = fun e : Arc mfmcCounterDigraph ↦
      if e.1 = (2, 3) ∨ e.1 = (3, 1) then 1 else 2 := by rfl

@[simp] theorem mfmcCounterCap_apply (e : Arc mfmcCounterDigraph) :
    mfmcCounterCap e = if e.1 = (2, 3) ∨ e.1 = (3, 1) then 1 else 2 := by rfl

/-- Every arc of `mfmcCounterDigraph` has strictly positive capacity under `mfmcCounterCap`. -/
theorem mfmcCounterCap_pos (e : Arc mfmcCounterDigraph) : 0 < mfmcCounterCap e := by
  rw [mfmcCounterCap_apply]
  split_ifs <;> norm_num

private theorem mfmcCounterDigraph_inArcs_one :
    inArcs mfmcCounterDigraph 1 =
      {⟨(0, 1), by simp⟩, ⟨(3, 1), by simp⟩} := by
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [mem_inArcs_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
    Prod.mk.injEq]
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

private theorem mfmcCounterDigraph_outArcs_one :
    outArcs mfmcCounterDigraph 1 = {⟨(1, 2), by simp⟩} := by
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [mem_outArcs_iff, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

private theorem mfmcCounterDigraph_inArcs_two :
    inArcs mfmcCounterDigraph 2 = {⟨(1, 2), by simp⟩} := by
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [mem_inArcs_iff, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

private theorem mfmcCounterDigraph_outArcs_two :
    outArcs mfmcCounterDigraph 2 =
      {⟨(2, 0), by simp⟩, ⟨(2, 3), by simp⟩} := by
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [mem_outArcs_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
    Prod.mk.injEq]
  fin_cases x <;> fin_cases y <;> simp at hxy ⊢

/-- Feasible flow on `mfmcCounterDigraph` routing `2` units around the cycle `0 → 1 → 2 → 0` and
`0` units on `(2, 3)` and `(3, 1)`. -/
def mfmcCounterFlow : RealFeasibleFlow mfmcCounterDigraph 0 3 mfmcCounterCap where
  toFun e := if e.1 = (2, 3) ∨ e.1 = (3, 1) then 0 else 2
  nonneg e := by split_ifs <;> norm_num
  le_cap e := by rw [mfmcCounterCap_apply]; split_ifs <;> norm_num
  conserve v hv0 hv3 := by
    have hv : v = 1 ∨ v = 2 := by
      fin_cases v
      · exact absurd rfl hv0
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hv3
    rcases hv with rfl | rfl
    · rw [mfmcCounterDigraph_inArcs_one, mfmcCounterDigraph_outArcs_one,
        Finset.sum_pair (by decide), Finset.sum_singleton]
      norm_num
    · rw [mfmcCounterDigraph_inArcs_two, mfmcCounterDigraph_outArcs_two,
        Finset.sum_singleton, Finset.sum_pair (by decide)]
      norm_num

@[simp] theorem mfmcCounterFlow_apply (e : Arc mfmcCounterDigraph) :
    mfmcCounterFlow e = if e.1 = (2, 3) ∨ e.1 = (3, 1) then 0 else 2 := by rfl

/-- Counterexample witnessing that without `D.IsSource s`, a finite connected loopless oriented
digraph with strictly positive capacities admits a feasible flow whose gross outflow `grossVal = 2`
strictly exceeds the minimum $s$-$t$ cut capacity (`≤ 1`). -/
theorem counterexample_mfmc_gross_outflow :
    mfmcCounterDigraph.IsLoopless ∧
    mfmcCounterDigraph.IsOriented ∧
    mfmcCounterDigraph.toSimpleGraphInclusive.Connected ∧
    ((0 : Fin 4) ≠ 3) ∧
    (∀ e : Arc mfmcCounterDigraph, 0 < mfmcCounterCap e) ∧
    mfmcCounterFlow.grossVal = 2 ∧
    (stCutsFinset mfmcCounterDigraph 0 3).inf'
      (stCutsFinset_nonempty mfmcCounterDigraph (by decide))
      (realCutCap mfmcCounterCap) ≤ 1 ∧
    (stCutsFinset mfmcCounterDigraph 0 3).inf'
      (stCutsFinset_nonempty mfmcCounterDigraph (by decide))
      (realCutCap mfmcCounterCap) < mfmcCounterFlow.grossVal := by
  have hout0 : outArcs mfmcCounterDigraph 0 = {⟨(0, 1), by simp⟩} := by
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [mem_outArcs_iff, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢
  have hgross : mfmcCounterFlow.grossVal = 2 := by
    rw [RealFeasibleFlow.grossVal_def, hout0, Finset.sum_singleton, mfmcCounterFlow_apply]
    norm_num
  let C₀ : STCut mfmcCounterDigraph 0 3 :=
    STCut.ofLeft mfmcCounterDigraph ({0, 1, 2} : Set (Fin 4)) (by simp) (by simp)
  have hC₀_arcs : C₀.arcs = {⟨(2, 3), by simp⟩} := by
    ext ⟨⟨x, y⟩, hxy⟩
    simp only [STCut.mem_arcs_iff, STCut.mem_arcSet_iff, C₀, STCut.ofLeft_left, STCut.ofLeft_right,
      Set.mem_compl_iff, Finset.mem_singleton, Subtype.mk.injEq, Prod.mk.injEq]
    fin_cases x <;> fin_cases y <;> simp at hxy ⊢
  have hC₀_cap : realCutCap mfmcCounterCap C₀ = 1 := by
    rw [realCutCap_def, hC₀_arcs, Finset.sum_singleton, mfmcCounterCap_apply]
    norm_num
  have hinf_le : (stCutsFinset mfmcCounterDigraph 0 3).inf'
      (stCutsFinset_nonempty mfmcCounterDigraph (by decide))
      (realCutCap mfmcCounterCap) ≤ 1 := by
    rw [← hC₀_cap]
    exact Finset.inf'_le (realCutCap mfmcCounterCap) (mem_stCutsFinset C₀)
  refine ⟨mfmcCounterDigraph_isLoopless, mfmcCounterDigraph_isOriented,
    mfmcCounterDigraph_connected, by decide, mfmcCounterCap_pos, hgross, hinf_le, ?_⟩
  linarith

/-! ### Classical Bottleneck Duality -/

/-- **Classical Bottleneck Duality** over any linear order `L`: on any finite digraph `(D, s, t)`
with `s ≠ t` and nonempty set of $s$-$t$ paths, the maximum path bottleneck equals the minimum cut
bottleneck capacity, and both extrema are attained by an optimal path `P*` and optimal cut `C*`. -/
theorem classical_bottleneck_duality {V L : Type*} [Finite V] [LinearOrder L]
    (D : Digraph V) {s t : V} (hst : s ≠ t) (hP : (stPathsFinset D s t).Nonempty)
    (c : Arc D → L) :
    (stPathsFinset D s t).sup' hP (pathBottleneck c hst) =
      (stCutsFinset D s t).attach.inf' (stCutsFinset_nonempty D hst).attach
        (fun C ↦ cutBottleneckCap c C.1 (STCut.arcs_nonempty_of_paths_nonempty hP C.1)) ∧
    (∃ P_opt ∈ stPathsFinset D s t,
      pathBottleneck c hst P_opt = (stPathsFinset D s t).sup' hP (pathBottleneck c hst)) ∧
    (∃ C_opt : {C // C ∈ stCutsFinset D s t},
      cutBottleneckCap c C_opt.1 (STCut.arcs_nonempty_of_paths_nonempty hP C_opt.1) =
        (stCutsFinset D s t).attach.inf' (stCutsFinset_nonempty D hst).attach
          (fun C ↦ cutBottleneckCap c C.1 (STCut.arcs_nonempty_of_paths_nonempty hP C.1))) := by
  let α : L := (stPathsFinset D s t).sup' hP (pathBottleneck c hst)
  let β : L := (stCutsFinset D s t).attach.inf' (stCutsFinset_nonempty D hst).attach
    (fun C ↦ cutBottleneckCap c C.1 (STCut.arcs_nonempty_of_paths_nonempty hP C.1))
  -- Weak duality: `α ≤ β`
  have hweak : α ≤ β := by
    rw [Finset.sup'_le_iff]
    intro P _
    rw [Finset.le_inf'_iff]
    rintro ⟨C, _⟩ _
    obtain ⟨e, heP, heC⟩ := P.inter_cut_nonempty C
    exact (pathBottleneck_le c hst P heP).trans
      (le_cutBottleneckCap c C (STCut.arcs_nonempty_of_paths_nonempty hP C) heC)
  -- Strong duality: `β ≤ α` via threshold reachability set
  have hstrong : β ≤ α := by
    let S : Set V :=
      {v : V | ∃ p : ArrowWalk D.AdjHom s v, ∀ a ∈ p.arrows, β ≤ c ⟨(a.1, a.2.1), a.2.2.down⟩}
    have hs : s ∈ S := ⟨ArrowWalk.nil s, by simp⟩
    by_cases ht : t ∈ S
    · obtain ⟨p, hp⟩ := ht
      obtain ⟨p', hp'path, hp'sub⟩ := ArrowWalk.exists_isPath_arrows_subset p
      let P' : STPath D s t := ⟨p', hp'path⟩
      have hβP : β ≤ pathBottleneck c hst P' := by
        rw [le_pathBottleneck_iff]
        intro e he
        exact hp ⟨e.1.1, e.1.2, ⟨e.2⟩⟩ (hp'sub (P'.mem_arcSet_iff.mp he))
      exact hβP.trans (Finset.le_sup' (pathBottleneck c hst) (mem_stPathsFinset P'))
    · let C : STCut D s t := STCut.ofLeft D S hs ht
      have hC_ne : C.arcs.Nonempty := STCut.arcs_nonempty_of_paths_nonempty hP C
      obtain ⟨e_max, he_mem, he_eq⟩ := Finset.exists_mem_eq_sup' hC_ne c
      have he_arcSet : e_max ∈ C.arcSet := C.mem_arcs_iff.mp he_mem
      rcases e_max with ⟨⟨u, v⟩, huv⟩
      rw [STCut.mem_arcSet_iff, STCut.ofLeft_left, STCut.ofLeft_right,
        Set.mem_compl_iff] at he_arcSet
      obtain ⟨p_u, hp_u⟩ : u ∈ S := he_arcSet.1
      have hv_not : v ∉ S := he_arcSet.2
      have hlt : c ⟨(u, v), huv⟩ < β := by
        by_contra hge
        have hβc : β ≤ c ⟨(u, v), huv⟩ := le_of_not_gt hge
        refine hv_not ⟨p_u.cons ⟨huv⟩, fun a ha ↦ ?_⟩
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | rfl
        · exact hp_u a ha
        · exact hβc
      have hβ_le : β ≤ cutBottleneckCap c C hC_ne :=
        Finset.inf'_le
          (fun X : {X // X ∈ stCutsFinset D s t} ↦
            cutBottleneckCap c X.1 (STCut.arcs_nonempty_of_paths_nonempty hP X.1))
          (Finset.mem_attach _ ⟨C, mem_stCutsFinset C⟩)
      rw [cutBottleneckCap_def, he_eq] at hβ_le
      exact absurd hlt (not_lt_of_ge hβ_le)
  obtain ⟨P_opt, hP_mem, hP_eq⟩ := Finset.exists_mem_eq_sup' hP (pathBottleneck c hst)
  obtain ⟨C_opt, _, hC_eq⟩ :=
    Finset.exists_mem_eq_inf' (stCutsFinset_nonempty D hst).attach
      (fun C ↦ cutBottleneckCap c C.1 (STCut.arcs_nonempty_of_paths_nonempty hP C.1))
  exact ⟨le_antisymm hweak hstrong, ⟨P_opt, hP_mem, hP_eq.symm⟩, ⟨C_opt, hC_eq.symm⟩⟩

/-- Real-valued specialization of `classical_bottleneck_duality` on finite digraphs. -/
theorem classical_bottleneck_duality_real {V : Type*} [Finite V] (D : Digraph V) {s t : V}
    (hst : s ≠ t) (hP : (stPathsFinset D s t).Nonempty) (c : Arc D → ℝ) :
    (stPathsFinset D s t).sup' hP (pathBottleneck c hst) =
      (stCutsFinset D s t).attach.inf' (stCutsFinset_nonempty D hst).attach
        (fun C ↦ cutBottleneckCap c C.1 (STCut.arcs_nonempty_of_paths_nonempty hP C.1)) :=
  (classical_bottleneck_duality D hst hP c).1

/-! ### Distributive and Modular Lattice Background -/

/-- Every distributive lattice is modular. -/
theorem isModularLattice_of_isDistribLattice (L : Type*) [Lattice L] [IsDistribLattice L] :
    IsModularLattice L :=
  IsDistribLattice.toIsModularLattice

/-- The ordered real numbers `(ℝ, ≤, max, min)` form a distributive lattice. -/
theorem isDistribLattice_real : IsDistribLattice ℝ := inferInstance

/-- The powerset `(Set α, ⊆, ∪, ∩)` of any type `α` forms a distributive lattice. -/
theorem isDistribLattice_set (α : Type*) : IsDistribLattice (Set α) := inferInstance

/-- Every Boolean algebra forms a distributive lattice. -/
theorem isDistribLattice_of_booleanAlgebra (B : Type*) [BooleanAlgebra B] :
    IsDistribLattice B := inferInstance

end Papers.arxiv_2410_00315
end

