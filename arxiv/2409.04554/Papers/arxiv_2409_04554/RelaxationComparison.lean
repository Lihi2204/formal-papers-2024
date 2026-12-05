module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.ConcaveEnvelope
public import Papers.arxiv_2409_04554.ValueFunctions

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise Value-Function Comparison, Simple-Path Tightness, and Cyclic Non-Tightness

Pointwise inequalities `tightV ≤ aggV ≤ disaggV`, continuous LP bound hierarchies, single-path
coincidence `aggV = disaggV`, single simple-path tightness `tightV = aggV = disaggV`, and the
directed 3-cycle counterexample showing that single simple-path tightness fails for a single simple
cycle in the cyclic FRLP, for `arXiv:2409.04554v2` (*The Strength of Flow Refueling Location
Problem Formulations and an Extension to Cyclic Routing*) under standard Lean axioms. All
declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `FRLPInstance.tightV_le_aggV`, `FRLPInstance.aggV_le_disaggV`,
  `FRLPInstance.tightLPOptVal_le_aggLPOptVal`, `FRLPInstance.aggLPOptVal_le_disaggLPOptVal`,
  and `CyclicFRLPInstance` counterparts: pointwise value-function and LP bound hierarchies.
- `FRLPInstance.aggV_eq_disaggV_of_paths_singleton`,
  `CyclicFRLPInstance.aggV_eq_disaggV_of_cycles_singleton`: single-route equality
  `aggV = disaggV`.
- `FRLPInstance.tightV_eq_aggV_of_paths_singleton_isPath`,
  `FRLPInstance.tightV_eq_aggV_eq_disaggV_of_paths_singleton_isPath`: single simple-path tightness
  `tightV = aggV = disaggV`.
- `footnote2Adj`, `footnote2Digraph`, `footnote2Cycle`, `footnote2Cycle_isCycle`,
  `footnote2Demand`, `footnote2Instance`, `footnote2_tightV_lt_aggV`: directed 3-cycle
  counterexample witnessing `tightV < aggV` for a single simple cycle in the cyclic FRLP.

## Source correspondence

Formalizes Section 3 Proposition 9 and Section 4 Footnote 2 of
`main.tex` (`arXiv:2409.04554v2`):

- Proposition 9 (`\label{prop_comparison_of_v_on_general_point}`, `main.tex:754-828`) and
  Equation (11):
  `FRLPInstance.tightV_le_aggV`, `FRLPInstance.aggV_le_disaggV`,
  `FRLPInstance.tightLPOptVal_le_aggLPOptVal`, `FRLPInstance.aggLPOptVal_le_disaggLPOptVal`,
  `FRLPInstance.aggV_eq_disaggV_of_paths_singleton`,
  `FRLPInstance.tightV_eq_aggV_of_paths_singleton_isPath`,
  `FRLPInstance.tightV_eq_aggV_eq_disaggV_of_paths_singleton_isPath`, and cyclic counterparts
  (`main.tex:1200-1201`).
- Footnote 2 (`main.tex:1201`): `footnote2Instance`, `footnote2Cycle_isCycle`, and
  `footnote2_tightV_lt_aggV`.

## Formalization Notes

None for the results formalized in this module; see `README.md#formalization-notes`.
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Proposition 9 -/

section ComparisonProposition

private lemma sum_nonneg_of_mem_unitBox {V : Type*} {x : V → ℝ} (hx : x ∈ unitBox V)
    (S : Finset V) : 0 ≤ ∑ j ∈ S, x j :=
  Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hx j).1

private lemma convex_unitBox (V : Type*) : Convex ℝ (unitBox V) := fun x hx y hy a b ha hb hab ↦
  mem_unitBox_iff.mpr fun j ↦ by
    have hxj := mem_unitBox_iff.mp hx j
    have hyj := mem_unitBox_iff.mp hy j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma cycleCutFamily_nonempty {V : Type*} (dnet : DigraphNetwork V) (d : ℝ) {o : V}
    (c : ArrowWalk dnet.digraph.AdjHom o o) : (dnet.cycleCutFamily d c).Nonempty := by
  by_cases h0 : c.length = 0
  · exact ⟨{o}, mem_cycleCutFamily_iff.mpr (Or.inl ⟨h0, rfl⟩)⟩
  · have hpos : 0 < c.length := Nat.pos_of_ne_zero h0
    exact ⟨cycleCut dnet d c ⟨0, hpos⟩,
      mem_cycleCutFamily_iff.mpr (Or.inr ⟨hpos, ⟨0, hpos⟩, rfl⟩)⟩

private lemma sum_union_le_of_nonneg {V : Type*} [DecidableEq V] (A B : Finset V)
    {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ A ∪ B, x j ≤ ∑ j ∈ A, x j + ∑ j ∈ B, x j := by
  rw [← Finset.sdiff_union_of_subset (Finset.subset_union_right (s₁ := A) (s₂ := B)),
    Finset.sum_union Finset.sdiff_disjoint]
  have hle : ∑ j ∈ (A ∪ B) \ B, x j ≤ ∑ j ∈ A, x j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ (Finset.mem_union.mp (Finset.mem_sdiff.mp hj).1).resolve_right
        (Finset.mem_sdiff.mp hj).2)
      fun j _ _ ↦ hx j
  linarith

private lemma sum_biUnion_le_of_nonneg {V ι : Type*} [DecidableEq V]
    (s : Finset ι) (t : ι → Finset V) {x : V → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j ∈ s.biUnion t, x j ≤ ∑ i ∈ s, ∑ j ∈ t i, x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) hx).trans (add_le_add_right ih _)

private lemma aggVal_le_disaggVal_of_nonempty_cuts {V α : Type*} (walks : Finset α)
    (cuts : α → Finset (Finset V)) {flow : ℝ} (hflow : 0 ≤ flow)
    (hcuts_ne : ∀ r ∈ walks, (cuts r).Nonempty) {x : V → ℝ} (hx : x ∈ unitBox V) :
    aggVal (aggCutFamilyOf walks cuts) flow x ≤ disaggVal walks cuts flow x := by
  classical
  have hx_agg : ∀ S ∈ aggCutFamilyOf walks cuts, 0 ≤ ∑ j ∈ S, x j :=
    fun S _ ↦ sum_nonneg_of_mem_unitBox hx S
  have hx_dis : ∀ r ∈ walks, ∀ S ∈ cuts r, 0 ≤ ∑ j ∈ S, x j :=
    fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hx S
  rw [aggVal_eq hflow hx_agg, disaggVal_eq hflow hx_dis]
  by_cases hs : 1 ≤ ∑ r ∈ walks, aggCap (cuts r) x
  · rw [min_eq_left hs, mul_one]
    exact (mul_le_mul_of_nonneg_left (aggCap_le_one _ x) hflow).trans_eq (mul_one flow)
  · have hs_lt : ∑ r ∈ walks, aggCap (cuts r) x < 1 := lt_of_not_ge hs
    rw [min_eq_right hs_lt.le]
    have hcho : ∀ r ∈ walks, ∃ S ∈ cuts r, ∑ j ∈ S, x j = aggCap (cuts r) x := fun r hr ↦ by
      have hcap_lt : aggCap (cuts r) x < 1 := lt_of_le_of_lt
        (Finset.single_le_sum (fun r' hr' ↦ aggCap_nonneg (hx_dis r' hr')) hr) hs_lt
      obtain ⟨S, hS, hSmin⟩ := Finset.exists_mem_eq_inf' (hcuts_ne r hr) (fun T ↦ ∑ j ∈ T, x j)
      have hcap_eq : aggCap (cuts r) x = ∑ j ∈ S, x j := by
        rw [aggCap_of_nonempty (hcuts_ne r hr)] at hcap_lt ⊢
        rw [hSmin] at hcap_lt ⊢
        exact min_eq_right (le_of_lt (by
          by_contra hge; push Not at hge
          rw [min_eq_left hge] at hcap_lt; exact lt_irrefl 1 hcap_lt))
      exact ⟨S, hS, hcap_eq.symm⟩
    choose f hfC hfeq using hcho
    let S : Finset V := walks.attach.biUnion fun r ↦ f r.1 r.2
    have hS_mem : S ∈ aggCutFamilyOf walks cuts :=
      mem_aggCutFamilyOf_iff_biUnion.mpr ⟨f, hfC, rfl⟩
    have hsubadd : ∑ j ∈ S, x j ≤ ∑ r ∈ walks, aggCap (cuts r) x :=
      (sum_biUnion_le_of_nonneg walks.attach (fun r ↦ f r.1 r.2)
        fun j ↦ (mem_unitBox_iff.mp hx j).1).trans_eq
        ((Finset.sum_congr rfl fun r _ ↦ hfeq r.1 r.2).trans
          (Finset.sum_attach walks fun r ↦ aggCap (cuts r) x))
    exact mul_le_mul_of_nonneg_left ((aggCap_le_sum hS_mem).trans hsubadd) hflow

/-- For finite `V`, `cinst.tightV q x ≤ cinst.aggV q x` on `unitBox V`. -/
theorem CyclicFRLPInstance.tightV_le_aggV {V Q : Type*} [Finite V]
    (cinst : CyclicFRLPInstance V Q) (q : Q) {x : V → ℝ} (hx : x ∈ unitBox V) :
    cinst.tightV q x ≤ cinst.aggV q x :=
  tightV_le_of_mem_KSet (cinst.aggV_mem_KSet q) hx

/-- On `unitBox V`, `cinst.aggV q x ≤ cinst.disaggV q x`. -/
theorem CyclicFRLPInstance.aggV_le_disaggV {V Q : Type*} (cinst : CyclicFRLPInstance V Q) (q : Q)
    {x : V → ℝ} (hx : x ∈ unitBox V) : cinst.aggV q x ≤ cinst.disaggV q x :=
  aggVal_le_disaggVal_of_nonempty_cuts (cinst.demand q).cycles
    ((cinst.demand q).disaggCutFamily cinst.travelRange) (cinst.demand q).flow_nonneg
    (fun c _ ↦ cycleCutFamily_nonempty cinst.dnet cinst.travelRange c) hx

/-- LP bound hierarchy `tightLPOptVal ≤ aggLPOptVal` for cyclic FRLP instances. -/
theorem CyclicFRLPInstance.tightLPOptVal_le_aggLPOptVal {V Q : Type*} [Finite V] [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.tightLPOptVal ≤ cinst.aggLPOptVal :=
  cinst.tightLPOptVal_le_of_mem_KSet fun q ↦ cinst.aggV_mem_KSet q

/-- LP bound hierarchy `aggLPOptVal ≤ disaggLPOptVal` for cyclic FRLP instances. -/
theorem CyclicFRLPInstance.aggLPOptVal_le_disaggLPOptVal {V Q : Type*} [Fintype Q]
    (cinst : CyclicFRLPInstance V Q) : cinst.aggLPOptVal ≤ cinst.disaggLPOptVal := by
  rw [CyclicFRLPInstance.aggLPOptVal_def, CyclicFRLPInstance.disaggLPOptVal_def]
  by_cases hne : cinst.lpFeasible.Nonempty
  · have hbdd : BddAbove ((fun x ↦ ∑ q : Q, cinst.disaggV q x) '' cinst.lpFeasible) :=
      ⟨∑ q : Q, (cinst.demand q).flow, by
        rintro _ ⟨x, hx, rfl⟩
        exact Finset.sum_le_sum fun q _ ↦ disaggVal_le_flow (cinst.demand q).flow_nonneg
          fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox (cinst.lpFeasible_subset_unitBox hx) S⟩
    refine csSup_le (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (Finset.sum_le_sum fun q _ ↦
      cinst.aggV_le_disaggV q (cinst.lpFeasible_subset_unitBox hx)).trans
      (le_csSup hbdd ⟨x, hx, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

/-- For finite `V`, `inst.tightV q x ≤ inst.aggV q x` on `unitBox V`. -/
theorem FRLPInstance.tightV_le_aggV {V Q : Type*} [Finite V] (inst : FRLPInstance V Q) (q : Q)
    {x : V → ℝ} (hx : x ∈ unitBox V) : inst.tightV q x ≤ inst.aggV q x :=
  tightV_le_of_mem_KSet (inst.aggV_mem_KSet q) hx

/-- On `unitBox V`, `inst.aggV q x ≤ inst.disaggV q x`. -/
theorem FRLPInstance.aggV_le_disaggV {V Q : Type*} (inst : FRLPInstance V Q) (q : Q)
    {x : V → ℝ} (hx : x ∈ unitBox V) : inst.aggV q x ≤ inst.disaggV q x := by
  simpa using inst.toCyclicFRLPInstance.aggV_le_disaggV q hx

/-- LP bound hierarchy `tightLPOptVal ≤ aggLPOptVal` for original FRLP instances. -/
theorem FRLPInstance.tightLPOptVal_le_aggLPOptVal {V Q : Type*} [Finite V] [Fintype Q]
    (inst : FRLPInstance V Q) : inst.tightLPOptVal ≤ inst.aggLPOptVal :=
  inst.tightLPOptVal_le_of_mem_KSet fun q ↦ inst.aggV_mem_KSet q

/-- LP bound hierarchy `aggLPOptVal ≤ disaggLPOptVal` for original FRLP instances. -/
theorem FRLPInstance.aggLPOptVal_le_disaggLPOptVal {V Q : Type*} [Fintype Q]
    (inst : FRLPInstance V Q) : inst.aggLPOptVal ≤ inst.disaggLPOptVal := by
  simpa [FRLPInstance.aggLPOptVal_def, FRLPInstance.disaggLPOptVal_def,
    CyclicFRLPInstance.aggLPOptVal_def, CyclicFRLPInstance.disaggLPOptVal_def] using
    inst.toCyclicFRLPInstance.aggLPOptVal_le_disaggLPOptVal

private lemma aggVal_singleton_eq_disaggVal {V α : Type*} (r : α) (cuts : α → Finset (Finset V))
    {flow : ℝ} (hflow : 0 ≤ flow) {x : V → ℝ} (hx : x ∈ unitBox V) :
    aggVal (aggCutFamilyOf {r} cuts) flow x = disaggVal {r} cuts flow x := by
  rw [aggVal_eq hflow (fun S _ ↦ sum_nonneg_of_mem_unitBox hx S),
    disaggVal_eq hflow (fun _ _ S _ ↦ sum_nonneg_of_mem_unitBox hx S),
    aggCutFamilyOf_singleton, Finset.sum_singleton, min_eq_right (aggCap_le_one (cuts r) x)]

/-- When demand `q` has a single allowable path, `inst.aggV q x = inst.disaggV q x` on
`unitBox V`. -/
theorem FRLPInstance.aggV_eq_disaggV_of_paths_singleton {V Q : Type*} (inst : FRLPInstance V Q)
    (q : Q) {r : inst.net.graph.Walk (inst.demand q).origin (inst.demand q).dest}
    (hq : (inst.demand q).paths = {r}) {x : V → ℝ} (hx : x ∈ unitBox V) :
    inst.aggV q x = inst.disaggV q x := by
  rw [FRLPInstance.aggV_def, FRLPInstance.disaggV_def, FRLPDemand.aggCutFamily_def, hq]
  exact aggVal_singleton_eq_disaggVal r _ (inst.demand q).flow_nonneg hx

/-- Cyclic counterpart: when demand `q` has a single allowable cycle,
`cinst.aggV q x = cinst.disaggV q x` on `unitBox V`. -/
theorem CyclicFRLPInstance.aggV_eq_disaggV_of_cycles_singleton {V Q : Type*}
    (cinst : CyclicFRLPInstance V Q) (q : Q)
    {c : ArrowWalk cinst.dnet.digraph.AdjHom (cinst.demand q).origin (cinst.demand q).origin}
    (hq : (cinst.demand q).cycles = {c}) {x : V → ℝ} (hx : x ∈ unitBox V) :
    cinst.aggV q x = cinst.disaggV q x := by
  rw [CyclicFRLPInstance.aggV_def, CyclicFRLPInstance.disaggV_def,
    CyclicDemand.aggCutFamily_def, hq]
  exact aggVal_singleton_eq_disaggVal c _ (cinst.demand q).flow_nonneg hx

/-- When demand `q` has a single simple path `r`, `inst.tightV q x = inst.aggV q x` on
`unitBox V`. -/
theorem FRLPInstance.tightV_eq_aggV_of_paths_singleton_isPath {V Q : Type*} [Finite V]
    (inst : FRLPInstance V Q) (q : Q)
    {r : inst.net.graph.Walk (inst.demand q).origin (inst.demand q).dest}
    (hq : (inst.demand q).paths = {r}) (hr : r.IsPath) {x : V → ℝ} (hx : x ∈ unitBox V) :
    inst.tightV q x = inst.aggV q x := by
  refine le_antisymm (inst.tightV_le_aggV q hx) ?_
  rw [FRLPInstance.tightV_def, arxiv_2409_04554.tightV_def]
  refine le_csInf ⟨inst.aggV q x, inst.aggV q, inst.aggV_mem_KSet q, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨hv_conc, hv_bin⟩ := mem_KSet_iff.mp hv
  let C : Set (Finset V) := ((inst.demand q).aggCutFamily inst.travelRange : Set (Finset V))
  let f : ℝ := (inst.demand q).flow
  have hf_nn : 0 ≤ f := (inst.demand q).flow_nonneg
  have hx_nn : ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, 0 ≤ ∑ j ∈ S, x j :=
    fun S _ ↦ sum_nonneg_of_mem_unitBox hx S
  have hpair_mem : (x, inst.aggV q x) ∈ scaledBarP C f := by
    refine mem_scaledBarP_iff.mpr ⟨hx, aggVal_nonneg hf_nn hx_nn, aggVal_le_flow hf_nn hx_nn,
      fun S hS ↦ ?_⟩
    rw [FRLPInstance.aggV_def, aggVal_eq hf_nn hx_nn]
    exact mul_le_mul_of_nonneg_left (aggCap_le_sum (Finset.mem_coe.mp hS)) hf_nn
  have hconv_eq := scaledBarP_aggCutFamily_eq_convexHull_binary (inst.demand q) inst.travelRange
    hq hr hf_nn
  rw [hconv_eq] at hpair_mem
  let H : Set ((V → ℝ) × ℝ) := {p | p.1 ∈ unitBox V ∧ p.2 ≤ v p.1}
  have hH_conv : Convex ℝ H := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ by
    refine ⟨convex_unitBox V hp₁.1 hp₂.1 ha hb hab, ?_⟩
    have hconc := hv_conc.2 hp₁.1 hp₂.1 ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hconc ⊢
    nlinarith [hp₁.2, hp₂.2]
  have hgen_sub : {p ∈ scaledBarP C f | p.1 ∈ binaryCube V ∧ (p.2 = 0 ∨ p.2 = f)} ⊆ H := by
    rintro p ⟨hp_bar, hp_bin, _⟩
    refine ⟨binaryCube_subset_unitBox V hp_bin, ?_⟩
    rw [hv_bin p.1 hp_bin]
    have hp_nn : ∀ S ∈ (inst.demand q).aggCutFamily inst.travelRange, 0 ≤ ∑ j ∈ S, p.1 j :=
      fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox V hp_bin) S
    rcases eq_or_lt_of_le hf_nn with hf0 | hf_pos
    · exact (hf0 ▸ (mem_scaledBarP_iff.mp hp_bar).2.2.1).trans (aggVal_nonneg hf_nn hp_nn)
    · obtain ⟨_, h0, hle, hcuts⟩ := mem_scaledBarP_iff.mp hp_bar
      have hdiv_mem : p.2 / f ∈ aggLPSet ((inst.demand q).aggCutFamily inst.travelRange) p.1 :=
        mem_aggLPSet_iff.mpr ⟨div_nonneg h0 hf_pos.le, (div_le_one hf_pos).mpr hle,
          fun S hS ↦ (div_le_iff₀' hf_pos).mpr (hcuts S (Finset.mem_coe.mpr hS))⟩
      rw [FRLPInstance.aggV_def, aggVal_eq hf_nn hp_nn]
      calc p.2 = f * (p.2 / f) := (mul_div_cancel₀ p.2 hf_pos.ne').symm
        _ ≤ f * aggCap ((inst.demand q).aggCutFamily inst.travelRange) p.1 :=
          mul_le_mul_of_nonneg_left (le_aggCap_of_mem_aggLPSet hdiv_mem) hf_pos.le
  exact (convexHull_min hgen_sub hH_conv hpair_mem).2

/-- Combined single simple-path tightness: `tightV = aggV = disaggV` on `unitBox V`. -/
theorem FRLPInstance.tightV_eq_aggV_eq_disaggV_of_paths_singleton_isPath {V Q : Type*} [Finite V]
    (inst : FRLPInstance V Q) (q : Q)
    {r : inst.net.graph.Walk (inst.demand q).origin (inst.demand q).dest}
    (hq : (inst.demand q).paths = {r}) (hr : r.IsPath) {x : V → ℝ} (hx : x ∈ unitBox V) :
    inst.tightV q x = inst.aggV q x ∧ inst.aggV q x = inst.disaggV q x :=
  ⟨inst.tightV_eq_aggV_of_paths_singleton_isPath q hq hr hx,
    inst.aggV_eq_disaggV_of_paths_singleton q hq hx⟩

end ComparisonProposition

/-! ### Footnote 2 simple 3-cycle counterexample (`main.tex:1201`) -/

section Footnote2Counterexample

/-- Directed 3-cycle adjacency `0 → 1 → 2 → 0` on `Fin 3`. -/
def footnote2Adj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0)

/-- Directed 3-cycle network on `Fin 3` with uniform arc length `d / 2`. -/
noncomputable def footnote2Digraph (d : ℝ) (hd : 0 ≤ d) : DigraphNetwork (Fin 3) where
  digraph := ⟨footnote2Adj⟩
  arcLen := fun _ _ ↦ d / 2
  arcLen_nonneg := fun {_ _} ↦ by linarith

/-- The simple directed 3-cycle `0 → 1 → 2 → 0` in `footnote2Digraph d hd`. -/
def footnote2Cycle (d : ℝ) (hd : 0 ≤ d) :
    ArrowWalk (footnote2Digraph d hd).digraph.AdjHom 0 0 :=
  (((ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩).cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).cons
    ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- `footnote2Cycle d hd` is a simple directed cycle (`ArrowWalk.IsCycle`). -/
theorem footnote2Cycle_isCycle (d : ℝ) (hd : 0 ≤ d) : (footnote2Cycle d hd).IsCycle := by
  rw [ArrowWalk.isCycle_def]
  change 0 < 3 ∧ ([1, 2, 0] : List (Fin 3)).Nodup
  exact ⟨by decide, by decide⟩

/-- Single-demand cyclic FRLP demand on the simple 3-cycle `0 → 1 → 2 → 0`. -/
noncomputable def footnote2Demand (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    CyclicDemand (footnote2Digraph d hd) where
  origin := 0
  dest := 1
  flow := flow
  flow_nonneg := hflow
  cycles := {footnote2Cycle d hd}
  cycles_nonempty := Finset.singleton_nonempty _
  dest_mem_cycles := fun c hc ↦ by
    rcases Finset.mem_singleton.mp hc with rfl
    change (1 : Fin 3) ∈ ([0, 1, 2, 0] : List (Fin 3)); decide

/-- Complete `CyclicFRLPInstance` witnessing that single simple-cycle demands can have
`tightV < aggV`. -/
noncomputable def footnote2Instance (d : ℝ) (hd : 0 ≤ d) (flow : ℝ) (hflow : 0 ≤ flow) :
    CyclicFRLPInstance (Fin 3) Unit where
  dnet := footnote2Digraph d hd
  travelRange := d
  travelRange_nonneg := hd
  demand := fun _ ↦ footnote2Demand d hd flow hflow
  lpFeasible := unitBox (Fin 3)
  lpFeasible_polytope := isPolytope_unitBox (Fin 3)
  lpFeasible_subset_unitBox := Set.Subset.rfl

private lemma footnote2_cyclicVert (d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    cyclicVert (footnote2Cycle d hd) n =
      if n % 3 = 0 then (0 : Fin 3) else if n % 3 = 1 then 1 else 2 := by
  have hlen : (footnote2Cycle d hd).length = 3 := rfl
  have hverts : (footnote2Cycle d hd).vertices = [0, 1, 2, 0] := rfl
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with hm | hm | hm <;> simp [cyclicVert_def, hlen, hverts, hm]

private lemma footnote2_cyclicSegLen (d : ℝ) (hd : 0 ≤ d) (a b : ℕ) :
    cyclicSegLen (footnote2Digraph d hd) (footnote2Cycle d hd) a b = (b - a : ℕ) * (d / 2) := by
  have hlen : (footnote2Cycle d hd).length = 3 := rfl
  rw [cyclicSegLen_def]
  have hstep : ∀ r ∈ Finset.Ico a b,
      cyclicStepLen (footnote2Digraph d hd) (footnote2Cycle d hd) r = d / 2 := fun r _ ↦ by
    rw [cyclicStepLen_def]; split_ifs with hpos
    · rfl
    · exact absurd (by rw [hlen]; omega) hpos
  rw [Finset.sum_congr rfl hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

private lemma footnote2_cycleCut_eq (d : ℝ) (hd : 0 < d) (i : Fin 3) :
    cycleCut (footnote2Digraph d hd.le) d (footnote2Cycle d hd.le)
        ⟨i.1, by change i.1 < 3; exact i.2⟩ =
      if i = 0 then ({0, 2} : Finset (Fin 3))
      else if i = 1 then ({0, 1} : Finset (Fin 3))
      else ({1, 2} : Finset (Fin 3)) := by
  have hlen : (footnote2Cycle d hd.le).length = 3 := rfl
  have hcond : ∀ m < 3,
      cyclicSegLen (footnote2Digraph d hd.le) (footnote2Cycle d hd.le)
        (3 + i.1 - m) (3 + i.1 + 1) ≤ d ↔ m ≤ 1 := fun m hm ↦ by
    rw [footnote2_cyclicSegLen, show 3 + i.1 + 1 - (3 + i.1 - m) = m + 1 by omega]
    rcases show m = 0 ∨ m = 1 ∨ m = 2 by omega with rfl | rfl | rfl
    · exact iff_of_true (by norm_num; linarith) (by decide)
    · exact iff_of_true (by norm_num; linarith) (by decide)
    · exact iff_of_false (by norm_num; linarith) (by decide)
  ext v; rw [mem_cycleCut_iff]
  have hiff : (∃ m < (footnote2Cycle d hd.le).length,
      cyclicSegLen (footnote2Digraph d hd.le) (footnote2Cycle d hd.le)
        ((footnote2Cycle d hd.le).length + i.1 - m)
        ((footnote2Cycle d hd.le).length + i.1 + 1) ≤ d ∧
      cyclicVert (footnote2Cycle d hd.le) ((footnote2Cycle d hd.le).length + i.1 - m) = v) ↔
      (cyclicVert (footnote2Cycle d hd.le) (3 + i.1) = v ∨
        cyclicVert (footnote2Cycle d hd.le) (3 + i.1 - 1) = v) := by
    simp only [hlen]
    constructor
    · rintro ⟨m, hm, hseg, rfl⟩
      have hle : m ≤ 1 := (hcond m hm).mp hseg; interval_cases m <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, (hcond 0 (by omega)).mpr (by omega), by simp⟩
      · exact ⟨1, by omega, (hcond 1 (by omega)).mpr (by omega), rfl⟩
  rw [hiff, footnote2_cyclicVert, footnote2_cyclicVert]
  fin_cases i <;> fin_cases v <;> decide

private lemma footnote2_aggCutFamily (d : ℝ) (hd : 0 < d) (flow : ℝ) (hflow : 0 ≤ flow) :
    (footnote2Demand d hd.le flow hflow).aggCutFamily d =
      ({({0, 2} : Finset (Fin 3)), {0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := by
  have hsing : (footnote2Demand d hd.le flow hflow).cycles = {footnote2Cycle d hd.le} := rfl
  rw [(footnote2Demand d hd.le flow hflow).aggCutFamily_singleton d hsing]
  change (footnote2Digraph d hd.le).cycleCutFamily d (footnote2Cycle d hd.le) = _
  ext S; rw [mem_cycleCutFamily_iff]
  have hlen : (footnote2Cycle d hd.le).length = 3 := rfl
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, i, rfl⟩)
    · rw [hlen] at h0; omega
    · have hi3 : i.1 < 3 := by have hi := i.2; omega
      have hcut := footnote2_cycleCut_eq d hd ⟨i.1, hi3⟩
      change cycleCut (footnote2Digraph d hd.le) d (footnote2Cycle d hd.le) ⟨i.1, hi3⟩ ∈ _
      rw [hcut]
      have hcases : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have h0' : (⟨i.1, hi3⟩ : Fin 3) = 0 := Fin.ext h0; rw [h0']; decide
      · have h1' : (⟨i.1, hi3⟩ : Fin 3) = 1 := Fin.ext h1; rw [h1']; decide
      · have h2' : (⟨i.1, hi3⟩ : Fin 3) = 2 := Fin.ext h2; rw [h2']; decide
  · intro hS
    refine Or.inr ⟨by rw [hlen]; omega, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl
    · exact ⟨⟨0, by rw [hlen]; omega⟩, by simpa using footnote2_cycleCut_eq d hd 0⟩
    · exact ⟨⟨1, by rw [hlen]; omega⟩, by simpa using footnote2_cycleCut_eq d hd 1⟩
    · exact ⟨⟨2, by rw [hlen]; omega⟩, by simpa using footnote2_cycleCut_eq d hd 2⟩

/-- On the simple 3-cycle instance with `0 < d` and `0 < flow`, at `x = (1/2, 1/2, 1/2)` we have
`aggV () x = flow` while `tightV () x = (3 / 4) * flow < aggV () x`, witnessing that single
simple-path tightness does not generalize to a single simple cycle in the cyclic FRLP. -/
theorem footnote2_tightV_lt_aggV {d flow : ℝ} (hd : 0 < d) (hflow : 0 < flow) :
    let cinst := footnote2Instance d hd.le flow hflow.le
    let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
    x ∈ unitBox (Fin 3) ∧
      cinst.aggV () x = flow ∧
      cinst.tightV () x = (3 / 4) * flow ∧
      cinst.tightV () x < cinst.aggV () x := by
  dsimp only
  let cinst := footnote2Instance d hd.le flow hflow.le
  let x : Fin 3 → ℝ := fun _ ↦ 1 / 2
  let triCuts : Finset (Finset (Fin 3)) := {{0, 2}, {0, 1}, {1, 2}}
  have hx : x ∈ unitBox (Fin 3) := mem_unitBox_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hflow_eq : (cinst.demand ()).flow = flow := rfl
  have hcuts : (cinst.demand ()).aggCutFamily cinst.travelRange = triCuts :=
    footnote2_aggCutFamily d hd flow hflow.le
  have hagg : cinst.aggV () x = flow := by
    rw [CyclicFRLPInstance.aggV_def, hcuts, hflow_eq,
      aggVal_eq hflow.le (fun S _ ↦ sum_nonneg_of_mem_unitBox hx S)]
    have hcap : aggCap triCuts x = 1 := by
      refine le_antisymm (aggCap_le_one _ x) (le_aggCap_of_mem_aggLPSet (mem_aggLPSet_iff.mpr
        ⟨zero_le_one, le_rfl, fun S hS ↦ ?_⟩))
      simp only [triCuts, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl <;> norm_num [x]
    rw [hcap, mul_one]
  have hbin_le : ∀ b : binaryCube (Fin 3),
      cinst.aggV () b.1 ≤ (flow / 2) * (b.1 0 + b.1 1 + b.1 2) := fun b ↦ by
    have hnn : ∀ S ∈ triCuts, 0 ≤ ∑ j ∈ S, b.1 j :=
      fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox _ b.2) S
    have hle_f : cinst.aggV () b.1 ≤ flow := by
      rw [CyclicFRLPInstance.aggV_def, hcuts, hflow_eq]; exact aggVal_le_flow hflow.le hnn
    have hval0 : ∀ S ∈ triCuts, ∑ j ∈ S, b.1 j = 0 → cinst.aggV () b.1 = 0 := fun S hS hsum0 ↦ by
      rw [CyclicFRLPInstance.aggV_def, hcuts, hflow_eq, aggVal_eq hflow.le hnn]
      rw [le_antisymm ((aggCap_le_sum hS).trans_eq hsum0) (aggCap_nonneg hnn), mul_zero]
    rcases mem_binaryCube_iff.mp b.2 0 with h0 | h0 <;>
      rcases mem_binaryCube_iff.mp b.2 1 with h1 | h1 <;>
      rcases mem_binaryCube_iff.mp b.2 2 with h2 | h2
    · rw [hval0 {0, 1} (by decide) (by simp [h0, h1]), h0, h1, h2]; linarith
    · rw [hval0 {0, 1} (by decide) (by simp [h0, h1]), h0, h1, h2]; linarith
    · rw [hval0 {0, 2} (by decide) (by simp [h0, h2]), h0, h1, h2]; linarith
    · rw [h0, h1, h2]; linarith
    · rw [hval0 {1, 2} (by decide) (by simp [h1, h2]), h0, h1, h2]; linarith
    · rw [h0, h1, h2]; linarith
    · rw [h0, h1, h2]; linarith
    · rw [h0, h1, h2]; linarith
  have htight_le : cinst.tightV () x ≤ (3 / 4) * flow := by
    obtain ⟨α, hnn, _, hcomb, hobj⟩ := tightV_attained_convexComb (cinst.aggV ()) hx
    rw [CyclicFRLPInstance.tightV_def, ← hobj]
    have hcoord : ∀ j : Fin 3, ∑ b : binaryCube (Fin 3), α b * b.1 j = 1 / 2 := fun j ↦ by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x] using congrFun hcomb j
    calc ∑ b : binaryCube (Fin 3), α b * cinst.aggV () b.1
        ≤ ∑ b : binaryCube (Fin 3), α b * ((flow / 2) * (b.1 0 + b.1 1 + b.1 2)) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hbin_le b) (hnn b)
      _ = (flow / 2) * ((∑ b : binaryCube (Fin 3), α b * b.1 0) +
            (∑ b : binaryCube (Fin 3), α b * b.1 1) +
            (∑ b : binaryCube (Fin 3), α b * b.1 2)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ = (3 / 4) * flow := by rw [hcoord 0, hcoord 1, hcoord 2]; ring
  have htight_ge : (3 / 4) * flow ≤ cinst.tightV () x := by
    let pts : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1]]
    have hpts_bin : ∀ k : Fin 4, pts k ∈ binaryCube (Fin 3) := fun k ↦
      mem_binaryCube_iff.mpr fun j ↦ by fin_cases k <;> fin_cases j <;> simp [pts]
    have hagg0 : cinst.aggV () (pts 0) = 0 := by
      have hnn : ∀ S ∈ triCuts, 0 ≤ ∑ j ∈ S, pts 0 j :=
        fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox _ (hpts_bin 0)) S
      rw [CyclicFRLPInstance.aggV_def, hcuts, hflow_eq, aggVal_eq hflow.le hnn]
      have h0 : ∑ j ∈ ({0, 1} : Finset (Fin 3)), pts 0 j = 0 := by simp [pts]
      have h01_mem : ({0, 1} : Finset (Fin 3)) ∈ triCuts := by decide
      rw [le_antisymm ((aggCap_le_sum h01_mem).trans_eq h0) (aggCap_nonneg hnn), mul_zero]
    have hagg_pos : ∀ k : Fin 4, k ≠ 0 → cinst.aggV () (pts k) = flow := fun k hk ↦ by
      have hnn : ∀ S ∈ triCuts, 0 ≤ ∑ j ∈ S, pts k j :=
        fun S _ ↦ sum_nonneg_of_mem_unitBox (binaryCube_subset_unitBox _ (hpts_bin k)) S
      rw [CyclicFRLPInstance.aggV_def, hcuts, hflow_eq, aggVal_eq hflow.le hnn]
      have hcap1 : aggCap triCuts (pts k) = 1 := by
        refine le_antisymm (aggCap_le_one _ _) (le_aggCap_of_mem_aggLPSet
          (mem_aggLPSet_iff.mpr ⟨zero_le_one, le_rfl, fun S hS ↦ ?_⟩))
        simp only [triCuts, Finset.mem_insert, Finset.mem_singleton] at hS
        fin_cases k
        · exact absurd rfl hk
        · rcases hS with rfl | rfl | rfl <;> norm_num [pts]
        · rcases hS with rfl | rfl | rfl <;> norm_num [pts]
        · rcases hS with rfl | rfl | rfl <;> norm_num [pts]
      rw [hcap1, mul_one]
    rw [CyclicFRLPInstance.tightV_def, arxiv_2409_04554.tightV_def]
    refine le_csInf ⟨cinst.aggV () x, cinst.aggV (), cinst.aggV_mem_KSet (), rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hv_conc, hv_bin⟩ := mem_KSet_iff.mp hv
    have hsum_w : ∑ _ : Fin 4, (1 / 4 : ℝ) = 1 := by norm_num [Fin.sum_univ_four]
    have hcomb4 : ∑ k : Fin 4, (1 / 4 : ℝ) • pts k = x := by
      ext j; fin_cases j <;> norm_num [Fin.sum_univ_four, pts, x]
    have hjensen := hv_conc.le_map_sum (t := Finset.univ) (w := fun _ : Fin 4 ↦ (1 / 4 : ℝ))
      (p := pts) (fun _ _ ↦ by norm_num) hsum_w
      (fun k _ ↦ binaryCube_subset_unitBox _ (hpts_bin k))
    rw [hcomb4] at hjensen
    have hval4 : ∑ k : Fin 4, (1 / 4 : ℝ) • v (pts k) = (3 / 4) * flow := by
      rw [Fin.sum_univ_four]
      simp only [smul_eq_mul, hv_bin _ (hpts_bin 0), hv_bin _ (hpts_bin 1),
        hv_bin _ (hpts_bin 2), hv_bin _ (hpts_bin 3), hagg0, hagg_pos 1 (by decide),
        hagg_pos 2 (by decide), hagg_pos 3 (by decide)]
      ring
    linarith
  exact ⟨hx, hagg, le_antisymm htight_le htight_ge, by linarith⟩

end Footnote2Counterexample

end Papers.arxiv_2409_04554
