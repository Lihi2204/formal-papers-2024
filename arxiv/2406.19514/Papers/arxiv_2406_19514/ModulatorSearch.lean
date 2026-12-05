module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Casteigts, Nils Morawietz, Petra
   Wolf, "Distance to Transitivity: New Parameters for Taming Reachability in Temporal Graphs",
   arXiv:2406.19514, https://arxiv.org/abs/2406.19514. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2406_19514.Defs

import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen

/-!
# Minimum Transitivity Modulator Search (`arXiv:2406.19514`, §3.1, Proposition `\ref{compute tvd}`)

Under standard Lean axioms, this module formalizes the polynomial-time reachability-arc list
construction and Proposition `\label{compute tvd}` (`Main-Transitivity.tex:477`) of Casteigts,
Morawietz, and Wolf (`arXiv:2406.19514`):

* `dirReachArcs`: explicit reachability-digraph arc list computable in polynomial time.
* `computeDirMinModulator` and `computeMinModulator`: iterative-deepening 3-way branching
  algorithms on native multi-tape Turing machines computing a minimum-size transitivity modulator
  $S \subseteq V(\mathcal{G})$ of size $\delta_{\mathrm{vd}}$ in time
  $3^{\delta_{\mathrm{vd}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$.
-/

public section

namespace Papers.arxiv_2406_19514

open PaperLib
open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime
open scoped List

/-! ### Polynomial-Time Reachability Arc Lists and Bad-Triple Detection -/

/-- Cartesian square `V × V` as a framed list. -/
def allPairs (V : List ℕ) : List (ℕ × ℕ) :=
  V.flatMap fun u ↦ V.map fun v ↦ (u, v)

@[simp]
theorem mem_allPairs {V : List ℕ} {p : ℕ × ℕ} :
    p ∈ allPairs V ↔ p.1 ∈ V ∧ p.2 ∈ V := by
  rcases p with ⟨u, v⟩
  simp [allPairs]

@[scoped fun_prop]
theorem computableInPolyTime_allPairs :
    ComputableInPolyTime allPairs (encList encNat) (encList (encPair encNat encNat)) := by
  unfold allPairs
  apply flatMapWithInput id'
  apply mapWithInput (fst (encList encNat) encNat)
  exact ((snd (encList encNat) encNat).comp (fst (encPair (encList encNat) encNat) encNat)).prod
    (snd (encPair (encList encNat) encNat) encNat)

/-- Cartesian cube `(V × V) × V` as a framed list. -/
def allTriples (V : List ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (allPairs V).flatMap fun uv ↦ V.map fun w ↦ (uv, w)

@[simp]
theorem mem_allTriples {V : List ℕ} {t : (ℕ × ℕ) × ℕ} :
    t ∈ allTriples V ↔ t.1.1 ∈ V ∧ t.1.2 ∈ V ∧ t.2 ∈ V := by
  rcases t with ⟨⟨u, v⟩, w⟩
  simp [allTriples, and_assoc]

@[scoped fun_prop]
theorem computableInPolyTime_allTriples :
    ComputableInPolyTime allTriples (encList encNat)
      (encList (encPair (encPair encNat encNat) encNat)) := by
  unfold allTriples
  apply flatMapWithInput computableInPolyTime_allPairs
  apply mapWithInput (fst (encList encNat) (encPair encNat encNat))
  exact ((snd (encList encNat) (encPair encNat encNat)).comp
    (fst (encPair (encList encNat) (encPair encNat encNat)) encNat)).prod
    (snd (encPair (encList encNat) (encPair encNat encNat)) encNat)

/-- Explicit arc list of the reachability digraph `𝒢.toDirTemporalGraph.reachabilityDigraph strict`
over `𝒢.distinctVerts`. -/
def dirReachArcs (strict : Bool) (𝒢 : TemporalGraphData) : List (ℕ × ℕ) :=
  (allPairs 𝒢.distinctVerts).filter fun p ↦ dirReachBool strict 𝒢 p.1 p.2

theorem mem_dirReachArcs_iff (strict : Bool) (𝒢 : TemporalGraphData) {u v : ℕ} :
    (u, v) ∈ dirReachArcs strict 𝒢 ↔
      ∃ (hu : u ∈ 𝒢.vertices) (hv : v ∈ 𝒢.vertices),
        (𝒢.toDirTemporalGraph.reachabilityDigraph strict).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [dirReachArcs, List.mem_filter, mem_allPairs, TemporalGraphData.mem_distinctVerts]
  constructor
  · rintro ⟨⟨hu, hv⟩, hreach⟩
    exact ⟨hu, hv, (dirReachBool_eq_true_iff strict 𝒢 hu hv).mp hreach⟩
  · rintro ⟨hu, hv, hadj⟩
    exact ⟨⟨hu, hv⟩, (dirReachBool_eq_true_iff strict 𝒢 hu hv).mpr hadj⟩

@[scoped fun_prop]
theorem computableInPolyTime_dirReachArcs (strict : Bool) :
    ComputableInPolyTime (dirReachArcs strict) encTemporalGraphData
      (encList (encPair encNat encNat)) := by
  unfold dirReachArcs
  apply filterWithInput
    (computableInPolyTime_allPairs.comp TemporalGraphData.computableInPolyTime_distinctVerts)
  let encP := encPair encTemporalGraphData (encPair encNat encNat)
  have hg : ComputableInPolyTime (fun q : TemporalGraphData × (ℕ × ℕ) ↦ ((q.1, q.2.1), q.2.2))
      encP (encPair (encPair encTemporalGraphData encNat) encNat) :=
    ((fst encTemporalGraphData (encPair encNat encNat)).prod
      ((fst encNat encNat).comp (snd encTemporalGraphData (encPair encNat encNat)))).prod
      ((snd encNat encNat).comp (snd encTemporalGraphData (encPair encNat encNat)))
  exact (computableInPolyTime_dirReachBool strict).comp hg

/-- Boolean test whether `t = ((u, v), w)` witnesses non-transitivity of `(V, A)` outside `S`. -/
def isBadModTriple (A : List (ℕ × ℕ)) (S : List ℕ) (t : (ℕ × ℕ) × ℕ) : Bool :=
  (!decide (t.1.1 ∈ S)) && (!decide (t.1.2 ∈ S)) && (!decide (t.2 ∈ S)) &&
    decide ((t.1.1, t.1.2) ∈ A) && decide ((t.1.2, t.2) ∈ A) && (!decide ((t.1.1, t.2) ∈ A))

theorem isBadModTriple_eq_true_iff {A : List (ℕ × ℕ)} {S : List ℕ} {t : (ℕ × ℕ) × ℕ} :
    isBadModTriple A S t = true ↔
      t.1.1 ∉ S ∧ t.1.2 ∉ S ∧ t.2 ∉ S ∧
        (t.1.1, t.1.2) ∈ A ∧ (t.1.2, t.2) ∈ A ∧ (t.1.1, t.2) ∉ A := by
  simp [isBadModTriple, and_assoc]

@[local fun_prop]
private theorem computableInPolyTime_isBadModTriple :
    ComputableInPolyTime
      (fun p : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦ isBadModTriple p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encNat encNat)) (encList encNat))
        (encPair (encPair encNat encNat) encNat))
      encBool := by
  unfold isBadModTriple
  fun_prop

/-- First bad triple `((u, v), w)` in `V × V × V` outside `S`, or `none` if `(V \ S, A)` is
transitive. -/
def findBadModTriple (V : List ℕ) (A : List (ℕ × ℕ)) (S : List ℕ) : Option ((ℕ × ℕ) × ℕ) :=
  (allTriples V).find? (isBadModTriple A S)

theorem computableInPolyTime_findBadModTriple :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ ↦ findBadModTriple p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat))) (encList encNat))
      (encOption (encPair (encPair encNat encNat) encNat)) := by
  unfold findBadModTriple
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encIn := encPair encVA (encList encNat)
  let encT := encPair (encPair encNat encNat) encNat
  apply findWithInput
    (computableInPolyTime_allTriples.comp ((fst (encList encNat) encA).comp (fst encVA _)))
  have harg : ComputableInPolyTime
      (fun q : ((List ℕ × List (ℕ × ℕ)) × List ℕ) × ((ℕ × ℕ) × ℕ) ↦
        ((q.1.1.2, q.1.2), q.2))
      (encPair encIn encT)
      (encPair (encPair encA (encList encNat)) encT) := by
    fun_prop
  exact computableInPolyTime_isBadModTriple.comp harg

theorem findBadModTriple_eq_none_iff (strict : Bool) (𝒢 : TemporalGraphData) (S : List ℕ) :
    findBadModTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) S = none ↔
      Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ S} := by
  rw [findBadModTriple, List.find?_eq_none, Digraph.isTransitivityModulator_iff]
  simp only [mem_allTriples, TemporalGraphData.mem_distinctVerts, isBadModTriple_eq_true_iff,
    Set.mem_ofPred_eq]
  constructor
  · intro h u v w hu hv hw huv hvw
    by_contra huw
    apply h ((u.1, v.1), w.1) ⟨u.2, v.2, w.2⟩
    exact ⟨hu, hv, hw, (mem_dirReachArcs_iff strict 𝒢).mpr ⟨u.2, v.2, huv⟩,
      (mem_dirReachArcs_iff strict 𝒢).mpr ⟨v.2, w.2, hvw⟩,
      fun hmem ↦ huw ((mem_dirReachArcs_iff strict 𝒢).mp hmem).2.2⟩
  · rintro h ⟨⟨u, v⟩, w⟩ ⟨hu, hv, hw⟩ ⟨huS, hvS, hwS, huv, hvw, hnuw⟩
    have huv' := ((mem_dirReachArcs_iff strict 𝒢).mp huv).2.2
    have hvw' := ((mem_dirReachArcs_iff strict 𝒢).mp hvw).2.2
    have huw' := h (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) huS hvS hwS huv' hvw'
    exact hnuw ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨hu, hw, huw'⟩)

private theorem findBadModTriple_some_hits_modulator {strict : Bool} {𝒢 : TemporalGraphData}
    {S : List ℕ} {t : (ℕ × ℕ) × ℕ}
    (hfind : findBadModTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) S = some t)
    {T : Finset {v // v ∈ 𝒢.vertices}}
    (hT : Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      (T : Set {v // v ∈ 𝒢.vertices})) :
    t.1.1 ∉ S ∧ t.1.2 ∉ S ∧ t.2 ∉ S ∧
      t.1.1 ∈ 𝒢.distinctVerts ∧ t.1.2 ∈ 𝒢.distinctVerts ∧ t.2 ∈ 𝒢.distinctVerts ∧
      (t.1.1 ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩ ∨
        t.1.2 ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩ ∨
        t.2 ∈ T.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  rw [mem_allTriples] at hmem
  rw [isBadModTriple_eq_true_iff] at hpred
  rcases hmem with ⟨huD, hvD, hwD⟩
  rcases hpred with ⟨huS, hvS, hwS, huvA, hvwA, hnuwA⟩
  have huV := TemporalGraphData.mem_distinctVerts.mp huD
  have hvV := TemporalGraphData.mem_distinctVerts.mp hvD
  have hwV := TemporalGraphData.mem_distinctVerts.mp hwD
  refine ⟨huS, hvS, hwS, huD, hvD, hwD, ?_⟩
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨huT, hvT, hwT⟩
  have huT' : (⟨t.1.1, huV⟩ : {v // v ∈ 𝒢.vertices}) ∉ (T : Set _) := fun h ↦
    huT (Finset.mem_map.mpr ⟨⟨t.1.1, huV⟩, h, rfl⟩)
  have hvT' : (⟨t.1.2, hvV⟩ : {v // v ∈ 𝒢.vertices}) ∉ (T : Set _) := fun h ↦
    hvT (Finset.mem_map.mpr ⟨⟨t.1.2, hvV⟩, h, rfl⟩)
  have hwT' : (⟨t.2, hwV⟩ : {v // v ∈ 𝒢.vertices}) ∉ (T : Set _) := fun h ↦
    hwT (Finset.mem_map.mpr ⟨⟨t.2, hwV⟩, h, rfl⟩)
  have huv := ((mem_dirReachArcs_iff strict 𝒢).mp huvA).2.2
  have hvw := ((mem_dirReachArcs_iff strict 𝒢).mp hvwA).2.2
  have huw := (Digraph.isTransitivityModulator_iff _ _).mp hT huT' hvT' hwT' huv hvw
  exact hnuwA ((mem_dirReachArcs_iff strict 𝒢).mpr ⟨huV, hwV, huw⟩)

/-! ### Bounded-Depth Ternary Branching and Iterative Deepening -/

/-- Pick one of the three vertices of `t = ((u, v), w)` according to ternary digit `r = c % 3`. -/
def pickFromTriple (t : (ℕ × ℕ) × ℕ) (r : ℕ) : ℕ :=
  if decide (r = 0) then t.1.1 else if decide (r = 1) then t.1.2 else t.2

/-- One bounded-depth ternary branching step for transitivity-modulator search. -/
def modBranchStep (va : List ℕ × List (ℕ × ℕ)) (sc : List ℕ × ℕ) : List ℕ × ℕ :=
  (findBadModTriple va.1 va.2 sc.1).elim (sc.1, sc.2 / 3) fun t ↦
    let pick := pickFromTriple t (sc.2 % 3)
    (va.1.filter fun z ↦ decide (z ∈ sc.1) || decide (z = pick), sc.2 / 3)

private theorem computableInPolyTime_modBranchStep :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) ↦ modBranchStep p.1 p.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair (encList encNat) encNat))
      (encPair (encList encNat) encNat) := by
  unfold modBranchStep
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encSC := encPair (encList encNat) encNat
  let encIn := encPair encVA encSC
  let encT := encPair (encPair encNat encNat) encNat
  have hsc_c : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) ↦ p.2.2)
      encIn encNat := (snd (encList encNat) encNat).comp (snd encVA encSC)
  have hsc_s : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) ↦ p.2.1)
      encIn (encList encNat) := (fst (encList encNat) encNat).comp (snd encVA encSC)
  have hdiv : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) ↦ p.2.2 / 3) encIn encNat :=
    binary_div.comp (hsc_c.prod (const 3))
  have hfind : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ) ↦ findBadModTriple p.1.1 p.1.2 p.2.1)
      encIn (encOption encT) :=
    computableInPolyTime_findBadModTriple.comp ((fst encVA encSC).prod hsc_s)
  apply optionElimWithInput hfind (hsc_s.prod hdiv)
  have hmod : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦ q.1.2.2 % 3)
      (encPair encIn encT) encNat :=
    binary_mod.comp ((hsc_c.comp (fst encIn encT)).prod (const 3))
  have hpick : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦
        pickFromTriple q.2 (q.1.2.2 % 3))
      (encPair encIn encT) encNat := by
    unfold pickFromTriple
    exact (decide_eq' hmod (const 0)).ite (by fun_prop)
      ((decide_eq' hmod (const 1)).ite (by fun_prop) (by fun_prop))
  have hva_v : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦ q.1.1.1)
      (encPair encIn encT) (encList encNat) :=
    ((fst (encList encNat) encA).comp (fst encVA encSC)).comp (fst encIn encT)
  have hfilt : ComputableInPolyTime
      (fun q : (((List ℕ × List (ℕ × ℕ)) × (List ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) ↦
        q.1.1.1.filter fun z ↦
          decide (z ∈ q.1.2.1) || decide (z = pickFromTriple q.2 (q.1.2.2 % 3)))
      (encPair encIn encT) (encList encNat) := by
    apply filterWithInput hva_v
    exact bool_or'
      (decide_mem ((hsc_s.comp (fst encIn encT)).comp (fst (encPair encIn encT) encNat))
        (snd (encPair encIn encT) encNat))
      (decide_eq' (snd (encPair encIn encT) encNat) (hpick.comp (fst (encPair encIn encT) encNat)))
  exact hfilt.prod (hdiv.comp (fst encIn encT))

/-- Run `m` steps of ternary branching from `([], code)`. -/
def evalModBranchPair (V : List ℕ) (A : List (ℕ × ℕ)) (m : ℕ) (code : ℕ) : List ℕ × ℕ :=
  (modBranchStep (V, A))^[m] ([], code)

private theorem iterate_modBranchStep_sublist (V : List ℕ) (A : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (S : List ℕ) (c : ℕ), S <+ V →
      ((modBranchStep (V, A))^[i] (S, c)).1 <+ V ∧
        ((modBranchStep (V, A))^[i] (S, c)).2 ≤ c := by
  intro i
  induction i with
  | zero => intro S c hsub; exact ⟨hsub, le_rfl⟩
  | succ i ih =>
    intro S c hsub
    rw [Function.iterate_succ_apply]
    have hstep : (modBranchStep (V, A) (S, c)).1 <+ V ∧ (modBranchStep (V, A) (S, c)).2 ≤ c := by
      unfold modBranchStep
      cases findBadModTriple V A S with
      | none => exact ⟨hsub, Nat.div_le_self c 3⟩
      | some _ => exact ⟨List.filter_sublist, Nat.div_le_self c 3⟩
    obtain ⟨h1, h2⟩ := ih _ _ hstep.1
    exact ⟨h1, h2.trans hstep.2⟩

private theorem iterate_modBranchStep_length_le {V : List ℕ} (hnd : V.Nodup) (A : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (S : List ℕ) (c : ℕ), S <+ V →
      ((modBranchStep (V, A))^[i] (S, c)).1.length ≤ S.length + i := by
  intro i
  induction i with
  | zero => intro S _ _; simp
  | succ i ih =>
    intro S c hsub
    rw [Function.iterate_succ_apply]
    have hstep : (modBranchStep (V, A) (S, c)).1 <+ V ∧
        (modBranchStep (V, A) (S, c)).1.length ≤ S.length + 1 := by
      unfold modBranchStep
      cases findBadModTriple V A S with
      | none => exact ⟨hsub, Nat.le_succ _⟩
      | some t =>
        dsimp only [Option.elim]
        refine ⟨List.filter_sublist, ?_⟩
        set pick := pickFromTriple t (c % 3)
        let L := V.filter fun z ↦ decide (z ∈ S) || decide (z = pick)
        have hLnd : L.Nodup := hnd.sublist List.filter_sublist
        have hSnd : S.Nodup := hsub.nodup hnd
        rw [← List.toFinset_card_of_nodup hLnd, ← List.toFinset_card_of_nodup hSnd]
        have hsub_fin : L.toFinset ⊆ insert pick S.toFinset := by
          intro z hz
          simp only [L, List.mem_toFinset, List.mem_filter, Bool.or_eq_true,
            decide_eq_true_eq, Finset.mem_insert] at hz ⊢
          exact hz.2.symm
        exact (Finset.card_le_card hsub_fin).trans (Finset.card_insert_le _ _)
    have hrec := ih (modBranchStep (V, A) (S, c)).1 (modBranchStep (V, A) (S, c)).2 hstep.1
    rw [Prod.mk.eta] at hrec
    have hbound := hstep.2
    omega

private theorem computableInPolyTime_evalModBranchPair :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ evalModBranchPair p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat))
      (encPair (encList encNat) encNat) := by
  change ComputableInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (modBranchStep p.1)^[p.2.1] ([], p.2.2))
    (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encPair encUnary encNat))
    (encPair (encList encNat) encNat)
  refine iterateWith
    (fst (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encUnary encNat))
    ((fst encUnary encNat).comp
      (snd (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encUnary encNat)))
    ((const []).prod ((snd encUnary encNat).comp
      (snd (encPair (encList encNat) (encList (encPair encNat encNat))) (encPair encUnary encNat))))
    computableInPolyTime_modBranchStep
    (bound := fun p ↦
      3 * (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat) p).length + 4)
    (((PolyBounded.const 3).mul .self).add (.const 4)) ?_
  intro p i _
  obtain ⟨hsub, hle⟩ := iterate_modBranchStep_sublist p.1.1 p.1.2 i [] p.2.2 (List.nil_sublist _)
  set st := (modBranchStep p.1)^[i] ([], p.2.2)
  have h1 : (encList encNat st.1).length ≤ (encList encNat p.1.1).length :=
    length_encList_sublist encNat hsub
  have h2 : (encNat st.2).length ≤ (encNat p.2.2).length :=
    length_encNat_mono hle
  have hpair : (encPair (encList encNat) encNat (st.1, st.2)).length ≤
      3 * (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat) p).length + 4 := by
    enc_len
  simpa only [Prod.mk.eta] using hpair

/-- Evaluate depth-`m` ternary branch `code`: returns `some S` if `(V \ S, A)` is transitive, else
`none`. -/
def evalModBranch (V : List ℕ) (A : List (ℕ × ℕ)) (m : ℕ) (code : ℕ) : Option (List ℕ) :=
  let S := (evalModBranchPair V A m code).1
  if (findBadModTriple V A S).isSome then none else some S

private theorem computableInPolyTime_evalModBranch :
    ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ evalModBranch p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
        (encPair encUnary encNat))
      (encOption (encList encNat)) := by
  unfold evalModBranch
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encMC := encPair encUnary encNat
  let encIn := encPair encVA encMC
  have hS : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦ (evalModBranchPair p.1.1 p.1.2 p.2.1 p.2.2).1)
      encIn (encList encNat) :=
    (fst (encList encNat) encNat).comp computableInPolyTime_evalModBranchPair
  have hbad : ComputableInPolyTime
      (fun p : (List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        findBadModTriple p.1.1 p.1.2 (evalModBranchPair p.1.1 p.1.2 p.2.1 p.2.2).1)
      encIn (encOption (encPair (encPair encNat encNat) encNat)) :=
    computableInPolyTime_findBadModTriple.comp ((fst encVA encMC).prod hS)
  exact (optionIsSome hbad).ite (const none) ((optionSome (encList encNat)).comp hS)

private theorem evalModBranch_eq_some_props {strict : Bool} {𝒢 : TemporalGraphData}
    {m code : ℕ} {S : List ℕ}
    (heval : evalModBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) m code = some S) :
    S <+ 𝒢.distinctVerts ∧ S.length ≤ m ∧
      Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ S} := by
  unfold evalModBranch at heval
  set S₀ := (evalModBranchPair 𝒢.distinctVerts (dirReachArcs strict 𝒢) m code).1
  cases hbad : findBadModTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢) S₀ with
  | some _ => simp [S₀, hbad] at heval
  | none =>
    simp only [S₀, hbad, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.some.injEq] at heval
    subst heval
    have hsub := (iterate_modBranchStep_sublist 𝒢.distinctVerts (dirReachArcs strict 𝒢) m [] code
      (List.nil_sublist _)).1
    have hlen := iterate_modBranchStep_length_le 𝒢.nodup_distinctVerts (dirReachArcs strict 𝒢) m
      [] code (List.nil_sublist _)
    exact ⟨hsub, by simpa [evalModBranchPair] using hlen,
      (findBadModTriple_eq_none_iff strict 𝒢 S₀).mp hbad⟩

private theorem iterate_modBranchStep_of_none {V : List ℕ} {A : List (ℕ × ℕ)} {S : List ℕ}
    (hnone : findBadModTriple V A S = none) :
    ∀ k c, ((modBranchStep (V, A))^[k] (S, c)).1 = S := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro c
    rw [Function.iterate_succ_apply]
    have hstep : modBranchStep (V, A) (S, c) = (S, c / 3) := by simp [modBranchStep, hnone]
    rw [hstep]
    exact ih (c / 3)

private theorem exists_code_modBranchStep {strict : Bool} {𝒢 : TemporalGraphData}
    {T : Finset {v // v ∈ 𝒢.vertices}}
    (hT : Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      (T : Set {v // v ∈ 𝒢.vertices})) :
    ∀ (k : ℕ) (S : List ℕ), S <+ 𝒢.distinctVerts →
      S.toFinset ⊆ T.map ⟨Subtype.val, Subtype.val_injective⟩ →
      T.card ≤ S.toFinset.card + k →
      ∃ code < 3 ^ k,
        findBadModTriple 𝒢.distinctVerts (dirReachArcs strict 𝒢)
          ((modBranchStep (𝒢.distinctVerts, dirReachArcs strict 𝒢))^[k] (S, code)).1 = none := by
  set V := 𝒢.distinctVerts
  set A := dirReachArcs strict 𝒢
  set T_val := T.map ⟨Subtype.val, Subtype.val_injective⟩
  intro k
  induction k with
  | zero =>
    intro S _ hST hcard
    have heq : S.toFinset = T_val :=
      Finset.eq_of_subset_of_card_le hST (by simpa [T_val] using hcard)
    have hmodS : Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ S} := by
      have hset : {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ S} = (T : Set _) := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_coe]
        rw [← List.mem_toFinset, heq]
        simp [T_val]
      rwa [hset]
    exact ⟨0, by simp, (findBadModTriple_eq_none_iff strict 𝒢 S).mpr hmodS⟩
  | succ k ih =>
    intro S hsub hST hcard
    cases hbad : findBadModTriple V A S with
    | none =>
      refine ⟨0, Nat.pow_pos (by norm_num), ?_⟩
      rw [iterate_modBranchStep_of_none hbad (k + 1) 0]
      exact hbad
    | some t =>
      obtain ⟨huS, hvS, hwS, huV, hvV, hwV, hhit⟩ := findBadModTriple_some_hits_modulator hbad hT
      have hchoice : ∃ r < 3, pickFromTriple t r ∈ V ∧ pickFromTriple t r ∉ S ∧
          pickFromTriple t r ∈ T_val := by
        rcases hhit with h1 | h2 | h3
        · exact ⟨0, by omega, huV, huS, h1⟩
        · exact ⟨1, by omega, hvV, hvS, h2⟩
        · exact ⟨2, by omega, hwV, hwS, h3⟩
      obtain ⟨r, _, hpV, hpS, hpT⟩ := hchoice
      set p := pickFromTriple t r
      let S' := V.filter fun z ↦ decide (z ∈ S) || decide (z = p)
      have hS'sub : S' <+ V := List.filter_sublist
      have hS'_fin : S'.toFinset = insert p S.toFinset := by
        ext z
        simp only [S', List.mem_toFinset, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
          Finset.mem_insert]
        constructor
        · rintro ⟨_, h⟩; exact h.symm
        · rintro (rfl | hzS)
          · exact ⟨hpV, Or.inr rfl⟩
          · exact ⟨hsub.subset hzS, Or.inl hzS⟩
      have hS'T : S'.toFinset ⊆ T_val := by
        rw [hS'_fin]
        exact Finset.insert_subset_iff.mpr ⟨hpT, hST⟩
      have hS'_card : S'.toFinset.card = S.toFinset.card + 1 := by
        rw [hS'_fin, Finset.card_insert_of_notMem (by simpa using hpS)]
      obtain ⟨code', hcode', hdone⟩ := ih S' hS'sub hS'T (by omega)
      refine ⟨3 * code' + r, by rw [Nat.pow_succ']; omega, ?_⟩
      rw [Function.iterate_succ_apply]
      have hstep : modBranchStep (V, A) (S, 3 * code' + r) = (S', code') := by
        have hmod_eq : (3 * code' + r) % 3 = r := by omega
        have hdiv_eq : (3 * code' + r) / 3 = code' := by omega
        simp [modBranchStep, hbad, hmod_eq, hdiv_eq, S', p]
      rw [hstep]
      exact hdone

private theorem exists_evalModBranch_isSome (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ code < 3 ^ 𝒢.dirTvd strict,
      (evalModBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) (𝒢.dirTvd strict) code).isSome =
        true := by
  obtain ⟨T, hTcard, hTmod⟩ :=
    Digraph.exists_finset_isTransitivityModulator_card_eq
      (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
  obtain ⟨code, hcode, hnone⟩ :=
    exists_code_modBranchStep hTmod (𝒢.dirTvd strict) [] (List.nil_sublist _) (by simp)
      (by simp [hTcard, TemporalGraphData.dirTvd_eq])
  refine ⟨code, hcode, ?_⟩
  unfold evalModBranch evalModBranchPair
  simp [hnone]

theorem dirTvd_le_length_distinctVerts (strict : Bool) (𝒢 : TemporalGraphData) :
    𝒢.dirTvd strict ≤ 𝒢.distinctVerts.length := by
  classical
  have huniv : Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
      ((Finset.univ : Finset {v // v ∈ 𝒢.vertices}) : Set _) := by
    simp
  have hle := Digraph.transitivityVertexDeletionDist_le_card huniv
  have hcard : (Finset.univ : Finset {v // v ∈ 𝒢.vertices}).card = 𝒢.distinctVerts.length := by
    rw [TemporalGraphData.length_distinctVerts, Finset.card_univ, Fintype.card_of_subtype
      𝒢.vertices.toFinset (fun _ ↦ List.mem_toFinset)]
  exact hle.trans_eq hcard

/-- State tuple `((verts, arcs), (depth, code)), (result, done)` of iterative-deepening modulator
search, with `depth` encoded in unary and `code` encoded in binary. -/
private abbrev ModSearchTuple : Type :=
  ((List ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) × (List ℕ × Bool)

private abbrev encModSearchTuple : ModSearchTuple ↪ List Bool :=
  encPair
    (encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
      (encPair encUnary encNat))
    (encPair (encList encNat) encBool)

/-- Initial state of iterative-deepening modulator search at `(depth = 0, code = 0)`. -/
private def modSearchInit (strict : Bool) (𝒢 : TemporalGraphData) : Option ModSearchTuple :=
  let opt := evalModBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) 0 0
  some (((𝒢.distinctVerts, dirReachArcs strict 𝒢), (0, 0)),
    (opt.getD 𝒢.distinctVerts, opt.isSome))

/-- Single step of iterative-deepening modulator search. -/
private def modSearchStep (stOpt : Option ModSearchTuple) : Option ModSearchTuple :=
  stOpt.elim none fun s ↦
    if s.2.2 then none
    else
      let d' := if decide (s.1.2.2 + 1 < 3 ^ s.1.2.1) then s.1.2.1 else s.1.2.1 + 1
      let c' := if decide (s.1.2.2 + 1 < 3 ^ s.1.2.1) then s.1.2.2 + 1 else 0
      if decide (s.1.1.1.length ≤ d') then
        some (((s.1.1.1, s.1.1.2), (s.1.1.1.length, 0)), (s.1.1.1, true))
      else
        let opt := evalModBranch s.1.1.1 s.1.1.2 d' c'
        some (((s.1.1.1, s.1.1.2), (d', c')), (opt.getD s.2.1, opt.isSome))

/-- Extract the computed modulator list from the final pre-empty state. -/
private def modSearchFin (stOpt : Option ModSearchTuple) : List ℕ :=
  stOpt.elim [] fun s ↦ s.2.1

private theorem computableInPolyTime_modSearchInit (strict : Bool) :
    ComputableInPolyTime (modSearchInit strict) encTemporalGraphData
      (encOption encModSearchTuple) := by
  unfold modSearchInit
  have hV : ComputableInPolyTime TemporalGraphData.distinctVerts encTemporalGraphData
      (encList encNat) := TemporalGraphData.computableInPolyTime_distinctVerts
  have hA : ComputableInPolyTime (dirReachArcs strict) encTemporalGraphData
      (encList (encPair encNat encNat)) := computableInPolyTime_dirReachArcs strict
  have hzU : ComputableInPolyTime (fun _ : TemporalGraphData ↦ 0) encTemporalGraphData encUnary :=
    const 0
  have hzB : ComputableInPolyTime (fun _ : TemporalGraphData ↦ 0) encTemporalGraphData encNat :=
    const 0
  have hL := (hV.prod hA).prod (hzU.prod hzB)
  have heval0 := computableInPolyTime_evalModBranch.comp hL
  convert (optionSome encModSearchTuple).comp
    (hL.prod ((optionGetDWithInput heval0 hV).prod (optionIsSome heval0))) using 1
  funext _
  rfl

private theorem computableInPolyTime_modSearchStep :
    ComputableInPolyTime modSearchStep (encOption encModSearchTuple)
      (encOption encModSearchTuple) := by
  unfold modSearchStep
  refine optionElimWithInput (fallback := fun _ ↦ none) id' (const none) ?_
  let encA := encList (encPair encNat encNat)
  let encVA := encPair (encList encNat) encA
  let encDC := encPair encUnary encNat
  let encL := encPair encVA encDC
  let encR := encPair (encList encNat) encBool
  let encIn := encPair (encOption encModSearchTuple) encModSearchTuple
  have hs : ComputableInPolyTime Prod.snd encIn encModSearchTuple :=
    snd (encOption encModSearchTuple) encModSearchTuple
  have hsL := (fst encL encR).comp hs
  have hsR := (snd encL encR).comp hs
  have hsVA := (fst encVA encDC).comp hsL
  have hsDC := (snd encVA encDC).comp hsL
  have hV := (fst (encList encNat) encA).comp hsVA
  have hd := (fst encUnary encNat).comp hsDC
  have hc := (snd encUnary encNat).comp hsDC
  have hres := (fst (encList encNat) encBool).comp hsR
  have hdone := (snd (encList encNat) encBool).comp hsR
  have hpow3 := binary_pow' (const (encIn := encIn) 3) hd
  have hc1 := binary_add' hc (const (encIn := encIn) 1)
  have hlt := binary_lt' hc1 hpow3
  have hd' := hlt.ite hd (unary_add.comp (hd.prod (const (encIn := encIn) 1)))
  have hc' := hlt.ite hc1 (const (encIn := encIn) 0)
  have hlenV := (length_list encNat).comp hV
  have hcap := unary_le' hlenV hd'
  have hcapBranch := (optionSome encModSearchTuple).comp
    ((hsVA.prod (hlenV.prod (const (encIn := encIn) 0))).prod
      (hV.prod (const (encIn := encIn) true)))
  have hL' := hsVA.prod (hd'.prod hc')
  have heval := computableInPolyTime_evalModBranch.comp hL'
  have helseBranch := (optionSome encModSearchTuple).comp
    (hL'.prod ((optionGetDWithInput heval hres).prod (optionIsSome heval)))
  exact hdone.ite (const (encIn := encIn) none) (hcap.ite hcapBranch helseBranch)

private theorem computableInPolyTime_modSearchFin :
    ComputableInPolyTime modSearchFin (encOption encModSearchTuple) (encList encNat) := by
  unfold modSearchFin
  let encL := encPair (encPair (encList encNat) (encList (encPair encNat encNat)))
    (encPair encUnary encNat)
  let encR := encPair (encList encNat) encBool
  exact optionElimWithInput (fallback := fun _ ↦ []) id' (const [])
    ((fst (encList encNat) encBool).comp
      ((snd encL encR).comp (snd (encOption encModSearchTuple) encModSearchTuple)))

private def modRank (d c : ℕ) : ℕ :=
  ((List.range d).map (3 ^ ·)).sum + c

private theorem sum_pow_three_le (d : ℕ) :
    ((List.range (d + 1)).map (3 ^ ·)).sum ≤ 2 * 3 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.pow_succ']
    omega

private theorem sum_pow_three_mono {a b : ℕ} (hab : a ≤ b) :
    ((List.range a).map (3 ^ ·)).sum ≤ ((List.range b).map (3 ^ ·)).sum := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · rw [List.range_succ, List.map_append, List.sum_append]
      exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private theorem modRank_lt_sum {d c D : ℕ} (hd : d ≤ D) (hc : c < 3 ^ d) :
    modRank d c < ((List.range (D + 1)).map (3 ^ ·)).sum := by
  have h1 : modRank d c < ((List.range (d + 1)).map (3 ^ ·)).sum := by
    unfold modRank
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  exact h1.trans_le (sum_pow_three_mono (Nat.succ_le_succ hd))

private theorem modRank_inj {d₁ c₁ d₂ c₂ : ℕ} (hc₁ : c₁ < 3 ^ d₁) (hc₂ : c₂ < 3 ^ d₂)
    (heq : modRank d₁ c₁ = modRank d₂ c₂) : d₁ = d₂ ∧ c₁ = c₂ := by
  have hd : d₁ = d₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := modRank_lt_sum le_rfl hc₁
      have h2 : ((List.range (d₁ + 1)).map (3 ^ ·)).sum ≤ modRank d₂ c₂ :=
        (sum_pow_three_mono hlt).trans (Nat.le_add_right _ _)
      omega
    · have h1 := modRank_lt_sum le_rfl hc₂
      have h2 : ((List.range (d₂ + 1)).map (3 ^ ·)).sum ≤ modRank d₁ c₁ :=
        (sum_pow_three_mono hgt).trans (Nat.le_add_right _ _)
      omega
  subst hd
  unfold modRank at heq
  exact ⟨rfl, by omega⟩

private structure ModStateValid (strict : Bool) (𝒢 : TemporalGraphData) (Nstar n : ℕ)
    (s : ModSearchTuple) : Prop where
  verts_eq : s.1.1.1 = 𝒢.distinctVerts
  arcs_eq : s.1.1.2 = dirReachArcs strict 𝒢
  result_sub : s.2.1 <+ 𝒢.distinctVerts
  depth_le : s.1.2.1 ≤ 𝒢.dirTvd strict
  code_lt : s.1.2.2 < 3 ^ s.1.2.1
  done_valid : s.2.2 = true →
    s.2.1.length ≤ s.1.2.1 ∧
      Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ s.2.1}
  not_done_rank : s.2.2 = false → modRank s.1.2.1 s.1.2.2 = n ∧ n < Nstar

private theorem modSearch_trajectory (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ (cStar : ℕ), cStar < 3 ^ 𝒢.dirTvd strict ∧
      ∀ n ≤ modRank (𝒢.dirTvd strict) cStar,
        modSearchStep^[n] (modSearchInit strict 𝒢) = none ∨
          ∃ s, modSearchStep^[n] (modSearchInit strict 𝒢) = some s ∧
            ModStateValid strict 𝒢 (modRank (𝒢.dirTvd strict) cStar) n s := by
  obtain ⟨cStar, hcStar, hevalStar⟩ := exists_evalModBranch_isSome strict 𝒢
  set δ := 𝒢.dirTvd strict
  set Nstar := modRank δ cStar
  have hδV : δ ≤ 𝒢.distinctVerts.length := dirTvd_le_length_distinctVerts strict 𝒢
  refine ⟨cStar, hcStar, fun n hn ↦ ?_⟩
  induction n with
  | zero =>
    right
    unfold modSearchInit
    dsimp only
    cases h0 : evalModBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) 0 0 with
    | some S =>
      obtain ⟨hsub, hlen, hmod⟩ := evalModBranch_eq_some_props h0
      exact ⟨_, rfl, ⟨rfl, rfl, hsub, Nat.zero_le _, by simp, fun _ ↦ ⟨hlen, hmod⟩, by simp⟩⟩
    | none =>
      refine ⟨_, rfl, ⟨rfl, rfl, List.Sublist.refl _, Nat.zero_le _, by simp, by simp,
        fun _ ↦ ?_⟩⟩
      refine ⟨by simp [modRank], ?_⟩
      by_contra hle
      have hN0 : Nstar = 0 := by omega
      have hrank0 : modRank 0 0 = modRank δ cStar := by simp [modRank, Nstar] at hN0 ⊢; omega
      obtain ⟨hd0, hc0⟩ := modRank_inj (by simp) hcStar hrank0
      rw [← hd0, ← hc0, h0] at hevalStar
      simp at hevalStar
  | succ n ih =>
    rcases ih (Nat.le_of_succ_le hn) with hnone | ⟨s, hs, hval⟩
    · left
      rw [Function.iterate_succ_apply', hnone]
      rfl
    · rw [Function.iterate_succ_apply', hs]
      by_cases hdone : s.2.2 = true
      · left
        simp [modSearchStep, hdone]
      · have hndone : s.2.2 = false := Bool.eq_false_iff.mpr hdone
        obtain ⟨hrank, _⟩ := hval.not_done_rank hndone
        right
        set cond := decide (s.1.2.2 + 1 < 3 ^ s.1.2.1)
        set d' := if cond then s.1.2.1 else s.1.2.1 + 1
        set c' := if cond then s.1.2.2 + 1 else 0
        have hc'_lt : c' < 3 ^ d' := by
          by_cases hc : s.1.2.2 + 1 < 3 ^ s.1.2.1
          · simp [d', c', cond, hc]
          · simp only [d', c', cond, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Nat.pow_pos (by norm_num)
        have hrank' : modRank d' c' = n + 1 := by
          by_cases hc : s.1.2.2 + 1 < 3 ^ s.1.2.1
          · simp only [d', c', cond, hc, decide_true, ↓reduceIte, modRank] at hrank ⊢
            omega
          · have hceq : s.1.2.2 + 1 = 3 ^ s.1.2.1 := by have := hval.code_lt; omega
            simp only [d', c', cond, hc, decide_false, Bool.false_eq_true, ↓reduceIte, modRank]
            rw [List.range_succ, List.map_append, List.sum_append]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            unfold modRank at hrank
            omega
        have hd'_le : d' ≤ δ := by
          by_contra hgt
          have h1 : Nstar < ((List.range (δ + 1)).map (3 ^ ·)).sum := modRank_lt_sum le_rfl hcStar
          have h2 : ((List.range (δ + 1)).map (3 ^ ·)).sum ≤ modRank d' c' :=
            (sum_pow_three_mono (by omega : δ + 1 ≤ d')).trans (Nat.le_add_right _ _)
          omega
        unfold modSearchStep
        simp only [Option.elim_some, hndone, Bool.false_eq_true, ↓reduceIte]
        change ∃ s', (if decide (s.1.1.1.length ≤ d') then
            some (((s.1.1.1, s.1.1.2), (s.1.1.1.length, 0)), (s.1.1.1, true))
          else
            some (((s.1.1.1, s.1.1.2), (d', c')),
              ((evalModBranch s.1.1.1 s.1.1.2 d' c').getD s.2.1,
                (evalModBranch s.1.1.1 s.1.1.2 d' c').isSome))) = some s' ∧ _
        by_cases hcap : s.1.1.1.length ≤ d'
        · simp only [hcap, decide_true, ↓reduceIte]
          have hvlen_eq : s.1.1.1.length = δ := by rw [hval.verts_eq] at hcap ⊢; omega
          refine ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, hval.verts_eq ▸ List.Sublist.refl _,
            hvlen_eq ▸ le_rfl, by simp, fun _ ↦ ⟨le_rfl, ?_⟩, by simp⟩⟩
          rw [hval.verts_eq]
          have hset : {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ 𝒢.distinctVerts} = Set.univ := by
            ext v; simp [TemporalGraphData.mem_distinctVerts, v.2]
          rw [hset]
          exact Digraph.isTransitivityModulator_univ _
        · simp only [hcap, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hev : evalModBranch s.1.1.1 s.1.1.2 d' c' with
          | some S =>
            have hev' : evalModBranch 𝒢.distinctVerts (dirReachArcs strict 𝒢) d' c' = some S := by
              rwa [← hval.verts_eq, ← hval.arcs_eq]
            obtain ⟨hsubS, hlenS, hmodS⟩ := evalModBranch_eq_some_props hev'
            exact ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, hsubS, hd'_le, hc'_lt,
              fun _ ↦ ⟨hlenS, hmodS⟩, by simp⟩⟩
          | none =>
            refine ⟨_, rfl, ⟨hval.verts_eq, hval.arcs_eq, hval.result_sub, hd'_le, hc'_lt,
              by simp, fun _ ↦ ⟨hrank', ?_⟩⟩⟩
            refine lt_of_le_of_ne hn fun heq_N ↦ ?_
            have hr_eq : modRank d' c' = modRank δ cStar := hrank'.trans heq_N
            obtain ⟨hd_eq, hc_eq⟩ := modRank_inj hc'_lt hcStar hr_eq
            rw [hval.verts_eq, hval.arcs_eq, hd_eq, hc_eq] at hev
            rw [hev] at hevalStar
            simp at hevalStar

private theorem exists_modSearch_halt (strict : Bool) (𝒢 : TemporalGraphData) :
    ∃ r, modSearchStep^[r + 1] (modSearchInit strict 𝒢) = none := by
  obtain ⟨cStar, _, htraj⟩ := modSearch_trajectory strict 𝒢
  let Nstar := modRank (𝒢.dirTvd strict) cStar
  refine ⟨Nstar, ?_⟩
  rw [Function.iterate_succ_apply']
  rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
  · rw [hnone]; rfl
  · rw [hs]
    cases hdone : s.2.2 with
    | true => simp [modSearchStep, hdone]
    | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)

private noncomputable def modSearchRounds (strict : Bool) (𝒢 : TemporalGraphData) : ℕ :=
  have := Classical.decPred fun r ↦ modSearchStep^[r + 1] (modSearchInit strict 𝒢) = none
  Nat.find (exists_modSearch_halt strict 𝒢)

private theorem modSearchRounds_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    modSearchStep^[modSearchRounds strict 𝒢 + 1] (modSearchInit strict 𝒢) = none := by
  unfold modSearchRounds
  exact @Nat.find_spec _ (Classical.decPred _) (exists_modSearch_halt strict 𝒢)

private theorem modSearchRounds_min (strict : Bool) (𝒢 : TemporalGraphData) {n : ℕ}
    (hn : n < modSearchRounds strict 𝒢) :
    modSearchStep^[n + 1] (modSearchInit strict 𝒢) ≠ none := by
  unfold modSearchRounds at hn
  exact @Nat.find_min _ (Classical.decPred _) (exists_modSearch_halt strict 𝒢) n hn

private theorem modSearchRounds_le (strict : Bool) (𝒢 : TemporalGraphData) :
    modSearchRounds strict 𝒢 ≤ 2 * 3 ^ 𝒢.dirTvd strict := by
  obtain ⟨cStar, hcStar, htraj⟩ := modSearch_trajectory strict 𝒢
  let Nstar := modRank (𝒢.dirTvd strict) cStar
  have hhalt : modSearchStep^[Nstar + 1] (modSearchInit strict 𝒢) = none := by
    rw [Function.iterate_succ_apply']
    rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
    · rw [hnone]; rfl
    · rw [hs]
      cases hdone : s.2.2 with
      | true => simp [modSearchStep, hdone]
      | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)
  have hle_N : modSearchRounds strict 𝒢 ≤ Nstar := by
    unfold modSearchRounds
    exact @Nat.find_min' _ (Classical.decPred _) (exists_modSearch_halt strict 𝒢) Nstar hhalt
  have hN_lt : Nstar < ((List.range (𝒢.dirTvd strict + 1)).map (3 ^ ·)).sum :=
    modRank_lt_sum le_rfl hcStar
  have hsum := sum_pow_three_le (𝒢.dirTvd strict)
  omega

/-- Minimum-size transitivity modulator of `𝒢.toDirTemporalGraph.reachabilityDigraph strict`
computed by iterative-deepening 3-way branching. -/
noncomputable def computeDirMinModulator (strict : Bool) (𝒢 : TemporalGraphData) : List ℕ :=
  modSearchFin (modSearchStep^[modSearchRounds strict 𝒢] (modSearchInit strict 𝒢))

private theorem modSearchInit_ne_none (strict : Bool) (𝒢 : TemporalGraphData) :
    modSearchInit strict 𝒢 ≠ none := by
  simp [modSearchInit]

private theorem modSearch_state_at_le (strict : Bool) (𝒢 : TemporalGraphData) {n : ℕ}
    (hn : n ≤ modSearchRounds strict 𝒢) :
    ∃ s, modSearchStep^[n] (modSearchInit strict 𝒢) = some s ∧
      s.1.1.1 = 𝒢.distinctVerts ∧ s.1.1.2 = dirReachArcs strict 𝒢 ∧
      s.2.1 <+ 𝒢.distinctVerts ∧ s.1.2.1 ≤ 𝒢.dirTvd strict ∧ s.1.2.2 < 3 ^ s.1.2.1 ∧
      (s.2.2 = true → s.2.1.length ≤ s.1.2.1 ∧
        Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
          {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ s.2.1}) := by
  obtain ⟨cStar, _, htraj⟩ := modSearch_trajectory strict 𝒢
  let Nstar := modRank (𝒢.dirTvd strict) cStar
  have hhalt : modSearchStep^[Nstar + 1] (modSearchInit strict 𝒢) = none := by
    rw [Function.iterate_succ_apply']
    rcases htraj Nstar le_rfl with hnone | ⟨s, hs, hval⟩
    · rw [hnone]; rfl
    · rw [hs]
      cases hdone : s.2.2 with
      | true => simp [modSearchStep, hdone]
      | false => exact absurd (hval.not_done_rank hdone).2 (lt_irrefl _)
  have hr_le : modSearchRounds strict 𝒢 ≤ Nstar := by
    unfold modSearchRounds
    exact @Nat.find_min' _ (Classical.decPred _) (exists_modSearch_halt strict 𝒢) Nstar hhalt
  have hne : modSearchStep^[n] (modSearchInit strict 𝒢) ≠ none := by
    cases n with
    | zero => exact modSearchInit_ne_none strict 𝒢
    | succ m => exact modSearchRounds_min strict 𝒢 (Nat.lt_of_succ_le hn)
  rcases htraj n (hn.trans hr_le) with hnone | ⟨s, hs, hval⟩
  · exact absurd hnone hne
  · exact ⟨s, hs, hval.verts_eq, hval.arcs_eq, hval.result_sub, hval.depth_le, hval.code_lt,
      hval.done_valid⟩

/-- Correctness of `computeDirMinModulator`: returns a duplicate-free sublist of `𝒢.distinctVerts`
of cardinality exactly `𝒢.dirTvd strict` that forms a transitivity modulator of `G_R`. -/
theorem computeDirMinModulator_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    computeDirMinModulator strict 𝒢 <+ 𝒢.distinctVerts ∧
      (computeDirMinModulator strict 𝒢).Nodup ∧
      (computeDirMinModulator strict 𝒢).length = 𝒢.dirTvd strict ∧
      Digraph.IsTransitivityModulator (𝒢.toDirTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ computeDirMinModulator strict 𝒢} := by
  obtain ⟨s, hs, _, _, hsub, hd_le, _, hdone_val⟩ :=
    modSearch_state_at_le strict 𝒢 le_rfl
  have hnext := modSearchRounds_spec strict 𝒢
  rw [Function.iterate_succ_apply', hs] at hnext
  have hdone : s.2.2 = true := by
    by_contra hnd
    have hnd' : s.2.2 = false := Bool.eq_false_iff.mpr hnd
    unfold modSearchStep at hnext
    simp only [Option.elim_some, hnd', Bool.false_eq_true, ↓reduceIte] at hnext
    split_ifs at hnext
  obtain ⟨hlen_le, hmod⟩ := hdone_val hdone
  have hfin : computeDirMinModulator strict 𝒢 = s.2.1 := by
    simp [computeDirMinModulator, hs, modSearchFin]
  rw [hfin]
  have hndS : s.2.1.Nodup := hsub.nodup 𝒢.nodup_distinctVerts
  have hge : 𝒢.dirTvd strict ≤ s.2.1.length := by
    let F : Finset {v // v ∈ 𝒢.vertices} :=
      s.2.1.toFinset.subtype (· ∈ 𝒢.vertices)
    have hFset : (F : Set {v // v ∈ 𝒢.vertices}) = {v | v.1 ∈ s.2.1} := by
      ext v; simp [F]
    have hle_card := Digraph.transitivityVertexDeletionDist_le_card (hFset.symm ▸ hmod)
    have hmap : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ s.2.1.toFinset := by
      intro x hx
      simp only [F, Finset.mem_map, Finset.mem_subtype] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact hu
    have hFcard : F.card ≤ s.2.1.length := by
      calc F.card
          = (F.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
        _ ≤ s.2.1.toFinset.card := Finset.card_le_card hmap
        _ = s.2.1.length := List.toFinset_card_of_nodup hndS
    exact hle_card.trans hFcard
  exact ⟨hsub, hndS, le_antisymm (hlen_le.trans hd_le) hge, hmod⟩

private theorem length_encNat_lt_pow_three {c d : ℕ} (hc : c < 3 ^ d) :
    (encNat c).length ≤ 2 * d := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr (hc.trans_le ?_)
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left (by norm_num : 3 ≤ 2 ^ 2) d

theorem two_rpow_logb_eq_pow {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (2 : ℝ) ^ (Real.logb 2 b * n) = b ^ n := by
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hb,
    Real.rpow_natCast]

/-- **Proposition (`\label{compute tvd}`, directed, `Main-Transitivity.tex:477`)**:
`computeDirMinModulator strict` runs in time
$3^{\delta_{\mathrm{vd}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$ on a native multi-tape Turing
machine. -/
theorem computableInTimeO_computeDirMinModulator (strict : Bool) :
    ∃ E : ℕ, ComputableInTimeO (computeDirMinModulator strict) encTemporalGraphData (encList encNat)
      (fun 𝒢 ↦ (3 : ℝ) ^ (𝒢.dirTvd strict) * ((encTemporalGraphData 𝒢).length + 1) ^ E) := by
  obtain ⟨cA, dA, hA_len⟩ := (computableInPolyTime_dirReachArcs strict).polyBounded_length.exists_le
  obtain ⟨cV, dV, hV_len⟩ :=
    TemporalGraphData.computableInPolyTime_distinctVerts.polyBounded_length.exists_le
  let stateBound : TemporalGraphData → ℕ := fun 𝒢 ↦
    16 * (cV * ((encTemporalGraphData 𝒢).length + 1) ^ dV +
      cA * ((encTemporalGraphData 𝒢).length + 1) ^ dA +
      (encTemporalGraphData 𝒢).length + 4)
  have hpolyL : PolyBounded (fun 𝒢 ↦ (encTemporalGraphData 𝒢).length) stateBound := by
    dsimp only [stateBound]
    growth_poly
  obtain ⟨cL, dL, hL_le⟩ := hpolyL.exists_le
  have hl_inv : ∀ (𝒢 : TemporalGraphData) (n : ℕ), n ≤ modSearchRounds strict 𝒢 →
      (encOption encModSearchTuple (modSearchStep^[n] (modSearchInit strict 𝒢))).length ≤
        stateBound 𝒢 := by
    intro 𝒢 n hn
    obtain ⟨s, hs, hv, ha, hres, hd, hc, _⟩ := modSearch_state_at_le strict 𝒢 hn
    rw [hs, encOption_some, List.length_cons]
    have hV1 : (encList encNat s.1.1.1).length ≤
        cV * ((encTemporalGraphData 𝒢).length + 1) ^ dV := hv ▸ hV_len 𝒢
    have hA1 : (encList (encPair encNat encNat) s.1.1.2).length ≤
        cA * ((encTemporalGraphData 𝒢).length + 1) ^ dA := ha ▸ hA_len 𝒢
    have hR1 : (encList encNat s.2.1).length ≤
        cV * ((encTemporalGraphData 𝒢).length + 1) ^ dV :=
      (length_encList_sublist encNat hres).trans (hV_len 𝒢)
    have hdV : s.1.2.1 ≤ (encTemporalGraphData 𝒢).length :=
      hd.trans ((dirTvd_le_length_distinctVerts strict 𝒢).trans 𝒢.length_distinctVerts_le_enc)
    have hD1 : (encUnary s.1.2.1).length ≤ (encTemporalGraphData 𝒢).length := by
      simpa [encUnary_apply] using hdV
    have hC1 : (encNat s.1.2.2).length ≤ 2 * (encTemporalGraphData 𝒢).length :=
      (length_encNat_lt_pow_three hc).trans (Nat.mul_le_mul_left 2 hdV)
    have hB1 : (encBool s.2.2).length = 1 := by simp
    dsimp only [encModSearchTuple, stateBound]
    enc_len
  have hne_inv : ∀ (𝒢 : TemporalGraphData) (n : ℕ), n < modSearchRounds strict 𝒢 →
      encOption encModSearchTuple (modSearchStep^[n + 1] (modSearchInit strict 𝒢)) ≠ [] := by
    intro 𝒢 n hn hnil
    exact modSearchRounds_min strict 𝒢 hn
      ((encOption encModSearchTuple).injective
        (hnil.trans (encOption_none (enc := encModSearchTuple)).symm))
  have hnil_inv : ∀ 𝒢 : TemporalGraphData,
      encOption encModSearchTuple
        (modSearchStep^[modSearchRounds strict 𝒢 + 1] (modSearchInit strict 𝒢)) = [] := by
    intro 𝒢
    rw [modSearchRounds_spec, encOption_none]
  obtain ⟨cTM, dTM, hTM⟩ := exists_computableInTimeAndSpace_iterateWhile
    (computableInPolyTime_modSearchInit strict)
    computableInPolyTime_modSearchStep
    computableInPolyTime_modSearchFin
    hl_inv hne_inv hnil_inv
  let E := max dL 1 * dTM
  let C_poly := (cL + 2) ^ dTM
  refine ⟨E, 3 * cTM * C_poly, _, _, fun 𝒢 ↦ ?_, hTM⟩
  have hr_bound : (modSearchRounds strict 𝒢 : ℝ) + 1 ≤ 3 * (3 : ℝ) ^ (𝒢.dirTvd strict) := by
    have hr := modSearchRounds_le strict 𝒢
    have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (𝒢.dirTvd strict) := one_le_pow₀ (by norm_num)
    have hr' : (modSearchRounds strict 𝒢 : ℝ) ≤ 2 * (3 : ℝ) ^ (𝒢.dirTvd strict) := by
      exact_mod_cast hr
    linarith
  have hbase_le : stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1 ≤
      (cL + 2) * ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 := by
    have h1 := hL_le 𝒢
    have h2 : ((encTemporalGraphData 𝒢).length + 1) ^ dL ≤
        ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h3 : (encTemporalGraphData 𝒢).length + 1 ≤
        ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 := by
      calc (encTemporalGraphData 𝒢).length + 1
          = ((encTemporalGraphData 𝒢).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    nlinarith
  have hpow_le : (stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1) ^ dTM ≤
      C_poly * ((encTemporalGraphData 𝒢).length + 1) ^ E := by
    calc (stateBound 𝒢 + (encTemporalGraphData 𝒢).length + 1) ^ dTM
        ≤ ((cL + 2) * ((encTemporalGraphData 𝒢).length + 1) ^ max dL 1) ^ dTM :=
          Nat.pow_le_pow_left hbase_le dTM
      _ = C_poly * ((encTemporalGraphData 𝒢).length + 1) ^ E := by
          dsimp only [C_poly, E]
          rw [Nat.mul_pow, ← Nat.pow_mul]
  have hpow_real :
      (((stateBound 𝒢 : ℝ) + (encTemporalGraphData 𝒢).length + 1)) ^ dTM ≤
        (C_poly : ℝ) * (((encTemporalGraphData 𝒢).length : ℝ) + 1) ^ E := by
    exact_mod_cast hpow_le
  push_cast
  have hmul1 : ((modSearchRounds strict 𝒢 : ℝ) + 1) *
      (((stateBound 𝒢 : ℝ) + (encTemporalGraphData 𝒢).length + 1) ^ dTM) ≤
      (3 * (3 : ℝ) ^ (𝒢.dirTvd strict)) *
        ((C_poly : ℝ) * (((encTemporalGraphData 𝒢).length : ℝ) + 1) ^ E) :=
    mul_le_mul hr_bound hpow_real (by positivity) (by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Nat.cast_nonneg cTM)
  linarith [show (0 : ℝ) ≤ 3 * cTM * C_poly by positivity]

/-- Minimum-size transitivity modulator of undirected
`𝒢.toTemporalGraph.reachabilityDigraph strict`. -/
noncomputable def computeMinModulator (strict : Bool) (𝒢 : TemporalGraphData) : List ℕ :=
  computeDirMinModulator strict 𝒢.symmetrizeSnapshots

/-- Correctness of `computeMinModulator` on undirected temporal graphs. -/
theorem computeMinModulator_spec (strict : Bool) (𝒢 : TemporalGraphData) :
    computeMinModulator strict 𝒢 <+ 𝒢.distinctVerts ∧
      (computeMinModulator strict 𝒢).Nodup ∧
      (computeMinModulator strict 𝒢).length = 𝒢.tvd strict ∧
      Digraph.IsTransitivityModulator (𝒢.toTemporalGraph.reachabilityDigraph strict)
        {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ computeMinModulator strict 𝒢} := by
  have hspec := computeDirMinModulator_spec strict 𝒢.symmetrizeSnapshots
  have hdv : 𝒢.symmetrizeSnapshots.distinctVerts = 𝒢.distinctVerts := rfl
  have htvd : 𝒢.tvd strict = 𝒢.symmetrizeSnapshots.dirTvd strict :=
    𝒢.tvd_eq_dirTvd_symmetrizeSnapshots strict
  have hmod : Digraph.IsTransitivityModulator (𝒢.toTemporalGraph.reachabilityDigraph strict)
      {v : {v // v ∈ 𝒢.vertices} | v.1 ∈ computeMinModulator strict 𝒢} := by
    unfold computeMinModulator
    rw [undir_reachabilityDigraph_eq, ← TemporalGraphData.toDirTemporalGraph_symmetrizeSnapshots]
    exact hspec.2.2.2
  exact ⟨hdv ▸ hspec.1, hspec.2.1, hspec.2.2.1.trans htvd.symm, hmod⟩

/-- **Proposition (`\label{compute tvd}`, undirected, `Main-Transitivity.tex:477`)**:
`computeMinModulator strict` computes a minimum-size transitivity modulator of size `𝒢.tvd strict`
in time $3^{\delta_{\mathrm{vd}}} \cdot |\mathcal{G}|^{\mathcal{O}(1)}$. -/
theorem computableInTimeO_computeMinModulator (strict : Bool) :
    ∃ E : ℕ, ComputableInTimeO (computeMinModulator strict) encTemporalGraphData (encList encNat)
      (fun 𝒢 ↦ (3 : ℝ) ^ (𝒢.tvd strict) * ((encTemporalGraphData 𝒢).length + 1) ^ E) := by
  obtain ⟨E₁, hdir⟩ := computableInTimeO_computeDirMinModulator strict
  have hdirExp : ComputableInExpTime (computeDirMinModulator strict) encTemporalGraphData
      (encList encNat) (fun 𝒢 ↦ 𝒢.dirTvd strict) (Real.logb 2 3) := by
    refine ⟨E₁, hdir.mono 1 (fun 𝒢 ↦ ?_) (fun _ ↦ by positivity)⟩
    push_cast
    rw [one_mul, two_rpow_logb_eq_pow (by norm_num)]
    linarith
  have hlog_pos : 0 ≤ Real.logb 2 3 :=
    Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) ≤ 3)
  obtain ⟨E, hcomp⟩ := hdirExp.of_reduction (μA := fun 𝒢 ↦ 𝒢.tvd strict)
    TemporalGraphData.computableInPolyTime_symmetrizeSnapshots (c := 1)
    (fun 𝒢 ↦ by simp [← TemporalGraphData.tvd_eq_dirTvd_symmetrizeSnapshots]) hlog_pos
  refine ⟨E, hcomp.mono 1 (fun 𝒢 ↦ ?_) (fun _ ↦ by positivity)⟩
  push_cast
  rw [one_mul, one_mul, two_rpow_logb_eq_pow (by norm_num : (0 : ℝ) < 3)]
  linarith

end Papers.arxiv_2406_19514
