module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.PCP.Encoded.GapTheorem
public import CslibFrontier.Computability.PCP.Encoded.Preprocess
public import CslibFrontier.Computability.PCP.Encoded.Constraints
public import CslibFrontier.Computability.PCP.Encoded.ParallelEdges
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.TowerTable.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.PCP.Encoded.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regular Loopless 2-CSP Reduction from `SAT`

This module constructs an unconditional polynomial-time reduction `satToRegularTwoCSP` from `SAT`
to well-formed, loopless, non-empty, `dReg`-in/`dReg`-out regular binary constraint graphs over
the 128-symbol alphabet `PCPAlpha = Bool × (Fin 6 → Bool)` with perfect completeness and constant
unsatisfiability gap `epsReg > 0`.

It combines `CslibFrontier`'s Dinur PCP theorem (`Cslib.PCP.Encoded.gapGraph`), arithmetic
expander degree-reduction preprocessing (`Cslib.PCP.Encoded.Graph.preprocess`), table
materialization (`Cslib.PCP.Encoded.Graph.mapConstraints`), and regularity-preserving loop
removal (`looplessDouble`). This primitive is shared by both the bounded-degree-3 MIS / Euclidean
MDMS APX-hardness proofs (`EuclideanHardness.lean`) and the dense bi-regular Label Cover reduction
(`BiRegularLC.lean`, `GeneralHardness.lean`).

## Main definitions

* `Papers.arxiv_2405_18754.PCPAlpha`, `Papers.arxiv_2405_18754.dReg`,
  `Papers.arxiv_2405_18754.epsReg`: alphabet, exact regularity degree, and soundness gap.
* `Papers.arxiv_2405_18754.looplessDouble`: regularity-preserving, value-preserving loop removal.
* `Papers.arxiv_2405_18754.satToRegularTwoCSP`: polynomial-time reduction from `SAT` to regular
  loopless 2-CSP.

## Main results

* `Papers.arxiv_2405_18754.computableInPolyTime_satToRegularTwoCSP`
* `Papers.arxiv_2405_18754.wellFormed_satToRegularTwoCSP`,
  `Papers.arxiv_2405_18754.isLoopless_satToRegularTwoCSP`,
  `Papers.arxiv_2405_18754.vertices_pos_satToRegularTwoCSP`
* `Papers.arxiv_2405_18754.countP_src_satToRegularTwoCSP`,
  `Papers.arxiv_2405_18754.countP_dst_satToRegularTwoCSP`,
  `Papers.arxiv_2405_18754.length_edges_satToRegularTwoCSP`
* `Papers.arxiv_2405_18754.satisfiable_satToRegularTwoCSP_iff`,
  `Papers.arxiv_2405_18754.epsReg_le_unsatVal_satToRegularTwoCSP`
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.HadamardTester Cslib.Complexity
  Cslib.Logic.PL Cslib.RotationMap Turing.MultiTapeTM

/-! ### Alphabet, expander labels, and regularity constants -/

/-- The 128-symbol PCP alphabet `Bool × (Fin 6 → Bool)`. -/
abbrev PCPAlpha : Type := SelectedAlphabet

/-- The arithmetic expander port label type. -/
abbrev ExpanderLabel : Type := AffinePlaneFamilyLabel (ZMod 257) 257

/-- Binary encoding of `PCPAlpha = Bool × (Fin 6 → Bool)`. -/
noncomputable abbrev encPCPAlpha : PCPAlpha ↪ List Bool :=
  encPair encBool (encPi encBool)

theorem card_expanderLabel : Fintype.card ExpanderLabel = 2 * 257 ^ 12 :=
  card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

private theorem exists_expanderLabels :
    ∃ l : List ExpanderLabel, l.Nodup ∧ (∀ d, d ∈ l) ∧ l.length = 2 * 257 ^ 12 :=
  ⟨(List.finRange (Fintype.card ExpanderLabel)).map (Fintype.equivFin ExpanderLabel).symm,
    (List.nodup_finRange _).map (Fintype.equivFin ExpanderLabel).symm.injective,
    fun d ↦ List.mem_map.2 ⟨Fintype.equivFin ExpanderLabel d, List.mem_finRange _, by simp⟩,
    by rw [List.length_map, List.length_finRange, card_expanderLabel]⟩

/-- Exhaustive duplicate-free list of all `ExpanderLabel` ports (chosen via `Classical.choose`
so the kernel never expands its `2 · 257 ^ 12` elements). -/
noncomputable def expanderLabels : List ExpanderLabel :=
  exists_expanderLabels.choose

/-- Exact out-degree (and in-degree) of `satToRegularTwoCSP`: `2 + 2 · |ExpanderLabel|`. -/
@[irreducible]
def dReg : ℕ :=
  2 + 4 * 257 ^ 12

theorem dReg_val : dReg = 2 + 4 * 257 ^ 12 := by
  unfold dReg; rfl

/-- Spectral upper bound for `Cslib.RotationMap.arithmeticExpander`. -/
noncomputable def muExpander : ℝ :=
  1 - 9 / (400 * (257 : ℝ) ^ 16)

/-- Guaranteed constant unsatisfiability gap after preprocessing `gapGraph φ`. -/
@[irreducible]
noncomputable def epsReg : ℝ :=
  min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) /
    (4 * (1 + 2 * (257 : ℝ) ^ 12)) * (1 / 2 ^ 61)

private theorem nodup_expanderLabels : expanderLabels.Nodup :=
  exists_expanderLabels.choose_spec.1

private theorem mem_expanderLabels (d : ExpanderLabel) : d ∈ expanderLabels :=
  exists_expanderLabels.choose_spec.2.1 d

theorem length_expanderLabels : expanderLabels.length = 2 * 257 ^ 12 :=
  exists_expanderLabels.choose_spec.2.2

theorem dReg_eq : dReg = 2 + 2 * Fintype.card ExpanderLabel := by
  rw [dReg_val, card_expanderLabel]
  generalize (257 ^ 12 : ℕ) = N
  ring

theorem dReg_eq_expanderLabels : dReg = 2 + 2 * expanderLabels.length := by
  rw [dReg_val, length_expanderLabels]
  generalize (257 ^ 12 : ℕ) = N
  ring

theorem two_le_dReg : 2 ≤ dReg := by
  rw [dReg_val]
  exact Nat.le_add_right 2 _

theorem dReg_pos : 0 < dReg := by
  have := two_le_dReg; omega

theorem epsReg_pos : 0 < epsReg := by
  unfold epsReg muExpander
  have h1 : (0 : ℝ) < 1 - (1 - 9 / (400 * (257 : ℝ) ^ 16)) := by norm_num
  have hmin : (0 : ℝ) < min 1 ((1 - (1 - 9 / (400 * (257 : ℝ) ^ 16))) *
      (2 * (257 : ℝ) ^ 12)) := lt_min zero_lt_one (by positivity)
  positivity

theorem epsReg_le_one : epsReg ≤ 1 := by
  unfold epsReg
  have hden : (1 : ℝ) ≤ 4 * (1 + 2 * (257 : ℝ) ^ 12) := by norm_num
  have hmin : min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) ≤ 1 := min_le_left _ _
  have hdiv : min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) /
      (4 * (1 + 2 * (257 : ℝ) ^ 12)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hmin.trans hden
  have hnonneg : (0 : ℝ) ≤ 1 / 2 ^ 61 := by positivity
  nlinarith

/-! ### Regularity-preserving loop removal (`looplessDouble`) -/

/-- Replace a single edge occurrence by two loopless occurrences on doubled vertices:
non-loops `(u, v, c)` become `(2u, 2v, c)` and `(2u + 1, 2v + 1, c)`; loops `(u, u, c)` become
`(2u, 2u + 1, fun a _ => c a a)` and `(2u + 1, 2u, fun a _ => c a a)`. -/
def looplessDoubleEdges {α : Type} (e : Edge (α → α → Bool)) : List (Edge (α → α → Bool)) :=
  if e.src == e.dst then
    [⟨2 * e.src, 2 * e.src + 1, fun a _ ↦ e.constraint a a⟩,
     ⟨2 * e.src + 1, 2 * e.src, fun a _ ↦ e.constraint a a⟩]
  else
    [⟨2 * e.src, 2 * e.dst, e.constraint⟩,
     ⟨2 * e.src + 1, 2 * e.dst + 1, e.constraint⟩]

/-- Double vertices and eliminate all self-loops while preserving exact out-degree, exact
in-degree, satisfiability, and `unsatVal`. -/
def looplessDouble {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    Cslib.PCP.Encoded.Graph (α → α → Bool) :=
  ⟨2 * g.vertices, g.edges.flatMap looplessDoubleEdges⟩

theorem length_edges_looplessDouble {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    (looplessDouble g).edges.length = 2 * g.edges.length := by
  have h2 : ∀ e : Edge (α → α → Bool), (looplessDoubleEdges e).length = 2 := by
    intro e; unfold looplessDoubleEdges; split_ifs <;> rfl
  simp [looplessDouble, List.length_flatMap, h2, List.map_const', List.sum_replicate, Nat.mul_comm]

theorem wellFormed_looplessDouble {α : Type} {g : Cslib.PCP.Encoded.Graph (α → α → Bool)}
    (hg : g.WellFormed) : (looplessDouble g).WellFormed := by
  intro d hd
  simp only [looplessDouble, List.mem_flatMap] at hd
  obtain ⟨e, he, hd⟩ := hd
  have hbd := hg e he
  unfold looplessDoubleEdges at hd
  split_ifs at hd <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl <;>
      exact ⟨by dsimp [looplessDouble]; omega, by dsimp [looplessDouble]; omega⟩

theorem isLoopless_looplessDouble {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    (looplessDouble g).IsLoopless := by
  intro d hd
  simp only [looplessDouble, List.mem_flatMap] at hd
  obtain ⟨e, -, hd⟩ := hd
  unfold looplessDoubleEdges at hd
  split_ifs at hd with h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> dsimp <;> omega
  · have hne : e.src ≠ e.dst := by simpa using h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> dsimp <;> omega

theorem countP_flatMap_eq_sum {α β : Type*} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).countP p = (l.map fun a ↦ (f a).countP p).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.countP_append, ih]

theorem countP_src_looplessDouble {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool))
    (u : ℕ) :
    (looplessDouble g).edges.countP (fun d ↦ decide (d.src = u)) =
      g.edges.countP (fun e ↦ decide (e.src = u / 2)) := by
  rw [looplessDouble, countP_flatMap_eq_sum]
  have hterm : ∀ e : Edge (α → α → Bool),
      (looplessDoubleEdges e).countP (fun d ↦ decide (d.src = u)) =
        (decide (e.src = u / 2)).toNat := by
    intro e
    unfold looplessDoubleEdges
    split_ifs <;> simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    · by_cases h : e.src = u / 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> split_ifs <;> omega
    · by_cases h : e.src = u / 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> split_ifs <;> omega
  simp only [hterm]
  clear hterm
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases decide (e.src = u / 2) <;> simp [Nat.add_comm]

theorem countP_dst_looplessDouble {α : Type} (g : Cslib.PCP.Encoded.Graph (α → α → Bool))
    (u : ℕ) :
    (looplessDouble g).edges.countP (fun d ↦ decide (d.dst = u)) =
      g.edges.countP (fun e ↦ decide (e.dst = u / 2)) := by
  rw [looplessDouble, countP_flatMap_eq_sum]
  have hterm : ∀ e : Edge (α → α → Bool),
      (looplessDoubleEdges e).countP (fun d ↦ decide (d.dst = u)) =
        (decide (e.dst = u / 2)).toNat := by
    intro e
    unfold looplessDoubleEdges
    split_ifs with heq <;> simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq]
    · have heq' : e.src = e.dst := by simpa using heq
      rw [heq']
      by_cases h : e.dst = u / 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> split_ifs <;> omega
    · by_cases h : e.dst = u / 2 <;> simp only [h, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> split_ifs <;> omega
  simp only [hterm]
  clear hterm
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases decide (e.dst = u / 2) <;> simp [Nat.add_comm]

private theorem countP_unsat_looplessDouble {α : Type}
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) (τ : ℕ → α) :
    (looplessDouble g).edges.countP (fun d ↦ !d.constraint (τ d.src) (τ d.dst)) =
      g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) +
      g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1))) := by
  rw [looplessDouble, countP_flatMap_eq_sum]
  have hterm : ∀ e : Edge (α → α → Bool),
      (looplessDoubleEdges e).countP (fun d ↦ !d.constraint (τ d.src) (τ d.dst)) =
        (!e.constraint (τ (2 * e.src)) (τ (2 * e.dst))).toNat +
        (!e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1))).toNat := by
    intro e
    unfold looplessDoubleEdges
    split_ifs with heq
    · have heq' : e.src = e.dst := by simpa using heq
      rw [heq']
      simp only [List.countP_cons, List.countP_nil]
      cases e.constraint (τ (2 * e.dst)) (τ (2 * e.dst)) <;>
        cases e.constraint (τ (2 * e.dst + 1)) (τ (2 * e.dst + 1)) <;> simp
    · simp only [List.countP_cons, List.countP_nil]
      cases e.constraint (τ (2 * e.src)) (τ (2 * e.dst)) <;>
        cases e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1)) <;> simp
  simp only [hterm]
  clear hterm
  induction g.edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases e.constraint (τ (2 * e.src)) (τ (2 * e.dst)) <;>
      cases e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1)) <;> simp <;> omega

theorem unsatVal_looplessDouble {α : Type} [Nonempty α]
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    ((looplessDouble g).toGraph id).unsatVal = (g.toGraph id).unsatVal := by
  refine le_antisymm ?_ ((ConstraintGraph.le_unsatVal_iff _).2 fun τ ↦ ?_)
  · obtain ⟨σ, hσ⟩ := (g.toGraph id).exists_unsatFrac_eq_unsatVal
    refine ((looplessDouble g).toGraph id |>.unsatVal_le fun v ↦ σ (v / 2)).trans (le_of_eq ?_)
    rw [← hσ, Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
    simp only [id_eq]
    rw [countP_unsat_looplessDouble (τ := fun v ↦ σ (v / 2)), length_edges_looplessDouble]
    have hdiv0 : ∀ n, 2 * n / 2 = n := fun n ↦ by omega
    have hdiv1 : ∀ n, (2 * n + 1) / 2 = n := fun n ↦ by omega
    simp only [hdiv0, hdiv1]
    rcases Nat.eq_zero_or_pos g.edges.length with h0 | hpos
    · simp [h0]
    · have hposR : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hpos
      push_cast
      field_simp [hposR.ne']
      ring
  · rw [Graph.unsatFrac_toGraph]
    simp only [id_eq]
    rw [countP_unsat_looplessDouble, length_edges_looplessDouble]
    have h0 := (g.toGraph id).unsatVal_le (fun v ↦ τ (2 * v))
    have h1 := (g.toGraph id).unsatVal_le (fun v ↦ τ (2 * v + 1))
    rw [Graph.unsatFrac_toGraph] at h0 h1
    simp only [id_eq] at h0 h1
    rcases Nat.eq_zero_or_pos g.edges.length with hz | hpos
    · have h0' : (g.toGraph id).unsatVal ≤ 0 := by
        simpa only [hz, Nat.cast_zero, div_zero] using h0
      have hdiv0 : ((g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) +
          g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1))) : ℕ) :
          ℝ) / ((2 * g.edges.length : ℕ) : ℝ) = 0 := by
        simp only [hz, mul_zero, Nat.cast_zero, div_zero]
      rw [hdiv0]
      exact h0'
    · have hposR : (0 : ℝ) < (g.edges.length : ℝ) := by exact_mod_cast hpos
      push_cast
      have hsum :
          ((g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) : ℝ) +
           (g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1))) : ℝ)) /
            (2 * (g.edges.length : ℝ)) =
          ((g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src)) (τ (2 * e.dst))) : ℝ) /
            (g.edges.length : ℝ) +
           (g.edges.countP (fun e ↦ !e.constraint (τ (2 * e.src + 1)) (τ (2 * e.dst + 1))) : ℝ) /
            (g.edges.length : ℝ)) / 2 := by
        field_simp [hposR.ne']
      rw [hsum]
      linarith

theorem satisfiable_looplessDouble_iff {α : Type} [Nonempty α]
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool)) :
    ((looplessDouble g).toGraph id).Satisfiable ↔ (g.toGraph id).Satisfiable := by
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, ← ConstraintGraph.unsatVal_eq_zero_iff,
    unsatVal_looplessDouble]

theorem isPolyTime_looplessDouble {α : Type} [Fintype α] :
    ComputableInPolyTime (looplessDouble (α := α))
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := by
  let encE := Edge.encoding (encConstraintTable (α := α))
  have hd : ComputableInPolyTime (fun d : Edge (α → α → Bool) ↦ d) encE encE := .id'
  have hdiag : ComputableInPolyTime (fun R : α → α → Bool ↦ fun a (_ : α) ↦ R a a)
      encConstraintTable encConstraintTable := by
    refine ComputableInPolyTime.pi fun a ↦ ComputableInPolyTime.pi fun _ ↦ ?_
    exact (ComputableInPolyTime.pi_apply (encPi encBool) a).trans
      (ComputableInPolyTime.pi_apply encBool a)
  have htwo : ComputableInPolyTime (fun _ : Edge (α → α → Bool) ↦ 2) encE encUnary := .const _
  have hsrc := ComputableInPolyTime.unary_mul' htwo (Edge.isPolyTime_src hd)
  have hdst := ComputableInPolyTime.unary_mul' htwo (Edge.isPolyTime_dst hd)
  have hsrc1 := ComputableInPolyTime.unary_add' hsrc (.const 1)
  have hdst1 := ComputableInPolyTime.unary_add' hdst (.const 1)
  have hcon := Edge.isPolyTime_constraint hd
  have hcon_diag := hcon.trans hdiag
  have hedge : ComputableInPolyTime (looplessDoubleEdges (α := α)) encE (encList encE) := by
    unfold looplessDoubleEdges
    exact ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq (Edge.isPolyTime_src hd) (Edge.isPolyTime_dst hd))
      ((Edge.isPolyTime_mk hsrc hsrc1 hcon_diag).cons'
        ((Edge.isPolyTime_mk hsrc1 hsrc hcon_diag).cons' (.const [])))
      ((Edge.isPolyTime_mk hsrc hdst hcon).cons'
        ((Edge.isPolyTime_mk hsrc1 hdst1 hcon).cons' (.const [])))
  have hg : ComputableInPolyTime (fun g : Cslib.PCP.Encoded.Graph (α → α → Bool) ↦ g)
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
  have hedges := ComputableInPolyTime.flatMapWithInput
    (f := fun _ ↦ looplessDoubleEdges (α := α)) (Graph.isPolyTime_edges hg)
    ((ComputableInPolyTime.snd (Graph.encoding encConstraintTable) encE).trans hedge)
  exact Graph.isPolyTime_mk
    (ComputableInPolyTime.unary_mul' (.const 2) (Graph.isPolyTime_vertices hg)) hedges

/-! ### Regular loopless 2-CSP reduction from `SAT` -/

/-- A fixed non-empty, loopless, `d`-in/`d`-out regular, satisfiable 2-CSP graph on 2 vertices. -/
private def trivialSatRegular (d : ℕ) : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  ⟨2, List.replicate d ⟨0, 1, fun _ _ ↦ true⟩ ++ List.replicate d ⟨1, 0, fun _ _ ↦ true⟩⟩

private theorem wellFormed_trivialSatRegular (d : ℕ) : (trivialSatRegular d).WellFormed := by
  intro e he
  simp only [trivialSatRegular, List.mem_append, List.mem_replicate] at he
  rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact ⟨by dsimp [trivialSatRegular]; omega,
    by dsimp [trivialSatRegular]; omega⟩

private theorem isLoopless_trivialSatRegular (d : ℕ) : (trivialSatRegular d).IsLoopless := by
  intro e he
  simp only [trivialSatRegular, List.mem_append, List.mem_replicate] at he
  rcases he with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide

private theorem countP_src_trivialSatRegular (d : ℕ) {u : ℕ} (hu : u < 2) :
    (trivialSatRegular d).edges.countP (fun e ↦ decide (e.src = u)) = d := by
  simp only [trivialSatRegular, List.countP_append, List.countP_replicate]
  interval_cases u <;> simp

private theorem countP_dst_trivialSatRegular (d : ℕ) {u : ℕ} (hu : u < 2) :
    (trivialSatRegular d).edges.countP (fun e ↦ decide (e.dst = u)) = d := by
  simp only [trivialSatRegular, List.countP_append, List.countP_replicate]
  interval_cases u <;> simp

private theorem length_edges_trivialSatRegular (d : ℕ) :
    (trivialSatRegular d).edges.length = d * (trivialSatRegular d).vertices := by
  simp [trivialSatRegular]
  ring

private theorem satisfiable_trivialSatRegular (d : ℕ) :
    ((trivialSatRegular d).toGraph id).Satisfiable := by
  refine ⟨fun _ ↦ (false, fun _ ↦ false), fun i ↦ ?_⟩
  have hmem : (trivialSatRegular d).edges.get i ∈ (trivialSatRegular d).edges := List.get_mem _ _
  simp only [trivialSatRegular, List.mem_append, List.mem_replicate] at hmem
  simp only [ConstraintGraph.Satisfies, Graph.toGraph, id_eq, trivialSatRegular]
  rcases hmem with ⟨-, heq⟩ | ⟨-, heq⟩ <;> rw [heq]

/-- Polynomial-time reduction from `SAT` (`CNF ℕ`) to a well-formed, loopless, non-empty,
`dReg`-in/`dReg`-out regular 2-CSP over `PCPAlpha` with perfect completeness and constant gap
`epsReg > 0`. -/
noncomputable def satToRegularTwoCSP (φ : CNF ℕ) :
    Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) :=
  let g0 := gapGraph φ
  if g0.edges.length == 0 then
    trivialSatRegular dReg
  else
    let g1 := g0.preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
      arithmeticExpanderRotate expanderLabels
    looplessDouble (g1.mapConstraints (Graph.degreeReduceEval id))

private theorem countP_of_toGraph_regular {V D : Type*} {α : Type} [Fintype D]
    {g : Cslib.PCP.Encoded.Graph (α → α → Bool)}
    {R : RegularConstraintGraph V D α} {number : V → ℕ}
    (hnum : Function.Injective number)
    {e : Fin g.edges.length ≃ V × D}
    (he : g.toGraph id = (R.toConstraintGraph.map number).comap e)
    (v : V) :
    g.edges.countP (fun d ↦ decide (d.src = number v)) = Fintype.card D ∧
    g.edges.countP (fun d ↦ decide (d.dst = number v)) = Fintype.card D := by
  classical
  have hsrc : ∀ i : Fin g.edges.length, (g.edges.get i).src = number (e i).1 :=
    fun i ↦ congrArg (fun G ↦ G.src i) he
  have hdst : ∀ i : Fin g.edges.length, (g.edges.get i).dst = number (R.graph.rot (e i)).1 :=
    fun i ↦ congrArg (fun G ↦ G.dst i) he
  have hcount_eq : ∀ (p : Edge (α → α → Bool) → Bool),
      g.edges.countP p =
        (Finset.univ.filter fun i : Fin g.edges.length ↦ p (g.edges.get i)).card := by
    intro p
    have hfr : (List.finRange g.edges.length).countP (fun i ↦ p (g.edges.get i)) =
        (Finset.univ.filter fun i : Fin g.edges.length ↦ p (g.edges.get i)).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1
      ext i
      simp
    rw [← hfr]
    conv_lhs => rw [← List.map_get_finRange g.edges]
    rw [List.countP_map]
    rfl
  constructor
  · rw [hcount_eq]
    have hfilt : (Finset.univ.filter fun i : Fin g.edges.length ↦
        decide ((g.edges.get i).src = number v)) =
        Finset.univ.filter fun i : Fin g.edges.length ↦ (e i).1 = v := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hsrc i, hnum.eq_iff]
    rw [hfilt]
    refine Finset.card_bij (fun i _ ↦ (e i).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (e i₁).1 = v := (Finset.mem_filter.1 hi₁).2
      have h2 : (e i₂).1 = v := (Finset.mem_filter.1 hi₂).2
      exact e.injective (Prod.ext (h1.trans h2.symm) heq)
    · intro d _
      exact ⟨e.symm (v, d), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp⟩, by simp⟩
  · rw [hcount_eq]
    have hfilt : (Finset.univ.filter fun i : Fin g.edges.length ↦
        decide ((g.edges.get i).dst = number v)) =
        Finset.univ.filter fun i : Fin g.edges.length ↦ (R.graph.rot (e i)).1 = v := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      rw [hdst i, hnum.eq_iff]
    rw [hfilt]
    refine Finset.card_bij (fun i _ ↦ (R.graph.rot (e i)).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (R.graph.rot (e i₁)).1 = v := (Finset.mem_filter.1 hi₁).2
      have h2 : (R.graph.rot (e i₂)).1 = v := (Finset.mem_filter.1 hi₂).2
      have hrot : R.graph.rot (e i₁) = R.graph.rot (e i₂) := Prod.ext (h1.trans h2.symm) heq
      have heeq : e i₁ = e i₂ := by
        simpa only [rot_rot] using congrArg R.graph.rot hrot
      exact e.injective heeq
    · intro d _
      refine ⟨e.symm (R.graph.rot (v, d)), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [rot_rot]
      · simp [rot_rot]

private theorem countP_preprocess_regular {α D : Type} [DecidableEq α] [Finite D]
    (g : Cslib.PCP.Encoded.Graph (α → α → Bool))
    (family : (n : ℕ) → Cslib.RotationMap (Fin n) D)
    (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (labels : List D) (hlabels : labels.Nodup) (hmem : ∀ d, d ∈ labels)
    {u : ℕ} (hu : u < 2 * g.edges.length) :
    ((g.preprocess (fun _ _ ↦ true) (fun _ _ ↦ true) rotate labels).mapConstraints
      (Graph.degreeReduceEval id)).edges.countP (fun d ↦ decide (d.src = u)) =
      2 + 2 * labels.length ∧
    ((g.preprocess (fun _ _ ↦ true) (fun _ _ ↦ true) rotate labels).mapConstraints
      (Graph.degreeReduceEval id)).edges.countP (fun d ↦ decide (d.dst = u)) =
      2 + 2 * labels.length := by
  let _ : Fintype D := Fintype.ofFinite D
  set g1 := g.preprocess (fun _ _ ↦ true) (fun _ _ ↦ true) rotate labels
  set g2 := g1.mapConstraints (Graph.degreeReduceEval id)
  obtain ⟨e, he⟩ := g.toGraph_preprocess id (fun _ _ ↦ true) (fun _ _ ↦ true)
    family rotate hrotate (fun _ _ ↦ rfl) labels hlabels hmem
  have he2 : g2.toGraph id =
      ((g.regularPreprocess id (fun _ _ ↦ true) family).toConstraintGraph.map
        (fun p ↦ Graph.halfEdgeNumber (p.1.val, p.2))).comap
          ((finCongr (Graph.length_edges_mapConstraints g1
            (Graph.degreeReduceEval id))).trans e) := by
    rw [Graph.toGraph_mapConstraints]
    change (g1.toGraph (Graph.degreeReduceEval id)).comap _ = _
    rw [he]
    ext i <;> rfl
  let v := (Graph.halfEdgeEquiv g.edges.length).symm ⟨u, hu⟩
  have hv : Graph.halfEdgeNumber (v.1.val, v.2) = u := by
    have h1 := Graph.halfEdgeEquiv_val g.edges.length v
    have h2 : (Graph.halfEdgeEquiv g.edges.length v).val = u := by simp [v]
    omega
  have hres := countP_of_toGraph_regular (Graph.halfEdgeNumber_fin_injective g.edges.length) he2 v
  rw [hv] at hres
  have hlenD : Fintype.card D = labels.length := by
    classical
    rw [← List.toFinset_card_of_nodup hlabels]
    change Finset.univ.card = labels.toFinset.card
    congr 1
    ext x
    simp [hmem x]
  have hcard : Fintype.card (((Unit ⊕ D) ⊕ D) ⊕ Unit) = 2 + 2 * labels.length := by
    simp only [Fintype.card_sum, Fintype.card_unit, hlenD]
    omega
  rwa [hcard] at hres

theorem computableInPolyTime_satToRegularTwoCSP :
    ComputableInPolyTime satToRegularTwoCSP encCNF (Graph.encoding encConstraintTable) := by
  unfold satToRegularTwoCSP
  have hg0 : ComputableInPolyTime (fun φ : CNF ℕ ↦ gapGraph φ) encCNF
      (Graph.encoding encConstraintTable) :=
    isPolyTime_gapGraph (ComputableInPolyTime.id' (encIn := encCNF))
  have hlen : ComputableInPolyTime (fun φ : CNF ℕ ↦ (gapGraph φ).edges.length) encCNF encUnary :=
    (Graph.isPolyTime_edges hg0).trans (ComputableInPolyTime.length_list _)
  have hcond : ComputableInPolyTime (fun φ : CNF ℕ ↦ (gapGraph φ).edges.length == 0)
      encCNF encBool :=
    ComputableInPolyTime.unary_beq hlen (.const 0)
  let encL : ExpanderLabel ↪ List Bool := encFinite ExpanderLabel
  have hrot : ComputableInPolyTime arithmeticExpanderRotate
      (encPair encUnary (encPair encUnary encL)) (encPair encUnary encL) :=
    polytime_arithmeticExpanderRotate encL
  have hprep : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
        arithmeticExpanderRotate expanderLabels)
      encCNF (Graph.encoding (Graph.encDegreeReduceConstraint encConstraintTable)) :=
    hg0.trans (Graph.isPolyTime_preprocess (enc := encConstraintTable)
      (labelEncoding := encL) (fun _ _ ↦ true) (fun _ _ ↦ true)
      arithmeticExpanderRotate expanderLabels hrot)
  have heval : ComputableInPolyTime
      (fun p : Option (Bool × (PCPAlpha → PCPAlpha → Bool)) × PCPAlpha × PCPAlpha ↦
        Graph.degreeReduceEval id p.1 p.2.1 p.2.2)
      (encEvalInput (Graph.encDegreeReduceConstraint encConstraintTable) encPCPAlpha) encBool :=
    Graph.isPolyTime_degreeReduceEval (enc := encConstraintTable) (alphabet := encPCPAlpha)
      (Graph.isPolyTime_constraintTableEval encPCPAlpha)
  have htab : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
        arithmeticExpanderRotate expanderLabels).mapConstraints (Graph.degreeReduceEval id))
      encCNF (Graph.encoding encConstraintTable) :=
    hprep.trans (Graph.isPolyTime_tabulateConstraints heval)
  have hmain : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ looplessDouble (((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
        arithmeticExpanderRotate expanderLabels).mapConstraints (Graph.degreeReduceEval id)))
      encCNF (Graph.encoding encConstraintTable) :=
    htab.trans isPolyTime_looplessDouble
  exact ComputableInPolyTime.ite' hcond (.const (trivialSatRegular dReg)) hmain

private theorem satToRegularTwoCSP_of_empty {φ : CNF ℕ} (h : (gapGraph φ).edges.length = 0) :
    satToRegularTwoCSP φ = trivialSatRegular dReg := by
  unfold satToRegularTwoCSP
  dsimp only
  have hc : ((gapGraph φ).edges.length == 0) = true := by simp [h]
  simp only [hc, ↓reduceIte]

private theorem satToRegularTwoCSP_of_nonempty {φ : CNF ℕ} (h : (gapGraph φ).edges.length ≠ 0) :
    satToRegularTwoCSP φ =
      looplessDouble
        (((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
            arithmeticExpanderRotate expanderLabels).mapConstraints
          (Graph.degreeReduceEval id)) := by
  unfold satToRegularTwoCSP
  dsimp only
  have hc : ((gapGraph φ).edges.length == 0) = false := by simp [h]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

theorem wellFormed_satToRegularTwoCSP (φ : CNF ℕ) : (satToRegularTwoCSP φ).WellFormed := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h]
    exact wellFormed_trivialSatRegular dReg
  · rw [satToRegularTwoCSP_of_nonempty h]
    exact wellFormed_looplessDouble ((Graph.wellFormed_mapConstraints_iff ..).2
      (Graph.wellFormed_preprocess (gapGraph φ) (fun _ _ ↦ true) (fun _ _ ↦ true)
        arithmeticExpander arithmeticExpanderRotate arithmeticExpanderRotate_eq expanderLabels))

theorem isLoopless_satToRegularTwoCSP (φ : CNF ℕ) : (satToRegularTwoCSP φ).IsLoopless := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h]
    exact isLoopless_trivialSatRegular dReg
  · rw [satToRegularTwoCSP_of_nonempty h]
    exact isLoopless_looplessDouble _

theorem vertices_pos_satToRegularTwoCSP (φ : CNF ℕ) : 0 < (satToRegularTwoCSP φ).vertices := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h]
    exact Nat.zero_lt_two
  · rw [satToRegularTwoCSP_of_nonempty h]
    change 0 < 2 * _
    rw [Graph.vertices_mapConstraints, Graph.vertices_preprocess]
    omega

theorem countP_src_satToRegularTwoCSP (φ : CNF ℕ) {u : ℕ}
    (hu : u < (satToRegularTwoCSP φ).vertices) :
    (satToRegularTwoCSP φ).edges.countP (fun e ↦ decide (e.src = u)) = dReg := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h] at hu ⊢
    exact countP_src_trivialSatRegular dReg hu
  · rw [satToRegularTwoCSP_of_nonempty h] at hu ⊢
    rw [countP_src_looplessDouble]
    have hu' : u / 2 < 2 * (gapGraph φ).edges.length := by
      change u < 2 * _ at hu
      rw [Graph.vertices_mapConstraints, Graph.vertices_preprocess] at hu
      omega
    have hres := (countP_preprocess_regular (gapGraph φ) arithmeticExpander arithmeticExpanderRotate
      arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels mem_expanderLabels hu').1
    exact hres.trans dReg_eq_expanderLabels.symm

theorem countP_dst_satToRegularTwoCSP (φ : CNF ℕ) {u : ℕ}
    (hu : u < (satToRegularTwoCSP φ).vertices) :
    (satToRegularTwoCSP φ).edges.countP (fun e ↦ decide (e.dst = u)) = dReg := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h] at hu ⊢
    exact countP_dst_trivialSatRegular dReg hu
  · rw [satToRegularTwoCSP_of_nonempty h] at hu ⊢
    rw [countP_dst_looplessDouble]
    have hu' : u / 2 < 2 * (gapGraph φ).edges.length := by
      change u < 2 * _ at hu
      rw [Graph.vertices_mapConstraints, Graph.vertices_preprocess] at hu
      omega
    have hres := (countP_preprocess_regular (gapGraph φ) arithmeticExpander arithmeticExpanderRotate
      arithmeticExpanderRotate_eq expanderLabels nodup_expanderLabels mem_expanderLabels hu').2
    exact hres.trans dReg_eq_expanderLabels.symm

theorem length_edges_satToRegularTwoCSP (φ : CNF ℕ) :
    (satToRegularTwoCSP φ).edges.length = dReg * (satToRegularTwoCSP φ).vertices := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h]
    exact length_edges_trivialSatRegular dReg
  · rw [satToRegularTwoCSP_of_nonempty h]
    have hv : (looplessDouble (((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
        arithmeticExpanderRotate expanderLabels).mapConstraints
        (Graph.degreeReduceEval id))).vertices = 4 * (gapGraph φ).edges.length := by
      change 2 * _ = _
      rw [Graph.vertices_mapConstraints, Graph.vertices_preprocess]
      ring
    rw [hv, length_edges_looplessDouble, Graph.length_edges_mapConstraints,
      Graph.length_edges_preprocess, ← dReg_eq_expanderLabels]
    generalize dReg = d
    ring

theorem satisfiable_satToRegularTwoCSP_iff (φ : CNF ℕ) :
    ((satToRegularTwoCSP φ).toGraph id).Satisfiable ↔ φ.Satisfiable := by
  by_cases h : (gapGraph φ).edges.length = 0
  · rw [satToRegularTwoCSP_of_empty h]
    have hsat_gap : ((gapGraph φ).toGraph id).Satisfiable :=
      ⟨fun _ ↦ (false, fun _ ↦ false), fun i ↦ absurd i.2 (by omega)⟩
    exact ⟨fun _ ↦ (satisfiable_gapGraph_iff φ).1 hsat_gap,
      fun _ ↦ satisfiable_trivialSatRegular dReg⟩
  · rw [satToRegularTwoCSP_of_nonempty h, satisfiable_looplessDouble_iff,
      Graph.satisfiable_mapConstraints_iff]
    change (((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
      arithmeticExpanderRotate expanderLabels).toGraph (Graph.degreeReduceEval id)).Satisfiable ↔ _
    rw [Graph.satisfiable_preprocess_iff (gapGraph φ) id (fun _ _ ↦ true) (fun _ _ ↦ true)
      arithmeticExpander arithmeticExpanderRotate arithmeticExpanderRotate_eq (fun _ _ ↦ rfl)
      expanderLabels nodup_expanderLabels mem_expanderLabels muExpander
      (fun n ↦ by convert spectralExpansion_arithmeticExpander_le n using 2; rfl)
      (by unfold muExpander; norm_num)]
    exact satisfiable_gapGraph_iff φ

theorem epsReg_le_unsatVal_satToRegularTwoCSP (φ : CNF ℕ) (hφ : ¬ φ.Satisfiable) :
    epsReg ≤ ((satToRegularTwoCSP φ).toGraph id).unsatVal := by
  have hne : (gapGraph φ).edges.length ≠ 0 := by
    intro h0
    have hsat : ((gapGraph φ).toGraph id).Satisfiable :=
      ⟨fun _ ↦ (false, fun _ ↦ false), fun i ↦ absurd i.2 (by omega)⟩
    exact hφ ((satisfiable_gapGraph_iff φ).1 hsat)
  rw [satToRegularTwoCSP_of_nonempty hne, unsatVal_looplessDouble, Graph.unsatVal_mapConstraints]
  change epsReg ≤ (((gapGraph φ).preprocess (fun _ _ ↦ true) (fun _ _ ↦ true)
    arithmeticExpanderRotate expanderLabels).toGraph (Graph.degreeReduceEval id)).unsatVal
  have hgap := gap_le_unsatVal_gapGraph φ hφ
  have hprep := Graph.le_unsatVal_preprocess (gapGraph φ) id (fun _ _ ↦ true) (fun _ _ ↦ true)
    arithmeticExpander arithmeticExpanderRotate arithmeticExpanderRotate_eq (fun _ _ ↦ rfl)
    expanderLabels nodup_expanderLabels mem_expanderLabels muExpander
    (fun n ↦ by convert spectralExpansion_arithmeticExpander_le n using 2; rfl)
  have hnat : Nat.card ExpanderLabel = 2 * 257 ^ 12 := by
    rw [Nat.card_eq_fintype_card]
    exact card_expanderLabel
  rw [Fintype.card_eq_nat_card, hnat] at hprep
  have hcast : ((2 * 257 ^ 12 : ℕ) : ℝ) = 2 * (257 : ℝ) ^ 12 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [hcast] at hprep
  have hcoeff_nonneg : (0 : ℝ) ≤
      min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) /
        (4 * (1 + 2 * (257 : ℝ) ^ 12)) := by
    have h1 : (0 : ℝ) ≤ 1 - muExpander := by unfold muExpander; norm_num
    have hmin : (0 : ℝ) ≤ min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) :=
      le_min zero_le_one (by positivity)
    positivity
  calc epsReg
      = min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) /
          (4 * (1 + 2 * (257 : ℝ) ^ 12)) *
          ConstraintGraph.Amplification.Arithmetic.gap := by
            unfold epsReg ConstraintGraph.Amplification.Arithmetic.gap; rfl
    _ ≤ min 1 ((1 - muExpander) * (2 * (257 : ℝ) ^ 12)) /
          (4 * (1 + 2 * (257 : ℝ) ^ 12)) *
          ((gapGraph φ).toGraph id).unsatVal :=
        mul_le_mul_of_nonneg_left hgap hcoeff_nonneg
    _ ≤ _ := hprep

end Papers.arxiv_2405_18754
