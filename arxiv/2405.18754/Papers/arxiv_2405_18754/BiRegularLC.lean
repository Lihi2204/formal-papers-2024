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

public import Papers.arxiv_2405_18754.RegularCSP
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Incidence
public import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Bi-Regular Small-Soundness Label Cover

This module constructs a polynomial-time reduction `satToBiRegularLC r` from `SAT` (`CNF ℕ`) to
dense `(2 ^ r, (2 * dReg) ^ r)`-bi-regular Label Cover instances on explicit vertex sets
`0, ..., numLeft - 1` and `0, ..., numRight - 1`, with perfect completeness and arbitrarily small
constant soundness `δ > 0` (for a fixed repetition parameter `r ≥ 1`).

Starting from the regular loopless 2-CSP reduction `satToRegularTwoCSP`, we apply the incidence
Label Cover construction (replacing empty-relation graphs by a bi-regular contradictory gadget)
followed by `r`-fold parallel repetition with mixed-radix vertex numbering (`radixCode`), which
preserves exact bi-regularity while transferring Raz–Holenstein soundness directly from
`Cslib.PCP.Encoded.LabelCoverRepetition.one_sub_unsatVal_pow_le`.

## Main definitions

* `Papers.arxiv_2405_18754.BiRegularLC`: dense bipartite Label Cover structure with explicit
  left/right vertex counts and projection edge list.
* `Papers.arxiv_2405_18754.BiRegularLC.IsBiRegular`: exact `(dL, dR)`-bi-regularity predicate.
* `Papers.arxiv_2405_18754.BiRegularLC.pow`: dense mixed-radix `r`-fold parallel repetition.
* `Papers.arxiv_2405_18754.satToBiRegularLC`: polynomial-time reduction from `SAT`.

## Main results

* `Papers.arxiv_2405_18754.computableInPolyTime_satToBiRegularLC`
* `Papers.arxiv_2405_18754.isBiRegular_satToBiRegularLC`
* `Papers.arxiv_2405_18754.exists_satToBiRegularLC`: for every `δ > 0`, there exists `r ≥ 1`
  making `satToBiRegularLC r` a dense `(2 ^ r, (2 * dReg) ^ r)`-bi-regular Label Cover reduction
  with completeness `1` and soundness at most `δ`.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.HadamardTester Cslib.Complexity
  Cslib.Logic.PL Turing.MultiTapeTM

/-- A dense bipartite Label Cover instance with left vertices `0, ..., numLeft - 1`, right
vertices `0, ..., numRight - 1`, and directed projection edges `src → dst` carrying projections
`β → γ`. -/
@[ext]
structure BiRegularLC (β γ : Type) where
  /-- Number of left vertices. -/
  numLeft : ℕ
  /-- Number of right vertices. -/
  numRight : ℕ
  /-- Ordered list of projection edges. -/
  edges : List (Edge (β → γ))

namespace BiRegularLC

/-- Convert to `Cslib.PCP.Encoded.Graph (β → γ)` for interfacing with `LabelCover` APIs. -/
@[expose] def toPCPGraph {β γ : Type} (lc : BiRegularLC β γ) : Cslib.PCP.Encoded.Graph (β → γ) :=
  ⟨max lc.numLeft lc.numRight, lc.edges⟩

theorem satisfies_toPCPGraph_iff {β γ : Type} [DecidableEq γ] (lc : BiRegularLC β γ)
    (σ : ℕ → β × γ) (idx : Fin lc.toPCPGraph.edges.length) :
    (lc.toPCPGraph.toGraph projectionEval).Satisfies σ idx ↔
      lc.edges[idx.1].constraint (σ lc.edges[idx.1].src).1 = (σ lc.edges[idx.1].dst).2 := by
  simp only [ConstraintGraph.Satisfies, Graph.toGraph, toPCPGraph, projectionEval,
    List.get_eq_getElem]
  exact decide_eq_true_iff

/-- Framing encoding of `BiRegularLC β γ` via unary vertex counts and edge list. -/
noncomputable def encoding {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) :
    BiRegularLC β γ ↪ List Bool :=
  ⟨fun lc ↦ encPair encUnary (encPair encUnary (encList (Edge.encoding (encPi (Index := β) encG))))
      (lc.numLeft, (lc.numRight, lc.edges)),
    fun a b h ↦ by
      let enc := encPair encUnary
        (encPair encUnary (encList (Edge.encoding (encPi (Index := β) encG))))
      have h1 := enc.injective h
      have h2 := congrArg Prod.fst h1
      have h3 := congrArg (fun p ↦ p.2.1) h1
      have h4 := congrArg (fun p ↦ p.2.2) h1
      exact BiRegularLC.ext h2 h3 h4⟩

/-- Predicate stating that `lc` is non-empty, endpoint-bounded, and exact `(dL, dR)`-bi-regular. -/
@[expose] def IsBiRegular {β γ : Type} (lc : BiRegularLC β γ) (dL dR : ℕ) : Prop :=
  0 < lc.numLeft ∧ 0 < lc.numRight ∧
  (∀ e ∈ lc.edges, e.src < lc.numLeft ∧ e.dst < lc.numRight) ∧
  (∀ u < lc.numLeft, lc.edges.countP (fun e ↦ decide (e.src = u)) = dL) ∧
  (∀ w < lc.numRight, lc.edges.countP (fun e ↦ decide (e.dst = w)) = dR)

/-- Value-preserving `(2, 2 * d)`-bi-regular contradictory Label Cover gadget on `2 * d`
left vertices and `2` right vertices, with `unsatVal ≥ 1 / 2`. -/
def contradictionGadget (d : ℕ) (a b : PCPAlpha) :
    BiRegularLC (PCPAlpha × PCPAlpha) PCPAlpha where
  numLeft := 2 * d
  numRight := 2
  edges := (List.range (2 * d)).flatMap fun i ↦
    [⟨i, 0, fun _ ↦ if i < d then a else b⟩,
     ⟨i, 1, fun _ ↦ if i < d then a else b⟩]

theorem isBiRegular_contradictionGadget {d : ℕ} (hd : 0 < d) (a b : PCPAlpha) :
    (contradictionGadget d a b).IsBiRegular 2 (2 * d) := by
  refine ⟨by dsimp [contradictionGadget]; omega, by dsimp [contradictionGadget]; omega, ?_, ?_, ?_⟩
  · intro e he
    simp only [contradictionGadget, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at he
    obtain ⟨i, hi, rfl | rfl⟩ := he <;>
      exact ⟨hi, by dsimp [contradictionGadget]; omega⟩
  · intro u hu
    simp only [contradictionGadget, countP_flatMap_eq_sum]
    have hterm : ∀ i ∈ List.range (2 * d),
        ([⟨i, 0, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩,
          ⟨i, 1, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩] :
            List (Edge (PCPAlpha × PCPAlpha → PCPAlpha))).countP (fun e ↦ decide (e.src = u)) =
          if i = u then 2 else 0 := by
      intro i _
      by_cases h : i = u <;> simp [h]
    rw [List.map_congr_left hterm]
    clear hterm
    have hsum : ∀ n, u < n → ((List.range n).map fun i ↦ if i = u then 2 else 0).sum = 2 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases hm : m = u
        · subst hm
          have h0 : ((List.range m).map fun i ↦ if i = m then 2 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro x hx
            simp only [List.mem_map, List.mem_range] at hx
            obtain ⟨i, hi, rfl⟩ := hx
            simp [Nat.ne_of_lt hi]
          simp [h0]
        · have hu' : u < m := by omega
          simp [ih hu', hm]
    exact hsum (2 * d) hu
  · intro w hw
    change w < 2 at hw
    simp only [contradictionGadget, countP_flatMap_eq_sum]
    have hterm : ∀ i ∈ List.range (2 * d),
        ([⟨i, 0, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩,
          ⟨i, 1, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩] :
            List (Edge (PCPAlpha × PCPAlpha → PCPAlpha))).countP
          (fun e ↦ decide (e.dst = w)) = 1 :=
      fun i _ ↦ by interval_cases w <;> simp
    rw [List.map_congr_left hterm]
    simp [List.map_const', List.sum_replicate]

theorem noParallelEdges_contradictionGadget (d : ℕ) (a b : PCPAlpha) :
    (contradictionGadget d a b).toPCPGraph.NoParallelEdges := by
  unfold Graph.NoParallelEdges toPCPGraph contradictionGadget
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ ↦ by simp, ?_⟩
  exact List.Pairwise.imp (fun {i j} hij ↦ by simp [Ne.symm hij]) List.nodup_range

theorem half_le_unsatVal_contradictionGadget {d : ℕ} (hd : 0 < d) {a b : PCPAlpha}
    (hab : a ≠ b) :
    (1 / 2 : ℝ) ≤ ((contradictionGadget d a b).toPCPGraph.toGraph projectionEval).unsatVal := by
  refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ ↦ ?_
  rw [Graph.unsatFrac_toGraph]
  have hlen : (contradictionGadget d a b).edges.length = 4 * d := by
    simp [contradictionGadget, List.length_flatMap, List.map_const', List.sum_replicate]; ring
  change (1 / 2 : ℝ) ≤
    ((contradictionGadget d a b).edges.countP
      (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) : ℝ) /
      ((contradictionGadget d a b).edges.length : ℝ)
  rw [hlen]
  have hcnt : 2 * d ≤ (contradictionGadget d a b).edges.countP
      (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst)) := by
    simp only [contradictionGadget, countP_flatMap_eq_sum]
    have hsplit : (List.range (2 * d)).map (fun i ↦
        ([⟨i, 0, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩,
          ⟨i, 1, fun _ : PCPAlpha × PCPAlpha ↦ if i < d then a else b⟩] :
            List (Edge (PCPAlpha × PCPAlpha → PCPAlpha))).countP
          (fun e ↦ !projectionEval e.constraint (τ e.src) (τ e.dst))) =
        (List.range d).map (fun _ ↦
          (decide (a ≠ (τ 0).2)).toNat + (decide (a ≠ (τ 1).2)).toNat) ++
        (List.range d).map (fun _ ↦
          (decide (b ≠ (τ 0).2)).toNat + (decide (b ≠ (τ 1).2)).toNat) := by
      rw [show 2 * d = d + d by omega, List.range_add, List.map_append]
      congr 1
      · refine List.map_congr_left fun i hi ↦ ?_
        have hi' : i < d := List.mem_range.1 hi
        simp only [List.countP_cons, List.countP_nil, hi', ↓reduceIte, projectionEval, ne_eq,
          decide_not]
        cases decide (a = (τ 0).2) <;> cases decide (a = (τ 1).2) <;> rfl
      · rw [List.map_map]
        refine List.map_congr_left fun i _ ↦ ?_
        have hnot : ¬ (d + i < d) := by omega
        simp only [Function.comp_apply, List.countP_cons, List.countP_nil, hnot, ↓reduceIte,
          projectionEval, ne_eq, decide_not]
        cases decide (b = (τ 0).2) <;> cases decide (b = (τ 1).2) <;> rfl
    rw [hsplit, List.sum_append, List.map_const', List.map_const', List.sum_replicate,
      List.sum_replicate, List.length_range, smul_eq_mul, smul_eq_mul]
    have h0 : 1 ≤ (decide (a ≠ (τ 0).2)).toNat + (decide (b ≠ (τ 0).2)).toNat := by
      by_cases h : a = (τ 0).2
      · have h' : b ≠ (τ 0).2 := fun hb ↦ hab (h.trans hb.symm)
        simp [h, h']
      · simp [h]
    have h1 : 1 ≤ (decide (a ≠ (τ 1).2)).toNat + (decide (b ≠ (τ 1).2)).toNat := by
      by_cases h : a = (τ 1).2
      · have h' : b ≠ (τ 1).2 := fun hb ↦ hab (h.trans hb.symm)
        simp [h, h']
      · simp [h]
    nlinarith
  have h4d : (0 : ℝ) < (4 * d : ℕ) := by exact_mod_cast (by omega : 0 < 4 * d)
  rw [le_div_iff₀ h4d]
  have hcntR : ((2 * d : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 hcnt
  push_cast at hcntR ⊢
  linarith

private def allPCPAlpha : List PCPAlpha :=
  (Cslib.BitString.enum 6).flatMap fun w ↦ [(false, w), (true, w)]

private theorem mem_allPCPAlpha (p : PCPAlpha) : p ∈ allPCPAlpha := by
  rcases p with ⟨b, w⟩
  cases b <;> simp [allPCPAlpha]

private def allPCPPairs : List (PCPAlpha × PCPAlpha) :=
  allPCPAlpha.flatMap fun a ↦ allPCPAlpha.map fun b ↦ (a, b)

private theorem mem_allPCPPairs (p : PCPAlpha × PCPAlpha) : p ∈ allPCPPairs :=
  List.mem_flatMap.2 ⟨p.1, mem_allPCPAlpha _, List.mem_map.2 ⟨p.2, mem_allPCPAlpha _, rfl⟩⟩

private def pcpSymA : PCPAlpha := (false, fun _ ↦ false)
private def pcpSymB : PCPAlpha := (true, fun _ ↦ false)

private theorem pcpSymA_ne_B : pcpSymA ≠ pcpSymB := by decide

/-- Dense `(2, 2 * dReg)`-bi-regular Label Cover incidence reduction from a regular loopless
2-CSP graph. -/
def ofRegularTwoCSP (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    BiRegularLC (PCPAlpha × PCPAlpha) PCPAlpha :=
  if g.edges.any fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2) then
    contradictionGadget dReg pcpSymA pcpSymB
  else
    ⟨g.edges.length, g.vertices,
      (LabelCoverIncidence.incidence allPCPPairs (pcpSymA, pcpSymA) g).edges⟩

theorem isBiRegular_ofRegularTwoCSP {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hwf : g.WellFormed) (hvpos : 0 < g.vertices)
    (hsrc : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.src = u)) = dReg)
    (hdst : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.dst = u)) = dReg) :
    (ofRegularTwoCSP g).IsBiRegular 2 (2 * dReg) := by
  unfold ofRegularTwoCSP
  split_ifs
  · exact isBiRegular_contradictionGadget dReg_pos pcpSymA pcpSymB
  · have hedges_pos : 0 < g.edges.length := by
      have h0 := hsrc 0 hvpos
      have hle := List.countP_le_length (l := g.edges) (p := fun e ↦ decide (e.src = 0))
      have := dReg_pos
      omega
    refine ⟨hedges_pos, hvpos, ?_, ?_, ?_⟩
    · intro e he
      simp only [LabelCoverIncidence.incidence, List.mem_flatMap] at he
      obtain ⟨⟨d, i⟩, hdi, he⟩ := he
      have hdmem : d ∈ g.edges := List.fst_mem_of_mem_zipIdx hdi
      have hilt : i < g.edges.length :=
        (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hdi)).1
      simp only [LabelCoverIncidence.block, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨hilt, (hwf d hdmem).1⟩
      · exact ⟨hilt, (hwf d hdmem).2⟩
    · intro u hu
      simp only [LabelCoverIncidence.incidence, countP_flatMap_eq_sum]
      have hterm : ∀ p ∈ g.edges.zipIdx,
          (LabelCoverIncidence.block allPCPPairs (pcpSymA, pcpSymA) p.1 p.2).countP
            (fun e ↦ decide (e.src = u)) = if p.2 = u then 2 else 0 := by
        intro p _
        by_cases h : p.2 = u <;> simp [LabelCoverIncidence.block, h]
      rw [List.map_congr_left hterm]
      have hmap : (g.edges.zipIdx.map fun p ↦ if p.2 = u then 2 else 0) =
          (List.range g.edges.length).map fun i ↦ if i = u then 2 else 0 := by
        have hcomp : (fun p : Edge (PCPAlpha → PCPAlpha → Bool) × ℕ ↦ if p.2 = u then 2 else 0) =
            (fun i ↦ if i = u then 2 else 0) ∘ Prod.snd := rfl
        rw [hcomp, ← List.map_map, List.zipIdx_map_snd, ← List.range_eq_range']
      rw [hmap]
      have hsum : ∀ n, u < n → ((List.range n).map fun i ↦ if i = u then 2 else 0).sum = 2 := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          by_cases hm : m = u
          · subst hm
            have h0 : ((List.range m).map fun i ↦ if i = m then 2 else 0).sum = 0 := by
              rw [List.sum_eq_zero_iff]
              intro x hx
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨i, hi, rfl⟩ := hx
              simp [Nat.ne_of_lt hi]
            simp [h0]
          · simp [ih (by omega), hm]
      exact hsum g.edges.length hu
    · intro w hw
      simp only [LabelCoverIncidence.incidence, countP_flatMap_eq_sum]
      have hterm : ∀ p : Edge (PCPAlpha → PCPAlpha → Bool) × ℕ,
          (LabelCoverIncidence.block allPCPPairs (pcpSymA, pcpSymA) p.1 p.2).countP
            (fun e ↦ decide (e.dst = w)) =
          (decide (p.1.src = w)).toNat + (decide (p.1.dst = w)).toNat := by
        intro p
        simp only [LabelCoverIncidence.block, List.countP_cons, List.countP_nil]
        cases decide (p.1.src = w) <;> cases decide (p.1.dst = w) <;> simp
      simp only [hterm]
      have hcomp : (fun p : Edge (PCPAlpha → PCPAlpha → Bool) × ℕ ↦
          (decide (p.1.src = w)).toNat + (decide (p.1.dst = w)).toNat) =
          (fun d : Edge (PCPAlpha → PCPAlpha → Bool) ↦
            (decide (d.src = w)).toNat + (decide (d.dst = w)).toNat) ∘ Prod.fst := rfl
      rw [hcomp, ← List.map_map, List.zipIdx_map_fst]
      have hsplit : ∀ l : List (Edge (PCPAlpha → PCPAlpha → Bool)),
          (l.map fun d ↦ (decide (d.src = w)).toNat + (decide (d.dst = w)).toNat).sum =
            l.countP (fun d ↦ decide (d.src = w)) + l.countP (fun d ↦ decide (d.dst = w)) := by
        intro l
        induction l with
        | nil => simp
        | cons d ds ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          cases decide (d.src = w) <;> cases decide (d.dst = w) <;> simp <;> omega
      rw [hsplit, hsrc w hw, hdst w hw]
      omega

theorem noParallelEdges_ofRegularTwoCSP
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hloop : g.IsLoopless) : (ofRegularTwoCSP g).toPCPGraph.NoParallelEdges := by
  unfold ofRegularTwoCSP
  split_ifs
  · exact noParallelEdges_contradictionGadget dReg pcpSymA pcpSymB
  · exact LabelCoverIncidence.noParallelEdges_incidence allPCPPairs (pcpSymA, pcpSymA) hloop

private theorem ofRegularTwoCSP_of_empty
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (h : g.edges.any (fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2)) = true) :
    ofRegularTwoCSP g = contradictionGadget dReg pcpSymA pcpSymB := by
  unfold ofRegularTwoCSP
  simp only [h, ↓reduceIte]

private theorem ofRegularTwoCSP_of_good
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (h : g.edges.any (fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2)) = false) :
    ofRegularTwoCSP g = ⟨g.edges.length, g.vertices,
      (LabelCoverIncidence.incidence allPCPPairs (pcpSymA, pcpSymA) g).edges⟩ := by
  unfold ofRegularTwoCSP
  simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem satisfiable_ofRegularTwoCSP {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hsat : (g.toGraph id).Satisfiable) :
    ((ofRegularTwoCSP g).toPCPGraph.toGraph projectionEval).Satisfiable := by
  obtain ⟨σ, hσ⟩ := hsat
  have hnone : g.edges.any (fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2)) = false := by
    rw [List.any_eq_false]
    intro d hd
    have hex : allPCPPairs.any (fun p ↦ d.constraint p.1 p.2) = true := by
      rw [List.any_eq_true]
      obtain ⟨i, rfl⟩ := List.get_of_mem hd
      exact ⟨(σ (g.edges.get i).src, σ (g.edges.get i).dst), mem_allPCPPairs _, hσ i⟩
    simp [hex]
  rw [ofRegularTwoCSP_of_good hnone]
  exact LabelCoverIncidence.satisfiable_incidence allPCPPairs (pcpSymA, pcpSymA) ⟨σ, hσ⟩

theorem half_unsatVal_le_ofRegularTwoCSP
    (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) :
    (g.toGraph id).unsatVal / 2 ≤
      ((ofRegularTwoCSP g).toPCPGraph.toGraph projectionEval).unsatVal := by
  cases hempty : g.edges.any (fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2))
  · rw [ofRegularTwoCSP_of_good hempty]
    have hgood : ∀ d ∈ g.edges, allPCPPairs.any (fun p ↦ d.constraint p.1 p.2) = true := by
      intro d hd
      have h1 := List.any_eq_false.1 hempty d hd
      cases hx : allPCPPairs.any (fun p ↦ d.constraint p.1 p.2)
      · simp [hx] at h1
      · rfl
    exact LabelCoverIncidence.half_unsatVal_le_incidence allPCPPairs (pcpSymA, pcpSymA) g hgood
  · rw [ofRegularTwoCSP_of_empty hempty]
    have hle1 : (g.toGraph id).unsatVal ≤ 1 := ConstraintGraph.unsatVal_le_one _
    have hhalf := half_le_unsatVal_contradictionGadget dReg_pos pcpSymA_ne_B
    linarith

/-- Mixed-radix encoding of an `r`-tuple of digits in base `base`. -/
def radixCode (base : ℕ) : (r : ℕ) → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r + 1, t => t 0 + base * radixCode base r (Fin.tail t)

theorem radixCode_lt {base : ℕ} :
    ∀ {r : ℕ} {t : Fin r → ℕ}, (∀ i, t i < base) → radixCode base r t < base ^ r
  | 0, _, _ => by simp [radixCode]
  | r + 1, t, ht => by
    have h0 : t 0 < base := ht 0
    have htail : radixCode base r (Fin.tail t) < base ^ r :=
      radixCode_lt fun i ↦ ht i.succ
    simp only [radixCode, pow_succ']
    have hmul : base * radixCode base r (Fin.tail t) + base ≤ base * base ^ r := by
      have : radixCode base r (Fin.tail t) + 1 ≤ base ^ r := htail
      nlinarith
    omega

theorem radixCode_inj {base : ℕ} :
    ∀ {r : ℕ} {s t : Fin r → ℕ},
      (∀ i, s i < base) → (∀ i, t i < base) →
      radixCode base r s = radixCode base r t → s = t
  | 0, _, _, _, _, _ => funext fun i ↦ i.elim0
  | r + 1, s, t, hs, ht, heq => by
    simp only [radixCode] at heq
    have hs0 : s 0 < base := hs 0
    have ht0 : t 0 < base := ht 0
    have h0 : s 0 = t 0 := by
      have hmod := congrArg (· % base) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hs0, Nat.mod_eq_of_lt ht0] at hmod
      exact hmod
    have htail_eq : radixCode base r (Fin.tail s) = radixCode base r (Fin.tail t) := by
      have hbase : 0 < base := by omega
      have hmul : base * radixCode base r (Fin.tail s) =
          base * radixCode base r (Fin.tail t) := by omega
      exact Nat.eq_of_mul_eq_mul_left hbase hmul
    have htail := radixCode_inj (fun i ↦ hs i.succ) (fun i ↦ ht i.succ) htail_eq
    funext i
    refine Fin.cases h0 (fun j ↦ ?_) i
    exact congrFun htail j

/-- Combine one edge and an `r`-fold repeated edge using mixed-radix vertex numbering. -/
def consRadixEdge {β γ : Type} (nL nR : ℕ) {r : ℕ} (d : Edge (β → γ))
    (e : Edge ((Fin r → β) → Fin r → γ)) : Edge ((Fin (r + 1) → β) → Fin (r + 1) → γ) :=
  ⟨d.src + nL * e.src, d.dst + nR * e.dst,
    fun a ↦ Fin.cons (d.constraint (a 0)) (e.constraint (Fin.tail a))⟩

/-- Recursively enumerate the `m ^ r` edges of the mixed-radix `r`-fold parallel repetition. -/
def powEdges {β γ : Type} (nL nR : ℕ) : (r : ℕ) → List (Edge (β → γ)) →
    List (Edge ((Fin r → β) → Fin r → γ))
  | 0, _ => [⟨0, 0, fun _ ↦ Fin.elim0⟩]
  | r + 1, es => es.flatMap fun d ↦ (powEdges nL nR r es).map (consRadixEdge nL nR d)

/-- The dense mixed-radix `r`-fold parallel repetition of a `BiRegularLC` instance. -/
def pow {β γ : Type} (r : ℕ) (lc : BiRegularLC β γ) :
    BiRegularLC (Fin r → β) (Fin r → γ) where
  numLeft := lc.numLeft ^ r
  numRight := lc.numRight ^ r
  edges := powEdges lc.numLeft lc.numRight r lc.edges

theorem length_powEdges {β γ : Type} (nL nR : ℕ) (es : List (Edge (β → γ))) :
    ∀ r, (powEdges nL nR r es).length = es.length ^ r
  | 0 => by simp [powEdges]
  | r + 1 => by
    simp only [powEdges, List.length_flatMap, List.length_map, length_powEdges nL nR es r,
      List.map_const', List.sum_replicate, smul_eq_mul, pow_succ']

private theorem powEdges_eq_map_tuples {β γ : Type} (nL nR : ℕ) (es : List (Edge (β → γ))) :
    ∀ r, powEdges nL nR r es =
      (LabelCoverRepetition.tuples r es).map fun t ↦
        ⟨radixCode nL r fun i ↦ (t i).src,
         radixCode nR r fun i ↦ (t i).dst,
         fun a i ↦ (t i).constraint (a i)⟩
  | 0 => by
    simp only [powEdges, LabelCoverRepetition.tuples, List.map_singleton]
    congr 1
    exact Edge.ext rfl rfl (funext fun _ ↦ funext fun i ↦ i.elim0)
  | r + 1 => by
    simp only [powEdges, LabelCoverRepetition.tuples, powEdges_eq_map_tuples nL nR es r,
      List.map_flatMap, List.map_map]
    congr 1
    funext d
    congr 1
    funext t
    exact Edge.ext rfl rfl (funext fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i)

theorem isBiRegular_pow {β γ : Type} {lc : BiRegularLC β γ} {dL dR : ℕ}
    (hreg : lc.IsBiRegular dL dR) (r : ℕ) :
    (lc.pow r).IsBiRegular (dL ^ r) (dR ^ r) := by
  obtain ⟨hLpos, hRpos, hbd, hsrc, hdst⟩ := hreg
  have haux : ∀ k,
      (∀ e ∈ powEdges lc.numLeft lc.numRight k lc.edges,
        e.src < lc.numLeft ^ k ∧ e.dst < lc.numRight ^ k) ∧
      (∀ u < lc.numLeft ^ k,
        (powEdges lc.numLeft lc.numRight k lc.edges).countP
          (fun e ↦ decide (e.src = u)) = dL ^ k) ∧
      (∀ w < lc.numRight ^ k,
        (powEdges lc.numLeft lc.numRight k lc.edges).countP
          (fun e ↦ decide (e.dst = w)) = dR ^ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [powEdges, List.mem_singleton] at he
        subst he; exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
      · intro u hu
        have hu0 : u = 0 := by simpa using hu
        subst hu0; simp [powEdges]
      · intro w hw
        have hw0 : w = 0 := by simpa using hw
        subst hw0; simp [powEdges]
    | succ k ih =>
      obtain ⟨ihbd, ihsrc, ihdst⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [powEdges, List.mem_flatMap, List.mem_map] at he
        obtain ⟨d, hd, e', he', rfl⟩ := he
        have h1 := hbd d hd
        have h2 := ihbd e' he'
        simp only [consRadixEdge, pow_succ']
        constructor
        · have : lc.numLeft * e'.src + lc.numLeft ≤ lc.numLeft * lc.numLeft ^ k := by
            have : e'.src + 1 ≤ lc.numLeft ^ k := h2.1; nlinarith
          omega
        · have : lc.numRight * e'.dst + lc.numRight ≤ lc.numRight * lc.numRight ^ k := by
            have : e'.dst + 1 ≤ lc.numRight ^ k := h2.2; nlinarith
          omega
      · intro u hu
        simp only [powEdges, countP_flatMap_eq_sum]
        have hu0 : u % lc.numLeft < lc.numLeft := Nat.mod_lt u hLpos
        have hu1 : u / lc.numLeft < lc.numLeft ^ k := by
          rw [pow_succ'] at hu
          exact Nat.div_lt_of_lt_mul hu
        have hterm : ∀ d ∈ lc.edges,
            ((powEdges lc.numLeft lc.numRight k lc.edges).map
                (consRadixEdge lc.numLeft lc.numRight d)).countP
              (fun e ↦ decide (e.src = u)) =
            if d.src = u % lc.numLeft then dL ^ k else 0 := by
          intro d hd
          have hdlt : d.src < lc.numLeft := (hbd d hd).1
          rw [List.countP_map]
          by_cases hmod : d.src = u % lc.numLeft
          · simp only [hmod, ↓reduceIte]
            have hpred : (fun e' : Edge ((Fin k → β) → Fin k → γ) ↦
                decide ((consRadixEdge lc.numLeft lc.numRight d e').src = u)) =
                fun e' ↦ decide (e'.src = u / lc.numLeft) := by
              funext e'
              change decide (d.src + lc.numLeft * e'.src = u) = decide (e'.src = u / lc.numLeft)
              rw [decide_eq_decide]
              constructor
              · intro heq
                have hdiv := congrArg (· / lc.numLeft) heq
                rw [Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hdlt, zero_add] at hdiv
                exact hdiv
              · intro heq
                rw [hmod, heq]
                exact Nat.mod_add_div u lc.numLeft
            simpa only [Function.comp_def, hpred] using ihsrc (u / lc.numLeft) hu1
          · simp only [hmod, ↓reduceIte]
            rw [List.countP_eq_zero]
            intro e' _
            simp only [Function.comp_apply, consRadixEdge]
            intro heq
            have hmod' := congrArg (· % lc.numLeft) (of_decide_eq_true heq)
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt] at hmod'
            exact hmod hmod'
        rw [List.map_congr_left hterm]
        have hsum_ite : ∀ (l : List (Edge (β → γ))) (p : Edge (β → γ) → Bool) (c : ℕ),
            (l.map fun d ↦ if p d = true then c else 0).sum = l.countP p * c := by
          intro l p c
          induction l with
          | nil => simp
          | cons d ds ihs =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ihs]
            cases p d <;> simp [Nat.add_mul, Nat.add_comm]
        have heq_p : (lc.edges.map fun d ↦ if d.src = u % lc.numLeft then dL ^ k else 0) =
            (lc.edges.map fun d ↦
              if decide (d.src = u % lc.numLeft) = true then dL ^ k else 0) := by simp
        rw [heq_p, hsum_ite, hsrc (u % lc.numLeft) hu0, pow_succ']
      · intro w hw
        simp only [powEdges, countP_flatMap_eq_sum]
        have hw0 : w % lc.numRight < lc.numRight := Nat.mod_lt w hRpos
        have hw1 : w / lc.numRight < lc.numRight ^ k := by
          rw [pow_succ'] at hw
          exact Nat.div_lt_of_lt_mul hw
        have hterm : ∀ d ∈ lc.edges,
            ((powEdges lc.numLeft lc.numRight k lc.edges).map
                (consRadixEdge lc.numLeft lc.numRight d)).countP
              (fun e ↦ decide (e.dst = w)) =
            if d.dst = w % lc.numRight then dR ^ k else 0 := by
          intro d hd
          have hdlt : d.dst < lc.numRight := (hbd d hd).2
          rw [List.countP_map]
          by_cases hmod : d.dst = w % lc.numRight
          · simp only [hmod, ↓reduceIte]
            have hpred : (fun e' : Edge ((Fin k → β) → Fin k → γ) ↦
                decide ((consRadixEdge lc.numLeft lc.numRight d e').dst = w)) =
                fun e' ↦ decide (e'.dst = w / lc.numRight) := by
              funext e'
              change decide (d.dst + lc.numRight * e'.dst = w) = decide (e'.dst = w / lc.numRight)
              rw [decide_eq_decide]
              constructor
              · intro heq
                have hdiv := congrArg (· / lc.numRight) heq
                rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt hdlt, zero_add] at hdiv
                exact hdiv
              · intro heq
                rw [hmod, heq]
                exact Nat.mod_add_div w lc.numRight
            simpa only [Function.comp_def, hpred] using ihdst (w / lc.numRight) hw1
          · simp only [hmod, ↓reduceIte]
            rw [List.countP_eq_zero]
            intro e' _
            simp only [Function.comp_apply, consRadixEdge]
            intro heq
            have hmod' := congrArg (· % lc.numRight) (of_decide_eq_true heq)
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdlt] at hmod'
            exact hmod hmod'
        rw [List.map_congr_left hterm]
        have hsum_ite : ∀ (l : List (Edge (β → γ))) (p : Edge (β → γ) → Bool) (c : ℕ),
            (l.map fun d ↦ if p d = true then c else 0).sum = l.countP p * c := by
          intro l p c
          induction l with
          | nil => simp
          | cons d ds ihs =>
            simp only [List.map_cons, List.sum_cons, List.countP_cons, ihs]
            cases p d <;> simp [Nat.add_mul, Nat.add_comm]
        have heq_p : (lc.edges.map fun d ↦ if d.dst = w % lc.numRight then dR ^ k else 0) =
            (lc.edges.map fun d ↦
              if decide (d.dst = w % lc.numRight) = true then dR ^ k else 0) := by simp
        rw [heq_p, hsum_ite, hdst (w % lc.numRight) hw0, pow_succ']
  exact ⟨Nat.pow_pos hLpos, Nat.pow_pos hRpos, (haux r).1, (haux r).2.1, (haux r).2.2⟩

theorem unsatVal_pow_eq {β γ : Type} [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {lc : BiRegularLC β γ} (hbd : ∀ e ∈ lc.edges, e.src < lc.numLeft ∧ e.dst < lc.numRight)
    (r : ℕ) :
    ((lc.pow r).toPCPGraph.toGraph projectionEval).unsatVal =
      ((LabelCoverRepetition.pow r lc.toPCPGraph).toGraph projectionEval).unsatVal := by
  classical
  have hlen :
      (lc.pow r).edges.length = (LabelCoverRepetition.pow r lc.toPCPGraph).edges.length := by
    rw [pow, length_powEdges, LabelCoverRepetition.length_edges_pow, toPCPGraph]
  have he_rad := powEdges_eq_map_tuples lc.numLeft lc.numRight lc.edges r
  have he_tup := LabelCoverRepetition.edges_pow r lc.toPCPGraph
  have htransfer_lr : ∀ σ : ℕ → (Fin r → β) × (Fin r → γ),
      ∃ τ : ℕ → (Fin r → β) × (Fin r → γ),
        ((lc.pow r).toPCPGraph.toGraph projectionEval).unsatFrac τ =
          ((LabelCoverRepetition.pow r lc.toPCPGraph).toGraph projectionEval).unsatFrac σ := by
    intro σ
    let b0 : Fin r → β := fun _ ↦ Classical.arbitrary β
    let g0 : Fin r → γ := fun _ ↦ Classical.arbitrary γ
    let fL (u : ℕ) : Fin r → β :=
      if h : ∃ t : Fin r → ℕ, (∀ i, t i < lc.numLeft) ∧ radixCode lc.numLeft r t = u then
        (σ (LabelCoverRepetition.tupleCode r h.choose)).1
      else b0
    let fR (w : ℕ) : Fin r → γ :=
      if h : ∃ t : Fin r → ℕ, (∀ i, t i < lc.numRight) ∧ radixCode lc.numRight r t = w then
        (σ (LabelCoverRepetition.tupleCode r h.choose)).2
      else g0
    refine ⟨fun v ↦ (fL v, fR v), ?_⟩
    rw [Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
    change ((lc.pow r).edges.countP _ : ℝ) / ((lc.pow r).edges.length : ℝ) =
      ((LabelCoverRepetition.pow r lc.toPCPGraph).edges.countP _ : ℝ) /
        ((LabelCoverRepetition.pow r lc.toPCPGraph).edges.length : ℝ)
    rw [hlen]
    congr 2
    rw [pow, he_rad, he_tup, toPCPGraph, List.countP_map, List.countP_map]
    refine List.countP_congr fun t ht ↦ ?_
    have htmem : ∀ i, t i ∈ lc.edges := LabelCoverRepetition.mem_tuples.1 ht
    have hL : ∃ s : Fin r → ℕ, (∀ i, s i < lc.numLeft) ∧
        radixCode lc.numLeft r s = radixCode lc.numLeft r (fun i ↦ (t i).src) :=
      ⟨fun i ↦ (t i).src, fun i ↦ (hbd _ (htmem i)).1, rfl⟩
    have hR : ∃ s : Fin r → ℕ, (∀ i, s i < lc.numRight) ∧
        radixCode lc.numRight r s = radixCode lc.numRight r (fun i ↦ (t i).dst) :=
      ⟨fun i ↦ (t i).dst, fun i ↦ (hbd _ (htmem i)).2, rfl⟩
    have hL_eq : hL.choose = fun i ↦ (t i).src :=
      radixCode_inj hL.choose_spec.1 (fun i ↦ (hbd _ (htmem i)).1) hL.choose_spec.2
    have hR_eq : hR.choose = fun i ↦ (t i).dst :=
      radixCode_inj hR.choose_spec.1 (fun i ↦ (hbd _ (htmem i)).2) hR.choose_spec.2
    simp only [Function.comp_apply, LabelCoverRepetition.repEdge, projectionEval, fL, fR,
      dite_eq_left hL, dite_eq_left hR, hL_eq, hR_eq]
    exact Iff.rfl
  have htransfer_rl : ∀ τ : ℕ → (Fin r → β) × (Fin r → γ),
      ∃ σ : ℕ → (Fin r → β) × (Fin r → γ),
        ((LabelCoverRepetition.pow r lc.toPCPGraph).toGraph projectionEval).unsatFrac σ =
          ((lc.pow r).toPCPGraph.toGraph projectionEval).unsatFrac τ := by
    intro τ
    let σ (v : ℕ) : (Fin r → β) × (Fin r → γ) :=
      let t := LabelCoverRepetition.tupleDecode r v
      ((τ (radixCode lc.numLeft r t)).1, (τ (radixCode lc.numRight r t)).2)
    refine ⟨σ, ?_⟩
    rw [Graph.unsatFrac_toGraph, Graph.unsatFrac_toGraph]
    change ((LabelCoverRepetition.pow r lc.toPCPGraph).edges.countP _ : ℝ) /
        ((LabelCoverRepetition.pow r lc.toPCPGraph).edges.length : ℝ) =
      ((lc.pow r).edges.countP _ : ℝ) / ((lc.pow r).edges.length : ℝ)
    rw [hlen]
    congr 2
    rw [pow, he_rad, he_tup, toPCPGraph, List.countP_map, List.countP_map]
    refine List.countP_congr fun t _ ↦ ?_
    simp only [Function.comp_apply, LabelCoverRepetition.repEdge, projectionEval, σ,
      LabelCoverRepetition.tupleDecode_tupleCode]
  refine le_antisymm ?_ ?_
  · refine (ConstraintGraph.le_unsatVal_iff _).2 fun σ ↦ ?_
    obtain ⟨τ, hτ⟩ := htransfer_lr σ
    rw [← hτ]
    exact ConstraintGraph.unsatVal_le _ τ
  · refine (ConstraintGraph.le_unsatVal_iff _).2 fun τ ↦ ?_
    obtain ⟨σ, hσ⟩ := htransfer_rl τ
    rw [← hσ]
    exact ConstraintGraph.unsatVal_le _ σ

theorem satisfiable_pow_iff {β γ : Type} [DecidableEq γ] [Nonempty β] [Nonempty γ]
    {lc : BiRegularLC β γ} (hbd : ∀ e ∈ lc.edges, e.src < lc.numLeft ∧ e.dst < lc.numRight)
    (r : ℕ) :
    ((lc.pow r).toPCPGraph.toGraph projectionEval).Satisfiable ↔
      ((LabelCoverRepetition.pow r lc.toPCPGraph).toGraph projectionEval).Satisfiable := by
  rw [← ConstraintGraph.unsatVal_eq_zero_iff, ← ConstraintGraph.unsatVal_eq_zero_iff,
    unsatVal_pow_eq hbd r]

private theorem isPolyTime_findRepair (proj : PCPAlpha × PCPAlpha → PCPAlpha) :
    ∀ l : List (PCPAlpha × PCPAlpha),
      ComputableInPolyTime
        (fun R : PCPAlpha → PCPAlpha → Bool ↦
          proj ((l.find? fun q ↦ R q.1 q.2).getD (pcpSymA, pcpSymA)))
        encConstraintTable encPCPAlpha
  | [] => .const (proj (pcpSymA, pcpSymA))
  | q :: qs => by
    have hq : ComputableInPolyTime (fun R : PCPAlpha → PCPAlpha → Bool ↦ R q.1 q.2)
        encConstraintTable encBool :=
      (ComputableInPolyTime.pi_apply (encPi encBool) q.1).trans
        (ComputableInPolyTime.pi_apply encBool q.2)
    have ih := isPolyTime_findRepair proj qs
    have heq : (fun R : PCPAlpha → PCPAlpha → Bool ↦
        proj (((q :: qs).find? fun r ↦ R r.1 r.2).getD (pcpSymA, pcpSymA))) =
        fun R ↦ if R q.1 q.2 then proj q else
          proj ((qs.find? fun r ↦ R r.1 r.2).getD (pcpSymA, pcpSymA)) := by
      funext R
      simp only [List.find?_cons]
      cases R q.1 q.2 <;> simp
    rw [heq]
    exact ComputableInPolyTime.ite' hq (.const (proj q)) ih

theorem isPolyTime_ofRegularTwoCSP :
    ComputableInPolyTime ofRegularTwoCSP
      (Graph.encoding encConstraintTable) (encoding encPCPAlpha) := by
  have htest : ComputableInPolyTime
      (fun R : PCPAlpha → PCPAlpha → Bool ↦ !(allPCPPairs.any fun p ↦ R p.1 p.2))
      encConstraintTable encBool := by
    have hany : ComputableInPolyTime
        (fun R : PCPAlpha → PCPAlpha → Bool ↦ allPCPPairs.any fun p ↦ R p.1 p.2)
        encConstraintTable encBool :=
      ComputableInPolyTime.anyConst allPCPPairs fun p _ ↦
        (ComputableInPolyTime.pi_apply (encPi encBool) p.1).trans
          (ComputableInPolyTime.pi_apply encBool p.2)
    exact hany.trans (ComputableInPolyTime.of_finite Bool.not)
  have hrep : ∀ proj : PCPAlpha × PCPAlpha → PCPAlpha,
      ComputableInPolyTime
        (fun R : PCPAlpha → PCPAlpha → Bool ↦
          fun p : PCPAlpha × PCPAlpha ↦
            proj (LabelCoverIncidence.repair allPCPPairs (pcpSymA, pcpSymA) R p))
        encConstraintTable (encPi encPCPAlpha) := by
    intro proj
    refine ComputableInPolyTime.pi fun p ↦ ?_
    have hp : ComputableInPolyTime (fun R : PCPAlpha → PCPAlpha → Bool ↦ R p.1 p.2)
        encConstraintTable encBool :=
      (ComputableInPolyTime.pi_apply (encPi encBool) p.1).trans
        (ComputableInPolyTime.pi_apply encBool p.2)
    have hfind := isPolyTime_findRepair proj allPCPPairs
    have heq : (fun R : PCPAlpha → PCPAlpha → Bool ↦
        proj (LabelCoverIncidence.repair allPCPPairs (pcpSymA, pcpSymA) R p)) =
        fun R ↦ if R p.1 p.2 then proj p else
          proj ((allPCPPairs.find? fun q ↦ R q.1 q.2).getD (pcpSymA, pcpSymA)) := by
      funext R
      unfold LabelCoverIncidence.repair
      cases R p.1 p.2 <;> simp
    rw [heq]
    exact ComputableInPolyTime.ite' hp (.const (proj p)) hfind
  have hblock : ComputableInPolyTime
      (fun p : Edge (PCPAlpha → PCPAlpha → Bool) × ℕ ↦
        LabelCoverIncidence.block allPCPPairs (pcpSymA, pcpSymA) p.1 p.2)
      (encPair (Edge.encoding encConstraintTable) encUnary)
      (encList (Edge.encoding (encPi encPCPAlpha))) := by
    unfold LabelCoverIncidence.block
    have he1 := ComputableInPolyTime.fst
      (Edge.encoding (encConstraintTable (α := PCPAlpha))) encUnary
    have hi := ComputableInPolyTime.snd
      (Edge.encoding (encConstraintTable (α := PCPAlpha))) encUnary
    have hcon := Edge.isPolyTime_constraint he1
    exact (Edge.isPolyTime_mk hi (Edge.isPolyTime_src he1) (hcon.trans (hrep Prod.fst))).cons'
      ((Edge.isPolyTime_mk hi (Edge.isPolyTime_dst he1) (hcon.trans (hrep Prod.snd))).cons'
        (.const []))
  have hinc_edges : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        (LabelCoverIncidence.incidence allPCPPairs (pcpSymA, pcpSymA) g).edges)
      (Graph.encoding encConstraintTable) (encList (Edge.encoding (encPi encPCPAlpha))) := by
    have hzip : ∀ g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool),
        g.edges.zipIdx = (List.range g.edges.length).map fun i ↦
          (g.edges.getD i ⟨0, 0, fun _ _ ↦ false⟩, i) := by
      intro g
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp only [List.length_zipIdx] at hi
      simp [List.getD_eq_getElem?_getD, hi]
    have heq : (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        (LabelCoverIncidence.incidence allPCPPairs (pcpSymA, pcpSymA) g).edges) =
        fun g ↦ (List.range g.edges.length).flatMap fun i ↦
          LabelCoverIncidence.block allPCPPairs (pcpSymA, pcpSymA)
            (g.edgeAt (fun _ _ ↦ false) i) i := by
      funext g
      simp only [LabelCoverIncidence.incidence, hzip, List.flatMap_map, Graph.edgeAt]
    rw [heq]
    have hg : ComputableInPolyTime
        (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦ g)
        (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
    have hrange : ComputableInPolyTime
        (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦ List.range g.edges.length)
        (Graph.encoding encConstraintTable) (encList encUnary) :=
      ((Graph.isPolyTime_edges hg).trans (ComputableInPolyTime.length_list _)).trans
        ComputableInPolyTime.range
    have hcall : ComputableInPolyTime
        (fun p : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) × ℕ ↦
          LabelCoverIncidence.block allPCPPairs (pcpSymA, pcpSymA)
            (p.1.edgeAt (fun _ _ ↦ false) p.2) p.2)
        (encPair (Graph.encoding encConstraintTable) encUnary)
        (encList (Edge.encoding (encPi encPCPAlpha))) :=
      ((Graph.isPolyTime_edgeAt
          (ComputableInPolyTime.fst (Graph.encoding encConstraintTable) encUnary)
          (ComputableInPolyTime.snd (Graph.encoding encConstraintTable) encUnary)
          (fun _ _ ↦ false)).prod
        (ComputableInPolyTime.snd (Graph.encoding encConstraintTable) encUnary)).trans hblock
    exact ComputableInPolyTime.flatMapWithInput hrange hcall
  have hg : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦ g)
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
  have hcond : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        g.edges.any fun e ↦ !(allPCPPairs.any fun p ↦ e.constraint p.1 p.2))
      (Graph.encoding encConstraintTable) encBool :=
    ComputableInPolyTime.anyWithInput (Graph.isPolyTime_edges hg)
      ((Edge.isPolyTime_constraint
        (ComputableInPolyTime.snd (Graph.encoding encConstraintTable)
          (Edge.encoding encConstraintTable))).trans htest)
  have hmain : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        (⟨g.edges.length, g.vertices,
          (LabelCoverIncidence.incidence allPCPPairs (pcpSymA, pcpSymA) g).edges⟩ :
            BiRegularLC (PCPAlpha × PCPAlpha) PCPAlpha))
      (Graph.encoding encConstraintTable) (encoding encPCPAlpha) := by
    have hpair := ((Graph.isPolyTime_edges hg).trans (ComputableInPolyTime.length_list _)).prod
      ((Graph.isPolyTime_vertices hg).prod hinc_edges)
    exact hpair.of_enc_eq fun _ ↦ rfl
  unfold ofRegularTwoCSP
  exact ComputableInPolyTime.ite' hcond (.const (contradictionGadget dReg pcpSymA pcpSymB)) hmain

theorem isPolyTime_pow {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) (r : ℕ) :
    ComputableInPolyTime (pow (β := β) (γ := γ) r)
      (encoding encG) (encoding (encPi encG)) := by
  have hunpack : ComputableInPolyTime
      (fun lc : BiRegularLC β γ ↦ (lc.numLeft, (lc.numRight, lc.edges)))
      (encoding encG)
      (encPair encUnary (encPair encUnary (encList (Edge.encoding (encPi encG))))) :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hL : ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.numLeft)
      (encoding encG) encUnary := hunpack.fst'
  have hR : ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.numRight)
      (encoding encG) encUnary := hunpack.snd'.fst'
  have hE : ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.edges)
      (encoding encG) (encList (Edge.encoding (encPi encG))) := hunpack.snd'.snd'
  have hpowE : ∀ k : ℕ,
      ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ powEdges lc.numLeft lc.numRight k lc.edges)
        (encoding encG) (encList (Edge.encoding (encPi (encPi encG)))) := by
    intro k
    induction k with
    | zero => exact .const _
    | succ k ih =>
      let encP := encPair (encoding (β := β) encG) (Edge.encoding (encPi (Index := β) encG))
      let encQ := encPair encP
        (Edge.encoding (encPi (Index := Fin k → β) (encPi (Index := Fin k) encG)))
      have hlc : ComputableInPolyTime (fun q : (BiRegularLC β γ × Edge (β → γ)) ×
          Edge ((Fin k → β) → Fin k → γ) ↦ q.1.1) encQ (encoding encG) :=
        (ComputableInPolyTime.fst encP _).trans (ComputableInPolyTime.fst (encoding encG) _)
      have hd : ComputableInPolyTime (fun q : (BiRegularLC β γ × Edge (β → γ)) ×
          Edge ((Fin k → β) → Fin k → γ) ↦ q.1.2) encQ (Edge.encoding (encPi encG)) :=
        (ComputableInPolyTime.fst encP _).trans (ComputableInPolyTime.snd (encoding encG) _)
      have he : ComputableInPolyTime (fun q : (BiRegularLC β γ × Edge (β → γ)) ×
          Edge ((Fin k → β) → Fin k → γ) ↦ q.2) encQ (Edge.encoding (encPi (encPi encG))) :=
        ComputableInPolyTime.snd encP _
      have hsrc : ComputableInPolyTime (fun q : (BiRegularLC β γ × Edge (β → γ)) ×
          Edge ((Fin k → β) → Fin k → γ) ↦ q.1.2.src + q.1.1.numLeft * q.2.src) encQ encUnary :=
        ComputableInPolyTime.unary_add' (Edge.isPolyTime_src hd)
          (ComputableInPolyTime.unary_mul' (hlc.trans hL) (Edge.isPolyTime_src he))
      have hdst : ComputableInPolyTime (fun q : (BiRegularLC β γ × Edge (β → γ)) ×
          Edge ((Fin k → β) → Fin k → γ) ↦ q.1.2.dst + q.1.1.numRight * q.2.dst) encQ encUnary :=
        ComputableInPolyTime.unary_add' (Edge.isPolyTime_dst hd)
          (ComputableInPolyTime.unary_mul' (hlc.trans hR) (Edge.isPolyTime_dst he))
      have hcon : ComputableInPolyTime
          (fun q : (BiRegularLC β γ × Edge (β → γ)) × Edge ((Fin k → β) → Fin k → γ) ↦
            fun a : Fin (k + 1) → β ↦
              Fin.cons (q.1.2.constraint (a 0)) (q.2.constraint (Fin.tail a)))
          encQ (encPi (encPi encG)) := by
        refine ComputableInPolyTime.pi fun a ↦ ComputableInPolyTime.pi fun i ↦ ?_
        refine Fin.cases ?_ ?_ i
        · exact (Edge.isPolyTime_constraint hd).trans (ComputableInPolyTime.pi_apply encG (a 0))
        · intro j
          exact (Edge.isPolyTime_constraint he).trans
            ((ComputableInPolyTime.pi_apply (encPi encG) (Fin.tail a)).trans
              (ComputableInPolyTime.pi_apply encG j))
      have hcons : ComputableInPolyTime
          (fun q : (BiRegularLC β γ × Edge (β → γ)) × Edge ((Fin k → β) → Fin k → γ) ↦
            consRadixEdge q.1.1.numLeft q.1.1.numRight q.1.2 q.2)
          encQ (Edge.encoding (encPi (encPi encG))) :=
        Edge.isPolyTime_mk hsrc hdst hcon
      have hinner : ComputableInPolyTime
          (fun p : BiRegularLC β γ × Edge (β → γ) ↦
            (powEdges p.1.numLeft p.1.numRight k p.1.edges).map
              (consRadixEdge p.1.numLeft p.1.numRight p.2))
          encP (encList (Edge.encoding (encPi (encPi encG)))) :=
        ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.fst (encoding encG) _).trans ih)
          hcons
      exact ComputableInPolyTime.flatMapWithInput hE hinner
  have hpair := (hL.trans (ComputableInPolyTime.unary_pow r)).prod
    ((hR.trans (ComputableInPolyTime.unary_pow r)).prod (hpowE r))
  exact hpair.of_enc_eq fun _ ↦ rfl

theorem isPolyTime_numLeft {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) :
    ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.numLeft) (encoding encG) encUnary :=
  (ComputableInPolyTime.of_eq (encIn := encoding encG)
    (encOut := encPair encUnary (encPair encUnary (encList (Edge.encoding (encPi encG)))))
    (f := fun lc : BiRegularLC β γ ↦ (lc.numLeft, (lc.numRight, lc.edges))) fun _ ↦ rfl).fst'

theorem isPolyTime_numRight {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) :
    ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.numRight) (encoding encG) encUnary :=
  (ComputableInPolyTime.of_eq (encIn := encoding encG)
    (encOut := encPair encUnary (encPair encUnary (encList (Edge.encoding (encPi encG)))))
    (f := fun lc : BiRegularLC β γ ↦ (lc.numLeft, (lc.numRight, lc.edges))) fun _ ↦ rfl).snd'.fst'

theorem isPolyTime_edges {β γ : Type} [Fintype β] (encG : γ ↪ List Bool) :
    ComputableInPolyTime (fun lc : BiRegularLC β γ ↦ lc.edges) (encoding encG)
      (encList (Edge.encoding (encPi encG))) :=
  (ComputableInPolyTime.of_eq (encIn := encoding encG)
    (encOut := encPair encUnary (encPair encUnary (encList (Edge.encoding (encPi encG)))))
    (f := fun lc : BiRegularLC β γ ↦ (lc.numLeft, (lc.numRight, lc.edges))) fun _ ↦ rfl).snd'.snd'

end BiRegularLC

/-- Polynomial-time reduction from `SAT` to dense `(2 ^ r, (2 * dReg) ^ r)`-bi-regular Label Cover
over left alphabet `Fin r → PCPAlpha × PCPAlpha` and right alphabet `Fin r → PCPAlpha`. -/
noncomputable def satToBiRegularLC (r : ℕ) (φ : CNF ℕ) :
    BiRegularLC (Fin r → PCPAlpha × PCPAlpha) (Fin r → PCPAlpha) :=
  (BiRegularLC.ofRegularTwoCSP (satToRegularTwoCSP φ)).pow r

theorem computableInPolyTime_satToBiRegularLC (r : ℕ) :
    ComputableInPolyTime (satToBiRegularLC r) encCNF
      (BiRegularLC.encoding (encPi encPCPAlpha)) :=
  (computableInPolyTime_satToRegularTwoCSP.trans BiRegularLC.isPolyTime_ofRegularTwoCSP).trans
    (BiRegularLC.isPolyTime_pow encPCPAlpha r)

theorem isBiRegular_satToBiRegularLC (r : ℕ) (φ : CNF ℕ) :
    (satToBiRegularLC r φ).IsBiRegular (2 ^ r) ((2 * dReg) ^ r) :=
  BiRegularLC.isBiRegular_pow
    (BiRegularLC.isBiRegular_ofRegularTwoCSP
      (wellFormed_satToRegularTwoCSP φ) (vertices_pos_satToRegularTwoCSP φ)
      (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
      (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu)) r

theorem satisfiable_satToBiRegularLC_of_sat (r : ℕ) {φ : CNF ℕ} (hφ : φ.Satisfiable) :
    ((satToBiRegularLC r φ).toPCPGraph.toGraph projectionEval).Satisfiable := by
  have hbase_reg := BiRegularLC.isBiRegular_ofRegularTwoCSP
    (wellFormed_satToRegularTwoCSP φ) (vertices_pos_satToRegularTwoCSP φ)
    (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
    (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu)
  have hsat_base := BiRegularLC.satisfiable_ofRegularTwoCSP
    ((satisfiable_satToRegularTwoCSP_iff φ).2 hφ)
  exact (BiRegularLC.satisfiable_pow_iff hbase_reg.2.2.1 r).2
    (LabelCoverRepetition.satisfiable_pow r hsat_base)

/-- **Dense bi-regular small-soundness Label Cover**: For every `δ > 0`, there exists a fixed
repetition count `r ≥ 1` such that `satToBiRegularLC r` is a polynomial-time reduction from `SAT`
to dense `(2 ^ r, (2 * dReg) ^ r)`-bi-regular Label Cover with perfect completeness and soundness
at most `δ`. -/
theorem exists_satToBiRegularLC {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, 1 ≤ r ∧
      (∀ φ : CNF ℕ, (satToBiRegularLC r φ).IsBiRegular (2 ^ r) ((2 * dReg) ^ r)) ∧
      (∀ φ : CNF ℕ, φ.Satisfiable →
        ((satToBiRegularLC r φ).toPCPGraph.toGraph projectionEval).Satisfiable) ∧
      (∀ φ : CNF ℕ, ¬ φ.Satisfiable →
        1 - ((satToBiRegularLC r φ).toPCPGraph.toGraph projectionEval).unsatVal ≤ δ) := by
  set c : ℝ := 1 - (epsReg / 2) ^ 3 / 6000 with hc_def
  have heps0 : 0 < epsReg := epsReg_pos
  have heps1 : epsReg ≤ 1 := epsReg_le_one
  have hc0 : 0 ≤ c := by
    have hcube : (epsReg / 2) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [hc_def]; linarith
  have hc1 : c < 1 := by
    have hcube : 0 < (epsReg / 2) ^ 3 := by positivity
    rw [hc_def]; linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hc1
  refine ⟨21 * (n + 1), by omega, fun φ ↦ isBiRegular_satToBiRegularLC _ φ,
    fun φ hφ ↦ satisfiable_satToBiRegularLC_of_sat _ hφ, fun φ hφ ↦ ?_⟩
  have hbase_reg := BiRegularLC.isBiRegular_ofRegularTwoCSP
    (wellFormed_satToRegularTwoCSP φ) (vertices_pos_satToRegularTwoCSP φ)
    (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
    (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu)
  have hnopar := BiRegularLC.noParallelEdges_ofRegularTwoCSP (isLoopless_satToRegularTwoCSP φ)
  have hunsat : epsReg / 2 ≤
      ((BiRegularLC.ofRegularTwoCSP (satToRegularTwoCSP φ)).toPCPGraph.toGraph
        projectionEval).unsatVal := by
    have h1 := epsReg_le_unsatVal_satToRegularTwoCSP φ hφ
    have h2 := BiRegularLC.half_unsatVal_le_ofRegularTwoCSP (satToRegularTwoCSP φ)
    linarith
  have hcard2 : 2 ≤ Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hlog : Real.logb 2 (Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha) = 21 := by
    rw [show (Fintype.card (PCPAlpha × PCPAlpha) * Fintype.card PCPAlpha : ℝ) = 2 ^ (21 : ℝ) by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
      norm_num]
    exact Real.logb_rpow (by norm_num) (by norm_num)
  have hpow := LabelCoverRepetition.one_sub_unsatVal_pow_le hnopar hcard2 hunsat (21 * (n + 1))
  unfold satToBiRegularLC
  rw [BiRegularLC.unsatVal_pow_eq hbase_reg.2.2.1 (21 * (n + 1))]
  rw [hlog] at hpow
  have hexp : c ^ (((21 * (n + 1) : ℕ) : ℝ) / 21) = c ^ (n + 1) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [← hc_def, hexp] at hpow
  exact hpow.trans ((pow_le_pow_of_le_one hc0 hc1.le (Nat.le_succ n)).trans hn.le)

end Papers.arxiv_2405_18754
