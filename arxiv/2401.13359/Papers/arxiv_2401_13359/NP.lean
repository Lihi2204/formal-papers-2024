module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import PaperLib.Computability.Complexity.MaxWeightMatching
import Mathlib.Data.List.GetD

/-!
# NP Membership of RRP and Restricted Variants

This module proves uniform `NP`-membership of `RRP ΔS σ δ lam` and the restricted classes
`RRP2Switched`, `RRP3Switched`, and `RRPHypercube`.

## Main results

* `Papers.arxiv_2401_13359.RRP_mem_NP`: `RRP ΔS σ δ lam ∈ NP encRRPInstance`.
* `Papers.arxiv_2401_13359.RRP2Switched_mem_NP`: `RRP2Switched H σ dμ Cμ ∈ NP encRRPInstance`.
* `Papers.arxiv_2401_13359.RRP3Switched_mem_NP`: `RRP3Switched H σ Cμ ∈ NP encRRPInstance`.
* `Papers.arxiv_2401_13359.RRPHypercube_mem_NP`: `RRPHypercube μ ∈ NP encRRPInstance`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

attribute [local fun_prop] encStaticLink_u_polyTime encStaticLink_v_polyTime
  encStaticLink_weight_polyTime encStaticLink_mk_polyTime
  encHybridNetwork_numNodes_polyTime encHybridNetwork_staticLinks_polyTime
  encHybridNetwork_numSwitches_polyTime encHybridNetwork_switchLinks_polyTime
  encHybridNetwork_mk_polyTime encDemand_u_polyTime encDemand_v_polyTime
  encDemand_amount_polyTime encDemand_mk_polyTime encRRPInstance_network_polyTime
  encRRPInstance_mu_polyTime encRRPInstance_demands_polyTime encRRPInstance_kappa_polyTime
  encRRPInstance_mk_polyTime encAugmentedStep_next_polyTime encAugmentedStep_isDynamic_polyTime
  encAugmentedStep_mk_polyTime

theorem mem_NP_inter_polyTime {α : Type} {enc : α ↪ List Bool} {A : Set α} {cond : α → Bool}
    (hA : A ∈ NP enc) (hcond : ComputableInPolyTime cond enc encBool) :
    {a | a ∈ A ∧ cond a = true} ∈ NP enc := by
  obtain ⟨p, V, hV, hisV⟩ := mem_NP.mp hA
  refine mem_NP.mpr ⟨p, fun x => cond x.1 && V x, ?_, ?_⟩
  · exact ComputableInPolyTime.bool_and' (hcond.comp (ComputableInPolyTime.fst enc encBits)) hV
  · intro a
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true]
    rw [hisV a]
    constructor
    · rintro ⟨⟨w, hw, hv⟩, hc⟩; exact ⟨w, hw, hc, hv⟩
    · rintro ⟨w, hw, hc, hv⟩; exact ⟨⟨w, hw, hv⟩, hc⟩

private abbrev RRPWitness := List (ℕ × ℕ) × List (List (ℕ × Bool))

private abbrev encRRPWitness : RRPWitness ↪ List Bool :=
  encPair (encList (encPair encNat encNat)) (encList (encList (encPair encNat encBool)))

private def decRRPWitness : Decoder encRRPWitness :=
  Decoder.pair (Decoder.list (Decoder.pair Decoder.nat Decoder.nat))
    (Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.bool)))

/-- Boolean test for `(m : WithTop ℕ) ≤ b`. -/
@[expose]
def leWithTopBool (b : WithTop ℕ) (m : ℕ) : Bool :=
  match b with
  | ⊤ => true
  | (k : ℕ) => decide (m ≤ k)

theorem leWithTopBool_eq_true (b : WithTop ℕ) (m : ℕ) :
    leWithTopBool b m = true ↔ (m : WithTop ℕ) ≤ b := by
  cases b with
  | top => simp [leWithTopBool]
  | coe k => simp [leWithTopBool]

/-- Boolean decision procedure checking `inst.IsWellFormed ΔS`. -/
@[expose]
def checkWellFormed (ΔS : WithTop ℕ) (inst : RRPInstance) : Bool :=
  let G := inst.network
  (G.staticLinks.all fun e =>
    decide (e.u < G.numNodes ∧ e.v < G.numNodes ∧ e.u ≠ e.v ∧ 0 ≤ e.weight)) &&
  decide (G.staticLinks.map StaticLink.pairKey).Nodup &&
  (G.switchLinks.all fun p => decide (p.1 < G.numNodes ∧ p.2 < G.numSwitches)) &&
  ((List.range G.numSwitches).all fun s => decide (2 ≤ G.switchPortDegree s)) &&
  decide (0 ≤ inst.mu) &&
  decide (0 ≤ inst.kappa) &&
  ((List.range G.numNodes).all fun v => leWithTopBool ΔS (G.extPortDegree v)) &&
  (inst.demands.all fun d =>
    decide (d.u < G.numNodes ∧ d.v < G.numNodes ∧ d.u ≠ d.v ∧ 0 < d.amount)) &&
  decide (inst.demands.map fun d => (d.u, d.v)).Nodup

private def checkConfig (G : HybridNetwork) (Nlist : List (ℕ × ℕ)) : Bool :=
  decide Nlist.Nodup &&
  (Nlist.all fun p =>
    decide (p.1 < p.2 ∧ p.2 < G.switchLinks.length ∧
      (G.switchLinks.getD p.1 (0, 0)).2 = (G.switchLinks.getD p.2 (0, 0)).2)) &&
  (Nlist.all fun p1 => Nlist.all fun p2 =>
    decide (p1 = p2 ∨ (p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2)))

private def hasDynBool (G : HybridNetwork) (Nlist : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  Nlist.any fun p =>
    decide (((G.switchLinks.getD p.1 (0, 0)).1 = a ∧ (G.switchLinks.getD p.2 (0, 0)).1 = b) ∨
            ((G.switchLinks.getD p.1 (0, 0)).1 = b ∧ (G.switchLinks.getD p.2 (0, 0)).1 = a))

private def hasStatBool (G : HybridNetwork) (a b : ℕ) : Bool :=
  G.staticLinks.any fun e =>
    decide ((e.u = a ∧ e.v = b) ∨ (e.u = b ∧ e.v = a))

private def stepCost (G : HybridNetwork) (μ : ℚ) (prev : ℕ) (s : ℕ × Bool) : ℚ :=
  if s.2 then μ else (G.staticLinkWeight? prev s.1).getD 0

private def pathWeightBool (G : HybridNetwork) (μ : ℚ) (u : ℕ) (p : List (ℕ × Bool)) : ℚ :=
  ((List.range p.length).map fun k =>
    stepCost G μ (if k == 0 then u else (p.getD (k - 1) (0, false)).1)
      (p.getD k (0, false))).sum

private def checkOnePath (σ δ lam : WithTop ℕ) (G : HybridNetwork) (Nlist : List (ℕ × ℕ))
    (u v : ℕ) (p : List (ℕ × Bool)) : Bool :=
  let endOk := match p.getLast? with
    | none => decide (u = v)
    | some last => decide (last.1 = v)
  let stepsOk := (List.range p.length).all fun k =>
    let prev := if k == 0 then u else (p.getD (k - 1) (0, false)).1
    let cur := p.getD k (0, false)
    if cur.2 then hasDynBool G Nlist prev cur.1 else hasStatBool G prev cur.1
  let altCount := ((List.range p.length).filter fun k =>
    decide (0 < k) && ((p.getD (k - 1) (0, false)).2 != (p.getD k (0, false)).2)).length
  let dynCount := (p.filter Prod.snd).length
  endOk && stepsOk && leWithTopBool σ altCount && leWithTopBool δ dynCount &&
    leWithTopBool lam p.length

private def checkRRP (ΔS σ δ lam : WithTop ℕ) (x : RRPInstance × RRPWitness) : Bool :=
  let inst := x.1
  let Nlist := x.2.1
  let paths := x.2.2
  checkWellFormed ΔS inst &&
  checkConfig inst.network Nlist &&
  decide (paths.length = inst.demands.length) &&
  ((List.range inst.demands.length).all fun idx =>
    let d := inst.demands.getD idx ⟨0, 0, 0⟩
    checkOnePath σ δ lam inst.network Nlist d.u d.v (paths.getD idx [])) &&
  decide ((((List.range inst.demands.length).map fun idx =>
    let d := inst.demands.getD idx ⟨0, 0, 0⟩
    d.amount * pathWeightBool inst.network inst.mu d.u (paths.getD idx [])).sum) ≤ inst.kappa)

private theorem toSteps_isValid_iff (G : HybridNetwork) (Nlist : List (ℕ × ℕ)) (u v : ℕ)
    (p : List (ℕ × Bool)) :
    (checkOnePath ⊤ ⊤ ⊤ G Nlist u v p = true) ↔
      FlowPath.IsValid G Nlist.toFinset u v (p.map fun s => ⟨s.1, s.2⟩) := by
  have haux : ∀ (u : ℕ) (p : List (ℕ × Bool)),
      ((match p.getLast? with | none => decide (u = v) | some last => decide (last.1 = v)) &&
       ((List.range p.length).all fun k =>
         let prev := if k == 0 then u else (p.getD (k - 1) (0, false)).1
         let cur := p.getD k (0, false)
         if cur.2 then hasDynBool G Nlist prev cur.1 else hasStatBool G prev cur.1)) = true ↔
      FlowPath.IsValid G Nlist.toFinset u v (p.map fun s => ⟨s.1, s.2⟩) := by
    intro u p
    induction p generalizing u with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, FlowPath.isValid_cons, List.length_cons,
        List.all_eq_true,
        List.mem_range, Bool.and_eq_true]
      have hlast : (match (s :: rest).getLast? with
          | none => decide (u = v) | some last => decide (last.1 = v)) =
          (match rest.getLast? with
          | none => decide (s.1 = v) | some last => decide (last.1 = v)) := by
        cases rest with
        | nil => simp
        | cons h t => simp [List.getLast?_eq_some_getLast]
      rw [hlast]
      have hstep0 :
          (if s.2 then hasDynBool G Nlist u s.1 else hasStatBool G u s.1) = true ↔
          (if s.2 then G.HasDynamicLink Nlist.toFinset u s.1
           else ∃ w, G.HasStaticLink u s.1 w) := by
        cases s.2 <;> simp [hasDynBool, hasStatBool, HybridNetwork.hasDynamicLink_iff,
          HybridNetwork.hasStaticLink_iff]
      have hall :
          (∀ k < rest.length + 1,
            (let prev := if k == 0 then u else ((s :: rest).getD (k - 1) (0, false)).1
             let cur := (s :: rest).getD k (0, false)
             if cur.2 then hasDynBool G Nlist prev cur.1 else hasStatBool G prev cur.1) = true) ↔
          ((if s.2 then hasDynBool G Nlist u s.1 else hasStatBool G u s.1) = true ∧
           ∀ k < rest.length,
            (let prev := if k == 0 then s.1 else (rest.getD (k - 1) (0, false)).1
             let cur := rest.getD k (0, false)
             if cur.2 then hasDynBool G Nlist prev cur.1 else hasStatBool G prev cur.1) =
               true) := by
        constructor
        · intro h
          refine ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩
          have hk' := h (k + 1) (by omega)
          cases k <;> simpa using hk'
        · rintro ⟨h0, hr⟩ k hk
          cases k with
          | zero => simpa using h0
          | succ k' =>
            have := hr k' (by omega)
            cases k' <;> simpa using this
      rw [hall, ← ih s.1, hstep0]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
      tauto
  simp only [checkOnePath, leWithTopBool, Bool.and_true]
  exact haux u p

private theorem filter_range_succ_length (n : ℕ) (f : ℕ → Bool) :
    ((List.range (n + 1)).filter f).length =
      (if f 0 then 1 else 0) + ((List.range n).filter fun k => f (k + 1)).length := by
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_map]
  have hcomp : f ∘ Nat.succ = fun k => f (k + 1) := rfl
  rw [hcomp]
  cases f 0 <;> simp [List.length_map, Nat.add_comm]

private theorem altCount_eq_alternations (p : List (ℕ × Bool)) :
    ((List.range p.length).filter fun k =>
      decide (0 < k) && ((p.getD (k - 1) (0, false)).2 != (p.getD k (0, false)).2)).length =
      FlowPath.alternations (p.map fun s => ⟨s.1, s.2⟩) := by
  induction p with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      simp only [List.map_cons, FlowPath.alternations_cons_cons, List.length_cons] at ih ⊢
      rw [← ih, filter_range_succ_length, filter_range_succ_length, filter_range_succ_length]
      simp only [Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      have h0 : (decide (0 < 1) && (((a :: b :: rest').getD 0 (0, false)).2 !=
          ((a :: b :: rest').getD 1 (0, false)).2)) = (a.2 != b.2) := by simp
      rw [h0]
      have htail : (List.range rest'.length).filter
          (fun x => decide (0 < x + 1 + 1) &&
            (((a :: b :: rest').getD (x + 1 + 1 - 1) (0, false)).2 !=
             ((a :: b :: rest').getD (x + 1 + 1) (0, false)).2)) =
          (List.range rest'.length).filter
          (fun x => decide (0 < x + 1) &&
            (((b :: rest').getD (x + 1 - 1) (0, false)).2 !=
             ((b :: rest').getD (x + 1) (0, false)).2)) := by
        refine List.filter_congr fun x _ => ?_
        simp
      rw [htail]

private theorem pathWeightBool_eq (G : HybridNetwork) (μ : ℚ) (u : ℕ) (p : List (ℕ × Bool)) :
    pathWeightBool G μ u p = FlowPath.weight G μ u (p.map fun s => ⟨s.1, s.2⟩) := by
  induction p generalizing u with
  | nil => simp [pathWeightBool]
  | cons s rest ih =>
    simp only [pathWeightBool, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.sum_cons, FlowPath.weight_cons, ← ih s.1, stepCost]
    congr 1
    congr 1
    refine List.map_congr_left fun k _ => ?_
    cases k <;> simp

private theorem checkOnePath_iff (σ δ lam : WithTop ℕ) (G : HybridNetwork) (Nlist : List (ℕ × ℕ))
    (u v : ℕ) (p : List (ℕ × Bool)) :
    checkOnePath σ δ lam G Nlist u v p = true ↔
      FlowPath.IsValid G Nlist.toFinset u v (p.map fun s => ⟨s.1, s.2⟩) ∧
      FlowPath.SatisfiesBounds σ δ lam (p.map fun s => ⟨s.1, s.2⟩) := by
  have hv := toSteps_isValid_iff G Nlist u v p
  simp only [checkOnePath, leWithTopBool, Bool.and_true] at hv
  simp only [checkOnePath, Bool.and_eq_true, leWithTopBool_eq_true, FlowPath.satisfiesBounds_iff,
    FlowPath.dynamicCount_eq, List.filter_map, List.length_map, altCount_eq_alternations]
  rw [← hv]
  have hd : ((p.filter Prod.snd).length : WithTop ℕ) =
      ((p.filter (AugmentedStep.isDynamic ∘ fun s => ⟨s.1, s.2⟩)).length : WithTop ℕ) := rfl
  rw [hd]
  simp only [Bool.and_eq_true]
  tauto

theorem checkWellFormed_iff (ΔS : WithTop ℕ) (inst : RRPInstance) :
    checkWellFormed ΔS inst = true ↔ inst.IsWellFormed ΔS := by
  simp only [checkWellFormed, RRPInstance.isWellFormed_iff inst, HybridNetwork.isWellFormed_iff,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, leWithTopBool_eq_true]
  tauto

private theorem checkConfig_iff (G : HybridNetwork) (Nlist : List (ℕ × ℕ)) :
    checkConfig G Nlist = true ↔ Nlist.Nodup ∧ G.IsConfiguration Nlist.toFinset := by
  simp only [checkConfig, HybridNetwork.isConfiguration_iff, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨hnd, h1⟩, h2⟩
    exact ⟨hnd, h1, fun p1 hp1 p2 hp2 hne => (h2 p1 hp1 p2 hp2).resolve_left hne⟩
  · rintro ⟨hnd, h1, h2⟩
    refine ⟨⟨hnd, h1⟩, fun p1 hp1 p2 hp2 => ?_⟩
    by_cases heq : p1 = p2
    · exact Or.inl heq
    · exact Or.inr (h2 p1 hp1 p2 hp2 heq)

private theorem computableInPolyTime_leWithTopBool (b : WithTop ℕ) :
    ComputableInPolyTime (leWithTopBool b) encUnary encBool := by
  cases b with
  | top => exact ComputableInPolyTime.const true
  | coe k =>
    change ComputableInPolyTime (fun m : ℕ => decide (m ≤ k)) encUnary encBool
    fun_prop

attribute [local irreducible] encRRPInstance encHybridNetwork encDemand encStaticLink
  encNat encUnary encRat

/-- `checkWellFormed ΔS` is computable in polynomial time. -/
theorem computableInPolyTime_checkWellFormed (ΔS : WithTop ℕ) :
    ComputableInPolyTime (checkWellFormed ΔS) encRRPInstance encBool := by
  have hle_ΔS := computableInPolyTime_leWithTopBool ΔS
  unfold checkWellFormed
  simp only [HybridNetwork.switchPortDegree_eq, HybridNetwork.extPortDegree_eq]
  have hG : ComputableInPolyTime (fun inst : RRPInstance => inst.network)
      encRRPInstance encHybridNetwork := encRRPInstance_network_polyTime ComputableInPolyTime.id'
  have hnodes : ComputableInPolyTime (fun inst : RRPInstance => inst.network.numNodes)
      encRRPInstance encUnary := encHybridNetwork_numNodes_polyTime hG
  have hnodes_b : ComputableInPolyTime (fun inst : RRPInstance => inst.network.numNodes)
      encRRPInstance encNat := ComputableInPolyTime.unary_to_binary.comp' hnodes
  have hsws : ComputableInPolyTime (fun inst : RRPInstance => inst.network.numSwitches)
      encRRPInstance encUnary := encHybridNetwork_numSwitches_polyTime hG
  have hsws_b : ComputableInPolyTime (fun inst : RRPInstance => inst.network.numSwitches)
      encRRPInstance encNat := ComputableInPolyTime.unary_to_binary.comp' hsws
  have hstat : ComputableInPolyTime (fun inst : RRPInstance => inst.network.staticLinks)
      encRRPInstance (encList encStaticLink) := encHybridNetwork_staticLinks_polyTime hG
  have hswl : ComputableInPolyTime (fun inst : RRPInstance => inst.network.switchLinks)
      encRRPInstance (encList (encPair encNat encNat)) := encHybridNetwork_switchLinks_polyTime hG
  have hdem : ComputableInPolyTime (fun inst : RRPInstance => inst.demands)
      encRRPInstance (encList encDemand) := encRRPInstance_demands_polyTime ComputableInPolyTime.id'
  have hc1 : ComputableInPolyTime
      (fun inst : RRPInstance => inst.network.staticLinks.all fun e =>
        decide (e.u < inst.network.numNodes ∧ e.v < inst.network.numNodes ∧
          e.u ≠ e.v ∧ 0 ≤ e.weight)) encRRPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encStaticLink) hstat ?_
    have hn : ComputableInPolyTime (fun p : RRPInstance × StaticLink => p.1.network.numNodes)
        (encPair encRRPInstance encStaticLink) encNat :=
      hnodes_b.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hu : ComputableInPolyTime (fun p : RRPInstance × StaticLink => p.2.u)
        (encPair encRRPInstance encStaticLink) encNat :=
      encStaticLink_u_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hv : ComputableInPolyTime (fun p : RRPInstance × StaticLink => p.2.v)
        (encPair encRRPInstance encStaticLink) encNat :=
      encStaticLink_v_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hw : ComputableInPolyTime (fun p : RRPInstance × StaticLink => p.2.weight)
        (encPair encRRPInstance encStaticLink) encRat :=
      encStaticLink_weight_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hand := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hu hn)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hv hn)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_ne hu hv)
          (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) hw)))
    have hf : (fun p : RRPInstance × StaticLink =>
        decide (p.2.u < p.1.network.numNodes) &&
          (decide (p.2.v < p.1.network.numNodes) &&
            (decide (p.2.u ≠ p.2.v) && decide (0 ≤ p.2.weight)))) =
        (fun p : RRPInstance × StaticLink =>
          decide (p.2.u < p.1.network.numNodes ∧ p.2.v < p.1.network.numNodes ∧
            p.2.u ≠ p.2.v ∧ 0 ≤ p.2.weight)) := funext fun _ => by simp
    exact hf ▸ hand
  have hc2 : ComputableInPolyTime
      (fun inst : RRPInstance =>
        decide (inst.network.staticLinks.map fun e => (min e.u e.v, max e.u e.v)).Nodup)
      encRRPInstance encBool := by
    have hmap : ComputableInPolyTime
        (fun inst : RRPInstance =>
          inst.network.staticLinks.map fun e => (min e.u e.v, max e.u e.v))
        encRRPInstance (encList (encPair encNat encNat)) := by
      refine (ComputableInPolyTime.map (encA := encStaticLink) ?_).comp' hstat
      have hu := encStaticLink_u_polyTime ComputableInPolyTime.id'
      have hv := encStaticLink_v_polyTime ComputableInPolyTime.id'
      have hlt := ComputableInPolyTime.binary_lt' hu hv
      have hmin : ComputableInPolyTime (fun e : StaticLink => min e.u e.v)
          encStaticLink encNat :=
        (funext fun e => by simp only [decide_eq_true_eq]; split_ifs <;> omega :
          (fun e : StaticLink => if decide (e.u < e.v) = true then e.u else e.v) =
          (fun e : StaticLink => min e.u e.v)) ▸
          ComputableInPolyTime.ite hlt hu hv
      have hmax : ComputableInPolyTime (fun e : StaticLink => max e.u e.v)
          encStaticLink encNat :=
        (funext fun e => by simp only [decide_eq_true_eq]; split_ifs <;> omega :
          (fun e : StaticLink => if decide (e.u < e.v) = true then e.v else e.u) =
          (fun e : StaticLink => max e.u e.v)) ▸
          ComputableInPolyTime.ite hlt hv hu
      exact hmin.prod hmax
    exact ComputableInPolyTime.decide_nodup (encA := encPair encNat encNat) hmap
  have hc3 : ComputableInPolyTime
      (fun inst : RRPInstance => inst.network.switchLinks.all fun p =>
        decide (p.1 < inst.network.numNodes ∧ p.2 < inst.network.numSwitches))
      encRRPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encPair encNat encNat) hswl ?_
    have hand := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
        (hnodes_b.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
        (hsws_b.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
    have hf : (fun p : RRPInstance × (ℕ × ℕ) =>
        decide (p.2.1 < p.1.network.numNodes) && decide (p.2.2 < p.1.network.numSwitches)) =
        (fun p : RRPInstance × (ℕ × ℕ) =>
          decide (p.2.1 < p.1.network.numNodes ∧ p.2.2 < p.1.network.numSwitches)) :=
      funext fun _ => by simp
    exact hf ▸ hand
  have hc4 : ComputableInPolyTime
      (fun inst : RRPInstance => (List.range inst.network.numSwitches).all fun s =>
        decide (2 ≤ (inst.network.switchLinks.filter fun p => p.2 == s).length))
      encRRPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp' hsws) ?_
    have hflt : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => q.1.network.switchLinks.filter fun p => p.2 == q.2)
        (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) := by
      refine ComputableInPolyTime.filterWithInput (encA := encPair encNat encNat)
        (hswl.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')) ?_
      have hne : ComputableInPolyTime
          (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => decide (p.2.2 ≠ p.1.2))
          (encPair (encPair encRRPInstance encUnary) (encPair encNat encNat)) encBool :=
        decide_ne (snd' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
      have hnot := bool_not.comp' hne
      have hf : (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => !decide (p.2.2 ≠ p.1.2)) =
          (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => p.2.2 == p.1.2) :=
        funext fun p => by by_cases h : p.2.2 = p.1.2 <;> simp [h]
      exact hf ▸ hnot
    exact unary_le' (const 2) ((length_list (encPair encNat encNat)).comp' hflt)
  have hc5 := rat_le' (const (0 : ℚ)) (encRRPInstance_mu_polyTime id')
  have hc6 := rat_le' (const (0 : ℚ)) (encRRPInstance_kappa_polyTime id')
  have hc7 : ComputableInPolyTime
      (fun inst : RRPInstance => (List.range inst.network.numNodes).all fun v =>
        leWithTopBool ΔS (inst.network.switchLinks.filter fun p => p.1 == v).length)
      encRRPInstance encBool := by
    refine allWithInput (encA := encUnary) (range.comp' hnodes) ?_
    have hflt : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => q.1.network.switchLinks.filter fun p => p.1 == q.2)
        (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) := by
      refine filterWithInput (encA := encPair encNat encNat) (hswl.comp' (fst' id')) ?_
      have hne : ComputableInPolyTime
          (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => decide (p.2.1 ≠ p.1.2))
          (encPair (encPair encRRPInstance encUnary) (encPair encNat encNat)) encBool :=
        decide_ne (fst' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
      have hnot := bool_not.comp' hne
      have hf : (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => !decide (p.2.1 ≠ p.1.2)) =
          (fun p : (RRPInstance × ℕ) × (ℕ × ℕ) => p.2.1 == p.1.2) :=
        funext fun p => by by_cases h : p.2.1 = p.1.2 <;> simp [h]
      exact hf ▸ hnot
    exact hle_ΔS.comp' ((length_list (encPair encNat encNat)).comp' hflt)
  have hc8 : ComputableInPolyTime
      (fun inst : RRPInstance => inst.demands.all fun d =>
        decide (d.u < inst.network.numNodes ∧ d.v < inst.network.numNodes ∧
          d.u ≠ d.v ∧ 0 < d.amount)) encRRPInstance encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encDemand) hdem ?_
    have hn : ComputableInPolyTime (fun p : RRPInstance × Demand => p.1.network.numNodes)
        (encPair encRRPInstance encDemand) encNat :=
      hnodes_b.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
    have hu : ComputableInPolyTime (fun p : RRPInstance × Demand => p.2.u)
        (encPair encRRPInstance encDemand) encNat :=
      encDemand_u_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hv : ComputableInPolyTime (fun p : RRPInstance × Demand => p.2.v)
        (encPair encRRPInstance encDemand) encNat :=
      encDemand_v_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have ha : ComputableInPolyTime (fun p : RRPInstance × Demand => p.2.amount)
        (encPair encRRPInstance encDemand) encRat :=
      encDemand_amount_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hand := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt' hu hn)
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.binary_lt' hv hn)
        (ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_ne hu hv)
          (ComputableInPolyTime.rat_lt' (ComputableInPolyTime.const (0 : ℚ)) ha)))
    have hf : (fun p : RRPInstance × Demand =>
        decide (p.2.u < p.1.network.numNodes) &&
          (decide (p.2.v < p.1.network.numNodes) &&
            (decide (p.2.u ≠ p.2.v) && decide (0 < p.2.amount)))) =
        (fun p : RRPInstance × Demand =>
          decide (p.2.u < p.1.network.numNodes ∧ p.2.v < p.1.network.numNodes ∧
            p.2.u ≠ p.2.v ∧ 0 < p.2.amount)) := funext fun _ => by simp
    exact hf ▸ hand
  have hc9 : ComputableInPolyTime
      (fun inst : RRPInstance => decide (inst.demands.map fun d => (d.u, d.v)).Nodup)
      encRRPInstance encBool := by
    have hmap : ComputableInPolyTime
        (fun inst : RRPInstance => inst.demands.map fun d => (d.u, d.v))
        encRRPInstance (encList (encPair encNat encNat)) :=
      (ComputableInPolyTime.map (encA := encDemand)
        ((encDemand_u_polyTime ComputableInPolyTime.id').prod
          (encDemand_v_polyTime ComputableInPolyTime.id'))).comp' hdem
    exact ComputableInPolyTime.decide_nodup (encA := encPair encNat encNat) hmap
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and'
              (ComputableInPolyTime.bool_and'
                (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8) hc9

private theorem computableInPolyTime_checkConfig :
    ComputableInPolyTime (fun x : HybridNetwork × List (ℕ × ℕ) => checkConfig x.1 x.2)
      (encPair encHybridNetwork (encList (encPair encNat encNat))) encBool := by
  unfold checkConfig
  let encCfg := encPair encHybridNetwork (encList (encPair encNat encNat))
  let encCfgP := encPair encCfg (encPair encNat encNat)
  have hN : ComputableInPolyTime (fun x : HybridNetwork × List (ℕ × ℕ) => x.2)
      encCfg (encList (encPair encNat encNat)) := snd' id'
  have hc1 := decide_nodup (encA := encPair encNat encNat) hN
  have hc2 : ComputableInPolyTime
      (fun x : HybridNetwork × List (ℕ × ℕ) => x.2.all fun p =>
        decide (p.1 < p.2 ∧ p.2 < x.1.switchLinks.length ∧
          (x.1.switchLinks.getD p.1 (0, 0)).2 = (x.1.switchLinks.getD p.2 (0, 0)).2))
      encCfg encBool := by
    refine allWithInput (encA := encPair encNat encNat) hN ?_
    have hp1 : ComputableInPolyTime (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.1)
        encCfgP encNat := fst' (snd' id')
    have hp2 : ComputableInPolyTime (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) => q.2.2)
        encCfgP encNat := snd' (snd' id')
    have hswl : ComputableInPolyTime
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) => q.1.1.switchLinks)
        encCfgP (encList (encPair encNat encNat)) :=
      encHybridNetwork_switchLinks_polyTime (fst' (fst' id'))
    have hlen_b := unary_to_binary.comp' ((length_list (encPair encNat encNat)).comp' hswl)
    have hget1 := snd' (listGetDWithInput (encA := encPair encNat encNat) (fallback := (0, 0)) hswl
      (binary_min_unary' ((length_list (encPair encNat encNat)).comp' hswl) hp1))
    have hget2 := snd' (listGetDWithInput (encA := encPair encNat encNat) (fallback := (0, 0)) hswl
      (binary_min_unary' ((length_list (encPair encNat encNat)).comp' hswl) hp2))
    have heq_g : ∀ (l : List (ℕ × ℕ)) (i : ℕ), l.getD (min l.length i) (0, 0) = l.getD i (0, 0) :=
      fun l i => by
        by_cases h : i < l.length
        · rw [Nat.min_eq_right (le_of_lt h)]
        · rw [Nat.min_eq_left (le_of_not_gt h), List.getD_eq_default _ _ (le_refl _),
            List.getD_eq_default _ _ (le_of_not_gt h)]
    have hget1' : ComputableInPolyTime
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          (q.1.1.switchLinks.getD q.2.1 (0, 0)).2) encCfgP encNat :=
      (funext fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        congrArg Prod.snd (heq_g q.1.1.switchLinks q.2.1)) ▸ hget1
    have hget2' : ComputableInPolyTime
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          (q.1.1.switchLinks.getD q.2.2 (0, 0)).2) encCfgP encNat :=
      (funext fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        congrArg Prod.snd (heq_g q.1.1.switchLinks q.2.2)) ▸ hget2
    have h3 : ComputableInPolyTime
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          decide ((q.1.1.switchLinks.getD q.2.1 (0, 0)).2 =
            (q.1.1.switchLinks.getD q.2.2 (0, 0)).2)) encCfgP encBool :=
      (funext fun _ => by simp :
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          !decide ((q.1.1.switchLinks.getD q.2.1 (0, 0)).2 ≠
            (q.1.1.switchLinks.getD q.2.2 (0, 0)).2)) =
        (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
          decide ((q.1.1.switchLinks.getD q.2.1 (0, 0)).2 =
            (q.1.1.switchLinks.getD q.2.2 (0, 0)).2))) ▸
        (bool_not.comp' (decide_ne hget1' hget2'))
    have hand := bool_and' (binary_lt' hp1 hp2) (bool_and' (binary_lt' hp2 hlen_b) h3)
    exact (funext fun _ => by simp :
      (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 < q.2.2) && (decide (q.2.2 < q.1.1.switchLinks.length) &&
          decide ((q.1.1.switchLinks.getD q.2.1 (0, 0)).2 =
            (q.1.1.switchLinks.getD q.2.2 (0, 0)).2))) =
      (fun q : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.2.1 < q.2.2 ∧ q.2.2 < q.1.1.switchLinks.length ∧
          (q.1.1.switchLinks.getD q.2.1 (0, 0)).2 =
            (q.1.1.switchLinks.getD q.2.2 (0, 0)).2))) ▸ hand
  have hc3 : ComputableInPolyTime
      (fun x : HybridNetwork × List (ℕ × ℕ) => x.2.all fun p1 => x.2.all fun p2 =>
        decide (p1 = p2 ∨ (p1.1 ≠ p2.1 ∧ p1.1 ≠ p2.2 ∧ p1.2 ≠ p2.1 ∧ p1.2 ≠ p2.2)))
      encCfg encBool := by
    refine allWithInput (encA := encPair encNat encNat) hN ?_
    refine allWithInput (encA := encPair encNat encNat) (hN.comp' (fst' id')) ?_
    have hp1 : ComputableInPolyTime
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
        (encPair encCfgP (encPair encNat encNat)) (encPair encNat encNat) := snd' (fst' id')
    have hp2 : ComputableInPolyTime
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2)
        (encPair encCfgP (encPair encNat encNat)) (encPair encNat encNat) := snd' id'
    have heq : ComputableInPolyTime
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => decide (q.1.2 = q.2))
        (encPair encCfgP (encPair encNat encNat)) encBool :=
      (funext fun _ => by simp :
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          !decide (q.1.2 ≠ q.2)) =
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => decide (q.1.2 = q.2))) ▸
        (bool_not.comp' (decide_ne hp1 hp2))
    have hdisj := bool_and' (decide_ne (fst' hp1) (fst' hp2))
      (bool_and' (decide_ne (fst' hp1) (snd' hp2))
        (bool_and' (decide_ne (snd' hp1) (fst' hp2)) (decide_ne (snd' hp1) (snd' hp2))))
    exact (funext fun _ => by simp :
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.1.2 = q.2) || (decide (q.1.2.1 ≠ q.2.1) && (decide (q.1.2.1 ≠ q.2.2) &&
          (decide (q.1.2.2 ≠ q.2.1) && decide (q.1.2.2 ≠ q.2.2))))) =
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (q.1.2 = q.2 ∨ (q.1.2.1 ≠ q.2.1 ∧ q.1.2.1 ≠ q.2.2 ∧
          q.1.2.2 ≠ q.2.1 ∧ q.1.2.2 ≠ q.2.2)))) ▸ (bool_or' heq hdisj)
  exact bool_and' (bool_and' hc1 hc2) hc3

private theorem computableInPolyTime_eq_nat {α : Type} {enc : α ↪ List Bool}
    {f g : α → ℕ} (hf : ComputableInPolyTime f enc encNat)
    (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool :=
  (funext fun _ => by simp : (fun x => !decide (f x ≠ g x)) = (fun x => decide (f x = g x))) ▸
    (ComputableInPolyTime.bool_not.comp' (ComputableInPolyTime.decide_ne hf hg))

private theorem computableInPolyTime_checkOnePath (σ δ lam : WithTop ℕ) :
    ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        checkOnePath σ δ lam q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool := by
  have hle_σ := computableInPolyTime_leWithTopBool σ
  have hle_δ := computableInPolyTime_leWithTopBool δ
  have hle_lam := computableInPolyTime_leWithTopBool lam
  unfold checkOnePath
  have hG : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) => q.1.1.1)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encHybridNetwork :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      ComputableInPolyTime.id'))
  have hN : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) => q.1.1.2)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool)))
      (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      ComputableInPolyTime.id'))
  have hu : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) => q.1.2.1)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encNat :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      ComputableInPolyTime.id'))
  have hv : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) => q.1.2.2)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encNat :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      ComputableInPolyTime.id'))
  have hp : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) => q.2)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool)))
      (encList (encPair encNat encBool)) :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hplen := (ComputableInPolyTime.length_list (encPair encNat encBool)).comp' hp
  have hendOk : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        match q.2.getLast? with
        | none => decide (q.1.2.1 = q.1.2.2)
        | some last => decide (last.1 = q.1.2.2))
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool := by
    have hite := ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq hplen (ComputableInPolyTime.const 0))
      (computableInPolyTime_eq_nat hu hv)
      (computableInPolyTime_eq_nat
        (ComputableInPolyTime.fst' (ComputableInPolyTime.listGetDWithInput
          (encA := encPair encNat encBool) (fallback := (0, false)) hp
          (ComputableInPolyTime.unary_sub' hplen (ComputableInPolyTime.const 1)))) hv)
    have hf : (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        if (q.2.length == 0) = true then decide (q.1.2.1 = q.1.2.2)
        else decide ((q.2.getD (q.2.length - 1) (0, false)).1 = q.1.2.2)) =
        (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
          match q.2.getLast? with
          | none => decide (q.1.2.1 = q.1.2.2)
          | some last => decide (last.1 = q.1.2.2)) := by
      funext q
      cases hq : q.2 with
      | nil => simp
      | cons a rest =>
        simp only [List.length_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a rest),
          Nat.add_sub_cancel]
        rw [beq_false_of_ne (by omega : rest.length + 1 ≠ 0)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ (by simp), List.getLast_eq_getElem]
        simp
    exact hf ▸ hite
  have hhasDyn : ComputableInPolyTime
      (fun r : (HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ) => hasDynBool r.1.1 r.1.2 r.2.1 r.2.2)
      (encPair (encPair encHybridNetwork (encList (encPair encNat encNat))) (encPair encNat encNat))
      encBool := by
    unfold hasDynBool
    refine ComputableInPolyTime.anyWithInput (encA := encPair encNat encNat)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')) ?_
    have hswl : ComputableInPolyTime
        (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.1.1.switchLinks)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encPair encNat encNat))
        (encList (encPair encNat encNat)) :=
      encHybridNetwork_switchLinks_polyTime
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
          ComputableInPolyTime.id')))
    have ha : ComputableInPolyTime
        (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.1)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        ComputableInPolyTime.id'))
    have hb : ComputableInPolyTime
        (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => s.1.2.2)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        ComputableInPolyTime.id'))
    have heq_g : ∀ (l : List (ℕ × ℕ)) (i : ℕ), l.getD (min l.length i) (0, 0) = l.getD i (0, 0) :=
      fun l i => by
        by_cases h : i < l.length
        · rw [Nat.min_eq_right (le_of_lt h)]
        · rw [Nat.min_eq_left (le_of_not_gt h), List.getD_eq_default _ _ (le_refl _),
            List.getD_eq_default _ _ (le_of_not_gt h)]
    have hswlen := (ComputableInPolyTime.length_list (encPair encNat encNat)).comp' hswl
    have hg1 : ComputableInPolyTime
        (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (s.1.1.1.switchLinks.getD s.2.1 (0, 0)).1)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (funext fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        congrArg Prod.fst (heq_g s.1.1.1.switchLinks s.2.1)) ▸
        ComputableInPolyTime.fst' (ComputableInPolyTime.listGetDWithInput
          (encA := encPair encNat encNat) (fallback := (0, 0)) hswl
          (ComputableInPolyTime.binary_min_unary' hswlen
            (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))))
    have hg2 : ComputableInPolyTime
        (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (s.1.1.1.switchLinks.getD s.2.2 (0, 0)).1)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encPair encNat encNat)) encNat :=
      (funext fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        congrArg Prod.fst (heq_g s.1.1.1.switchLinks s.2.2)) ▸
        ComputableInPolyTime.fst' (ComputableInPolyTime.listGetDWithInput
          (encA := encPair encNat encNat) (fallback := (0, 0)) hswl
          (ComputableInPolyTime.binary_min_unary' hswlen
            (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' ComputableInPolyTime.id'))))
    have hor := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' (computableInPolyTime_eq_nat hg1 ha)
        (computableInPolyTime_eq_nat hg2 hb))
      (ComputableInPolyTime.bool_and' (computableInPolyTime_eq_nat hg1 hb)
        (computableInPolyTime_eq_nat hg2 ha))
    exact (funext fun _ => by simp :
      (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (decide ((s.1.1.1.switchLinks.getD s.2.1 (0, 0)).1 = s.1.2.1) &&
          decide ((s.1.1.1.switchLinks.getD s.2.2 (0, 0)).1 = s.1.2.2)) ||
        (decide ((s.1.1.1.switchLinks.getD s.2.1 (0, 0)).1 = s.1.2.2) &&
          decide ((s.1.1.1.switchLinks.getD s.2.2 (0, 0)).1 = s.1.2.1))) =
      (fun s : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        decide (((s.1.1.1.switchLinks.getD s.2.1 (0, 0)).1 = s.1.2.1 ∧
          (s.1.1.1.switchLinks.getD s.2.2 (0, 0)).1 = s.1.2.2) ∨
          ((s.1.1.1.switchLinks.getD s.2.1 (0, 0)).1 = s.1.2.2 ∧
          (s.1.1.1.switchLinks.getD s.2.2 (0, 0)).1 = s.1.2.1)))) ▸ hor
  have hhasStat : ComputableInPolyTime
      (fun r : HybridNetwork × (ℕ × ℕ) => hasStatBool r.1 r.2.1 r.2.2)
      (encPair encHybridNetwork (encPair encNat encNat)) encBool := by
    unfold hasStatBool
    refine anyWithInput (encA := encStaticLink)
      (encHybridNetwork_staticLinks_polyTime (fst' id')) ?_
    have heu : ComputableInPolyTime (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink => s.2.u)
        (encPair (encPair encHybridNetwork (encPair encNat encNat)) encStaticLink) encNat :=
      encStaticLink_u_polyTime (snd' id')
    have hev : ComputableInPolyTime (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink => s.2.v)
        (encPair (encPair encHybridNetwork (encPair encNat encNat)) encStaticLink) encNat :=
      encStaticLink_v_polyTime (snd' id')
    have ha : ComputableInPolyTime (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink => s.1.2.1)
        (encPair (encPair encHybridNetwork (encPair encNat encNat)) encStaticLink) encNat :=
      ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        ComputableInPolyTime.id'))
    have hb : ComputableInPolyTime (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink => s.1.2.2)
        (encPair (encPair encHybridNetwork (encPair encNat encNat)) encStaticLink) encNat :=
      ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
        ComputableInPolyTime.id'))
    have hor := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' (computableInPolyTime_eq_nat heu ha)
        (computableInPolyTime_eq_nat hev hb))
      (ComputableInPolyTime.bool_and' (computableInPolyTime_eq_nat heu hb)
        (computableInPolyTime_eq_nat hev ha))
    exact (funext fun _ => by simp :
      (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink =>
        (decide (s.2.u = s.1.2.1) && decide (s.2.v = s.1.2.2)) ||
        (decide (s.2.u = s.1.2.2) && decide (s.2.v = s.1.2.1))) =
      (fun s : (HybridNetwork × (ℕ × ℕ)) × StaticLink =>
        decide ((s.2.u = s.1.2.1 ∧ s.2.v = s.1.2.2) ∨ (s.2.u = s.1.2.2 ∧ s.2.v = s.1.2.1)))) ▸ hor
  have hstepsOk : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        (List.range q.2.length).all fun k =>
          let prev := if (k == 0) = true then q.1.2.1 else (q.2.getD (k - 1) (0, false)).1
          let cur := q.2.getD k (0, false)
          if cur.2 = true then hasDynBool q.1.1.1 q.1.1.2 prev cur.1
          else hasStatBool q.1.1.1 prev cur.1)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp' hplen) ?_
    have hcur := ComputableInPolyTime.listGetDWithInput (encA := encPair encNat encBool)
      (fallback := (0, false)) (hp.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
      (ComputableInPolyTime.snd' ComputableInPolyTime.id')
    have hprev := ComputableInPolyTime.ite
      (ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd' ComputableInPolyTime.id')
        (ComputableInPolyTime.const 0))
      (hu.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
      (ComputableInPolyTime.fst' (ComputableInPolyTime.listGetDWithInput
        (encA := encPair encNat encBool) (fallback := (0, false))
        (hp.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
        (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.snd' ComputableInPolyTime.id')
          (ComputableInPolyTime.const 1))))
    exact ComputableInPolyTime.ite (ComputableInPolyTime.snd' hcur)
      (hhasDyn.comp' (((hG.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod
        (hN.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))).prod
        (hprev.prod (ComputableInPolyTime.fst' hcur))))
      (hhasStat.comp' ((hG.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod
        (hprev.prod (ComputableInPolyTime.fst' hcur))))
  have hσ' : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        leWithTopBool σ ((List.range q.2.length).filter fun k =>
          decide (0 < k) && ((q.2.getD (k - 1) (0, false)).2 !=
            (q.2.getD k (0, false)).2)).length)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool := by
    refine hle_σ.comp' ((ComputableInPolyTime.length_list encUnary).comp' ?_)
    refine ComputableInPolyTime.filterWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp' hplen) ?_
    have hk : ComputableInPolyTime
        (fun s : (((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool)) × ℕ => s.2)
        (encPair (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encList (encPair encNat encBool))) encUnary) encUnary :=
      snd' id'
    have hlt0 := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hk
    have hb1 := ComputableInPolyTime.snd' (ComputableInPolyTime.listGetDWithInput
      (encA := encPair encNat encBool) (fallback := (0, false))
      (hp.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
      (ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)))
    have hb2 := ComputableInPolyTime.snd' (ComputableInPolyTime.listGetDWithInput
      (encA := encPair encNat encBool) (fallback := (0, false))
      (hp.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')) hk)
    exact ComputableInPolyTime.bool_and' hlt0 (ComputableInPolyTime.bne hb1 hb2)
  have hδ' : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        leWithTopBool δ (q.2.filter Prod.snd).length)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool :=
    hle_δ.comp' ((ComputableInPolyTime.length_list (encPair encNat encBool)).comp'
      ((ComputableInPolyTime.filter (encA := encPair encNat encBool)
        (ComputableInPolyTime.snd' ComputableInPolyTime.id')).comp' hp))
  have hlam' : ComputableInPolyTime
      (fun q : ((HybridNetwork × List (ℕ × ℕ)) × (ℕ × ℕ)) × List (ℕ × Bool) =>
        leWithTopBool lam q.2.length)
      (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
        (encPair encNat encNat)) (encList (encPair encNat encBool))) encBool :=
    hle_lam.comp' hplen
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' hendOk hstepsOk) hσ') hδ') hlam'

private theorem computableInPolyTime_checkRRP (ΔS σ δ lam : WithTop ℕ) :
    ComputableInPolyTime (checkRRP ΔS σ δ lam) (encPair encRRPInstance encRRPWitness) encBool := by
  have hstep : ComputableInPolyTime
      (fun q : (HybridNetwork × ℚ) × (ℕ × (ℕ × Bool)) =>
        stepCost q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encHybridNetwork encRat) (encPair encNat (encPair encNat encBool)))
      encRat := by
    simp only [stepCost, HybridNetwork.staticLinkWeight?_eq]
    fun_prop
  have hpw : ComputableInPolyTime
      (fun q : ((HybridNetwork × ℚ) × ℕ) × List (ℕ × Bool) =>
        pathWeightBool q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHybridNetwork encRat) encNat)
        (encList (encPair encNat encBool))) encRat := by
    unfold pathWeightBool
    have hmap : ComputableInPolyTime
        (fun q : ((HybridNetwork × ℚ) × ℕ) × List (ℕ × Bool) =>
          (List.range q.2.length).map fun k =>
            stepCost q.1.1.1 q.1.1.2
              (if k == 0 then q.1.2 else (q.2.getD (k - 1) (0, false)).1)
              (q.2.getD k (0, false)))
        (encPair (encPair (encPair encHybridNetwork encRat) encNat)
          (encList (encPair encNat encBool))) (encList encRat) := by
      refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encRat)
        (by fun_prop) ?_
      have harg : ComputableInPolyTime
          (fun p : (((HybridNetwork × ℚ) × ℕ) × List (ℕ × Bool)) × ℕ =>
            ((p.1.1.1.1, p.1.1.1.2),
              ((if p.2 == 0 then p.1.1.2 else (p.1.2.getD (p.2 - 1) (0, false)).1),
               p.1.2.getD p.2 (0, false))))
          (encPair (encPair (encPair (encPair encHybridNetwork encRat) encNat)
            (encList (encPair encNat encBool))) encUnary)
          (encPair (encPair encHybridNetwork encRat) (encPair encNat (encPair encNat encBool)))
            := by
        fun_prop
      exact hstep.comp' harg
    exact computableInPolyTime_ratSum.comp' hmap
  have hwf : ComputableInPolyTime (checkWellFormed ΔS) encRRPInstance encBool :=
    computableInPolyTime_checkWellFormed ΔS
  have hcfg : ComputableInPolyTime
      (fun x : RRPInstance × RRPWitness => checkConfig x.1.network x.2.1)
      (encPair encRRPInstance encRRPWitness) encBool :=
    computableInPolyTime_checkConfig.comp'
      ((encRRPInstance_network_polyTime (ComputableInPolyTime.fst' ComputableInPolyTime.id')).prod
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' ComputableInPolyTime.id')))
  have hone := computableInPolyTime_checkOnePath σ δ lam
  have hpaths : ComputableInPolyTime
      (fun x : RRPInstance × RRPWitness =>
        (List.range x.1.demands.length).all fun idx =>
          let d := x.1.demands.getD idx ⟨0, 0, 0⟩
          checkOnePath σ δ lam x.1.network x.2.1 d.u d.v (x.2.2.getD idx []))
      (encPair encRRPInstance encRRPWitness) encBool := by
    refine ComputableInPolyTime.allWithInput (encA := encUnary) (by fun_prop) ?_
    have harg : ComputableInPolyTime
        (fun q : (RRPInstance × RRPWitness) × ℕ =>
          let d := q.1.1.demands.getD q.2 ⟨0, 0, 0⟩
          (((q.1.1.network, q.1.2.1), (d.u, d.v)), q.1.2.2.getD q.2 []))
        (encPair (encPair encRRPInstance encRRPWitness) encUnary)
        (encPair (encPair (encPair encHybridNetwork (encList (encPair encNat encNat)))
          (encPair encNat encNat)) (encList (encPair encNat encBool))) := by
      fun_prop
    exact hone.comp harg
  have hcost : ComputableInPolyTime
      (fun x : RRPInstance × RRPWitness =>
        decide ((((List.range x.1.demands.length).map fun idx =>
          let d := x.1.demands.getD idx ⟨0, 0, 0⟩
          d.amount * pathWeightBool x.1.network x.1.mu d.u (x.2.2.getD idx [])).sum) ≤ x.1.kappa))
      (encPair encRRPInstance encRRPWitness) encBool := by
    have hmap : ComputableInPolyTime
        (fun x : RRPInstance × RRPWitness =>
          (List.range x.1.demands.length).map fun idx =>
            let d := x.1.demands.getD idx ⟨0, 0, 0⟩
            d.amount * pathWeightBool x.1.network x.1.mu d.u (x.2.2.getD idx []))
        (encPair encRRPInstance encRRPWitness) (encList encRat) := by
      refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encRat)
        (by fun_prop) ?_
      have hpw' : ComputableInPolyTime
          (fun q : (RRPInstance × RRPWitness) × ℕ =>
            let d := q.1.1.demands.getD q.2 ⟨0, 0, 0⟩
            pathWeightBool q.1.1.network q.1.1.mu d.u (q.1.2.2.getD q.2 []))
          (encPair (encPair encRRPInstance encRRPWitness) encUnary) encRat := by
        have harg : ComputableInPolyTime
            (fun q : (RRPInstance × RRPWitness) × ℕ =>
              (((q.1.1.network, q.1.1.mu), (q.1.1.demands.getD q.2 ⟨0, 0, 0⟩).u),
                q.1.2.2.getD q.2 []))
            (encPair (encPair encRRPInstance encRRPWitness) encUnary)
            (encPair (encPair (encPair encHybridNetwork encRat) encNat)
              (encList (encPair encNat encBool))) := by
          fun_prop
        exact hpw.comp' harg
      exact ComputableInPolyTime.rat_mul' (by fun_prop) hpw'
    exact ComputableInPolyTime.rat_le' (computableInPolyTime_ratSum.comp hmap) (by fun_prop)
  unfold checkRRP
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and' (hwf.comp (ComputableInPolyTime.fst _ _)) hcfg)
        (by fun_prop))
      hpaths)
    hcost

/-- Uniform `NP`-membership of `RRP ΔS σ δ lam` for every tuple of restriction parameters
`(ΔS, σ, δ, lam)` (using the short-path theorem `FlowPath.exists_short_valid`). -/
theorem RRP_mem_NP (ΔS σ δ lam : WithTop ℕ) : RRP ΔS σ δ lam ∈ NP encRRPInstance := by
  classical
  -- Witness size bound: `|Nlist| ≤ |switchLinks|`, each path has length `≤ numNodes²`
  -- with vertex indices `< numNodes`, so `(encRRPWitness w).length ≤ C * (L + 1)^6`.
  let p : Polynomial ℕ := Polynomial.C 1000 * (Polynomial.X + 1) ^ 6
  refine mem_NP_of_check (p := p) decRRPWitness (computableInPolyTime_checkRRP ΔS σ δ lam)
    (fun inst w hw => ?_) (fun inst hinst => ?_)
  · -- Soundness
    simp only [checkRRP, Bool.and_eq_true, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hwf, hcfg⟩, hlen⟩, hpaths⟩, hcost⟩ := hw
    have hWF := (checkWellFormed_iff ΔS inst).mp hwf
    obtain ⟨_, hN⟩ := (checkConfig_iff inst.network w.1).mp hcfg
    refine ⟨hWF, w.1.toFinset, hN, fun u v =>
      match inst.demands.findIdx? (fun d => d.u == u && d.v == v) with
      | none => []
      | some idx => (w.2.getD idx []).map fun s => ⟨s.1, s.2⟩, ?_, ?_⟩
    · intro d hd
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
      have huniq : inst.demands.findIdx? (fun d' => d'.u == inst.demands[idx].u &&
          d'.v == inst.demands[idx].v) = some idx := by
        have hnd := hWF.2.2.2.2.2
        have hmem : (inst.demands[idx].u, inst.demands[idx].v) ∈
            inst.demands.map (fun d => (d.u, d.v)) :=
          List.mem_map.mpr ⟨inst.demands[idx], List.getElem_mem hidx, rfl⟩
        rw [List.findIdx?_eq_some_iff_getElem]
        refine ⟨hidx, by simp, fun j hj => ?_⟩
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro hju hjv
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hpair : (inst.demands.map fun d => (d.u,
          d.v))[j]'(by simpa using Nat.lt_trans hj hidx) =
            (inst.demands.map fun d => (d.u, d.v))[idx]'(by simpa using hidx) := by
          simp [hju, hjv]
        have := congrArg Fin.val (hinj (a₁ := ⟨j, by simpa using Nat.lt_trans hj hidx⟩)
          (a₂ := ⟨idx, by simpa using hidx⟩) hpair)
        dsimp only at this; omega
      dsimp only
      rw [huniq]
      have hd_eq : inst.demands.getD idx ⟨0, 0, 0⟩ = inst.demands[idx] :=
        List.getD_eq_getElem _ _ hidx
      have hp := hpaths idx hidx
      rw [hd_eq] at hp
      exact (checkOnePath_iff σ δ lam inst.network w.1 _ _ _).mp hp
    · -- Total workload cost matches
      have hmap_eq : (inst.demands.map fun d =>
          d.amount * FlowPath.weight inst.network inst.mu d.u
            (match inst.demands.findIdx? (fun d' => d'.u == d.u && d'.v == d.v) with
             | none => []
             | some idx => (w.2.getD idx []).map fun s => ⟨s.1, s.2⟩)) =
          ((List.range inst.demands.length).map fun idx =>
            let d := inst.demands.getD idx ⟨0, 0, 0⟩
            d.amount * pathWeightBool inst.network inst.mu d.u (w.2.getD idx [])) := by
        refine List.ext_getElem (by simp) fun idx hi1 hi2 => ?_
        simp only [List.length_map, List.length_range] at hi1 hi2
        simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi1]
        have huniq : inst.demands.findIdx? (fun d' => d'.u == inst.demands[idx].u &&
            d'.v == inst.demands[idx].v) = some idx := by
          have hnd := hWF.2.2.2.2.2
          rw [List.findIdx?_eq_some_iff_getElem]
          refine ⟨hi1, by simp, fun j hj => ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq, not_and]
          intro hju hjv
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hpair : (inst.demands.map fun d => (d.u,
            d.v))[j]'(by simpa using Nat.lt_trans hj hi1) =
              (inst.demands.map fun d => (d.u, d.v))[idx]'(by simpa using hi1) := by
            simp [hju, hjv]
          have := congrArg Fin.val (hinj (a₁ := ⟨j, by simpa using Nat.lt_trans hj hi1⟩)
            (a₂ := ⟨idx, by simpa using hi1⟩) hpair)
          dsimp only at this; omega
        rw [huniq, pathWeightBool_eq]
      simp only [totalWorkloadCost_eq]
      rw [hmap_eq]
      exact hcost
  · -- Completeness: build short certificate from `FlowPath.exists_short_valid`
    obtain ⟨hWF, N, hN, φ, hφ, hcost⟩ := hinst
    have hshort : ∀ d ∈ inst.demands, ∃ p',
        FlowPath.IsValid inst.network N d.u d.v p' ∧
        FlowPath.SatisfiesBounds σ δ lam p' ∧
        FlowPath.weight inst.network inst.mu d.u p' ≤
          FlowPath.weight inst.network inst.mu d.u (φ d.u d.v) ∧
        p'.length ≤ inst.network.numNodes * inst.network.numNodes := fun d hd =>
      FlowPath.exists_short_valid hWF.1 hN hWF.2.1 (hφ d hd).1 (hφ d hd).2
    choose ψ hψ using hshort
    let Nlist := N.toList
    let paths : List (List (ℕ × Bool)) :=
      (List.range inst.demands.length).map fun idx =>
        if h : idx < inst.demands.length then
          (ψ inst.demands[idx] (List.getElem_mem h)).map fun s => (s.next, s.isDynamic)
        else []
    have hNlist_eq : Nlist.toFinset = N := by ext q; simp [Nlist]
    refine ⟨(Nlist, paths), ?_, ?_⟩
    · simp only [checkRRP, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨⟨⟨⟨(checkWellFormed_iff ΔS inst).mpr hWF,
        (checkConfig_iff inst.network Nlist).mpr ⟨Finset.nodup_toList N, by rwa [hNlist_eq]⟩⟩,
        by simp [paths]⟩, ?_⟩, ?_⟩
      · intro idx hidx
        have hget : paths.getD idx [] =
            (ψ inst.demands[idx] (List.getElem_mem hidx)).map fun s => (s.next, s.isDynamic) := by
          rw [List.getD_eq_getElem _ _ (by simp [paths, hidx])]
          simp [paths, hidx]
        rw [List.getD_eq_getElem _ _ hidx, hget, checkOnePath_iff, hNlist_eq]
        have hmap_id : ((ψ inst.demands[idx] (List.getElem_mem hidx)).map
            fun s => (s.next, s.isDynamic)).map (fun s => (⟨s.1, s.2⟩ : AugmentedStep)) =
            ψ inst.demands[idx] (List.getElem_mem hidx) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap_id]
        exact ⟨(hψ _ _).1, (hψ _ _).2.1⟩
      · refine le_trans ?_ hcost
        simp only [totalWorkloadCost_eq]
        have hle_sum : ∀ (L : List ℕ) (f g : ℕ → ℚ), (∀ i ∈ L, f i ≤ g i) →
            (L.map f).sum ≤ (L.map g).sum := by
          intro L f g hfg
          induction L with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hfg a List.mem_cons_self)
              (ih fun i hi => hfg i (List.mem_cons_of_mem _ hi))
        have hrewrite : (inst.demands.map fun d =>
            d.amount * FlowPath.weight inst.network inst.mu d.u (φ d.u d.v)) =
            (List.range inst.demands.length).map fun idx =>
              let d := inst.demands.getD idx ⟨0, 0, 0⟩
              d.amount * FlowPath.weight inst.network inst.mu d.u (φ d.u d.v) := by
          refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
          simp only [List.length_map] at h1
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getD_eq_getElem _ _ h1]
        rw [hrewrite]
        refine hle_sum _ _ _ fun idx hidx => ?_
        rw [List.mem_range] at hidx
        have hget : paths.getD idx [] =
            (ψ inst.demands[idx] (List.getElem_mem hidx)).map fun s => (s.next, s.isDynamic) := by
          rw [List.getD_eq_getElem _ _ (by simp [paths, hidx])]
          simp [paths, hidx]
        rw [List.getD_eq_getElem _ _ hidx, hget, pathWeightBool_eq]
        have hmap_id : ((ψ inst.demands[idx] (List.getElem_mem hidx)).map
            fun s => (s.next, s.isDynamic)).map (fun s => (⟨s.1, s.2⟩ : AugmentedStep)) =
            ψ inst.demands[idx] (List.getElem_mem hidx) := by
          simp [List.map_map, Function.comp_def]
        rw [hmap_id]
        exact mul_le_mul_of_nonneg_left (hψ _ _).2.2.1 (le_of_lt (hWF.2.2.2.2.1 _
          (List.getElem_mem hidx)).2.2.2)
    · -- Polynomial encoding-length bound on `(Nlist, paths)`
      have hlen_inst : inst.network.numNodes ≤ (encRRPInstance inst).length ∧
          inst.network.switchLinks.length ≤ (encRRPInstance inst).length ∧
          inst.demands.length ≤ (encRRPInstance inst).length := by
        have h1 := encRRPInstance_network_length_le inst
        have h2 := encRRPInstance_demands_length_le inst
        have h3 := encHybridNetwork_numNodes_length_le inst.network
        have h4 := encHybridNetwork_switchLinks_length_le inst.network
        have h5 : inst.network.numNodes = (encUnary inst.network.numNodes).length := by
          simp [encUnary_apply]
        have h6 : inst.network.switchLinks.length ≤
            (encSwitchLinkList inst.network.switchLinks).length :=
          SizedListEncoding.length_le (encA := encPair encNat encNat) inst.network.switchLinks
        have h7 : inst.demands.length ≤ (encDemandList inst.demands).length :=
          SizedListEncoding.length_le (encA := encDemand) inst.demands
        omega
      set L := (encRRPInstance inst).length
      have hNat_le : ∀ m, (encNat m).length ≤ 2 * m + 1 := fun m => by
        have h2 : m.bits.length ≤ m := by
          rw [Nat.size_eq_bits_len]
          exact Nat.size_le_self m
        simp only [encNat_apply]; omega
      have hNlist_len : Nlist.length ≤ L := by
        have hcard : N.card ≤ inst.network.switchLinks.length := by
          have hinj : Set.InjOn (Prod.fst : ℕ × ℕ → ℕ) (↑N) := fun q1 hq1 q2 hq2 h => by
            by_contra hne
            exact (hN.2 q1 hq1 q2 hq2 hne).1 h
          calc
            N.card = (N.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range inst.network.switchLinks.length).card :=
              Finset.card_le_card fun i hi => by
                obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hi
                have := hN.1 q hq
                exact Finset.mem_range.mpr (by omega)
            _ = inst.network.switchLinks.length := Finset.card_range _
        have : Nlist.length = N.card := Finset.length_toList N
        omega
      have hN_enc : (encList (encPair encNat encNat) Nlist).length ≤ L * (2 * (6 * L + 4) + 1) := by
        refine (length_encList_le _ Nlist (b := 6 * L + 4) fun q hq => ?_).trans
          (Nat.mul_le_mul_right _ hNlist_len)
        have hqN : q ∈ N := Finset.mem_toList.mp hq
        have hlt := hN.1 q hqN
        have h1 := hNat_le q.1
        have h2 := hNat_le q.2
        rw [length_encPair]; omega
      have hpaths_enc : (encList (encList (encPair encNat encBool)) paths).length ≤
          L * (2 * (L * L * (2 * (4 * L + 5) + 1)) + 1) := by
        refine (length_encList_le _ paths (b :=
          L * L * (2 * (4 * L + 5) + 1)) fun pl hpl => ?_).trans
          (Nat.mul_le_mul_right _ (by simpa [paths] using hlen_inst.2.2))
        obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hpl
        rw [List.mem_range] at hidx
        simp only [hidx, ↓reduceDIte]
        have hplen : ((ψ inst.demands[idx] (List.getElem_mem hidx)).map
            fun s => (s.next, s.isDynamic)).length ≤ L * L := by
          rw [List.length_map]
          exact (hψ _ _).2.2.2.trans (Nat.mul_le_mul hlen_inst.1 hlen_inst.1)
        refine (length_encList_le _ _ (b := 4 * L + 5) fun s hs => ?_).trans
          (Nat.mul_le_mul_right _ hplen)
        obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hs
        -- Every vertex visited by a valid walk in a well-formed network is `< numNodes`!
        have hst_lt : st.next < inst.network.numNodes := by
          have hval := (hψ inst.demands[idx] (List.getElem_mem hidx)).1
          have hmem_v : ∀ (u v : ℕ) (w : List AugmentedStep),
              FlowPath.IsValid inst.network N u v w →
                ∀ st ∈ w, st.next < inst.network.numNodes := by
            intro u v w hw st hst
            induction w generalizing u with
            | nil => cases hst
            | cons a rest ih =>
              simp only [List.mem_cons] at hst
              rcases hst with rfl | hst'
              · cases hd : st.isDynamic
                · simp only [FlowPath.isValid_cons, hd, Bool.false_eq_true,
                  ↓reduceIte] at hw
                  obtain ⟨⟨_, e, he, hcases, _⟩, _⟩ := hw
                  rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
                  · rw [← h2]; exact (hWF.1.1 e he).2.1
                  · rw [← h1]; exact (hWF.1.1 e he).1
                · simp only [FlowPath.isValid_cons, hd, ↓reduceIte] at hw
                  obtain ⟨⟨q, hq, hcases⟩, _⟩ := hw
                  have hlt := hN.1 q hq
                  rcases hcases with ⟨_, h2⟩ | ⟨h1, _⟩
                  · rw [← h2]
                    exact (hWF.1.2.2.1 _ (by
                      rw [List.getD_eq_getElem _ _ hlt.2.1]; exact List.getElem_mem _)).1
                  · rw [← h1]
                    exact (hWF.1.2.2.1 _ (by
                      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)).1
              · exact ih a.next hw.2 hst'
          exact hmem_v _ _ _ hval st hst
        have h1 := hNat_le st.next
        have hb1 : (encBool st.isDynamic).length = 1 := by cases st.isDynamic <;> rfl
        rw [length_encPair, hb1]
        dsimp only
        omega
      change (encPair (encList (encPair encNat encNat))
        (encList (encList (encPair encNat encBool))) (Nlist, paths)).length ≤ p.eval L
      rw [length_encPair]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      have h1 : L * (2 * (6 * L + 4) + 1) ≤ 20 * (L + 1) ^ 2 := by nlinarith
      have h2 : L * (2 * (L * L * (2 * (4 * L + 5) + 1)) + 1) ≤ 200 * (L + 1) ^ 5 := by
        have hsq : L ≤ L + 1 := Nat.le_succ L
        have h3 : 2 * (4 * L + 5) + 1 ≤ 12 * (L + 1) := by omega
        have h4 : L * L * (2 * (4 * L + 5) + 1) ≤ 12 * (L + 1) ^ 3 := by nlinarith
        nlinarith
      have hpow : (L + 1) ^ 2 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      have hpow5 : (L + 1) ^ 5 ≤ (L + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith

/-! ### Polynomial-time graph-family evaluation (`PolyGraphFamily.firstGraphGe`) -/

private theorem computableInPolyTime_numNodes_rat :
    ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ))
      encRRPInstance encRat :=
  ComputableInPolyTime.rat_natCast.comp'
    (ComputableInPolyTime.unary_to_binary.comp'
      (encHybridNetwork_numNodes_polyTime (encRRPInstance_network_polyTime
        ComputableInPolyTime.id')))

private theorem computableInPolyTime_eq_hybridNetwork {α : Type} {enc : α ↪ List Bool}
    {f g : α → HybridNetwork} (hf : ComputableInPolyTime f enc encHybridNetwork)
    (hg : ComputableInPolyTime g enc encHybridNetwork) :
    ComputableInPolyTime (fun x => decide (f x = g x)) enc encBool := by
  have hnot := ComputableInPolyTime.bool_not.comp' (ComputableInPolyTime.decide_ne hf hg)
  have heq : (fun x => !decide (f x ≠ g x)) = (fun x => decide (f x = g x)) :=
    funext fun _ => by simp
  exact heq ▸ hnot

private lemma encRRP_demandsLen_le_two_numNodes_polyTime :
    ComputableInPolyTime
      (fun inst : RRPInstance => decide (inst.demands.length ≤ 2 * inst.network.numNodes))
      encRRPInstance encBool :=
  ComputableInPolyTime.unary_le'
    ((ComputableInPolyTime.length_list encDemand).comp'
      (encRRPInstance_demands_polyTime ComputableInPolyTime.id'))
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (encHybridNetwork_numNodes_polyTime
        (encRRPInstance_network_polyTime ComputableInPolyTime.id')))

private lemma encRRP_firstGraphGe_polyTime (H : PolyGraphFamily) (deg : ℕ) :
    ComputableInPolyTime
      (fun inst : RRPInstance => singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) deg)
      encRRPInstance encHybridNetwork :=
  (computableInPolyTime_singleSwitchHybrid deg).comp'
    (H.computableInPolyTime_firstGraphGe.comp'
      (encHybridNetwork_numNodes_polyTime (encRRPInstance_network_polyTime
        ComputableInPolyTime.id')))

/-- `RRP2Switched H σ dμ Cμ` is in `NP`. -/
theorem RRP2Switched_mem_NP (H : PolyGraphFamily) (σ : WithTop ℕ) (dμ Cμ : ℕ) :
    RRP2Switched H σ dμ Cμ ∈ NP encRRPInstance := by
  let cond (inst : RRPInstance) : Bool :=
    decide (inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 2) &&
    decide (inst.demands.length ≤ 2 * inst.network.numNodes) &&
    (inst.demands.all fun d => decide (d.amount ≤ 24 * (inst.network.numNodes : ℚ) ^ 6)) &&
    decide (1 / (6 * (inst.network.numNodes : ℚ) ^ 2) ≤ inst.mu) &&
    decide (inst.mu ^ dμ * (inst.network.numNodes : ℚ) ≤ Cμ) &&
    decide (inst.kappa ≤ 30 * (inst.network.numNodes : ℚ) ^ 6)
  have hcond : ComputableInPolyTime cond encRRPInstance encBool := by
    unfold cond
    have hnet := encRRP_firstGraphGe_polyTime H 2
    have hnodes := encHybridNetwork_numNodes_polyTime
      (encRRPInstance_network_polyTime ComputableInPolyTime.id')
    have hnr := computableInPolyTime_numNodes_rat
    have hpow6 : ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ) ^ 6)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' hnr (ComputableInPolyTime.const 6)
    have hpow2 : ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ) ^ 2)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' hnr (ComputableInPolyTime.const 2)
    have hpowd : ComputableInPolyTime (fun inst : RRPInstance => inst.mu ^ dμ)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' (encRRPInstance_mu_polyTime ComputableInPolyTime.id')
        (ComputableInPolyTime.const dμ)
    have hc1 := computableInPolyTime_eq_hybridNetwork
      (encRRPInstance_network_polyTime ComputableInPolyTime.id') hnet
    have hc2 := encRRP_demandsLen_le_two_numNodes_polyTime
    have hall : ComputableInPolyTime
        (fun inst : RRPInstance => inst.demands.all fun d =>
          decide (d.amount ≤ 24 * (inst.network.numNodes : ℚ) ^ 6)) encRRPInstance encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encDemand)
        (encRRPInstance_demands_polyTime ComputableInPolyTime.id') ?_
      exact ComputableInPolyTime.rat_le'
        (encDemand_amount_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (24 : ℚ))
          (hpow6.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
    have hc4 := ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (6 : ℚ)) hpow2))
      (encRRPInstance_mu_polyTime ComputableInPolyTime.id')
    have hc5 := ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_mul' hpowd hnr) (ComputableInPolyTime.const (Cμ : ℚ))
    have hc6 := ComputableInPolyTime.rat_le'
      (encRRPInstance_kappa_polyTime ComputableInPolyTime.id')
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (30 : ℚ)) hpow6)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hc1 hc2) hall) hc4) hc5) hc6
  have heq : RRP2Switched H σ dμ Cμ = {inst | inst ∈ RRP 2 σ ⊤ ⊤ ∧ cond inst = true} := by
    ext inst
    simp [mem_RRP2Switched_iff, cond]
    tauto
  rw [heq]
  exact mem_NP_inter_polyTime (RRP_mem_NP 2 σ ⊤ ⊤) hcond

/-- `RRP3Switched H σ Cμ` is in `NP`. -/
theorem RRP3Switched_mem_NP (H : PolyGraphFamily) (σ : WithTop ℕ) (Cμ : ℕ) :
    RRP3Switched H σ Cμ ∈ NP encRRPInstance := by
  let clogBool (n : ℕ) : ℕ := (n - 1).bits.length
  have hclog_eq : ∀ n, clogBool n = Nat.clog 2 n := fun n => by
    dsimp [clogBool]
    cases n with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m =>
        have hlen : (m + 1).bits.length = Nat.log 2 (m + 1) + 1 := by
          rw [Nat.size_eq_bits_len]
          apply le_antisymm
          · rw [Nat.size_le]
            exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1)
          · by_contra hlt
            have hle : (m + 1).size ≤ Nat.log 2 (m + 1) := by omega
            have hlt2 : m + 1 < 2 ^ Nat.log 2 (m + 1) :=
              lt_of_lt_of_le (Nat.lt_size_self (m + 1)) (Nat.pow_le_pow_right (by omega) hle)
            have hle2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
            omega
        have hclog : Nat.clog 2 (m + 2) = Nat.log 2 (m + 1) + 1 := by
          apply le_antisymm
          · rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
            have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (m + 1); omega
          · by_contra hlt
            have hle : Nat.clog 2 (m + 2) ≤ Nat.log 2 (m + 1) := by omega
            have hpow := (Nat.clog_le_iff_le_pow (by omega : 1 < 2)).mp hle
            have hpow2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 :=
              Nat.pow_log_le_self 2 (by omega)
            omega
        simpa [Nat.add_sub_cancel] using hlen.trans hclog.symm
  let cond (inst : RRPInstance) : Bool :=
    decide (inst.network = singleSwitchHybrid (H.firstGraphGe inst.network.numNodes) 3) &&
    decide (inst.demands.length ≤ 2 * inst.network.numNodes) &&
    (inst.demands.all fun d => decide (d.amount ≤ 4 * (inst.network.numNodes : ℚ) ^ 2)) &&
    decide (1 / (2 * (clogBool inst.network.numNodes : ℚ)) ≤ inst.mu) &&
    decide (inst.mu * (clogBool inst.network.numNodes : ℚ) ≤ Cμ) &&
    decide (inst.kappa ≤ 7 * (inst.network.numNodes : ℚ) ^ 2)
  have hcond : ComputableInPolyTime cond encRRPInstance encBool := by
    unfold cond clogBool
    have hnet := encRRP_firstGraphGe_polyTime H 3
    have hnodes := encHybridNetwork_numNodes_polyTime
      (encRRPInstance_network_polyTime ComputableInPolyTime.id')
    have hnr := computableInPolyTime_numNodes_rat
    have hclog : ComputableInPolyTime
        (fun inst : RRPInstance => ((inst.network.numNodes - 1).bits.length : ℚ))
        encRRPInstance encRat := by
      have hbits : ComputableInPolyTime
          (fun inst : RRPInstance => (inst.network.numNodes - 1).bits.length)
          encRRPInstance encUnary := by
        have hlen : ComputableInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
          ComputableInPolyTime.length_bits.comp' ComputableInPolyTime.natBits
        exact hlen.comp' (ComputableInPolyTime.unary_to_binary.comp'
          (ComputableInPolyTime.unary_sub' hnodes (ComputableInPolyTime.const 1)))
      exact ComputableInPolyTime.rat_natCast.comp'
        (ComputableInPolyTime.unary_to_binary.comp' hbits)
    have hpow2 : ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ) ^ 2)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' hnr (ComputableInPolyTime.const 2)
    have hc1 := computableInPolyTime_eq_hybridNetwork
      (encRRPInstance_network_polyTime ComputableInPolyTime.id') hnet
    have hc2 := encRRP_demandsLen_le_two_numNodes_polyTime
    have hall : ComputableInPolyTime
        (fun inst : RRPInstance => inst.demands.all fun d =>
          decide (d.amount ≤ 4 * (inst.network.numNodes : ℚ) ^ 2)) encRRPInstance encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encDemand)
        (encRRPInstance_demands_polyTime ComputableInPolyTime.id') ?_
      exact ComputableInPolyTime.rat_le'
        (encDemand_amount_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (4 : ℚ))
          (hpow2.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
    have hc4 := ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hclog))
      (encRRPInstance_mu_polyTime ComputableInPolyTime.id')
    have hc5 := ComputableInPolyTime.rat_le'
      (ComputableInPolyTime.rat_mul' (encRRPInstance_mu_polyTime ComputableInPolyTime.id') hclog)
      (ComputableInPolyTime.const (Cμ : ℚ))
    have hc6 := ComputableInPolyTime.rat_le'
      (encRRPInstance_kappa_polyTime ComputableInPolyTime.id')
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (7 : ℚ)) hpow2)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_and' hc1 hc2) hall) hc4) hc5) hc6
  have heq : RRP3Switched H σ Cμ = {inst | inst ∈ RRP 3 σ ⊤ ⊤ ∧ cond inst = true} := by
    ext inst
    simp [mem_RRP3Switched_iff, cond, hclog_eq]
    tauto
  rw [heq]
  exact mem_NP_inter_polyTime (RRP_mem_NP 3 σ ⊤ ⊤) hcond

/-- `RRPHypercube μ` is in `NP`. -/
theorem RRPHypercube_mem_NP (μ : ℚ) : RRPHypercube μ ∈ NP encRRPInstance := by
  let cond (inst : RRPInstance) : Bool :=
    decide (inst.network =
      singleSwitchHybrid (hypercubeFamily.firstGraphGe inst.network.numNodes) 1) &&
    decide (inst.mu = μ) &&
    decide (inst.demands.length ≤ 2 * inst.network.numNodes) &&
    (inst.demands.all fun d =>
      decide (d.amount ≤ 20 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 2)) &&
    decide (inst.kappa ≤ 40 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 3)
  have hcond : ComputableInPolyTime cond encRRPInstance encBool := by
    unfold cond
    have hnet := encRRP_firstGraphGe_polyTime hypercubeFamily 1
    have hnodes := encHybridNetwork_numNodes_polyTime
      (encRRPInstance_network_polyTime ComputableInPolyTime.id')
    have hnr := computableInPolyTime_numNodes_rat
    have hpow2 : ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ) ^ 2)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' hnr (ComputableInPolyTime.const 2)
    have hpow3 : ComputableInPolyTime (fun inst : RRPInstance => (inst.network.numNodes : ℚ) ^ 3)
        encRRPInstance encRat :=
      ComputableInPolyTime.rat_pow' hnr (ComputableInPolyTime.const 3)
    have hc1 := computableInPolyTime_eq_hybridNetwork
      (encRRPInstance_network_polyTime ComputableInPolyTime.id') hnet
    have hc2 := ComputableInPolyTime.rat_eq'
      (encRRPInstance_mu_polyTime ComputableInPolyTime.id') (ComputableInPolyTime.const μ)
    have hc3 := encRRP_demandsLen_le_two_numNodes_polyTime
    have hall : ComputableInPolyTime
        (fun inst : RRPInstance => inst.demands.all fun d =>
          decide (d.amount ≤ 20 * ((μ.den + 1 : ℕ) : ℚ) ^ 2 * (inst.network.numNodes : ℚ) ^ 2))
        encRRPInstance encBool := by
      refine ComputableInPolyTime.allWithInput (encA := encDemand)
        (encRRPInstance_demands_polyTime ComputableInPolyTime.id') ?_
      exact ComputableInPolyTime.rat_le'
        (encDemand_amount_polyTime (ComputableInPolyTime.snd' ComputableInPolyTime.id'))
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.const (20 * ((μ.den + 1 : ℕ) : ℚ) ^ 2))
          (hpow2.comp' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
    have hc5 := ComputableInPolyTime.rat_le'
      (encRRPInstance_kappa_polyTime ComputableInPolyTime.id')
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.const (40 * ((μ.den + 1 : ℕ) : ℚ) ^ 2)) hpow3)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hall) hc5
  have heq : RRPHypercube μ = {inst | inst ∈ RRP 1 3 ⊤ ⊤ ∧ cond inst = true} := by
    ext inst
    simp [mem_RRPHypercube_iff, cond]
    tauto
  rw [heq]
  exact mem_NP_inter_polyTime (RRP_mem_NP 1 3 ⊤ ⊤) hcond

end Papers.arxiv_2401_13359
