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

public import Papers.arxiv_2401_13359.FloydWarshall
public import PaperLib.Computability.Complexity.MaxWeightMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD

/-!
# Definitions and Reduction for Non-Uniform Dynamic Link Weights (Theorem 6)

This module defines `RRPNonUniformInstance`, `RRPSigmaZeroDeltaOneNonUniform`, and the
polynomial-time reduction `rrpNonUniformToSB` to `MaxWeightSimpleBMatching` for the non-uniform
dynamic-link weight extension of **Theorem 6** (`thm:seven`, `[FPS19, Theorem 3.1]`).
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

/-- An instance `(G(S), μ_dyn, D, κ)` of RRP with non-uniform nonnegative dynamic link weights:
each listed unordered pair `{u, v}` in `dynLinks` carries weight `w ≥ 0`, and unlisted pairs
carry default weight `defaultMu ≥ 0`. -/
@[ext]
structure RRPNonUniformInstance where
  /-- The hybrid network `G(S)`. -/
  network : HybridNetwork
  /-- Explicit symmetric pairwise dynamic link weights `(u, v, w)` with `w ≥ 0`. -/
  dynLinks : List StaticLink
  /-- Default nonnegative dynamic link weight for pairs not listed in `dynLinks`. -/
  defaultMu : ℚ
  /-- Sparse list of positive node-to-node workload entries `D[u, v] > 0`. -/
  demands : List Demand
  /-- Target upper bound `κ ≥ 0` on total workload cost. -/
  kappa : ℚ
  deriving DecidableEq, Repr

/-- Binary encoding of an `RRPNonUniformInstance`. -/
enc_structure encRRPNonUniformInstance : RRPNonUniformInstance where
  network : encHybridNetwork, dynLinks : encStaticLinkList, defaultMu : encRat,
  demands : encDemandList, kappa : encRat

attribute [local fun_prop] encRRPNonUniformInstance_network_polyTime
  encRRPNonUniformInstance_dynLinks_polyTime encRRPNonUniformInstance_defaultMu_polyTime
  encRRPNonUniformInstance_demands_polyTime encRRPNonUniformInstance_kappa_polyTime
  encRRPNonUniformInstance_mk_polyTime
  encStaticLink_u_polyTime encStaticLink_v_polyTime encStaticLink_weight_polyTime
  encStaticLink_mk_polyTime encHybridNetwork_numNodes_polyTime
  encHybridNetwork_staticLinks_polyTime encHybridNetwork_numSwitches_polyTime
  encHybridNetwork_switchLinks_polyTime encHybridNetwork_mk_polyTime
  encDemand_u_polyTime encDemand_v_polyTime encDemand_amount_polyTime encDemand_mk_polyTime

/-- Dynamic link weight `μ(a, b)` for an `RRPNonUniformInstance`. -/
@[expose]
def RRPNonUniformInstance.dynWeight (inst : RRPNonUniformInstance) (a b : ℕ) : ℚ :=
  ((inst.dynLinks.find? fun e =>
    (e.u == a && e.v == b) || (e.u == b && e.v == a)).map StaticLink.weight).getD
      inst.defaultMu

theorem RRPNonUniformInstance.dynWeight_eq (inst : RRPNonUniformInstance) (a b : ℕ) :
    inst.dynWeight a b =
      ((inst.dynLinks.find? fun e =>
        (e.u == a && e.v == b) || (e.u == b && e.v == a)).map StaticLink.weight).getD
          inst.defaultMu := rfl

/-- Total link weight of a flow-path `p` starting at `cur` under non-uniform dynamic link
weights `μ`. -/
@[expose]
noncomputable def FlowPath.weightNonUniform (G : HybridNetwork) (μ : ℕ → ℕ → ℚ) (cur : ℕ) :
    List AugmentedStep → ℚ
  | [] => 0
  | s :: rest =>
    (if s.isDynamic then μ cur s.next else (G.staticLinkWeight? cur s.next).getD 0) +
      weightNonUniform G μ s.next rest

@[simp] theorem FlowPath.weightNonUniform_nil (G : HybridNetwork) (μ : ℕ → ℕ → ℚ) (cur : ℕ) :
    FlowPath.weightNonUniform G μ cur [] = 0 := rfl

@[simp] theorem FlowPath.weightNonUniform_cons (G : HybridNetwork) (μ : ℕ → ℕ → ℚ) (cur : ℕ)
    (s : AugmentedStep) (rest : List AugmentedStep) :
    FlowPath.weightNonUniform G μ cur (s :: rest) =
      (if s.isDynamic then μ cur s.next else (G.staticLinkWeight? cur s.next).getD 0) +
        FlowPath.weightNonUniform G μ s.next rest := rfl

/-- Well-formedness of an `RRPNonUniformInstance` under external-port bound `ΔS`. -/
@[expose]
def RRPNonUniformInstance.IsWellFormed (inst : RRPNonUniformInstance) (ΔS : WithTop ℕ) : Prop :=
  inst.network.IsWellFormed ∧
    (∀ e ∈ inst.dynLinks,
      e.u < inst.network.numNodes ∧ e.v < inst.network.numNodes ∧ e.u ≠ e.v ∧ 0 ≤ e.weight) ∧
    (inst.dynLinks.map StaticLink.pairKey).Nodup ∧
    0 ≤ inst.defaultMu ∧
    0 ≤ inst.kappa ∧
    (∀ v < inst.network.numNodes, (inst.network.extPortDegree v : WithTop ℕ) ≤ ΔS) ∧
    (∀ d ∈ inst.demands, d.u < inst.network.numNodes ∧ d.v < inst.network.numNodes ∧
      d.u ≠ d.v ∧ 0 < d.amount) ∧
    (inst.demands.map fun d => (d.u, d.v)).Nodup

/-- Total workload cost under non-uniform dynamic link weights. -/
@[expose]
noncomputable def totalWorkloadCostNonUniform (inst : RRPNonUniformInstance)
    (φ : ℕ → ℕ → List AugmentedStep) : ℚ :=
  (inst.demands.map fun d =>
    d.amount * FlowPath.weightNonUniform inst.network inst.dynWeight d.u (φ d.u d.v)).sum

theorem totalWorkloadCostNonUniform_eq (inst : RRPNonUniformInstance)
    (φ : ℕ → ℕ → List AugmentedStep) :
    totalWorkloadCostNonUniform inst φ =
      (inst.demands.map fun d =>
        d.amount * FlowPath.weightNonUniform inst.network inst.dynWeight d.u (φ d.u d.v)).sum :=
  rfl

/-- Non-uniform dynamic-link weight RRP problem `RRP(Δ_S, σ, δ, λ)`. -/
@[expose]
def RRPNonUniform (ΔS σ δ lam : WithTop ℕ) : Set RRPNonUniformInstance :=
  {inst | inst.IsWellFormed ΔS ∧
    ∃ N : Finset (ℕ × ℕ), inst.network.IsConfiguration N ∧
      ∃ φ : ℕ → ℕ → List AugmentedStep,
        (∀ d ∈ inst.demands,
          FlowPath.IsValid inst.network N d.u d.v (φ d.u d.v) ∧
          FlowPath.SatisfiesBounds σ δ lam (φ d.u d.v)) ∧
        totalWorkloadCostNonUniform inst φ ≤ inst.kappa}

/-- **Theorem 6 (non-uniform dynamic weights)** (`thm:seven`, `[FPS19, Theorem 3.1]`):
single-switch `RRP(σ = 0, δ = 1)` allowing non-uniform weights for dynamic links. -/
@[expose]
def RRPSigmaZeroDeltaOneNonUniform : Set RRPNonUniformInstance :=
  {inst | inst ∈ RRPNonUniform ⊤ 0 1 ⊤ ∧ inst.network.numSwitches = 1}

/-- Boolean well-formedness checker for `RRPNonUniformInstance` with unbounded `Δ_S`. -/
@[expose]
def checkWellFormedNonUniform (inst : RRPNonUniformInstance) : Bool :=
  checkWellFormed ⊤ ⟨inst.network, inst.defaultMu, inst.demands, inst.kappa⟩ &&
  (inst.dynLinks.all fun e =>
    decide (e.u < inst.network.numNodes ∧ e.v < inst.network.numNodes ∧
      e.u ≠ e.v ∧ 0 ≤ e.weight)) &&
  decide (inst.dynLinks.map StaticLink.pairKey).Nodup

theorem checkWellFormedNonUniform_iff (inst : RRPNonUniformInstance) :
    checkWellFormedNonUniform inst = true ↔ inst.IsWellFormed ⊤ := by
  simp only [checkWellFormedNonUniform, Bool.and_eq_true,
    checkWellFormed_iff ⊤ ⟨inst.network, inst.defaultMu, inst.demands, inst.kappa⟩,
    RRPInstance.isWellFormed_iff, List.all_eq_true, decide_eq_true_eq,
    RRPNonUniformInstance.IsWellFormed]
  tauto

/-- Polynomial-time reduction from single-switch non-uniform `RRP(σ = 0, δ = 1)` to
`MaxWeightSimpleBMatching`. -/
@[expose]
def rrpNonUniformToSB (inst : RRPNonUniformInstance) : SimpleBMatchingInstance :=
  if !(checkWellFormedNonUniform inst && (inst.network.numSwitches == 1)) then
    ⟨0, [], [], 1⟩
  else
    let G := inst.network
    let n := G.numNodes
    let dist := fwAllPairs G
    let cap := (List.range n).map fun v => min (G.extPortDegree v) n
    let someSum : ℚ := ((inst.demands.filter fun d =>
      (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
        d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
    let noneSum : ℚ := ((inst.demands.filter fun d =>
      !(dist.getD (d.u * n + d.v) none).isSome).map fun d =>
        d.amount * inst.dynWeight d.u d.v).sum
    let kNone : ℕ := (inst.demands.filter fun d =>
      !(dist.getD (d.u * n + d.v) none).isSome).length
    let Mbig : ℚ := someSum + inst.kappa + 1
    let Btot : ℚ := someSum + noneSum + (kNone : ℚ) * Mbig
    if kNone == 0 && decide (someSum ≤ inst.kappa) then
      ⟨0, [], [], 0⟩
    else
      let edges : List WeightedEdge := (List.range n).flatMap fun u =>
        ((List.range n).filter fun v => decide (u < v)).map fun v =>
          let sav (a b : ℕ) : ℚ :=
            match inst.demands.find? (fun d => d.u == a && d.v == b) with
            | none => 0
            | some d =>
              match dist.getD (a * n + b) none with
              | none => Mbig
              | some s =>
                let mu := inst.dynWeight a b
                if mu ≤ s then d.amount * (s - mu) else 0
          ⟨u, v, sav u v + sav v u⟩
      ⟨n, cap, edges, Btot - inst.kappa⟩

theorem rrpNonUniformToSB_eq (inst : RRPNonUniformInstance) :
    rrpNonUniformToSB inst =
      if !(checkWellFormedNonUniform inst && (inst.network.numSwitches == 1)) then
        ⟨0, [], [], 1⟩
      else
        let G := inst.network
        let n := G.numNodes
        let dist := fwAllPairs G
        let cap := (List.range n).map fun v => min (G.extPortDegree v) n
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let noneSum : ℚ := ((inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * inst.dynWeight d.u d.v).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        let Mbig : ℚ := someSum + inst.kappa + 1
        let Btot : ℚ := someSum + noneSum + (kNone : ℚ) * Mbig
        if kNone == 0 && decide (someSum ≤ inst.kappa) then
          ⟨0, [], [], 0⟩
        else
          let edges : List WeightedEdge := (List.range n).flatMap fun u =>
            ((List.range n).filter fun v => decide (u < v)).map fun v =>
              let sav (a b : ℕ) : ℚ :=
                match inst.demands.find? (fun d => d.u == a && d.v == b) with
                | none => 0
                | some d =>
                  match dist.getD (a * n + b) none with
                  | none => Mbig
                  | some s =>
                    let mu := inst.dynWeight a b
                    if mu ≤ s then d.amount * (s - mu) else 0
              ⟨u, v, sav u v + sav v u⟩
          ⟨n, cap, edges, Btot - inst.kappa⟩ := rfl

attribute [local irreducible] encRRPNonUniformInstance encRRPInstance encHybridNetwork encDemand
  encStaticLink encNat encUnary encRat in
private theorem computableInPolyTime_checkWellFormedNonUniform :
    ComputableInPolyTime checkWellFormedNonUniform encRRPNonUniformInstance encBool := by
  unfold checkWellFormedNonUniform
  have htoBase : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        (⟨inst.network, inst.defaultMu, inst.demands, inst.kappa⟩ : RRPInstance))
      encRRPNonUniformInstance encRRPInstance :=
    encRRPInstance_mk_polyTime
      (encRRPNonUniformInstance_network_polyTime id')
      (encRRPNonUniformInstance_defaultMu_polyTime id')
      (encRRPNonUniformInstance_demands_polyTime id')
      (encRRPNonUniformInstance_kappa_polyTime id')
  have hbase := (computableInPolyTime_checkWellFormed ⊤).comp' htoBase
  have hG := encRRPNonUniformInstance_network_polyTime id'
  have hn_b := unary_to_binary.comp' (encHybridNetwork_numNodes_polyTime hG)
  have hdyn := encRRPNonUniformInstance_dynLinks_polyTime id'
  have hc1 : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance => inst.dynLinks.all fun e =>
        decide (e.u < inst.network.numNodes ∧ e.v < inst.network.numNodes ∧
          e.u ≠ e.v ∧ 0 ≤ e.weight)) encRRPNonUniformInstance encBool := by
    refine allWithInput (encA := encStaticLink) hdyn ?_
    have hn : ComputableInPolyTime
        (fun p : RRPNonUniformInstance × StaticLink => p.1.network.numNodes)
        (encPair encRRPNonUniformInstance encStaticLink) encNat :=
      hn_b.comp' (fst' id')
    have hu : ComputableInPolyTime (fun p : RRPNonUniformInstance × StaticLink => p.2.u)
        (encPair encRRPNonUniformInstance encStaticLink) encNat :=
      encStaticLink_u_polyTime (snd' id')
    have hv : ComputableInPolyTime (fun p : RRPNonUniformInstance × StaticLink => p.2.v)
        (encPair encRRPNonUniformInstance encStaticLink) encNat :=
      encStaticLink_v_polyTime (snd' id')
    have hw : ComputableInPolyTime (fun p : RRPNonUniformInstance × StaticLink => p.2.weight)
        (encPair encRRPNonUniformInstance encStaticLink) encRat :=
      encStaticLink_weight_polyTime (snd' id')
    have hand := bool_and' (binary_lt' hu hn)
      (bool_and' (binary_lt' hv hn) (bool_and' (decide_ne hu hv) (rat_le' (const (0 : ℚ)) hw)))
    have hf : (fun p : RRPNonUniformInstance × StaticLink =>
        decide (p.2.u < p.1.network.numNodes) &&
          (decide (p.2.v < p.1.network.numNodes) &&
            (decide (p.2.u ≠ p.2.v) && decide (0 ≤ p.2.weight)))) =
        (fun p : RRPNonUniformInstance × StaticLink =>
          decide (p.2.u < p.1.network.numNodes ∧ p.2.v < p.1.network.numNodes ∧
            p.2.u ≠ p.2.v ∧ 0 ≤ p.2.weight)) := funext fun _ => by simp
    exact hf ▸ hand
  have hc2 : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance => decide (inst.dynLinks.map StaticLink.pairKey).Nodup)
      encRRPNonUniformInstance encBool := by
    have hmap : ComputableInPolyTime
        (fun inst : RRPNonUniformInstance => inst.dynLinks.map StaticLink.pairKey)
        encRRPNonUniformInstance (encList (encPair encNat encNat)) := by
      refine (map (encA := encStaticLink) ?_).comp' hdyn
      have hu := encStaticLink_u_polyTime id'
      have hv := encStaticLink_v_polyTime id'
      have hlt := binary_lt' hu hv
      have hmin : ComputableInPolyTime (fun e : StaticLink => min e.u e.v) encStaticLink encNat :=
        (funext fun e => by simp only [decide_eq_true_eq]; split_ifs <;> omega :
          (fun e : StaticLink => if decide (e.u < e.v) = true then e.u else e.v) =
          (fun e : StaticLink => min e.u e.v)) ▸ ite hlt hu hv
      have hmax : ComputableInPolyTime (fun e : StaticLink => max e.u e.v) encStaticLink encNat :=
        (funext fun e => by simp only [decide_eq_true_eq]; split_ifs <;> omega :
          (fun e : StaticLink => if decide (e.u < e.v) = true then e.v else e.u) =
          (fun e : StaticLink => max e.u e.v)) ▸ ite hlt hv hu
      exact (funext fun e => rfl :
        (fun e : StaticLink => (min e.u e.v, max e.u e.v)) = StaticLink.pairKey) ▸ hmin.prod hmax
    exact decide_nodup (encA := encPair encNat encNat) hmap
  exact bool_and' (bool_and' hbase hc1) hc2

attribute [local irreducible] encRRPNonUniformInstance encHybridNetwork encDemand encStaticLink
  encNat encUnary encRat in
private theorem computableInPolyTime_dynWeight :
    ComputableInPolyTime
      (fun p : RRPNonUniformInstance × (ℕ × ℕ) => p.1.dynWeight p.2.1 p.2.2)
      (encPair encRRPNonUniformInstance (encPair encNat encNat)) encRat := by
  simp only [RRPNonUniformInstance.dynWeight_eq]
  let encP := encPair encRRPNonUniformInstance (encPair encNat encNat)
  have hfind : ComputableInPolyTime
      (fun p : RRPNonUniformInstance × (ℕ × ℕ) =>
        p.1.dynLinks.find? fun e =>
          (e.u == p.2.1 && e.v == p.2.2) || (e.u == p.2.2 && e.v == p.2.1))
      encP (encOption encStaticLink) := by
    refine findWithInput (encA := encStaticLink)
      (encRRPNonUniformInstance_dynLinks_polyTime (fst' id')) ?_
    have eqB {f g : ((RRPNonUniformInstance × (ℕ × ℕ)) × StaticLink) → ℕ}
        (hf : ComputableInPolyTime f (encPair encP encStaticLink) encNat)
        (hg : ComputableInPolyTime g (encPair encP encStaticLink) encNat) :
        ComputableInPolyTime (fun s => f s == g s) (encPair encP encStaticLink) encBool :=
      (funext fun s => by by_cases h : f s = g s <;> simp [h] :
        (fun s => !decide (f s ≠ g s)) = fun s => f s == g s) ▸ (bool_not.comp' (decide_ne hf hg))
    have heu : ComputableInPolyTime
        (fun s : (RRPNonUniformInstance × (ℕ × ℕ)) × StaticLink => s.2.u)
        (encPair encP encStaticLink) encNat :=
      encStaticLink_u_polyTime (snd' id')
    have hev : ComputableInPolyTime
        (fun s : (RRPNonUniformInstance × (ℕ × ℕ)) × StaticLink => s.2.v)
        (encPair encP encStaticLink) encNat :=
      encStaticLink_v_polyTime (snd' id')
    have ha : ComputableInPolyTime
        (fun s : (RRPNonUniformInstance × (ℕ × ℕ)) × StaticLink => s.1.2.1)
        (encPair encP encStaticLink) encNat :=
      fst' (snd' (fst' id'))
    have hb : ComputableInPolyTime
        (fun s : (RRPNonUniformInstance × (ℕ × ℕ)) × StaticLink => s.1.2.2)
        (encPair encP encStaticLink) encNat :=
      snd' (snd' (fst' id'))
    exact bool_or' (bool_and' (eqB heu ha) (eqB hev hb)) (bool_and' (eqB heu hb) (eqB hev ha))
  exact optionGetDWithInput
    (optionMapWithInput hfind (encStaticLink_weight_polyTime (snd' id')))
    (encRRPNonUniformInstance_defaultMu_polyTime (fst' id'))

attribute [local irreducible] encRRPNonUniformInstance encHybridNetwork encDemand encStaticLink
  encSimpleBMatching encWeightedEdge encNat encUnary encRat in
/-- `rrpNonUniformToSB` is computable in polynomial time. -/
theorem computableInPolyTime_rrpNonUniformToSB :
    ComputableInPolyTime rrpNonUniformToSB encRRPNonUniformInstance encSimpleBMatching := by
  have hG := encRRPNonUniformInstance_network_polyTime id'
  have hn := encHybridNetwork_numNodes_polyTime hG
  have hn_b := unary_to_binary.comp' hn
  have hdem := encRRPNonUniformInstance_demands_polyTime id'
  have hkap := encRRPNonUniformInstance_kappa_polyTime id'
  have hfw := computableInPolyTime_fwAllPairs.comp' hG
  have hwf : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        !(checkWellFormedNonUniform inst && (inst.network.numSwitches == 1)))
      encRRPNonUniformInstance encBool :=
    bool_not.comp' (bool_and' computableInPolyTime_checkWellFormedNonUniform
      (unary_beq (encHybridNetwork_numSwitches_polyTime hG) (const 1)))
  have hcap : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        (List.range inst.network.numNodes).map fun v =>
          min (inst.network.extPortDegree v) inst.network.numNodes)
      encRRPNonUniformInstance (encList encUnary) := by
    refine mapWithInput (encA := encUnary) (encB := encUnary) (range.comp' hn) ?_
    have hswl : ComputableInPolyTime
        (fun q : RRPNonUniformInstance × ℕ => q.1.network.switchLinks)
        (encPair encRRPNonUniformInstance encUnary) (encList (encPair encNat encNat)) :=
      encHybridNetwork_switchLinks_polyTime (hG.comp' (fst' id'))
    have hflt : ComputableInPolyTime
        (fun q : RRPNonUniformInstance × ℕ => q.1.network.switchLinks.filter fun p => p.1 == q.2)
        (encPair encRRPNonUniformInstance encUnary) (encList (encPair encNat encNat)) := by
      refine filterWithInput (encA := encPair encNat encNat) hswl ?_
      have hne : ComputableInPolyTime
          (fun s : (RRPNonUniformInstance × ℕ) × (ℕ × ℕ) => decide (s.2.1 ≠ s.1.2))
          (encPair (encPair encRRPNonUniformInstance encUnary) (encPair encNat encNat)) encBool :=
        decide_ne (fst' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
      have hf : (fun s : (RRPNonUniformInstance × ℕ) × (ℕ × ℕ) => !decide (s.2.1 ≠ s.1.2)) =
          (fun s : (RRPNonUniformInstance × ℕ) × (ℕ × ℕ) => s.2.1 == s.1.2) :=
        funext fun s => by by_cases h : s.2.1 = s.1.2 <;> simp [h]
      exact hf ▸ (bool_not.comp' hne)
    have hdeg := (length_list (encPair encNat encNat)).comp' hflt
    have hmin := ite (unary_le' hdeg (hn.comp' (fst' id'))) hdeg (hn.comp' (fst' id'))
    convert hmin using 1
    funext q; simp only [HybridNetwork.extPortDegree_eq]
    by_cases h : (q.1.network.switchLinks.filter fun p => p.1 == q.2).length ≤ q.1.network.numNodes
    · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_left h]
    · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_right (le_of_not_ge h)]
  have heq_g : ∀ (l : List (Option ℚ)) (i : ℕ), l.getD (min l.length i) none = l.getD i none :=
    fun l i => by
      by_cases h : i < l.length
      · rw [Nat.min_eq_right (le_of_lt h)]
      · rw [Nat.min_eq_left (le_of_not_gt h), List.getD_eq_default _ _ (le_refl _),
          List.getD_eq_default _ _ (le_of_not_gt h)]
  have hdist_d : ComputableInPolyTime
      (fun q : RRPNonUniformInstance × Demand =>
        (fwAllPairs q.1.network).getD (q.2.u * q.1.network.numNodes + q.2.v) none)
      (encPair encRRPNonUniformInstance encDemand) (encOption encRat) := by
    have htbl : ComputableInPolyTime
        (fun q : RRPNonUniformInstance × Demand => fwAllPairs q.1.network)
        (encPair encRRPNonUniformInstance encDemand) (encList (encOption encRat)) :=
      hfw.comp' (fst' id')
    have hlen := (length_list (encOption encRat)).comp' htbl
    have hidx := binary_add'
      (binary_mul' (encDemand_u_polyTime (snd' id')) (hn_b.comp' (fst' id')))
      (encDemand_v_polyTime (snd' id'))
    exact (funext fun q : RRPNonUniformInstance × Demand =>
      heq_g (fwAllPairs q.1.network) (q.2.u * q.1.network.numNodes + q.2.v)) ▸
      listGetDWithInput (encA := encOption encRat) (fallback := none) htbl
        (binary_min_unary' hlen hidx)
  have hfltSome : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        inst.demands.filter fun d =>
          ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome)
      encRRPNonUniformInstance (encList encDemand) :=
    filterWithInput (encA := encDemand) hdem (optionIsSome hdist_d)
  have hfltNone : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome)
      encRRPNonUniformInstance (encList encDemand) :=
    filterWithInput (encA := encDemand) hdem (bool_not.comp' (optionIsSome hdist_d))
  have hsome : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        ((inst.demands.filter fun d =>
          ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).map
          fun d => d.amount *
            ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).getD 0).sum)
      encRRPNonUniformInstance encRat :=
    computableInPolyTime_ratSum.comp'
      (mapWithInput (encA := encDemand) (encB := encRat) hfltSome
        (rat_mul' (encDemand_amount_polyTime (snd' id'))
          (optionGetDWithInput hdist_d (const (0 : ℚ)))))
  have hmu_d : ComputableInPolyTime
      (fun q : RRPNonUniformInstance × Demand => q.1.dynWeight q.2.u q.2.v)
      (encPair encRRPNonUniformInstance encDemand) encRat :=
    computableInPolyTime_dynWeight.comp'
      ((fst' id').prod ((encDemand_u_polyTime (snd' id')).prod (encDemand_v_polyTime (snd' id'))))
  have hnone : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        ((inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).map
          fun d => d.amount * inst.dynWeight d.u d.v).sum)
      encRRPNonUniformInstance encRat :=
    computableInPolyTime_ratSum.comp'
      (mapWithInput (encA := encDemand) (encB := encRat) hfltNone
        (rat_mul' (encDemand_amount_polyTime (snd' id')) hmu_d))
  have hkNone : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        (inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).length)
      encRRPNonUniformInstance encUnary := (length_list encDemand).comp' hfltNone
  have hMbig : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        someSum + inst.kappa + 1)
      encRRPNonUniformInstance encRat := rat_add' (rat_add' hsome hkap) (const (1 : ℚ))
  have hBtot : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let noneSum : ℚ := ((inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * inst.dynWeight d.u d.v).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        let Mbig : ℚ := someSum + inst.kappa + 1
        someSum + noneSum + (kNone : ℚ) * Mbig)
      encRRPNonUniformInstance encRat :=
    rat_add' (rat_add' hsome hnone)
      (rat_mul' (rat_natCast.comp' (unary_to_binary.comp' hkNone)) hMbig)
  have hedges : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let Mbig : ℚ := someSum + inst.kappa + 1
        (List.range n).flatMap fun u =>
          ((List.range n).filter fun v => decide (u < v)).map fun v =>
            let sav (a b : ℕ) : ℚ :=
              match inst.demands.find? (fun d => d.u == a && d.v == b) with
              | none => 0
              | some d =>
                match dist.getD (a * n + b) none with
                | none => Mbig
                | some s =>
                  let mu := inst.dynWeight a b
                  if mu ≤ s then d.amount * (s - mu) else 0
            (⟨u, v, sav u v + sav v u⟩ : WeightedEdge))
      encRRPNonUniformInstance (encList encWeightedEdge) := by
    have hsav : ComputableInPolyTime
        (fun p : RRPNonUniformInstance × (ℕ × ℕ) =>
          let G := p.1.network; let n := G.numNodes; let dist := fwAllPairs G
          let someSum : ℚ := ((p.1.demands.filter fun d =>
            (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
              d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
          let Mbig : ℚ := someSum + p.1.kappa + 1
          match p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2) with
          | none => (0 : ℚ)
          | some d =>
            match dist.getD (p.2.1 * n + p.2.2) none with
            | none => Mbig
            | some s =>
              let mu := p.1.dynWeight p.2.1 p.2.2
              if mu ≤ s then d.amount * (s - mu) else 0)
        (encPair encRRPNonUniformInstance (encPair encUnary encUnary)) encRat := by
      let encP := encPair encRRPNonUniformInstance (encPair encUnary encUnary)
      have hfind : ComputableInPolyTime
          (fun p : RRPNonUniformInstance × (ℕ × ℕ) =>
            p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2))
          encP (encOption encDemand) := by
        refine findWithInput (encA := encDemand) (hdem.comp' (fst' id')) ?_
        have eqB {f g : ((RRPNonUniformInstance × (ℕ × ℕ)) × Demand) → ℕ}
            (hf : ComputableInPolyTime f (encPair encP encDemand) encNat)
            (hg : ComputableInPolyTime g (encPair encP encDemand) encNat) :
            ComputableInPolyTime (fun s => f s == g s) (encPair encP encDemand) encBool :=
          (funext fun s => by by_cases h : f s = g s <;> simp [h] :
            (fun s => !decide (f s ≠ g s)) = fun s => f s == g s) ▸
            (bool_not.comp' (decide_ne hf hg))
        exact bool_and'
          (eqB (encDemand_u_polyTime (snd' id')) (unary_to_binary.comp' (fst' (snd' (fst' id')))))
          (eqB (encDemand_v_polyTime (snd' id')) (unary_to_binary.comp' (snd' (snd' (fst' id')))))
      have hdist_p : ComputableInPolyTime
          (fun s : (RRPNonUniformInstance × (ℕ × ℕ)) × Demand =>
            (fwAllPairs s.1.1.network).getD (s.1.2.1 * s.1.1.network.numNodes + s.1.2.2) none)
          (encPair encP encDemand) (encOption encRat) :=
        listGetDWithInput (encA := encOption encRat) (fallback := none)
          (hfw.comp' (fst' (fst' id')))
          (unary_add' (unary_mul' (fst' (snd' (fst' id'))) (hn.comp' (fst' (fst' id'))))
            (snd' (snd' (fst' id'))))
      have hmu_s : ComputableInPolyTime
          (fun s : ((RRPNonUniformInstance × (ℕ × ℕ)) × Demand) × ℚ =>
            s.1.1.1.dynWeight s.1.1.2.1 s.1.1.2.2)
          (encPair (encPair encP encDemand) encRat) encRat :=
        computableInPolyTime_dynWeight.comp'
          ((fst' (fst' (fst' id'))).prod
            ((unary_to_binary.comp' (fst' (snd' (fst' (fst' id'))))).prod
              (unary_to_binary.comp' (snd' (snd' (fst' (fst' id')))))))
      have hinner := optionElimWithInput (encA := encPair encP encDemand) (encB := encRat)
        (encC := encRat)
        (body := fun (s : (RRPNonUniformInstance × (ℕ × ℕ)) × Demand) (x : ℚ) =>
          if decide (s.1.1.dynWeight s.1.2.1 s.1.2.2 ≤ x) = true then
            s.2.amount * (x - s.1.1.dynWeight s.1.2.1 s.1.2.2)
          else 0)
        hdist_p (hMbig.comp' (fst' (fst' id')))
        (ite (rat_le' hmu_s (snd' id'))
          (rat_mul' (encDemand_amount_polyTime (snd' (fst' id'))) (rat_sub' (snd' id') hmu_s))
          (const (0 : ℚ)))
      have houter := optionElimWithInput (encA := encP) (encB := encDemand) (encC := encRat)
        (body := fun (p : RRPNonUniformInstance × (ℕ × ℕ)) (d : Demand) =>
          ((fwAllPairs p.1.network).getD (p.2.1 * p.1.network.numNodes + p.2.2) none).elim
            (let G := p.1.network; let n := G.numNodes; let dist := fwAllPairs G
             let someSum : ℚ := ((p.1.demands.filter fun d =>
               (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
                 d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
             someSum + p.1.kappa + 1)
            (fun x =>
              if decide (p.1.dynWeight p.2.1 p.2.2 ≤ x) = true then
                d.amount * (x - p.1.dynWeight p.2.1 p.2.2)
              else 0))
        hfind (const (0 : ℚ)) hinner
      convert houter using 1
      funext p; dsimp only
      cases p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2) with
      | none => rfl
      | some d =>
        cases (fwAllPairs p.1.network).getD (p.2.1 * p.1.network.numNodes + p.2.2) none with
        | none => rfl
        | some s => simp only [Option.elim, decide_eq_true_eq]
    refine flatMapWithInput (encA := encUnary) (encB := encWeightedEdge) (range.comp' hn) ?_
    have hfltV : ComputableInPolyTime
        (fun q : RRPNonUniformInstance × ℕ =>
          (List.range q.1.network.numNodes).filter fun v => decide (q.2 < v))
        (encPair encRRPNonUniformInstance encUnary) (encList encUnary) :=
      filterWithInput (encA := encUnary) (range.comp' (hn.comp' (fst' id')))
        (unary_lt' (snd' (fst' id')) (snd' id'))
    refine mapWithInput (encA := encUnary) (encB := encWeightedEdge) hfltV ?_
    have hu_b : ComputableInPolyTime (fun s : (RRPNonUniformInstance × ℕ) × ℕ => s.1.2)
        (encPair (encPair encRRPNonUniformInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp' (snd' (fst' id'))
    have hv_b : ComputableInPolyTime (fun s : (RRPNonUniformInstance × ℕ) × ℕ => s.2)
        (encPair (encPair encRRPNonUniformInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp' (snd' id')
    have hs1 := hsav.comp' ((fst' (fst' id')).prod ((snd' (fst' id')).prod (snd' id')))
    have hs2 := hsav.comp' ((fst' (fst' id')).prod ((snd' id').prod (snd' (fst' id'))))
    exact encWeightedEdge_mk_polyTime hu_b hv_b (rat_add' hs1 hs2)
  rw [funext rrpNonUniformToSB_eq]
  have htriv : ComputableInPolyTime
      (fun inst : RRPNonUniformInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        kNone == 0 && decide (someSum ≤ inst.kappa))
      encRRPNonUniformInstance encBool :=
    bool_and' (unary_beq hkNone (const 0)) (rat_le' hsome hkap)
  exact ite hwf (const (⟨0, [], [], 1⟩ : SimpleBMatchingInstance))
    (ite htriv (const (⟨0, [], [], 0⟩ : SimpleBMatchingInstance))
      (encSimpleBMatching_mk_polyTime hn hcap hedges (rat_sub' hBtot hkap)))

end Papers.arxiv_2401_13359
