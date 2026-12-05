module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.HypergraphSim
public import Papers.arxiv_2402_13985.PrimalDualMHVC

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributed Primal-Dual MHVC Protocol & Claim 11 (`clm:MWHVCAlgorithmComplexity`)

This module packages the quantized primal-dual scaling iteration (`PrimalDualMHVC.lean`) as a
graph-independent `UniformHypergraphProtocol` (`pdProtocol`) using `O(log log(W + 1/δ))`-bit
`BitVec` messages in both directions, and combines it with the `LOCAL`/`CONGEST` hypergraph
simulation compilers (`HypergraphSim.lean`, `HypergraphSimCongest.lean`) to prove:

- **Claim 11** (`clm:MWHVCAlgorithmComplexity`, Ben-Basat–Even–Kawarabayashi–Schwartzman,
  PODC 2019):
  - `claim11_f_approx`: exact `f`-approximation for integer-weighted (and unweighted) MHVC in
    `O(log Δ + f log(|V| W))` rounds using `O(log log(f |V| W))`-bit messages (`LOCAL` & `CONGEST`).
  - `claim11_f_plus_eps_approx`: `(f + ε)`-approximation for real-weighted MHVC with
    `ε ≥ 2 ^ (-c * (⌈log₂ Δ⌉)^{0.99})` in `O(f (log f + c) * log Δ / log log Δ)` rounds using
    `O(log log(W + 1/δ))`-bit messages (`LOCAL` & `CONGEST`).
- **Theorem 3** (`theorem:threeInLOCAL`, Section 4):
  - `local_mtet_three_approx` & `local_weighted_mtet_three_approx`: `3`-approx for MTET in
    `O(log n)` (weighted `O(log(n W))`) `LOCAL` rounds.
  - `local_mtet_three_plus_eps_approx` & `local_weighted_mtet_three_plus_eps_approx`:
    `(3 + ε)`-approx for MTET in `O(log n / log log n)` `LOCAL` rounds.
  - `congest_mtet_three_approx` & `congest_weighted_mtet_three_approx`: `3`-approx for MTET in
    `O(Δ log n)` (weighted `O(Δ log(n W))`) `CONGEST` rounds with `O(log n)`-bit messages.
  - `congest_mtet_three_plus_eps_approx` & `congest_weighted_mtet_three_plus_eps_approx`:
    `(3 + ε)`-approx for MTET in `O(Δ log n / log log n)` `CONGEST` rounds with `O(log n)`-bit
    messages.
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 1. Distributed `UniformHypergraphProtocol` Implementation (`pdProtocol`) -/

section PDProtocol

/-- Message bit-width sufficient for lossless `BitVec` encoding in `pdProtocol`:
`O(log log(W + 1 / δ))` bits. -/
@[expose] noncomputable def pdMsgBits (W : ℕ) (δ : ℝ) : ℕ :=
  Nat.clog 2 (max (Nat.log 2 W) (4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3) + 1)

/-- Local hypergraph node state in `pdProtocol`. -/
structure PDVState (EId : Type*) where
  /-- Vertex weight `w(v) ≥ 1`. -/
  weight : ℝ
  /-- Incident hyperedge identifier set. -/
  incEdges : Finset EId
  /-- Active flag (`false` means frozen into the cover). -/
  vAct : Bool
  /-- Residual weight `r_t(v)`. -/
  res : ℝ
  /-- Local mirror of active flags for incident hyperedges. -/
  eActMap : EId → Bool
  /-- Local mirror of integer working-dual exponents for incident hyperedges. -/
  eExpMap : EId → ℤ
  /-- Most recent quantized rescaling exponent `k_t(v)` to send in Phase 2. -/
  lastK : ℕ

/-- Local hyperedge state in `pdProtocol`. -/
structure PDEState (VId : Type*) where
  /-- Incident vertex identifier set. -/
  incVerts : Finset VId
  /-- Active flag (`false` means already covered). -/
  eAct : Bool
  /-- Integer working-dual exponent `E_t(e)`. -/
  exp : ℤ
  /-- Minimum quantized log-weight `min_{v ∈ e} ⌊log₂ ⌊w(v)⌋₊⌋` learned in round `0`. -/
  bMin : ℕ
  /-- Hit flag from Phase 0. -/
  lastHit : Bool
  /-- Maximum rescaling exponent `max_{v ∈ e} k_t(v)` from Phase 2. -/
  lastKMax : ℕ

/-- Local active load computed by a hypergraph node from its `PDVState`. -/
@[expose] noncomputable def pdLocalLoad {EId : Type*} (st : PDVState EId) : ℝ :=
  ∑ eid ∈ st.incEdges.filter (fun eid => st.eActMap eid = true), (2 : ℝ) ^ (-st.eExpMap eid)

/-- Node-to-hyperedge send function of `pdProtocol`. -/
@[expose] noncomputable def pdSendV {VId EId : Type*} (q B_H : ℕ) (r : ℕ) (_vid : VId)
    (st : PDVState EId) (_eid : EId) : BitVec B_H :=
  if r = 0 then BitVec.ofNat B_H (pdLogWeight st.weight)
  else if r = 1 then 0
  else
    let phase := (r - 2) % 4
    if phase = 0 then
      let _ := Classical.propDecidable
        (st.vAct = true ∧ st.res / (2 * (2 : ℝ) ^ q) ≤ pdLocalLoad st)
      if st.vAct = true ∧ st.res / (2 * (2 : ℝ) ^ q) ≤ pdLocalLoad st then BitVec.ofNat B_H 1
      else 0
    else if phase = 2 then
      BitVec.ofNat B_H (2 * st.lastK + if st.vAct = true then 0 else 1)
    else 0

/-- Hyperedge-to-node send function of `pdProtocol`. -/
@[expose] def pdSendE {VId EId : Type*} (B_H : ℕ) (r : ℕ) (_eid : EId)
    (st : PDEState VId) (_vid : VId) : BitVec B_H :=
  if r = 0 then 0
  else if r = 1 then BitVec.ofNat B_H st.bMin
  else
    let phase := (r - 2) % 4
    if phase = 1 then
      if st.lastHit = true then BitVec.ofNat B_H 1 else 0
    else if phase = 3 then
      BitVec.ofNat B_H
        (4 * st.lastKMax + 2 * (if st.lastHit = true then 1 else 0) +
          (if st.eAct = true then 1 else 0))
    else 0

/-- Node receive transition of `pdProtocol`. -/
@[expose] noncomputable def pdRecvV {VId EId : Type*} [DecidableEq EId]
    (Δ q B_H : ℕ) (δ : ℝ) (r : ℕ) (_vid : VId) (st : PDVState EId)
    (inc : EId → Option (BitVec B_H)) : PDVState EId :=
  if r = 0 then st
  else if r = 1 then
    { st with
      eExpMap := fun eid =>
        (Nat.clog 2 (max Δ 1) : ℤ) - ((((inc eid).map BitVec.toNat).getD 0 : ℕ) : ℤ) }
  else
    let phase := (r - 2) % 4
    if phase = 1 then
      let r' := st.res -
        ∑ eid ∈ st.incEdges.filter (fun eid => (((inc eid).map BitVec.toNat).getD 0) = 1),
          (2 : ℝ) ^ (-st.eExpMap eid)
      let _ := Classical.propDecidable (st.vAct = true ∧ δ * st.weight < r')
      let vAct' := decide (st.vAct = true ∧ δ * st.weight < r')
      let _ := Classical.propDecidable (st.vAct = true ∧ δ * st.weight < r' ∧ 0 < r')
      let k' :=
        if h : st.vAct = true ∧ δ * st.weight < r' ∧ 0 < r' then
          have hex : ∃ k : ℕ, st.res ≤ (2 : ℝ) ^ k * r' := by
            obtain ⟨k, hk⟩ := exists_nat_gt (st.res / r')
            refine ⟨k, ?_⟩
            have h1 : st.res / r' ≤ (2 : ℝ) ^ k :=
              (le_of_lt hk).trans (by exact_mod_cast le_of_lt Nat.lt_two_pow_self)
            exact (div_le_iff₀ h.2.2).mp h1
          let _ := Classical.decPred (fun k : ℕ => st.res ≤ (2 : ℝ) ^ k * r')
          Nat.find hex
        else 0
      { st with vAct := vAct', res := r', lastK := k' }
    else if phase = 3 then
      { st with
        eActMap := fun eid =>
          if eid ∈ st.incEdges then decide ((((inc eid).map BitVec.toNat).getD 0) % 2 = 1)
          else false
        eExpMap := fun eid =>
          if eid ∈ st.incEdges ∧ st.eActMap eid = true then
            let code := ((inc eid).map BitVec.toNat).getD 0
            if (code / 2) % 2 = 1 then st.eExpMap eid + ((code / 4 : ℕ) : ℤ)
            else st.eExpMap eid - (q : ℤ)
          else st.eExpMap eid }
    else st

/-- Hyperedge receive transition of `pdProtocol`. -/
@[expose] def pdRecvE {VId EId : Type*}
    (Δ q B_H : ℕ) (r : ℕ) (_eid : EId) (st : PDEState VId)
    (inc : VId → Option (BitVec B_H)) : PDEState VId :=
  if r = 0 then
    let vals := st.incVerts.image fun vid => ((inc vid).map BitVec.toNat).getD 0
    let bm := if h : vals.Nonempty then vals.min' h else 0
    { st with bMin := bm, exp := (Nat.clog 2 (max Δ 1) : ℤ) - (bm : ℤ) }
  else if r = 1 then st
  else
    let phase := (r - 2) % 4
    if phase = 0 then
      let hit := decide (st.eAct = true ∧
        ∃ vid ∈ st.incVerts, (((inc vid).map BitVec.toNat).getD 0) = 1)
      { st with lastHit := hit }
    else if phase = 2 then
      let allAct := decide (∀ vid ∈ st.incVerts, (((inc vid).map BitVec.toNat).getD 0) % 2 = 0)
      let eAct' := st.eAct && allAct
      let kVals := st.incVerts.image fun vid => (((inc vid).map BitVec.toNat).getD 0) / 2
      let kMax := if h : kVals.Nonempty then kVals.max' h else 0
      let exp' :=
        if st.eAct = true then
          if st.lastHit = true then st.exp + (kMax : ℤ) else st.exp - (q : ℤ)
        else st.exp
      { st with eAct := eAct', exp := exp', lastKMax := kMax }
    else st

/-- Graph-independent `UniformHypergraphProtocol` implementing the quantized power-of-`2`
primal-dual scaling algorithm (`pdIter`) using `BitVec B_H` messages in both directions. -/
@[expose] noncomputable def pdProtocol (VId EId : Type*) [DecidableEq EId]
    (Δ q B_H : ℕ) (δ : ℝ) :
    UniformHypergraphProtocol VId EId ℝ (PDVState EId) (PDEState VId)
      (BitVec B_H) (BitVec B_H) where
  initV _ w incE :=
    { weight := w
      incEdges := incE
      vAct := true
      res := w
      eActMap := fun _ => true
      eExpMap := fun _ => 0
      lastK := 0 }
  initE _ incV :=
    { incVerts := incV
      eAct := true
      exp := 0
      bMin := 0
      lastHit := false
      lastKMax := 0 }
  sendV := pdSendV q B_H
  sendE := pdSendE B_H
  recvV := pdRecvV Δ q B_H δ
  recvE := pdRecvE Δ q B_H
  outputV _ st := !st.vAct

private lemma pdMsgBits_bounds {W B_H : ℕ} {δ : ℝ} (hB : pdMsgBits W δ ≤ B_H) :
    Nat.log 2 W < 2 ^ B_H ∧ 4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3 < 2 ^ B_H := by
  have hpow : max (Nat.log 2 W) (4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3) + 1 ≤ 2 ^ B_H :=
    (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) hB)
  have h1 : Nat.log 2 W ≤ max (Nat.log 2 W) (4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3) :=
    le_max_left _ _
  have h2 : 4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3 ≤
      max (Nat.log 2 W) (4 * Nat.clog 2 (Nat.ceil (1 / δ)) + 3) := le_max_right _ _
  omega

private lemma pdLogWeight_le_log {x : ℝ} {W : ℕ} (hxW : x ≤ W) :
    pdLogWeight x ≤ Nat.log 2 W := by
  apply Nat.log_mono_right
  exact Nat.floor_le_of_le (by exact_mod_cast hxW)

private lemma pdRecvV_phase1_congr {EId : Type*} (st : PDVState EId) (δ w0 r0 r' r'' : ℝ)
    (a0 : Bool) (hw : st.weight = w0) (ha : st.vAct = a0) (hres : st.res = r0) (hr' : r' = r'') :
    (let _ := Classical.propDecidable (st.vAct = true ∧ δ * st.weight < r')
     let _ := Classical.propDecidable (st.vAct = true ∧ δ * st.weight < r' ∧ 0 < r')
     { st with
       vAct := decide (st.vAct = true ∧ δ * st.weight < r')
       res := r'
       lastK := if h : st.vAct = true ∧ δ * st.weight < r' ∧ 0 < r' then
         have hex : ∃ k : ℕ, st.res ≤ (2 : ℝ) ^ k * r' := by
           obtain ⟨k, hk⟩ := exists_nat_gt (st.res / r')
           refine ⟨k, (div_le_iff₀ h.2.2).mp ?_⟩
           exact (le_of_lt hk).trans (by exact_mod_cast le_of_lt Nat.lt_two_pow_self)
         let _ := Classical.decPred (fun k : ℕ => st.res ≤ (2 : ℝ) ^ k * r')
         Nat.find hex
       else 0 }) =
    (let _ := Classical.propDecidable (a0 = true ∧ δ * w0 < r'')
     let _ := Classical.propDecidable (a0 = true ∧ δ * w0 < r'' ∧ 0 < r'')
     { st with
       vAct := decide (a0 = true ∧ δ * w0 < r'')
       res := r''
       lastK := if h : a0 = true ∧ δ * w0 < r'' ∧ 0 < r'' then
         have hex : ∃ k : ℕ, r0 ≤ (2 : ℝ) ^ k * r'' := by
           obtain ⟨k, hk⟩ := exists_nat_gt (r0 / r'')
           refine ⟨k, (div_le_iff₀ h.2.2).mp ?_⟩
           exact (le_of_lt hk).trans (by exact_mod_cast le_of_lt Nat.lt_two_pow_self)
         let _ := Classical.decPred (fun k : ℕ => r0 ≤ (2 : ℝ) ^ k * r'')
         Nat.find hex
       else 0 }) := by
  cases st; dsimp only at hw ha hres ⊢; subst hw; subst ha; subst hres; subst hr'; rfl

/-- Exact correspondence between the distributed protocol `pdProtocol` at round `2 + 4 * t` and the
abstract primal-dual state `pdIter H w Δ δ q t`. -/
theorem pdProtocol_matches_pdIter {V E VId EId : Type*}
    [Fintype E] [DecidableEq V] [DecidableEq VId] [DecidableEq EId]
    (H : FinHypergraph V E) {Δ W q B_H : ℕ} {δ : ℝ}
    (hq : 2 ≤ q) (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw1 : ∀ v, 1 ≤ w v) (hwW : ∀ v, w v ≤ W)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : pdMsgBits W δ ≤ B_H)
    {vId : V → VId} {eId : E → EId}
    (hvId : Function.Injective vId) (heId : Function.Injective eId) (t : ℕ) :
    let P := (pdProtocol VId EId Δ q B_H δ).toHypergraphProtocol H vId eId w
    let st := pdIter H w Δ δ q t
    (∀ v, (P.vState (2 + 4 * t) v).weight = w v ∧
      (P.vState (2 + 4 * t) v).incEdges = (Finset.univ.filter fun e => v ∈ H.verts e).image eId ∧
      (P.vState (2 + 4 * t) v).vAct = st.vAct v ∧
      (P.vState (2 + 4 * t) v).res = st.res v ∧
      (∀ e, v ∈ H.verts e → (P.vState (2 + 4 * t) v).eActMap (eId e) = st.eAct e) ∧
      (∀ e, v ∈ H.verts e → (P.vState (2 + 4 * t) v).eExpMap (eId e) = st.exp e)) ∧
    (∀ e, (P.eState (2 + 4 * t) e).incVerts = (H.verts e).image vId ∧
      (P.eState (2 + 4 * t) e).eAct = st.eAct e ∧
      (P.eState (2 + 4 * t) e).exp = st.exp e) := by
  intro P
  obtain ⟨hBW, hBδ⟩ := pdMsgBits_bounds hB
  -- Canonical incoming-message functions matching `HypergraphProtocol.states` +
  -- `toHypergraphProtocol`.
  let incV (r : ℕ) (v : V) : EId → Option (BitVec B_H) := fun eid =>
    let _ := Classical.propDecidable (∃ e' : E, eId e' = eid)
    if h : ∃ e' : E, eId e' = eid then
      (let _ := Classical.decEq V
       fun e => if v ∈ H.verts e then some (P.sendE r e (P.eState r e) v) else none)
        (Classical.choose h)
    else none
  let incE (r : ℕ) (e : E) : VId → Option (BitVec B_H) := fun vid =>
    let _ := Classical.propDecidable (∃ v' : V, vId v' = vid)
    if h : ∃ v' : V, vId v' = vid then
      (let _ := Classical.decEq V
       fun v => if v ∈ H.verts e then some (P.sendV r v (P.vState r v) e) else none)
        (Classical.choose h)
    else none
  have hv_step : ∀ r v, P.vState (r + 1) v =
      pdRecvV Δ q B_H δ r (vId v) (P.vState r v) (incV r v) := fun _ _ => rfl
  have he_step : ∀ r e, P.eState (r + 1) e =
      pdRecvE Δ q B_H r (eId e) (P.eState r e) (incE r e) := fun _ _ => rfl
  have hincV : ∀ (r : ℕ) (v : V) (e : E), v ∈ H.verts e →
      incV r v (eId e) = some (pdSendE B_H r (eId e) (P.eState r e) (vId v)) := by
    intro r v e hve
    dsimp only [incV]
    have hex : ∃ e' : E, eId e' = eId e := ⟨e, rfl⟩
    rw [dite_eq_left hex, heId (Classical.choose_spec hex), ite_eq_left hve]
    rfl
  have hincE : ∀ (r : ℕ) (e : E) (v : V), v ∈ H.verts e →
      incE r e (vId v) = some (pdSendV q B_H r (vId v) (P.vState r v) (eId e)) := by
    intro r e v hve
    dsimp only [incE]
    have hex : ∃ v' : V, vId v' = vId v := ⟨v, rfl⟩
    rw [dite_eq_left hex, hvId (Classical.choose_spec hex), ite_eq_left hve]
    rfl
  -- Round 0 -> 1 -> 2 initialization.
  have hst1 : (∀ v, P.vState 1 v = P.initV v) ∧
      (∀ e, (P.eState 1 e).incVerts = (H.verts e).image vId ∧
        (P.eState 1 e).eAct = true ∧
        (P.eState 1 e).bMin =
          ((H.verts e).image (fun v => pdLogWeight (w v))).min' ((hne e).image _) ∧
        (P.eState 1 e).exp = (pdInit H w Δ).exp e) := by
    constructor
    · intro v; rfl
    · intro e
      rw [he_step 0 e]
      unfold pdRecvE
      rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
      have hvals : ((P.eState 0 e).incVerts.image fun vid =>
            ((incE 0 e vid).map BitVec.toNat).getD 0) =
          (H.verts e).image (fun v => pdLogWeight (w v)) := by
        change (((H.verts e).image vId).image _) = _
        rw [Finset.image_image]
        apply Finset.image_congr
        intro v hv
        dsimp only [Function.comp_apply]
        rw [hincE 0 e v hv]
        dsimp only [Option.map_some, Option.getD_some, pdSendV]
        rw [ite_eq_left (rfl : (0 : ℕ) = 0), BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (pdLogWeight_le_log (hwW v)) hBW)
      have hne_v : ((H.verts e).image (fun v => pdLogWeight (w v))).Nonempty := (hne e).image _
      refine ⟨rfl, rfl, ?_, ?_⟩
      · dsimp only
        simp_rw [hvals]
        rw [dite_eq_left hne_v]
      · rw [pdInit_exp, dite_eq_left (hne e)]
        simp_rw [hvals]
        rw [dite_eq_left hne_v]
  induction t with
  | zero =>
    constructor
    · intro v
      rw [hv_step 1 v, hst1.1 v]
      unfold pdRecvV
      rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left (rfl : (1 : ℕ) = 1)]
      refine ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, fun e hve => ?_⟩
      dsimp only
      rw [hincV 1 v e hve]
      dsimp only [Option.map_some, Option.getD_some, pdSendE]
      rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left (rfl : (1 : ℕ) = 1),
        (hst1.2 e).2.2.1, BitVec.toNat_ofNat]
      have hbm_lt :
          ((H.verts e).image (fun u => pdLogWeight (w u))).min' ((hne e).image _) < 2 ^ B_H := by
        have hle : ((H.verts e).image (fun u => pdLogWeight (w u))).min' ((hne e).image _) ≤
            pdLogWeight (w v) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hve)
        exact lt_of_le_of_lt (hle.trans (pdLogWeight_le_log (hwW v))) hBW
      rw [Nat.mod_eq_of_lt hbm_lt, pdIter_zero, pdInit_exp, dite_eq_left (hne e)]
    · intro e
      rw [he_step 1 e]
      unfold pdRecvE
      rw [ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_left (rfl : (1 : ℕ) = 1)]
      exact ⟨(hst1.2 e).1, (hst1.2 e).2.1, (hst1.2 e).2.2.2⟩
  | succ t ih =>
    obtain ⟨ihV, ihE⟩ := ih
    set st := pdIter H w Δ δ q t
    set r0 := 2 + 4 * t
    -- Local load at round `r0` equals `pdLoad H st v`.
    have hload : ∀ v, pdLocalLoad (P.vState r0 v) = pdLoad H st v := by
      intro v
      obtain ⟨_, hinc, _, _, heAct, heExp⟩ := ihV v
      dsimp only [pdLocalLoad]
      rw [pdLoad_eq_sum, hinc]
      have hfilt : ((Finset.univ.filter fun e => v ∈ H.verts e).image eId).filter
            (fun eid => (P.vState r0 v).eActMap eid = true) =
          (Finset.univ.filter fun e => v ∈ H.verts e ∧ st.eAct e = true).image eId := by
        ext eid
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨e, hve, rfl⟩, hact⟩
          rw [heAct e hve] at hact
          exact ⟨e, ⟨hve, hact⟩, rfl⟩
        · rintro ⟨e, ⟨hve, hact⟩, rfl⟩
          exact ⟨⟨e, hve, rfl⟩, by rw [heAct e hve]; exact hact⟩
      rw [hfilt, Finset.sum_image (fun a _ b _ h => heId h)]
      apply Finset.sum_congr rfl
      intro e he
      rw [heExp e (Finset.mem_filter.mp he).2.1]
    -- Phase 0 (`r0 -> r0 + 1`): `vState` unchanged, `eState.lastHit = pdHit H q st e`.
    have hp0_ne0 : r0 ≠ 0 := by omega
    have hp0_ne1 : r0 ≠ 1 := by omega
    have hp0_mod : (r0 - 2) % 4 = 0 := by omega
    have hP0_V : ∀ v, P.vState (r0 + 1) v = P.vState r0 v := by
      intro v
      rw [hv_step r0 v]
      unfold pdRecvV
      rw [ite_eq_right hp0_ne0, ite_eq_right hp0_ne1, hp0_mod,
        ite_eq_right (by omega : (0 : ℕ) ≠ 1), ite_eq_right (by omega : (0 : ℕ) ≠ 3)]
    have hP0_E : ∀ e, P.eState (r0 + 1) e =
        { P.eState r0 e with lastHit := pdHit H q st e } := by
      intro e
      rw [he_step r0 e]
      unfold pdRecvE
      rw [ite_eq_right hp0_ne0, ite_eq_right hp0_ne1, hp0_mod, ite_eq_left (rfl : (0 : ℕ) = 0)]
      dsimp only
      congr 1
      rw [Bool.eq_iff_iff, decide_eq_true_eq, pdHit_eq_true_iff, (ihE e).2.1, (ihE e).1]
      apply and_congr Iff.rfl
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨vid, ⟨v, hve, rfl⟩, hmsg⟩
        rw [hincE r0 e v hve] at hmsg
        dsimp only [Option.map_some, Option.getD_some, pdSendV] at hmsg
        rw [ite_eq_right hp0_ne0, ite_eq_right hp0_ne1, hp0_mod, ite_eq_left (rfl : (0 : ℕ) = 0),
          (ihV v).2.2.1, (ihV v).2.2.2.1, hload v] at hmsg
        refine ⟨v, hve, pdTight_eq_true_iff.mpr ?_⟩
        by_contra hnt
        rw [ite_eq_right hnt] at hmsg
        simp at hmsg
      · rintro ⟨v, hve, htgt⟩
        refine ⟨vId v, ⟨v, hve, rfl⟩, ?_⟩
        rw [hincE r0 e v hve]
        dsimp only [Option.map_some, Option.getD_some, pdSendV]
        rw [ite_eq_right hp0_ne0, ite_eq_right hp0_ne1, hp0_mod, ite_eq_left (rfl : (0 : ℕ) = 0),
          (ihV v).2.2.1, (ihV v).2.2.2.1, hload v, ite_eq_left (pdTight_eq_true_iff.mp htgt),
          BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
    -- Phase 1 (`r0 + 1 -> r0 + 2`): `eState` unchanged, `vState` updates `(vAct, res, lastK)`.
    have hp1_ne0 : r0 + 1 ≠ 0 := by omega
    have hp1_ne1 : r0 + 1 ≠ 1 := by omega
    have hp1_mod : (r0 + 1 - 2) % 4 = 1 := by omega
    have hP1_E : ∀ e, P.eState (r0 + 2) e = P.eState (r0 + 1) e := by
      intro e
      rw [he_step (r0 + 1) e]
      unfold pdRecvE
      rw [ite_eq_right hp1_ne0, ite_eq_right hp1_ne1, hp1_mod,
        ite_eq_right (by omega : (1 : ℕ) ≠ 0), ite_eq_right (by omega : (1 : ℕ) ≠ 2)]
    have hP1_V : ∀ v, P.vState (r0 + 2) v =
        { P.vState r0 v with
          vAct := (pdStep H w δ q st).vAct v
          res := pdNextRes H q st v
          lastK := pdKStep H w δ q st v } := by
      intro v
      rw [hv_step (r0 + 1) v, hP0_V v]
      unfold pdRecvV
      rw [ite_eq_right hp1_ne0, ite_eq_right hp1_ne1, hp1_mod, ite_eq_left (rfl : (1 : ℕ) = 1)]
      have hhit_filt : (P.vState r0 v).incEdges.filter
            (fun eid => ((incV (r0 + 1) v eid).map BitVec.toNat).getD 0 = 1) =
          (Finset.univ.filter fun e => v ∈ H.verts e ∧ pdHit H q st e = true).image eId := by
        rw [(ihV v).2.1]
        ext eid
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨e, hve, rfl⟩, h1⟩
          rw [hincV (r0 + 1) v e hve, hP0_E e] at h1
          dsimp only [Option.map_some, Option.getD_some, pdSendE] at h1
          rw [ite_eq_right hp1_ne0, ite_eq_right hp1_ne1, hp1_mod,
            ite_eq_left (rfl : (1 : ℕ) = 1)] at h1
          refine ⟨e, ⟨hve, ?_⟩, rfl⟩
          by_contra hnh
          rw [ite_eq_right hnh] at h1; simp at h1
        · rintro ⟨e, ⟨hve, hh⟩, rfl⟩
          refine ⟨⟨e, hve, rfl⟩, ?_⟩
          rw [hincV (r0 + 1) v e hve, hP0_E e]
          dsimp only [Option.map_some, Option.getD_some, pdSendE]
          rw [ite_eq_right hp1_ne0, ite_eq_right hp1_ne1, hp1_mod, ite_eq_left (rfl : (1 : ℕ) = 1),
            ite_eq_left hh, BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by omega)
      have hr'_eq : (P.vState r0 v).res -
          ∑ eid ∈ (P.vState r0 v).incEdges.filter
            (fun eid => ((incV (r0 + 1) v eid).map BitVec.toNat).getD 0 = 1),
            (2 : ℝ) ^ (-(P.vState r0 v).eExpMap eid) = pdNextRes H q st v := by
        rw [hhit_filt, Finset.sum_image (fun a _ b _ h => heId h), (ihV v).2.2.2.1, pdNextRes_eq]
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        rw [(ihV v).2.2.2.2.2 e (Finset.mem_filter.mp he).2.1]
      dsimp only
      exact pdRecvV_phase1_congr (P.vState r0 v) δ (w v) (st.res v) _ (pdNextRes H q st v)
        (st.vAct v) (ihV v).1 (ihV v).2.2.1 (ihV v).2.2.2.1 hr'_eq
    -- Phase 2 (`r0 + 2 -> r0 + 3`): `vState` unchanged, `eState` updates `(eAct, exp, lastKMax)`.
    have hp2_ne0 : r0 + 2 ≠ 0 := by omega
    have hp2_ne1 : r0 + 2 ≠ 1 := by omega
    have hp2_mod : (r0 + 2 - 2) % 4 = 2 := by omega
    have hP2_V : ∀ v, P.vState (r0 + 3) v = P.vState (r0 + 2) v := by
      intro v
      rw [hv_step (r0 + 2) v]
      unfold pdRecvV
      rw [ite_eq_right hp2_ne0, ite_eq_right hp2_ne1, hp2_mod,
        ite_eq_right (by omega : (2 : ℕ) ≠ 1), ite_eq_right (by omega : (2 : ℕ) ≠ 3)]
    have hP2_E : ∀ e, P.eState (r0 + 3) e =
        { P.eState (r0 + 1) e with
          eAct := (pdStep H w δ q st).eAct e
          exp := (pdStep H w δ q st).exp e
          lastKMax := ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) } := by
      intro e
      rw [he_step (r0 + 2) e, hP1_E e]
      unfold pdRecvE
      rw [ite_eq_right hp2_ne0, ite_eq_right hp2_ne1, hp2_mod,
        ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_left (rfl : (2 : ℕ) = 2)]
      have hcode : ∀ v ∈ H.verts e,
          ((incE (r0 + 2) e (vId v)).map BitVec.toNat).getD 0 =
          2 * pdKStep H w δ q st v + if (pdStep H w δ q st).vAct v = true then 0 else 1 := by
        intro v hve
        rw [hincE (r0 + 2) e v hve, hP1_V v]
        dsimp only [Option.map_some, Option.getD_some, pdSendV]
        rw [ite_eq_right hp2_ne0, ite_eq_right hp2_ne1, hp2_mod,
          ite_eq_right (by omega : (2 : ℕ) ≠ 0), ite_eq_left (rfl : (2 : ℕ) = 2),
          BitVec.toNat_ofNat]
        have hk_le : pdKStep H w δ q st v ≤ Nat.clog 2 (Nat.ceil (1 / δ)) :=
          pdIter_kStep_le hq hdeg hne hw1 hδ0 hδ1 t v
        have hlt : 2 * pdKStep H w δ q st v + (if (pdStep H w δ q st).vAct v = true then 0 else 1) <
            2 ^ B_H := by
          split_ifs <;> omega
        exact Nat.mod_eq_of_lt hlt
      have hkVals : (P.eState (r0 + 1) e).incVerts.image (fun vid =>
            ((incE (r0 + 2) e vid).map BitVec.toNat).getD 0 / 2) =
          (H.verts e).image (pdKStep H w δ q st) := by
        rw [hP0_E e]; dsimp only; rw [(ihE e).1, Finset.image_image]
        apply Finset.image_congr
        intro v hve
        dsimp only [Function.comp_apply]
        rw [hcode v hve]
        split_ifs <;> omega
      have hkMax_eq : (if h : ((P.eState (r0 + 1) e).incVerts.image fun vid =>
            ((incE (r0 + 2) e vid).map BitVec.toNat).getD 0 / 2).Nonempty then
            Finset.max' _ h else 0) =
          ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) := by
        simp_rw [hkVals]
        rw [dite_eq_left ((hne e).image _)]
      dsimp only
      rw [hkMax_eq]
      congr 1
      · rw [hP0_E e]; dsimp only; rw [(ihE e).2.1, (ihE e).1]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, pdStep_eAct_eq_true_iff]
        apply and_congr Iff.rfl
        constructor
        · intro h v hve
          have h1 := h (vId v) (Finset.mem_image_of_mem vId hve)
          rw [hcode v hve] at h1
          by_contra hna
          rw [ite_eq_right hna] at h1; omega
        · intro h vid hvid
          obtain ⟨v, hve, rfl⟩ := Finset.mem_image.mp hvid
          rw [hcode v hve, ite_eq_left (h v hve)]; omega
      · rw [hP0_E e]; dsimp only; rw [(ihE e).2.1, (ihE e).2.2, pdStep_exp, dite_eq_left (hne e)]
    -- Phase 3 (`r0 + 3 -> r0 + 4 = 2 + 4 * (t + 1)`): `eState` unchanged, `vState` syncs
    -- `eActMap` and `eExpMap`.
    have hp3_ne0 : r0 + 3 ≠ 0 := by omega
    have hp3_ne1 : r0 + 3 ≠ 1 := by omega
    have hp3_mod : (r0 + 3 - 2) % 4 = 3 := by omega
    have hr_next : 2 + 4 * (t + 1) = (r0 + 3) + 1 := by omega
    constructor
    · intro v
      rw [hr_next, hv_step (r0 + 3) v, hP2_V v, hP1_V v]
      unfold pdRecvV
      rw [ite_eq_right hp3_ne0, ite_eq_right hp3_ne1, hp3_mod,
        ite_eq_right (by omega : (3 : ℕ) ≠ 1), ite_eq_left (rfl : (3 : ℕ) = 3)]
      have hcode3 : ∀ e, v ∈ H.verts e →
          ((incV (r0 + 3) v (eId e)).map BitVec.toNat).getD 0 =
          4 * ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) +
            2 * (if pdHit H q st e = true then 1 else 0) +
            (if (pdStep H w δ q st).eAct e = true then 1 else 0) := by
        intro e hve
        rw [hincV (r0 + 3) v e hve, hP2_E e]
        dsimp only [Option.map_some, Option.getD_some, pdSendE]
        rw [ite_eq_right hp3_ne0, ite_eq_right hp3_ne1, hp3_mod,
          ite_eq_right (by omega : (3 : ℕ) ≠ 1), ite_eq_left (rfl : (3 : ℕ) = 3),
          hP0_E e]
        dsimp only
        rw [BitVec.toNat_ofNat]
        have hkmax_le : ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) ≤
            Nat.clog 2 (Nat.ceil (1 / δ)) := by
          apply Finset.max'_le
          intro x hx
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
          exact pdIter_kStep_le hq hdeg hne hw1 hδ0 hδ1 t u
        have hlt : 4 * ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _) +
            2 * (if pdHit H q st e = true then 1 else 0) +
            (if (pdStep H w δ q st).eAct e = true then 1 else 0) < 2 ^ B_H := by
          split_ifs <;> omega
        exact Nat.mod_eq_of_lt hlt
      refine ⟨(ihV v).1, (ihV v).2.1, rfl, rfl, ?_, ?_⟩
      · intro e hve
        dsimp only
        have he_in : eId e ∈ (P.vState r0 v).incEdges := by
          rw [(ihV v).2.1]
          exact Finset.mem_image_of_mem eId (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩)
        rw [ite_eq_left he_in, hcode3 e hve]
        set M := ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _)
        change decide (_ = 1) = (pdStep H w δ q st).eAct e
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        cases hact : (pdStep H w δ q st).eAct e <;> cases hhit : pdHit H q st e
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_true]; omega
        · simp only [↓reduceIte, iff_true]; omega
      · intro e hve
        dsimp only
        have he_in : eId e ∈ (P.vState r0 v).incEdges := by
          rw [(ihV v).2.1]
          exact Finset.mem_image_of_mem eId (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve⟩)
        rw [(ihV v).2.2.2.2.1 e hve, (ihV v).2.2.2.2.2 e hve]
        by_cases heAct : st.eAct e = true
        · rw [ite_eq_left ⟨he_in, heAct⟩, hcode3 e hve]
          set M := ((H.verts e).image (pdKStep H w δ q st)).max' ((hne e).image _)
          cases hact : (pdStep H w δ q st).eAct e <;> cases hhit : pdHit H q st e
          · rw [pdIter_succ, pdStep_exp, ite_eq_left heAct, dite_eq_left (hne e), hhit]
            have h1 : ¬ ((4 * M + 2 * 0 + 0) / 2 % 2 = 1) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, h1]; rfl
          · rw [pdIter_succ, pdStep_exp, ite_eq_left heAct, dite_eq_left (hne e), hhit]
            have h1 : (4 * M + 2 * 1 + 0) / 2 % 2 = 1 := by omega
            have h2 : (4 * M + 2 * 1 + 0) / 4 = M := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, h1, h2]; rfl
          · rw [pdIter_succ, pdStep_exp, ite_eq_left heAct, dite_eq_left (hne e), hhit]
            have h1 : ¬ ((4 * M + 2 * 0 + 1) / 2 % 2 = 1) := by omega
            simp only [Bool.false_eq_true, ↓reduceIte, h1]; rfl
          · rw [pdIter_succ, pdStep_exp, ite_eq_left heAct, dite_eq_left (hne e), hhit]
            have h1 : (4 * M + 2 * 1 + 1) / 2 % 2 = 1 := by omega
            have h2 : (4 * M + 2 * 1 + 1) / 4 = M := by omega
            simp only [↓reduceIte, h1, h2]; rfl
        · rw [ite_eq_right (fun h => heAct h.2), pdIter_succ, pdStep_exp, ite_eq_right heAct]
    · intro e
      rw [hr_next, he_step (r0 + 3) e]
      unfold pdRecvE
      rw [ite_eq_right hp3_ne0, ite_eq_right hp3_ne1, hp3_mod,
        ite_eq_right (by omega : (3 : ℕ) ≠ 0), ite_eq_right (by omega : (3 : ℕ) ≠ 2), hP2_E e]
      refine ⟨?_, rfl, rfl⟩
      rw [hP0_E e]; exact (ihE e).1

/-- The output cover of `pdProtocol` at round `2 + 4 * t` equals `pdCover H w Δ δ q t`. -/
theorem pdProtocol_outputCover {V E VId EId : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq VId] [DecidableEq EId]
    (H : FinHypergraph V E) {Δ W q B_H : ℕ} {δ : ℝ}
    (hq : 2 ≤ q) (hdeg : H.HasMaxDegLe Δ) (hne : ∀ e : E, (H.verts e).Nonempty)
    {w : V → ℝ} (hw1 : ∀ v, 1 ≤ w v) (hwW : ∀ v, w v ≤ W)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : pdMsgBits W δ ≤ B_H)
    {vId : V → VId} {eId : E → EId}
    (hvId : Function.Injective vId) (heId : Function.Injective eId) (t : ℕ) :
    ((pdProtocol VId EId Δ q B_H δ).toHypergraphProtocol H vId eId w).outputCover (2 + 4 * t) =
      pdCover H w Δ δ q t := by
  have hm := (pdProtocol_matches_pdIter H hq hdeg hne hw1 hwW hδ0 hδ1 hB hvId heId t).1
  ext v
  rw [HypergraphProtocol.mem_outputCover_iff, mem_pdCover_iff]
  change !(((pdProtocol VId EId Δ q B_H δ).toHypergraphProtocol H vId eId w).vState
    (2 + 4 * t) v).vAct = true ↔ _
  rw [(hm v).2.2.1]
  cases (pdIter H w Δ δ q t).vAct v <;> simp

end PDProtocol

/-! ### 2. Claim 11 (`clm:MWHVCAlgorithmComplexity`) -/

section Claim11

/-- Helper: `log Δ / log log Δ` growth-exponent choice `q = max 2 (Nat.log 2 L / 200)` yields an
explicit `O(f * (log f + c) * L / Real.log L)` bound on `pdMaxIters`. -/
theorem pdMaxIters_sublog_bound {f Δ : ℕ} {c ε : ℝ}
    (hf : 1 ≤ f) (hΔ : 4 ≤ Δ) (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * ((Nat.clog 2 Δ : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    let L := Nat.clog 2 Δ
    let q := max 2 (Nat.log 2 L / 200)
    let δ := ε / ((f : ℝ) + ε)
    (pdMaxIters f Δ δ q : ℝ) ≤
      10000 * (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * ((L : ℝ) / Real.log (L : ℝ)) := by
  intro L q δ
  have hL_ge2 : 2 ≤ L := by
    have h1 : 2 ^ 1 < Δ := by omega
    have h2 : 1 < Nat.clog 2 Δ := by
      by_contra hle; push Not at hle
      have h3 : Δ ≤ 2 ^ 1 :=
        (Nat.le_pow_clog (by omega) Δ).trans (Nat.pow_le_pow_right (by omega) hle)
      omega
    exact h2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlogL_le_L : Real.log (L : ℝ) ≤ (L : ℝ) :=
    (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  have h1_le_ratio : (1 : ℝ) ≤ (L : ℝ) / Real.log (L : ℝ) := (one_le_div hlogL_pos).mpr hlogL_le_L
  -- Bound `L_δ = Nat.clog 2 (Nat.ceil (1 / δ))`.
  set M := Nat.clog 2 (f + 1) + Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ)) + 2
  have hLδ_le : Nat.clog 2 (Nat.ceil (1 / δ)) ≤ M := by
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hinv : 1 / δ ≤ (f : ℝ) * (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) + 1 := by
      have h1 : 1 / δ = (f : ℝ) / ε + 1 := by
        dsimp only [δ]; field_simp [ne_of_gt hε]
      rw [h1]
      have h2 : 1 / ε ≤ (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) := by
        rw [div_le_iff₀ hε]
        have hmul : (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) *
            (2 : ℝ) ^ (-c * (L : ℝ) ^ (99 / 100 : ℝ)) = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have : c * (L : ℝ) ^ (99 / 100 : ℝ) + -c * (L : ℝ) ^ (99 / 100 : ℝ) = 0 := by ring
          rw [this, Real.rpow_zero]
        calc (1 : ℝ) = (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) *
              (2 : ℝ) ^ (-c * (L : ℝ) ^ (99 / 100 : ℝ)) := hmul.symm
          _ ≤ (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) * ε :=
              mul_le_mul_of_nonneg_left hε_ge (by positivity)
      have h3 : (f : ℝ) / ε = (f : ℝ) * (1 / ε) := by ring
      rw [h3]
      linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg f)]
    have hpowM : (Nat.ceil (1 / δ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
      have hceil_lt : (Nat.ceil (1 / δ) : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2f : (f + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (f + 1) := by
        exact_mod_cast Nat.le_pow_clog (by omega) (f + 1)
      have h2c : (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) ≤
          (2 : ℝ) ^ (Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ))) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hM_eq : ((2 ^ M : ℕ) : ℝ) =
          (2 : ℝ) ^ Nat.clog 2 (f +
            1) * (2 : ℝ) ^ (Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ))) * 4 := by
        dsimp only [M]; push_cast; rw [pow_add, pow_add]; norm_num
      rw [hM_eq]
      have hprod : (f + 1 : ℝ) * (2 : ℝ) ^ (c * (L : ℝ) ^ (99 / 100 : ℝ)) ≤
          (2 : ℝ) ^ Nat.clog 2 (f + 1) * (2 : ℝ) ^ (Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ))) :=
        mul_le_mul h2f h2c (by positivity) (by positivity)
      nlinarith
    have hnat : Nat.ceil (1 / δ) ≤ 2 ^ M := by exact_mod_cast hpowM
    exact Nat.clog_le_of_le_pow hnat
  have hLδ_real : (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) ≤
      ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * (L : ℝ) ^ (99 / 100 : ℝ) := by
    have h1 : (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hLδ_le
    have h2 : (Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ)) : ℝ) ≤ c * (L : ℝ) ^ (99 / 100 : ℝ) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hL99 : (1 : ℝ) ≤ (L : ℝ) ^ (99 / 100 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ L by omega)) (by norm_num)
    have hM_r : (M : ℝ) = (Nat.clog 2 (f + 1) : ℝ) +
        (Nat.ceil (c * (L : ℝ) ^ (99 / 100 : ℝ)) : ℝ) + 2 := by dsimp only [M]; push_cast; ring
    nlinarith
  -- Bound `L / q` and `2 ^ q * L^{99/100}` by `L / Real.log L`.
  have hq_ratio : ((L / q : ℕ) : ℝ) ≤ 800 * ((L : ℝ) / Real.log (L : ℝ)) := by
    have hdiv_le : ((L / q : ℕ) : ℝ) ≤ (L : ℝ) / (q : ℝ) := Nat.cast_div_le
    refine hdiv_le.trans ?_
    by_cases hbig : 400 ≤ Nat.log 2 L
    · have hq_eq : q = Nat.log 2 L / 200 := max_eq_right (by omega)
      have hq_ge2 : 2 ≤ q := by omega
      have h400q : Nat.log 2 L ≤ 400 * q := by omega
      have hlog_le : Real.log (L : ℝ) ≤ 2 * (Nat.log 2 L : ℝ) := by
        have hlt : (L : ℝ) < (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by omega) L
        have h1 : Real.log (L : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 L + 1)) :=
          Real.log_le_log hL_pos (le_of_lt hlt)
        rw [Real.log_pow] at h1
        push_cast at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hpos : (1 : ℝ) ≤ (Nat.log 2 L : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log 2 L by omega)
        nlinarith
      have h800 : Real.log (L : ℝ) ≤ 800 * (q : ℝ) := by
        have h400r : (Nat.log 2 L : ℝ) ≤ 400 * (q : ℝ) := by exact_mod_cast h400q
        linarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hq_pos hlogL_pos]
      nlinarith
    · push Not at hbig
      have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_left 2 (Nat.log 2 L / 200)
      have hlog_le : Real.log (L : ℝ) ≤ 400 := by
        have hlt : (L : ℝ) < (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by omega) L
        have h1 : Real.log (L : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 L + 1)) :=
          Real.log_le_log hL_pos (le_of_lt hlt)
        rw [Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hle400 : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 400 := by
          exact_mod_cast (show Nat.log 2 L + 1 ≤ 400 by omega)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ hq_pos hlogL_pos]
      nlinarith
  have h2q_ratio : ((2 ^ q : ℕ) : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) ≤
      1600 * ((L : ℝ) / Real.log (L : ℝ)) := by
    by_cases hbig : 400 ≤ Nat.log 2 L
    · have hq_eq : q = Nat.log 2 L / 200 := max_eq_right (by omega)
      have h200q : 200 * q ≤ Nat.log 2 L := by omega
      have hpow200 : ((2 ^ q : ℕ) : ℝ) ^ (200 : ℕ) ≤ (L : ℝ) := by
        have h1 : (2 ^ q) ^ 200 ≤ L := calc
          (2 ^ q) ^ 200 = 2 ^ (200 * q) := by rw [← pow_mul, mul_comm]
          _ ≤ 2 ^ (Nat.log 2 L) := Nat.pow_le_pow_right (by omega) h200q
          _ ≤ L := Nat.pow_log_le_self 2 (by omega)
        exact_mod_cast h1
      have h2q_le : ((2 ^ q : ℕ) : ℝ) ≤ (L : ℝ) ^ (1 / 200 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hpow200 (by norm_num : (0 : ℝ) ≤ 1 / 200)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        simpa using h1
      have hexp_bound : (1 / 200 : ℝ) * Real.log (L : ℝ) ≤ (L : ℝ) ^ (1 / 200 : ℝ) := by
        have h1 := Real.add_one_le_exp ((1 / 200 : ℝ) * Real.log (L : ℝ))
        have h2 : Real.exp ((1 / 200 : ℝ) * Real.log (L : ℝ)) = (L : ℝ) ^ (1 / 200 : ℝ) := by
          rw [Real.rpow_def_of_pos hL_pos, mul_comm]
        linarith
      have hprod199 : (L : ℝ) ^ (199 / 200 : ℝ) * (L : ℝ) ^ (1 / 200 : ℝ) = (L : ℝ) := by
        rw [← Real.rpow_add hL_pos]
        norm_num
      have h199_le : (L : ℝ) ^ (199 / 200 : ℝ) ≤ 200 * ((L : ℝ) / Real.log (L : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hlogL_pos]
        have h1 := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤
          (L : ℝ) ^ (199 / 200 : ℝ))
        rw [hprod199] at h1
        linarith
      have hcombine : ((2 ^ q : ℕ) : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) ≤ (L : ℝ) ^ (199 / 200 : ℝ) := by
        calc ((2 ^ q : ℕ) : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ)
            ≤ (L : ℝ) ^ (1 / 200 : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_right h2q_le (by positivity)
          _ = (L : ℝ) ^ (199 / 200 : ℝ) := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith [hcombine.trans h199_le, div_nonneg (le_of_lt hL_pos) (le_of_lt hlogL_pos)]
    · push Not at hbig
      have hq_eq : q = 2 := max_eq_left (by omega)
      have h2q : ((2 ^ q : ℕ) : ℝ) = 4 := by rw [hq_eq]; norm_num
      have hlog_le : Real.log (L : ℝ) ≤ 400 := by
        have hlt : (L : ℝ) < (2 : ℝ) ^ (Nat.log 2 L + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by omega) L
        have h1 : Real.log (L : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 L + 1)) :=
          Real.log_le_log hL_pos (le_of_lt hlt)
        rw [Real.log_pow] at h1
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hle400 : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 400 := by
          exact_mod_cast (show Nat.log 2 L + 1 ≤ 400 by omega)
        have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      have hL99_le : (L : ℝ) ^ (99 / 100 : ℝ) ≤ (L : ℝ) := by
        calc (L : ℝ) ^ (99 / 100 : ℝ) ≤ (L : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤
                L by omega)) (by norm_num)
          _ = (L : ℝ) := Real.rpow_one _
      rw [h2q, mul_div_assoc', le_div_iff₀ hlogL_pos]
      nlinarith
  -- Combine all terms of `pdMaxIters`.
  have hmax_eq : max Δ 1 = Δ := max_eq_left (by omega)
  have hpd_r : (pdMaxIters f Δ δ q : ℝ) =
      ((L / q : ℕ) : ℝ) + 4 * (f : ℝ) * ((2 ^ q : ℕ) : ℝ) *
        (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) + 2 := by
    rw [pdMaxIters_eq, hmax_eq]
    dsimp only [L]
    push_cast; ring
  rw [hpd_r]
  have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
  have hK_ge4 : (4 : ℝ) ≤ (Nat.clog 2 (f + 1) : ℝ) + c + 3 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (f + 1))]
  have hmid : 4 * (f : ℝ) * ((2 ^ q : ℕ) : ℝ) * (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) ≤
      6400 * (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * ((L : ℝ) / Real.log (L : ℝ)) := by
    have h1 : ((2 ^ q : ℕ) : ℝ) * (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) ≤
        ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * (((2 ^ q : ℕ) : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hLδ_real (by positivity : (0 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ))
      linarith
    have h2 : ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * (((2 ^ q : ℕ) : ℝ) * (L : ℝ) ^ (99 / 100 : ℝ)) ≤
        ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * (1600 * ((L : ℝ) / Real.log (L : ℝ))) :=
      mul_le_mul_of_nonneg_left h2q_ratio (by linarith)
    have h3 : ((2 ^ q : ℕ) : ℝ) * (Nat.clog 2 (Nat.ceil (1 / δ)) : ℝ) ≤
        1600 * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * ((L : ℝ) / Real.log (L : ℝ)) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 4 * (f : ℝ))
    linarith
  have hratio_nn : 0 ≤ (L : ℝ) / Real.log (L : ℝ) := by linarith
  have hprod_ge : (L : ℝ) / Real.log (L : ℝ) ≤
      (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) * ((L : ℝ) / Real.log (L : ℝ)) := by
    have hfk : (1 : ℝ) ≤ (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) := by nlinarith
    nlinarith
  nlinarith

/-- **Claim 11, Items 1 & 3** (`clm:MWHVCAlgorithmComplexity`, Section 4):
For any rank bound `f ≥ 1`, maximum degree bound `Δ`, vertex count bound `N ≥ 1`, and integer
weight bound `W ≥ 1`, there is a graph-independent `CONGEST` hypergraph protocol (`pdProtocol`)
with `O(log log(f N W))`-bit messages running in `R ≤ 2 * ⌈log₂(max Δ 1)⌉ + 64 * f * ⌈log₂(2 * f *
(N * W + 1) + 2)⌉ + 10` (`O(log Δ + f log(N W))`, hence `O(f log N)` for `Δ ≤ N^f` and `W = 1`)
rounds that computes an exact `f`-approximation to weighted MHVC on every finite hypergraph with
`|V| ≤ N`, rank `≤ f`, max degree `≤ Δ`, nonempty hyperedges, and integer weights in `{1, ..., W}`.
-/
theorem claim11_f_approx (VId EId : Type*) [DecidableEq VId] [DecidableEq EId]
    (f Δ N W : ℕ) (hf : 1 ≤ f) (hW : 1 ≤ W) :
    let ε := (1 : ℝ) / (2 * ((N * W + 1 : ℕ) : ℝ))
    let δ := ε / ((f : ℝ) + ε)
    let B_H := pdMsgBits W δ
    let R := 2 + 4 * pdMaxIters f Δ δ 2
    ∃ (U : UniformHypergraphProtocol VId EId ℝ (PDVState EId) (PDEState VId)
        (BitVec B_H) (BitVec B_H)),
      R ≤ 2 * Nat.clog 2 (max Δ 1) + 64 * f * Nat.clog 2 (2 * f * (N * W + 1) + 2) + 10 ∧
      ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
        (H : FinHypergraph V E)
        (_hcard : Fintype.card V ≤ N) (_hrank : H.HasRankLe f) (_hdeg : H.HasMaxDegLe Δ)
        (_hne : ∀ e : E, (H.verts e).Nonempty)
        (vId : V → VId) (_hvId : Function.Injective vId)
        (eId : E → EId) (_heId : Function.Injective eId)
        (wNat : V → ℕ) (_hw1 : ∀ v, 1 ≤ wNat v) (_hwW : ∀ v, wNat v ≤ W),
        let P := U.toHypergraphProtocol H vId eId (fun v => (wNat v : ℝ))
        let C := P.outputCover R
        H.IsVertexCover C ∧
        ∀ OPT : Finset V, H.IsVertexCover OPT →
          (∑ v ∈ C, wNat v) ≤ f * (∑ v ∈ OPT, wNat v) := by
  intro ε δ B_H R
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hδ0 : 0 < δ := div_pos hε_pos (by positivity)
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by
    have : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    linarith)
  refine ⟨pdProtocol VId EId Δ 2 B_H δ, ?_, ?_⟩
  · have hinv : 1 / δ = (f : ℝ) * (2 * ((N * W + 1 : ℕ) : ℝ)) + 1 := by
      dsimp only [δ, ε]
      have hpos : (0 : ℝ) < (N * W + 1 : ℕ) := by positivity
      field_simp [ne_of_gt hpos]
    have hceil : Nat.ceil (1 / δ) ≤ 2 * f * (N * W + 1) + 2 := by
      rw [Nat.ceil_le, hinv]
      push_cast; linarith
    have hclog : Nat.clog 2 (Nat.ceil (1 / δ)) ≤ Nat.clog 2 (2 * f * (N * W + 1) + 2) :=
      Nat.clog_mono_right 2 hceil
    have hmul : 64 * f * Nat.clog 2 (Nat.ceil (1 / δ)) ≤
        64 * f * Nat.clog 2 (2 * f * (N * W + 1) + 2) :=
      Nat.mul_le_mul_left _ hclog
    dsimp only [R]
    rw [pdMaxIters_eq]
    have hdiv : 4 * (Nat.clog 2 (max Δ 1) / 2) ≤ 2 * Nat.clog 2 (max Δ 1) := by omega
    have h64 : 4 * (4 * f * 2 ^ 2 * Nat.clog 2 (Nat.ceil (1 / δ))) =
        64 * f * Nat.clog 2 (Nat.ceil (1 / δ)) := by ring
    omega
  · intro V E _ _ _ H hcard hrank hdeg hne vId hvId eId heId wNat hw1 hwW
    let w : V → ℝ := fun v => (wNat v : ℝ)
    have hw1_r : ∀ v, 1 ≤ w v := fun v => by dsimp only [w]; exact_mod_cast hw1 v
    have hwW_r : ∀ v, w v ≤ W := fun v => by dsimp only [w]; exact_mod_cast hwW v
    dsimp only
    rw [pdProtocol_outputCover H le_rfl hdeg hne hw1_r hwW_r hδ0 hδ1 le_rfl hvId heId]
    have hdone := pdIter_terminates le_rfl hrank hdeg hne hw1_r hδ0 hδ1
    obtain ⟨hcov, happrox⟩ := pdIter_approx le_rfl hrank hdeg hne hw1_r hδ0 hδ1 hdone
    refine ⟨hcov, fun OPT hOPT => ?_⟩
    have h1 := happrox OPT hOPT
    have h1mδ : 1 - δ = (f : ℝ) / ((f : ℝ) + ε) := by
      dsimp only [δ]; field_simp [ne_of_gt (show (0 : ℝ) < (f : ℝ) + ε by positivity)]; ring
    rw [h1mδ] at h1
    have hC_le : FinHypergraph.coverWeight w (pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2)) ≤
        ((f : ℝ) + ε) * FinHypergraph.coverWeight w OPT := by
      have hfpos : (0 : ℝ) < (f : ℝ) := by positivity
      have hden : (0 : ℝ) < (f : ℝ) + ε := by positivity
      have h2 : (f : ℝ) * FinHypergraph.coverWeight w (pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2)) ≤
          ((f : ℝ) + ε) * ((f : ℝ) * FinHypergraph.coverWeight w OPT) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden] at h1
        linarith
      nlinarith
    have hOPT_le : (∑ v ∈ OPT, wNat v) ≤ N * W := by
      calc (∑ v ∈ OPT, wNat v) ≤ ∑ _v ∈ OPT, W := Finset.sum_le_sum fun v _ => hwW v
        _ = OPT.card * W := by simp
        _ ≤ Fintype.card V * W := Nat.mul_le_mul_right W (Finset.card_le_univ OPT)
        _ ≤ N * W := Nat.mul_le_mul_right W hcard
    have hOPT_r : FinHypergraph.coverWeight w OPT ≤ (N * W : ℕ) := by
      rw [FinHypergraph.coverWeight_eq_sum]
      dsimp only [w]
      exact_mod_cast hOPT_le
    have herr_lt : ε * FinHypergraph.coverWeight w OPT < 1 := by
      dsimp only [ε]
      have hden : (0 : ℝ) < 2 * ((N * W + 1 : ℕ) : ℝ) := by positivity
      rw [one_div_mul_eq_div, div_lt_one hden]
      have hnn : (0 : ℝ) ≤ (N : ℝ) * (W : ℝ) := by positivity
      have : ((N * W : ℕ) : ℝ) < 2 * ((N * W + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith
    have hC_lt : ((∑ v ∈ pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2), wNat v : ℕ) : ℝ) <
        ((f * ∑ v ∈ OPT, wNat v : ℕ) : ℝ) + 1 := by
      have hcwC : FinHypergraph.coverWeight w (pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2)) =
          ((∑ v ∈ pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2), wNat v : ℕ) : ℝ) := by
        rw [FinHypergraph.coverWeight_eq_sum]; simp [w]
      have hcwO : FinHypergraph.coverWeight w OPT = ((∑ v ∈ OPT, wNat v : ℕ) : ℝ) := by
        rw [FinHypergraph.coverWeight_eq_sum]; simp [w]
      rw [hcwC, hcwO, add_mul] at hC_le
      rw [hcwO] at herr_lt
      push_cast at hC_le herr_lt ⊢
      linarith
    have hnat_lt : (∑ v ∈ pdCover H w Δ δ 2 (pdMaxIters f Δ δ 2), wNat v) <
        f * (∑ v ∈ OPT, wNat v) + 1 := by exact_mod_cast hC_lt
    omega

/-- **Claim 11, Items 2 & 3** (`clm:MWHVCAlgorithmComplexity`, Section 4):
For any rank bound `f ≥ 1`, maximum degree bound `Δ ≥ 4`, weight bound `W ≥ 1`, and `ε > 0` with
`2 ^ (-c * (⌈log₂ Δ⌉)^{0.99}) ≤ ε` (`c ≥ 1`), there is a graph-independent `CONGEST` hypergraph
protocol (`pdProtocol`) with `O(log log(W + 1 / δ))`-bit messages running in
`O(f * (log f + c) * ⌈log₂ Δ⌉ / log ⌈log₂ Δ⌉)` rounds that computes an `(f + ε)`-approximation to
weighted MHVC. -/
theorem claim11_f_plus_eps_approx (VId EId : Type*) [DecidableEq VId] [DecidableEq EId]
    (f Δ W : ℕ) (hf : 1 ≤ f) (hΔ : 4 ≤ Δ) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε)
    (hε_ge : (2 : ℝ) ^ (-c * ((Nat.clog 2 Δ : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ ε) :
    let L := Nat.clog 2 Δ
    let q := max 2 (Nat.log 2 L / 200)
    let δ := ε / ((f : ℝ) + ε)
    let B_H := pdMsgBits W δ
    let R := 2 + 4 * pdMaxIters f Δ δ q
    ∃ (U : UniformHypergraphProtocol VId EId ℝ (PDVState EId) (PDEState VId)
        (BitVec B_H) (BitVec B_H)),
      (R : ℝ) ≤ 40002 * (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) *
        ((L : ℝ) / Real.log (L : ℝ)) ∧
      ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
        (H : FinHypergraph V E)
        (_hrank : H.HasRankLe f) (_hdeg : H.HasMaxDegLe Δ)
        (_hne : ∀ e : E, (H.verts e).Nonempty)
        (vId : V → VId) (_hvId : Function.Injective vId)
        (eId : E → EId) (_heId : Function.Injective eId)
        (w : V → ℝ) (_hw1 : ∀ v, 1 ≤ w v) (_hwW : ∀ v, w v ≤ W),
        let P := U.toHypergraphProtocol H vId eId w
        let C := P.outputCover R
        H.IsVertexCover C ∧
        ∀ OPT : Finset V, H.IsVertexCover OPT →
          FinHypergraph.coverWeight w C ≤ ((f : ℝ) + ε) * FinHypergraph.coverWeight w OPT := by
  intro L q δ B_H R
  have hq : 2 ≤ q := le_max_left 2 _
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hδ1 : δ < 1 := (div_lt_one (by positivity)).mpr (by
    have : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    linarith)
  refine ⟨pdProtocol VId EId Δ q B_H δ, ?_, ?_⟩
  · have hbound := pdMaxIters_sublog_bound hf hΔ hc hε hε_ge
    have hL_ge2 : 2 ≤ L := by
      by_contra hle; push Not at hle
      have h3 : Δ ≤ 2 ^ 1 :=
        (Nat.le_pow_clog (by omega) Δ).trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have h1_le : (1 : ℝ) ≤ (L : ℝ) / Real.log (L : ℝ) :=
      (one_le_div hlogL_pos).mpr ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
    have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
    have hK_ge1 : (1 : ℝ) ≤ (Nat.clog 2 (f + 1) : ℝ) + c + 3 := by
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (f + 1))]
    have hmul1 : (1 : ℝ) ≤ (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) := by nlinarith
    have h2_le : (2 : ℝ) ≤ 2 * (f : ℝ) * ((Nat.clog 2 (f + 1) : ℝ) + c + 3) *
        ((L : ℝ) / Real.log (L : ℝ)) := by nlinarith
    have hR_r : (R : ℝ) = 2 + 4 * (pdMaxIters f Δ δ q : ℝ) := by dsimp only [R]; push_cast; ring
    linarith
  · intro V E _ _ _ H hrank hdeg hne vId hvId eId heId w hw1 hwW
    dsimp only
    rw [pdProtocol_outputCover H hq hdeg hne hw1 hwW hδ0 hδ1 le_rfl hvId heId]
    have hdone := pdIter_terminates hq hrank hdeg hne hw1 hδ0 hδ1
    obtain ⟨hcov, happrox⟩ := pdIter_approx hq hrank hdeg hne hw1 hδ0 hδ1 hdone
    refine ⟨hcov, fun OPT hOPT => ?_⟩
    have h1 := happrox OPT hOPT
    have h1mδ : 1 - δ = (f : ℝ) / ((f : ℝ) + ε) := by
      dsimp only [δ]; field_simp [ne_of_gt (show (0 : ℝ) < (f : ℝ) + ε by positivity)]; ring
    rw [h1mδ] at h1
    have hfpos : (0 : ℝ) < (f : ℝ) := by positivity
    have hden : (0 : ℝ) < (f : ℝ) + ε := by positivity
    have h2 : (f : ℝ) * FinHypergraph.coverWeight w (pdCover H w Δ δ q (pdMaxIters f Δ δ q)) ≤
        ((f : ℝ) + ε) * ((f : ℝ) * FinHypergraph.coverWeight w OPT) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden] at h1
      linarith
    nlinarith

end Claim11

end Papers.arxiv_2402_13985
