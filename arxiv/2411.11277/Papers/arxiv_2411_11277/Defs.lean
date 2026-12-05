module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.BaseDefs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import CslibFrontier.Probability.Product
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map

/-!
# Synchronous MPC Model and Tree Primitives

Synchronous randomized and deterministic Massively Parallel Computation (MPC) model, strict
symmetric bandwidth predicates, binary-tree broadcast, binary-tree converge-cast, and the
element-frequency broadcast protocol for *Massively Parallel Maximum Coverage Revisited*
(`arXiv:2411.11277`).

## Main definitions

- `MPCRound`, `MPCProtocol`, `runSteps`, `WithinMemory`, `WithinStrictBandwidth`: Synchronous
  randomized and deterministic MPC model with bitstring-encoded states and messages.
- `broadcastTreeSteps`, `convergeCastSteps`, `frequencyProtocol`: Binary-tree broadcast and
  commutative-monoid aggregation protocols running in `O(log M)` rounds under strict symmetric
  bandwidth.

## Main results

- `broadcastTreeSteps_spec`, `convergeCastSteps_spec`, `frequencyProtocol_spec`: Exact
  correctness and strict bandwidth bounds for binary-tree broadcast, converge-cast, and
  frequency computation (`main.tex:138, 292, 399, 542`).
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Synchronous Randomized and Deterministic MPC Model -/

/-- A single synchronous randomized MPC round on `M` machines with bitstring local states
and bitstring point-to-point messages. Machine `u` can inspect only its own memory `mem u`
and its own fresh local random coin `c u`. -/
structure MPCRound (M : ℕ) where
  /-- Type of fresh local random coins drawn by machine `u` in this round. -/
  Coin : Fin M → Type
  /-- Finiteness of each machine's coin space. -/
  [fintypeCoin : ∀ u, Fintype (Coin u)]
  /-- Distribution of machine `u`'s fresh local coins. -/
  coinDist : (u : Fin M) → PMF (Coin u)
  /-- Message bitstring sent by machine `u` to machine `v`. -/
  send : (u : Fin M) → List Bool → Coin u → Fin M → List Bool
  /-- Local state update on machine `v` from its previous state, coin, and inbox. -/
  update : (v : Fin M) → List Bool → Coin v → (Fin M → List Bool) → List Bool

/-- Finiteness instance for each machine's coin space in an `MPCRound`. -/
instance {M : ℕ} (r : MPCRound M) (u : Fin M) : Fintype (r.Coin u) := r.fintypeCoin u

/-- Next machine memory configuration after executing round `r` with realized coins `c`. -/
@[expose] def MPCRound.nextMem {M : ℕ} (r : MPCRound M) (mem : Fin M → List Bool)
    (c : (u : Fin M) → r.Coin u) : Fin M → List Bool :=
  fun v ↦ r.update v (mem v) (c v) (fun u ↦ r.send u (mem u) (c u) v)

/-- One-step distribution on machine memory configurations produced by round `r`. -/
@[expose] noncomputable def MPCRound.step {M : ℕ} (r : MPCRound M) (mem : Fin M → List Bool) :
    PMF (Fin M → List Bool) :=
  (pi r.coinDist).map (r.nextMem mem)

/-- Construct a deterministic MPC round with trivial `Unit` coin space. -/
@[expose] noncomputable def MPCRound.det {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool) : MPCRound M where
  Coin := fun _ ↦ Unit
  coinDist := fun _ ↦ PMF.pure ()
  send := fun u mem _ v ↦ send u mem v
  update := fun v mem _ inbox ↦ update v mem inbox

/-- A deterministic round maps a configuration to a point-mass `PMF`. -/
theorem MPCRound.step_det {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (mem : Fin M → List Bool) :
    (MPCRound.det send update).step mem =
      PMF.pure (fun v ↦ update v (mem v) (fun u ↦ send u (mem u) v)) := by
  unfold MPCRound.step MPCRound.nextMem MPCRound.det
  have hpi : pi (fun _ : Fin M ↦ PMF.pure ()) = PMF.pure (fun _ : Fin M ↦ ()) := by
    ext f
    rw [pi_apply, PMF.pure_apply]
    have hf : f = (fun _ : Fin M ↦ ()) := funext fun u ↦ Subsingleton.elim _ _
    subst hf
    simp
  rw [hpi]
  simp

/-- Execute a sequence of MPC rounds starting from memory configuration `mem`. -/
noncomputable def runSteps {M : ℕ} :
    List (MPCRound M) → (Fin M → List Bool) → PMF (Fin M → List Bool)
  | [], mem => PMF.pure mem
  | r :: rs, mem => (r.step mem).bind (runSteps rs)

/-- Executing zero rounds returns the initial configuration deterministically. -/
@[simp] theorem runSteps_nil {M : ℕ} (mem : Fin M → List Bool) :
    runSteps ([] : List (MPCRound M)) mem = PMF.pure mem := by
  unfold runSteps
  rfl

/-- Executing `r :: rs` binds `r.step` with `runSteps rs`. -/
@[simp] theorem runSteps_cons {M : ℕ} (r : MPCRound M) (rs : List (MPCRound M))
    (mem : Fin M → List Bool) :
    runSteps (r :: rs) mem = (r.step mem).bind (runSteps rs) := by
  unfold runSteps
  rfl

/-- Sequential composition law for executing concatenated round lists. -/
theorem runSteps_append {M : ℕ} (rs₁ rs₂ : List (MPCRound M)) (mem : Fin M → List Bool) :
    runSteps (rs₁ ++ rs₂) mem = (runSteps rs₁ mem).bind (runSteps rs₂) := by
  induction rs₁ generalizing mem with
  | nil => simp
  | cons r rs ih =>
    simp only [List.cons_append, runSteps_cons, PMF.bind_bind]
    congr 1
    funext mem'
    exact ih mem'

/-- Memory and received-bandwidth bound `≤ B` bits per machine across all coin realizations
in the support of `coinDist` (matching `main.tex:110`). -/
@[expose] def WithinMemory {M : ℕ} (B : ℕ) : List (MPCRound M) → (Fin M → List Bool) → Prop
  | [], mem => ∀ u : Fin M, (mem u).length ≤ B
  | r :: rs, mem =>
    (∀ u : Fin M, (mem u).length ≤ B) ∧
    (∀ c : (u : Fin M) → r.Coin u, (∀ u, c u ∈ (r.coinDist u).support) →
      (∀ u v : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
      (∀ v : Fin M, ∑ u : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
      WithinMemory B rs (r.nextMem mem c))

/-- Strict symmetric MPC memory and bandwidth bound `≤ B` bits per machine (bounding local
memory, total sent bits, AND total received bits on every machine in every round). -/
@[expose] def WithinStrictBandwidth {M : ℕ} (B : ℕ) :
    List (MPCRound M) → (Fin M → List Bool) → Prop
  | [], mem => ∀ u : Fin M, (mem u).length ≤ B
  | r :: rs, mem =>
    (∀ u : Fin M, (mem u).length ≤ B) ∧
    (∀ c : (u : Fin M) → r.Coin u, (∀ u, c u ∈ (r.coinDist u).support) →
      (∀ u : Fin M, ∑ v : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
      (∀ v : Fin M, ∑ u : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
      WithinStrictBandwidth B rs (r.nextMem mem c))

/-- Strict symmetric bandwidth implies `WithinMemory` with the same bound `B`. -/
theorem withinMemory_of_withinStrictBandwidth {M B : ℕ} {rs : List (MPCRound M)}
    {mem : Fin M → List Bool} (h : WithinStrictBandwidth B rs mem) :
    WithinMemory B rs mem := by
  induction rs generalizing mem with
  | nil => exact h
  | cons r rs ih =>
    refine ⟨h.1, fun c hc ↦ ?_⟩
    obtain ⟨hsent, hrecv, hrest⟩ := h.2 c hc
    refine ⟨fun u v ↦ ?_, hrecv, ih hrest⟩
    exact (Finset.single_le_sum (f := fun v' ↦ (r.send u (mem u) (c u) v').length)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans (hsent u)

/-- `WithinMemory` is monotone in the bit budget `B`. -/
theorem withinMemory_mono {M B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {rs : List (MPCRound M)}
    {mem : Fin M → List Bool} (h : WithinMemory B₁ rs mem) :
    WithinMemory B₂ rs mem := by
  induction rs generalizing mem with
  | nil => exact fun u ↦ (h u).trans hB
  | cons r rs ih =>
    refine ⟨fun u ↦ (h.1 u).trans hB, fun c hc ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.2 c hc
    exact ⟨fun u v ↦ (h1 u v).trans hB, fun v ↦ (h2 v).trans hB, ih h3⟩

/-- `WithinStrictBandwidth` is monotone in the bit budget `B`. -/
theorem withinStrictBandwidth_mono {M B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) {rs : List (MPCRound M)}
    {mem : Fin M → List Bool} (h : WithinStrictBandwidth B₁ rs mem) :
    WithinStrictBandwidth B₂ rs mem := by
  induction rs generalizing mem with
  | nil => exact fun u ↦ (h u).trans hB
  | cons r rs ih =>
    refine ⟨fun u ↦ (h.1 u).trans hB, fun c hc ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.2 c hc
    exact ⟨fun u ↦ (h1 u).trans hB, fun v ↦ (h2 v).trans hB, ih h3⟩

/-- Sequential composition for `WithinMemory`. -/
theorem withinMemory_append {M B : ℕ} {rs₁ rs₂ : List (MPCRound M)} {mem : Fin M → List Bool}
    (h₁ : WithinMemory B rs₁ mem)
    (h₂ : ∀ mem' ∈ (runSteps rs₁ mem).support, WithinMemory B rs₂ mem') :
    WithinMemory B (rs₁ ++ rs₂) mem := by
  induction rs₁ generalizing mem with
  | nil =>
    exact h₂ mem (by simp)
  | cons r rs ih =>
    refine ⟨h₁.1, fun c hc ↦ ?_⟩
    obtain ⟨hs, hr, hrest⟩ := h₁.2 c hc
    refine ⟨hs, hr, ih hrest fun mem' hmem' ↦ h₂ mem' ?_⟩
    rw [runSteps_cons, PMF.mem_support_bind_iff]
    refine ⟨r.nextMem mem c, ?_, hmem'⟩
    rw [MPCRound.step, PMF.mem_support_map_iff]
    exact ⟨c, (mem_support_pi_iff r.coinDist c).mpr hc, rfl⟩

/-- Sequential composition for `WithinStrictBandwidth`. -/
theorem withinStrictBandwidth_append {M B : ℕ} {rs₁ rs₂ : List (MPCRound M)}
    {mem : Fin M → List Bool}
    (h₁ : WithinStrictBandwidth B rs₁ mem)
    (h₂ : ∀ mem' ∈ (runSteps rs₁ mem).support, WithinStrictBandwidth B rs₂ mem') :
    WithinStrictBandwidth B (rs₁ ++ rs₂) mem := by
  induction rs₁ generalizing mem with
  | nil =>
    exact h₂ mem (by simp)
  | cons r rs ih =>
    refine ⟨h₁.1, fun c hc ↦ ?_⟩
    obtain ⟨hs, hr, hrest⟩ := h₁.2 c hc
    refine ⟨hs, hr, ih hrest fun mem' hmem' ↦ h₂ mem' ?_⟩
    rw [runSteps_cons, PMF.mem_support_bind_iff]
    refine ⟨r.nextMem mem c, ?_, hmem'⟩
    rw [MPCRound.step, PMF.mem_support_map_iff]
    exact ⟨c, (mem_support_pi_iff r.coinDist c).mpr hc, rfl⟩

/-- Every reachable final configuration under `WithinStrictBandwidth B` has memory `≤ B`. -/
theorem final_length_le_of_withinStrictBandwidth {M B : ℕ} {rs : List (MPCRound M)}
    {mem₀ mem₁ : Fin M → List Bool}
    (hbw : WithinStrictBandwidth B rs mem₀) (hsupp : mem₁ ∈ (runSteps rs mem₀).support) :
    ∀ u : Fin M, (mem₁ u).length ≤ B := by
  induction rs generalizing mem₀ with
  | nil =>
    have hm : mem₁ = mem₀ := by simpa using hsupp
    subst hm
    exact hbw
  | cons r rs ih =>
    rw [runSteps_cons, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨mid, hmid, hm1⟩ := hsupp
    rw [MPCRound.step, PMF.mem_support_map_iff] at hmid
    obtain ⟨c, hc, hcmid⟩ := hmid
    rw [mem_support_pi_iff] at hc
    subst hcmid
    exact ih (hbw.2 c hc).2.2 hm1

/-- A complete MPC protocol on `M` machines with per-machine input and output types. -/
structure MPCProtocol (M : ℕ) (In Out : Fin M → Type) where
  /-- Initial local memory encoding on machine `u`. -/
  init : (u : Fin M) → In u → List Bool
  /-- Sequence of synchronous communication rounds. -/
  steps : List (MPCRound M)
  /-- Final local output decoding on machine `u`. -/
  output : (u : Fin M) → List Bool → Out u

/-- Number of communication rounds executed by an MPC protocol. -/
@[expose] def MPCProtocol.rounds {M : ℕ} {In Out : Fin M → Type} (p : MPCProtocol M In Out) : ℕ :=
  p.steps.length

/-- Output distribution of an MPC protocol on distributed input `inp`. -/
@[expose] noncomputable def MPCProtocol.run {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) (inp : (u : Fin M) → In u) : PMF ((u : Fin M) → Out u) :=
  (runSteps p.steps (fun u ↦ p.init u (inp u))).map (fun mem u ↦ p.output u (mem u))

/-- Memory and received-bandwidth bound for a protocol on input `inp`. -/
@[expose] def MPCProtocol.WithinMemory {M : ℕ} {In Out : Fin M → Type} (p : MPCProtocol M In Out)
    (B : ℕ) (inp : (u : Fin M) → In u) : Prop :=
  Papers.arxiv_2411_11277.WithinMemory B p.steps (fun u ↦ p.init u (inp u))

/-- Strict symmetric memory and bandwidth bound for a protocol on input `inp`. -/
@[expose] def MPCProtocol.WithinStrictBandwidth {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) (B : ℕ) (inp : (u : Fin M) → In u) : Prop :=
  Papers.arxiv_2411_11277.WithinStrictBandwidth B p.steps (fun u ↦ p.init u (inp u))

/-- Injectivity of `PMF.pure`. -/
theorem pmf_pure_inj {α : Type*} {a b : α} (h : PMF.pure a = PMF.pure b) : a = b := by
  by_contra hne
  have h1 := congrArg (fun p : PMF α ↦ p a) h
  simp [PMF.pure_apply, hne] at h1

/-- Helper to prove `WithinStrictBandwidth` for a single deterministic round. -/
theorem withinStrictBandwidth_det_singleton {M B : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (mem : Fin M → List Bool)
    (hmem : ∀ u, (mem u).length ≤ B)
    (hsent : ∀ u, ∑ v : Fin M, (send u (mem u) v).length ≤ B)
    (hrecv : ∀ v, ∑ u : Fin M, (send u (mem u) v).length ≤ B)
    (hnext : ∀ v, (update v (mem v) (fun u ↦ send u (mem u) v)).length ≤ B) :
    WithinStrictBandwidth B [MPCRound.det send update] mem :=
  ⟨hmem, fun _ _ ↦ ⟨hsent, hrecv, hnext⟩⟩

/-- Helper to prove `WithinMemory` for a single deterministic round. -/
theorem withinMemory_det_singleton {M B : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (mem : Fin M → List Bool)
    (hmem : ∀ u, (mem u).length ≤ B)
    (hmsg : ∀ u v, (send u (mem u) v).length ≤ B)
    (hrecv : ∀ v, ∑ u : Fin M, (send u (mem u) v).length ≤ B)
    (hnext : ∀ v, (update v (mem v) (fun u ↦ send u (mem u) v)).length ≤ B) :
    WithinMemory B [MPCRound.det send update] mem :=
  ⟨hmem, fun _ _ ↦ ⟨hmsg, hrecv, hnext⟩⟩

/-! ### Binary-Tree Broadcast and Converge-Cast Primitives (`O(log M)` rounds) -/

/-- One round of the binary broadcast tree at level `r` (stride `2 ^ r`).
Machines `u < 2 ^ r` with `u + 2 ^ r < M` forward their local bitstring to machine `u + 2 ^ r`. -/
noncomputable def broadcastTreeRound (M r : ℕ) : MPCRound M :=
  MPCRound.det
    (fun u mem v ↦
      if u.val < 2 ^ r ∧ v.val = u.val + 2 ^ r then mem else [])
    (fun v mem inbox ↦
      if h : 2 ^ r ≤ v.val ∧ v.val < 2 ^ (r + 1) then
        inbox ⟨v.val - 2 ^ r, by omega⟩
      else
        mem)

/-- Binary-tree broadcast from machine `0` to all `M` machines in `Nat.clog 2 M` rounds. -/
noncomputable def broadcastTreeSteps (M : ℕ) : List (MPCRound M) :=
  (List.range (Nat.clog 2 M)).map (broadcastTreeRound M)

/-- Exact round count of `broadcastTreeSteps`. -/
@[simp] theorem length_broadcastTreeSteps (M : ℕ) :
    (broadcastTreeSteps M).length = Nat.clog 2 M := by
  simp [broadcastTreeSteps]

/-- Every round of `broadcastTreeSteps` is deterministic (`Subsingleton` coin type). -/
theorem broadcastTreeSteps_det (M : ℕ) :
    ∀ r ∈ broadcastTreeSteps M, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  simp only [broadcastTreeSteps, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩; unfold broadcastTreeRound MPCRound.det; exact inferInstance

/-- Correctness and strict bandwidth bound for `broadcastTreeSteps`:
starting from any configuration where machine `0` holds `msg` of length `≤ B` (and every machine
starts with memory `≤ B`), after `Nat.clog 2 M` rounds every machine holds `msg` and every
machine's memory, sent bits, and received bits never exceed `B`. -/
theorem broadcastTreeSteps_spec {M B : ℕ} (hM : 0 < M) (msg : List Bool)
    (mem₀ : Fin M → List Bool) (h0 : mem₀ ⟨0, hM⟩ = msg)
    (hlen : ∀ u : Fin M, (mem₀ u).length ≤ B) :
    runSteps (broadcastTreeSteps M) mem₀ = PMF.pure (fun _ ↦ msg) ∧
    WithinStrictBandwidth B (broadcastTreeSteps M) mem₀ := by
  have hmsg_le : msg.length ≤ B := h0 ▸ hlen ⟨0, hM⟩
  have haux : ∀ k : ℕ, ∃ mem : Fin M → List Bool,
      runSteps ((List.range k).map (broadcastTreeRound M)) mem₀ = PMF.pure mem ∧
      WithinStrictBandwidth B ((List.range k).map (broadcastTreeRound M)) mem₀ ∧
      (∀ u : Fin M, u.val < 2 ^ k → mem u = msg) ∧
      (∀ u : Fin M, (mem u).length ≤ B) := by
    intro k
    induction k with
    | zero =>
      refine ⟨mem₀, by simp, hlen, ?_, hlen⟩
      intro u hu
      have hu0 : u = ⟨0, hM⟩ := Fin.ext (by simp only [pow_zero] at hu; simp; omega)
      simpa [hu0] using h0
    | succ k ih =>
      obtain ⟨mem, hrun, hbw, hinv, hmemlen⟩ := ih
      let mem' : Fin M → List Bool := fun v ↦
        if h : 2 ^ k ≤ v.val ∧ v.val < 2 ^ (k + 1) then
          if (v.val - 2 ^ k) < 2 ^ k ∧ v.val = (v.val - 2 ^ k) + 2 ^ k then
            mem ⟨v.val - 2 ^ k, by omega⟩
          else []
        else mem v
      have hstep_eq : (broadcastTreeRound M k).step mem = PMF.pure mem' := by
        simpa [broadcastTreeRound, mem'] using
          MPCRound.step_det
            (fun u (m : List Bool) v ↦ if u.val < 2 ^ k ∧ v.val = u.val + 2 ^ k then m else [])
            (fun v (m : List Bool) inbox ↦
              if h : 2 ^ k ≤ v.val ∧ v.val < 2 ^ (k + 1) then inbox ⟨v.val - 2 ^ k, by omega⟩
              else m)
            mem
      have hmem'_inv : ∀ u : Fin M, u.val < 2 ^ (k + 1) → mem' u = msg := by
        intro u hu
        by_cases hlt : u.val < 2 ^ k
        · have hnot : ¬ (2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1)) := by omega
          simp only [mem', hnot, ↓reduceDIte]
          exact hinv u hlt
        · have hcond : 2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1) := ⟨by omega, hu⟩
          have hsub : u.val - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hu; omega
          have hadd : u.val = (u.val - 2 ^ k) + 2 ^ k := by omega
          have hcond2 : u.val - 2 ^ k < 2 ^ k ∧ u.val = (u.val - 2 ^ k) + 2 ^ k := ⟨hsub, hadd⟩
          dsimp only [mem']
          split_ifs
          exact hinv ⟨u.val - 2 ^ k, by omega⟩ hsub
      have hmem'_len : ∀ u : Fin M, (mem' u).length ≤ B := by
        intro u
        by_cases hu : u.val < 2 ^ (k + 1)
        · rw [hmem'_inv u hu]
          exact hmsg_le
        · have hnot : ¬ (2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1)) := by omega
          simp only [mem', hnot, ↓reduceDIte]
          exact hmemlen u
      have hbw_one : WithinStrictBandwidth B [broadcastTreeRound M k] mem := by
        refine ⟨hmemlen, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
        · intro u
          by_cases hu : u.val < 2 ^ k ∧ u.val + 2 ^ k < M
          · let tgt : Fin M := ⟨u.val + 2 ^ k, hu.2⟩
            have hsum :
                ∑ v : Fin M, ((broadcastTreeRound M k).send u (mem u) (c u) v).length =
                  (mem u).length := by
              rw [Finset.sum_eq_single tgt]
              · simp [broadcastTreeRound, MPCRound.det, hu.1, tgt]
              · intro v _ hne
                have hv : v.val ≠ u.val + 2 ^ k := fun h ↦ hne (Fin.ext h)
                simp [broadcastTreeRound, MPCRound.det, hv]
              · intro h; exact absurd (Finset.mem_univ tgt) h
            rw [hsum]
            exact hmemlen u
          · have hzero :
                ∀ v : Fin M, ((broadcastTreeRound M k).send u (mem u) (c u) v).length = 0 := by
              intro v
              have hnot : ¬ (u.val < 2 ^ k ∧ v.val = u.val + 2 ^ k) := by
                rintro ⟨h1, h2⟩
                exact hu ⟨h1, h2 ▸ v.isLt⟩
              simp [broadcastTreeRound, MPCRound.det, hnot]
            simp [hzero]
        · intro v
          by_cases hv : 2 ^ k ≤ v.val ∧ v.val < 2 ^ (k + 1)
          · let src : Fin M := ⟨v.val - 2 ^ k, by omega⟩
            have hsrc_lt : src.val < 2 ^ k := by rw [pow_succ'] at hv; simp [src]; omega
            have hsrc_add : v.val = src.val + 2 ^ k := by simp [src]; omega
            have hsum :
                ∑ u : Fin M, ((broadcastTreeRound M k).send u (mem u) (c u) v).length =
                  (mem src).length := by
              rw [Finset.sum_eq_single src]
              · simp [broadcastTreeRound, MPCRound.det, hsrc_lt, hsrc_add]
              · intro u _ hne
                have hu : ¬ (u.val < 2 ^ k ∧ v.val = u.val + 2 ^ k) := by
                  rintro ⟨_, h2⟩
                  exact hne (Fin.ext (by simp [src]; omega))
                simp [broadcastTreeRound, MPCRound.det, hu]
              · intro h; exact absurd (Finset.mem_univ src) h
            rw [hsum]
            exact hmemlen src
          · have hzero :
                ∀ u : Fin M, ((broadcastTreeRound M k).send u (mem u) (c u) v).length = 0 := by
              intro u
              have hnot : ¬ (u.val < 2 ^ k ∧ v.val = u.val + 2 ^ k) := by
                rintro ⟨h1, h2⟩
                rw [pow_succ'] at hv
                omega
              simp [broadcastTreeRound, MPCRound.det, hnot]
            simp [hzero]
        · intro v
          simpa [broadcastTreeRound, MPCRound.nextMem, MPCRound.det, mem'] using hmem'_len v
      refine ⟨mem', ?_, ?_, hmem'_inv, hmem'_len⟩
      · rw [List.range_succ, List.map_append, runSteps_append, hrun, PMF.pure_bind]
        simp [hstep_eq]
      · rw [List.range_succ, List.map_append]
        refine withinStrictBandwidth_append hbw ?_
        intro m' hm'
        rw [hrun, PMF.mem_support_iff, PMF.pure_apply] at hm'
        have hm'eq : m' = mem := by by_contra hne; simp [hne] at hm'
        subst hm'eq
        exact hbw_one
  obtain ⟨mem, hrun, hbw, hinv, _⟩ := haux (Nat.clog 2 M)
  have hmem_eq : mem = fun _ ↦ msg := by
    funext u
    exact hinv u (lt_of_lt_of_le u.isLt (Nat.le_pow_clog (by decide) M))
  rw [hmem_eq] at hrun
  exact ⟨hrun, hbw⟩

/-- One round of the binary converge-cast tree at level `r` (stride `2 ^ r`), combining
fixed-width encoded monoid values via `combine`. -/
noncomputable def convergeCastRound (M r : ℕ) (combine : List Bool → List Bool → List Bool) :
    MPCRound M :=
  MPCRound.det
    (fun u mem v ↦
      if 2 ^ r ≤ u.val ∧ u.val < 2 ^ (r + 1) ∧ v.val = u.val - 2 ^ r then mem else [])
    (fun v mem inbox ↦
      if h : v.val < 2 ^ r ∧ v.val + 2 ^ r < M then
        combine mem (inbox ⟨v.val + 2 ^ r, h.2⟩)
      else
        mem)

/-- Binary-tree converge-cast aggregating `M` machines' values onto machine `0` in
`Nat.clog 2 M` rounds. -/
noncomputable def convergeCastSteps (M : ℕ) (combine : List Bool → List Bool → List Bool) :
    List (MPCRound M) :=
  ((List.range (Nat.clog 2 M)).reverse).map (fun r ↦ convergeCastRound M r combine)

/-- Exact round count of `convergeCastSteps`. -/
@[simp] theorem length_convergeCastSteps (M : ℕ) (combine : List Bool → List Bool → List Bool) :
    (convergeCastSteps M combine).length = Nat.clog 2 M := by
  simp [convergeCastSteps]

/-- Every round of `convergeCastSteps` is deterministic (`Subsingleton` coin type). -/
theorem convergeCastSteps_det (M : ℕ) (combine : List Bool → List Bool → List Bool) :
    ∀ r ∈ convergeCastSteps M combine, ∀ u, Subsingleton (r.Coin u) := by
  intro r hr u
  simp only [convergeCastSteps, List.mem_map] at hr
  rcases hr with ⟨_, _, rfl⟩; unfold convergeCastRound MPCRound.det; exact inferInstance

/-- Correctness and strict bandwidth bound for `convergeCastSteps` on any commutative monoid
`α` with an encoding `enc : α → List Bool` of length `≤ B` preserved by `combine`. -/
theorem convergeCastSteps_spec {M B : ℕ} {α : Type*} [AddCommMonoid α] (hM : 0 < M)
    (enc : α → List Bool) (combine : List Bool → List Bool → List Bool)
    (vals : Fin M → α)
    (hcombine : ∀ a b : α, combine (enc a) (enc b) = enc (a + b))
    (hlen : ∀ a : α, (enc a).length ≤ B) :
    ∃ mem_out : Fin M → List Bool,
      runSteps (convergeCastSteps M combine) (fun u ↦ enc (vals u)) = PMF.pure mem_out ∧
      mem_out ⟨0, hM⟩ = enc (∑ u : Fin M, vals u) ∧
      WithinStrictBandwidth B (convergeCastSteps M combine) (fun u ↦ enc (vals u)) := by
  let h := Nat.clog 2 M
  let blockSum (k : ℕ) (v : Fin M) : α :=
    ∑ u ∈ Finset.univ.filter (fun u : Fin M ↦ u.val % 2 ^ k = v.val), vals u
  have hblock_split : ∀ (k : ℕ) (v : Fin M), v.val < 2 ^ k →
      blockSum k v =
        blockSum (k + 1) v +
          if h2 : v.val + 2 ^ k < M then blockSum (k + 1) ⟨v.val + 2 ^ k, h2⟩ else 0 := by
    intro k v hv
    unfold blockSum
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [pow_succ]
    by_cases h2 : v.val + 2 ^ k < M
    · simp only [h2, ↓reduceDIte]
      have hdisj : Disjoint
          (Finset.univ.filter (fun u : Fin M ↦ u.val % 2 ^ (k + 1) = v.val))
          (Finset.univ.filter (fun u : Fin M ↦ u.val % 2 ^ (k + 1) = v.val + 2 ^ k)) := by
        rw [Finset.disjoint_filter]
        intro u _ h1 h2'
        have : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hpow, Nat.mod_mul]
      constructor
      · intro hmod
        rcases Nat.mod_two_eq_zero_or_one (u.val / 2 ^ k) with h0 | h1
        · left; simp [hmod, h0]
        · right; simp [hmod, h1]
      · rintro (h0 | h1)
        · have hlt : u.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hmod2 : (u.val / 2 ^ k) % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one (u.val / 2 ^ k) with hq0 | hq1
            · exact hq0
            · rw [hq1] at h0; omega
          rw [hmod2] at h0
          omega
        · have hlt : u.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
          have hmod2 : (u.val / 2 ^ k) % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one (u.val / 2 ^ k) with hq0 | hq1
            · rw [hq0] at h1; omega
            · exact hq1
          rw [hmod2] at h1
          omega
    · simp only [h2, ↓reduceDIte, add_zero]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpow, Nat.mod_mul]
      constructor
      · intro hmod
        have hdiv_eq := Nat.mod_add_div u.val (2 ^ k)
        have hdiv0 : u.val / 2 ^ k = 0 := by
          by_contra hne
          have hge1 : 1 ≤ u.val / 2 ^ k := Nat.pos_of_ne_zero hne
          have hmul : 2 ^ k ≤ 2 ^ k * (u.val / 2 ^ k) := Nat.le_mul_of_pos_right _ hge1
          have huM : u.val < M := u.isLt
          omega
        simp [hmod, hdiv0]
      · intro hmod
        have hlt : u.val % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
        have hmod2 : (u.val / 2 ^ k) % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one (u.val / 2 ^ k) with hq0 | hq1
          · exact hq0
          · rw [hq1] at hmod; omega
        rw [hmod2] at hmod
        omega
  have htake : ∀ j : ℕ, j ≤ h →
      ∃ mem : Fin M → List Bool,
        runSteps (((List.range h).reverse.take j).map (fun r ↦ convergeCastRound M r combine))
          (fun u ↦ enc (vals u)) = PMF.pure mem ∧
        WithinStrictBandwidth B
          (((List.range h).reverse.take j).map (fun r ↦ convergeCastRound M r combine))
          (fun u ↦ enc (vals u)) ∧
        (∀ v : Fin M, v.val < 2 ^ (h - j) → mem v = enc (blockSum (h - j) v)) ∧
        (∀ v : Fin M, ∃ a : α, mem v = enc a) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun u ↦ enc (vals u), by simp, fun u ↦ hlen (vals u), ?_, fun v ↦ ⟨vals v, rfl⟩⟩
      intro v _
      unfold blockSum
      have hMle : M ≤ 2 ^ h := Nat.le_pow_clog (by decide) M
      have hfilt : Finset.univ.filter (fun u : Fin M ↦ u.val % 2 ^ h = v.val) = {v} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le u.isLt hMle)]
        exact ⟨fun hv ↦ Fin.ext hv, fun hv ↦ by simp [hv]⟩
      simp [hfilt]
    | succ j ih =>
      obtain ⟨mem, hrun, hbw, hinv, hex⟩ := ih (Nat.le_of_succ_le hj)
      let k := h - (j + 1)
      have hk_succ : h - j = k + 1 := by omega
      have hrev_len : (List.range h).reverse.length = h := by simp
      have hjlt : j < (List.range h).reverse.length := by omega
      have hget : (List.range h).reverse[j]'hjlt = k := by
        rw [List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        omega
      have htake_succ : (List.range h).reverse.take (j + 1) =
          (List.range h).reverse.take j ++ [k] := by
        rw [List.take_succ_eq_append_getElem hjlt, hget]
      let mem' : Fin M → List Bool := fun v ↦
        if hv : v.val < 2 ^ k ∧ v.val + 2 ^ k < M then
          combine (mem v) (if 2 ^ k ≤ v.val + 2 ^ k ∧ v.val + 2 ^ k < 2 ^ (k + 1) ∧
            v.val = (v.val + 2 ^ k) - 2 ^ k then mem ⟨v.val + 2 ^ k, hv.2⟩ else [])
        else
          mem v
      have hstep_eq : (convergeCastRound M k combine).step mem = PMF.pure mem' := by
        simpa [convergeCastRound, mem'] using
          MPCRound.step_det
            (fun u (m : List Bool) v ↦
              if 2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1) ∧ v.val = u.val - 2 ^ k then m else [])
            (fun v (m : List Bool) inbox ↦
              if hv : v.val < 2 ^ k ∧ v.val + 2 ^ k < M then
                combine m (inbox ⟨v.val + 2 ^ k, hv.2⟩)
              else m)
            mem
      have hmemlen : ∀ u : Fin M, (mem u).length ≤ B := fun u ↦ by
        obtain ⟨a, ha⟩ := hex u
        rw [ha]
        exact hlen a
      have hmem'_inv : ∀ v : Fin M, v.val < 2 ^ k → mem' v = enc (blockSum k v) := by
        intro v hv
        have hv_succ : v.val < 2 ^ (k + 1) := lt_of_lt_of_le hv (by rw [pow_succ']; omega)
        have hv_hj : v.val < 2 ^ (h - j) := by rw [hk_succ]; exact hv_succ
        have hmemv : mem v = enc (blockSum (k + 1) v) := by
          have := hinv v hv_hj
          rwa [hk_succ] at this
        rw [hblock_split k v hv]
        by_cases h2 : v.val + 2 ^ k < M
        · have hv2_lt : v.val + 2 ^ k < 2 ^ (k + 1) := by rw [pow_succ']; omega
          have hv2_hj : (⟨v.val + 2 ^ k, h2⟩ : Fin M).val < 2 ^ (h - j) := by
            rw [hk_succ]; exact hv2_lt
          have hcond : 2 ^ k ≤ v.val + 2 ^ k ∧ v.val + 2 ^ k < 2 ^ (k + 1) ∧
              v.val = (v.val + 2 ^ k) - 2 ^ k := ⟨by omega, hv2_lt, by omega⟩
          have hmemv2 : mem ⟨v.val + 2 ^ k, h2⟩ = enc (blockSum (k + 1) ⟨v.val + 2 ^ k, h2⟩) := by
            have := hinv ⟨v.val + 2 ^ k, h2⟩ hv2_hj
            rwa [hk_succ] at this
          dsimp only [mem']
          split_ifs
          · rw [hmemv, hmemv2, hcombine]
          · exact absurd (And.intro hv h2) (by assumption)
        · dsimp only [mem']
          split_ifs with h1 _
          · exact absurd h1.2 h2
          · exact absurd h1.2 h2
          · rw [add_zero, hmemv]
      have hmem'_ex : ∀ v : Fin M, ∃ a : α, mem' v = enc a := by
        intro v
        by_cases hv : v.val < 2 ^ k
        · exact ⟨blockSum k v, hmem'_inv v hv⟩
        · have hnot : ¬ (v.val < 2 ^ k ∧ v.val + 2 ^ k < M) := fun c ↦ hv c.1
          simp only [mem', hnot, ↓reduceDIte]
          exact hex v
      have hbw_one : WithinStrictBandwidth B [convergeCastRound M k combine] mem := by
        refine ⟨hmemlen, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
        · intro u
          by_cases hu : 2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1)
          · let tgt : Fin M := ⟨u.val - 2 ^ k, by omega⟩
            have hsum :
                ∑ v : Fin M, ((convergeCastRound M k combine).send u (mem u) (c u) v).length =
                  (mem u).length := by
              rw [Finset.sum_eq_single tgt]
              · simp [convergeCastRound, MPCRound.det, hu, tgt]
              · intro v _ hne
                have hv : v.val ≠ u.val - 2 ^ k := fun h ↦ hne (Fin.ext h)
                simp [convergeCastRound, MPCRound.det, hv]
              · intro h'; exact absurd (Finset.mem_univ tgt) h'
            rw [hsum]
            exact hmemlen u
          · have hzero :
                ∀ v : Fin M,
                  ((convergeCastRound M k combine).send u (mem u) (c u) v).length = 0 := by
              intro v
              simp [convergeCastRound, MPCRound.det,
                show ¬ (2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1) ∧ v.val = u.val - 2 ^ k) from
                  fun h' ↦ hu ⟨h'.1, h'.2.1⟩]
            simp [hzero]
        · intro v
          by_cases hv : v.val < 2 ^ k ∧ v.val + 2 ^ k < M
          · let src : Fin M := ⟨v.val + 2 ^ k, hv.2⟩
            have hsrc_ge : 2 ^ k ≤ src.val := by simp [src]
            have hsrc_lt : src.val < 2 ^ (k + 1) := by rw [pow_succ']; simp [src]; omega
            have hsrc_sub : v.val = src.val - 2 ^ k := by simp [src]
            have hsum :
                ∑ u : Fin M, ((convergeCastRound M k combine).send u (mem u) (c u) v).length =
                  (mem src).length := by
              rw [Finset.sum_eq_single src]
              · simp [convergeCastRound, MPCRound.det, hsrc_ge, hsrc_lt, hsrc_sub]
              · intro u _ hne
                have hu : ¬ (2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1) ∧ v.val = u.val - 2 ^ k) := by
                  rintro ⟨h1, _, h3⟩
                  exact hne (Fin.ext (by simp [src]; omega))
                simp [convergeCastRound, MPCRound.det, hu]
              · intro h'; exact absurd (Finset.mem_univ src) h'
            rw [hsum]
            exact hmemlen src
          · have hzero :
                ∀ u : Fin M,
                  ((convergeCastRound M k combine).send u (mem u) (c u) v).length = 0 := by
              intro u
              have hnot : ¬ (2 ^ k ≤ u.val ∧ u.val < 2 ^ (k + 1) ∧ v.val = u.val - 2 ^ k) := by
                rintro ⟨h1, h2, h3⟩
                rw [pow_succ'] at h2
                exact hv ⟨by omega, by omega⟩
              simp [convergeCastRound, MPCRound.det, hnot]
            simp [hzero]
        · intro v
          obtain ⟨a, ha⟩ := hmem'_ex v
          have hnext : (convergeCastRound M k combine).nextMem mem c v = mem' v := by
            simp [convergeCastRound, MPCRound.nextMem, MPCRound.det, mem']
          rw [hnext, ha]
          exact hlen a
      refine ⟨mem', ?_, ?_, hmem'_inv, hmem'_ex⟩
      · rw [htake_succ, List.map_append, runSteps_append, hrun, PMF.pure_bind]
        simp [hstep_eq]
      · rw [htake_succ, List.map_append]
        refine withinStrictBandwidth_append hbw ?_
        intro m' hm'
        rw [hrun, PMF.mem_support_iff, PMF.pure_apply] at hm'
        have hm'eq : m' = mem := by by_contra hne; simp [hne] at hm'
        subst hm'eq
        exact hbw_one
  obtain ⟨mem_out, hrun, hbw, hinv, _⟩ := htake h le_rfl
  have htake_all : (List.range h).reverse.take h = (List.range h).reverse := by
    rw [List.take_of_length_le (by simp)]
  rw [htake_all] at hrun hbw
  refine ⟨mem_out, hrun, ?_, hbw⟩
  have h0 := hinv ⟨0, hM⟩ (by simp)
  have hfilt : Finset.univ.filter (fun u : Fin M ↦ u.val % 1 = 0) = Finset.univ := by
    ext u
    simp [Nat.mod_one]
  simpa [blockSum, hfilt] using h0

/-- Compute the element-frequency vector `f_i = |{j : i ∈ S_j}|` onto machine `0` and
broadcast it to all `m` machines in `2 * Nat.clog 2 m` rounds under strict symmetric bandwidth
`n * (Nat.clog 2 (m + 1) + 1)` bits (`main.tex:138, 292`). -/
noncomputable def frequencyProtocol (n m : ℕ) :
    MPCProtocol m (fun _ ↦ Finset (Fin n)) (fun _ ↦ Fin n → ℕ) :=
  let w := Nat.clog 2 (m + 1) + 1
  let combine : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec w (fun i ↦ decodeNatVec n w a i + decodeNatVec n w b i)
  { init := fun _ S_u ↦ encodeNatVec w (fun i ↦ if i ∈ S_u then 1 else 0)
    steps := convergeCastSteps m combine ++ broadcastTreeSteps m
    output := fun _ bs ↦ decodeNatVec n w bs }

/-- Exact round count of `frequencyProtocol`. -/
theorem rounds_frequencyProtocol (n m : ℕ) :
    (frequencyProtocol n m).rounds = 2 * Nat.clog 2 m := by
  simp [frequencyProtocol, MPCProtocol.rounds, two_mul]

/-- Correctness and strict bandwidth bound for `frequencyProtocol` (`main.tex:138, 292`). -/
theorem frequencyProtocol_spec {n m : ℕ} (hm : 0 < m) (S : Fin m → Finset (Fin n)) :
    (frequencyProtocol n m).run S = PMF.pure (fun _ ↦ freq S) ∧
    (frequencyProtocol n m).WithinStrictBandwidth (n * (Nat.clog 2 (m + 1) + 1)) S := by
  let w := Nat.clog 2 (m + 1) + 1
  let B := n * w
  let combine : List Bool → List Bool → List Bool := fun a b ↦
    encodeNatVec w (fun i ↦ decodeNatVec n w a i + decodeNatVec n w b i)
  have hm_lt : m < 2 ^ w := by
    have h1 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by decide) (m + 1)
    have h2 : 2 ^ Nat.clog 2 (m + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  have hpos2w : 0 < 2 ^ w := Nat.two_pow_pos w
  have : NeZero (2 ^ w) := ⟨ne_of_gt hpos2w⟩
  let enc : (Fin n → Fin (2 ^ w)) → List Bool := fun v ↦ encodeNatVec w (fun i ↦ (v i).val)
  have hcomb : ∀ a b : Fin n → Fin (2 ^ w), combine (enc a) (enc b) = enc (a + b) := by
    intro a b
    simp only [combine, enc]
    rw [decodeNatVec_encodeNatVec (fun i ↦ (a i).isLt),
      decodeNatVec_encodeNatVec (fun i ↦ (b i).isLt)]
    refine encodeNatVec_congr fun i ↦ ?_
    simpa [Fin.val_add] using encodeNat_mod w ((a i).val + (b i).val)
  let vals : Fin m → (Fin n → Fin (2 ^ w)) :=
    fun j i ↦ ⟨if i ∈ S j then 1 else 0, by split_ifs <;> omega⟩
  have hinit_eq : (fun u ↦ (frequencyProtocol n m).init u (S u)) = fun u ↦ enc (vals u) :=
    funext fun u ↦ by simp [frequencyProtocol, enc, vals, w]
  obtain ⟨mem₁, hrun₁, hmem₁0, hbw₁⟩ := convergeCastSteps_spec (B := B) hm enc combine vals hcomb
    (fun a ↦ by simp [enc, B])
  have hsum_eq :
      ∑ j : Fin m, vals j = fun i ↦ ⟨freq S i, lt_of_le_of_lt (freq_le_m S i) hm_lt⟩ := by
    funext i; apply Fin.ext
    have hval : ∀ (s : Finset (Fin m)),
        (∑ j ∈ s, vals j i).val = (∑ j ∈ s, (vals j i).val) % 2 ^ w := by
      intro s
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih, Nat.add_mod_mod]
    rw [Finset.sum_apply, hval Finset.univ]
    have hsum_freq : ∑ j : Fin m, (vals j i).val = freq S i := by
      simpa [vals] using sum_ite_mem_eq_freq S i
    rw [hsum_freq, Nat.mod_eq_of_lt (lt_of_le_of_lt (freq_le_m S i) hm_lt)]
  have hmem₁0' : mem₁ ⟨0, hm⟩ = encodeNatVec w (freq S) := by rw [hmem₁0, hsum_eq]
  have hmem₁_len : ∀ u : Fin m, (mem₁ u).length ≤ B :=
    final_length_le_of_withinStrictBandwidth hbw₁ (by rw [hrun₁]; simp)
  obtain ⟨hrun₂, hbw₂⟩ :=
    broadcastTreeSteps_spec hm (encodeNatVec w (freq S)) mem₁ hmem₁0' hmem₁_len
  refine ⟨?_, ?_⟩
  · unfold MPCProtocol.run; simp only [frequencyProtocol]
    rw [show (fun u ↦ encodeNatVec w fun i ↦ if i ∈ S u then 1 else 0) = fun u ↦ enc (vals u) from
      hinit_eq, runSteps_append, hrun₁, PMF.pure_bind, hrun₂]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1; funext u
    exact decodeNatVec_encodeNatVec (fun i ↦ lt_of_le_of_lt (freq_le_m S i) hm_lt)
  · unfold MPCProtocol.WithinStrictBandwidth; simp only [frequencyProtocol]
    rw [show (fun u ↦ encodeNatVec w fun i ↦ if i ∈ S u then 1 else 0) = fun u ↦ enc (vals u) from
      hinit_eq]
    refine withinStrictBandwidth_append hbw₁ fun m' hm' ↦ ?_
    rw [hrun₁, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'; exact hbw₂


/-! ### Semantic API Lemmas for MPC Rounds and Protocols -/

/-- Next-memory coordinate equation for an `MPCRound`. -/
theorem MPCRound.nextMem_apply {M : ℕ} (r : MPCRound M) (mem : Fin M → List Bool)
    (c : (u : Fin M) → r.Coin u) (v : Fin M) :
    r.nextMem mem c v = r.update v (mem v) (c v) (fun u ↦ r.send u (mem u) (c u) v) := rfl

/-- Step distribution equation for an `MPCRound`. -/
theorem MPCRound.step_eq_map {M : ℕ} (r : MPCRound M) (mem : Fin M → List Bool) :
    r.step mem = (pi r.coinDist).map (r.nextMem mem) := rfl

/-- Send projection of a deterministic round `MPCRound.det`. -/
@[simp] theorem MPCRound.det_send {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (u : Fin M) (mem : List Bool) (c : (MPCRound.det send update).Coin u) (v : Fin M) :
    (MPCRound.det send update).send u mem c v = send u mem v := rfl

/-- Update projection of a deterministic round `MPCRound.det`. -/
@[simp] theorem MPCRound.det_update {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (v : Fin M) (mem : List Bool) (c : (MPCRound.det send update).Coin v)
    (inbox : Fin M → List Bool) :
    (MPCRound.det send update).update v mem c inbox = update v mem inbox := rfl

/-- Next-memory formula for a deterministic round `MPCRound.det`. -/
theorem MPCRound.det_nextMem {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (mem : Fin M → List Bool) (c : (u : Fin M) → (MPCRound.det send update).Coin u) :
    (MPCRound.det send update).nextMem mem c =
      fun v ↦ update v (mem v) (fun u ↦ send u (mem u) v) := rfl

/-- Send projection for a round equal to `MPCRound.det send update`. -/
theorem MPCRound.det_send_eq {M : ℕ} {r : MPCRound M}
    {send : (u : Fin M) → List Bool → Fin M → List Bool}
    {update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool}
    (h : r = MPCRound.det send update) (u : Fin M) (mem : List Bool) (c : r.Coin u) (v : Fin M) :
    r.send u mem c v = send u mem v := by
  subst h; rfl

/-- Update projection for a round equal to `MPCRound.det send update`. -/
theorem MPCRound.det_update_eq {M : ℕ} {r : MPCRound M}
    {send : (u : Fin M) → List Bool → Fin M → List Bool}
    {update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool}
    (h : r = MPCRound.det send update) (v : Fin M) (mem : List Bool) (c : r.Coin v)
    (inbox : Fin M → List Bool) :
    r.update v mem c inbox = update v mem inbox := by
  subst h; rfl

/-- Next-memory formula for a round equal to `MPCRound.det send update`. -/
theorem MPCRound.det_nextMem_eq {M : ℕ} {r : MPCRound M}
    {send : (u : Fin M) → List Bool → Fin M → List Bool}
    {update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool}
    (h : r = MPCRound.det send update) (mem : Fin M → List Bool) (c : (u : Fin M) → r.Coin u) :
    r.nextMem mem c = fun v ↦ update v (mem v) (fun u ↦ send u (mem u) v) := by
  subst h; rfl

/-- Single-round `WithinStrictBandwidth` characterization for any deterministic round
`MPCRound.det send update`. -/
theorem withinStrictBandwidth_det {M : ℕ} (B : ℕ)
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool)
    (mem : Fin M → List Bool)
    (hmem : ∀ u, (mem u).length ≤ B)
    (hsend : ∀ u, ∑ v : Fin M, (send u (mem u) v).length ≤ B)
    (hrecv : ∀ v, ∑ u : Fin M, (send u (mem u) v).length ≤ B)
    (hnext : ∀ v, (update v (mem v) (fun u ↦ send u (mem u) v)).length ≤ B) :
    WithinStrictBandwidth B [MPCRound.det send update] mem :=
  ⟨hmem, fun _ _ ↦ ⟨hsend, hrecv, hnext⟩⟩

/-- Every deterministic round constructed via `MPCRound.det` has a `Subsingleton` coin space. -/
theorem MPCRound.det_subsingleton {M : ℕ}
    (send : (u : Fin M) → List Bool → Fin M → List Bool)
    (update : (v : Fin M) → List Bool → (Fin M → List Bool) → List Bool) (u : Fin M) :
    Subsingleton ((MPCRound.det send update).Coin u) :=
  inferInstanceAs (Subsingleton Unit)

/-- Empty-round characterization of `WithinStrictBandwidth`. -/
theorem withinStrictBandwidth_nil_iff {M : ℕ} (B : ℕ) (mem : Fin M → List Bool) :
    WithinStrictBandwidth B [] mem ↔ ∀ u, (mem u).length ≤ B := Iff.rfl

/-- Cons-round characterization of `WithinStrictBandwidth`. -/
theorem withinStrictBandwidth_cons_iff {M : ℕ} (B : ℕ) (r : MPCRound M) (rs : List (MPCRound M))
    (mem : Fin M → List Bool) :
    WithinStrictBandwidth B (r :: rs) mem ↔
      (∀ u, (mem u).length ≤ B) ∧
      ∀ c : (u : Fin M) → r.Coin u, (∀ u, c u ∈ (r.coinDist u).support) →
        (∀ u, ∑ v : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
        (∀ v, ∑ u : Fin M, (r.send u (mem u) (c u) v).length ≤ B) ∧
        WithinStrictBandwidth B rs (r.nextMem mem c) := Iff.rfl

/-- `MPCProtocol.rounds` equals the length of `p.steps`. -/
theorem MPCProtocol.rounds_eq_length {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) : p.rounds = p.steps.length := rfl

/-- `MPCProtocol.run` maps `p.output` over `runSteps p.steps`. -/
theorem MPCProtocol.run_eq_map {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) (inp : ∀ u, In u) :
    p.run inp =
      (runSteps p.steps (fun u ↦ p.init u (inp u))).map (fun mem u ↦ p.output u (mem u)) := rfl

/-- `MPCProtocol.WithinMemory` equals `WithinMemory` on `p.steps` from `p.init`. -/
theorem MPCProtocol.withinMemory_iff {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) (B : ℕ) (inp : ∀ u, In u) :
    p.WithinMemory B inp ↔
      Papers.arxiv_2411_11277.WithinMemory B p.steps (fun u ↦ p.init u (inp u)) := Iff.rfl

/-- `MPCProtocol.WithinStrictBandwidth` equals `WithinStrictBandwidth` on `p.steps` from
`p.init`. -/
theorem MPCProtocol.withinStrictBandwidth_iff {M : ℕ} {In Out : Fin M → Type}
    (p : MPCProtocol M In Out) (B : ℕ) (inp : ∀ u, In u) :
    p.WithinStrictBandwidth B inp ↔
      Papers.arxiv_2411_11277.WithinStrictBandwidth B p.steps (fun u ↦ p.init u (inp u)) :=
  Iff.rfl

end Papers.arxiv_2411_11277

end
