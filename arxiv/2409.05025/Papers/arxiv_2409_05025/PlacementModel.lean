module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05025.SystemModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma

/-!
# Section IV-A (Part 1): SFC Placement Plans, DP States, Feasibility, and Resource Transitions

This module formalizes the state space, action space, feasibility constraints, and shifted
resource transitions of Section IV-A of Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis
Lambadaris, and Wonjae Shin, *Cooperative Learning-Based Framework for VNF Caching and Placement
Optimization over Low Earth Orbit Satellite Networks* (`arXiv:2409.05025v1`), in Lean with
standard axioms.

## Main declarations

- `ActivePlacement`, `PlacementPlan`, `DPState`, `fullCapacityState`: SFC placement plans
  $\mathbf{p} = \{\boldsymbol{\phi}, \mathbf{m}\}$ (with `none` modeling $\mathbf{p} = \emptyset$
  rejection) and bounded lookahead system states $\mathbf{x}$ over $K$ future slots.
- `PlacementFeasibleAt`, `PlacementFeasible`, `LiteralConstraint9`: feasibility constraints
  (delay tolerance, computational capacity, repaired VNF output storage intervals
  $[m_f + d^h_{f,v}, \mathrm{nextReleaseSlot})$, VNF caching, and periodic ISL connectivity
  including return to the requester).
- `execCompUsed`, `outputStorUsed`, `shiftedComp`, `shiftedStor`, `dpNextResources`, `dpNextState`:
  shifted next-slot resource transition (`oldSlot = k + 1` with slot $K$ reset to $(R_v, Z_v)$),
  alongside `LiteralTransitionClauseI` and `LiteralTransitionClauseII`.
- `BoundedActivePlacement`, `BoundedPlacement`, `exists_bounded_of_placementFeasible`: finite
  action space representing every feasible active placement.

## Source correspondence

- Section IV-A, Eqs. (1)–(3): `ActivePlacement`, `PlacementPlan`, `DPState`, `fullCapacityState`.
- Section IV-A, resource transition (i)–(iii): `execCompUsed`, `outputStorUsed`, `shiftedComp`,
  `shiftedStor`, `dpNextResources`, `dpNextState`, `LiteralTransitionClauseI`,
  `LiteralTransitionClauseII`.
- Section IV-A, Constraints (7)–(11): `PlacementFeasibleAt`, `PlacementFeasible`,
  `LiteralConstraint9`.

## Formalization Notes

- Section IV-A (`arXiv:2409.05025v1`, clauses (i)–(ii) of the state transition, lines 440–442):
  clause (i) assigns $\tilde{r}_{v,k}, \tilde{z}_{v,k}$ at unshifted slot index
  $k \in [m_f, m_f + d^h_{f,v} - 1]$ whereas clause (ii) shifts by $-1$ to $m - 1$
  (`LiteralTransitionClauseI`, `LiteralTransitionClauseII` vs `shiftedComp`, `shiftedStor`).
- Section IV-A (`arXiv:2409.05025v1`, Eq. (9), lines 510 and 514):
  even with the line-514 exemption $k \notin [1, \max(1, m_1 - 1)]$, requiring
  $g^h_f \le z_{\phi_k, k}$ for all $k \notin [m_f, m_f + d^h_{f,\phi_k} - 1]$
  (`LiteralConstraint9`) demands output storage of VNF $f$ at slots outside its holding window
  (such as during VNF $f + 1$'s execution or during back-to-back same-satellite chaining).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators

section PlacementsAndStates

/-- Active SFC placement $\mathbf{p} = \{\boldsymbol{\phi}, \mathbf{m}\}$ for SFC `h` in
`spec`, recording the nonempty satellite path `path` and 1-based VNF activation slots
`execSlots`. -/
@[ext]
structure ActivePlacement (spec : LSNSpec) (h : Fin spec.sfcCount) where
  /-- Sequence of satellites $\phi_1, \ldots, \phi_{|\boldsymbol{\phi}|}$ handling the request. -/
  path : List (Fin spec.satCount)
  /-- Every active placement spans at least one time slot. -/
  path_nonempty : path ≠ []
  /-- One-based activation slot $m_f$ for each VNF $f$ of SFC `h`. -/
  execSlots : Fin (spec.chains h).vnfs.length → ℕ
  deriving DecidableEq

/-- Full placement action $\mathbf{p}$, where `none` represents rejection ($\mathbf{p} = \emptyset$)
and `some p` represents an active placement. -/
abbrev PlacementPlan (spec : LSNSpec) (h : Fin spec.sfcCount) : Type :=
  Option (ActivePlacement spec h)

/-- One-based satellite index $\phi_k$ handling the request at slot $k \in \{1, \ldots,
|\boldsymbol{\phi}|\}$ (defaulting to satellite `0` outside $[1, |\boldsymbol{\phi}|]$). -/
@[expose] def ActivePlacement.satAt {spec : LSNSpec} {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (k : ℕ) : Fin spec.satCount :=
  if hk : 1 ≤ k ∧ k ≤ p.path.length then p.path[k - 1]'(by omega)
  else ⟨0, spec.satCount_pos⟩

/-- Unfolding formula for `ActivePlacement.satAt`. -/
lemma ActivePlacement.satAt_def {spec : LSNSpec} {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (k : ℕ) :
    p.satAt k =
      if hk : 1 ≤ k ∧ k ≤ p.path.length then p.path[k - 1]'(by omega)
      else ⟨0, spec.satCount_pos⟩ :=
  rfl

/-- Evaluation of `ActivePlacement.satAt` within $[1, |\boldsymbol{\phi}|]$. -/
@[simp, grind =]
lemma ActivePlacement.satAt_of_mem {spec : LSNSpec} {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ p.path.length) :
    p.satAt k = p.path[k - 1]'(by omega) :=
  dite_eq_left ⟨hk1, hk2⟩

/-- First slot $m_f + d^h_{f, \phi_{m_f}}$ after VNF `f` completes execution. -/
@[expose] def outputStorageStart (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (f : Fin (spec.chains h).vnfs.length) : ℕ :=
  p.execSlots f + (spec.chains h).execTime f (p.satAt (p.execSlots f))

/-- Unfolding formula for `outputStorageStart`. -/
lemma outputStorageStart_def (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (f : Fin (spec.chains h).vnfs.length) :
    outputStorageStart spec p f =
      p.execSlots f + (spec.chains h).execTime f (p.satAt (p.execSlots f)) :=
  rfl

/-- Strict lower bound `p.execSlots f < outputStorageStart spec p f`. -/
lemma execSlots_lt_outputStorageStart (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (f : Fin (spec.chains h).vnfs.length) :
    p.execSlots f < outputStorageStart spec p f := by
  have hpos := (spec.chains h).execTime_pos f (p.satAt (p.execSlots f))
  rw [outputStorageStart_def]; omega

/-- Slot at which VNF `f`'s output is released ($m_{f+1}$ or $|\boldsymbol{\phi}| + 1$). -/
@[expose] def nextReleaseSlot (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (f : Fin (spec.chains h).vnfs.length) : ℕ :=
  if hf : f.val + 1 < (spec.chains h).vnfs.length then p.execSlots ⟨f.val + 1, hf⟩
  else p.path.length + 1

/-- Unfolding formula for `nextReleaseSlot`. -/
lemma nextReleaseSlot_def (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) (f : Fin (spec.chains h).vnfs.length) :
    nextReleaseSlot spec p f =
      if hf : f.val + 1 < (spec.chains h).vnfs.length then p.execSlots ⟨f.val + 1, hf⟩
      else p.path.length + 1 := by rfl

/-- Evaluation of `nextReleaseSlot` for an intermediate VNF `f.val + 1 < l_h`. -/
@[simp, grind =]
lemma nextReleaseSlot_of_lt (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) {f : Fin (spec.chains h).vnfs.length}
    (hf : f.val + 1 < (spec.chains h).vnfs.length) :
    nextReleaseSlot spec p f = p.execSlots ⟨f.val + 1, hf⟩ := by
  rw [nextReleaseSlot_def spec p]
  exact dite_eq_left hf

/-- Evaluation of `nextReleaseSlot` for the final VNF `f.val + 1 = l_h`. -/
@[simp, grind =]
lemma nextReleaseSlot_of_not_lt (spec : LSNSpec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) {f : Fin (spec.chains h).vnfs.length}
    (hf : ¬ f.val + 1 < (spec.chains h).vnfs.length) :
    nextReleaseSlot spec p f = p.path.length + 1 := by
  rw [nextReleaseSlot_def spec p]
  exact dite_eq_right hf

/-- Dynamic programming system state $\mathbf{x} = \{\mathbf{x}_v, h, n\}$ storing bounded
future computational and storage capacities over $K = \max_h D_h$ lookahead slots together with
the optional `(sfc, requester)` pair (`none` when idle). -/
@[ext]
structure DPState (spec : LSNSpec) where
  /-- Available computational resources $r_{v,k} \le R_v$ at lookahead slot $k + 1$. -/
  compAvail : (v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.compCap v + 1)
  /-- Available storage resources $z_{v,k} \le Z_v$ at lookahead slot $k + 1$. -/
  storAvail : (v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.storCap v + 1)
  /-- Incoming request `(h, n)` from the previous slot, or `none` if idle. -/
  request : Option (Fin spec.sfcCount × Fin spec.satCount)
  deriving DecidableEq

/-- Canonical equivalence exposing `DPState spec` as a finite product type. -/
@[expose] def dpStateEquiv (spec : LSNSpec) :
    DPState spec ≃
      ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.compCap v + 1)) ×
        ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.storCap v + 1)) ×
        Option (Fin spec.sfcCount × Fin spec.satCount) where
  toFun x := (x.compAvail, x.storAvail, x.request)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance for `DPState spec` induced by `dpStateEquiv`. -/
instance (spec : LSNSpec) : Fintype (DPState spec) :=
  Fintype.ofEquiv _ (dpStateEquiv spec).symm

/-- Natural-number computational capacity $r_{v, k+1}$. -/
@[expose] def DPState.comp {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : ℕ := (x.compAvail v k).val

/-- Natural-number storage capacity $z_{v, k+1}$. -/
@[expose] def DPState.stor {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : ℕ := (x.storAvail v k).val

/-- Unfolding formula for `DPState.comp`. -/
lemma DPState.comp_def {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : x.comp v k = (x.compAvail v k).val := by rfl

/-- Unfolding formula for `DPState.stor`. -/
lemma DPState.stor_def {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : x.stor v k = (x.storAvail v k).val := by rfl

/-- Available computational resources never exceed $R_v$. -/
lemma DPState.comp_le_compCap {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : x.comp v k ≤ spec.compCap v :=
  Nat.lt_succ_iff.mp (x.compAvail v k).isLt

/-- Available storage resources never exceed $Z_v$. -/
lemma DPState.stor_le_storCap {spec : LSNSpec} (x : DPState spec) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : x.stor v k ≤ spec.storCap v :=
  Nat.lt_succ_iff.mp (x.storAvail v k).isLt

/-- Full-capacity initial DP state with capacities $(R_v, Z_v)$ and incoming request `req`. -/
@[expose] def fullCapacityState (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) : DPState spec where
  compAvail v _ := Fin.last (spec.compCap v)
  storAvail v _ := Fin.last (spec.storCap v)
  request := req

/-- In `fullCapacityState`, every satellite has computational capacity $R_v$. -/
@[simp, grind =]
lemma fullCapacityState_comp (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : (fullCapacityState spec req).comp v k = spec.compCap v := by rfl

/-- In `fullCapacityState`, every satellite has storage capacity $Z_v$. -/
@[simp, grind =]
lemma fullCapacityState_stor (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) (v : Fin spec.satCount)
    (k : Fin spec.maxDelayTol) : (fullCapacityState spec req).stor v k = spec.storCap v := by rfl

/-- In `fullCapacityState`, the request field equals `req`. -/
@[simp, grind =]
lemma fullCapacityState_request (spec : LSNSpec)
    (req : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    (fullCapacityState spec req).request = req := by rfl

/-- `DPState spec` is inhabited by `fullCapacityState spec none`. -/
instance (spec : LSNSpec) : Nonempty (DPState spec) := ⟨fullCapacityState spec none⟩

end PlacementsAndStates

section FeasibilityConstraints

/-- Feasibility of active placement `p` on state `x` starting at global time slot `startSlot`:
enforces requester match at slot 1, end-to-end delay tolerance, sequential VNF execution windows
within $[1, |\boldsymbol{\phi}|]$, execution window contiguity, non-overlap between VNF execution
and cross-satellite forwarding slots, computational availability, repaired output storage
availability on $[m_f + d^h_{f,v}, \mathrm{nextReleaseSlot})$, VNF caching, and active ISL
connectivity (including return to the requester when $\phi_{|\boldsymbol{\phi}|} \ne n$). -/
@[expose] def PlacementFeasibleAt (spec : LSNSpec) (startSlot : ℕ) (x : DPState spec)
    {h : Fin spec.sfcCount} (p : ActivePlacement spec h) : Prop :=
  ∃ n : Fin spec.satCount,
    x.request = some (h, n) ∧
    p.satAt 1 = n ∧
    p.path.length ≤ (spec.chains h).delayTol ∧
    (∀ f : Fin (spec.chains h).vnfs.length,
      1 ≤ p.execSlots f ∧ outputStorageStart spec p f ≤ p.path.length + 1) ∧
    (∀ f : Fin (spec.chains h).vnfs.length,
      ∀ hf : f.val + 1 < (spec.chains h).vnfs.length,
        outputStorageStart spec p f ≤ p.execSlots ⟨f.val + 1, hf⟩) ∧
    (p.satAt p.path.length ≠ n →
      outputStorageStart spec p ⟨(spec.chains h).vnfs.length - 1,
        Nat.sub_lt (spec.chains h).length_pos Nat.zero_lt_one⟩ ≤ p.path.length) ∧
    (∀ f : Fin (spec.chains h).vnfs.length, ∀ k : ℕ,
      p.execSlots f ≤ k → k < outputStorageStart spec p f →
        p.satAt k = p.satAt (p.execSlots f)) ∧
    (∀ f : Fin (spec.chains h).vnfs.length, ∀ k : ℕ,
      p.execSlots f ≤ k → k < outputStorageStart spec p f → k < p.path.length →
        p.satAt k = p.satAt (k + 1)) ∧
    (∀ f : Fin (spec.chains h).vnfs.length, ∀ k : ℕ,
      1 ≤ k → k ≤ p.path.length → ∀ hkK : k - 1 < spec.maxDelayTol,
      p.execSlots f ≤ k → k < outputStorageStart spec p f →
        (spec.chains h).compReq f ≤ x.comp (p.satAt k) ⟨k - 1, hkK⟩) ∧
    (∀ f : Fin (spec.chains h).vnfs.length, ∀ k : ℕ,
      1 ≤ k → k ≤ p.path.length → ∀ hkK : k - 1 < spec.maxDelayTol,
      outputStorageStart spec p f ≤ k → k < nextReleaseSlot spec p f →
        (spec.chains h).storReq f ≤ x.stor (p.satAt k) ⟨k - 1, hkK⟩) ∧
    (∀ f : Fin (spec.chains h).vnfs.length,
      (spec.chains h).vnfs[f] ∈ spec.cached (p.satAt (p.execSlots f))) ∧
    (∀ k : ℕ, 1 ≤ k → k < p.path.length → p.satAt k ≠ p.satAt (k + 1) →
      (spec.graph.links (p.satAt k) (p.satAt (k + 1))).active (startSlot + k - 1) = true) ∧
    (p.satAt p.path.length ≠ n →
      (spec.graph.links (p.satAt p.path.length) n).active
        (startSlot + p.path.length - 1) = true)

/-- Feasibility at relative starting slot `1` (the DP single-stage convention). -/
@[expose] def PlacementFeasible (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) : Prop :=
  PlacementFeasibleAt spec 1 x p

/-- Unfolding formula for `PlacementFeasible`. -/
lemma placementFeasible_def (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) :
    PlacementFeasible spec x p = PlacementFeasibleAt spec 1 x p := by rfl

/-- Characterization of `PlacementFeasible`. -/
@[simp, grind =]
lemma placementFeasible_iff (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) :
    PlacementFeasible spec x p ↔ PlacementFeasibleAt spec 1 x p := by rfl

/-- Cross-satellite handoff invariant: if consecutive VNFs execute on different satellites, the
earlier VNF's output-holding window is nonempty (`outputStorageStart < nextReleaseSlot`) and
requires `storReq f` on the executing satellite at slot `outputStorageStart spec p f`. -/
theorem outputStorageStart_lt_nextReleaseSlot_of_ne {spec : LSNSpec} {startSlot : ℕ}
    {x : DPState spec} {h : Fin spec.sfcCount} {p : ActivePlacement spec h}
    (hfeas : PlacementFeasibleAt spec startSlot x p)
    {f : Fin (spec.chains h).vnfs.length} (hf : f.val + 1 < (spec.chains h).vnfs.length)
    (hne : p.satAt (p.execSlots f) ≠ p.satAt (p.execSlots ⟨f.val + 1, hf⟩)) :
    outputStorageStart spec p f < nextReleaseSlot spec p f ∧
      ∃ hkK : outputStorageStart spec p f - 1 < spec.maxDelayTol,
        (spec.chains h).storReq f ≤
          x.stor (p.satAt (p.execSlots f)) ⟨outputStorageStart spec p f - 1, hkK⟩ := by
  rcases hfeas with ⟨n, _, _, hdelay, hbounds, hseq, _, hcontig, hnoov, _, hstor, _, _, _⟩
  let f' : Fin (spec.chains h).vnfs.length := ⟨f.val + 1, hf⟩
  have hf_lt : p.execSlots f < outputStorageStart spec p f :=
    execSlots_lt_outputStorageStart spec p f
  have hf'_lt : p.execSlots f' < outputStorageStart spec p f' :=
    execSlots_lt_outputStorageStart spec p f'
  have h1 : 1 ≤ p.execSlots f := (hbounds f).1
  have h2 : outputStorageStart spec p f' ≤ p.path.length + 1 := (hbounds f').2
  have hseq_f : outputStorageStart spec p f ≤ p.execSlots f' := hseq f hf
  have hst_le_len : outputStorageStart spec p f ≤ p.path.length := by omega
  have hprev_eq : p.satAt (outputStorageStart spec p f - 1) = p.satAt (p.execSlots f) :=
    hcontig f (outputStorageStart spec p f - 1) (by omega) (by omega)
  have hfwd_eq : p.satAt (outputStorageStart spec p f - 1) =
      p.satAt (outputStorageStart spec p f) := by
    have h := hnoov f (outputStorageStart spec p f - 1) (by omega) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hsat_st : p.satAt (outputStorageStart spec p f) = p.satAt (p.execSlots f) :=
    hfwd_eq.symm.trans hprev_eq
  have hne_slot : outputStorageStart spec p f ≠ p.execSlots f' := by
    intro heq
    apply hne
    rw [← hsat_st, heq]
  have hlt_next : outputStorageStart spec p f < nextReleaseSlot spec p f := by
    rw [nextReleaseSlot_of_lt spec p hf]
    exact lt_of_le_of_ne hseq_f hne_slot
  have hkK : outputStorageStart spec p f - 1 < spec.maxDelayTol := by
    have hK := spec.delayTol_le_maxDelayTol h
    omega
  refine ⟨hlt_next, hkK, ?_⟩
  have hreq := hstor f (outputStorageStart spec p f) (by omega) hst_le_len hkK le_rfl hlt_next
  rwa [hsat_st] at hreq

/-- Cross-satellite handoff requires sufficient storage on the executing satellite: if consecutive
VNFs execute on different satellites and `spec.storCap (p.satAt (p.execSlots f)) < storReq f`,
the placement is infeasible. -/
theorem not_placementFeasible_crossSat_of_storCap_lt {spec : LSNSpec} {startSlot : ℕ}
    {x : DPState spec} {h : Fin spec.sfcCount} {p : ActivePlacement spec h}
    {f : Fin (spec.chains h).vnfs.length} (hf : f.val + 1 < (spec.chains h).vnfs.length)
    (hne : p.satAt (p.execSlots f) ≠ p.satAt (p.execSlots ⟨f.val + 1, hf⟩))
    (hcap : spec.storCap (p.satAt (p.execSlots f)) < (spec.chains h).storReq f) :
    ¬ PlacementFeasibleAt spec startSlot x p := by
  intro hfeas
  obtain ⟨_, hkK, hreq⟩ := outputStorageStart_lt_nextReleaseSlot_of_ne hfeas hf hne
  have hle := x.stor_le_storCap (p.satAt (p.execSlots f)) ⟨outputStorageStart spec p f - 1, hkK⟩
  omega

/-- Complementary-window storage constraint demanding $g^h_f \le z_{\phi_k, k}$ for every
slot $k \notin [1, \max(1, m_1 - 1)] \cup [m_f, m_f + d^h_{f,\phi_k} - 1]$ and every VNF $f$. -/
@[expose] def LiteralConstraint9 (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) : Prop :=
  ∀ (f : Fin (spec.chains h).vnfs.length) (k : ℕ),
    1 ≤ k → k ≤ p.path.length → ∀ hkK : k - 1 < spec.maxDelayTol,
    ¬ (1 ≤ k ∧ k ≤ max 1 (p.execSlots ⟨0, (spec.chains h).length_pos⟩ - 1)) →
    ¬ (p.execSlots f ≤ k ∧ k < p.execSlots f + (spec.chains h).execTime f (p.satAt k)) →
      (spec.chains h).storReq f ≤ x.stor (p.satAt k) ⟨k - 1, hkK⟩

/-- Unfolding formula for `LiteralConstraint9`. -/
lemma literalConstraint9_def (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : ActivePlacement spec h) :
    LiteralConstraint9 spec x p =
      (∀ (f : Fin (spec.chains h).vnfs.length) (k : ℕ),
        1 ≤ k → k ≤ p.path.length → ∀ hkK : k - 1 < spec.maxDelayTol,
        ¬ (1 ≤ k ∧ k ≤ max 1 (p.execSlots ⟨0, (spec.chains h).length_pos⟩ - 1)) →
        ¬ (p.execSlots f ≤ k ∧ k < p.execSlots f + (spec.chains h).execTime f (p.satAt k)) →
          (spec.chains h).storReq f ≤ x.stor (p.satAt k) ⟨k - 1, hkK⟩) := by rfl

end FeasibilityConstraints

section TransitionsAndBoundedActions

/-- Total computational demand reserved on satellite `v` at 1-based slot `slot1` by `p`. -/
@[expose] def execCompUsed (spec : LSNSpec) {h : Fin spec.sfcCount} (p : ActivePlacement spec h)
    (v : Fin spec.satCount) (slot1 : ℕ) : ℕ :=
  ∑ f : Fin (spec.chains h).vnfs.length,
    if p.satAt slot1 = v ∧ p.execSlots f ≤ slot1 ∧ slot1 < outputStorageStart spec p f then
      (spec.chains h).compReq f
    else 0

/-- Unfolding formula for `execCompUsed`. -/
lemma execCompUsed_def (spec : LSNSpec) {h : Fin spec.sfcCount} (p : ActivePlacement spec h)
    (v : Fin spec.satCount) (slot1 : ℕ) :
    execCompUsed spec p v slot1 =
      ∑ f : Fin (spec.chains h).vnfs.length,
        if p.satAt slot1 = v ∧ p.execSlots f ≤ slot1 ∧ slot1 < outputStorageStart spec p f then
          (spec.chains h).compReq f
        else 0 := by rfl

/-- Total storage demand reserved on satellite `v` at 1-based slot `slot1` by `p`. -/
@[expose] def outputStorUsed (spec : LSNSpec) {h : Fin spec.sfcCount} (p : ActivePlacement spec h)
    (v : Fin spec.satCount) (slot1 : ℕ) : ℕ :=
  ∑ f : Fin (spec.chains h).vnfs.length,
    if p.satAt slot1 = v ∧ outputStorageStart spec p f ≤ slot1 ∧
        slot1 < nextReleaseSlot spec p f then
      (spec.chains h).storReq f
    else 0

/-- Unfolding formula for `outputStorUsed`. -/
lemma outputStorUsed_def (spec : LSNSpec) {h : Fin spec.sfcCount} (p : ActivePlacement spec h)
    (v : Fin spec.satCount) (slot1 : ℕ) :
    outputStorUsed spec p v slot1 =
      ∑ f : Fin (spec.chains h).vnfs.length,
        if p.satAt slot1 = v ∧ outputStorageStart spec p f ≤ slot1 ∧
            slot1 < nextReleaseSlot spec p f then
          (spec.chains h).storReq f
        else 0 := by rfl

/-- Shifted next-slot available computational resources $\tilde{r}_{v, k+1}$ for lookahead index
`k : Fin spec.maxDelayTol`, reading from `oldSlot = k + 1` (1-based `k + 2`) and resetting slot
$K$ to $R_v$. -/
@[expose] def shiftedComp (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) : ℕ :=
  if hk : k.val + 1 < spec.maxDelayTol then
    let oldComp := x.comp v ⟨k.val + 1, hk⟩
    match p with
    | none => oldComp
    | some act =>
      if k.val + 2 ≤ act.path.length then oldComp - execCompUsed spec act v (k.val + 2)
      else oldComp
  else spec.compCap v

/-- Unfolding formula for `shiftedComp`. -/
lemma shiftedComp_def (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedComp spec x p v k =
      if hk : k.val + 1 < spec.maxDelayTol then
        let oldComp := x.comp v ⟨k.val + 1, hk⟩
        match p with
        | none => oldComp
        | some act =>
          if k.val + 2 ≤ act.path.length then oldComp - execCompUsed spec act v (k.val + 2)
          else oldComp
      else spec.compCap v := rfl

/-- Shifted next-slot available storage resources $\tilde{z}_{v, k+1}$ for lookahead index
`k : Fin spec.maxDelayTol`, reading from `oldSlot = k + 1` (1-based `k + 2`) and resetting slot
$K$ to $Z_v$. -/
@[expose] def shiftedStor (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) : ℕ :=
  if hk : k.val + 1 < spec.maxDelayTol then
    let oldStor := x.stor v ⟨k.val + 1, hk⟩
    match p with
    | none => oldStor
    | some act =>
      if k.val + 2 ≤ act.path.length then oldStor - outputStorUsed spec act v (k.val + 2)
      else oldStor
  else spec.storCap v

/-- Unfolding formula for `shiftedStor`. -/
lemma shiftedStor_def (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedStor spec x p v k =
      if hk : k.val + 1 < spec.maxDelayTol then
        let oldStor := x.stor v ⟨k.val + 1, hk⟩
        match p with
        | none => oldStor
        | some act =>
          if k.val + 2 ≤ act.path.length then oldStor - outputStorUsed spec act v (k.val + 2)
          else oldStor
      else spec.storCap v := rfl

/-- Evaluation of `shiftedComp` on `none`. -/
@[simp, grind =]
lemma shiftedComp_none (spec : LSNSpec) (x : DPState spec) (h : Fin spec.sfcCount)
    (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedComp spec x (none : PlacementPlan spec h) v k =
      if hk : k.val + 1 < spec.maxDelayTol then x.comp v ⟨k.val + 1, hk⟩
      else spec.compCap v := by rfl

/-- Evaluation of `shiftedComp` on `some act`. -/
@[simp, grind =]
lemma shiftedComp_some (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (act : ActivePlacement spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedComp spec x (some act) v k =
      if hk : k.val + 1 < spec.maxDelayTol then
        if k.val + 2 ≤ act.path.length then
          x.comp v ⟨k.val + 1, hk⟩ - execCompUsed spec act v (k.val + 2)
        else x.comp v ⟨k.val + 1, hk⟩
      else spec.compCap v := by rfl

/-- Evaluation of `shiftedStor` on `none`. -/
@[simp, grind =]
lemma shiftedStor_none (spec : LSNSpec) (x : DPState spec) (h : Fin spec.sfcCount)
    (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedStor spec x (none : PlacementPlan spec h) v k =
      if hk : k.val + 1 < spec.maxDelayTol then x.stor v ⟨k.val + 1, hk⟩
      else spec.storCap v := by rfl

/-- Evaluation of `shiftedStor` on `some act`. -/
@[simp, grind =]
lemma shiftedStor_some (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (act : ActivePlacement spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedStor spec x (some act) v k =
      if hk : k.val + 1 < spec.maxDelayTol then
        if k.val + 2 ≤ act.path.length then
          x.stor v ⟨k.val + 1, hk⟩ - outputStorUsed spec act v (k.val + 2)
        else x.stor v ⟨k.val + 1, hk⟩
      else spec.storCap v := by rfl

/-- `shiftedComp` never exceeds `spec.compCap v`. -/
lemma shiftedComp_le_compCap (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedComp spec x p v k ≤ spec.compCap v := by
  dsimp only [shiftedComp]
  split_ifs with hk
  · cases p with
    | none => exact x.comp_le_compCap v ⟨k.val + 1, hk⟩
    | some act =>
      dsimp only
      split_ifs
      · exact Nat.sub_le _ _ |>.trans (x.comp_le_compCap v ⟨k.val + 1, hk⟩)
      · exact x.comp_le_compCap v ⟨k.val + 1, hk⟩
  · exact le_rfl

/-- `shiftedStor` never exceeds `spec.storCap v`. -/
lemma shiftedStor_le_storCap (spec : LSNSpec) (x : DPState spec) {h : Fin spec.sfcCount}
    (p : PlacementPlan spec h) (v : Fin spec.satCount) (k : Fin spec.maxDelayTol) :
    shiftedStor spec x p v k ≤ spec.storCap v := by
  dsimp only [shiftedStor]
  split_ifs with hk
  · cases p with
    | none => exact x.stor_le_storCap v ⟨k.val + 1, hk⟩
    | some act =>
      dsimp only
      split_ifs
      · exact Nat.sub_le _ _ |>.trans (x.stor_le_storCap v ⟨k.val + 1, hk⟩)
      · exact x.stor_le_storCap v ⟨k.val + 1, hk⟩
  · exact le_rfl

/-- Unshifted execution-window resource transition assigning
$\tilde{r}_{v, k} = r_{v, k+1} - q^h_f$ and $\tilde{z}_{v, k} = z_{v, k+1}$ at slot index
$k \in [m_f, m_f + d^h_{f,v} - 1]$. -/
@[expose] def LiteralTransitionClauseI (spec : LSNSpec) (x nextX : DPState spec)
    {h : Fin spec.sfcCount} (p : ActivePlacement spec h) : Prop :=
  ∀ (f : Fin (spec.chains h).vnfs.length) (k : Fin spec.maxDelayTol)
    (hk : k.val + 1 < spec.maxDelayTol),
    p.execSlots f ≤ k.val + 1 →
    k.val + 1 ≤ p.execSlots f + (spec.chains h).execTime f (p.satAt (p.execSlots f)) - 1 →
      nextX.comp (p.satAt (p.execSlots f)) k =
        x.comp (p.satAt (p.execSlots f)) ⟨k.val + 1, hk⟩ - (spec.chains h).compReq f ∧
      nextX.stor (p.satAt (p.execSlots f)) k =
        x.stor (p.satAt (p.execSlots f)) ⟨k.val + 1, hk⟩

/-- Shifted inter-VNF storage resource transition assigning $\tilde{r}_{v, m-1} = r_{v, m}$ and
$\tilde{z}_{v, m-1} = z_{v, m} - g^h_f$ for slots $m \notin \mathbf{m}$ with $m_f < m < m_{f+1}$
or $m > m_{l_h}$. -/
@[expose] def LiteralTransitionClauseII (spec : LSNSpec) (x nextX : DPState spec)
    {h : Fin spec.sfcCount} (p : ActivePlacement spec h) : Prop :=
  ∀ (m : Fin spec.maxDelayTol) (hm : 0 < m.val) (hm_len : m.val + 1 ≤ p.path.length)
    (f : Fin (spec.chains h).vnfs.length),
    (∀ f', p.execSlots f' ≠ m.val + 1) →
    ((∃ hf : f.val + 1 < (spec.chains h).vnfs.length,
        p.execSlots f < m.val + 1 ∧ m.val + 1 < p.execSlots ⟨f.val + 1, hf⟩) ∨
      (f.val + 1 = (spec.chains h).vnfs.length ∧ p.execSlots f < m.val + 1)) →
      nextX.comp (p.satAt (m.val + 1)) ⟨m.val - 1, by omega⟩ =
        x.comp (p.satAt (m.val + 1)) m ∧
      nextX.stor (p.satAt (m.val + 1)) ⟨m.val - 1, by omega⟩ =
        x.stor (p.satAt (m.val + 1)) m - (spec.chains h).storReq f

/-- Finite active placement descriptor bounded by $K = \max_h D_h$. -/
@[ext]
structure BoundedActivePlacement (spec : LSNSpec) where
  /-- SFC index $h \in \mathrm{Fin}\,H$. -/
  sfc : Fin spec.sfcCount
  /-- Delay minus $1$, encoding path length $|\boldsymbol{\phi}| = \mathrm{delaySub} + 1 \le K$. -/
  delaySub : Fin spec.maxDelayTol
  /-- Satellite path $\phi_1, \ldots, \phi_{|\boldsymbol{\phi}|}$. -/
  path : Fin (delaySub.val + 1) → Fin spec.satCount
  /-- Bounded VNF activation slots $m_f \in \{0, \ldots, K\}$. -/
  execSlot : Fin (spec.chains sfc).vnfs.length → Fin (spec.maxDelayTol + 1)
  deriving DecidableEq

/-- Equivalence decomposing `BoundedActivePlacement spec` into nested finite sigma/product types. -/
def boundedActivePlacementEquiv (spec : LSNSpec) :
    BoundedActivePlacement spec ≃
      (h : Fin spec.sfcCount) × (d : Fin spec.maxDelayTol) ×
        ((Fin (d.val + 1) → Fin spec.satCount) ×
          (Fin (spec.chains h).vnfs.length → Fin (spec.maxDelayTol + 1))) where
  toFun b := ⟨b.sfc, b.delaySub, (b.path, b.execSlot)⟩
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance for `BoundedActivePlacement spec` induced by
`boundedActivePlacementEquiv`. -/
instance (spec : LSNSpec) : Fintype (BoundedActivePlacement spec) :=
  Fintype.ofEquiv _ (boundedActivePlacementEquiv spec).symm

/-- Finite DP action space (`none` for idle/rejection $\mathbf{p} = \emptyset$, and `some b` for a
bounded active placement). -/
abbrev BoundedPlacement (spec : LSNSpec) : Type :=
  Option (BoundedActivePlacement spec)

/-- `BoundedPlacement spec` is inhabited by `none` (rejection). -/
instance (spec : LSNSpec) : Nonempty (BoundedPlacement spec) := ⟨none⟩

/-- Convert a `BoundedActivePlacement spec` into an `ActivePlacement spec b.sfc`. -/
@[expose] def BoundedActivePlacement.toActivePlacement {spec : LSNSpec}
    (b : BoundedActivePlacement spec) : ActivePlacement spec b.sfc where
  path := List.ofFn b.path
  path_nonempty := by
    intro hnil
    have hlen := congr_arg List.length hnil
    simp at hlen
  execSlots f := (b.execSlot f).val

/-- Path list of `b.toActivePlacement` equals `List.ofFn b.path`. -/
@[simp, grind =]
lemma BoundedActivePlacement.toActivePlacement_path {spec : LSNSpec}
    (b : BoundedActivePlacement spec) :
    b.toActivePlacement.path = List.ofFn b.path := by rfl

/-- Length of `b.toActivePlacement.path` equals `b.delaySub.val + 1`. -/
@[grind =]
lemma BoundedActivePlacement.toActivePlacement_path_length {spec : LSNSpec}
    (b : BoundedActivePlacement spec) :
    b.toActivePlacement.path.length = b.delaySub.val + 1 := by
  rw [b.toActivePlacement_path]
  simp

/-- Activation slot of `b.toActivePlacement` equals `(b.execSlot f).val`. -/
@[simp, grind =]
lemma BoundedActivePlacement.toActivePlacement_execSlots {spec : LSNSpec}
    (b : BoundedActivePlacement spec) (f : Fin (spec.chains b.sfc).vnfs.length) :
    b.toActivePlacement.execSlots f = (b.execSlot f).val := by rfl

/-- Completeness of `BoundedPlacement`: every feasible `ActivePlacement spec h` is realized by a
`BoundedActivePlacement spec` with matching `sfc = h`. -/
theorem exists_bounded_of_placementFeasible (spec : LSNSpec) (startSlot : ℕ) (x : DPState spec)
    {h : Fin spec.sfcCount} (p : ActivePlacement spec h)
    (hfeas : PlacementFeasibleAt spec startSlot x p) :
    ∃ (d : Fin spec.maxDelayTol) (path : Fin (d.val + 1) → Fin spec.satCount)
      (exec : Fin (spec.chains h).vnfs.length → Fin (spec.maxDelayTol + 1)),
      (⟨h, d, path, exec⟩ : BoundedActivePlacement spec).toActivePlacement = p := by
  rcases hfeas with ⟨n, _, _, hdelay, hexec_bounds, _⟩
  have hlen_pos : 0 < p.path.length := List.length_pos_of_ne_nil p.path_nonempty
  have hlen_le_K : p.path.length ≤ spec.maxDelayTol :=
    le_trans hdelay (spec.delayTol_le_maxDelayTol h)
  let d : Fin spec.maxDelayTol := ⟨p.path.length - 1, by omega⟩
  have hd : d.val + 1 = p.path.length := by simp [d]; omega
  let path : Fin (d.val + 1) → Fin spec.satCount := fun i ↦ p.path[i.val]'(by omega)
  have hexec_lt : ∀ f : Fin (spec.chains h).vnfs.length,
      p.execSlots f < spec.maxDelayTol + 1 := fun f ↦ by
    have hpos := (spec.chains h).execTime_pos f (p.satAt (p.execSlots f))
    have hbound := (hexec_bounds f).2
    rw [outputStorageStart_def] at hbound
    omega
  let exec : Fin (spec.chains h).vnfs.length → Fin (spec.maxDelayTol + 1) :=
    fun f ↦ ⟨p.execSlots f, hexec_lt f⟩
  refine ⟨d, path, exec, ?_⟩
  ext1
  · refine List.ext_getElem (by simp [BoundedActivePlacement.toActivePlacement, hd])
      fun i hi1 hi2 ↦ ?_
    simp only [BoundedActivePlacement.toActivePlacement, List.getElem_ofFn]
    rfl
  · funext f; rfl

/-- Transitioned `(compAvail, storAvail)` resource arrays produced by executing DP action `a` from
state `x` (applying `shiftedComp`/`shiftedStor` on feasible active placements and pure time-shift
on `none` or infeasible actions). -/
@[expose] noncomputable def dpNextResources (spec : LSNSpec) (x : DPState spec)
    (a : BoundedPlacement spec) :
    ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.compCap v + 1)) ×
      ((v : Fin spec.satCount) → Fin spec.maxDelayTol → Fin (spec.storCap v + 1)) := by
  classical
  exact match a with
  | none =>
    (fun v k ↦ ⟨shiftedComp spec x (none : PlacementPlan spec ⟨0, spec.sfcCount_pos⟩) v k,
        Nat.lt_succ_of_le (shiftedComp_le_compCap spec x _ v k)⟩,
      fun v k ↦ ⟨shiftedStor spec x (none : PlacementPlan spec ⟨0, spec.sfcCount_pos⟩) v k,
        Nat.lt_succ_of_le (shiftedStor_le_storCap spec x _ v k)⟩)
  | some b =>
    if PlacementFeasible spec x b.toActivePlacement then
      (fun v k ↦ ⟨shiftedComp spec x (some b.toActivePlacement) v k,
          Nat.lt_succ_of_le (shiftedComp_le_compCap spec x _ v k)⟩,
        fun v k ↦ ⟨shiftedStor spec x (some b.toActivePlacement) v k,
          Nat.lt_succ_of_le (shiftedStor_le_storCap spec x _ v k)⟩)
    else
      (fun v k ↦ ⟨shiftedComp spec x (none : PlacementPlan spec b.sfc) v k,
          Nat.lt_succ_of_le (shiftedComp_le_compCap spec x _ v k)⟩,
        fun v k ↦ ⟨shiftedStor spec x (none : PlacementPlan spec b.sfc) v k,
          Nat.lt_succ_of_le (shiftedStor_le_storCap spec x _ v k)⟩)

/-- Next DP state obtained from `(x, a)` together with newly arrived request `nextReq`. -/
@[expose] noncomputable def dpNextState (spec : LSNSpec) (x : DPState spec)
    (a : BoundedPlacement spec) (nextReq : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    DPState spec where
  compAvail := (dpNextResources spec x a).1
  storAvail := (dpNextResources spec x a).2
  request := nextReq

/-- The `compAvail` component of `dpNextState` equals `(dpNextResources spec x a).1`. -/
@[simp, grind =]
lemma dpNextState_compAvail (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    (nextReq : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    (dpNextState spec x a nextReq).compAvail = (dpNextResources spec x a).1 := by rfl

/-- The `storAvail` component of `dpNextState` equals `(dpNextResources spec x a).2`. -/
@[simp, grind =]
lemma dpNextState_storAvail (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    (nextReq : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    (dpNextState spec x a nextReq).storAvail = (dpNextResources spec x a).2 := by rfl

/-- The `request` component of `dpNextState` equals `nextReq`. -/
@[simp, grind =]
lemma dpNextState_request (spec : LSNSpec) (x : DPState spec) (a : BoundedPlacement spec)
    (nextReq : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    (dpNextState spec x a nextReq).request = nextReq := by rfl

/-- For any infeasible active action `some b`, `dpNextResources spec x (some b)` coincides with
`dpNextResources spec x none`. -/
lemma dpNextResources_some_of_not_feasible (spec : LSNSpec) (x : DPState spec)
    (b : BoundedActivePlacement spec) (hnot : ¬ PlacementFeasible spec x b.toActivePlacement) :
    dpNextResources spec x (some b) = dpNextResources spec x none := by
  dsimp only [dpNextResources]
  have _ := x.request
  have _ := b.sfc
  have _ := spec.sfcCount_pos
  rw [ite_eq_right hnot]
  ext v k <;> rfl

/-- For any infeasible active action `some b`, `dpNextState spec x (some b) nextReq` coincides
with `dpNextState spec x none nextReq`. -/
lemma dpNextState_some_of_not_feasible (spec : LSNSpec) (x : DPState spec)
    (b : BoundedActivePlacement spec) (hnot : ¬ PlacementFeasible spec x b.toActivePlacement)
    (nextReq : Option (Fin spec.sfcCount × Fin spec.satCount)) :
    dpNextState spec x (some b) nextReq = dpNextState spec x none nextReq := by
  ext <;> simp [dpNextState, dpNextResources_some_of_not_feasible spec x b hnot]

end TransitionsAndBoundedActions

end Papers.arxiv_2409_05025
