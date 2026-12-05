module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Radvand, Alireza Talebpour, Homa
   Khosravian, "A Quantum Optimization Algorithm for Optimal Electric Vehicle Charging Station
   Placement for Intercity Trips", arXiv:2410.16231 (v3), https://arxiv.org/abs/2410.16231.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.Grover
public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2410_16231.Defs
public import Papers.arxiv_2410_16231.OracleCircuit
public import Papers.arxiv_2410_16231.QuantumGates
public import Papers.arxiv_2410_16231.StationCounting

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CSLP Grover Iteration Circuit, Diffuser Equivalence, and Algorithm 3

Formalizes the gate-level diffuser equivalence, the full CSLP Grover iteration circuit
(Section 6.2, `fig:NewGrover`, `main.tex` lines 419–439), the boundary-subspace leakage analysis
for `fig:NewGrover`, and Algorithm 2 (`alg:CSLPAlg`, `main.tex` lines 442–463, with `\lambda = 8/7`)
together with the Section 1 (`main.tex` line 85) asymptotic runtime bound of Tina Radvand,
Alireza Talebpour, and Homa Khosravian, *"A Quantum Optimization Algorithm for Optimal Electric
Vehicle Charging Station Placement for Intercity Trips"* (`arXiv:2410.16231v3`), under standard
Lean axioms.

## Main declarations

- **Diffuser gate circuit equivalence**:
  `diffuserCircuitUnitary_eq_neg_groverDiffuser`, `bornProb_diffuserCircuitUnitary_eq`.
- **Full CSLP Grover iteration circuit (Section 6.2, `fig:NewGrover`)**: `CSLPGroverWire`,
  `card_cslpGroverWire`, `validSplitEquiv`, `qpeSplitEquiv`, `cmpSplitEquiv`, `nodeSplitEquiv`,
  `cslpCcnottPerm`, `cslpCcnottUnitary`, `cslpGroverOracleUnitary`, `cslpGroverIterateUnitary`,
  `cslpMarkedPredicate`, `cslpEmbeddedState`, `cslpGroverOracleUnitary_embeddedState`,
  `cslpGroverIterateUnitary_embeddedState`, `cslpGroverIterateUnitary_pow_embeddedState`,
  `cslpGroverIterateUnitary_pow_marked_prob`.
- **Boundary-subspace leakage analysis (`fig:NewGrover`)**: `extNodeFinEquiv`,
  `extBoundaryWire`, `groverDiffuser_fullWire_boundary_leakage`,
  `liftSubRegUnitary_nodeDiffuser_boundary_invariant`,
  `cslpGroverIterateUnitary_boundary_invariant`.
- **Algorithm 2 and asymptotic runtime**: `cslpRuntimeBudget`, `cslpAlgLambda`,
  `cslpAlgLambda_mem_bbht_interval`, `cslpAlgLambda_gt_four_thirds`, `CSLPAlgLoop`,
  `cslpAlgInitLoop`, `cslpAlgStep`, `cslpAlgStep_threshold_le`, `cslpAlgStep_threshold_lt`,
  `cslpAlgStep_feasible`, `cslpAlgRunSteps`, `sqrt_two_pow_not_bigO_one_point_four`,
  `cslpRuntimeBudget_theta_sqrt_two`.

## Source correspondence

- `main.tex`:
  - Section 6.2 (`main.tex` lines 419–439), `fig:NewGrover` and qubit count `eq:num_qubit`:
    the circuit diagram draws `2|+^n⟩⟨+^n| - I` across `(S_O, S_i, S_D)`, whereas Algorithm 2
    diffuses over the `n` corridor node qubits `S_1..S_n`
    (`groverDiffuser_fullWire_boundary_leakage`
    vs. `cslpGroverIterateUnitary_boundary_invariant`).
  - Algorithm 2 (`alg:CSLPAlg`, `main.tex` lines 442–463): `cslpAlgLambda := 8 / 7` lies in the
    BBHT interval `(1, 4 / 3)` (`cslpAlgLambda_mem_bbht_interval`; `cslpAlgLambda_gt_four_thirds`
    records the `v1`-only `1.34` value).
  - Section 1 (`main.tex` line 85): `O(1.4^{|N|})` truncates `Θ((√2)^n)` (`√2 ≈ 1.4142 > 1.4`,
    `sqrt_two_pow_not_bigO_one_point_four`, `cslpRuntimeBudget_theta_sqrt_two`).
-/

public section

namespace Papers.arxiv_2410_16231

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### Section 1: Diffuser Gate Circuit Equivalence (`fig:diffuser`, lines 951–971) -/

private lemma reflectUnitVec_congr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u₁ u₂ : H} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (heq : u₁ = u₂) :
    QuantumQuery.reflectUnitVec u₁ hu₁ = QuantumQuery.reflectUnitVec u₂ hu₂ := by
  subst heq; rfl

/-- **Diffuser Circuit Equivalence (Figure `\label{fig:diffuser}`, lines 951–971)**:
the gate-by-gate diffuser circuit `diffuserCircuitUnitary m` equals `-groverDiffuser (m + 1)`,
matching `2|+^(m+1)⟩⟨+^(m+1)| - I` up to the global phase `-1`. -/
theorem diffuserCircuitUnitary_eq_neg_groverDiffuser (m : ℕ) (ψ : QubitSpace (m + 1)) :
    diffuserCircuitUnitary m ψ = -groverDiffuser (m + 1) ψ := by
  let H := allHadamard (m + 1)
  have hconj := QuantumQuery.reflectUnitVec_conj H (ket (fun _ : Fin (m + 1) ↦ false))
    (by rw [ket_eq_regKet, norm_regKet])
  have hconj_app := congrArg (fun T : QubitSpace (m + 1) ≃ₗᵢ[ℂ] QubitSpace (m + 1) ↦ T ψ) hconj
  simp only [LinearIsometryEquiv.trans_apply] at hconj_app
  have hsymm : H.symm = H := allHadamard_symm_eq_self (m + 1)
  rw [hsymm] at hconj_app
  have hu : H (ket (fun _ : Fin (m + 1) ↦ false)) = uniformSuperposition (m + 1) :=
    allHadamard_ket_false (m + 1)
  have hrefl : QuantumQuery.reflectUnitVec (H (ket (fun _ : Fin (m + 1) ↦ false)))
      (by rw [LinearIsometryEquiv.norm_map, ket_eq_regKet, norm_regKet]) =
      QuantumQuery.reflectUnitVec (uniformSuperposition (m + 1))
        (norm_uniformSuperposition (m + 1)) :=
    reflectUnitVec_congr _ _ hu
  rw [diffuserCircuitUnitary_apply, diffuserCoreUnitary_eq_neg_reflect_ket_false, map_neg]
  change -(H (QuantumQuery.reflectUnitVec (ket (fun _ : Fin (m + 1) ↦ false))
    (by rw [ket_eq_regKet, norm_regKet]) (H ψ))) = -groverDiffuser (m + 1) ψ
  rw [hconj_app, hrefl, groverDiffuser_def]

/-- Exact equality of Born measurement probabilities between `diffuserCircuitUnitary m` and the
canonical reflection `groverDiffuser (m + 1)` (lines 956–957). -/
theorem bornProb_diffuserCircuitUnitary_eq (m : ℕ) (ψ : QubitSpace (m + 1))
    (x : Fin (m + 1) → Bool) :
    bornProb (diffuserCircuitUnitary m ψ) x = bornProb (groverDiffuser (m + 1) ψ) x := by
  rw [diffuserCircuitUnitary_eq_neg_groverDiffuser, bornProb_neg_state]

/-! ### Section 2: Full CSLP Grover Iteration Circuit (`fig:NewGrover` / `Figure_17.png`) -/

/-- Full wire index type for one iteration of the CSLP Grover circuit (`Figure 17`,
`\label{fig:NewGrover}`, line 932), combining the `(|\mathcal{Q}| + 1)(n + 2) + 1` wires of
`NetworkValidWire Q n`, the `max (2⌈log₂(n + 1)⌉) (n + 1) - 1` QPE/comparator ancilla pool,
the comparator output wire `compare_out`, and the phase-kickback target wire `phase_kickback`. -/
abbrev CSLPGroverWire (Q : Type*) (n : ℕ) : Type _ :=
  NetworkValidWire Q n ⊕ Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) ⊕ Unit ⊕ Unit

/-- **Full CSLP Grover Qubit Count Formula (Section 5.2.3, line 932; Algorithm 3, line 982)**:
the register `CSLPGroverWire Q n` consists of
`|\mathcal{Q}|(n + 2) + n + \max\{2\lceil\log_2(n + 1)\rceil, n + 1\} + 4` qubits. -/
theorem card_cslpGroverWire (Q : Type*) [Fintype Q] (n : ℕ) :
    Fintype.card (CSLPGroverWire Q n) =
      Fintype.card Q * (n + 2) + n + max (2 * Nat.clog 2 (n + 1)) (n + 1) + 4 := by
  have hle : 1 ≤ max (2 * Nat.clog 2 (n + 1)) (n + 1) :=
    le_trans (Nat.succ_le_succ (Nat.zero_le n)) (le_max_right _ _)
  rw [Fintype.card_sum, networkValid_qubitCount, add_mul, one_mul]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

private lemma le_cslpAncillaWidth (n : ℕ) :
    n ≤ max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1 := by
  have h : n + 1 ≤ max (2 * Nat.clog 2 (n + 1)) (n + 1) := le_max_right _ _
  omega

/-- Splits the QPE/comparator ancilla pool `Fin (max (2⌈log₂(n + 1)⌉) (n + 1) - 1)` into the `n`
active QPE/comparator wires and the remaining scratch wires. -/
def cslpAncillaSplitEquiv (n : ℕ) :
    Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) ≃
      Fin n ⊕ Fin ((max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) - n) where
  toFun k :=
    if hk : k.val < n then .inl ⟨k.val, hk⟩
    else .inr ⟨k.val - n, by have hlt := k.isLt; omega⟩
  invFun
    | .inl r => ⟨r.val, lt_of_lt_of_le r.isLt (le_cslpAncillaWidth n)⟩
    | .inr s => ⟨n + s.val, by have hlt := s.isLt; have hle := le_cslpAncillaWidth n; omega⟩
  left_inv k := by
    by_cases hk : k.val < n
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      exact Fin.ext (by dsimp; omega)
  right_inv x := by
    rcases x with r | s
    · simp [r.isLt]
    · have hge : ¬ n + s.val < n := by omega
      simp only [hge, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- Complementary wires outside the `NetworkValidWire Q n` subregister. -/
abbrev CSLPValidRest (n : ℕ) : Type :=
  Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) ⊕ Unit ⊕ Unit

/-- Non-node wires inside `NetworkValidWire Q n` (`S_O`, `S_D`, trip ancillas, and `v_T`). -/
abbrev CSLPNetRest (Q : Type*) (n : ℕ) : Type _ :=
  Unit ⊕ Unit ⊕ (Q × (Fin (n + 1) ⊕ Unit)) ⊕ Unit

/-- Complementary wires outside the QPE subregister `(S_1..S_n) ⊕ (first n QPE ancillas)`. -/
abbrev CSLPQpeRest (Q : Type*) (n : ℕ) : Type _ :=
  CSLPNetRest Q n ⊕ Fin ((max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) - n) ⊕ Unit ⊕ Unit

/-- Complementary wires outside the integer-comparator subregister `(QPE ancillas) ⊕ compare_out`.
-/
abbrev CSLPCmpRest (Q : Type*) (n : ℕ) : Type _ :=
  NetworkValidWire Q n ⊕ Fin ((max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) - n) ⊕ Unit

/-- Complementary wires outside the `n` corridor node wires `S_1..S_n`. -/
abbrev CSLPNodeRest (Q : Type*) (n : ℕ) : Type _ :=
  CSLPNetRest Q n ⊕ Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1) ⊕ Unit ⊕ Unit

/-- Local `DecidableEq` instance for `NetworkValidWire Q n`, keeping typeclass synthesis
compact on compound CSLP register types. -/
local instance instDecidableEqNetworkValidWire {Q : Type*} [DecidableEq Q] {n : ℕ} :
    DecidableEq (NetworkValidWire Q n) :=
  inferInstance

/-- Local `DecidableEq` instance for `CSLPNetRest Q n`, keeping typeclass synthesis compact on
`CSLPQpeRest Q n` and `CSLPNodeRest Q n`. -/
local instance instDecidableEqCSLPNetRest {Q : Type*} [DecidableEq Q] {n : ℕ} :
    DecidableEq (CSLPNetRest Q n) :=
  inferInstance

/-- Wire-splitting equivalence isolating `NetworkValidWire Q n` inside `CSLPGroverWire Q n`. -/
def validSplitEquiv {Q : Type*} {n : ℕ} :
    CSLPGroverWire Q n ≃ NetworkValidWire Q n ⊕ CSLPValidRest n :=
  Equiv.refl _

@[simp]
lemma validSplitEquiv_apply {Q : Type*} {n : ℕ} (w : CSLPGroverWire Q n) :
    (validSplitEquiv (Q := Q) (n := n)) w = w := by rfl

@[simp]
lemma validSplitEquiv_symm_apply {Q : Type*} {n : ℕ}
    (w : NetworkValidWire Q n ⊕ CSLPValidRest n) :
    (validSplitEquiv (Q := Q) (n := n)).symm w = w := by rfl

/-- Wire-splitting equivalence mapping left `Fin n` to node wires `S_1..S_n` and right `Fin n` to
the first `n` QPE ancilla wires inside the ancilla pool. -/
def qpeSplitEquiv {Q : Type*} {n : ℕ} :
    CSLPGroverWire Q n ≃ (Fin n ⊕ Fin n) ⊕ CSLPQpeRest Q n where
  toFun
    | .inl (.inl .origin) => .inr (.inl (.inl ()))
    | .inl (.inl (.net i)) => .inl (.inl i)
    | .inl (.inl .dest) => .inr (.inl (.inr (.inl ())))
    | .inl (.inr (.inl qz)) => .inr (.inl (.inr (.inr (.inl qz))))
    | .inl (.inr (.inr ())) => .inr (.inl (.inr (.inr (.inr ()))))
    | .inr (.inl k) =>
      match cslpAncillaSplitEquiv n k with
      | .inl r => .inl (.inr r)
      | .inr s => .inr (.inr (.inl s))
    | .inr (.inr (.inl ())) => .inr (.inr (.inr (.inl ())))
    | .inr (.inr (.inr ())) => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl (.inl i) => .inl (.inl (.net i))
    | .inl (.inr r) => .inr (.inl ((cslpAncillaSplitEquiv n).symm (.inl r)))
    | .inr (.inl (.inl ())) => .inl (.inl .origin)
    | .inr (.inl (.inr (.inl ()))) => .inl (.inl .dest)
    | .inr (.inl (.inr (.inr (.inl qz)))) => .inl (.inr (.inl qz))
    | .inr (.inl (.inr (.inr (.inr ())))) => .inl (.inr (.inr ()))
    | .inr (.inr (.inl s)) => .inr (.inl ((cslpAncillaSplitEquiv n).symm (.inr s)))
    | .inr (.inr (.inr (.inl ()))) => .inr (.inr (.inl ()))
    | .inr (.inr (.inr (.inr ()))) => .inr (.inr (.inr ()))
  left_inv w := by
    rcases w with ((_ | i | _) | (qz | ⟨⟩)) | (k | (⟨⟩ | ⟨⟩))
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only
      cases h : cslpAncillaSplitEquiv n k with
      | inl r => dsimp only; rw [← h, Equiv.symm_apply_apply]
      | inr s => dsimp only; rw [← h, Equiv.symm_apply_apply]
    · rfl
    · rfl
  right_inv x := by
    rcases x with (i | r) | ((⟨⟩ | (⟨⟩ | (qz | ⟨⟩))) | (s | (⟨⟩ | ⟨⟩)))
    · rfl
    · dsimp only; rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only; rw [Equiv.apply_symm_apply]
    · rfl
    · rfl

@[simp]
private lemma qpeSplitEquiv_inr_inl {Q : Type*} {n : ℕ}
    (k : Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1)) :
    (qpeSplitEquiv (Q := Q) (n := n)) (.inr (.inl k)) =
      match cslpAncillaSplitEquiv n k with
      | .inl r => .inl (.inr r)
      | .inr s => .inr (.inr (.inl s)) := by rfl

/-- Wire-splitting equivalence mapping `Fin n` to the first `n` QPE/comparator ancilla wires and
`Unit` to the comparator output wire `compare_out`. -/
def cmpSplitEquiv {Q : Type*} {n : ℕ} :
    CSLPGroverWire Q n ≃ (Fin n ⊕ Unit) ⊕ CSLPCmpRest Q n where
  toFun
    | .inl v => .inr (.inl v)
    | .inr (.inl k) =>
      match cslpAncillaSplitEquiv n k with
      | .inl r => .inl (.inl r)
      | .inr s => .inr (.inr (.inl s))
    | .inr (.inr (.inl ())) => .inl (.inr ())
    | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
  invFun
    | .inl (.inl r) => .inr (.inl ((cslpAncillaSplitEquiv n).symm (.inl r)))
    | .inl (.inr ()) => .inr (.inr (.inl ()))
    | .inr (.inl v) => .inl v
    | .inr (.inr (.inl s)) => .inr (.inl ((cslpAncillaSplitEquiv n).symm (.inr s)))
    | .inr (.inr (.inr ())) => .inr (.inr (.inr ()))
  left_inv w := by
    rcases w with v | (k | (⟨⟩ | ⟨⟩))
    · rfl
    · dsimp only
      cases h : cslpAncillaSplitEquiv n k with
      | inl r => dsimp only; rw [← h, Equiv.symm_apply_apply]
      | inr s => dsimp only; rw [← h, Equiv.symm_apply_apply]
    · rfl
    · rfl
  right_inv x := by
    rcases x with (r | ⟨⟩) | (v | (s | ⟨⟩))
    · dsimp only; rw [Equiv.apply_symm_apply]
    · rfl
    · rfl
    · dsimp only; rw [Equiv.apply_symm_apply]
    · rfl

@[simp]
private lemma cmpSplitEquiv_inl {Q : Type*} {n : ℕ} (v : NetworkValidWire Q n) :
    (cmpSplitEquiv (Q := Q) (n := n)) (.inl v) = .inr (.inl v) := by rfl

@[simp]
private lemma cmpSplitEquiv_inr_inl {Q : Type*} {n : ℕ}
    (k : Fin (max (2 * Nat.clog 2 (n + 1)) (n + 1) - 1)) :
    (cmpSplitEquiv (Q := Q) (n := n)) (.inr (.inl k)) =
      match cslpAncillaSplitEquiv n k with
      | .inl r => .inl (.inl r)
      | .inr s => .inr (.inr (.inl s)) := by rfl

/-- Wire-splitting equivalence isolating the `n` corridor node wires `S_1..S_n`. -/
def nodeSplitEquiv {Q : Type*} {n : ℕ} :
    CSLPGroverWire Q n ≃ Fin n ⊕ CSLPNodeRest Q n where
  toFun
    | .inl (.inl .origin) => .inr (.inl (.inl ()))
    | .inl (.inl (.net i)) => .inl i
    | .inl (.inl .dest) => .inr (.inl (.inr (.inl ())))
    | .inl (.inr (.inl qz)) => .inr (.inl (.inr (.inr (.inl qz))))
    | .inl (.inr (.inr ())) => .inr (.inl (.inr (.inr (.inr ()))))
    | .inr rest => .inr (.inr rest)
  invFun
    | .inl i => .inl (.inl (.net i))
    | .inr (.inl (.inl ())) => .inl (.inl .origin)
    | .inr (.inl (.inr (.inl ()))) => .inl (.inl .dest)
    | .inr (.inl (.inr (.inr (.inl qz)))) => .inl (.inr (.inl qz))
    | .inr (.inl (.inr (.inr (.inr ())))) => .inl (.inr (.inr ()))
    | .inr (.inr rest) => .inr rest
  left_inv w := by
    rcases w with ((_ | i | _) | (qz | ⟨⟩)) | rest <;> rfl
  right_inv x := by
    rcases x with i | ((⟨⟩ | (⟨⟩ | (qz | ⟨⟩))) | rest) <;> rfl

private def cslpCcnottFun {Q : Type*} (n : ℕ) (x : CSLPGroverWire Q n → Bool) :
    CSLPGroverWire Q n → Bool
  | .inr (.inr (.inr ())) =>
    x (.inr (.inr (.inr ()))) ^^ (x (.inl (.inr (.inr ()))) && x (.inr (.inr (.inl ()))))
  | w => x w

private lemma cslpCcnottFun_involutive (Q : Type*) (n : ℕ) :
    Function.Involutive (cslpCcnottFun (Q := Q) n) := by
  intro x
  funext w
  rcases w with ((_ | _ | _) | (_ | ⟨⟩)) | (_ | (⟨⟩ | ⟨⟩))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [cslpCcnottFun]

/-- Controlled-controlled-NOT (`CCNOT`) permutation controlled on the network validity qubit `v_T`
and comparator output `compare_out`, targeting the `phase_kickback` qubit (`Figure 17`). -/
def cslpCcnottPerm (Q : Type*) (n : ℕ) : Equiv.Perm (CSLPGroverWire Q n → Bool) :=
  (cslpCcnottFun_involutive Q n).toPerm

@[simp]
private lemma cslpCcnottPerm_apply {Q : Type*} {n : ℕ} (x : CSLPGroverWire Q n → Bool) :
    cslpCcnottPerm Q n x = cslpCcnottFun n x := by
  simp [cslpCcnottPerm]

/-- Unitary `CCNOT` gate on `RegSpace (CSLPGroverWire Q n)` (`Figure 17`). -/
noncomputable def cslpCcnottUnitary (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    RegSpace (CSLPGroverWire Q n) ≃ₗᵢ[ℂ] RegSpace (CSLPGroverWire Q n) :=
  permRegUnitary (cslpCcnottPerm Q n)

/-- Full CSLP Grover oracle unitary (`Valid ∘ H ∘ Compare ∘ CCNOT ∘ Compare† ∘ H† ∘ Valid†`,
applied left-to-right matching `Figure_17.png` / `\label{fig:NewGrover}`). -/
noncomputable def cslpGroverOracleUnitary {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) :
    RegSpace (CSLPGroverWire Q n) ≃ₗᵢ[ℂ] RegSpace (CSLPGroverWire Q n) :=
  let uValid := liftSubRegUnitary (validSplitEquiv (Q := Q) (n := n)) (networkValidUnitary N)
  let uQpe := liftSubRegUnitary (qpeSplitEquiv (Q := Q) (n := n)) (qpeStationCountUnitary n)
  let uCmp := liftSubRegUnitary (cmpSplitEquiv (Q := Q) (n := n)) (integerComparatorUnitary n τ)
  seqUnitary [uValid, uQpe, uCmp, cslpCcnottUnitary Q n, uCmp.symm, uQpe.symm, uValid.symm]

/-- Full single CSLP Grover iteration unitary (`cslpGroverOracleUnitary N τ` followed by the
node-register diffuser `liftSubRegUnitary nodeSplitEquiv (groverDiffuser n)`). -/
noncomputable def cslpGroverIterateUnitary {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) :
    RegSpace (CSLPGroverWire Q n) ≃ₗᵢ[ℂ] RegSpace (CSLPGroverWire Q n) :=
  (cslpGroverOracleUnitary N τ).trans (liftSubRegUnitary nodeSplitEquiv (groverDiffuser n))

lemma cslpGroverIterateUnitary_def {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) :
    cslpGroverIterateUnitary N τ =
      (cslpGroverOracleUnitary N τ).trans
        (liftSubRegUnitary nodeSplitEquiv (groverDiffuser n)) := by
  rfl

/-- Marked-placement Boolean oracle predicate `Valid(S) = 1 ∧ stationCount(S) < τ`
(Algorithm 3, line 988). -/
noncomputable def cslpMarkedPredicate {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) : (Fin n → Bool) → Bool :=
  fun S ↦ feasiblePlacementBool N S && decide (stationCount S < τ)

@[simp]
lemma cslpMarkedPredicate_apply {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) (S : Fin n → Bool) :
    cslpMarkedPredicate N τ S = (feasiblePlacementBool N S && decide (stationCount S < τ)) := by
  rfl

theorem cslpMarkedPredicate_eq_true_iff {Q : Type*} {n : ℕ}
    {N : TransportationNetwork (Fin n) Q} {τ : ℕ} {S : Fin n → Bool} :
    cslpMarkedPredicate N τ S = true ↔ IsFeasiblePlacement N S ∧ stationCount S < τ := by
  simp [cslpMarkedPredicate]

/-- Basis wire assignment on `CSLPGroverWire Q n` holding boundary `S_O = S_D = 1`, node assignment
`S`, zero `Valid` ancillas, `v_T = vT`, first `n` QPE ancillas `y`, zero scratch ancillas,
`compare_out = cmp`, and `phase_kickback = pk`. -/
def cslpBasisWire {Q : Type*} {n : ℕ} (S : Fin n → Bool) (vT : Bool) (y : Fin n → Bool)
    (cmp pk : Bool) : CSLPGroverWire Q n → Bool
  | .inl (.inl .origin) => true
  | .inl (.inl (.net i)) => S i
  | .inl (.inl .dest) => true
  | .inl (.inr (.inl _)) => false
  | .inl (.inr (.inr ())) => vT
  | .inr (.inl k) =>
    match cslpAncillaSplitEquiv n k with
    | .inl r => y r
    | .inr _ => false
  | .inr (.inr (.inl ())) => cmp
  | .inr (.inr (.inr ())) => pk

private def cslpRestFixedWire {Q : Type*} {n : ℕ} (pk : Bool) : CSLPNodeRest Q n → Bool
  | .inl (.inl ()) => true
  | .inl (.inr (.inl ())) => true
  | .inl (.inr (.inr (.inl _))) => false
  | .inl (.inr (.inr (.inr ()))) => false
  | .inr (.inl _) => false
  | .inr (.inr (.inl ())) => false
  | .inr (.inr (.inr ())) => pk

private lemma cslpRestFixedWire_false_ne_true {Q : Type*} {n : ℕ} :
    (cslpRestFixedWire (Q := Q) (n := n) false) ≠ cslpRestFixedWire true := by
  intro h
  have := congrFun h (.inr (.inr (.inr ())))
  simp [cslpRestFixedWire] at this

private noncomputable def cslpFixedAuxState (Q : Type*) [Fintype Q] (n : ℕ) :
    RegSpace (CSLPNodeRest Q n) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (regKet (cslpRestFixedWire false) - regKet (cslpRestFixedWire true))

/-- Embedded CSLP algorithm register state on `CSLPGroverWire Q n` holding `S_O = 1`, `S_D = 1`,
`ψ : QubitSpace n` on `S_1..S_n`, `0` on all ancillas + `v_T` + `compare_out`, and `|−⟩`
(`ketMinus`) on the final `phase_kickback` wire (`Figure 17`, Algorithm 3 line 983). -/
noncomputable def cslpEmbeddedState (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ)
    (ψ : QubitSpace n) : RegSpace (CSLPGroverWire Q n) :=
  regCongrEquiv (nodeSplitEquiv (Q := Q) (n := n)).symm
    (prodRegState ψ (cslpFixedAuxState Q n))

private lemma cslpEmbeddedState_def (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ)
    (ψ : QubitSpace n) :
    cslpEmbeddedState Q n ψ =
      regCongrEquiv (nodeSplitEquiv (Q := Q) (n := n)).symm
        (prodRegState ψ (cslpFixedAuxState Q n)) := by rfl

private lemma cslpEmbeddedState_add (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ)
    (ψ₁ ψ₂ : QubitSpace n) :
    cslpEmbeddedState Q n (ψ₁ + ψ₂) =
      cslpEmbeddedState Q n ψ₁ + cslpEmbeddedState Q n ψ₂ := by
  rw [cslpEmbeddedState_def, cslpEmbeddedState_def, cslpEmbeddedState_def,
    prodRegState_add_left, map_add]

private lemma cslpEmbeddedState_smul (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) (c : ℂ)
    (ψ : QubitSpace n) :
    cslpEmbeddedState Q n (c • ψ) = c • cslpEmbeddedState Q n ψ := by
  rw [cslpEmbeddedState_def, cslpEmbeddedState_def, prodRegState_smul_left, map_smul]

private lemma cslpEmbeddedState_sum {ι : Type*} (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ)
    (s : Finset ι) (f : ι → QubitSpace n) :
    cslpEmbeddedState Q n (∑ i ∈ s, f i) = ∑ i ∈ s, cslpEmbeddedState Q n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, cslpEmbeddedState_def]
    ext x
    simp [prodRegState_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cslpEmbeddedState_add, ih]

private lemma elim_cslpRestFixedWire_comp_nodeSplitEquiv {Q : Type*} {n : ℕ}
    (S : Fin n → Bool) (pk : Bool) :
    Sum.elim S (cslpRestFixedWire (Q := Q) (n := n) pk) ∘ (nodeSplitEquiv (Q := Q) (n := n)) =
      cslpBasisWire S false (fun _ ↦ false) false pk := by
  ext w
  rcases w with ((_ | i | _) | (⟨q, z⟩ | u)) | (k | (⟨⟩ | ⟨⟩))
  · rfl
  · rfl
  · rfl
  · rfl
  · cases u; rfl
  · dsimp only [Function.comp_apply, nodeSplitEquiv, Sum.elim_inr, cslpRestFixedWire, cslpBasisWire]
    cases cslpAncillaSplitEquiv n k <;> rfl
  · rfl
  · rfl

private lemma cslpEmbeddedState_ket {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (S : Fin n → Bool) :
    cslpEmbeddedState Q n (ket S) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (regKet (cslpBasisWire S false (fun _ ↦ false) false false) -
          regKet (cslpBasisWire S false (fun _ ↦ false) false true)) := by
  rw [cslpEmbeddedState_def, cslpFixedAuxState, prodRegState_smul_right, prodRegState_sub_right,
    ket_eq_regKet, prodRegState_regKet, prodRegState_regKet, map_smul, map_sub,
    regCongrEquiv_regKet, regCongrEquiv_regKet, Equiv.symm_symm,
    elim_cslpRestFixedWire_comp_nodeSplitEquiv, elim_cslpRestFixedWire_comp_nodeSplitEquiv]

private lemma valid_on_cslpBasisWire {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (S : Fin n → Bool) (vT cmp pk : Bool) :
    liftSubRegUnitary (validSplitEquiv (Q := Q) (n := n)) (networkValidUnitary N)
        (regKet (cslpBasisWire S vT (fun _ ↦ false) cmp pk)) =
      regKet (cslpBasisWire S (vT ^^ feasiblePlacementBool N S) (fun _ ↦ false) cmp pk) := by
  let rest : CSLPValidRest n → Bool
    | .inl _ => false
    | .inr (.inl ()) => cmp
    | .inr (.inr ()) => pk
  have hgen : ∀ b : Bool,
      (cslpBasisWire (Q := Q) S b (fun _ ↦ false) cmp pk) =
        Sum.elim (networkInitWire S b) rest ∘ (validSplitEquiv (Q := Q) (n := n)) := by
    intro b
    ext w
    rcases w with ((_ | i | _) | (⟨q, z⟩ | u)) | (k | (⟨⟩ | ⟨⟩))
    · simp [cslpBasisWire, validSplitEquiv_apply, networkInitWire_inl, extPlacement_origin]
    · simp [cslpBasisWire, validSplitEquiv_apply, networkInitWire_inl, extPlacement_net]
    · simp [cslpBasisWire, validSplitEquiv_apply, networkInitWire_inl, extPlacement_dest]
    · simp [cslpBasisWire, validSplitEquiv_apply, networkInitWire_inr_inl]
    · cases u
      simp [cslpBasisWire, validSplitEquiv_apply, networkInitWire_inr_inr]
    · dsimp only [cslpBasisWire, Function.comp_apply, validSplitEquiv_apply, Sum.elim_inr, rest]
      cases cslpAncillaSplitEquiv n k <;> rfl
    · rfl
    · rfl
  rw [hgen vT, hgen (vT ^^ feasiblePlacementBool N S)]
  exact liftSubRegUnitary_regKet (validSplitEquiv (Q := Q) (n := n)) (networkValidUnitary N) _ _
    rest (networkValidUnitary_ket N S vT)

private lemma qpe_on_cslpBasisWire {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (S : Fin n → Bool) (vT cmp pk : Bool) :
    liftSubRegUnitary (qpeSplitEquiv (Q := Q) (n := n)) (qpeStationCountUnitary n)
        (regKet (cslpBasisWire S vT (fun _ ↦ false) cmp pk)) =
      regKet (cslpBasisWire S vT (natToBitVec n (stationCount S)) cmp pk) := by
  let rest : CSLPQpeRest Q n → Bool
    | .inl (.inl ()) => true
    | .inl (.inr (.inl ())) => true
    | .inl (.inr (.inr (.inl _))) => false
    | .inl (.inr (.inr (.inr ()))) => vT
    | .inr (.inl _) => false
    | .inr (.inr (.inl ())) => cmp
    | .inr (.inr (.inr ())) => pk
  have hgen : ∀ y : Fin n → Bool,
      (cslpBasisWire (Q := Q) S vT y cmp pk) =
        Sum.elim (Sum.elim S y) rest ∘ (qpeSplitEquiv (Q := Q) (n := n)) := by
    intro y
    ext w
    rcases w with ((_ | i | _) | (⟨q, z⟩ | u)) | (k | (⟨⟩ | ⟨⟩))
    · rfl
    · rfl
    · rfl
    · rfl
    · cases u; rfl
    · simp only [cslpBasisWire, Function.comp_apply, qpeSplitEquiv_inr_inl]
      cases cslpAncillaSplitEquiv n k <;> rfl
    · rfl
    · rfl
  rw [hgen (fun _ ↦ false), hgen (natToBitVec n (stationCount S))]
  exact liftSubRegUnitary_regKet (qpeSplitEquiv (Q := Q) (n := n)) (qpeStationCountUnitary n) _ _
    rest (qpeStationCountUnitary_regKet S)

private lemma cmp_on_cslpBasisWire {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (τ : ℕ) (S : Fin n → Bool) (vT cmp pk : Bool) :
    liftSubRegUnitary (cmpSplitEquiv (Q := Q) (n := n)) (integerComparatorUnitary n τ)
        (regKet (cslpBasisWire S vT (natToBitVec n (stationCount S)) cmp pk)) =
      regKet (cslpBasisWire S vT (natToBitVec n (stationCount S))
        (cmp ^^ decide (stationCount S < τ)) pk) := by
  let rest : CSLPCmpRest Q n → Bool
    | .inl v => networkInitWire S vT v
    | .inr (.inl _) => false
    | .inr (.inr ()) => pk
  have hgen : ∀ b : Bool,
      (cslpBasisWire (Q := Q) S vT (natToBitVec n (stationCount S)) b pk) =
        Sum.elim (Sum.elim (natToBitVec n (stationCount S)) (fun _ ↦ b)) rest ∘
          (cmpSplitEquiv (Q := Q) (n := n)) := by
    intro b
    ext w
    rcases w with ((_ | i | _) | (⟨q, z⟩ | u)) | (k | (⟨⟩ | ⟨⟩))
    · simp [cslpBasisWire, cmpSplitEquiv_inl, networkInitWire_inl, extPlacement_origin, rest]
    · simp [cslpBasisWire, cmpSplitEquiv_inl, networkInitWire_inl, extPlacement_net, rest]
    · simp [cslpBasisWire, cmpSplitEquiv_inl, networkInitWire_inl, extPlacement_dest, rest]
    · simp [cslpBasisWire, cmpSplitEquiv_inl, networkInitWire_inr_inl, rest]
    · cases u
      simp [cslpBasisWire, cmpSplitEquiv_inl, networkInitWire_inr_inr, rest]
    · simp only [cslpBasisWire, Function.comp_apply, cmpSplitEquiv_inr_inl]
      cases cslpAncillaSplitEquiv n k <;> rfl
    · rfl
    · rfl
  rw [hgen cmp, hgen (cmp ^^ decide (stationCount S < τ))]
  exact liftSubRegUnitary_regKet (cmpSplitEquiv (Q := Q) (n := n))
    (integerComparatorUnitary n τ) _ _ rest (integerComparatorUnitary_stationCount τ S cmp)

private lemma ccnott_on_cslpBasisWire {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (S : Fin n → Bool) (vT : Bool) (y : Fin n → Bool) (cmp pk : Bool) :
    cslpCcnottUnitary Q n (regKet (cslpBasisWire S vT y cmp pk)) =
      regKet (cslpBasisWire S vT y cmp (pk ^^ (vT && cmp))) := by
  rw [cslpCcnottUnitary, permRegUnitary_regKet, cslpCcnottPerm_apply]
  congr 1
  ext w
  rcases w with ((_ | i | _) | (⟨q, z⟩ | u)) | (k | (⟨⟩ | ⟨⟩))
  · rfl
  · rfl
  · rfl
  · rfl
  · cases u; rfl
  · rfl
  · rfl
  · rfl

private lemma cslpGroverOracleUnitary_ket {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) (S : Fin n → Bool) (pk : Bool) :
    cslpGroverOracleUnitary N τ (regKet (cslpBasisWire S false (fun _ ↦ false) false pk)) =
      regKet (cslpBasisWire S false (fun _ ↦ false) false (pk ^^ cslpMarkedPredicate N τ S)) := by
  let uValid := liftSubRegUnitary (validSplitEquiv (Q := Q) (n := n)) (networkValidUnitary N)
  let uQpe := liftSubRegUnitary (qpeSplitEquiv (Q := Q) (n := n)) (qpeStationCountUnitary n)
  let uCmp := liftSubRegUnitary (cmpSplitEquiv (Q := Q) (n := n)) (integerComparatorUnitary n τ)
  have h5 : uCmp.symm (regKet (cslpBasisWire (Q := Q) S (feasiblePlacementBool N S)
      (natToBitVec n (stationCount S)) (decide (stationCount S < τ))
      (pk ^^ cslpMarkedPredicate N τ S))) =
      regKet (cslpBasisWire S (feasiblePlacementBool N S)
        (natToBitVec n (stationCount S)) false (pk ^^ cslpMarkedPredicate N τ S)) := by
    dsimp only [uCmp]
    rw [liftSubRegUnitary_symm, integerComparatorUnitary_symm]
    simpa [Bool.xor_self] using
      cmp_on_cslpBasisWire (Q := Q) τ S (feasiblePlacementBool N S) (decide (stationCount S < τ))
        (pk ^^ cslpMarkedPredicate N τ S)
  have h6 : uQpe.symm (regKet (cslpBasisWire (Q := Q) S (feasiblePlacementBool N S)
      (natToBitVec n (stationCount S)) false (pk ^^ cslpMarkedPredicate N τ S))) =
      regKet (cslpBasisWire S (feasiblePlacementBool N S)
        (fun _ ↦ false) false (pk ^^ cslpMarkedPredicate N τ S)) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (qpe_on_cslpBasisWire S (feasiblePlacementBool N S) false
      (pk ^^ cslpMarkedPredicate N τ S)).symm
  have h7 : uValid.symm (regKet (cslpBasisWire (Q := Q) S (feasiblePlacementBool N S)
      (fun _ ↦ false) false (pk ^^ cslpMarkedPredicate N τ S))) =
      regKet (cslpBasisWire S false (fun _ ↦ false) false (pk ^^ cslpMarkedPredicate N τ S)) := by
    dsimp only [uValid]
    rw [liftSubRegUnitary_symm, networkValidUnitary_symm]
    simpa [Bool.xor_self] using
      valid_on_cslpBasisWire N S (feasiblePlacementBool N S) false
        (pk ^^ cslpMarkedPredicate N τ S)
  dsimp only [cslpGroverOracleUnitary]
  simp only [seqUnitary_cons, seqUnitary_nil, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.coe_refl, id_eq]
  rw [valid_on_cslpBasisWire, Bool.false_xor, qpe_on_cslpBasisWire, cmp_on_cslpBasisWire,
    Bool.false_xor, ccnott_on_cslpBasisWire]
  change uValid.symm (uQpe.symm (uCmp.symm (regKet (cslpBasisWire S (feasiblePlacementBool N S)
    (natToBitVec n (stationCount S)) (decide (stationCount S < τ))
    (pk ^^ cslpMarkedPredicate N τ S))))) = _
  rw [h5, h6, h7]

/-- **CSLP Grover Oracle Phase-Kickback Theorem (`Figure_17.png`)**: running
`cslpGroverOracleUnitary N τ` on `cslpEmbeddedState Q n ψ` flips the phase of marked placements
`cslpMarkedPredicate N τ S = true` on `ψ` while preserving all boundary, ancilla, `v_T`,
`compare_out`, and `phase_kickback` (`|−⟩`) wires identically. -/
theorem cslpGroverOracleUnitary_embeddedState {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) (ψ : QubitSpace n) :
    cslpGroverOracleUnitary N τ (cslpEmbeddedState Q n ψ) =
      cslpEmbeddedState Q n
        (QuantumQuery.phaseFlip (fun S ↦ cslpMarkedPredicate N τ S = true) ψ) := by
  have hket : ∀ S : Fin n → Bool,
      cslpGroverOracleUnitary N τ (cslpEmbeddedState Q n (ket S)) =
        cslpEmbeddedState Q n
          (QuantumQuery.phaseFlip (fun T ↦ cslpMarkedPredicate N τ T = true) (ket S)) := by
    intro S
    have hpf : QuantumQuery.phaseFlip (fun T ↦ cslpMarkedPredicate N τ T = true) (ket S) =
        if cslpMarkedPredicate N τ S then -ket S else ket S := by
      ext T
      rw [QuantumQuery.phaseFlip_apply, ket_apply]
      by_cases hTS : T = S
      · subst hTS; cases hmark : cslpMarkedPredicate N τ T <;> simp [ket_apply]
      · cases hmark : cslpMarkedPredicate N τ S <;> simp [hTS, ket_apply]
    rw [cslpEmbeddedState_ket, map_smul, map_sub, cslpGroverOracleUnitary_ket,
      cslpGroverOracleUnitary_ket, hpf]
    cases hmark : cslpMarkedPredicate N τ S
    · simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true, ↓reduceIte]
      exact (cslpEmbeddedState_ket S).symm
    · simp only [Bool.false_xor, Bool.true_xor, Bool.not_true, ↓reduceIte]
      rw [← neg_sub, smul_neg, ← cslpEmbeddedState_ket (Q := Q) S,
        show cslpEmbeddedState Q n (-ket S) = -cslpEmbeddedState Q n (ket S) by
          simpa using cslpEmbeddedState_smul Q n (-1) (ket S)]
  calc cslpGroverOracleUnitary N τ (cslpEmbeddedState Q n ψ)
      = cslpGroverOracleUnitary N τ
          (cslpEmbeddedState Q n (∑ S : Fin n → Bool, ψ.ofLp S • ket S)) := by
        rw [← qubitState_eq_sum_ket]
    _ = ∑ S : Fin n → Bool,
          ψ.ofLp S • cslpGroverOracleUnitary N τ (cslpEmbeddedState Q n (ket S)) := by
        rw [cslpEmbeddedState_sum, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [cslpEmbeddedState_smul, map_smul]
    _ = ∑ S : Fin n → Bool, ψ.ofLp S • cslpEmbeddedState Q n
          (QuantumQuery.phaseFlip (fun T ↦ cslpMarkedPredicate N τ T = true) (ket S)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [hket S]
    _ = cslpEmbeddedState Q n
          (QuantumQuery.phaseFlip (fun T ↦ cslpMarkedPredicate N τ T = true)
            (∑ S : Fin n → Bool, ψ.ofLp S • ket S)) := by
        rw [map_sum, cslpEmbeddedState_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_smul, cslpEmbeddedState_smul]
    _ = cslpEmbeddedState Q n
          (QuantumQuery.phaseFlip (fun T ↦ cslpMarkedPredicate N τ T = true) ψ) := by
        rw [← qubitState_eq_sum_ket]

/-- **CSLP Single Grover Iteration Theorem (`fig:NewGrover`)**: one full circuit iteration
`cslpGroverIterateUnitary N τ` acts on `cslpEmbeddedState Q n ψ` as `qubitGroverIterate` on `ψ`. -/
theorem cslpGroverIterateUnitary_embeddedState {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ) (ψ : QubitSpace n) :
    cslpGroverIterateUnitary N τ (cslpEmbeddedState Q n ψ) =
      cslpEmbeddedState Q n (qubitGroverIterate (cslpMarkedPredicate N τ) ψ) := by
  rw [cslpGroverIterateUnitary_def, LinearIsometryEquiv.trans_apply,
    cslpGroverOracleUnitary_embeddedState, cslpEmbeddedState_def,
    liftSubRegUnitary_symm_prodRegState, ← cslpEmbeddedState_def, ← qubitGroverIterate_apply]

/-- **`k`-Step Iterated CSLP Circuit Theorem**: `k` repetitions of `cslpGroverIterateUnitary N τ` on
the embedded uniform superposition compute `((qubitGroverIterate (cslpMarkedPredicate N τ)) ^ k)`
on the `n`-qubit node register with zero ancilla or boundary leakage. -/
theorem cslpGroverIterateUnitary_pow_embeddedState {Q : Type*} [Fintype Q] [DecidableEq Q] {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ k : ℕ) :
    ((cslpGroverIterateUnitary N τ) ^ k) (cslpEmbeddedState Q n (uniformSuperposition n)) =
      cslpEmbeddedState Q n
        (((qubitGroverIterate (cslpMarkedPredicate N τ)) ^ k) (uniformSuperposition n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.coe_mul, Function.comp_apply, ih,
      cslpGroverIterateUnitary_embeddedState]

private lemma sum_bornProb_cslpFixedAuxState (Q : Type*) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    (∑ y : CSLPNodeRest Q n → Bool, bornProb (cslpFixedAuxState Q n) y) = 1 := by
  let yFalse := cslpRestFixedWire (Q := Q) (n := n) false
  let yTrue := cslpRestFixedWire (Q := Q) (n := n) true
  have hne : yFalse ≠ yTrue := cslpRestFixedWire_false_ne_true
  have hval : ∀ y : CSLPNodeRest Q n → Bool,
      bornProb (cslpFixedAuxState Q n) y =
        if y = yFalse ∨ y = yTrue then (2 : ℝ)⁻¹ else 0 := by
    intro y
    rw [bornProb_apply, cslpFixedAuxState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sub,
      Pi.sub_apply, smul_eq_mul, regKet_apply, regKet_apply]
    have hsq : (|Real.sqrt 2|⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
    have hne' : cslpRestFixedWire (Q := Q) (n := n) false ≠ cslpRestFixedWire true :=
      cslpRestFixedWire_false_ne_true
    by_cases hy0 : y = yFalse
    · rw [hy0]
      dsimp only [yFalse, yTrue]
      simp [hne', hsq]
    · by_cases hy1 : y = yTrue
      · rw [hy1]
        dsimp only [yFalse, yTrue]
        simp [hne'.symm, hsq]
      · dsimp only [yFalse, yTrue] at hy0 hy1 ⊢
        simp [hy0, hy1]
  simp_rw [hval, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun y : CSLPNodeRest Q n → Bool ↦ y = yFalse ∨ y = yTrue) =
      {yFalse, yTrue} := by ext y; simp
  rw [hfilt, Finset.sum_pair hne]
  norm_num

/-- **CSLP Grover Amplification Probability Theorem (`fig:NewGrover`, `EQ:Gk`)**:
after `k` iterations of `cslpGroverIterateUnitary N τ` from `cslpEmbeddedState Q n
(uniformSuperposition n)`, the probability of measuring a marked placement (`Valid(S) = 1` and
`stationCount S < τ`) on the `n` node wires equals
`\sin^2((2k + 1) \cdot \mathrm{groverHalfAngle}(2^n, M))` whenever `0 < M`. -/
theorem cslpGroverIterateUnitary_pow_marked_prob {Q : Type*} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (N : TransportationNetwork (Fin n) Q) (τ k : ℕ)
    (hM_pos : 0 < groverMarkedCount (cslpMarkedPredicate N τ)) :
    (∑ x ∈ Finset.univ.filter
        (fun x : CSLPGroverWire Q n → Bool ↦
          cslpMarkedPredicate N τ (fun i ↦ x (.inl (.inl (.net i)))) = true),
        bornProb (((cslpGroverIterateUnitary N τ) ^ k)
          (cslpEmbeddedState Q n (uniformSuperposition n))) x) =
      Real.sin ((2 * (k : ℝ) + 1) *
        groverHalfAngle (2 ^ n) (groverMarkedCount (cslpMarkedPredicate N τ))) ^ 2 := by
  rw [cslpGroverIterateUnitary_pow_embeddedState]
  let φ := ((qubitGroverIterate (cslpMarkedPredicate N τ)) ^ k) (uniformSuperposition n)
  let eWire := (Equiv.arrowCongr (nodeSplitEquiv (Q := Q) (n := n)) (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin n) (CSLPNodeRest Q n) Bool)
  have hsplit : (∑ x ∈ Finset.univ.filter
        (fun x : CSLPGroverWire Q n → Bool ↦
          cslpMarkedPredicate N τ (fun i ↦ x (.inl (.inl (.net i)))) = true),
        bornProb (cslpEmbeddedState Q n φ) x) =
      ∑ p ∈ Finset.univ.filter
        (fun p : (Fin n → Bool) × (CSLPNodeRest Q n → Bool) ↦
          cslpMarkedPredicate N τ p.1 = true),
        bornProb (cslpEmbeddedState Q n φ) (eWire.symm p) := by
    refine Finset.sum_equiv eWire ?_ ?_
    · intro x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx1 : (eWire x).1 = fun i ↦ x (.inl (.inl (.net i))) := by ext i; rfl
      rw [hx1]
    · intro x _
      rw [Equiv.symm_apply_apply]
  have hprod_prob : ∀ p : (Fin n → Bool) × (CSLPNodeRest Q n → Bool),
      bornProb (cslpEmbeddedState Q n φ) (eWire.symm p) =
        bornProb φ p.1 * bornProb (cslpFixedAuxState Q n) p.2 := by
    intro ⟨S, y⟩
    rw [cslpEmbeddedState_def, bornProb_apply, regCongrEquiv_apply, prodRegState_apply]
    have hL : ((eWire.symm (S, y) ∘ (nodeSplitEquiv (Q := Q) (n := n)).symm) ∘ Sum.inl) = S := by
      ext i; simp [eWire]
    have hR : ((eWire.symm (S, y) ∘ (nodeSplitEquiv (Q := Q) (n := n)).symm) ∘ Sum.inr) = y := by
      ext r; simp [eWire]
    rw [hL, hR, norm_mul, mul_pow, bornProb_apply, bornProb_apply]
  rw [hsplit]
  simp_rw [hprod_prob, Finset.sum_filter, Fintype.sum_prod_type]
  have hfactor : (∑ S : Fin n → Bool, ∑ y : CSLPNodeRest Q n → Bool,
        if cslpMarkedPredicate N τ S = true then
          bornProb φ S * bornProb (cslpFixedAuxState Q n) y
        else 0) =
      (∑ S ∈ Finset.univ.filter (fun S ↦ cslpMarkedPredicate N τ S = true), bornProb φ S) *
        (∑ y : CSLPNodeRest Q n → Bool, bornProb (cslpFixedAuxState Q n) y) := by
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : cslpMarkedPredicate N τ S = true
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h)]
      have hL_ite : (∑ y : CSLPNodeRest Q n → Bool,
          if cslpMarkedPredicate N τ S = true then
            bornProb φ S * bornProb (cslpFixedAuxState Q n) y
          else 0) = ∑ y, bornProb φ S * bornProb (cslpFixedAuxState Q n) y :=
        Finset.sum_congr rfl fun y _ ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hS h)
      rw [hL_ite, Finset.mul_sum]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS), zero_mul]
      exact Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hS)
  rw [hfactor, sum_bornProb_cslpFixedAuxState, mul_one]
  have hgrover : φ = ((groverIterate (cslpMarkedPredicate N τ)) ^ k)
      (groverUniformState (Fin n → Bool)) := by
    dsimp only [φ]
    rw [qubitGroverIterate_eq_groverIterate, groverUniformState_qubit_eq]
  rw [hgrover, groverIterate_marked_prob (cslpMarkedPredicate N τ) hM_pos k]
  simp [Fintype.card_bool, Fintype.card_fin]

/-! ### Section 3: Boundary-Subspace Leakage Discrepancy (`fig:NewGrover` & `fig:diffuser`) -/

/-- Canonical bijection identifying the `n + 2` extended corridor wires `ExtNode (Fin n)` with
`Fin (n + 2)` (`0 ↦ S_O`, `1..n ↦ S_1..S_n`, `n + 1 ↦ S_D`). -/
def extNodeFinEquiv (n : ℕ) : ExtNode (Fin n) ≃ Fin (n + 2) where
  toFun
    | .origin => ⟨0, Nat.zero_lt_succ (n + 1)⟩
    | .net i => ⟨i.val + 1, by omega⟩
    | .dest => ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
  invFun k :=
    if hk0 : k.val = 0 then .origin
    else if hk : k.val < n + 1 then .net ⟨k.val - 1, by omega⟩
    else .dest
  left_inv e := by
    cases e with
    | origin => simp
    | net i =>
      have hlt : i.val + 1 < n + 1 := by omega
      simp [hlt]
    | dest => simp
  right_inv k := by
    by_cases hk0 : k.val = 0
    · simp [hk0, Fin.ext_iff]
    · by_cases hk : k.val < n + 1
      · simp only [hk0, ↓reduceDIte, hk]
        exact Fin.ext (by dsimp; omega)
      · have hk_eq : k.val = n + 1 := by omega
        simp only [hk0, ↓reduceDIte, hk]
        exact Fin.ext hk_eq.symm

private lemma extNodeFinEquiv_symm_zero (n : ℕ) :
    (extNodeFinEquiv n).symm ⟨0, Nat.zero_lt_succ (n + 1)⟩ = .origin := by rfl

private lemma extNodeFinEquiv_symm_last (n : ℕ) :
    (extNodeFinEquiv n).symm ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = .dest :=
  (extNodeFinEquiv n).symm_apply_eq.mpr rfl

/-- Boundary-extended `(n + 2)`-qubit basis configuration `|1⟩ ⊗ |S⟩ ⊗ |1⟩` on `Fin (n + 2)`. -/
def extBoundaryWire {n : ℕ} (S : Fin n → Bool) : Fin (n + 2) → Bool :=
  extPlacement S ∘ (extNodeFinEquiv n).symm

/-- **Boundary-Subspace Leakage of the Full-Wire Diffuser (`fig:NewGrover` & `fig:diffuser`)**:
applying `groverDiffuser (n + 2)` across all `n + 2` wires `(S_O, S_1..S_n, S_D)` of
`|1⟩ ⊗ |S⟩ ⊗ |1⟩` places nonzero amplitude `(2^(n+1))⁻¹` and positive Born probability on every
configuration violating `S_O = true` or `S_D = true`. -/
theorem groverDiffuser_fullWire_boundary_leakage (n : ℕ) (S : Fin n → Bool)
    {x : Fin (n + 2) → Bool}
    (hx : x ⟨0, Nat.zero_lt_succ (n + 1)⟩ = false ∨
      x ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = false) :
    (groverDiffuser (n + 2) (ket (extBoundaryWire S))).ofLp x = ((2 ^ (n + 1) : ℂ)⁻¹) ∧
      (groverDiffuser (n + 2) (ket (extBoundaryWire S))).ofLp x ≠ 0 ∧
      0 < bornProb (groverDiffuser (n + 2) (ket (extBoundaryWire S))) x := by
  have hne : x ≠ extBoundaryWire S := by
    intro h
    rcases hx with hxO | hxD
    · have h0 := congrFun h ⟨0, Nat.zero_lt_succ (n + 1)⟩
      rw [extBoundaryWire, Function.comp_apply, extNodeFinEquiv_symm_zero,
        extPlacement_origin, hxO] at h0
      exact Bool.false_ne_true h0
    · have h1 := congrFun h ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
      rw [extBoundaryWire, Function.comp_apply, extNodeFinEquiv_symm_last,
        extPlacement_dest, hxD] at h1
      exact Bool.false_ne_true h1
  have hamp : (groverDiffuser (n + 2) (ket (extBoundaryWire S))).ofLp x =
      ((2 ^ (n + 1) : ℂ)⁻¹) := by
    rw [groverDiffuser_def, QuantumQuery.reflectUnitVec_apply, WithLp.ofLp_sub, WithLp.ofLp_smul,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inner_ket_right, uniformSuperposition_apply,
      uniformSuperposition_apply, ket_apply, ite_eq_right_iff.mpr (fun he ↦ absurd he hne),
      sub_zero, ← Complex.ofReal_inv, Complex.conj_ofReal]
    have hsq : ((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) *
        ((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) = ((2 : ℝ) ^ (n + 2))⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt (by positivity)]
    have hsqC : (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ) = ((2 ^ (n + 2) : ℂ)⁻¹) := by
      simpa using congrArg (Complex.ofReal : ℝ → ℂ) hsq
    calc (2 * (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ)) *
          (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ)
        = 2 * ((((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ) *
            (((Real.sqrt ((2 : ℝ) ^ (n + 2)))⁻¹ : ℝ) : ℂ)) := by ring
      _ = 2 * ((2 ^ (n + 2) : ℂ)⁻¹) := by rw [hsqC]
      _ = ((2 ^ (n + 1) : ℂ)⁻¹) := by
        rw [pow_succ']
        have h2ne : (2 ^ (n + 1) : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [h2ne]
  have hamp_ne : ((2 ^ (n + 1) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
  refine ⟨hamp, ?_, ?_⟩
  · rw [hamp]; exact hamp_ne
  · rw [bornProb_apply, hamp]
    positivity

/-- Any state `cslpEmbeddedState Q n ψ` vanishes identically on configurations violating
`S_O = true` or `S_D = true`. -/
theorem cslpEmbeddedState_eq_zero_of_boundary_false (Q : Type*) [Fintype Q] [DecidableEq Q]
    {n : ℕ} (ψ : QubitSpace n) {x : CSLPGroverWire Q n → Bool}
    (hx : x (.inl (.inl .origin)) = false ∨ x (.inl (.inl .dest)) = false) :
    (cslpEmbeddedState Q n ψ).ofLp x = 0 := by
  rw [cslpEmbeddedState_def, regCongrEquiv_apply, prodRegState_apply,
    cslpFixedAuxState, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sub, Pi.sub_apply,
    smul_eq_mul, regKet_apply, regKet_apply]
  have hne : ∀ pk : Bool,
      ((x ∘ (nodeSplitEquiv (Q := Q) (n := n)).symm) ∘ Sum.inr) ≠ cslpRestFixedWire pk := by
    intro pk heq
    rcases hx with hxO | hxD
    · have h0 := congrFun heq (.inl (.inl ()))
      dsimp only [Function.comp_apply, nodeSplitEquiv, cslpRestFixedWire] at h0
      exact Bool.false_ne_true (hxO.symm.trans h0)
    · have h1 := congrFun heq (.inl (.inr (.inl ())))
      dsimp only [Function.comp_apply, nodeSplitEquiv, cslpRestFixedWire] at h1
      exact Bool.false_ne_true (hxD.symm.trans h1)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hne false)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (hne true)), sub_self, mul_zero, mul_zero]

/-- Restricting the Grover diffuser to `nodeSplitEquiv` preserves `S_O = S_D = true` with zero
amplitude and zero Born probability on every invalid boundary configuration. -/
theorem liftSubRegUnitary_nodeDiffuser_boundary_invariant {Q : Type*} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (ψ : QubitSpace n) {x : CSLPGroverWire Q n → Bool}
    (hx : x (.inl (.inl .origin)) = false ∨ x (.inl (.inl .dest)) = false) :
    (liftSubRegUnitary nodeSplitEquiv (groverDiffuser n) (cslpEmbeddedState Q n ψ)).ofLp x = 0 ∧
      bornProb (liftSubRegUnitary nodeSplitEquiv (groverDiffuser n)
        (cslpEmbeddedState Q n ψ)) x = 0 := by
  have heq : liftSubRegUnitary (nodeSplitEquiv (Q := Q) (n := n)) (groverDiffuser n)
      (cslpEmbeddedState Q n ψ) = cslpEmbeddedState Q n (groverDiffuser n ψ) := by
    rw [cslpEmbeddedState_def, liftSubRegUnitary_symm_prodRegState, ← cslpEmbeddedState_def]
  rw [heq, cslpEmbeddedState_eq_zero_of_boundary_false Q (groverDiffuser n ψ) hx, bornProb_apply,
    cslpEmbeddedState_eq_zero_of_boundary_false Q (groverDiffuser n ψ) hx]
  norm_num

/-- Full `cslpGroverIterateUnitary N τ` keeps `S_O = S_D = true` invariant with zero amplitude and
zero Born probability on all invalid boundary configurations. -/
theorem cslpGroverIterateUnitary_boundary_invariant {Q : Type*} [Fintype Q] [DecidableEq Q]
    {n : ℕ} (N : TransportationNetwork (Fin n) Q) (τ : ℕ) (ψ : QubitSpace n)
    {x : CSLPGroverWire Q n → Bool}
    (hx : x (.inl (.inl .origin)) = false ∨ x (.inl (.inl .dest)) = false) :
    (cslpGroverIterateUnitary N τ (cslpEmbeddedState Q n ψ)).ofLp x = 0 ∧
      bornProb (cslpGroverIterateUnitary N τ (cslpEmbeddedState Q n ψ)) x = 0 := by
  rw [cslpGroverIterateUnitary_embeddedState,
    cslpEmbeddedState_eq_zero_of_boundary_false Q _ hx, bornProb_apply,
    cslpEmbeddedState_eq_zero_of_boundary_false Q _ hx]
  norm_num

/-! ### Section 4: Algorithm 3 (`\label{alg:CSLPAlg}`, lines 975–998) & Asymptotic Notes -/

/-- Runtime stopping budget `22.5 * √(2^n) + 1.4 * n` of Algorithm 3 (`\label{alg:CSLPAlg}`,
line 981). -/
noncomputable def cslpRuntimeBudget (n : ℕ) : ℝ :=
  22.5 * Real.sqrt (2 ^ n : ℝ) + 1.4 * (n : ℝ)

/-- Window growth factor `\lambda = 8 / 7` initialized in Algorithm 2 (`alg:CSLPAlg`, `main.tex`
line 446). -/
noncomputable def cslpAlgLambda : ℝ := 8 / 7

/-- `cslpAlgLambda = 8 / 7` lies in the BBHT admissibility interval `(1, 4 / 3)` with
`1 - (3 / 4) * cslpAlgLambda > 0`. -/
theorem cslpAlgLambda_mem_bbht_interval :
    (1 : ℝ) < cslpAlgLambda ∧ cslpAlgLambda < 4 / 3 ∧ 0 < 1 - (3 / 4 : ℝ) * cslpAlgLambda := by
  dsimp [cslpAlgLambda]
  norm_num

/-- Historical `v1` note: in `arXiv:2410.16231v1`, Algorithm 3 used `1.34 > 4 / 3` with
`1 - (3 / 4) * 1.34 < 0` (updated to `cslpAlgLambda = 8 / 7` in `v3`). -/
theorem cslpAlgLambda_gt_four_thirds :
    (4 / 3 : ℝ) < (1.34 : ℝ) ∧ 1 - (3 / 4 : ℝ) * (1.34 : ℝ) < 0 := by
  norm_num

/-- Classical control state of Algorithm 3 (`\label{alg:CSLPAlg}`, lines 979–995). -/
structure CSLPAlgLoop (n : ℕ) where
  /-- Accumulated runtime counter `run_time` (lines 979, 985). -/
  runTime : ℝ
  /-- Grover iteration sampling window bound `m` (lines 979, 990, 993). -/
  window : ℝ
  /-- Current upper threshold `τ` on charging station count (lines 980, 989). -/
  threshold : ℕ
  /-- Best feasible placement recorded so far (`best_result`, lines 979, 991). -/
  bestResult : Option (Fin n → Bool)

/-- Initial state `(runTime = 0, window = 1, threshold = τ, bestResult = none)` of Algorithm 3
(lines 979–980). -/
def cslpAlgInitLoop (n τ : ℕ) : CSLPAlgLoop n where
  runTime := 0
  window := 1
  threshold := τ
  bestResult := none

/-- Single outer-loop update step of Algorithm 3 (`\label{alg:CSLPAlg}`, lines 985–994) on
random step count `j` and measured node-register placement `meas`. -/
noncomputable def cslpAlgStep {Q : Type*} {n : ℕ} (N : TransportationNetwork (Fin n) Q)
    (st : CSLPAlgLoop n) (j : ℕ) (meas : Fin n → Bool) : CSLPAlgLoop n :=
  let runTime' := st.runTime + ((n : ℝ) + (j : ℝ))
  if cslpMarkedPredicate N st.threshold meas then
    { runTime := runTime'
      window := 1
      threshold := stationCount meas
      bestResult := some meas }
  else
    { runTime := runTime'
      window := min (cslpAlgLambda * st.window) (Real.sqrt ((2 : ℝ) ^ n))
      threshold := st.threshold
      bestResult := st.bestResult }

/-- Monotonicity of the threshold `τ` under one step of Algorithm 3. -/
theorem cslpAlgStep_threshold_le {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (st : CSLPAlgLoop n) (j : ℕ)
    (meas : Fin n → Bool) :
    (cslpAlgStep N st j meas).threshold ≤ st.threshold := by
  dsimp [cslpAlgStep]
  split_ifs with h
  · rw [cslpMarkedPredicate_eq_true_iff] at h
    exact le_of_lt h.2
  · exact le_rfl

/-- Strict threshold descent when a feasible measurement satisfies
`stationCount meas < st.threshold` (Algorithm 3, lines 988–989). -/
theorem cslpAlgStep_threshold_lt {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (st : CSLPAlgLoop n) (j : ℕ)
    {meas : Fin n → Bool} (hfeas : IsFeasiblePlacement N meas)
    (hlt : stationCount meas < st.threshold) :
    (cslpAlgStep N st j meas).threshold < st.threshold := by
  have hmark : cslpMarkedPredicate N st.threshold meas = true :=
    cslpMarkedPredicate_eq_true_iff.mpr ⟨hfeas, hlt⟩
  dsimp [cslpAlgStep]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmark h)]
  exact hlt

/-- Feasibility and station-count consistency invariant preserved by `cslpAlgStep` (Algorithm 3,
lines 988–994). -/
theorem cslpAlgStep_feasible {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (st : CSLPAlgLoop n) (j : ℕ)
    (meas : Fin n → Bool)
    (hinv : ∀ S, st.bestResult = some S →
      IsFeasiblePlacement N S ∧ stationCount S = st.threshold) :
    ∀ S, (cslpAlgStep N st j meas).bestResult = some S →
      IsFeasiblePlacement N S ∧ stationCount S = (cslpAlgStep N st j meas).threshold := by
  dsimp [cslpAlgStep]
  split_ifs with h
  · intro S hS
    cases hS
    rw [cslpMarkedPredicate_eq_true_iff] at h
    exact ⟨h.1, rfl⟩
  · exact hinv

/-- Multi-step execution trace of Algorithm 3 over a finite sequence of `(j, meas)` samples. -/
noncomputable def cslpAlgRunSteps {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (st₀ : CSLPAlgLoop n)
    (samples : List (ℕ × (Fin n → Bool))) : CSLPAlgLoop n :=
  samples.foldl (fun st p ↦ cslpAlgStep N st p.1 p.2) st₀

/-- Any solution returned by `cslpAlgRunSteps` from `cslpAlgInitLoop n τ` is a feasible placement
with `stationCount S = st_end.threshold ≤ τ`. -/
theorem cslpAlgRunSteps_init_feasible {Q : Type*} {n : ℕ}
    (N : TransportationNetwork (Fin n) Q) (τ : ℕ)
    (samples : List (ℕ × (Fin n → Bool))) :
    (cslpAlgRunSteps N (cslpAlgInitLoop n τ) samples).threshold ≤ τ ∧
      ∀ S, (cslpAlgRunSteps N (cslpAlgInitLoop n τ) samples).bestResult = some S →
        IsFeasiblePlacement N S ∧
          stationCount S = (cslpAlgRunSteps N (cslpAlgInitLoop n τ) samples).threshold := by
  suffices hgen : ∀ (st₀ : CSLPAlgLoop n),
      (∀ S, st₀.bestResult = some S → IsFeasiblePlacement N S ∧ stationCount S = st₀.threshold) →
      (cslpAlgRunSteps N st₀ samples).threshold ≤ st₀.threshold ∧
        ∀ S, (cslpAlgRunSteps N st₀ samples).bestResult = some S →
          IsFeasiblePlacement N S ∧
            stationCount S = (cslpAlgRunSteps N st₀ samples).threshold by
    exact hgen (cslpAlgInitLoop n τ) (fun _ h ↦ by cases h)
  induction samples with
  | nil =>
    intro st₀ hinv
    exact ⟨le_rfl, hinv⟩
  | cons p ps ih =>
    intro st₀ hinv
    have hstep := cslpAlgStep_feasible N st₀ p.1 p.2 hinv
    obtain ⟨hle_tail, hinv_tail⟩ := ih (cslpAlgStep N st₀ p.1 p.2) hstep
    exact ⟨hle_tail.trans (cslpAlgStep_threshold_le N st₀ p.1 p.2), hinv_tail⟩

private lemma sqrt_two_pow_eq (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma bernoulli_pow_ge {r : ℝ} (hr : 1 ≤ r) :
    ∀ n : ℕ, 1 + (n : ℝ) * (r - 1) ≤ r ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_pow_ge hr n
    have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdelta : 0 ≤ r - 1 := sub_nonneg.mpr hr
    have hstep : 1 + ((n + 1 : ℕ) : ℝ) * (r - 1) ≤ (1 + (n : ℝ) * (r - 1)) * r := by
      push_cast
      nlinarith [mul_nonneg hnn hdelta]
    exact hstep.trans (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith))

/-- **Asymptotic Disclosure (Section 1 line 95, Section 8 line 1187)**: `Real.sqrt ((2 : ℝ) ^ n)`
is not `O(1.4^n)` because `1.4 < √2 ≈ 1.4142`. -/
theorem sqrt_two_pow_not_bigO_one_point_four :
    ∀ C : ℝ, ∃ n : ℕ, C * (1.4 : ℝ) ^ n < Real.sqrt ((2 : ℝ) ^ n) := by
  intro C
  have hlt_sqrt : (1.4 : ℝ) < Real.sqrt 2 := by
    have hsq : (1.4 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  let r : ℝ := Real.sqrt 2 / 1.4
  have hr_gt : 1 < r := by
    dsimp only [r]
    exact (one_lt_div (by norm_num : (0 : ℝ) < 1.4)).mpr hlt_sqrt
  have hdelta : 0 < r - 1 := sub_pos.mpr hr_gt
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / (r - 1))
  have hC_lt_rn : C < r ^ n := by
    have hmul : max C 0 < (n : ℝ) * (r - 1) := (div_lt_iff₀ hdelta).mp hn
    have hmax : C ≤ max C 0 := le_max_left C 0
    linarith [bernoulli_pow_ge (le_of_lt hr_gt) n]
  refine ⟨n, ?_⟩
  have h14_pos : (0 : ℝ) < (1.4 : ℝ) ^ n := pow_pos (by norm_num) n
  have hhr : r ^ n * (1.4 : ℝ) ^ n = (Real.sqrt 2) ^ n := by
    dsimp only [r]
    rw [← mul_pow, div_mul_cancel₀ _ (by norm_num)]
  rw [sqrt_two_pow_eq n, ← hhr]
  exact mul_lt_mul_of_pos_right hC_lt_rn h14_pos

private lemma nat_sq_le_four_mul_two_pow : ∀ n : ℕ, n ^ 2 ≤ 4 * 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | n + 4 => by
    have ih := nat_sq_le_four_mul_two_pow (n + 3)
    have hsq : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
      calc (n + 4) ^ 2 ≤ (n + 4) ^ 2 + (n ^ 2 + 4 * n + 2) := Nat.le_add_right _ _
        _ = 2 * (n + 3) ^ 2 := by ring
    calc (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := hsq
      _ ≤ 2 * (4 * 2 ^ (n + 3)) := Nat.mul_le_mul_left 2 ih
      _ = 4 * 2 ^ (n + 4) := by rw [pow_succ']; ring

/-- Exact `Θ((√2)^n)` sandwich bound for `cslpRuntimeBudget n` across all `n : ℕ`. -/
theorem cslpRuntimeBudget_theta_sqrt_two (n : ℕ) :
    22.5 * (Real.sqrt 2) ^ n ≤ cslpRuntimeBudget n ∧
      cslpRuntimeBudget n ≤ 25.3 * (Real.sqrt 2) ^ n := by
  have hsqrt := sqrt_two_pow_eq n
  have hn_sq : (n : ℝ) ^ 2 ≤ (2 * (Real.sqrt 2) ^ n) ^ 2 := by
    have hnat : ((n ^ 2 : ℕ) : ℝ) ≤ ((4 * 2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast nat_sq_le_four_mul_two_pow n
    have hpow : (Real.sqrt 2 ^ n) ^ 2 = (2 : ℝ) ^ n := by
      rw [← hsqrt, Real.sq_sqrt (by positivity)]
    calc (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((4 * 2 ^ n : ℕ) : ℝ) := hnat
      _ = 4 * (2 : ℝ) ^ n := by push_cast; ring
      _ = (2 * (Real.sqrt 2) ^ n) ^ 2 := by rw [mul_pow, hpow]; norm_num
  have hn_le : (n : ℝ) ≤ 2 * (Real.sqrt 2) ^ n := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n, pow_nonneg (Real.sqrt_nonneg 2) n]
  dsimp [cslpRuntimeBudget]
  rw [hsqrt]
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩

/-- Concrete non-vacuity witness on the four-node corridor (`corridorNetwork`, threshold `τ = 3`):
optimal placement `![false, true, true, false]` is marked by `cslpMarkedPredicate`, gives positive
marked count, and strictly lowers the Algorithm 3 threshold from `3` to `2`. -/
theorem corridor_cslp_circuit_and_alg_witness :
    cslpMarkedPredicate corridorNetwork 3 ![false, true, true, false] = true ∧
      0 < groverMarkedCount (cslpMarkedPredicate corridorNetwork 3) ∧
      (cslpAlgStep corridorNetwork (cslpAlgInitLoop 4 3) 0
        ![false, true, true, false]).threshold = 2 ∧
      (cslpAlgStep corridorNetwork (cslpAlgInitLoop 4 3) 0
        ![false, true, true, false]).bestResult = some ![false, true, true, false] := by
  have hfeas : IsFeasiblePlacement corridorNetwork ![false, true, true, false] :=
    (isOptimalPlacement_iff.mp corridor_optimal_stationCount_eq_two.1).1
  have hcnt : stationCount ![false, true, true, false] = 2 :=
    corridor_optimal_stationCount_eq_two.2.2
  have hmark : cslpMarkedPredicate corridorNetwork 3 ![false, true, true, false] = true :=
    cslpMarkedPredicate_eq_true_iff.mpr ⟨hfeas, by omega⟩
  have hpos : 0 < groverMarkedCount (cslpMarkedPredicate corridorNetwork 3) := by
    by_contra hzero
    have h0 : groverMarkedCount (cslpMarkedPredicate corridorNetwork 3) = 0 := by omega
    have hprob := groverUniformState_sol_prob (α := Fin 4 → Bool)
      (cslpMarkedPredicate corridorNetwork 3)
    rw [h0, Nat.cast_zero, zero_div] at hprob
    have hmem : (![false, true, true, false] : Fin 4 → Bool) ∈
        Finset.univ.filter (fun x ↦ cslpMarkedPredicate corridorNetwork 3 x = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmark⟩
    have hle : bornProb (groverUniformState (Fin 4 → Bool)) ![false, true, true, false] ≤
        ∑ x ∈ Finset.univ.filter (fun x ↦ cslpMarkedPredicate corridorNetwork 3 x = true),
          bornProb (groverUniformState (Fin 4 → Bool)) x :=
      Finset.single_le_sum (fun x _ ↦ bornProb_nonneg _ x) hmem
    rw [hprob] at hle
    have hterm : bornProb (groverUniformState (Fin 4 → Bool)) ![false, true, true, false] =
        (16 : ℝ)⁻¹ := by
      rw [bornProb_apply, groverUniformState_apply, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
      simp [Fintype.card_bool, Fintype.card_fin]
    linarith
  refine ⟨hmark, hpos, ?_, ?_⟩
  · dsimp [cslpAlgStep, cslpAlgInitLoop]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmark h)]
    exact hcnt
  · dsimp [cslpAlgStep, cslpAlgInitLoop]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmark h)]

end Papers.arxiv_2410_16231
