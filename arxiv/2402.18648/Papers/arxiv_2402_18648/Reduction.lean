module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18648.DisjointnessBound
public import Papers.arxiv_2402_18648.FBB84
public import Papers.arxiv_2402_18648.FRouting
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction from `f`-BB84 and `f`-routing to `SMP*` and explicit gate lower bounds (Section 5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of `arXiv:2402.18648` ("Linear gate bounds against
natural functions for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex
May), unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.GateSet4` and `standardGate4Set`: four-element unitary gate sets on
  `q` qubits, instantiated concretely by `{T, X, Z, CNOT}` (Section 5.1, L1054).
* `Papers.arxiv_2402_18648.AdaptiveCircuit` and `OpTranscript`: adaptive local quantum circuits
  with arbitrary classical processing conditioned on mid-circuit computational-basis measurements.
* `Papers.arxiv_2402_18648.PVProtocol`: operational first-round position-verification protocol
  with shared entangled resource, adaptive local circuits, and qubit wire partition `M × M'`.
* `Papers.arxiv_2402_18648.PVProtocol.IsFRoutingCorrect` and `PVProtocol.IsFBB84Correct`:
  un-averaged operational correctness definitions matching Section 5.1 (L1088-1108).

## Main results

* `Papers.arxiv_2402_18648.frouting_reduction_to_smpStar` and `fbb84_reduction_to_smpStar`:
  **Theorem (`thm:reduction`, Eq. `eq:fRgatelowerbound`, L1064-1109)**:
  `SMP*_{(ε / ε₀, δ)}(f) ≤ (log₂ q + 1) (2 C_G + C_M)` for `ε₀ = √3 / 4` (`f`-routing) and
  `ε₀ = 0.11` (`f`-BB84), plus measurement-free versions achieving `SMP*_{(0, δ)}(f)`.
* `Papers.arxiv_2402_18648.frouting_ip_gate_lower_bound` and `fbb84_ip_gate_lower_bound`:
  repaired **Theorem (`eq:fRgatelowerboundexplicit`, L1149-1156)** with the composed effective
  error `ε'' = δ + (1 - δ) (ε / ε₀) < 1 / 2`, plus measurement-free versions with `ε' = δ < 1 / 2`
  and sharpness witness `frouting_ip_half_fraction_zero_gates` at `δ = 1 / 2`.
* `Papers.arxiv_2402_18648.frouting_disj_uniform_counterexample` and
  `fbb84_disj_uniform_counterexample`: uniform-distribution counterexamples to the Disjointness
  Corollary (L1160-1167) for fixed `δ > 0`.
* `Papers.arxiv_2402_18648.frouting_disj_worst_gate_lower_bound` and
  `fbb84_disj_worst_gate_lower_bound`: sharp repaired worst-case (`δ = 0`) `Ω(√n)` lower bounds
  for `Disj_n`.
* `Papers.arxiv_2402_18648.pvProtocol_nonvacuity_witness`: unconditional non-degenerate
  joint-hypothesis witness on `n = 2`, `q = 2` with nontrivial entanglement, gates, and
  measurements.
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Four-element unitary gate sets (`{T, X, Z, CNOT}`) and single-qubit measurements -/

section GateModel

/-- A four-element set of unitary gates on `q` qubits indexed by `(g : Fin 4, i j : Fin q)`
(Section 5.1, L1054 & L1065). -/
structure GateSet4 (q : ℕ) where
  /-- Unitary matrix for gate index `g` acting on wires `(i, j)`. -/
  mat : Fin 4 → Fin q → Fin q → Matrix (BitString q) (BitString q) ℂ
  /-- Every gate in the set is unitary. -/
  isUnitary : ∀ g i j, mat g i j ∈ unitaryGroup (BitString q) ℂ

/-- Single-qubit `T` phase `e^{iπ/4} = (1 + i) / √2`. -/
@[expose] noncomputable def tPhase : ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) + ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I

private theorem star_tPhase_mul_self : star tPhase * tPhase = 1 := by
  have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
  simp only [tPhase, star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  calc
    (((Real.sqrt 2)⁻¹ : ℝ) + ((Real.sqrt 2)⁻¹ : ℝ) * -Complex.I) *
        (((Real.sqrt 2)⁻¹ : ℝ) + ((Real.sqrt 2)⁻¹ : ℝ) * Complex.I)
        = (1 - Complex.I ^ 2) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) := by ring
    _ = 1 := by rw [Complex.I_sq, h1]; norm_num

private theorem permMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Matrix.of fun a b : α => if a = σ b then (1 : ℂ) else 0) ∈ unitaryGroup α ℂ := by
  rw [mem_unitaryGroup_iff']
  ext a b
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ a)]
  · simp [σ.injective.eq_iff]
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete unitary matrices for `{T, X, Z, CNOT}` on `q` qubits (Section 5.1, L1054):
`0 ↦ T_i`, `1 ↦ X_i`, `2 ↦ Z_i`, `3 ↦ CNOT_{i → j}` (identity if `i = j`). -/
@[expose] noncomputable def standardGate4Matrix (q : ℕ) (g : Fin 4) (i j : Fin q) :
    Matrix (BitString q) (BitString q) ℂ :=
  match g.val with
  | 0 => diagonal fun s => if s i then tPhase else 1
  | 1 => Matrix.of fun a b => if a = Function.update b i (!b i) then 1 else 0
  | 2 => diagonal fun s => if s i then -1 else 1
  | _ =>
      if i = j then 1
      else Matrix.of fun a b => if a = Function.update b j (xor (b j) (b i)) then 1 else 0

/-- The standard four-element gate set `{T, X, Z, CNOT}` on `q` qubits (Section 5.1, L1054). -/
@[expose] noncomputable def standardGate4Set (q : ℕ) : GateSet4 q where
  mat := standardGate4Matrix q
  isUnitary := fun g i j => by
    fin_cases g
    · rw [mem_unitaryGroup_iff']
      simp only [standardGate4Matrix]
      rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      ext a b
      simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases hab : a = b
      · subst hab
        cases a i
        · simp
        · simpa [Complex.star_def] using star_tPhase_mul_self
      · simp [hab]
    · rw [standardGate4Matrix]
      let σ : Equiv.Perm (BitString q) :=
        { toFun := fun b => Function.update b i (!b i)
          invFun := fun b => Function.update b i (!b i)
          left_inv := fun b => by
            funext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun b => by
            funext k; by_cases hk : k = i <;> simp [hk] }
      exact permMatrix_mem_unitaryGroup σ
    · rw [mem_unitaryGroup_iff']
      simp only [standardGate4Matrix]
      rw [Matrix.star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
      ext a b
      simp only [diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases hab : a = b
      · subst hab; cases a i <;> simp
      · simp [hab]
    · rw [standardGate4Matrix]
      dsimp only
      split_ifs with hij
      · exact one_mem _
      · let σ : Equiv.Perm (BitString q) :=
          { toFun := fun b => Function.update b j (xor (b j) (b i))
            invFun := fun b => Function.update b j (xor (b j) (b i))
            left_inv := fun b => by
              funext k
              by_cases hk : k = j
              · subst hk
                simp only [Function.update_self, Function.update_of_ne hij]
                cases b k <;> cases b i <;> rfl
              · simp [hk]
            right_inv := fun b => by
              funext k
              by_cases hk : k = j
              · subst hk
                simp only [Function.update_self, Function.update_of_ne hij]
                cases b k <;> cases b i <;> rfl
              · simp [hk] }
        exact permMatrix_mem_unitaryGroup σ

/-- The `X` gate entry (`g = 1`) in `standardGate4Matrix` flips bit `i`. -/
theorem standardGate4Matrix_one (q : ℕ) (i j : Fin q) :
    standardGate4Matrix q 1 i j =
      Matrix.of fun a b => if a = Function.update b i (!b i) then 1 else 0 :=
  rfl

/-- Matrix projector of `standardGate4Set` agrees with `standardGate4Matrix`. -/
theorem standardGate4Set_mat (q : ℕ) :
    (standardGate4Set q).mat = standardGate4Matrix q :=
  rfl

/-- Single-qubit computational-basis measurement projector on wire `i` with outcome `b`
(Section 5.1, L1054 & L1065). -/
@[expose] noncomputable def measProj (q : ℕ) (i : Fin q) (b : Bool) :
    Matrix (BitString q) (BitString q) ℂ :=
  diagonal fun s => if s i = b then 1 else 0

/-- Matrix entry formula for `measProj q i b`. -/
theorem measProj_apply (q : ℕ) (i : Fin q) (b : Bool) (a c : BitString q) :
    measProj q i b a c = if a = c then (if a i = b then 1 else 0) else 0 := by
  simp [measProj, diagonal_apply]

/-- `measProj q i b` is Hermitian. -/
theorem measProj_conjTranspose (q : ℕ) (i : Fin q) (b : Bool) :
    (measProj q i b)ᴴ = measProj q i b := by
  ext a c
  simp only [measProj, conjTranspose_apply, diagonal_apply]
  by_cases h : a = c
  · subst h; split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- `measProj q i b` is a projection: `Pᴴ P = P`. -/
theorem measProj_conjTranspose_mul_self (q : ℕ) (i : Fin q) (b : Bool) :
    (measProj q i b)ᴴ * measProj q i b = measProj q i b := by
  rw [measProj_conjTranspose, measProj, diagonal_mul_diagonal]
  congr 1; funext s; split_ifs <;> simp

/-- Completeness of computational-basis measurement on wire `i`: `P₀ + P₁ = 1`. -/
theorem sum_measProj (q : ℕ) (i : Fin q) :
    measProj q i false + measProj q i true = 1 := by
  ext a c
  simp only [measProj, Matrix.add_apply, diagonal_apply, Matrix.one_apply]
  by_cases h : a = c
  · subst h; cases a i <;> simp
  · simp [h]

/-! ### Adaptive quantum circuits with unbounded classical processing -/

/-- Operation kind at each step of a local quantum circuit: a 4-set gate or a single-qubit
computational-basis measurement. -/
inductive OpKind : Type
  | gate
  | meas
  deriving DecidableEq

namespace OpKind

/-- Number of gate steps in a schedule. -/
@[expose] def countGates : List OpKind → ℕ
  | [] => 0
  | .gate :: s => countGates s + 1
  | .meas :: s => countGates s

/-- Number of measurement steps in a schedule. -/
@[expose] def countMeas : List OpKind → ℕ
  | [] => 0
  | .gate :: s => countMeas s
  | .meas :: s => countMeas s + 1

end OpKind

/-- Transcript record for a single step: `(g, i, j) ∈ Fin 4 × Fin q × Fin q` for a gate, or
`(i, b) ∈ Fin q × Bool` for a single-qubit measurement (Section 5.1, L1082-1083). -/
@[expose] def OpStep (q : ℕ) : OpKind → Type
  | .gate => Fin 4 × Fin q × Fin q
  | .meas => Fin q × Bool

instance instFintypeOpStep (q : ℕ) : (k : OpKind) → Fintype (OpStep q k)
  | .gate => inferInstanceAs (Fintype (Fin 4 × Fin q × Fin q))
  | .meas => inferInstanceAs (Fintype (Fin q × Bool))

instance instDecidableEqOpStep (q : ℕ) : (k : OpKind) → DecidableEq (OpStep q k)
  | .gate => inferInstanceAs (DecidableEq (Fin 4 × Fin q × Fin q))
  | .meas => inferInstanceAs (DecidableEq (Fin q × Bool))

/-- Full classical transcript of gate choices, locations, and measurement outcomes along a
schedule `s` (Section 5.1, L1079-1084). -/
@[expose] def OpTranscript (q : ℕ) : List OpKind → Type
  | [] => Unit
  | k :: s => OpStep q k × OpTranscript q s

instance instFintypeOpTranscript (q : ℕ) : (s : List OpKind) → Fintype (OpTranscript q s)
  | [] => inferInstanceAs (Fintype Unit)
  | k :: s =>
      let _ : Fintype (OpTranscript q s) := instFintypeOpTranscript q s
      inferInstanceAs (Fintype (OpStep q k × OpTranscript q s))

instance instDecidableEqOpTranscript (q : ℕ) : (s : List OpKind) → DecidableEq (OpTranscript q s)
  | [] => inferInstanceAs (DecidableEq Unit)
  | k :: s =>
      let _ : DecidableEq (OpTranscript q s) := instDecidableEqOpTranscript q s
      inferInstanceAs (DecidableEq (OpStep q k × OpTranscript q s))

/-- Sum over empty-schedule transcripts evaluates at `()`. -/
theorem sum_opTranscript_nil {q : ℕ} {α : Type*} [AddCommMonoid α]
    (f : OpTranscript q [] → α) :
    ∑ τ : OpTranscript q [], f τ = f () := by
  have heq : instFintypeOpTranscript q [] = inferInstanceAs (Fintype Unit) :=
    Subsingleton.elim _ _
  change @Finset.sum Unit α _ (@Finset.univ Unit (instFintypeOpTranscript q [])) f = f ()
  rw [heq]
  exact Fintype.sum_unique fun u : Unit => f u

/-- Sum over cons-schedule transcripts splits into head step and tail. -/
theorem sum_opTranscript_cons {q : ℕ} {α : Type*} [AddCommMonoid α]
    (k : OpKind) (s : List OpKind) (f : OpTranscript q (k :: s) → α) :
    ∑ τ : OpTranscript q (k :: s), f τ =
      ∑ step : OpStep q k, ∑ rest : OpTranscript q s, f (step, rest) := by
  let _ : Fintype (OpTranscript q s) := instFintypeOpTranscript q s
  have heq : instFintypeOpTranscript q (k :: s) =
      inferInstanceAs (Fintype (OpStep q k × OpTranscript q s)) :=
    Subsingleton.elim _ _
  change @Finset.sum (OpStep q k × OpTranscript q s) α _
    (@Finset.univ _ (instFintypeOpTranscript q (k :: s))) f = _
  rw [heq]
  exact Fintype.sum_prod_type (f := f)

/-- Exact transcript alphabet cardinality:
`|OpTranscript q s| = (2 q)^(2 C_G + C_M)` (Section 5.1, L1082-1084). -/
theorem card_opTranscript (q : ℕ) :
    ∀ s : List OpKind,
      Fintype.card (OpTranscript q s) =
        (2 * q) ^ (2 * OpKind.countGates s + OpKind.countMeas s)
  | [] => by
      have heq : instFintypeOpTranscript q [] = inferInstanceAs (Fintype Unit) :=
        Subsingleton.elim _ _
      change @Fintype.card Unit (instFintypeOpTranscript q []) = _
      rw [heq]; simp only [OpKind.countGates, OpKind.countMeas, mul_zero, add_zero, pow_zero]
      rfl
  | .gate :: s => by
      let _ : Fintype (OpTranscript q s) := instFintypeOpTranscript q s
      have heq : instFintypeOpTranscript q (.gate :: s) =
          inferInstanceAs (Fintype (OpStep q .gate × OpTranscript q s)) :=
        Subsingleton.elim _ _
      have hcard : Fintype.card (OpTranscript q (.gate :: s)) =
          Fintype.card (OpStep q .gate) * Fintype.card (OpTranscript q s) := by
        rw [heq]; exact Fintype.card_prod _ _
      have hstep : Fintype.card (OpStep q .gate) = (2 * q) ^ 2 := by
        have h1 : Fintype.card (Fin 4 × Fin q × Fin q) = 4 * (q * q) := by
          simp [Fintype.card_prod]
        change Fintype.card (Fin 4 × Fin q × Fin q) = _
        rw [h1]; ring
      rw [hcard, hstep, card_opTranscript q s, OpKind.countGates, OpKind.countMeas, ← pow_add]
      congr 1; omega
  | .meas :: s => by
      let _ : Fintype (OpTranscript q s) := instFintypeOpTranscript q s
      have heq : instFintypeOpTranscript q (.meas :: s) =
          inferInstanceAs (Fintype (OpStep q .meas × OpTranscript q s)) :=
        Subsingleton.elim _ _
      have hcard : Fintype.card (OpTranscript q (.meas :: s)) =
          Fintype.card (OpStep q .meas) * Fintype.card (OpTranscript q s) := by
        rw [heq]; exact Fintype.card_prod _ _
      have hstep : Fintype.card (OpStep q .meas) = 2 * q := by
        have h1 : Fintype.card (Fin q × Bool) = q * 2 := by simp [Fintype.card_prod]
        change Fintype.card (Fin q × Bool) = _
        rw [h1]; ring
      rw [hcard, hstep, card_opTranscript q s, OpKind.countGates, OpKind.countMeas]
      rw [show 2 * OpKind.countGates s + (OpKind.countMeas s + 1) =
        (2 * OpKind.countGates s + OpKind.countMeas s) + 1 by omega, pow_succ, mul_comm]

/-- Exact bit-length of a transcript:
`log₂ |OpTranscript q s| = (log₂ q + 1) * (2 C_G + C_M)` (Section 5.1, L1082-1084). -/
theorem logb_card_opTranscript {q : ℕ} (hq : 1 ≤ q) (s : List OpKind) :
    Real.logb 2 (Fintype.card (OpTranscript q s) : ℝ) =
      (Real.logb 2 (q : ℝ) + 1) *
        (2 * (OpKind.countGates s : ℝ) + (OpKind.countMeas s : ℝ)) := by
  rw [card_opTranscript]
  push_cast
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
    Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

/-- An adaptive local quantum circuit on `q` qubits following schedule `s`, where every subsequent
gate choice, gate location, and measurement location may depend arbitrarily on all prior
measurement outcomes (Section 5.1, L1054-1057). -/
inductive AdaptiveCircuit (q : ℕ) : List OpKind → Type
  | nil : AdaptiveCircuit q []
  | gate {s : List OpKind} (g : Fin 4) (i j : Fin q) (next : AdaptiveCircuit q s) :
      AdaptiveCircuit q (.gate :: s)
  | meas {s : List OpKind} (i : Fin q) (next : Bool → AdaptiveCircuit q s) :
      AdaptiveCircuit q (.meas :: s)

/-- Whether a transcript `τ` is consistent with executing the adaptive circuit `c`. -/
@[expose] def AdaptiveCircuit.Matches {q : ℕ} : {s : List OpKind} →
    AdaptiveCircuit q s → OpTranscript q s → Bool
  | [], .nil, () => true
  | .gate :: _, .gate g i j next, ((g', i', j'), rest) =>
      decide ((g, i, j) = (g', i', j')) && next.Matches rest
  | .meas :: _, .meas i next, ((i', b), rest) =>
      decide (i = i') && (next b).Matches rest

/-- Measurement step matching equation for `AdaptiveCircuit.Matches`. -/
theorem AdaptiveCircuit.matches_meas {q : ℕ} {s : List OpKind} (i : Fin q)
    (next : Bool → AdaptiveCircuit q s) (i' : Fin q) (b : Bool) (rest : OpTranscript q s) :
    (AdaptiveCircuit.meas i next).Matches ((i', b), rest) =
      (decide (i = i') && (next b).Matches rest) :=
  rfl

/-- Circuit-independent Kraus operator associated to a transcript `τ` (computed by the referee
from `τ` alone without knowing `x` or `y`, Section 5.1, L1080). -/
@[expose] noncomputable def transcriptOp {q : ℕ} (G : GateSet4 q) :
    (s : List OpKind) → OpTranscript q s → Matrix (BitString q) (BitString q) ℂ
  | [], () => 1
  | .gate :: s, ((g, i, j), rest) => transcriptOp G s rest * G.mat g i j
  | .meas :: s, ((i, b), rest) => transcriptOp G s rest * measProj q i b

/-- Empty transcript yields the identity Kraus operator. -/
theorem transcriptOp_nil {q : ℕ} (G : GateSet4 q) :
    transcriptOp G [] () = 1 :=
  rfl

/-- Gate step recursion for `transcriptOp`. -/
theorem transcriptOp_cons_gate {q : ℕ} (G : GateSet4 q) {s : List OpKind}
    (g : Fin 4) (i j : Fin q) (rest : OpTranscript q s) :
    transcriptOp G (.gate :: s) ((g, i, j), rest) = transcriptOp G s rest * G.mat g i j :=
  rfl

/-- Measurement step recursion for `transcriptOp`. -/
theorem transcriptOp_cons_meas {q : ℕ} (G : GateSet4 q) {s : List OpKind}
    (i : Fin q) (b : Bool) (rest : OpTranscript q s) :
    transcriptOp G (.meas :: s) ((i, b), rest) = transcriptOp G s rest * measProj q i b :=
  rfl

/-- Kraus operator of adaptive circuit `c` for transcript `τ`: equals `transcriptOp G s τ` when
`c.Matches τ` and `0` otherwise. -/
noncomputable def krausOp {q : ℕ} (G : GateSet4 q) {s : List OpKind}
    (c : AdaptiveCircuit q s) (τ : OpTranscript q s) :
    Matrix (BitString q) (BitString q) ℂ :=
  if c.Matches τ then transcriptOp G s τ else 0

/-- Completeness of the transcript Kraus operators: `∑_τ K_τᴴ K_τ = 1`. -/
theorem sum_krausOp_conjTranspose_mul_self {q : ℕ} (G : GateSet4 q) :
    ∀ {s : List OpKind} (c : AdaptiveCircuit q s),
      ∑ τ : OpTranscript q s, (krausOp G c τ)ᴴ * krausOp G c τ = 1
  | [], .nil => by
      rw [sum_opTranscript_nil]
      simp [krausOp, AdaptiveCircuit.Matches, transcriptOp]
  | .gate :: s, .gate g i j next => by
      rw [sum_opTranscript_cons]
      change ∑ step : Fin 4 × Fin q × Fin q, ∑ rest : OpTranscript q s, _ = 1
      rw [Finset.sum_eq_single (g, i, j)]
      · have hterm (rest : OpTranscript q s) :
            (krausOp G (.gate g i j next) ((g, i, j), rest))ᴴ *
              krausOp G (.gate g i j next) ((g, i, j), rest) =
            (G.mat g i j)ᴴ * ((krausOp G next rest)ᴴ * krausOp G next rest) * G.mat g i j := by
          simp only [krausOp, AdaptiveCircuit.Matches, decide_true, Bool.true_and, transcriptOp]
          cases next.Matches rest
          · simp
          · simp [conjTranspose_mul, Matrix.mul_assoc]
        simp_rw [hterm]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_krausOp_conjTranspose_mul_self G next,
          Matrix.mul_one]
        exact (mem_unitaryGroup_iff').mp (G.isUnitary g i j)
      · intro step _ hne
        refine Finset.sum_eq_zero fun rest _ => ?_
        rcases step with ⟨g', i', j'⟩
        have hneq : (g, i, j) ≠ (g', i', j') := hne.symm
        simp [krausOp, AdaptiveCircuit.Matches, hneq]
      · intro h; exact absurd (Finset.mem_univ _) h
  | .meas :: s, .meas i next => by
      rw [sum_opTranscript_cons]
      change ∑ step : Fin q × Bool, _ = 1
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i]
      · have hbranch (b : Bool) :
            ∑ rest : OpTranscript q s,
              (krausOp G (.meas i next) ((i, b), rest))ᴴ *
                krausOp G (.meas i next) ((i, b), rest) =
            measProj q i b := by
          have hterm (rest : OpTranscript q s) :
              (krausOp G (.meas i next) ((i, b), rest))ᴴ *
                krausOp G (.meas i next) ((i, b), rest) =
              (measProj q i b)ᴴ * ((krausOp G (next b) rest)ᴴ * krausOp G (next b) rest) *
                measProj q i b := by
            simp only [krausOp, AdaptiveCircuit.Matches, decide_true, Bool.true_and, transcriptOp]
            cases (next b).Matches rest
            · simp
            · simp [conjTranspose_mul, Matrix.mul_assoc]
          simp_rw [hterm]
          rw [← Matrix.sum_mul, ← Matrix.mul_sum, sum_krausOp_conjTranspose_mul_self G (next b),
            Matrix.mul_one, measProj_conjTranspose_mul_self]
        simp_rw [hbranch]
        rw [Fintype.sum_bool, add_comm, sum_measProj]
      · intro i' _ hne
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun rest _ => ?_
        have hneq : i ≠ i' := hne.symm
        simp [krausOp, AdaptiveCircuit.Matches, hneq]
      · intro h; exact absurd (Finset.mem_univ _) h

/-- Local POVM induced by running an adaptive circuit `c` and outputting its full transcript `τ`. -/
noncomputable def AdaptiveCircuit.povm {q : ℕ} (G : GateSet4 q) {s : List OpKind}
    (c : AdaptiveCircuit q s) : POVM (OpTranscript q s) (BitString q) where
  effect τ := (krausOp G c τ)ᴴ * krausOp G c τ
  posSemidef τ := Matrix.posSemidef_conjTranspose_mul_self (krausOp G c τ)
  sum_effect := sum_krausOp_conjTranspose_mul_self G c

/-- A measurement-free circuit (`countMeas = 0`) matches a unique transcript `τ₀`. -/
private theorem exists_unique_matches_of_countMeas_eq_zero {q : ℕ} :
    ∀ {s : List OpKind} (c : AdaptiveCircuit q s), OpKind.countMeas s = 0 →
      ∃ τ₀ : OpTranscript q s, ∀ τ : OpTranscript q s, c.Matches τ = decide (τ = τ₀)
  | [], .nil, _ => ⟨(), fun () => rfl⟩
  | .gate :: s, .gate g i j next, hM => by
      have hM' : OpKind.countMeas s = 0 := hM
      obtain ⟨τ₀, hτ₀⟩ := exists_unique_matches_of_countMeas_eq_zero next hM'
      refine ⟨((g, i, j), τ₀), fun ⟨⟨g', i', j'⟩, rest⟩ => ?_⟩
      simp only [AdaptiveCircuit.Matches, hτ₀ rest]
      by_cases h1 : (g, i, j) = (g', i', j') <;> by_cases h2 : rest = τ₀
      · rcases h1 with ⟨rfl, rfl, rfl⟩; subst h2
        rw [decide_eq_true rfl, decide_eq_true rfl, Bool.true_and]
        exact (@decide_eq_true _
          (instDecidableEqOpTranscript q (.gate :: s) ((g, i, j), rest) ((g, i, j), rest))
          rfl).symm
      · rcases h1 with ⟨rfl, rfl, rfl⟩
        rw [decide_eq_true rfl, Bool.true_and, decide_eq_false h2, eq_comm, decide_eq_false_iff_not]
        exact fun h => h2 (congrArg (Prod.snd : OpStep q .gate × OpTranscript q s → _) h)
      · subst h2
        rw [decide_eq_false h1, Bool.false_and, eq_comm, decide_eq_false_iff_not]
        exact fun h => h1 (congrArg (Prod.fst : OpStep q .gate × OpTranscript q s → _) h).symm
      · rw [decide_eq_false h1, Bool.false_and, eq_comm, decide_eq_false_iff_not]
        exact fun h => h2 (congrArg (Prod.snd : OpStep q .gate × OpTranscript q s → _) h)
  | .meas :: s, .meas _ _, hM => by
      simp [OpKind.countMeas] at hM

end GateModel

/-! ### Operational position-verification protocol and reduction to `SMP*` -/

section PVProtocolSection

/-- Reindexing a square matrix preserves its trace. -/
theorem trace_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A : Matrix α α ℂ) :
    (reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, reindex_apply, submatrix_apply]
  exact e.symm.sum_comp (fun i => A i i)

/-- Reindexing commutes with matrix multiplication. -/
theorem reindex_mul {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (A B : Matrix α α ℂ) :
    reindex e e (A * B) = reindex e e A * reindex e e B := by
  ext i j
  simp only [reindex_apply, submatrix_apply, Matrix.mul_apply]
  exact (e.symm.sum_comp (fun k => A (e.symm i) k * B k (e.symm j))).symm

/-- Reindexing a density matrix by a bijection preserves `IsDensityMatrix`. -/
theorem isDensityMatrix_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) {ρ : Matrix α α ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (reindex e e ρ) :=
  ⟨by simpa only [reindex_apply] using hρ.posSemidef.submatrix e.symm,
    (trace_reindex e ρ).trans hρ.trace_eq_one⟩

/-- Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {α β : Type*} [Fintype α] [Fintype β]
    {ρ : Matrix α α ℂ} {σ : Matrix β β ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (ρ ⊗ₖ σ) :=
  ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
    rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩

/-- Computational-basis pure state `|a⟩⟨a|` (`Matrix.single a a 1`) is a density matrix. -/
theorem isDensityMatrix_single {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    IsDensityMatrix (Matrix.single a a (1 : ℂ)) := by
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩, ?_⟩
  · ext u v
    by_cases hu : u = a <;> by_cases hv : v = a <;> simp [hu, hv, Ne.symm]
  · simp only [dotProduct, mulVec, Pi.star_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [Complex.conj_mul', Complex.nonneg_iff]
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [Matrix.trace]

/-- Canonical decomposition of `BitString q` (`q ≥ 1`) into its input qubit `Q` (wire `0`) and
`q - 1` auxiliary resource qubits. -/
@[expose] def bitStringHeadEquiv {q : ℕ} (hq : 1 ≤ q) : BitString q ≃ Bool × BitString (q - 1) where
  toFun s := (s ⟨0, hq⟩, fun i => s ⟨i.1 + 1, by omega⟩)
  invFun p i := if h : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv s := by
    funext i
    by_cases h : i.1 = 0
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
    · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega)
  right_inv p := by
    ext
    · simp
    · simp

/-- Head bit of `(bitStringHeadEquiv (Nat.succ_pos m)).symm (b, c)` is `b`. -/
theorem bitStringHeadEquiv_symm_zero {m : ℕ} (b : Bool) (c : BitString m) :
    (bitStringHeadEquiv (Nat.succ_pos m)).symm (b, c) 0 = b :=
  rfl

/-- Tail bit `e.succ` of `(bitStringHeadEquiv (Nat.succ_pos m)).symm (b, c)` is `c e`. -/
theorem bitStringHeadEquiv_symm_succ {m : ℕ} (b : Bool) (c : BitString m) (e : Fin m) :
    (bitStringHeadEquiv (Nat.succ_pos m)).symm (b, c) e.succ = c e :=
  rfl

/-- Equivalence wiring `(R × Q) × (A_res × B)` to `R × (A_all × B)` for `q ≥ 1` qubits per side. -/
@[expose] def initRegisterEquiv {q : ℕ} (hq : 1 ≤ q) :
    (Bool × Bool) × (BitString (q - 1) × BitString q) ≃ Bool × (BitString q × BitString q) where
  toFun p := (p.1.1, ((bitStringHeadEquiv hq).symm (p.1.2, p.2.1), p.2.2))
  invFun p :=
    let h := bitStringHeadEquiv hq p.2.1
    ((p.1, h.1), (h.2, p.2.2))
  left_inv p := by
    rcases p with ⟨⟨r, q0⟩, ⟨a, b⟩⟩
    simp
  right_inv p := by
    rcases p with ⟨r, ⟨a, b⟩⟩
    simp

/-- Explicit inverse formula for `initRegisterEquiv`. -/
theorem initRegisterEquiv_symm_apply {q : ℕ} (hq : 1 ≤ q) (r : Bool) (a b : BitString q) :
    (initRegisterEquiv hq).symm (r, (a, b)) =
      ((r, a ⟨0, hq⟩), (fun i : Fin (q - 1) => a ⟨i.1 + 1, by omega⟩, b)) :=
  rfl

/-- An operational first-round position-verification protocol (`f`-BB84 or `f`-routing) on `n`-bit
inputs with `q ≥ 1` qubits held by each of Alice and Bob, arbitrary shared entangled resource state,
adaptive local circuits over 4-element unitary gate sets and computational-basis measurements, and
a qubit routing partition `BitString q × BitString q ≃ M × M'` (Section 5.1, L1054-1095). -/
structure PVProtocol (n : ℕ) where
  /-- Number of qubits held by each party (`q ≥ 1`; Alice's wire `0` is the input qubit `Q`). -/
  q : ℕ
  /-- Each party holds at least one qubit (so Alice can hold `Q`). -/
  hq : 1 ≤ q
  /-- First-round output register sent to / kept on Alice's side (`M`). -/
  M : Type
  /-- First-round output register sent to / kept on Bob's side (`M'`). -/
  M' : Type
  /-- `M` is finite. -/
  instFintypeM : Fintype M
  /-- `M` has decidable equality. -/
  instDecidableEqM : DecidableEq M
  /-- `M'` is finite. -/
  instFintypeM' : Fintype M'
  /-- `M'` has decidable equality. -/
  instDecidableEqM' : DecidableEq M'
  /-- Fixed wire partition mapping Alice and Bob's `q + q` qubits to `M × M'`. -/
  routeEquiv : BitString q × BitString q ≃ M × M'
  /-- Shared entangled resource state on Alice's `q - 1` auxiliary qubits and Bob's `q` qubits. -/
  resource : Matrix (BitString (q - 1) × BitString q) (BitString (q - 1) × BitString q) ℂ
  /-- The shared resource is a valid density matrix. -/
  resource_isDensity : IsDensityMatrix resource
  /-- Alice's four-element unitary gate set (e.g. `{T, X, Z, CNOT}`). -/
  gateSetA : GateSet4 q
  /-- Bob's four-element unitary gate set (e.g. `{T, X, Z, CNOT}`). -/
  gateSetB : GateSet4 q
  /-- Schedule of Alice's local gates and single-qubit measurements. -/
  schedA : List OpKind
  /-- Schedule of Bob's local gates and single-qubit measurements. -/
  schedB : List OpKind
  /-- Alice's adaptive local circuit as a function of `x : BitString n`. -/
  aliceCircuit : BitString n → AdaptiveCircuit q schedA
  /-- Bob's adaptive local circuit as a function of `y : BitString n`. -/
  bobCircuit : BitString n → AdaptiveCircuit q schedB

attribute [instance] PVProtocol.instFintypeM PVProtocol.instDecidableEqM
  PVProtocol.instFintypeM' PVProtocol.instDecidableEqM'

namespace PVProtocol

variable {n : ℕ} (P : PVProtocol n)

/-- Total number of gates `C_G` applied by Alice and Bob. -/
@[expose] def numGates : ℕ := OpKind.countGates P.schedA + OpKind.countGates P.schedB

/-- Total number of single-qubit computational-basis measurements `C_M` performed by Alice and
Bob. -/
@[expose] def numMeas : ℕ := OpKind.countMeas P.schedA + OpKind.countMeas P.schedB

/-- Joint initial state `|Ψ⁺⟩⟨Ψ⁺|_{RQ} ⊗ ρ_{res}` on `R × (A × B)`. -/
@[expose] noncomputable def initState :
    Matrix (Bool × (BitString P.q × BitString P.q)) (Bool × (BitString P.q × BitString P.q)) ℂ :=
  reindex (initRegisterEquiv P.hq) (initRegisterEquiv P.hq) (pureState bell ⊗ₖ P.resource)

/-- Matrix entry formula for `P.initState`. -/
theorem initState_apply (r₁ r₂ : Bool) (a₁ b₁ a₂ b₂ : BitString P.q) :
    P.initState (r₁, (a₁, b₁)) (r₂, (a₂, b₂)) =
      pureState bell (r₁, a₁ ⟨0, P.hq⟩) (r₂, a₂ ⟨0, P.hq⟩) *
        P.resource (fun i : Fin (P.q - 1) => a₁ ⟨i.1 + 1, by omega⟩, b₁)
          (fun i : Fin (P.q - 1) => a₂ ⟨i.1 + 1, by omega⟩, b₂) := by
  simp [initState, reindex_apply, submatrix_apply, initRegisterEquiv, bitStringHeadEquiv,
    kroneckerMap_apply]

/-- `P.initState` is a valid density matrix. -/
theorem isDensityMatrix_initState : IsDensityMatrix P.initState :=
  isDensityMatrix_reindex (initRegisterEquiv P.hq)
    (isDensityMatrix_kronecker (isDensityMatrix_pureState norm_bell) P.resource_isDensity)

/-- Routing equivalence extended by identity on reference qubit `R`. -/
@[expose] def fullRouteEquiv : Bool × (BitString P.q × BitString P.q) ≃ Bool × (P.M × P.M') :=
  Equiv.prodCongr (Equiv.refl Bool) P.routeEquiv

/-- Unnormalized post-first-round state `ρ̃_{RMM'}(τ_A, τ_B)` computed by the referee from the
transcript pair `(τ_A, τ_B)` alone (Section 5.1, L1080). -/
@[expose] noncomputable def refUnnormState
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  let K : Matrix (Bool × (BitString P.q × BitString P.q))
      (Bool × (BitString P.q × BitString P.q)) ℂ :=
    (1 : Matrix Bool Bool ℂ) ⊗ₖ
      (transcriptOp P.gateSetA P.schedA τA ⊗ₖ transcriptOp P.gateSetB P.schedB τB)
  reindex P.fullRouteEquiv P.fullRouteEquiv (K * P.initState * Kᴴ)

/-- Explicit formula for `P.refUnnormState`. -/
theorem refUnnormState_eq
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    P.refUnnormState τA τB =
      reindex P.fullRouteEquiv P.fullRouteEquiv
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ
            (transcriptOp P.gateSetA P.schedA τA ⊗ₖ transcriptOp P.gateSetB P.schedB τB)) *
          P.initState *
          ((1 : Matrix Bool Bool ℂ) ⊗ₖ
            (transcriptOp P.gateSetA P.schedA τA ⊗ₖ transcriptOp P.gateSetB P.schedB τB))ᴴ) :=
  rfl

/-- `refUnnormState` is positive semidefinite. -/
theorem posSemidef_refUnnormState
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    (P.refUnnormState τA τB).PosSemidef := by
  have h1 : (((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (transcriptOp P.gateSetA P.schedA τA ⊗ₖ transcriptOp P.gateSetB P.schedB τB)) *
      P.initState *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ
        (transcriptOp P.gateSetA P.schedA τA ⊗ₖ
          transcriptOp P.gateSetB P.schedB τB))ᴴ).PosSemidef :=
    P.isDensityMatrix_initState.posSemidef.mul_mul_conjTranspose_same _
  simpa only [refUnnormState, reindex_apply] using h1.submatrix P.fullRouteEquiv.symm

/-- Referee-computed trace `tr(ρ̃_{RMM'}(τ_A, τ_B))` of a transcript pair. -/
@[expose] noncomputable def refProb
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) : ℝ :=
  (P.refUnnormState τA τB).trace.re

/-- Trace formula for `P.refProb`. -/
theorem refProb_eq
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    P.refProb τA τB = (P.refUnnormState τA τB).trace.re :=
  rfl

/-- `refProb` is nonnegative. -/
theorem refProb_nonneg
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    0 ≤ P.refProb τA τB :=
  (Complex.nonneg_iff.mp (P.posSemidef_refUnnormState τA τB).trace_nonneg).1

/-- Complex trace of `refUnnormState` equals `refProb` coerced to `ℂ`. -/
theorem trace_refUnnormState_eq_ofReal
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    ((P.refProb τA τB : ℝ) : ℂ) = (P.refUnnormState τA τB).trace := by
  have hnn := (P.posSemidef_refUnnormState τA τB).trace_nonneg
  exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hnn).2)

/-- Dummy fallback density matrix on `Bool × (P.M × P.M')` used on zero-probability transcripts. -/
@[expose] noncomputable def fallbackState :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  let m0 : P.M × P.M' := P.routeEquiv (fun _ => false, fun _ => false)
  Matrix.single (false, m0) (false, m0) 1

private theorem isDensityMatrix_fallbackState : IsDensityMatrix P.fallbackState :=
  isDensityMatrix_single _

/-- Normalized conditional post-first-round state `ρ_{RMM'}(τ_A, τ_B)` computed by the referee
from `(τ_A, τ_B)` alone (Section 5.1, L1080). -/
@[expose] noncomputable def refCondState
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    Matrix (Bool × (P.M × P.M')) (Bool × (P.M × P.M')) ℂ :=
  if 0 < P.refProb τA τB then (P.refProb τA τB)⁻¹ • P.refUnnormState τA τB else P.fallbackState

/-- Explicit conditional-state formula for `P.refCondState`. -/
theorem refCondState_eq
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    P.refCondState τA τB =
      if 0 < P.refProb τA τB then (P.refProb τA τB)⁻¹ • P.refUnnormState τA τB
      else P.fallbackState :=
  rfl

/-- `P.refCondState τA τB` is always a valid density matrix. -/
theorem isDensityMatrix_refCondState
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    IsDensityMatrix (P.refCondState τA τB) := by
  unfold refCondState
  split_ifs with hpos
  · refine ⟨(P.posSemidef_refUnnormState τA τB).smul (inv_nonneg.mpr hpos.le), ?_⟩
    rw [trace_smul, ← P.trace_refUnnormState_eq_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  · exact P.isDensityMatrix_fallbackState

/-- Transcript occurrence probability `p_{x, y}(τ_A, τ_B)` when Alice runs `aliceCircuit x` and
Bob runs `bobCircuit y`. -/
@[expose] noncomputable def prob (x y : BitString n)
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) : ℝ :=
  if (P.aliceCircuit x).Matches τA ∧ (P.bobCircuit y).Matches τB then P.refProb τA τB else 0

/-- Matching-gated probability formula for `P.prob`. -/
theorem prob_eq (x y : BitString n)
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    P.prob x y τA τB =
      if (P.aliceCircuit x).Matches τA ∧ (P.bobCircuit y).Matches τB then P.refProb τA τB
      else 0 :=
  rfl

/-- `P.prob x y τA τB` is nonnegative. -/
theorem prob_nonneg (x y : BitString n)
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    0 ≤ P.prob x y τA τB := by
  unfold prob
  split_ifs
  · exact P.refProb_nonneg τA τB
  · exact le_rfl

/-- Algebraic identity equating `P.prob x y τA τB` with the local Born probability on the reduced
bipartite state `tr_R(initState)`. -/
private theorem prob_eq_reduced_trace (x y : BitString n)
    (τA : OpTranscript P.q P.schedA) (τB : OpTranscript P.q P.schedB) :
    P.prob x y τA τB =
      ((((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
          ((P.bobCircuit y).povm P.gateSetB).effect τB) *
        partialTraceLeft P.initState).trace.re := by
  have htr_red (A : Matrix (BitString P.q) (BitString P.q) ℂ)
      (B : Matrix (BitString P.q) (BitString P.q) ℂ) :
      ((A ⊗ₖ B) * partialTraceLeft P.initState).trace =
        (((1 : Matrix Bool Bool ℂ) ⊗ₖ (A ⊗ₖ B)) * P.initState).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply]
    simp_rw [Finset.mul_sum]
    trans ∑ r : Bool, ∑ a₁ : BitString P.q, ∑ b₁ : BitString P.q,
        ∑ a₂ : BitString P.q, ∑ b₂ : BitString P.q,
          A a₁ a₂ * B b₁ b₂ * P.initState (r, (a₂, b₂)) (r, (a₁, b₁))
    · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (BitString P.q)))
        (t := (Finset.univ : Finset Bool))]
    · symm
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a₁ _ =>
        Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro r₂ _ hr₂; simp [Ne.symm hr₂]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [htr_red]
  unfold prob AdaptiveCircuit.povm krausOp
  dsimp only
  by_cases hM : (P.aliceCircuit x).Matches τA ∧ (P.bobCircuit y).Matches τB
  · rcases hM with ⟨hMA, hMB⟩
    simp only [hMA, hMB, and_self, ite_true]
    unfold refProb refUnnormState
    congr 1
    rw [trace_reindex, trace_mul_cycle]
    congr 1
    rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_kronecker, ← mul_kronecker_mul,
      Matrix.one_mul, ← mul_kronecker_mul]
  · simp only [hM, ite_false]
    have hor : (P.aliceCircuit x).Matches τA = false ∨ (P.bobCircuit y).Matches τB = false := by
      cases hA : (P.aliceCircuit x).Matches τA <;> cases hB : (P.bobCircuit y).Matches τB <;>
        simp_all
    rcases hor with hA | hB
    · simp [hA]
    · simp [hB]

/-- Transcript probabilities sum to `1` for every input pair `(x, y)`. -/
theorem sum_prob_eq_one (x y : BitString n) :
    ∑ τA : OpTranscript P.q P.schedA, ∑ τB : OpTranscript P.q P.schedB, P.prob x y τA τB = 1 := by
  simp_rw [P.prob_eq_reduced_trace]
  have hinner (τA : OpTranscript P.q P.schedA) :
      ∑ τB : OpTranscript P.q P.schedB,
        ((((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
            ((P.bobCircuit y).povm P.gateSetB).effect τB) *
          partialTraceLeft P.initState).trace.re =
      ((((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
          (1 : Matrix (BitString P.q) (BitString P.q) ℂ)) *
        partialTraceLeft P.initState).trace.re := by
    rw [← Complex.re_sum, ← trace_sum, ← Finset.sum_mul]
    congr 3
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rw [Matrix.sum_apply]
    simp only [kroneckerMap_apply, ← Finset.mul_sum, ← Matrix.sum_apply,
      ((P.bobCircuit y).povm P.gateSetB).sum_effect]
  have houter :
      ∑ τA : OpTranscript P.q P.schedA,
        ((((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
            (1 : Matrix (BitString P.q) (BitString P.q) ℂ)) *
          partialTraceLeft P.initState).trace =
      (partialTraceLeft P.initState).trace := by
    rw [← trace_sum, ← Finset.sum_mul]
    have hsum1 : ∑ τA : OpTranscript P.q P.schedA,
        ((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
          (1 : Matrix (BitString P.q) (BitString P.q) ℂ) = 1 := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [Matrix.sum_apply]
      simp only [kroneckerMap_apply, ← Finset.sum_mul, ← Matrix.sum_apply,
        ((P.aliceCircuit x).povm P.gateSetA).sum_effect, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : a₁ = a₂ <;> by_cases h2 : b₁ = b₂ <;> simp [h1, h2]
    rw [hsum1, Matrix.one_mul]
  have hstep :
      ∑ τA : OpTranscript P.q P.schedA, ∑ τB : OpTranscript P.q P.schedB,
        ((((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
            ((P.bobCircuit y).povm P.gateSetB).effect τB) *
          partialTraceLeft P.initState).trace.re =
      ((partialTraceLeft P.initState).trace).re := by
    simp_rw [hinner]
    rw [← Complex.re_sum, houter]
  rw [hstep, trace_partialTraceLeft, P.isDensityMatrix_initState.trace_eq_one, Complex.one_re]

/-- Induced `SMP*` protocol obtained by having Alice and Bob share `tr_R(initState)`, run their
adaptive circuits locally, and send their full transcripts `(τ_A, τ_B)` to the referee
(Section 5.1, L1073-1084). -/
noncomputable def toSMPProtocol
    (refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool) :
    EntangledSMPProtocol n :=
  let eQ : BitString P.q ≃ Fin (2 ^ P.q) := BitString.equivFin P.q
  let eAB : BitString P.q × BitString P.q ≃ Fin (2 ^ P.q) × Fin (2 ^ P.q) :=
    Equiv.prodCongr eQ eQ
  let eTA : OpTranscript P.q P.schedA ≃ Fin (Fintype.card (OpTranscript P.q P.schedA)) :=
    Fintype.equivFin (OpTranscript P.q P.schedA)
  let eTB : OpTranscript P.q P.schedB ≃ Fin (Fintype.card (OpTranscript P.q P.schedB)) :=
    Fintype.equivFin (OpTranscript P.q P.schedB)
  { dA := 2 ^ P.q
    dB := 2 ^ P.q
    state := reindex eAB eAB (partialTraceLeft P.initState)
    isDensity := isDensityMatrix_reindex eAB P.isDensityMatrix_initState.partialTraceLeft
    msgA := Fintype.card (OpTranscript P.q P.schedA)
    msgB := Fintype.card (OpTranscript P.q P.schedB)
    msgA_pos := by
      rw [card_opTranscript]; exact pow_pos (by have := P.hq; omega) _
    msgB_pos := by
      rw [card_opTranscript]; exact pow_pos (by have := P.hq; omega) _
    alicePOVM := fun x =>
      { effect := fun mA =>
          reindex eQ eQ (((P.aliceCircuit x).povm P.gateSetA).effect (eTA.symm mA))
        posSemidef := fun mA => by
          simpa only [reindex_apply] using
            (((P.aliceCircuit x).povm P.gateSetA).posSemidef (eTA.symm mA)).submatrix eQ.symm
        sum_effect := by
          rw [eTA.symm.sum_comp (fun τ =>
            reindex eQ eQ (((P.aliceCircuit x).povm P.gateSetA).effect τ))]
          ext i j
          rw [Matrix.sum_apply]
          simp only [reindex_apply, submatrix_apply, ← Matrix.sum_apply,
            ((P.aliceCircuit x).povm P.gateSetA).sum_effect, Matrix.one_apply,
            eQ.symm.injective.eq_iff] }
    bobPOVM := fun y =>
      { effect := fun mB => reindex eQ eQ (((P.bobCircuit y).povm P.gateSetB).effect (eTB.symm mB))
        posSemidef := fun mB => by
          simpa only [reindex_apply] using
            (((P.bobCircuit y).povm P.gateSetB).posSemidef (eTB.symm mB)).submatrix eQ.symm
        sum_effect := by
          rw [eTB.symm.sum_comp (fun τ =>
            reindex eQ eQ (((P.bobCircuit y).povm P.gateSetB).effect τ))]
          ext i j
          rw [Matrix.sum_apply]
          simp only [reindex_apply, submatrix_apply, ← Matrix.sum_apply,
            ((P.bobCircuit y).povm P.gateSetB).sum_effect, Matrix.one_apply,
            eQ.symm.injective.eq_iff] }
    referee := fun mA mB => PMF.pure (refereeFn (eTA.symm mA) (eTB.symm mB)) }

/-- Output probability of `P.toSMPProtocol refereeFn` equals the sum of `P.prob x y τA τB` over
transcripts where `refereeFn τA τB = b`. -/
theorem toSMPProtocol_outputProb
    (refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool)
    (x y : BitString n) (b : Bool) :
    (P.toSMPProtocol refereeFn).outputProb x y b =
      ∑ τA : OpTranscript P.q P.schedA, ∑ τB : OpTranscript P.q P.schedB,
        if refereeFn τA τB = b then P.prob x y τA τB else 0 := by
  let eQ : BitString P.q ≃ Fin (2 ^ P.q) := BitString.equivFin P.q
  let eAB : BitString P.q × BitString P.q ≃ Fin (2 ^ P.q) × Fin (2 ^ P.q) :=
    Equiv.prodCongr eQ eQ
  let eTA := Fintype.equivFin (OpTranscript P.q P.schedA)
  let eTB := Fintype.equivFin (OpTranscript P.q P.schedB)
  rw [EntangledSMPProtocol.outputProb_eq]
  simp_rw [EntangledSMPProtocol.jointProb_eq]
  unfold toSMPProtocol
  dsimp only
  refine Fintype.sum_equiv eTA.symm _ _ fun mA => ?_
  refine Fintype.sum_equiv eTB.symm _ _ fun mB => ?_
  generalize eTA.symm mA = τA
  generalize eTB.symm mB = τB
  have hjp :
      ((reindex eQ eQ (((P.aliceCircuit x).povm P.gateSetA).effect τA) ⊗ₖ
          reindex eQ eQ (((P.bobCircuit y).povm P.gateSetB).effect τB)) *
        reindex eAB eAB (partialTraceLeft P.initState)).trace.re =
      P.prob x y τA τB := by
    rw [P.prob_eq_reduced_trace]
    congr 1
    have hkron :
        reindex eQ eQ (((P.aliceCircuit x).povm P.gateSetA).effect τA) ⊗ₖ
          reindex eQ eQ (((P.bobCircuit y).povm P.gateSetB).effect τB) =
        reindex eAB eAB
          (((P.aliceCircuit x).povm P.gateSetA).effect τA ⊗ₖ
            ((P.bobCircuit y).povm P.gateSetB).effect τB) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [eAB, reindex_apply, kroneckerMap_apply]
    rw [hkron, ← reindex_mul, trace_reindex]
  rw [hjp]
  by_cases hrb : refereeFn τA τB = b
  · rw [hrb]; simp
  · have hne : b ≠ refereeFn τA τB := fun h => hrb h.symm
    simp [hrb, hne]

/-- Communication cost of `P.toSMPProtocol` is at most `(log₂ q + 1) (2 C_G + C_M)`
(Section 5.1, L1082-1084). -/
theorem toSMPProtocol_cost_le
    (refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool) :
    (P.toSMPProtocol refereeFn).cost ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  rw [EntangledSMPProtocol.cost_eq]
  unfold toSMPProtocol
  dsimp only
  rw [logb_card_opTranscript P.hq P.schedA, logb_card_opTranscript P.hq P.schedB]
  have hlog_nn : 0 ≤ Real.logb 2 (P.q : ℝ) + 1 := by
    have h1 : 0 ≤ Real.logb 2 (P.q : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast P.hq)
    linarith
  unfold numGates numMeas
  push_cast
  refine max_le ?_ ?_
  · exact mul_le_mul_of_nonneg_left (by
      linarith [Nat.cast_nonneg (α := ℝ) (OpKind.countGates P.schedB),
        Nat.cast_nonneg (α := ℝ) (OpKind.countMeas P.schedB)]) hlog_nn
  · exact mul_le_mul_of_nonneg_left (by
      linarith [Nat.cast_nonneg (α := ℝ) (OpKind.countGates P.schedA),
        Nat.cast_nonneg (α := ℝ) (OpKind.countMeas P.schedA)]) hlog_nn

/-! ### Operational `f`-routing and `f`-BB84 correctness definitions -/

/-- Operational `ε`-correctness of `P` for `f`-routing on input `(x, y)` with target bit `b`
(Section 5.1, L1088-1095): the second-round decoder receives both the quantum message (`M` or `M'`)
and the classical transcript `(τ_A, τ_B)`, and must produce `|Ψ⁺⟩_{RQ}` within purified distance `ε`
in the un-averaged mixed state. -/
@[expose] def IsFRoutingCorrectOn (x y : BitString n) (b : Bool) (ε : ℝ) : Prop :=
  match b with
  | false =>
      ∃ 𝒟 : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → QuantumChannel P.M Bool,
        purifiedDistance
          (∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
            (P.prob x y τ.1 τ.2 : ℂ) •
              (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).apply
                (traceOutThird (P.refCondState τ.1 τ.2)))
          (pureState bell) ≤ ε
  | true =>
      ∃ 𝒟 : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → QuantumChannel P.M' Bool,
        purifiedDistance
          (∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
            (P.prob x y τ.1 τ.2 : ℂ) •
              (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).apply
                (traceOutSecond (P.refCondState τ.1 τ.2)))
          (pureState bell) ≤ ε

/-- `P` completes `f`-routing `ε`-correctly on at least a `1 - δ` fraction of inputs
(Theorem `thm:reduction`, L1065). -/
@[expose] def IsFRoutingCorrect (f : BitString n → BitString n → Bool) (ε δ : ℝ) : Prop :=
  ∃ S : Finset (BitString n × BitString n),
    (1 - δ) * (2 : ℝ) ^ (2 * n) ≤ S.card ∧
    ∀ p ∈ S, P.IsFRoutingCorrectOn p.1 p.2 (f p.1 p.2) ε

/-- Operational `ε`-correctness of `P` for `f`-BB84 on input `(x, y)` in basis `q = f(x, y)`
(Definition `def:qubitfbb84` & Section 5.1, L1106-1108): the second-round POVMs on `M` and `M'`
may depend on the classical transcript `(τ_A, τ_B)` and must jointly guess the basis-`q` measurement
of `R` with probability at least `1 - ε`. -/
@[expose] def IsFBB84CorrectOn (x y : BitString n) (q : Bool) (ε : ℝ) : Prop :=
  ∃ (ΛM : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → POVM Bool P.M)
    (ΛM' : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → POVM Bool P.M'),
    1 - ε ≤ ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
      P.prob x y τ.1 τ.2 *
        fbb84SuccessProb (P.refCondState τ.1 τ.2) q (ΛM τ.1 τ.2) (ΛM' τ.1 τ.2)

/-- `P` completes `f`-BB84 `ε`-correctly on at least a `1 - δ` fraction of inputs
(Theorem `thm:reduction`, L1065). -/
@[expose] def IsFBB84Correct (f : BitString n → BitString n → Bool) (ε δ : ℝ) : Prop :=
  ∃ S : Finset (BitString n × BitString n),
    (1 - δ) * (2 : ℝ) ^ (2 * n) ≤ S.card ∧
    ∀ p ∈ S, P.IsFBB84CorrectOn p.1 p.2 (f p.1 p.2) ε

end PVProtocol

end PVProtocolSection

/-! ### Theorem `thm:reduction`: Reduction from `f`-routing and `f`-BB84 to `SMP*` -/

section ReductionTheorem

/-- Finite Markov inequality for nonnegative real random variables `X` under distribution `p`. -/
private theorem markov_success_prob {α : Type*} [Fintype α]
    {p X : α → ℝ} {ε θ : ℝ} {good : α → Prop} [DecidablePred good]
    (hp_nn : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (hX_nn : ∀ a, 0 ≤ X a) (hθ : 0 < θ) (hmean : ∑ a, p a * X a ≤ ε)
    (hgood : ∀ a, X a < θ → good a) :
    1 - ε / θ ≤ ∑ a, if good a then p a else 0 := by
  have hbad_le : θ * (∑ a, if ¬good a then p a else 0) ≤ ∑ a, p a * X a := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases hg : good a
    · simp only [hg, not_true_eq_false, ite_false, mul_zero]
      exact mul_nonneg (hp_nn a) (hX_nn a)
    · simp only [hg, not_false_eq_true, ite_true]
      have hge : θ ≤ X a := le_of_not_gt fun hlt => hg (hgood a hlt)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hge (hp_nn a)
  have hsplit : (∑ a, if good a then p a else 0) + (∑ a, if ¬good a then p a else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hp_sum]
    refine Finset.sum_congr rfl fun a _ => by by_cases hg : good a <;> simp [hg]
  have hbad_div : (∑ a, if ¬good a then p a else 0) ≤ ε / θ := by
    rw [le_div_iff₀ hθ, mul_comm]
    exact hbad_le.trans hmean
  linarith

/-- **Theorem (`thm:reduction`, Eq. `eq:fRgatelowerbound`, L1064-1109, `f`-routing case)**:
If an operational `f`-routing protocol `P` on `q` qubits per side is `ε`-correct on a
`1 - δ` fraction of inputs using `C_G` gates from a 4-element unitary gate set and `C_M`
single-qubit measurements, then
`SMP*_{(ε / (√3 / 4), δ)}(f) ≤ (log₂ q + 1) (2 C_G + C_M)`. -/
theorem frouting_reduction_to_smpStar {n : ℕ} (P : PVProtocol n)
    {f : BitString n → BitString n → Bool} {ε δ : ℝ}
    (hcorr : P.IsFRoutingCorrect f ε δ) :
    smpStarComplexity f (ε / (Real.sqrt 3 / 4)) δ ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  let θ : ℝ := Real.sqrt 3 / 4
  have hθ_pos : 0 < θ := by positivity
  let refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool :=
    fun τA τB => @decide (∃ ε' < θ, P.refCondState τA τB ∈ froutingSet1 ε')
      (Classical.propDecidable _)
  let Q : EntangledSMPProtocol n := P.toSMPProtocol refereeFn
  obtain ⟨S, hS_card, hS_corr⟩ := hcorr
  have hQ_corr : Q.IsCorrect f (ε / θ) δ := by
    refine ⟨S, hS_card, fun ⟨x, y⟩ hp => ?_⟩
    have hxy := hS_corr (x, y) hp
    dsimp only at hxy ⊢
    rw [P.toSMPProtocol_outputProb refereeFn x y (f x y)]
    rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
      OpTranscript P.q P.schedB =>
        if refereeFn τ.1 τ.2 = f x y then P.prob x y τ.1 τ.2 else 0)]
    have hp_sum : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
        P.prob x y τ.1 τ.2 = 1 := by
      rw [Fintype.sum_prod_type]; exact P.sum_prob_eq_one x y
    cases hf : f x y
    · -- `f x y = false`
      rw [hf] at hxy
      obtain ⟨𝒟, h𝒟⟩ := hxy
      have hmean : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
          P.prob x y τ.1 τ.2 * froutingError0 (P.refCondState τ.1 τ.2) (𝒟 τ.1 τ.2) ≤ ε := by
        simp_rw [froutingError0_eq]
        refine le_trans ?_ h𝒟
        exact sum_mul_purifiedDistance_pureState_le
          (Finset.univ : Finset (OpTranscript P.q P.schedA × OpTranscript P.q P.schedB))
          (fun τ => P.prob x y τ.1 τ.2) (fun τ _ => P.prob_nonneg x y τ.1 τ.2) hp_sum
          (fun τ => (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).apply
            (traceOutThird (P.refCondState τ.1 τ.2)))
          (fun τ _ => (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).isDensityMatrix_apply
            (isDensityMatrix_traceOutThird (P.isDensityMatrix_refCondState τ.1 τ.2)))
          norm_bell
      refine markov_success_prob (fun τ => P.prob_nonneg x y τ.1 τ.2) hp_sum
        (fun τ => purifiedDistance_nonneg _ _) hθ_pos hmean fun τ hlt => ?_
      have hmem0 : P.refCondState τ.1 τ.2 ∈
          froutingSet0 (froutingError0 (P.refCondState τ.1 τ.2) (𝒟 τ.1 τ.2)) :=
        ⟨P.isDensityMatrix_refCondState τ.1 τ.2, 𝒟 τ.1 τ.2, le_rfl⟩
      have hnot1 : ¬∃ ε' < θ, P.refCondState τ.1 τ.2 ∈ froutingSet1 ε' := by
        rintro ⟨ε', hε'_lt, hmem1⟩
        let εmax := max (froutingError0 (P.refCondState τ.1 τ.2) (𝒟 τ.1 τ.2)) ε'
        have hmax_lt : εmax < θ := max_lt hlt hε'_lt
        have h0' : P.refCondState τ.1 τ.2 ∈ froutingSet0 εmax :=
          ⟨hmem0.1, 𝒟 τ.1 τ.2, le_max_left _ _⟩
        have h1' : P.refCondState τ.1 τ.2 ∈ froutingSet1 εmax := by
          obtain ⟨hd, 𝒟', h𝒟'⟩ := hmem1
          exact ⟨hd, 𝒟', h𝒟'.trans (le_max_right _ _)⟩
        have hempty := frouting_disjoint_sets (M := P.M) (M' := P.M') hmax_lt
        have hcontra : P.refCondState τ.1 τ.2 ∈ (∅ : Set _) := hempty ▸ ⟨h0', h1'⟩
        exact hcontra
      simp [refereeFn, hnot1]
    · -- `f x y = true`
      rw [hf] at hxy
      obtain ⟨𝒟, h𝒟⟩ := hxy
      have hmean : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
          P.prob x y τ.1 τ.2 * froutingError1 (P.refCondState τ.1 τ.2) (𝒟 τ.1 τ.2) ≤ ε := by
        simp_rw [froutingError1_eq]
        refine le_trans ?_ h𝒟
        exact sum_mul_purifiedDistance_pureState_le
          (Finset.univ : Finset (OpTranscript P.q P.schedA × OpTranscript P.q P.schedB))
          (fun τ => P.prob x y τ.1 τ.2) (fun τ _ => P.prob_nonneg x y τ.1 τ.2) hp_sum
          (fun τ => (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).apply
            (traceOutSecond (P.refCondState τ.1 τ.2)))
          (fun τ _ => (QuantumChannel.idTensor Bool (𝒟 τ.1 τ.2)).isDensityMatrix_apply
            (isDensityMatrix_traceOutSecond (P.isDensityMatrix_refCondState τ.1 τ.2)))
          norm_bell
      refine markov_success_prob (fun τ => P.prob_nonneg x y τ.1 τ.2) hp_sum
        (fun τ => purifiedDistance_nonneg _ _) hθ_pos hmean fun τ hlt => ?_
      have hmem1 : ∃ ε' < θ, P.refCondState τ.1 τ.2 ∈ froutingSet1 ε' :=
        ⟨froutingError1 (P.refCondState τ.1 τ.2) (𝒟 τ.1 τ.2), hlt,
          P.isDensityMatrix_refCondState τ.1 τ.2, 𝒟 τ.1 τ.2, le_rfl⟩
      simp [refereeFn, hmem1]
  exact (smpStarComplexity_le_of_isCorrect hQ_corr).trans (P.toSMPProtocol_cost_le refereeFn)

/-- **Theorem (`thm:reduction`, Eq. `eq:fRgatelowerbound`, L1064-1109, `f`-BB84 case)**:
If an operational `f`-BB84 protocol `P` on `q` qubits per side is `ε`-correct on a
`1 - δ` fraction of inputs using `C_G` gates from a 4-element unitary gate set and `C_M`
single-qubit measurements, then
`SMP*_{(ε / 0.11, δ)}(f) ≤ (log₂ q + 1) (2 C_G + C_M)`. -/
theorem fbb84_reduction_to_smpStar {n : ℕ} (P : PVProtocol n)
    {f : BitString n → BitString n → Bool} {ε δ : ℝ}
    (hcorr : P.IsFBB84Correct f ε δ) :
    smpStarComplexity f (ε / (11 / 100)) δ ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ) + (P.numMeas : ℝ)) := by
  classical
  let θ : ℝ := 11 / 100
  have hθ_pos : 0 < θ := by norm_num
  let refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool :=
    fun τA τB => decide (∃ ε' < θ, P.refCondState τA τB ∈ fbb84Set1 ε')
  let Q : EntangledSMPProtocol n := P.toSMPProtocol refereeFn
  obtain ⟨S, hS_card, hS_corr⟩ := hcorr
  have hQ_corr : Q.IsCorrect f (ε / θ) δ := by
    refine ⟨S, hS_card, fun ⟨x, y⟩ hp => ?_⟩
    have hxy := hS_corr (x, y) hp
    dsimp only at hxy ⊢
    rw [P.toSMPProtocol_outputProb refereeFn x y (f x y)]
    rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
      OpTranscript P.q P.schedB =>
        if refereeFn τ.1 τ.2 = f x y then P.prob x y τ.1 τ.2 else 0)]
    have hp_sum : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
        P.prob x y τ.1 τ.2 = 1 := by
      rw [Fintype.sum_prod_type]; exact P.sum_prob_eq_one x y
    obtain ⟨ΛM, ΛM', hprob⟩ := hxy
    let X : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB → ℝ :=
      fun τ => 1 - fbb84SuccessProb (P.refCondState τ.1 τ.2) (f x y) (ΛM τ.1 τ.2) (ΛM' τ.1 τ.2)
    have hX_nn (τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB) : 0 ≤ X τ := by
      have hdm := P.isDensityMatrix_refCondState τ.1 τ.2
      have hcorr_τ : FBB84CorrectOn (P.refCondState τ.1 τ.2) (f x y) (X τ) :=
        ⟨ΛM τ.1 τ.2, ΛM' τ.1 τ.2, by dsimp only [X]; linarith⟩
      cases hf : f x y
      · rw [hf] at hcorr_τ
        obtain ⟨_, ⟨Λ, hΛ⟩, _⟩ := fbb84CorrectOn_mem_fbb84Set0 hdm hcorr_τ
        have hle := bb84GuessProb_le_one (isDensityMatrix_traceOutThird hdm) false Λ
        linarith
      · rw [hf] at hcorr_τ
        obtain ⟨_, ⟨Λ, hΛ⟩, _⟩ := fbb84CorrectOn_mem_fbb84Set1 hdm hcorr_τ
        have hle := bb84GuessProb_le_one (isDensityMatrix_traceOutThird hdm) true Λ
        linarith
    have hmean : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
        P.prob x y τ.1 τ.2 * X τ ≤ ε := by
      have heq : ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
          P.prob x y τ.1 τ.2 * X τ =
          (∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB, P.prob x y τ.1 τ.2) -
          ∑ τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB,
            P.prob x y τ.1 τ.2 *
              fbb84SuccessProb (P.refCondState τ.1 τ.2) (f x y) (ΛM τ.1 τ.2) (ΛM' τ.1 τ.2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ => by dsimp only [X]; ring
      rw [heq, hp_sum]
      linarith
    refine markov_success_prob (fun τ => P.prob_nonneg x y τ.1 τ.2) hp_sum hX_nn hθ_pos hmean
      fun τ hlt => ?_
    have hdm := P.isDensityMatrix_refCondState τ.1 τ.2
    have hcorr_τ : FBB84CorrectOn (P.refCondState τ.1 τ.2) (f x y) (X τ) :=
      ⟨ΛM τ.1 τ.2, ΛM' τ.1 τ.2, by dsimp only [X]; linarith⟩
    cases hf : f x y
    · rw [hf] at hcorr_τ
      have hmem0 : P.refCondState τ.1 τ.2 ∈ fbb84Set0 (X τ) :=
        fbb84CorrectOn_mem_fbb84Set0 hdm hcorr_τ
      have hnot1 : ¬∃ ε' < θ, P.refCondState τ.1 τ.2 ∈ fbb84Set1 ε' := by
        rintro ⟨ε', hε'_lt, hmem1⟩
        let εmax := max (X τ) ε'
        have hmax_lt : εmax < θ := max_lt hlt hε'_lt
        have h0' : P.refCondState τ.1 τ.2 ∈ fbb84Set0 εmax := by
          obtain ⟨hd, ⟨L1, hL1⟩, ⟨L2, hL2⟩⟩ := hmem0
          exact ⟨hd, ⟨L1, by linarith [le_max_left (X τ) ε']⟩,
            ⟨L2, by linarith [le_max_left (X τ) ε']⟩⟩
        have h1' : P.refCondState τ.1 τ.2 ∈ fbb84Set1 εmax := by
          obtain ⟨hd, ⟨L1, hL1⟩, ⟨L2, hL2⟩⟩ := hmem1
          exact ⟨hd, ⟨L1, by linarith [le_max_right (X τ) ε']⟩,
            ⟨L2, by linarith [le_max_right (X τ) ε']⟩⟩
        have hempty := fbb84_disjoint_sets (M := P.M) (M' := P.M') hmax_lt
        have hcontra : P.refCondState τ.1 τ.2 ∈ (∅ : Set _) := hempty ▸ ⟨h0', h1'⟩
        exact hcontra
      simp [refereeFn, hnot1]
    · rw [hf] at hcorr_τ
      have hmem1 : P.refCondState τ.1 τ.2 ∈ fbb84Set1 (X τ) :=
        fbb84CorrectOn_mem_fbb84Set1 hdm hcorr_τ
      have hex : ∃ ε' < θ, P.refCondState τ.1 τ.2 ∈ fbb84Set1 ε' := ⟨X τ, hlt, hmem1⟩
      simp [refereeFn, hex]
  exact (smpStarComplexity_le_of_isCorrect hQ_corr).trans (P.toSMPProtocol_cost_le refereeFn)

/-- Measurement-free (`C_M = 0`) version of `frouting_reduction_to_smpStar`: when Alice and Bob
perform no mid-circuit measurements, the referee has zero error (`ε' = 0`) on every input where
the `f`-routing protocol is `ε`-correct (`ε < √3 / 4`). -/
theorem frouting_reduction_to_smpStar_noMeas {n : ℕ} (P : PVProtocol n)
    {f : BitString n → BitString n → Bool} {ε δ : ℝ}
    (hM : P.numMeas = 0) (hε_lt : ε < Real.sqrt 3 / 4)
    (hcorr : P.IsFRoutingCorrect f ε δ) :
    smpStarComplexity f 0 δ ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ)) := by
  have hMA : OpKind.countMeas P.schedA = 0 := by unfold PVProtocol.numMeas at hM; omega
  have hMB : OpKind.countMeas P.schedB = 0 := by unfold PVProtocol.numMeas at hM; omega
  let θ : ℝ := Real.sqrt 3 / 4
  let refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool :=
    fun τA τB => @decide (∃ ε' < θ, P.refCondState τA τB ∈ froutingSet1 ε')
      (Classical.propDecidable _)
  let Q : EntangledSMPProtocol n := P.toSMPProtocol refereeFn
  obtain ⟨S, hS_card, hS_corr⟩ := hcorr
  have hQ_corr : Q.IsCorrect f 0 δ := by
    refine ⟨S, hS_card, fun ⟨x, y⟩ hp => ?_⟩
    have hxy := hS_corr (x, y) hp
    dsimp only at hxy ⊢
    obtain ⟨τA0, hτA0⟩ := exists_unique_matches_of_countMeas_eq_zero (P.aliceCircuit x) hMA
    obtain ⟨τB0, hτB0⟩ := exists_unique_matches_of_countMeas_eq_zero (P.bobCircuit y) hMB
    have hprob_other (τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB)
        (hne : τ ≠ (τA0, τB0)) : P.prob x y τ.1 τ.2 = 0 := by
      unfold PVProtocol.prob
      have hfalse : ¬((P.aliceCircuit x).Matches τ.1 ∧ (P.bobCircuit y).Matches τ.2) := by
        rw [hτA0, hτB0]; simp only [decide_eq_true_eq]
        intro ⟨h1, h2⟩; exact hne (Prod.ext h1 h2)
      simp [hfalse]
    have hprob0 : P.prob x y τA0 τB0 = 1 := by
      have hsum := P.sum_prob_eq_one x y
      rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
        OpTranscript P.q P.schedB => P.prob x y τ.1 τ.2)] at hsum
      rw [Finset.sum_eq_single (τA0, τB0)] at hsum
      · exact hsum
      · intro τ _ hne; exact hprob_other τ hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [P.toSMPProtocol_outputProb refereeFn x y (f x y)]
    rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
      OpTranscript P.q P.schedB =>
        if refereeFn τ.1 τ.2 = f x y then P.prob x y τ.1 τ.2 else 0)]
    rw [Finset.sum_eq_single (τA0, τB0)]
    · have href : refereeFn τA0 τB0 = f x y := by
        cases hf : f x y
        · rw [hf] at hxy
          obtain ⟨𝒟, h𝒟⟩ := hxy
          rw [Finset.sum_eq_single (τA0, τB0)] at h𝒟
          · rw [hprob0, Complex.ofReal_one, one_smul] at h𝒟
            have hmem0 : P.refCondState τA0 τB0 ∈ froutingSet0 ε :=
              ⟨P.isDensityMatrix_refCondState τA0 τB0, 𝒟 τA0 τB0, h𝒟⟩
            have hnot1 : ¬∃ ε' < θ, P.refCondState τA0 τB0 ∈ froutingSet1 ε' := by
              rintro ⟨ε', hε'_lt, ⟨hd, 𝒟', h𝒟'⟩⟩
              let εmax := max ε ε'
              have hempty := frouting_disjoint_sets (M := P.M) (M' := P.M') (max_lt hε_lt hε'_lt)
              have hcontra : P.refCondState τA0 τB0 ∈ (∅ : Set _) :=
                hempty ▸ ⟨⟨hmem0.1, 𝒟 τA0 τB0, h𝒟.trans (le_max_left _ _)⟩,
                  ⟨hd, 𝒟', h𝒟'.trans (le_max_right _ _)⟩⟩
              exact hcontra
            simp [refereeFn, hnot1]
          · intro τ _ hne; simp [hprob_other τ hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [hf] at hxy
          obtain ⟨𝒟, h𝒟⟩ := hxy
          rw [Finset.sum_eq_single (τA0, τB0)] at h𝒟
          · rw [hprob0, Complex.ofReal_one, one_smul] at h𝒟
            have hex : ∃ ε' < θ, P.refCondState τA0 τB0 ∈ froutingSet1 ε' :=
              ⟨ε, hε_lt, P.isDensityMatrix_refCondState τA0 τB0, 𝒟 τA0 τB0, h𝒟⟩
            simp [refereeFn, hex]
          · intro τ _ hne; simp [hprob_other τ hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      simp [href, hprob0]
    · intro τ _ hne; simp [hprob_other τ hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcost := P.toSMPProtocol_cost_le refereeFn
  rw [hM, Nat.cast_zero, add_zero] at hcost
  exact (smpStarComplexity_le_of_isCorrect hQ_corr).trans hcost

/-- Measurement-free (`C_M = 0`) version of `fbb84_reduction_to_smpStar`: when `C_M = 0`, the
referee has zero error (`ε' = 0`) on every input where `P` is `ε`-correct (`ε < 0.11`). -/
theorem fbb84_reduction_to_smpStar_noMeas {n : ℕ} (P : PVProtocol n)
    {f : BitString n → BitString n → Bool} {ε δ : ℝ}
    (hM : P.numMeas = 0) (hε_lt : ε < 11 / 100)
    (hcorr : P.IsFBB84Correct f ε δ) :
    smpStarComplexity f 0 δ ≤
      (Real.logb 2 (P.q : ℝ) + 1) * (2 * (P.numGates : ℝ)) := by
  classical
  have hMA : OpKind.countMeas P.schedA = 0 := by unfold PVProtocol.numMeas at hM; omega
  have hMB : OpKind.countMeas P.schedB = 0 := by unfold PVProtocol.numMeas at hM; omega
  let θ : ℝ := 11 / 100
  let refereeFn : OpTranscript P.q P.schedA → OpTranscript P.q P.schedB → Bool :=
    fun τA τB => decide (∃ ε' < θ, P.refCondState τA τB ∈ fbb84Set1 ε')
  let Q : EntangledSMPProtocol n := P.toSMPProtocol refereeFn
  obtain ⟨S, hS_card, hS_corr⟩ := hcorr
  have hQ_corr : Q.IsCorrect f 0 δ := by
    refine ⟨S, hS_card, fun ⟨x, y⟩ hp => ?_⟩
    have hxy := hS_corr (x, y) hp
    dsimp only at hxy ⊢
    obtain ⟨τA0, hτA0⟩ := exists_unique_matches_of_countMeas_eq_zero (P.aliceCircuit x) hMA
    obtain ⟨τB0, hτB0⟩ := exists_unique_matches_of_countMeas_eq_zero (P.bobCircuit y) hMB
    have hprob_other (τ : OpTranscript P.q P.schedA × OpTranscript P.q P.schedB)
        (hne : τ ≠ (τA0, τB0)) : P.prob x y τ.1 τ.2 = 0 := by
      unfold PVProtocol.prob
      have hfalse : ¬((P.aliceCircuit x).Matches τ.1 ∧ (P.bobCircuit y).Matches τ.2) := by
        rw [hτA0, hτB0]; simp only [decide_eq_true_eq]
        intro ⟨h1, h2⟩; exact hne (Prod.ext h1 h2)
      simp [hfalse]
    have hprob0 : P.prob x y τA0 τB0 = 1 := by
      have hsum := P.sum_prob_eq_one x y
      rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
        OpTranscript P.q P.schedB => P.prob x y τ.1 τ.2)] at hsum
      rw [Finset.sum_eq_single (τA0, τB0)] at hsum
      · exact hsum
      · intro τ _ hne; exact hprob_other τ hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [P.toSMPProtocol_outputProb refereeFn x y (f x y)]
    rw [← Fintype.sum_prod_type (f := fun τ : OpTranscript P.q P.schedA ×
      OpTranscript P.q P.schedB =>
        if refereeFn τ.1 τ.2 = f x y then P.prob x y τ.1 τ.2 else 0)]
    rw [Finset.sum_eq_single (τA0, τB0)]
    · obtain ⟨ΛM, ΛM', hprob⟩ := hxy
      rw [Finset.sum_eq_single (τA0, τB0)] at hprob
      · rw [hprob0, one_mul] at hprob
        have hdm := P.isDensityMatrix_refCondState τA0 τB0
        have hcorr0 : FBB84CorrectOn (P.refCondState τA0 τB0) (f x y) ε :=
          ⟨ΛM τA0 τB0, ΛM' τA0 τB0, hprob⟩
        have href : refereeFn τA0 τB0 = f x y := by
          cases hf : f x y
          · rw [hf] at hcorr0
            have hmem0 := fbb84CorrectOn_mem_fbb84Set0 hdm hcorr0
            have hnot1 : ¬∃ ε' < θ, P.refCondState τA0 τB0 ∈ fbb84Set1 ε' := by
              rintro ⟨ε', hε'_lt, ⟨hd, ⟨L1, hL1⟩, ⟨L2, hL2⟩⟩⟩
              obtain ⟨_, ⟨K1, hK1⟩, ⟨K2, hK2⟩⟩ := hmem0
              let εmax := max ε ε'
              have hempty := fbb84_disjoint_sets (M := P.M) (M' := P.M') (max_lt hε_lt hε'_lt)
              have hcontra : P.refCondState τA0 τB0 ∈ (∅ : Set _) :=
                hempty ▸ ⟨⟨hdm, ⟨K1, by linarith [le_max_left ε ε']⟩,
                  ⟨K2, by linarith [le_max_left ε ε']⟩⟩,
                  ⟨hd, ⟨L1, by linarith [le_max_right ε ε']⟩,
                  ⟨L2, by linarith [le_max_right ε ε']⟩⟩⟩
              exact hcontra
            simp [refereeFn, hnot1]
          · rw [hf] at hcorr0
            have hmem1 := fbb84CorrectOn_mem_fbb84Set1 hdm hcorr0
            have hex : ∃ ε' < θ, P.refCondState τA0 τB0 ∈ fbb84Set1 ε' := ⟨ε, hε_lt, hmem1⟩
            simp [refereeFn, hex]
        simp [href, hprob0]
      · intro τ _ hne; simp [hprob_other τ hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro τ _ hne; simp [hprob_other τ hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcost := P.toSMPProtocol_cost_le refereeFn
  rw [hM, Nat.cast_zero, add_zero] at hcost
  exact (smpStarComplexity_le_of_isCorrect hQ_corr).trans hcost

end ReductionTheorem

end Papers.arxiv_2402_18648
