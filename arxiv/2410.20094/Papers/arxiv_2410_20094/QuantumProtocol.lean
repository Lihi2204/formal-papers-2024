module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.MatrixNorms

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entangled Quantum Communication Protocols and Yao–Kremer Operator Decomposition

Formalization of Yao's two-party entangled quantum communication protocol model and the
Yao–Kremer operator expansion (supporting `thm:protocol2matrix` in Section 2.8 of Alexander A.
Sherstov and Andrey A. Storozhenko, *The Communication Complexity of Approximating Matrix Rank*,
`arXiv:2410.20094`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.QuantumProtocol`: a `C`-qubit two-party quantum communication
  protocol with arbitrary finite-dimensional prior entanglement.
* `Papers.arxiv_2410_20094.QuantumProtocol.stateAt`, `finalState`, `acceptProb`, `Solves`,
  `swap`: protocol execution, acceptance probabilities, error criterion, and player swap.
* `Papers.arxiv_2410_20094.QuantumProtocol.opA`, `opB`, `countAlice`, `countBob`: Yao–Kremer
  transcript-indexed operator decomposition.

## Main results

* `QuantumProtocol.norm_sq_finalState`, `acceptProb_nonneg`, `acceptProb_le_one`.
* `QuantumProtocol.acceptProb_swap`: swapping Alice and Bob transposes acceptance probabilities.
* `QuantumProtocol.stateAt_eq_sum_opA_opB`, `sum_opA_conjTranspose_mul`,
  `sum_opB_conjTranspose_mul`, `sum_norm_sq_opA_adjoint_le`, `sum_norm_sq_opB_adjoint_le`:
  Yao–Kremer operator representation and Frobenius/adjoint norm invariants.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Matrix

/-- An entangled two-party quantum communication protocol on input sets `X` and `Y`
exchanging `cost` qubits (`ff-rank.tex:2301-2322`). Alice holds a `dA`-dimensional local
workspace, Bob holds a `dB`-dimensional local workspace, and they share a 1-qubit channel
register (`Bool`) initialized to `|false⟩`. -/
structure QuantumProtocol (X Y : Type*) where
  /-- Dimension of Alice's local Hilbert space. -/
  dA : ℕ
  /-- Dimension of Bob's local Hilbert space. -/
  dB : ℕ
  /-- Number of qubits exchanged. -/
  cost : ℕ
  /-- Speaker schedule: `true` for Alice, `false` for Bob. -/
  who : Fin cost → Bool
  /-- Initial shared entangled state in `ℂ^{dA} ⊗ ℂ^{dB}`. -/
  init : EuclideanSpace ℂ (Fin dA × Fin dB)
  /-- The initial state is a unit vector. -/
  init_norm : ‖init‖ = 1
  /-- Alice's unitary transformation at each Alice round. -/
  aliceStep : ∀ t : Fin cost, who t = true → X → Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ
  /-- Unitarity of Alice's round operators. -/
  aliceStep_unitary : ∀ t h x, (aliceStep t h x)ᴴ * aliceStep t h x = 1
  /-- Bob's unitary transformation at each Bob round. -/
  bobStep : ∀ t : Fin cost, who t = false → Y → Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ
  /-- Unitarity of Bob's round operators. -/
  bobStep_unitary : ∀ t h y, (bobStep t h y)ᴴ * bobStep t h y = 1
  /-- Whether Bob (`true`) or Alice (`false`) performs the final measurement. -/
  outputByBob : Bool
  /-- Final local unitary by Bob before measuring the channel qubit (used if `outputByBob`). -/
  finalBob : Y → Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ
  /-- Unitarity of `finalBob`. -/
  finalBob_unitary : ∀ y, (finalBob y)ᴴ * finalBob y = 1
  /-- Final local unitary by Alice before measuring the channel qubit (used if `!outputByBob`). -/
  finalAlice : X → Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ
  /-- Unitarity of `finalAlice`. -/
  finalAlice_unitary : ∀ x, (finalAlice x)ᴴ * finalAlice x = 1

namespace QuantumProtocol

variable {X Y : Type*}

/-- Lift an Alice unitary `U` on `(Fin dA × Bool)` to `(Fin dA × Bool × Fin dB)`. -/
@[expose] noncomputable def liftAlice {dA dB : ℕ}
    (U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) :=
  WithLp.toLp 2 fun ⟨a, m, b⟩ ↦
    ∑ a' : Fin dA, ∑ m' : Bool, U (a, m) (a', m') * ψ.ofLp (a', m', b)

/-- Lift a Bob unitary `V` on `(Bool × Fin dB)` to `(Fin dA × Bool × Fin dB)`. -/
@[expose] noncomputable def liftBob {dA dB : ℕ}
    (V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    EuclideanSpace ℂ (Fin dA × Bool × Fin dB) :=
  WithLp.toLp 2 fun ⟨a, m, b⟩ ↦
    ∑ m' : Bool, ∑ b' : Fin dB, V (m, b) (m', b') * ψ.ofLp (a, m', b')

/-- State of the protocol after the first `t ≤ P.cost` rounds on inputs `(x, y)`. -/
@[expose] noncomputable def stateAt (P : QuantumProtocol X Y) (x : X) (y : Y) :
    (t : ℕ) → t ≤ P.cost → EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB)
  | 0, _ => WithLp.toLp 2 fun ⟨a, m, b⟩ ↦ if m = false then P.init.ofLp (a, b) else 0
  | t + 1, ht =>
      let prev := P.stateAt x y t (Nat.le_of_succ_le ht)
      let idx : Fin P.cost := ⟨t, ht⟩
      match h : P.who idx with
      | true => liftAlice (P.aliceStep idx h x) prev
      | false => liftBob (P.bobStep idx h y) prev

/-- Final quantum state just before measuring the channel qubit in `{false, true}`. -/
@[expose] noncomputable def finalState (P : QuantumProtocol X Y) (x : X) (y : Y) :
    EuclideanSpace ℂ (Fin P.dA × Bool × Fin P.dB) :=
  let s := P.stateAt x y P.cost le_rfl
  if P.outputByBob then liftBob (P.finalBob y) s else liftAlice (P.finalAlice x) s

/-- Acceptance probability `Pr[P(x, y) = 1]` (measuring `true` on the channel qubit). -/
@[expose] noncomputable def acceptProb (P : QuantumProtocol X Y) (x : X) (y : Y) : ℝ :=
  ∑ a : Fin P.dA, ∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, true, b)‖ ^ 2

/-- Coordinate formula for `liftAlice`. -/
theorem liftAlice_ofLp {dA dB : ℕ} (U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (m : Bool) (b : Fin dB) :
    (liftAlice U ψ).ofLp (a, m, b) =
      ∑ a' : Fin dA, ∑ m' : Bool, U (a, m) (a', m') * ψ.ofLp (a', m', b) := rfl

/-- Coordinate formula for `liftBob`. -/
theorem liftBob_ofLp {dA dB : ℕ} (V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ)
    (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) (a : Fin dA) (m : Bool) (b : Fin dB) :
    (liftBob V ψ).ofLp (a, m, b) =
      ∑ m' : Bool, ∑ b' : Fin dB, V (m, b) (m', b') * ψ.ofLp (a, m', b') := rfl

/-- Initial state at round `0`. -/
theorem stateAt_zero (P : QuantumProtocol X Y) (x : X) (y : Y) (h : 0 ≤ P.cost) :
    P.stateAt x y 0 h =
      WithLp.toLp 2 fun ⟨a, m, b⟩ ↦ if m = false then P.init.ofLp (a, b) else 0 := rfl

/-- Step recurrence for `stateAt`. -/
theorem stateAt_succ (P : QuantumProtocol X Y) (x : X) (y : Y) (t : ℕ) (ht : t + 1 ≤ P.cost) :
    P.stateAt x y (t + 1) ht =
      match h : P.who ⟨t, ht⟩ with
      | true => liftAlice (P.aliceStep ⟨t, ht⟩ h x) (P.stateAt x y t (Nat.le_of_succ_le ht))
      | false => liftBob (P.bobStep ⟨t, ht⟩ h y) (P.stateAt x y t (Nat.le_of_succ_le ht)) := rfl

/-- Characterization of `finalState`. -/
theorem finalState_eq (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.finalState x y =
      if P.outputByBob then liftBob (P.finalBob y) (P.stateAt x y P.cost le_rfl)
      else liftAlice (P.finalAlice x) (P.stateAt x y P.cost le_rfl) := rfl

/-- Sum formula for `acceptProb`. -/
theorem acceptProb_eq_sum (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y =
      ∑ a : Fin P.dA, ∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, true, b)‖ ^ 2 := rfl

private theorem liftAlice_norm_sq {dA dB : ℕ} {U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ}
    (hU : Uᴴ * U = 1) (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftAlice U ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hcol (b : Fin dB) :
      ∑ a : Fin dA, ∑ m : Bool, ‖(liftAlice U ψ).ofLp (a, m, b)‖ ^ 2 =
      ∑ a : Fin dA, ∑ m : Bool, ‖ψ.ofLp (a, m, b)‖ ^ 2 := by
    let v : EuclideanSpace ℂ (Fin dA × Bool) := WithLp.toLp 2 fun ⟨a, m⟩ ↦ ψ.ofLp (a, m, b)
    have hUv : (U.toEuclideanLin v).ofLp = fun ⟨a, m⟩ ↦ (liftAlice U ψ).ofLp (a, m, b) := by
      ext ⟨a, m⟩
      simp [liftAlice, Matrix.mulVec, dotProduct, v, Fintype.sum_prod_type]
    have hnorm : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : inner ℂ (U.toEuclideanLin v) (U.toEuclideanLin v) = inner ℂ v v := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, hU, toEuclideanLin_one_eq,
          LinearMap.id_apply]
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re h1
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hUv, v] using hnorm
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  calc ∑ a : Fin dA, ∑ m : Bool, ∑ b : Fin dB, ‖(liftAlice U ψ).ofLp (a, m, b)‖ ^ 2
      = ∑ b : Fin dB, ∑ a : Fin dA, ∑ m : Bool, ‖(liftAlice U ψ).ofLp (a, m, b)‖ ^ 2 := by
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ∑ b : Fin dB, ∑ a : Fin dA, ∑ m : Bool, ‖ψ.ofLp (a, m, b)‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ ↦ hcol b
    _ = ∑ a : Fin dA, ∑ m : Bool, ∑ b : Fin dB, ‖ψ.ofLp (a, m, b)‖ ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem liftBob_norm_sq {dA dB : ℕ} {V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ}
    (hV : Vᴴ * V = 1) (ψ : EuclideanSpace ℂ (Fin dA × Bool × Fin dB)) :
    ‖liftBob V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hcol (a : Fin dA) :
      ∑ m : Bool, ∑ b : Fin dB, ‖(liftBob V ψ).ofLp (a, m, b)‖ ^ 2 =
      ∑ m : Bool, ∑ b : Fin dB, ‖ψ.ofLp (a, m, b)‖ ^ 2 := by
    let v : EuclideanSpace ℂ (Bool × Fin dB) := WithLp.toLp 2 fun ⟨m, b⟩ ↦ ψ.ofLp (a, m, b)
    have hVv : (V.toEuclideanLin v).ofLp = fun ⟨m, b⟩ ↦ (liftBob V ψ).ofLp (a, m, b) := by
      ext ⟨m, b⟩
      simp [liftBob, Matrix.mulVec, dotProduct, v, Fintype.sum_prod_type]
    have hnorm : ‖V.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : inner ℂ (V.toEuclideanLin v) (V.toEuclideanLin v) = inner ℂ v v := by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← LinearMap.comp_apply, ← toEuclideanLin_mul_eq, hV, toEuclideanLin_one_eq,
          LinearMap.id_apply]
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using
        congrArg Complex.re h1
    simpa only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hVv, v] using hnorm
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ hcol a

private theorem norm_sq_stateAt (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost), ‖P.stateAt x y t ht‖ ^ 2 = 1
  | 0, _ => by
    have hinit : ‖P.init‖ ^ 2 = 1 := by rw [P.init_norm]; norm_num
    rw [← hinit, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [stateAt, Fintype.sum_prod_type, Fintype.sum_bool]
    simp
  | t + 1, ht => by
    simp only [stateAt]
    split
    · next h => rw [liftAlice_norm_sq (P.aliceStep_unitary ⟨t, ht⟩ h x), norm_sq_stateAt]
    · next h => rw [liftBob_norm_sq (P.bobStep_unitary ⟨t, ht⟩ h y), norm_sq_stateAt]

/-- The final state of a quantum protocol is always a unit vector. -/
theorem norm_sq_finalState (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ‖P.finalState x y‖ ^ 2 = 1 := by
  unfold finalState
  split_ifs
  · rw [liftBob_norm_sq (P.finalBob_unitary y), norm_sq_stateAt]
  · rw [liftAlice_norm_sq (P.finalAlice_unitary x), norm_sq_stateAt]

/-- `0 ≤ P.acceptProb x y`. -/
theorem acceptProb_nonneg (P : QuantumProtocol X Y) (x : X) (y : Y) :
    0 ≤ P.acceptProb x y :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `P.acceptProb x y ≤ 1`. -/
theorem acceptProb_le_one (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.acceptProb x y ≤ 1 := by
  have h1 := P.norm_sq_finalState x y
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at h1
  have hfalse : 0 ≤ ∑ a : Fin P.dA, ∑ b : Fin P.dB,
      ‖(P.finalState x y).ofLp (a, false, b)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsplit : ∑ a : Fin P.dA,
      ((∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, true, b)‖ ^ 2) +
       (∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, false, b)‖ ^ 2)) =
      P.acceptProb x y + ∑ a : Fin P.dA, ∑ b : Fin P.dB,
        ‖(P.finalState x y).ofLp (a, false, b)‖ ^ 2 := by
    rw [Finset.sum_add_distrib]; rfl
  linarith

/-- A quantum protocol solves a partial Boolean function `F : X → Y → Option Bool` with error `ε`
if on every `(x, y)` with `F x y = some b`, the error probability is at most `ε`. -/
@[expose] def Solves (P : QuantumProtocol X Y) (ε : ℝ) (F : X → Y → Option Bool) : Prop :=
  ∀ x y b, F x y = some b →
    (if b then 1 - P.acceptProb x y else P.acceptProb x y) ≤ ε

/-- Monotonicity of `QuantumProtocol.Solves` in `ε`. -/
theorem Solves.mono {P : QuantumProtocol X Y} {ε ε' : ℝ} {F : X → Y → Option Bool}
    (h : P.Solves ε F) (hε : ε ≤ ε') : P.Solves ε' F :=
  fun x y b hF ↦ (h x y b hF).trans hε

/-- Swap the roles of Alice and Bob in a quantum protocol. -/
@[expose] noncomputable def swap (P : QuantumProtocol X Y) : QuantumProtocol Y X where
  dA := P.dB
  dB := P.dA
  cost := P.cost
  who := fun t ↦ !(P.who t)
  init := WithLp.toLp 2 fun ⟨b, a⟩ ↦ P.init.ofLp (a, b)
  init_norm := by
    have hsq : ‖(WithLp.toLp 2 fun p : Fin P.dB × Fin P.dA ↦ P.init.ofLp (p.2, p.1) :
        EuclideanSpace ℂ (Fin P.dB × Fin P.dA))‖ ^ 2 = ‖P.init‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [P.init_norm, one_pow] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  aliceStep := fun t h y ↦
    Matrix.of fun ⟨b₁, m₁⟩ ⟨b₂, m₂⟩ ↦ P.bobStep t (by simpa using h) y (m₁, b₁) (m₂, b₂)
  aliceStep_unitary := fun t h y ↦ by
    ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
    have h1 := congrFun (congrFun (P.bobStep_unitary t (by simpa using h) y) (m₁, b₁)) (m₂, b₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]
    simpa [and_comm] using h1
  bobStep := fun t h x ↦
    Matrix.of fun ⟨m₁, a₁⟩ ⟨m₂, a₂⟩ ↦ P.aliceStep t (by simpa using h) x (a₁, m₁) (a₂, m₂)
  bobStep_unitary := fun t h x ↦ by
    ext ⟨m₁, a₁⟩ ⟨m₂, a₂⟩
    have h1 := congrFun (congrFun (P.aliceStep_unitary t (by simpa using h) x) (a₁, m₁)) (a₂, m₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]
    simpa [and_comm] using h1
  outputByBob := !P.outputByBob
  finalBob := fun x ↦ Matrix.of fun ⟨m₁, a₁⟩ ⟨m₂, a₂⟩ ↦ P.finalAlice x (a₁, m₁) (a₂, m₂)
  finalBob_unitary := fun x ↦ by
    ext ⟨m₁, a₁⟩ ⟨m₂, a₂⟩
    have h1 := congrFun (congrFun (P.finalAlice_unitary x) (a₁, m₁)) (a₂, m₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]
    simpa [and_comm] using h1
  finalAlice := fun y ↦ Matrix.of fun ⟨b₁, m₁⟩ ⟨b₂, m₂⟩ ↦ P.finalBob y (m₁, b₁) (m₂, b₂)
  finalAlice_unitary := fun y ↦ by
    ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
    have h1 := congrFun (congrFun (P.finalBob_unitary y) (m₁, b₁)) (m₂, b₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Prod.mk.injEq, Fintype.sum_prod_type] at h1 ⊢
    rw [Finset.sum_comm]
    simpa [and_comm] using h1

private theorem stateAt_swap (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (a : Fin P.dA) (m : Bool) (b : Fin P.dB),
      (P.swap.stateAt y x t ht).ofLp (b, m, a) = (P.stateAt x y t ht).ofLp (a, m, b)
  | 0, _, a, m, b => by simp [stateAt, swap]
  | t + 1, ht, a, m, b => by
    have ih := stateAt_swap P x y t (Nat.le_of_succ_le ht)
    simp only [stateAt]
    split <;> split
    · next h1 h2 =>
      have hwho : P.swap.who ⟨t, ht⟩ = !(P.who ⟨t, ht⟩) := rfl
      rw [h1, h2] at hwho; cases hwho
    · next h1 h2 =>
      simp only [liftAlice, liftBob]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      have hent : P.swap.aliceStep ⟨t, ht⟩ h1 y (b, m) (b', m') =
          P.bobStep ⟨t, ht⟩ h2 y (m, b) (m', b') := rfl
      rw [hent, ih a m' b']
    · next h1 h2 =>
      simp only [liftAlice, liftBob]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
      have hent : P.swap.bobStep ⟨t, ht⟩ h1 x (m, a) (m', a') =
          P.aliceStep ⟨t, ht⟩ h2 x (a, m) (a', m') := rfl
      rw [hent, ih a' m' b]
    · next h1 h2 =>
      have hwho : P.swap.who ⟨t, ht⟩ = !(P.who ⟨t, ht⟩) := rfl
      rw [h1, h2] at hwho; cases hwho

/-- Swapping Alice and Bob preserves protocol cost. -/
theorem swap_cost (P : QuantumProtocol X Y) : P.swap.cost = P.cost := rfl

/-- Swapping Alice and Bob negates `outputByBob`. -/
theorem swap_outputByBob (P : QuantumProtocol X Y) : P.swap.outputByBob = !P.outputByBob := rfl

/-- Swapping Alice and Bob transposes the acceptance probability matrix. -/
theorem acceptProb_swap (P : QuantumProtocol X Y) (x : X) (y : Y) :
    P.swap.acceptProb y x = P.acceptProb x y := by
  have hfin (a : Fin P.dA) (b : Fin P.dB) :
      (P.swap.finalState y x).ofLp (b, true, a) = (P.finalState x y).ofLp (a, true, b) := by
    unfold finalState
    have hout_swap : P.swap.outputByBob = !P.outputByBob := rfl
    rw [hout_swap]
    cases hout : P.outputByBob
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, liftBob, liftAlice]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun m' _ ↦ ?_
      have hent : P.swap.finalBob x (true, a) (m', a') = P.finalAlice x (a, true) (a', m') := rfl
      rw [hent]
      exact congrArg (P.finalAlice x (a, true) (a', m') * ·)
        (stateAt_swap P x y P.cost le_rfl a' m' b)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, liftBob, liftAlice]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      have hent : P.swap.finalAlice y (b, true) (b', m') = P.finalBob y (true, b) (m', b') := rfl
      rw [hent]
      exact congrArg (P.finalBob y (true, b) (m', b') * ·)
        (stateAt_swap P x y P.cost le_rfl a m' b')
  simp only [acceptProb]
  change ∑ b : Fin P.dB, ∑ a : Fin P.dA, ‖(P.swap.finalState y x).ofLp (b, true, a)‖ ^ 2 =
    ∑ a : Fin P.dA, ∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, true, b)‖ ^ 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hfin a b]

/-! ### Yao–Kremer operator expansion -/

/-- The last transcript bit (or `false` if `t = 0`). -/
@[expose] def lastBit : {t : ℕ} → (Fin t → Bool) → Bool
  | 0, _ => false
  | t + 1, h => h (Fin.last t)

/-- Extract the `(mNew, mOld)` block of an Alice unitary on `Fin dA × Bool`. -/
@[expose] def aliceBlock {dA : ℕ} (U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ)
    (mNew mOld : Bool) : Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a a' ↦ U (a, mNew) (a', mOld)

/-- Extract the `(mNew, mOld)` block of a Bob unitary on `Bool × Fin dB`. -/
@[expose] def bobBlock {dB : ℕ} (V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ)
    (mNew mOld : Bool) : Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b b' ↦ V (mNew, b) (mOld, b')

/-- Entry formula for `bobBlock`. -/
theorem bobBlock_apply {dB : ℕ} (V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ)
    (mNew mOld : Bool) (b b' : Fin dB) :
    bobBlock V mNew mOld b b' = V (mNew, b) (mOld, b') := rfl

/-- Unitarity column-block identity for Alice's round operators. -/
theorem sum_aliceBlock_conjTranspose_mul {dA : ℕ}
    {U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ} (hU : Uᴴ * U = 1) (mOld : Bool) :
    ∑ mNew : Bool, (aliceBlock U mNew mOld)ᴴ * aliceBlock U mNew mOld = 1 := by
  ext a a'
  have h1 := congrFun (congrFun hU (a, mOld)) (a', mOld)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    and_true, Fintype.sum_prod_type] at h1
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, aliceBlock,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact h1

/-- Unitarity row-block identity for Alice's round operators. -/
theorem sum_aliceBlock_mul_conjTranspose {dA : ℕ}
    {U : Matrix (Fin dA × Bool) (Fin dA × Bool) ℂ} (hU : Uᴴ * U = 1) (mNew : Bool) :
    ∑ mOld : Bool, aliceBlock U mNew mOld * (aliceBlock U mNew mOld)ᴴ = 1 := by
  have hU' : U * Uᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU
  ext a a'
  have h1 := congrFun (congrFun hU' (a, mNew)) (a', mNew)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    and_true, Fintype.sum_prod_type] at h1
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, aliceBlock,
    Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_comm]
  exact h1

/-- Unitarity column-block identity for Bob's round operators. -/
theorem sum_bobBlock_conjTranspose_mul {dB : ℕ}
    {V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ} (hV : Vᴴ * V = 1) (mOld : Bool) :
    ∑ mNew : Bool, (bobBlock V mNew mOld)ᴴ * bobBlock V mNew mOld = 1 := by
  ext b b'
  have h1 := congrFun (congrFun hV (mOld, b)) (mOld, b')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    true_and, Fintype.sum_prod_type] at h1
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock,
    Matrix.of_apply, Matrix.one_apply]
  exact h1

/-- Unitarity row-block identity for Bob's round operators. -/
theorem sum_bobBlock_mul_conjTranspose {dB : ℕ}
    {V : Matrix (Bool × Fin dB) (Bool × Fin dB) ℂ} (hV : Vᴴ * V = 1) (mNew : Bool) :
    ∑ mOld : Bool, bobBlock V mNew mOld * (bobBlock V mNew mOld)ᴴ = 1 := by
  have hV' : V * Vᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hV
  ext b b'
  have h1 := congrFun (congrFun hV' (mNew, b)) (mNew, b')
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
    true_and, Fintype.sum_prod_type] at h1
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bobBlock,
    Matrix.of_apply, Matrix.one_apply]
  exact h1

/-- Alice's Yao–Kremer operator family after `t ≤ P.cost` rounds. -/
noncomputable def opA (P : QuantumProtocol X Y) (x : X) :
    (t : ℕ) → t ≤ P.cost → (Fin t → Bool) → Matrix (Fin P.dA) (Fin P.dA) ℂ
  | 0, _, _ => 1
  | t + 1, ht, h =>
      let prev := opA P x t (Nat.le_of_succ_le ht) (Fin.init h)
      let idx : Fin P.cost := ⟨t, ht⟩
      match hw : P.who idx with
      | true => aliceBlock (P.aliceStep idx hw x) (h (Fin.last t)) (lastBit (Fin.init h)) * prev
      | false => prev

/-- Bob's Yao–Kremer operator family after `t ≤ P.cost` rounds. -/
noncomputable def opB (P : QuantumProtocol X Y) (y : Y) :
    (t : ℕ) → t ≤ P.cost → (Fin t → Bool) → Matrix (Fin P.dB) (Fin P.dB) ℂ
  | 0, _, _ => 1
  | t + 1, ht, h =>
      let prev := opB P y t (Nat.le_of_succ_le ht) (Fin.init h)
      let idx : Fin P.cost := ⟨t, ht⟩
      match hw : P.who idx with
      | true => prev
      | false => bobBlock (P.bobStep idx hw y) (h (Fin.last t)) (lastBit (Fin.init h)) * prev

/-- Number of Alice rounds among the first `t ≤ P.cost` rounds. -/
def countAlice (P : QuantumProtocol X Y) : (t : ℕ) → t ≤ P.cost → ℕ
  | 0, _ => 0
  | t + 1, ht => countAlice P t (Nat.le_of_succ_le ht) + if P.who ⟨t, ht⟩ = true then 1 else 0

/-- Number of Bob rounds among the first `t ≤ P.cost` rounds. -/
def countBob (P : QuantumProtocol X Y) : (t : ℕ) → t ≤ P.cost → ℕ
  | 0, _ => 0
  | t + 1, ht => countBob P t (Nat.le_of_succ_le ht) + if P.who ⟨t, ht⟩ = false then 1 else 0

/-- `countAlice + countBob = t`. -/
theorem countAlice_add_countBob (P : QuantumProtocol X Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost), countAlice P t ht + countBob P t ht = t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := countAlice_add_countBob P t (Nat.le_of_succ_le ht)
    simp only [countAlice, countBob]
    cases P.who ⟨t, ht⟩ <;> simp <;> omega

/-- When Alice never speaks, all her Yao–Kremer operators equal `1`. -/
theorem opA_eq_one_of_countAlice_zero (P : QuantumProtocol X Y) (x : X) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (_ : countAlice P t ht = 0) (h : Fin t → Bool),
      opA P x t ht h = 1
  | 0, _, _, _ => rfl
  | t + 1, ht, h0, h => by
    simp only [countAlice] at h0
    have hw : P.who ⟨t, ht⟩ = false := by
      cases hq : P.who ⟨t, ht⟩
      · rfl
      · simp [hq] at h0
    have hprev : countAlice P t (Nat.le_of_succ_le ht) = 0 := by
      simpa [hw] using h0
    simp only [opA]
    split
    · next hw' => rw [hw] at hw'; cases hw'
    · exact opA_eq_one_of_countAlice_zero P x t (Nat.le_of_succ_le ht) hprev (Fin.init h)

/-- When Bob never speaks, all his Yao–Kremer operators equal `1`. -/
theorem opB_eq_one_of_countBob_zero (P : QuantumProtocol X Y) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (_ : countBob P t ht = 0) (h : Fin t → Bool),
      opB P y t ht h = 1
  | 0, _, _, _ => rfl
  | t + 1, ht, h0, h => by
    simp only [countBob] at h0
    have hw : P.who ⟨t, ht⟩ = true := by
      cases hq : P.who ⟨t, ht⟩
      · simp [hq] at h0
      · rfl
    have hprev : countBob P t (Nat.le_of_succ_le ht) = 0 := by
      simpa [hw] using h0
    simp only [opB]
    split
    · exact opB_eq_one_of_countBob_zero P y t (Nat.le_of_succ_le ht) hprev (Fin.init h)
    · next hw' => rw [hw] at hw'; cases hw'

private def histSuccEquiv (t : ℕ) : (Fin (t + 1) → Bool) ≃ (Fin t → Bool) × Bool where
  toFun h := (Fin.init h, h (Fin.last t))
  invFun p := Fin.snoc p.1 p.2
  left_inv h := Fin.snoc_init_self h
  right_inv p := by ext i <;> simp

/-- Yao–Kremer operator expansion of the joint quantum state after `t` rounds. -/
theorem stateAt_eq_sum_opA_opB (P : QuantumProtocol X Y) (x : X) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (a : Fin P.dA) (m : Bool) (b : Fin P.dB),
      (P.stateAt x y t ht).ofLp (a, m, b) =
        ∑ h : Fin t → Bool,
          if lastBit h = m then
            ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
              opA P x t ht h a a' * opB P y t ht h b b' * P.init.ofLp (a', b')
          else 0
  | 0, _, a, m, b => by
    simp only [stateAt, opA, opB, Matrix.one_apply, lastBit, Fintype.sum_unique]
    by_cases hm : m = false
    · subst hm
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [Ne.symm hb']
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro a' _ ha'; simp [Ne.symm ha']
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp [hm]
  | t + 1, ht, a, m, b => by
    have ih := stateAt_eq_sum_opA_opB P x y t (Nat.le_of_succ_le ht)
    rw [Fintype.sum_equiv (histSuccEquiv t) _
      (fun p ↦ if p.2 = m then
          ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
            opA P x (t + 1) ht (Fin.snoc p.1 p.2) a a' *
              opB P y (t + 1) ht (Fin.snoc p.1 p.2) b b' * P.init.ofLp (a', b')
        else 0)
      (fun h ↦ by simp only [histSuccEquiv, lastBit, Equiv.coe_fn_mk, Fin.snoc_init_self])]
    rw [Fintype.sum_prod_type]
    have hcollapse :
        ∑ h : Fin t → Bool, ∑ mNew : Bool,
          (if mNew = m then
            ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
              opA P x (t + 1) ht (Fin.snoc h mNew) a a' *
                opB P y (t + 1) ht (Fin.snoc h mNew) b b' * P.init.ofLp (a', b')
          else 0) =
        ∑ h : Fin t → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
          opA P x (t + 1) ht (Fin.snoc h m) a a' *
            opB P y (t + 1) ht (Fin.snoc h m) b b' * P.init.ofLp (a', b') := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro mNew _ hm; simp [hm]
      · intro h'; exact absurd (Finset.mem_univ m) h'
    rw [hcollapse]
    simp only [stateAt]
    split
    · next hw =>
      have hopA (h : Fin t → Bool) :
          opA P x (t + 1) ht (Fin.snoc h m) =
            aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m (lastBit h) *
              opA P x t (Nat.le_of_succ_le ht) h := by
        simp only [opA, Fin.init_snoc, Fin.snoc_last]
        split
        · rfl
        · next hw' => rw [hw] at hw'; cases hw'
      have hopB (h : Fin t → Bool) :
          opB P y (t + 1) ht (Fin.snoc h m) = opB P y t (Nat.le_of_succ_le ht) h := by
        simp only [opB, Fin.init_snoc, Fin.snoc_last]
        split
        · rfl
        · next hw' => rw [hw] at hw'; cases hw'
      simp only [liftAlice, hopA, hopB]
      simp_rw [ih]
      have hswap :
          ∑ a₁ : Fin P.dA, ∑ m' : Bool,
            P.aliceStep ⟨t, ht⟩ hw x (a, m) (a₁, m') *
              ∑ h : Fin t → Bool,
                (if lastBit h = m' then
                  ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                    opA P x t (Nat.le_of_succ_le ht) h a₁ a' *
                      opB P y t (Nat.le_of_succ_le ht) h b b' * P.init.ofLp (a', b')
                else 0) =
          ∑ h : Fin t → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
            (∑ a₁ : Fin P.dA,
              P.aliceStep ⟨t, ht⟩ hw x (a, m) (a₁, lastBit h) *
                opA P x t (Nat.le_of_succ_le ht) h a₁ a') *
              opB P y t (Nat.le_of_succ_le ht) h b b' * P.init.ofLp (a', b') := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ m' : Bool, ∑ a₁ : Fin P.dA, ∑ h : Fin t → Bool,
                P.aliceStep ⟨t, ht⟩ hw x (a, m) (a₁, m') *
                  (if lastBit h = m' then
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x t (Nat.le_of_succ_le ht) h a₁ a' *
                        opB P y t (Nat.le_of_succ_le ht) h b b' * P.init.ofLp (a', b')
                  else 0)
            = ∑ h : Fin t → Bool, ∑ a₁ : Fin P.dA, ∑ m' : Bool,
                if lastBit h = m' then
                  P.aliceStep ⟨t, ht⟩ hw x (a, m) (a₁, m') *
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x t (Nat.le_of_succ_le ht) h a₁ a' *
                        opB P y t (Nat.le_of_succ_le ht) h b b' * P.init.ofLp (a', b')
                else 0 := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
          _ = ∑ h : Fin t → Bool, ∑ a₁ : Fin P.dA,
                P.aliceStep ⟨t, ht⟩ hw x (a, m) (a₁, lastBit h) *
                  ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                    opA P x t (Nat.le_of_succ_le ht) h a₁ a' *
                      opB P y t (Nat.le_of_succ_le ht) h b b' * P.init.ofLp (a', b') := by
              refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun a₁ _ ↦ ?_
              rw [Finset.sum_eq_single (lastBit h)]
              · simp
              · intro m' _ hm'; simp [Ne.symm hm']
              · intro h'; exact absurd (Finset.mem_univ _) h'
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              refine Finset.sum_congr rfl fun a₁ _ ↦ by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun a' _ ↦
        Finset.sum_congr rfl fun b' _ ↦ ?_
      simp [Matrix.mul_apply, aliceBlock]
    · next hw =>
      have hopA (h : Fin t → Bool) :
          opA P x (t + 1) ht (Fin.snoc h m) = opA P x t (Nat.le_of_succ_le ht) h := by
        simp only [opA, Fin.init_snoc, Fin.snoc_last]
        split
        · next hw' => rw [hw] at hw'; cases hw'
        · rfl
      have hopB (h : Fin t → Bool) :
          opB P y (t + 1) ht (Fin.snoc h m) =
            bobBlock (P.bobStep ⟨t, ht⟩ hw y) m (lastBit h) *
              opB P y t (Nat.le_of_succ_le ht) h := by
        simp only [opB, Fin.init_snoc, Fin.snoc_last]
        split
        · next hw' => rw [hw] at hw'; cases hw'
        · rfl
      simp only [liftBob, hopA, hopB]
      simp_rw [ih]
      have hswap :
          ∑ m' : Bool, ∑ b₁ : Fin P.dB,
            P.bobStep ⟨t, ht⟩ hw y (m, b) (m', b₁) *
              ∑ h : Fin t → Bool,
                (if lastBit h = m' then
                  ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                    opA P x t (Nat.le_of_succ_le ht) h a a' *
                      opB P y t (Nat.le_of_succ_le ht) h b₁ b' * P.init.ofLp (a', b')
                else 0) =
          ∑ h : Fin t → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
            opA P x t (Nat.le_of_succ_le ht) h a a' *
              (∑ b₁ : Fin P.dB,
                P.bobStep ⟨t, ht⟩ hw y (m, b) (lastBit h, b₁) *
                  opB P y t (Nat.le_of_succ_le ht) h b₁ b') * P.init.ofLp (a', b') := by
        simp_rw [Finset.mul_sum]
        calc ∑ m' : Bool, ∑ b₁ : Fin P.dB, ∑ h : Fin t → Bool,
                P.bobStep ⟨t, ht⟩ hw y (m, b) (m', b₁) *
                  (if lastBit h = m' then
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x t (Nat.le_of_succ_le ht) h a a' *
                        opB P y t (Nat.le_of_succ_le ht) h b₁ b' * P.init.ofLp (a', b')
                  else 0)
            = ∑ h : Fin t → Bool, ∑ b₁ : Fin P.dB, ∑ m' : Bool,
                if lastBit h = m' then
                  P.bobStep ⟨t, ht⟩ hw y (m, b) (m', b₁) *
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x t (Nat.le_of_succ_le ht) h a a' *
                        opB P y t (Nat.le_of_succ_le ht) h b₁ b' * P.init.ofLp (a', b')
                else 0 := by
              rw [Finset.sum_comm]
              refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
          _ = ∑ h : Fin t → Bool, ∑ b₁ : Fin P.dB,
                P.bobStep ⟨t, ht⟩ hw y (m, b) (lastBit h, b₁) *
                  ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                    opA P x t (Nat.le_of_succ_le ht) h a a' *
                      opB P y t (Nat.le_of_succ_le ht) h b₁ b' * P.init.ofLp (a', b') := by
              refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
              rw [Finset.sum_eq_single (lastBit h)]
              · simp
              · intro m' _ hm'; simp [Ne.symm hm']
              · intro h'; exact absurd (Finset.mem_univ _) h'
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              refine Finset.sum_congr rfl fun b₁ _ ↦ by ring
      rw [hswap]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun a' _ ↦
        Finset.sum_congr rfl fun b' _ ↦ ?_
      simp [Matrix.mul_apply, bobBlock]

/-- Gram sum identity for Alice's Yao–Kremer operators. -/
theorem sum_opA_conjTranspose_mul (P : QuantumProtocol X Y) (x : X) :
    ∀ (t : ℕ) (ht : t ≤ P.cost),
      ∑ h : Fin t → Bool, (opA P x t ht h)ᴴ * opA P x t ht h =
        ((2 ^ countBob P t ht : ℕ) : ℂ) • (1 : Matrix (Fin P.dA) (Fin P.dA) ℂ)
  | 0, _ => by simp [opA, countBob]
  | t + 1, ht => by
    have ih := sum_opA_conjTranspose_mul P x t (Nat.le_of_succ_le ht)
    rw [Fintype.sum_equiv (histSuccEquiv t) _
      (fun p ↦ (opA P x (t + 1) ht (Fin.snoc p.1 p.2))ᴴ *
        opA P x (t + 1) ht (Fin.snoc p.1 p.2))
      (fun h ↦ by simp [histSuccEquiv])]
    rw [Fintype.sum_prod_type]
    simp only [opA, countBob, Fin.init_snoc, Fin.snoc_last]
    split
    · next hw =>
      simp only [hw, reduceCtorEq, ↓reduceIte, add_zero]
      have hstep (h : Fin t → Bool) :
          ∑ mNew : Bool,
            (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h) *
              opA P x t (Nat.le_of_succ_le ht) h)ᴴ *
            (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h) *
              opA P x t (Nat.le_of_succ_le ht) h) =
          (opA P x t (Nat.le_of_succ_le ht) h)ᴴ * opA P x t (Nat.le_of_succ_le ht) h := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_sum]
        have hsum :
            ∑ mNew : Bool,
              (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h))ᴴ *
                (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h) *
                  opA P x t (Nat.le_of_succ_le ht) h) =
            (∑ mNew : Bool,
              (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h))ᴴ *
                aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) mNew (lastBit h)) *
              opA P x t (Nat.le_of_succ_le ht) h := by
          rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_assoc]
        rw [hsum, sum_aliceBlock_conjTranspose_mul (P.aliceStep_unitary ⟨t, ht⟩ hw x),
          Matrix.one_mul]
      simp_rw [hstep]
      exact ih
    · next hw =>
      simp only [hw, ↓reduceIte, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Fintype.sum_bool,
        Finset.sum_add_distrib, ih]
      ext a a'; by_cases ha : a = a' <;> simp [ha]; ring

/-- Gram sum identity for Bob's Yao–Kremer operators. -/
theorem sum_opB_conjTranspose_mul (P : QuantumProtocol X Y) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost),
      ∑ h : Fin t → Bool, (opB P y t ht h)ᴴ * opB P y t ht h =
        ((2 ^ countAlice P t ht : ℕ) : ℂ) • (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ)
  | 0, _ => by simp [opB, countAlice]
  | t + 1, ht => by
    have ih := sum_opB_conjTranspose_mul P y t (Nat.le_of_succ_le ht)
    rw [Fintype.sum_equiv (histSuccEquiv t) _
      (fun p ↦ (opB P y (t + 1) ht (Fin.snoc p.1 p.2))ᴴ *
        opB P y (t + 1) ht (Fin.snoc p.1 p.2))
      (fun h ↦ by simp [histSuccEquiv, Fin.snoc_init_self])]
    rw [Fintype.sum_prod_type]
    simp only [opB, countAlice, Fin.init_snoc, Fin.snoc_last]
    split
    · next hw =>
      simp only [hw, ↓reduceIte, pow_succ, Nat.cast_mul, Nat.cast_ofNat, Fintype.sum_bool,
        Finset.sum_add_distrib, ih]
      ext b b'; by_cases hb : b = b' <;> simp [hb]; ring
    · next hw =>
      simp only [hw, reduceCtorEq, ↓reduceIte, add_zero]
      have hstep (h : Fin t → Bool) :
          ∑ mNew : Bool,
            (bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h) *
              opB P y t (Nat.le_of_succ_le ht) h)ᴴ *
            (bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h) *
              opB P y t (Nat.le_of_succ_le ht) h) =
          (opB P y t (Nat.le_of_succ_le ht) h)ᴴ * opB P y t (Nat.le_of_succ_le ht) h := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [← Matrix.mul_sum]
        have hsum :
            ∑ mNew : Bool,
              (bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h))ᴴ *
                (bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h) *
                  opB P y t (Nat.le_of_succ_le ht) h) =
            (∑ mNew : Bool,
              (bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h))ᴴ *
                bobBlock (P.bobStep ⟨t, ht⟩ hw y) mNew (lastBit h)) *
              opB P y t (Nat.le_of_succ_le ht) h := by
          rw [Matrix.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_assoc]
        rw [hsum, sum_bobBlock_conjTranspose_mul (P.bobStep_unitary ⟨t, ht⟩ hw y),
          Matrix.one_mul]
      simp_rw [hstep]
      exact ih

/-- Dual (adjoint) norm bound for Alice's operators grouped by last message bit. -/
theorem sum_norm_sq_opA_adjoint_le (P : QuantumProtocol X Y) (x : X) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (m : Bool) (w : EuclideanSpace ℂ (Fin P.dA)),
      ∑ h : Fin t → Bool,
          (if lastBit h = m then ‖(opA P x t ht h)ᴴ.toEuclideanLin w‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ countBob P t ht * ‖w‖ ^ 2
  | 0, _, m, w => by
    simp only [opA, countBob, pow_zero, one_mul, lastBit, Fintype.sum_unique,
      Matrix.conjTranspose_one, toEuclideanLin_one_eq, LinearMap.id_apply]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  | t + 1, ht, m, w => by
    have ih := sum_norm_sq_opA_adjoint_le P x t (Nat.le_of_succ_le ht)
    rw [Fintype.sum_equiv (histSuccEquiv t) _
      (fun p ↦ if p.2 = m then ‖(opA P x (t + 1) ht (Fin.snoc p.1 p.2))ᴴ.toEuclideanLin w‖ ^ 2
        else 0)
      (fun h ↦ by simp only [histSuccEquiv, lastBit, Equiv.coe_fn_mk, Fin.snoc_init_self]; rfl)]
    rw [Fintype.sum_prod_type]
    have hcollapse :
        ∑ h : Fin t → Bool, ∑ mNew : Bool,
          (if mNew = m then ‖(opA P x (t + 1) ht (Fin.snoc h mNew))ᴴ.toEuclideanLin w‖ ^ 2 else 0) =
        ∑ h : Fin t → Bool, ‖(opA P x (t + 1) ht (Fin.snoc h m))ᴴ.toEuclideanLin w‖ ^ 2 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro mNew _ hm; simp [hm]
      · intro h'; exact absurd (Finset.mem_univ m) h'
    rw [hcollapse]
    simp only [opA, countBob, Fin.init_snoc, Fin.snoc_last]
    split
    · next hw =>
      simp only [hw, reduceCtorEq, ↓reduceIte, add_zero]
      have hsplit :
          ∑ h : Fin t → Bool,
            ‖(aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m (lastBit h) *
                opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2 =
          ∑ mOld : Bool, ∑ h : Fin t → Bool,
            if lastBit h = mOld then
              ‖(opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin
                ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w)‖ ^ 2
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_eq_single (lastBit h)]
        · simp only [↓reduceIte, Matrix.conjTranspose_mul, toEuclideanLin_mul_eq,
            LinearMap.comp_apply]
        · intro mOld _ hm; simp [Ne.symm hm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsplit]
      calc ∑ mOld : Bool, ∑ h : Fin t → Bool,
              (if lastBit h = mOld then
                ‖(opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin
                  ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w)‖ ^ 2
              else 0)
          ≤ ∑ mOld : Bool, (2 : ℝ) ^ countBob P t (Nat.le_of_succ_le ht) *
              ‖(aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w‖ ^ 2 :=
            Finset.sum_le_sum fun mOld _ ↦ ih mOld _
        _ = (2 : ℝ) ^ countBob P t (Nat.le_of_succ_le ht) *
              ∑ mOld : Bool,
                ‖(aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ countBob P t (Nat.le_of_succ_le ht) * ‖w‖ ^ 2 := by
            congr 1
            have hsum_inner :
                ∑ mOld : Bool,
                  inner ℂ ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w)
                    ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w) =
                inner ℂ w w := by
              have hterm (mOld : Bool) :
                  inner ℂ ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w)
                    ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ.toEuclideanLin w) =
                  inner ℂ w
                    ((aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld *
                      (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld)ᴴ).toEuclideanLin w) := by
                rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
                  ← LinearMap.adjoint_inner_left
                    (aliceBlock (P.aliceStep ⟨t, ht⟩ hw x) m mOld).toEuclideanLin,
                  ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              simp_rw [hterm, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
                sum_aliceBlock_mul_conjTranspose (P.aliceStep_unitary ⟨t, ht⟩ hw x),
                toEuclideanLin_one_eq, LinearMap.id_apply]
            have hre := congrArg Complex.re hsum_inner
            simpa [Complex.re_sum, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
              Complex.ofReal_re] using hre
    · next hw =>
      simp only [hw, ↓reduceIte, pow_succ (2 : ℝ)]
      have hsplit :
          ∑ h : Fin t → Bool, ‖(opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2 =
          (∑ h : Fin t → Bool,
              if lastBit h = true then
                ‖(opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2
              else 0) +
          (∑ h : Fin t → Bool,
              if lastBit h = false then
                ‖(opA P x t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2
              else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ by cases lastBit h <;> simp
      rw [hsplit]
      linarith [ih true w, ih false w]

/-- Dual (adjoint) norm bound for Bob's operators grouped by last message bit. -/
theorem sum_norm_sq_opB_adjoint_le (P : QuantumProtocol X Y) (y : Y) :
    ∀ (t : ℕ) (ht : t ≤ P.cost) (m : Bool) (w : EuclideanSpace ℂ (Fin P.dB)),
      ∑ h : Fin t → Bool,
          (if lastBit h = m then ‖(opB P y t ht h)ᴴ.toEuclideanLin w‖ ^ 2 else 0) ≤
        (2 : ℝ) ^ countAlice P t ht * ‖w‖ ^ 2
  | 0, _, m, w => by
    simp only [opB, countAlice, pow_zero, one_mul, lastBit, Fintype.sum_unique,
      Matrix.conjTranspose_one, toEuclideanLin_one_eq, LinearMap.id_apply]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  | t + 1, ht, m, w => by
    have ih := sum_norm_sq_opB_adjoint_le P y t (Nat.le_of_succ_le ht)
    rw [Fintype.sum_equiv (histSuccEquiv t) _
      (fun p ↦ if p.2 = m then ‖(opB P y (t + 1) ht (Fin.snoc p.1 p.2))ᴴ.toEuclideanLin w‖ ^ 2
        else 0)
      (fun h ↦ by simp only [histSuccEquiv, lastBit, Equiv.coe_fn_mk, Fin.snoc_init_self]; rfl)]
    rw [Fintype.sum_prod_type]
    have hcollapse :
        ∑ h : Fin t → Bool, ∑ mNew : Bool,
          (if mNew = m then ‖(opB P y (t + 1) ht (Fin.snoc h mNew))ᴴ.toEuclideanLin w‖ ^ 2 else 0) =
        ∑ h : Fin t → Bool, ‖(opB P y (t + 1) ht (Fin.snoc h m))ᴴ.toEuclideanLin w‖ ^ 2 := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp
      · intro mNew _ hm; simp [hm]
      · intro h'; exact absurd (Finset.mem_univ m) h'
    rw [hcollapse]
    simp only [opB, countAlice, Fin.init_snoc, Fin.snoc_last]
    split
    · next hw =>
      simp only [hw, ↓reduceIte, pow_succ (2 : ℝ)]
      have hsplit :
          ∑ h : Fin t → Bool, ‖(opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2 =
          (∑ h : Fin t → Bool,
              if lastBit h = true then
                ‖(opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2
              else 0) +
          (∑ h : Fin t → Bool,
              if lastBit h = false then
                ‖(opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2
              else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ by cases lastBit h <;> simp
      rw [hsplit]
      linarith [ih true w, ih false w]
    · next hw =>
      simp only [hw, reduceCtorEq, ↓reduceIte, add_zero]
      have hsplit :
          ∑ h : Fin t → Bool,
            ‖(bobBlock (P.bobStep ⟨t, ht⟩ hw y) m (lastBit h) *
                opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin w‖ ^ 2 =
          ∑ mOld : Bool, ∑ h : Fin t → Bool,
            if lastBit h = mOld then
              ‖(opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin
                ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w)‖ ^ 2
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_eq_single (lastBit h)]
        · simp only [↓reduceIte, Matrix.conjTranspose_mul, toEuclideanLin_mul_eq,
            LinearMap.comp_apply]
        · intro mOld _ hm; simp [Ne.symm hm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsplit]
      calc ∑ mOld : Bool, ∑ h : Fin t → Bool,
              (if lastBit h = mOld then
                ‖(opB P y t (Nat.le_of_succ_le ht) h)ᴴ.toEuclideanLin
                  ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w)‖ ^ 2
              else 0)
          ≤ ∑ mOld : Bool, (2 : ℝ) ^ countAlice P t (Nat.le_of_succ_le ht) *
              ‖(bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w‖ ^ 2 :=
            Finset.sum_le_sum fun mOld _ ↦ ih mOld _
        _ = (2 : ℝ) ^ countAlice P t (Nat.le_of_succ_le ht) *
              ∑ mOld : Bool,
                ‖(bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ countAlice P t (Nat.le_of_succ_le ht) * ‖w‖ ^ 2 := by
            congr 1
            have hsum_inner :
                ∑ mOld : Bool,
                  inner ℂ ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w)
                    ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w) =
                inner ℂ w w := by
              have hterm (mOld : Bool) :
                  inner ℂ ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w)
                    ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ.toEuclideanLin w) =
                  inner ℂ w
                    ((bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld *
                      (bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld)ᴴ).toEuclideanLin w) := by
                rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
                  ← LinearMap.adjoint_inner_left
                    (bobBlock (P.bobStep ⟨t, ht⟩ hw y) m mOld).toEuclideanLin,
                  ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              simp_rw [hterm, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
                sum_bobBlock_mul_conjTranspose (P.bobStep_unitary ⟨t, ht⟩ hw y),
                toEuclideanLin_one_eq, LinearMap.id_apply]
            have hre := congrArg Complex.re hsum_inner
            simpa [Complex.re_sum, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
              Complex.ofReal_re] using hre

end QuantumProtocol

end Papers.arxiv_2410_20094
