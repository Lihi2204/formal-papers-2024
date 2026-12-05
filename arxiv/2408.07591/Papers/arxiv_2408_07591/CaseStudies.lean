module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Sadegh Soudjani, Paolo
   Zuliani, "Verification of Quantum Circuits through Discrete-Time Barrier Certificates",
   arXiv:2408.07591, https://arxiv.org/abs/2408.07591. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07591.ConjugateFlattening
public import Papers.arxiv_2408_07591.Defs
public import Papers.arxiv_2408_07591.HSOSBarrier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Case Studies and Non-Vacuity Witnesses

This module formalizes all four quantum circuit case studies from Section 6 and Appendix A of
Lewis, Soudjani, and Zuliani (`arXiv:2408.07591`):

1. **Phase (`Z`) Gate** (`sec:case:z`, `app:case:z`, `main.tex:558-581`, `834-848`): verified for
   all `n` qubits and all target basis states `p` via an explicit degree-2 HSOS polynomial barrier
   certificate (`zGate_hsos_barrier_certificate`, `zGate_safe`) using `Cslib.Quantum.pauliZPow`.
   We also record `zGate_printed_barrier_counterexample` showing that the 3-decimal-place rounded
   barrier printed at `main.tex:578` violates Equation `(1a)` at `(i, 0) ∈ Z₀`.
2. **NOT (`X`) Gate** (`sec:case:x`, `main.tex:582-610`): verified for all `n` qubits and all
   target basis states `p` via Theorem 1 (`xGate_safe`) using `Cslib.Quantum.pauliXPow`.
3. **Alternating `X` and `Z` Gates** (`sec:case:h`, `main.tex:611-653`): verified for all `n ≥ 1`
   qubits and all target basis states `p` via Theorem 1 (`xzAlt_safe`).
4. **Grover's Algorithm** (`sec:case:grover`, `main.tex:655-715`): formalizes the oracle `O`,
   diffusion operator `D`, alternating dynamical system, exact geometric evolution formula
   (`grover_geometric_evolution`, `main.tex:674-677`), noiseless unmarked probability bound
   (`grover_unmarked_prob_le`, `main.tex:679`), and proves `grover_noisy_spec_unsafe` showing that
   the sign-unconstrained noisy initial set in `main.tex:693-704` reaches probability `1` on an
   unmarked state in 2 steps for `n = 2`.

In addition, `zGate_joint_nonvacuity` provides an unconditional non-degenerate intended-domain
joint-hypothesis witness for `IsHSOSBarrierCertificate`, `IsKInductiveBarrierCertificate`,
Theorem 1, and Lemma 1 on a 2-qubit quantum system.
-/

public section

namespace Papers.arxiv_2408_07591

open Matrix
open scoped ComplexOrder

/-! ### Helper Lemmas for Multi-Qubit Pauli `Z` and `X` Gates -/

/-- The `n`-qubit all-`1` bitstring `1^n`. -/
def allOnes (n : ℕ) : Fin n → Bool :=
  fun _ ↦ true

/-- The `n`-qubit phase gate `Z^{⊗ n}` as a unitary matrix via `Cslib.Quantum.pauliZPow`. -/
noncomputable def zGateUnitary (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Cslib.Quantum.pauliZPow (allOnes n), Cslib.Quantum.pauliZPow_mem_unitaryGroup (allOnes n)⟩

/-- The `n`-qubit NOT gate `X^{⊗ n}` as a unitary matrix via `Cslib.Quantum.pauliXPow`. -/
def xGateUnitary (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Cslib.Quantum.pauliXPow (allOnes n), Cslib.Quantum.pauliXPow_mem_unitaryGroup (allOnes n)⟩

/-- Applying `Z^{⊗ n}` multiplies coordinate `j` by `±1`, preserving `‖z j‖`. -/
theorem zGateUnitary_norm_apply (n : ℕ) (z : (Fin n → Bool) → ℂ) (j : Fin n → Bool) :
    ‖((zGateUnitary n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ z) j‖ = ‖z j‖ := by
  have hmul : ((zGateUnitary n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ z) j =
      (Cslib.BitString.signVal (allOnes n ⬝ᵥ j) : ℂ) * z j := by
    simp only [zGateUnitary, Matrix.mulVec, dotProduct, Cslib.Quantum.pauliZPow_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · simp
  rw [hmul, norm_mul]
  have hsign : ‖(Cslib.BitString.signVal (allOnes n ⬝ᵥ j) : ℂ)‖ = 1 := by
    rw [Complex.norm_real]
    cases allOnes n ⬝ᵥ j <;> simp [Cslib.BitString.signVal]
  rw [hsign, one_mul]

/-- Applying `X^{⊗ n}` shifts coordinate `j` to `j + 1^n` (bitwise complement). -/
theorem xGateUnitary_mulVec_apply (n : ℕ) (z : (Fin n → Bool) → ℂ) (j : Fin n → Bool) :
    ((xGateUnitary n : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ z) j =
      z (j + allOnes n) := by
  simp only [xGateUnitary, Matrix.mulVec, dotProduct, Cslib.Quantum.pauliXPow_apply]
  rw [Finset.sum_eq_single (j + allOnes n)]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- Bitwise complement `j ↦ j + 1^n` has no fixed points when `1 ≤ n`. -/
theorem add_allOnes_ne_self {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Bool) :
    p + allOnes n ≠ p := by
  intro h
  have h0 := congrFun h ⟨0, hn⟩
  cases hp : p ⟨0, hn⟩ <;> simp [allOnes, hp] at h0

/-! ### Case Study 1: Phase (`Z`) Gate (`sec:case:z`, `app:case:z`, `main.tex:558-581, 834-848`) -/

/-- Initial region `Z₀^p = {z ∈ Z | |z_p|^2 ≥ 0.9}` for the `n`-qubit `Z`-gate system
(`main.tex:568, 843`). -/
def zGateInit (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | (9 / 10 : ℝ) ≤ ‖z p‖ ^ 2 }

/-- `zGateInit n p` is a subset of `unitSphere (Fin n → Bool)`. -/
theorem zGateInit_subset_unitSphere (n : ℕ) (p : Fin n → Bool) :
    zGateInit n p ⊆ unitSphere (Fin n → Bool) := fun _ h ↦ h.1

/-- Unsafe region `Z_u^p = {z ∈ Z | ∑_{j ≠ p} |z_j|^2 ≥ 0.2}` for the `n`-qubit `Z`-gate system
(`main.tex:569, 844`). For `n = 1, p = |0⟩` this reduces to `|z_1|^2 ≥ 0.2`. -/
def zGateUnsafe (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | (1 / 5 : ℝ) ≤ ∑ j ∈ Finset.univ.erase p, ‖z j‖ ^ 2 }

/-- Dynamical system `f_t(z) = Z^{⊗ n} z` for the `n`-qubit `Z`-gate case study. -/
noncomputable def zGateSystem (n : ℕ) (p : Fin n → Bool) :
    DiscreteTimeComplexSystem (Fin n → Bool) :=
  DiscreteTimeComplexSystem.ofRepeatedUnitary (zGateUnitary n) (zGateInit n p)
    (zGateInit_subset_unitSphere n p)

/-- Semi-algebraic polynomial vector `g_I` describing `unitSphere (Fin n → Bool)`. -/
noncomputable def unitSpherePoly (n : ℕ) : Fin 2 → ((Fin n → Bool) → ℂ) → ℝ :=
  ![fun z ↦ 1 - ∑ j : Fin n → Bool, ‖z j‖ ^ 2,
    fun z ↦ (∑ j : Fin n → Bool, ‖z j‖ ^ 2) - 1]

/-- Semi-algebraic polynomial vector `g_0` describing `zGateInit n p`. -/
noncomputable def zGateInitPoly (n : ℕ) (p : Fin n → Bool) : Fin 3 → ((Fin n → Bool) → ℂ) → ℝ :=
  ![fun z ↦ 1 - ∑ j : Fin n → Bool, ‖z j‖ ^ 2,
    fun z ↦ (∑ j : Fin n → Bool, ‖z j‖ ^ 2) - 1,
    fun z ↦ ‖z p‖ ^ 2 - (9 / 10 : ℝ)]

/-- Semi-algebraic polynomial vector `g_u` describing `zGateUnsafe n p`. -/
noncomputable def zGateUnsafePoly (n : ℕ) (p : Fin n → Bool) : Fin 3 → ((Fin n → Bool) → ℂ) → ℝ :=
  ![fun z ↦ 1 - ∑ j : Fin n → Bool, ‖z j‖ ^ 2,
    fun z ↦ (∑ j : Fin n → Bool, ‖z j‖ ^ 2) - 1,
    fun z ↦ (∑ j ∈ Finset.univ.erase p, ‖z j‖ ^ 2) - (1 / 5 : ℝ)]

/-- Exact degree-2 conjugate-flattening polynomial barrier `B(z) = 0.9 - |z_p|^2` for the
`n`-qubit `Z`-gate system. -/
noncomputable def zGateBarrier (n : ℕ) (p : Fin n → Bool) : ℕ → ((Fin n → Bool) → ℂ) → ℝ :=
  fun _ z ↦ (9 / 10 : ℝ) - ‖z p‖ ^ 2

/-- `zGateBarrier n p` is a conjugate-flattening polynomial. -/
theorem zGateBarrier_isConjugateFlatteningPoly (n : ℕ) (p : Fin n → Bool) (t : ℕ) :
    IsConjugateFlatteningPoly (zGateBarrier n p t) :=
  (isConjugateFlatteningPoly_const (9 / 10 : ℝ)).sub (isConjugateFlatteningPoly_normSq_coord p)

/-- The exact degree-2 polynomial `zGateBarrier n p` satisfies all HSOS barrier certificate
constraints of Lemma 1 (`lem:hsossafe`) with `k = 1, ε = 0, γ = 0, d = 0.1` for all `n` and `p`. -/
theorem zGate_hsos_barrier_certificate (n : ℕ) (p : Fin n → Bool) :
    IsHSOSBarrierCertificate (zGateSystem n p) (zGateUnsafe n p)
      (unitSpherePoly n) (zGateInitPoly n p) (zGateUnsafePoly n p)
      (zGateBarrier n p) 1 0 0 (1 / 10 : ℝ)
      ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1]
      (fun _ ↦ ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 1])
      (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0)
      (fun _ _ _ ↦ 0) := by
  have hOne : IsHSOS (fun _ : (Fin n → Bool) → ℂ ↦ (1 : ℂ)) :=
    IsHSOS.of_nonneg_real (by norm_num)
  have hZero : IsHSOS (fun _ : (Fin n → Bool) → ℂ ↦ (0 : ℂ)) := IsHSOS.zero
  have hSphereEq : unitSphere (Fin n → Bool) = semialgebraicSet (unitSpherePoly n) := by
    ext z
    simp only [mem_unitSphere_iff, mem_semialgebraicSet_iff, Fin.forall_fin_two, unitSpherePoly,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · intro h; constructor <;> linarith
    · rintro ⟨h1, h2⟩; linarith
  refine
    { stateSpace_eq := by
        rw [zGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_stateSpace]
        exact hSphereEq
      initSet_eq := ?_
      unsafeSet_eq := ?_
      k_pos := le_rfl
      eps_nonneg := le_rfl
      gamma_nonneg := le_rfl
      buffer_gt := by norm_num
      hsos_lamInit := fun i ↦ by fin_cases i <;> assumption
      hsos_lamU := fun _ i ↦ by fin_cases i <;> assumption
      hsos_lamStep := fun _ _ ↦ hZero
      hsos_lamMode := fun _ _ ↦ hZero
      hsos_lamInd := fun _ _ ↦ hZero
      hsos_initial := ?_
      hsos_unsafe := ?_
      hsos_diff := ?_
      hsos_mode := ?_
      hsos_ind := ?_ }
  · ext z
    rw [zGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet, mem_semialgebraicSet_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      rw [mem_unitSphere_iff] at h1
      fin_cases i <;> simp only [zGateInitPoly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [zGateInitPoly, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      exact ⟨mem_unitSphere_iff.mpr (by linarith), by linarith⟩
  · ext z
    rw [mem_semialgebraicSet_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      rw [mem_unitSphere_iff] at h1
      fin_cases i <;> simp only [zGateUnsafePoly, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> linarith
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      simp only [zGateUnsafePoly, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
      exact ⟨mem_unitSphere_iff.mpr (by linarith), by linarith⟩
  · have hEq : (fun z : (Fin n → Bool) → ℂ ↦ (-zGateBarrier n p 0 z : ℂ) -
        ∑ i : Fin 3, (![fun _ ↦ (0 : ℂ), fun _ ↦ 0, fun _ ↦ 1] i z) *
          (zGateInitPoly n p i z : ℂ)) = fun _ ↦ 0 := by
      ext z
      simp only [zGateBarrier, zGateInitPoly, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
        one_mul, zero_add]
      push_cast
      ring
    rw [hEq]
    exact hZero
  · intro t
    have hEq : (fun z : (Fin n → Bool) → ℂ ↦ (zGateBarrier n p t z : ℂ) -
        ∑ i : Fin 3, (![fun _ ↦ (1 : ℂ), fun _ ↦ 0, fun _ ↦ 1] i z) *
          (zGateUnsafePoly n p i z : ℂ) - ((1 / 10 : ℝ) : ℂ)) = fun _ ↦ 0 := by
      ext z
      have hsplit : ∑ j : Fin n → Bool, ‖z j‖ ^ 2 =
          ‖z p‖ ^ 2 + ∑ j ∈ Finset.univ.erase p, ‖z j‖ ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j ↦ ‖z j‖ ^ 2) (Finset.mem_univ p)).symm
      simp only [zGateBarrier, zGateUnsafePoly, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_mul,
        zero_mul, add_zero, hsplit]
      push_cast
      ring
    rw [hEq]
    exact hZero
  · intro t
    have hEq : (fun z : (Fin n → Bool) → ℂ ↦
        -(zGateBarrier n p t ((zGateSystem n p).step t z) : ℂ) +
          (zGateBarrier n p t z : ℂ) -
          ∑ i : Fin 2, (0 : ℂ) * (unitSpherePoly n i z : ℂ) + ((0 : ℝ) : ℂ)) = fun _ ↦ 0 := by
      ext z
      rw [zGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_step]
      simp [zGateBarrier, zGateUnitary_norm_apply]
    rw [hEq]
    exact hZero
  · intro t
    have hEq : (fun z : (Fin n → Bool) → ℂ ↦
        -(zGateBarrier n p (t + 1) z : ℂ) + (zGateBarrier n p t z : ℂ) -
          ∑ i : Fin 2, (0 : ℂ) * (unitSpherePoly n i z : ℂ) + ((0 : ℝ) : ℂ)) = fun _ ↦ 0 := by
      ext z
      simp [zGateBarrier]
    rw [hEq]
    exact hZero
  · intro r
    have hEq : (fun z : (Fin n → Bool) → ℂ ↦
        -(zGateBarrier n p (r * 1 + 1) ((zGateSystem n p).traceFrom (r * 1) z 1) : ℂ) +
          (zGateBarrier n p (r * 1) z : ℂ) -
          ∑ i : Fin 2, (0 : ℂ) * (unitSpherePoly n i z : ℂ)) = fun _ ↦ 0 := by
      ext z
      rw [DiscreteTimeComplexSystem.traceFrom_succ, DiscreteTimeComplexSystem.traceFrom_zero,
        zGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_step]
      simp [zGateBarrier, zGateUnitary_norm_apply]
    rw [hEq]
    exact hZero

/-- **Safety of the `n`-qubit Phase (`Z`) Gate system** (`sec:case:z`, `app:case:z`,
`main.tex:558-581`, `834-848`) proved directly via Lemma 1 (`hsos_barrier_safe`). -/
theorem zGate_safe (n : ℕ) (p : Fin n → Bool) :
    (zGateSystem n p).IsSafe (zGateUnsafe n p) :=
  hsos_barrier_safe (zGate_hsos_barrier_certificate n p)

/-- Unconditional non-degenerate intended-domain joint-hypothesis witness on a 2-qubit (`ℂ⁴`)
quantum circuit system: both initial and unsafe regions are nonempty, the unitary dynamics is
nontrivial (`Z^{⊗ 2} ≠ I`), `g_I, g_0, g_u, B` are genuine conjugate-flattening polynomials, and
both `IsHSOSBarrierCertificate` and `IsKInductiveBarrierCertificate` hold simultaneously. -/
theorem zGate_joint_nonvacuity :
    let p : Fin 2 → Bool := fun _ ↦ false
    (zGateSystem 2 p).initSet.Nonempty ∧
    (zGateUnsafe 2 p).Nonempty ∧
    (zGateUnitary 2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ≠ 1 ∧
    (∀ i, IsConjugateFlatteningPoly (unitSpherePoly 2 i)) ∧
    (∀ i, IsConjugateFlatteningPoly (zGateInitPoly 2 p i)) ∧
    (∀ i, IsConjugateFlatteningPoly (zGateUnsafePoly 2 p i)) ∧
    (∀ t, IsConjugateFlatteningPoly (zGateBarrier 2 p t)) ∧
    IsKInductiveBarrierCertificate (zGateSystem 2 p) (zGateUnsafe 2 p)
      (zGateBarrier 2 p) 1 0 0 (1 / 10 : ℝ) := by
  intro p
  have hSumPoly : IsConjugateFlatteningPoly
      (fun z : (Fin 2 → Bool) → ℂ ↦ ∑ j : Fin 2 → Bool, ‖z j‖ ^ 2) :=
    IsConjugateFlatteningPoly.sum Finset.univ fun j _ ↦ isConjugateFlatteningPoly_normSq_coord j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, zGateBarrier_isConjugateFlatteningPoly 2 p,
    hsos_barrier_satisfies_timesafe (zGate_hsos_barrier_certificate 2 p)⟩
  · rw [zGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet]
    refine ⟨fun x ↦ if x = p then 1 else 0, ?_, ?_⟩
    · rw [mem_unitSphere_iff, Finset.sum_eq_single p]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · simp; norm_num
  · let q : Fin 2 → Bool := fun i ↦ i == 0
    have hqp : q ≠ p := by
      intro h
      have h0 := congrFun h 0
      simp [q, p] at h0
    refine ⟨fun x ↦ if x = q then 1 else 0, ?_, ?_⟩
    · rw [mem_unitSphere_iff, Finset.sum_eq_single q]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    · rw [Finset.sum_eq_single q]
      · simp; norm_num
      · intro b _ hbq; simp [hbq]
      · intro hnot; exact (hnot (Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ q⟩)).elim
  · intro h1
    let q : Fin 2 → Bool := fun i ↦ i == 0
    have hq := congrFun (congrFun h1 q) q
    have hdot : allOnes 2 ⬝ᵥ q = true := by
      decide
    simp [zGateUnitary, Cslib.Quantum.pauliZPow_apply, hdot, Cslib.BitString.signVal] at hq
    norm_num at hq
  · intro i
    fin_cases i
    · exact (isConjugateFlatteningPoly_const 1).sub hSumPoly
    · exact hSumPoly.sub (isConjugateFlatteningPoly_const 1)
  · intro i
    fin_cases i
    · exact (isConjugateFlatteningPoly_const 1).sub hSumPoly
    · exact hSumPoly.sub (isConjugateFlatteningPoly_const 1)
    · exact (isConjugateFlatteningPoly_normSq_coord p).sub
        (isConjugateFlatteningPoly_const (9 / 10 : ℝ))
  · intro i
    fin_cases i
    · exact (isConjugateFlatteningPoly_const 1).sub hSumPoly
    · exact hSumPoly.sub (isConjugateFlatteningPoly_const 1)
    · exact (IsConjugateFlatteningPoly.sum (Finset.univ.erase p)
        fun j _ ↦ isConjugateFlatteningPoly_normSq_coord j).sub
        (isConjugateFlatteningPoly_const (1 / 5 : ℝ))

/-- Factual formalization note on the 3-decimal-place rounded barrier printed in Section 6.2
(`main.tex:578`): evaluating
`B_printed(z) = 4.453 - 0.848 z_0^2 - 3.871 z_0 \bar{z}_0 + 2.274 z_1 \bar{z}_1 - 0.848 \bar{z}_0^2`
at the valid initial quantum state `z = (i, 0) ∈ Z₀` (where `|z_0|^2 + |z_1|^2 = 1` and
`|z_0|^2 = 1 ≥ 0.9`) gives `B_printed(i, 0) = 2.278 > 0`, violating Equation `(1a)`. -/
theorem zGate_printed_barrier_counterexample :
    let Bprinted : (Fin 2 → ℂ) → ℂ := fun z ↦
      (4453 / 1000 : ℂ) - (848 / 1000 : ℂ) * z 0 ^ 2 -
        (3871 / 1000 : ℂ) * (z 0 * star (z 0)) +
        (2274 / 1000 : ℂ) * (z 1 * star (z 1)) -
        (848 / 1000 : ℂ) * star (z 0) ^ 2
    let z : Fin 2 → ℂ := ![Complex.I, 0]
    z ∈ unitSphere (Fin 2) ∧ (9 / 10 : ℝ) ≤ ‖z 0‖ ^ 2 ∧
      (Bprinted z).im = 0 ∧ (Bprinted z).re = (2278 / 1000 : ℝ) ∧ 0 < (Bprinted z).re := by
  intro Bprinted z
  have hz0 : z 0 = Complex.I := rfl
  have hz1 : z 1 = 0 := rfl
  have hval : Bprinted z = (2278 / 1000 : ℂ) := by
    simp only [Bprinted, hz0, hz1, Complex.star_def, Complex.conj_I, Complex.I_sq, neg_sq,
      zero_mul, mul_zero, add_zero]
    have hI : Complex.I * -Complex.I = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    rw [hI]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_unitSphere_iff]; simp [Fin.sum_univ_two, hz0, hz1]
  · simp [hz0]; norm_num
  · rw [hval]; norm_num
  · rw [hval]; norm_num
  · rw [hval]; norm_num

/-! ### Case Study 2: NOT (`X`) Gate (`sec:case:x`, `main.tex:582-610`) -/

/-- Disturbance parameter `err = 1 / 10^(n + 1)` for Sections 6.3 and 6.5 (`main.tex:597, 697`). -/
noncomputable def caseStudyErr (n : ℕ) : ℝ :=
  1 / (10 : ℝ) ^ (n + 1)

/-- `caseStudyErr n > 0` for all `n`. -/
theorem caseStudyErr_pos (n : ℕ) : 0 < caseStudyErr n := by
  rw [caseStudyErr]
  positivity

/-- Initial region `Z₀` for the `n`-qubit NOT (`X`) gate case study (`main.tex:593`). -/
def xGateInit (n : ℕ) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) |
    ∀ j : Fin n → Bool,
      1 / (2 : ℝ) ^ n - caseStudyErr n ≤ ‖z j‖ ^ 2 ∧
      ‖z j‖ ^ 2 ≤ 1 / (2 : ℝ) ^ n + caseStudyErr n }

/-- `xGateInit n` is a subset of `unitSphere (Fin n → Bool)`. -/
theorem xGateInit_subset_unitSphere (n : ℕ) :
    xGateInit n ⊆ unitSphere (Fin n → Bool) := fun _ h ↦ h.1

/-- Unsafe region `Z_u^p` for the `n`-qubit NOT (`X`) gate case study (`main.tex:594`). -/
def xGateUnsafe (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | 1 / (2 : ℝ) ^ n + 2 * caseStudyErr n ≤ ‖z p‖ ^ 2 }

/-- Dynamical system `f_t(z) = X^{⊗ n} z` for the `n`-qubit NOT gate case study (`main.tex:587`). -/
def xGateSystem (n : ℕ) : DiscreteTimeComplexSystem (Fin n → Bool) :=
  DiscreteTimeComplexSystem.ofRepeatedUnitary (xGateUnitary n) (xGateInit n)
    (xGateInit_subset_unitSphere n)

/-- Time-invariant 1-inductive barrier certificate for the `n`-qubit NOT gate system:
`B(z) = max(|z_p|^2, |z_{p + 1^n}|^2) - (1 / 2^n + err)`. -/
noncomputable def xGateBarrier (n : ℕ) (p : Fin n → Bool) : ℕ → ((Fin n → Bool) → ℂ) → ℝ :=
  fun _ z ↦ max (‖z p‖ ^ 2) (‖z (p + allOnes n)‖ ^ 2) - (1 / (2 : ℝ) ^ n + caseStudyErr n)

/-- `xGateBarrier n p` is a valid 1-inductive barrier certificate (`k = 1, ε = 0, γ = 0, d = err`)
for `xGateSystem n` and `xGateUnsafe n p`. -/
theorem xGate_barrier_certificate (n : ℕ) (p : Fin n → Bool) :
    IsKInductiveBarrierCertificate (xGateSystem n) (xGateUnsafe n p)
      (xGateBarrier n p) 1 0 0 (caseStudyErr n) := by
  have hinv : ∀ z : (Fin n → Bool) → ℂ,
      xGateBarrier n p 0 ((xGateUnitary n : Matrix _ _ ℂ) *ᵥ z) = xGateBarrier n p 0 z := by
    intro z
    simp only [xGateBarrier, xGateUnitary_mulVec_apply, Cslib.BitString.add_cancel_right, max_comm]
  refine
    { k_pos := le_rfl
      eps_nonneg := le_rfl
      gamma_nonneg := le_rfl
      buffer_gt := by simpa using caseStudyErr_pos n
      initial := ?_
      unsafe_ge := ?_
      diff := ?_
      mode := ?_
      ind := ?_ }
  · intro z hz
    rw [xGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_initSet] at hz
    have hp := (hz.2 p).2
    have hq := (hz.2 (p + allOnes n)).2
    have hmax : max (‖z p‖ ^ 2) (‖z (p + allOnes n)‖ ^ 2) ≤ 1 / (2 : ℝ) ^ n + caseStudyErr n :=
      max_le hp hq
    simp only [xGateBarrier]
    linarith
  · intro z hz _
    have hp : 1 / (2 : ℝ) ^ n + 2 * caseStudyErr n ≤ ‖z p‖ ^ 2 := hz.2
    have hle : ‖z p‖ ^ 2 ≤ max (‖z p‖ ^ 2) (‖z (p + allOnes n)‖ ^ 2) := le_max_left _ _
    simp only [xGateBarrier]
    linarith
  · intro z _ t
    rw [xGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_step]
    change xGateBarrier n p 0 ((xGateUnitary n : Matrix _ _ ℂ) *ᵥ z) - xGateBarrier n p 0 z ≤ 0
    rw [hinv z, sub_self]
  · intro z _ _
    simp [xGateBarrier]
  · intro z _ r
    simp only [DiscreteTimeComplexSystem.traceFrom_succ, DiscreteTimeComplexSystem.traceFrom_zero,
      Nat.add_zero, xGateSystem, DiscreteTimeComplexSystem.ofRepeatedUnitary_step]
    change xGateBarrier n p 0 ((xGateUnitary n : Matrix _ _ ℂ) *ᵥ z) - xGateBarrier n p 0 z ≤ 0
    rw [hinv z, sub_self]

/-- **Safety of the `n`-qubit NOT (`X`) Gate system** (`sec:case:x`, `main.tex:582-610`) for all
`n` qubits and all target states `p`. -/
theorem xGate_safe (n : ℕ) (p : Fin n → Bool) :
    (xGateSystem n).IsSafe (xGateUnsafe n p) :=
  kInductiveBarrier_safe (xGate_barrier_certificate n p)

/-! ### Case Study 3: Alternating `X` and `Z` Gates (`sec:case:h`, `main.tex:611-653`) -/

/-- Initial region `Z₀^p = {z ∈ Z | |z_p|^2 ≥ 0.9}` for the alternating `X`/`Z` case study
(`main.tex:636`). -/
def xzAltInit (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | (9 / 10 : ℝ) ≤ ‖z p‖ ^ 2 }

/-- `xzAltInit n p` is a subset of `unitSphere (Fin n → Bool)`. -/
theorem xzAltInit_subset_unitSphere (n : ℕ) (p : Fin n → Bool) :
    xzAltInit n p ⊆ unitSphere (Fin n → Bool) := fun _ h ↦ h.1

/-- Unsafe region `Z_u^p = {z ∈ Z | 0.2 ≤ |z_p|^2 ≤ 0.8}` for the alternating `X`/`Z` case study
(`main.tex:637`). -/
def xzAltUnsafe (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | (1 / 5 : ℝ) ≤ ‖z p‖ ^ 2 ∧ ‖z p‖ ^ 2 ≤ (4 / 5 : ℝ) }

/-- Dynamical system alternating `X^{⊗ n}` (even steps) and `Z^{⊗ n}` (odd steps)
(`main.tex:626-629`). -/
noncomputable def xzAltSystem (n : ℕ) (p : Fin n → Bool) :
    DiscreteTimeComplexSystem (Fin n → Bool) :=
  DiscreteTimeComplexSystem.ofAlternatingUnitaries (xGateUnitary n) (zGateUnitary n)
    (xzAltInit n p) (xzAltInit_subset_unitSphere n p)

/-- Time-invariant 1-inductive barrier certificate for the `n`-qubit alternating `X`/`Z` system:
`B(z) = max(min(|z_p|^2, 1 - |z_p|^2), min(|z_{p + 1^n}|^2, 1 - |z_{p + 1^n}|^2)) - 0.1`. -/
noncomputable def xzAltBarrier (n : ℕ) (p : Fin n → Bool) : ℕ → ((Fin n → Bool) → ℂ) → ℝ :=
  fun _ z ↦
    max (min (‖z p‖ ^ 2) (1 - ‖z p‖ ^ 2))
      (min (‖z (p + allOnes n)‖ ^ 2) (1 - ‖z (p + allOnes n)‖ ^ 2)) - (1 / 10 : ℝ)

/-- `xzAltBarrier n p` is a valid 1-inductive barrier certificate (`k = 1, ε = 0, γ = 0, d = 0.1`)
for `xzAltSystem n p` and `xzAltUnsafe n p` whenever `1 ≤ n`. -/
theorem xzAlt_barrier_certificate {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Bool) :
    IsKInductiveBarrierCertificate (xzAltSystem n p) (xzAltUnsafe n p)
      (xzAltBarrier n p) 1 0 0 (1 / 10 : ℝ) := by
  have hXinv : ∀ z : (Fin n → Bool) → ℂ,
      xzAltBarrier n p 0 ((xGateUnitary n : Matrix _ _ ℂ) *ᵥ z) = xzAltBarrier n p 0 z := by
    intro z
    simp only [xzAltBarrier, xGateUnitary_mulVec_apply, Cslib.BitString.add_cancel_right, max_comm]
  have hZinv : ∀ z : (Fin n → Bool) → ℂ,
      xzAltBarrier n p 0 ((zGateUnitary n : Matrix _ _ ℂ) *ᵥ z) = xzAltBarrier n p 0 z := by
    intro z
    simp only [xzAltBarrier, zGateUnitary_norm_apply]
  have hStepInv : ∀ (t : ℕ) (z : (Fin n → Bool) → ℂ),
      xzAltBarrier n p 0 ((xzAltSystem n p).step t z) = xzAltBarrier n p 0 z := by
    intro t z
    rw [xzAltSystem, DiscreteTimeComplexSystem.ofAlternatingUnitaries_step]
    split_ifs
    · exact hXinv z
    · exact hZinv z
  refine
    { k_pos := le_rfl
      eps_nonneg := le_rfl
      gamma_nonneg := le_rfl
      buffer_gt := by norm_num
      initial := ?_
      unsafe_ge := ?_
      diff := ?_
      mode := ?_
      ind := ?_ }
  · intro z hz
    rw [xzAltSystem, DiscreteTimeComplexSystem.ofAlternatingUnitaries_initSet] at hz
    have hSphere : ∑ j : Fin n → Bool, ‖z j‖ ^ 2 = 1 := mem_unitSphere_iff.mp hz.1
    have hp : (9 / 10 : ℝ) ≤ ‖z p‖ ^ 2 := hz.2
    have hne : p + allOnes n ≠ p := add_allOnes_ne_self hn p
    have hpair : ‖z p‖ ^ 2 + ‖z (p + allOnes n)‖ ^ 2 ≤ 1 := by
      have hsub : ({p, p + allOnes n} : Finset (Fin n → Bool)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin n → Bool ↦ ‖z j‖ ^ 2)
        hsub (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.sum_pair hne.symm, hSphere] at hle
      exact hle
    have h1 : min (‖z p‖ ^ 2) (1 - ‖z p‖ ^ 2) ≤ 1 / 10 := le_trans (min_le_right _ _) (by linarith)
    have h2 : min (‖z (p + allOnes n)‖ ^ 2) (1 - ‖z (p + allOnes n)‖ ^ 2) ≤ 1 / 10 :=
      le_trans (min_le_left _ _) (by linarith)
    have hmax := max_le h1 h2
    simp only [xzAltBarrier]
    linarith
  · intro z hz _
    have hmin : (1 / 5 : ℝ) ≤ min (‖z p‖ ^ 2) (1 - ‖z p‖ ^ 2) :=
      le_min hz.2.1 (by linarith [hz.2.2])
    have hmax : min (‖z p‖ ^ 2) (1 - ‖z p‖ ^ 2) ≤
        max (min (‖z p‖ ^ 2) (1 - ‖z p‖ ^ 2))
          (min (‖z (p + allOnes n)‖ ^ 2) (1 - ‖z (p + allOnes n)‖ ^ 2)) := le_max_left _ _
    simp only [xzAltBarrier]
    linarith
  · intro z _ t
    change xzAltBarrier n p 0 ((xzAltSystem n p).step t z) - xzAltBarrier n p 0 z ≤ 0
    rw [hStepInv t z, sub_self]
  · intro z _ _
    simp [xzAltBarrier]
  · intro z _ r
    simp only [DiscreteTimeComplexSystem.traceFrom_succ, DiscreteTimeComplexSystem.traceFrom_zero,
      Nat.add_zero]
    change xzAltBarrier n p 0 ((xzAltSystem n p).step (r * 1) z) - xzAltBarrier n p 0 z ≤ 0
    rw [hStepInv (r * 1) z, sub_self]

/-- **Safety of the `n`-qubit Alternating `X` and `Z` Gates system** (`sec:case:h`,
`main.tex:611-653`) for all `n ≥ 1` qubits and all target states `p`. -/
theorem xzAlt_safe {n : ℕ} (hn : 1 ≤ n) (p : Fin n → Bool) :
    (xzAltSystem n p).IsSafe (xzAltUnsafe n p) :=
  kInductiveBarrier_safe (xzAlt_barrier_certificate hn p)

/-! ### Case Study 4: Grover's Algorithm (`sec:case:grover`, `main.tex:655-715`) -/

/-- Grover phase oracle matrix `O |x⟩ = (-1)^{h(x)} |x⟩` marking the unique element `m`
(`main.tex:668`). -/
def groverOracleMat (n : ℕ) (m : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x ↦ if x = m then (-1 : ℂ) else 1

/-- Grover diffusion matrix `D = 2 |φ⟩⟨φ| - I` (`main.tex:668`). -/
noncomputable def groverDiffusionMat (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ (2 : ℂ) / ((2 : ℂ) ^ n) - if x = y then 1 else 0

/-- The Grover oracle matrix is unitary. -/
theorem groverOracleMat_mem_unitaryGroup (n : ℕ) (m : Fin n → Bool) :
    groverOracleMat n m ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [groverOracleMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    by_cases hxm : x = m <;> simp [hxm]
  · simp [hxy]

/-- The Grover diffusion matrix is unitary. -/
theorem groverDiffusionMat_mem_unitaryGroup (n : ℕ) :
    groverDiffusionMat n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  have hH : (groverDiffusionMat n)ᴴ = groverDiffusionMat n := by
    ext x y
    simp only [Matrix.conjTranspose_apply, groverDiffusionMat, Matrix.of_apply, Complex.star_def,
      map_sub, map_div₀, map_pow, map_ofNat]
    by_cases hxy : y = x
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hH]
  ext x y
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) = (2 : ℂ) ^ n := by
    simp
  have hNne : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  simp only [Matrix.mul_apply, groverDiffusionMat, Matrix.of_apply, Matrix.one_apply]
  have hexpand : ∀ w : Fin n → Bool,
      ((2 : ℂ) / (2 : ℂ) ^ n - if x = w then 1 else 0) *
        ((2 : ℂ) / (2 : ℂ) ^ n - if w = y then 1 else 0) =
      (4 : ℂ) / ((2 : ℂ) ^ n) ^ 2 -
        (if x = w then (2 : ℂ) / (2 : ℂ) ^ n else 0) -
        (if w = y then (2 : ℂ) / (2 : ℂ) ^ n else 0) +
        (if x = w ∧ w = y then (1 : ℂ) else 0) := by
    intro w
    by_cases h1 : x = w
    · subst h1
      by_cases h2 : x = y
      · subst h2; simp; ring
      · simp [h2]; ring
    · by_cases h2 : w = y
      · subst h2; simp [h1]; ring
      · simp [h1, h2]; ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, hcard]
  have hsum1 : ∑ w : Fin n → Bool, (if x = w then (2 : ℂ) / (2 : ℂ) ^ n else 0) =
      (2 : ℂ) / (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro w _ hwx; simp [hwx.symm]
    · simp
  have hsum2 : ∑ w : Fin n → Bool, (if w = y then (2 : ℂ) / (2 : ℂ) ^ n else 0) =
      (2 : ℂ) / (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hwy; simp [hwy]
    · simp
  have hsum3 : ∑ w : Fin n → Bool, (if x = w ∧ w = y then (1 : ℂ) else 0) =
      if x = y then 1 else 0 := by
    by_cases hxy : x = y
    · subst hxy
      rw [Finset.sum_eq_single x]
      · simp
      · intro w _ hwx; simp [hwx]
      · simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases h1 : x = w
      · subst h1; simp [hxy]
      · simp [h1]
  rw [hsum1, hsum2, hsum3]
  have hcancel : (2 : ℂ) ^ n * (4 / ((2 : ℂ) ^ n) ^ 2) - 2 / (2 : ℂ) ^ n - 2 / (2 : ℂ) ^ n = 0 := by
    field_simp [hNne]
    ring
  rw [hcancel, zero_add]

/-- The Grover oracle unitary operator `O`. -/
def groverOracle (n : ℕ) (m : Fin n → Bool) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨groverOracleMat n m, groverOracleMat_mem_unitaryGroup n m⟩

/-- The Grover diffusion unitary operator `D`. -/
noncomputable def groverDiffusion (n : ℕ) : unitaryGroup (Fin n → Bool) ℂ :=
  ⟨groverDiffusionMat n, groverDiffusionMat_mem_unitaryGroup n⟩

/-- The alternating Grover dynamical system (`main.tex:684-689`), applying `O` on even steps and
`D` on odd steps. -/
noncomputable def groverSystem (n : ℕ) (m : Fin n → Bool)
    (initSet : Set ((Fin n → Bool) → ℂ)) (hInit : initSet ⊆ unitSphere (Fin n → Bool)) :
    DiscreteTimeComplexSystem (Fin n → Bool) :=
  DiscreteTimeComplexSystem.ofAlternatingUnitaries (groverOracle n m) (groverDiffusion n)
    initSet hInit

/-- Uniform superposition state `|φ⟩ = 2^{-n/2} ∑_x |x⟩` (`main.tex:669`). -/
noncomputable def groverUniform (n : ℕ) : (Fin n → Bool) → ℂ :=
  fun _ ↦ ((1 / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ)

/-- Unmarked uniform superposition `|¬m⟩ = (2^n - 1)^{-1/2} ∑_{x ≠ m} |x⟩` (`main.tex:677`). -/
noncomputable def groverUnmarked (n : ℕ) (m : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun x ↦ if x = m then 0 else ((1 / Real.sqrt ((2 : ℝ) ^ n - 1) : ℝ) : ℂ)

/-- Marked basis state `|m⟩` (`main.tex:675`). -/
def groverMarked (n : ℕ) (m : Fin n → Bool) : (Fin n → Bool) → ℂ :=
  fun x ↦ if x = m then 1 else 0

/-- Grover rotation angle `θ = 2 arcsin(2^{-n/2}) ∈ [0, π/2]` (`main.tex:677`). -/
noncomputable def groverTheta (n : ℕ) : ℝ :=
  2 * Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ n))

private theorem two_pow_ge_two {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
  have h : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  exact_mod_cast h

/-- `groverTheta n` satisfies `0 ≤ θ ≤ π / 2` and `sin θ = 2 √(2^n - 1) / 2^n` for `1 ≤ n`
(`main.tex:677`). -/
theorem groverTheta_spec {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ groverTheta n ∧ groverTheta n ≤ Real.pi / 2 ∧
      Real.sin (groverTheta n) = 2 * Real.sqrt ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hSqrtPos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hNpos
  have hArgNonneg : (0 : ℝ) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n) := by positivity
  have hArgLeInvSqrt2 : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ Real.sqrt 2 / 2 := by
    have h1 : Real.sqrt 2 ≤ Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_le_sqrt hN2
    have h2 : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1 / Real.sqrt 2 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) h1
    have h3 : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 2 by norm_num)]
      linarith
    linarith
  have hArgLe1 : 1 / Real.sqrt ((2 : ℝ) ^ n) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    exact (div_le_one hSqrtPos).mpr h1
  refine ⟨?_, ?_, ?_⟩
  · rw [groverTheta]
    have := Real.arcsin_nonneg.mpr hArgNonneg
    linarith
  · rw [groverTheta]
    have hle : Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ n)) ≤ Real.arcsin (Real.sqrt 2 / 2) :=
      Real.arcsin_le_arcsin hArgLeInvSqrt2
    have hpi4 : Real.arcsin (Real.sqrt 2 / 2) = Real.pi / 4 := by
      rw [← Real.sin_pi_div_four, Real.arcsin_sin] <;> linarith [Real.pi_pos]
    linarith
  · rw [groverTheta, Real.sin_two_mul, Real.sin_arcsin (by linarith) hArgLe1, Real.cos_arcsin]
    have hsq : (1 / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 = 1 / (2 : ℝ) ^ n := by
      rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
    rw [hsq]
    have hsub : 1 - 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
      field_simp [hNpos.ne']
    rw [hsub, Real.sqrt_div (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ n - 1)]
    field_simp [hSqrtPos.ne', hNpos.ne']
    rw [Real.sq_sqrt hNpos.le]

private theorem cos_groverTheta {n : ℕ} (hn : 1 ≤ n) :
    Real.cos (groverTheta n) = ((2 : ℝ) ^ n - 2) / (2 : ℝ) ^ n := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [groverTheta, Real.cos_two_mul, Real.cos_arcsin]
  have hsq : (1 / Real.sqrt ((2 : ℝ) ^ n)) ^ 2 = 1 / (2 : ℝ) ^ n := by
    rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
  rw [hsq, Real.sq_sqrt (by
    have hinv : 1 / (2 : ℝ) ^ n ≤ 1 := (div_le_one hNpos).mpr (by linarith)
    linarith)]
  field_simp [hNpos.ne']
  ring

private theorem grover_mulVec_unmarked {n : ℕ} (hn : 1 ≤ n) (m : Fin n → Bool) :
    (groverDiffusionMat n * groverOracleMat n m) *ᵥ groverUnmarked n m =
      (Real.cos (groverTheta n) : ℂ) • groverUnmarked n m +
        (Real.sin (groverTheta n) : ℂ) • groverMarked n m := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hNm1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hSqrtNm1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n - 1) := Real.sqrt_pos.mpr hNm1
  have hTheta := (groverTheta_spec hn).2.2
  have hCos := cos_groverTheta hn
  have hO : groverOracleMat n m *ᵥ groverUnmarked n m = groverUnmarked n m := by
    ext x
    simp only [groverOracleMat, Matrix.mulVec_diagonal, groverUnmarked]
    by_cases hxm : x = m <;> simp [hxm]
  rw [← Matrix.mulVec_mulVec, hO]
  have hsum : ∑ y : Fin n → Bool, groverUnmarked n m y =
      ((Real.sqrt ((2 : ℝ) ^ n - 1) : ℝ) : ℂ) := by
    have hcard : (Finset.univ.erase m).card = 2 ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ]
      simp
    have h1 : ∑ y : Fin n → Bool, groverUnmarked n m y =
        ∑ y ∈ Finset.univ.erase m, ((1 / Real.sqrt ((2 : ℝ) ^ n - 1) : ℝ) : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [groverUnmarked, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp [Finset.ne_of_mem_erase hy]
    rw [h1, Finset.sum_const, hcard, nsmul_eq_mul]
    have hnat : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]
      simp
    have hreal : ((2 ^ n - 1 : ℕ) : ℝ) * (1 / Real.sqrt ((2 : ℝ) ^ n - 1)) =
        Real.sqrt ((2 : ℝ) ^ n - 1) := by
      rw [hnat]
      have hsq := Real.mul_self_sqrt hNm1.le
      field_simp [hSqrtNm1.ne']
      linarith
    have hc := congrArg Complex.ofReal hreal
    push_cast at hc ⊢
    exact hc
  ext x
  simp only [groverDiffusionMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  have hdiag : ∑ y : Fin n → Bool, (if x = y then (1 : ℂ) else 0) * groverUnmarked n m y =
      groverUnmarked n m x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [hyx.symm]
    · simp
  rw [hdiag]
  by_cases hxm : x = m
  · subst hxm
    simp only [groverUnmarked, groverMarked, ↓reduceIte, sub_zero, mul_zero, zero_add, mul_one,
      hTheta]
    push_cast
    ring
  · simp only [groverUnmarked, groverMarked, hxm, ↓reduceIte, mul_zero, add_zero, hCos]
    have hreal : 2 / (2 : ℝ) ^ n * Real.sqrt ((2 : ℝ) ^ n - 1) -
        1 / Real.sqrt ((2 : ℝ) ^ n - 1) =
        ((2 : ℝ) ^ n - 2) / (2 : ℝ) ^ n * (1 / Real.sqrt ((2 : ℝ) ^ n - 1)) := by
      have hsq := Real.mul_self_sqrt hNm1.le
      field_simp [hNpos.ne', hSqrtNm1.ne']
      nlinarith
    have hc := congrArg Complex.ofReal hreal
    push_cast at hc ⊢
    exact hc

private theorem grover_mulVec_marked {n : ℕ} (hn : 1 ≤ n) (m : Fin n → Bool) :
    (groverDiffusionMat n * groverOracleMat n m) *ᵥ groverMarked n m =
      (-Real.sin (groverTheta n) : ℂ) • groverUnmarked n m +
        (Real.cos (groverTheta n) : ℂ) • groverMarked n m := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hNm1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hSqrtNm1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n - 1) := Real.sqrt_pos.mpr hNm1
  have hTheta := (groverTheta_spec hn).2.2
  have hCos := cos_groverTheta hn
  have hO : groverOracleMat n m *ᵥ groverMarked n m = -groverMarked n m := by
    ext x
    simp only [groverOracleMat, Matrix.mulVec_diagonal, groverMarked, Pi.neg_apply]
    by_cases hxm : x = m <;> simp [hxm]
  rw [← Matrix.mulVec_mulVec, hO, Matrix.mulVec_neg]
  ext x
  simp only [Pi.neg_apply, groverDiffusionMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
    groverMarked, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, mul_one]
    by_cases hxm : x = m
    · subst hxm
      simp only [groverUnmarked, ↓reduceIte, mul_zero, zero_add, mul_one, hCos]
      have hreal : -(2 / (2 : ℝ) ^ n - 1) = ((2 : ℝ) ^ n - 2) / (2 : ℝ) ^ n := by
        field_simp [hNpos.ne']
        ring
      have hc := congrArg Complex.ofReal hreal
      push_cast at hc ⊢
      exact hc
    · simp only [groverUnmarked, hxm, ↓reduceIte, sub_zero, mul_zero, add_zero, hTheta]
      have hreal : -(2 / (2 : ℝ) ^ n) =
          -(2 * Real.sqrt ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n) *
            (1 / Real.sqrt ((2 : ℝ) ^ n - 1)) := by
        field_simp [hNpos.ne', hSqrtNm1.ne']
      have hc := congrArg Complex.ofReal hreal
      push_cast at hc ⊢
      exact hc
  · intro y _ hym; simp [hym]
  · simp

/-- **Geometric evolution of Grover's algorithm** (`main.tex:674-677`):
`G^r |φ⟩ = cos((2r + 1)/2 · θ) |¬m⟩ + sin((2r + 1)/2 · θ) |m⟩` for all `n ≥ 1` and `r ≥ 0`. -/
theorem grover_geometric_evolution {n : ℕ} (hn : 1 ≤ n) (m : Fin n → Bool) (r : ℕ) :
    ((groverDiffusionMat n * groverOracleMat n m) ^ r) *ᵥ groverUniform n =
      (Real.cos (((2 * r + 1 : ℕ) : ℝ) / 2 * groverTheta n) : ℂ) • groverUnmarked n m +
        (Real.sin (((2 * r + 1 : ℕ) : ℝ) / 2 * groverTheta n) : ℂ) • groverMarked n m := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hNm1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  have hSqrtPos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hNpos
  have hSqrtNm1 : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ n - 1) := Real.sqrt_pos.mpr hNm1
  induction r with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    have hhalf : (((2 * 0 + 1 : ℕ) : ℝ) / 2) * groverTheta n =
        Real.arcsin (1 / Real.sqrt ((2 : ℝ) ^ n)) := by
      rw [groverTheta]; push_cast; ring
    have hArgNonneg : (0 : ℝ) ≤ 1 / Real.sqrt ((2 : ℝ) ^ n) := by positivity
    rw [hhalf, Real.sin_arcsin (by linarith)
      ((div_le_one hSqrtPos).mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith))),
      Real.cos_arcsin]
    ext x
    simp only [groverUniform, groverUnmarked, groverMarked, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases hxm : x = m
    · subst hxm; simp
    · simp only [hxm, ↓reduceIte, mul_zero, add_zero]
      have hreal : 1 / Real.sqrt ((2 : ℝ) ^ n) =
          Real.sqrt (1 - (1 / Real.sqrt ((2 : ℝ) ^ n)) ^ 2) *
            (1 / Real.sqrt ((2 : ℝ) ^ n - 1)) := by
        rw [div_pow, one_pow, Real.sq_sqrt hNpos.le]
        have hsub : 1 - 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
          field_simp [hNpos.ne']
        rw [hsub, Real.sqrt_div hNm1.le]
        field_simp [hSqrtPos.ne', hSqrtNm1.ne']
      have hc := congrArg Complex.ofReal hreal
      push_cast at hc ⊢
      exact hc
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, grover_mulVec_unmarked hn m, grover_mulVec_marked hn m]
    set ψ : ℝ := (((2 * r + 1 : ℕ) : ℝ) / 2) * groverTheta n
    have hψ' : (((2 * (r + 1) + 1 : ℕ) : ℝ) / 2) * groverTheta n = ψ + groverTheta n := by
      dsimp only [ψ]; push_cast; ring
    rw [hψ', Real.cos_add, Real.sin_add]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- **Noiseless Grover unmarked probability bound** (`main.tex:679`): for any `n ≥ 1`, any number
of Grover iterations `r`, and any unmarked element `x ≠ m`, the measurement probability of `|x⟩`
is at most `1 / (2^n - 1)`. -/
theorem grover_unmarked_prob_le {n : ℕ} (hn : 1 ≤ n) (m x : Fin n → Bool) (hx : x ≠ m) (r : ℕ) :
    ‖(((groverDiffusionMat n * groverOracleMat n m) ^ r) *ᵥ groverUniform n) x‖ ^ 2 ≤
      1 / ((2 : ℝ) ^ n - 1) := by
  have hN2 : (2 : ℝ) ≤ (2 : ℝ) ^ n := two_pow_ge_two hn
  have hNm1 : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
  rw [grover_geometric_evolution hn m r]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, groverUnmarked, groverMarked, hx,
    ↓reduceIte, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs]
  rw [div_pow, one_pow, Real.sq_sqrt hNm1.le]
  have hcos : Real.cos (↑(2 * r + 1) / 2 * groverTheta n) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hNm1.le]

/-- Noisy initial region `Z₀` for Grover's algorithm specified in Section 6.5
(`main.tex:693-697`). -/
def groverNoisyInit (n : ℕ) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) |
    ∀ j : Fin n → Bool,
      1 / (2 : ℝ) ^ n - caseStudyErr n ≤ ‖z j‖ ^ 2 ∧
      ‖z j‖ ^ 2 ≤ 1 / (2 : ℝ) ^ n + caseStudyErr n ∧
      -Real.sqrt (caseStudyErr n) ≤ (z j).im ∧
      (z j).im ≤ Real.sqrt (caseStudyErr n) }

/-- `groverNoisyInit n` is a subset of `unitSphere (Fin n → Bool)`. -/
theorem groverNoisyInit_subset_unitSphere (n : ℕ) :
    groverNoisyInit n ⊆ unitSphere (Fin n → Bool) := fun _ h ↦ h.1

/-- Unsafe region `Z_u^p = {z ∈ Z | |z_p|^2 ≥ 0.9}` for Grover's algorithm (`main.tex:703`). -/
def groverNoisyUnsafe (n : ℕ) (p : Fin n → Bool) : Set ((Fin n → Bool) → ℂ) :=
  { z ∈ unitSphere (Fin n → Bool) | (9 / 10 : ℝ) ≤ ‖z p‖ ^ 2 }

/-- Mathematical analysis of the Section 6.5 noisy Grover specification (`main.tex:693-704`):
because `groverNoisyInit` constrains `|z_j|^2` and `Im(z_j)` without constraining the sign of
`Re(z_j)`, for `n = 2`, marked state `m = 00`, and unmarked target `p = 10 ≠ m`, the valid
initial state `z₀ = (1/2, 1/2, -1/2, -1/2) ∈ Z₀` reaches `|z₂(p)|^2 = 1 ≥ 0.9` in 2 steps
(`t = 2`), proving that the system as specified is unsafe (explaining why no barrier certificate
exists for this specification). -/
theorem grover_noisy_spec_unsafe :
    let m : Fin 2 → Bool := fun _ ↦ false
    let p : Fin 2 → Bool := ![true, false]
    p ≠ m ∧
      ¬ (groverSystem 2 m (groverNoisyInit 2)
          (groverNoisyInit_subset_unitSphere 2)).IsSafe (groverNoisyUnsafe 2 p) := by
  intro m p
  have hpm : p ≠ m := by
    intro h
    have h0 := congrFun h 0
    simp [p, m] at h0
  refine ⟨hpm, fun hSafe ↦ ?_⟩
  let z0 : (Fin 2 → Bool) → ℂ := fun x ↦ if x 1 = false then (1 / 2 : ℂ) else (-1 / 2 : ℂ)
  have hnorm_sq : ∀ x : Fin 2 → Bool, ‖z0 x‖ ^ 2 = (1 / 4 : ℝ) := by
    intro x
    by_cases hx : x 1 = false <;> simp [z0, hx] <;> norm_num
  have hz0_sphere : z0 ∈ unitSphere (Fin 2 → Bool) := by
    rw [mem_unitSphere_iff]
    simp_rw [hnorm_sq]
    norm_num
  have hz0_init : z0 ∈ groverNoisyInit 2 := by
    refine ⟨hz0_sphere, fun j ↦ ?_⟩
    have herr : 0 < caseStudyErr 2 := caseStudyErr_pos 2
    have hsqrt : 0 ≤ Real.sqrt (caseStudyErr 2) := Real.sqrt_nonneg _
    have him : (z0 j).im = 0 := by
      by_cases hj : j 1 = false <;> simp [z0, hj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hnorm_sq]; norm_num; linarith
    · rw [hnorm_sq]; norm_num; linarith
    · rw [him]; linarith
    · rw [him]; exact hsqrt
  let S := groverSystem 2 m (groverNoisyInit 2) (groverNoisyInit_subset_unitSphere 2)
  have hz0_init' : z0 ∈ S.initSet := by
    dsimp only [S]
    rw [groverSystem, DiscreteTimeComplexSystem.ofAlternatingUnitaries_initSet]
    exact hz0_init
  have hnot := (S.isSafe_iff (groverNoisyUnsafe 2 p)).mp hSafe z0 hz0_init' 2
  apply hnot
  have htrace2 : S.trace z0 2 = groverDiffusionMat 2 *ᵥ (groverOracleMat 2 m *ᵥ z0) := by
    have h2 : S.trace z0 2 = S.step 1 (S.trace z0 1) := S.trace_succ z0 1
    have h1 : S.trace z0 1 = S.step 0 z0 := by
      simpa only [DiscreteTimeComplexSystem.trace_zero] using S.trace_succ z0 0
    rw [h2, h1]
    simp only [S, groverSystem, DiscreteTimeComplexSystem.ofAlternatingUnitaries_step,
      groverOracle, groverDiffusion]
    have h0e : Even (0 : ℕ) := ⟨0, rfl⟩
    have h1o : ¬ Even (1 : ℕ) := by decide
    simp only [h0e, h1o, ↓reduceIte]
  have htrace_mem : S.trace z0 2 ∈ unitSphere (Fin 2 → Bool) := by
    have hmem := S.trace_mem_stateSpace hz0_init' 2
    dsimp only [S] at hmem
    rw [groverSystem, DiscreteTimeComplexSystem.ofAlternatingUnitaries_stateSpace] at hmem
    exact hmem
  refine ⟨htrace_mem, ?_⟩
  rw [htrace2]
  have hval : (groverDiffusionMat 2 *ᵥ (groverOracleMat 2 m *ᵥ z0)) p = (-1 : ℂ) := by
    let b00 : Fin 2 → Bool := ![false, false]
    let b10 : Fin 2 → Bool := ![true, false]
    let b01 : Fin 2 → Bool := ![false, true]
    let b11 : Fin 2 → Bool := ![true, true]
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) = {b00, b10, b01, b11} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx0 : x 0 <;> cases hx1 : x 1
      · left; ext i; fin_cases i <;> simp [b00, hx0, hx1]
      · right; right; left; ext i; fin_cases i <;> simp [b01, hx0, hx1]
      · right; left; ext i; fin_cases i <;> simp [b10, hx0, hx1]
      · right; right; right; ext i; fin_cases i <;> simp [b11, hx0, hx1]
    have hsum : ∑ y : Fin 2 → Bool,
        groverDiffusionMat 2 p y * (groverOracleMat 2 m *ᵥ z0) y = (-1 : ℂ) := by
      rw [huniv]
      have h1 : b00 ∉ ({b10, b01, b11} : Finset (Fin 2 → Bool)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ by simpa [b00, b10] using congrFun h 0,
          fun h ↦ by simpa [b00, b01] using congrFun h 1,
          fun h ↦ by simpa [b00, b11] using congrFun h 0⟩
      have h2 : b10 ∉ ({b01, b11} : Finset (Fin 2 → Bool)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h ↦ by simpa [b10, b01] using congrFun h 0,
          fun h ↦ by simpa [b10, b11] using congrFun h 1⟩
      have h3 : b01 ∉ ({b11} : Finset (Fin 2 → Bool)) := by
        simp only [Finset.mem_singleton]
        exact fun h ↦ by simpa [b01, b11] using congrFun h 0
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      have hp10 : p = b10 := rfl
      have hm00 : b00 = m := by ext i; fin_cases i <;> simp [b00, m]
      have hm10 : b10 ≠ m := hpm
      have hm01 : b01 ≠ m := fun h ↦ by simpa [b01, m] using congrFun h 1
      have hm11 : b11 ≠ m := fun h ↦ by simpa [b11, m] using congrFun h 0
      simp only [groverDiffusionMat, groverOracleMat, Matrix.of_apply, Matrix.mulVec_diagonal,
        hp10, hm00, hm10, hm01, hm11, ↓reduceIte, z0, m, b10, b01, b11,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    exact hsum
  rw [hval]
  norm_num

end Papers.arxiv_2408_07591
