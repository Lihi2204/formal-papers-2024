module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas T. Anderson, Matthew Weippert,
   "Controlled Gates in the Clifford Hierarchy", arXiv:2410.04711,
   https://arxiv.org/abs/2410.04711. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04711.NecessaryConditions

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Appendix A: Alternative Circuit Proofs and Sharp Analysis of Theorem A.2

This module formalizes Appendix A (`main.tex:305-376`) of `arXiv:2410.04711` (*Controlled Gates in
the Clifford Hierarchy*, Jonas T. Anderson and Matthew Weippert).

## Main results

* `Papers.arxiv_2410_04711.controlledGate_conj_xFirstGate`,
  `Papers.arxiv_2410_04711.controlledGate_inv_conj_xFirstGate`: **Lemma A.1** —
  the circuit conjugation identity ${\bf C}(U)(X \otimes I){\bf C}(U)^\dagger =
  {\bf C}(U^2)(X \otimes U^\dagger)$ (and its right-to-left dual
  ${\bf C}(U^\dagger)(X \otimes I){\bf C}(U) = (X \otimes U^\dagger){\bf C}(U^2)$).
* `Papers.arxiv_2410_04711.iterCircuitGate_inCliffordLevel`: iterated circuit descent
  (Equation `\ref{gateForm}`).
* `Papers.arxiv_2410_04711.controlledGate_inCliffordHierarchy_circuit_necessary`:
  **Theorem A.2** (sharp repaired form proved directly via the Appendix A circuit
  recursion) — if ${\bf C}(U) \in \mathcal{CH}$, then $U$ has exact order $2^r$ and projective
  order $2^s$ for some $r, s \in \mathbb{N}$, and there exists $m > 0$ such that
  $U^{2^m} = \pm 1$ and $U^{2^{m-1}}, U^{-2^{m-1}} \in \mathcal{CH}_1$.
* `Papers.arxiv_2410_04711.controlled_hadamard_mem_cliffordLevel_three`:
  ${\bf C}(H) \in \mathcal{CH}_3$ for the single-qubit Hadamard gate `Cslib.Quantum.Gate.hadamard`.
* `Papers.arxiv_2410_04711.counterexample_adx2_hadamard`,
  `Papers.arxiv_2410_04711.counterexample_adx2_identity`: explicit counterexamples showing that
  in Theorem A.2, the exponent $m$ where $U^{2^{m-1}} \in \mathcal{CH}_1$ cannot
  in general be chosen to be the exact-order exponent (for $U = H$, ${\bf C}(H) \in \mathcal{CH}_3$
  and $H$ has exact matrix and projective order $2^1$, yet $H^{2^{1-1}} = H \notin \mathcal{CH}_1$;
  for $U = I$, ${\bf C}(I) \in \mathcal{CH}_1$ yet $I$ has exact order $2^0$).
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section CircuitIdentity

variable {n : ℕ}

/-- $X \otimes I$ commutes with $I \otimes U$:
`xFirstGate n * onTailGate U = onTailGate U * xFirstGate n`. -/
theorem xFirstGate_comm_onTailGate (U : Gate n) :
    xFirstGate n * onTailGate U = onTailGate U * xFirstGate n := by
  rw [onTailGate_eq_directSum]
  exact xFirstGate_mul_directSum U U

/-- **Lemma A.1 (`\label{circ}`, `main.tex:311-327`)**, conjugation form matching $U P U^\dagger$:
${\bf C}(U)(X \otimes I){\bf C}(U)^\dagger = {\bf C}(U^2)(X \otimes U^\dagger)$. -/
theorem controlledGate_conj_xFirstGate (U : Gate n) :
    controlledGate U * xFirstGate n * (controlledGate U)⁻¹ =
      controlledGate (U ^ 2) * (xFirstGate n * onTailGate U⁻¹) := by
  rw [controlledGate_eq_directSum, controlledGate_eq_directSum, directSum_conj_xFirstGate,
    one_mul, inv_one, mul_one, xFirstGate_comm_onTailGate, ← mul_assoc, onTailGate_eq_directSum,
    directSum_mul, one_mul, pow_two, mul_assoc, mul_inv_cancel, mul_one]

/-- **Lemma A.1 (`\label{circ}`, `main.tex:311-327`)**, circuit (right-to-left) form:
${\bf C}(U^\dagger)(X \otimes I){\bf C}(U) = (X \otimes U^\dagger){\bf C}(U^2)$. -/
theorem controlledGate_inv_conj_xFirstGate (U : Gate n) :
    (controlledGate U)⁻¹ * xFirstGate n * controlledGate U =
      (xFirstGate n * onTailGate U⁻¹) * controlledGate (U ^ 2) := by
  have hinv : directSum (1 : Gate n) U = (directSum 1 U⁻¹)⁻¹ := by
    rw [directSum_inv, inv_one, inv_inv]
  rw [controlledGate_eq_directSum, controlledGate_eq_directSum, directSum_inv, inv_one]
  conv_lhs => rhs; rw [hinv]
  rw [directSum_conj_xFirstGate, inv_one, one_mul, mul_one, inv_inv,
    xFirstGate_comm_onTailGate, mul_assoc, xFirstGate_mul_directSum, ← mul_assoc,
    onTailGate_eq_directSum, directSum_mul, mul_one, pow_two, ← mul_assoc, inv_mul_cancel,
    one_mul]

/-- The iterated circuit gate ${\bf C}(U^{2^m})(X \otimes U^{-2^{m-1}})$ from
Equation `\ref{gateForm}` (`main.tex:367-373`), defined for `m ≥ 1`. -/
noncomputable def iterCircuitGate (U : Gate n) (m : ℕ) : Gate (n + 1) :=
  controlledGate (U ^ (2 ^ m)) * (xFirstGate n * onTailGate (U⁻¹ ^ (2 ^ (m - 1))))

/-- Relation between `iterCircuitGate U m` (for `m ≥ 1`) and `iterBlockX 1 U (m - 1)`. -/
theorem iterCircuitGate_eq_iterBlockX (U : Gate n) {m : ℕ} (hm : 1 ≤ m) :
    iterCircuitGate U m = iterBlockX 1 U (m - 1) := by
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    simp [pow_succ, mul_two]
  simp only [iterCircuitGate, iterBlockX_eq, controlledGate_eq_directSum, one_mul, inv_one, mul_one]
  rw [xFirstGate_comm_onTailGate, ← mul_assoc, onTailGate_eq_directSum, directSum_mul, one_mul,
    hpow, pow_add, inv_pow, mul_assoc, mul_inv_cancel, mul_one, ← inv_pow]

/-- One step of the Appendix A circuit recursion (`main.tex:350-364`):
conjugating $X \otimes I$ by `iterCircuitGate U m` yields `iterCircuitGate U (m + 1)`. -/
theorem iterCircuitGate_conj_xFirstGate (U : Gate n) {m : ℕ} (hm : 1 ≤ m) :
    iterCircuitGate U m * xFirstGate n * (iterCircuitGate U m)⁻¹ =
      iterCircuitGate U (m + 1) := by
  rw [iterCircuitGate_eq_iterBlockX U hm, iterCircuitGate_eq_iterBlockX U (by omega)]
  have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
  rw [hsub]
  exact iterBlockX_conj_xFirstGate 1 U (m - 1)

/-- Level descent for `iterCircuitGate`: if ${\bf C}(U) \in \mathcal{CH}_k$ and
$1 \le m$ with $m + 1 \le k$, then `iterCircuitGate U m` lies in $\mathcal{CH}_{k - m}$. -/
theorem iterCircuitGate_inCliffordLevel {k : ℕ} {U : Gate n}
    (h : InCliffordLevel k (controlledGate U)) {m : ℕ} (hm : 1 ≤ m) (hmk : m + 1 ≤ k) :
    InCliffordLevel (k - m) (iterCircuitGate U m) := by
  rw [iterCircuitGate_eq_iterBlockX U hm]
  rw [controlledGate_eq_directSum] at h
  have hsub : k - m = k - 1 - (m - 1) := by omega
  rw [hsub]
  exact iterBlockX_inCliffordLevel h (m - 1) (by omega)

/-- **Theorem A.2 (`\label{adx2}`, `main.tex:329-330`, sharp repaired form)** proved directly via
the Appendix A circuit recursion: if ${\bf C}(U) \in \mathcal{CH}$, then:
1. $U$ has exact matrix order $2^r$ and projective order $2^s$ for some $r, s \in \mathbb{N}$;
2. there exists an integer $m > 0$ such that $U^{2^m} = \pm 1$ and both $U^{2^{m-1}}$ and
   $U^{-2^{m-1}}$ lie in $\mathcal{CH}_1$. -/
theorem controlledGate_inCliffordHierarchy_circuit_necessary {U : Gate n}
    (h : InCliffordHierarchy (controlledGate U)) :
    (∃ r : ℕ, orderOf U = 2 ^ r) ∧
    (∃ s : ℕ, orderOf (QuotientGroup.mk U : Gate n ⧸ scalarSubgroup (Fin n)) = 2 ^ s) ∧
    (∃ m : ℕ, 0 < m ∧
      (U ^ (2 ^ m) = 1 ∨ U ^ (2 ^ m) = negGate 1) ∧
      InCliffordLevel 1 (U ^ (2 ^ (m - 1))) ∧
      InCliffordLevel 1 (U⁻¹ ^ (2 ^ (m - 1)))) := by
  rcases h with ⟨k, hk⟩
  let k' := max k 2
  have hk' : InCliffordLevel k' (controlledGate U) := hk.mono (le_max_left k 2)
  let m := k' - 1
  have hm : 1 ≤ m := by omega
  have hcirc : InCliffordLevel 1 (iterCircuitGate U m) := by
    have h1 := iterCircuitGate_inCliffordLevel hk' hm (by omega)
    have hsub : k' - m = 1 := by omega
    rwa [hsub] at h1
  rw [iterCircuitGate_eq_iterBlockX U hm] at hcirc
  have hdiag : InCliffordLevel 1 (directSum (U⁻¹ ^ (2 ^ (m - 1))) (U ^ (2 ^ (m - 1)))) := by
    have hmul : iterBlockX 1 U (m - 1) * xFirstGate n =
        directSum (U⁻¹ ^ (2 ^ (m - 1))) (U ^ (2 ^ (m - 1))) := by
      simpa only [one_mul, inv_one, mul_one] using iterBlockX_mul_xFirstGate 1 U (m - 1)
    rw [← hmul]
    exact hcirc.mul_pauli (isPauliGate_xFirstGate n)
  rcases (directSum_mem_cliffordLevel_one_iff _ _).mp hdiag with ⟨hsign, hPinv, hP⟩
  have hpm : U ^ (2 ^ m) = 1 ∨ U ^ (2 ^ m) = negGate 1 := by
    have hpow : U ^ (2 ^ m) = U ^ (2 ^ (m - 1)) * U ^ (2 ^ (m - 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [hr]
      simp [pow_succ, mul_two, pow_add]
    have hinv_eq : U⁻¹ ^ (2 ^ (m - 1)) = (U ^ (2 ^ (m - 1)))⁻¹ := inv_pow U _
    rw [hinv_eq] at hsign
    rcases hsign with heq | hneg
    · left
      rw [hpow]
      conv_lhs => lhs; rw [← heq]
      exact inv_mul_cancel _
    · right
      ext y x
      have hmat : ((U ^ (2 ^ (m - 1)))⁻¹).1 = -(U ^ (2 ^ (m - 1))).1 := by
        simpa [coe_negGate] using congrArg Subtype.val hneg
      have hmul : (U ^ (2 ^ (m - 1))).1 * ((U ^ (2 ^ (m - 1)))⁻¹).1 = 1 :=
        Matrix.mem_unitaryGroup_iff.mp (U ^ (2 ^ (m - 1))).2
      have hsq : (U ^ (2 ^ (m - 1))).1 * (U ^ (2 ^ (m - 1))).1 = -1 := by
        have h1 : -((U ^ (2 ^ (m - 1))).1 * (U ^ (2 ^ (m - 1))).1) = 1 := by
          rw [← Matrix.mul_neg, ← hmat, hmul]
        calc (U ^ (2 ^ (m - 1))).1 * (U ^ (2 ^ (m - 1))).1
            = -(-((U ^ (2 ^ (m - 1))).1 * (U ^ (2 ^ (m - 1))).1)) := by simp
          _ = -1 := by rw [h1]
      rw [hpow]
      simp only [MulMemClass.coe_mul, hsq, coe_negGate, OneMemClass.coe_one]
  refine ⟨exists_orderOf_eq_pow_two_of_controlledGate_inCliffordHierarchy ⟨k, hk⟩,
    exists_projOrder_eq_pow_two_of_controlledGate_inCliffordHierarchy ⟨k, hk⟩,
    ⟨m, hm, hpm, hP, hPinv⟩⟩

end CircuitIdentity

/-! ### Explicit Hadamard and Identity Counterexamples to the Smallest-`m` Wording of Theorem A.2 -/

section Counterexamples

/-- Helper: single-qubit `X` gate on `Fin 1 → Bool`. -/
private noncomputable def singleX : Gate 1 := pauliStringGate (fun _ ↦ true) 0

/-- Helper: single-qubit `Z` gate on `Fin 1 → Bool`. -/
private noncomputable def singleZ : Gate 1 := pauliStringGate 0 (fun _ ↦ true)

private lemma bit_zero : (0 : Bool) = false := by decide
private lemma bit_mul (a b : Bool) : a * b = (a && b) := by cases a <;> cases b <;> decide

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, h]

private lemma hadamard_conj_pauliString (a b : Fin 1 → Bool) :
    IsPauliGate (Gate.hadamard * pauliStringGate a b * Gate.hadamard⁻¹) := by
  have hinv : Gate.hadamard⁻¹ = Gate.hadamard :=
    inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  rw [hinv]
  have hsq2 := inv_sqrt_two_mul_self
  have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
      ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
    intro f
    let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv eqv (fun b ↦ f (eqv b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
    rfl
  cases ha : a 0 <;> cases hb : b 0
  · have ha0 : a = 0 := by ext i; fin_cases i; exact ha
    have hb0 : b = 0 := by ext i; fin_cases i; exact hb
    subst ha0 hb0
    refine ⟨1, 0, 0, by norm_num, ?_⟩
    have hp1 : pauliStringGate (0 : Fin 1 → Bool) 0 = 1 := by
      ext y x; simp [pauliString, pauliXPow_zero, pauliZPow_zero]
    rw [hp1, mul_one, Gate.hadamard_mul_self]
    simp [pauliString, pauliXPow_zero, pauliZPow_zero]
  · have ha0 : a = 0 := by ext i; fin_cases i; exact ha
    have hb1 : b = fun _ ↦ true := by ext i; fin_cases i; exact hb
    subst ha0 hb1
    refine ⟨1, fun _ ↦ true, 0, by norm_num, ?_⟩
    ext y x
    simp only [MulMemClass.coe_mul, coe_pauliStringGate, Matrix.mul_apply, Gate.hadamard_apply,
      pauliString_apply, one_smul, hsum]
    have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
    have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rw [hy, hx]
    cases y 0 <;> cases x 0 <;>
      simp [dotProduct, bit_zero, bit_mul, signVal_false, signVal_true, funext_iff, hsq2] <;>
      norm_num
  · have ha1 : a = fun _ ↦ true := by ext i; fin_cases i; exact ha
    have hb0 : b = 0 := by ext i; fin_cases i; exact hb
    subst ha1 hb0
    refine ⟨1, 0, fun _ ↦ true, by norm_num, ?_⟩
    ext y x
    simp only [MulMemClass.coe_mul, coe_pauliStringGate, Matrix.mul_apply, Gate.hadamard_apply,
      pauliString_apply, one_smul, hsum]
    have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
    have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rw [hy, hx]
    cases y 0 <;> cases x 0 <;>
      simp [dotProduct, bit_zero, bit_mul, signVal_false, signVal_true, funext_iff, hsq2] <;>
      norm_num
  · have ha1 : a = fun _ ↦ true := by ext i; fin_cases i; exact ha
    have hb1 : b = fun _ ↦ true := by ext i; fin_cases i; exact hb
    subst ha1 hb1
    refine ⟨-1, fun _ ↦ true, fun _ ↦ true, by norm_num, ?_⟩
    ext y x
    simp only [MulMemClass.coe_mul, coe_pauliStringGate, Matrix.mul_apply, Gate.hadamard_apply,
      pauliString_apply, Matrix.smul_apply, smul_eq_mul, hsum]
    have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
    have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rw [hy, hx]
    cases y 0 <;> cases x 0 <;>
      simp [dotProduct, bit_zero, bit_mul, signVal_false, signVal_true, funext_iff, hsq2] <;>
      norm_num

/-- The single-qubit Hadamard gate lies in the Clifford group $\mathcal{CH}_2$. -/
theorem hadamard_mem_cliffordLevel_two : InCliffordLevel 2 Gate.hadamard := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  exact hadamard_conj_pauliString

/-- The single-qubit Hadamard gate is not a Pauli gate ($H \notin \mathcal{CH}_1$). -/
theorem hadamard_not_mem_cliffordLevel_one : ¬ InCliffordLevel 1 Gate.hadamard := by
  rintro ⟨α, a, b, _, hH⟩
  have h00 := congrFun (congrFun hH (fun _ ↦ false)) (fun _ ↦ false)
  have h01 := congrFun (congrFun hH (fun _ ↦ false)) (fun _ ↦ true)
  simp only [Gate.hadamard_apply, Matrix.smul_apply, smul_eq_mul, pauliString_apply] at h00 h01
  cases ha : a 0
  · have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) + a := by
      intro h; have h0 := congrFun h 0; simp only [Pi.add_apply, ha] at h0
      exact absurd h0 (by decide)
    simp [hne] at h01
  · have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ false) + a := by
      intro h; have h0 := congrFun h 0; simp only [Pi.add_apply, ha] at h0
      exact absurd h0 (by decide)
    simp [hne] at h00

private lemma pauliStringGate_two_decomp (a b : Fin 2 → Bool) :
    pauliStringGate a b =
      (xFirstGate 1 ^ (a 0).toNat) * (zFirstGate 1 ^ (b 0).toNat) *
      (onTailGate singleX ^ (a 1).toNat) * (onTailGate singleZ ^ (b 1).toNat) := by
  have hzero_fun : (fun _ : Fin 1 ↦ false) = (0 : Fin 1 → Bool) := by
    ext; exact bit_zero.symm
  have hp0 : pauliStringGate (0 : Fin 1 → Bool) 0 = 1 := by
    ext y x; simp [pauliString, pauliXPow_zero, pauliZPow_zero]
  have hsplit : ∀ (u v : Fin 1 → Bool),
      pauliStringGate u v = pauliStringGate u 0 * pauliStringGate 0 v := fun u v ↦ by
    ext y x
    simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, dotProduct_zero,
      bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero, zero_add]
  have hp1_x : ∀ c : Bool, pauliStringGate (fun _ : Fin 1 ↦ c) 0 = singleX ^ c.toNat := by
    intro c; cases c
    · rw [hzero_fun, hp0, Bool.toNat_false, pow_zero]
    · simp [singleX]
  have hp1_z : ∀ c : Bool, pauliStringGate 0 (fun _ : Fin 1 ↦ c) = singleZ ^ c.toNat := by
    intro c; cases c
    · rw [hzero_fun, hp0, Bool.toNat_false, pow_zero]
    · simp [singleZ]
  have htx : ∀ c : Bool,
      tensorFirstTail (pauliStringGate (fun _ : Fin 1 ↦ c) 0) (1 : Gate 1) =
        xFirstGate 1 ^ c.toNat := by
    intro c; cases c
    · rw [hzero_fun, hp0, Bool.toNat_false, pow_zero, tensorFirstTail_one_left,
        onTailGate_eq_directSum, directSum_one_one]
    · simp only [Bool.toNat_true, pow_one, xFirstGate_eq_pauliString]
      conv_rhs => rw [pauliStringGate_eq_tensorFirstTail]
      have htail0 : Fin.tail (0 : Fin 2 → Bool) = 0 := by ext i; rfl
      have h00 : (fun _ : Fin 1 ↦ (0 : Fin 2 → Bool) 0) = 0 := by ext i; rfl
      simp only [Fin.cons_zero, Fin.tail_cons, htail0, h00, hp0]
  have htz : ∀ c : Bool,
      tensorFirstTail (pauliStringGate 0 (fun _ : Fin 1 ↦ c)) (1 : Gate 1) =
        zFirstGate 1 ^ c.toNat := by
    intro c; cases c
    · rw [hzero_fun, hp0, Bool.toNat_false, pow_zero, tensorFirstTail_one_left,
        onTailGate_eq_directSum, directSum_one_one]
    · simp only [Bool.toNat_true, pow_one, zFirstGate_eq_pauliString]
      conv_rhs => rw [pauliStringGate_eq_tensorFirstTail]
      have htail0 : Fin.tail (0 : Fin 2 → Bool) = 0 := by ext i; rfl
      have h00 : (fun _ : Fin 1 ↦ (0 : Fin 2 → Bool) 0) = 0 := by ext i; rfl
      simp only [Fin.cons_zero, Fin.tail_cons, htail0, h00, hp0]
  have hta : Fin.tail a = fun _ : Fin 1 ↦ a 1 := by ext i; fin_cases i; rfl
  have htb : Fin.tail b = fun _ : Fin 1 ↦ b 1 := by ext i; fin_cases i; rfl
  rw [pauliStringGate_eq_tensorFirstTail, hta, htb, hsplit (fun _ ↦ a 0) (fun _ ↦ b 0),
    hsplit (fun _ ↦ a 1) (fun _ ↦ b 1)]
  calc tensorFirstTail (pauliStringGate (fun _ ↦ a 0) 0 * pauliStringGate 0 (fun _ ↦ b 0))
          (pauliStringGate (fun _ ↦ a 1) 0 * pauliStringGate 0 (fun _ ↦ b 1))
      = tensorFirstTail (pauliStringGate (fun _ ↦ a 0) 0) 1 *
          tensorFirstTail (pauliStringGate 0 (fun _ ↦ b 0)) 1 *
          tensorFirstTail 1 (pauliStringGate (fun _ ↦ a 1) 0) *
          tensorFirstTail 1 (pauliStringGate 0 (fun _ ↦ b 1)) := by
            simp only [tensorFirstTail_mul, mul_one, one_mul]
    _ = (xFirstGate 1 ^ (a 0).toNat) * (zFirstGate 1 ^ (b 0).toNat) *
          (onTailGate singleX ^ (a 1).toNat) * (onTailGate singleZ ^ (b 1).toNat) := by
            rw [htx, htz, tensorFirstTail_one_left, tensorFirstTail_one_left, hp1_x, hp1_z]
            cases a 1 <;> cases b 1 <;>
              simp [onTailGate_eq_directSum]

private lemma directSum_pauliZ_pauliX_mem_cliffordLevel_two :
    InCliffordLevel 2 (directSum singleZ singleX) := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  have hZ2 : singleZ * singleZ = 1 := by
    ext y x
    simp only [singleZ, MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate,
      pauliString_mul_self, zero_dotProduct]
    change ((signVal false : ℂ) • (1 : Matrix _ _ ℂ)) y x = (1 : Matrix _ _ ℂ) y x
    simp [signVal_false]
  have hX2 : singleX * singleX = 1 := by
    ext y x
    simp only [singleX, MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate,
      pauliString_mul_self, dotProduct_zero]
    change ((signVal false : ℂ) • (1 : Matrix _ _ ℂ)) y x = (1 : Matrix _ _ ℂ) y x
    simp [signVal_false]
  have hZinv : singleZ⁻¹ = singleZ := inv_eq_of_mul_eq_one_right hZ2
  have hXinv : singleX⁻¹ = singleX := inv_eq_of_mul_eq_one_right hX2
  have hZX : singleZ * singleX = negGate (singleX * singleZ) := by
    ext y x
    simp only [singleZ, singleX, coe_negGate, Matrix.neg_apply, MulMemClass.coe_mul,
      coe_pauliStringGate, pauliString_mul]
    have h1 : (fun _ : Fin 1 ↦ true) ⬝ᵥ (fun _ : Fin 1 ↦ true) = true := by
      simp [dotProduct, bit_mul]
    have h2 : (0 : Fin 1 → Bool) ⬝ᵥ (0 : Fin 1 → Bool) = false := by
      simp [dotProduct, bit_zero, bit_mul]
    simp [h1, h2, signVal_true, signVal_false]
  have hZconjX : singleZ * singleX * singleZ = negGate singleX := by
    rw [hZX, negGate_eq_scalar_mul, mul_assoc, mul_assoc, hZ2, mul_one, ← negGate_eq_scalar_mul]
  have hXconjZ : singleX * singleZ * singleX = negGate singleZ := by
    have hXZ : singleX * singleZ = negGate (singleZ * singleX) := by
      ext y x
      have h := congrFun (congrFun (congrArg Subtype.val hZX) y) x
      simp only [coe_negGate, Matrix.neg_apply] at h ⊢
      linear_combination h
    rw [hXZ, negGate_eq_scalar_mul, mul_assoc, mul_assoc, hX2, mul_one, ← negGate_eq_scalar_mul]
  have hgenZ0 :
      IsPauliGate (directSum singleZ singleX * zFirstGate 1 * (directSum singleZ singleX)⁻¹) := by
    have hz : zFirstGate 1 = directSum 1 (negGate 1) := zFirstGate_eq_directSum 1
    rw [hz, directSum_inv, directSum_mul, directSum_mul, mul_one, mul_inv_cancel]
    have hneg : singleX * negGate 1 * singleX⁻¹ = negGate 1 := by
      rw [negGate_eq_scalar_mul, conj_scalarGate_mul, mul_one, mul_inv_cancel,
        ← negGate_eq_scalar_mul]
    rw [hneg, ← hz]
    exact isPauliGate_zFirstGate 1
  have hgenX0 :
      IsPauliGate (directSum singleZ singleX * xFirstGate 1 * (directSum singleZ singleX)⁻¹) := by
    rw [directSum_conj_xFirstGate, hZinv, hXinv, hZX]
    have hmul : directSum (negGate (singleX * singleZ)) (singleX * singleZ) =
        negGate (directSum (singleX * singleZ) (negGate (singleX * singleZ))) := by
      ext y x
      simp only [coe_negGate, directSum_apply, Matrix.neg_apply]
      cases hy : y 0 <;> cases hx : x 0 <;> simp
    rw [hmul]
    have hXZ_pauli : IsPauliGate (singleX * singleZ) :=
      (isPauliGate_pauliStringGate _ _).mul (isPauliGate_pauliStringGate _ _)
    have hds : IsPauliGate (directSum (singleX * singleZ) (negGate (singleX * singleZ))) :=
      (directSum_mem_cliffordLevel_one_iff _ _).mpr ⟨Or.inr (by ext y x; simp), hXZ_pauli,
        hXZ_pauli.neg⟩
    exact hds.neg.mul (isPauliGate_xFirstGate 1)
  have hgenZ1 :
      IsPauliGate
        (directSum singleZ singleX * onTailGate singleZ * (directSum singleZ singleX)⁻¹) := by
    rw [onTailGate_eq_directSum, directSum_inv, directSum_mul, directSum_mul, hZinv, hXinv,
      hXconjZ, hZ2, one_mul]
    exact (directSum_mem_cliffordLevel_one_iff _ _).mpr
      ⟨Or.inr (by ext y x; simp), isPauliGate_pauliStringGate _ _,
        (isPauliGate_pauliStringGate _ _).neg⟩
  have hgenX1 :
      IsPauliGate
        (directSum singleZ singleX * onTailGate singleX * (directSum singleZ singleX)⁻¹) := by
    rw [onTailGate_eq_directSum, directSum_inv, directSum_mul, directSum_mul, hZinv, hXinv,
      hZconjX, hX2, one_mul]
    exact (directSum_mem_cliffordLevel_one_iff _ _).mpr
      ⟨Or.inr rfl, (isPauliGate_pauliStringGate _ _).neg, isPauliGate_pauliStringGate _ _⟩
  intro a b
  have hconj_pow : ∀ (G : Gate 2) (c : Bool),
      IsPauliGate (directSum singleZ singleX * G * (directSum singleZ singleX)⁻¹) →
      IsPauliGate (directSum singleZ singleX * (G ^ c.toNat) * (directSum singleZ singleX)⁻¹) := by
    intro G c hG
    cases c
    · simp [isPauliGate_one]
    · simpa using hG
  have hconj_mul : ∀ (A B : Gate 2),
      IsPauliGate (directSum singleZ singleX * A * (directSum singleZ singleX)⁻¹) →
      IsPauliGate (directSum singleZ singleX * B * (directSum singleZ singleX)⁻¹) →
      IsPauliGate (directSum singleZ singleX * (A * B) * (directSum singleZ singleX)⁻¹) := by
    intro A B hA hB
    have heq : directSum singleZ singleX * (A * B) * (directSum singleZ singleX)⁻¹ =
        (directSum singleZ singleX * A * (directSum singleZ singleX)⁻¹) *
        (directSum singleZ singleX * B * (directSum singleZ singleX)⁻¹) := by group
    rw [heq]
    exact hA.mul hB
  rw [pauliStringGate_two_decomp]
  exact hconj_mul _ _ (hconj_mul _ _ (hconj_mul _ _ (hconj_pow _ _ hgenX0) (hconj_pow _ _ hgenZ0))
    (hconj_pow _ _ hgenX1)) (hconj_pow _ _ hgenZ1)

/-- The controlled Hadamard gate ${\bf C}(H)$ belongs to the third level $\mathcal{CH}_3$ of the
Clifford hierarchy (Section 3, line 280). -/
theorem controlled_hadamard_mem_cliffordLevel_three :
    InCliffordLevel 3 (controlledGate Gate.hadamard) := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  have hHinv : Gate.hadamard⁻¹ = Gate.hadamard :=
    inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self
  have hHconjZ : Gate.hadamard * singleZ * Gate.hadamard = singleX := by
    have hsq2 := inv_sqrt_two_mul_self
    have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
        ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
      intro f
      let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      rw [← Fintype.sum_equiv eqv (fun b ↦ f (eqv b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
      rfl
    ext y x
    simp only [singleZ, singleX, MulMemClass.coe_mul, coe_pauliStringGate, Matrix.mul_apply,
      Gate.hadamard_apply, pauliString_apply, hsum]
    have hy : y = fun _ ↦ y 0 := by ext i; fin_cases i; rfl
    have hx : x = fun _ ↦ x 0 := by ext i; fin_cases i; rfl
    rw [hy, hx]
    cases y 0 <;> cases x 0 <;>
      simp [dotProduct, bit_zero, bit_mul, signVal_false, signVal_true, funext_iff, hsq2] <;>
      norm_num
  have hHconjX : Gate.hadamard * singleX * Gate.hadamard = singleZ := by
    calc Gate.hadamard * singleX * Gate.hadamard
        = Gate.hadamard * (Gate.hadamard * singleZ * Gate.hadamard) * Gate.hadamard := by
            rw [hHconjZ]
      _ = (Gate.hadamard * Gate.hadamard) * singleZ * (Gate.hadamard * Gate.hadamard) := by
            simp only [mul_assoc]
      _ = singleZ := by rw [Gate.hadamard_mul_self, one_mul, mul_one]
  have hgenZ0 : InCliffordLevel 2
      (controlledGate Gate.hadamard * zFirstGate 1 * (controlledGate Gate.hadamard)⁻¹) := by
    have hz : zFirstGate 1 = directSum 1 (negGate 1) := zFirstGate_eq_directSum 1
    rw [hz, controlledGate_eq_directSum, directSum_inv, directSum_mul, directSum_mul, mul_one,
      one_mul, inv_one]
    have hneg : Gate.hadamard * negGate 1 * Gate.hadamard⁻¹ = negGate 1 := by
      rw [negGate_eq_scalar_mul, conj_scalarGate_mul, mul_one, mul_inv_cancel,
        ← negGate_eq_scalar_mul]
    rw [hneg, ← hz]
    exact (isPauliGate_zFirstGate 1).inCliffordLevel_two
  have hgenX0 : InCliffordLevel 2
      (controlledGate Gate.hadamard * xFirstGate 1 * (controlledGate Gate.hadamard)⁻¹) := by
    rw [controlledGate_eq_directSum, directSum_conj_xFirstGate, one_mul, inv_one, mul_one, hHinv,
      ← onTailGate_eq_directSum]
    exact hadamard_mem_cliffordLevel_two.onTailGate.mul_pauli (isPauliGate_xFirstGate 1)
  have hgenZ1 : InCliffordLevel 2
      (controlledGate Gate.hadamard * onTailGate singleZ * (controlledGate Gate.hadamard)⁻¹) := by
    rw [controlledGate_eq_directSum, onTailGate_eq_directSum, directSum_inv, directSum_mul,
      directSum_mul, one_mul, inv_one, mul_one, hHinv, hHconjZ]
    exact directSum_pauliZ_pauliX_mem_cliffordLevel_two
  have hgenX1 : InCliffordLevel 2
      (controlledGate Gate.hadamard * onTailGate singleX * (controlledGate Gate.hadamard)⁻¹) := by
    rw [controlledGate_eq_directSum, onTailGate_eq_directSum, directSum_inv, directSum_mul,
      directSum_mul, one_mul, inv_one, mul_one, hHinv, hHconjX]
    have hconj : directSum singleX singleZ =
        onTailGate Gate.hadamard * directSum singleZ singleX * (onTailGate Gate.hadamard)⁻¹ := by
      rw [onTailGate_eq_directSum, directSum_inv, directSum_mul, directSum_mul, hHinv, hHconjZ,
        hHconjX]
    rw [hconj]
    exact directSum_pauliZ_pauliX_mem_cliffordLevel_two.conj_clifford
      hadamard_mem_cliffordLevel_two.onTailGate
  intro a b
  have hconj_pow : ∀ (G : Gate 2) (c : Bool),
      InCliffordLevel 2 (controlledGate Gate.hadamard * G * (controlledGate Gate.hadamard)⁻¹) →
      InCliffordLevel 2
        (controlledGate Gate.hadamard * (G ^ c.toNat) * (controlledGate Gate.hadamard)⁻¹) := by
    intro G c hG; cases c
    · simp [isPauliGate_one.inCliffordLevel_two]
    · simpa using hG
  have hconj_mul : ∀ (A B : Gate 2),
      InCliffordLevel 2 (controlledGate Gate.hadamard * A * (controlledGate Gate.hadamard)⁻¹) →
      InCliffordLevel 2 (controlledGate Gate.hadamard * B * (controlledGate Gate.hadamard)⁻¹) →
      InCliffordLevel 2
        (controlledGate Gate.hadamard * (A * B) * (controlledGate Gate.hadamard)⁻¹) := by
    intro A B hA hB
    have heq : controlledGate Gate.hadamard * (A * B) * (controlledGate Gate.hadamard)⁻¹ =
        (controlledGate Gate.hadamard * A * (controlledGate Gate.hadamard)⁻¹) *
        (controlledGate Gate.hadamard * B * (controlledGate Gate.hadamard)⁻¹) := by group
    rw [heq]
    exact hA.clifford_mul_clifford hB
  rw [pauliStringGate_two_decomp]
  exact hconj_mul _ _ (hconj_mul _ _ (hconj_mul _ _ (hconj_pow _ _ hgenX0) (hconj_pow _ _ hgenZ0))
    (hconj_pow _ _ hgenX1)) (hconj_pow _ _ hgenZ1)

/-- **Counterexample to the literal exact-order / smallest-`m` claim in Theorem A.2
(`\label{adx2}`, `main.tex:329-330, 375`)**: the single-qubit Hadamard gate $H$ satisfies
${\bf C}(H) \in \mathcal{CH}_3 \subseteq \mathcal{CH}$ and has exact matrix order and exact
projective order $2 = 2^1$, yet $H^{2^{1-1}} = H \notin \mathcal{CH}_1$. -/
theorem counterexample_adx2_hadamard :
    InCliffordHierarchy (controlledGate Gate.hadamard) ∧
    orderOf Gate.hadamard = 2 ^ 1 ∧
    orderOf (QuotientGroup.mk Gate.hadamard : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 2 ^ 1 ∧
    ¬ InCliffordLevel 1 (Gate.hadamard ^ (2 ^ (1 - 1))) ∧
    ¬ (∃ m : ℕ, 0 < m ∧ orderOf Gate.hadamard = 2 ^ m ∧
        InCliffordLevel 1 (Gate.hadamard ^ (2 ^ (m - 1)))) ∧
    ¬ (∃ m : ℕ, 0 < m ∧
        orderOf (QuotientGroup.mk Gate.hadamard : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 2 ^ m ∧
        InCliffordLevel 1 (Gate.hadamard ^ (2 ^ (m - 1)))) := by
  have hnot_scalar : Gate.hadamard ∉ scalarSubgroup (Fin 1) := by
    intro h
    rcases mem_scalarSubgroup_iff.mp h with ⟨α, _, hα⟩
    have h01 := congrFun (congrFun hα (fun _ ↦ false)) (fun _ ↦ true)
    simp only [Gate.hadamard_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h01
    have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
      Bool.false_ne_true (congrFun h 0)
    simp only [hne, ↓reduceIte, mul_zero, Bool.and_true, Bool.false_eq_true, one_mul] at h01
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    exact (show (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hpos) h01
  have hne1 : Gate.hadamard ≠ 1 := fun h ↦ hnot_scalar (h ▸ (scalarSubgroup (Fin 1)).one_mem)
  have hH2 : Gate.hadamard ^ 2 = 1 := by rw [pow_two, Gate.hadamard_mul_self]
  have hord : orderOf Gate.hadamard = 2 := orderOf_eq_prime hH2 hne1
  have hqne1 : (QuotientGroup.mk Gate.hadamard : Gate 1 ⧸ scalarSubgroup (Fin 1)) ≠ 1 := by
    intro h
    exact hnot_scalar ((QuotientGroup.eq_one_iff Gate.hadamard).mp h)
  have hq2 : (QuotientGroup.mk Gate.hadamard : Gate 1 ⧸ scalarSubgroup (Fin 1)) ^ 2 = 1 := by
    rw [← QuotientGroup.mk_pow, hH2, QuotientGroup.mk_one]
  have hqord : orderOf (QuotientGroup.mk Gate.hadamard : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 2 :=
    orderOf_eq_prime hq2 hqne1
  have hnotP : ¬ InCliffordLevel 1 (Gate.hadamard ^ (2 ^ (1 - 1))) := by
    simpa using hadamard_not_mem_cliffordLevel_one
  refine ⟨⟨3, controlled_hadamard_mem_cliffordLevel_three⟩, by simpa using hord,
    by simpa using hqord, hnotP, ?_, ?_⟩
  · rintro ⟨m, _, hm, hP⟩
    have hm1 : m = 1 := by
      rw [hord] at hm
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) (by simpa using hm.symm)
    subst hm1
    exact hnotP hP
  · rintro ⟨m, _, hm, hP⟩
    have hm1 : m = 1 := by
      rw [hqord] at hm
      exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) (by simpa using hm.symm)
    subst hm1
    exact hnotP hP

/-- **Boundary counterexample to `m > 0` in the exact-order wording of Theorem A.2**: the
identity gate `1 : Gate 1` satisfies ${\bf C}(I) = I \in \mathcal{CH}_1$,
yet its exact matrix and projective order is $1 = 2^0$ (not $2^m$ for any $m > 0$). -/
theorem counterexample_adx2_identity :
    InCliffordHierarchy (controlledGate (1 : Gate 1)) ∧
    orderOf (1 : Gate 1) = 2 ^ 0 ∧
    ¬ (∃ m : ℕ, 0 < m ∧ orderOf (1 : Gate 1) = 2 ^ m) := by
  refine ⟨⟨1, by rw [controlledGate_one]; exact isPauliGate_one⟩, by simp, ?_⟩
  rintro ⟨m, hm, heq⟩
  rw [orderOf_one] at heq
  have hge : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) 2
  omega

end Counterexamples

end Papers.arxiv_2410_04711
