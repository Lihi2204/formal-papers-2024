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

public import Papers.arxiv_2410_04711.SingleQubitGates
public import Papers.arxiv_2410_04711.Qudits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 3: Single-Qubit Clifford Classification, Sufficiency, and Witnesses

This module completes Section 3 (`\label{sufficient}`, `main.tex:282-299`) of `arXiv:2410.04711`
(*Controlled Gates in the Clifford Hierarchy*, Jonas T. Anderson and Matthew Weippert).

## Main results

* `Papers.arxiv_2410_04711.oddOrderSet_projOrder_eq_three`,
  `Papers.arxiv_2410_04711.oddOrderSet_controlled_not_inCliffordHierarchy`: every
  $U \in \mathcal{S}_O$ has projective order $3$ and ${\bf C}(U) \notin \mathcal{CH}$
  (`main.tex:286`).
* `Papers.arxiv_2410_04711.fullOrderFourSet_controlled_mem_cliffordLevel_three`: every
  $U \in \mathcal{S}_4^\pm$ (in particular every $U \in \mathcal{S}_4$) has projective order $4$
  and ${\bf C}(U) \in \mathcal{CH}_3 \setminus \mathcal{CH}_2$ (`main.tex:292`).
* `Papers.arxiv_2410_04711.singleQubit_clifford_classification`: complete classification of
  $\mathcal{CH}_2(1)$ up to $U(1)$ global phase into
  $\{I, X, Y, Z\} \cup \mathcal{S}_H \cup \mathcal{S}_O \cup \mathcal{S}_4^\pm$.
* `Papers.arxiv_2410_04711.counterexample_S4_missing_inverses`: explicit witness that
  $e^{-i(\pi/4)Z} \in \mathcal{CH}_2(1)$ is omitted by the 21-coset union using only
  $\mathcal{S}_4 = \{e^{+i(\pi/4)\sigma}\}$ (`main.tex:290, 294`).
* `Papers.arxiv_2410_04711.controlledGate_singleQubit_clifford_iff`: full necessity and
  sufficiency for all single-qubit Clifford gates $U \in \mathcal{CH}_2(1)$:
  ${\bf C}(U) \in \mathcal{CH} \iff \exists k, \mathrm{orderOf}\; U = 2^k$ (`main.tex:274, 294`).
* `Papers.arxiv_2410_04711.nonvacuity_witnesses`: joint non-degenerate witnesses inhabiting the
  hypotheses of the main theorems across qubits and qudits.
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section SingleQubitSufficiency

private lemma bit_zero : (0 : Bool) = false := by decide
private lemma bit_mul (a b : Bool) : a * b = (a && b) := by cases a <;> cases b <;> decide
private lemma bit_add (a b : Bool) : a + b = (a ^^ b) := by cases a <;> cases b <;> decide

private lemma complex_mul_star_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma complex_star_mul_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  exact complex_mul_star_eq_one hz

private lemma complex_mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * (starRingEnd ℂ) z = 1 :=
  complex_mul_star_eq_one hz

private lemma complex_conj_mul_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (starRingEnd ℂ) z * z = 1 :=
  complex_star_mul_eq_one hz

private lemma fin1_eq_const (x : Fin 1 → Bool) : x = fun _ ↦ x 0 := by
  ext i; fin_cases i; rfl

private lemma sum_fin1_bool {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := by
  let eqv : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv eqv (fun b ↦ f (eqv b)) f (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
  rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma orderOf_conj_eq {G : Type*} [Group G] (g x : G) :
    orderOf (g * x * g⁻¹) = orderOf x := by
  rw [orderOf_eq_orderOf_iff]
  intro n
  rw [conj_pow]
  constructor
  · intro h
    calc x ^ n = g⁻¹ * (g * x ^ n * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [h]
      _ = 1 := by group
  · intro h; rw [h, mul_one, mul_inv_cancel]

private lemma pauliY1_mul_pauliX1 :
    pauliY1 * pauliX1 = scalarGate (-Complex.I) (by simp) * pauliZ1 := by
  have hanti := pauliAxis_anticomm (a := 1) (b := 0) (by decide)
  rw [pauliAxis_one, pauliAxis_zero] at hanti
  rw [hanti, pauliX1_mul_pauliY1]
  ext y x; simp [coe_negGate, MulMemClass.coe_mul, coe_scalarGate]

private lemma pauliX1_mul_pauliZ1 :
    pauliX1 * pauliZ1 = scalarGate (-Complex.I) (by simp) * pauliY1 := by
  have hanti := pauliAxis_anticomm (a := 0) (b := 2) (by decide)
  rw [pauliAxis_zero, pauliAxis_two] at hanti
  rw [hanti, pauliZ1_mul_pauliX1]
  ext y x; simp [coe_negGate, MulMemClass.coe_mul, coe_scalarGate]

private lemma pauliZ1_mul_pauliY1 :
    pauliZ1 * pauliY1 = scalarGate (-Complex.I) (by simp) * pauliX1 := by
  have hanti := pauliAxis_anticomm (a := 2) (b := 1) (by decide)
  rw [pauliAxis_two, pauliAxis_one] at hanti
  rw [hanti, pauliY1_mul_pauliZ1]
  ext y x; simp [coe_negGate, MulMemClass.coe_mul, coe_scalarGate]

/-! ### Odd-order gates $\mathcal{S}_O$ (Section 3, `main.tex:282-286`) -/

/-- Every element of $\mathcal{S}_O$ lies in $\mathcal{CH}_2(1)$ and has projective order $3$
(odd order). -/
theorem oddOrderSet_projOrder_eq_three {U : Gate 1} (hU : U ∈ oddOrderSet) :
    InCliffordLevel 2 U ∧
      orderOf (QuotientGroup.mk U : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 3 := by
  rcases hU with ⟨p, hp, a, b, hab, rfl⟩
  have hp_cl : InCliffordLevel 2 p := by
    rcases hp with rfl | rfl | rfl | rfl
    · exact isPauliGate_one.inCliffordLevel_two
    · exact pauliX1_isPauli.inCliffordLevel_two
    · exact pauliY1_isPauli.inCliffordLevel_two
    · exact pauliZ1_isPauli.inCliffordLevel_two
  have hcl : InCliffordLevel 2 (p * pauliExpPiDiv4 a * pauliExpPiDiv4 b) :=
    (hp_cl.clifford_mul_clifford (pauliExpPiDiv4_mem_cliffordLevel_two a)).clifford_mul_clifford
      (pauliExpPiDiv4_mem_cliffordLevel_two b)
  refine ⟨hcl, ?_⟩
  -- For all 24 choices of (p, a, b) with a ≠ b, U^3 ∈ scalarSubgroup and U ∉ scalarSubgroup
  have h3_and_ne :
      (p * pauliExpPiDiv4 a * pauliExpPiDiv4 b) ^ 3 ∈ scalarSubgroup (Fin 1) ∧
      (p * pauliExpPiDiv4 a * pauliExpPiDiv4 b) ∉ scalarSubgroup (Fin 1) := by
    have hXX : pauliX1.1 * pauliX1.1 = 1 := by
      simpa [MulMemClass.coe_mul, OneMemClass.coe_one, pauliAxis_zero] using
        congrArg Subtype.val (pauliAxis_mul_self 0)
    have hYY : pauliY1.1 * pauliY1.1 = 1 := by
      simpa [MulMemClass.coe_mul, OneMemClass.coe_one, pauliAxis_one] using
        congrArg Subtype.val (pauliAxis_mul_self 1)
    have hZZ : pauliZ1.1 * pauliZ1.1 = 1 := by
      simpa [MulMemClass.coe_mul, OneMemClass.coe_one, pauliAxis_two] using
        congrArg Subtype.val (pauliAxis_mul_self 2)
    have hXY : pauliX1.1 * pauliY1.1 = Complex.I • pauliZ1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliX1_mul_pauliY1
    have hYX : pauliY1.1 * pauliX1.1 = (-Complex.I) • pauliZ1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliY1_mul_pauliX1
    have hYZ : pauliY1.1 * pauliZ1.1 = Complex.I • pauliX1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliY1_mul_pauliZ1
    have hZY : pauliZ1.1 * pauliY1.1 = (-Complex.I) • pauliX1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliZ1_mul_pauliY1
    have hZX : pauliZ1.1 * pauliX1.1 = Complex.I • pauliY1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliZ1_mul_pauliX1
    have hXZ : pauliX1.1 * pauliZ1.1 = (-Complex.I) • pauliY1.1 := by
      simpa [MulMemClass.coe_mul, coe_scalarGate] using congrArg Subtype.val pauliX1_mul_pauliZ1
    -- Quaternion-unit identity: if Q = s₀ i X + s₁ i Y + s₂ i Z with s_j² = 1, then Q² = -3 I
    -- and M = (1 + Q)/2 satisfies M³ = -I and M_{01} ≠ 0.
    have hq_cube : ∀ (s₀ s₁ s₂ : ℂ), s₀ ^ 2 = 1 → s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
        let M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
          (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) +
            (s₀ * Complex.I) • pauliX1.1 +
            (s₁ * Complex.I) • pauliY1.1 +
            (s₂ * Complex.I) • pauliZ1.1)
        M * M * M = -1 ∧ M (fun _ ↦ false) (fun _ ↦ true) ≠ 0 := by
      intro s₀ s₁ s₂ hs₀ hs₁ hs₂
      let Q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
        (s₀ * Complex.I) • pauliX1.1 + (s₁ * Complex.I) • pauliY1.1 + (s₂ * Complex.I) • pauliZ1.1
      have hQ_sq : Q * Q = (-3 : ℂ) • (1 : Matrix _ _ ℂ) := by
        simp only [Q, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          hXX, hYY, hZZ, hXY, hYX, hYZ, hZY, hZX, hXZ, smul_smul]
        ext y x
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x *
            (s₀ ^ 2 * Complex.I_sq + s₁ ^ 2 * Complex.I_sq + s₂ ^ 2 * Complex.I_sq -
              hs₀ - hs₁ - hs₂)
      have hM_eq : (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + (s₀ * Complex.I) • pauliX1.1 +
          (s₁ * Complex.I) • pauliY1.1 + (s₂ * Complex.I) • pauliZ1.1) =
          (2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + Q) := by
        simp only [Q, add_assoc]
      constructor
      · rw [hM_eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        have hcube : ((1 : Matrix _ _ ℂ) + Q) * (1 + Q) * (1 + Q) = (-8 : ℂ) • 1 := by
          have h2 : ((1 : Matrix _ _ ℂ) + Q) * (1 + Q) = (-2 : ℂ) • 1 + (2 : ℂ) • Q := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hQ_sq]
            ext y x; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          rw [h2]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
            Matrix.mul_one, hQ_sq, smul_smul]
          ext y x; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hcube, smul_smul]
        ext y x; simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]; ring
      · intro h0
        have hval : (2⁻¹ : ℂ) * (s₀ * Complex.I + s₁) = 0 := by
          simp only [Matrix.smul_apply, Matrix.add_apply, pauliX1_entry, pauliY1_entry,
            pauliZ1_entry, smul_eq_mul, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
            ↓reduceIte] at h0
          have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
            Bool.false_ne_true (congrFun h 0)
          simp only [Matrix.one_apply, hne, ↓reduceIte] at h0
          linear_combination h0 + (s₁ / 2) * Complex.I_sq
        have hsum : s₀ * Complex.I + s₁ = 0 := by linear_combination 2 * hval
        rcases sq_eq_one_iff.mp hs₀ with rfl | rfl <;>
          rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;>
          simp [Complex.ext_iff] at hsum
    have hmatch : ∀ (G : Gate 1) (β s₀ s₁ s₂ : ℂ), ‖β‖ = 1 → s₀ ^ 2 = 1 → s₁ ^ 2 = 1 →
        s₂ ^ 2 = 1 →
        G.1 = β • ((2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) +
            (s₀ * Complex.I) • pauliX1.1 +
            (s₁ * Complex.I) • pauliY1.1 +
            (s₂ * Complex.I) • pauliZ1.1)) →
        G ^ 3 ∈ scalarSubgroup (Fin 1) ∧ G ∉ scalarSubgroup (Fin 1) := by
      intro G β s₀ s₁ s₂ hβ hs₀ hs₁ hs₂ hG
      rcases hq_cube s₀ s₁ s₂ hs₀ hs₁ hs₂ with ⟨hM3, hM01⟩
      generalize hMdef : ((2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) +
        (s₀ * Complex.I) • pauliX1.1 +
        (s₁ * Complex.I) • pauliY1.1 +
        (s₂ * Complex.I) • pauliZ1.1)) = M at hG hM3 hM01
      constructor
      · rw [mem_scalarSubgroup_iff]
        refine ⟨-(β ^ 3), by rw [norm_neg, norm_pow, hβ, one_pow], ?_⟩
        have h3 : (G ^ 3).1 = G.1 * G.1 * G.1 := by
          rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, pow_two, pow_one,
            MulMemClass.coe_mul, MulMemClass.coe_mul]
        rw [h3, hG]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [hM3, smul_neg, ← neg_smul]
        congr 1; ring
      · intro hsc
        rcases mem_scalarSubgroup_iff.mp hsc with ⟨α, _, hα⟩
        have h01 := congrFun (congrFun (hG.symm.trans hα) (fun _ ↦ false)) (fun _ ↦ true)
        have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦
          Bool.false_ne_true (congrFun h 0)
        simp only [Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_eq_mul,
          mul_zero] at h01
        have hβne : β ≠ 0 := by intro h; simp [h] at hβ
        exact mul_ne_zero hβne hM01 h01
    -- Multiplying a quaternion-unit gate on the left by any Pauli preserves the quaternion form
    have hmul_pauli_quat : ∀ (p₀ : Gate 1), p₀ ∈ singleQubitPauliSet →
        ∀ (G : Gate 1),
          (∃ β s₀ s₁ s₂ : ℂ, ‖β‖ = 1 ∧ s₀ ^ 2 = 1 ∧ s₁ ^ 2 = 1 ∧ s₂ ^ 2 = 1 ∧
            G.1 = β • ((2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) +
              (s₀ * Complex.I) • pauliX1.1 +
              (s₁ * Complex.I) • pauliY1.1 +
              (s₂ * Complex.I) • pauliZ1.1))) →
          (p₀ * G) ^ 3 ∈ scalarSubgroup (Fin 1) ∧ (p₀ * G) ∉ scalarSubgroup (Fin 1) := by
      intro p₀ hp₀ G ⟨β, s₀, s₁, s₂, hβ, hs₀, hs₁, hs₂, hG⟩
      rcases hp₀ with rfl | rfl | rfl | rfl
      · simpa using hmatch G β s₀ s₁ s₂ hβ hs₀ hs₁ hs₂ hG
      · refine hmatch (pauliX1 * G) (β * s₀ * Complex.I) (-s₀) (-s₀ * s₂) (s₀ * s₁)
          (by rw [norm_mul, norm_mul, hβ, Complex.norm_I, mul_one, one_mul]
              rcases sq_eq_one_iff.mp hs₀ with rfl | rfl <;> norm_num)
          (by linear_combination hs₀)
          (by linear_combination s₂ ^ 2 * hs₀ + hs₂)
          (by linear_combination s₁ ^ 2 * hs₀ + hs₁) ?_
        rw [MulMemClass.coe_mul, hG, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, hXX, hXY, hXZ, smul_smul, smul_smul, smul_smul]
        ext y x
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        linear_combination
          (β / 2 * pauliX1.1 y x) * (s₀ ^ 2 * Complex.I_sq - hs₀) +
          (β * s₂ * Complex.I ^ 2 / 2 * pauliY1.1 y x) * hs₀ -
          (β * s₁ * Complex.I ^ 2 / 2 * pauliZ1.1 y x) * hs₀
      · refine hmatch (pauliY1 * G) (β * s₁ * Complex.I) (s₁ * s₂) (-s₁) (-s₁ * s₀)
          (by rw [norm_mul, norm_mul, hβ, Complex.norm_I, mul_one, one_mul]
              rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;> norm_num)
          (by linear_combination s₂ ^ 2 * hs₁ + hs₂)
          (by linear_combination hs₁)
          (by linear_combination s₀ ^ 2 * hs₁ + hs₀) ?_
        rw [MulMemClass.coe_mul, hG, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, hYX, hYY, hYZ, smul_smul, smul_smul, smul_smul]
        ext y x
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        linear_combination
          (β / 2 * pauliY1.1 y x) * (s₁ ^ 2 * Complex.I_sq - hs₁) +
          (β * s₀ * Complex.I ^ 2 / 2 * pauliZ1.1 y x) * hs₁ -
          (β * s₂ * Complex.I ^ 2 / 2 * pauliX1.1 y x) * hs₁
      · refine hmatch (pauliZ1 * G) (β * s₂ * Complex.I) (-s₂ * s₁) (s₂ * s₀) (-s₂)
          (by rw [norm_mul, norm_mul, hβ, Complex.norm_I, mul_one, one_mul]
              rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;> norm_num)
          (by linear_combination s₁ ^ 2 * hs₂ + hs₁)
          (by linear_combination s₀ ^ 2 * hs₂ + hs₀)
          (by linear_combination hs₂) ?_
        rw [MulMemClass.coe_mul, hG, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add,
          Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_smul, hZX, hZY, hZZ, smul_smul, smul_smul, smul_smul]
        ext y x
        simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        linear_combination
          (β / 2 * pauliZ1.1 y x) * (s₂ ^ 2 * Complex.I_sq - hs₂) +
          (β * s₁ * Complex.I ^ 2 / 2 * pauliX1.1 y x) * hs₂ -
          (β * s₀ * Complex.I ^ 2 / 2 * pauliY1.1 y x) * hs₂
    rw [mul_assoc]
    refine hmul_pauli_quat p hp (pauliExpPiDiv4 a * pauliExpPiDiv4 b) ?_
    have hRaRb : ∀ i j : Fin 3,
        (pauliExpPiDiv4 i * pauliExpPiDiv4 j).1 =
          (1 : ℂ) • ((2⁻¹ : ℂ) • ((1 : Matrix _ _ ℂ) + Complex.I • (pauliAxis i).1 +
            Complex.I • (pauliAxis j).1 + (-1 : ℂ) • ((pauliAxis i).1 * (pauliAxis j).1))) := by
      intro i j
      rw [one_smul, MulMemClass.coe_mul, coe_pauliExpPiDiv4, coe_pauliExpPiDiv4,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_two_mul_self]
      congr 1
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      ext y x
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination ((pauliAxis i).1 * (pauliAxis j).1) y x * Complex.I_sq
    fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
    · refine ⟨1, 1, 1, -1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 0 * pauliExpPiDiv4 1).1 = _
      rw [hRaRb, pauliAxis_zero, pauliAxis_one, hXY, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 0 * pauliExpPiDiv4 2).1 = _
      rw [hRaRb, pauliAxis_zero, pauliAxis_two, hXZ, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 1 * pauliExpPiDiv4 0).1 = _
      rw [hRaRb, pauliAxis_one, pauliAxis_zero, hYX, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · refine ⟨1, -1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 1 * pauliExpPiDiv4 2).1 = _
      rw [hRaRb, pauliAxis_one, pauliAxis_two, hYZ, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · refine ⟨1, 1, -1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 2 * pauliExpPiDiv4 0).1 = _
      rw [hRaRb, pauliAxis_two, pauliAxis_zero, hZX, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · refine ⟨1, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      change (pauliExpPiDiv4 2 * pauliExpPiDiv4 1).1 = _
      rw [hRaRb, pauliAxis_two, pauliAxis_one, hZY, smul_smul]
      ext y x; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hq3 : (QuotientGroup.mk (p * pauliExpPiDiv4 a * pauliExpPiDiv4 b) :
      Gate 1 ⧸ scalarSubgroup (Fin 1)) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr h3_and_ne.1
  have hqne1 : (QuotientGroup.mk (p * pauliExpPiDiv4 a * pauliExpPiDiv4 b) :
      Gate 1 ⧸ scalarSubgroup (Fin 1)) ≠ 1 := by
    intro h; exact h3_and_ne.2 ((QuotientGroup.eq_one_iff _).mp h)
  exact orderOf_eq_prime hq3 hqne1

/-- **Section 3 (Odd-order gates, `main.tex:286`)**: no controlled element of $\mathcal{S}_O$
lies in the Clifford hierarchy. -/
theorem oddOrderSet_controlled_not_inCliffordHierarchy {U : Gate 1} (hU : U ∈ oddOrderSet) :
    ¬ InCliffordHierarchy (controlledGate U) := by
  intro hCH
  rcases exists_projOrder_eq_pow_two_of_controlledGate_inCliffordHierarchy hCH with ⟨s, hs⟩
  rw [(oddOrderSet_projOrder_eq_three hU).2] at hs
  cases s with
  | zero => simp at hs
  | succ s =>
    have h2 : 2 ∣ 3 := by rw [hs]; exact dvd_pow_self 2 (Nat.succ_ne_zero s)
    omega

/-! ### Order-four gates $\mathcal{S}_4$ and $\mathcal{S}_4^\pm$ (Section 3, `main.tex:288-292`) -/

private lemma controlled_pauliExpPiDiv4_Z_mem_cliffordLevel_three :
    InCliffordLevel 3 (controlledGate (pauliExpPiDiv4 2)) := by
  -- e^{i(π/4)Z} = ((1+i)/√2) • diag(1, -i), where diag(1, -i) ∈ CH_2 is normalized diagonal
  let α : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * (1 + Complex.I)
  have hα_sq : α ^ 2 = Complex.I := by
    simp only [α, mul_pow]
    have h1 : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
    rw [pow_two, inv_sqrt_two_mul_self, h1]; ring
  have hα_pow8 : α ^ (2 ^ 3) = 1 := by
    have h8 : α ^ (2 ^ 3) = (α ^ 2) ^ 4 := by ring
    rw [h8, hα_sq, Complex.I_pow_four]
  have hα_norm : ‖α‖ = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by
      rw [← norm_pow, hα_sq, Complex.norm_I]
    have hnn : 0 ≤ ‖α‖ := norm_nonneg _
    nlinarith
  let S_norm : Gate 1 := scalarGate (star α) (by rw [norm_star, hα_norm]) * pauliExpPiDiv4 2
  have hS_diag : IsDiagGate S_norm := by
    intro y x hne
    rw [fin1_eq_const y, fin1_eq_const x]
    have h0 : y 0 ≠ x 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    simp only [S_norm, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliExpPiDiv4_entry]
    cases hy : y 0 <;> cases hx : x 0
    · exact absurd (hy.trans hx.symm) h0
    · simp [pauliZ1_entry]
    · simp [pauliZ1_entry]
    · exact absurd (hy.trans hx.symm) h0
  have hS_0 : S_norm.1 0 0 = 1 := by
    have h00 : (pauliExpPiDiv4 2).1 0 0 = α := by
      change (pauliExpPiDiv4 2).1 (fun _ ↦ false) (fun _ ↦ false) = α
      simp [pauliExpPiDiv4_entry, pauliZ1_entry, α]
    simp only [S_norm, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, h00, RCLike.star_def]
    exact complex_conj_mul_eq_one hα_norm
  have hS_cl : InCliffordLevel 2 S_norm :=
    (pauliExpPiDiv4_mem_cliffordLevel_two 2).scalar_mul (star α) (by rw [norm_star, hα_norm])
  have hCS_norm : InCliffordLevel 3 (controlledGate S_norm) :=
    controlledGate_diag_climb (by omega) hS_diag hS_0 hS_cl
  have hCα : InCliffordLevel 3 (controlledGate (scalarGate (ι := Fin 1) α hα_norm)) :=
    controlledGate_scalarGate_mem_cliffordLevel (by omega) hα_norm hα_pow8
  have hfac : controlledGate (pauliExpPiDiv4 2) =
      controlledGate (scalarGate (ι := Fin 1) α hα_norm) * controlledGate S_norm := by
    rw [controlledGate_mul]
    congr 1
    ext y x
    simp only [S_norm, MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, RCLike.star_def]
    rw [← mul_assoc, complex_mul_conj_eq_one hα_norm, one_mul]
  rw [hfac]
  have hCα_diag : IsDiagGate (controlledGate (scalarGate (ι := Fin 1) α hα_norm)) :=
    IsDiagGate.controlledGate (fun y x hne ↦ by simp [hne])
  exact hCα_diag.inCliffordLevel_mul hS_diag.controlledGate hCα hCS_norm

/-- **Section 3 (Order-four gates, `main.tex:288-292`)**: every $U \in \mathcal{S}_4^\pm$ (and in
particular every $U \in \mathcal{S}_4$) belongs to $\mathcal{CH}_2$, has projective order $4$ and
exact order $8$, and ${\bf C}(U) \in \mathcal{CH}_3 \setminus \mathcal{CH}_2$. -/
theorem fullOrderFourSet_controlled_mem_cliffordLevel_three {U : Gate 1}
    (hU : U ∈ fullOrderFourSet) :
    InCliffordLevel 2 U ∧
    orderOf (QuotientGroup.mk U : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 4 ∧
    orderOf U = 8 ∧
    InCliffordLevel 3 (controlledGate U) ∧
    ¬ InCliffordLevel 2 (controlledGate U) := by
  rcases fullOrderFourSet_exists_clifford_conj hU with ⟨C, hC, rfl⟩
  have hS_cl : InCliffordLevel 2 (pauliExpPiDiv4 2) := pauliExpPiDiv4_mem_cliffordLevel_two 2
  have hS_not_pauli : ¬ InCliffordLevel 1 (pauliExpPiDiv4 2) := by
    intro hP
    rcases hP with ⟨α, a, b, hα, hS⟩
    have hSX := pauliExpPiDiv4_conj_ne (a := 2) (b := 0) (by decide)
    rw [pauliAxis_two, pauliAxis_zero, pauliZ1_mul_pauliX1] at hSX
    have hSX_comm : (pauliExpPiDiv4 2 * pauliX1 * (pauliExpPiDiv4 2)⁻¹).1 =
        ((signVal ((fun _ : Fin 1 ↦ true) ⬝ᵥ b) *
          signVal (a ⬝ᵥ (0 : Fin 1 → Bool)) : ℝ) : ℂ) • pauliX1.1 := by
      have hS' : pauliExpPiDiv4 2 = scalarGate α hα * pauliStringGate a b := by
        ext u v; simp [MulMemClass.coe_mul, hS]
      rw [hS', scalarGate_mul_conj]
      have hst : ((pauliStringGate a b)⁻¹).1 = (pauliString a b)ᴴ := by
        change star (pauliStringGate a b).1 = _; rw [coe_pauliStringGate]; rfl
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hst, coe_pauliStringGate,
        pauliX1_eq_pauliStringGate, coe_pauliStringGate]
      exact pauliString_conj a b (fun _ ↦ true) 0
    have hSX_mat := congrArg Subtype.val hSX
    have h1 := congrFun (congrFun (hSX_mat.symm.trans hSX_comm) (fun _ ↦ false)) (fun _ ↦ true)
    simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, pauliX1_entry, pauliY1_entry, dotProduct_zero,
      bit_zero, signVal_false, mul_one] at h1
    cases hdb : (fun _ : Fin 1 ↦ true) ⬝ᵥ b <;>
      simp [hdb, signVal_false, signVal_true, Complex.ext_iff] at h1
  have hCS_not2 : ¬ InCliffordLevel 2 (controlledGate (pauliExpPiDiv4 2)) := by
    intro h2
    have hconj : InCliffordLevel 1
        (controlledGate (pauliExpPiDiv4 2) * xFirstGate 1 * (controlledGate (pauliExpPiDiv4 2))⁻¹)
          :=
      h2 (xFirstGate 1) (isPauliGate_xFirstGate 1)
    rw [controlledGate_eq_directSum, directSum_conj_xFirstGate, one_mul, inv_one, mul_one] at hconj
    have hdiag := hconj.mul_pauli (isPauliGate_xFirstGate 1)
    rw [mul_assoc, xFirstGate_mul_self, mul_one] at hdiag
    exact hS_not_pauli ((directSum_mem_cliffordLevel_one_iff _ _).mp hdiag).2.2
  have hS_ord : orderOf (pauliExpPiDiv4 2) = 8 := by
    have h8 : pauliExpPiDiv4 2 ^ 8 = 1 := pauliExpPiDiv4_pow_eight 2
    have hdvd : orderOf (pauliExpPiDiv4 2) ∣ 8 := orderOf_dvd_of_pow_eq_one h8
    have h4ne : pauliExpPiDiv4 2 ^ 4 ≠ 1 := by
      rw [pauliExpPiDiv4_pow_four]
      intro h
      have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      simp at h00
      norm_num at h00
    have hnot4 : ¬ orderOf (pauliExpPiDiv4 2) ∣ 4 := fun h ↦
      h4ne (orderOf_dvd_iff_pow_eq_one.mp h)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf (pauliExpPiDiv4 2) ∣ 2 ^ 3 from hdvd)
      with ⟨r, hrle, hr⟩
    have hr3 : r = 3 := by
      interval_cases r
      · exact absurd (by rw [hr]; norm_num) hnot4
      · exact absurd (by rw [hr]; norm_num) hnot4
      · exact absurd (by rw [hr]; norm_num) hnot4
      · rfl
    rw [hr, hr3]; norm_num
  have hS_qord : orderOf (QuotientGroup.mk (pauliExpPiDiv4 2) : Gate 1 ⧸ scalarSubgroup (Fin 1)) =
    4 := by
    have h4 : (QuotientGroup.mk (pauliExpPiDiv4 2) : Gate 1 ⧸ scalarSubgroup (Fin 1)) ^ 4 = 1 := by
      rw [← QuotientGroup.mk_pow, pauliExpPiDiv4_pow_four]
      exact (QuotientGroup.eq_one_iff _).mpr (mem_scalarSubgroup_iff.mpr ⟨-1, by norm_num, by simp⟩)
    have h2ne : (QuotientGroup.mk (pauliExpPiDiv4 2) : Gate 1 ⧸ scalarSubgroup (Fin 1)) ^ 2 ≠
      1 := by
      rw [← QuotientGroup.mk_pow, pow_two, pauliExpPiDiv4_sq]
      intro h
      rcases mem_scalarSubgroup_iff.mp ((QuotientGroup.eq_one_iff _).mp h) with ⟨α, _, hα⟩
      have h00 := congrFun (congrFun hα (fun _ ↦ false)) (fun _ ↦ false)
      have h11 := congrFun (congrFun hα (fun _ ↦ true)) (fun _ ↦ true)
      simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, pauliZ1_entry,
        pauliAxis_two, Bool.false_eq_true, ↓reduceIte] at h00 h11
      have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h00 - h11
      exact mul_ne_zero (by norm_num) Complex.I_ne_zero h2I
    have hdvd :
        orderOf (QuotientGroup.mk (pauliExpPiDiv4 2) : Gate 1 ⧸ scalarSubgroup (Fin 1)) ∣ 2 ^ 2 :=
      orderOf_dvd_of_pow_eq_one h4
    have hnot2 :
        ¬ orderOf (QuotientGroup.mk (pauliExpPiDiv4 2) : Gate 1 ⧸ scalarSubgroup (Fin 1)) ∣ 2 :=
      fun h ↦ h2ne (orderOf_dvd_iff_pow_eq_one.mp h)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨r, hrle, hr⟩
    have hr2 : r = 2 := by
      interval_cases r
      · exact absurd (by rw [hr]; norm_num) hnot2
      · exact absurd (by rw [hr]; norm_num) hnot2
      · rfl
    rw [hr, hr2]; norm_num
  have hconj_ord : orderOf (C * pauliExpPiDiv4 2 * C⁻¹) = 8 := by
    rw [orderOf_conj_eq]; exact hS_ord
  have hconj_qord : orderOf (QuotientGroup.mk (C * pauliExpPiDiv4 2 * C⁻¹) :
      Gate 1 ⧸ scalarSubgroup (Fin 1)) = 4 := by
    have heq : (QuotientGroup.mk (C * pauliExpPiDiv4 2 * C⁻¹) : Gate 1 ⧸ scalarSubgroup (Fin 1)) =
        QuotientGroup.mk C * QuotientGroup.mk (pauliExpPiDiv4 2) * (QuotientGroup.mk C)⁻¹ := by
      simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [heq, orderOf_conj_eq]; exact hS_qord
  have hctrl_conj : controlledGate (C * pauliExpPiDiv4 2 * C⁻¹) =
      onTailGate C * controlledGate (pauliExpPiDiv4 2) * (onTailGate C)⁻¹ := by
    simp [onTailGate_eq_directSum, controlledGate_eq_directSum, directSum_inv, directSum_mul]
  refine ⟨hS_cl.conj_clifford hC, hconj_qord, hconj_ord, ?_, ?_⟩
  · rw [hctrl_conj]
    exact controlled_pauliExpPiDiv4_Z_mem_cliffordLevel_three.conj_clifford hC.onTailGate
  · intro hmem
    rw [hctrl_conj] at hmem
    have hback := hmem.conj_clifford hC.onTailGate.clifford_inv
    have heq : (onTailGate C)⁻¹ * (onTailGate C * controlledGate (pauliExpPiDiv4 2) *
        (onTailGate C)⁻¹) * ((onTailGate C)⁻¹)⁻¹ = controlledGate (pauliExpPiDiv4 2) := by group
    rw [heq] at hback
    exact hCS_not2 hback

/-! ### Complete Classification of Single-Qubit Cliffords and Sufficiency Theorem -/

/-- Any single-qubit unitary commuting with both `X` and `Z` is a scalar unitary. -/
theorem mem_scalarSubgroup_of_commute_pauliX_pauliZ {U : Gate 1}
    (hX : U * pauliX1 * U⁻¹ = pauliX1) (hZ : U * pauliZ1 * U⁻¹ = pauliZ1) :
    U ∈ scalarSubgroup (Fin 1) := by
  have hUZ : U * pauliZ1 = pauliZ1 * U := by
    calc U * pauliZ1 = (U * pauliZ1 * U⁻¹) * U := by group
      _ = pauliZ1 * U := by rw [hZ]
  have hUX : U * pauliX1 = pauliX1 * U := by
    calc U * pauliX1 = (U * pauliX1 * U⁻¹) * U := by group
      _ = pauliX1 * U := by rw [hX]
  have h01 : U.1 (fun _ ↦ false) (fun _ ↦ true) = 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val hUZ) (fun _ ↦ false)) (fun _ ↦ true)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
      sum_fin1_bool, sum_fin1_bool] at h
    simp [pauliZ1_entry] at h
    linear_combination -h / 2
  have h10 : U.1 (fun _ ↦ true) (fun _ ↦ false) = 0 := by
    have h := congrFun (congrFun (congrArg Subtype.val hUZ) (fun _ ↦ true)) (fun _ ↦ false)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
      sum_fin1_bool, sum_fin1_bool] at h
    simp [pauliZ1_entry] at h
    linear_combination h / 2
  have h00_11 : U.1 (fun _ ↦ false) (fun _ ↦ false) = U.1 (fun _ ↦ true) (fun _ ↦ true) := by
    have h := congrFun (congrFun (congrArg Subtype.val hUX) (fun _ ↦ false)) (fun _ ↦ true)
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, Matrix.mul_apply, Matrix.mul_apply,
      sum_fin1_bool, sum_fin1_bool] at h
    simp only [pauliX1_entry, Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_one, mul_zero, zero_mul, add_zero, zero_add, one_mul] at h
    exact h
  have hdiag : IsDiagGate U := by
    intro y x hne
    rw [fin1_eq_const y, fin1_eq_const x]
    have h0 : y 0 ≠ x 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    cases hy : y 0 <;> cases hx : x 0
    · exact absurd (hy.trans hx.symm) h0
    · exact h01
    · exact h10
    · exact absurd (hy.trans hx.symm) h0
  rw [mem_scalarSubgroup_iff]
  refine ⟨U.1 (fun _ ↦ false) (fun _ ↦ false), hdiag.norm_diag_eq_one (fun _ ↦ false), ?_⟩
  ext y x; rw [fin1_eq_const y, fin1_eq_const x]
  cases y 0 <;> cases x 0
  · simp
  · simp [funext_iff, h01]
  · simp [funext_iff, h10]
  · simp [h00_11]

/-- Any single-qubit Clifford gate conjugates a non-identity Pauli axis `pauliAxis a` to
`± pauliAxis b` for some `b : Fin 3`. -/
private lemma clifford_conj_pauliAxis {U : Gate 1} (hU : InCliffordLevel 2 U) (a : Fin 3) :
    ∃ (s : Bool) (b : Fin 3),
      U * pauliAxis a * U⁻¹ = (if s then negGate (pauliAxis b) else pauliAxis b) := by
  rcases hU (pauliAxis a) (pauliAxis_isPauli a) with ⟨α, u, v, hα, heq⟩
  have hsq : (U * pauliAxis a * U⁻¹).1 * (U * pauliAxis a * U⁻¹).1 = 1 := by
    have h1 : (U * pauliAxis a * U⁻¹) * (U * pauliAxis a * U⁻¹) = 1 := by
      calc (U * pauliAxis a * U⁻¹) * (U * pauliAxis a * U⁻¹)
          = U * (pauliAxis a * pauliAxis a) * U⁻¹ := by group
        _ = 1 := by rw [pauliAxis_mul_self, mul_one, mul_inv_cancel]
    exact congrArg Subtype.val h1
  have htr : (U * pauliAxis a * U⁻¹).1.trace = 0 := by
    have hUinv' : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hst : (U⁻¹).1 = star U.1 := rfl
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hst, Matrix.trace_mul_cycle, hUinv',
      Matrix.one_mul]
    rw [Matrix.trace, sum_fin1_bool]
    fin_cases a <;> simp [Matrix.diag, pauliX1_entry, pauliY1_entry, pauliZ1_entry]
  cases hu : u 0 <;> cases hv : v 0
  · exfalso
    have hu0 : u = 0 := by ext i; fin_cases i; exact hu
    have hv0 : v = 0 := by ext i; fin_cases i; exact hv
    subst hu0 hv0
    rw [heq, Matrix.trace_smul, trace_pauliString] at htr
    simp only [and_self, ↓reduceIte, Fintype.card_fin, pow_one, smul_eq_mul] at htr
    have hαne : α ≠ 0 := by intro h; simp [h] at hα
    exact mul_ne_zero hαne (by norm_num) htr
  · have hu0 : u = 0 := by ext i; fin_cases i; exact hu
    have hv1 : v = fun _ ↦ true := by ext i; fin_cases i; exact hv
    subst hu0 hv1
    rw [heq, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_self, smul_smul, smul_smul,
      zero_dotProduct, bit_zero, signVal_false, Complex.ofReal_one, mul_one] at hsq
    have hα2 : α ^ 2 = 1 := by
      have h00 := congrFun (congrFun hsq 0) 0
      simpa [pow_two] using h00
    rcases sq_eq_one_iff.mp hα2 with rfl | rfl
    · exact ⟨false, 2,
      by ext y x; simpa [pauliZ1_eq_pauliStringGate] using congrFun (congrFun heq y) x⟩
    · exact ⟨true, 2,
      by ext y x; simpa [pauliZ1_eq_pauliStringGate] using congrFun (congrFun heq y) x⟩
  · have hu1 : u = fun _ ↦ true := by ext i; fin_cases i; exact hu
    have hv0 : v = 0 := by ext i; fin_cases i; exact hv
    subst hu1 hv0
    rw [heq, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_self, smul_smul, smul_smul,
      dotProduct_zero, bit_zero, signVal_false, Complex.ofReal_one, mul_one] at hsq
    have hα2 : α ^ 2 = 1 := by
      have h00 := congrFun (congrFun hsq 0) 0
      simpa [pow_two] using h00
    rcases sq_eq_one_iff.mp hα2 with rfl | rfl
    · exact ⟨false, 0,
      by ext y x; simpa [pauliX1_eq_pauliStringGate] using congrFun (congrFun heq y) x⟩
    · exact ⟨true, 0,
      by ext y x; simpa [pauliX1_eq_pauliStringGate] using congrFun (congrFun heq y) x⟩
  · have hu1 : u = fun _ ↦ true := by ext i; fin_cases i; exact hu
    have hv1 : v = fun _ ↦ true := by ext i; fin_cases i; exact hv
    subst hu1 hv1
    rw [heq, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_self, smul_smul, smul_smul] at hsq
    have hdot : (fun _ : Fin 1 ↦ true) ⬝ᵥ (fun _ : Fin 1 ↦ true) = true := by
      simp [dotProduct, bit_mul]
    rw [hdot, signVal_true] at hsq
    have hα2 : α ^ 2 = -1 := by
      have h00 := congrFun (congrFun hsq 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.ofReal_neg,
        Complex.ofReal_one] at h00
      linear_combination -h00
    have hαI : α = Complex.I ∨ α = -Complex.I := by
      have hsub : (α - Complex.I) * (α + Complex.I) = 0 := by linear_combination hα2 - Complex.I_sq
      rcases mul_eq_zero.mp hsub with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases hαI with rfl | rfl
    · exact ⟨false, 1, by ext y x; simpa [pauliY1_eq_scalar_mul, MulMemClass.coe_mul,
        Matrix.smul_mul] using congrFun (congrFun heq y) x⟩
    · exact ⟨true, 1, by ext y x; simpa [pauliY1_eq_scalar_mul, MulMemClass.coe_mul,
        Matrix.smul_mul, neg_smul] using congrFun (congrFun heq y) x⟩

private lemma conj_mul_gate {n : ℕ} (A B P : Gate n) :
    (A * B) * P * (A * B)⁻¹ = A * (B * P * B⁻¹) * A⁻¹ := by group

private lemma conj_negGate {n : ℕ} (A P : Gate n) :
    A * negGate P * A⁻¹ = negGate (A * P * A⁻¹) := by
  rw [negGate_eq_scalar_mul, conj_scalarGate_mul, ← negGate_eq_scalar_mul]

private lemma negGate_negGate {n : ℕ} (P : Gate n) : negGate (negGate P) = P := by
  ext y x; simp [coe_negGate]

private lemma pauliAxis_conj (a b : Fin 3) :
    pauliAxis a * pauliAxis b * (pauliAxis a)⁻¹ =
      if a = b then pauliAxis b else negGate (pauliAxis b) := by
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl, pauliAxis_inv, pauliAxis_mul_self, one_mul]
  · rw [ite_eq_right h, pauliAxis_inv, pauliAxis_anticomm h]
    have hmul : negGate (pauliAxis b * pauliAxis a) * pauliAxis a =
        negGate (pauliAxis b * (pauliAxis a * pauliAxis a)) := by
      ext y x; simp [coe_negGate, MulMemClass.coe_mul, Matrix.mul_assoc]
    rw [hmul, pauliAxis_mul_self, mul_one]

private lemma conj_inv_of_conj {n : ℕ} {A P Q : Gate n} (h : A * P * A⁻¹ = Q) :
    A⁻¹ * Q * (A⁻¹)⁻¹ = P := by
  rw [← h]; group

private lemma conj_inv_of_conj_neg {n : ℕ} {A P Q : Gate n} (h : A * P * A⁻¹ = negGate Q) :
    A⁻¹ * Q * (A⁻¹)⁻¹ = negGate P := by
  have h1 : A * negGate P * A⁻¹ = Q := by rw [conj_negGate, h, negGate_negGate]
  exact conj_inv_of_conj h1

private lemma scalarI_mul_scalarI (P : Gate 1) :
    scalarGate Complex.I (by simp) * (scalarGate Complex.I (by simp) * P) = negGate P := by
  ext y x; simp [MulMemClass.coe_mul, coe_scalarGate, coe_negGate]
  linear_combination P.1 y x * Complex.I_sq

private lemma scalarI_mul_scalarNegI (P : Gate 1) :
    scalarGate Complex.I (by simp) * (scalarGate (-Complex.I) (by simp) * P) = P := by
  ext y x; simp [MulMemClass.coe_mul, coe_scalarGate]
  linear_combination -P.1 y x * Complex.I_sq

private lemma R0_conj_X : pauliExpPiDiv4 0 * pauliX1 * (pauliExpPiDiv4 0)⁻¹ = pauliX1 := by
  simpa [pauliAxis_zero] using pauliExpPiDiv4_conj_self 0

private lemma R0_conj_Y : pauliExpPiDiv4 0 * pauliY1 * (pauliExpPiDiv4 0)⁻¹ = negGate pauliZ1 := by
  simpa [pauliX1_mul_pauliY1, scalarI_mul_scalarI] using
    pauliExpPiDiv4_conj_ne (a := 0) (b := 1) (by decide)

private lemma R0_conj_Z : pauliExpPiDiv4 0 * pauliZ1 * (pauliExpPiDiv4 0)⁻¹ = pauliY1 := by
  simpa [pauliX1_mul_pauliZ1, scalarI_mul_scalarNegI] using
    pauliExpPiDiv4_conj_ne (a := 0) (b := 2) (by decide)

private lemma R1_conj_X : pauliExpPiDiv4 1 * pauliX1 * (pauliExpPiDiv4 1)⁻¹ = pauliZ1 := by
  simpa [pauliY1_mul_pauliX1, scalarI_mul_scalarNegI] using
    pauliExpPiDiv4_conj_ne (a := 1) (b := 0) (by decide)

private lemma R1_conj_Y : pauliExpPiDiv4 1 * pauliY1 * (pauliExpPiDiv4 1)⁻¹ = pauliY1 := by
  simpa [pauliAxis_one] using pauliExpPiDiv4_conj_self 1

private lemma R1_conj_Z : pauliExpPiDiv4 1 * pauliZ1 * (pauliExpPiDiv4 1)⁻¹ = negGate pauliX1 := by
  simpa [pauliY1_mul_pauliZ1, scalarI_mul_scalarI] using
    pauliExpPiDiv4_conj_ne (a := 1) (b := 2) (by decide)

private lemma R2_conj_X : pauliExpPiDiv4 2 * pauliX1 * (pauliExpPiDiv4 2)⁻¹ = negGate pauliY1 := by
  simpa [pauliZ1_mul_pauliX1, scalarI_mul_scalarI] using
    pauliExpPiDiv4_conj_ne (a := 2) (b := 0) (by decide)

private lemma R2_conj_Y : pauliExpPiDiv4 2 * pauliY1 * (pauliExpPiDiv4 2)⁻¹ = pauliX1 := by
  simpa [pauliZ1_mul_pauliY1, scalarI_mul_scalarNegI] using
    pauliExpPiDiv4_conj_ne (a := 2) (b := 1) (by decide)

private lemma R2_conj_Z : pauliExpPiDiv4 2 * pauliZ1 * (pauliExpPiDiv4 2)⁻¹ = pauliZ1 := by
  simpa [pauliAxis_two] using pauliExpPiDiv4_conj_self 2

private lemma R0_inv_conj_X :
    (pauliExpPiDiv4 0)⁻¹ * pauliX1 * ((pauliExpPiDiv4 0)⁻¹)⁻¹ = pauliX1 :=
  conj_inv_of_conj R0_conj_X

private lemma R0_inv_conj_Z :
    (pauliExpPiDiv4 0)⁻¹ * pauliZ1 * ((pauliExpPiDiv4 0)⁻¹)⁻¹ = negGate pauliY1 :=
  conj_inv_of_conj_neg R0_conj_Y

private lemma R1_inv_conj_X :
    (pauliExpPiDiv4 1)⁻¹ * pauliX1 * ((pauliExpPiDiv4 1)⁻¹)⁻¹ = negGate pauliZ1 :=
  conj_inv_of_conj_neg R1_conj_Z

private lemma R1_inv_conj_Z :
    (pauliExpPiDiv4 1)⁻¹ * pauliZ1 * ((pauliExpPiDiv4 1)⁻¹)⁻¹ = pauliX1 :=
  conj_inv_of_conj R1_conj_X

private lemma R2_inv_conj_X :
    (pauliExpPiDiv4 2)⁻¹ * pauliX1 * ((pauliExpPiDiv4 2)⁻¹)⁻¹ = pauliY1 :=
  conj_inv_of_conj R2_conj_Y

private lemma R2_inv_conj_Z :
    (pauliExpPiDiv4 2)⁻¹ * pauliZ1 * ((pauliExpPiDiv4 2)⁻¹)⁻¹ = pauliZ1 :=
  conj_inv_of_conj R2_conj_Z

/-- **Complete Classification of the Single-Qubit Clifford Group (Section 3, `main.tex:294`,
repaired with $\mathcal{S}_4^\pm$)**: every single-qubit Clifford gate $U \in \mathcal{CH}_2(1)$
equals a global $U(1)$ phase times an element of
$\{I, X, Y, Z\} \cup \mathcal{S}_H \cup \mathcal{S}_O \cup \mathcal{S}_4^\pm$. -/
theorem singleQubit_clifford_classification {U : Gate 1} (hU : InCliffordLevel 2 U) :
    ∃ (α : ℂ) (hα : ‖α‖ = 1) (V : Gate 1),
      V ∈ singleQubitPauliSet ∪ hadamardLikeSet ∪ oddOrderSet ∪ fullOrderFourSet ∧
      U = scalarGate α hα * V := by
  rcases clifford_conj_pauliAxis hU 0 with ⟨sx, bx, hUx⟩
  rcases clifford_conj_pauliAxis hU 2 with ⟨sz, bz, hUz⟩
  -- bx ≠ bz because X and Z anticommute
  have hne : bx ≠ bz := by
    intro heq; subst heq
    have hanti : (U * pauliAxis 0 * U⁻¹) * (U * pauliAxis 2 * U⁻¹) =
        negGate ((U * pauliAxis 2 * U⁻¹) * (U * pauliAxis 0 * U⁻¹)) := by
      have h1 := pauliAxis_anticomm (a := 0) (b := 2) (by decide)
      calc (U * pauliAxis 0 * U⁻¹) * (U * pauliAxis 2 * U⁻¹)
          = U * (pauliAxis 0 * pauliAxis 2) * U⁻¹ := by group
        _ = U * negGate (pauliAxis 2 * pauliAxis 0) * U⁻¹ := by rw [h1]
        _ = negGate (U * (pauliAxis 2 * pauliAxis 0) * U⁻¹) := conj_negGate _ _
        _ = negGate ((U * pauliAxis 2 * U⁻¹) * (U * pauliAxis 0 * U⁻¹)) := by group
    rw [hUx, hUz] at hanti
    have hcomm : (if sx then negGate (pauliAxis bx) else pauliAxis bx) *
        (if sz then negGate (pauliAxis bx) else pauliAxis bx) =
        (if sz then negGate (pauliAxis bx) else pauliAxis bx) *
        (if sx then negGate (pauliAxis bx) else pauliAxis bx) := by
      cases sx <;> cases sz <;> ext y x <;> simp [coe_negGate]
    rw [hcomm] at hanti
    have h0 : ((if sz then negGate (pauliAxis bx) else pauliAxis bx) *
        (if sx then negGate (pauliAxis bx) else pauliAxis bx) : Gate 1) =
        if (sx ^^ sz) then negGate 1 else 1 := by
      have hsq : pauliAxis bx * pauliAxis bx = 1 := pauliAxis_mul_self bx
      cases sx <;> cases sz
      · simpa using hsq
      · change negGate (pauliAxis bx) * pauliAxis bx = negGate 1
        ext y x
        rw [MulMemClass.coe_mul, coe_negGate, Matrix.neg_mul, ← MulMemClass.coe_mul, hsq]; simp
      · change pauliAxis bx * negGate (pauliAxis bx) = negGate 1
        ext y x
        rw [MulMemClass.coe_mul, coe_negGate, Matrix.mul_neg, ← MulMemClass.coe_mul, hsq]; simp
      · change negGate (pauliAxis bx) * negGate (pauliAxis bx) = 1
        ext y x
        rw [MulMemClass.coe_mul, coe_negGate, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          ← MulMemClass.coe_mul, hsq]
    rw [h0] at hanti
    have h00 := congrFun (congrFun (congrArg Subtype.val hanti) 0) 0
    cases sx <;> cases sz <;> simp at h00 <;> norm_num at h00
  rw [pauliAxis_zero] at hUx
  rw [pauliAxis_two] at hUz
  -- Helper: given V ∈ union matching U's conjugation on X and Z, conclude U = α • V
  have finish : ∀ V : Gate 1,
      V ∈ singleQubitPauliSet ∪ hadamardLikeSet ∪ oddOrderSet ∪ fullOrderFourSet →
      V * pauliX1 * V⁻¹ = (if sx then negGate (pauliAxis bx) else pauliAxis bx) →
      V * pauliZ1 * V⁻¹ = (if sz then negGate (pauliAxis bz) else pauliAxis bz) →
      ∃ (α : ℂ) (hα : ‖α‖ = 1) (W : Gate 1),
        W ∈ singleQubitPauliSet ∪ hadamardLikeSet ∪ oddOrderSet ∪ fullOrderFourSet ∧
        U = scalarGate α hα * W := by
    intro V hV hVx hVz
    have hcommX' : (V⁻¹ * U) * pauliX1 * (V⁻¹ * U)⁻¹ = pauliX1 := by
      calc (V⁻¹ * U) * pauliX1 * (V⁻¹ * U)⁻¹
          = V⁻¹ * (U * pauliX1 * U⁻¹) * V := by group
        _ = V⁻¹ * (V * pauliX1 * V⁻¹) * V := by rw [hUx, ← hVx]
        _ = pauliX1 := by group
    have hcommZ' : (V⁻¹ * U) * pauliZ1 * (V⁻¹ * U)⁻¹ = pauliZ1 := by
      calc (V⁻¹ * U) * pauliZ1 * (V⁻¹ * U)⁻¹
          = V⁻¹ * (U * pauliZ1 * U⁻¹) * V := by group
        _ = V⁻¹ * (V * pauliZ1 * V⁻¹) * V := by rw [hUz, ← hVz]
        _ = pauliZ1 := by group
    rcases mem_scalarSubgroup_iff.mp (mem_scalarSubgroup_of_commute_pauliX_pauliZ hcommX' hcommZ')
      with ⟨α, hα, hsc⟩
    refine ⟨α, hα, V, hV, ?_⟩
    have hVU : V⁻¹ * U = scalarGate α hα := by
      ext y x; rw [coe_scalarGate]; exact congrFun (congrFun hsc y) x
    have hUeq : U = V * scalarGate α hα := by
      calc U = V * (V⁻¹ * U) := by group
        _ = V * scalarGate α hα := by rw [hVU]
    rw [hUeq]
    ext y x; simp [MulMemClass.coe_mul]
  have hX_X : pauliX1 * pauliX1 * pauliX1⁻¹ = pauliX1 := by simp
  have hX_Y : pauliX1 * pauliY1 * pauliX1⁻¹ = negGate pauliY1 := by simpa using pauliAxis_conj 0 1
  have hX_Z : pauliX1 * pauliZ1 * pauliX1⁻¹ = negGate pauliZ1 := by simpa using pauliAxis_conj 0 2
  have hY_X : pauliY1 * pauliX1 * pauliY1⁻¹ = negGate pauliX1 := by simpa using pauliAxis_conj 1 0
  have hY_Y : pauliY1 * pauliY1 * pauliY1⁻¹ = pauliY1 := by simp
  have hY_Z : pauliY1 * pauliZ1 * pauliY1⁻¹ = negGate pauliZ1 := by simpa using pauliAxis_conj 1 2
  have hZ_X : pauliZ1 * pauliX1 * pauliZ1⁻¹ = negGate pauliX1 := by simpa using pauliAxis_conj 2 0
  have hZ_Y : pauliZ1 * pauliY1 * pauliZ1⁻¹ = negGate pauliY1 := by simpa using pauliAxis_conj 2 1
  have hZ_Z : pauliZ1 * pauliZ1 * pauliZ1⁻¹ = pauliZ1 := by simp
  -- Case split over all 24 valid (bx, bz, sx, sz) with bx ≠ bz
  fin_cases bx <;> fin_cases bz <;> try exact absurd rfl hne
  all_goals cases sx <;> cases sz
  -- (0, 1) = (X, Y): 2 in S_4± (R_x, R_x⁻¹) and 2 in S_H (Y * R_x, Z * R_x)
  · exact finish (pauliExpPiDiv4 0) (Or.inr ⟨0, Or.inl rfl⟩)
      (by simpa using R0_conj_X) (by simpa using R0_conj_Z)
  · exact finish (pauliExpPiDiv4 0)⁻¹ (Or.inr ⟨0, Or.inr rfl⟩)
      (by simpa using R0_inv_conj_X) (by simpa using R0_inv_conj_Z)
  · exact finish (pauliAxis 1 * pauliExpPiDiv4 0) (Or.inl (Or.inl (Or.inr ⟨1, 0, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R0_conj_X, hY_X])
      (by rw [conj_mul_gate]; simp [R0_conj_Z, hY_Y])
  · exact finish (pauliAxis 2 * pauliExpPiDiv4 0) (Or.inl (Or.inl (Or.inr ⟨2, 0, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R0_conj_X, hZ_X])
      (by rw [conj_mul_gate]; simp [R0_conj_Z, hZ_Y])
  -- (0, 2) = (X, Z): all 4 are Paulis {1, X, Z, Y}
  · exact finish 1 (Or.inl (Or.inl (Or.inl (Or.inl rfl)))) (by simp) (by simp)
  · exact finish pauliX1 (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
      (by simp) (by simpa using hX_Z)
  · exact finish pauliZ1 (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr rfl))))))
      (by simpa using hZ_X) (by simp)
  · exact finish pauliY1 (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))))
      (by simpa using hY_X) (by simpa using hY_Z)
  -- (1, 0) = (Y, X): all 4 are in S_O (p * R_x * R_y for p ∈ {1, X, Y, Z})
  · exact finish (pauliY1 * pauliExpPiDiv4 0 * pauliExpPiDiv4 1)
      (Or.inl (Or.inr ⟨pauliY1, Or.inr (Or.inr (Or.inl rfl)), 0, 1, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_X, R0_conj_Z, hY_Y])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_Z, conj_negGate, R0_conj_X, hY_X,
        negGate_negGate])
  · exact finish (1 * pauliExpPiDiv4 0 * pauliExpPiDiv4 1)
      (Or.inl (Or.inr ⟨1, Or.inl rfl, 0, 1, by decide, rfl⟩))
      (by rw [one_mul, conj_mul_gate]; simp [R1_conj_X, R0_conj_Z])
      (by rw [one_mul, conj_mul_gate]; simp [R1_conj_Z, conj_negGate, R0_conj_X])
  · exact finish (pauliZ1 * pauliExpPiDiv4 0 * pauliExpPiDiv4 1)
      (Or.inl (Or.inr ⟨pauliZ1, Or.inr (Or.inr (Or.inr rfl)), 0, 1, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_X, R0_conj_Z, hZ_Y])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_Z, conj_negGate, R0_conj_X, hZ_X,
        negGate_negGate])
  · exact finish (pauliX1 * pauliExpPiDiv4 0 * pauliExpPiDiv4 1)
      (Or.inl (Or.inr ⟨pauliX1, Or.inr (Or.inl rfl), 0, 1, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_X, R0_conj_Z, hX_Y])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R1_conj_Z, conj_negGate, R0_conj_X, hX_X])
  -- (1, 2) = (Y, Z): 2 in S_4± (R_z⁻¹, R_z) and 2 in S_H (X * R_z, Y * R_z)
  · exact finish (pauliExpPiDiv4 2)⁻¹ (Or.inr ⟨2, Or.inr rfl⟩)
      (by simpa using R2_inv_conj_X) (by simpa using R2_inv_conj_Z)
  · exact finish (pauliAxis 0 * pauliExpPiDiv4 2) (Or.inl (Or.inl (Or.inr ⟨0, 2, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R2_conj_X, conj_negGate, hX_Y, negGate_negGate])
      (by rw [conj_mul_gate]; simp [R2_conj_Z, hX_Z])
  · exact finish (pauliExpPiDiv4 2) (Or.inr ⟨2, Or.inl rfl⟩)
      (by simpa using R2_conj_X) (by simpa using R2_conj_Z)
  · exact finish (pauliAxis 1 * pauliExpPiDiv4 2) (Or.inl (Or.inl (Or.inr ⟨1, 2, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R2_conj_X, conj_negGate, hY_Y])
      (by rw [conj_mul_gate]; simp [R2_conj_Z, hY_Z])
  -- (2, 0) = (Z, X): 2 in S_H (Z * R_y, X * R_y) and 2 in S_4± (R_y, R_y⁻¹)
  · exact finish (pauliAxis 2 * pauliExpPiDiv4 1) (Or.inl (Or.inl (Or.inr ⟨2, 1, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R1_conj_X, hZ_Z])
      (by rw [conj_mul_gate]; simp [R1_conj_Z, conj_negGate, hZ_X, negGate_negGate])
  · exact finish (pauliExpPiDiv4 1) (Or.inr ⟨1, Or.inl rfl⟩)
      (by simpa using R1_conj_X) (by simpa using R1_conj_Z)
  · exact finish (pauliExpPiDiv4 1)⁻¹ (Or.inr ⟨1, Or.inr rfl⟩)
      (by simpa using R1_inv_conj_X) (by simpa using R1_inv_conj_Z)
  · exact finish (pauliAxis 0 * pauliExpPiDiv4 1) (Or.inl (Or.inl (Or.inr ⟨0, 1, by decide, rfl⟩)))
      (by rw [conj_mul_gate]; simp [R1_conj_X, hX_Z])
      (by rw [conj_mul_gate]; simp [R1_conj_Z, conj_negGate, hX_X])
  -- (2, 1) = (Z, Y): all 4 are in S_O (p * R_y * R_x)
  · exact finish (1 * pauliExpPiDiv4 1 * pauliExpPiDiv4 0)
      (Or.inl (Or.inr ⟨1, Or.inl rfl, 1, 0, by decide, rfl⟩))
      (by rw [one_mul, conj_mul_gate]; simp [R0_conj_X, R1_conj_X])
      (by rw [one_mul, conj_mul_gate]; simp [R0_conj_Z, R1_conj_Y])
  · exact finish (pauliZ1 * pauliExpPiDiv4 1 * pauliExpPiDiv4 0)
      (Or.inl (Or.inr ⟨pauliZ1, Or.inr (Or.inr (Or.inr rfl)), 1, 0, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_X, R1_conj_X, hZ_Z])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_Z, R1_conj_Y, hZ_Y])
  · exact finish (pauliY1 * pauliExpPiDiv4 1 * pauliExpPiDiv4 0)
      (Or.inl (Or.inr ⟨pauliY1, Or.inr (Or.inr (Or.inl rfl)), 1, 0, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_X, R1_conj_X, hY_Z])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_Z, R1_conj_Y, hY_Y])
  · exact finish (pauliX1 * pauliExpPiDiv4 1 * pauliExpPiDiv4 0)
      (Or.inl (Or.inr ⟨pauliX1, Or.inr (Or.inl rfl), 1, 0, by decide, rfl⟩))
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_X, R1_conj_X, hX_Z])
      (by rw [conj_mul_gate, conj_mul_gate]; simp [R0_conj_Z, R1_conj_Y, hX_Y])

/-- **Witness for Section 3 (`main.tex:290, 294`)**: the single-qubit Clifford gate
$e^{-i(\pi/4)Z} \in \mathcal{CH}_2(1)$ is not equal (even up to a $U(1)$ global phase) to any
element of $\{I, X, Y, Z\} \cup \mathcal{S}_H \cup \mathcal{S}_O \cup \mathcal{S}_4$, because
$\mathcal{S}_4 = \{e^{+i(\pi/4)\sigma}\}$ omits the three inverse order-four cosets
$e^{-i(\pi/4)\sigma}$. -/
theorem counterexample_S4_missing_inverses :
    InCliffordLevel 2 (pauliExpPiDiv4 2)⁻¹ ∧
    ∀ (α : ℂ) (hα : ‖α‖ = 1) (V : Gate 1),
      V ∈ singleQubitPauliSet ∪ hadamardLikeSet ∪ oddOrderSet ∪ orderFourSet →
      (pauliExpPiDiv4 2)⁻¹ ≠ scalarGate α hα * V := by
  refine ⟨(pauliExpPiDiv4_mem_cliffordLevel_two 2).clifford_inv, ?_⟩
  intro α hα V hV hEq
  -- Compare conjugation of X: (R_z⁻¹) maps X ↦ +Y!
  have hX : V * pauliX1 * V⁻¹ = pauliY1 := by
    have h1 : (pauliExpPiDiv4 2)⁻¹ * pauliX1 * ((pauliExpPiDiv4 2)⁻¹)⁻¹ = pauliY1 := R2_inv_conj_X
    rw [hEq, scalarGate_mul_conj] at h1; exact h1
  -- Show V has projective order 4 (matching (R_z⁻¹)) to immediately rule out Paulis (1,2), S_H (2),
  -- S_O (3)!
  have hV_qord : orderOf (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) = 4 := by
    have hqeq : (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) =
        QuotientGroup.mk (pauliExpPiDiv4 2)⁻¹ := by
      rw [hEq, QuotientGroup.mk_mul]
      have hsc : (QuotientGroup.mk (scalarGate (ι := Fin 1) α hα) :
          Gate 1 ⧸ scalarSubgroup (Fin 1)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (mem_scalarSubgroup_iff.mpr ⟨α, hα, coe_scalarGate _ _⟩)
      rw [hsc, one_mul]
    rw [hqeq]
    exact (fullOrderFourSet_controlled_mem_cliffordLevel_three ⟨2, Or.inr rfl⟩).2.1
  rcases hV with ((hP | hH) | hO) | h4
  · -- V ∈ {1, X, Y, Z} has V^2 = 1, so projOrder ∣ 2
    have hV2 : V ^ 2 = 1 := by
      rcases hP with rfl | rfl | rfl | rfl
      · simp
      · rw [pow_two]; simpa using pauliAxis_mul_self 0
      · rw [pow_two]; simpa using pauliAxis_mul_self 1
      · rw [pow_two]; simpa using pauliAxis_mul_self 2
    have hdvd : orderOf (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hV2, QuotientGroup.mk_one])
    rw [hV_qord] at hdvd; omega
  · -- V ∈ S_H has orderOf V = 2, so projOrder ∣ 2
    have hV2 : V ^ 2 = 1 := by
      rw [← (hadamardLikeSet_multiControlled_climb hH).2.1]; exact pow_orderOf_eq_one V
    have hdvd : orderOf (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hV2, QuotientGroup.mk_one])
    rw [hV_qord] at hdvd; omega
  · -- V ∈ S_O has projOrder = 3 ≠ 4
    have h3 := (oddOrderSet_projOrder_eq_three hO).2
    omega
  · -- V ∈ S_4 = {R_x, R_y, R_z}: none maps X ↦ +Y!
    rcases h4 with ⟨a, rfl⟩
    fin_cases a
    · -- R_x maps X ↦ X ≠ Y
      change pauliExpPiDiv4 0 * pauliX1 * (pauliExpPiDiv4 0)⁻¹ = pauliY1 at hX
      rw [R0_conj_X] at hX
      have h01 := congrFun (congrFun (congrArg Subtype.val hX) (fun _ ↦ false)) (fun _ ↦ true)
      simp [pauliX1_entry, pauliY1_entry, Complex.ext_iff] at h01
    · -- R_y maps X ↦ +Z ≠ Y
      change pauliExpPiDiv4 1 * pauliX1 * (pauliExpPiDiv4 1)⁻¹ = pauliY1 at hX
      rw [R1_conj_X] at hX
      have h00 := congrFun (congrFun (congrArg Subtype.val hX) (fun _ ↦ false)) (fun _ ↦ false)
      simp [pauliZ1_entry, pauliY1_entry] at h00
    · -- R_z maps X ↦ -Y ≠ +Y
      change pauliExpPiDiv4 2 * pauliX1 * (pauliExpPiDiv4 2)⁻¹ = pauliY1 at hX
      rw [R2_conj_X] at hX
      have h01 := congrFun (congrFun (congrArg Subtype.val hX) (fun _ ↦ false)) (fun _ ↦ true)
      simp [coe_negGate, pauliY1_entry, Complex.ext_iff] at h01
      norm_num at h01

/-- Twisting a gate `V` with `${\bf C}(V) \in \mathcal{CH}_3$ by a $2^r$-th root of unity keeps
${\bf C}(\alpha V)$ in $\mathcal{CH}_{\max(r + 1, 3)}$. -/
theorem controlledGate_scalar_mul_cliffordLevel_three {n r : ℕ} (hr : 1 ≤ r)
    {V : Gate n} (hV : InCliffordLevel 3 (controlledGate V))
    {α : ℂ} (hα : ‖α‖ = 1) (hpow : α ^ (2 ^ r) = 1) :
    InCliffordLevel (max (r + 1) 3) (controlledGate (scalarGate α hα * V)) := by
  let D : Gate (n + 1) := controlledGate (scalarGate (ι := Fin n) α hα)
  have hfac : controlledGate (scalarGate α hα * V) = D * controlledGate V := by
    rw [controlledGate_mul]
  rw [hfac]
  have hge : 1 ≤ max (r + 1) 3 - 1 := by omega
  have heq_lvl : max (r + 1) 3 = (max (r + 1) 3 - 1) + 1 := by omega
  rw [heq_lvl, inCliffordLevel_succ_iff_pauliString hge]
  intro a b
  have hW_cl : InCliffordLevel 2 (controlledGate V * pauliStringGate a b * (controlledGate V)⁻¹) :=
    hV _ (isPauliGate_pauliStringGate a b)
  have hconj_split : (D * controlledGate V) * pauliStringGate a b * (D * controlledGate V)⁻¹ =
      D * (controlledGate V * pauliStringGate a b * (controlledGate V)⁻¹) * D⁻¹ := by group
  rw [hconj_split]
  set M := controlledGate V * pauliStringGate a b * (controlledGate V)⁻¹
  cases ha0 : a 0
  · -- Block-diagonal M commutes with D = diag(I, α I)
    have hM_diag : ∀ y x : Fin (n + 1) → Bool, y 0 ≠ x 0 → (M : Matrix _ _ ℂ) y x = 0 := by
      intro y x hne
      have hP_bd : pauliStringGate a b =
          directSum (pauliStringGate (Fin.tail a) (Fin.tail b))
            (if b 0 then negGate (pauliStringGate (Fin.tail a) (Fin.tail b))
             else pauliStringGate (Fin.tail a) (Fin.tail b)) := by
        have ha_eq : a = Fin.cons false (Fin.tail a) := by
          ext i; exact Fin.cases ha0 (fun _ ↦ rfl) i
        cases hb0 : b 0
        · have hb_eq : b = Fin.cons false (Fin.tail b) := by
            ext i; exact Fin.cases hb0 (fun _ ↦ rfl) i
          simp [directSum_pauliStringGate_self, ← ha_eq, ← hb_eq]
        · have hb_eq : b = Fin.cons true (Fin.tail b) := by
            ext i; exact Fin.cases hb0 (fun _ ↦ rfl) i
          simp [directSum_pauliStringGate_neg, ← ha_eq, ← hb_eq]
      have hM_bd : M = directSum (1 * pauliStringGate (Fin.tail a) (Fin.tail b) * 1⁻¹)
          (V * (if b 0 then negGate (pauliStringGate (Fin.tail a) (Fin.tail b))
                else pauliStringGate (Fin.tail a) (Fin.tail b)) * V⁻¹) := by
        simp [M, hP_bd, controlledGate_eq_directSum, directSum_inv, directSum_mul]
      rw [hM_bd, directSum_apply]; simp [hne]
    have hD_comm : D * M * D⁻¹ = M := by
      have hDM : D * M = M * D := by
        ext y x
        have hDM_coe : (D * M).1 = D.1 * M.1 := rfl
        have hMD_coe : (M * D).1 = M.1 * D.1 := rfl
        rw [hDM_coe, hMD_coe]
        have hD_diag : IsDiagGate D :=
          IsDiagGate.controlledGate (fun u v huv ↦ by simp [huv])
        rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single y, Finset.sum_eq_single x]
        · by_cases h0 : y 0 = x 0
          · simp only [D, controlledGate_eq_directSum, directSum_apply, ↓reduceIte,
              OneMemClass.coe_one, coe_scalarGate, Matrix.smul_apply, Matrix.one_apply_eq,
              smul_eq_mul, mul_one, h0]
            cases x 0 <;> ring
          · rw [hM_diag y x h0]; simp
        · intro z _ hzx; simp [hD_diag z x hzx]
        · simp
        · intro z _ hzy; simp [hD_diag y z (Ne.symm hzy)]
        · simp
      rw [hDM, mul_assoc, mul_inv_cancel, mul_one]
    rw [hD_comm]
    exact hW_cl.mono (by omega)
  · -- Off-block-diagonal M satisfies D * M * D⁻¹ = star α • C(α^2 I) * M
    have hM_off : ∀ y x : Fin (n + 1) → Bool, y 0 = x 0 → M.1 y x = 0 := by
      intro y x heq
      -- Entry of C(V) * P * C(V)⁻¹ vanishes when y 0 = x 0
      have hP_off : ∀ u v : Fin (n + 1) → Bool, u 0 = v 0 →
          (pauliStringGate a b).1 u v = 0 := by
        intro u v huv
        simp only [coe_pauliStringGate, pauliString_apply]
        have hne : v ≠ u + a := by
          intro h; have h0 := congrFun h 0
          simp only [Pi.add_apply, ha0, huv, bit_add] at h0
          cases v 0 <;> simp at h0
        simp [hne]
      have hst : ((controlledGate V)⁻¹).1 = star (controlledGate V).1 := rfl
      rw [show M = controlledGate V * pauliStringGate a b * (controlledGate V)⁻¹ from rfl,
        MulMemClass.coe_mul, MulMemClass.coe_mul, hst, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzx : z 0 = x 0
      · rw [Matrix.mul_apply]
        have hinner : ∑ w : Fin (n + 1) → Bool,
            (controlledGate V).1 y w * (pauliStringGate a b).1 w z = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          by_cases hyw : y 0 = w 0
          · have hwz : w 0 = z 0 := hyw.symm.trans (heq.trans hzx.symm)
            rw [hP_off w z hwz, mul_zero]
          · simp [controlledGate_eq_directSum, directSum_apply, hyw]
        rw [hinner, zero_mul]
      · simp [Matrix.star_apply, controlledGate_eq_directSum, directSum_apply, Ne.symm hzx]
    have hα2_norm : ‖α ^ 2‖ = 1 := by rw [norm_pow, hα, one_pow]
    have hstar_norm : ‖star α‖ = 1 := by rw [norm_star, hα]
    have hDMD : D * M * D⁻¹ =
        scalarGate (star α) hstar_norm *
          controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm) * M := by
      have hmul : star α * α = 1 := complex_star_mul_eq_one hα
      have hD_diag : IsDiagGate D :=
        IsDiagGate.controlledGate (fun u v huv ↦ by simp [huv])
      have hD2_diag : IsDiagGate (controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm)) :=
        IsDiagGate.controlledGate (fun u v huv ↦ by simp [huv])
      ext y x
      have hDst : (D⁻¹).1 = star D.1 := rfl
      have hL : (D * M * D⁻¹).1 = D.1 * M.1 * star D.1 := by
        change D.1 * M.1 * (D⁻¹).1 = _; rw [hDst]
      have hR : (scalarGate (star α) hstar_norm *
          controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm) * M).1 =
          ((star α • (1 : Matrix _ _ ℂ)) *
            (controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm)).1) * M.1 := by
        change ((scalarGate (star α) hstar_norm).1 *
          (controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm)).1) * M.1 = _
        rw [coe_scalarGate]
      rw [hL, hR, Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single x (fun z _ hzx ↦ by
        simp only [Matrix.star_apply]
        rw [hD_diag x z (Ne.symm hzx), star_zero, mul_zero]) (by simp)]
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by
        simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
        rw [hD2_diag y z (Ne.symm hzy), mul_zero, zero_mul]) (by simp)]
      rw [Matrix.mul_apply, Finset.sum_eq_single y (fun z _ hzy ↦ by
        rw [hD_diag y z (Ne.symm hzy), zero_mul]) (by simp)]
      simp only [Matrix.star_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
        smul_eq_mul, D, controlledGate_eq_directSum, directSum_apply, ↓reduceIte,
        OneMemClass.coe_one, coe_scalarGate, Matrix.one_apply_eq, mul_one]
      cases hy : y 0 <;> cases hx : x 0
      · rw [hM_off y x (hy.trans hx.symm)]; simp
      · simp; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, star_one, mul_one, pow_two]
        linear_combination -(α * M.1 y x) * hmul
      · rw [hM_off y x (hy.trans hx.symm)]; simp
    rw [hDMD]
    have hCα2 : InCliffordLevel (max (r + 1) 3 - 1)
        (controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm)) := by
      have hpow2 : (α ^ 2) ^ (2 ^ (max (r + 1) 3 - 1)) = 1 := by
        have hle : r ≤ (max (r + 1) 3 - 1) + 1 := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        rw [← pow_mul, mul_comm 2, ← pow_succ, hd, pow_add, pow_mul, hpow, one_pow]
      exact controlledGate_scalarGate_mem_cliffordLevel (by omega) hα2_norm hpow2
    exact (hCα2.scalar_mul (star α) hstar_norm).mul_clifford (by omega) hW_cl

/-- **Main Sufficiency & Necessity Theorem for Single-Qubit Clifford Gates (Section 3,
`main.tex:274, 294`)**: for any single-qubit Clifford gate $U \in \mathcal{CH}_2(1)$, the
controlled gate ${\bf C}(U)$ lies in the Clifford hierarchy if and only if $U$ has exact order
$2^k$ for some integer $k \ge 0$ (equivalently, $U^{2^k} = 1$ for some $k \ge 0$). -/
theorem controlledGate_singleQubit_clifford_iff {U : Gate 1} (hU : InCliffordLevel 2 U) :
    InCliffordHierarchy (controlledGate U) ↔ ∃ k : ℕ, orderOf U = 2 ^ k := by
  constructor
  · exact exists_orderOf_eq_pow_two_of_controlledGate_inCliffordHierarchy
  · rintro ⟨k, hk⟩
    have hUpow : U ^ (2 ^ k) = 1 := by rw [← hk]; exact pow_orderOf_eq_one U
    rcases singleQubit_clifford_classification hU with ⟨α, hα, V, hV, rfl⟩
    have hpow_sc : ∀ m : ℕ, (scalarGate (ι := Fin 1) α hα ^ m).1 = (α ^ m) • 1 := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ, pow_succ, MulMemClass.coe_mul, ihm, coe_scalarGate, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, smul_smul]
    have hcomm : Commute (scalarGate (ι := Fin 1) α hα) V := by
      ext y x; simp [MulMemClass.coe_mul]
    -- Rule out V ∈ S_O via projective order 3
    rcases hV with ((hP | hH) | hO) | h4
    · -- V ∈ {1, X, Y, Z}: V^2 = 1 and C(V) ∈ CH_2 ⊆ CH_3
      have hV2 : V ^ 2 = 1 := by
        rcases hP with rfl | rfl | rfl | rfl
        · simp
        · rw [pow_two]; simpa using pauliAxis_mul_self 0
        · rw [pow_two]; simpa using pauliAxis_mul_self 1
        · rw [pow_two]; simpa using pauliAxis_mul_self 2
      have hCV3 : InCliffordLevel 3 (controlledGate V) := by
        rcases hP with rfl | rfl | rfl | rfl
        · rw [controlledGate_one]
          exact (show InCliffordLevel 1 (1 : Gate 2) from isPauliGate_one).mono (by omega)
        · rw [pauliX1_eq_pauliStringGate]
          exact (controlledGate_pauliString_mem_cliffordLevel_two _ _).mono (by omega)
        · have hY : pauliY1 = scalarGate Complex.I (by simp) *
              pauliStringGate (fun _ ↦ true) (fun _ ↦ true) := pauliY1_eq_scalar_mul
          rw [hY]
          have hC_XZ : InCliffordLevel 3
              (controlledGate (pauliStringGate (fun _ : Fin 1 ↦ true) (fun _ ↦ true))) :=
            (controlledGate_pauliString_mem_cliffordLevel_two _ _).mono (by omega)
          have hI4 : (Complex.I : ℂ) ^ (2 ^ 2) = 1 := Complex.I_pow_four
          exact controlledGate_scalar_mul_cliffordLevel_three (r := 2) (by omega) hC_XZ
            (by simp) hI4
        · rw [pauliZ1_eq_pauliStringGate]
          exact (controlledGate_pauliString_mem_cliffordLevel_two _ _).mono (by omega)
      let r := max k 1
      have hα_pow : α ^ (2 ^ r) = 1 := by
        have hr1 : 1 ≤ r := le_max_right k 1
        have hrk : k ≤ r := le_max_left k 1
        have hV_pow : V ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr1
          rw [hd, pow_add, pow_mul, pow_one, hV2, one_pow]
        have hU_pow : (scalarGate α hα * V) ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrk
          rw [hd, pow_add, pow_mul, hUpow, one_pow]
        rw [hcomm.mul_pow, hV_pow, mul_one] at hU_pow
        have h00 := congrFun (congrFun (congrArg Subtype.val hU_pow) 0) 0
        rw [hpow_sc] at h00
        simpa using h00
      exact ⟨max (r + 1) 3, controlledGate_scalar_mul_cliffordLevel_three (le_max_right k 1)
        hCV3 hα hα_pow⟩
    · -- V ∈ S_H: V^2 = 1 and C(V) ∈ CH_3
      have hVH := hadamardLikeSet_multiControlled_climb hH
      have hV2 : V ^ 2 = 1 := by rw [← hVH.2.1]; exact pow_orderOf_eq_one V
      have hmc1 : multiControlledGate 1 V = controlledGate V := by
        ext y x
        rw [multiControlledGate_apply, controlledGate_eq_directSum, directSum_apply]
        have h0 : (∀ i : Fin 1, y i.castSucc = x i.castSucc) ↔ y 0 = x 0 :=
          ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
        have h1 : (∀ i : Fin 1, x i.castSucc = true) ↔ x 0 = true :=
          ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
        have htail_eq : ∀ z : Fin 2 → Bool, (fun _ : Fin 1 ↦ z (Fin.last 1)) = Fin.tail z := by
          intro z; ext i; fin_cases i; rfl
        have hiff_tail : (y (Fin.last 1) = x (Fin.last 1)) ↔ Fin.tail y = Fin.tail x := by
          constructor
          · intro h; ext i; fin_cases i; exact h
          · intro h; exact congrFun h 0
        simp only [h0, h1, htail_eq, OneMemClass.coe_one, Matrix.one_apply, hiff_tail]
      have hCV3 : InCliffordLevel 3 (controlledGate V) := by
        rw [← hmc1]; exact (hVH.2.2 1).1
      let r := max k 1
      have hα_pow : α ^ (2 ^ r) = 1 := by
        have hr1 : 1 ≤ r := le_max_right k 1
        have hrk : k ≤ r := le_max_left k 1
        have hV_pow : V ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr1
          rw [hd, pow_add, pow_mul, pow_one, hV2, one_pow]
        have hU_pow : (scalarGate α hα * V) ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrk
          rw [hd, pow_add, pow_mul, hUpow, one_pow]
        rw [hcomm.mul_pow, hV_pow, mul_one] at hU_pow
        have h00 := congrFun (congrFun (congrArg Subtype.val hU_pow) 0) 0
        rw [hpow_sc] at h00
        simpa using h00
      exact ⟨max (r + 1) 3, controlledGate_scalar_mul_cliffordLevel_three (le_max_right k 1)
        hCV3 hα hα_pow⟩
    · -- V ∈ S_O: impossible since projOrder V = 3 does not divide 2^k
      exfalso
      have hq : (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) ^ (2 ^ k) = 1 := by
        have hqeq : (QuotientGroup.mk (scalarGate α hα * V) : Gate 1 ⧸ scalarSubgroup (Fin 1)) =
            QuotientGroup.mk V := by
          rw [QuotientGroup.mk_mul,
            (QuotientGroup.eq_one_iff (scalarGate α hα)).mpr
              (mem_scalarSubgroup_iff.mpr ⟨α, hα, coe_scalarGate _ _⟩), one_mul]
        rw [← hqeq, ← QuotientGroup.mk_pow, hUpow, QuotientGroup.mk_one]
      have hdvd : orderOf (QuotientGroup.mk V : Gate 1 ⧸ scalarSubgroup (Fin 1)) ∣ 2 ^ k :=
        orderOf_dvd_of_pow_eq_one hq
      rw [(oddOrderSet_projOrder_eq_three hO).2] at hdvd
      have h3not : ¬ (3 ∣ 2 ^ k) := by
        intro h3
        have h2 : 3 ∣ 2 := (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3)) h3
        omega
      exact h3not hdvd
    · -- V ∈ S_4±: V^8 = 1 and C(V) ∈ CH_3
      have hV4 := fullOrderFourSet_controlled_mem_cliffordLevel_three h4
      have hV8 : V ^ 8 = 1 := by rw [← hV4.2.2.1]; exact pow_orderOf_eq_one V
      have hCV3 : InCliffordLevel 3 (controlledGate V) := hV4.2.2.2.1
      let r := max k 3
      have hα_pow : α ^ (2 ^ r) = 1 := by
        have hr3 : 3 ≤ r := le_max_right k 3
        have hrk : k ≤ r := le_max_left k 3
        have hV_pow : V ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr3
          rw [hd, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by norm_num, hV8, one_pow]
        have hU_pow : (scalarGate α hα * V) ^ (2 ^ r) = 1 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrk
          rw [hd, pow_add, pow_mul, hUpow, one_pow]
        rw [hcomm.mul_pow, hV_pow, mul_one] at hU_pow
        have h00 := congrFun (congrFun (congrArg Subtype.val hU_pow) 0) 0
        rw [hpow_sc] at h00
        simpa using h00
      exact ⟨max (r + 1) 3, controlledGate_scalar_mul_cliffordLevel_three
        (le_trans (by omega : 1 ≤ 3) (le_max_right k 3)) hCV3 hα hα_pow⟩

/-! ### Joint Non-Vacuity Witnesses -/

/-- Joint non-degenerate witnesses inhabiting the hypotheses of the main qubit and qudit theorems
on concrete gates (`Gate.hadamard`, `pauliExpPiDiv4 2`, `pauliExpPiDiv4 0 * pauliExpPiDiv4 2`,
and a qutrit `d = 3` block-diagonal Pauli gate). -/
theorem nonvacuity_witnesses :
    (InCliffordHierarchy (controlledGate Gate.hadamard) ∧
      ¬ InCliffordLevel 2 (controlledGate Gate.hadamard) ∧
      InCliffordHierarchy Gate.hadamard) ∧
    (InCliffordHierarchy (controlledGate (pauliExpPiDiv4 2)) ∧
      orderOf (pauliExpPiDiv4 2) = 8) ∧
    (InCliffordLevel 2 (pauliExpPiDiv4 0 * pauliExpPiDiv4 2) ∧
      ¬ InCliffordHierarchy (controlledGate (pauliExpPiDiv4 0 * pauliExpPiDiv4 2))) ∧
    (QuditInCliffordHierarchy (d := 3) (n := 2)
      (quditControlledGate (d := 3) (n := 1) (1 : QuditGate 3 1))) := by
  have hH := hadamardLikeSet_multiControlled_climb ⟨2, 1, by decide,
    by simpa [pauliAxis_two] using pauliZ1_mul_pauliExpPiDiv4_Y.symm⟩
  have hmcH : multiControlledGate 1 Gate.hadamard = controlledGate Gate.hadamard := by
    ext y x
    rw [multiControlledGate_apply, controlledGate_eq_directSum, directSum_apply]
    have h0 : (∀ i : Fin 1, y i.castSucc = x i.castSucc) ↔ y 0 = x 0 :=
      ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    have h1 : (∀ i : Fin 1, x i.castSucc = true) ↔ x 0 = true :=
      ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
    have htail_eq : ∀ z : Fin 2 → Bool, (fun _ : Fin 1 ↦ z (Fin.last 1)) = Fin.tail z := by
      intro z; ext i; fin_cases i; rfl
    have hiff_tail : (y (Fin.last 1) = x (Fin.last 1)) ↔ Fin.tail y = Fin.tail x := by
      constructor
      · intro h; ext i; fin_cases i; exact h
      · intro h; exact congrFun h 0
    simp only [h0, h1, htail_eq, OneMemClass.coe_one, Matrix.one_apply, hiff_tail]
  have hS := fullOrderFourSet_controlled_mem_cliffordLevel_three ⟨2, Or.inl rfl⟩
  have hO_mem : pauliExpPiDiv4 0 * pauliExpPiDiv4 2 ∈ oddOrderSet :=
    ⟨1, Or.inl rfl, 0, 2, by decide, by simp⟩
  have hO1 := oddOrderSet_projOrder_eq_three hO_mem
  have hO2 := oddOrderSet_controlled_not_inCliffordHierarchy hO_mem
  have hQ : QuditInCliffordLevel (d := 3) 1
      (quditControlledGate (d := 3) (n := 1) (1 : QuditGate 3 1)) := by
    rw [quditControlledGate_eq_blockDiag, quditBlockDiag_mem_cliffordLevel_one_iff]
    refine ⟨⟨1, 0, 0, by norm_num, ?_⟩, 0, fun j ↦ ?_⟩
    · ext y x
      have h01 : (0 : ZMod 3) ≠ 1 := by decide
      simp [h01, Matrix.one_apply, quditPauliString_apply, eq_comm]
    · have h01 : (0 : ZMod 3) ≠ 1 := by decide
      by_cases hj : j = 1 <;> simp [hj, h01]
  have hH1 := hH.2.2 1
  rw [hmcH] at hH1
  exact ⟨⟨⟨3, hH1.1⟩, hH1.2, ⟨2, hH.1⟩⟩,
    ⟨⟨3, hS.2.2.2.1⟩, hS.2.2.1⟩,
    ⟨hO1.1, hO2⟩,
    ⟨1, hQ⟩⟩

end SingleQubitSufficiency

end Papers.arxiv_2410_04711
