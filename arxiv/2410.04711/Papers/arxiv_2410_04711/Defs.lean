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

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Controlled Gates in the Clifford Hierarchy

This module defines the multi-qubit Pauli group (under both $U(1)$ and $\{\pm 1, \pm i\}$ phase
conventions), the recursive Clifford hierarchy $\mathcal{CH}_k$, Clifford and qubit-reindexing
invariance, and the iterated Pauli conjugation map $\mathcal{F}_U[\vec{P}]$ for `arXiv:2410.04711`
(*Controlled Gates in the Clifford Hierarchy*, Jonas T. Anderson and Matthew Weippert).

## Main definitions

* `Papers.arxiv_2410_04711.pauliStringGate`: the multi-qubit Pauli string $X^a Z^b$ as an element
  of `Matrix.unitaryGroup (ι → Bool) ℂ`, built directly on `Cslib.Quantum.pauliString`.
* `Papers.arxiv_2410_04711.IsPauliGate`, `Papers.arxiv_2410_04711.IsFinitePhasePauliGate`:
  membership in $\mathcal{CH}_1$ with $U(1)$ phases or $\{\pm 1, \pm i\}$ phases.
* `Papers.arxiv_2410_04711.InCliffordLevel`, `Papers.arxiv_2410_04711.InCliffordHierarchy`:
  the recursive $k$-th level $\mathcal{CH}_k$ and union $\mathcal{CH}$.
* `Papers.arxiv_2410_04711.scalarSubgroup`: the normal subgroup of scalar unitary gates
  $\{\alpha I \mid \|\alpha\| = 1\}$, enabling projective order in $U(2^n)/U(1)$.
* `Papers.arxiv_2410_04711.iterConj`: iterated conjugation $\mathcal{F}_U[\vec{P}]$ (Section 2,
  Definition 2.1.1).

## Main results

* `Papers.arxiv_2410_04711.inCliffordLevel_iff_inFinitePhaseCliffordLevel`: for all $k \ge 2$,
  $\mathcal{CH}_k$ is identical under $U(1)$ and $\{\pm 1, \pm i\}$ Pauli phase conventions.
* `Papers.arxiv_2410_04711.InCliffordLevel.mono`, `InCliffordLevel.conj_clifford`,
  `InCliffordLevel.mul_clifford`, `InCliffordLevel.clifford_mul`: monotonicity and Clifford
  invariance of the Clifford hierarchy.
* `Papers.arxiv_2410_04711.inCliffordLevel_iff_forall_iterConj`,
  `Papers.arxiv_2410_04711.exists_iterConj_not_inCliffordHierarchy`: equivalence with the
  recursive Pauli-tuple characterization (Definition 2.1.1).
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

/-- The central normal subgroup of scalar unitary gates `{α • 1 | ‖α‖ = 1}`. -/
def scalarSubgroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (Matrix.unitaryGroup (ι → Bool) ℂ) where
  carrier := {U | ∃ α : ℂ, ‖α‖ = 1 ∧ (U : Matrix (ι → Bool) (ι → Bool) ℂ) = α • 1}
  one_mem' := ⟨1, by norm_num, by simp⟩
  mul_mem' := by
    rintro U V ⟨α, hα, hU⟩ ⟨β, hβ, hV⟩
    refine ⟨α * β, by rw [norm_mul, hα, hβ, one_mul], ?_⟩
    simp [hU, hV, smul_smul, mul_comm]
  inv_mem' := by
    rintro U ⟨α, hα, hU⟩
    refine ⟨star α, by rw [norm_star, hα], ?_⟩
    change star (U : Matrix (ι → Bool) (ι → Bool) ℂ) = star α • 1
    rw [hU, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one]

section PauliAndHierarchy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Scalar unitaries and projective quotient -/

/-- A scalar unitary gate `α • 1` for a complex unit `‖α‖ = 1`. -/
noncomputable def scalarGate (α : ℂ) (hα : ‖α‖ = 1) : Matrix.unitaryGroup (ι → Bool) ℂ :=
  ⟨α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hmul : star α * α = 1 := by
      have hnorm : (‖α‖ : ℂ) ^ 2 = 1 := by rw [hα]; norm_num
      rw [RCLike.star_def, Complex.conj_mul']
      exact hnorm
    ext y x
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hmul, one_smul]⟩

@[simp]
theorem coe_scalarGate (α : ℂ) (hα : ‖α‖ = 1) :
    (scalarGate (ι := ι) α hα : Matrix (ι → Bool) (ι → Bool) ℂ) = α • 1 := by rfl

/-- The negation `-U` of a unitary gate `U`, as a unitary gate. -/
noncomputable def negGate (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    Matrix.unitaryGroup (ι → Bool) ℂ :=
  scalarGate (-1) (by norm_num) * U

/-- Characterization of `negGate U` as `scalarGate (-1) _ * U`. -/
theorem negGate_eq_scalar_mul (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    negGate U = scalarGate (-1) (by norm_num) * U := by rfl

@[simp]
theorem coe_negGate (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    (negGate U : Matrix (ι → Bool) (ι → Bool) ℂ) = -(U : Matrix (ι → Bool) (ι → Bool) ℂ) := by
  simp [negGate]

/-- Every scalar unitary commutes with every unitary gate, so `scalarSubgroup ι` is normal. -/
instance instNormalScalarSubgroup : (scalarSubgroup ι).Normal where
  conj_mem U hU g := by
    rcases hU with ⟨α, hα, hU⟩
    refine ⟨α, hα, ?_⟩
    have hg : g.1 * star g.1 = 1 := Matrix.mem_unitaryGroup_iff.mp g.2
    change g.1 * U.1 * star g.1 = α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)
    rw [hU, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hg]

theorem mem_scalarSubgroup_iff {U : Matrix.unitaryGroup (ι → Bool) ℂ} :
    U ∈ scalarSubgroup ι ↔ ∃ α : ℂ, ‖α‖ = 1 ∧ (U : Matrix (ι → Bool) (ι → Bool) ℂ) = α • 1 :=
  Iff.rfl

/-! ### Multi-qubit Pauli strings and Pauli group -/

/-- The multi-qubit Pauli string `X^a Z^b` bundled as a unitary gate. -/
noncomputable def pauliStringGate (a b : ι → Bool) : Matrix.unitaryGroup (ι → Bool) ℂ :=
  ⟨pauliString a b, pauliString_mem_unitaryGroup a b⟩

@[simp]
theorem coe_pauliStringGate (a b : ι → Bool) :
    (pauliStringGate a b : Matrix (ι → Bool) (ι → Bool) ℂ) = pauliString a b := by rfl

/-- Product of two Pauli strings `X^a Z^b` and `X^{a'} Z^{b'}` up to sign `(-1)^{b · a'}`. -/
theorem pauliString_mul (a b a' b' : ι → Bool) :
    pauliString a b * pauliString a' b' =
      (signVal (a' ⬝ᵥ b) : ℂ) • pauliString (a + a') (b + b') := by
  simp only [pauliString]
  calc pauliXPow a * pauliZPow b * (pauliXPow a' * pauliZPow b')
      = pauliXPow a * (pauliZPow b * pauliXPow a') * pauliZPow b' := by
          simp only [Matrix.mul_assoc]
    _ = pauliXPow a * ((signVal (a' ⬝ᵥ b) : ℂ) • (pauliXPow a' * pauliZPow b)) * pauliZPow b' := by
          rw [pauliZPow_mul_pauliXPow]
    _ = (signVal (a' ⬝ᵥ b) : ℂ) •
          ((pauliXPow a * pauliXPow a') * (pauliZPow b * pauliZPow b')) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (signVal (a' ⬝ᵥ b) : ℂ) • (pauliXPow (a + a') * pauliZPow (b + b')) := by
          rw [pauliXPow_mul, pauliZPow_mul]

/-- Adjoint (conjugate transpose) of a Pauli string `X^a Z^b`. -/
theorem conjTranspose_pauliString (a b : ι → Bool) :
    (pauliString a b)ᴴ = (signVal (a ⬝ᵥ b) : ℂ) • pauliString a b := by
  rw [pauliString, conjTranspose_mul, (pauliZPow_isHermitian b).eq,
    (pauliXPow_isHermitian a).eq, pauliZPow_mul_pauliXPow]

omit [Fintype ι] [DecidableEq ι] in
private lemma bitString_add_self (a : ι → Bool) : a + a = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply]; cases a i <;> decide

/-- Square of a Pauli string `X^a Z^b` is `(-1)^{a · b} • 1`. -/
theorem pauliString_mul_self (a b : ι → Bool) :
    pauliString a b * pauliString a b = (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix _ _ ℂ) := by
  rw [pauliString_mul, bitString_add_self, bitString_add_self, pauliString, pauliXPow_zero,
    pauliZPow_zero, Matrix.mul_one]

/-- Conjugation of `X^c Z^d` by `X^a Z^b` is `± X^c Z^d`. -/
theorem pauliString_conj (a b c d : ι → Bool) :
    pauliString a b * pauliString c d * (pauliString a b)ᴴ =
      ((signVal (c ⬝ᵥ b) * signVal (a ⬝ᵥ d) : ℝ) : ℂ) • pauliString c d := by
  rw [conjTranspose_pauliString, Matrix.mul_smul, pauliString_mul, Matrix.smul_mul,
    pauliString_mul, smul_smul, smul_smul]
  have hadd1 : a + c + a = c := by
    ext i; simp only [Pi.add_apply]; cases a i <;> cases c i <;> decide
  have hadd2 : b + d + b = d := by
    ext i; simp only [Pi.add_apply]; cases b i <;> cases d i <;> decide
  rw [hadd1, hadd2]
  congr 1
  have hdot : a ⬝ᵥ (b + d) = ((a ⬝ᵥ b) ^^ (a ⬝ᵥ d)) := by
    rw [dotProduct_add]; rfl
  rw [hdot]
  push_cast [signVal_xor]
  have hsq : (signVal (a ⬝ᵥ b) : ℂ) * signVal (a ⬝ᵥ b) = 1 := by
    exact_mod_cast signVal_mul_self (a ⬝ᵥ b)
  linear_combination (signVal (c ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ d) : ℂ) * hsq

/-- Trace of a Pauli string `X^a Z^b`: `2 ^ |ι|` when `a = 0 ∧ b = 0`, and `0` otherwise. -/
theorem trace_pauliString (a b : ι → Bool) :
    (pauliString a b).trace = if a = 0 ∧ b = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliString_apply]
  by_cases ha : a = 0
  · subst ha
    simp only [add_zero, ↓reduceIte, true_and]
    have hsum := sum_signVal_dotProduct_mul_signVal_dotProduct (0 : ι → Bool) b
    have hsum' : ∑ z : ι → Bool, (signVal (b ⬝ᵥ z) : ℂ) =
        if b = 0 then (2 ^ Fintype.card ι : ℂ) else 0 := by
      have h1 : (∑ z : ι → Bool, (signVal (b ⬝ᵥ z) : ℂ)) =
          ((∑ z : ι → Bool, signVal (0 ⬝ᵥ z) * signVal (b ⬝ᵥ z) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        have h0 : (0 : ι → Bool) ⬝ᵥ z = false := by
          rw [zero_dotProduct]; rfl
        rw [h0, signVal_false, Complex.ofReal_one, one_mul]
      rw [h1, hsum]
      by_cases hb : b = 0
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    exact hsum'
  · have hne : ∀ z : ι → Bool, z ≠ z + a := by
      intro z hz
      have : a = 0 := by
        ext i
        have hi := congrFun hz i
        simp only [Pi.add_apply] at hi
        cases z i <;> cases a i <;> simp_all
      exact ha this
    simp [ha, hne]

/-- Orthogonality of Pauli strings under the Hilbert-Schmidt trace inner product. -/
theorem trace_pauliString_mul_pauliString (a b c d : ι → Bool) :
    (pauliString a b * pauliString c d).trace =
      if a = c ∧ b = d then (signVal (a ⬝ᵥ b) : ℂ) * (2 ^ Fintype.card ι : ℂ) else 0 := by
  rw [pauliString_mul, Matrix.trace_smul, trace_pauliString]
  have hiff : (a + c = 0 ∧ b + d = 0) ↔ (a = c ∧ b = d) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · ext i; have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        cases ha : a i <;> cases hc : c i <;> simp only [ha, hc] at hi <;>
          first | rfl | exact absurd hi (by decide)
      · ext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        cases hb : b i <;> cases hd : d i <;> simp only [hb, hd] at hi <;>
          first | rfl | exact absurd hi (by decide)
    · rintro ⟨rfl, rfl⟩
      exact ⟨bitString_add_self a, bitString_add_self b⟩
  by_cases h : a = c ∧ b = d
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : ¬ (a + c = 0 ∧ b + d = 0) := mt hiff.mp h
    simp [h, h']

/-- A unitary gate belongs to the $U(1)$-phase Pauli group $\mathcal{CH}_1$ if it equals
`α • pauliString a b` for some `‖α‖ = 1` and `a, b : ι → Bool`. -/
@[expose] def IsPauliGate (U : Matrix.unitaryGroup (ι → Bool) ℂ) : Prop :=
  ∃ (α : ℂ) (a b : ι → Bool), ‖α‖ = 1 ∧ (U : Matrix (ι → Bool) (ι → Bool) ℂ) = α • pauliString a b

/-- A unitary gate belongs to the $\{\pm 1, \pm i\}$-phase Pauli group if it equals
`I ^ r.val • pauliString a b` for some `r : ZMod 4` and `a, b : ι → Bool`. -/
@[expose] def IsFinitePhasePauliGate (U : Matrix.unitaryGroup (ι → Bool) ℂ) : Prop :=
  ∃ (r : ZMod 4) (a b : ι → Bool),
    (U : Matrix (ι → Bool) (ι → Bool) ℂ) = (Complex.I ^ r.val) • pauliString a b

theorem isPauliGate_pauliStringGate (a b : ι → Bool) :
    IsPauliGate (pauliStringGate a b) :=
  ⟨1, a, b, by norm_num, by simp⟩

theorem isFinitePhasePauliGate_pauliStringGate (a b : ι → Bool) :
    IsFinitePhasePauliGate (pauliStringGate a b) :=
  ⟨0, a, b, by simp⟩

theorem IsFinitePhasePauliGate.isPauliGate {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (h : IsFinitePhasePauliGate U) : IsPauliGate U := by
  rcases h with ⟨r, a, b, hU⟩
  exact ⟨Complex.I ^ r.val, a, b, by simp, hU⟩

theorem isPauliGate_one : IsPauliGate (1 : Matrix.unitaryGroup (ι → Bool) ℂ) :=
  ⟨1, 0, 0, by norm_num, by simp [pauliString, pauliXPow_zero, pauliZPow_zero]⟩

theorem isFinitePhasePauliGate_one :
    IsFinitePhasePauliGate (1 : Matrix.unitaryGroup (ι → Bool) ℂ) :=
  ⟨0, 0, 0, by simp [pauliString, pauliXPow_zero, pauliZPow_zero]⟩

theorem isPauliGate_scalarGate (α : ℂ) (hα : ‖α‖ = 1) :
    IsPauliGate (scalarGate (ι := ι) α hα) :=
  ⟨α, 0, 0, hα, by simp [pauliString, pauliXPow_zero, pauliZPow_zero]⟩

theorem IsPauliGate.mul {P Q : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsPauliGate P) (hQ : IsPauliGate Q) : IsPauliGate (P * Q) := by
  rcases hP with ⟨α, a, b, hα, hP⟩
  rcases hQ with ⟨β, c, d, hβ, hQ⟩
  refine ⟨α * β * (signVal (c ⬝ᵥ b) : ℂ), a + c, b + d, ?_, ?_⟩
  · rw [norm_mul, norm_mul, hα, hβ, Complex.norm_real, Real.norm_eq_abs, abs_signVal]; norm_num
  · change P.1 * Q.1 = _
    rw [hP, hQ, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul, smul_smul, smul_smul]

private lemma I_pow_mod_four (m : ℕ) : (Complex.I : ℂ) ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma I_pow_zmod_four_add (r s : ZMod 4) :
    (Complex.I : ℂ) ^ (r + s).val = Complex.I ^ r.val * Complex.I ^ s.val := by
  rw [← pow_add, I_pow_mod_four (r + s).val, I_pow_mod_four (r.val + s.val)]
  congr 1; revert r s; decide

private lemma signVal_eq_I_pow (b : Bool) :
    (signVal b : ℂ) = Complex.I ^ (if b then (2 : ZMod 4) else 0).val := by
  cases b
  · simp [signVal_false]
  · have h2 : (2 : ZMod 4).val = 2 := by decide
    simp [signVal_true, h2]

theorem IsFinitePhasePauliGate.mul {P Q : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsFinitePhasePauliGate P) (hQ : IsFinitePhasePauliGate Q) :
    IsFinitePhasePauliGate (P * Q) := by
  rcases hP with ⟨r, a, b, hP⟩
  rcases hQ with ⟨s, c, d, hQ⟩
  let t : ZMod 4 := if c ⬝ᵥ b then 2 else 0
  refine ⟨r + s + t, a + c, b + d, ?_⟩
  change P.1 * Q.1 = _
  rw [hP, hQ, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul, smul_smul, smul_smul,
    I_pow_zmod_four_add, I_pow_zmod_four_add, ← signVal_eq_I_pow (c ⬝ᵥ b)]

theorem IsPauliGate.inv {P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsPauliGate P) : IsPauliGate P⁻¹ := by
  rcases hP with ⟨α, a, b, hα, hP⟩
  refine ⟨star α * (signVal (a ⬝ᵥ b) : ℂ), a, b, ?_, ?_⟩
  · rw [norm_mul, norm_star, hα, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul]
  · change star P.1 = _
    rw [hP, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_pauliString, smul_smul]

theorem IsFinitePhasePauliGate.inv {P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsFinitePhasePauliGate P) : IsFinitePhasePauliGate P⁻¹ := by
  rcases hP with ⟨r, a, b, hP⟩
  let t : ZMod 4 := if a ⬝ᵥ b then 2 else 0
  refine ⟨-r + t, a, b, ?_⟩
  change star P.1 = _
  rw [hP, Matrix.star_eq_conjTranspose, conjTranspose_smul, conjTranspose_pauliString, smul_smul,
    I_pow_zmod_four_add, ← signVal_eq_I_pow (a ⬝ᵥ b)]
  congr 1
  have hstar : star ((Complex.I : ℂ) ^ r.val) = Complex.I ^ (-r).val := by
    have hmul : (Complex.I : ℂ) ^ (-r).val * Complex.I ^ r.val = 1 := by
      rw [← I_pow_zmod_four_add, neg_add_cancel]; simp
    have hstar_mul : star ((Complex.I : ℂ) ^ r.val) * Complex.I ^ r.val = 1 := by
      rw [star_pow, ← mul_pow]; simp
    have hne : (Complex.I : ℂ) ^ r.val ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    exact mul_right_cancel₀ hne (hstar_mul.trans hmul.symm)
  rw [hstar]

theorem IsPauliGate.neg {P : Matrix.unitaryGroup (ι → Bool) ℂ} (hP : IsPauliGate P) :
    IsPauliGate (negGate P) :=
  (isPauliGate_scalarGate (-1) (by norm_num)).mul hP

theorem IsFinitePhasePauliGate.neg {P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsFinitePhasePauliGate P) : IsFinitePhasePauliGate (negGate P) := by
  have hneg : IsFinitePhasePauliGate (scalarGate (ι := ι) (-1) (by norm_num)) := by
    refine ⟨2, 0, 0, ?_⟩
    have h2 : (2 : ZMod 4).val = 2 := by decide
    simp [h2, pauliString, pauliXPow_zero, pauliZPow_zero]
  exact hneg.mul hP

/-- Conjugation by a unitary scales identically when changing the conjugated gate by a phase. -/
theorem conj_scalarGate_mul (U P : Matrix.unitaryGroup (ι → Bool) ℂ) (α : ℂ) (hα : ‖α‖ = 1) :
    U * (scalarGate α hα * P) * U⁻¹ = scalarGate α hα * (U * P * U⁻¹) := by
  ext y x
  change (U.1 * ((α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) * P.1) * star U.1) y x =
    ((α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) * (U.1 * P.1 * star U.1)) y x
  simp

/-- Left multiplication by a global phase does not change conjugation `U * P * U⁻¹`. -/
theorem scalarGate_mul_conj (U P : Matrix.unitaryGroup (ι → Bool) ℂ) (α : ℂ) (hα : ‖α‖ = 1) :
    (scalarGate α hα * U) * P * (scalarGate α hα * U)⁻¹ = U * P * U⁻¹ := by
  have hnorm : star α * α = 1 := by
    have h1 : (‖α‖ : ℂ) ^ 2 = 1 := by rw [hα]; norm_num
    rw [RCLike.star_def, Complex.conj_mul']
    exact h1
  ext y x
  change (((α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) * U.1) * P.1 *
    star ((α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) * U.1)) y x =
    (U.1 * P.1 * star U.1) y x
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, hnorm, one_smul]

/-! ### The Clifford Hierarchy -/

/-- The `k`-th level $\mathcal{CH}_k$ of the multi-qubit Clifford hierarchy.
Level `0` is empty, level `1` is the $U(1)$-phase Pauli group $\mathcal{P}_n$, and for `k ≥ 1`,
`U ∈ CH_{k + 1}` iff `U * P * U⁻¹ ∈ CH_k` for every Pauli gate `P`. -/
@[expose] def InCliffordLevel : ℕ → Matrix.unitaryGroup (ι → Bool) ℂ → Prop
  | 0, _ => False
  | 1, U => IsPauliGate U
  | k + 2, U => ∀ P : Matrix.unitaryGroup (ι → Bool) ℂ,
      IsPauliGate P → InCliffordLevel (k + 1) (U * P * U⁻¹)

/-- Membership in the Clifford hierarchy $\mathcal{CH} = \bigcup_{k \ge 1} \mathcal{CH}_k$. -/
@[expose] def InCliffordHierarchy (U : Matrix.unitaryGroup (ι → Bool) ℂ) : Prop :=
  ∃ k : ℕ, InCliffordLevel k U

/-- The `k`-th level of the Clifford hierarchy defined using $\{\pm 1, \pm i\}$-phase Paulis. -/
@[expose] def InFinitePhaseCliffordLevel : ℕ → Matrix.unitaryGroup (ι → Bool) ℂ → Prop
  | 0, _ => False
  | 1, U => IsFinitePhasePauliGate U
  | k + 2, U => ∀ P : Matrix.unitaryGroup (ι → Bool) ℂ,
      IsFinitePhasePauliGate P → InFinitePhaseCliffordLevel (k + 1) (U * P * U⁻¹)

/-- Membership in the Clifford hierarchy defined using $\{\pm 1, \pm i\}$-phase Paulis. -/
@[expose] def InFinitePhaseCliffordHierarchy (U : Matrix.unitaryGroup (ι → Bool) ℂ) : Prop :=
  ∃ k : ℕ, InFinitePhaseCliffordLevel k U

@[simp]
theorem inCliffordLevel_zero (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel 0 U ↔ False := Iff.rfl

@[simp]
theorem inCliffordLevel_one (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel 1 U ↔ IsPauliGate U := Iff.rfl

theorem inCliffordLevel_succ_iff {k : ℕ} (hk : 1 ≤ k) (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel (k + 1) U ↔
      ∀ P : Matrix.unitaryGroup (ι → Bool) ℂ, IsPauliGate P → InCliffordLevel k (U * P * U⁻¹) := by
  cases k with
  | zero => omega
  | succ m => rfl

theorem InCliffordLevel.pos {k : ℕ} {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (h : InCliffordLevel k U) : 1 ≤ k := by
  cases k with
  | zero => exact h.elim
  | succ _ => omega

/-- Global $U(1)$ phase multiplication preserves every level of the Clifford hierarchy. -/
theorem InCliffordLevel.scalar_mul {k : ℕ} {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (h : InCliffordLevel k U) (α : ℂ) (hα : ‖α‖ = 1) :
    InCliffordLevel k (scalarGate α hα * U) := by
  cases k with
  | zero => exact h.elim
  | succ m =>
    cases m with
    | zero => exact (isPauliGate_scalarGate α hα).mul h
    | succ r =>
      intro P hP
      rw [scalarGate_mul_conj]
      exact h P hP

/-- Global $U(1)$ phase multiplication preserves `InCliffordLevel` as an equivalence. -/
theorem inCliffordLevel_scalar_mul_iff {k : ℕ} (U : Matrix.unitaryGroup (ι → Bool) ℂ)
    (α : ℂ) (hα : ‖α‖ = 1) :
    InCliffordLevel k (scalarGate α hα * U) ↔ InCliffordLevel k U := by
  constructor
  · intro h
    have h' := h.scalar_mul (star α) (by rw [norm_star, hα])
    have hinv : scalarGate (ι := ι) (star α) (by rw [norm_star, hα]) * scalarGate α hα = 1 := by
      ext y x
      have hmul : star α * α = 1 := by
        have h1 : (‖α‖ : ℂ) ^ 2 = 1 := by rw [hα]; norm_num
        rw [RCLike.star_def, Complex.conj_mul']
        exact h1
      change ((star α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *
        (α • (1 : Matrix (ι → Bool) (ι → Bool) ℂ))) y x =
        (1 : Matrix (ι → Bool) (ι → Bool) ℂ) y x
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hmul, one_smul]
    rw [← mul_assoc, hinv, one_mul] at h'
    exact h'
  · intro h
    exact h.scalar_mul α hα

/-- Checking membership in $\mathcal{CH}_{k+1}$ (`k ≥ 1`) reduces to conjugating the $4^n$
phaseless Pauli strings `pauliStringGate a b`. -/
theorem inCliffordLevel_succ_iff_pauliString {k : ℕ} (hk : 1 ≤ k)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel (k + 1) U ↔
      ∀ a b : ι → Bool, InCliffordLevel k (U * pauliStringGate a b * U⁻¹) := by
  rw [inCliffordLevel_succ_iff hk]
  constructor
  · intro h a b
    exact h (pauliStringGate a b) (isPauliGate_pauliStringGate a b)
  · intro h P hP
    rcases hP with ⟨α, a, b, hα, hPeq⟩
    have hP' : P = scalarGate α hα * pauliStringGate a b := by
      ext y x; simp [hPeq]
    rw [hP', conj_scalarGate_mul]
    exact (h a b).scalar_mul α hα

/-- Every level of the Clifford hierarchy is monotone: $\mathcal{CH}_k \subseteq \mathcal{CH}_l$
for `k ≤ l`. -/
theorem InCliffordLevel.mono {k l : ℕ} (hkl : k ≤ l) {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordLevel k U) : InCliffordLevel l U := by
  suffices hstep : ∀ m (V : Matrix.unitaryGroup (ι → Bool) ℂ),
      InCliffordLevel m V → InCliffordLevel (m + 1) V by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    clear hkl
    induction d with
    | zero => simpa using hU
    | succ d ih => exact hstep _ _ ih
  intro m
  induction m with
  | zero => intro _ h; exact h.elim
  | succ m ih =>
    cases m with
    | zero =>
      intro V hV P hP
      exact (hV.mul hP).mul hV.inv
    | succ r =>
      intro V hV P hP
      exact ih (V * P * V⁻¹) (hV P hP)

/-- Equivalence of $U(1)$-phase and $\{\pm 1, \pm i\}$-phase Clifford hierarchies at every level
`k ≥ 2` (justifying the phase-independence remark in Section 2 of `arXiv:2410.04711`). -/
theorem inCliffordLevel_iff_inFinitePhaseCliffordLevel {k : ℕ} (hk : 2 ≤ k)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel k U ↔ InFinitePhaseCliffordLevel k U := by
  have hfin_smul : ∀ m ≥ 2, ∀ (V : Matrix.unitaryGroup (ι → Bool) ℂ) (α : ℂ) (hα : ‖α‖ = 1),
      InFinitePhaseCliffordLevel m V → InFinitePhaseCliffordLevel m (scalarGate α hα * V) := by
    intro m hm V α hα hV
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    intro P hP
    rw [scalarGate_mul_conj]
    exact hV P hP
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d generalizing U with
  | zero =>
    constructor
    · intro hU P hP
      rcases hP with ⟨r, a, b, hPeq⟩
      have hconj := hU (pauliStringGate a b) (isPauliGate_pauliStringGate a b)
      rcases hconj with ⟨α, c, d, hα, hceq⟩
      -- Comparing squares fixes α^2 = ± 1, so α ∈ {±1, ±i}
      have hsq_lhs : (U * pauliStringGate a b * U⁻¹).1 * (U * pauliStringGate a b * U⁻¹).1 =
          (signVal (a ⬝ᵥ b) : ℂ) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
        have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
        have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
        change (U.1 * pauliString a b * star U.1) * (U.1 * pauliString a b * star U.1) = _
        calc (U.1 * pauliString a b * star U.1) * (U.1 * pauliString a b * star U.1)
            = U.1 * pauliString a b * (star U.1 * U.1) * pauliString a b * star U.1 := by
                simp only [Matrix.mul_assoc]
          _ = U.1 * (pauliString a b * pauliString a b) * star U.1 := by
                rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (signVal (a ⬝ᵥ b) : ℂ) • (U.1 * star U.1) := by
                rw [pauliString_mul_self, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
          _ = (signVal (a ⬝ᵥ b) : ℂ) • 1 := by rw [hU1]
      have hsq_rhs : (U * pauliStringGate a b * U⁻¹).1 * (U * pauliStringGate a b * U⁻¹).1 =
          (α ^ 2 * (signVal (c ⬝ᵥ d) : ℂ)) • (1 : Matrix (ι → Bool) (ι → Bool) ℂ) := by
        rw [hceq, Matrix.smul_mul, Matrix.mul_smul, pauliString_mul_self, smul_smul, smul_smul]
        congr 1; ring
      have heq_entry := congrFun (congrFun (hsq_lhs.symm.trans hsq_rhs) 0) 0
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at heq_entry
      have hαsq : α ^ 2 = 1 ∨ α ^ 2 = -1 := by
        have hsign : (signVal (c ⬝ᵥ d) : ℂ) * (signVal (c ⬝ᵥ d) : ℂ) = 1 := by
          exact_mod_cast signVal_mul_self (c ⬝ᵥ d)
        have hα2 : α ^ 2 = (signVal (a ⬝ᵥ b) : ℂ) * (signVal (c ⬝ᵥ d) : ℂ) := by
          linear_combination -heq_entry * (signVal (c ⬝ᵥ d) : ℂ) - α ^ 2 * hsign
        cases h1 : a ⬝ᵥ b <;> cases h2 : c ⬝ᵥ d <;>
          simp [h1, h2, signVal_false, signVal_true] at hα2 <;> simp [hα2]
      have hα_pow : ∃ s : ZMod 4, α = Complex.I ^ s.val := by
        rcases hαsq with h1 | hm1
        · rcases sq_eq_one_iff.mp h1 with rfl | rfl
          · exact ⟨0, by simp⟩
          · refine ⟨2, ?_⟩
            have h2 : (2 : ZMod 4).val = 2 := by decide
            rw [h2, Complex.I_sq]
        · have hsub : (α - Complex.I) * (α + Complex.I) = 0 := by
            linear_combination hm1 - Complex.I_sq
          rcases mul_eq_zero.mp hsub with h | h
          · exact ⟨1, by have h1 : (1 : ZMod 4).val = 1 := by decide
                         simp [h1, sub_eq_zero.mp h]⟩
          · exact ⟨3, by have h3 : (3 : ZMod 4).val = 3 := by decide
                         rw [h3, pow_succ, Complex.I_sq]; linear_combination h⟩
      rcases hα_pow with ⟨s, rfl⟩
      refine ⟨r + s, c, d, ?_⟩
      have hP' : P = scalarGate (Complex.I ^ r.val) (by simp) * pauliStringGate a b := by
        ext y x; simp [hPeq]
      rw [hP', conj_scalarGate_mul]
      change (Complex.I ^ r.val • (1 : Matrix (ι → Bool) (ι → Bool) ℂ)) *
        (U * pauliStringGate a b * U⁻¹).1 = _
      rw [hceq, Matrix.smul_mul, Matrix.one_mul, smul_smul, I_pow_zmod_four_add]
    · intro hU P hP
      rcases hP with ⟨α, a, b, hα, hPeq⟩
      have hP' : P = scalarGate α hα * pauliStringGate a b := by
        ext y x; simp [hPeq]
      rw [hP', conj_scalarGate_mul]
      have hconj :=
        (hU (pauliStringGate a b) (isFinitePhasePauliGate_pauliStringGate a b)).isPauliGate
      exact (isPauliGate_scalarGate α hα).mul hconj
  | succ d ih =>
    have hfin_succ : ∀ m ≥ 1, ∀ (V : Matrix.unitaryGroup (ι → Bool) ℂ),
        InFinitePhaseCliffordLevel (m + 1) V ↔
          ∀ P : Matrix.unitaryGroup (ι → Bool) ℂ,
            IsFinitePhasePauliGate P → InFinitePhaseCliffordLevel m (V * P * V⁻¹) := by
      intro m hm V
      obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rfl
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, inCliffordLevel_succ_iff (by omega),
      hfin_succ (2 + d) (by omega)]
    constructor
    · intro hU P hP
      exact (ih (U * P * U⁻¹)).mp (hU P hP.isPauliGate)
    · intro hU P hP
      rcases hP with ⟨α, a, b, hα, hPeq⟩
      have hP' : P = scalarGate α hα * pauliStringGate a b := by
        ext y x; simp [hPeq]
      rw [hP', conj_scalarGate_mul]
      have hconj := hU (pauliStringGate a b) (isFinitePhasePauliGate_pauliStringGate a b)
      exact (ih _).mpr (hfin_smul (2 + d) (by omega) _ α hα hconj)

/-- Membership in the full Clifford hierarchy $\mathcal{CH}$ is independent of whether
$\mathcal{CH}_1$ uses $U(1)$ or $\{\pm 1, \pm i\}$ phases. -/
theorem inCliffordHierarchy_iff_inFinitePhaseCliffordHierarchy
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordHierarchy U ↔ InFinitePhaseCliffordHierarchy U := by
  constructor
  · rintro ⟨k, hk⟩
    have h2 : InCliffordLevel (max k 2) U := hk.mono (le_max_left k 2)
    exact ⟨max k 2, (inCliffordLevel_iff_inFinitePhaseCliffordLevel (le_max_right k 2) U).mp h2⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero => exact hk.elim
    | succ m =>
      cases m with
      | zero => exact ⟨1, hk.isPauliGate⟩
      | succ r =>
        exact ⟨r + 2, (inCliffordLevel_iff_inFinitePhaseCliffordLevel (by omega) U).mpr hk⟩

/-! ### Clifford group closure and invariance of $\mathcal{CH}_k$ -/

/-- $\mathcal{CH}_2$ (the Clifford group) is closed under multiplication. -/
theorem InCliffordLevel.clifford_mul_clifford {C D : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hC : InCliffordLevel 2 C) (hD : InCliffordLevel 2 D) : InCliffordLevel 2 (C * D) := by
  intro P hP
  have h1 : C * D * P * (C * D)⁻¹ = C * (D * P * D⁻¹) * C⁻¹ := by group
  rw [h1]
  exact hC _ (hD P hP)

/-- Every Pauli gate is a Clifford gate: $\mathcal{CH}_1 \subseteq \mathcal{CH}_2$. -/
theorem IsPauliGate.inCliffordLevel_two {P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsPauliGate P) : InCliffordLevel 2 P :=
  InCliffordLevel.mono (k := 1) (by omega) hP

/-- $\mathcal{CH}_2$ is closed under inversion (hence forms a group). -/
theorem InCliffordLevel.clifford_inv {C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hC : InCliffordLevel 2 C) : InCliffordLevel 2 C⁻¹ := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  -- Conjugation by C permutes the finite set of 4^n phaseless Pauli strings (up to phase)
  have hmap : ∀ p : (ι → Bool) × (ι → Bool),
      ∃ q : (ι → Bool) × (ι → Bool), ∃ α : ℂ, ‖α‖ = 1 ∧
        ((C * pauliStringGate p.1 p.2 * C⁻¹ : Matrix.unitaryGroup (ι → Bool) ℂ) :
          Matrix _ _ ℂ) = α • pauliString q.1 q.2 := by
    intro p
    rcases hC (pauliStringGate p.1 p.2) (isPauliGate_pauliStringGate p.1 p.2) with
      ⟨α, c, d, hα, hceq⟩
    exact ⟨(c, d), α, hα, hceq⟩
  choose f α hα hf using hmap
  have hinj : Function.Injective f := by
    intro p₁ p₂ hfeq
    have h1 := hf p₁
    have h2 := hf p₂
    rw [hfeq] at h1
    have hα₁ : α p₁ ≠ 0 := by intro h; have h1 := hα p₁; simp [h] at h1
    have hα₂ : α p₂ ≠ 0 := by intro h; have h2 := hα p₂; simp [h] at h2
    -- Conjugate back by C⁻¹ to show pauliString p₁ is a scalar multiple of pauliString p₂
    have hprop : pauliString p₁.1 p₁.2 = (α p₁ * (α p₂)⁻¹) • pauliString p₂.1 p₂.2 := by
      have hC2 : star C.1 * C.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp C.2
      have hconj_eq : C.1 * pauliString p₁.1 p₁.2 * star C.1 =
          (α p₁ * (α p₂)⁻¹) • (C.1 * pauliString p₂.1 p₂.2 * star C.1) := by
        change (C * pauliStringGate p₁.1 p₁.2 * C⁻¹).1 =
          (α p₁ * (α p₂)⁻¹) • (C * pauliStringGate p₂.1 p₂.2 * C⁻¹).1
        rw [h1, h2, smul_smul, mul_assoc, inv_mul_cancel₀ hα₂, mul_one]
      calc pauliString p₁.1 p₁.2
          = star C.1 * (C.1 * pauliString p₁.1 p₁.2 * star C.1) * C.1 := by
              simp only [← Matrix.mul_assoc, hC2, Matrix.one_mul]
              simp only [Matrix.mul_assoc, hC2, Matrix.mul_one]
        _ = star C.1 * ((α p₁ * (α p₂)⁻¹) • (C.1 * pauliString p₂.1 p₂.2 * star C.1)) * C.1 := by
              rw [hconj_eq]
        _ = (α p₁ * (α p₂)⁻¹) • (star C.1 * (C.1 * pauliString p₂.1 p₂.2 * star C.1) * C.1) := by
              simp
        _ = (α p₁ * (α p₂)⁻¹) • pauliString p₂.1 p₂.2 := by
              congr 1
              simp only [← Matrix.mul_assoc, hC2, Matrix.one_mul]
              simp only [Matrix.mul_assoc, hC2, Matrix.mul_one]
    have htr := congrArg (fun M ↦ (M * pauliString p₁.1 p₁.2).trace) hprop
    simp only [Matrix.smul_mul, Matrix.trace_smul, trace_pauliString_mul_pauliString] at htr
    by_contra hne
    have hnot : ¬ (p₂.1 = p₁.1 ∧ p₂.2 = p₁.2) := fun h ↦
      hne (Prod.ext h.1.symm h.2.symm)
    simp [hnot] at htr
    cases hs : p₁.1 ⬝ᵥ p₁.2 <;> simp [hs, signVal_false, signVal_true] at htr
  have hsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hinj
  intro a b
  obtain ⟨p, hp⟩ := hsurj (a, b)
  have hfp := hf p
  rw [hp] at hfp
  refine ⟨star (α p), p.1, p.2, by rw [norm_star, hα p], ?_⟩
  have hC2 : star C.1 * C.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp C.2
  have hα_mul : star (α p) * α p = 1 := by
    have h1 : (‖α p‖ : ℂ) ^ 2 = 1 := by rw [hα p]; norm_num
    rw [RCLike.star_def, Complex.conj_mul']
    exact h1
  have hpauli : pauliString a b = star (α p) • (C.1 * pauliString p.1 p.2 * star C.1) := by
    change pauliString a b = star (α p) • (C * pauliStringGate p.1 p.2 * C⁻¹).1
    rw [hfp, smul_smul, hα_mul, one_smul]
  rw [inv_inv]
  change star C.1 * pauliString a b * C.1 = _
  rw [hpauli, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [← Matrix.mul_assoc, hC2, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hC2, Matrix.mul_one]

/-- Conjugation by a Clifford gate preserves every level $\mathcal{CH}_k$ (`k ≥ 1`). -/
theorem InCliffordLevel.conj_clifford {k : ℕ} {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordLevel k U) (hC : InCliffordLevel 2 C) :
    InCliffordLevel k (C * U * C⁻¹) := by
  induction k generalizing U with
  | zero => exact hU.elim
  | succ m ih =>
    cases m with
    | zero => exact hC U hU
    | succ r =>
      intro P hP
      have heq : (C * U * C⁻¹) * P * (C * U * C⁻¹)⁻¹ = C * (U * (C⁻¹ * P * C) * U⁻¹) * C⁻¹ := by
        group
      rw [heq]
      have hP' : IsPauliGate (C⁻¹ * P * C) := by
        simpa using hC.clifford_inv P hP
      exact ih (hU _ hP')

/-- Right multiplication by a Pauli gate preserves every level $\mathcal{CH}_k$ (`k ≥ 1`). -/
theorem InCliffordLevel.mul_pauli {k : ℕ} {U P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordLevel k U) (hP : IsPauliGate P) : InCliffordLevel k (U * P) := by
  cases k with
  | zero => exact hU.elim
  | succ m =>
    cases m with
    | zero => exact hU.mul hP
    | succ r =>
      intro Q hQ
      have heq : (U * P) * Q * (U * P)⁻¹ = U * (P * Q * P⁻¹) * U⁻¹ := by group
      rw [heq]
      exact hU _ ((hP.mul hQ).mul hP.inv)

/-- Left multiplication by a Pauli gate preserves every level $\mathcal{CH}_k$ (`k ≥ 1`). -/
theorem InCliffordLevel.pauli_mul {k : ℕ} {U P : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hP : IsPauliGate P) (hU : InCliffordLevel k U) : InCliffordLevel k (P * U) := by
  have heq : P * U = P * (U * P) * P⁻¹ := by group
  rw [heq]
  exact (hU.mul_pauli hP).conj_clifford hP.inCliffordLevel_two

/-- Right multiplication by a Clifford gate preserves $\mathcal{CH}_k$ for all `k ≥ 2`. -/
theorem InCliffordLevel.mul_clifford {k : ℕ} (hk : 2 ≤ k) {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordLevel k U) (hC : InCliffordLevel 2 C) : InCliffordLevel k (U * C) := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  intro P hP
  have heq : (U * C) * P * (U * C)⁻¹ = U * (C * P * C⁻¹) * U⁻¹ := by group
  rw [heq]
  exact hU _ (hC P hP)

/-- Left multiplication by a Clifford gate preserves $\mathcal{CH}_k$ for all `k ≥ 2`. -/
theorem InCliffordLevel.clifford_mul {k : ℕ} (hk : 2 ≤ k) {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hC : InCliffordLevel 2 C) (hU : InCliffordLevel k U) : InCliffordLevel k (C * U) := by
  have heq : C * U = C * (U * C) * C⁻¹ := by group
  rw [heq]
  exact (hU.mul_clifford hk hC).conj_clifford hC

/-- Membership in $\mathcal{CH}$ is invariant under left multiplication by any Clifford gate. -/
theorem InCliffordHierarchy.clifford_mul {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hC : InCliffordLevel 2 C) (hU : InCliffordHierarchy U) : InCliffordHierarchy (C * U) := by
  rcases hU with ⟨k, hk⟩
  exact ⟨max k 2, hC.clifford_mul (le_max_right k 2) (hk.mono (le_max_left k 2))⟩

/-- Membership in $\mathcal{CH}$ is invariant under right multiplication by any Clifford gate. -/
theorem InCliffordHierarchy.mul_clifford {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordHierarchy U) (hC : InCliffordLevel 2 C) : InCliffordHierarchy (U * C) := by
  rcases hU with ⟨k, hk⟩
  exact ⟨max k 2, (hk.mono (le_max_left k 2)).mul_clifford (le_max_right k 2) hC⟩

/-- Membership in $\mathcal{CH}$ is invariant under conjugation by any Clifford gate. -/
theorem InCliffordHierarchy.conj_clifford {U C : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordHierarchy U) (hC : InCliffordLevel 2 C) :
    InCliffordHierarchy (C * U * C⁻¹) := by
  rcases hU with ⟨k, hk⟩
  exact ⟨k, hk.conj_clifford hC⟩

/-! ### Qubit permutation (reindexing) invariance -/

/-- Reindexing a multi-qubit unitary gate along a bijection of qubit labels `e : ι ≃ κ`. -/
def reindexGate {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) : Matrix.unitaryGroup (κ → Bool) ℂ :=
  let eqv : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  ⟨U.1.reindex eqv eqv, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Fintype.sum_equiv eqv.symm
      (fun z ↦ U.1 (eqv.symm y) (eqv.symm z) * star (U.1 (eqv.symm x) (eqv.symm z)))
      (fun w ↦ U.1 (eqv.symm y) w * star (U.1 (eqv.symm x) w))
      (fun _ ↦ rfl)]
    have h := congrFun (congrFun hU (eqv.symm y)) (eqv.symm x)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at h
    rw [h]
    simp only [eqv.symm.apply_eq_iff_eq]⟩

@[simp]
theorem coe_reindexGate {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) (y x : κ → Bool) :
    (reindexGate e U : Matrix (κ → Bool) (κ → Bool) ℂ) y x =
      (U : Matrix (ι → Bool) (ι → Bool) ℂ) (y ∘ e) (x ∘ e) := by rfl

theorem reindexGate_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U V : Matrix.unitaryGroup (ι → Bool) ℂ) :
    reindexGate e (U * V) = reindexGate e U * reindexGate e V := by
  ext y x
  let eqv : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  change (U.1 * V.1).reindex eqv eqv y x = (U.1.reindex eqv eqv * V.1.reindex eqv eqv) y x
  simp [Matrix.reindex_apply]

theorem reindexGate_inv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    reindexGate e U⁻¹ = (reindexGate e U)⁻¹ := by
  ext y x
  rfl

theorem reindexGate_pauliStringGate {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (a b : ι → Bool) :
    reindexGate e (pauliStringGate a b) = pauliStringGate (a ∘ e.symm) (b ∘ e.symm) := by
  ext y x
  simp only [coe_reindexGate, coe_pauliStringGate, pauliString_apply]
  have hiff : x ∘ e = y ∘ e + a ↔ x = y + a ∘ e.symm := by
    constructor
    · intro h; ext k
      have hk := congrFun h (e.symm k)
      simpa using hk
    · intro h; ext i
      have hi := congrFun h (e i)
      simpa using hi
  have hdot : b ⬝ᵥ (x ∘ e) = (b ∘ e.symm) ⬝ᵥ x := by
    simp only [dotProduct]
    exact Fintype.sum_equiv e _ _ fun i ↦ by simp
  simp only [hiff, hdot]

theorem isPauliGate_reindexGate_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    IsPauliGate (reindexGate e U) ↔ IsPauliGate U := by
  constructor
  · rintro ⟨α, a, b, hα, hU⟩
    refine ⟨α, a ∘ e, b ∘ e, hα, ?_⟩
    ext y x
    have h1 := congrFun (congrFun hU (y ∘ e.symm)) (x ∘ e.symm)
    have hcomp : ∀ z : ι → Bool, (z ∘ e.symm) ∘ e = z := fun z ↦ by ext i; simp
    simp only [coe_reindexGate, hcomp, Matrix.smul_apply] at h1
    rw [h1]
    congr 1
    have h2 := congrFun (congrFun (congrArg Subtype.val
      (reindexGate_pauliStringGate e (a ∘ e) (b ∘ e))) (y ∘ e.symm)) (x ∘ e.symm)
    have ha : (a ∘ e) ∘ e.symm = a := by ext k; simp
    have hb : (b ∘ e) ∘ e.symm = b := by ext k; simp
    simp only [coe_reindexGate, coe_pauliStringGate, hcomp, ha, hb] at h2
    exact h2.symm
  · rintro ⟨α, a, b, hα, hU⟩
    refine ⟨α, a ∘ e.symm, b ∘ e.symm, hα, ?_⟩
    ext y x
    have h1 := congrFun (congrFun hU (y ∘ e)) (x ∘ e)
    have h2 := congrFun (congrFun (congrArg Subtype.val
      (reindexGate_pauliStringGate e a b)) y) x
    simp only [coe_reindexGate, coe_pauliStringGate] at h2 ⊢
    simp [h1, h2]

/-- Qubit reindexing (including all SWAP permutations) preserves every level $\mathcal{CH}_k$. -/
theorem inCliffordLevel_reindexGate_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    {k : ℕ} (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel k (reindexGate e U) ↔ InCliffordLevel k U := by
  induction k generalizing U with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => exact isPauliGate_reindexGate_iff e U
    | succ r =>
      constructor
      · intro h P hP
        have h' := h (reindexGate e P) ((isPauliGate_reindexGate_iff e P).mpr hP)
        rw [← reindexGate_inv, ← reindexGate_mul, ← reindexGate_mul] at h'
        exact (ih _).mp h'
      · intro h P hP
        have hP' : IsPauliGate (reindexGate e.symm P) :=
          (isPauliGate_reindexGate_iff e.symm P).mpr hP
        have h1 := (ih _).mpr (h _ hP')
        have hcancel : reindexGate e (reindexGate e.symm P) = P := by
          ext y x
          simp only [coe_reindexGate]
          have hy : (y ∘ e) ∘ e.symm = y := by ext k; simp
          have hx : (x ∘ e) ∘ e.symm = x := by ext k; simp
          rw [hy, hx]
        rw [reindexGate_mul, reindexGate_mul, reindexGate_inv, hcancel] at h1
        exact h1

/-- Qubit reindexing preserves membership in the Clifford hierarchy $\mathcal{CH}$. -/
theorem inCliffordHierarchy_reindexGate_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordHierarchy (reindexGate e U) ↔ InCliffordHierarchy U :=
  exists_congr fun _ ↦ inCliffordLevel_reindexGate_iff e U

/-! ### Recursive Pauli conjugation $\mathcal{F}_U[\vec{P}]$ (Definition 2.1.1) -/

/-- Recursive Pauli conjugation map $\mathcal{F}_U[P_1, \dots, P_m]$ (Section 2):
$\mathcal{F}_U[] = U$ and $\mathcal{F}_U[\vec{P}, P] = \mathcal{F}_U[\vec{P}]\, P\,
(\mathcal{F}_U[\vec{P}])^\dagger$. -/
def iterConj (U : Matrix.unitaryGroup (ι → Bool) ℂ)
    (ps : List (Matrix.unitaryGroup (ι → Bool) ℂ)) : Matrix.unitaryGroup (ι → Bool) ℂ :=
  ps.foldl (fun V P ↦ V * P * V⁻¹) U

@[simp]
theorem iterConj_nil (U : Matrix.unitaryGroup (ι → Bool) ℂ) : iterConj U [] = U := by rfl

@[simp]
theorem iterConj_cons (U P : Matrix.unitaryGroup (ι → Bool) ℂ)
    (ps : List (Matrix.unitaryGroup (ι → Bool) ℂ)) :
    iterConj U (P :: ps) = iterConj (U * P * U⁻¹) ps := by rfl

theorem iterConj_append (U : Matrix.unitaryGroup (ι → Bool) ℂ)
    (ps qs : List (Matrix.unitaryGroup (ι → Bool) ℂ)) :
    iterConj U (ps ++ qs) = iterConj (iterConj U ps) qs :=
  List.foldl_append

theorem iterConj_singleton (U P : Matrix.unitaryGroup (ι → Bool) ℂ) :
    iterConj U [P] = U * P * U⁻¹ := by rfl

/-- Characterization of $\mathcal{CH}_k$ via `iterConj` (Section 2, Definition 2.1.1):
for `k ≥ 1`, `U ∈ CH_k` iff `iterConj U ps ∈ CH_1` for every Pauli list `ps` of length `k - 1`. -/
theorem inCliffordLevel_iff_forall_iterConj {k : ℕ} (hk : 1 ≤ k)
    (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordLevel k U ↔
      ∀ ps : List (Matrix.unitaryGroup (ι → Bool) ℂ),
        ps.length = k - 1 → (∀ P ∈ ps, IsPauliGate P) → IsPauliGate (iterConj U ps) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing U with
  | zero =>
    simp only [Nat.add_sub_cancel, List.length_eq_zero_iff]
    constructor
    · intro hU ps hlen _
      subst hlen; exact hU
    · intro h
      exact h [] rfl (by simp)
  | succ m ih =>
    simp only [Nat.add_sub_cancel]
    rw [inCliffordLevel_succ_iff (by omega)]
    constructor
    · intro hU ps hlen hps
      cases ps with
      | nil => simp at hlen
      | cons P rest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hP : IsPauliGate P := hps P List.mem_cons_self
        have hrest : ∀ Q ∈ rest, IsPauliGate Q := fun Q hQ ↦ hps Q (List.mem_cons_of_mem P hQ)
        exact (ih (U * P * U⁻¹)).mp (hU P hP) rest hlen hrest
    · intro h P hP
      rw [ih]
      intro rest hlen hrest
      have hcons := h (P :: rest) (by simp [hlen]) (by
        intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact hP
        · exact hrest Q hQ')
      exact hcons

/-- If `U ∈ CH_k` and `ps` is any Pauli tuple of length `≥ k - 1`, then `iterConj U ps ∈ CH_1`. -/
theorem iterConj_isPauliGate_of_le_length {k : ℕ} {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordLevel k U) {ps : List (Matrix.unitaryGroup (ι → Bool) ℂ)}
    (hlen : k - 1 ≤ ps.length) (hps : ∀ P ∈ ps, IsPauliGate P) :
    IsPauliGate (iterConj U ps) := by
  have hk : 1 ≤ k := hU.pos
  have hsplit : ps = ps.take (k - 1) ++ ps.drop (k - 1) := (List.take_append_drop (k - 1) ps).symm
  rw [hsplit, iterConj_append]
  have h1 : IsPauliGate (iterConj U (ps.take (k - 1))) := by
    refine (inCliffordLevel_iff_forall_iterConj hk U).mp hU (ps.take (k - 1)) ?_ ?_
    · simp [hlen]
    · intro P hP; exact hps P (List.mem_of_mem_take hP)
  have hdrop : ∀ P ∈ ps.drop (k - 1), IsPauliGate P := fun P hP ↦ hps P (List.mem_of_mem_drop hP)
  generalize ps.drop (k - 1) = qs at hdrop
  generalize iterConj U (ps.take (k - 1)) = V at h1
  induction qs generalizing V with
  | nil => exact h1
  | cons Q rest ih =>
    have hQ : IsPauliGate Q := hdrop Q List.mem_cons_self
    have hrest : ∀ R ∈ rest, IsPauliGate R := fun R hR ↦ hdrop R (List.mem_cons_of_mem Q hR)
    exact ih hrest (V * Q * V⁻¹) ((h1.mul hQ).mul h1.inv)

/-- If `U ∈ CH`, then for any tuple of Pauli strings `ps`, `iterConj U ps ∈ CH`
(Definition 2.1.1, forward direction). -/
theorem iterConj_inCliffordHierarchy_of_mem {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : InCliffordHierarchy U) {ps : List (Matrix.unitaryGroup (ι → Bool) ℂ)}
    (hps : ∀ P ∈ ps, IsPauliGate P) : InCliffordHierarchy (iterConj U ps) := by
  rcases hU with ⟨k, hk⟩
  induction ps generalizing U k with
  | nil => exact ⟨k, hk⟩
  | cons P rest ih =>
    have hP : IsPauliGate P := hps P List.mem_cons_self
    have hrest : ∀ Q ∈ rest, IsPauliGate Q := fun Q hQ ↦ hps Q (List.mem_cons_of_mem P hQ)
    have hk2 : InCliffordLevel (k + 1) U := hk.mono (Nat.le_succ k)
    have hstep : InCliffordLevel k (U * P * U⁻¹) :=
      (inCliffordLevel_succ_iff hk.pos U).mp hk2 P hP
    exact ih hrest k hstep

/-- Because the set of phaseless Pauli strings is finite, `U ∈ CH` iff `U P U⁻¹ ∈ CH` for all
Pauli gates `P`. -/
theorem inCliffordHierarchy_iff_forall_conj (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordHierarchy U ↔
      ∀ P : Matrix.unitaryGroup (ι → Bool) ℂ, IsPauliGate P →
        InCliffordHierarchy (U * P * U⁻¹) := by
  constructor
  · intro hU P hP
    exact iterConj_inCliffordHierarchy_of_mem hU (ps := [P]) (by simpa using hP)
  · intro h
    have hstr : ∀ p : (ι → Bool) × (ι → Bool),
        ∃ k : ℕ, 1 ≤ k ∧ InCliffordLevel k (U * pauliStringGate p.1 p.2 * U⁻¹) := by
      intro p
      rcases h (pauliStringGate p.1 p.2) (isPauliGate_pauliStringGate p.1 p.2) with ⟨k, hk⟩
      exact ⟨k, hk.pos, hk⟩
    choose kf hkf_pos hkf using hstr
    let K : ℕ := max 1 (Finset.univ.sup kf)
    refine ⟨K + 1, ?_⟩
    rw [inCliffordLevel_succ_iff_pauliString (le_max_left 1 _)]
    intro a b
    have hle : kf (a, b) ≤ K :=
      le_trans (Finset.le_sup (f := kf) (Finset.mem_univ (a, b))) (le_max_right 1 _)
    exact (hkf (a, b)).mono hle

/-- If `U ∉ CH`, then for every length `m`, there exists a Pauli list `ps` of length `m` such that
`iterConj U ps ∉ CH` (Section 2, converse characterization following Definition 2.1.1). -/
theorem exists_iterConj_not_inCliffordHierarchy {U : Matrix.unitaryGroup (ι → Bool) ℂ}
    (hU : ¬ InCliffordHierarchy U) (m : ℕ) :
    ∃ ps : List (Matrix.unitaryGroup (ι → Bool) ℂ),
      ps.length = m ∧ (∀ P ∈ ps, IsPauliGate P) ∧ ¬ InCliffordHierarchy (iterConj U ps) := by
  induction m generalizing U with
  | zero => exact ⟨[], rfl, by simp, hU⟩
  | succ m ih =>
    have hnot : ¬ ∀ P, IsPauliGate P → InCliffordHierarchy (U * P * U⁻¹) :=
      mt (inCliffordHierarchy_iff_forall_conj U).mpr hU
    push Not at hnot
    rcases hnot with ⟨P, hP, hnotP⟩
    rcases ih hnotP with ⟨rest, hlen, hrest, hnotRest⟩
    refine ⟨P :: rest, by simp [hlen], ?_, hnotRest⟩
    intro Q hQ
    rcases List.mem_cons.mp hQ with rfl | hQ'
    · exact hP
    · exact hrest Q hQ'

/-- Equivalence between `InCliffordHierarchy U` and existence of a depth `m` where all `m`-fold
iterated Pauli conjugations lie in $\mathcal{CH}_1$. -/
theorem inCliffordHierarchy_iff_exists_forall_iterConj (U : Matrix.unitaryGroup (ι → Bool) ℂ) :
    InCliffordHierarchy U ↔
      ∃ m : ℕ, ∀ ps : List (Matrix.unitaryGroup (ι → Bool) ℂ),
        ps.length = m → (∀ P ∈ ps, IsPauliGate P) → IsPauliGate (iterConj U ps) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, (inCliffordLevel_iff_forall_iterConj hk.pos U).mp hk⟩
  · rintro ⟨m, hm⟩
    exact ⟨m + 1, (inCliffordLevel_iff_forall_iterConj (by omega) U).mpr (by simpa using hm)⟩

end PauliAndHierarchy

end Papers.arxiv_2410_04711
