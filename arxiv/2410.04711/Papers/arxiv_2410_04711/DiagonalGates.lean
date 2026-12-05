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
# Controlled Pauli Gates and Diagonal Gates in the Clifford Hierarchy

This module develops two structural pillars used for Section 3 (`\label{sufficient}`,
`main.tex:271-299`) of `arXiv:2410.04711` (*Controlled Gates in the Clifford Hierarchy*, Jonas T.
Anderson and Matthew Weippert):

1. Every controlled multi-qubit Pauli string ${\bf C}(X^a Z^b)$ belongs to the Clifford group
   $\mathcal{CH}_2$.
2. Complete characterization of diagonal gates in the Clifford hierarchy (`main.tex:296`):
   diagonal gates in $\mathcal{CH}_k$ form a subgroup; every normalized diagonal gate
   ($U_{0,0} = 1$) in $\mathcal{CH}_k$ has order dividing $2^k$ and climbs by one level under
   control (${\bf C}(U) \in \mathcal{CH}_{k+1}$, and ${\bf C}(U) \notin \mathcal{CH}_k$ whenever
   $U \notin \mathcal{CH}_{k-1}$); and for any diagonal gate $U$ (arbitrary global phase),
   ${\bf C}(U) \in \mathcal{CH} \iff U \in \mathcal{CH} \land \exists m, U^{2^m} = 1$.

## Main definitions

* `Papers.arxiv_2410_04711.IsDiagGate`: predicate for diagonal unitary gates.
* `Papers.arxiv_2410_04711.diagGate`: constructs a diagonal unitary gate from unit-modulus
  entries `d : (Fin n → Bool) → ℂ`.
* `Papers.arxiv_2410_04711.diagDeriv`: the discrete derivative $\Delta_a(U) = U X^a U^\dagger X^a$
  of a diagonal unitary gate.

## Main results

* `Papers.arxiv_2410_04711.controlledGate_pauliString_mem_cliffordLevel_two`:
  ${\bf C}(X^a Z^b) \in \mathcal{CH}_2$.
* `Papers.arxiv_2410_04711.diag_inCliffordLevel_succ_iff`: for diagonal $U$ and $k \ge 1$,
  $U \in \mathcal{CH}_{k+1} \iff \forall a, \Delta_a(U) \in \mathcal{CH}_k$.
* `Papers.arxiv_2410_04711.IsDiagGate.inCliffordLevel_mul`, `IsDiagGate.inCliffordLevel_inv`:
  diagonal gates in $\mathcal{CH}_k$ form a subgroup.
* `Papers.arxiv_2410_04711.diag_normalized_pow_two_eq_one`,
  `Papers.arxiv_2410_04711.controlledGate_diag_climb`,
  `Papers.arxiv_2410_04711.controlledGate_diag_not_mem_cliffordLevel`:
  power-of-two order and exact one-level climbing for normalized diagonal gates.
* `Papers.arxiv_2410_04711.controlledGate_diag_iff`: necessity and sufficiency for all diagonal
  unitary gates (Section 3, `main.tex:296`).
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section ControlledPauli

variable {n : ℕ}

private lemma bit_zero : (0 : Bool) = false := by decide
private lemma bit_mul (a b : Bool) : a * b = (a && b) := by cases a <;> cases b <;> decide
private lemma bit_add (a b : Bool) : a + b = (a ^^ b) := by cases a <;> cases b <;> decide

private lemma complex_mul_star_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

private lemma complex_star_mul_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm]
  exact complex_mul_star_eq_one hz

private lemma complex_mul_conj_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * (starRingEnd ℂ) z = 1 :=
  complex_mul_star_eq_one hz

private lemma complex_conj_mul_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) z * z = 1 :=
  complex_star_mul_eq_one hz

/-- Helper: decomposing an `(n + 1)`-qubit Pauli string into head `X` / `Z` factors and a tail
Pauli string. -/
theorem pauliStringGate_decomp_head_tail (a b : Fin (n + 1) → Bool) :
    pauliStringGate a b =
      (xFirstGate n ^ (a 0).toNat) * (zFirstGate n ^ (b 0).toNat) *
        onTailGate (pauliStringGate (Fin.tail a) (Fin.tail b)) := by
  have hcons0 : Fin.cons (α := fun _ ↦ Bool) false (0 : Fin n → Bool) = 0 := by
    ext i; exact Fin.cases bit_zero.symm (fun _ ↦ rfl) i
  have h1 : pauliStringGate a b = pauliStringGate a 0 * pauliStringGate 0 b := by
    ext y x
    simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, dotProduct_zero,
      bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero, zero_add]
  have h2 : pauliStringGate a 0 =
      (xFirstGate n ^ (a 0).toNat) * onTailGate (pauliStringGate (Fin.tail a) 0) := by
    rw [onTailGate_eq_directSum, directSum_pauliStringGate_self, hcons0]
    cases ha : a 0
    · simp only [Bool.toNat_false, pow_zero, one_mul]
      congr 1; ext i; exact Fin.cases ha (fun _ ↦ rfl) i
    · simp only [Bool.toNat_true, pow_one, xFirstGate_eq_pauliString]
      ext y x
      simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, dotProduct_zero,
        bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero]
      have ha_eq : Fin.cons true (0 : Fin n → Bool) + Fin.cons false (Fin.tail a) = a := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [ha, bit_add]
        · simp [Fin.tail, bit_zero, bit_add]
      rw [ha_eq]
  have h3 : pauliStringGate 0 b =
      (zFirstGate n ^ (b 0).toNat) * onTailGate (pauliStringGate 0 (Fin.tail b)) := by
    rw [onTailGate_eq_directSum, directSum_pauliStringGate_self, hcons0]
    cases hb : b 0
    · simp only [Bool.toNat_false, pow_zero, one_mul]
      congr 1; ext i; exact Fin.cases hb (fun _ ↦ rfl) i
    · simp only [Bool.toNat_true, pow_one, zFirstGate_eq_pauliString]
      ext y x
      simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, zero_dotProduct,
        bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero]
      have hb_eq : Fin.cons true (0 : Fin n → Bool) + Fin.cons false (Fin.tail b) = b := by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [hb, bit_add]
        · simp [Fin.tail, bit_zero, bit_add]
      rw [hb_eq]
  have hcomm : onTailGate (pauliStringGate (Fin.tail a) 0) * (zFirstGate n ^ (b 0).toNat) =
      (zFirstGate n ^ (b 0).toNat) * onTailGate (pauliStringGate (Fin.tail a) 0) := by
    cases hb : b 0
    · simp
    · simp only [Bool.toNat_true, pow_one, onTailGate_eq_directSum, directSum_pauliStringGate_self,
        hcons0, zFirstGate_eq_pauliString]
      ext y x
      simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul]
      have hd1 : (0 : Fin (n + 1) → Bool) ⬝ᵥ (0 : Fin (n + 1) → Bool) = false := by
        rw [dotProduct_zero]; exact bit_zero
      have hd2 : Fin.cons false (Fin.tail a) ⬝ᵥ Fin.cons true (0 : Fin n → Bool) = false := by
        simp [dotProduct, Fin.sum_univ_succ, bit_zero, bit_mul]
      rw [hd1, hd2, add_zero, zero_add, add_zero, zero_add]
  have htail_mul : onTailGate (pauliStringGate (Fin.tail a) 0) *
      onTailGate (pauliStringGate 0 (Fin.tail b)) =
      onTailGate (pauliStringGate (Fin.tail a) (Fin.tail b)) := by
    simp only [onTailGate_eq_directSum, directSum_mul]
    have hp : pauliStringGate (Fin.tail a) 0 * pauliStringGate 0 (Fin.tail b) =
        pauliStringGate (Fin.tail a) (Fin.tail b) := by
      ext y x
      simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, dotProduct_zero,
        bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero, zero_add]
    rw [hp]
  calc pauliStringGate a b
      = (xFirstGate n ^ (a 0).toNat * onTailGate (pauliStringGate (Fin.tail a) 0)) *
          (zFirstGate n ^ (b 0).toNat * onTailGate (pauliStringGate 0 (Fin.tail b))) := by
            rw [h1, h2, h3]
    _ = (xFirstGate n ^ (a 0).toNat) *
          (onTailGate (pauliStringGate (Fin.tail a) 0) * (zFirstGate n ^ (b 0).toNat)) *
          onTailGate (pauliStringGate 0 (Fin.tail b)) := by simp only [mul_assoc]
    _ = (xFirstGate n ^ (a 0).toNat) * (zFirstGate n ^ (b 0).toNat) *
          (onTailGate (pauliStringGate (Fin.tail a) 0) *
            onTailGate (pauliStringGate 0 (Fin.tail b))) := by
            rw [hcomm]; simp only [mul_assoc]
    _ = _ := by rw [htail_mul]

/-- Every controlled multi-qubit Pauli string ${\bf C}(X^a Z^b)$ lies in the Clifford group
$\mathcal{CH}_2$. -/
theorem controlledGate_pauliString_mem_cliffordLevel_two (a b : Fin n → Bool) :
    InCliffordLevel 2 (controlledGate (pauliStringGate a b)) := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  let P := pauliStringGate a b
  have hPstar : (P⁻¹).1 = (pauliString a b)ᴴ := by
    change star P.1 = (pauliString a b)ᴴ
    rw [coe_pauliStringGate]
    rfl
  have hPinv : P⁻¹ = P ∨ P⁻¹ = negGate P := by
    have hct := conjTranspose_pauliString a b
    cases hs : a ⬝ᵥ b
    · left
      ext y x
      rw [hPstar, coe_pauliStringGate, hct, hs, signVal_false, Complex.ofReal_one, one_smul]
    · right
      ext y x
      rw [coe_negGate, Matrix.neg_apply, hPstar, coe_pauliStringGate, hct, hs, signVal_true,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, Matrix.neg_apply]
  have hX0 : IsPauliGate (controlledGate P * xFirstGate n * (controlledGate P)⁻¹) := by
    rw [controlledGate_eq_directSum, directSum_conj_xFirstGate, one_mul, inv_one, mul_one]
    have hds : IsPauliGate (directSum P⁻¹ P) :=
      (directSum_mem_cliffordLevel_one_iff P⁻¹ P).mpr
        ⟨hPinv, (isPauliGate_pauliStringGate a b).inv, isPauliGate_pauliStringGate a b⟩
    exact hds.mul (isPauliGate_xFirstGate n)
  have hZ0 : IsPauliGate (controlledGate P * zFirstGate n * (controlledGate P)⁻¹) := by
    have hz : zFirstGate n = directSum 1 (negGate 1) := zFirstGate_eq_directSum n
    rw [hz, controlledGate_eq_directSum, directSum_inv, directSum_mul, directSum_mul, one_mul,
      inv_one, mul_one]
    have hneg : P * negGate 1 * P⁻¹ = negGate 1 := by
      rw [negGate_eq_scalar_mul, conj_scalarGate_mul, mul_one, mul_inv_cancel,
        ← negGate_eq_scalar_mul]
    rw [hneg, ← hz]
    exact isPauliGate_zFirstGate n
  have hTail : ∀ c d : Fin n → Bool,
      IsPauliGate (controlledGate P * onTailGate (pauliStringGate c d) * (controlledGate P)⁻¹) := by
    intro c d
    rw [controlledGate_eq_directSum, onTailGate_eq_directSum, directSum_inv, directSum_mul,
      directSum_mul, one_mul, inv_one, mul_one]
    have hconj : P * pauliStringGate c d * P⁻¹ = pauliStringGate c d ∨
        P * pauliStringGate c d * P⁻¹ = negGate (pauliStringGate c d) := by
      have hc := pauliString_conj a b c d
      cases h1 : c ⬝ᵥ b <;> cases h2 : a ⬝ᵥ d
      · left; ext y x
        simp only [MulMemClass.coe_mul, hPstar, P, coe_pauliStringGate]
        rw [hc, h1, h2]; simp [signVal_false]
      · right; ext y x
        simp only [MulMemClass.coe_mul, coe_negGate, Matrix.neg_apply, hPstar, P,
          coe_pauliStringGate]
        rw [hc, h1, h2]; simp [signVal_true]
      · right; ext y x
        simp only [MulMemClass.coe_mul, coe_negGate, Matrix.neg_apply, hPstar, P,
          coe_pauliStringGate]
        rw [hc, h1, h2]; simp [signVal_true]
      · left; ext y x
        simp only [MulMemClass.coe_mul, hPstar, P, coe_pauliStringGate]
        rw [hc, h1, h2]; simp [signVal_true]
    have hsign : pauliStringGate c d = P * pauliStringGate c d * P⁻¹ ∨
        pauliStringGate c d = negGate (P * pauliStringGate c d * P⁻¹) := by
      rcases hconj with heq | hneg
      · exact Or.inl heq.symm
      · right; ext y x
        have h := congrFun (congrFun (congrArg Subtype.val hneg) y) x
        simp only [coe_negGate, Matrix.neg_apply] at h ⊢; linear_combination h
    have hQ : IsPauliGate (pauliStringGate c d) := isPauliGate_pauliStringGate c d
    have hPQP : IsPauliGate (P * pauliStringGate c d * P⁻¹) :=
      ((isPauliGate_pauliStringGate a b).mul hQ).mul (isPauliGate_pauliStringGate a b).inv
    exact (directSum_mem_cliffordLevel_one_iff _ _).mpr ⟨hsign, hQ, hPQP⟩
  intro a' b'
  rw [pauliStringGate_decomp_head_tail a' b']
  have hcmul : ∀ A B : Gate (n + 1),
      IsPauliGate (controlledGate P * A * (controlledGate P)⁻¹) →
      IsPauliGate (controlledGate P * B * (controlledGate P)⁻¹) →
      IsPauliGate (controlledGate P * (A * B) * (controlledGate P)⁻¹) := by
    intro A B hA hB
    have heq : controlledGate P * (A * B) * (controlledGate P)⁻¹ =
        (controlledGate P * A * (controlledGate P)⁻¹) *
        (controlledGate P * B * (controlledGate P)⁻¹) := by group
    rw [heq]; exact hA.mul hB
  have hcpow : ∀ (G : Gate (n + 1)) (c : Bool),
      IsPauliGate (controlledGate P * G * (controlledGate P)⁻¹) →
      IsPauliGate (controlledGate P * (G ^ c.toNat) * (controlledGate P)⁻¹) := by
    intro G c hG; cases c
    · simp [isPauliGate_one]
    · simpa using hG
  exact hcmul _ _ (hcmul _ _ (hcpow _ _ hX0) (hcpow _ _ hZ0)) (hTail _ _)

/-- The `|0⟩`-controlled Pauli gate $P \oplus I$ also lies in $\mathcal{CH}_2$. -/
theorem directSum_pauliString_one_mem_cliffordLevel_two (a b : Fin n → Bool) :
    InCliffordLevel 2 (directSum (pauliStringGate a b) 1) := by
  have heq : directSum (pauliStringGate a b) 1 =
      xFirstGate n * controlledGate (pauliStringGate a b) * (xFirstGate n)⁻¹ := by
    rw [controlledGate_eq_directSum, xFirstGate_inv, xFirstGate_mul_directSum, mul_assoc,
      xFirstGate_mul_self, mul_one]
  rw [heq]
  exact (controlledGate_pauliString_mem_cliffordLevel_two a b).conj_clifford
    (isPauliGate_xFirstGate n).inCliffordLevel_two

end ControlledPauli

/-! ### Diagonal gates in the Clifford hierarchy (Section 3, `main.tex:296`) -/

section DiagonalHierarchy

variable {n : ℕ}

/-- Predicate stating that an `n`-qubit unitary gate is diagonal in the computational basis. -/
@[expose] def IsDiagGate (U : Gate n) : Prop :=
  ∀ y x : Fin n → Bool, y ≠ x → (U : Matrix _ _ ℂ) y x = 0

/-- Construct a diagonal unitary gate from unit-modulus diagonal entries
`d : (Fin n → Bool) → ℂ`. -/
noncomputable def diagGate (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) : Gate n :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        exact complex_mul_star_eq_one (hd y)
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy; simp [Ne.symm hzy]
    · simp⟩

@[simp]
theorem diagGate_apply (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) (y x : Fin n → Bool) :
    (diagGate d hd : Matrix _ _ ℂ) y x = if y = x then d y else 0 := by
  simp [diagGate, Matrix.diagonal_apply]

theorem isDiagGate_diagGate (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    IsDiagGate (diagGate d hd) := by
  intro y x hne; simp [hne]

theorem IsDiagGate.norm_diag_eq_one {U : Gate n} (hU : IsDiagGate U) (x : Fin n → Bool) :
    ‖U.1 x x‖ = 1 := by
  have hunit : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hxx := congrFun (congrFun hunit x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single x] at hxx
  · simp only [Matrix.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at hxx
    have hsq : ‖U.1 x x‖ ^ 2 = 1 := by exact_mod_cast hxx
    have hnn : 0 ≤ ‖U.1 x x‖ := norm_nonneg _
    nlinarith
  · intro z _ hzx; simp [hU x z (Ne.symm hzx)]
  · simp

theorem IsDiagGate.mul {U V : Gate n} (hU : IsDiagGate U) (hV : IsDiagGate V) :
    IsDiagGate (U * V) := by
  intro y x hne
  rw [MulMemClass.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hyz : y = z
  · subst hyz; simp [hV y x hne]
  · simp [hU y z hyz]

theorem IsDiagGate.inv {U : Gate n} (hU : IsDiagGate U) : IsDiagGate U⁻¹ := by
  intro y x hne
  change star (U.1 x y) = 0
  simp [hU x y (Ne.symm hne)]

theorem IsDiagGate.one : IsDiagGate (1 : Gate n) := by
  intro y x hne; simp [hne]

theorem IsDiagGate.pow {U : Gate n} (hU : IsDiagGate U) (m : ℕ) : IsDiagGate (U ^ m) := by
  induction m with
  | zero => exact IsDiagGate.one
  | succ m ih => rw [pow_succ]; exact ih.mul hU

theorem IsDiagGate.directSum {U₁ U₂ : Gate n} (h₁ : IsDiagGate U₁) (h₂ : IsDiagGate U₂) :
    IsDiagGate (directSum U₁ U₂) := by
  intro y x hne
  rw [directSum_apply]
  by_cases h0 : y 0 = x 0
  · have ht : Fin.tail y ≠ Fin.tail x := fun h ↦ hne (by
      ext i; exact Fin.cases h0 (fun j ↦ congrFun h j) i)
    cases hx0 : x 0 <;> simp [h0, hx0, h₁ _ _ ht, h₂ _ _ ht]
  · simp [h0]

theorem IsDiagGate.controlledGate {U : Gate n} (hU : IsDiagGate U) :
    IsDiagGate (controlledGate U) := by
  rw [controlledGate_eq_directSum]
  exact IsDiagGate.one.directSum hU

theorem IsDiagGate.diag_mul {U V : Gate n} (hU : IsDiagGate U) (_hV : IsDiagGate V)
    (x : Fin n → Bool) :
    (U * V).1 x x = U.1 x x * V.1 x x := by
  rw [MulMemClass.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
  · intro z _ hzx; simp [hU x z (Ne.symm hzx)]
  · simp

theorem IsDiagGate.diag_inv {U : Gate n} (x : Fin n → Bool) :
    (U⁻¹).1 x x = star (U.1 x x) := by rfl

theorem IsDiagGate.diag_pow {U : Gate n} (hU : IsDiagGate U) (m : ℕ) (x : Fin n → Bool) :
    (U ^ m).1 x x = (U.1 x x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, (hU.pow m).diag_mul hU, ih]

theorem IsDiagGate.commute {U V : Gate n} (hU : IsDiagGate U) (hV : IsDiagGate V) :
    U * V = V * U := by
  ext y x
  by_cases hyx : y = x
  · subst hyx; rw [hU.diag_mul hV, hV.diag_mul hU, mul_comm]
  · rw [hU.mul hV y x hyx, hV.mul hU y x hyx]

theorem isDiagGate_pauliZ (b : Fin n → Bool) : IsDiagGate (pauliStringGate 0 b) := by
  intro y x hne
  simp [pauliString_apply, Ne.symm hne]

/-- The discrete derivative $\Delta_a(U) = U X^a U^\dagger X^a$ of a unitary gate `U` along
bitstring shift `a : Fin n → Bool`. For diagonal `U`, `diagDeriv a U` is diagonal with entries
`d(x) * star (d(x + a))`. -/
noncomputable def diagDeriv (a : Fin n → Bool) (U : Gate n) : Gate n :=
  U * pauliStringGate a 0 * U⁻¹ * pauliStringGate a 0

theorem IsDiagGate.diagDeriv_isDiag {U : Gate n} (hU : IsDiagGate U) (a : Fin n → Bool) :
    IsDiagGate (diagDeriv a U) := by
  intro y x hne
  rw [diagDeriv]
  simp only [MulMemClass.coe_mul, coe_pauliStringGate]
  have hstar : (U⁻¹).1 = star U.1 := rfl
  rw [hstar]
  have hX : ∀ (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (u v : Fin n → Bool),
      (M * pauliString a 0) u v = M u (v + a) := by
    intro M u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (v + a)]
    · simp [pauliString_apply, add_assoc, bit_zero, signVal_false]
    · intro z _ hz
      have hne' : v ≠ z + a := fun h ↦
        hz (by rw [h, add_assoc, Cslib.BitString.add_self, add_zero])
      simp [pauliString_apply, hne']
    · simp
  rw [hX, Matrix.mul_apply, Finset.sum_eq_single (x + a)]
  · rw [hX, add_assoc, Cslib.BitString.add_self, add_zero]
    simp [hU y x hne]
  · intro z _ hz
    simp only [Matrix.star_apply]
    have hne' : x + a ≠ z := Ne.symm hz
    simp [hU (x + a) z hne']
  · simp

theorem IsDiagGate.diagDeriv_diag {U : Gate n} (hU : IsDiagGate U) (a x : Fin n → Bool) :
    (diagDeriv a U).1 x x = U.1 x x * star (U.1 (x + a) (x + a)) := by
  rw [diagDeriv]
  simp only [MulMemClass.coe_mul, coe_pauliStringGate]
  have hstar : (U⁻¹).1 = star U.1 := rfl
  rw [hstar]
  have hX : ∀ (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (u v : Fin n → Bool),
      (M * pauliString a 0) u v = M u (v + a) := by
    intro M u v
    rw [Matrix.mul_apply, Finset.sum_eq_single (v + a)]
    · simp [pauliString_apply, add_assoc, bit_zero, signVal_false]
    · intro z _ hz
      have hne' : v ≠ z + a := fun h ↦
        hz (by rw [h, add_assoc, Cslib.BitString.add_self, add_zero])
      simp [pauliString_apply, hne']
    · simp
  rw [hX, Matrix.mul_apply, Finset.sum_eq_single (x + a)]
  · rw [hX, add_assoc, Cslib.BitString.add_self, add_zero]
    rfl
  · intro z _ hz
    simp only [Matrix.star_apply]
    simp [hU (x + a) z (Ne.symm hz)]
  · simp

theorem IsDiagGate.diagDeriv_mul {U V : Gate n} (hU : IsDiagGate U) (hV : IsDiagGate V)
    (a : Fin n → Bool) :
    diagDeriv a (U * V) = diagDeriv a U * diagDeriv a V := by
  ext y x
  by_cases hyx : y = x
  · subst hyx
    rw [(hU.mul hV).diagDeriv_diag, (hU.diagDeriv_isDiag a).diag_mul (hV.diagDeriv_isDiag a),
      hU.diagDeriv_diag, hV.diagDeriv_diag, hU.diag_mul hV, hU.diag_mul hV, star_mul']
    ring
  · rw [(hU.mul hV).diagDeriv_isDiag a y x hyx,
      ((hU.diagDeriv_isDiag a).mul (hV.diagDeriv_isDiag a)) y x hyx]

theorem IsDiagGate.diagDeriv_inv {U : Gate n} (hU : IsDiagGate U) (a : Fin n → Bool) :
    diagDeriv a U⁻¹ = (diagDeriv a U)⁻¹ := by
  ext y x
  by_cases hyx : y = x
  · subst hyx
    rw [hU.inv.diagDeriv_diag, IsDiagGate.diag_inv (U := U) y,
      IsDiagGate.diag_inv (U := U) (y + a), IsDiagGate.diag_inv (U := diagDeriv a U) y,
      hU.diagDeriv_diag, star_mul', star_star, mul_comm]
  · rw [hU.inv.diagDeriv_isDiag a y x hyx, (hU.diagDeriv_isDiag a).inv y x hyx]

/-- Key criterion for diagonal gates: for `1 ≤ k` and diagonal `U`,
`U ∈ CH_{k + 1} ↔ ∀ a, diagDeriv a U ∈ CH_k`. -/
theorem diag_inCliffordLevel_succ_iff {k : ℕ} (hk : 1 ≤ k) {U : Gate n} (hU : IsDiagGate U) :
    InCliffordLevel (k + 1) U ↔ ∀ a : Fin n → Bool, InCliffordLevel k (diagDeriv a U) := by
  rw [inCliffordLevel_succ_iff_pauliString hk]
  have hXsq : ∀ a : Fin n → Bool, pauliStringGate a 0 * pauliStringGate a 0 = 1 := by
    intro a; ext y x
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate, pauliString_mul_self,
      dotProduct_zero, bit_zero, signVal_false, Complex.ofReal_one, one_smul]
  have hconj : ∀ a b : Fin n → Bool,
      U * pauliStringGate a b * U⁻¹ = diagDeriv a U * pauliStringGate a b := by
    intro a b
    have hprod : pauliStringGate a b = pauliStringGate a 0 * pauliStringGate 0 b := by
      ext y x
      simp only [MulMemClass.coe_mul, coe_pauliStringGate, pauliString_mul, dotProduct_zero,
        bit_zero, signVal_false, Complex.ofReal_one, one_smul, add_zero, zero_add]
    have hcommZ : U⁻¹ * pauliStringGate 0 b = pauliStringGate 0 b * U⁻¹ :=
      hU.inv.commute (isDiagGate_pauliZ b)
    calc U * pauliStringGate a b * U⁻¹
        = U * pauliStringGate a 0 * (pauliStringGate 0 b * U⁻¹) := by
            rw [hprod]; simp only [mul_assoc]
      _ = U * pauliStringGate a 0 * (U⁻¹ * pauliStringGate 0 b) := by rw [← hcommZ]
      _ = U * pauliStringGate a 0 * U⁻¹ * (pauliStringGate a 0 * pauliStringGate a 0) *
            pauliStringGate 0 b := by rw [hXsq, mul_one]; simp only [mul_assoc]
      _ = diagDeriv a U * (pauliStringGate a 0 * pauliStringGate 0 b) := by
            simp only [diagDeriv, mul_assoc]
      _ = diagDeriv a U * pauliStringGate a b := by rw [← hprod]
  constructor
  · intro h a
    have h0 := h a 0
    rw [hconj a 0] at h0
    have hmul := h0.mul_pauli (isPauliGate_pauliStringGate a 0)
    rwa [mul_assoc, hXsq, mul_one] at hmul
  · intro h a b
    rw [hconj a b]
    exact (h a).mul_pauli (isPauliGate_pauliStringGate a b)

/-- Diagonal gates in $\mathcal{CH}_k$ are closed under multiplication. -/
theorem IsDiagGate.inCliffordLevel_mul {k : ℕ} {U V : Gate n} (hU : IsDiagGate U)
    (hV : IsDiagGate V) (hUk : InCliffordLevel k U) (hVk : InCliffordLevel k V) :
    InCliffordLevel k (U * V) := by
  induction k generalizing U V with
  | zero => exact hUk.elim
  | succ m ih =>
    cases m with
    | zero => exact hUk.mul hVk
    | succ r =>
      rw [diag_inCliffordLevel_succ_iff (by omega) (hU.mul hV)]
      intro a
      rw [hU.diagDeriv_mul hV]
      exact ih (hU.diagDeriv_isDiag a) (hV.diagDeriv_isDiag a)
        ((diag_inCliffordLevel_succ_iff (by omega) hU).mp hUk a)
        ((diag_inCliffordLevel_succ_iff (by omega) hV).mp hVk a)

/-- Diagonal gates in $\mathcal{CH}_k$ are closed under inversion. -/
theorem IsDiagGate.inCliffordLevel_inv {k : ℕ} {U : Gate n} (hU : IsDiagGate U)
    (hUk : InCliffordLevel k U) : InCliffordLevel k U⁻¹ := by
  induction k generalizing U with
  | zero => exact hUk.elim
  | succ m ih =>
    cases m with
    | zero => exact hUk.inv
    | succ r =>
      rw [diag_inCliffordLevel_succ_iff (by omega) hU.inv]
      intro a
      rw [hU.diagDeriv_inv]
      exact ih (hU.diagDeriv_isDiag a)
        ((diag_inCliffordLevel_succ_iff (by omega) hU).mp hUk a)

/-- A diagonal gate `U` with `U.1 0 0 = 1` lies in $\mathcal{CH}_1$ iff
`U = pauliStringGate 0 b` for some `b : Fin n → Bool`. -/
theorem IsDiagGate.inCliffordLevel_one_iff {U : Gate n} (hU : IsDiagGate U)
    (h0 : U.1 0 0 = 1) :
    InCliffordLevel 1 U ↔ ∃ b : Fin n → Bool, U = pauliStringGate 0 b := by
  constructor
  · rintro ⟨α, a, b, hα, hUeq⟩
    have ha : a = 0 := by
      by_contra hne
      have h0a := congrFun (congrFun hUeq 0) a
      have h0a_zero : U.1 0 a = 0 := hU 0 a (Ne.symm hne)
      simp only [h0a_zero, Matrix.smul_apply, smul_eq_mul, pauliString_apply, zero_add,
        ↓reduceIte] at h0a
      have hαne : α ≠ 0 := by intro h; simp [h] at hα
      have hsne : (signVal (b ⬝ᵥ a) : ℂ) ≠ 0 := by
        cases b ⬝ᵥ a <;> simp [signVal_false, signVal_true]
      exact mul_ne_zero hαne hsne h0a.symm
    subst ha
    have hα1 : α = 1 := by
      have h00 := congrFun (congrFun hUeq 0) 0
      simp [h0, pauliString_apply, bit_zero, signVal_false] at h00
      exact h00.symm
    subst hα1
    refine ⟨b, ?_⟩
    ext y x; simpa using congrFun (congrFun hUeq y) x
  · rintro ⟨b, rfl⟩
    exact isPauliGate_pauliStringGate 0 b

/-- Controlled scalar gate ${\bf C}(\alpha I)$ belongs to $\mathcal{CH}_k$ (`1 ≤ k`) whenever
$\alpha^{2^k} = 1$. -/
theorem controlledGate_scalarGate_mem_cliffordLevel {k : ℕ} (hk : 1 ≤ k) {α : ℂ}
    (hα : ‖α‖ = 1) (hpow : α ^ (2 ^ k) = 1) :
    InCliffordLevel k (controlledGate (scalarGate (ι := Fin n) α hα)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m generalizing α with
  | zero =>
    have hsq : α ^ 2 = 1 := by simpa using hpow
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · have h1 : scalarGate (ι := Fin n) 1 hα = 1 := by ext y x; simp
      rw [h1, controlledGate_one]; exact isPauliGate_one
    · have hm1 : scalarGate (ι := Fin n) (-1) hα = negGate 1 := by ext y x; simp
      rw [hm1]
      have hz : controlledGate (negGate (1 : Gate n)) = zFirstGate n := by
        rw [controlledGate_eq_directSum, zFirstGate_eq_directSum]
      rw [hz]; exact isPauliGate_zFirstGate n
  | succ m ih =>
    have hdiag : IsDiagGate (controlledGate (scalarGate (ι := Fin n) α hα)) := by
      refine IsDiagGate.controlledGate ?_
      intro y x hne; simp [hne]
    rw [diag_inCliffordLevel_succ_iff (by omega) hdiag]
    intro a
    cases ha0 : a 0
    · have h1 : diagDeriv a (controlledGate (scalarGate (ι := Fin n) α hα)) = 1 := by
        ext y x
        by_cases hyx : y = x
        · subst hyx
          rw [hdiag.diagDeriv_diag]
          have hadd0 : (y + a) 0 = y 0 := by simp [ha0, bit_add]
          simp only [controlledGate_eq_directSum, directSum_apply, ↓reduceIte, OneMemClass.coe_one,
            coe_scalarGate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, hadd0]
          cases y 0
          · simp
          · simp [complex_mul_conj_eq_one hα]
        · rw [hdiag.diagDeriv_isDiag a y x hyx, OneMemClass.coe_one, Matrix.one_apply_ne hyx]
      rw [h1]
      exact (show InCliffordLevel 1 (1 : Gate (n + 1)) from isPauliGate_one).mono (by omega)
    · have hα2_norm : ‖α ^ 2‖ = 1 := by rw [norm_pow, hα, one_pow]
      have hα2_pow : (α ^ 2) ^ (2 ^ (m + 1)) = 1 := by
        rw [← pow_mul, mul_comm 2, ← pow_succ]; exact hpow
      have hstar_norm : ‖star α‖ = 1 := by rw [norm_star, hα]
      have heq : diagDeriv a (controlledGate (scalarGate (ι := Fin n) α hα)) =
          scalarGate (star α) hstar_norm *
            controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm) := by
        have hmul : star α * α = 1 := complex_star_mul_eq_one hα
        ext y x
        by_cases hyx : y = x
        · subst hyx
          rw [hdiag.diagDeriv_diag]
          have hadd0 : (y + a) 0 = !y 0 := by
            simp only [Pi.add_apply, ha0, bit_add]; cases y 0 <;> rfl
          simp only [controlledGate_eq_directSum, directSum_apply, MulMemClass.coe_mul,
            coe_scalarGate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
            OneMemClass.coe_one, Matrix.one_apply_eq, ↓reduceIte, hadd0]
          cases y 0
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, star_one, mul_one, pow_two]
            linear_combination -α * hmul
        · rw [hdiag.diagDeriv_isDiag a y x hyx]
          have hsc_d : IsDiagGate (scalarGate (ι := Fin (n + 1)) (star α) hstar_norm) := by
            intro u v huv; simp [huv]
          have hc_d : IsDiagGate (controlledGate (scalarGate (ι := Fin n) (α ^ 2) hα2_norm)) :=
            IsDiagGate.controlledGate (by intro u v huv; simp [huv])
          exact (hsc_d.mul hc_d y x hyx).symm
      rw [heq]
      exact (ih hα2_norm hα2_pow).scalar_mul (star α) hstar_norm

/-- Simultaneous induction for normalized diagonal gates (`U.1 0 0 = 1`):
for every `k ≥ 1`, every normalized diagonal gate `U ∈ CH_k` satisfies:
1. `U ^ (2 ^ k) = 1` (and for `k ≥ 2`, `U ^ 2 ∈ CH_{k - 1}`);
2. `controlledGate U ∈ CH_{k + 1}`. -/
theorem diag_normalized_pow_two_and_climb :
    ∀ k : ℕ, 1 ≤ k → ∀ {n : ℕ} {U : Gate n},
      IsDiagGate U → U.1 0 0 = 1 → InCliffordLevel k U →
      U ^ (2 ^ k) = 1 ∧ (2 ≤ k → InCliffordLevel (k - 1) (U ^ 2)) ∧
        InCliffordLevel (k + 1) (controlledGate U) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction m with
  | zero =>
    intro n U hdiag h0 hU
    rcases (hdiag.inCliffordLevel_one_iff h0).mp hU with ⟨b, rfl⟩
    refine ⟨?_, fun h ↦ by omega, ?_⟩
    · rw [show (2 : ℕ) ^ (0 + 1) = 2 by decide]
      ext y x
      simp only [pow_two, MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate,
        pauliString_mul_self, zero_dotProduct, bit_zero, signVal_false, Complex.ofReal_one,
        one_smul]
    · exact controlledGate_pauliString_mem_cliffordLevel_two 0 b
  | succ m ih =>
    intro n U hdiag h0 hU
    -- Step 1: decompose every discrete derivative Δ_a U = star(d(a)) • E_a with E_a normalized in
    -- CH_{m+1}
    have hderiv_mem : ∀ a : Fin n → Bool, InCliffordLevel (m + 1) (diagDeriv a U) :=
      (diag_inCliffordLevel_succ_iff (by omega) hdiag).mp hU
    have hE : ∀ a : Fin n → Bool,
        let d_a : ℂ := U.1 a a
        let hd_a : ‖d_a‖ = 1 := hdiag.norm_diag_eq_one a
        let E_a : Gate n := scalarGate d_a hd_a * diagDeriv a U
        IsDiagGate E_a ∧ E_a.1 0 0 = 1 ∧ InCliffordLevel (m + 1) E_a ∧
          d_a ^ 2 = E_a.1 a a := by
      intro a
      let d_a : ℂ := U.1 a a
      let hd_a : ‖d_a‖ = 1 := hdiag.norm_diag_eq_one a
      let E_a : Gate n := scalarGate d_a hd_a * diagDeriv a U
      have hsc_diag : IsDiagGate (scalarGate (ι := Fin n) d_a hd_a) := by
        intro y x hne; simp [hne]
      have hE_diag : IsDiagGate E_a := hsc_diag.mul (hdiag.diagDeriv_isDiag a)
      have hmul : d_a * (starRingEnd ℂ) d_a = 1 := complex_mul_conj_eq_one hd_a
      have hE0 : E_a.1 0 0 = 1 := by
        rw [hsc_diag.diag_mul (hdiag.diagDeriv_isDiag a), hdiag.diagDeriv_diag, zero_add, h0]
        simp [d_a, hmul]
      have hEa : d_a ^ 2 = E_a.1 a a := by
        rw [hsc_diag.diag_mul (hdiag.diagDeriv_isDiag a), hdiag.diagDeriv_diag,
          Cslib.BitString.add_self, h0]
        simp [d_a, pow_two]
      exact ⟨hE_diag, hE0, (hderiv_mem a).scalar_mul d_a hd_a, hEa⟩
    -- Step 2: deduce d(a)^(2^(m+2)) = 1 and U^2 ∈ CH_{m+1}
    have hpow_entry : ∀ a : Fin n → Bool, (U.1 a a) ^ (2 ^ (m + 2)) = 1 := by
      intro a
      rcases hE a with ⟨hEd, hE0, hEm, hEa⟩
      have hih := (ih hEd hE0 hEm).1
      have h1 := congrFun (congrFun (congrArg Subtype.val hih) a) a
      rw [hEd.diag_pow (2 ^ (m + 1)) a, OneMemClass.coe_one, Matrix.one_apply_eq] at h1
      rw [pow_succ', pow_mul, hEa]
      exact h1
    have hU_pow : U ^ (2 ^ (m + 2)) = 1 := by
      ext y x
      by_cases hyx : y = x
      · subst hyx
        rw [hdiag.diag_pow, hpow_entry y, OneMemClass.coe_one, Matrix.one_apply_eq]
      · rw [(hdiag.pow _ y x hyx), OneMemClass.coe_one, Matrix.one_apply_ne hyx]
    have hU2_mem : InCliffordLevel (m + 1) (U ^ 2) := by
      cases m with
      | zero =>
        -- m = 0: U ∈ CH_2, E_a ∈ CH_1, so E_a^2 = 1 and Δ_a(U^2) is scalar!
        -- Therefore x ↦ (U x x)^2 is a character of (Fin n → Bool), hence in CH_1!
        have hchar : ∀ x a : Fin n → Bool,
            (U.1 (x + a) (x + a)) ^ 2 = (U.1 x x) ^ 2 * (U.1 a a) ^ 2 := by
          intro x a
          rcases hE a with ⟨hEd, hE0, hEm, hEa⟩
          have hE2 := (ih hEd hE0 hEm).1
          have h2x := congrFun (congrFun (congrArg Subtype.val hE2) x) x
          rw [show (2 : ℕ) ^ (0 + 1) = 2 by decide] at h2x
          rw [hEd.diag_pow 2 x, OneMemClass.coe_one, Matrix.one_apply_eq] at h2x
          have hsc_diag : IsDiagGate (scalarGate (ι := Fin n) (U.1 a a)
              (hdiag.norm_diag_eq_one a)) := by
            intro u v huv; simp [huv]
          rw [hsc_diag.diag_mul (hdiag.diagDeriv_isDiag a), hdiag.diagDeriv_diag] at h2x
          simp only [coe_scalarGate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
            mul_one] at h2x
          have hnorm_xa : U.1 (x + a) (x + a) * star (U.1 (x + a) (x + a)) = 1 :=
            complex_mul_star_eq_one (hdiag.norm_diag_eq_one (x + a))
          have hsq_xa : (U.1 (x + a) (x + a)) ^ 2 * (star (U.1 (x + a) (x + a))) ^ 2 = 1 := by
            rw [← mul_pow, hnorm_xa, one_pow]
          linear_combination -(U.1 (x + a) (x + a)) ^ 2 * h2x +
            (U.1 x x) ^ 2 * (U.1 a a) ^ 2 * hsq_xa
        -- Each basis vector e_i has (U e_i e_i)^2 = ±1
        have hpm : ∀ a : Fin n → Bool, (U.1 a a) ^ 2 = 1 ∨ (U.1 a a) ^ 2 = -1 := by
          intro a
          have h4 := hpow_entry a
          have hsq : ((U.1 a a) ^ 2) ^ 2 = 1 := by
            rw [← pow_mul]; exact h4
          exact sq_eq_one_iff.mp hsq
        classical
        let b : Fin n → Bool := fun i ↦
          decide ((U.1 (Pi.single i true) (Pi.single i true)) ^ 2 = -1)
        have hsingle : ∀ i : Fin n,
            (U.1 (Pi.single i true) (Pi.single i true)) ^ 2 = (signVal (b i) : ℂ) := by
          intro i
          rcases hpm (Pi.single i true) with h1 | hm1
          · have hne : (1 : ℂ) ≠ -1 := by norm_num
            have hb : b i = false := by simp [b, h1, hne]
            simp [hb, signVal_false, h1]
          · have hb : b i = true := by simp [b, hm1]
            simp [hb, signVal_true, hm1]
        have heq_char : ∀ x : Fin n → Bool, (U.1 x x) ^ 2 = (signVal (b ⬝ᵥ x) : ℂ) := by
          intro x
          have hdecomp : x = ∑ i : Fin n, if x i then Pi.single i true else 0 := by
            ext j
            rw [Finset.sum_apply, Finset.sum_eq_single j]
            · cases x j <;> simp [bit_zero]
            · intro i _ hij; cases x i <;> simp [Pi.single_eq_of_ne (Ne.symm hij)]
            · simp
          have hsum_char : ∀ s : Finset (Fin n),
              (U.1 (∑ i ∈ s, if x i then Pi.single i true else 0)
                (∑ i ∈ s, if x i then Pi.single i true else 0)) ^ 2 =
              ∏ i ∈ s, (signVal (b i && x i) : ℂ) := by
            intro s
            induction s using Finset.induction with
            | empty => simp [h0]
            | insert i t hit ihs =>
              rw [Finset.sum_insert hit, Finset.prod_insert hit, hchar, ihs]
              congr 1
              cases hx : x i
              · simp [h0, signVal_false]
              · simp [hsingle i]
          conv_lhs => rw [hdecomp]
          rw [hsum_char Finset.univ]
          have hprod : ∀ s : Finset (Fin n),
              (∏ i ∈ s, (signVal (b i && x i) : ℂ)) =
              (signVal (∑ i ∈ s, b i * x i) : ℂ) := by
            intro s
            induction s using Finset.induction with
            | empty => simp [bit_zero, signVal_false]
            | insert i t hit iht =>
              rw [Finset.prod_insert hit, Finset.sum_insert hit, iht]
              simp only [bit_add, bit_mul, signVal_xor]
              push_cast
              rfl
          exact hprod Finset.univ
        refine ⟨1, 0, b, by norm_num, ?_⟩
        ext y x
        by_cases hyx : y = x
        · subst hyx
          rw [hdiag.diag_pow 2 y, heq_char y]
          simp [pauliString_apply]
        · rw [hdiag.pow 2 y x hyx]
          simp [pauliString_apply, Ne.symm hyx]
      | succ r =>
        rw [diag_inCliffordLevel_succ_iff (by omega) (hdiag.pow 2)]
        intro a
        rcases hE a with ⟨hEd, hE0, hEm, _⟩
        have hE2 := (ih hEd hE0 hEm).2.1 (by omega)
        have hderiv_sq : diagDeriv a (U ^ 2) =
            scalarGate ((star (U.1 a a)) ^ 2)
              (by rw [norm_pow, norm_star, hdiag.norm_diag_eq_one, one_pow]) *
              (scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) * diagDeriv a U) ^ 2 := by
          have hmul : star (U.1 a a) * U.1 a a = 1 :=
            complex_star_mul_eq_one (hdiag.norm_diag_eq_one a)
          have hmul2 : U.1 a a * U.1 a a * (star (U.1 a a) * star (U.1 a a)) = 1 := by
            calc U.1 a a * U.1 a a * (star (U.1 a a) * star (U.1 a a))
                = (star (U.1 a a) * U.1 a a) * (star (U.1 a a) * U.1 a a) := by ring
              _ = 1 := by rw [hmul, mul_one]
          rw [pow_two, hdiag.diagDeriv_mul hdiag]
          ext y x
          simp only [MulMemClass.coe_mul, coe_scalarGate, pow_two, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, smul_smul, hmul2, one_smul]
        rw [hderiv_sq]
        exact hE2.scalar_mul _ _
    -- Step 3: climb to controlledGate U ∈ CH_{m+3}
    have hclimb : InCliffordLevel (m + 3) (controlledGate U) := by
      rw [diag_inCliffordLevel_succ_iff (by omega) hdiag.controlledGate]
      intro c
      cases hc0 : c 0
      · -- Shift on target qubits only: Δ_{(0, a)} C(U) = C(Δ_a U)
        let a := Fin.tail c
        rcases hE a with ⟨hEd, hE0, hEm, _⟩
        have hCE := (ih hEd hE0 hEm).2.2
        have hd_star_norm : ‖star (U.1 a a)‖ = 1 := by
          rw [norm_star, hdiag.norm_diag_eq_one]
        have hd_star_pow : (star (U.1 a a)) ^ (2 ^ (m + 2)) = 1 := by
          rw [← star_pow, hpow_entry a, star_one]
        have hCstar : InCliffordLevel (m + 2)
            (controlledGate (scalarGate (ι := Fin n) (star (U.1 a a)) hd_star_norm)) :=
          controlledGate_scalarGate_mem_cliffordLevel (by omega) hd_star_norm hd_star_pow
        have heq : diagDeriv c (controlledGate U) =
            controlledGate (scalarGate (ι := Fin n) (star (U.1 a a)) hd_star_norm) *
              controlledGate (scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) *
                diagDeriv a U) := by
          have hsc : scalarGate (ι := Fin n) (star (U.1 a a)) hd_star_norm *
              scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) = 1 := by
            ext u v
            simp only [MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
              Matrix.smul_apply, smul_eq_mul, OneMemClass.coe_one, RCLike.star_def]
            rw [← mul_assoc, complex_conj_mul_eq_one (hdiag.norm_diag_eq_one a), one_mul]
          rw [controlledGate_mul, ← mul_assoc, hsc, one_mul]
          ext y x
          by_cases hyx : y = x
          · subst hyx
            rw [hdiag.controlledGate.diagDeriv_diag]
            have hadd0 : (y + c) 0 = y 0 := by simp [hc0, bit_add]
            have haddt : Fin.tail (y + c) = Fin.tail y + a := by ext i; rfl
            simp only [controlledGate_eq_directSum, directSum_apply, ↓reduceIte,
              OneMemClass.coe_one, Matrix.one_apply_eq, hadd0, haddt]
            cases y 0
            · simp
            · exact (hdiag.diagDeriv_diag a (Fin.tail y)).symm
          · rw [hdiag.controlledGate.diagDeriv_isDiag c y x hyx,
              (hdiag.diagDeriv_isDiag a).controlledGate y x hyx]
        rw [heq]
        have hd1 : IsDiagGate (controlledGate (scalarGate (ι := Fin n)
            (star (U.1 a a)) hd_star_norm)) :=
          IsDiagGate.controlledGate (by intro u v huv; simp [huv])
        exact hd1.inCliffordLevel_mul hEd.controlledGate hCstar hCE
      · -- Shift flips control bit: Δ_{(1, a)} C(U) = (I ⊗ X^a U⁻¹ X^a) * C(U^2 * (Δ_a U)⁻¹)
        let a := Fin.tail c
        let W : Gate n := pauliStringGate a 0 * U⁻¹ * pauliStringGate a 0
        have hXsq : pauliStringGate a 0 * pauliStringGate a 0 = 1 := by
          ext u v
          simp only [MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate,
            pauliString_mul_self, dotProduct_zero, bit_zero, signVal_false, Complex.ofReal_one,
            one_smul]
        have hW_diag : IsDiagGate W := by
          have heq : W = U⁻¹ * diagDeriv a U := by
            simp only [W, diagDeriv, mul_assoc]
            rw [← mul_assoc U⁻¹, inv_mul_cancel, one_mul]
          rw [heq]; exact hdiag.inv.mul (hdiag.diagDeriv_isDiag a)
        have hW_mem : InCliffordLevel (m + 2) W := by
          have hinv_pauli : (pauliStringGate a 0)⁻¹ = pauliStringGate a 0 :=
            inv_eq_of_mul_eq_one_right hXsq
          have heq : W = pauliStringGate a 0 * U⁻¹ * (pauliStringGate a 0)⁻¹ := by
            rw [hinv_pauli]
          rw [heq]
          exact (hdiag.inCliffordLevel_inv hU).conj_clifford
            (isPauliGate_pauliStringGate a 0).inCliffordLevel_two
        have hU2_0 : (U ^ 2).1 0 0 = 1 := by
          rw [hdiag.diag_pow 2 0, h0, one_pow]
        have hCU2 : InCliffordLevel (m + 2) (controlledGate (U ^ 2)) :=
          (ih (hdiag.pow 2) hU2_0 hU2_mem).2.2
        rcases hE a with ⟨hEd, hE0, hEm, _⟩
        have hCEinv : InCliffordLevel (m + 2)
            (controlledGate (scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) *
              diagDeriv a U)⁻¹) := by
          rw [← controlledGate_inv]
          exact hEd.controlledGate.inCliffordLevel_inv (ih hEd hE0 hEm).2.2
        have hCd : InCliffordLevel (m + 2)
            (controlledGate (scalarGate (ι := Fin n) (U.1 a a)
              (hdiag.norm_diag_eq_one a))) :=
          controlledGate_scalarGate_mem_cliffordLevel (by omega)
            (hdiag.norm_diag_eq_one a) (hpow_entry a)
        have heq : diagDeriv c (controlledGate U) =
            onTailGate W *
              (controlledGate (U ^ 2) *
                (controlledGate (scalarGate (ι := Fin n) (U.1 a a)
                  (hdiag.norm_diag_eq_one a)) *
                 controlledGate (scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) *
                  diagDeriv a U)⁻¹)) := by
          have hW_entry : ∀ u : Fin n → Bool,
              W.1 u u = star (U.1 (u + a) (u + a)) := by
            intro u
            have hWeq : W = U⁻¹ * diagDeriv a U := by
              simp only [W, diagDeriv, mul_assoc]
              rw [← mul_assoc U⁻¹, inv_mul_cancel, one_mul]
            rw [hWeq, hdiag.inv.diag_mul (hdiag.diagDeriv_isDiag a), IsDiagGate.diag_inv,
              hdiag.diagDeriv_diag]
            have hmul : star (U.1 u u) * U.1 u u = 1 :=
              complex_star_mul_eq_one (hdiag.norm_diag_eq_one u)
            linear_combination star (U.1 (u + a) (u + a)) * hmul
          have hsimp_rhs :
              controlledGate (scalarGate (ι := Fin n) (U.1 a a)
                  (hdiag.norm_diag_eq_one a)) *
              controlledGate (scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) *
                  diagDeriv a U)⁻¹ =
              controlledGate (diagDeriv a U)⁻¹ := by
            rw [controlledGate_mul]
            congr 1
            apply mul_inv_eq_of_eq_mul
            have hcomm : (diagDeriv a U)⁻¹ * scalarGate (ι := Fin n) (U.1 a a)
                (hdiag.norm_diag_eq_one a) =
                scalarGate (U.1 a a) (hdiag.norm_diag_eq_one a) * (diagDeriv a U)⁻¹ :=
              (hdiag.diagDeriv_isDiag a).inv.commute (fun u v huv ↦ by simp [huv])
            rw [← mul_assoc, hcomm, mul_assoc, inv_mul_cancel, mul_one]
          rw [hsimp_rhs, controlledGate_mul]
          ext y x
          by_cases hyx : y = x
          · subst hyx
            rw [hdiag.controlledGate.diagDeriv_diag]
            have hadd0 : (y + c) 0 = !y 0 := by
              simp only [Pi.add_apply, hc0, bit_add]; cases y 0 <;> rfl
            have haddt : Fin.tail (y + c) = Fin.tail y + a := by ext i; rfl
            have h1 : IsDiagGate (onTailGate W) := by
              rw [onTailGate_eq_directSum]; exact hW_diag.directSum hW_diag
            have h2 : IsDiagGate (controlledGate (U ^ 2 * (diagDeriv a U)⁻¹)) :=
              ((hdiag.pow 2).mul (hdiag.diagDeriv_isDiag a).inv).controlledGate
            rw [h1.diag_mul h2]
            simp only [onTailGate_eq_directSum, controlledGate_eq_directSum, directSum_apply,
              ↓reduceIte, OneMemClass.coe_one, Matrix.one_apply_eq, hadd0, haddt]
            cases y 0
            · simp [hW_entry]
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, star_one, mul_one]
              rw [hW_entry, (hdiag.pow 2).diag_mul (hdiag.diagDeriv_isDiag a).inv,
                hdiag.diag_pow 2, IsDiagGate.diag_inv, hdiag.diagDeriv_diag, star_mul', star_star]
              have hmul_u : U.1 (Fin.tail y) (Fin.tail y) *
                  star (U.1 (Fin.tail y) (Fin.tail y)) = 1 :=
                complex_mul_star_eq_one (hdiag.norm_diag_eq_one (Fin.tail y))
              have hmul_ua : star (U.1 (Fin.tail y + a) (Fin.tail y + a)) *
                  U.1 (Fin.tail y + a) (Fin.tail y + a) = 1 :=
                complex_star_mul_eq_one (hdiag.norm_diag_eq_one (Fin.tail y + a))
              linear_combination
                -U.1 (Fin.tail y) (Fin.tail y) * hmul_u *
                  star (U.1 (Fin.tail y + a) (Fin.tail y + a)) *
                  U.1 (Fin.tail y + a) (Fin.tail y + a) -
                U.1 (Fin.tail y) (Fin.tail y) * hmul_ua
          · have h1 : IsDiagGate (onTailGate W) := by
              rw [onTailGate_eq_directSum]; exact hW_diag.directSum hW_diag
            have h2 : IsDiagGate (controlledGate (U ^ 2 * (diagDeriv a U)⁻¹)) :=
              ((hdiag.pow 2).mul (hdiag.diagDeriv_isDiag a).inv).controlledGate
            rw [hdiag.controlledGate.diagDeriv_isDiag c y x hyx, (h1.mul h2) y x hyx]
        rw [heq]
        have h1 : IsDiagGate (onTailGate W) := by
          rw [onTailGate_eq_directSum]; exact hW_diag.directSum hW_diag
        have h2 : IsDiagGate (controlledGate (U ^ 2)) := (hdiag.pow 2).controlledGate
        have h3 : IsDiagGate (controlledGate (scalarGate (ι := Fin n) (U.1 a a)
            (hdiag.norm_diag_eq_one a))) :=
          IsDiagGate.controlledGate (by intro u v huv; simp [huv])
        have h4 : IsDiagGate (controlledGate (scalarGate (U.1 a a)
            (hdiag.norm_diag_eq_one a) * diagDeriv a U)⁻¹) := hEd.inv.controlledGate
        exact h1.inCliffordLevel_mul (h2.mul (h3.mul h4)) hW_mem.onTailGate
          (h2.inCliffordLevel_mul (h3.mul h4) hCU2 (h3.inCliffordLevel_mul h4 hCd hCEinv))
    exact ⟨hU_pow, fun _ ↦ hU2_mem, hclimb⟩

/-- Every normalized diagonal gate `U ∈ CH_k` (`1 ≤ k`) has order dividing `2 ^ k`. -/
theorem diag_normalized_pow_two_eq_one {k : ℕ} (hk : 1 ≤ k) {U : Gate n} (hdiag : IsDiagGate U)
    (h0 : U.1 0 0 = 1) (hU : InCliffordLevel k U) :
    U ^ (2 ^ k) = 1 :=
  (diag_normalized_pow_two_and_climb k hk hdiag h0 hU).1

/-- Adding a control to any normalized diagonal gate `U ∈ CH_k` (`1 ≤ k`) produces a gate in
$\mathcal{CH}_{k + 1}$ (Section 3, `main.tex:296`). -/
theorem controlledGate_diag_climb {k : ℕ} (hk : 1 ≤ k) {U : Gate n} (hdiag : IsDiagGate U)
    (h0 : U.1 0 0 = 1) (hU : InCliffordLevel k U) :
    InCliffordLevel (k + 1) (controlledGate U) :=
  (diag_normalized_pow_two_and_climb k hk hdiag h0 hU).2.2

/-- Lower bound for diagonal climbing: if a normalized diagonal gate `U` is not in
$\mathcal{CH}_{k - 1}$ (with `U ≠ 1` when `k = 1`), then ${\bf C}(U) \notin \mathcal{CH}_k$. -/
theorem controlledGate_diag_not_mem_cliffordLevel {k : ℕ} (hk : 1 ≤ k) {U : Gate n}
    (hdiag : IsDiagGate U) (h0 : U.1 0 0 = 1)
    (hnot : if k = 1 then U ≠ 1 else ¬ InCliffordLevel (k - 1) U) :
    ¬ InCliffordLevel k (controlledGate U) := by
  intro hCU
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp only [↓reduceIte] at hnot
      rw [controlledGate_eq_directSum] at hCU
      rcases (directSum_mem_cliffordLevel_one_iff 1 U).mp hCU with ⟨h1 | hm1, _, _⟩
      · exact hnot h1.symm
      · have h00 := congrFun (congrFun (congrArg Subtype.val hm1) 0) 0
        simp [h0] at h00
        norm_num at h00
    | succ r =>
      have hne1 : r + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, Nat.add_sub_cancel] at hnot
      have hderiv : InCliffordLevel (r + 1) (diagDeriv (Fin.cons true 0) (controlledGate U)) :=
        (diag_inCliffordLevel_succ_iff (by omega) hdiag.controlledGate).mp hCU (Fin.cons true 0)
      have heq : diagDeriv (Fin.cons true 0) (controlledGate U) = directSum U⁻¹ U := by
        ext y x
        by_cases hyx : y = x
        · subst hyx
          rw [hdiag.controlledGate.diagDeriv_diag]
          have hadd0 : (y + Fin.cons (α := fun _ ↦ Bool) true (0 : Fin n → Bool)) 0 = !y 0 := by
            simp only [Pi.add_apply, Fin.cons_zero, bit_add]; cases y 0 <;> rfl
          have haddt : Fin.tail (y + Fin.cons (α := fun _ ↦ Bool) true (0 : Fin n → Bool)) =
              Fin.tail y := by
            ext i; simp [Fin.tail, bit_zero, bit_add]
          simp only [controlledGate_eq_directSum, directSum_apply, ↓reduceIte, OneMemClass.coe_one,
            Matrix.one_apply_eq, hadd0, haddt]
          cases y 0
          · simp [IsDiagGate.diag_inv]
          · simp
        · rw [hdiag.controlledGate.diagDeriv_isDiag _ y x hyx,
            (hdiag.inv.directSum hdiag) y x hyx]
      rw [heq] at hderiv
      exact hnot (inCliffordLevel_of_directSum hderiv).2

/-- **Necessity and sufficiency for diagonal gates (Section 3, `main.tex:296`)**:
for any diagonal unitary gate `U : Gate n`, ${\bf C}(U) \in \mathcal{CH}$ if and only if
$U \in \mathcal{CH}$ and $U$ has order dividing $2^m$ for some $m \in \mathbb{N}$
(equivalently, exact order $2^r$ for some $r \in \mathbb{N}$). -/
theorem controlledGate_diag_iff {U : Gate n} (hdiag : IsDiagGate U) :
    InCliffordHierarchy (controlledGate U) ↔
      InCliffordHierarchy U ∧ ∃ m : ℕ, U ^ (2 ^ m) = 1 := by
  constructor
  · intro h
    rcases exists_pow_two_eq_one_of_controlledGate_inCliffordHierarchy h with ⟨m, _, hm⟩
    exact ⟨inCliffordHierarchy_of_controlledGate h, ⟨m, hm⟩⟩
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    let α : ℂ := U.1 0 0
    have hα : ‖α‖ = 1 := hdiag.norm_diag_eq_one 0
    have hα_pow : α ^ (2 ^ m) = 1 := by
      have h00 := congrFun (congrFun (congrArg Subtype.val hm) 0) 0
      rwa [hdiag.diag_pow (2 ^ m) 0, OneMemClass.coe_one, Matrix.one_apply_eq] at h00
    let U' : Gate n := scalarGate (star α) (by rw [norm_star, hα]) * U
    have hsc_diag : IsDiagGate (scalarGate (ι := Fin n) (star α) (by rw [norm_star, hα])) := by
      intro y x hne; simp [hne]
    have hU'_diag : IsDiagGate U' := hsc_diag.mul hdiag
    have hU'0 : U'.1 0 0 = 1 := by
      rw [hsc_diag.diag_mul hdiag]
      simp only [coe_scalarGate, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        RCLike.star_def]
      exact complex_conj_mul_eq_one hα
    have hU'_mem : InCliffordLevel k U' := hk.scalar_mul (star α) (by rw [norm_star, hα])
    have hCU' : InCliffordLevel (k + 1) (controlledGate U') :=
      controlledGate_diag_climb hk.pos hU'_diag hU'0 hU'_mem
    let m' := max m 1
    have hα_pow' : α ^ (2 ^ m') = 1 := by
      have hle : m ≤ m' := le_max_left m 1
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, pow_add, pow_mul, hα_pow, one_pow]
    have hCα : InCliffordLevel m' (controlledGate (scalarGate (ι := Fin n) α hα)) :=
      controlledGate_scalarGate_mem_cliffordLevel (le_max_right m 1) hα hα_pow'
    have hfac : controlledGate U =
        controlledGate (scalarGate (ι := Fin n) α hα) * controlledGate U' := by
      rw [controlledGate_mul]
      congr 1
      ext y x
      simp only [U', MulMemClass.coe_mul, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_apply, smul_eq_mul, RCLike.star_def]
      rw [← mul_assoc, complex_mul_conj_eq_one hα, one_mul]
    let L := max (k + 1) m'
    refine ⟨L, ?_⟩
    rw [hfac]
    have hCα_diag : IsDiagGate (controlledGate (scalarGate (ι := Fin n) α hα)) :=
      IsDiagGate.controlledGate (by intro y x hne; simp [hne])
    exact hCα_diag.inCliffordLevel_mul hU'_diag.controlledGate
      (hCα.mono (le_max_right _ _)) (hCU'.mono (le_max_left _ _))

end DiagonalHierarchy

end Papers.arxiv_2410_04711
