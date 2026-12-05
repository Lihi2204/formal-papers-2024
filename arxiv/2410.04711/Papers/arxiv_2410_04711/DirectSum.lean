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

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2410_04711.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Block-Diagonal Direct Sums, Controlled Gates, and Tensor Embeddings

This module defines block-diagonal direct sums $U_1 \oplus U_2$, controlled unitaries
${\bf C}(U) = I \oplus U$, tail embeddings $I \otimes U$, single-control Pauli gates
$X \otimes I$ and $Z \otimes I$, and bipartite tensor products `tensorFirstTail` on
`Cslib.Quantum.Gate (n + 1)` for `arXiv:2410.04711` (*Controlled Gates in the Clifford
Hierarchy*, Jonas T. Anderson and Matthew Weippert).

## Main definitions

* `Papers.arxiv_2410_04711.directSum`: block-diagonal direct sum $U_1 \oplus U_2$.
* `Papers.arxiv_2410_04711.controlledGate`: controlled-$U$ gate ${\bf C}(U) = I \oplus U$.
* `Papers.arxiv_2410_04711.onTailGate`: $I_2 \otimes U = U \oplus U$.
* `Papers.arxiv_2410_04711.xFirstGate`, `Papers.arxiv_2410_04711.zFirstGate`:
  $X \otimes I^{\otimes n}$ and $Z \otimes I^{\otimes n}$.
* `Papers.arxiv_2410_04711.tensorFirstTail`: $A \otimes B$ for a 1-qubit gate $A$ and an
  `n`-qubit gate $B$.

## Main results

* `Papers.arxiv_2410_04711.blockDiagMatrix_mem_unitaryGroup_iff`: $M_1 \oplus M_2$ is unitary
  if and only if both $M_1$ and $M_2$ are unitary.
* `Papers.arxiv_2410_04711.controlledGate_one_eq`: `controlledGate V` coincides identically
  with `Cslib.Quantum.Gate.controlled V`.
* `Papers.arxiv_2410_04711.xFirstGate_mul_directSum`:
  $(X \otimes I)(U_1 \oplus U_2) = (U_2 \oplus U_1)(X \otimes I)$.
* `Papers.arxiv_2410_04711.InCliffordLevel.onTailGate`,
  `Papers.arxiv_2410_04711.InCliffordLevel.tensorFirstTail_clifford`: tensor preservation of
  the Clifford hierarchy.
-/

public section

namespace Papers.arxiv_2410_04711

open Matrix Cslib.Quantum Cslib.BitString

section DirectSumAndControlled

variable {n : ℕ}

private lemma sum_fin_succ_bool {α : Type*} [AddCommMonoid α] (f : (Fin (n + 1) → Bool) → α) :
    ∑ z : Fin (n + 1) → Bool, f z =
      (∑ w : Fin n → Bool, f (Fin.cons false w)) + (∑ w : Fin n → Bool, f (Fin.cons true w)) := by
  let eqv : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) := Fin.consEquiv (fun _ ↦ Bool)
  rw [← Fintype.sum_equiv eqv (fun p ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private lemma bool_add_eq_xor (a b : Bool) : a + b = (a ^^ b) := by
  cases a <;> cases b <;> decide

private lemma fin_cons_add_iff (y x : Fin (n + 1) → Bool) (c : Bool) (a : Fin n → Bool) :
    (x = y + Fin.cons c a) ↔ (x 0 = (y 0 ^^ c) ∧ Fin.tail x = Fin.tail y + a) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congrFun h 0
      simpa [bool_add_eq_xor] using h0
    · ext i
      have hi := congrFun h i.succ
      simpa [Fin.tail] using hi
  · rintro ⟨h0, ht⟩
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [bool_add_eq_xor] using h0
    · have hj := congrFun ht j
      simpa [Fin.tail] using hj

/-- Block-diagonal direct sum $U_1 \oplus U_2 = |0\rangle\langle 0| \otimes U_1 +
|1\rangle\langle 1| \otimes U_2$ of two `n`-qubit unitary gates, acting on `n + 1` qubits with
qubit `0` selecting the block. -/
noncomputable def directSum (U₁ U₂ : Gate n) : Gate (n + 1) :=
  ⟨Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 then (U₂ : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
        else (U₁ : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 : U₁.1 * star U₁.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U₁.2
    have h2 : U₂.1 * star U₂.1 = 1 := Matrix.mem_unitaryGroup_iff.mp U₂.2
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [sum_fin_succ_bool]
    simp only [Fin.cons_zero, Fin.tail_cons]
    cases hy : y 0 <;> cases hx : x 0
    · simp only [↓reduceIte, Bool.false_eq_true, star_zero, mul_zero,
        Finset.sum_const_zero, add_zero]
      have hentry := congrFun (congrFun h1 (Fin.tail y)) (Fin.tail x)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
      rw [hentry]
      have hiff : Fin.tail y = Fin.tail x ↔ y = x := by
        constructor
        · intro ht
          ext i
          refine Fin.cases ?_ (fun j ↦ congrFun ht j) i
          rw [hy, hx]
        · intro heq; rw [heq]
      simp [hiff]
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
      have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; exact Bool.noConfusion hy
      simp [hne]
    · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add]
      have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; exact Bool.noConfusion hy
      simp [hne]
    · simp only [Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero,
        Finset.sum_const_zero, zero_add]
      have hentry := congrFun (congrFun h2 (Fin.tail y)) (Fin.tail x)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hentry
      rw [hentry]
      have hiff : Fin.tail y = Fin.tail x ↔ y = x := by
        constructor
        · intro ht
          ext i
          refine Fin.cases ?_ (fun j ↦ congrFun ht j) i
          rw [hy, hx]
        · intro heq; rw [heq]
      simp [hiff]⟩

@[simp]
theorem directSum_apply (U₁ U₂ : Gate n) (y x : Fin (n + 1) → Bool) :
    (directSum U₁ U₂ : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U₂ : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
        else (U₁ : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
      else 0 := by rfl

/-- A block-diagonal matrix `M₁ ⊕ M₂` is unitary iff both blocks `M₁` and `M₂` are unitary
(Section 2, opening remark). -/
theorem blockDiagMatrix_mem_unitaryGroup_iff (M₁ M₂ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (Matrix.of fun y x : Fin (n + 1) → Bool ↦
      if y 0 = x 0 then
        if x 0 then M₂ (Fin.tail y) (Fin.tail x) else M₁ (Fin.tail y) (Fin.tail x)
      else 0) ∈ Matrix.unitaryGroup (Fin (n + 1) → Bool) ℂ ↔
    M₁ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ ∧ M₂ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  constructor
  · intro hM
    rw [Matrix.mem_unitaryGroup_iff] at hM
    constructor
    · rw [Matrix.mem_unitaryGroup_iff]
      ext u v
      have h := congrFun (congrFun hM (Fin.cons false u)) (Fin.cons false v)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
        sum_fin_succ_bool, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.false_eq_true,
        star_zero, mul_zero, Finset.sum_const_zero, add_zero] at h
      have hiff : (Fin.cons false u : Fin (n + 1) → Bool) = Fin.cons false v ↔ u = v :=
        ⟨fun heq ↦ by simpa using congrArg Fin.tail heq, fun heq ↦ by rw [heq]⟩
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hiff] using h
    · rw [Matrix.mem_unitaryGroup_iff]
      ext u v
      have h := congrFun (congrFun hM (Fin.cons true u)) (Fin.cons true v)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.of_apply, Matrix.one_apply,
        sum_fin_succ_bool, Fin.cons_zero, Fin.tail_cons, ↓reduceIte, Bool.true_eq_false,
        star_zero, mul_zero, Finset.sum_const_zero, zero_add] at h
      have hiff : (Fin.cons true u : Fin (n + 1) → Bool) = Fin.cons true v ↔ u = v :=
        ⟨fun heq ↦ by simpa using congrArg Fin.tail heq, fun heq ↦ by rw [heq]⟩
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, hiff] using h
  · rintro ⟨h1, h2⟩
    exact (directSum ⟨M₁, h1⟩ ⟨M₂, h2⟩).2

theorem directSum_cons_false_false (U₁ U₂ : Gate n) (u v : Fin n → Bool) :
    (directSum U₁ U₂ : Matrix _ _ ℂ) (Fin.cons false u : Fin (n + 1) → Bool)
        (Fin.cons false v : Fin (n + 1) → Bool) =
      (U₁ : Matrix _ _ ℂ) u v := by
  simp

theorem directSum_cons_true_true (U₁ U₂ : Gate n) (u v : Fin n → Bool) :
    (directSum U₁ U₂ : Matrix _ _ ℂ) (Fin.cons true u : Fin (n + 1) → Bool)
        (Fin.cons true v : Fin (n + 1) → Bool) =
      (U₂ : Matrix _ _ ℂ) u v := by
  simp

@[simp]
theorem directSum_one_one : directSum (1 : Gate n) (1 : Gate n) = 1 := by
  ext y x
  change (directSum (1 : Gate n) 1).1 y x =
    (1 : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ) y x
  simp only [directSum_apply, OneMemClass.coe_one, Matrix.one_apply]
  cases hy : y 0 <;> cases hx : x 0
  · have hiff : Fin.tail y = Fin.tail x ↔ y = x :=
      ⟨fun ht ↦ by ext i; refine Fin.cases (by rw [hy, hx]) (fun j ↦ congrFun ht j) i,
       fun heq ↦ by rw [heq]⟩
    simp [hiff]
  · have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; exact Bool.noConfusion hy
    simp [hne]
  · have hne : y ≠ x := fun h ↦ by rw [h, hx] at hy; exact Bool.noConfusion hy
    simp [hne]
  · have hiff : Fin.tail y = Fin.tail x ↔ y = x :=
      ⟨fun ht ↦ by ext i; refine Fin.cases (by rw [hy, hx]) (fun j ↦ congrFun ht j) i,
       fun heq ↦ by rw [heq]⟩
    simp [hiff]

@[simp]
theorem directSum_mul (U₁ U₂ V₁ V₂ : Gate n) :
    directSum U₁ U₂ * directSum V₁ V₂ = directSum (U₁ * V₁) (U₂ * V₂) := by
  ext y x
  change ((directSum U₁ U₂).1 * (directSum V₁ V₂).1) y x = _
  rw [Matrix.mul_apply, sum_fin_succ_bool]
  simp only [directSum_apply, Fin.cons_zero, Fin.tail_cons]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Matrix.mul_apply]

@[simp]
theorem directSum_inv (U₁ U₂ : Gate n) :
    (directSum U₁ U₂)⁻¹ = directSum U₁⁻¹ U₂⁻¹ := by
  ext y x
  change star ((directSum U₁ U₂ : Matrix _ _ ℂ) x y) = _
  simp only [directSum_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [Matrix.star_apply]

@[simp]
theorem directSum_pow (U₁ U₂ : Gate n) (m : ℕ) :
    (directSum U₁ U₂) ^ m = directSum (U₁ ^ m) (U₂ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, pow_succ, ih, directSum_mul]

theorem directSum_eq_iff {U₁ U₂ V₁ V₂ : Gate n} :
    directSum U₁ U₂ = directSum V₁ V₂ ↔ U₁ = V₁ ∧ U₂ = V₂ := by
  constructor
  · intro h
    constructor <;> (ext u v)
    · have h0 := congrFun (congrFun (congrArg Subtype.val h) (Fin.cons false u)) (Fin.cons false v)
      simpa using h0
    · have h1 := congrFun (congrFun (congrArg Subtype.val h) (Fin.cons true u)) (Fin.cons true v)
      simpa using h1
  · rintro ⟨rfl, rfl⟩; rfl

/-- The controlled-$U$ gate ${\bf C}(U) = |0\rangle\langle 0| \otimes I +
|1\rangle\langle 1| \otimes U = I \oplus U$ on `n + 1` qubits (Section 1.1). -/
noncomputable def controlledGate (U : Gate n) : Gate (n + 1) :=
  directSum 1 U

/-- Characterization of `controlledGate U` as `directSum 1 U`. -/
theorem controlledGate_eq_directSum (U : Gate n) : controlledGate U = directSum 1 U := by rfl

@[simp]
theorem controlledGate_apply (U : Gate n) (y x : Fin (n + 1) → Bool) :
    (controlledGate U : Matrix _ _ ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (U : Matrix _ _ ℂ) (Fin.tail y) (Fin.tail x)
        else (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (Fin.tail y) (Fin.tail x)
      else 0 := by rfl

@[simp]
theorem controlledGate_one : controlledGate (1 : Gate n) = 1 :=
  directSum_one_one

@[simp]
theorem controlledGate_mul (U V : Gate n) :
    controlledGate U * controlledGate V = controlledGate (U * V) := by
  simp [controlledGate]

@[simp]
theorem controlledGate_inv (U : Gate n) :
    (controlledGate U)⁻¹ = controlledGate U⁻¹ := by
  simp [controlledGate]

@[simp]
theorem controlledGate_pow (U : Gate n) (m : ℕ) :
    (controlledGate U) ^ m = controlledGate (U ^ m) := by
  simp [controlledGate]

/-- On single-qubit gates `V : Gate 1`, `controlledGate V` coincides identically with
`Cslib.Quantum.Gate.controlled V`. -/
theorem controlledGate_one_eq (V : Gate 1) :
    controlledGate V = Gate.controlled V := by
  ext y x
  simp only [controlledGate_apply, Gate.controlled_apply, Matrix.one_apply]
  have htail : ∀ z : Fin 2 → Bool, Fin.tail z = fun _ : Fin 1 ↦ z 1 := fun z ↦ by
    ext i; fin_cases i; rfl
  rw [htail y, htail x]
  have hiff : ((fun _ : Fin 1 ↦ y 1) = (fun _ : Fin 1 ↦ x 1)) ↔ y 1 = x 1 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  by_cases h0 : y 0 = x 0
  · cases hx0 : x 0 <;> simp [h0, hx0, hiff]
  · simp [h0]

/-- The gate $I_2 \otimes U = U \oplus U$ acting as `U` on the tail `n` qubits. -/
noncomputable def onTailGate (U : Gate n) : Gate (n + 1) :=
  directSum U U

/-- Characterization of `onTailGate U` as `directSum U U`. -/
theorem onTailGate_eq_directSum (U : Gate n) : onTailGate U = directSum U U := by rfl

/-- The Pauli gate $X \otimes I^{\otimes n}$ acting as $X$ on the control qubit `0`. -/
noncomputable def xFirstGate (n : ℕ) : Gate (n + 1) :=
  pauliStringGate (Fin.cons true (0 : Fin n → Bool)) 0

/-- Characterization of `xFirstGate n` as a Pauli string gate. -/
theorem xFirstGate_eq_pauliString (n : ℕ) :
    xFirstGate n = pauliStringGate (Fin.cons true (0 : Fin n → Bool)) 0 := by rfl

/-- The Pauli gate $Z \otimes I^{\otimes n}$ acting as $Z$ on the control qubit `0`. -/
noncomputable def zFirstGate (n : ℕ) : Gate (n + 1) :=
  pauliStringGate 0 (Fin.cons true (0 : Fin n → Bool))

/-- Characterization of `zFirstGate n` as a Pauli string gate. -/
theorem zFirstGate_eq_pauliString (n : ℕ) :
    zFirstGate n = pauliStringGate 0 (Fin.cons true (0 : Fin n → Bool)) := by rfl

theorem isPauliGate_xFirstGate (n : ℕ) : IsPauliGate (xFirstGate n) :=
  isPauliGate_pauliStringGate _ _

theorem isPauliGate_zFirstGate (n : ℕ) : IsPauliGate (zFirstGate n) :=
  isPauliGate_pauliStringGate _ _

@[simp]
theorem xFirstGate_apply (y x : Fin (n + 1) → Bool) :
    (xFirstGate n : Matrix _ _ ℂ) y x =
      if x 0 = !y 0 ∧ Fin.tail x = Fin.tail y then 1 else 0 := by
  simp only [xFirstGate, coe_pauliStringGate, pauliString_apply, zero_dotProduct,
    fin_cons_add_iff, Bool.xor_true, add_zero]
  change (if x 0 = !y 0 ∧ Fin.tail x = Fin.tail y then (signVal false : ℂ) else 0) = _
  simp [signVal_false]

@[simp]
theorem zFirstGate_apply (y x : Fin (n + 1) → Bool) :
    (zFirstGate n : Matrix _ _ ℂ) y x =
      if y = x then (signVal (x 0) : ℂ) else 0 := by
  simp only [zFirstGate, coe_pauliStringGate, pauliString_apply, add_zero]
  have hdot : Fin.cons true (0 : Fin n → Bool) ⬝ᵥ x = x 0 := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero]
    cases x 0 <;> decide
  simp only [hdot, eq_comm]

@[simp]
theorem xFirstGate_mul_self (n : ℕ) : xFirstGate n * xFirstGate n = 1 := by
  rw [xFirstGate_eq_pauliString]
  ext y x
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one, coe_pauliStringGate, pauliString_mul_self,
    dotProduct_zero]
  change ((signVal false : ℂ) • (1 : Matrix _ _ ℂ)) y x = (1 : Matrix _ _ ℂ) y x
  simp [signVal_false]

@[simp]
theorem xFirstGate_inv (n : ℕ) : (xFirstGate n)⁻¹ = xFirstGate n :=
  inv_eq_of_mul_eq_one_right (xFirstGate_mul_self n)

/-- Swapping blocks across $X \otimes I$:
$(X \otimes I)(U_1 \oplus U_2) = (U_2 \oplus U_1)(X \otimes I)$. -/
theorem xFirstGate_mul_directSum (U₁ U₂ : Gate n) :
    xFirstGate n * directSum U₁ U₂ = directSum U₂ U₁ * xFirstGate n := by
  ext y x
  change ((xFirstGate n).1 * (directSum U₁ U₂).1) y x =
    ((directSum U₂ U₁).1 * (xFirstGate n).1) y x
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_succ_bool, sum_fin_succ_bool]
  simp only [xFirstGate_apply, directSum_apply, Fin.cons_zero, Fin.tail_cons]
  cases hy : y 0 <;> cases hx : x 0
  · simp [Bool.not_false]
  · simp only [Bool.not_false, Bool.false_eq_true, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, true_and, mul_zero, add_zero]
    rw [Finset.sum_eq_single (Fin.tail y), Finset.sum_eq_single (Fin.tail x)]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  · simp only [Bool.not_true, Bool.true_eq_false, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, add_zero, true_and, Bool.false_eq_true, mul_zero, zero_add]
    rw [Finset.sum_eq_single (Fin.tail y), Finset.sum_eq_single (Fin.tail x)]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · simp
    · intro w _ hw; simp [hw]
    · simp
  · simp [Bool.not_true]

/-- Direct sum of two equal Pauli strings is `I ⊗ P`. -/
theorem directSum_pauliStringGate_self (a b : Fin n → Bool) :
    directSum (pauliStringGate a b) (pauliStringGate a b) =
      pauliStringGate (Fin.cons false a) (Fin.cons false b) := by
  ext y x
  simp only [directSum_apply, coe_pauliStringGate, pauliString_apply, fin_cons_add_iff,
    Bool.xor_false]
  have hdot : Fin.cons false b ⬝ᵥ x = b ⬝ᵥ Fin.tail x := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    have h0 : false * x 0 = 0 := by cases x 0 <;> decide
    rw [h0, zero_add]
  rw [hdot]
  by_cases h0 : y 0 = x 0
  · cases hx : x 0 <;> simp [h0, hx]
  · have h0' : x 0 ≠ y 0 := Ne.symm h0
    simp [h0, h0']

/-- Direct sum `P ⊕ (-P)` equals `Z ⊗ P`. -/
theorem directSum_pauliStringGate_neg (a b : Fin n → Bool) :
    directSum (pauliStringGate a b) (negGate (pauliStringGate a b)) =
      pauliStringGate (Fin.cons false a) (Fin.cons true b) := by
  ext y x
  simp only [directSum_apply, coe_negGate, Matrix.neg_apply, coe_pauliStringGate,
    pauliString_apply, fin_cons_add_iff, Bool.xor_false]
  have hdot : Fin.cons true b ⬝ᵥ x = (x 0 ^^ (b ⬝ᵥ Fin.tail x)) := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    have h1 : true * x 0 = x 0 := by cases x 0 <;> decide
    rw [h1, bool_add_eq_xor]
  rw [hdot]
  by_cases h0 : y 0 = x 0
  · cases hx : x 0
    · simp [h0, hx]
    · simp only [h0, hx, ↓reduceIte, Bool.true_xor, true_and, signVal_not, Complex.ofReal_neg]
      split_ifs <;> simp
  · have h0' : x 0 ≠ y 0 := Ne.symm h0
    simp [h0, h0']

/-- `zFirstGate n` equals `directSum 1 (negGate 1)` (i.e., `controlledGate (negGate 1)`). -/
theorem zFirstGate_eq_directSum (n : ℕ) : zFirstGate n = directSum 1 (negGate 1) := by
  have h := directSum_pauliStringGate_neg (0 : Fin n → Bool) 0
  have hp0 : pauliStringGate (0 : Fin n → Bool) 0 = 1 := by
    ext y x; simp [pauliString, pauliXPow_zero, pauliZPow_zero]
  rw [hp0] at h
  have hz0 : (Fin.cons false (0 : Fin n → Bool) : Fin (n + 1) → Bool) = 0 := by
    ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [zFirstGate, ← hz0, ← h]

/-- If `P` is a Pauli gate, then `I ⊗ P = onTailGate P` is a Pauli gate. -/
theorem isPauliGate_onTailGate {P : Gate n} (hP : IsPauliGate P) :
    IsPauliGate (onTailGate P) := by
  rcases hP with ⟨α, a, b, hα, hPeq⟩
  refine ⟨α, Fin.cons false a, Fin.cons false b, hα, ?_⟩
  have h1 := congrArg Subtype.val (directSum_pauliStringGate_self a b)
  ext y x
  have h2 := congrFun (congrFun h1 y) x
  simp only [onTailGate, directSum_apply, coe_pauliStringGate, Matrix.smul_apply] at h2 ⊢
  rw [← h2]
  by_cases h0 : y 0 = x 0
  · cases hx : x 0 <;> simp [h0, hx, hPeq]
  · simp [h0]

/-- `directSum` scales linearly under global phase multiplication. -/
theorem directSum_scalar_mul (α : ℂ) (hα : ‖α‖ = 1) (U₁ U₂ : Gate n) :
    directSum (scalarGate α hα * U₁) (scalarGate α hα * U₂) =
      scalarGate α hα * directSum U₁ U₂ := by
  ext y x
  simp only [MulMemClass.coe_mul, directSum_apply, coe_scalarGate, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply]
  by_cases h0 : y 0 = x 0
  · cases hx : x 0 <;> simp [h0, hx]
  · simp [h0]

/-- Tensor product `A ⊗ B` of a 1-qubit gate `A` on qubit `0` and an `n`-qubit gate `B` on the
remaining `n` qubits. -/
noncomputable def tensorFirstTail (A : Gate 1) (B : Gate n) : Gate (n + 1) :=
  ⟨Matrix.of fun y x ↦
      A.1 (fun _ ↦ y 0) (fun _ ↦ x 0) * B.1 (Fin.tail y) (Fin.tail x),
    by
      rw [Matrix.mem_unitaryGroup_iff]
      have hA : A.1 * star A.1 = 1 := Matrix.mem_unitaryGroup_iff.mp A.2
      have hB : B.1 * star B.1 = 1 := Matrix.mem_unitaryGroup_iff.mp B.2
      ext y x
      rw [Matrix.mul_apply, Matrix.one_apply, sum_fin_succ_bool]
      simp only [Matrix.star_apply, Matrix.of_apply, Fin.cons_zero, Fin.tail_cons, star_mul']
      have hsumB := congrFun (congrFun hB (Fin.tail y)) (Fin.tail x)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hsumB
      have hsumA := congrFun (congrFun hA (fun _ ↦ y 0)) (fun _ ↦ x 0)
      let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at hsumA
      rw [← Fintype.sum_equiv eqv1 (fun b ↦ A.1 (fun _ ↦ y 0) (fun _ ↦ b) *
        star (A.1 (fun _ ↦ x 0) (fun _ ↦ b))) _ (fun _ ↦ rfl), Fintype.sum_bool] at hsumA
      have hfac : ∀ b : Bool,
          ∑ w : Fin n → Bool,
            (A.1 (fun _ ↦ y 0) (fun _ ↦ b) * B.1 (Fin.tail y) w) *
              (star (A.1 (fun _ ↦ x 0) (fun _ ↦ b)) * star (B.1 (Fin.tail x) w)) =
          (A.1 (fun _ ↦ y 0) (fun _ ↦ b) * star (A.1 (fun _ ↦ x 0) (fun _ ↦ b))) *
            if Fin.tail y = Fin.tail x then 1 else 0 := by
        intro b
        rw [← hsumB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hfac false, hfac true, ← add_mul, add_comm, hsumA]
      have h1_iff : ((fun _ : Fin 1 ↦ y 0) = fun _ ↦ x 0) ↔ y 0 = x 0 :=
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
      simp only [h1_iff]
      by_cases h0 : y 0 = x 0 <;> by_cases ht : Fin.tail y = Fin.tail x
      · have heq : y = x := by
          ext i; exact Fin.cases h0 (fun j ↦ congrFun ht j) i
        simp [heq]
      · have hne : y ≠ x := fun h ↦ ht (by rw [h])
        simp [h0, ht, hne]
      · have hne : y ≠ x := fun h ↦ h0 (by rw [h])
        simp [h0, ht, hne]
      · have hne : y ≠ x := fun h ↦ h0 (by rw [h])
        simp [h0, ht, hne]⟩

@[simp]
theorem tensorFirstTail_apply (A : Gate 1) (B : Gate n)
    (y x : Fin (n + 1) → Bool) :
    (tensorFirstTail A B : Matrix _ _ ℂ) y x =
      A.1 (fun _ ↦ y 0) (fun _ ↦ x 0) * B.1 (Fin.tail y) (Fin.tail x) := by rfl

@[simp]
theorem tensorFirstTail_mul (A₁ A₂ : Gate 1) (B₁ B₂ : Gate n) :
    tensorFirstTail A₁ B₁ * tensorFirstTail A₂ B₂ = tensorFirstTail (A₁ * A₂) (B₁ * B₂) := by
  ext y x
  change ((tensorFirstTail A₁ B₁).1 * (tensorFirstTail A₂ B₂).1) y x = _
  rw [Matrix.mul_apply, sum_fin_succ_bool]
  let eqv1 : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  simp only [tensorFirstTail_apply, Fin.cons_zero, Fin.tail_cons, MulMemClass.coe_mul,
    Matrix.mul_apply]
  rw [← Fintype.sum_equiv eqv1 (fun b ↦ A₁.1 (fun _ ↦ y 0) (fun _ ↦ b) *
    A₂.1 (fun _ ↦ b) (fun _ ↦ x 0)) _ (fun _ ↦ rfl), Fintype.sum_bool]
  have hfac : ∀ b : Bool,
      ∑ w : Fin n → Bool,
        A₁.1 (fun _ ↦ y 0) (fun _ ↦ b) * B₁.1 (Fin.tail y) w *
          (A₂.1 (fun _ ↦ b) (fun _ ↦ x 0) * B₂.1 w (Fin.tail x)) =
      (A₁.1 (fun _ ↦ y 0) (fun _ ↦ b) * A₂.1 (fun _ ↦ b) (fun _ ↦ x 0)) *
        ∑ w : Fin n → Bool, B₁.1 (Fin.tail y) w * B₂.1 w (Fin.tail x) := by
    intro b; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hfac false, hfac true, ← add_mul, add_comm]

@[simp]
theorem tensorFirstTail_inv (A : Gate 1) (B : Gate n) :
    (tensorFirstTail A B)⁻¹ = tensorFirstTail A⁻¹ B⁻¹ := by
  ext y x
  change star ((tensorFirstTail A B).1 x y) = _
  simp [Matrix.star_apply]

theorem tensorFirstTail_one_left (B : Gate n) :
    tensorFirstTail 1 B = onTailGate B := by
  ext y x
  simp only [tensorFirstTail_apply, onTailGate, directSum_apply, OneMemClass.coe_one,
    Matrix.one_apply]
  have h1_iff : ((fun _ : Fin 1 ↦ y 0) = fun _ ↦ x 0) ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  simp only [h1_iff]
  by_cases h0 : y 0 = x 0
  · cases hx : x 0 <;> simp [h0, hx]
  · simp [h0]

/-- Every `(n + 1)`-qubit Pauli string factors as `tensorFirstTail` of a 1-qubit Pauli string
and an `n`-qubit Pauli string. -/
theorem pauliStringGate_eq_tensorFirstTail (a b : Fin (n + 1) → Bool) :
    pauliStringGate a b =
      tensorFirstTail (pauliStringGate (fun _ ↦ a 0) (fun _ ↦ b 0))
        (pauliStringGate (Fin.tail a) (Fin.tail b)) := by
  ext y x
  simp only [coe_pauliStringGate, tensorFirstTail_apply, pauliString_apply]
  have ha_eq : a = Fin.cons (a 0) (Fin.tail a) := (Fin.cons_self_tail a).symm
  have hiff : (x = y + a) ↔ (x 0 = (y 0 ^^ a 0) ∧ Fin.tail x = Fin.tail y + Fin.tail a) := by
    conv_lhs => rw [ha_eq]
    exact fin_cons_add_iff y x (a 0) (Fin.tail a)
  have hiff1 : ((fun _ : Fin 1 ↦ x 0) = (fun _ ↦ y 0) + fun _ ↦ a 0) ↔ x 0 = (y 0 ^^ a 0) := by
    constructor
    · intro h; simpa [bool_add_eq_xor] using congrFun h 0
    · intro h; ext i; fin_cases i; simpa [bool_add_eq_xor] using h
  have hdot : b ⬝ᵥ x = ((b 0 && x 0) ^^ (Fin.tail b ⬝ᵥ Fin.tail x)) := by
    simp only [dotProduct, Fin.sum_univ_succ]; rfl
  have hdot1 : (fun _ : Fin 1 ↦ b 0) ⬝ᵥ (fun _ ↦ x 0) = (b 0 && x 0) := by
    simp [dotProduct]; rfl
  simp only [hiff, hiff1, hdot, hdot1]
  by_cases h0 : x 0 = (y 0 ^^ a 0)
  · by_cases ht : Fin.tail x = Fin.tail y + Fin.tail a
    · simp only [h0, ht, and_self, ↓reduceIte]
      push_cast [signVal_xor]; rfl
    · simp [h0, ht]
  · simp [h0]

/-- Tensoring a 1-qubit Pauli gate with an `n`-qubit Pauli gate yields an `(n + 1)`-qubit
Pauli gate. -/
theorem isPauliGate_tensorFirstTail {A : Gate 1} {B : Gate n}
    (hA : IsPauliGate A) (hB : IsPauliGate B) : IsPauliGate (tensorFirstTail A B) := by
  rcases hA with ⟨α, a₁, b₁, hα, hAeq⟩
  rcases hB with ⟨β, a₂, b₂, hβ, hBeq⟩
  refine ⟨α * β, Fin.cons (a₁ 0) a₂, Fin.cons (b₁ 0) b₂,
    by rw [norm_mul, hα, hβ, one_mul], ?_⟩
  ext y x
  have ha1 : a₁ = fun _ ↦ a₁ 0 := by ext i; fin_cases i; rfl
  have hb1 : b₁ = fun _ ↦ b₁ 0 := by ext i; fin_cases i; rfl
  have hAentry : A.1 (fun _ ↦ y 0) (fun _ ↦ x 0) =
      α * pauliString (fun _ : Fin 1 ↦ a₁ 0) (fun _ ↦ b₁ 0) (fun _ ↦ y 0) (fun _ ↦ x 0) := by
    rw [← ha1, ← hb1]
    simpa using congrFun (congrFun hAeq (fun _ ↦ y 0)) (fun _ ↦ x 0)
  have hBentry : B.1 (Fin.tail y) (Fin.tail x) =
      β * pauliString a₂ b₂ (Fin.tail y) (Fin.tail x) := by
    simpa using congrFun (congrFun hBeq (Fin.tail y)) (Fin.tail x)
  have hfac := congrFun (congrFun (congrArg Subtype.val
    (pauliStringGate_eq_tensorFirstTail (Fin.cons (a₁ 0) a₂) (Fin.cons (b₁ 0) b₂))) y) x
  simp only [coe_pauliStringGate, tensorFirstTail_apply, Fin.cons_zero, Fin.tail_cons] at hfac
  simp only [tensorFirstTail_apply, Matrix.smul_apply, smul_eq_mul, hfac, hAentry, hBentry]
  ring

/-- `onTailGate` ($I \otimes U$) preserves every level $\mathcal{CH}_k$ (`k ≥ 1`). -/
theorem InCliffordLevel.onTailGate {k : ℕ} {U : Gate n} (hU : InCliffordLevel k U) :
    InCliffordLevel k (onTailGate U) := by
  induction k generalizing U with
  | zero => exact hU.elim
  | succ m ih =>
    cases m with
    | zero => exact isPauliGate_onTailGate hU
    | succ r =>
      rw [inCliffordLevel_succ_iff_pauliString (by omega)]
      intro a b
      rw [pauliStringGate_eq_tensorFirstTail a b, ← tensorFirstTail_one_left]
      rw [tensorFirstTail_inv, inv_one, tensorFirstTail_mul, tensorFirstTail_mul,
        one_mul, mul_one]
      have hPauli : IsPauliGate (pauliStringGate (Fin.tail a) (Fin.tail b)) :=
        isPauliGate_pauliStringGate _ _
      have hconj : InCliffordLevel (r + 1)
          (U * pauliStringGate (Fin.tail a) (Fin.tail b) * U⁻¹) := hU _ hPauli
      have h1 : tensorFirstTail (pauliStringGate (fun _ ↦ a 0) (fun _ ↦ b 0))
          (U * pauliStringGate (Fin.tail a) (Fin.tail b) * U⁻¹) =
          pauliStringGate (Fin.cons (a 0) 0) (Fin.cons (b 0) 0) *
            Papers.arxiv_2410_04711.onTailGate
              (U * pauliStringGate (Fin.tail a) (Fin.tail b) * U⁻¹) := by
        rw [pauliStringGate_eq_tensorFirstTail (Fin.cons (a 0) 0) (Fin.cons (b 0) 0),
          ← tensorFirstTail_one_left, tensorFirstTail_mul]
        simp only [Fin.cons_zero, Fin.tail_cons, mul_one]
        have hp0 : pauliStringGate (0 : Fin n → Bool) 0 = 1 := by
          ext y x; simp [pauliString, pauliXPow_zero, pauliZPow_zero]
        rw [hp0, one_mul]
      rw [h1]
      exact InCliffordLevel.pauli_mul (isPauliGate_pauliStringGate _ _) (ih hconj)

/-- The tensor product of a 1-qubit Clifford gate and an `n`-qubit Clifford gate is Clifford. -/
theorem InCliffordLevel.tensorFirstTail_clifford {A : Gate 1} {B : Gate n}
    (hA : InCliffordLevel 2 A) (hB : InCliffordLevel 2 B) :
    InCliffordLevel 2 (tensorFirstTail A B) := by
  rw [inCliffordLevel_succ_iff_pauliString (by omega)]
  intro a b
  rw [pauliStringGate_eq_tensorFirstTail a b, tensorFirstTail_inv, tensorFirstTail_mul,
    tensorFirstTail_mul]
  exact isPauliGate_tensorFirstTail (hA _ (isPauliGate_pauliStringGate _ _))
    (hB _ (isPauliGate_pauliStringGate _ _))

end DirectSumAndControlled

end Papers.arxiv_2410_04711
