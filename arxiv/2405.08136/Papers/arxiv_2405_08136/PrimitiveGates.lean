module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.QutritCircuits

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive Qutrit Gates, Gate Sets, and Soundness (arXiv:2405.08136)

This module defines the primitive gates and gate sets of Glaudell–Ross–van de Wetering–Yeh
(arXiv:2405.08136), their basic algebraic identities and orders, gate-set simulation/equivalence
up to borrowed ancillae, and the soundness direction of Theorem 5.2 (`thm:characterization`):

* `permGate` and `diagGate` with multiplicative, power, and injectivity lemmas.
* `gateX`, `gateZ`, `gateS`, `gateH`, `gateT`, `gateP12`, `gateCX`, `gateC0X`, `quditC0X`,
  and `gateCCX`.
* `cliffordCyclotomicGateSet`, `cliffordTGateSet`, `toffoliHadamardGateSet`,
  `cxToffoliHadamardGateSet`, `c0xHadamardGateSet`, `classicalRevGateSet`,
  and `fullClassicalRevGateSet`.
* `GateSetSimBorrowed`, `GateSetEquivBorrowed`, `compile_circuit_borrowed`, and
  `memUnitaryCyclotomic_of_representsFresh`.
-/

namespace Papers.arxiv_2405_08136

open scoped Matrix

public section

/-! ### Permutation and Diagonal Gate Constructors -/

/-- Build a unitary permutation gate from a bijection `σ : Equiv.Perm (Fin k → ZMod 3)`. -/
def permGate {k : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3)) : QutritGate k :=
  ⟨Matrix.of fun x y ↦ if x = σ y then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ z : Fin k → ZMod 3,
        (Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0)ᴴ x z *
        (Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0) z y =
        if z = σ x ∧ z = σ y then (1 : ℂ) else 0 := fun z ↦ by
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : z = σ x <;> by_cases h2 : z = σ y <;> simp [h1, h2]
    simp_rw [hsum]
    rw [Finset.sum_eq_single (σ x)]
    · by_cases h : x = y
      · subst h; simp
      · have hne : σ x ≠ σ y := fun heq ↦ h (σ.injective heq)
        simp [h, hne]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Entrywise formula for `permGate`. -/
@[simp]
theorem permGate_apply {k : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3)) (x y : Fin k → ZMod 3) :
    (permGate σ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) x y =
      if x = σ y then 1 else 0 := by
  rw [permGate]; rfl

/-- `permGate 1 = 1`. -/
@[simp]
theorem permGate_one (k : ℕ) : permGate (1 : Equiv.Perm (Fin k → ZMod 3)) = 1 := by
  apply Subtype.ext; ext x y
  by_cases h : x = y <;>
    simp [permGate_apply, Equiv.Perm.one_apply, OneMemClass.coe_one, h]

/-- `permGate` is a monoid homomorphism `Equiv.Perm (Fin k → ZMod 3) →* QutritGate k`. -/
theorem permGate_mul {k : ℕ} (σ τ : Equiv.Perm (Fin k → ZMod 3)) :
    permGate (σ * τ) = permGate σ * permGate τ := by
  apply Subtype.ext; ext x y
  change (permGate (σ * τ) : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) x y =
    ((permGate σ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) *
      (permGate τ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)) x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ y)]
  · by_cases h : x = σ (τ y) <;> simp [Equiv.Perm.mul_apply, h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Powers of `permGate`. -/
theorem permGate_pow {k : ℕ} (σ : Equiv.Perm (Fin k → ZMod 3)) (m : ℕ) :
    permGate σ ^ m = permGate (σ ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← permGate_mul, pow_succ]

/-- `permGate` is injective on matrix values. -/
theorem permGate_injective {k : ℕ} {σ τ : Equiv.Perm (Fin k → ZMod 3)}
    (h : (permGate σ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) = permGate τ) :
    σ = τ := by
  ext y
  have hy := congrFun (congrFun h (σ y)) y
  simp only [permGate_apply, ↓reduceIte] at hy
  by_contra hne
  have hne' : σ y ≠ τ y := fun hc ↦ hne (congrFun hc _)
  simp [hne'] at hy

/-- Build a diagonal unitary gate from unit-modulus complex phases. -/
def diagGate {k : ℕ} (d : (Fin k → ZMod 3) → ℂ)
    (hd : ∀ x, starRingEnd ℂ (d x) * d x = 1) : QutritGate k :=
  ⟨Matrix.of fun x y ↦ if x = y then d x else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ↓reduceIte, Complex.star_def]
      by_cases h : x = y
      · subst h; simp [hd x]
      · simp [h]
    · intro z _ hz; simp [Matrix.conjTranspose_apply, Matrix.of_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Entrywise formula for `diagGate`. -/
@[simp]
theorem diagGate_apply {k : ℕ} (d : (Fin k → ZMod 3) → ℂ)
    (hd : ∀ x, starRingEnd ℂ (d x) * d x = 1) (x y : Fin k → ZMod 3) :
    (diagGate d hd : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) x y =
      if x = y then d x else 0 := by
  rw [diagGate]; rfl

/-- Product of two `diagGate`s multiplies diagonal entries pointwise. -/
theorem diagGate_mul {k : ℕ} (d₁ d₂ : (Fin k → ZMod 3) → ℂ)
    (h₁ : ∀ x, starRingEnd ℂ (d₁ x) * d₁ x = 1)
    (h₂ : ∀ x, starRingEnd ℂ (d₂ x) * d₂ x = 1) :
    diagGate d₁ h₁ * diagGate d₂ h₂ =
      diagGate (fun x ↦ d₁ x * d₂ x) (fun x ↦ by
        rw [map_mul]; calc starRingEnd ℂ (d₁ x) * starRingEnd ℂ (d₂ x) * (d₁ x * d₂ x)
            = (starRingEnd ℂ (d₁ x) * d₁ x) * (starRingEnd ℂ (d₂ x) * d₂ x) := by ring
          _ = 1 := by rw [h₁ x, h₂ x, one_mul]) := by
  apply Subtype.ext; ext x y
  change ((diagGate d₁ h₁ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ) *
      (diagGate d₂ h₂ : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)) x y = _
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · by_cases h : x = y <;> simp [h]
  · intro z _ hz; simp [Ne.symm hz]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Powers of `diagGate`. -/
theorem diagGate_pow {k : ℕ} (d : (Fin k → ZMod 3) → ℂ)
    (hd : ∀ x, starRingEnd ℂ (d x) * d x = 1) (m : ℕ) :
    diagGate d hd ^ m =
      diagGate (fun x ↦ d x ^ m) (fun x ↦ by
        rw [map_pow, ← mul_pow, hd x, one_pow]) := by
  induction m with
  | zero => apply Subtype.ext; ext x y; simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, ih, diagGate_mul]
    apply Subtype.ext; ext x y; simp [pow_succ]

/-! ### Primitive Qutrit Gates -/

/-- Underlying permutation of single-qutrit `X`: `|t⟩ ↦ |t + 1⟩`. -/
@[expose] def permX : Equiv.Perm (Fin 1 → ZMod 3) where
  toFun x _ := x 0 + 1
  invFun x _ := x 0 - 1
  left_inv x := funext fun i ↦ by fin_cases i; simp
  right_inv x := funext fun i ↦ by fin_cases i; simp

/-- Evaluation of `permX`. -/
theorem permX_apply (x : Fin 1 → ZMod 3) (i : Fin 1) : permX x i = x 0 + 1 := rfl

/-- Underlying permutation of single-qutrit `P_{12}`: `|t⟩ ↦ |-t⟩`. -/
@[expose] def permP12 : Equiv.Perm (Fin 1 → ZMod 3) where
  toFun x _ := -(x 0)
  invFun x _ := -(x 0)
  left_inv x := funext fun i ↦ by fin_cases i; simp
  right_inv x := funext fun i ↦ by fin_cases i; simp

/-- Evaluation of `permP12`. -/
theorem permP12_apply (x : Fin 1 → ZMod 3) (i : Fin 1) : permP12 x i = -(x 0) := rfl

/-- Underlying permutation of `CX`: `|i, j⟩ ↦ |i, i + j⟩`. -/
@[expose] def permCX : Equiv.Perm (Fin 2 → ZMod 3) where
  toFun x := ![x 0, x 1 + x 0]
  invFun x := ![x 0, x 1 - x 0]
  left_inv x := funext fun i ↦ by fin_cases i <;> simp
  right_inv x := funext fun i ↦ by fin_cases i <;> simp

/-- Evaluation of `permCX`. -/
theorem permCX_apply (x : Fin 2 → ZMod 3) : permCX x = ![x 0, x 1 + x 0] := rfl

/-- Underlying permutation of `C_{|0⟩} X`: `|0, b⟩ ↦ |0, b + 1⟩`, else identity. -/
@[expose] def permC0X : Equiv.Perm (Fin 2 → ZMod 3) where
  toFun x := ![x 0, x 1 + if x 0 = 0 then 1 else 0]
  invFun x := ![x 0, x 1 - if x 0 = 0 then 1 else 0]
  left_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · change x 1 + (if x 0 = 0 then (1 : ZMod 3) else 0) -
        (if x 0 = 0 then 1 else 0) = x 1; ring
  right_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · change x 1 - (if x 0 = 0 then (1 : ZMod 3) else 0) +
        (if x 0 = 0 then 1 else 0) = x 1; ring

/-- Underlying permutation of `CCX`: `|i, j, k⟩ ↦ |i, j, k + i * j⟩`. -/
@[expose] def permCCX : Equiv.Perm (Fin 3 → ZMod 3) where
  toFun x := ![x 0, x 1, x 2 + x 0 * x 1]
  invFun x := ![x 0, x 1, x 2 - x 0 * x 1]
  left_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · rfl
    · change x 2 + x 0 * x 1 - x 0 * x 1 = x 2; ring
  right_inv x := funext fun i ↦ by
    fin_cases i
    · rfl
    · rfl
    · change x 2 - x 0 * x 1 + x 0 * x 1 = x 2; ring

/-- Single-qutrit Pauli `X` gate (`main.tex:208`). -/
@[expose] def gateX : QutritGate 1 := permGate permX

/-- `gateX` as a permutation gate. -/
theorem gateX_eq_permGate : gateX = permGate permX := rfl

/-- Single-qutrit Pauli `Z` gate: `diag(1, ω, ω²)` (`main.tex:215`). -/
@[expose] noncomputable def gateZ : QutritGate 1 :=
  diagGate (fun x ↦ omega 1 ^ (x 0).val) fun x ↦ by
    rw [map_pow, conj_omega, ← mul_pow, inv_mul_cancel₀ (omega_ne_zero 1), one_pow]

/-- Entrywise formula for `gateZ`. -/
theorem gateZ_apply (x y : Fin 1 → ZMod 3) :
    (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      if x = y then omega 1 ^ (x 0).val else 0 := by
  rw [gateZ, diagGate_apply]

/-- Entrywise formula for powers of `gateZ`. -/
theorem gateZ_pow_apply (r : ℕ) (x y : Fin 1 → ZMod 3) :
    ((gateZ ^ r : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      if x = y then (omega 1 ^ (x 0).val) ^ r else 0 := by
  rw [gateZ, diagGate_pow, diagGate_apply]

/-- Single-qutrit phase gate `S = diag(1, 1, ω)` (`main.tex:222`). -/
@[expose] noncomputable def gateS : QutritGate 1 :=
  diagGate (fun x ↦ if x 0 = 2 then omega 1 else 1) fun x ↦ by
    split_ifs
    · rw [conj_omega, inv_mul_cancel₀ (omega_ne_zero 1)]
    · simp

/-- Entrywise formula for `gateS`. -/
theorem gateS_apply (x y : Fin 1 → ZMod 3) :
    (gateS : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      if x = y then (if x 0 = 2 then omega 1 else 1) else 0 := by
  rw [gateS, diagGate_apply]

/-- Single-qutrit Hadamard gate `H = (-ω²/λ) F` (`def:matrices`, `main.tex:542`). -/
@[expose] noncomputable def gateH : QutritGate 1 :=
  ⟨toTritMatrix matHadamard, toTritMatrix_mem_unitaryGroup matHadamard_mem_unitaryGroup⟩

/-- Underlying matrix of `gateH`. -/
theorem coe_gateH :
    (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = toTritMatrix matHadamard := rfl

/-- Entrywise formula for `gateH`. -/
theorem gateH_apply (x y : Fin 1 → ZMod 3) :
    (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      (-omega 1 ^ 2 / lam) * omega 1 ^ ((x 0).val * (y 0).val) := by
  rw [coe_gateH, toTritMatrix_apply, matHadamard_apply, tritEquiv_one_val, tritEquiv_one_val]

/-- Single-qutrit cyclotomic rotation `T_k = diag(1, ω_k, ω_k²)` (`main.tex:244`). -/
@[expose] noncomputable def gateT (k : ℕ) : QutritGate 1 :=
  diagGate (fun x ↦ omega k ^ (x 0).val) fun x ↦ by
    rw [map_pow, conj_omega, ← mul_pow, inv_mul_cancel₀ (omega_ne_zero k), one_pow]

/-- Entrywise formula for `gateT k`. -/
theorem gateT_apply (k : ℕ) (x y : Fin 1 → ZMod 3) :
    (gateT k : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      if x = y then omega k ^ (x 0).val else 0 := by
  rw [gateT, diagGate_apply]

/-- Entrywise formula for powers of `gateT k`. -/
theorem gateT_pow_apply (k r : ℕ) (x y : Fin 1 → ZMod 3) :
    ((gateT k ^ r : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) x y =
      if x = y then (omega k ^ (x 0).val) ^ r else 0 := by
  rw [gateT, diagGate_pow, diagGate_apply]

/-- Single-qutrit swap gate `P_{12}`: `|0⟩ ↦ |0⟩, |1⟩ ↔ |2⟩`. -/
@[expose] def gateP12 : QutritGate 1 := permGate permP12

/-- `gateP12` as a permutation gate. -/
theorem gateP12_eq_permGate : gateP12 = permGate permP12 := rfl

/-- Two-qutrit controlled-`X` gate `CX` (`main.tex:236`). -/
@[expose] def gateCX : QutritGate 2 := permGate permCX

/-- `gateCX` as a permutation gate. -/
theorem gateCX_eq_permGate : gateCX = permGate permCX := rfl

/-- General qudit `|0⟩`-controlled `X` gate on `Fin 2 → ZMod d` (`main.tex:1207`). -/
def quditC0X (d : ℕ) [NeZero d] : Matrix.unitaryGroup (Fin 2 → ZMod d) ℂ :=
  let σ : Equiv.Perm (Fin 2 → ZMod d) :=
    { toFun := fun x ↦ ![x 0, x 1 + if x 0 = 0 then 1 else 0]
      invFun := fun x ↦ ![x 0, x 1 - if x 0 = 0 then 1 else 0]
      left_inv := fun x ↦ funext fun i ↦ by
        fin_cases i
        · rfl
        · change x 1 + (if x 0 = 0 then (1 : ZMod d) else 0) -
            (if x 0 = 0 then 1 else 0) = x 1; ring
      right_inv := fun x ↦ funext fun i ↦ by
        fin_cases i
        · rfl
        · change x 1 - (if x 0 = 0 then (1 : ZMod d) else 0) +
            (if x 0 = 0 then 1 else 0) = x 1; ring }
  ⟨Matrix.of fun x y ↦ if x = σ y then (1 : ℂ) else 0, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext x y
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∀ z : Fin 2 → ZMod d,
        (Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0)ᴴ x z *
        (Matrix.of fun a b ↦ if a = σ b then (1 : ℂ) else 0) z y =
        if z = σ x ∧ z = σ y then (1 : ℂ) else 0 := fun z ↦ by
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : z = σ x <;> by_cases h2 : z = σ y <;> simp [h1, h2]
    simp_rw [hsum]
    rw [Finset.sum_eq_single (σ x)]
    · by_cases h : x = y
      · subst h; simp
      · have hne : σ x ≠ σ y := fun heq ↦ h (σ.injective heq)
        simp [h, hne]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

/-- Two-qutrit `|0⟩`-controlled `X` gate `C_{|0⟩} X` (`quditC0X 3`, `main.tex:1207`). -/
@[expose] def gateC0X : QutritGate 2 := permGate permC0X

/-- `gateC0X` as a permutation gate. -/
theorem gateC0X_eq_permGate : gateC0X = permGate permC0X := rfl

/-- `gateC0X` equals `quditC0X 3`. -/
theorem gateC0X_eq_quditC0X : gateC0X = quditC0X 3 := by
  apply Subtype.ext; ext x y; rfl

/-- Three-qutrit Toffoli gate `CCX` (`main.tex:239`). -/
@[expose] def gateCCX : QutritGate 3 := permGate permCCX

/-- `gateCCX` as a permutation gate. -/
theorem gateCCX_eq_permGate : gateCCX = permGate permCCX := rfl

/-! ### Basic Gate Algebraic Identities and Orders -/

/-- `T_1 = Z`. -/
theorem gateT_one_eq_gateZ : gateT 1 = gateZ := by
  rw [gateT, gateZ]

/-- `T_{k+1}^3 = T_k` for `k ≥ 1` (`main.tex:265`). -/
theorem gateT_pow_three {k : ℕ} (hk : 1 ≤ k) : gateT (k + 1) ^ 3 = gateT k := by
  rw [gateT, diagGate_pow]
  apply Subtype.ext; ext x y
  simp only [diagGate_apply, gateT]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]
    rw [← pow_mul, mul_comm, pow_mul, omega_pow_three (by omega : 2 ≤ k + 1)]
    simp
  · simp [h]

/-- `T_k^{3^k} = 1`. -/
theorem gateT_pow_order (k : ℕ) : gateT k ^ (3 ^ k) = 1 := by
  rw [gateT, diagGate_pow]
  apply Subtype.ext; ext x y
  simp only [diagGate_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]
    rw [← pow_mul, mul_comm, pow_mul, omega_pow_three_pow, one_pow]
  · simp [h]

/-- `S^3 = 1`. -/
theorem gateS_pow_three : gateS ^ 3 = 1 := by
  rw [gateS, diagGate_pow]
  apply Subtype.ext; ext x y
  simp only [diagGate_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp only [↓reduceIte]
    split_ifs <;> simp [omega_one_pow_three]
  · simp [h]

/-- `X^3 = 1`. -/
theorem gateX_pow_three : gateX ^ 3 = 1 := by
  rw [gateX, permGate_pow, show permX ^ 3 = 1 by
    ext x i; fin_cases i
    have h3 : (3 : ZMod 3) = 0 := by decide
    change x 0 + 1 + 1 + 1 = x 0
    linear_combination h3, permGate_one]

/-- `P_{12}^2 = 1`. -/
theorem gateP12_sq : gateP12 ^ 2 = 1 := by
  rw [gateP12, permGate_pow, show permP12 ^ 2 = 1 by
    ext x i; fin_cases i; simp [sq, permP12], permGate_one]

/-- `CX^3 = 1`. -/
theorem gateCX_pow_three : gateCX ^ 3 = 1 := by
  rw [gateCX, permGate_pow, show permCX ^ 3 = 1 by
    ext x i
    have h3 : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · rfl
    · change x 1 + x 0 + x 0 + x 0 = x 1
      linear_combination x 0 * h3, permGate_one]

/-- `(C_{|0⟩} X)^3 = 1`. -/
theorem gateC0X_pow_three : gateC0X ^ 3 = 1 := by
  rw [gateC0X, permGate_pow, show permC0X ^ 3 = 1 by
    ext x i
    have h3 : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · rfl
    · change x 1 + (if x 0 = 0 then (1 : ZMod 3) else 0) +
        (if x 0 = 0 then 1 else 0) + (if x 0 = 0 then 1 else 0) = x 1
      by_cases hx : x 0 = 0
      · simp only [hx, ↓reduceIte]; linear_combination h3
      · simp [hx], permGate_one]

/-- `CCX^3 = 1`. -/
theorem gateCCX_pow_three : gateCCX ^ 3 = 1 := by
  rw [gateCCX, permGate_pow, show permCCX ^ 3 = 1 by
    ext x i
    have h3 : (3 : ZMod 3) = 0 := by decide
    fin_cases i
    · rfl
    · rfl
    · change x 2 + x 0 * x 1 + x 0 * x 1 + x 0 * x 1 = x 2
      linear_combination x 0 * x 1 * h3, permGate_one]

/-- `H^2 = -P_{12}` (exact with Definition 3.1's `H = (-ω²/λ) F`). -/
theorem gateH_sq :
    (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) ^ 2 =
      -(gateP12 : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) := by
  have h1 := one_add_omega_add_omega_sq
  have h3 := omega_one_pow_three
  have hlam := lam_sq
  have hpref : (-omega 1 ^ 2 / lam) ^ 2 = (-1 / 3 : ℂ) := by
    rw [div_pow, neg_sq, hlam]
    have hne : omega 1 ≠ 0 := omega_ne_zero 1
    field_simp [lam_ne_zero, hne]
    rw [h3]
  ext x y
  rw [sq, Matrix.mul_apply, Matrix.neg_apply, gateP12, permGate_apply]
  let HM : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ := gateH.1
  change (∑ z : Fin 1 → ZMod 3, HM x z * HM z y) = _
  have hbij : (∑ z : Fin 1 → ZMod 3, HM x z * HM z y) =
      ∑ t : Fin 3, HM x (fun _ ↦ (t.1 : ZMod 3)) * HM (fun _ ↦ (t.1 : ZMod 3)) y := by
    refine (Equiv.sum_comp
      { toFun := fun (t : Fin 3) (_ : Fin 1) ↦ (t.1 : ZMod 3)
        invFun := fun z ↦ ⟨(z 0).val, (z 0).val_lt⟩
        left_inv := fun t ↦ by fin_cases t <;> rfl
        right_inv := fun z ↦ funext fun i ↦ by fin_cases i; exact ZMod.natCast_zmod_val (z 0) }
      _).symm
  rw [hbij, Fin.sum_univ_three]
  have he : ∀ (a b : Fin 1 → ZMod 3),
      HM a b = (-omega 1 ^ 2 / lam) * omega 1 ^ ((a 0).val * (b 0).val) := fun a b ↦
    gateH_apply a b
  rw [he, he, he, he, he, he]
  have hsum :
      (-omega 1 ^ 2 / lam) * omega 1 ^ ((x 0).val * ((0 : Fin 3).1 : ZMod 3).val) *
        ((-omega 1 ^ 2 / lam) * omega 1 ^ (((0 : Fin 3).1 : ZMod 3).val * (y 0).val)) +
      (-omega 1 ^ 2 / lam) * omega 1 ^ ((x 0).val * ((1 : Fin 3).1 : ZMod 3).val) *
        ((-omega 1 ^ 2 / lam) * omega 1 ^ (((1 : Fin 3).1 : ZMod 3).val * (y 0).val)) +
      (-omega 1 ^ 2 / lam) * omega 1 ^ ((x 0).val * ((2 : Fin 3).1 : ZMod 3).val) *
        ((-omega 1 ^ 2 / lam) * omega 1 ^ (((2 : Fin 3).1 : ZMod 3).val * (y 0).val)) =
      (-1 / 3 : ℂ) * (omega 1 ^ ((x 0).val * 0 + 0 * (y 0).val) +
        omega 1 ^ ((x 0).val * 1 + 1 * (y 0).val) +
        omega 1 ^ ((x 0).val * 2 + 2 * (y 0).val)) := by
    have hv0 : (((0 : Fin 3).1 : ZMod 3)).val = 0 := rfl
    have hv1 : (((1 : Fin 3).1 : ZMod 3)).val = 1 := rfl
    have hv2 : (((2 : Fin 3).1 : ZMod 3)).val = 2 := rfl
    rw [hv0, hv1, hv2, ← hpref]; simp only [pow_add]; ring
  rw [hsum]
  have hpow : ∀ k : ℕ, omega 1 ^ k = omega 1 ^ (k % 3) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
  have heq_iff : (x = permP12 y) ↔ x 0 = -(y 0) :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [heq_iff]
  have hcheck : ∀ a b : ZMod 3,
      (-1 / 3 : ℂ) * (omega 1 ^ (a.val * 0 + 0 * b.val) +
        omega 1 ^ (a.val * 1 + 1 * b.val) +
        omega 1 ^ (a.val * 2 + 2 * b.val)) =
      -(if a = -b then (1 : ℂ) else 0) := by
    intro a b
    have h1' : (a.val * 0 + 0 * b.val) % 3 = 0 := by omega
    by_cases hab : a = -b
    · subst hab
      have hm1 : ((-b).val * 1 + 1 * b.val) % 3 = 0 := by revert b; decide
      have hm2 : ((-b).val * 2 + 2 * b.val) % 3 = 0 := by revert b; decide
      rw [hpow, hpow (((-b).val * 1 + _)), hpow (((-b).val * 2 + _)), h1', hm1, hm2]
      simp; ring
    · have hm : (a.val * 1 + 1 * b.val) % 3 = 1 ∧ (a.val * 2 + 2 * b.val) % 3 = 2 ∨
          (a.val * 1 + 1 * b.val) % 3 = 2 ∧ (a.val * 2 + 2 * b.val) % 3 = 1 := by
        revert a b hab; decide
      rw [hpow, hpow (a.val * 1 + _), hpow (a.val * 2 + _), h1']
      simp only [hab, ↓reduceIte, neg_zero]
      rcases hm with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;>
        linear_combination (-1 / 3 : ℂ) * h1
  exact hcheck (x 0) (y 0)

/-- `H^4 = 1`. -/
theorem gateH_pow_four : gateH ^ 4 = 1 := by
  apply Subtype.ext
  have h4 : ((gateH ^ 4 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (gateH : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) ^ 4 :=
    SubmonoidClass.coe_pow gateH 4
  rw [h4, show (4 : ℕ) = 2 + 2 by rfl, pow_add, gateH_sq, neg_mul_neg, ← sq]
  simpa [SubmonoidClass.coe_pow] using congrArg Subtype.val gateP12_sq

/-- `H X H^3 = Z` (`Z = H X H†`, `main.tex:256`). -/
theorem gateH_mul_gateX_mul_gateH_cube : gateH * gateX * gateH ^ 3 = gateZ := by
  have h3 := omega_one_pow_three
  let HM : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ := gateH.1
  have hinv : HM ^ 3 = HMᴴ := by
    have h4 : HM * HM ^ 3 = 1 := by
      have := congrArg Subtype.val gateH_pow_four
      change ((gateH ^ 4 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) = 1 at this
      rw [SubmonoidClass.coe_pow, pow_succ'] at this; exact this
    have hu : HMᴴ * HM = 1 := by
      simpa [HM, Matrix.star_eq_conjTranspose] using gateH.2.1
    calc HM ^ 3 = (HMᴴ * HM) * HM ^ 3 := by rw [hu, Matrix.one_mul]
      _ = HMᴴ * (HM * HM ^ 3) := by rw [Matrix.mul_assoc]
      _ = HMᴴ := by rw [h4, Matrix.mul_one]
  apply Subtype.ext
  change HM * (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) *
      ((gateH ^ 3 : QutritGate 1) : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
    (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ)
  rw [SubmonoidClass.coe_pow]
  change HM * (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) * HM ^ 3 = _
  rw [hinv]
  have hmul : HM * (gateX : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) =
      (gateZ : Matrix (Fin 1 → ZMod 3) (Fin 1 → ZMod 3) ℂ) * HM := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single (permX y)]
    · rw [Finset.sum_eq_single x]
      · simp only [HM, gateX, permGate_apply, gateZ, diagGate_apply, ↓reduceIte, mul_one,
          gateH_apply, permX_apply]
        have hpow : ∀ k : ℕ, omega 1 ^ k = omega 1 ^ (k % 3) := fun k ↦ by
          conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, h3, one_pow, one_mul]
        have hmod : ∀ a b : ZMod 3,
            (a.val * (b + 1).val) % 3 = (a.val + a.val * b.val) % 3 := by decide
        have hexp : omega 1 ^ ((x 0).val * (y 0 + 1).val) =
            omega 1 ^ (x 0).val * omega 1 ^ ((x 0).val * (y 0).val) := by
          rw [← pow_add, hpow, hpow ((x 0).val + _), hmod]
        rw [hexp]; ring
      · intro z _ hz; simp [gateZ, diagGate_apply, Ne.symm hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; simp [gateX, permGate_apply, hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu2 : HM * HMᴴ = 1 := by
    simpa [HM, Matrix.star_eq_conjTranspose] using gateH.2.2
  rw [hmul, Matrix.mul_assoc, hu2, Matrix.mul_one]

/-! ### Gate Sets, Equivalence, and Soundness -/

/-- The Clifford-cyclotomic gate set of degree `3^k`: `G_k = {X, CX, CCX, H, T_k}`
(`main.tex:254`). -/
@[expose] noncomputable def cliffordCyclotomicGateSet (k : ℕ) : GateSet :=
  {⟨1, gateX⟩, ⟨2, gateCX⟩, ⟨3, gateCCX⟩, ⟨1, gateH⟩, ⟨1, gateT k⟩}

/-- The Clifford+`T_k` gate set `{H, S, CX, T_k}` (`main.tex:260`). -/
@[expose] noncomputable def cliffordTGateSet (k : ℕ) : GateSet :=
  {⟨1, gateH⟩, ⟨1, gateS⟩, ⟨2, gateCX⟩, ⟨1, gateT k⟩}

/-- The qutrit Toffoli+Hadamard gate set `{X, CCX, H}` (`lem:constructCX`). -/
@[expose] noncomputable def toffoliHadamardGateSet : GateSet :=
  {⟨1, gateX⟩, ⟨3, gateCCX⟩, ⟨1, gateH⟩}

/-- The extended Toffoli+Hadamard gate set `{X, CX, CCX, H}` (`lem:constructCX`). -/
@[expose] noncomputable def cxToffoliHadamardGateSet : GateSet :=
  {⟨1, gateX⟩, ⟨2, gateCX⟩, ⟨3, gateCCX⟩, ⟨1, gateH⟩}

/-- The `{X, C_{|0⟩} X, H}` gate set (`prop:construct-czerox`). -/
@[expose] noncomputable def c0xHadamardGateSet : GateSet :=
  {⟨1, gateX⟩, ⟨2, gateC0X⟩, ⟨1, gateH⟩}

/-- Classical reversible gate set `{X, C_{|0⟩} X}` (`thm:daryrev`). -/
@[expose] def classicalRevGateSet : GateSet :=
  {⟨1, gateX⟩, ⟨2, gateC0X⟩}

/-- Full classical reversible gate set `{X, P_{12}, C_{|0⟩} X}` (generates all of `S_{3^n}`). -/
@[expose] def fullClassicalRevGateSet : GateSet :=
  {⟨1, gateX⟩, ⟨1, gateP12⟩, ⟨2, gateC0X⟩}

/-- Membership characterization for `cliffordCyclotomicGateSet k`. -/
theorem mem_cliffordCyclotomicGateSet_iff {k : ℕ} {p : Σ m : ℕ, QutritGate m} :
    p ∈ cliffordCyclotomicGateSet k ↔
      p = ⟨1, gateX⟩ ∨ p = ⟨2, gateCX⟩ ∨ p = ⟨3, gateCCX⟩ ∨
        p = ⟨1, gateH⟩ ∨ p = ⟨1, gateT k⟩ := by
  simp [cliffordCyclotomicGateSet]

/-- Membership characterization for `cliffordTGateSet k`. -/
theorem mem_cliffordTGateSet_iff {k : ℕ} {p : Σ m : ℕ, QutritGate m} :
    p ∈ cliffordTGateSet k ↔
      p = ⟨1, gateH⟩ ∨ p = ⟨1, gateS⟩ ∨ p = ⟨2, gateCX⟩ ∨ p = ⟨1, gateT k⟩ := by
  simp [cliffordTGateSet]

/-- Membership characterization for `toffoliHadamardGateSet`. -/
theorem mem_toffoliHadamardGateSet_iff {p : Σ m : ℕ, QutritGate m} :
    p ∈ toffoliHadamardGateSet ↔
      p = ⟨1, gateX⟩ ∨ p = ⟨3, gateCCX⟩ ∨ p = ⟨1, gateH⟩ := by
  simp [toffoliHadamardGateSet]

/-- Membership characterization for `cxToffoliHadamardGateSet`. -/
theorem mem_cxToffoliHadamardGateSet_iff {p : Σ m : ℕ, QutritGate m} :
    p ∈ cxToffoliHadamardGateSet ↔
      p = ⟨1, gateX⟩ ∨ p = ⟨2, gateCX⟩ ∨ p = ⟨3, gateCCX⟩ ∨ p = ⟨1, gateH⟩ := by
  simp [cxToffoliHadamardGateSet]

/-- Membership characterization for `c0xHadamardGateSet`. -/
theorem mem_c0xHadamardGateSet_iff {p : Σ m : ℕ, QutritGate m} :
    p ∈ c0xHadamardGateSet ↔
      p = ⟨1, gateX⟩ ∨ p = ⟨2, gateC0X⟩ ∨ p = ⟨1, gateH⟩ := by
  simp [c0xHadamardGateSet]

/-- Membership characterization for `classicalRevGateSet`. -/
theorem mem_classicalRevGateSet_iff {p : Σ m : ℕ, QutritGate m} :
    p ∈ classicalRevGateSet ↔ p = ⟨1, gateX⟩ ∨ p = ⟨2, gateC0X⟩ := by
  simp [classicalRevGateSet]

/-- Membership characterization for `fullClassicalRevGateSet`. -/
theorem mem_fullClassicalRevGateSet_iff {p : Σ m : ℕ, QutritGate m} :
    p ∈ fullClassicalRevGateSet ↔
      p = ⟨1, gateX⟩ ∨ p = ⟨1, gateP12⟩ ∨ p = ⟨2, gateC0X⟩ := by
  simp [fullClassicalRevGateSet]

/-- Gate set `G₁` can be simulated over `G₂` using at most `a` borrowed ancillae iff every
`m`-qutrit gate in `G₁` is representable over `G₂` using `a` borrowed ancillae. -/
@[expose] def GateSetSimBorrowed (a : ℕ) (G₁ G₂ : GateSet) : Prop :=
  ∀ p ∈ G₁, RepresentsBorrowed G₂ p.1 a
    (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ))

/-- Two gate sets are equivalent up to `a` borrowed ancillae (`lem:constructCX`,
`prop:construct-czerox`, `prop:kgeq2equiv`). -/
@[expose] def GateSetEquivBorrowed (a : ℕ) (G₁ G₂ : GateSet) : Prop :=
  GateSetSimBorrowed a G₁ G₂ ∧ GateSetSimBorrowed a G₂ G₁

/-- Every gate in `G` is trivially representable over `G` with `a` borrowed ancillae. -/
theorem representsBorrowed_of_mem {G : GateSet} {k : ℕ} {U : QutritGate k}
    (hU : (⟨k, U⟩ : Σ m, QutritGate m) ∈ G) (a : ℕ) :
    RepresentsBorrowed G k a
      (ofTritMatrix (U : Matrix (Fin k → ZMod 3) (Fin k → ZMod 3) ℂ)) :=
  representsBorrowed_iff.mpr
    ⟨[⟨k, U, Fin.castAddEmb a⟩],
      QutritCircuit.isOver_iff.mpr fun g hg ↦ by
        rw [List.mem_singleton.mp hg]; exact PlacedQutritGate.isOver_iff.mpr hU,
      circuitRepresentsBorrowed_iff.mpr (by
        rw [QutritCircuit.matrix_singleton, PlacedQutritGate.matrix_eq,
          toTritMatrix_ofTritMatrix])⟩

/-- Compiling any circuit over `G₁` into a circuit over `G₂` using `a` borrowed ancillae
when `GateSetSimBorrowed a G₁ G₂`. -/
theorem compile_circuit_borrowed {a : ℕ} {G₁ G₂ : GateSet} (hsim : GateSetSimBorrowed a G₁ G₂)
    {n : ℕ} (C : QutritCircuit n) (hC : QutritCircuit.IsOver G₁ C) :
    RepresentsBorrowed G₂ n a (ofTritMatrix (QutritCircuit.matrix C)) := by
  induction C with
  | nil =>
    refine representsBorrowed_iff.mpr
      ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, ?_⟩
    rw [QutritCircuit.matrix_nil, ofTritMatrix_one]
    exact circuitRepresentsBorrowed_one n a
  | cons g gs ih =>
    have hC' := QutritCircuit.isOver_iff.mp hC
    have hg : (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ G₁ :=
      PlacedQutritGate.isOver_iff.mp (hC' g (by simp))
    have hgs : QutritCircuit.IsOver G₁ gs :=
      QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
    obtain ⟨Cg, hCg_over, hCg_rep⟩ := representsBorrowed_iff.mp (hsim ⟨g.arity, g.gate⟩ hg)
    obtain ⟨Cgs, hCgs_over, hCgs_rep⟩ := representsBorrowed_iff.mp (ih hgs)
    let emb : Fin (g.arity + a) ↪ Fin (n + a) :=
      { toFun := fun i ↦
          if h : i.1 < g.arity then Fin.castAdd a (g.wires ⟨i.1, h⟩)
          else Fin.natAdd n ⟨i.1 - g.arity, by omega⟩
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij with hi hj hj
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1
            have h2 := g.wires.injective (Fin.ext h1)
            exact Fin.ext (Fin.mk.inj h2)
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1; omega
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1; omega
          · have h1 := congrArg Fin.val hij
            exact Fin.ext (by dsimp at h1; omega) }
    have hemb_left : (Fin.castAddEmb a).trans emb = g.wires.trans (Fin.castAddEmb a) := by
      ext i; simp [emb]
    refine representsBorrowed_iff.mpr
      ⟨QutritCircuit.mapWires emb Cg ++ Cgs, (hCg_over.mapWires emb).append hCgs_over, ?_⟩
    rw [circuitRepresentsBorrowed_iff, QutritCircuit.matrix_append,
      hCg_rep.matrix_mapWires emb, hemb_left, toTritMatrix_ofTritMatrix,
      ← placeQutrit_placeQutrit, circuitRepresentsBorrowed_iff.mp hCgs_rep,
      toTritMatrix_ofTritMatrix, ← placeQutrit_mul, QutritCircuit.matrix_cons,
      PlacedQutritGate.matrix_eq, toTritMatrix_ofTritMatrix]

/-- Length-bounded version of `compile_circuit_borrowed`: if every gate of `G₁` has a `G₂`-circuit
with `a` borrowed ancillae of length `≤ K`, then any length-`L` circuit over `G₁` compiles to a
`G₂`-circuit with `a` borrowed ancillae of length `≤ K * L`. -/
theorem compile_circuit_borrowed_bound {a K : ℕ} {G₁ G₂ : GateSet}
    (hsim : ∀ p ∈ G₁, ∃ C : QutritCircuit (p.1 + a), QutritCircuit.IsOver G₂ C ∧
      CircuitRepresentsBorrowed C
        (ofTritMatrix (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ)) ∧
      C.length ≤ K)
    {n : ℕ} (C : QutritCircuit n) (hC : QutritCircuit.IsOver G₁ C) :
    ∃ C' : QutritCircuit (n + a), QutritCircuit.IsOver G₂ C' ∧
      CircuitRepresentsBorrowed C' (ofTritMatrix (QutritCircuit.matrix C)) ∧
      C'.length ≤ K * C.length := by
  induction C with
  | nil =>
    refine ⟨[], QutritCircuit.isOver_iff.mpr fun _ h ↦ absurd h List.not_mem_nil, ?_, by simp⟩
    rw [QutritCircuit.matrix_nil, ofTritMatrix_one]
    exact circuitRepresentsBorrowed_one n a
  | cons g gs ih =>
    have hC' := QutritCircuit.isOver_iff.mp hC
    have hg : (⟨g.arity, g.gate⟩ : Σ k, QutritGate k) ∈ G₁ :=
      PlacedQutritGate.isOver_iff.mp (hC' g (by simp))
    have hgs : QutritCircuit.IsOver G₁ gs :=
      QutritCircuit.isOver_iff.mpr fun g' hg' ↦ hC' g' (by simp [hg'])
    obtain ⟨Cg, hCg_over, hCg_rep, hCg_len⟩ := hsim ⟨g.arity, g.gate⟩ hg
    obtain ⟨Cgs, hCgs_over, hCgs_rep, hCgs_len⟩ := ih hgs
    let emb : Fin (g.arity + a) ↪ Fin (n + a) :=
      { toFun := fun i ↦
          if h : i.1 < g.arity then Fin.castAdd a (g.wires ⟨i.1, h⟩)
          else Fin.natAdd n ⟨i.1 - g.arity, by omega⟩
        inj' := fun i j hij ↦ by
          dsimp at hij
          split_ifs at hij with hi hj hj
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1
            have h2 := g.wires.injective (Fin.ext h1)
            exact Fin.ext (Fin.mk.inj h2)
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1; omega
          · have h1 := congrArg Fin.val hij
            simp only [Fin.val_castAdd] at h1; omega
          · have h1 := congrArg Fin.val hij
            exact Fin.ext (by dsimp at h1; omega) }
    have hemb_left : (Fin.castAddEmb a).trans emb = g.wires.trans (Fin.castAddEmb a) := by
      ext i; simp [emb]
    refine ⟨QutritCircuit.mapWires emb Cg ++ Cgs, (hCg_over.mapWires emb).append hCgs_over, ?_, ?_⟩
    · rw [circuitRepresentsBorrowed_iff, QutritCircuit.matrix_append,
        hCg_rep.matrix_mapWires emb, hemb_left, toTritMatrix_ofTritMatrix,
        ← placeQutrit_placeQutrit, circuitRepresentsBorrowed_iff.mp hCgs_rep,
        toTritMatrix_ofTritMatrix, ← placeQutrit_mul, QutritCircuit.matrix_cons,
        PlacedQutritGate.matrix_eq, toTritMatrix_ofTritMatrix]
    · simp only [List.length_append, QutritCircuit.length_mapWires, List.length_cons]
      have hmul : K * (gs.length + 1) = K * gs.length + K := by ring
      omega

/-- Every gate in `cliffordCyclotomicGateSet k` (`k ≥ 1`) has entries in
`localizedCyclotomic k`. -/
theorem cliffordCyclotomicGateSet_mem_localizedCyclotomic {k : ℕ} (hk : 1 ≤ k) :
    ∀ p ∈ cliffordCyclotomicGateSet k,
      ∀ a b, (p.2 : Matrix (Fin p.1 → ZMod 3) (Fin p.1 → ZMod 3) ℂ) a b ∈
        localizedCyclotomic k := by
  intro p hp a b
  simp only [cliffordCyclotomicGateSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp only [gateX, permGate_apply]; split_ifs <;> simp
  · simp only [gateCX, permGate_apply]; split_ifs <;> simp
  · simp only [gateCCX, permGate_apply]; split_ifs <;> simp
  · simp only [gateH, toTritMatrix_apply]
    exact localizedCyclotomic_mono hk (matHadamard_mem_localizedCyclotomic _ _)
  · simp only [gateT, diagGate_apply]
    split_ifs
    · exact cyclotomicInt_le_localizedCyclotomic k (pow_mem (omega_mem_cyclotomicInt k) _)
    · exact zero_mem _

/-- Soundness direction of Theorem 5.2 (`thm:characterization`): for `k ≥ 1`, any `n`-qutrit
unitary matrix representable over `cliffordCyclotomicGateSet k` using `a` fresh ancillae lies in
`U_{3^n}(ℤ[1/3, ω_k])`. -/
theorem memUnitaryCyclotomic_of_representsFresh {k n a : ℕ} (hk : 1 ≤ k)
    {U : Matrix (Fin (3 ^ n)) (Fin (3 ^ n)) ℂ}
    (hU_unit : U ∈ Matrix.unitaryGroup (Fin (3 ^ n)) ℂ)
    (hrep : RepresentsFresh (cliffordCyclotomicGateSet k) n a U) :
    MemUnitaryCyclotomic (3 ^ n) k U := by
  obtain ⟨C, hC_over, hC_rep⟩ := representsFresh_iff.mp hrep
  rw [memUnitaryCyclotomic_iff_and]
  refine ⟨hU_unit, fun i j ↦ ?_⟩
  have h := circuitRepresentsFresh_iff.mp hC_rep ((tritEquiv n).symm i) (fun _ ↦ 0)
    ((tritEquiv n).symm j)
  simp only [↓reduceIte, toTritMatrix_apply, Equiv.apply_symm_apply] at h
  rw [← h]
  exact QutritCircuit.entries_mem_localizedCyclotomic
    (cliffordCyclotomicGateSet_mem_localizedCyclotomic hk) hC_over _ _

end

end Papers.arxiv_2405_08136
