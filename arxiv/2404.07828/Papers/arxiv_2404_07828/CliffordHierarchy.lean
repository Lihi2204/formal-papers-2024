module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kissinger, John van de Wetering,
   "Scalable Spider Nests (...Or How to Graphically Grok Transversal Non-Clifford Gates)",
   arXiv:2404.07828, https://arxiv.org/abs/2404.07828, DOI: https://doi.org/10.4204/EPTCS.406.4.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliGroup
public import Papers.arxiv_2404_07828.Triorthogonal

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pauli Group, Clifford Group, Diagonal Clifford Hierarchy, and Theorem 1.2

This module defines the `n`-qubit Pauli group `IsPauliGate` (from `Cslib.Quantum.PauliGroup`),
the Clifford group `IsClifford` (`𝒞_2`), and the third level of the diagonal Clifford hierarchy
`IsDiagCliffordHierarchy3` (`𝒟_3`), and completes **Theorem 1.2 (`thm:gadget-triortho`)** of
Kissinger and van de Wetering (`arXiv:2404.07828`):

* `isClifford_phaseGadgetUnitary_iff`: `U_M` is Clifford iff `M` is semi-triorthogonal.
* `gadget_triortho`: full Theorem 1.2 combining the Clifford and identity characterizations.
* `phaseGadgetUnitary_mem_diagCliffordHierarchy3`: every `π / 4` phase-gadget unitary `U_M`
  belongs to `𝒟_3`.
* `gadget_triortho_witnesses`: concrete non-vacuity separation witnesses (`T` vs `S` vs `I`).
-/

public section

namespace Papers.arxiv_2404_07828

open Finset Matrix Real

/-! ### 1. Multi-qubit Pauli group, Clifford group (`𝒞_2`), and `𝒟_3` -/

/-- The `n`-qubit Pauli operator `i^r (-1)^s X^a Z^b` as a unitary gate, defined directly from
`Cslib.Quantum.PauliGroup (Fin n)` with an overall phase `i^r`. -/
noncomputable def pauliGate {n : ℕ} (r : ZMod 4) (p : Cslib.Quantum.PauliGroup (Fin n)) :
    Cslib.Quantum.Gate n :=
  ⟨Matrix.of fun y x ↦
      if y = x + p.x then
        Complex.I ^ r.val * (if p.sign then (-1 : ℂ) else 1) *
          (if p.z ⬝ᵥ x then (-1 : ℂ) else 1)
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (y + p.x)]
    · have hy : y + p.x + p.x = y := by
        ext i; simp only [Pi.add_apply]; cases y i <;> cases p.x i <;> decide
      rw [hy]
      simp only [↓reduceIte]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, map_mul, map_pow, Complex.star_def, Complex.conj_I]
        have hI : Complex.I ^ r.val * (-Complex.I) ^ r.val = 1 := by
          rw [← mul_pow]
          have : Complex.I * (-Complex.I) = 1 := by simp
          rw [this, one_pow]
        cases p.sign <;> cases (p.z ⬝ᵥ (y + p.x)) <;>
          simp only [↓reduceIte, Bool.false_eq_true, map_one, map_neg, mul_one, mul_neg, neg_mul,
            neg_neg] <;>
          exact hI
      · simp [hyx, Ne.symm hyx]
    · intro z _ hz
      have hne : y ≠ z + p.x := by
        intro heq
        apply hz
        rw [heq]
        ext i; simp only [Pi.add_apply]; cases z i <;> cases p.x i <;> decide
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm⟩

@[simp]
theorem pauliGate_apply {n : ℕ} (r : ZMod 4) (p : Cslib.Quantum.PauliGroup (Fin n))
    (y x : Fin n → Bool) :
    (pauliGate r p : Matrix _ _ ℂ) y x =
      if y = x + p.x then
        Complex.I ^ r.val * (if p.sign then (-1 : ℂ) else 1) *
          (if p.z ⬝ᵥ x then (-1 : ℂ) else 1)
      else 0 := by rfl

/-- A gate `U : Cslib.Quantum.Gate n` belongs to the `n`-qubit Pauli group `𝒫_n = 𝒞_1`. -/
def IsPauliGate {n : ℕ} (U : Cslib.Quantum.Gate n) : Prop :=
  ∃ (r : ZMod 4) (p : Cslib.Quantum.PauliGroup (Fin n)), U = pauliGate r p

/-- A gate `U : Cslib.Quantum.Gate n` is **Clifford** (`U ∈ 𝒞_2`) iff conjugation by `U` maps
every Pauli gate to a Pauli gate. -/
def IsClifford {n : ℕ} (U : Cslib.Quantum.Gate n) : Prop :=
  ∀ P : Cslib.Quantum.Gate n, IsPauliGate P → IsPauliGate (U * P * U⁻¹)

/-- A gate `U : Cslib.Quantum.Gate n` is in the **third level of the Clifford hierarchy**
(`U ∈ 𝒞_3`) iff conjugation by `U` maps every Pauli gate to a Clifford gate. -/
def IsCliffordHierarchy3 {n : ℕ} (U : Cslib.Quantum.Gate n) : Prop :=
  ∀ P : Cslib.Quantum.Gate n, IsPauliGate P → IsClifford (U * P * U⁻¹)

/-- A gate `U : Cslib.Quantum.Gate n` is **diagonal** in the computational basis. -/
def IsDiagonalGate {n : ℕ} (U : Cslib.Quantum.Gate n) : Prop :=
  ∀ y x : Fin n → Bool, y ≠ x → (U : Matrix _ _ ℂ) y x = 0

/-- A gate belongs to `𝒟_3`, the diagonal unitaries at the third level of the Clifford
hierarchy. -/
def IsDiagCliffordHierarchy3 {n : ℕ} (U : Cslib.Quantum.Gate n) : Prop :=
  IsDiagonalGate U ∧ IsCliffordHierarchy3 U

private theorem bool_zero_eq_false : (0 : Bool) = false := rfl

private theorem boolToZMod2_add (a b : Bool) :
    boolToZMod2 (a + b) = boolToZMod2 a + boolToZMod2 b :=
  boolToZMod2_xor a b

private theorem pow_I_add (r₁ r₂ : ZMod 4) :
    Complex.I ^ r₁.val * Complex.I ^ r₂.val = Complex.I ^ (r₁ + r₂).val := by
  rw [← pow_add]
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by ring
  have hmod := Nat.div_add_mod (r₁.val + r₂.val) 4
  have hval : (r₁ + r₂).val = (r₁.val + r₂.val) % 4 := ZMod.val_add r₁ r₂
  rw [← hmod, hval, pow_add, pow_mul, h4, one_pow, one_mul]

private theorem pow_I_mul_sign (r : ZMod 4) (s : Bool) :
    Complex.I ^ r.val * (if s then (-1 : ℂ) else 1) =
      Complex.I ^ (r + if s then 2 else 0).val := by
  cases s
  · simp
  · simp only [↓reduceIte]
    have h2 : (2 : ZMod 4).val = 2 := by decide
    rw [← pow_I_add, h2, Complex.I_sq]

/-- Product of two Pauli gates is a Pauli gate. -/
theorem IsPauliGate.mul {n : ℕ} {P Q : Cslib.Quantum.Gate n}
    (hP : IsPauliGate P) (hQ : IsPauliGate Q) : IsPauliGate (P * Q) := by
  rcases hP with ⟨r₁, p, rfl⟩
  rcases hQ with ⟨r₂, q, rfl⟩
  refine ⟨r₁ + r₂, p * q, ?_⟩
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, pauliGate_apply]
  rw [Finset.sum_eq_single (x + q.x)]
  · simp only [pauliGate_apply, ↓reduceIte, Cslib.Quantum.PauliGroup.mul_x,
      Cslib.Quantum.PauliGroup.mul_sign, Cslib.Quantum.PauliGroup.mul_z]
    have hassoc : x + q.x + p.x = x + (p.x + q.x) := by
      ext i; simp only [Pi.add_apply]; cases x i <;> cases p.x i <;> cases q.x i <;> decide
    rw [hassoc]
    by_cases hy : y = x + (p.x + q.x)
    · subst hy
      simp only [↓reduceIte]
      have hdot : p.z ⬝ᵥ (x + q.x) = p.z ⬝ᵥ x + p.z ⬝ᵥ q.x := dotProduct_add p.z x q.x
      have hdot2 : (p.z + q.z) ⬝ᵥ x = p.z ⬝ᵥ x + q.z ⬝ᵥ x := add_dotProduct p.z q.z x
      have hsign : ∀ a b : Bool,
          (if a + b then (-1 : ℂ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
        intro a b
        have hx : a + b = xor a b := rfl
        rw [hx]; cases a <;> cases b <;> simp
      simp only [hdot, hdot2, hsign]
      rw [← pow_I_add]; ring
    · simp [hy]
  · intro z _ hz
    simp [pauliGate_apply, hz]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Conjugation of a Pauli gate by a diagonal gate `diagGate θ`. -/
theorem diagGate_conj_pauliGate {n : ℕ} (θ : (Fin n → Bool) → ℝ)
    (r : ZMod 4) (p : Cslib.Quantum.PauliGroup (Fin n)) (y x : Fin n → Bool) :
    ((diagGate θ * pauliGate r p * (diagGate θ)⁻¹ : Cslib.Quantum.Gate n) : Matrix _ _ ℂ) y x =
      if y = x + p.x then
        Complex.exp (Complex.I * ((θ (x + p.x) - θ x : ℝ) : ℂ)) *
          (Complex.I ^ r.val * (if p.sign then (-1 : ℂ) else 1) *
            (if p.z ⬝ᵥ x then (-1 : ℂ) else 1))
      else 0 := by
  rw [diagGate_inv, Submonoid.coe_mul, Submonoid.coe_mul]
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [diagGate_apply, pauliGate_apply, ↓reduceIte]
      by_cases hy : y = x + p.x
      · subst hy
        simp only [↓reduceIte, Complex.ofReal_sub, Complex.ofReal_neg]
        rw [show Complex.I * ((θ (x + p.x) : ℂ) - (θ x : ℂ)) =
            Complex.I * (θ (x + p.x) : ℂ) + Complex.I * -(θ x : ℂ) by ring, Complex.exp_add]
        ring
      · simp [hy]
    · intro z _ hzy; simp [diagGate_apply, Ne.symm hzy]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hzx; simp [diagGate_apply, hzx]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem bool_dotProduct_eq_decide {n : ℕ} (b x : Fin n → Bool) :
    (b ⬝ᵥ x) = decide (vecToZMod2 b ⬝ᵥ vecToZMod2 x ≠ 0) := by
  have h : boolToZMod2 (b ⬝ᵥ x) = vecToZMod2 b ⬝ᵥ vecToZMod2 x := by
    simp only [dotProduct, vecToZMod2_apply]
    have hsum : ∀ (S : Finset (Fin n)),
        boolToZMod2 (∑ i ∈ S, b i * x i) = ∑ i ∈ S, boolToZMod2 (b i) * boolToZMod2 (x i) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [bool_zero_eq_false]
      | insert u S hu ih =>
        rw [Finset.sum_insert hu, Finset.sum_insert hu, ← ih]
        change boolToZMod2 (xor (b u && x u) (∑ i ∈ S, b i * x i)) = _
        rw [boolToZMod2_xor, boolToZMod2_and]
    exact hsum Finset.univ
  rw [← h, ← boolToZMod2_symm_eq]
  exact (boolToZMod2.left_inv _).symm

private theorem pow_I_mul_dotProduct_eq_exp {n : ℕ} (r : ZMod 4) (b x : Fin n → Bool) :
    Complex.I ^ r.val * (if b ⬝ᵥ x then (-1 : ℂ) else 1) =
      Complex.exp (Complex.I * ((π / 4 : ℝ) *
        ((2 * (r.val : ℤ) + 4 * ((vecToZMod2 b ⬝ᵥ vecToZMod2 x).val : ℤ) : ℤ) : ℝ) : ℂ)) := by
  have hpi2 : Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hpi : Complex.exp (Complex.I * ((π : ℝ) : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi, Complex.sin_pi]
  have hsplit : Complex.I * ((π / 4 : ℝ) *
      ((2 * (r.val : ℤ) + 4 * ((vecToZMod2 b ⬝ᵥ vecToZMod2 x).val : ℤ) : ℤ) : ℝ) : ℂ) =
      (r.val : ℕ) * (Complex.I * ((π / 2 : ℝ) : ℂ)) +
      ((vecToZMod2 b ⬝ᵥ vecToZMod2 x).val : ℕ) * (Complex.I * ((π : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_nat_mul, hpi2, hpi,
    bool_dotProduct_eq_decide]
  have hv : vecToZMod2 b ⬝ᵥ vecToZMod2 x = 0 ∨ vecToZMod2 b ⬝ᵥ vecToZMod2 x = 1 := by
    generalize vecToZMod2 b ⬝ᵥ vecToZMod2 x = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hv with h | h <;> simp [h, ZMod.val_one]

/-- A diagonal gate `diagGate θ` is Clifford iff for every single-qubit bit flip `e_a`,
the phase difference `exp (I (θ(x ⊕ e_a) - θ(x)))` is a linear character
`i^{r_a} (-1)^{b_a · x}`. -/
theorem isClifford_diagGate_iff {n : ℕ} (θ : (Fin n → Bool) → ℝ) :
    IsClifford (diagGate θ) ↔
      ∀ a : Fin n, ∃ (r : ZMod 4) (b : Fin n → Bool), ∀ x : Fin n → Bool,
        Complex.exp (Complex.I * ((θ (x + Pi.single a true) - θ x : ℝ) : ℂ)) =
          Complex.I ^ r.val * (if b ⬝ᵥ x then (-1 : ℂ) else 1) := by
  constructor
  · intro hC a
    let Xa : Cslib.Quantum.PauliGroup (Fin n) := Cslib.Quantum.PauliGroup.ofX (Pi.single a true)
    obtain ⟨r, q, hq⟩ := hC (pauliGate 0 Xa) ⟨0, Xa, rfl⟩
    have hqx : q.x = Pi.single a true := by
      have h0 := congrFun (congrFun (congrArg Subtype.val hq) (0 + q.x)) 0
      rw [diagGate_conj_pauliGate, pauliGate_apply] at h0
      simp only [↓reduceIte, Xa, Cslib.Quantum.PauliGroup.ofX] at h0
      by_contra hne
      have hne' : (0 : Fin n → Bool) + q.x ≠ 0 + Pi.single a true := by
        simpa using hne
      simp only [hne', ↓reduceIte] at h0
      have hnz : Complex.I ^ r.val * (if q.sign then (-1 : ℂ) else 1) *
          (if q.z ⬝ᵥ (0 : Fin n → Bool) then (-1 : ℂ) else 1) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) ?_) ?_
        · cases q.sign <;> norm_num
        · cases (q.z ⬝ᵥ (0 : Fin n → Bool)) <;> norm_num
      exact hnz h0.symm
    refine ⟨r + if q.sign then 2 else 0, q.z, fun x ↦ ?_⟩
    have hx := congrFun (congrFun (congrArg Subtype.val hq) (x + Pi.single a true)) x
    rw [diagGate_conj_pauliGate, pauliGate_apply, hqx] at hx
    simp only [↓reduceIte, Xa, Cslib.Quantum.PauliGroup.ofX, ZMod.val_zero, pow_zero,
      Bool.false_eq_true, mul_one, zero_dotProduct, bool_zero_eq_false] at hx
    rw [hx, pow_I_mul_sign]
  · intro h P hP
    rcases hP with ⟨r₀, p, rfl⟩
    have hZ : ∀ b : Fin n → Bool,
        diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofZ b) * (diagGate θ)⁻¹ =
          pauliGate 0 (Cslib.Quantum.PauliGroup.ofZ b) := by
      intro b
      apply Subtype.ext; ext y x
      rw [diagGate_conj_pauliGate, pauliGate_apply]
      simp [Cslib.Quantum.PauliGroup.ofZ]
    have hX_single : ∀ a : Fin n,
        IsPauliGate (diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (Pi.single a true)) *
          (diagGate θ)⁻¹) := by
      intro a
      obtain ⟨r, b, hrb⟩ := h a
      refine ⟨r, ⟨false, Pi.single a true, b⟩, ?_⟩
      apply Subtype.ext; ext y x
      rw [diagGate_conj_pauliGate, pauliGate_apply]
      simp only [Cslib.Quantum.PauliGroup.ofX, ZMod.val_zero, pow_zero, Bool.false_eq_true,
        ↓reduceIte, mul_one, zero_dotProduct, bool_zero_eq_false]
      by_cases hy : y = x + Pi.single a true
      · subst hy
        simp only [↓reduceIte]
        exact hrb x
      · simp [hy]
    have hX : ∀ v : Fin n → Bool,
        IsPauliGate (diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofX v) *
          (diagGate θ)⁻¹) := by
      intro v
      have hdecomp : ∀ S : Finset (Fin n),
          IsPauliGate (diagGate θ *
            pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (fun i ↦ decide (i ∈ S))) *
            (diagGate θ)⁻¹) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have h0 : (fun i : Fin n ↦ decide (i ∈ (∅ : Finset (Fin n)))) = 0 := by
            ext i; simp [bool_zero_eq_false]
          rw [h0]
          refine ⟨0, 1, ?_⟩
          apply Subtype.ext; ext y x
          rw [diagGate_conj_pauliGate, pauliGate_apply]
          simp [Cslib.Quantum.PauliGroup.ofX]
        | insert a S ha ih =>
          have hadd : (fun i : Fin n ↦ decide (i ∈ insert a S)) =
              Pi.single a true + (fun i : Fin n ↦ decide (i ∈ S)) := by
            ext i
            simp only [Pi.add_apply]
            by_cases hia : i = a
            · subst hia
              have hnot : decide (i ∈ S) = false := by simp [ha]
              simp only [Finset.mem_insert_self, decide_true, Pi.single_eq_same, hnot]
              rfl
            · have hsingle : (Pi.single a true : Fin n → Bool) i = false := by
                rw [Pi.single_eq_of_ne hia]; rfl
              simp only [Finset.mem_insert, hia, false_or, hsingle]
              cases decide (i ∈ S) <;> rfl
          have hmul : pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (fun i ↦ decide (i ∈ insert a S))) =
              pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (Pi.single a true)) *
                pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (fun i ↦ decide (i ∈ S))) := by
            rw [hadd]
            apply Subtype.ext; ext y x
            rw [Submonoid.coe_mul, Matrix.mul_apply, pauliGate_apply]
            rw [Finset.sum_eq_single (x + fun i ↦ decide (i ∈ S))]
            · simp only [pauliGate_apply, Cslib.Quantum.PauliGroup.ofX, ZMod.val_zero, pow_zero,
                Bool.false_eq_true, ↓reduceIte, mul_one, zero_dotProduct, bool_zero_eq_false]
              have hassoc : x + (fun i ↦ decide (i ∈ S)) + Pi.single a true =
                  x + (Pi.single a true + fun i ↦ decide (i ∈ S)) := by
                ext i; simp only [Pi.add_apply]
                cases x i <;> cases (Pi.single a true : Fin n → Bool) i <;>
                  cases decide (i ∈ S) <;> decide
              rw [hassoc]
            · intro z _ hz; simp [pauliGate_apply, Cslib.Quantum.PauliGroup.ofX, hz]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          have hconj :
              diagGate θ *
                pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (fun i ↦ decide (i ∈ insert a S))) *
                (diagGate θ)⁻¹ =
              (diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (Pi.single a true)) *
                (diagGate θ)⁻¹) *
              (diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofX (fun i ↦ decide (i ∈ S))) *
                (diagGate θ)⁻¹) := by
            rw [hmul]; group
          rw [hconj]
          exact (hX_single a).mul ih
      have hv_eq : v = fun i ↦ decide (i ∈ Finset.univ.filter (fun i ↦ v i = true)) := by
        ext i; cases hv : v i <;> simp [hv]
      rw [hv_eq]
      exact hdecomp _
    let r' : ZMod 4 := r₀ + if p.sign then 2 else 0
    have hp_eq : pauliGate r₀ p =
        pauliGate r' 1 *
          (pauliGate 0 (Cslib.Quantum.PauliGroup.ofX p.x) *
            pauliGate 0 (Cslib.Quantum.PauliGroup.ofZ p.z)) := by
      apply Subtype.ext; ext y x
      rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · simp only [pauliGate_apply, Cslib.Quantum.PauliGroup.ofX, Cslib.Quantum.PauliGroup.ofZ,
            Cslib.Quantum.PauliGroup.one_x, Cslib.Quantum.PauliGroup.one_sign,
            Cslib.Quantum.PauliGroup.one_z, add_zero, ZMod.val_zero, pow_zero, Bool.false_eq_true,
            ↓reduceIte, mul_one, one_mul, zero_dotProduct, bool_zero_eq_false]
          by_cases hy : y = x + p.x
          · subst hy
            simp only [↓reduceIte, one_mul]
            rw [pow_I_mul_sign]
          · simp [hy]
        · intro z _ hzx
          simp [pauliGate_apply, Cslib.Quantum.PauliGroup.ofZ, hzx]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hzy
        simp [pauliGate_apply, Cslib.Quantum.PauliGroup.one_x, Ne.symm hzy]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hscalar : diagGate θ * pauliGate r' 1 * (diagGate θ)⁻¹ = pauliGate r' 1 := by
      apply Subtype.ext; ext y x
      rw [diagGate_conj_pauliGate, pauliGate_apply]
      simp [Cslib.Quantum.PauliGroup.one_x]
    have hconj : diagGate θ * pauliGate r₀ p * (diagGate θ)⁻¹ =
        (diagGate θ * pauliGate r' 1 * (diagGate θ)⁻¹) *
        ((diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofX p.x) * (diagGate θ)⁻¹) *
         (diagGate θ * pauliGate 0 (Cslib.Quantum.PauliGroup.ofZ p.z) * (diagGate θ)⁻¹)) := by
      rw [hp_eq]; group
    rw [hconj, hscalar, hZ]
    exact IsPauliGate.mul ⟨r', 1, rfl⟩ ((hX p.x).mul ⟨0, Cslib.Quantum.PauliGroup.ofZ p.z, rfl⟩)

/-! ### 2. Discrete derivative of `phasePolyWeight` and Clifford half of Theorem 1.2 -/

private theorem phasePolyWeight_flip_sub_mod_eight {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) (a : Fin n) (x : Fin n → ZMod 2) :
    ((phasePolyWeight M (x + Pi.single a 1) : ℤ) - (phasePolyWeight M x : ℤ) : ZMod 8) =
      ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) * ((x a).val : ZMod 8) -
      2 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) * ((x j).val : ZMod 8)) +
      4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) * ((x a * x j).val : ZMod 8)) +
      4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ r ∈ Finset.univ.filter (fun r ↦ j < r ∧ r ≠ a),
              ((∑ l : Fin k, (M l a * M l j * M l r).val : ℕ) : ZMod 8) *
                ((x j * x r).val : ZMod 8)) := by
  rw [phasePolyWeight_eq_sum, phasePolyWeight_eq_sum]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hrow : ∀ l : Fin k,
      (((M l ⬝ᵥ (x + Pi.single a 1)).val : ZMod 8) - ((M l ⬝ᵥ x).val : ZMod 8)) =
      ((M l a).val : ZMod 8) -
      2 * ((M l a).val : ZMod 8) * ((x a).val : ZMod 8) -
      2 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ((M l a * M l j).val : ZMod 8) * ((x j).val : ZMod 8)) +
      4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ((M l a * M l j).val : ZMod 8) * ((x a * x j).val : ZMod 8)) +
      4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ r ∈ Finset.univ.filter (fun r ↦ j < r ∧ r ≠ a),
              ((M l a * M l j * M l r).val : ZMod 8) * ((x j * x r).val : ZMod 8)) := by
    intro l
    have hdot : M l ⬝ᵥ (x + Pi.single a 1) = (M l ⬝ᵥ x) + M l a := by
      simp [dotProduct_add]
    rw [hdot]
    have hadd := congrArg (Int.cast : ℤ → ZMod 8) (zmod2_val_add_int (M l ⬝ᵥ x) (M l a))
    push_cast at hadd
    have hdiff : (((M l ⬝ᵥ x + M l a).val : ZMod 8) - ((M l ⬝ᵥ x).val : ZMod 8)) =
        ((M l a).val : ZMod 8) - 2 * ((M l a).val : ZMod 8) * ((M l ⬝ᵥ x).val : ZMod 8) := by
      linear_combination hadd
    rw [hdiff]
    have hexp := xor_val_mod_eight (fun i ↦ M l i * x i)
    have hdot' : (∑ i : Fin n, M l i * x i) = M l ⬝ᵥ x := rfl
    rw [hdot'] at hexp
    have hcast' : (((M l ⬝ᵥ x).val : ℤ) : ZMod 8) = ((M l ⬝ᵥ x).val : ZMod 8) := by
      push_cast; rfl
    rw [hcast'] at hexp
    rw [hexp]
    have h8_0 : (2 : ZMod 8) * 4 = 0 := by decide
    have h2_mul :
        2 * ((M l a).val : ZMod 8) *
          ((∑ i : Fin n, ((M l i * x i).val : ZMod 8)) -
           2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
                  ((M l i * x i * (M l j * x j)).val : ZMod 8)) +
           4 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
                  ∑ r ∈ Finset.univ.filter (j < ·),
                    ((M l i * x i * (M l j * x j) * (M l r * x r)).val : ZMod 8))) =
        2 * ((M l a).val : ZMod 8) * (∑ i : Fin n, ((M l i * x i).val : ZMod 8)) -
        4 * ((M l a).val : ZMod 8) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ((M l i * x i * (M l j * x j)).val : ZMod 8)) := by
      let T3 : ZMod 8 := ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
        ∑ r ∈ Finset.univ.filter (j < ·),
          ((M l i * x i * (M l j * x j) * (M l r * x r)).val : ZMod 8)
      have h0 : 2 * ((M l a).val : ZMod 8) * (4 * T3) = 0 := by
        calc
          2 * ((M l a).val : ZMod 8) * (4 * T3) =
              ((2 : ZMod 8) * 4) * ((M l a).val : ZMod 8) * T3 := by ring
          _ = 0 := by rw [h8_0, zero_mul, zero_mul]
      change 2 * ((M l a).val : ZMod 8) *
          ((∑ i : Fin n, ((M l i * x i).val : ZMod 8)) -
           2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
                  ((M l i * x i * (M l j * x j)).val : ZMod 8)) + 4 * T3) = _
      calc
        2 * ((M l a).val : ZMod 8) *
            ((∑ i : Fin n, ((M l i * x i).val : ZMod 8)) -
             2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
                    ((M l i * x i * (M l j * x j)).val : ZMod 8)) + 4 * T3) =
          2 * ((M l a).val : ZMod 8) * (∑ i : Fin n, ((M l i * x i).val : ZMod 8)) -
          4 * ((M l a).val : ZMod 8) *
            (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
              ((M l i * x i * (M l j * x j)).val : ZMod 8)) +
          2 * ((M l a).val : ZMod 8) * (4 * T3) := by ring
        _ = _ := by rw [h0, add_zero]
    rw [h2_mul]
    have hlin : ((M l a).val : ZMod 8) * (∑ i : Fin n, ((M l i * x i).val : ZMod 8)) =
        ((M l a).val : ZMod 8) * ((x a).val : ZMod 8) +
        ∑ j ∈ Finset.univ.filter (· ≠ a),
          ((M l a * M l j).val : ZMod 8) * ((x j).val : ZMod 8) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), mul_add, Finset.mul_sum]
      congr 1
      · rw [zmod2_val_mul, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, ← zmod2_val_mul,
          zmod2_mul_self]
      · have hfilt : Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by ext j; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [zmod2_val_mul, zmod2_val_mul, Nat.cast_mul, Nat.cast_mul]; ring
    have hquad :
        4 * ((M l a).val : ZMod 8) *
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
            ((M l i * x i * (M l j * x j)).val : ZMod 8)) =
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              ((M l a * M l j).val : ZMod 8) * ((x a * x j).val : ZMod 8)) +
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              ∑ r ∈ Finset.univ.filter (fun r ↦ j < r ∧ r ≠ a),
                ((M l a * M l j * M l r).val : ZMod 8) * ((x j * x r).val : ZMod 8)) := by
      have hterm_q : ∀ i j : Fin n,
          ((M l a).val : ZMod 8) * ((M l i * x i * (M l j * x j)).val : ZMod 8) =
          ((M l a * M l i * M l j).val : ZMod 8) * ((x i * x j).val : ZMod 8) := by
        intro i j
        have hm : M l i * x i * (M l j * x j) = (M l i * M l j) * (x i * x j) := by ring
        rw [hm, zmod2_val_mul, zmod2_val_mul, zmod2_val_mul, zmod2_val_mul, zmod2_val_mul]
        push_cast; ring
      rw [mul_assoc (4 : ZMod 8), ← mul_add]
      congr 1
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, hterm_q]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hfilt : Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by ext j; simp
      rw [hfilt]
      have hsplit_inner : ∀ i ∈ Finset.univ.filter (· ≠ a),
          (∑ j ∈ Finset.univ.filter (i < ·),
            ((M l a * M l i * M l j).val : ZMod 8) * ((x i * x j).val : ZMod 8)) =
          (if i < a then ((M l a * M l i).val : ZMod 8) * ((x a * x i).val : ZMod 8) else 0) +
          (∑ r ∈ Finset.univ.filter (fun r ↦ i < r ∧ r ≠ a),
            ((M l a * M l i * M l r).val : ZMod 8) * ((x i * x r).val : ZMod 8)) := by
        intro i _
        by_cases hia : i < a
        · simp only [hia, ↓reduceIte]
          have ha_mem : a ∈ Finset.univ.filter (i < ·) := by simp [hia]
          rw [← Finset.add_sum_erase _ _ ha_mem]
          congr 1
          · rw [mul_right_comm (M l a) (M l i) (M l a), zmod2_mul_self, mul_comm (x i) (x a)]
          · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext r; simp [and_comm]
        · simp only [hia, ↓reduceIte, zero_add]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hir ↦ ⟨hir, fun hra ↦ hia (hra ▸ hir)⟩, fun h ↦ h.1⟩
      rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib, ← add_assoc]
      congr 1
      have ha_part : (∑ j ∈ Finset.univ.filter (a < ·),
          ((M l a * M l a * M l j).val : ZMod 8) * ((x a * x j).val : ZMod 8)) =
          ∑ j ∈ Finset.univ.filter (a < ·),
            ((M l a * M l j).val : ZMod 8) * ((x a * x j).val : ZMod 8) := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [zmod2_mul_self]
      rw [ha_part]
      have hlt_part :
          (∑ i ∈ Finset.univ.filter (· ≠ a),
            if i < a then ((M l a * M l i).val : ZMod 8) * ((x a * x i).val : ZMod 8) else 0) =
          ∑ j ∈ Finset.univ.filter (· < a),
            ((M l a * M l j).val : ZMod 8) * ((x a * x j).val : ZMod 8) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
      rw [hlt_part, add_comm, ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
    linear_combination -2 * hlin + hquad
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        rw [← Finset.sum_mul, ← Finset.mul_sum]
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul]
    · congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
  · congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]

private theorem zmod8_two_mul_val_mod4 (m : ℕ) :
    (2 : ZMod 8) * (((m : ZMod 4)).val : ZMod 8) = 2 * (m : ZMod 8) := by
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod m 4
  have h8 : (2 : ZMod 8) * 4 = 0 := by decide
  conv_rhs => rw [← hdiv]
  push_cast
  calc (2 : ZMod 8) * ((m % 4 : ℕ) : ZMod 8) =
      ((2 : ZMod 8) * 4) * ((m / 4 : ℕ) : ZMod 8) + 2 * ((m % 4 : ℕ) : ZMod 8) := by
        rw [h8, zero_mul, zero_add]
    _ = 2 * (4 * ((m / 4 : ℕ) : ZMod 8) + ((m % 4 : ℕ) : ZMod 8)) := by ring

private theorem zmod8_four_mul_val_mod2 (m : ℕ) :
    (4 : ZMod 8) * (((m : ZMod 2)).val : ZMod 8) = 4 * (m : ZMod 8) := by
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod m 2
  have h8 : (4 : ZMod 8) * 2 = 0 := by decide
  conv_rhs => rw [← hdiv]
  push_cast
  calc (4 : ZMod 8) * ((m % 2 : ℕ) : ZMod 8) =
      ((4 : ZMod 8) * 2) * ((m / 2 : ℕ) : ZMod 8) + 4 * ((m % 2 : ℕ) : ZMod 8) := by
        rw [h8, zero_mul, zero_add]
    _ = 4 * (2 * ((m / 2 : ℕ) : ZMod 8) + ((m % 2 : ℕ) : ZMod 8)) := by ring

private theorem zmod8_four_mul_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    (4 : ZMod 8) * ((∑ i ∈ S, f i).val : ZMod 8) = ∑ i ∈ S, 4 * ((f i).val : ZMod 8) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu, ← ih]
    have h4 : ∀ a b : ZMod 2,
        (4 : ZMod 8) * ((a + b).val : ZMod 8) = 4 * (a.val : ZMod 8) + 4 * (b.val : ZMod 8) := by
      intro a b; fin_cases a <;> fin_cases b <;> rfl
    exact h4 _ _

private theorem zmod8_neg_four_mul (m : ℕ) :
    -(2 * ((2 * m : ℕ) : ZMod 8)) = 4 * ((m % 2 : ℕ) : ZMod 8) := by
  have hdiv := Nat.div_add_mod m 2
  have h8 : (4 : ZMod 8) * 2 = 0 := by decide
  have hneg4 : -(4 : ZMod 8) = 4 := by decide
  conv_lhs => rw [← hdiv]
  push_cast
  calc -(2 * (2 * (2 * ((m / 2 : ℕ) : ZMod 8) + ((m % 2 : ℕ) : ZMod 8)))) =
      -((4 * 2 : ZMod 8) * ((m / 2 : ℕ) : ZMod 8)) + (-(4 : ZMod 8)) * ((m % 2 : ℕ) : ZMod 8) := by
        ring
    _ = 4 * ((m % 2 : ℕ) : ZMod 8) := by rw [h8, zero_mul, neg_zero, zero_add, hneg4]

private theorem phasePolyWeight_flip_at_zero {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    (a : Fin n) :
    ((phasePolyWeight M (0 + Pi.single a 1) : ℤ) - (phasePolyWeight M 0 : ℤ) : ZMod 8) =
      ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) := by
  rw [phasePolyWeight_flip_sub_mod_eight]
  simp

private theorem phasePolyWeight_flip_at_single {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    {a c : Fin n} (hac : a ≠ c) :
    ((phasePolyWeight M (Pi.single c 1 + Pi.single a 1) : ℤ) -
      (phasePolyWeight M (Pi.single c 1) : ℤ) : ZMod 8) =
      ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l a * M l c).val : ℕ) : ZMod 8) := by
  rw [phasePolyWeight_flip_sub_mod_eight]
  have hca : (Pi.single c (1 : ZMod 2) : Fin n → ZMod 2) a = 0 := Pi.single_eq_of_ne hac 1
  rw [hca]
  have hs1 : (∑ u ∈ Finset.univ.filter (· ≠ a),
      ((∑ l : Fin k, (M l a * M l u).val : ℕ) : ZMod 8) *
        (((Pi.single c (1 : ZMod 2) : Fin n → ZMod 2) u).val : ZMod 8)) =
      ((∑ l : Fin k, (M l a * M l c).val : ℕ) : ZMod 8) := by
    rw [Finset.sum_eq_single c]
    · simp [ZMod.val_one]
    · intro u _ huc; simp [Pi.single_eq_of_ne huc]
    · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac.symm⟩) hm
  have hs2 : (∑ u ∈ Finset.univ.filter (· ≠ a),
      ∑ v ∈ Finset.univ.filter (fun v ↦ u < v ∧ v ≠ a),
        ((∑ l : Fin k, (M l a * M l u * M l v).val : ℕ) : ZMod 8) *
          (((Pi.single c (1 : ZMod 2) : Fin n → ZMod 2) u *
            (Pi.single c (1 : ZMod 2) : Fin n → ZMod 2) v).val : ZMod 8)) = 0 := by
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    have huv : u ≠ v := (Finset.mem_filter.mp hv).2.1.ne
    by_cases huc : u = c
    · subst huc; simp [Pi.single_eq_of_ne huv.symm]
    · simp [Pi.single_eq_of_ne huc]
  rw [hs1, hs2]
  simp

private theorem phasePolyWeight_flip_at_pair {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2))
    {a j t : Fin n} (haj : a ≠ j) (hat : a ≠ t) (hjt : j < t) :
    ((phasePolyWeight M (Pi.single j 1 + Pi.single t 1 + Pi.single a 1) : ℤ) -
      (phasePolyWeight M (Pi.single j 1 + Pi.single t 1) : ℤ) : ZMod 8) =
      ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) -
      2 * ((∑ l : Fin k, (M l a * M l t).val : ℕ) : ZMod 8) +
      4 * ((∑ l : Fin k, (M l a * M l j * M l t).val : ℕ) : ZMod 8) := by
  let xjt : Fin n → ZMod 2 := Pi.single j 1 + Pi.single t 1
  have hxjt_apply : ∀ u : Fin n, xjt u = if u = j ∨ u = t then 1 else 0 := by
    intro u
    by_cases huj : u = j
    · subst huj; simp [xjt, Pi.single_eq_of_ne hjt.ne]
    · by_cases hut : u = t
      · subst hut; simp [xjt, Pi.single_eq_of_ne hjt.ne']
      · simp [xjt, huj, hut, Pi.single_eq_of_ne]
  have hxjt_a : xjt a = 0 := by simp [hxjt_apply, haj, hat]
  change ((phasePolyWeight M (xjt + Pi.single a 1) : ℤ) - (phasePolyWeight M xjt : ℤ) : ZMod 8) = _
  rw [phasePolyWeight_flip_sub_mod_eight, hxjt_a]
  have hlin : (∑ u ∈ Finset.univ.filter (· ≠ a),
      ((∑ l : Fin k, (M l a * M l u).val : ℕ) : ZMod 8) * ((xjt u).val : ZMod 8)) =
      ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) +
      ((∑ l : Fin k, (M l a * M l t).val : ℕ) : ZMod 8) := by
    have hmemj : j ∈ Finset.univ.filter (· ≠ a) := by simp [haj.symm]
    rw [← Finset.add_sum_erase _ _ hmemj]
    have hmemt : t ∈ (Finset.univ.filter (· ≠ a)).erase j := by simp [hat.symm, hjt.ne']
    rw [← Finset.add_sum_erase _ _ hmemt]
    have hrest : (∑ u ∈ ((Finset.univ.filter (· ≠ a)).erase j).erase t,
        ((∑ l : Fin k, (M l a * M l u).val : ℕ) : ZMod 8) * ((xjt u).val : ZMod 8)) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [hxjt_apply, hu.1, hu.2.1]
    rw [hrest, add_zero]
    simp [hxjt_apply, ZMod.val_one]
  have hquad : (∑ u ∈ Finset.univ.filter (· ≠ a),
      ∑ v ∈ Finset.univ.filter (fun v ↦ u < v ∧ v ≠ a),
        ((∑ l : Fin k, (M l a * M l u * M l v).val : ℕ) : ZMod 8) *
          ((xjt u * xjt v).val : ZMod 8)) =
      ((∑ l : Fin k, (M l a * M l j * M l t).val : ℕ) : ZMod 8) := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single t]
      · simp [hxjt_apply, ZMod.val_one]
      · intro v hv hvt
        have hjv : j < v := (Finset.mem_filter.mp hv).2.1
        simp [hxjt_apply, hjv.ne', hvt]
      · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hjt, hat.symm⟩) hm
    · intro u _ huj
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have huv : u < v := (Finset.mem_filter.mp hv).2.1
      by_cases hut : u = t
      · subst hut; simp [hxjt_apply, (lt_trans hjt huv).ne', huv.ne']
      · simp [hxjt_apply, huj, hut]
    · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, haj.symm⟩) hm
  rw [hlin, hquad]
  simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, sub_zero, zero_mul,
    Finset.sum_const_zero, add_zero]
  ring

/-- Characterization of `IsClifford (phaseGadgetUnitary M)` (Clifford half of Theorem 1.2):
`U_M` is Clifford if and only if `M` is semi-triorthogonal. -/
theorem isClifford_phaseGadgetUnitary_iff {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsClifford (phaseGadgetUnitary M) ↔ IsSemiTriorthogonal M := by
  rw [phaseGadgetUnitary_eq_diagGate, isClifford_diagGate_iff]
  have hchar : ∀ (a : Fin n) (r : ZMod 4) (b : Fin n → Bool) (x : Fin n → Bool),
      Complex.exp (Complex.I *
        (((π / 4) * (phasePolyWeight M (vecToZMod2 (x + Pi.single a true)) : ℝ) -
          (π / 4) * (phasePolyWeight M (vecToZMod2 x) : ℝ) : ℝ) : ℂ)) =
        Complex.I ^ r.val * (if b ⬝ᵥ x then (-1 : ℂ) else 1) ↔
      ((phasePolyWeight M (vecToZMod2 x + Pi.single a 1) : ℤ) -
        (phasePolyWeight M (vecToZMod2 x) : ℤ) : ZMod 8) =
        2 * (r.val : ZMod 8) + 4 * ((vecToZMod2 b ⬝ᵥ vecToZMod2 x).val : ZMod 8) := by
    intro a r b x
    have hflip : vecToZMod2 (x + Pi.single a true) = vecToZMod2 x + Pi.single a 1 := by
      ext i
      simp only [vecToZMod2_apply, Pi.add_apply, boolToZMod2_add]
      by_cases hia : i = a
      · subst hia; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hia, bool_zero_eq_false]
    rw [hflip, pow_I_mul_dotProduct_eq_exp]
    have hdiff_cast :
        (((π / 4) * (phasePolyWeight M (vecToZMod2 x + Pi.single a 1) : ℝ) -
          (π / 4) * (phasePolyWeight M (vecToZMod2 x) : ℝ) : ℝ) : ℂ) =
        ((π / 4 : ℝ) * (((phasePolyWeight M (vecToZMod2 x + Pi.single a 1) : ℤ) -
          (phasePolyWeight M (vecToZMod2 x) : ℤ) : ℤ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hdiff_cast, exp_pi_div_four_eq_iff]
    push_cast
    rfl
  constructor
  · intro h
    have hmod : ∀ a : Fin n, ∃ (r : ZMod 4) (b : Fin n → ZMod 2), ∀ x : Fin n → ZMod 2,
        ((phasePolyWeight M (x + Pi.single a 1) : ℤ) - (phasePolyWeight M x : ℤ) : ZMod 8) =
          2 * (r.val : ZMod 8) + 4 * ((b ⬝ᵥ x).val : ZMod 8) := by
      intro a
      obtain ⟨r, b, hrb⟩ := h a
      refine ⟨r, vecToZMod2 b, fun x ↦ ?_⟩
      have hx := (hchar a r b (vecToZMod2.symm x)).mp (hrb (vecToZMod2.symm x))
      simpa only [Equiv.apply_symm_apply] using hx
    have h1_even : ∀ a : Fin n, 2 ∣ ∑ l : Fin k, (M l a).val := by
      intro a
      obtain ⟨r, b, hrb⟩ := hmod a
      have h0 := hrb 0
      rw [phasePolyWeight_flip_at_zero, dotProduct_zero] at h0
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h0
      have hv := congrArg ZMod.val h0
      have h2r : (2 * (r.val : ZMod 8)).val = (2 * r.val) % 8 := by
        rw [show (2 : ZMod 8) * (r.val : ZMod 8) = ((2 * r.val : ℕ) : ZMod 8) by push_cast; rfl,
          ZMod.val_natCast]
      rw [ZMod.val_natCast, h2r] at hv
      omega
    have h2_even : ∀ a j : Fin n, a ≠ j → 2 ∣ ∑ l : Fin k, (M l a * M l j).val := by
      intro a j haj
      obtain ⟨r, b, hrb⟩ := hmod a
      have h0 := hrb 0
      have hj := hrb (Pi.single j 1)
      rw [phasePolyWeight_flip_at_zero, dotProduct_zero] at h0
      rw [phasePolyWeight_flip_at_single M haj] at hj
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h0
      have hneg : 2 * ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) =
          4 * ((b ⬝ᵥ Pi.single j 1).val : ZMod 8) := by
        have h4 : -(4 : ZMod 8) = 4 := by decide
        have hsub : -(2 * ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8)) =
            4 * ((b ⬝ᵥ Pi.single j 1).val : ZMod 8) := by linear_combination hj - h0
        calc 2 * ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) =
            -(4 * ((b ⬝ᵥ Pi.single j 1).val : ZMod 8)) := by linear_combination -hsub
          _ = (-(4 : ZMod 8)) * _ := by ring
          _ = 4 * _ := by rw [h4]
      have hv := congrArg ZMod.val hneg
      have hl : (2 * ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8)).val =
          (2 * ∑ l : Fin k, (M l a * M l j).val) % 8 := by
        rw [show (2 : ZMod 8) * _ = ((2 * ∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) by
          push_cast; rfl, ZMod.val_natCast]
      have hr : (4 * ((b ⬝ᵥ Pi.single j 1).val : ZMod 8)).val =
          (4 * (b ⬝ᵥ Pi.single j 1).val) % 8 := by
        rw [show (4 : ZMod 8) * _ = ((4 * (b ⬝ᵥ Pi.single j 1).val : ℕ) : ZMod 8) by
          push_cast; rfl, ZMod.val_natCast]
      rw [hl, hr] at hv
      omega
    have h3_even : ∀ a j t : Fin n, a ≠ j → a ≠ t → j < t →
        2 ∣ ∑ l : Fin k, (M l a * M l j * M l t).val := by
      intro a j t haj hat hjt
      obtain ⟨r, b, hrb⟩ := hmod a
      have h0 := hrb 0
      have hj := hrb (Pi.single j 1)
      have ht := hrb (Pi.single t 1)
      have hjt_eq := hrb (Pi.single j 1 + Pi.single t 1)
      rw [phasePolyWeight_flip_at_zero, dotProduct_zero] at h0
      rw [phasePolyWeight_flip_at_single M haj] at hj
      rw [phasePolyWeight_flip_at_single M hat] at ht
      rw [phasePolyWeight_flip_at_pair M haj hat hjt] at hjt_eq
      have h4add : ∀ u v : ZMod 2,
          (4 : ZMod 8) * ((u + v).val : ZMod 8) = 4 * (u.val : ZMod 8) + 4 * (v.val : ZMod 8) := by
        intro u v; fin_cases u <;> fin_cases v <;> rfl
      rw [dotProduct_add, h4add] at hjt_eq
      simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero] at h0
      have h4zero : 4 * ((∑ l : Fin k, (M l a * M l j * M l t).val : ℕ) : ZMod 8) = 0 := by
        linear_combination hjt_eq - hj - ht + h0
      have hdvd8 : 8 ∣ 4 * ∑ l : Fin k, (M l a * M l j * M l t).val := by
        rw [← ZMod.natCast_eq_zero_iff]; simpa using h4zero
      omega
    rw [isSemiTriorthogonal_iff]
    intro a j t
    by_cases haj : a = j
    · subst haj
      simp_rw [zmod2_mul_self]
      by_cases hat : a = t
      · subst hat; simp_rw [zmod2_mul_self]; exact h1_even a
      · exact h2_even a t hat
    · by_cases hat : a = t
      · subst hat
        have hsq : ∀ l : Fin k, M l a * M l j * M l a = M l a * M l j := fun l ↦ by
          rw [mul_right_comm, zmod2_mul_self]
        simp_rw [hsq]; exact h2_even a j haj
      · by_cases hjt : j = t
        · subst hjt
          have hsq : ∀ l : Fin k, M l a * M l j * M l j = M l a * M l j := fun l ↦ by
            rw [mul_assoc, zmod2_mul_self]
          simp_rw [hsq]; exact h2_even a j haj
        · rcases lt_or_gt_of_ne hjt with hlt | hgt
          · exact h3_even a j t haj hat hlt
          · convert h3_even a t j hat haj hgt using 2 with l; ring_nf
  · intro hSemi a
    rw [isSemiTriorthogonal_iff] at hSemi
    have h1 : 2 ∣ ∑ l : Fin k, (M l a).val := by
      simpa only [zmod2_mul_self] using hSemi a a a
    have h2 : ∀ j : Fin n, 2 ∣ ∑ l : Fin k, (M l a * M l j).val := fun j ↦ by
      simpa only [mul_assoc, zmod2_mul_self] using hSemi a j j
    obtain ⟨q_a, hq_a⟩ := h1
    let r : ZMod 4 := (q_a : ZMod 4)
    let b : Fin n → ZMod 2 := fun j ↦
      if j = a then (q_a : ZMod 2) else ((∑ l : Fin k, (M l a * M l j).val) / 2 : ℕ)
    refine ⟨r, vecToZMod2.symm b, fun x ↦ ?_⟩
    rw [hchar, Equiv.apply_symm_apply, phasePolyWeight_flip_sub_mod_eight]
    have h4_mul_even : ∀ m : ℕ, 2 ∣ m → (4 : ZMod 8) * (m : ZMod 8) = 0 := by
      rintro m ⟨q, rfl⟩
      have h8 : (4 : ZMod 8) * 2 = 0 := by decide
      push_cast
      calc (4 : ZMod 8) * (2 * (q : ZMod 8)) = (4 * 2) * (q : ZMod 8) := by ring
        _ = 0 := by rw [h8, zero_mul]
    have hq_quad : 4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
        ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) *
          ((vecToZMod2 x a * vecToZMod2 x j).val : ZMod 8)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ by rw [← mul_assoc, h4_mul_even _ (h2 j), zero_mul]
    have hq_cubic : 4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
        ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
          ((∑ l : Fin k, (M l a * M l j * M l t).val : ℕ) : ZMod 8) *
            ((vecToZMod2 x j * vecToZMod2 x t).val : ZMod 8)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun t _ ↦ by rw [← mul_assoc, h4_mul_even _ (hSemi a j t), zero_mul]
    rw [hq_quad, hq_cubic, add_zero, add_zero]
    have h2r : ((∑ l : Fin k, (M l a).val : ℕ) : ZMod 8) = 2 * (r.val : ZMod 8) := by
      rw [hq_a, Nat.cast_mul]
      exact (zmod8_two_mul_val_mod4 q_a).symm
    have hdot_expand : 4 * ((b ⬝ᵥ vecToZMod2 x).val : ZMod 8) =
        ∑ j : Fin n, 4 * ((b j).val : ZMod 8) * ((vecToZMod2 x j).val : ZMod 8) := by
      rw [dotProduct, zmod8_four_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [zmod2_val_mul, Nat.cast_mul, mul_assoc]
    rw [h2r, hdot_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hfilt : Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by ext j; simp
    rw [hfilt]
    have ha_term : -(2 * (2 * (r.val : ZMod 8)) * ((vecToZMod2 x a).val : ZMod 8)) =
        4 * ((b a).val : ZMod 8) * ((vecToZMod2 x a).val : ZMod 8) := by
      rw [← h2r, hq_a]
      have hba : (b a).val = q_a % 2 := by simp [b, ZMod.val_natCast]
      rw [hba]
      linear_combination zmod8_neg_four_mul q_a * ((vecToZMod2 x a).val : ZMod 8)
    have hrest_term : -(2 * ∑ j ∈ Finset.univ.filter (· ≠ a),
        ((∑ l : Fin k, (M l a * M l j).val : ℕ) : ZMod 8) * ((vecToZMod2 x j).val : ZMod 8)) =
        ∑ j ∈ Finset.univ.filter (· ≠ a),
          4 * ((b j).val : ZMod 8) * ((vecToZMod2 x j).val : ZMod 8) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hja : j ≠ a := (Finset.mem_filter.mp hj).2
      obtain ⟨qj, hqj⟩ := h2 j
      have hbj : (b j).val = qj % 2 := by
        simp only [b, hja, ↓reduceIte, hqj, Nat.mul_div_right _ (by decide : 0 < 2),
          ZMod.val_natCast]
      rw [hqj, hbj]
      linear_combination zmod8_neg_four_mul qj * ((vecToZMod2 x j).val : ZMod 8)
    linear_combination ha_term + hrest_term

/-- **Theorem 1.2 (`thm:gadget-triortho`)**:
For any `k × n` boolean matrix `M`, the `π / 4` phase-gadget unitary `U_M` is Clifford iff `M`
is semi-triorthogonal, and `U_M = I` iff `M` is triorthogonal. -/
theorem gadget_triortho {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    (IsClifford (phaseGadgetUnitary M) ↔ IsSemiTriorthogonal M) ∧
    (phaseGadgetUnitary M = 1 ↔ IsTriorthogonal M) :=
  ⟨isClifford_phaseGadgetUnitary_iff M, phaseGadgetUnitary_eq_one_iff M⟩

/-! ### 3. Membership in `𝒟_3` and concrete non-vacuity witnesses -/

private theorem isClifford_pauliGate {n : ℕ} (r : ZMod 4)
    (p : Cslib.Quantum.PauliGroup (Fin n)) : IsClifford (pauliGate r p) := by
  intro Q hQ
  have hinv : IsPauliGate (pauliGate r p)⁻¹ := by
    refine ⟨-r, p⁻¹, ?_⟩
    refine inv_eq_of_mul_eq_one_right ?_
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, OneMemClass.coe_one, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (x + p.x)]
    · simp only [pauliGate_apply, Cslib.Quantum.PauliGroup.inv_x,
        Cslib.Quantum.PauliGroup.inv_sign, Cslib.Quantum.PauliGroup.inv_z, ↓reduceIte]
      have hxx : x + p.x + p.x = x := by
        ext i; simp only [Pi.add_apply]; cases x i <;> cases p.x i <;> decide
      rw [hxx]
      by_cases hyx : y = x
      · subst y
        simp only [↓reduceIte]
        have hI : Complex.I ^ r.val * Complex.I ^ (-r).val = 1 := by
          rw [pow_I_add, add_neg_cancel, ZMod.val_zero, pow_zero]
        have hsign : ∀ a b : Bool,
            (if a + b then (-1 : ℂ) else 1) = (if a then -1 else 1) * (if b then -1 else 1) := by
          intro a b
          have hx : a + b = xor a b := rfl
          rw [hx]; cases a <;> cases b <;> simp
        rw [dotProduct_add, hsign, hsign]
        have hsq : ∀ c : Bool, (if c then (-1 : ℂ) else 1) * (if c then (-1 : ℂ) else 1) = 1 := by
          intro c; cases c <;> norm_num
        calc
          Complex.I ^ r.val * (if p.sign then (-1 : ℂ) else 1) *
              ((if p.z ⬝ᵥ x then -1 else 1) * (if p.z ⬝ᵥ p.x then -1 else 1)) *
              (Complex.I ^ (-r).val *
                ((if p.sign then -1 else 1) * (if p.z ⬝ᵥ p.x then -1 else 1)) *
                (if p.z ⬝ᵥ x then -1 else 1)) =
            (Complex.I ^ r.val * Complex.I ^ (-r).val) *
            ((if p.sign then -1 else 1) * (if p.sign then -1 else 1)) *
            ((if p.z ⬝ᵥ x then -1 else 1) * (if p.z ⬝ᵥ x then -1 else 1)) *
            ((if p.z ⬝ᵥ p.x then -1 else 1) * (if p.z ⬝ᵥ p.x then -1 else 1)) := by ring
          _ = 1 := by rw [hI, hsq, hsq, hsq]; ring
      · simp [hyx]
    · intro z _ hz
      simp [pauliGate_apply, hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact (IsPauliGate.mul ⟨r, p, rfl⟩ hQ).mul hinv

/-- Every `π / 4` phase-gadget unitary `U_M` belongs to `𝒟_3`, the diagonal third level of the
Clifford hierarchy. -/
theorem phaseGadgetUnitary_mem_diagCliffordHierarchy3 {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) (ZMod 2)) :
    IsDiagCliffordHierarchy3 (phaseGadgetUnitary M) := by
  refine ⟨fun y x hyx ↦ by simp [phaseGadgetUnitary_apply, hyx], ?_⟩
  intro P hP
  rcases hP with ⟨r, p, rfl⟩
  let θ : (Fin n → Bool) → ℝ := fun x ↦ (π / 4) * (phasePolyWeight M (vecToZMod2 x) : ℝ)
  let Δθ : (Fin n → Bool) → ℝ := fun x ↦ θ (x + p.x) - θ x
  have hfactor : phaseGadgetUnitary M * pauliGate r p * (phaseGadgetUnitary M)⁻¹ =
      pauliGate r p * diagGate Δθ := by
    apply Subtype.ext; ext y x
    rw [phaseGadgetUnitary_eq_diagGate, diagGate_conj_pauliGate,
      Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single x]
    · simp only [pauliGate_apply, diagGate_apply, ↓reduceIte, Δθ, θ]
      by_cases hy : y = x + p.x
      · subst hy
        simp only [↓reduceIte]
        ring
      · simp [hy]
    · intro z _ hzx; simp [diagGate_apply, hzx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hfactor]
  have hdiag_cliff : IsClifford (diagGate Δθ) := by
    rw [isClifford_diagGate_iff]
    intro a
    let u := vecToZMod2 p.x
    have hdiff_eq : ∀ x : Fin n → Bool,
        (Δθ (x + Pi.single a true) - Δθ x) =
          (π / 4) * (((phasePolyWeight M (vecToZMod2 x + u + Pi.single a 1) : ℤ) -
            (phasePolyWeight M (vecToZMod2 x + u) : ℤ) -
            ((phasePolyWeight M (vecToZMod2 x + Pi.single a 1) : ℤ) -
              (phasePolyWeight M (vecToZMod2 x) : ℤ)) : ℤ) : ℝ) := by
      intro x
      have h1 : vecToZMod2 (x + Pi.single a true + p.x) = vecToZMod2 x + u + Pi.single a 1 := by
        ext i; simp only [vecToZMod2_apply, Pi.add_apply, boolToZMod2_add, u]
        by_cases hia : i = a
        · subst hia; simp [Pi.single_eq_same]; ring
        · simp [Pi.single_eq_of_ne hia, bool_zero_eq_false]
      have h2 : vecToZMod2 (x + p.x) = vecToZMod2 x + u := by
        ext i; simp only [vecToZMod2_apply, Pi.add_apply, boolToZMod2_add, u]
      have h3 : vecToZMod2 (x + Pi.single a true) = vecToZMod2 x + Pi.single a 1 := by
        ext i; simp only [vecToZMod2_apply, Pi.add_apply, boolToZMod2_add]
        by_cases hia : i = a
        · subst hia; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hia, bool_zero_eq_false]
      simp only [Δθ, θ, h1, h2, h3]
      push_cast; ring
    have hval_lin : ∀ y v : ZMod 2,
        ((2 : ZMod 8) * ((y + v).val : ZMod 8) - 2 * (y.val : ZMod 8)) =
          2 * (v.val : ZMod 8) + 4 * ((v * y).val : ZMod 8) := by
      intro y v; fin_cases y <;> fin_cases v <;> rfl
    have hval_quad : ∀ y₁ v₁ y₂ v₂ : ZMod 2,
        (4 : ZMod 8) * (((y₁ + v₁) * (y₂ + v₂)).val : ZMod 8) - 4 * ((y₁ * y₂).val : ZMod 8) =
          4 * ((v₁ * v₂).val : ZMod 8) + 4 * ((v₁ * y₂).val : ZMod 8) +
            4 * ((v₂ * y₁).val : ZMod 8) := by
      intro y₁ v₁ y₂ v₂
      fin_cases y₁ <;> fin_cases v₁ <;> fin_cases y₂ <;> fin_cases v₂ <;> rfl
    have hneg2_eq : ∀ c : ZMod 8, ∀ y v : ZMod 2,
        (-(2 * c * ((y + v).val : ZMod 8)) - -(2 * c * (y.val : ZMod 8))) =
          -(2 * c * (v.val : ZMod 8)) + 4 * c * ((v * y).val : ZMod 8) := by
      intro c y v
      have h := hval_lin y v
      have hneg4 : -(4 : ZMod 8) = 4 := by decide
      calc -(2 * c * ((y + v).val : ZMod 8)) - -(2 * c * (y.val : ZMod 8)) =
          -(c * (2 * ((y + v).val : ZMod 8) - 2 * (y.val : ZMod 8))) := by ring
        _ = -(c * (2 * (v.val : ZMod 8) + 4 * ((v * y).val : ZMod 8))) := by rw [h]
        _ = -(2 * c * (v.val : ZMod 8)) + (-(4 : ZMod 8)) * c * ((v * y).val : ZMod 8) := by ring
        _ = -(2 * c * (v.val : ZMod 8)) + 4 * c * ((v * y).val : ZMod 8) := by rw [hneg4]
    let c0 : ℕ := ∑ l : Fin k, (M l a).val
    let c1 : Fin n → ℕ := fun j ↦ ∑ l : Fin k, (M l a * M l j).val
    let c2 : Fin n → Fin n → ℕ := fun j t ↦ ∑ l : Fin k, (M l a * M l j * M l t).val
    let r_val : ZMod 4 :=
      -(c0 : ZMod 4) * ((u a).val : ZMod 4) -
      (∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 4) * ((u j).val : ZMod 4)) +
      2 * (∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 4) * ((u a * u j).val : ZMod 4)) +
      2 * (∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
              (c2 j t : ZMod 4) * ((u j * u t).val : ZMod 4))
    let b : Fin n → ZMod 2 := fun i ↦
      if i = a then
        (c0 : ZMod 2) * u a +
        ∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 2) * u j
      else
        (c1 i : ZMod 2) * u i + (c1 i : ZMod 2) * u a +
        (∑ t ∈ Finset.univ.filter (fun t ↦ i < t ∧ t ≠ a), (c2 i t : ZMod 2) * u t) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ j < i ∧ j ≠ a), (c2 j i : ZMod 2) * u j)
    have h2_hom : ∀ z₁ z₂ : ZMod 4,
        (2 : ZMod 8) * ((z₁ + z₂).val : ZMod 8) =
          2 * (z₁.val : ZMod 8) + 2 * (z₂.val : ZMod 8) := by
      intro z₁ z₂; fin_cases z₁ <;> fin_cases z₂ <;> rfl
    have h2_sub : ∀ z₁ z₂ : ZMod 4,
        (2 : ZMod 8) * ((z₁ - z₂).val : ZMod 8) =
          2 * (z₁.val : ZMod 8) - 2 * (z₂.val : ZMod 8) := by
      intro z₁ z₂; fin_cases z₁ <;> fin_cases z₂ <;> rfl
    have h2_neg : ∀ z : ZMod 4,
        (2 : ZMod 8) * ((-z).val : ZMod 8) = -(2 * (z.val : ZMod 8)) := by
      intro z; fin_cases z <;> rfl
    have h2_mul : ∀ z₁ z₂ : ZMod 4,
        (2 : ZMod 8) * ((z₁ * z₂).val : ZMod 8) = 2 * (z₁.val : ZMod 8) * (z₂.val : ZMod 8) := by
      intro z₁ z₂; fin_cases z₁ <;> fin_cases z₂ <;> rfl
    have h2_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 4),
        (2 : ZMod 8) * ((∑ i ∈ S, f i).val : ZMod 8) = ∑ i ∈ S, 2 * ((f i).val : ZMod 8) := by
      intro S f
      induction S using Finset.induction_on with
      | empty => simp
      | insert w S hw ih => rw [Finset.sum_insert hw, Finset.sum_insert hw, h2_hom, ih]
    have h4_hom : ∀ z₁ z₂ : ZMod 2,
        (4 : ZMod 8) * ((z₁ + z₂).val : ZMod 8) =
          4 * (z₁.val : ZMod 8) + 4 * (z₂.val : ZMod 8) := by
      intro z₁ z₂; fin_cases z₁ <;> fin_cases z₂ <;> rfl
    have h4_mul : ∀ z₁ z₂ : ZMod 2,
        (4 : ZMod 8) * ((z₁ * z₂).val : ZMod 8) = 4 * (z₁.val : ZMod 8) * (z₂.val : ZMod 8) := by
      intro z₁ z₂; fin_cases z₁ <;> fin_cases z₂ <;> rfl
    refine ⟨r_val, vecToZMod2.symm b, fun x ↦ ?_⟩
    rw [hdiff_eq, Complex.ofReal_mul, pow_I_mul_dotProduct_eq_exp, Equiv.apply_symm_apply,
      exp_pi_div_four_eq_iff]
    rw [Int.cast_sub, Int.cast_sub, Int.cast_sub, phasePolyWeight_flip_sub_mod_eight,
      phasePolyWeight_flip_sub_mod_eight]
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_ofNat]
    let y := vecToZMod2 x
    change ((c0 : ZMod 8) - 2 * (c0 : ZMod 8) * (((y + u) a).val : ZMod 8) -
        2 * (∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 8) * (((y + u) j).val : ZMod 8)) +
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              (c1 j : ZMod 8) * (((y + u) a * (y + u) j).val : ZMod 8)) +
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
                (c2 j t : ZMod 8) * (((y + u) j * (y + u) t).val : ZMod 8))) -
      ((c0 : ZMod 8) - 2 * (c0 : ZMod 8) * ((y a).val : ZMod 8) -
        2 * (∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 8) * ((y j).val : ZMod 8)) +
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              (c1 j : ZMod 8) * ((y a * y j).val : ZMod 8)) +
        4 * (∑ j ∈ Finset.univ.filter (· ≠ a),
              ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
                (c2 j t : ZMod 8) * ((y j * y t).val : ZMod 8))) =
      2 * (r_val.val : ZMod 8) + 4 * ((b ⬝ᵥ y).val : ZMod 8)
    have hr_expand : (2 : ZMod 8) * (r_val.val : ZMod 8) =
        -(2 * (c0 : ZMod 8) * ((u a).val : ZMod 8)) -
        (∑ j ∈ Finset.univ.filter (· ≠ a), 2 * (c1 j : ZMod 8) * ((u j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u a * u j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a),
          ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
            4 * (c2 j t : ZMod 8) * ((u j * u t).val : ZMod 8)) := by
      have h2_two : ∀ z : ZMod 4,
          (2 : ZMod 8) * ((2 * z).val : ZMod 8) = 4 * (z.val : ZMod 8) := by
        intro z; fin_cases z <;> rfl
      have h4_sum : ∀ (S : Finset (Fin n)) (f : Fin n → ZMod 4),
          (4 : ZMod 8) * ((∑ i ∈ S, f i).val : ZMod 8) = ∑ i ∈ S, 4 * ((f i).val : ZMod 8) := by
        intro S f
        have h : (4 : ZMod 8) * ((∑ i ∈ S, f i).val : ZMod 8) =
            2 * (2 * ((∑ i ∈ S, f i).val : ZMod 8)) := by ring
        rw [h, h2_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hval_u : ∀ z : ZMod 2, ((z.val : ZMod 4).val : ZMod 8) = (z.val : ZMod 8) := by
        intro z; fin_cases z <;> rfl
      have hmul_c : ∀ (m : ℕ) (z : ZMod 2),
          (2 : ZMod 8) * (((m : ZMod 4) * (z.val : ZMod 4)).val : ZMod 8) =
            2 * (m : ZMod 8) * (z.val : ZMod 8) := by
        intro m z; rw [h2_mul, zmod8_two_mul_val_mod4, hval_u]
      have hmul_4c : ∀ (m : ℕ) (z : ZMod 2),
          (4 : ZMod 8) * (((m : ZMod 4) * (z.val : ZMod 4)).val : ZMod 8) =
            4 * (m : ZMod 8) * (z.val : ZMod 8) := by
        intro m z
        have : (4 : ZMod 8) * (((m : ZMod 4) * (z.val : ZMod 4)).val : ZMod 8) =
            2 * (2 * (((m : ZMod 4) * (z.val : ZMod 4)).val : ZMod 8)) := by ring
        rw [this, hmul_c]; ring
      simp only [r_val]
      rw [h2_hom, h2_hom, h2_sub, h2_mul, h2_neg, zmod8_two_mul_val_mod4, hval_u, h2_sum,
        h2_two, h4_sum, h2_two, h4_sum]
      have h0eq : -(2 * (c0 : ZMod 8)) * ((u a).val : ZMod 8) =
          -(2 * (c0 : ZMod 8) * ((u a).val : ZMod 8)) := by ring
      rw [h0eq]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ hmul_c (c1 j) (u j)
        · refine Finset.sum_congr rfl fun j _ ↦ hmul_4c (c1 j) (u a * u j)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [h4_sum]
        refine Finset.sum_congr rfl fun t _ ↦ hmul_4c (c2 j t) (u j * u t)
    have hb_expand : (4 : ZMod 8) * ((b ⬝ᵥ y).val : ZMod 8) =
        4 * (c0 : ZMod 8) * ((u a * y a).val : ZMod 8) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u j * y a).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u j * y j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u a * y j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a),
          ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
            (4 * (c2 j t : ZMod 8) * ((u t * y j).val : ZMod 8) +
             4 * (c2 j t : ZMod 8) * ((u j * y t).val : ZMod 8))) := by
      rw [dotProduct, zmod8_four_mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have hfilt : Finset.univ.erase a = Finset.univ.filter (· ≠ a) := by ext j; simp
      rw [hfilt]
      have ha_b : 4 * ((b a * y a).val : ZMod 8) =
          4 * (c0 : ZMod 8) * ((u a * y a).val : ZMod 8) +
          ∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u j * y a).val : ZMod 8) := by
        simp only [b, ↓reduceIte, add_mul, Finset.sum_mul, h4_hom, zmod8_four_mul_sum]
        congr 1
        · rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
        · refine Finset.sum_congr rfl fun j _ ↦ by
            rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
      have hrest_b : (∑ i ∈ Finset.univ.filter (· ≠ a), 4 * ((b i * y i).val : ZMod 8)) =
          (∑ i ∈ Finset.univ.filter (· ≠ a), 4 * (c1 i : ZMod 8) * ((u i * y i).val : ZMod 8)) +
          (∑ i ∈ Finset.univ.filter (· ≠ a), 4 * (c1 i : ZMod 8) * ((u a * y i).val : ZMod 8)) +
          (∑ i ∈ Finset.univ.filter (· ≠ a),
            ∑ t ∈ Finset.univ.filter (fun t ↦ i < t ∧ t ≠ a),
              4 * (c2 i t : ZMod 8) * ((u t * y i).val : ZMod 8)) +
          (∑ i ∈ Finset.univ.filter (· ≠ a),
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < i ∧ j ≠ a),
              4 * (c2 j i : ZMod 8) * ((u j * y i).val : ZMod 8)) := by
        have hterm : ∀ i ∈ Finset.univ.filter (· ≠ a),
            4 * ((b i * y i).val : ZMod 8) =
            4 * (c1 i : ZMod 8) * ((u i * y i).val : ZMod 8) +
            4 * (c1 i : ZMod 8) * ((u a * y i).val : ZMod 8) +
            (∑ t ∈ Finset.univ.filter (fun t ↦ i < t ∧ t ≠ a),
              4 * (c2 i t : ZMod 8) * ((u t * y i).val : ZMod 8)) +
            (∑ j ∈ Finset.univ.filter (fun j ↦ j < i ∧ j ≠ a),
              4 * (c2 j i : ZMod 8) * ((u j * y i).val : ZMod 8)) := by
          intro i hi
          have hia : i ≠ a := (Finset.mem_filter.mp hi).2
          simp only [b, hia, ↓reduceIte, add_mul, Finset.sum_mul, h4_hom, zmod8_four_mul_sum]
          congr 1
          · congr 1
            · congr 1
              · rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
              · rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
            · refine Finset.sum_congr rfl fun t _ ↦ by
                rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
          · refine Finset.sum_congr rfl fun j _ ↦ by
              rw [mul_assoc, h4_mul, zmod8_four_mul_val_mod2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib]
      have hswap :
          (∑ i ∈ Finset.univ.filter (· ≠ a),
            ∑ j ∈ Finset.univ.filter (fun j ↦ j < i ∧ j ≠ a),
              4 * (c2 j i : ZMod 8) * ((u j * y i).val : ZMod 8)) =
          ∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
              4 * (c2 j t : ZMod 8) * ((u j * y t).val : ZMod 8) := by
        simp_rw [Finset.sum_filter]
        have hpush : ∀ (p : Fin n → Prop) [DecidablePred p] (g : Fin n → Fin n → ZMod 8),
            (∑ i : Fin n, if p i then ∑ j : Fin n, g i j else 0) =
              ∑ i : Fin n, ∑ j : Fin n, if p i then g i j else 0 := by
          intro p _ g
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hp : p i <;> simp [hp]
        rw [hpush, hpush, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases hja : j ≠ a <;> by_cases hta : t ≠ a <;> by_cases hjt : j < t <;>
          simp [hja, hta, hjt]
      rw [ha_b, hrest_b, hswap]
      simp_rw [Finset.sum_add_distrib]
      ring
    rw [hr_expand, hb_expand]
    have hterm0 := hneg2_eq (c0 : ZMod 8) (y a) (u a)
    have hterm1 :
        (-(2 * ∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 8) * (((y + u) j).val : ZMod 8)) -
         -(2 * ∑ j ∈ Finset.univ.filter (· ≠ a), (c1 j : ZMod 8) * ((y j).val : ZMod 8))) =
        -(∑ j ∈ Finset.univ.filter (· ≠ a), 2 * (c1 j : ZMod 8) * ((u j).val : ZMod 8)) +
        ∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u j * y j).val : ZMod 8) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := hneg2_eq (c1 j : ZMod 8) (y j) (u j)
      simpa [Pi.add_apply, mul_assoc] using h
    have hterm2 :
        (4 * ∑ j ∈ Finset.univ.filter (· ≠ a),
            (c1 j : ZMod 8) * (((y + u) a * (y + u) j).val : ZMod 8) -
         4 * ∑ j ∈ Finset.univ.filter (· ≠ a),
            (c1 j : ZMod 8) * ((y a * y j).val : ZMod 8)) =
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u a * u j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u a * y j).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a), 4 * (c1 j : ZMod 8) * ((u j * y a).val : ZMod 8)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := hval_quad (y a) (u a) (y j) (u j)
      simp only [Pi.add_apply]
      calc (4 : ZMod 8) * ((c1 j : ZMod 8) * (((y a + u a) * (y j + u j)).val : ZMod 8)) -
            4 * ((c1 j : ZMod 8) * ((y a * y j).val : ZMod 8)) =
          (c1 j : ZMod 8) * (4 * (((y a + u a) * (y j + u j)).val : ZMod 8) -
            4 * ((y a * y j).val : ZMod 8)) := by ring
        _ = (c1 j : ZMod 8) * (4 * ((u a * u j).val : ZMod 8) +
            4 * ((u a * y j).val : ZMod 8) + 4 * ((u j * y a).val : ZMod 8)) := by rw [h]
        _ = _ := by ring
    have hterm3 :
        (4 * ∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
              (c2 j t : ZMod 8) * (((y + u) j * (y + u) t).val : ZMod 8) -
         4 * ∑ j ∈ Finset.univ.filter (· ≠ a),
            ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
              (c2 j t : ZMod 8) * ((y j * y t).val : ZMod 8)) =
        (∑ j ∈ Finset.univ.filter (· ≠ a),
          ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
            4 * (c2 j t : ZMod 8) * ((u j * u t).val : ZMod 8)) +
        (∑ j ∈ Finset.univ.filter (· ≠ a),
          ∑ t ∈ Finset.univ.filter (fun t ↦ j < t ∧ t ≠ a),
            (4 * (c2 j t : ZMod 8) * ((u t * y j).val : ZMod 8) +
             4 * (c2 j t : ZMod 8) * ((u j * y t).val : ZMod 8))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h := hval_quad (y j) (u j) (y t) (u t)
      simp only [Pi.add_apply]
      calc (4 : ZMod 8) * ((c2 j t : ZMod 8) * (((y j + u j) * (y t + u t)).val : ZMod 8)) -
            4 * ((c2 j t : ZMod 8) * ((y j * y t).val : ZMod 8)) =
          (c2 j t : ZMod 8) * (4 * (((y j + u j) * (y t + u t)).val : ZMod 8) -
            4 * ((y j * y t).val : ZMod 8)) := by ring
        _ = (c2 j t : ZMod 8) * (4 * ((u j * u t).val : ZMod 8) +
            4 * ((u j * y t).val : ZMod 8) + 4 * ((u t * y j).val : ZMod 8)) := by rw [h]
        _ = _ := by ring
    linear_combination hterm0 + hterm1 + hterm2 + hterm3
  intro Q hQ
  have hconj :
      (pauliGate r p * diagGate Δθ) * Q * (pauliGate r p * diagGate Δθ)⁻¹ =
      pauliGate r p * (diagGate Δθ * Q * (diagGate Δθ)⁻¹) * (pauliGate r p)⁻¹ := by
    group
  rw [hconj]
  exact isClifford_pauliGate r p _ (hdiag_cliff Q hQ)

/-- Non-vacuity separation witness for Theorem 1.2: a single `T` gate (`[1]`) is neither Clifford
nor identity, while `S = T²` (`[1; 1]`) is Clifford but not identity. -/
theorem gadget_triortho_witnesses :
    ¬ IsClifford (phaseGadgetUnitary (Matrix.of ![![(1 : ZMod 2)]])) ∧
    IsClifford (phaseGadgetUnitary (Matrix.of ![![(1 : ZMod 2)], ![1]])) ∧
    phaseGadgetUnitary (Matrix.of ![![(1 : ZMod 2)], ![1]]) ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isClifford_phaseGadgetUnitary_iff, isSemiTriorthogonal_iff]
    intro h
    have h0 := h 0 0 0
    revert h0; decide
  · rw [isClifford_phaseGadgetUnitary_iff, isSemiTriorthogonal_iff]
    intro i j r; fin_cases i; fin_cases j; fin_cases r; decide
  · rw [ne_eq, phaseGadgetUnitary_eq_one_iff, isTriorthogonal_iff]
    rintro ⟨h1, _, _⟩
    have h0 := h1 0
    revert h0; decide

end Papers.arxiv_2404_07828
