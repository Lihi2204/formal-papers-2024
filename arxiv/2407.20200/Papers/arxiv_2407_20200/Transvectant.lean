module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Tong Harris, "The structure of
   Gram matrices of sum of squares polynomials with restricted harmonic support",
   arXiv:2407.20200, https://arxiv.org/abs/2407.20200v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Papers.arxiv_2407_20200.GramTools

/-!
# Cayley's Omega Process and the Matrix Transvectant Operator

This module formalizes Section 2.2.3 of Mitchell Tong Harris, *The structure of Gram matrices of sum
of squares polynomials with restricted harmonic support* (`arXiv:2407.20200`):

1. **Binary monomial indexing**: `binIndex d : Fin (d + 1) → HomIndex 2 d`, `binIndexEquiv d`,
   and multinomial identity `binIndex_multinomial`.
2. **Cayley's `Ω` process and transvectant forms**: `cayleyOmega`
   (`∂/∂x₁ ⊗ ∂/∂x₂ - ∂/∂x₂ ⊗ ∂/∂x₁`) on binary polynomial tensors, the `n`-th transvectant
   `transvectantForm n p q = Tr(Ω^n (p ⊗ q))`, and vanishing of odd-order transvectants on
   symmetric tensors (`transvectantForm_odd_symm`).
3. **Matrix transvectant `𝒯`**: `matrixTransvectant d : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ →ₗ[ℝ]
   Matrix (HomIndex 2 (d - 2)) (HomIndex 2 (d - 2)) ℝ` (`d ≥ 2`, Definition 1), iterated
   transvectant `iterMatrixTransvectant d j`, faithful tensor embedding `tensorOfBinaryMatrix d`,
   and the exact correspondence `Ω^2 (Φ_d(A)) = d^2 (d - 1)^2 Φ_{d - 2}(𝒯_d(A))`.

## Main declarations

- `Papers.arxiv_2407_20200.binIndex`, `Papers.arxiv_2407_20200.binIndexEquiv`
- `Papers.arxiv_2407_20200.cayleyOmega`, `Papers.arxiv_2407_20200.transvectantForm`,
  `Papers.arxiv_2407_20200.transvectantForm_odd_symm`
- `Papers.arxiv_2407_20200.matrixTransvectant`,
  `Papers.arxiv_2407_20200.iterMatrixTransvectant`,
  `Papers.arxiv_2407_20200.tensorOfBinaryMatrix`,
  `Papers.arxiv_2407_20200.cayleyOmega_sq_tensorOfBinaryMatrix`,
  `Papers.arxiv_2407_20200.iterMatrixTransvectant_eq_zero_iff`

## Source correspondence

Corresponds to `output.tex`:
- Section 2.2.3 (Eq. (7), Definition 1): `cayleyOmega`, `transvectantForm`,
  `transvectantForm_odd_symm`, `matrixTransvectant`, `iterMatrixTransvectant`.

## Formalization Notes

None.
-/

public section

open MvPolynomial Matrix TensorProduct
open scoped BigOperators

namespace Papers.arxiv_2407_20200

/-! ### 1. Binary Monomial Indexing -/

section BinaryIndexing

/-- The binary multi-index `(d - r, r) ∈ HomIndex 2 d` corresponding to `x₁^(d - r) x₂^r`. -/
@[expose] noncomputable def binIndex (d : ℕ) (r : Fin (d + 1)) : HomIndex 2 d :=
  ⟨Finsupp.single 0 (d - r.1) + Finsupp.single 1 r.1, by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega⟩

/-- Definitional formula for `binIndex`. -/
theorem binIndex_def (d : ℕ) (r : Fin (d + 1)) :
    binIndex d r =
      ⟨Finsupp.single 0 (d - r.1) + Finsupp.single 1 r.1, by
        rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
        omega⟩ := rfl

@[simp] lemma binIndex_apply_zero (d : ℕ) (r : Fin (d + 1)) :
    (binIndex d r).1 0 = d - r.1 := by
  simp [binIndex]

@[simp] lemma binIndex_apply_one (d : ℕ) (r : Fin (d + 1)) :
    (binIndex d r).1 1 = r.1 := by
  simp [binIndex]

/-- Canonical bijection between `Fin (d + 1)` and `HomIndex 2 d` sending `r` to `(d - r, r)`. -/
@[expose] noncomputable def binIndexEquiv (d : ℕ) : Fin (d + 1) ≃ HomIndex 2 d where
  toFun := binIndex d
  invFun α :=
    ⟨α.1 1, by
      have h := α.2
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
      omega⟩
  left_inv r := by
    ext
    simp
  right_inv α := by
    ext i
    have h := α.2
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
    fin_cases i
    · simp; omega
    · simp

@[simp] lemma binIndexEquiv_apply (d : ℕ) (r : Fin (d + 1)) :
    binIndexEquiv d r = binIndex d r := rfl

lemma binIndex_multinomial (d : ℕ) (r : Fin (d + 1)) :
    Finsupp.multinomial (binIndex d r).1 = d.choose r.1 := by
  have hr : r.1 ≤ d := Nat.le_of_lt_succ r.2
  have hpos : 0 < Nat.factorial (d - r.1) * Nat.factorial r.1 :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  have hspec := Nat.multinomial_spec (s := (binIndex d r).1.support) (f := (binIndex d r).1)
  rw [← Finsupp.multinomial_eq] at hspec
  have hprod : ∏ i ∈ (binIndex d r).1.support, Nat.factorial ((binIndex d r).1 i) =
      Nat.factorial (d - r.1) * Nat.factorial r.1 := by
    have hsub : ∏ i : Fin 2, Nat.factorial ((binIndex d r).1 i) =
        ∏ i ∈ (binIndex d r).1.support, Nat.factorial ((binIndex d r).1 i) := by
      refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.mp hi, Nat.factorial_zero]
    rw [← hsub, Fin.prod_univ_two]
    simp
  have hdeg : ∑ i ∈ (binIndex d r).1.support, (binIndex d r).1 i = d := (binIndex d r).2
  rw [hprod, hdeg] at hspec
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (d - r.1) r.1
  rw [Nat.sub_add_cancel hr] at hchoose
  linarith

end BinaryIndexing

/-! ### 2. Cayley's `Ω` Process and Transvectant Forms -/

section CayleyOmega

/-- Cayley's `Ω` operator `∂/∂x₁ ⊗ ∂/∂x₂ - ∂/∂x₂ ⊗ ∂/∂x₁` acting on
`MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ` (Section 2.1.3). -/
@[expose] noncomputable def cayleyOmega :
    (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) →ₗ[ℝ]
      (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :=
  TensorProduct.map (pderiv 0).toLinearMap (pderiv 1).toLinearMap -
    TensorProduct.map (pderiv 1).toLinearMap (pderiv 0).toLinearMap

@[simp] lemma cayleyOmega_tmul (p q : MvPolynomial (Fin 2) ℝ) :
    cayleyOmega (p ⊗ₜ[ℝ] q) =
      pderiv 0 p ⊗ₜ[ℝ] pderiv 1 q - pderiv 1 p ⊗ₜ[ℝ] pderiv 0 q := rfl

/-- The `n`-th transvectant form `ψ_n(p, q) = Tr(Ω^n (p ⊗ q))`,
where `Tr` is multiplication `a ⊗ b ↦ a * b`. -/
@[expose] noncomputable def transvectantForm (n : ℕ) (p q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial (Fin 2) ℝ :=
  LinearMap.mul' ℝ (MvPolynomial (Fin 2) ℝ) ((cayleyOmega ^ n) (p ⊗ₜ[ℝ] q))

/-- Definitional formula for `transvectantForm`. -/
theorem transvectantForm_def (n : ℕ) (p q : MvPolynomial (Fin 2) ℝ) :
    transvectantForm n p q =
      LinearMap.mul' ℝ (MvPolynomial (Fin 2) ℝ) ((cayleyOmega ^ n) (p ⊗ₜ[ℝ] q)) := rfl

private lemma cayleyOmega_comm_swap (z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :
    cayleyOmega (TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) z) =
      - TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) (cayleyOmega z) := by
  induction z using TensorProduct.inductionOn with
  | tmul p q =>
    simp only [TensorProduct.comm_tmul, cayleyOmega_tmul, map_sub]
    abel
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel

private lemma cayleyOmega_pow_comm_swap (n : ℕ)
    (z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :
    (cayleyOmega ^ n) (TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) z) =
      (-1 : ℝ) ^ n •
        TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)
          ((cayleyOmega ^ n) z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change cayleyOmega
        ((cayleyOmega ^ n)
          (TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) z)) =
      (-1 : ℝ) ^ (n + 1) •
        TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ)
          (cayleyOmega ((cayleyOmega ^ n) z))
    rw [ih, map_smul, cayleyOmega_comm_swap, smul_neg, ← neg_one_smul ℝ, smul_smul]
    congr 1
    ring

/-- **Antisymmetry of odd-order transvectants** (Section 2.1.3): for every binary polynomial `p`
and every `m : ℕ`, the `(2m + 1)`-st transvectant `ψ_{2m + 1}(p, p)` vanishes identically. -/
theorem transvectantForm_odd_symm (m : ℕ) (p : MvPolynomial (Fin 2) ℝ) :
    transvectantForm (2 * m + 1) p p = 0 := by
  have hswap_self :
      TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) (p ⊗ₜ[ℝ] p) =
        p ⊗ₜ[ℝ] p := rfl
  have hmul_comm (z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :
      LinearMap.mul' ℝ (MvPolynomial (Fin 2) ℝ)
        (TensorProduct.comm ℝ (MvPolynomial (Fin 2) ℝ) (MvPolynomial (Fin 2) ℝ) z) =
      LinearMap.mul' ℝ (MvPolynomial (Fin 2) ℝ) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [mul_comm]
    | add x y hx hy => simp [map_add, hx, hy]
  have h1 := congrArg (LinearMap.mul' ℝ (MvPolynomial (Fin 2) ℝ))
    (cayleyOmega_pow_comm_swap (2 * m + 1) (p ⊗ₜ[ℝ] p))
  rw [hswap_self, map_smul, hmul_comm] at h1
  change transvectantForm (2 * m + 1) p p =
    (-1 : ℝ) ^ (2 * m + 1) • transvectantForm (2 * m + 1) p p at h1
  have hneg : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
  rw [hneg, neg_one_smul] at h1
  have h2 : (2 : ℝ) • transvectantForm (2 * m + 1) p p = 0 := by
    rw [two_smul]
    calc transvectantForm (2 * m + 1) p p + transvectantForm (2 * m + 1) p p
        = -transvectantForm (2 * m + 1) p p + transvectantForm (2 * m + 1) p p := by nth_rw 1 [h1]
      _ = 0 := neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

end CayleyOmega

/-! ### 3. Matrix Transvectant Operator `𝒯` (Definition 1) -/

section MatrixTransvectant

/-- Diagonal scaling coefficients `(D₁)_{i, i} = (d - i)(d - i - 1)` (0-based `i < d - 1`). -/
@[expose] def transvectantDiag1 (d : ℕ) (i : Fin (d - 1)) : ℝ :=
  ((d - i.1) * (d - i.1 - 1) : ℕ)

/-- Definitional formula for `transvectantDiag1`. -/
theorem transvectantDiag1_def (d : ℕ) (i : Fin (d - 1)) :
    transvectantDiag1 d i = ((d - i.1) * (d - i.1 - 1) : ℕ) := rfl

/-- Diagonal scaling coefficients `(D₂)_{i, i} = (i + 1)(i + 2)` (0-based `i < d - 1`). -/
@[expose] def transvectantDiag2 (d : ℕ) (i : Fin (d - 1)) : ℝ :=
  ((i.1 + 1) * (i.1 + 2) : ℕ)

/-- Definitional formula for `transvectantDiag2`. -/
theorem transvectantDiag2_def (d : ℕ) (i : Fin (d - 1)) :
    transvectantDiag2 d i = ((i.1 + 1) * (i.1 + 2) : ℕ) := rfl

/-- Diagonal scaling coefficients `(D₃)_{i, i} = (d - i - 1)(i + 1)` (0-based `i < d - 1`). -/
@[expose] def transvectantDiag3 (d : ℕ) (i : Fin (d - 1)) : ℝ :=
  ((d - i.1 - 1) * (i.1 + 1) : ℕ)

/-- Definitional formula for `transvectantDiag3`. -/
theorem transvectantDiag3_def (d : ℕ) (i : Fin (d - 1)) :
    transvectantDiag3 d i = ((d - i.1 - 1) * (i.1 + 1) : ℕ) := rfl

/-- The matrix transvectant operator `𝒯_d : S^{d + 1} →ₗ[ℝ] S^{d - 1}` on binary Gram matrices
(Definition 1, `output.tex:120-124`). For `d ≥ 2`, `d^2 (d - 1)^2 𝒯_d(A)` equals
`D₁ A_{\{d, d+1\}, \{1, 2\}} D₂ - 2 D₃ A_{\{1, d+1\}, \{1, d+1\}} D₃ +`
`D₂ A_{\{1, 2\}, \{d, d+1\}} D₁`, and for `d < 2`, `𝒯_d(A) = 0`. -/
@[expose] noncomputable def matrixTransvectant (d : ℕ) :
    Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ →ₗ[ℝ]
      Matrix (HomIndex 2 (d - 2)) (HomIndex 2 (d - 2)) ℝ where
  toFun A :=
    if hd : 2 ≤ d then
      Matrix.of fun α β ↦
        let i : Fin (d - 1) := ⟨(binIndexEquiv (d - 2)).symm α, by
          have hi := ((binIndexEquiv (d - 2)).symm α).2
          omega⟩
        let j : Fin (d - 1) := ⟨(binIndexEquiv (d - 2)).symm β, by
          have hj := ((binIndexEquiv (d - 2)).symm β).2
          omega⟩
        let scale : ℝ := ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ)
        (transvectantDiag1 d i * transvectantDiag2 d j *
            A (binIndex d ⟨i.1, by omega⟩) (binIndex d ⟨j.1 + 2, by omega⟩) -
          2 * transvectantDiag3 d i * transvectantDiag3 d j *
            A (binIndex d ⟨i.1 + 1, by omega⟩) (binIndex d ⟨j.1 + 1, by omega⟩) +
          transvectantDiag2 d i * transvectantDiag1 d j *
            A (binIndex d ⟨i.1 + 2, by omega⟩) (binIndex d ⟨j.1, by omega⟩)) / scale
    else 0
  map_add' A B := by
    split_ifs with hd
    · ext α β
      simp only [Matrix.add_apply, Matrix.of_apply]
      ring
    · simp
  map_smul' c A := by
    split_ifs with hd
    · ext α β
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp

/-- Definitional formula for `matrixTransvectant`. -/
theorem matrixTransvectant_def (d : ℕ) (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    matrixTransvectant d A =
      if hd : 2 ≤ d then
        Matrix.of fun α β ↦
          let i : Fin (d - 1) := ⟨(binIndexEquiv (d - 2)).symm α, by
            have hi := ((binIndexEquiv (d - 2)).symm α).2
            omega⟩
          let j : Fin (d - 1) := ⟨(binIndexEquiv (d - 2)).symm β, by
            have hj := ((binIndexEquiv (d - 2)).symm β).2
            omega⟩
          let scale : ℝ := ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ)
          (transvectantDiag1 d i * transvectantDiag2 d j *
              A (binIndex d ⟨i.1, by omega⟩) (binIndex d ⟨j.1 + 2, by omega⟩) -
            2 * transvectantDiag3 d i * transvectantDiag3 d j *
              A (binIndex d ⟨i.1 + 1, by omega⟩) (binIndex d ⟨j.1 + 1, by omega⟩) +
            transvectantDiag2 d i * transvectantDiag1 d j *
              A (binIndex d ⟨i.1 + 2, by omega⟩) (binIndex d ⟨j.1, by omega⟩)) / scale
      else 0 := rfl

/-- `matrixTransvectant d` preserves matrix symmetry (`A.IsSymm → (𝒯_d A).IsSymm`). -/
theorem matrixTransvectant_isSymm {d : ℕ} {A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ}
    (hA : A.IsSymm) : (matrixTransvectant d A).IsSymm := by
  simp only [matrixTransvectant, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hd
  · ext α β
    simp only [transpose_apply, Matrix.of_apply]
    have h1 : A (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1 + 2, by omega⟩) =
      A (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1 + 2, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1, by omega⟩) :=
      congrFun (congrFun hA _) _
    have h2 : A (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1 + 1, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1 + 1, by omega⟩) =
      A (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1 + 1, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1 + 1, by omega⟩) :=
      congrFun (congrFun hA _) _
    have h3 : A (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1 + 2, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1, by omega⟩) =
      A (binIndex d ⟨((binIndexEquiv (d - 2)).symm α).1, by omega⟩)
        (binIndex d ⟨((binIndexEquiv (d - 2)).symm β).1 + 2, by omega⟩) :=
      congrFun (congrFun hA _) _
    rw [h1, h2, h3]
    ring
  · exact transpose_zero

/-- Transport a binary Gram matrix along an equality of half-degrees `m₁ = m₂`. -/
@[expose] def castBinaryMatrix {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    Matrix (HomIndex 2 m₁) (HomIndex 2 m₁) ℝ →ₗ[ℝ]
      Matrix (HomIndex 2 m₂) (HomIndex 2 m₂) ℝ where
  toFun M := cast (by congr 2) M
  map_add' _ _ := by subst h; rfl
  map_smul' _ _ := by subst h; rfl

theorem castBinaryMatrix_def {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (M : Matrix (HomIndex 2 m₁) (HomIndex 2 m₁) ℝ) :
    castBinaryMatrix h M = cast (by congr 2) M := rfl

lemma castBinaryMatrix_eq_zero_iff {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (M : Matrix (HomIndex 2 m₁) (HomIndex 2 m₁) ℝ) :
    castBinaryMatrix h M = 0 ↔ M = 0 := by
  subst h
  rfl

/-- Iterated matrix transvectant `𝒯^j : S^{d + 1} →ₗ[ℝ] S^{d - 2j + 1}` (`output.tex:128-132`). -/
@[expose] noncomputable def iterMatrixTransvectant (d j : ℕ) :
    Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ →ₗ[ℝ]
      Matrix (HomIndex 2 (d - 2 * j)) (HomIndex 2 (d - 2 * j)) ℝ :=
  Nat.rec (motive := fun k ↦ ∀ m,
      Matrix (HomIndex 2 m) (HomIndex 2 m) ℝ →ₗ[ℝ]
        Matrix (HomIndex 2 (m - 2 * k)) (HomIndex 2 (m - 2 * k)) ℝ)
    (fun _ ↦ LinearMap.id)
    (fun k ih m ↦ castBinaryMatrix (by omega) ∘ₗ (ih (m - 2) ∘ₗ matrixTransvectant m))
    j d

@[simp] lemma iterMatrixTransvectant_zero (d : ℕ)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    iterMatrixTransvectant d 0 A = A := rfl

lemma iterMatrixTransvectant_succ (d j : ℕ)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    iterMatrixTransvectant d (j + 1) A =
      castBinaryMatrix (by omega)
        (iterMatrixTransvectant (d - 2) j (matrixTransvectant d A)) := rfl

lemma iterMatrixTransvectant_eq_zero_of_lt {d j : ℕ} (hdj : d < 2 * j)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    iterMatrixTransvectant d j A = 0 := by
  induction j generalizing d with
  | zero => omega
  | succ j ih =>
    rw [iterMatrixTransvectant_succ, castBinaryMatrix_eq_zero_iff]
    by_cases hd : 2 ≤ d
    · exact ih (by omega) _
    · have hzero : matrixTransvectant d A = 0 := by
        simp [matrixTransvectant_def, hd]
      rw [hzero, map_zero]

/-- Linear embedding `Φ_d` of a binary matrix `A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ` into
`MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ` via the unscaled monomial basis. -/
@[expose] noncomputable def tensorOfBinaryMatrix (d : ℕ) :
    Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ →ₗ[ℝ]
      (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) where
  toFun A :=
    ∑ α : HomIndex 2 d, ∑ β : HomIndex 2 d,
      A α β • (monomial α.1 (1 : ℝ) ⊗ₜ[ℝ] monomial β.1 (1 : ℝ))
  map_add' A B := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem tensorOfBinaryMatrix_def (d : ℕ)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    tensorOfBinaryMatrix d A =
      ∑ α : HomIndex 2 d, ∑ β : HomIndex 2 d,
        A α β • (monomial α.1 (1 : ℝ) ⊗ₜ[ℝ] monomial β.1 (1 : ℝ)) := rfl

private noncomputable def coeffPairFunctional (α β : Fin 2 →₀ ℕ) :
    (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map (MvPolynomial.lcoeff ℝ α) (MvPolynomial.lcoeff ℝ β)

private lemma coeffPairFunctional_tensorOfBinaryMatrix (d : ℕ)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) (α₀ β₀ : HomIndex 2 d) :
    coeffPairFunctional α₀.1 β₀.1 (tensorOfBinaryMatrix d A) = A α₀ β₀ := by
  simp only [tensorOfBinaryMatrix, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
    coeffPairFunctional, LinearMap.comp_apply, TensorProduct.map_tmul, lcoeff_apply,
    coeff_monomial, LinearMap.mul'_apply, smul_eq_mul]
  rw [Finset.sum_eq_single α₀]
  · rw [Finset.sum_eq_single β₀]
    · simp
    · intro β _ hβ
      have hne : β.1 ≠ β₀.1 := fun h ↦ hβ (Subtype.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ β₀))
  · intro α _ hα
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : α.1 ≠ α₀.1 := fun h ↦ hα (Subtype.ext h)
    simp [hne]
  · intro h; exact False.elim (h (Finset.mem_univ α₀))

theorem tensorOfBinaryMatrix_injective (d : ℕ) :
    Function.Injective (tensorOfBinaryMatrix d) := by
  intro A B h
  ext α β
  have h1 := congrArg (coeffPairFunctional α.1 β.1) h
  simpa only [coeffPairFunctional_tensorOfBinaryMatrix] using h1

@[simp] theorem tensorOfBinaryMatrix_eq_zero_iff (d : ℕ)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    tensorOfBinaryMatrix d A = 0 ↔ A = 0 :=
  ⟨fun h ↦ tensorOfBinaryMatrix_injective d (h.trans (map_zero _).symm),
   fun h ↦ h ▸ map_zero _⟩

private lemma binIndex_val_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (r₁ : Fin (d₁ + 1)) (r₂ : Fin (d₂ + 1))
    (hr : r₁.1 = r₂.1) : (binIndex d₁ r₁).1 = (binIndex d₂ r₂).1 := by
  subst hd
  congr 2
  exact Fin.ext hr

private lemma pderiv_zero_binMonomial (d : ℕ) (r : Fin (d + 1)) :
    pderiv 0 (monomial (binIndex d r).1 (1 : ℝ)) =
      if hr : r.1 < d then
        ((d - r.1 : ℕ) : ℝ) • monomial (binIndex (d - 1) ⟨r.1, by omega⟩).1 (1 : ℝ)
      else 0 := by
  have hmon : monomial (binIndex d r).1 (1 : ℝ) = X 0 ^ (d - r.1) * X 1 ^ r.1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hmon, pderiv_mul, pderiv_pow, pderiv_pow]
  simp only [pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    mul_one, mul_zero, add_zero]
  split_ifs with hr
  · have hmon' : monomial (binIndex (d - 1) ⟨r.1, by omega⟩).1 (1 : ℝ) =
        X 0 ^ (d - 1 - r.1) * X 1 ^ r.1 := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp
    rw [hmon', Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have hsub : d - r.1 - 1 = d - 1 - r.1 := by omega
    rw [hsub]
    ring
  · have hdr : d - r.1 = 0 := by omega
    simp [hdr]

private lemma pderiv_one_binMonomial (d : ℕ) (r : Fin (d + 1)) :
    pderiv 1 (monomial (binIndex d r).1 (1 : ℝ)) =
      if hr : 1 ≤ r.1 then
        (r.1 : ℝ) • monomial (binIndex (d - 1) ⟨r.1 - 1, by omega⟩).1 (1 : ℝ)
      else 0 := by
  have hmon : monomial (binIndex d r).1 (1 : ℝ) = X 0 ^ (d - r.1) * X 1 ^ r.1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
    simp
  rw [hmon, pderiv_mul, pderiv_pow, pderiv_pow]
  simp only [pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    mul_one, mul_zero, zero_mul, zero_add]
  split_ifs with hr
  · have hmon' : monomial (binIndex (d - 1) ⟨r.1 - 1, by omega⟩).1 (1 : ℝ) =
        X 0 ^ (d - 1 - (r.1 - 1)) * X 1 ^ (r.1 - 1) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      simp
    rw [hmon', Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    have hsub : d - r.1 = d - 1 - (r.1 - 1) := by omega
    rw [hsub]
    ring
  · have hr0 : r.1 = 0 := by omega
    simp [hr0]

private lemma cayleyOmega_sq_formula :
    cayleyOmega ^ 2 =
      TensorProduct.map ((pderiv 0).toLinearMap ^ 2) ((pderiv 1).toLinearMap ^ 2) -
        (2 : ℝ) • TensorProduct.map ((pderiv 0).toLinearMap * (pderiv 1).toLinearMap)
          ((pderiv 0).toLinearMap * (pderiv 1).toLinearMap) +
        TensorProduct.map ((pderiv 1).toLinearMap ^ 2) ((pderiv 0).toLinearMap ^ 2) := by
  refine TensorProduct.ext' fun p q ↦ ?_
  have hcomm : (pderiv 0).toLinearMap ((pderiv 1).toLinearMap p) =
      (pderiv 1).toLinearMap ((pderiv 0).toLinearMap p) := pderiv_comm 0 1 p
  have hcomm_q : (pderiv 0).toLinearMap ((pderiv 1).toLinearMap q) =
      (pderiv 1).toLinearMap ((pderiv 0).toLinearMap q) := pderiv_comm 0 1 q
  simp only [sq, mul_apply_eq_comp, cayleyOmega, LinearMap.sub_apply,
    TensorProduct.map_tmul, map_sub, LinearMap.add_apply, hcomm, hcomm_q, two_smul]
  abel

/-- **Fundamental operator identity**: applying `Ω^2` to the tensor representation `Φ_d(A)` of a
binary Gram matrix `A` (`d ≥ 2`) yields `d^2 (d - 1)^2 Φ_{d - 2}(𝒯_d(A))`. -/
theorem cayleyOmega_sq_tensorOfBinaryMatrix {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    (cayleyOmega ^ 2) (tensorOfBinaryMatrix d A) =
      ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) •
        tensorOfBinaryMatrix (d - 2) (matrixTransvectant d A) := by
  have hscale_ne : ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero 2 (by omega))
      (pow_ne_zero 2 (by omega)))
  -- Rewrite sums over `HomIndex 2 m` via `binIndexEquiv m`:
  have hsum_d (f : HomIndex 2 d → HomIndex 2 d →
      (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ)) :
      ∑ α : HomIndex 2 d, ∑ β : HomIndex 2 d, f α β =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), f (binIndex d i) (binIndex d j) := by
    rw [← Fintype.sum_equiv (binIndexEquiv d) _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Fintype.sum_equiv (binIndexEquiv d) _ _ fun _ ↦ rfl).symm
  have hsum_d2 (f : HomIndex 2 (d - 2) → HomIndex 2 (d - 2) →
      (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ)) :
      ∑ α : HomIndex 2 (d - 2), ∑ β : HomIndex 2 (d - 2), f α β =
        ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          f (binIndex (d - 2) ⟨i.1, by omega⟩) (binIndex (d - 2) ⟨j.1, by omega⟩) := by
    have heq : d - 2 + 1 = d - 1 := by omega
    rw [← Fintype.sum_equiv (binIndexEquiv (d - 2)) _ _ fun _ ↦ rfl]
    refine (Fintype.sum_equiv (finCongr heq) _ _ fun i ↦ ?_)
    rw [← Fintype.sum_equiv (binIndexEquiv (d - 2)) _ _ fun _ ↦ rfl]
    exact (Fintype.sum_equiv (finCongr heq) _ _ fun j ↦ rfl)
  -- Compute the three pieces of `Ω^2 (tensorOfBinaryMatrix d A)` on `binIndex d i ⊗ binIndex d j`:
  have hp0sq (r : Fin (d + 1)) :
      ((pderiv 0).toLinearMap ^ 2) (monomial (binIndex d r).1 (1 : ℝ)) =
        if hr : r.1 < d - 1 then
          transvectantDiag1 d ⟨r.1, hr⟩ •
            monomial (binIndex (d - 2) ⟨r.1, by omega⟩).1 (1 : ℝ)
        else 0 := by
    rw [sq, mul_apply_eq_comp]
    change pderiv 0 (pderiv 0 (monomial (binIndex d r).1 (1 : ℝ))) = _
    rw [pderiv_zero_binMonomial]
    split_ifs with hr1 hr2
    · change (pderiv 0).toLinearMap (((d - r.1 : ℕ) : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change ((d - r.1 : ℕ) : ℝ) • pderiv 0 _ = _
      rw [pderiv_zero_binMonomial]
      have hr2' : r.1 < d - 1 := by omega
      simp only [hr2', ↓reduceDIte, smul_smul, transvectantDiag1, Nat.cast_mul]
      have hsub : d - 1 - r.1 = d - r.1 - 1 := by omega
      rw [hsub, binIndex_val_congr (by omega : d - 1 - 1 = d - 2) _ ⟨r.1, by omega⟩ rfl]
    · change (pderiv 0).toLinearMap (((d - r.1 : ℕ) : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change ((d - r.1 : ℕ) : ℝ) • pderiv 0 _ = _
      rw [pderiv_zero_binMonomial]
      have hnot : ¬ (r.1 < d - 1) := by omega
      simp [hnot]
    · exfalso; omega
    · simp
  have hp1sq (r : Fin (d + 1)) :
      ((pderiv 1).toLinearMap ^ 2) (monomial (binIndex d r).1 (1 : ℝ)) =
        if hr : 2 ≤ r.1 then
          transvectantDiag2 d ⟨r.1 - 2, by omega⟩ •
            monomial (binIndex (d - 2) ⟨r.1 - 2, by omega⟩).1 (1 : ℝ)
        else 0 := by
    rw [sq, mul_apply_eq_comp]
    change pderiv 1 (pderiv 1 (monomial (binIndex d r).1 (1 : ℝ))) = _
    rw [pderiv_one_binMonomial]
    split_ifs with hr1 hr2
    · change (pderiv 1).toLinearMap ((r.1 : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change (r.1 : ℝ) • pderiv 1 _ = _
      rw [pderiv_one_binMonomial]
      have hr2' : 1 ≤ r.1 - 1 := by omega
      simp only [hr2', ↓reduceDIte, smul_smul, transvectantDiag2, Nat.cast_mul]
      have hsub1 : r.1 - 2 + 1 = r.1 - 1 := by omega
      have hsub2 : r.1 - 2 + 2 = r.1 := by omega
      rw [hsub1, hsub2, mul_comm (r.1 : ℝ),
        binIndex_val_congr (by omega : d - 1 - 1 = d - 2) _ ⟨r.1 - 2, by omega⟩ (by simp; omega)]
    · change (pderiv 1).toLinearMap ((r.1 : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change (r.1 : ℝ) • pderiv 1 _ = _
      rw [pderiv_one_binMonomial]
      have hnot : ¬ (1 ≤ r.1 - 1) := by omega
      simp [hnot]
    · exfalso; omega
    · simp
  have hp01 (r : Fin (d + 1)) :
      (((pderiv 0).toLinearMap * (pderiv 1).toLinearMap) :
          MvPolynomial (Fin 2) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ)
        (monomial (binIndex d r).1 (1 : ℝ)) =
        if hr : 1 ≤ r.1 ∧ r.1 < d then
          transvectantDiag3 d ⟨r.1 - 1, by omega⟩ •
            monomial (binIndex (d - 2) ⟨r.1 - 1, by omega⟩).1 (1 : ℝ)
        else 0 := by
    rw [mul_apply_eq_comp]
    change pderiv 0 (pderiv 1 (monomial (binIndex d r).1 (1 : ℝ))) = _
    rw [pderiv_one_binMonomial]
    split_ifs with hr1 hr2
    · change (pderiv 0).toLinearMap ((r.1 : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change (r.1 : ℝ) • pderiv 0 _ = _
      rw [pderiv_zero_binMonomial]
      have hr2' : r.1 - 1 < d - 1 := by omega
      simp only [hr2', ↓reduceDIte, smul_smul, transvectantDiag3, Nat.cast_mul]
      have hsub0 : d - 1 - (r.1 - 1) = d - r.1 := by omega
      have hsub1 : d - (r.1 - 1) - 1 = d - r.1 := by omega
      have hsub2 : r.1 - 1 + 1 = r.1 := by omega
      rw [hsub0, hsub1, hsub2, mul_comm (r.1 : ℝ),
        binIndex_val_congr (by omega : d - 1 - 1 = d - 2) _ ⟨r.1 - 1, by omega⟩ rfl]
    · change (pderiv 0).toLinearMap ((r.1 : ℝ) • _) = _
      rw [LinearMap.map_smul_of_tower]
      change (r.1 : ℝ) • pderiv 0 _ = _
      rw [pderiv_zero_binMonomial]
      have hnot : ¬ (r.1 - 1 < d - 1) := by omega
      simp [hnot]
    · exfalso; omega
    · simp
  -- Reindex each of the three double sums onto `Fin (d - 1) × Fin (d - 1)`:
  have hsplit_end :
      Finset.range (d + 1) = Finset.range (d - 1) ∪ Finset.Ico (d - 1) (d + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hsplit_start :
      Finset.range (d + 1) = Finset.range 2 ∪ Finset.Ico 2 (d + 1) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hsplit_mid :
      Finset.range (d + 1) = {0} ∪ (Finset.Ico 1 d ∪ {d}) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
    omega
  have hterm1 :
      TensorProduct.map ((pderiv 0).toLinearMap ^ 2) ((pderiv 1).toLinearMap ^ 2)
          (tensorOfBinaryMatrix d A) =
        ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          (transvectantDiag1 d i * transvectantDiag2 d j *
            A (binIndex d ⟨i.1, by omega⟩) (binIndex d ⟨j.1 + 2, by omega⟩)) •
            (monomial (binIndex (d - 2) ⟨i.1, by omega⟩).1 (1 : ℝ) ⊗ₜ[ℝ]
              monomial (binIndex (d - 2) ⟨j.1, by omega⟩).1 (1 : ℝ)) := by
    simp only [tensorOfBinaryMatrix, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum_d]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, hp0sq, hp1sq]
    simp_rw [Finset.sum_fin_eq_sum_range]
    nth_rw 1 [hsplit_end]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hzero1 : ∑ x ∈ Finset.Ico (d - 1) (d + 1),
        (if hx : x < d + 1 then
          ∑ x_1 ∈ Finset.range (d + 1),
            if hx1 : x_1 < d + 1 then
              A (binIndex d ⟨x, hx⟩) (binIndex d ⟨x_1, hx1⟩) •
                ((if hr : x < d - 1 then
                    transvectantDiag1 d ⟨x, hr⟩ •
                      monomial (binIndex (d - 2) ⟨x, by omega⟩).1 (1 : ℝ)
                  else 0) ⊗ₜ[ℝ]
                  (if hr : 2 ≤ x_1 then
                    transvectantDiag2 d ⟨x_1 - 2, by omega⟩ •
                      monomial (binIndex (d - 2) ⟨x_1 - 2, by omega⟩).1 (1 : ℝ)
                  else 0))
            else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_Ico] at hx
      by_cases hx' : x < d + 1
      · simp only [hx', ↓reduceDIte, show ¬ (x < d - 1) by omega, zero_tmul, smul_zero]
        exact Finset.sum_eq_zero fun x_1 _ ↦ by split_ifs <;> rfl
      · simp [hx']
    rw [hzero1, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_range] at hi
    simp only [show i < d + 1 by omega, ↓reduceDIte, hi]
    rw [hsplit_start, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hzero2 : ∑ x ∈ Finset.range 2,
        (if hx1 : x < d + 1 then
          A (binIndex d ⟨i, by omega⟩) (binIndex d ⟨x, hx1⟩) •
            ((transvectantDiag1 d ⟨i, hi⟩ •
                monomial (binIndex (d - 2) ⟨i, by omega⟩).1 (1 : ℝ)) ⊗ₜ[ℝ]
              (if hr : 2 ≤ x then
                transvectantDiag2 d ⟨x - 2, by omega⟩ •
                  monomial (binIndex (d - 2) ⟨x - 2, by omega⟩).1 (1 : ℝ)
              else 0))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_range] at hx
      split_ifs with hx1 hr
      · exfalso; omega
      · simp
      · rfl
    rw [hzero2, zero_add]
    refine Finset.sum_bij (fun x _ ↦ x - 2) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hx1 : x < d + 1 := hx.2
      have hx2 : 2 ≤ x := hx.1
      have hsub : x - 2 < d - 1 := by omega
      have hidx : x - 2 + 2 = x := by omega
      simp only [hx1, hx2, hsub, ↓reduceDIte, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, hidx]
      refine congrArg (· • _) ?_
      ring
  have hterm2 :
      TensorProduct.map ((pderiv 0).toLinearMap * (pderiv 1).toLinearMap)
          ((pderiv 0).toLinearMap * (pderiv 1).toLinearMap) (tensorOfBinaryMatrix d A) =
        ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          (transvectantDiag3 d i * transvectantDiag3 d j *
            A (binIndex d ⟨i.1 + 1, by omega⟩) (binIndex d ⟨j.1 + 1, by omega⟩)) •
            (monomial (binIndex (d - 2) ⟨i.1, by omega⟩).1 (1 : ℝ) ⊗ₜ[ℝ]
              monomial (binIndex (d - 2) ⟨j.1, by omega⟩).1 (1 : ℝ)) := by
    simp only [tensorOfBinaryMatrix, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum_d]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, hp01]
    simp_rw [Finset.sum_fin_eq_sum_range]
    have hdisj_mid : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 d ∪ {d}) := by
      refine Finset.disjoint_singleton_left.mpr ?_
      simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]
      omega
    have hdisj_end : Disjoint (Finset.Ico 1 d) ({d} : Finset ℕ) := by
      refine Finset.disjoint_singleton_right.mpr ?_
      simp only [Finset.mem_Ico]
      omega
    nth_rw 1 [hsplit_mid]
    rw [Finset.sum_union hdisj_mid, Finset.sum_singleton]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, not_le.mpr zero_lt_one, false_and, zero_tmul,
      smul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_union hdisj_end, Finset.sum_singleton]
    simp only [lt_add_one, ↓reduceDIte, lt_self_iff_false, and_false, zero_tmul, smul_zero,
      dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero]
    refine Finset.sum_bij (fun x _ ↦ x - 1) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hx1 : x < d + 1 := by omega
      have hx2 : 1 ≤ x ∧ x < d := hx
      have hsub : x - 1 < d - 1 := by omega
      simp only [hx1, hx2, hsub, ↓reduceDIte]
      rw [hsplit_mid, Finset.sum_union hdisj_mid, Finset.sum_singleton]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, not_le.mpr zero_lt_one, false_and, tmul_zero,
        smul_zero, zero_add]
      rw [Finset.sum_union hdisj_end, Finset.sum_singleton]
      simp only [lt_add_one, ↓reduceDIte, lt_self_iff_false, and_false, tmul_zero, smul_zero,
        add_zero]
      refine Finset.sum_bij (fun y _ ↦ y - 1) ?_ ?_ ?_ ?_
      · intro y hy; simp only [Finset.mem_Ico, Finset.mem_range] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ h; simp only [Finset.mem_Ico] at hy₁ hy₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        have hy1 : y < d + 1 := by omega
        have hy2 : 1 ≤ y ∧ y < d := hy
        have hsuby : y - 1 < d - 1 := by omega
        have hidx1 : x - 1 + 1 = x := by omega
        have hidx2 : y - 1 + 1 = y := by omega
        simp only [hy1, hy2.1, hy2.2, hsuby, and_self, ↓reduceDIte, TensorProduct.tmul_smul,
          ← TensorProduct.smul_tmul', smul_smul, hidx1, hidx2]
        refine congrArg (· • _) ?_
        ring
  have hterm3 :
      TensorProduct.map ((pderiv 1).toLinearMap ^ 2) ((pderiv 0).toLinearMap ^ 2)
          (tensorOfBinaryMatrix d A) =
        ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          (transvectantDiag2 d i * transvectantDiag1 d j *
            A (binIndex d ⟨i.1 + 2, by omega⟩) (binIndex d ⟨j.1, by omega⟩)) •
            (monomial (binIndex (d - 2) ⟨i.1, by omega⟩).1 (1 : ℝ) ⊗ₜ[ℝ]
              monomial (binIndex (d - 2) ⟨j.1, by omega⟩).1 (1 : ℝ)) := by
    simp only [tensorOfBinaryMatrix, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum_d]
    simp only [map_sum, map_smul, TensorProduct.map_tmul, hp0sq, hp1sq]
    simp_rw [Finset.sum_fin_eq_sum_range]
    nth_rw 1 [hsplit_start]
    rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
    have hzero1 : ∑ x ∈ Finset.range 2,
        (if hx : x < d + 1 then
          ∑ x_1 ∈ Finset.range (d + 1),
            if hx1 : x_1 < d + 1 then
              A (binIndex d ⟨x, hx⟩) (binIndex d ⟨x_1, hx1⟩) •
                ((if hr : 2 ≤ x then
                    transvectantDiag2 d ⟨x - 2, by omega⟩ •
                      monomial (binIndex (d - 2) ⟨x - 2, by omega⟩).1 (1 : ℝ)
                  else 0) ⊗ₜ[ℝ]
                  (if hr : x_1 < d - 1 then
                    transvectantDiag1 d ⟨x_1, hr⟩ •
                      monomial (binIndex (d - 2) ⟨x_1, by omega⟩).1 (1 : ℝ)
                  else 0))
            else 0
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp only [Finset.mem_range] at hx
      by_cases hx' : x < d + 1
      · simp only [hx', ↓reduceDIte, show ¬ (2 ≤ x) by omega, zero_tmul, smul_zero]
        exact Finset.sum_eq_zero fun x_1 _ ↦ by split_ifs <;> rfl
      · simp [hx']
    rw [hzero1, zero_add]
    refine Finset.sum_bij (fun x _ ↦ x - 2) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      exact ⟨i + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      simp only [Finset.mem_Ico] at hx
      have hx1 : x < d + 1 := hx.2
      have hx2 : 2 ≤ x := hx.1
      have hsub : x - 2 < d - 1 := by omega
      simp only [hx1, hx2, hsub, ↓reduceDIte]
      rw [hsplit_end, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      have hzero2 : ∑ y ∈ Finset.Ico (d - 1) (d + 1),
          (if hy1 : y < d + 1 then
            A (binIndex d ⟨x, hx1⟩) (binIndex d ⟨y, hy1⟩) •
              ((transvectantDiag2 d ⟨x - 2, hsub⟩ •
                  monomial (binIndex (d - 2) ⟨x - 2, by omega⟩).1 (1 : ℝ)) ⊗ₜ[ℝ]
                (if hr : y < d - 1 then
                  transvectantDiag1 d ⟨y, hr⟩ •
                    monomial (binIndex (d - 2) ⟨y, by omega⟩).1 (1 : ℝ)
                else 0))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        simp only [Finset.mem_Ico] at hy
        split_ifs with hy1 hr
        · exfalso; omega
        · simp
        · rfl
      rw [hzero2, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_range] at hj
      have hidx : x - 2 + 2 = x := by omega
      simp only [show j < d + 1 by omega, ↓reduceDIte, hj, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, hidx]
      refine congrArg (· • _) ?_
      ring
  -- Combine the three terms and match the RHS:
  rw [cayleyOmega_sq_formula, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    hterm1, hterm2, hterm3]
  simp only [tensorOfBinaryMatrix, LinearMap.coe_mk, AddHom.coe_mk, matrixTransvectant_def, hd,
    ↓reduceDIte, Matrix.of_apply]
  rw [hsum_d2, Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hscale_ne]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hi_equiv : (binIndexEquiv (d - 2)).symm (binIndex (d - 2) ⟨i.1, by omega⟩) =
      ⟨i.1, by omega⟩ := (binIndexEquiv (d - 2)).symm_apply_apply _
  have hj_equiv : (binIndexEquiv (d - 2)).symm (binIndex (d - 2) ⟨j.1, by omega⟩) =
      ⟨j.1, by omega⟩ := (binIndexEquiv (d - 2)).symm_apply_apply _
  simp only [hi_equiv, hj_equiv, ← sub_smul, ← add_smul]
  congr 1
  ring

/-- **Iterated operator correspondence**: `𝒯_d^j(A) = 0 ↔ Ω^{2j}(Φ_d(A)) = 0` for `2j ≤ d`. -/
theorem iterMatrixTransvectant_eq_zero_iff {d j : ℕ} (hdj : 2 * j ≤ d)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    iterMatrixTransvectant d j A = 0 ↔
      (cayleyOmega ^ (2 * j)) (tensorOfBinaryMatrix d A) = 0 := by
  induction j generalizing d with
  | zero =>
    simp [tensorOfBinaryMatrix_eq_zero_iff]
  | succ j ih =>
    have hd2 : 2 ≤ d := by omega
    have hscale_ne : ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero 2 (by omega))
        (pow_ne_zero 2 (by omega)))
    have hpow : (cayleyOmega ^ (2 * (j + 1))) (tensorOfBinaryMatrix d A) =
        (cayleyOmega ^ (2 * j)) ((cayleyOmega ^ 2) (tensorOfBinaryMatrix d A)) := by
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, pow_add, mul_apply_eq_comp]
    rw [hpow, cayleyOmega_sq_tensorOfBinaryMatrix hd2, map_smul,
      smul_eq_zero, or_iff_right hscale_ne, ← ih (by omega),
      iterMatrixTransvectant_succ, castBinaryMatrix_eq_zero_iff]

end MatrixTransvectant

end Papers.arxiv_2407_20200
