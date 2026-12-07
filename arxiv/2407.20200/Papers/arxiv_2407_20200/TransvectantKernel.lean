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

public import Papers.arxiv_2407_20200.Transvectant

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Kernel of the Matrix Transvectant and Annihilation Lemmas (Proposition 2, Lemmas 2–3)

This module formalizes Proposition 2 of Section 3.1 and Lemmas 2–3 of Section 4 from Mitchell Tong
Harris, *The structure of Gram matrices of sum of squares polynomials with restricted harmonic
support* (`arXiv:2407.20200`):

1. **Annihilation of powers of linear forms
   (Lemma 2, `output.tex:276-278`)**:
   `cayleyOmega_pow_linearForm_pow_mul_tmul` proves
   `Ω^{2(k + 1)} ((a x₁ + b x₂)^d q ⊗ (a x₁ + b x₂)^d r) = 0` for `q, r ∈ F(2, k)`.
2. **Annihilation of `G[p] \tot M` (Lemma 3, `output.tex:298-303`)**:
   `iterMatrixTransvectant_canonicalGram_symTensorProd` proves
   `𝒯^{d₂ + 1}(G[p] \tot M) = 0` for `p ∈ F(2, 2d₁)` and symmetric `M ∈ S^{d₂ + 1}`.
3. **Kernel characterization of `𝒯_d` (Proposition 2, `output.tex:167-172`)**:
   `ker_matrixTransvectant_eq_range_canonicalGramUnscaled` proves that for `d ≥ 2`, `ker(𝒯_d)` on
   symmetric `(d + 1) × (d + 1)` matrices equals `{canonicalGramUnscaled 2 d p | p ∈ F(2, 2d)}`.

## Main declarations

- `Papers.arxiv_2407_20200.binLinearForm`
- `Papers.arxiv_2407_20200.cayleyOmega_pow_linearForm_pow_mul_tmul`
- `Papers.arxiv_2407_20200.iterMatrixTransvectant_canonicalGram_symTensorProd`
- `Papers.arxiv_2407_20200.ker_matrixTransvectant_eq_range_canonicalGramUnscaled`

## Source correspondence

Corresponds to `output.tex`:
- Section 3.1 (Proposition 2, `output.tex:167-172`):
  `ker_matrixTransvectant_eq_range_canonicalGramUnscaled`.
- Section 4 (Lemma 2, `output.tex:276-278`; Lemma 3, `output.tex:298-303`):
  `cayleyOmega_pow_linearForm_pow_mul_tmul`, `iterMatrixTransvectant_canonicalGram_symTensorProd`.

## Formalization Notes

None.
-/

public section

open MvPolynomial Matrix TensorProduct
open scoped BigOperators

namespace Papers.arxiv_2407_20200

/-! ### 1. Annihilation of Powers of Linear Forms (Lemma 2) -/

section LinearFormAnnihilation

/-- Binary linear form `a X₀ + b X₁`. -/
@[expose] noncomputable def binLinearForm (a b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  C a * X 0 + C b * X 1

/-- Definitional formula for `binLinearForm`. -/
theorem binLinearForm_def (a b : ℝ) :
    binLinearForm a b = C a * X 0 + C b * X 1 := rfl

private lemma real_smul_tmul (c : ℝ) (x y : MvPolynomial (Fin 2) ℝ) :
    (c • x) ⊗ₜ[ℝ] y = c • (x ⊗ₜ[ℝ] y) :=
  TensorProduct.smul_tmul' c x y

private lemma real_tmul_smul (c : ℝ) (x y : MvPolynomial (Fin 2) ℝ) :
    x ⊗ₜ[ℝ] (c • y) = c • (x ⊗ₜ[ℝ] y) :=
  TensorProduct.tmul_smul c x y

private lemma real_smul_smul (a b : ℝ)
    (z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :
    a • (b • z) = (a * b) • z :=
  smul_smul a b z

private lemma real_smul_zero (c : ℝ) :
    c • (0 : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) = 0 :=
  smul_zero c

private lemma real_zero_tmul (y : MvPolynomial (Fin 2) ℝ) :
    (0 : MvPolynomial (Fin 2) ℝ) ⊗ₜ[ℝ] y = 0 :=
  TensorProduct.zero_tmul _ y

private lemma real_tmul_zero (x : MvPolynomial (Fin 2) ℝ) :
    x ⊗ₜ[ℝ] (0 : MvPolynomial (Fin 2) ℝ) = 0 :=
  TensorProduct.tmul_zero _ x

private lemma real_C_mul (c : ℝ) (x : MvPolynomial (Fin 2) ℝ) :
    C c * x = c • x := by
  rw [Algebra.smul_def, algebraMap_eq]

private lemma pderiv_zero_binLinearForm_pow_zero (a b : ℝ) :
    pderiv 0 (binLinearForm a b ^ 0) = 0 := by
  simp [binLinearForm]

private lemma pderiv_zero_binLinearForm_pow_succ (a b : ℝ) (d : ℕ) :
    pderiv 0 (binLinearForm a b ^ (d + 1)) =
      (((d + 1 : ℕ) : ℝ) * a) • binLinearForm a b ^ d := by
  rw [pderiv_pow]
  have hp0 : pderiv 0 (binLinearForm a b) = C a := by
    simp [binLinearForm, pderiv_X]
  rw [hp0, Nat.add_sub_cancel, Algebra.smul_def, map_mul, map_natCast, algebraMap_eq]
  ring

private lemma pderiv_one_binLinearForm_pow_zero (a b : ℝ) :
    pderiv 1 (binLinearForm a b ^ 0) = 0 := by
  simp [binLinearForm]

private lemma pderiv_one_binLinearForm_pow_succ (a b : ℝ) (d : ℕ) :
    pderiv 1 (binLinearForm a b ^ (d + 1)) =
      (((d + 1 : ℕ) : ℝ) * b) • binLinearForm a b ^ d := by
  rw [pderiv_pow]
  have hp1 : pderiv 1 (binLinearForm a b) = C b := by
    simp [binLinearForm, pderiv_X]
  rw [hp1, Nat.add_sub_cancel, Algebra.smul_def, map_mul, map_natCast, algebraMap_eq]
  ring

private lemma cayleyOmega_binLinearForm_pow_self (a b : ℝ) (d₁ d₂ : ℕ) :
    cayleyOmega ((binLinearForm a b ^ d₁) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂)) = 0 := by
  cases d₁ with
  | zero =>
    simp [cayleyOmega_tmul]
  | succ d₁ =>
    cases d₂ with
    | zero =>
      simp [cayleyOmega_tmul]
    | succ d₂ =>
      simp only [cayleyOmega_tmul, pderiv_zero_binLinearForm_pow_succ,
        pderiv_one_binLinearForm_pow_succ, real_tmul_smul, real_smul_tmul,
        real_smul_smul, sub_eq_zero]
      congr 1
      ring

private noncomputable def linearFormSubmodule (a b : ℝ) (m : ℕ) :
    Submodule ℝ (MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ) :=
  Submodule.span ℝ
    {z | ∃ (d₁ d₂ : ℕ) (q r : MvPolynomial (Fin 2) ℝ),
      q.totalDegree + r.totalDegree ≤ m ∧
        z = (binLinearForm a b ^ d₁ * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * r)}

private lemma pderiv_totalDegree_le (i : Fin 2) (q : MvPolynomial (Fin 2) ℝ) :
    (pderiv i q).totalDegree ≤ q.totalDegree - 1 := by
  refine Finset.sup_le fun s hs ↦ ?_
  rw [mem_support_iff, coeff_pderiv] at hs
  have hne : q.coeff (s + Finsupp.single i 1) ≠ 0 := by
    intro h0
    simp [h0] at hs
  have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ q.totalDegree :=
    Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ e ↦ e) (mem_support_iff.mpr hne)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index rfl] at hle
  omega

private lemma cayleyOmega_mem_zero (a b : ℝ)
    {z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ}
    (hz : z ∈ linearFormSubmodule a b 0) :
    cayleyOmega z = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hz
  rintro _ ⟨d₁, d₂, q, r, hdeg, rfl⟩
  have hq0 : q.totalDegree = 0 := by omega
  have hr0 : r.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hq0, totalDegree_eq_zero_iff_eq_C.mp hr0]
  have htmul :
      (binLinearForm a b ^ d₁ * C (q.coeff 0)) ⊗ₜ[ℝ]
        (binLinearForm a b ^ d₂ * C (r.coeff 0)) =
      (q.coeff 0 * r.coeff 0) •
        ((binLinearForm a b ^ d₁) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂)) := by
    rw [mul_comm (binLinearForm a b ^ d₁) _, mul_comm (binLinearForm a b ^ d₂) _,
      real_C_mul, real_C_mul, real_tmul_smul, real_smul_tmul, real_smul_smul,
      mul_comm (r.coeff 0)]
  rw [htmul, map_smul, cayleyOmega_binLinearForm_pow_self, smul_zero]

private lemma cayleyOmega_mem_succ (a b : ℝ) (m : ℕ)
    {z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ}
    (hz : z ∈ linearFormSubmodule a b (m + 1)) :
    cayleyOmega z ∈ linearFormSubmodule a b m := by
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hz
  rintro _ ⟨d₁, d₂, q, r, hdeg, rfl⟩
  simp only [cayleyOmega_tmul, pderiv_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have hcancel :
      (pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ]
          (pderiv 1 (binLinearForm a b ^ d₂) * r) -
        (pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ]
          (pderiv 0 (binLinearForm a b ^ d₂) * r) = 0 := by
    cases d₁ with
    | zero =>
      simp
    | succ d₁ =>
      cases d₂ with
      | zero =>
        simp
      | succ d₂ =>
        simp only [pderiv_zero_binLinearForm_pow_succ, pderiv_one_binLinearForm_pow_succ,
          smul_mul_assoc, real_tmul_smul, real_smul_tmul, real_smul_smul, sub_eq_zero]
        congr 1
        ring
  have hmem_term (e₁ e₂ : ℕ) (q' r' : MvPolynomial (Fin 2) ℝ)
      (hqr : q'.totalDegree + r'.totalDegree ≤ m) :
      (binLinearForm a b ^ e₁ * q') ⊗ₜ[ℝ] (binLinearForm a b ^ e₂ * r') ∈
        linearFormSubmodule a b m :=
    Submodule.subset_span ⟨e₁, e₂, q', r', hqr, rfl⟩
  have hmem_dL_q (i j : Fin 2) :
      (pderiv i (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv j r) ∈
        linearFormSubmodule a b m := by
    by_cases hr0 : pderiv j r = 0
    · simp [hr0]
    · have hhr : 1 ≤ r.totalDegree := by
        by_contra hlt
        have hr_c : r.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C.mp hr_c, pderiv_C] at hr0
        exact hr0 rfl
      have hdeg' : q.totalDegree + (pderiv j r).totalDegree ≤ m := by
        have := pderiv_totalDegree_le j r
        omega
      fin_cases i
      · change (pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ]
            (binLinearForm a b ^ d₂ * pderiv j r) ∈ linearFormSubmodule a b m
        cases d₁ with
        | zero => simp
        | succ d₁ =>
          rw [pderiv_zero_binLinearForm_pow_succ, smul_mul_assoc, real_smul_tmul]
          exact Submodule.smul_mem _ _ (hmem_term d₁ d₂ q (pderiv j r) hdeg')
      · change (pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ]
            (binLinearForm a b ^ d₂ * pderiv j r) ∈ linearFormSubmodule a b m
        cases d₁ with
        | zero => simp
        | succ d₁ =>
          rw [pderiv_one_binLinearForm_pow_succ, smul_mul_assoc, real_smul_tmul]
          exact Submodule.smul_mem _ _ (hmem_term d₁ d₂ q (pderiv j r) hdeg')
  have hmem_q_dL (i j : Fin 2) :
      (binLinearForm a b ^ d₁ * pderiv i q) ⊗ₜ[ℝ] (pderiv j (binLinearForm a b ^ d₂) * r) ∈
        linearFormSubmodule a b m := by
    by_cases hq0 : pderiv i q = 0
    · simp [hq0]
    · have hhq : 1 ≤ q.totalDegree := by
        by_contra hlt
        have hq_c : q.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C.mp hq_c, pderiv_C] at hq0
        exact hq0 rfl
      have hdeg' : (pderiv i q).totalDegree + r.totalDegree ≤ m := by
        have := pderiv_totalDegree_le i q
        omega
      fin_cases j
      · change (binLinearForm a b ^ d₁ * pderiv i q) ⊗ₜ[ℝ]
            (pderiv 0 (binLinearForm a b ^ d₂) * r) ∈ linearFormSubmodule a b m
        cases d₂ with
        | zero => simp
        | succ d₂ =>
          rw [pderiv_zero_binLinearForm_pow_succ, smul_mul_assoc, real_tmul_smul]
          exact Submodule.smul_mem _ _ (hmem_term d₁ d₂ (pderiv i q) r hdeg')
      · change (binLinearForm a b ^ d₁ * pderiv i q) ⊗ₜ[ℝ]
            (pderiv 1 (binLinearForm a b ^ d₂) * r) ∈ linearFormSubmodule a b m
        cases d₂ with
        | zero => simp
        | succ d₂ =>
          rw [pderiv_one_binLinearForm_pow_succ, smul_mul_assoc, real_tmul_smul]
          exact Submodule.smul_mem _ _ (hmem_term d₁ d₂ (pderiv i q) r hdeg')
  have hmem_qq (i j : Fin 2) :
      (binLinearForm a b ^ d₁ * pderiv i q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv j r) ∈
        linearFormSubmodule a b m := by
    by_cases hq0 : pderiv i q = 0
    · simp [hq0]
    · have hhq : 1 ≤ q.totalDegree := by
        by_contra hlt
        have hq_c : q.totalDegree = 0 := by omega
        rw [totalDegree_eq_zero_iff_eq_C.mp hq_c, pderiv_C] at hq0
        exact hq0 rfl
      have hdeg' : (pderiv i q).totalDegree + (pderiv j r).totalDegree ≤ m := by
        have h1 := pderiv_totalDegree_le i q
        have h2 := pderiv_totalDegree_le j r
        omega
      exact hmem_term d₁ d₂ (pderiv i q) (pderiv j r) hdeg'
  have hrew :
      ((pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (pderiv 1 (binLinearForm a b ^ d₂) * r) +
        (binLinearForm a b ^ d₁ * pderiv 0 q) ⊗ₜ[ℝ] (pderiv 1 (binLinearForm a b ^ d₂) * r)) +
      ((pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 1 r) +
        (binLinearForm a b ^ d₁ * pderiv 0 q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 1 r)) -
      (((pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (pderiv 0 (binLinearForm a b ^ d₂) * r) +
        (binLinearForm a b ^ d₁ * pderiv 1 q) ⊗ₜ[ℝ] (pderiv 0 (binLinearForm a b ^ d₂) * r)) +
      ((pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 0 r) +
        (binLinearForm a b ^ d₁ * pderiv 1 q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 0 r))) =
      ((pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (pderiv 1 (binLinearForm a b ^ d₂) * r) -
        (pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (pderiv 0 (binLinearForm a b ^ d₂) * r)) +
      ((binLinearForm a b ^ d₁ * pderiv 0 q) ⊗ₜ[ℝ] (pderiv 1 (binLinearForm a b ^ d₂) * r) +
        (pderiv 0 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 1 r) +
        (binLinearForm a b ^ d₁ * pderiv 0 q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 1 r) -
        (binLinearForm a b ^ d₁ * pderiv 1 q) ⊗ₜ[ℝ] (pderiv 0 (binLinearForm a b ^ d₂) * r) -
        (pderiv 1 (binLinearForm a b ^ d₁) * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 0 r) -
        (binLinearForm a b ^ d₁ * pderiv 1 q) ⊗ₜ[ℝ] (binLinearForm a b ^ d₂ * pderiv 0 r)) := by
    abel
  rw [hrew, hcancel, zero_add]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (hmem_q_dL 0 1) (hmem_dL_q 0 1)) (hmem_qq 0 1))
    (hmem_q_dL 1 0)) (hmem_dL_q 1 0)) (hmem_qq 1 0)

private lemma cayleyOmega_pow_mem_zero (a b : ℝ) :
    ∀ (m : ℕ) {z : MvPolynomial (Fin 2) ℝ ⊗[ℝ] MvPolynomial (Fin 2) ℝ},
      z ∈ linearFormSubmodule a b m → (cayleyOmega ^ (m + 1)) z = 0
  | 0, z, hz => by
    simpa using cayleyOmega_mem_zero a b hz
  | m + 1, z, hz => by
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, pow_succ]
    exact cayleyOmega_pow_mem_zero a b m (cayleyOmega_mem_succ a b m hz)

/-- **Lemma 2**: for `p = (a x₁ + b x₂)^d` and any
binary forms `q, r ∈ F(2, k)`, `Ω^{2(k + 1)}(p q ⊗ p r) = 0`. -/
theorem cayleyOmega_pow_linearForm_pow_mul_tmul (a b : ℝ) (d k : ℕ)
    {q r : MvPolynomial (Fin 2) ℝ} (hq : q.IsHomogeneous k) (hr : r.IsHomogeneous k) :
    (cayleyOmega ^ (2 * (k + 1)))
      ((binLinearForm a b ^ d * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d * r)) = 0 := by
  have hmem : (binLinearForm a b ^ d * q) ⊗ₜ[ℝ] (binLinearForm a b ^ d * r) ∈
      linearFormSubmodule a b (2 * k) := by
    refine Submodule.subset_span ⟨d, d, q, r, ?_, rfl⟩
    have hq_le : q.totalDegree ≤ k := hq.totalDegree_le
    have hr_le : r.totalDegree ≤ k := hr.totalDegree_le
    omega
  have hzero := cayleyOmega_pow_mem_zero a b (2 * k) hmem
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
  change cayleyOmega ((cayleyOmega ^ (2 * k + 1)) _) = 0
  rw [hzero, map_zero]

end LinearFormAnnihilation

/-! ### 2. Kernel of `𝒯` and Annihilation of `G[p] \tot M` (Proposition 2 & Lemma 3) -/

section KernelAndLemma3

private lemma iterMatrixTransvectant_rankOne_linearForm_symTensorProd
    (a b : ℝ) (d₁ d₂ : ℕ) (v : HomIndex 2 d₂ → ℝ) :
    iterMatrixTransvectant (d₁ + d₂) (d₂ + 1)
      (symTensorProd (canonicalGramUnscaled 2 d₁ (binLinearForm a b ^ (2 * d₁)))
        (vecMulVec v v)) = 0 := by
  by_cases hle : 2 * (d₂ + 1) ≤ d₁ + d₂
  · rw [iterMatrixTransvectant_eq_zero_iff hle]
    let w : HomIndex 2 d₁ → ℝ :=
      fun α ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift 2 d₁ ![a, b] α
    have hlin_eq : binLinearForm a b = ∑ i : Fin 2, C (![a, b] i) * X i := by
      simp [binLinearForm, Fin.sum_univ_two]
    have hG : canonicalGramUnscaled 2 d₁ (binLinearForm a b ^ (2 * d₁)) = vecMulVec w w := by
      rw [hlin_eq]
      exact canonicalGramUnscaled_linearForm_pow 2 d₁ ![a, b]
    let f₁ : MvPolynomial (Fin 2) ℝ := ∑ α : HomIndex 2 d₁, C (w α) * monomial α.1 1
    let f₂ : MvPolynomial (Fin 2) ℝ := ∑ α : HomIndex 2 d₂, C (v α) * monomial α.1 1
    have hf₁ : f₁ = binLinearForm a b ^ d₁ := by
      ext γ
      rw [hlin_eq, coeff_linearForm_pow]
      simp only [f₁, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
      by_cases hγ : γ.degree = d₁
      · let γ' : HomIndex 2 d₁ := ⟨γ, hγ⟩
        simp only [hγ, ↓reduceIte]
        rw [Finset.sum_eq_single γ']
        · simp [w, monomialLift_apply, γ']
        · intro α _ hα
          have hne : α.1 ≠ γ := fun h ↦ hα (Subtype.ext h)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ γ'))
      · simp only [hγ, ↓reduceIte]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have hne : α.1 ≠ γ := fun h ↦ hγ (h ▸ α.2)
        simp [hne]
    have hf₂_hom : f₂.IsHomogeneous d₂ := by
      refine Finset.sum_induction _ (fun g : MvPolynomial (Fin 2) ℝ ↦ g.IsHomogeneous d₂)
        (fun _ _ h₁ h₂ ↦ h₁.add h₂) (isHomogeneous_zero (Fin 2) ℝ d₂) fun α _ ↦ ?_
      simpa only [C_mul_monomial, mul_one] using isHomogeneous_monomial (v α) α.2
    have htensor :
        tensorOfBinaryMatrix (d₁ + d₂)
          (symTensorProd (canonicalGramUnscaled 2 d₁ (binLinearForm a b ^ (2 * d₁)))
            (vecMulVec v v)) =
        (f₁ * f₂) ⊗ₜ[ℝ] (f₁ * f₂) := by
      rw [hG]
      simp only [tensorOfBinaryMatrix_def, symTensorProd_apply, vecMulVec_apply]
      have hrhs :
          ∑ α₁ : HomIndex 2 d₁, ∑ α₂ : HomIndex 2 d₂,
            ∑ β₁ : HomIndex 2 d₁, ∑ β₂ : HomIndex 2 d₂,
              ((w α₁ * v α₂) * (w β₁ * v β₂)) •
                (monomial (α₁.1 + α₂.1) (1 : ℝ) ⊗ₜ[ℝ] monomial (β₁.1 + β₂.1) (1 : ℝ)) =
          ∑ α : HomIndex 2 (d₁ + d₂), ∑ β : HomIndex 2 (d₁ + d₂),
            (∑ α₁ : HomIndex 2 d₁, ∑ α₂ : HomIndex 2 d₂,
              ∑ β₁ : HomIndex 2 d₁, ∑ β₂ : HomIndex 2 d₂,
                if α₁.1 + α₂.1 = α.1 ∧ β₁.1 + β₂.1 = β.1 then
                  w α₁ * w β₁ * (v α₂ * v β₂)
                else 0) •
              (monomial α.1 (1 : ℝ) ⊗ₜ[ℝ] monomial β.1 (1 : ℝ)) := by
        have hterm (α₁ : HomIndex 2 d₁) (α₂ : HomIndex 2 d₂)
            (β₁ : HomIndex 2 d₁) (β₂ : HomIndex 2 d₂) :
            ((w α₁ * v α₂) * (w β₁ * v β₂)) •
              (monomial (α₁.1 + α₂.1) (1 : ℝ) ⊗ₜ[ℝ] monomial (β₁.1 + β₂.1) (1 : ℝ)) =
            ∑ α : HomIndex 2 (d₁ + d₂), ∑ β : HomIndex 2 (d₁ + d₂),
              (if α₁.1 + α₂.1 = α.1 ∧ β₁.1 + β₂.1 = β.1 then
                w α₁ * w β₁ * (v α₂ * v β₂)
              else 0) •
                (monomial α.1 (1 : ℝ) ⊗ₜ[ℝ] monomial β.1 (1 : ℝ)) := by
          let α₀ : HomIndex 2 (d₁ + d₂) := ⟨α₁.1 + α₂.1, by simp [α₁.2, α₂.2]⟩
          let β₀ : HomIndex 2 (d₁ + d₂) := ⟨β₁.1 + β₂.1, by simp [β₁.2, β₂.2]⟩
          rw [Finset.sum_eq_single α₀]
          · rw [Finset.sum_eq_single β₀]
            · simp only [α₀, β₀, and_self, ↓reduceIte]
              congr 1
              ring
            · intro β _ hβ
              have hne : ¬ (α₁.1 + α₂.1 = α₀.1 ∧ β₁.1 + β₂.1 = β.1) :=
                fun h ↦ hβ (Subtype.ext h.2.symm)
              simp [hne]
            · intro h; exact False.elim (h (Finset.mem_univ β₀))
          · intro α _ hα
            refine Finset.sum_eq_zero fun β _ ↦ ?_
            have hne : ¬ (α₁.1 + α₂.1 = α.1 ∧ β₁.1 + β₂.1 = β.1) :=
              fun h ↦ hα (Subtype.ext h.1.symm)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ α₀))
        simp_rw [hterm]
        have hinner :
            ∀ (α₁ : HomIndex 2 d₁) (α₂ : HomIndex 2 d₂)
              (β₁ : HomIndex 2 d₁) (β₂ : HomIndex 2 d₂),
              ∑ α : HomIndex 2 (d₁ + d₂), ∑ β : HomIndex 2 (d₁ + d₂),
                (if α₁.1 + α₂.1 = α.1 ∧ β₁.1 + β₂.1 = β.1 then
                  w α₁ * w β₁ * (v α₂ * v β₂)
                else 0) •
                  (monomial α.1 (1 : ℝ) ⊗ₜ[ℝ] monomial β.1 (1 : ℝ)) =
              ∑ q : HomIndex 2 (d₁ + d₂) × HomIndex 2 (d₁ + d₂),
                (if α₁.1 + α₂.1 = q.1.1 ∧ β₁.1 + β₂.1 = q.2.1 then
                  w α₁ * w β₁ * (v α₂ * v β₂)
                else 0) •
                  (monomial q.1.1 (1 : ℝ) ⊗ₜ[ℝ] monomial q.2.1 (1 : ℝ)) :=
          fun _ _ _ _ ↦ (Fintype.sum_prod_type' _).symm
        simp_rw [hinner]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
          Finset.sum_comm]
        simp only [Fintype.sum_prod_type, Finset.sum_smul]
      rw [← hrhs]
      simp only [f₁, f₂, Finset.sum_mul_sum]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α₂ _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun β₂ _ ↦ ?_
      simp only [real_C_mul, smul_mul_assoc, mul_smul_comm, real_tmul_smul,
        real_smul_tmul, real_smul_smul, monomial_mul_monomial, mul_one]
      congr 1
      ring
    rw [htensor, hf₁]
    exact cayleyOmega_pow_linearForm_pow_mul_tmul a b d₁ d₂ hf₂_hom hf₂_hom
  · exact iterMatrixTransvectant_eq_zero_of_lt (by omega) _

/-- Every binary form `p ∈ F(2, m)` is a linear combination of `m`-th powers of linear forms
`(x₁ + t x₂)^m` (`t = 0, …, m`). -/
private lemma binaryForm_mem_span_linearForm_pow {m : ℕ} {p : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous m) :
    p ∈ Submodule.span ℝ
      {q | ∃ t : ℝ, q = binLinearForm 1 t ^ m} := by
  classical
  -- Vandermonde invertibility on `t = 0, 1, ..., m`:
  let v : Fin (m + 1) → ℝ := fun k ↦ (k.1 : ℝ)
  have hv_inj : Function.Injective v := fun k₁ k₂ h ↦ Fin.ext (Nat.cast_injective h)
  let V := (Matrix.vandermonde v)ᵀ
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (hv_inj.ne hj.ne')
  have hV_unit : IsUnit V := (Matrix.isUnit_iff_isUnit_det V).mpr (isUnit_iff_ne_zero.mpr hV_det)
  obtain ⟨Vinv, hVinv⟩ := isUnit_iff_exists_inv.mp hV_unit
  -- Target coefficient vector `b_r = p.coeff (binIndex m r) / (m.choose r)`:
  let b : Fin (m + 1) → ℝ :=
    fun r ↦ p.coeff (binIndex m r).1 / ((m.choose r.1 : ℕ) : ℝ)
  let c : Fin (m + 1) → ℝ := Vinv.mulVec b
  have hVc : V.mulVec c = b := by
    simp only [c, Matrix.mulVec_mulVec, hVinv, Matrix.one_mulVec]
  have hp_eq : p = ∑ k : Fin (m + 1), c k • binLinearForm 1 (v k) ^ m := by
    ext γ
    rw [coeff_sum]
    simp_rw [coeff_smul, smul_eq_mul]
    have hlin (k : Fin (m + 1)) :
        binLinearForm 1 (v k) = ∑ i : Fin 2, C (![1, v k] i) * X i := by
      simp [binLinearForm, Fin.sum_univ_two]
    by_cases hγ : γ.degree = m
    · let γ' : HomIndex 2 m := ⟨γ, hγ⟩
      let r : Fin (m + 1) := (binIndexEquiv m).symm γ'
      have hr_eq : (binIndex m r).1 = γ :=
        congrArg Subtype.val ((binIndexEquiv m).apply_symm_apply γ')
      have hchoose_ne : ((m.choose r.1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ r.2)).ne'
      have hterm (k : Fin (m + 1)) :
          c k * (binLinearForm 1 (v k) ^ m).coeff γ =
            ((m.choose r.1 : ℕ) : ℝ) * (V r k * c k) := by
        simp only [hlin k, coeff_linearForm_pow, ← hr_eq, (binIndex m r).2, ↓reduceIte,
          binIndex_multinomial, V, Matrix.transpose_apply, Matrix.vandermonde_apply,
          Fin.prod_univ_two, binIndex_apply_zero, binIndex_apply_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, one_pow, one_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hrow : ∑ k : Fin (m + 1), V r k * c k = b r := congrFun hVc r
      rw [hrow]
      simp only [b, hr_eq]
      exact (mul_div_cancel₀ _ hchoose_ne).symm
    · have hp0 : p.coeff γ = 0 := by
        by_contra hne
        have hdeg : Finsupp.weight (fun _ : Fin 2 ↦ (1 : ℕ)) γ = γ.degree := by
          simp [Finsupp.weight_apply, Finsupp.degree_eq_sum,
            Finsupp.sum_fintype γ (fun _ e ↦ e) (fun _ ↦ rfl), Fin.sum_univ_two]
        exact hγ (hdeg ▸ hp hne)
      rw [hp0, eq_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [hlin k, coeff_linearForm_pow, hγ, ↓reduceIte, mul_zero]
  rw [hp_eq]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨v k, rfl⟩)

/-- Every symmetric matrix `M` over a finite index type `ι` lies in the linear span of rank-one
symmetric matrices `vecMulVec v v`. -/
private lemma isSymm_mem_span_vecMulVec {ι : Type*} [Finite ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    M ∈ Submodule.span ℝ {N : Matrix ι ι ℝ | ∃ v : ι → ℝ, N = vecMulVec v v} := by
  classical
  cases nonempty_fintype ι
  let e : ι → ι → ℝ := fun i k ↦ if k = i then 1 else 0
  have hE (i j : ι) :
      vecMulVec (e i) (e j) + vecMulVec (e j) (e i) =
        vecMulVec (e i + e j) (e i + e j) - vecMulVec (e i) (e i) - vecMulVec (e j) (e j) := by
    ext a b
    simp only [vecMulVec_apply, Matrix.add_apply, Matrix.sub_apply, Pi.add_apply]
    ring
  have hM_eq : M = ∑ i : ι, ∑ j : ι,
      ((1 / 2 : ℝ) * M i j) • (vecMulVec (e i) (e j) + vecMulVec (e j) (e i)) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, e,
      smul_eq_mul, mul_add]
    simp_rw [Finset.sum_add_distrib]
    have hs1 : ∑ i : ι, ∑ j : ι,
        (1 / 2 : ℝ) * M i j * ((if a = i then 1 else 0) * (if b = j then 1 else 0)) =
        (1 / 2 : ℝ) * M a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro j _ hjb; simp [Ne.symm hjb]
        · intro h; exact False.elim (h (Finset.mem_univ b))
      · intro i _ hia
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hia]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    have hs2 : ∑ i : ι, ∑ j : ι,
        (1 / 2 : ℝ) * M i j * ((if a = j then 1 else 0) * (if b = i then 1 else 0)) =
        (1 / 2 : ℝ) * M b a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro j _ hja; simp [Ne.symm hja]
        · intro h; exact False.elim (h (Finset.mem_univ a))
      · intro i _ hib
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [Ne.symm hib]
      · intro h; exact False.elim (h (Finset.mem_univ b))
    have hsym : M b a = M a b := congrFun (congrFun hM a) b
    rw [hs1, hs2, hsym]
    ring
  rw [hM_eq]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ ?_
  rw [hE i j]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ (Submodule.subset_span ⟨e i + e j, rfl⟩)
      (Submodule.subset_span ⟨e i, rfl⟩))
    (Submodule.subset_span ⟨e j, rfl⟩)

/-- **Lemma 3**: for every binary form `p ∈ F(2, 2d₁)` and every symmetric
matrix `M ∈ S^{d₂ + 1}`, the `(d₂ + 1)`-st iterated matrix transvectant of `G[p] \tot M` vanishes:
`𝒯^{d₂ + 1}(G[p] \tot M) = 0`. -/
theorem iterMatrixTransvectant_canonicalGram_symTensorProd {d₁ d₂ : ℕ}
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous (2 * d₁))
    {M : Matrix (HomIndex 2 d₂) (HomIndex 2 d₂) ℝ} (hM : M.IsSymm) :
    iterMatrixTransvectant (d₁ + d₂) (d₂ + 1)
      (symTensorProd (canonicalGramUnscaled 2 d₁ p) M) = 0 := by
  -- First fix `M = vecMulVec v v` and induct on `p ∈ span { (x₁ + t x₂)^{2d₁} }`:
  have h_for_rankOne (v : HomIndex 2 d₂ → ℝ) :
      iterMatrixTransvectant (d₁ + d₂) (d₂ + 1)
        (symTensorProd (canonicalGramUnscaled 2 d₁ p) (vecMulVec v v)) = 0 := by
    refine Submodule.span_induction ?_
      (by
        have h0 : symTensorProd (canonicalGramUnscaled 2 d₁ 0) (vecMulVec v v) = 0 := by
          ext; simp [symTensorProd_apply]
        rw [h0, map_zero])
      (fun p₁ p₂ _ _ h₁ h₂ ↦ by
        rw [canonicalGramUnscaled_add, symTensorProd_add_left, map_add, h₁, h₂, add_zero])
      (fun c p₁ _ h₁ ↦ by
        rw [canonicalGramUnscaled_smul, symTensorProd_smul_left, map_smul, h₁, smul_zero])
      (binaryForm_mem_span_linearForm_pow hp)
    rintro _ ⟨t, rfl⟩
    exact iterMatrixTransvectant_rankOne_linearForm_symTensorProd 1 t d₁ d₂ v
  -- Now induct on `M ∈ span { vecMulVec v v }`:
  refine Submodule.span_induction ?_
    (by
      have h0 : symTensorProd (canonicalGramUnscaled 2 d₁ p)
          (0 : Matrix (HomIndex 2 d₂) (HomIndex 2 d₂) ℝ) = 0 := by
        ext; simp [symTensorProd_apply]
      rw [h0, map_zero])
    (fun M₁ M₂ _ _ h₁ h₂ ↦ by
      rw [symTensorProd_add_right, map_add, h₁, h₂, add_zero])
    (fun c M₁ _ h₁ ↦ by
      rw [symTensorProd_smul_right, map_smul, h₁, smul_zero])
    (isSymm_mem_span_vecMulVec hM)
  rintro _ ⟨v, rfl⟩
  exact h_for_rankOne v

private lemma matrixTransvectant_canonicalGramUnscaled_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous (2 * d)) :
    matrixTransvectant d (canonicalGramUnscaled 2 d p) = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun p₁ p₂ _ _ h₁ h₂ ↦ by rw [canonicalGramUnscaled_add, map_add, h₁, h₂, add_zero])
    (fun c p₁ _ h₁ ↦ by rw [canonicalGramUnscaled_smul, map_smul, h₁, smul_zero])
    (binaryForm_mem_span_linearForm_pow hp)
  rintro _ ⟨t, rfl⟩
  have hscale_ne : ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero 2 (by omega))
      (pow_ne_zero 2 (by omega)))
  rw [← tensorOfBinaryMatrix_eq_zero_iff (d - 2)]
  have hsmul : ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) •
      tensorOfBinaryMatrix (d - 2)
        (matrixTransvectant d (canonicalGramUnscaled 2 d (binLinearForm 1 t ^ (2 * d)))) = 0 := by
    rw [← cayleyOmega_sq_tensorOfBinaryMatrix hd]
    let w : HomIndex 2 d → ℝ :=
      fun α ↦ (Finsupp.multinomial α.1 : ℝ) * monomialLift 2 d ![1, t] α
    have hlin_eq : binLinearForm 1 t = ∑ i : Fin 2, C (![1, t] i) * X i := by
      simp [binLinearForm, Fin.sum_univ_two]
    have hG : canonicalGramUnscaled 2 d (binLinearForm 1 t ^ (2 * d)) = vecMulVec w w := by
      rw [hlin_eq]
      exact canonicalGramUnscaled_linearForm_pow 2 d ![1, t]
    let f : MvPolynomial (Fin 2) ℝ := ∑ α : HomIndex 2 d, C (w α) * monomial α.1 1
    have hf : f = binLinearForm 1 t ^ d := by
      ext γ
      rw [hlin_eq, coeff_linearForm_pow]
      simp only [f, coeff_sum, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
      by_cases hγ : γ.degree = d
      · let γ' : HomIndex 2 d := ⟨γ, hγ⟩
        simp only [hγ, ↓reduceIte]
        rw [Finset.sum_eq_single γ']
        · simp [w, monomialLift_apply, γ']
        · intro α _ hα
          have hne : α.1 ≠ γ := fun h ↦ hα (Subtype.ext h)
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ γ'))
      · simp only [hγ, ↓reduceIte]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have hne : α.1 ≠ γ := fun h ↦ hγ (h ▸ α.2)
        simp [hne]
    have htensor : tensorOfBinaryMatrix d (vecMulVec w w) = f ⊗ₜ[ℝ] f := by
      simp only [tensorOfBinaryMatrix_def, vecMulVec_apply, f]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [← algebraMap_eq, ← Algebra.smul_def, real_tmul_smul,
        real_smul_tmul, real_smul_smul, mul_comm (w β) (w α)]
    rw [hG, htensor, hf]
    have hlem2 := cayleyOmega_pow_linearForm_pow_mul_tmul 1 t d 0
      (isHomogeneous_one (Fin 2) ℝ) (isHomogeneous_one (Fin 2) ℝ)
    simpa using hlem2
  exact (smul_eq_zero.mp hsmul).resolve_left hscale_ne

private def symBinarySubmodule (m : ℕ) :
    Submodule ℝ (Matrix (HomIndex 2 m) (HomIndex 2 m) ℝ) where
  carrier := {B | B.IsSymm}
  zero_mem' := transpose_zero
  add_mem' h₁ h₂ := by simp [Matrix.IsSymm, transpose_add, h₁.eq, h₂.eq]
  smul_mem' c _ h₁ := by simp [Matrix.IsSymm, transpose_smul, h₁.eq]

private noncomputable def symBinaryEquivUpper (m : ℕ) :
    symBinarySubmodule m ≃ₗ[ℝ] ({p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} → ℝ) where
  toFun B p := B.1 (binIndex m p.1.1) (binIndex m p.1.2)
  invFun f :=
    ⟨Matrix.of fun α β ↦
      let i := (binIndexEquiv m).symm α
      let j := (binIndexEquiv m).symm β
      if hij : i ≤ j then f ⟨⟨i, j⟩, hij⟩ else f ⟨⟨j, i⟩, le_of_not_ge hij⟩,
    by
      ext α β
      simp only [transpose_apply, Matrix.of_apply]
      set i := (binIndexEquiv m).symm α
      set j := (binIndexEquiv m).symm β
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · rw [le_antisymm hij hji]
        · simp [hij, hji]
      · have hji : j ≤ i := le_of_not_ge hij
        simp [hij, hji]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv B := by
    ext α β
    simp only [Matrix.of_apply]
    set i := (binIndexEquiv m).symm α
    set j := (binIndexEquiv m).symm β
    have hα : binIndex m i = α := (binIndexEquiv m).apply_symm_apply α
    have hβ : binIndex m j = β := (binIndexEquiv m).apply_symm_apply β
    split_ifs with hij
    · rw [hα, hβ]
    · rw [hα, hβ]
      exact congrFun (congrFun B.2 α) β
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp only [Matrix.of_apply]
    have hi : (binIndexEquiv m).symm (binIndex m i) = i := (binIndexEquiv m).symm_apply_apply i
    have hj : (binIndexEquiv m).symm (binIndex m j) = j := (binIndexEquiv m).symm_apply_apply j
    simp [hi, hj, hij]

private lemma two_mul_card_upper_pairs (m : ℕ) :
    2 * Fintype.card {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} = (m + 1) * (m + 2) := by
  let e : (Σ j : Fin (m + 1), Fin (j.1 + 1)) ≃
      {p : Fin (m + 1) × Fin (m + 1) // p.1 ≤ p.2} :=
    { toFun := fun ⟨j, i⟩ ↦ ⟨⟨⟨i.1, by omega⟩, j⟩, Nat.le_of_lt_succ i.2⟩
      invFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨j, ⟨i.1, Nat.lt_succ_of_le hij⟩⟩
      left_inv := fun ⟨j, i⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by ext <;> rfl }
  rw [← Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k + 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

private lemma two_mul_finrank_symBinarySubmodule (m : ℕ) :
    2 * Module.finrank ℝ (symBinarySubmodule m) = (m + 1) * (m + 2) := by
  rw [(symBinaryEquivUpper m).finrank_eq, Module.finrank_pi]
  exact two_mul_card_upper_pairs m

private lemma matrixTransvectant_transpose {d : ℕ} (hd : 2 ≤ d)
    (M : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) :
    (matrixTransvectant d M)ᵀ = matrixTransvectant d Mᵀ := by
  ext α β
  simp only [transpose_apply, matrixTransvectant_def, hd, ↓reduceDIte, Matrix.of_apply]
  ring

private noncomputable def preimageRow {d : ℕ} (hd : 2 ≤ d)
    (B : Matrix (HomIndex 2 (d - 2)) (HomIndex 2 (d - 2)) ℝ) : ℕ → Fin (d + 1) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | a + 2, s =>
    if ha : a < d - 1 then
      if hs : s.1 < d - 1 then
        let i : Fin (d - 1) := ⟨a, ha⟩
        let j : Fin (d - 1) := ⟨s.1, hs⟩
        let scale : ℝ := ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ)
        (scale * B (binIndex (d - 2) ⟨a, by omega⟩) (binIndex (d - 2) ⟨s.1, by omega⟩) -
          transvectantDiag1 d i * transvectantDiag2 d j *
            preimageRow hd B a ⟨s.1 + 2, by omega⟩ +
          2 * transvectantDiag3 d i * transvectantDiag3 d j *
            preimageRow hd B (a + 1) ⟨s.1 + 1, by omega⟩) /
          (transvectantDiag2 d i * transvectantDiag1 d j)
      else 0
    else 0

private lemma binIndexEquiv_symm_binIndex (d : ℕ) (r : Fin (d + 1)) :
    (binIndexEquiv d).symm (binIndex d r) = r :=
  (binIndexEquiv d).symm_apply_apply r

private lemma exists_symm_preimage_matrixTransvectant {d : ℕ} (hd : 2 ≤ d)
    (B : Matrix (HomIndex 2 (d - 2)) (HomIndex 2 (d - 2)) ℝ) (hB : B.IsSymm) :
    ∃ A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ,
      A.IsSymm ∧ matrixTransvectant d A = B := by
  let M : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ :=
    Matrix.of fun α β ↦ preimageRow hd B ((binIndexEquiv d).symm α).1 ((binIndexEquiv d).symm β)
  have hM : matrixTransvectant d M = B := by
    ext α β
    simp only [matrixTransvectant_def, hd, ↓reduceDIte, Matrix.of_apply, M,
      binIndexEquiv_symm_binIndex]
    set i : Fin (d - 1) := ⟨((binIndexEquiv (d - 2)).symm α).1, by
      have hi := ((binIndexEquiv (d - 2)).symm α).2; omega⟩
    set j : Fin (d - 1) := ⟨((binIndexEquiv (d - 2)).symm β).1, by
      have hj := ((binIndexEquiv (d - 2)).symm β).2; omega⟩
    have hrow2 :
        preimageRow hd B (i.1 + 2) ⟨j.1, by omega⟩ =
          (((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) *
              B (binIndex (d - 2) ⟨i.1, by omega⟩) (binIndex (d - 2) ⟨j.1, by omega⟩) -
            transvectantDiag1 d i * transvectantDiag2 d j *
              preimageRow hd B i.1 ⟨j.1 + 2, by omega⟩ +
            2 * transvectantDiag3 d i * transvectantDiag3 d j *
              preimageRow hd B (i.1 + 1) ⟨j.1 + 1, by omega⟩) /
            (transvectantDiag2 d i * transvectantDiag1 d j) := by
      simp only [preimageRow, i.2, j.2, ↓reduceDIte]
    have hα_eq : binIndex (d - 2) ⟨i.1, by omega⟩ = α := by
      have hi_fin : (⟨i.1, by omega⟩ : Fin (d - 2 + 1)) = (binIndexEquiv (d - 2)).symm α :=
        Fin.ext rfl
      rw [hi_fin]
      exact (binIndexEquiv (d - 2)).apply_symm_apply α
    have hβ_eq : binIndex (d - 2) ⟨j.1, by omega⟩ = β := by
      have hj_fin : (⟨j.1, by omega⟩ : Fin (d - 2 + 1)) = (binIndexEquiv (d - 2)).symm β :=
        Fin.ext rfl
      rw [hj_fin]
      exact (binIndexEquiv (d - 2)).apply_symm_apply β
    rw [hrow2, hα_eq, hβ_eq]
    have hd2_ne : transvectantDiag2 d i ≠ 0 := by
      rw [transvectantDiag2_def]
      positivity
    have hd1_ne : transvectantDiag1 d j ≠ 0 := by
      rw [transvectantDiag1_def]
      have hpos : 0 < (d - j.1) * (d - j.1 - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast hpos.ne'
    have hscale_ne : ((d ^ 2 * (d - 1) ^ 2 : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero 2 (by omega))
        (pow_ne_zero 2 (by omega)))
    field_simp
    ring
  refine ⟨(1 / 2 : ℝ) • (M + Mᵀ), ?_, ?_⟩
  · ext α β
    simp only [transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  · rw [map_smul, map_add, ← matrixTransvectant_transpose hd, hM, hB.eq, ← two_smul ℝ B, smul_smul]
    norm_num

/-- **Proposition 2 (`output.tex:167-172`)**: for `d ≥ 2`, the kernel of `𝒯_d` on symmetric
matrices `A ∈ S^{d + 1}` consists precisely of the canonical Gram matrices `G[p]` for
`p ∈ F(2, 2d)`. -/
theorem ker_matrixTransvectant_eq_range_canonicalGramUnscaled {d : ℕ} (hd : 2 ≤ d)
    (A : Matrix (HomIndex 2 d) (HomIndex 2 d) ℝ) (hA : A.IsSymm) :
    matrixTransvectant d A = 0 ↔
      ∃ p : MvPolynomial (Fin 2) ℝ, p.IsHomogeneous (2 * d) ∧
        canonicalGramUnscaled 2 d p = A := by
  constructor
  · intro hker
    let Gmap : homogeneousSubmodule (Fin 2) ℝ (2 * d) →ₗ[ℝ] symBinarySubmodule d :=
      { toFun := fun p ↦ ⟨canonicalGramUnscaled 2 d p.1, canonicalGramUnscaled_isSymm 2 d p.1⟩
        map_add' := fun p q ↦ Subtype.ext (canonicalGramUnscaled_add 2 d p.1 q.1)
        map_smul' := fun c p ↦ Subtype.ext (canonicalGramUnscaled_smul 2 d c p.1) }
    let Tsym : symBinarySubmodule d →ₗ[ℝ] symBinarySubmodule (d - 2) :=
      { toFun := fun B ↦ ⟨matrixTransvectant d B.1, matrixTransvectant_isSymm B.2⟩
        map_add' := fun B₁ B₂ ↦ Subtype.ext (map_add _ B₁.1 B₂.1)
        map_smul' := fun c B ↦ Subtype.ext (map_smul _ c B.1) }
    have hle : LinearMap.range Gmap ≤ LinearMap.ker Tsym := by
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      rw [LinearMap.mem_ker]
      exact Subtype.ext (matrixTransvectant_canonicalGramUnscaled_eq_zero hd hp)
    have hG_inj : Function.Injective Gmap := by
      intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
      have hmat : canonicalGramUnscaled 2 d p₁ = canonicalGramUnscaled 2 d p₂ :=
        congrArg Subtype.val h
      have hp_eq : p₁ = p₂ := by
        rw [← homGramPoly_canonicalGramUnscaled hp₁, ← homGramPoly_canonicalGramUnscaled hp₂, hmat]
      exact Subtype.ext hp_eq
    have hfinrank_G : Module.finrank ℝ (LinearMap.range Gmap) = 2 * d + 1 := by
      rw [LinearMap.finrank_range_of_inj hG_inj]
      have hmc : Nat.multichoose 2 (2 * d) = 2 * d + 1 := by
        rw [Nat.multichoose_eq]
        have hsub : 2 + 2 * d - 1 = 2 * d + 1 := by omega
        rw [hsub, Nat.choose_succ_self_right]
      have h1' := TauCeti.finrank_homogeneousSubmodule_eq_multichoose (Fin 2) ℝ (2 * d)
      rw [Fintype.card_fin, hmc] at h1'
      exact h1'
    have hfinrank_sym_d := two_mul_finrank_symBinarySubmodule d
    have hfinrank_sym_d2 := two_mul_finrank_symBinarySubmodule (d - 2)
    have hd2_eq : d - 2 + 1 = d - 1 := by omega
    have hd2_eq2 : d - 2 + 2 = d := by omega
    rw [hd2_eq, hd2_eq2] at hfinrank_sym_d2
    have hdiff : Module.finrank ℝ (symBinarySubmodule d) -
        Module.finrank ℝ (symBinarySubmodule (d - 2)) = 2 * d + 1 := by
      have hprod : (d + 1) * (d + 2) = (d - 1) * d + 2 * (2 * d + 1) := by
        cases d with
        | zero => omega
        | succ d =>
          cases d with
          | zero => omega
          | succ d => simp; ring
      omega
    have hle_sym : Module.finrank ℝ (symBinarySubmodule (d - 2)) ≤
        Module.finrank ℝ (symBinarySubmodule d) := by
      nlinarith
    have htop : LinearMap.range Tsym = ⊤ := by
      rw [Submodule.eq_top_iff']
      rintro ⟨B, hB⟩
      obtain ⟨M, hM_symm, hM_eq⟩ := exists_symm_preimage_matrixTransvectant hd B hB
      exact ⟨⟨M, hM_symm⟩, Subtype.ext hM_eq⟩
    have hrk : Module.finrank ℝ (LinearMap.range Tsym) + Module.finrank ℝ (LinearMap.ker Tsym) =
        Module.finrank ℝ (symBinarySubmodule d) :=
      LinearMap.finrank_range_add_finrank_ker Tsym
    have hrange_eq : Module.finrank ℝ (LinearMap.range Tsym) =
        Module.finrank ℝ (symBinarySubmodule (d - 2)) := by
      rw [htop, finrank_top]
    have hker_le : Module.finrank ℝ (LinearMap.ker Tsym) ≤
        Module.finrank ℝ (LinearMap.range Gmap) := by
      omega
    have heq_sub : LinearMap.range Gmap = LinearMap.ker Tsym :=
      Submodule.eq_of_le_of_finrank_le hle hker_le
    have hmem_ker : (⟨A, hA⟩ : symBinarySubmodule d) ∈ LinearMap.ker Tsym := by
      rw [LinearMap.mem_ker]
      exact Subtype.ext hker
    rw [← heq_sub] at hmem_ker
    obtain ⟨⟨p, hp⟩, hp_eq⟩ := hmem_ker
    exact ⟨p, hp, congrArg Subtype.val hp_eq⟩
  · rintro ⟨p, hp, rfl⟩
    exact matrixTransvectant_canonicalGramUnscaled_eq_zero hd hp

end KernelAndLemma3

end Papers.arxiv_2407_20200
