module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Existence of Solutions to Systems of General Quadratic Functional Equations in
   $\mathbb{C}^n$", arXiv:2404.11102, https://arxiv.org/abs/2404.11102. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11102.BorelPeriodic
public import Papers.arxiv_2404_11102.QuadraticAlgebra

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Systems of General Quadratic Difference Equations in $\mathbb{C}^n$

This module formalizes under standard Lean axioms the universal structural necessity,
two-branch classification, converse sufficiency, and homogeneous specialization for systems of
general quadratic difference equations
$$\mathcal{A}(f_1(z), f_2(z + c)) = 0, \qquad \mathcal{A}(f_2(z), f_1(z + c)) = 0$$
on $\mathbb{C}^n$ (`Fin n → ℂ`):

* Universal structural necessity (`eq_and_shiftT1_eq_shiftT2_of_difference_system`) proving that any
  pair of finite-order transcendental entire solutions forces $a = b$ and $T_1 = T_2$ (hence
  $(a - b)^2 + 4\alpha^2 \neq 0$) without assuming $(a - b)^2 + 4\alpha^2 \neq 0$ a priori,
  together with `not_exists_difference_system_of_symEigenDiscr_eq_zero`.
* Full two-branch classification (`theorem_3_1Signed`, `theorem_3_1`), converse sufficiency
  (`difference_system_of_branch_oneSigned`, `difference_system_of_branch_twoSigned`,
  `difference_system_of_branch_one`, `difference_system_of_branch_two`), and the $\mathbb{C}^2$
  univariate factorization specialization (`theorem_3_1_dim2`).
* Homogeneous specialization (`corollary_3_1Signed`, `corollary_3_1`, and converse theorems) for
  $a f_1(z)^2 + 2\alpha f_1(z) f_2(z + c) + b f_2(z + c)^2 = 1$ and its symmetric swap.

Counterexamples to the four-term ansatz in Equation (3.1) and the audit/companion of Example 3.1
are formalized in `Papers.«arxiv-2404.11102».DifferenceExamples`.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `eq_and_shiftT1_eq_shiftT2_of_difference_system`,
  `not_exists_difference_system_of_symEigenDiscr_eq_zero`
* `theorem_3_1Signed`, `theorem_3_1`, `theorem_3_1_dim2`
* `difference_system_of_branch_oneSigned`, `difference_system_of_branch_twoSigned`,
  `difference_system_of_branch_one`, `difference_system_of_branch_two`
* `corollary_3_1Signed`, `corollary_3_1`,
  `hom_difference_system_of_branch_oneSigned`, `hom_difference_system_of_branch_twoSigned`,
  `hom_difference_system_of_branch_one`, `hom_difference_system_of_branch_two`

## Source correspondence

In `arXiv:2404.11102`, Subsection 3.1 (lines 529--840):
* Theorem 3.1 (`\label{th-2.1}`, lines 531--783):
  `eq_and_shiftT1_eq_shiftT2_of_difference_system`, `theorem_3_1Signed`, `theorem_3_1`,
  `theorem_3_1_dim2`, and the converse sufficiency theorems.
* Corollary 3.1 (`\label{cor-2.1}`, lines 811--839): `corollary_3_1Signed`, `corollary_3_1`, and
  the homogeneous converse sufficiency theorems.
-/

public section

open Complex

namespace Papers.arxiv_2404_11102

/-! ### Private Algebraic and Shift-Polynomial Helpers -/

private lemma mvPoly_shift_def {n : ℕ} (c : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ)
    (z : Fin n → ℂ) :
    MvPolynomial.eval z
        (MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X j + MvPolynomial.C (c j)) P) =
      MvPolynomial.eval (z + c) P := by
  have hcomp : (MvPolynomial.aeval z).comp
      (MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X j + MvPolynomial.C (c j))) =
      MvPolynomial.aeval (fun j : Fin n ↦ z j + c j) := by
    apply MvPolynomial.algHom_ext; intro j; simp
  exact AlgHom.congr_fun hcomp P

private lemma not_const_of_C_mul_not_const {n : ℕ} {u : ℂ} {P : MvPolynomial (Fin n) ℂ}
    (hu : u ≠ 0) (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    ¬ ∃ w : ℂ, MvPolynomial.C u * P = MvPolynomial.C w := by
  rintro ⟨w, hw⟩; refine hP ⟨u⁻¹ * w, ?_⟩
  calc P = MvPolynomial.C u⁻¹ * (MvPolynomial.C u * P) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul]
    _ = MvPolynomial.C (u⁻¹ * w) := by rw [hw, ← map_mul]

private lemma linearPoly_eval {n : ℕ} (a : Fin n → ℂ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (∑ r : Fin n, MvPolynomial.C (a r) * MvPolynomial.X r) =
      linearForm a z := by simp [linearForm_def]

private lemma eq_zero_of_C_mul_exp_add_const {n : ℕ} {P : MvPolynomial (Fin n) ℂ} {c₁ c₂ : ℂ}
    (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ, c₁ * Complex.exp (MvPolynomial.eval z P) + c₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  let s : Finset (Fin 2) := {0, 1}
  let Ps : Fin 2 → MvPolynomial (Fin n) ℂ := ![MvPolynomial.C c₁, MvPolynomial.C c₂]
  let Qs : Fin 2 → MvPolynomial (Fin n) ℂ := ![P, 0]
  have hQs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
    intro i _ j _ hij ⟨w, hw⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hP ⟨w, by simpa [Qs] using hw⟩
    · refine hP ⟨-w, ?_⟩
      have h0 : (0 : MvPolynomial (Fin n) ℂ) - P = MvPolynomial.C w := by simpa [Qs] using hw
      have h1 : P = -MvPolynomial.C w := by linear_combination -h0
      rwa [← map_neg] at h1
    · exact hij rfl
  have hsum (z : Fin n → ℂ) :
      ∑ i ∈ s, MvPolynomial.eval z (Ps i) * Complex.exp (MvPolynomial.eval z (Qs i)) = 0 := by
    rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]; simpa [Ps, Qs] using heq z
  have hall := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero s Ps Qs hQs hsum
  exact ⟨by simpa [Ps] using congr_arg (MvPolynomial.eval 0) (hall 0 (by simp [s])),
    by simpa [Ps] using congr_arg (MvPolynomial.eval 0) (hall 1 (by simp [s]))⟩

private lemma exists_shift_pair_same_sign {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {h₁ h₂ : MvPolynomial (Fin n) ℂ} {ξ₁ ξ₂ : ℂ}
    (h12 : ∀ z : Fin n → ℂ, MvPolynomial.eval z h₂ - MvPolynomial.eval (z + c) h₁ = ξ₁)
    (h21 : ∀ z : Fin n → ℂ, MvPolynomial.eval z h₁ - MvPolynomial.eval (z + c) h₂ = ξ₂) :
    ∃ (a : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧ linearForm a c = -(ξ₁ + ξ₂) / 2 ∧
      (∀ z, MvPolynomial.eval z h₁ = linearForm a z + MvPolynomial.eval z Ψ + b₁) ∧
      (∀ z, MvPolynomial.eval z h₂ = linearForm a z + MvPolynomial.eval z Ψ + b₂) ∧
      b₂ - b₁ - linearForm a c = ξ₁ ∧ b₁ - b₂ - linearForm a c = ξ₂ := by
  have hdiff (z : Fin n → ℂ) :
      MvPolynomial.eval (z + (2 : ℂ) • c) h₁ - MvPolynomial.eval z h₁ = -(ξ₁ + ξ₂) := by
    have hA := h12 (z + c); have hB := h21 z
    have hvec : z + c + c = z + (2 : ℂ) • c := by ext j; simp; ring
    rw [hvec] at hA; linear_combination -(hA + hB)
  obtain ⟨a, Ψ, hac, hper, hh₁⟩ :=
    exists_linear_add_periodic_of_eval_shift_two_sub_eq_const hc hdiff
  have hh₁_e (z : Fin n → ℂ) :
      MvPolynomial.eval z h₁ = linearForm a z + MvPolynomial.eval z Ψ := by
    rw [hh₁, map_add, linearPoly_eval]
  have hh₂_e (z : Fin n → ℂ) :
      MvPolynomial.eval z h₂ = linearForm a z + MvPolynomial.eval z Ψ + (ξ₁ + linearForm a c) := by
    have hz := h12 z; rw [hh₁_e (z + c), linearForm_add, hper z] at hz; linear_combination hz
  exact ⟨a, Ψ, 0, ξ₁ + linearForm a c, hper, hac, fun z ↦ by rw [hh₁_e, add_zero], hh₂_e,
    by ring, by linear_combination -2 * hac⟩

private lemma exists_shift_pair_opp_sign {n : ℕ} {c : Fin n → ℂ} (hc : c ≠ 0)
    {h₁ h₂ : MvPolynomial (Fin n) ℂ} {ξ₁ ξ₂ : ℂ}
    (h12 : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) h₁ + MvPolynomial.eval z h₂ = ξ₁)
    (h21 : ∀ z : Fin n → ℂ, MvPolynomial.eval (z + c) h₂ + MvPolynomial.eval z h₁ = ξ₂) :
    ∃ (a : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧ linearForm a c = (ξ₁ - ξ₂) / 2 ∧
      (∀ z, MvPolynomial.eval z h₁ = linearForm a z + MvPolynomial.eval z Ψ + b₁) ∧
      (∀ z, MvPolynomial.eval z h₂ = -(linearForm a z + MvPolynomial.eval z Ψ + b₂)) ∧
      linearForm a c + b₁ - b₂ = ξ₁ ∧ -linearForm a c + b₁ - b₂ = ξ₂ := by
  have hdiff (z : Fin n → ℂ) :
      MvPolynomial.eval (z + (2 : ℂ) • c) h₁ - MvPolynomial.eval z h₁ = ξ₁ - ξ₂ := by
    have hA := h12 (z + c); have hB := h21 z
    have hvec : z + c + c = z + (2 : ℂ) • c := by ext j; simp; ring
    rw [hvec] at hA; linear_combination hA - hB
  obtain ⟨a, Ψ, hac, hper, hh₁⟩ :=
    exists_linear_add_periodic_of_eval_shift_two_sub_eq_const hc hdiff
  have hh₁_e (z : Fin n → ℂ) :
      MvPolynomial.eval z h₁ = linearForm a z + MvPolynomial.eval z Ψ := by
    rw [hh₁, map_add, linearPoly_eval]
  have hh₂_e (z : Fin n → ℂ) :
      MvPolynomial.eval z h₂ =
        -(linearForm a z + MvPolynomial.eval z Ψ + (linearForm a c - ξ₁)) := by
    have hz := h12 z; rw [hh₁_e (z + c), linearForm_add, hper z] at hz; linear_combination hz
  exact ⟨a, Ψ, 0, linearForm a c - ξ₁, hper, hac, fun z ↦ by rw [hh₁_e, add_zero], hh₂_e,
    by ring, by linear_combination -2 * hac⟩

/-! ### Section 1: Universal Structural Necessity ($a = b$ and $T_1 = T_2$) -/

private lemma root_compat_dichotomy {n : ℕ} {c : Fin n → ℂ}
    {r₁ r₂ s δ : ℂ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hr₁₂ : r₁ ≠ r₂) (hs : s ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) ℂ} (hP₂_nc : ¬ ∃ w : ℂ, P₂ = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      s / (r₂ - r₁) * (Complex.exp (MvPolynomial.eval (z + c) P₁) -
        Complex.exp (-MvPolynomial.eval (z + c) P₁)) =
      s / (r₂ - r₁) * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + δ) :
    (∀ z, (1 / r₁) * Complex.exp (MvPolynomial.eval z P₂ - MvPolynomial.eval (z + c) P₁) = 1) ∨
    (∀ z, (-1 / r₁) * Complex.exp (MvPolynomial.eval (z + c) P₁ + MvPolynomial.eval z P₂) = 1) := by
  let P₁c : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X j + MvPolynomial.C (c j)) P₁
  have hP₁c (z : Fin n → ℂ) : MvPolynomial.eval z P₁c = MvPolynomial.eval (z + c) P₁ :=
    mvPoly_shift_def c P₁ z
  let H : MvPolynomial (Fin n) ℂ := MvPolynomial.C (-I) * P₂
  have hH_nc : ¬ ∃ w : ℂ, H = MvPolynomial.C w :=
    not_const_of_C_mul_not_const (neg_ne_zero.mpr I_ne_zero) hP₂_nc
  have hIH (z : Fin n → ℂ) : I * MvPolynomial.eval z H = MvPolynomial.eval z P₂ := by
    simp only [H, map_mul, MvPolynomial.eval_C]
    calc I * (-I * MvPolynomial.eval z P₂) = -(I ^ 2) * MvPolynomial.eval z P₂ := by ring
      _ = MvPolynomial.eval z P₂ := by rw [I_sq]; ring
  have hr₂₁ : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂.symm
  have hP₁_ne : MvPolynomial.C (1 / r₁ : ℂ) ≠ (0 : MvPolynomial (Fin n) ℂ) := fun h0 ↦
    hr₁ (by simpa using congr_arg (MvPolynomial.eval 0) h0)
  have hP₂_ne : MvPolynomial.C (-1 / r₁ : ℂ) ≠ (0 : MvPolynomial (Fin n) ℂ) := fun h0 ↦
    hr₁ (by simpa using congr_arg (MvPolynomial.eval 0) h0)
  have hc₃_ne : -r₂ / r₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr hr₂) hr₁
  have hsum (z : Fin n → ℂ) :
      MvPolynomial.eval z (MvPolynomial.C (1 / r₁)) * Complex.exp (MvPolynomial.eval z (P₂ - P₁c)) +
      MvPolynomial.eval z (MvPolynomial.C (-1 / r₁)) *
        Complex.exp (MvPolynomial.eval z (P₁c + P₂)) -
      ((-r₂ / r₁) * Complex.exp (I * MvPolynomial.eval z H) +
        (-(r₂ - r₁) * δ / (s * r₁))) * Complex.exp (I * MvPolynomial.eval z H) = 1 := by
    rw [MvPolynomial.eval_C, MvPolynomial.eval_C, map_sub, map_add, hP₁c z, hIH z]
    have hmul := congr_arg ((-(r₂ - r₁) / (s * r₁) * Complex.exp (MvPolynomial.eval z P₂)) * ·)
      (heq z)
    have he₁ : Complex.exp (MvPolynomial.eval z P₂ - MvPolynomial.eval (z + c) P₁) =
        Complex.exp (MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval (z + c) P₁) := by
      rw [sub_eq_add_neg, Complex.exp_add]
    have he₂ : Complex.exp (MvPolynomial.eval (z + c) P₁ + MvPolynomial.eval z P₂) =
        Complex.exp (MvPolynomial.eval (z + c) P₁) * Complex.exp (MvPolynomial.eval z P₂) :=
      Complex.exp_add _ _
    have he₃ :
        Complex.exp (MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [he₁, he₂]
    have hclean :
        1 / r₁ * (Complex.exp (MvPolynomial.eval z P₂) *
            Complex.exp (-MvPolynomial.eval (z + c) P₁)) +
        -1 / r₁ * (Complex.exp (MvPolynomial.eval (z + c) P₁) *
            Complex.exp (MvPolynomial.eval z P₂)) -
        (-r₂ / r₁ * Complex.exp (MvPolynomial.eval z P₂) +
          -(r₂ - r₁) * δ / (s * r₁)) * Complex.exp (MvPolynomial.eval z P₂) - 1 =
        (-(r₂ - r₁) / (s * r₁) * Complex.exp (MvPolynomial.eval z P₂) *
          (s / (r₂ - r₁) * (Complex.exp (MvPolynomial.eval (z + c) P₁) -
            Complex.exp (-MvPolynomial.eval (z + c) P₁))) -
        -(r₂ - r₁) / (s * r₁) * Complex.exp (MvPolynomial.eval z P₂) *
          (s / (r₂ - r₁) * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
            r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + δ)) +
        (Complex.exp (MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₂) - 1) := by
      field_simp [hr₁, hr₂₁, hs]; ring
    linear_combination hclean + hmul + he₃
  rcases unit_sum_exp_mvPolynomial_dichotomy hP₁_ne hP₂_ne hc₃_ne hH_nc hsum with
    ⟨h1, _⟩ | ⟨h2, _⟩
  · exact Or.inl fun z ↦ by simpa [hP₁c z] using h1 z
  · exact Or.inr fun z ↦ by simpa [hP₁c z] using h2 z

private lemma root_compat_conclude {n : ℕ} {c : Fin n → ℂ}
    {r₁ r₂ s δ : ℂ} (hr₁ : r₁ ≠ 0) (hr₁₂ : r₁ ≠ r₂) (hs : s ≠ 0)
    {P₁ P₂ : MvPolynomial (Fin n) ℂ} (hP₂_nc : ¬ ∃ w : ℂ, P₂ = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      s / (r₂ - r₁) * (Complex.exp (MvPolynomial.eval (z + c) P₁) -
        Complex.exp (-MvPolynomial.eval (z + c) P₁)) =
      s / (r₂ - r₁) * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + δ)
    (hbranch :
      (∀ z, (1 / r₁) * Complex.exp (MvPolynomial.eval z P₂ - MvPolynomial.eval (z + c) P₁) = 1) ∨
      (∀ z, (-1 / r₁) * Complex.exp (MvPolynomial.eval (z + c) P₁ + MvPolynomial.eval z P₂) = 1)) :
    r₁ * r₂ = 1 ∧ δ = 0 := by
  have hr₂₁ : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂.symm
  have hlin (z : Fin n → ℂ) :
      (1 / r₁ - r₂) * Complex.exp (MvPolynomial.eval z P₂) + (-(r₂ - r₁) / s * δ) = 0 := by
    have hz := heq z
    have hpair :
        Complex.exp (MvPolynomial.eval (z + c) P₁) - Complex.exp (-MvPolynomial.eval (z + c) P₁) =
          (1 / r₁) * Complex.exp (MvPolynomial.eval z P₂) -
            r₁ * Complex.exp (-MvPolynomial.eval z P₂) := by
      rcases hbranch with h1 | h2
      · have h1z := h1 z
        rw [Complex.exp_sub] at h1z
        have he := Complex.exp_ne_zero (MvPolynomial.eval (z + c) P₁)
        have he2 := Complex.exp_ne_zero (MvPolynomial.eval z P₂)
        have hp : Complex.exp (MvPolynomial.eval (z + c) P₁) =
            (1 / r₁) * Complex.exp (MvPolynomial.eval z P₂) := by
          field_simp [hr₁, he] at h1z ⊢; linear_combination -h1z
        rw [Complex.exp_neg, Complex.exp_neg, hp]; field_simp [hr₁, he2]
      · have h2z := h2 z
        rw [Complex.exp_add] at h2z
        have he2 := Complex.exp_ne_zero (MvPolynomial.eval z P₂)
        have hp : Complex.exp (MvPolynomial.eval (z + c) P₁) =
            -r₁ * Complex.exp (-MvPolynomial.eval z P₂) := by
          rw [Complex.exp_neg]; field_simp [hr₁, he2] at h2z ⊢; linear_combination -h2z
        rw [Complex.exp_neg, hp, Complex.exp_neg]; field_simp [hr₁, he2]; ring
    rw [hpair] at hz
    have hmul := congr_arg ((r₂ - r₁) / s * ·) hz
    field_simp [hr₁, hr₂₁, hs] at hmul ⊢
    linear_combination hmul
  obtain ⟨hc₁, hc₂⟩ := eq_zero_of_C_mul_exp_add_const hP₂_nc hlin
  refine ⟨by field_simp [hr₁] at hc₁; linear_combination -hc₁, ?_⟩
  exact (mul_eq_zero.mp hc₂).resolve_left (div_ne_zero (neg_ne_zero.mpr hr₂₁) hs)

/-- **Universal Structural Necessity for Quadratic Difference Systems**: under the exact hypotheses
`c ≠ 0`, `ab ≠ 0`, `Δ ≠ 0`, `α^2 ≠ 0`, `α^2 ≠ ab` — without assuming `(a - b)^2 + 4 α^2 ≠ 0` —
the existence of any pair `(f₁, f₂)` of finite-order transcendental entire solutions to the
symmetric quadratic difference system forces `a = b` and `shiftT1 a α b β γ = shiftT2 a α b β γ`. -/
theorem eq_and_shiftT1_eq_shiftT2_of_difference_system {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    (_hc : c ≠ 0) {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (_hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) :
    a = b ∧ shiftT1 a α b β γ = shiftT2 a α b β γ := by
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  obtain ⟨r₁, r₂, s, hr₁, hr₂, hr₁₂, _, hrprod, hs, _, hfac⟩ :=
    exists_distinct_roots_quadPoly hab hΔ hαab
  have hr₂₁ : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂.symm
  let T₁ := shiftT1 a α b β γ; let T₂ := shiftT2 a α b β γ
  have mkRoot (f g : (Fin n → ℂ) → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
      (hfo : IsFiniteSCVOrder f) (hgo : IsFiniteSCVOrder g)
      (hq : ∀ z, quadPoly a α b β γ C (f z) (g z) = 0) :
      ∃ P : MvPolynomial (Fin n) ℂ,
        (∀ z, f z = s / (r₂ - r₁) * (Complex.exp (MvPolynomial.eval z P) -
          Complex.exp (-MvPolynomial.eval z P)) + T₁) ∧
        (∀ z, g z = s / (r₂ - r₁) * (r₂ * Complex.exp (MvPolynomial.eval z P) -
          r₁ * Complex.exp (-MvPolynomial.eval z P)) + T₂) := by
    have hud : Differentiable ℂ (fun z ↦ g z - T₂ - r₁ * (f z - T₁)) :=
      (hg.sub (differentiable_const T₂)).sub ((hf.sub (differentiable_const T₁)).const_mul r₁)
    have huo : IsFiniteSCVOrder (fun z ↦ g z - T₂ - r₁ * (f z - T₁)) :=
      (hgo.sub hg (differentiable_const T₂) (isFiniteSCVOrder_const T₂)).sub
        (hg.sub (differentiable_const T₂)) ((hf.sub (differentiable_const T₁)).const_mul r₁)
        ((hfo.sub hf (differentiable_const T₁) (isFiniteSCVOrder_const T₁)).const_mul
          (hf.sub (differentiable_const T₁)) r₁)
    obtain ⟨P, hPa, hPb⟩ := exists_mvPolynomial_of_mul_eq_const hud huo (pow_ne_zero 2 hs) rfl
      (fun z ↦ (hfac (f z) (g z)).mp (hq z))
    refine ⟨P, fun z ↦ ?_, fun z ↦ ?_⟩
    · have hd : (r₂ - r₁) * (f z - T₁) =
          s * (Complex.exp (MvPolynomial.eval z P) - Complex.exp (-MvPolynomial.eval z P)) := by
        linear_combination hPa z - hPb z
      field_simp [hr₂₁]; linear_combination hd
    · have hl : (r₂ - r₁) * (g z - T₂) =
          s * (r₂ * Complex.exp (MvPolynomial.eval z P) -
            r₁ * Complex.exp (-MvPolynomial.eval z P)) := by
        linear_combination r₂ * hPa z - r₁ * hPb z
      field_simp [hr₂₁]; linear_combination hl
  have hd₁c := hf₁.1.1.comp (differentiable_id.add (differentiable_const c))
  have hd₂c := hf₂.1.1.comp (differentiable_id.add (differentiable_const c))
  obtain ⟨P₁, hf₁_eq, _⟩ :=
    mkRoot f₁ (fun z ↦ f₂ (z + c)) hf₁.1.1 hd₂c hf₁.2 (hf₂.2.shift hf₂.1.1 c) heq₁
  obtain ⟨P₂, hf₂_eq, hf₁c_eq⟩ :=
    mkRoot f₂ (fun z ↦ f₁ (z + c)) hf₂.1.1 hd₁c hf₂.2 (hf₁.2.shift hf₁.1.1 c) heq₂
  have hP₂_nc : ¬ ∃ w : ℂ, P₂ = MvPolynomial.C w := by
    rintro ⟨w, rfl⟩
    exact hf₂.1.2 ⟨MvPolynomial.C (s / (r₂ - r₁) * (Complex.exp w - Complex.exp (-w)) + T₁),
      fun z ↦ by simpa using hf₂_eq z⟩
  have hcompat₁ (z : Fin n → ℂ) :
      s / (r₂ - r₁) * (Complex.exp (MvPolynomial.eval (z + c) P₁) -
        Complex.exp (-MvPolynomial.eval (z + c) P₁)) =
      s / (r₂ - r₁) * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + (T₂ - T₁) := by
    linear_combination -(hf₁_eq (z + c)) + hf₁c_eq z
  have hprod_delta := root_compat_conclude hr₁ hr₁₂ hs hP₂_nc hcompat₁
    (root_compat_dichotomy hr₁ hr₂ hr₁₂ hs hP₂_nc hcompat₁)
  exact ⟨(div_eq_one_iff_eq hb).mp (hrprod.symm.trans hprod_delta.1),
    (sub_eq_zero.mp hprod_delta.2).symm⟩

/-- Whenever `(a - b)^2 + 4 α^2 = 0` under the standing hypotheses `c ≠ 0`, `ab ≠ 0`, `Δ ≠ 0`,
`α^2 ≠ 0`, `α^2 ≠ ab`, no pair of finite-order transcendental entire solutions exists for the
quadratic difference system. -/
theorem not_exists_difference_system_of_symEigenDiscr_eq_zero {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    (hc : c ≠ 0) {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b = 0) :
    ¬ ∃ f₁ f₂ : (Fin n → ℂ) → ℂ,
      IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) := by
  rintro ⟨f₁, f₂, hf₁, hf₂, heq₁, heq₂⟩
  have hab_eq :=
    (eq_and_shiftT1_eq_shiftT2_of_difference_system hc hab hΔ hα0 hαab hf₁ hf₂ heq₁ heq₂).1
  rw [symEigenDiscr_def, hab_eq, sub_self, zero_pow two_ne_zero, zero_add] at hsym
  exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hα0 hsym

/-! ### Section 2: Theorem 3.1 (Signed and Canonical Branches), Converse, and $\mathbb{C}^2$ Case -/

private lemma trig_compat_dichotomySigned {n : ℕ} {c : Fin n → ℂ} {ε a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {h₁ h₂ : MvPolynomial (Fin n) ℂ} (hh₂_nc : ¬ ∃ w : ℂ, h₂ = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      coeffD11Signed ε a α b β γ C * Complex.cos (MvPolynomial.eval (z + c) h₁) -
        coeffD12Signed ε a α b β γ C * Complex.sin (MvPolynomial.eval (z + c) h₁) +
        shiftT1 a α b β γ =
      coeffE11Signed ε a α b β γ C * Complex.cos (MvPolynomial.eval z h₂) +
        coeffE12Signed ε a α b β γ C * Complex.sin (MvPolynomial.eval z h₂) +
        shiftT2 a α b β γ) :
    ((∀ z, ratioR12Signed ε a α b β γ C *
        Complex.exp (I * (MvPolynomial.eval z h₂ - MvPolynomial.eval (z + c) h₁)) = 1) ∧
      ∃ ξ : ℂ, ∀ z, MvPolynomial.eval z h₂ - MvPolynomial.eval (z + c) h₁ = ξ) ∨
    ((∀ z, ratioR11Signed ε a α b β γ C *
        Complex.exp (I * (MvPolynomial.eval (z + c) h₁ + MvPolynomial.eval z h₂)) = 1) ∧
      ∃ ξ : ℂ, ∀ z, MvPolynomial.eval (z + c) h₁ + MvPolynomial.eval z h₂ = ξ) := by
  let h₁c : MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (fun j : Fin n ↦ MvPolynomial.X j + MvPolynomial.C (c j)) h₁
  have hh₁c (z : Fin n → ℂ) : MvPolynomial.eval z h₁c = MvPolynomial.eval (z + c) h₁ :=
    mvPoly_shift_def c h₁ z
  have hP₁_ne : MvPolynomial.C (ratioR11Signed ε a α b β γ C) ≠ (0 : MvPolynomial (Fin n) ℂ) :=
    fun h0 ↦ ratioR11Signed_ne_zero hab hΔ hα0 hαab hsym hε
      (by simpa using congr_arg (MvPolynomial.eval 0) h0)
  have hP₂_ne : MvPolynomial.C (ratioR12Signed ε a α b β γ C) ≠ (0 : MvPolynomial (Fin n) ℂ) :=
    fun h0 ↦ ratioR12Signed_ne_zero hab hΔ hα0 hαab hsym hε
      (by simpa using congr_arg (MvPolynomial.eval 0) h0)
  have hsum (z : Fin n → ℂ) :
      MvPolynomial.eval z (MvPolynomial.C (ratioR11Signed ε a α b β γ C)) *
        Complex.exp (MvPolynomial.eval z (MvPolynomial.C I * (h₁c + h₂))) +
      MvPolynomial.eval z (MvPolynomial.C (ratioR12Signed ε a α b β γ C)) *
        Complex.exp (MvPolynomial.eval z (MvPolynomial.C I * (h₂ - h₁c))) -
      (ratioR13Signed ε a α b β γ C * Complex.exp (I * MvPolynomial.eval z h₂) +
        ratioR14Signed ε a α b β γ C) * Complex.exp (I * MvPolynomial.eval z h₂) = 1 := by
    simpa [hh₁c z] using
      (trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
        (MvPolynomial.eval (z + c) h₁) (MvPolynomial.eval z h₂)).mp (heq z)
  have hmulI (x w : ℂ) (hx : I * x = w) : x = -I * w := by
    calc x = -(I ^ 2) * x := by rw [I_sq]; ring
      _ = -I * (I * x) := by ring
      _ = -I * w := by rw [hx]
  rcases unit_sum_exp_mvPolynomial_dichotomy hP₁_ne hP₂_ne
      (ratioR13Signed_ne_zero hab hΔ hα0 hαab hsym hε) hh₂_nc hsum with
    ⟨h1, w, hw⟩ | ⟨h2, w, hw⟩
  · right
    refine ⟨fun z ↦ by simpa [hh₁c z] using h1 z, -I * w, fun z ↦ hmulI _ w ?_⟩
    simpa [hh₁c z] using congr_arg (MvPolynomial.eval z) hw
  · left
    refine ⟨fun z ↦ by simpa [hh₁c z] using h2 z, -I * w, fun z ↦ hmulI _ w ?_⟩
    simpa [hh₁c z] using congr_arg (MvPolynomial.eval z) hw

private lemma exp_cancel_after_R12 {ε a α b β γ C θ₁ θ₂ : ℂ}
    (hsum : ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR12Signed ε a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR13Signed ε a α b β γ C * Complex.exp (I * θ₂) +
          ratioR14Signed ε a α b β γ C) * Complex.exp (I * θ₂) = 1)
    (h12 : ratioR12Signed ε a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) = 1)
    (hR14 : ratioR14Signed ε a α b β γ C = 0) :
    ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ - θ₂)) = ratioR13Signed ε a α b β γ C := by
  have he2 : Complex.exp (I * (θ₁ + θ₂)) = Complex.exp (I * (θ₁ - θ₂)) *
      (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hR14, add_zero, he2] at hsum
  have hfac : (ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ - θ₂)) -
      ratioR13Signed ε a α b β γ C) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) = 0 := by
    linear_combination hsum - h12
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))

private lemma exp_cancel_after_R11 {ε a α b β γ C θ₁ θ₂ : ℂ}
    (hsum : ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) +
        ratioR12Signed ε a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) -
        (ratioR13Signed ε a α b β γ C * Complex.exp (I * θ₂) +
          ratioR14Signed ε a α b β γ C) * Complex.exp (I * θ₂) = 1)
    (h11 : ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) = 1)
    (hR14 : ratioR14Signed ε a α b β γ C = 0) :
    ratioR12Signed ε a α b β γ C * Complex.exp (-I * (θ₁ + θ₂)) = ratioR13Signed ε a α b β γ C := by
  have he2 : Complex.exp (I * (θ₂ - θ₁)) = Complex.exp (-I * (θ₁ + θ₂)) *
      (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hR14, add_zero, he2] at hsum
  have hfac : (ratioR12Signed ε a α b β γ C * Complex.exp (-I * (θ₁ + θ₂)) -
      ratioR13Signed ε a α b β γ C) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) = 0 := by
    linear_combination hsum - h11
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))

private lemma exists_circ_trig_mvPoly {n : ℕ} [NeZero n] {ε a α b β γ C : ℂ}
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) {f g : (Fin n → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfo : IsFiniteSCVOrder f) (hgo : IsFiniteSCVOrder g)
    (hq : ∀ z, quadPoly a α b β γ C (f z) (g z) = 0) :
    ∃ h : MvPolynomial (Fin n) ℂ,
      (∀ z, f z = coeffD11Signed ε a α b β γ C * Complex.cos (MvPolynomial.eval z h) -
        coeffD12Signed ε a α b β γ C * Complex.sin (MvPolynomial.eval z h) + shiftT1 a α b β γ) ∧
      (∀ z, g z = coeffE11Signed ε a α b β γ C * Complex.cos (MvPolynomial.eval z h) +
        coeffE12Signed ε a α b β γ C * Complex.sin (MvPolynomial.eval z h) +
        shiftT2 a α b β γ) := by
  let T₁ := shiftT1 a α b β γ; let T₂ := shiftT2 a α b β γ
  have hlin (q c₁ c₂ : ℂ) :
      Differentiable ℂ (fun z ↦ q * (c₁ * (f z - T₁) + c₂ * (g z - T₂))) ∧
      IsFiniteSCVOrder (fun z ↦ q * (c₁ * (f z - T₁) + c₂ * (g z - T₂))) := by
    have hd1 := (hf.sub (differentiable_const T₁)).const_mul c₁
    have hd2 := (hg.sub (differentiable_const T₂)).const_mul c₂
    have ho1 := (hfo.sub hf (differentiable_const T₁) (isFiniteSCVOrder_const T₁)).const_mul
      (hf.sub (differentiable_const T₁)) c₁
    have ho2 := (hgo.sub hg (differentiable_const T₂) (isFiniteSCVOrder_const T₂)).const_mul
      (hg.sub (differentiable_const T₂)) c₂
    exact ⟨(hd1.add hd2).const_mul q, (ho1.add hd1 hd2 ho2).const_mul (hd1.add hd2) q⟩
  have hu_eq : (fun z ↦ circularCoordUSigned ε a α b β γ C (f z) (g z)) =
      fun z ↦ csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)) *
        (xi1Signed ε a α b * (f z - T₁) + eta1Signed ε a α b * (g z - T₂)) :=
    funext fun z ↦ circularCoordUSigned_def _ _ _ _ _ _ _ _ _
  have hv_eq : (fun z ↦ circularCoordVSigned ε a α b β γ C (f z) (g z)) =
      fun z ↦ csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)) *
        (-eta1Signed ε a α b * (f z - T₁) + xi1Signed ε a α b * (g z - T₂)) :=
    funext fun z ↦ circularCoordVSigned_def _ _ _ _ _ _ _ _ _
  have hu := hlin (csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C)))
    (xi1Signed ε a α b) (eta1Signed ε a α b)
  have hv := hlin (csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C)))
    (-eta1Signed ε a α b) (xi1Signed ε a α b)
  rw [← hu_eq] at hu; rw [← hv_eq] at hv
  obtain ⟨h, hcos, hsin⟩ := exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one hu.1 hv.1 hu.2 hv.2
    fun z ↦ (circular_coords_specSigned hΔ hα0 hαab hsym hε (f z) (g z)).2.2.mp (hq z)
  refine ⟨h, fun z ↦ ?_, fun z ↦ ?_⟩
  · simpa only [← hcos z, ← hsin z] using
      (circular_coords_specSigned hΔ hα0 hαab hsym hε (f z) (g z)).1
  · simpa only [← hcos z, ← hsin z] using
      (circular_coords_specSigned hΔ hα0 hαab hsym hε (f z) (g z)).2.1

/-- **Signed difference-system classification ($\varepsilon^2 = 1$)**: under `c ≠ 0`, `ab ≠ 0`,
`Δ ≠ 0`, `α^2 ≠ 0`, and `α^2 ≠ ab`, every pair `(f₁, f₂)` of finite-order transcendental entire
solutions to the system of general quadratic difference equations satisfies `a = b` and
`shiftT1 a α b β γ = shiftT2 a α b β γ`, and admits a linear form `a_lin`, a `c`-periodic
polynomial `Ψ` (`IsShiftPeriodicPoly c Ψ`) with `L + Ψ` non-constant, and constants `b₁, b₂ : ℂ`
realizing either Branch (i) or Branch (ii) together with the unsquared exponential identities. -/
theorem theorem_3_1Signed {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hε : ε ^ 2 = 1)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧
      (¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
        MvPolynomial.C w) ∧
      shiftT1 a α b β γ = shiftT2 a α b β γ ∧ a = b ∧
      (((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13Signed ε a α b β γ C ^ 2 / ratioR11Signed ε a α b β γ C ^ 2 ∧
        Complex.exp (2 * I * (b₁ - b₂)) =
          ratioR13Signed ε a α b β γ C /
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) ∧
        ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1 ∧
        ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = ratioR13Signed ε a α b β γ C ∧
        ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C) ∨
       ((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13Signed ε a α b β γ C /
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 / ratioR11Signed ε a α b β γ C ^ 2 ∧
        ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C ∧
        ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C)) := by
  obtain ⟨hab_eq, hT_eq⟩ :=
    eq_and_shiftT1_eq_shiftT2_of_difference_system hc hab hΔ hα0 hαab hf₁ hf₂ heq₁ heq₂
  have hsym : symEigenDiscr a α b ≠ 0 := by
    rw [symEigenDiscr_def, hab_eq, sub_self, zero_pow two_ne_zero, zero_add]
    exact mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hα0
  have hR11 := ratioR11Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hR12 := ratioR12Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hR14 : ratioR14Signed ε a α b β γ C = 0 := by
    rw [ratioR14Signed_def, hT_eq, sub_self, mul_zero, zero_div]
  have hd₁c := hf₁.1.1.comp (differentiable_id.add (differentiable_const c))
  have hd₂c := hf₂.1.1.comp (differentiable_id.add (differentiable_const c))
  obtain ⟨h₁, hf₁_trig, hf₂c_trig⟩ := exists_circ_trig_mvPoly hΔ hα0 hαab hsym hε
    hf₁.1.1 hd₂c hf₁.2 (hf₂.2.shift hf₂.1.1 c) heq₁
  obtain ⟨h₂, hf₂_trig, hf₁c_trig⟩ := exists_circ_trig_mvPoly hΔ hα0 hαab hsym hε
    hf₂.1.1 hd₁c hf₂.2 (hf₁.2.shift hf₁.1.1 c) heq₂
  have hh₁_nc : ¬ ∃ w : ℂ, h₁ = MvPolynomial.C w :=
    not_exists_eq_C_of_isTranscendentalEntire_cos_sin hf₁.1
      (fun z ↦ by rw [hf₁_trig z, sub_eq_add_neg, neg_mul_eq_neg_mul])
  have hh₂_nc : ¬ ∃ w : ℂ, h₂ = MvPolynomial.C w :=
    not_exists_eq_C_of_isTranscendentalEntire_cos_sin hf₂.1
      (fun z ↦ by rw [hf₂_trig z, sub_eq_add_neg, neg_mul_eq_neg_mul])
  have hcomp₁ (z : Fin n → ℂ) := (hf₁_trig (z + c)).symm.trans (hf₁c_trig z)
  have hcomp₂ (z : Fin n → ℂ) := (hf₂_trig (z + c)).symm.trans (hf₂c_trig z)
  have hdich₁ := trig_compat_dichotomySigned hab hΔ hα0 hαab hsym hε hh₂_nc hcomp₁
  have hdich₂ := trig_compat_dichotomySigned hab hΔ hα0 hαab hsym hε hh₁_nc hcomp₂
  rcases hdich₁ with ⟨h12_1, ξ₁, hξ₁⟩ | ⟨h11_1, ξ₁, hξ₁⟩
  · rcases hdich₂ with ⟨h12_2, ξ₂, hξ₂⟩ | ⟨_, ξ₂, hξ₂⟩
    · obtain ⟨a_lin, Ψ, b₁, b₂, hper, _, hh₁_f, hh₂_f, hxi₁_eq, hxi₂_eq⟩ :=
        exists_shift_pair_same_sign hc hξ₁ hξ₂
      have hLΨ_nc : ¬ ∃ w : ℂ,
          (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ = MvPolynomial.C w := by
        rintro ⟨w, hw⟩; refine hh₁_nc ⟨w + b₁, MvPolynomial.funext fun z ↦ ?_⟩
        have hzw := congr_arg (MvPolynomial.eval z) hw
        simp only [map_add, linearPoly_eval, MvPolynomial.eval_C] at hzw
        rw [hh₁_f z, hzw, MvPolynomial.eval_C]
      have h12_a : ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1 := by
        have h0 := h12_1 0; rw [hξ₁ 0, ← hxi₁_eq] at h0; convert h0 using 3; ring
      have h12_b : ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 := by
        have h0 := h12_2 0; rw [hξ₂ 0, ← hxi₂_eq] at h0; convert h0 using 3; ring
      have h11_a : ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = ratioR13Signed ε a α b β γ C := by
        have hsum₁ := (trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
          (MvPolynomial.eval (0 + c) h₁) (MvPolynomial.eval 0 h₂)).mp (hcomp₁ 0)
        have hc0 := exp_cancel_after_R12 hsum₁ (h12_1 0) hR14
        rwa [show MvPolynomial.eval (0 + c) h₁ - MvPolynomial.eval 0 h₂ =
          linearForm a_lin c + b₁ - b₂ by linear_combination -(hξ₁ 0) + hxi₁_eq] at hc0
      have h11_b : ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C := by
        have hsum₂ := (trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
          (MvPolynomial.eval (0 + c) h₂) (MvPolynomial.eval 0 h₁)).mp (hcomp₂ 0)
        have hc0 := exp_cancel_after_R12 hsum₂ (h12_2 0) hR14
        rwa [show MvPolynomial.eval (0 + c) h₂ - MvPolynomial.eval 0 h₁ =
          linearForm a_lin c - b₁ + b₂ by linear_combination -(hξ₂ 0) + hxi₂_eq] at hc0
      have hexp_Lc : Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13Signed ε a α b β γ C ^ 2 / ratioR11Signed ε a α b β γ C ^ 2 := by
        have hp : Complex.exp (2 * I * linearForm a_lin c) * ratioR11Signed ε a α b β γ C ^ 2 =
            ratioR13Signed ε a α b β γ C ^ 2 := by
          have h1 := congr_arg₂ (· * ·) h11_a h11_b
          have h2 : Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) *
              Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
              Complex.exp (2 * I * linearForm a_lin c) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [← h2]; linear_combination h1
        exact eq_div_of_mul_eq (pow_ne_zero 2 hR11) hp
      have hexp_b : Complex.exp (2 * I * (b₁ - b₂)) =
          ratioR13Signed ε a α b β γ C /
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) := by
        have hp : Complex.exp (2 * I * (b₁ - b₂)) *
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) =
            ratioR13Signed ε a α b β γ C := by
          have h1 := congr_arg₂ (· * ·) h11_a h12_b
          have h2 : Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) *
              Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) =
              Complex.exp (2 * I * (b₁ - b₂)) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [← h2]; linear_combination h1
        exact eq_div_of_mul_eq (mul_ne_zero hR11 hR12) hp
      exact ⟨a_lin, Ψ, b₁, b₂, hper, hLΨ_nc, hT_eq, hab_eq, Or.inl ⟨
        fun z ↦ by rw [hf₁_trig z, hh₁_f z], fun z ↦ by rw [hf₂_trig z, hh₂_f z],
        hexp_Lc, hexp_b, h12_a, h12_b, h11_a, h11_b⟩⟩
    · exfalso
      refine hh₂_nc ⟨(ξ₁ + ξ₂) / 2, eq_C_of_eval_shift_two_add_eq_const (c := c) fun z ↦ ?_⟩
      have hA := hξ₂ (z + c); have hB := hξ₁ z
      have hvec : z + c + c = z + (2 : ℂ) • c := by ext j; simp; ring
      rw [hvec] at hA; linear_combination hA + hB
  · rcases hdich₂ with ⟨_, ξ₂, hξ₂⟩ | ⟨h11_2, ξ₂, hξ₂⟩
    · exfalso
      refine hh₁_nc ⟨(ξ₁ + ξ₂) / 2, eq_C_of_eval_shift_two_add_eq_const (c := c) fun z ↦ ?_⟩
      have hA := hξ₁ (z + c); have hB := hξ₂ z
      have hvec : z + c + c = z + (2 : ℂ) • c := by ext j; simp; ring
      rw [hvec] at hA; linear_combination hA + hB
    · obtain ⟨a_lin, Ψ, b₁, b₂, hper, _, hh₁_f, hh₂_f, hxi₁_eq, hxi₂_eq⟩ :=
        exists_shift_pair_opp_sign hc hξ₁ hξ₂
      have hLΨ_nc : ¬ ∃ w : ℂ,
          (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ = MvPolynomial.C w := by
        rintro ⟨w, hw⟩; refine hh₁_nc ⟨w + b₁, MvPolynomial.funext fun z ↦ ?_⟩
        have hzw := congr_arg (MvPolynomial.eval z) hw
        simp only [map_add, linearPoly_eval, MvPolynomial.eval_C] at hzw
        rw [hh₁_f z, hzw, MvPolynomial.eval_C]
      have h11_a : ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 := by
        have h0 := h11_1 0; rwa [hξ₁ 0, ← hxi₁_eq] at h0
      have h11_b : ratioR11Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 := by
        have h0 := h11_2 0; rwa [hξ₂ 0, ← hxi₂_eq] at h0
      have h12_a : ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C := by
        have hsum₁ := (trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
          (MvPolynomial.eval (0 + c) h₁) (MvPolynomial.eval 0 h₂)).mp (hcomp₁ 0)
        have hc0 := exp_cancel_after_R11 hsum₁ (h11_1 0) hR14
        rw [hξ₁ 0, ← hxi₁_eq] at hc0; convert hc0 using 3; ring
      have h12_b : ratioR12Signed ε a α b β γ C *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C := by
        have hsum₂ := (trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
          (MvPolynomial.eval (0 + c) h₂) (MvPolynomial.eval 0 h₁)).mp (hcomp₂ 0)
        have hc0 := exp_cancel_after_R11 hsum₂ (h11_2 0) hR14
        rw [hξ₂ 0, ← hxi₂_eq] at hc0; convert hc0 using 3; ring
      have hexp_Lc : Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13Signed ε a α b β γ C /
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) := by
        have hp : Complex.exp (2 * I * linearForm a_lin c) *
            (ratioR11Signed ε a α b β γ C * ratioR12Signed ε a α b β γ C) =
            ratioR13Signed ε a α b β γ C := by
          have h1 := congr_arg₂ (· * ·) h11_a h12_b
          have h2 : Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) *
              Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
              Complex.exp (2 * I * linearForm a_lin c) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [← h2]; linear_combination h1
        exact eq_div_of_mul_eq (mul_ne_zero hR11 hR12) hp
      have hexp_b : Complex.exp (2 * I * (b₁ - b₂)) = 1 / ratioR11Signed ε a α b β γ C ^ 2 := by
        have hp : Complex.exp (2 * I * (b₁ - b₂)) * ratioR11Signed ε a α b β γ C ^ 2 = 1 := by
          have h1 := congr_arg₂ (· * ·) h11_a h11_b
          have h2 : Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) *
              Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) =
              Complex.exp (2 * I * (b₁ - b₂)) := by
            rw [← Complex.exp_add]; congr 1; ring
          rw [← h2]; linear_combination h1
        exact eq_div_of_mul_eq (pow_ne_zero 2 hR11) hp
      exact ⟨a_lin, Ψ, b₁, b₂, hper, hLΨ_nc, hT_eq, hab_eq, Or.inr ⟨
        fun z ↦ by rw [hf₁_trig z, hh₁_f z],
        fun z ↦ by rw [hf₂_trig z, hh₂_f z, Complex.cos_neg, Complex.sin_neg]; ring,
        hexp_Lc, hexp_b, h11_a, h11_b, h12_a, h12_b⟩⟩

/-- **Canonical `+`-branch difference-system classification**: under `c ≠ 0`, `ab ≠ 0`, `Δ ≠ 0`,
`α^2 ≠ 0`, and `α^2 ≠ ab`, every pair `(f₁, f₂)` of finite-order transcendental entire solutions to
the symmetric quadratic difference system satisfies `a = b` and `T₁ = T₂`, and takes one of the two
trigonometric-polynomial forms `(i)` or `(ii)`. -/
theorem theorem_3_1 {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧
      (¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
        MvPolynomial.C w) ∧
      shiftT1 a α b β γ = shiftT2 a α b β γ ∧ a = b ∧
      (((∀ z, f₁ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13 a α b β γ C ^ 2 / ratioR11 a α b β γ C ^ 2 ∧
        Complex.exp (2 * I * (b₁ - b₂)) =
          ratioR13 a α b β γ C / (ratioR11 a α b β γ C * ratioR12 a α b β γ C) ∧
        ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1 ∧
        ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) =
          ratioR13 a α b β γ C ∧
        ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          ratioR13 a α b β γ C) ∨
       ((∀ z, f₁ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13 a α b β γ C / (ratioR11 a α b β γ C * ratioR12 a α b β γ C) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 / ratioR11 a α b β γ C ^ 2 ∧
        ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR11 a α b β γ C * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) =
          ratioR13 a α b β γ C ∧
        ratioR12 a α b β γ C * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          ratioR13 a α b β γ C)) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one, ratioR11Signed_one, ratioR12Signed_one,
    ratioR13Signed_one] using
    theorem_3_1Signed hc hab hΔ hα0 hαab (by norm_num : (1 : ℂ) ^ 2 = 1) hf₁ hf₂ heq₁ heq₂

private lemma coeffD11Signed_or_coeffD12Signed_ne_zero {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffD11Signed ε a α b β γ C ≠ 0 ∨ -coeffD12Signed ε a α b β γ C ≠ 0 := by
  by_contra h; push Not at h
  exact I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
    (by simp [h.1, neg_eq_zero.mp h.2])

private lemma not_const_add_C {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (b₀ : ℂ)
    (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    ¬ ∃ w : ℂ, P + MvPolynomial.C b₀ = MvPolynomial.C w := by
  rintro ⟨w, hw⟩; refine hP ⟨w - b₀, ?_⟩
  calc P = (P + MvPolynomial.C b₀) - MvPolynomial.C b₀ := by abel
    _ = MvPolynomial.C (w - b₀) := by rw [hw, map_sub]

/-- **Converse sufficiency for Branch (i) of the signed difference-system classification**:
given `T₁ = T₂`, `(a - b)^2 + 4 α^2 ≠ 0`, a `c`-periodic polynomial `Ψ` with `L + Ψ`
non-constant, and the unsquared compatibility exponential identities, the Branch-(i) pair `(f₁, f₂)`
consists of finite-order transcendental entire functions solving the quadratic difference system. -/
theorem difference_system_of_branch_oneSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hε : ε ^ 2 = 1) (hT : shiftT1 a α b β γ = shiftT2 a α b β γ)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h12_a : ratioR12Signed ε a α b β γ C *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1)
    (h12_b : ratioR12Signed ε a α b β γ C *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_a : ratioR11Signed ε a α b β γ C *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = ratioR13Signed ε a α b β γ C)
    (h11_b : ratioR11Signed ε a α b β γ C *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) := by
  intro f₁ f₂
  let P₀ : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ
  have hP₀_eval (z : Fin n → ℂ) :
      MvPolynomial.eval z P₀ = linearForm a_lin z + MvPolynomial.eval z Ψ := by
    dsimp [P₀]; rw [map_add, linearPoly_eval]
  have hD_nz := coeffD11Signed_or_coeffD12Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have mkFE (b₀ : ℂ) : IsFiniteOrderTranscendentalEntire (fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₀) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₀) + shiftT1 a α b β γ) := by
    have hfe := isFiniteOrderTranscendentalEntire_cos_sin_of_not_const
      (P := P₀ + MvPolynomial.C b₀) (c₁ := coeffD11Signed ε a α b β γ C)
      (c₂ := -coeffD12Signed ε a α b β γ C) (c₃ := shiftT1 a α b β γ) hD_nz (not_const_add_C b₀ hnc)
    convert hfe using 1; ext z; simp only [map_add, hP₀_eval, MvPolynomial.eval_C]; ring
  have hR14 : ratioR14Signed ε a α b β γ C = 0 := by
    rw [ratioR14Signed_def, hT, sub_self, mul_zero, zero_div]
  have hstep (θ₁ θ₂ : ℂ)
      (h12 : ratioR12Signed ε a α b β γ C * Complex.exp (I * (θ₂ - θ₁)) = 1)
      (h11 : ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ - θ₂)) =
        ratioR13Signed ε a α b β γ C) :
      coeffD11Signed ε a α b β γ C * Complex.cos θ₁ -
          coeffD12Signed ε a α b β γ C * Complex.sin θ₁ + shiftT1 a α b β γ =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
    rw [trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε, hR14, add_zero, h12]
    have hexp : Complex.exp (I * (θ₁ + θ₂)) =
        Complex.exp (I * (θ₁ - θ₂)) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc, h11]; ring
  refine ⟨mkFE b₁, mkFE b₂, fun z ↦ ?_, fun z ↦ ?_⟩
  · let θ₁ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₁
    have hshift : f₂ (z + c) =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₁ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₁ + shiftT2 a α b β γ := by
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ + b₂ =
          θ₁ + linearForm a_lin c - b₁ + b₂ := by
        dsimp [θ₁]; rw [linearForm_add, hper z]; ring
      dsimp only [f₂]; rw [harg]
      exact hstep _ θ₁ (by convert h12_b using 3; ring) (by convert h11_b using 3; ring)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₁ z) (f₂ (z + c))).mpr
      ⟨Complex.cos θ₁, Complex.sin θ₁, Complex.cos_sq_add_sin_sq θ₁, rfl, hshift⟩
  · let θ₂ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₂
    have hshift : f₁ (z + c) =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ + b₁ =
          θ₂ + linearForm a_lin c + b₁ - b₂ := by
        dsimp [θ₂]; rw [linearForm_add, hper z]; ring
      dsimp only [f₁]; rw [harg]
      exact hstep _ θ₂ (by convert h12_a using 3; ring) (by convert h11_a using 3; ring)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₂ z) (f₁ (z + c))).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, rfl, hshift⟩

/-- **Converse sufficiency for Branch (ii) of the signed difference-system classification**:
given `T₁ = T₂`, `(a - b)^2 + 4 α^2 ≠ 0`, a `c`-periodic polynomial `Ψ` with `L + Ψ`
non-constant, and the unsquared opposite-sign exponential identities, the Branch-(ii) pair
`(f₁, f₂)` consists of finite-order transcendental entire functions solving the quadratic difference
system. -/
theorem difference_system_of_branch_twoSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hε : ε ^ 2 = 1) (hT : shiftT1 a α b β γ = shiftT2 a α b β γ)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h11_a : ratioR11Signed ε a α b β γ C *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_b : ratioR11Signed ε a α b β γ C *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h12_a : ratioR12Signed ε a α b β γ C *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C)
    (h12_b : ratioR12Signed ε a α b β γ C *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR13Signed ε a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) := by
  intro f₁ f₂
  let P₀ : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ
  have hP₀_eval (z : Fin n → ℂ) :
      MvPolynomial.eval z P₀ = linearForm a_lin z + MvPolynomial.eval z Ψ := by
    dsimp [P₀]; rw [map_add, linearPoly_eval]
  have hD_nz := coeffD11Signed_or_coeffD12Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hf₁_fe : IsFiniteOrderTranscendentalEntire f₁ := by
    have hfe := isFiniteOrderTranscendentalEntire_cos_sin_of_not_const
      (P := P₀ + MvPolynomial.C b₁) (c₁ := coeffD11Signed ε a α b β γ C)
      (c₂ := -coeffD12Signed ε a α b β γ C) (c₃ := shiftT1 a α b β γ) hD_nz (not_const_add_C b₁ hnc)
    convert hfe using 1; ext z; simp only [f₁, map_add, hP₀_eval, MvPolynomial.eval_C]; ring
  have hf₂_fe : IsFiniteOrderTranscendentalEntire f₂ := by
    have hD_nz' : coeffD11Signed ε a α b β γ C ≠ 0 ∨ coeffD12Signed ε a α b β γ C ≠ 0 :=
      hD_nz.imp_right fun h h0 ↦ h (by simp [h0])
    have hfe := isFiniteOrderTranscendentalEntire_cos_sin_of_not_const
      (P := P₀ + MvPolynomial.C b₂) (c₁ := coeffD11Signed ε a α b β γ C)
      (c₂ := coeffD12Signed ε a α b β γ C) (c₃ := shiftT1 a α b β γ) hD_nz' (not_const_add_C b₂ hnc)
    convert hfe using 1; ext z; simp only [f₂, map_add, hP₀_eval, MvPolynomial.eval_C]
  have hR14 : ratioR14Signed ε a α b β γ C = 0 := by
    rw [ratioR14Signed_def, hT, sub_self, mul_zero, zero_div]
  have hstep (θ₁ θ₂ : ℂ)
      (h11 : ratioR11Signed ε a α b β γ C * Complex.exp (I * (θ₁ + θ₂)) = 1)
      (h12 : ratioR12Signed ε a α b β γ C * Complex.exp (-I * (θ₁ + θ₂)) =
        ratioR13Signed ε a α b β γ C) :
      coeffD11Signed ε a α b β γ C * Complex.cos θ₁ -
          coeffD12Signed ε a α b β γ C * Complex.sin θ₁ + shiftT1 a α b β γ =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
    rw [trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε, hR14, add_zero, h11]
    have hexp : Complex.exp (I * (θ₂ - θ₁)) =
        Complex.exp (-I * (θ₁ + θ₂)) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc, h12]; ring
  refine ⟨hf₁_fe, hf₂_fe, fun z ↦ ?_, fun z ↦ ?_⟩
  · let θ₁ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₁
    have hshift : f₂ (z + c) =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₁ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₁ + shiftT2 a α b β γ := by
      let ψ := -(linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ + b₂)
      have hf2_rew : f₂ (z + c) =
          coeffD11Signed ε a α b β γ C * Complex.cos ψ -
            coeffD12Signed ε a α b β γ C * Complex.sin ψ + shiftT1 a α b β γ := by
        dsimp only [f₂, ψ]; rw [Complex.cos_neg, Complex.sin_neg]; ring
      have hsum_ang : ψ + θ₁ = -linearForm a_lin c + b₁ - b₂ := by
        dsimp [ψ, θ₁]; rw [linearForm_add, hper z]; ring
      rw [hf2_rew]
      exact hstep ψ θ₁ (by rw [hsum_ang]; exact h11_b)
        (by rw [hsum_ang]; convert h12_b using 3; ring)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₁ z) (f₂ (z + c))).mpr
      ⟨Complex.cos θ₁, Complex.sin θ₁, Complex.cos_sq_add_sin_sq θ₁, rfl, hshift⟩
  · let θ₂ := -(linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    have hf₂_neg : f₂ z =
        coeffD11Signed ε a α b β γ C * Complex.cos θ₂ -
          coeffD12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT1 a α b β γ := by
      dsimp only [f₂, θ₂]; rw [Complex.cos_neg, Complex.sin_neg]; ring
    have hshift : f₁ (z + c) =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      let ψ := linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ + b₁
      have hsum_ang : ψ + θ₂ = linearForm a_lin c + b₁ - b₂ := by
        dsimp [ψ, θ₂]; rw [linearForm_add, hper z]; ring
      exact hstep ψ θ₂ (by rw [hsum_ang]; exact h11_a)
        (by rw [hsum_ang]; convert h12_a using 3; ring)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₂ z) (f₁ (z + c))).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, hf₂_neg, hshift⟩

/-- **Converse sufficiency for Branch (i) of the canonical `+`-branch difference-system
classification**. -/
theorem difference_system_of_branch_one {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hT : shiftT1 a α b β γ = shiftT2 a α b β γ)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h12_a : ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1)
    (h12_b : ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_a : ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) =
      ratioR13 a α b β γ C)
    (h11_b : ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      ratioR13 a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11 a α b β γ C * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffD12 a α b β γ C * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11 a α b β γ C * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
        coeffD12 a α b β γ C * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one] using
    difference_system_of_branch_oneSigned hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hT hper hnc (by simpa only [ratioR12Signed_one] using h12_a)
      (by simpa only [ratioR12Signed_one] using h12_b)
      (by simpa only [ratioR11Signed_one, ratioR13Signed_one] using h11_a)
      (by simpa only [ratioR11Signed_one, ratioR13Signed_one] using h11_b)

/-- **Converse sufficiency for Branch (ii) of the canonical `+`-branch difference-system
classification**. -/
theorem difference_system_of_branch_two {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hT : shiftT1 a α b β γ = shiftT2 a α b β γ)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h11_a : ratioR11 a α b β γ C * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_b : ratioR11 a α b β γ C * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h12_a : ratioR12 a α b β γ C * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) =
      ratioR13 a α b β γ C)
    (h12_b : ratioR12 a α b β γ C * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      ratioR13 a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11 a α b β γ C * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffD12 a α b β γ C * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffD11 a α b β γ C * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        coeffD12 a α b β γ C * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one] using
    difference_system_of_branch_twoSigned hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hT hper hnc (by simpa only [ratioR11Signed_one] using h11_a)
      (by simpa only [ratioR11Signed_one] using h11_b)
      (by simpa only [ratioR12Signed_one, ratioR13Signed_one] using h12_a)
      (by simpa only [ratioR12Signed_one, ratioR13Signed_one] using h12_b)

/-- **Dimension $n = 2$ specialization for difference systems**: when `c : Fin 2 → ℂ` satisfies
`c 1 ≠ 0`, the `c`-periodic polynomial `Ψ` factors as a univariate polynomial
`(R : Polynomial ℂ).eval (c 1 * z 0 - c 0 * z 1)`. -/
theorem theorem_3_1_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    {f₁ f₂ : (Fin 2 → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ z) (f₂ (z + c)) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ z) (f₁ (z + c)) = 0) :
    ∃ (a_lin : Fin 2 → ℂ) (R : Polynomial ℂ) (b₁ b₂ : ℂ),
      shiftT1 a α b β γ = shiftT2 a α b β γ ∧ a = b ∧
      (((∀ z, f₁ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₁) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₂) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13 a α b β γ C ^ 2 / ratioR11 a α b β γ C ^ 2 ∧
        Complex.exp (2 * I * (b₁ - b₂)) =
          ratioR13 a α b β γ C / (ratioR11 a α b β γ C * ratioR12 a α b β γ C)) ∨
       ((∀ z, f₁ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₁) -
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₁) +
          shiftT1 a α b β γ) ∧
        (∀ z, f₂ z = coeffD11 a α b β γ C *
            Complex.cos (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₂) +
          coeffD12 a α b β γ C *
            Complex.sin (linearForm a_lin z + R.eval (c 1 * z 0 - c 0 * z 1) + b₂) +
          shiftT1 a α b β γ) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          ratioR13 a α b β γ C / (ratioR11 a α b β γ C * ratioR12 a α b β γ C) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 / ratioR11 a α b β γ C ^ 2)) := by
  obtain ⟨a_lin, Ψ, b₁, b₂, hper, _, hT, hab_eq, hbranches⟩ :=
    theorem_3_1 (fun h0 ↦ hc1 (by simp [h0])) hab hΔ hα0 hαab hf₁ hf₂ heq₁ heq₂
  obtain ⟨R, hR⟩ := exists_univariate_of_isShiftPeriodicPoly_dim2 hc1 hper
  have hΨ_eval (z : Fin 2 → ℂ) : MvPolynomial.eval z Ψ = R.eval (c 1 * z 0 - c 0 * z 1) := by
    rw [hR]
    have hcomp : (MvPolynomial.aeval z).comp
        (Polynomial.aeval (MvPolynomial.C (c 1) * MvPolynomial.X 0 -
          MvPolynomial.C (c 0) * MvPolynomial.X 1)) =
        Polynomial.aeval (c 1 * z 0 - c 0 * z 1) := by
      apply Polynomial.algHom_ext; simp
    exact AlgHom.congr_fun hcomp R
  refine ⟨a_lin, R, b₁, b₂, hT, hab_eq, ?_⟩
  rcases hbranches with ⟨hf₁_b, hf₂_b, hLc, hb, _⟩ | ⟨hf₁_b, hf₂_b, hLc, hb, _⟩
  · exact Or.inl ⟨fun z ↦ by simpa only [hΨ_eval z] using hf₁_b z,
      fun z ↦ by simpa only [hΨ_eval z] using hf₂_b z, hLc, hb⟩
  · exact Or.inr ⟨fun z ↦ by simpa only [hΨ_eval z] using hf₁_b z,
      fun z ↦ by simpa only [hΨ_eval z] using hf₂_b z, hLc, hb⟩

/-! ### Section 3: Corollary 3.1 (Homogeneous Specialization and Converse) -/

/-- **Signed homogeneous quadratic trinomial difference specialization ($\varepsilon^2 = 1$)**:
characterizes finite-order transcendental entire solutions `(f₁, f₂)` to
`a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1` and its symmetric swap. -/
theorem corollary_3_1Signed {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hε : ε ^ 2 = 1)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1)
    (heq₂ : ∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧
      (¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
        MvPolynomial.C w) ∧
      a = b ∧
      (((∀ z, f₁ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffA12Signed ε a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)) ∧
        (∀ z, f₂ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
          coeffA12Signed ε a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          homRatioR13Signed ε a α b ^ 2 / homRatioR11Signed ε a α b ^ 2 ∧
        Complex.exp (2 * I * (b₁ - b₂)) =
          homRatioR13Signed ε a α b /
            (homRatioR11Signed ε a α b * homRatioR12Signed ε a α b) ∧
        homRatioR12Signed ε a α b *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1 ∧
        homRatioR12Signed ε a α b *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR11Signed ε a α b *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = homRatioR13Signed ε a α b ∧
        homRatioR11Signed ε a α b *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR13Signed ε a α b) ∨
       ((∀ z, f₁ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffA12Signed ε a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)) ∧
        (∀ z, f₂ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          coeffA12Signed ε a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          homRatioR13Signed ε a α b /
            (homRatioR11Signed ε a α b * homRatioR12Signed ε a α b) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 / homRatioR11Signed ε a α b ^ 2 ∧
        homRatioR11Signed ε a α b *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR11Signed ε a α b *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR12Signed ε a α b *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR13Signed ε a α b ∧
        homRatioR12Signed ε a α b *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR13Signed ε a α b)) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  obtain ⟨a_lin, Ψ, b₁, b₂, hper, hnc, _, hab_eq, hbranches⟩ :=
    theorem_3_1Signed hc hab hΔ hα0 hαab hε hf₁ hf₂
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₁ z)
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₂ z)
  refine ⟨a_lin, Ψ, b₁, b₂, hper, hnc, hab_eq, ?_⟩
  simpa only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero, add_zero,
    ratioR11Signed_hom ε hαab, ratioR12Signed_hom ε hαab, ratioR13Signed_hom ε hαab] using hbranches

/-- **Canonical `+`-branch homogeneous quadratic trinomial difference specialization**:
characterizes finite-order transcendental entire solutions `(f₁, f₂)` to
`a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1` and its symmetric swap. -/
theorem corollary_3_1 {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1)
    (heq₂ : ∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      IsShiftPeriodicPoly c Ψ ∧
      (¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
        MvPolynomial.C w) ∧
      a = b ∧
      (((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffA12 a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
          coeffA12 a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          homRatioR13 a α b ^ 2 / homRatioR11 a α b ^ 2 ∧
        Complex.exp (2 * I * (b₁ - b₂)) =
          homRatioR13 a α b / (homRatioR11 a α b * homRatioR12 a α b) ∧
        homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1 ∧
        homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) =
          homRatioR13 a α b ∧
        homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          homRatioR13 a α b) ∨
       ((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
          coeffA12 a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
          coeffA12 a α b *
            Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)) ∧
        Complex.exp (2 * I * linearForm a_lin c) =
          homRatioR13 a α b / (homRatioR11 a α b * homRatioR12 a α b) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 / homRatioR11 a α b ^ 2 ∧
        homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR11 a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) =
          homRatioR13 a α b ∧
        homRatioR12 a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          homRatioR13 a α b)) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one, homRatioR11Signed_one, homRatioR12Signed_one,
    homRatioR13Signed_one] using
    corollary_3_1Signed hc hab hα0 hαab (by norm_num : (1 : ℂ) ^ 2 = 1) hf₁ hf₂ heq₁ heq₂

/-- **Converse sufficiency for Branch (i) of the signed homogeneous difference-system
classification ($\varepsilon^2 = 1$)**. -/
theorem hom_difference_system_of_branch_oneSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h12_a : homRatioR12Signed ε a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1)
    (h12_b : homRatioR12Signed ε a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_a : homRatioR11Signed ε a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) =
      homRatioR13Signed ε a α b)
    (h11_b : homRatioR11Signed ε a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      homRatioR13Signed ε a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11Signed ε a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffA12Signed ε a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11Signed ε a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
        coeffA12Signed ε a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1) ∧
      (∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hmain := difference_system_of_branch_oneSigned hab hΔ hα0 hαab hsym hε
    (by rw [shiftT1_zero_zero, shiftT2_zero_zero]) hper hnc
    (by rwa [ratioR12Signed_hom ε hαab]) (by rwa [ratioR12Signed_hom ε hαab])
    (by rwa [ratioR11Signed_hom ε hαab, ratioR13Signed_hom ε hαab])
    (by rwa [ratioR11Signed_hom ε hαab, ratioR13Signed_hom ε hαab])
  simp only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero,
    add_zero] at hmain
  exact ⟨hmain.1, hmain.2.1,
    fun z ↦ by have hq := hmain.2.2.1 z; rw [quadPoly_def] at hq; linear_combination hq,
    fun z ↦ by have hq := hmain.2.2.2 z; rw [quadPoly_def] at hq; linear_combination hq⟩

/-- **Converse sufficiency for Branch (ii) of the signed homogeneous difference-system
classification ($\varepsilon^2 = 1$)**. -/
theorem hom_difference_system_of_branch_twoSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h11_a : homRatioR11Signed ε a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_b : homRatioR11Signed ε a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h12_a : homRatioR12Signed ε a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) =
      homRatioR13Signed ε a α b)
    (h12_b : homRatioR12Signed ε a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      homRatioR13Signed ε a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11Signed ε a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffA12Signed ε a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11Signed ε a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        coeffA12Signed ε a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1) ∧
      (∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hmain := difference_system_of_branch_twoSigned hab hΔ hα0 hαab hsym hε
    (by rw [shiftT1_zero_zero, shiftT2_zero_zero]) hper hnc
    (by rwa [ratioR11Signed_hom ε hαab]) (by rwa [ratioR11Signed_hom ε hαab])
    (by rwa [ratioR12Signed_hom ε hαab, ratioR13Signed_hom ε hαab])
    (by rwa [ratioR12Signed_hom ε hαab, ratioR13Signed_hom ε hαab])
  simp only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero,
    add_zero] at hmain
  exact ⟨hmain.1, hmain.2.1,
    fun z ↦ by have hq := hmain.2.2.1 z; rw [quadPoly_def] at hq; linear_combination hq,
    fun z ↦ by have hq := hmain.2.2.2 z; rw [quadPoly_def] at hq; linear_combination hq⟩

/-- **Converse sufficiency for Branch (i) of the canonical `+`-branch homogeneous
difference-system classification**. -/
theorem hom_difference_system_of_branch_one {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h12_a : homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = 1)
    (h12_b : homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_a : homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) =
      homRatioR13 a α b)
    (h11_b : homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      homRatioR13 a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11 a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffA12 a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11 a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) -
        coeffA12 a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1) ∧
      (∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one] using
    hom_difference_system_of_branch_oneSigned hab hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hper hnc (by simpa only [homRatioR12Signed_one] using h12_a)
      (by simpa only [homRatioR12Signed_one] using h12_b)
      (by simpa only [homRatioR11Signed_one, homRatioR13Signed_one] using h11_a)
      (by simpa only [homRatioR11Signed_one, homRatioR13Signed_one] using h11_b)

/-- **Converse sufficiency for Branch (ii) of the canonical `+`-branch homogeneous
difference-system classification**. -/
theorem hom_difference_system_of_branch_two {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ)
    (hnc : ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ =
      MvPolynomial.C w)
    (h11_a : homRatioR11 a α b * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h11_b : homRatioR11 a α b * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h12_a : homRatioR12 a α b * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) =
      homRatioR13 a α b)
    (h12_b : homRatioR12 a α b * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
      homRatioR13 a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11 a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁) -
        coeffA12 a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₁)
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      coeffA11 a α b * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂) +
        coeffA12 a α b * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ z ^ 2 + 2 * α * f₁ z * f₂ (z + c) + b * f₂ (z + c) ^ 2 = 1) ∧
      (∀ z, a * f₂ z ^ 2 + 2 * α * f₂ z * f₁ (z + c) + b * f₁ (z + c) ^ 2 = 1) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one] using
    hom_difference_system_of_branch_twoSigned hab hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hper hnc (by simpa only [homRatioR11Signed_one] using h11_a)
      (by simpa only [homRatioR11Signed_one] using h11_b)
      (by simpa only [homRatioR12Signed_one, homRatioR13Signed_one] using h12_a)
      (by simpa only [homRatioR12Signed_one, homRatioR13Signed_one] using h12_b)

end Papers.arxiv_2404_11102
