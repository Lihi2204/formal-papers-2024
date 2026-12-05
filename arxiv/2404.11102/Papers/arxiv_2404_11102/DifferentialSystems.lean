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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Quadratic Partial Differential and Differential-Difference Systems in $\mathbb{C}^n$

This module formalizes under standard Lean axioms Theorems 3.2 and 3.3 of `arXiv:2404.11102`
on systems of general quadratic partial differential equations and partial differential-difference
equations in $\mathbb{C}^n$ (`Fin n → ℂ`):

* **Unconditional non-existence for pure partial differential systems** (`theorem_3_2`): for any
  positive dimension `n` and complex parameters satisfying $ab \neq 0$, $\Delta \neq 0$, and
  $\alpha^2 \neq 0, ab$ (with no restriction on $(a - b)^2 + 4\alpha^2$), the system
  $\mathcal{A}(f_1(z), \partial f_2(z)/\partial z_1) = 0$,
  $\mathcal{A}(f_2(z), \partial f_1(z)/\partial z_1) = 0$ admits no pair of finite-order
  transcendental entire solutions.
* **Classification for partial differential-difference systems** (`theorem_3_3Signed`,
  `theorem_3_3`, `theorem_3_3Signed_dim2`, `theorem_3_3_dim2`): sharp two-branch trigonometric
  classification of finite-order transcendental entire solutions to
  $\mathcal{A}(f_1(z + c), \partial f_2(z)/\partial z_1) = 0$,
  $\mathcal{A}(f_2(z + c), \partial f_1(z)/\partial z_1) = 0$ when $(a - b)^2 + 4\alpha^2 \neq 0$,
  allowing a $c$-periodic $z_1$-independent polynomial phase $\Psi$ in general dimension and
  recovering purely affine phases when $n = 2$ and $c_2 \neq 0$.

Converse sufficiency, homogeneous Corollary 3.2, Example 3.2, and hypothesis-sharpness
counterexamples are formalized in `Papers.«arxiv-2404.11102».DifferentialCorollaries`,
`Papers.«arxiv-2404.11102».DifferentialExamples`, and
`Papers.«arxiv-2404.11102».DifferentialCounterexamples`.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `theorem_3_2`: non-existence of finite-order transcendental entire solutions for the pure PDE
  system.
* `theorem_3_3Signed`, `theorem_3_3`, `theorem_3_3Signed_dim2`, `theorem_3_3_dim2`: signed,
  canonical `+`-branch, and two-variable (`c 1 ≠ 0`) classifications for the PDE-difference system.

## Source correspondence

In `arXiv:2404.11102`:
* Subsection 3.2 (`\label{th-2.2}`, lines 841--1015): `theorem_3_2`.
* Subsection 3.3 (`\label{th-2.3}`, lines 1017--1225): `theorem_3_3Signed`, `theorem_3_3`,
  `theorem_3_3Signed_dim2`, `theorem_3_3_dim2`.
-/

public section

namespace Papers.arxiv_2404_11102

open Complex

/-! ### 1. Pure Partial Differential System (`theorem_3_2`) -/

private lemma not_const_of_transcendental_exp_diff {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {P : MvPolynomial (Fin n) ℂ} {κ T₁ : ℂ} (htr : IsTranscendentalEntire f)
    (hf : ∀ z, f z = κ * (Complex.exp (MvPolynomial.eval z P) -
      Complex.exp (-MvPolynomial.eval z P)) + T₁) :
    ¬ ∃ w : ℂ, P = MvPolynomial.C w := by
  rintro ⟨w, rfl⟩
  rw [isTranscendentalEntire_iff] at htr
  refine htr.2 ⟨MvPolynomial.C (κ * (Complex.exp w - Complex.exp (-w)) + T₁), fun z ↦ ?_⟩
  simp [hf z]

private lemma firstPartial_exp_sub_exp {n : ℕ} [NeZero n] (P : MvPolynomial (Fin n) ℂ)
    (κ T₁ : ℂ) (z : Fin n → ℂ) :
    firstPartial (fun w ↦ κ * (Complex.exp (MvPolynomial.eval w P) -
      Complex.exp (-MvPolynomial.eval w P)) + T₁) z =
      κ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P) *
        (Complex.exp (MvPolynomial.eval z P) + Complex.exp (-MvPolynomial.eval z P)) := by
  have hdP := MvPolynomial.differentiable_eval P z
  have hdmP : DifferentiableAt ℂ (fun w ↦ -MvPolynomial.eval w P) z := hdP.neg
  have hde1 : DifferentiableAt ℂ (fun w ↦ Complex.exp (MvPolynomial.eval w P)) z :=
    Complex.differentiable_exp.differentiableAt.comp z hdP
  have hde2 : DifferentiableAt ℂ (fun w ↦ Complex.exp (-MvPolynomial.eval w P)) z :=
    Complex.differentiable_exp.differentiableAt.comp z hdmP
  have hsub : DifferentiableAt ℂ (fun w ↦ Complex.exp (MvPolynomial.eval w P) -
      Complex.exp (-MvPolynomial.eval w P)) z := hde1.sub hde2
  have hkmul : DifferentiableAt ℂ (fun w ↦ κ * (Complex.exp (MvPolynomial.eval w P) -
      Complex.exp (-MvPolynomial.eval w P))) z := hsub.const_mul κ
  rw [firstPartial_add hkmul (differentiableAt_const T₁), firstPartial_const, add_zero,
    firstPartial_const_mul κ hsub, firstPartial_sub hde1 hde2, firstPartial_exp_comp hdP,
    firstPartial_exp_comp hdmP, firstPartial_mvPolynomial_eval]
  have hneg : firstPartial (fun w ↦ -MvPolynomial.eval w P) z =
      -MvPolynomial.eval z (MvPolynomial.pderiv 0 P) := by
    have heq : (fun w ↦ -MvPolynomial.eval w P) = fun w ↦ MvPolynomial.eval w (-P) := by
      ext w; simp
    rw [heq, firstPartial_mvPolynomial_eval, map_neg, map_neg]
  rw [hneg]
  ring

private lemma false_of_quad_exp_eq_one {n : ℕ} {Q : MvPolynomial (Fin n) ℂ} {c₃ c₄ : ℂ}
    (hQ : ¬ ∃ w : ℂ, Q = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      -((c₃ * Complex.exp (MvPolynomial.eval z Q) + c₄) * Complex.exp (MvPolynomial.eval z Q)) =
        1) : False := by
  let Qs : Fin 3 → MvPolynomial (Fin n) ℂ := ![0, Q, MvPolynomial.C 2 * Q]
  let Ps : Fin 3 → MvPolynomial (Fin n) ℂ := ![1, MvPolynomial.C c₄, MvPolynomial.C c₃]
  have hmul_nc {k : ℂ} (hk : k ≠ 0) : ¬ ∃ w : ℂ, MvPolynomial.C k * Q = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    refine hQ ⟨k⁻¹ * w, ?_⟩
    calc Q = MvPolynomial.C k⁻¹ * (MvPolynomial.C k * Q) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
      _ = MvPolynomial.C (k⁻¹ * w) := by rw [hw, ← map_mul]
  have h2 : MvPolynomial.C (2 : ℂ) = (1 : MvPolynomial (Fin n) ℂ) + 1 := by
    rw [← map_one MvPolynomial.C, ← map_add]; norm_num
  have hQs : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ Finset.univ, i ≠ j →
      ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change ¬ ∃ w, (0 : MvPolynomial (Fin n) ℂ) - Q = MvPolynomial.C w
      rw [show (0 : MvPolynomial (Fin n) ℂ) - Q = MvPolynomial.C (-1) * Q by
        rw [zero_sub, map_neg, map_one, neg_mul, one_mul]]
      exact hmul_nc (by norm_num)
    · change ¬ ∃ w, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C 2 * Q = MvPolynomial.C w
      rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C 2 * Q =
        MvPolynomial.C (-2) * Q by rw [zero_sub, map_neg, neg_mul]]
      exact hmul_nc (by norm_num)
    · simpa [Qs] using hQ
    · exact absurd rfl hij
    · change ¬ ∃ w, Q - MvPolynomial.C 2 * Q = MvPolynomial.C w
      rw [show Q - MvPolynomial.C 2 * Q = MvPolynomial.C (-1) * Q by
        rw [map_neg, map_one, h2]; ring]
      exact hmul_nc (by norm_num)
    · simpa [Qs] using hmul_nc two_ne_zero
    · change ¬ ∃ w, MvPolynomial.C 2 * Q - Q = MvPolynomial.C w
      rw [show MvPolynomial.C 2 * Q - Q = Q by rw [h2]; ring]
      exact hQ
    · exact absurd rfl hij
  have hsum3 (z : Fin n → ℂ) :
      ∑ k : Fin 3, MvPolynomial.eval z (Ps k) * Complex.exp (MvPolynomial.eval z (Qs k)) = 0 := by
    rw [Fin.sum_univ_three]
    simp only [Ps, Qs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_one, map_zero, map_mul, MvPolynomial.eval_C, Complex.exp_zero, mul_one]
    have hexp2 : Complex.exp (2 * MvPolynomial.eval z Q) =
        Complex.exp (MvPolynomial.eval z Q) * Complex.exp (MvPolynomial.eval z Q) := by
      rw [← Complex.exp_add]; ring_nf
    rw [hexp2]
    linear_combination -(heq z)
  have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero Finset.univ Ps Qs hQs hsum3 0
    (Finset.mem_univ 0)
  simpa [Ps] using congr_arg (MvPolynomial.eval 0) h0

private lemma pde_unit_sum_step {n : ℕ} [NeZero n] {P₁ P₂ : MvPolynomial (Fin n) ℂ}
    {r₁ r₂ κ T₂ : ℂ} (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hκ : κ ≠ 0)
    (hP₂ : ¬ ∃ w : ℂ, P₂ = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      κ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) *
        (Complex.exp (MvPolynomial.eval z P₁) + Complex.exp (-MvPolynomial.eval z P₁)) =
      κ * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + T₂) :
    (∀ z : Fin n → ℂ,
      MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
        Complex.exp (MvPolynomial.eval z (P₁ + P₂)) +
      MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
        Complex.exp (MvPolynomial.eval z (P₂ - P₁)) -
      (-(r₂ / r₁) * Complex.exp (MvPolynomial.eval z P₂) + -(T₂ / (κ * r₁))) *
        Complex.exp (MvPolynomial.eval z P₂) = 1) ∧
    (((∀ z, MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
          Complex.exp (MvPolynomial.eval z (P₁ + P₂)) = 1) ∧
        ∃ w : ℂ, P₁ + P₂ = MvPolynomial.C w) ∨
      ((∀ z, MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
          Complex.exp (MvPolynomial.eval z (P₂ - P₁)) = 1) ∧
        ∃ w : ℂ, P₂ - P₁ = MvPolynomial.C w)) := by
  have hsum (z : Fin n → ℂ) :
      MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
        Complex.exp (MvPolynomial.eval z (P₁ + P₂)) +
      MvPolynomial.eval z (MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁) *
        Complex.exp (MvPolynomial.eval z (P₂ - P₁)) -
      (-(r₂ / r₁) * Complex.exp (MvPolynomial.eval z P₂) + -(T₂ / (κ * r₁))) *
        Complex.exp (MvPolynomial.eval z P₂) = 1 := by
    have hz := heq z
    simp only [map_mul, map_add, map_sub, MvPolynomial.eval_C]
    rw [Complex.exp_add, show Complex.exp (MvPolynomial.eval z P₂ - MvPolynomial.eval z P₁) =
      Complex.exp (MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₁) by
        rw [sub_eq_add_neg, Complex.exp_add]]
    have he2 : Complex.exp (-MvPolynomial.eval z P₂) * Complex.exp (MvPolynomial.eval z P₂) =
        1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hκ) hr₁)
    have hcalc : (-κ * r₁) *
        (-1 / r₁ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) *
            (Complex.exp (MvPolynomial.eval z P₁) * Complex.exp (MvPolynomial.eval z P₂)) +
          -1 / r₁ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) *
            (Complex.exp (MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₁)) -
          (-(r₂ / r₁) * Complex.exp (MvPolynomial.eval z P₂) + -(T₂ / (κ * r₁))) *
            Complex.exp (MvPolynomial.eval z P₂)) =
        (κ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) *
          (Complex.exp (MvPolynomial.eval z P₁) + Complex.exp (-MvPolynomial.eval z P₁))) *
            Complex.exp (MvPolynomial.eval z P₂) -
          κ * r₂ * Complex.exp (MvPolynomial.eval z P₂) ^ 2 -
          T₂ * Complex.exp (MvPolynomial.eval z P₂) := by
      field_simp [hκ, hr₁]; ring
    rw [hcalc, hz]
    linear_combination -κ * r₁ * he2
  let A₁ : MvPolynomial (Fin n) ℂ := MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₁
  let H : MvPolynomial (Fin n) ℂ := MvPolynomial.C (-I) * P₂
  have hIH (z : Fin n → ℂ) : I * MvPolynomial.eval z H = MvPolynomial.eval z P₂ := by
    simp only [H, map_mul, MvPolynomial.eval_C]
    calc I * (-I * MvPolynomial.eval z P₂) = -(I ^ 2) * MvPolynomial.eval z P₂ := by ring
      _ = MvPolynomial.eval z P₂ := by rw [I_sq]; ring
  have hH_nc : ¬ ∃ w : ℂ, H = MvPolynomial.C w := by
    rintro ⟨w, hw⟩
    refine hP₂ ⟨I * w, ?_⟩
    calc P₂ = MvPolynomial.C I * H := by
          dsimp [H]; rw [← mul_assoc, ← map_mul]
          have hI2 : I * -I = 1 := by
            calc I * -I = -(I ^ 2) := by ring
              _ = 1 := by rw [I_sq, neg_neg]
          rw [hI2, map_one, one_mul]
      _ = MvPolynomial.C (I * w) := by rw [hw, ← map_mul]
  have hc₃ : -(r₂ / r₁) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hr₂ hr₁)
  have hA₁_ne : A₁ ≠ 0 := fun hA0 ↦ false_of_quad_exp_eq_one hP₂ fun z ↦ by
    have hz := hsum z
    change MvPolynomial.eval z A₁ * _ + MvPolynomial.eval z A₁ * _ - _ = 1 at hz
    rw [hA0, map_zero, zero_mul, zero_mul, zero_add, zero_sub] at hz
    exact hz
  refine ⟨hsum, unit_sum_exp_mvPolynomial_dichotomy (P₁ := A₁) (P₂ := A₁)
    (Q₁ := P₁ + P₂) (Q₂ := P₂ - P₁) (H := H) (c₃ := -(r₂ / r₁)) (c₄ := -(T₂ / (κ * r₁)))
    hA₁_ne hA₁_ne hc₃ hH_nc fun z ↦ ?_⟩
  dsimp only [A₁]
  simpa only [hIH z] using hsum z

/-- **Non-existence for general quadratic PDE systems**: for `[NeZero n]` and parameters
`a α b β γ C : ℂ` satisfying `a * b ≠ 0`, `companionDet a α b β γ C ≠ 0`, `α ^ 2 ≠ 0`, and
`α ^ 2 ≠ a * b` (with no assumption on `symEigenDiscr a α b`), there exists no pair of
finite-order transcendental entire maps `f₁ f₂ : (Fin n → ℂ) → ℂ` solving
`quadPoly a α b β γ C (f₁ z) (firstPartial f₂ z) = 0` and
`quadPoly a α b β γ C (f₂ z) (firstPartial f₁ z) = 0` for all `z`. -/
theorem theorem_3_2 {n : ℕ} [NeZero n] {a α b β γ C : ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) :
    ¬ ∃ f₁ f₂ : (Fin n → ℂ) → ℂ,
      IsFiniteOrderTranscendentalEntire f₁ ∧
      IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ z) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ z) (firstPartial f₁ z) = 0) := by
  rintro ⟨f₁, f₂, hf₁, hf₂, heq₁, heq₂⟩
  obtain ⟨r₁, r₂, s, hr₁, hr₂, hr₁₂, hsum_r, _, hs, _, hquad_iff⟩ :=
    exists_distinct_roots_quadPoly hab hΔ hαab
  have hb : b ≠ 0 := right_ne_zero_of_mul hab
  have hα : α ≠ 0 := fun h0 ↦ hα0 (by simp [h0])
  have hr_sub : r₂ - r₁ ≠ 0 := sub_ne_zero.mpr hr₁₂.symm
  let T₁ := shiftT1 a α b β γ
  let T₂ := shiftT2 a α b β γ
  let κ := s / (r₂ - r₁)
  have hκ : κ ≠ 0 := div_ne_zero hs hr_sub
  rw [isFiniteOrderTranscendentalEntire_iff] at hf₁ hf₂
  have hf₁_diff : Differentiable ℂ f₁ := (isTranscendentalEntire_iff.mp hf₁.1).1
  have hf₂_diff : Differentiable ℂ f₂ := (isTranscendentalEntire_iff.mp hf₂.1).1
  have hdecomp {g₁ g₂ : (Fin n → ℂ) → ℂ}
      (hg₁_tr : IsTranscendentalEntire g₁) (hg₁_diff : Differentiable ℂ g₁)
      (hg₁_ord : IsFiniteSCVOrder g₁) (hg₂_diff : Differentiable ℂ g₂)
      (hg₂_ord : IsFiniteSCVOrder g₂)
      (hg_eq : ∀ z, quadPoly a α b β γ C (g₁ z) (firstPartial g₂ z) = 0) :
      ∃ P : MvPolynomial (Fin n) ℂ, (¬ ∃ w : ℂ, P = MvPolynomial.C w) ∧
        (∀ z, g₁ z = κ * (Complex.exp (MvPolynomial.eval z P) -
          Complex.exp (-MvPolynomial.eval z P)) + T₁) ∧
        (∀ z, firstPartial g₂ z = κ * (r₂ * Complex.exp (MvPolynomial.eval z P) -
          r₁ * Complex.exp (-MvPolynomial.eval z P)) + T₂) := by
    let u : (Fin n → ℂ) → ℂ := fun z ↦ firstPartial g₂ z - T₂ - r₁ * (g₁ z - T₁)
    let v : (Fin n → ℂ) → ℂ := fun z ↦ firstPartial g₂ z - T₂ - r₂ * (g₁ z - T₁)
    have hdg₂' := differentiable_firstPartial hg₂_diff
    have hog₂' := hg₂_ord.firstPartial hg₂_diff
    have hdu : Differentiable ℂ u :=
      (hdg₂'.sub (differentiable_const T₂)).sub
        ((hg₁_diff.sub (differentiable_const T₁)).const_mul r₁)
    have hou : IsFiniteSCVOrder u :=
      (hog₂'.sub hdg₂' (differentiable_const T₂) (isFiniteSCVOrder_const T₂)).sub
        (hdg₂'.sub (differentiable_const T₂))
        ((hg₁_diff.sub (differentiable_const T₁)).const_mul r₁)
        ((hg₁_ord.sub hg₁_diff (differentiable_const T₁)
          (isFiniteSCVOrder_const T₁)).const_mul (hg₁_diff.sub (differentiable_const T₁)) r₁)
    obtain ⟨P, huP, hvP⟩ := exists_mvPolynomial_of_mul_eq_const (v := v) hdu hou
      (pow_ne_zero 2 hs) rfl (fun z ↦ (hquad_iff (g₁ z) (firstPartial g₂ z)).mp (hg_eq z))
    have hg₁P (z : Fin n → ℂ) : g₁ z = κ * (Complex.exp (MvPolynomial.eval z P) -
        Complex.exp (-MvPolynomial.eval z P)) + T₁ := by
      have hsub : u z - v z = (r₂ - r₁) * (g₁ z - T₁) := by dsimp [u, v]; ring
      have he : u z - v z = s * (Complex.exp (MvPolynomial.eval z P) -
          Complex.exp (-MvPolynomial.eval z P)) := by rw [huP z, hvP z]; ring
      have hmul := hsub.symm.trans he
      dsimp [κ]
      apply mul_left_cancel₀ hr_sub
      field_simp [hr_sub]
      linear_combination hmul
    have hg₂P (z : Fin n → ℂ) : firstPartial g₂ z = κ * (r₂ * Complex.exp (MvPolynomial.eval z P) -
        r₁ * Complex.exp (-MvPolynomial.eval z P)) + T₂ := by
      have hcomb : r₂ * u z - r₁ * v z = (r₂ - r₁) * (firstPartial g₂ z - T₂) := by
        dsimp [u, v]; ring
      have he : r₂ * u z - r₁ * v z = s * (r₂ * Complex.exp (MvPolynomial.eval z P) -
          r₁ * Complex.exp (-MvPolynomial.eval z P)) := by rw [huP z, hvP z]; ring
      have hmul := hcomb.symm.trans he
      dsimp [κ]
      apply mul_left_cancel₀ hr_sub
      field_simp [hr_sub]
      linear_combination hmul
    exact ⟨P, not_const_of_transcendental_exp_diff hg₁_tr hg₁P, hg₁P, hg₂P⟩
  obtain ⟨P₁, hP₁_nc, hf₁P, hdf₂P⟩ :=
    hdecomp hf₁.1 hf₁_diff hf₁.2 hf₂_diff hf₂.2 heq₁
  obtain ⟨P₂, hP₂_nc, hf₂P, hdf₁P⟩ :=
    hdecomp hf₂.1 hf₂_diff hf₂.2 hf₁_diff hf₁.2 heq₂
  have hcompat₁ (z : Fin n → ℂ) :
      κ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₁) *
        (Complex.exp (MvPolynomial.eval z P₁) + Complex.exp (-MvPolynomial.eval z P₁)) =
      κ * (r₂ * Complex.exp (MvPolynomial.eval z P₂) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₂)) + T₂ := by
    rw [← firstPartial_exp_sub_exp P₁ κ T₁ z, ← funext hf₁P, hdf₁P z]
  have hcompat₂ (z : Fin n → ℂ) :
      κ * MvPolynomial.eval z (MvPolynomial.pderiv 0 P₂) *
        (Complex.exp (MvPolynomial.eval z P₂) + Complex.exp (-MvPolynomial.eval z P₂)) =
      κ * (r₂ * Complex.exp (MvPolynomial.eval z P₁) -
        r₁ * Complex.exp (-MvPolynomial.eval z P₁)) + T₂ := by
    rw [← firstPartial_exp_sub_exp P₂ κ T₁ z, ← funext hf₂P, hdf₂P z]
  obtain ⟨hsum₁, hdich₁⟩ := pde_unit_sum_step hr₁ hr₂ hκ hP₂_nc hcompat₁
  obtain ⟨_, hdich₂⟩ := pde_unit_sum_step hr₁ hr₂ hκ hP₁_nc hcompat₂
  rcases hdich₁ with ⟨hu₁, w₁, hw₁⟩ | ⟨hu₁, w₁, hw₁⟩ <;>
    rcases hdich₂ with ⟨hu₂, w₂, hw₂⟩ | ⟨hu₂, w₂, hw₂⟩
  · -- Case D: P₁ + P₂ = C w₁ and P₂ + P₁ = C w₂
    obtain ⟨⟨c₁, hc₁⟩, _⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const one_ne_zero hu₁
    have hp₂_eq : P₂ = MvPolynomial.C w₁ - P₁ := eq_sub_of_add_eq' hw₁
    have hpderiv₂ : MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₂ = -MvPolynomial.C c₁ := by
      rw [hp₂_eq, map_sub, MvPolynomial.pderiv_C, zero_sub, mul_neg, hc₁]
    have hw_eq : w₂ = w₁ := by
      have h1 := congr_arg (MvPolynomial.eval 0) hw₁
      have h2 := congr_arg (MvPolynomial.eval 0) hw₂
      simp only [map_add, MvPolynomial.eval_C] at h1 h2
      linear_combination h1 - h2
    have hev₁ := hu₁ 0
    have hev₂ := hu₂ 0
    rw [hc₁, hw₁, MvPolynomial.eval_C, MvPolynomial.eval_C] at hev₁
    rw [hpderiv₂, hw₂, hw_eq, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_C] at hev₂
    exact zero_ne_one (by linear_combination (hev₁ + hev₂) / 2 : (0 : ℂ) = 1)
  · -- Case C: P₁ + P₂ = C w₁ and P₁ - P₂ = C w₂
    refine hP₁_nc ⟨(w₁ + w₂) / 2, MvPolynomial.funext fun z ↦ ?_⟩
    have h1 := congr_arg (MvPolynomial.eval z) hw₁
    have h2 := congr_arg (MvPolynomial.eval z) hw₂
    simp only [map_add, map_sub, MvPolynomial.eval_C] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2
  · -- Case B: P₂ - P₁ = C w₁ and P₂ + P₁ = C w₂
    refine hP₂_nc ⟨(w₁ + w₂) / 2, MvPolynomial.funext fun z ↦ ?_⟩
    have h1 := congr_arg (MvPolynomial.eval z) hw₁
    have h2 := congr_arg (MvPolynomial.eval z) hw₂
    simp only [map_add, map_sub, MvPolynomial.eval_C] at h1 h2 ⊢
    linear_combination (h1 + h2) / 2
  · -- Case A: P₂ - P₁ = C w₁ and P₁ - P₂ = C w₂
    obtain ⟨⟨c₁, hc₁⟩, _⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const one_ne_zero hu₁
    have hp₂_eq : P₂ = MvPolynomial.C w₁ + P₁ := by linear_combination hw₁
    have hpderiv₂ : MvPolynomial.C (-1 / r₁) * MvPolynomial.pderiv 0 P₂ = MvPolynomial.C c₁ := by
      rw [hp₂_eq, map_add, MvPolynomial.pderiv_C, zero_add, hc₁]
    have hw_eq : w₂ = -w₁ := by
      have h1 := congr_arg (MvPolynomial.eval 0) hw₁
      have h2 := congr_arg (MvPolynomial.eval 0) hw₂
      simp only [map_sub, MvPolynomial.eval_C] at h1 h2
      linear_combination -(h1 + h2)
    have hev₂ := hu₂ 0
    rw [hpderiv₂, hw₂, hw_eq, MvPolynomial.eval_C, MvPolynomial.eval_C] at hev₂
    have hrem (z : Fin n → ℂ) :
        MvPolynomial.eval z (MvPolynomial.C (T₂ / (κ * r₁))) *
          Complex.exp (MvPolynomial.eval z (-P₂)) = -(1 + r₂ / r₁) := by
      have hz := hsum₁ z
      rw [hu₁ z, hc₁] at hz
      simp only [map_add, map_neg, MvPolynomial.eval_C] at hz ⊢
      have hdiff_z : MvPolynomial.eval z P₁ - MvPolynomial.eval z P₂ = -w₁ := by
        have h := congr_arg (MvPolynomial.eval z) hw₁
        simp only [map_sub, MvPolynomial.eval_C] at h
        linear_combination -h
      have hexp_mul : Complex.exp (MvPolynomial.eval z P₁ + MvPolynomial.eval z P₂) *
          Complex.exp (-MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₂) =
          Complex.exp (-w₁) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; linear_combination hdiff_z
      have hexp_inv : Complex.exp (MvPolynomial.eval z P₂) *
          Complex.exp (-MvPolynomial.eval z P₂) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hmul := congr_arg
        (fun x ↦ x * Complex.exp (-MvPolynomial.eval z P₂) *
          Complex.exp (-MvPolynomial.eval z P₂))
        (sub_eq_zero.mpr hz)
      have hsimp : (c₁ * Complex.exp (MvPolynomial.eval z P₁ + MvPolynomial.eval z P₂) + 1 -
          (-(r₂ / r₁) * Complex.exp (MvPolynomial.eval z P₂) + -(T₂ / (κ * r₁))) *
            Complex.exp (MvPolynomial.eval z P₂) - 1) *
          Complex.exp (-MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₂) =
          c₁ * (Complex.exp (MvPolynomial.eval z P₁ + MvPolynomial.eval z P₂) *
            Complex.exp (-MvPolynomial.eval z P₂) * Complex.exp (-MvPolynomial.eval z P₂)) +
          r₂ / r₁ * (Complex.exp (MvPolynomial.eval z P₂) *
            Complex.exp (-MvPolynomial.eval z P₂)) ^ 2 +
          (T₂ / (κ * r₁) * Complex.exp (-MvPolynomial.eval z P₂)) *
            (Complex.exp (MvPolynomial.eval z P₂) *
              Complex.exp (-MvPolynomial.eval z P₂)) := by ring
      rw [hsimp, zero_mul, zero_mul, hexp_mul, hexp_inv, hev₂] at hmul
      linear_combination hmul
    have hr_sum_zero : r₁ + r₂ = 0 := by
      by_contra hnr
      have hne1 : -(1 + r₂ / r₁) ≠ 0 := by
        rw [neg_ne_zero]
        intro h1
        exact hnr (by field_simp [hr₁] at h1; linear_combination h1)
      obtain ⟨_, b', hb'⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const hne1 hrem
      exact hP₂_nc ⟨-b', by
        calc P₂ = -(-P₂) := (neg_neg P₂).symm
          _ = MvPolynomial.C (-b') := by rw [hb', map_neg]⟩
    rw [hsum_r] at hr_sum_zero
    exact div_ne_zero (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hα) hb hr_sum_zero

/-! ### 2. Partial Differential-Difference System (`theorem_3_3`) -/

private noncomputable def shiftMvPoly {n : ℕ} (c : Fin n → ℂ)
    (P : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℂ :=
  MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (c j)) P

private lemma eval_shiftMvPoly {n : ℕ} (c z : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval z (shiftMvPoly c P) = MvPolynomial.eval (z + c) P := by
  have hcomp : (MvPolynomial.aeval z).comp
      (MvPolynomial.aeval (fun j ↦ MvPolynomial.X j + MvPolynomial.C (c j))) =
      MvPolynomial.aeval (fun j ↦ z j + c j) := by
    apply MvPolynomial.algHom_ext; intro j; simp
  exact AlgHom.congr_fun hcomp P

private lemma not_const_shiftMvPoly {n : ℕ} (c : Fin n → ℂ) {P : MvPolynomial (Fin n) ℂ}
    (hP : ¬ ∃ w : ℂ, P = MvPolynomial.C w) :
    ¬ ∃ w : ℂ, shiftMvPoly c P = MvPolynomial.C w := by
  rintro ⟨w, hw⟩
  refine hP ⟨w, MvPolynomial.funext fun z ↦ ?_⟩
  have hz := congr_arg (MvPolynomial.eval (z - c)) hw
  rw [eval_shiftMvPoly, sub_add_cancel, MvPolynomial.eval_C] at hz
  simpa only [MvPolynomial.eval_C] using hz

private lemma isTranscendentalEntire_shift {n : ℕ} {f : (Fin n → ℂ) → ℂ} (c : Fin n → ℂ)
    (htr : IsTranscendentalEntire f) : IsTranscendentalEntire (fun z ↦ f (z + c)) := by
  rw [isTranscendentalEntire_iff] at htr ⊢
  refine ⟨htr.1.comp (differentiable_id.add (differentiable_const c)), ?_⟩
  rintro ⟨Q, hQ⟩
  refine htr.2 ⟨shiftMvPoly (-c) Q, fun z ↦ ?_⟩
  rw [eval_shiftMvPoly, ← hQ (z + -c), neg_add_cancel_right]

private lemma firstPartial_cos_sin_mvPolynomial {n : ℕ} [NeZero n]
    (P : MvPolynomial (Fin n) ℂ) (D₁₁ D₁₂ T₁ : ℂ) (z : Fin n → ℂ) :
    firstPartial (fun w ↦ D₁₁ * Complex.cos (MvPolynomial.eval w P) -
      D₁₂ * Complex.sin (MvPolynomial.eval w P) + T₁) z =
      (-D₁₁ * Complex.sin (MvPolynomial.eval z P) -
        D₁₂ * Complex.cos (MvPolynomial.eval z P)) *
        MvPolynomial.eval z (MvPolynomial.pderiv 0 P) := by
  have hdP := MvPolynomial.differentiable_eval P z
  have hdc : DifferentiableAt ℂ (fun w ↦ Complex.cos (MvPolynomial.eval w P)) z :=
    Complex.differentiable_cos.differentiableAt.comp z hdP
  have hds : DifferentiableAt ℂ (fun w ↦ Complex.sin (MvPolynomial.eval w P)) z :=
    Complex.differentiable_sin.differentiableAt.comp z hdP
  have hd1 : DifferentiableAt ℂ (fun w ↦ D₁₁ * Complex.cos (MvPolynomial.eval w P)) z :=
    hdc.const_mul D₁₁
  have hd2 : DifferentiableAt ℂ (fun w ↦ D₁₂ * Complex.sin (MvPolynomial.eval w P)) z :=
    hds.const_mul D₁₂
  rw [firstPartial_add
      (f := fun w ↦
        D₁₁ * Complex.cos (MvPolynomial.eval w P) - D₁₂ * Complex.sin (MvPolynomial.eval w P))
      (g := fun _ ↦ T₁) (hd1.sub hd2) (differentiableAt_const T₁),
    firstPartial_const, add_zero, firstPartial_sub hd1 hd2, firstPartial_const_mul D₁₁ hdc,
    firstPartial_const_mul D₁₂ hds, firstPartial_cos_comp hdP, firstPartial_sin_comp hdP,
    firstPartial_mvPolynomial_eval]
  ring

private lemma pde_diff_unit_sum_step {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {h₁ h₂ : MvPolynomial (Fin n) ℂ} {R₂₁ R₂₂ R₂₃ R₂₄ : ℂ}
    (hR₂₁ : R₂₁ ≠ 0) (hR₂₂ : R₂₂ ≠ 0) (hR₂₃ : R₂₃ ≠ 0)
    (hh₂ : ¬ ∃ w : ℂ, h₂ = MvPolynomial.C w)
    (hsum : ∀ z : Fin n → ℂ,
      R₂₁ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) *
        Complex.exp (I * (MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂)) +
      R₂₂ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) *
        Complex.exp (I * (MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁)) -
      (R₂₃ * Complex.exp (I * MvPolynomial.eval (z + c) h₂) + R₂₄) *
        Complex.exp (I * MvPolynomial.eval (z + c) h₂) = 1) :
    (((∀ z, MvPolynomial.eval z (MvPolynomial.C R₂₁ * MvPolynomial.pderiv 0 h₁) *
          Complex.exp (MvPolynomial.eval z (MvPolynomial.C I * (h₁ + shiftMvPoly c h₂))) = 1) ∧
        ∃ ξ : ℂ, ∀ z, MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂ = ξ) ∨
      ((∀ z, MvPolynomial.eval z (MvPolynomial.C R₂₂ * MvPolynomial.pderiv 0 h₁) *
          Complex.exp (MvPolynomial.eval z (MvPolynomial.C I * (shiftMvPoly c h₂ - h₁))) = 1) ∧
        ∃ ξ : ℂ, ∀ z, MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁ = ξ)) := by
  let H : MvPolynomial (Fin n) ℂ := shiftMvPoly c h₂
  have hH_nc : ¬ ∃ w : ℂ, H = MvPolynomial.C w := not_const_shiftMvPoly c hh₂
  have hpderiv_ne : MvPolynomial.pderiv 0 h₁ ≠ 0 := by
    intro hp0
    let Qs : Fin 3 → MvPolynomial (Fin n) ℂ :=
      ![0, MvPolynomial.C I * H, MvPolynomial.C (2 * I) * H]
    let Ps : Fin 3 → MvPolynomial (Fin n) ℂ := ![1, MvPolynomial.C R₂₄, MvPolynomial.C R₂₃]
    have hmul_nc {k : ℂ} (hk : k ≠ 0) : ¬ ∃ w : ℂ, MvPolynomial.C k * H = MvPolynomial.C w := by
      rintro ⟨w, hw⟩
      refine hH_nc ⟨k⁻¹ * w, ?_⟩
      calc H = MvPolynomial.C k⁻¹ * (MvPolynomial.C k * H) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul]
        _ = MvPolynomial.C (k⁻¹ * w) := by rw [hw, ← map_mul]
    have hQs : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ j ∈ Finset.univ, i ≠ j →
        ¬ ∃ w : ℂ, Qs i - Qs j = MvPolynomial.C w := by
      intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change ¬ ∃ w, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * H = MvPolynomial.C w
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C I * H =
          MvPolynomial.C (-I) * H by rw [zero_sub, map_neg, neg_mul]]
        exact hmul_nc (neg_ne_zero.mpr I_ne_zero)
      · change ¬ ∃ w, (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (2 * I) * H = MvPolynomial.C w
        rw [show (0 : MvPolynomial (Fin n) ℂ) - MvPolynomial.C (2 * I) * H =
          MvPolynomial.C (-(2 * I)) * H by rw [zero_sub, map_neg, neg_mul]]
        exact hmul_nc (neg_ne_zero.mpr (mul_ne_zero two_ne_zero I_ne_zero))
      · simpa [Qs] using hmul_nc I_ne_zero
      · exact absurd rfl hij
      · change ¬ ∃ w, MvPolynomial.C I * H - MvPolynomial.C (2 * I) * H = MvPolynomial.C w
        rw [show MvPolynomial.C I * H - MvPolynomial.C (2 * I) * H =
          MvPolynomial.C (-I) * H by rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact hmul_nc (neg_ne_zero.mpr I_ne_zero)
      · simpa [Qs] using hmul_nc (mul_ne_zero two_ne_zero I_ne_zero)
      · change ¬ ∃ w, MvPolynomial.C (2 * I) * H - MvPolynomial.C I * H = MvPolynomial.C w
        rw [show MvPolynomial.C (2 * I) * H - MvPolynomial.C I * H =
          MvPolynomial.C I * H by rw [← sub_mul, ← map_sub]; congr 2; ring]
        exact hmul_nc I_ne_zero
      · exact absurd rfl hij
    have hsum3 (z : Fin n → ℂ) :
        ∑ k : Fin 3, MvPolynomial.eval z (Ps k) * Complex.exp (MvPolynomial.eval z (Qs k)) = 0 := by
      have hz := hsum z
      simp only [hp0, map_zero, mul_zero, zero_mul, zero_add, zero_sub] at hz
      rw [Fin.sum_univ_three]
      simp only [Ps, Qs, H, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        map_one, map_zero, map_mul, MvPolynomial.eval_C, eval_shiftMvPoly, Complex.exp_zero,
        mul_one]
      have hexp2 : Complex.exp (2 * I * MvPolynomial.eval (z + c) h₂) =
          Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) := by
        rw [← Complex.exp_add]; ring_nf
      rw [hexp2]
      linear_combination -hz
    have h0 := eq_zero_of_sum_mvPolynomial_mul_exp_eq_zero Finset.univ Ps Qs hQs hsum3 0
      (Finset.mem_univ 0)
    simpa [Ps] using congr_arg (MvPolynomial.eval 0) h0
  have hP₁_ne : MvPolynomial.C R₂₁ * MvPolynomial.pderiv 0 h₁ ≠ 0 := fun h0 ↦ hpderiv_ne <| by
    calc MvPolynomial.pderiv 0 h₁
        = MvPolynomial.C R₂₁⁻¹ * (MvPolynomial.C R₂₁ * MvPolynomial.pderiv 0 h₁) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hR₂₁, map_one, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hP₂_ne : MvPolynomial.C R₂₂ * MvPolynomial.pderiv 0 h₁ ≠ 0 := fun h0 ↦ hpderiv_ne <| by
    calc MvPolynomial.pderiv 0 h₁
        = MvPolynomial.C R₂₂⁻¹ * (MvPolynomial.C R₂₂ * MvPolynomial.pderiv 0 h₁) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hR₂₂, map_one, one_mul]
      _ = 0 := by rw [h0, mul_zero]
  have hdich := unit_sum_exp_mvPolynomial_dichotomy
    (P₁ := MvPolynomial.C R₂₁ * MvPolynomial.pderiv 0 h₁)
    (P₂ := MvPolynomial.C R₂₂ * MvPolynomial.pderiv 0 h₁)
    (Q₁ := MvPolynomial.C I * (h₁ + H)) (Q₂ := MvPolynomial.C I * (H - h₁))
    (H := H) (c₃ := R₂₃) (c₄ := R₂₄) hP₁_ne hP₂_ne hR₂₃ hH_nc fun z ↦ by
      simpa only [H, map_mul, map_add, map_sub, MvPolynomial.eval_C, eval_shiftMvPoly] using hsum z
  rcases hdich with ⟨hu₁, w, hw⟩ | ⟨hu₂, w, hw⟩
  · refine Or.inl ⟨hu₁, -I * w, fun z ↦ ?_⟩
    have hz := congr_arg (MvPolynomial.eval z) hw
    simp only [H, map_mul, map_add, MvPolynomial.eval_C, eval_shiftMvPoly] at hz
    linear_combination -I * hz + (MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂) * I_sq
  · refine Or.inr ⟨hu₂, -I * w, fun z ↦ ?_⟩
    have hz := congr_arg (MvPolynomial.eval z) hw
    simp only [H, map_mul, map_sub, MvPolynomial.eval_C, eval_shiftMvPoly] at hz
    linear_combination -I * hz + (MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁) * I_sq

private lemma shiftT2_eq_zero_of_exp_eq_const {n : ℕ} {c : Fin n → ℂ}
    {ε a α b β γ C K : ℂ} {h : MvPolynomial (Fin n) ℂ}
    (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0)
    (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    (hh : ¬ ∃ w : ℂ, h = MvPolynomial.C w)
    (heq : ∀ z : Fin n → ℂ,
      ratioR24Signed ε a α b β γ C * Complex.exp (-I * MvPolynomial.eval (z + c) h) = K) :
    K = 0 ∧ shiftT2 a α b β γ = 0 := by
  have hR₂₄ : ratioR24Signed ε a α b β γ C = 0 := by
    by_contra hne
    have hmul (z : Fin n → ℂ) :
        MvPolynomial.eval z (MvPolynomial.C K) *
          Complex.exp (MvPolynomial.eval z (MvPolynomial.C I * shiftMvPoly c h)) =
          ratioR24Signed ε a α b β γ C := by
      simp only [map_mul, MvPolynomial.eval_C, eval_shiftMvPoly]
      rw [← heq z, mul_assoc, ← Complex.exp_add,
        show -I * MvPolynomial.eval (z + c) h + I * MvPolynomial.eval (z + c) h = 0 by ring,
        Complex.exp_zero, mul_one]
    obtain ⟨_, w, hw⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const hne hmul
    refine not_const_shiftMvPoly c hh ⟨-I * w, ?_⟩
    apply MvPolynomial.funext; intro z
    have hz := congr_arg (MvPolynomial.eval z) hw
    simp only [map_mul, MvPolynomial.eval_C] at hz ⊢
    linear_combination -I * hz + MvPolynomial.eval z (shiftMvPoly c h) * I_sq
  have hK0 : K = 0 := by
    have h0 := heq 0; rw [hR₂₄, zero_mul] at h0; exact h0.symm
  have hEm := I_mul_coeffE11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
  rw [ratioR24Signed_def, div_eq_zero_iff] at hR₂₄
  have h2I : 2 * I * shiftT2 a α b β γ = 0 := hR₂₄.resolve_right hEm
  exact ⟨hK0, (mul_eq_zero.mp h2I).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)⟩

/-- **Signed classification for general quadratic PDE-difference systems**: for `[NeZero n]`,
`c ≠ 0`, `ε ^ 2 = 1`, and parameters satisfying `a * b ≠ 0`, `companionDet a α b β γ C ≠ 0`,
`α ^ 2 ≠ 0`, `α ^ 2 ≠ a * b`, and `symEigenDiscr a α b ≠ 0`, any pair of finite-order
transcendental entire solutions `(f₁, f₂)` to
`quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0` and
`quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0` forces `shiftT2 a α b β γ = 0` and
takes one of the two signed trigonometric-polynomial forms with `c`-periodic `z₀`-independent
polynomial phase `Ψ`. -/
theorem theorem_3_3Signed {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) :
    shiftT2 a α b β γ = 0 ∧
      ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
        a_lin 0 ≠ 0 ∧
        IsShiftPeriodicPoly c Ψ ∧
        MvPolynomial.pderiv 0 Ψ = 0 ∧
        (a_lin 0) ^ 2 = ratioR23Signed ε a α b β γ C /
          (ratioR21Signed ε a α b β γ C * ratioR22Signed ε a α b β γ C) ∧
        (((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
          Complex.exp (2 * I * linearForm a_lin c) = ratioR21Signed ε a α b β γ C /
            (ratioR22Signed ε a α b β γ C * ratioR23Signed ε a α b β γ C) ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23Signed ε a α b β γ C ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C) ∨
        ((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = -ratioR22Signed ε a α b β γ C /
            (ratioR21Signed ε a α b β γ C * ratioR23Signed ε a α b β γ C) ∧
          Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
          -ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C ∧
          -ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C)) := by
  rw [isFiniteOrderTranscendentalEntire_iff] at hf₁ hf₂
  have hf₁_diff : Differentiable ℂ f₁ := (isTranscendentalEntire_iff.mp hf₁.1).1
  have hf₂_diff : Differentiable ℂ f₂ := (isTranscendentalEntire_iff.mp hf₂.1).1
  let D₁₁ := coeffD11Signed ε a α b β γ C
  let D₁₂ := coeffD12Signed ε a α b β γ C
  let E₁₁ := coeffE11Signed ε a α b β γ C
  let E₁₂ := coeffE12Signed ε a α b β γ C
  let T₁ := shiftT1 a α b β γ
  let T₂ := shiftT2 a α b β γ
  let R₂₁ := ratioR21Signed ε a α b β γ C
  let R₂₂ := ratioR22Signed ε a α b β γ C
  let R₂₃ := ratioR23Signed ε a α b β γ C
  let R₂₄ := ratioR24Signed ε a α b β γ C
  have hR₂₁ := ratioR21Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hR₂₂ := ratioR22Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hR₂₃ := ratioR23Signed_ne_zero hab hΔ hα0 hαab hsym hε
  have hcirc {g₁ g₂ : (Fin n → ℂ) → ℂ}
      (hg₁_tr : IsTranscendentalEntire g₁) (hg₁_diff : Differentiable ℂ g₁)
      (hg₁_ord : IsFiniteSCVOrder g₁) (hg₂_diff : Differentiable ℂ g₂)
      (hg₂_ord : IsFiniteSCVOrder g₂)
      (hg_eq : ∀ z, quadPoly a α b β γ C (g₁ (z + c)) (firstPartial g₂ z) = 0) :
      ∃ h : MvPolynomial (Fin n) ℂ, (¬ ∃ w : ℂ, h = MvPolynomial.C w) ∧
        (∀ z, g₁ (z + c) = D₁₁ * Complex.cos (MvPolynomial.eval z h) -
          D₁₂ * Complex.sin (MvPolynomial.eval z h) + T₁) ∧
        (∀ z, firstPartial g₂ z = E₁₁ * Complex.cos (MvPolynomial.eval z h) +
          E₁₂ * Complex.sin (MvPolynomial.eval z h) + T₂) := by
    let u : (Fin n → ℂ) → ℂ := fun z ↦
      circularCoordUSigned ε a α b β γ C (g₁ (z + c)) (firstPartial g₂ z)
    let v : (Fin n → ℂ) → ℂ := fun z ↦
      circularCoordVSigned ε a α b β γ C (g₁ (z + c)) (firstPartial g₂ z)
    let qA := csqrt (quadDiscr a α b * eigASigned ε a α b / (-companionDet a α b β γ C))
    let qB := csqrt (quadDiscr a α b * eigBSigned ε a α b / (-companionDet a α b β γ C))
    have hgs_diff : Differentiable ℂ (fun z ↦ g₁ (z + c)) :=
      hg₁_diff.comp (differentiable_id.add (differentiable_const c))
    have hgs_ord : IsFiniteSCVOrder (fun z ↦ g₁ (z + c)) := hg₁_ord.shift hg₁_diff c
    have hdg₂_diff := differentiable_firstPartial hg₂_diff
    have hdg₂_ord := hg₂_ord.firstPartial hg₂_diff
    have hs₁_diff : Differentiable ℂ (fun z ↦ g₁ (z + c) - T₁) :=
      hgs_diff.sub (differentiable_const T₁)
    have hs₁_ord : IsFiniteSCVOrder (fun z ↦ g₁ (z + c) - T₁) :=
      hgs_ord.sub hgs_diff (differentiable_const T₁) (isFiniteSCVOrder_const T₁)
    have hs₂_diff : Differentiable ℂ (fun z ↦ firstPartial g₂ z - T₂) :=
      hdg₂_diff.sub (differentiable_const T₂)
    have hs₂_ord : IsFiniteSCVOrder (fun z ↦ firstPartial g₂ z - T₂) :=
      hdg₂_ord.sub hdg₂_diff (differentiable_const T₂) (isFiniteSCVOrder_const T₂)
    have hu_eq : u = fun z ↦ qA * (xi1Signed ε a α b * (g₁ (z + c) - T₁) +
        eta1Signed ε a α b * (firstPartial g₂ z - T₂)) := by
      ext z; exact circularCoordUSigned_def ε a α b β γ C (g₁ (z + c)) (firstPartial g₂ z)
    have hv_eq : v = fun z ↦ qB * (-eta1Signed ε a α b * (g₁ (z + c) - T₁) +
        xi1Signed ε a α b * (firstPartial g₂ z - T₂)) := by
      ext z; exact circularCoordVSigned_def ε a α b β γ C (g₁ (z + c)) (firstPartial g₂ z)
    have hu_diff : Differentiable ℂ u := by
      rw [hu_eq]
      exact ((hs₁_diff.const_mul _).add (hs₂_diff.const_mul _)).const_mul qA
    have hv_diff : Differentiable ℂ v := by
      rw [hv_eq]
      exact ((hs₁_diff.const_mul _).add (hs₂_diff.const_mul _)).const_mul qB
    have hu_ord : IsFiniteSCVOrder u := by
      rw [hu_eq]
      exact ((hs₁_ord.const_mul hs₁_diff _).add (hs₁_diff.const_mul _) (hs₂_diff.const_mul _)
        (hs₂_ord.const_mul hs₂_diff _)).const_mul
        ((hs₁_diff.const_mul _).add (hs₂_diff.const_mul _)) qA
    have hv_ord : IsFiniteSCVOrder v := by
      rw [hv_eq]
      exact ((hs₁_ord.const_mul hs₁_diff _).add (hs₁_diff.const_mul _) (hs₂_diff.const_mul _)
        (hs₂_ord.const_mul hs₂_diff _)).const_mul
        ((hs₁_diff.const_mul _).add (hs₂_diff.const_mul _)) qB
    have hsq (z : Fin n → ℂ) : u z ^ 2 + v z ^ 2 = 1 :=
      (circular_coords_specSigned hΔ hα0 hαab hsym hε (g₁ (z + c)) (firstPartial g₂ z)).2.2.mp
        (hg_eq z)
    obtain ⟨h, huh, hvh⟩ :=
      exists_mvPolynomial_cos_sin_of_sq_add_sq_eq_one hu_diff hv_diff hu_ord hv_ord hsq
    have hg₁h (z : Fin n → ℂ) : g₁ (z + c) = D₁₁ * Complex.cos (MvPolynomial.eval z h) -
        D₁₂ * Complex.sin (MvPolynomial.eval z h) + T₁ := by
      have hf := (circular_coords_specSigned hΔ hα0 hαab hsym hε (g₁ (z + c))
        (firstPartial g₂ z)).1
      change g₁ (z + c) = D₁₁ * u z - D₁₂ * v z + T₁ at hf
      rw [hf, huh z, hvh z]
    have hg₂h (z : Fin n → ℂ) : firstPartial g₂ z = E₁₁ * Complex.cos (MvPolynomial.eval z h) +
        E₁₂ * Complex.sin (MvPolynomial.eval z h) + T₂ := by
      have hg := (circular_coords_specSigned hΔ hα0 hαab hsym hε (g₁ (z + c))
        (firstPartial g₂ z)).2.1
      change firstPartial g₂ z = E₁₁ * u z + E₁₂ * v z + T₂ at hg
      rw [hg, huh z, hvh z]
    have hh_nc : ¬ ∃ w : ℂ, h = MvPolynomial.C w :=
      not_exists_eq_C_of_isTranscendentalEntire_cos_sin (isTranscendentalEntire_shift c hg₁_tr)
        fun z ↦ by rw [hg₁h z, sub_eq_add_neg, neg_mul_eq_neg_mul]
    exact ⟨h, hh_nc, hg₁h, hg₂h⟩
  obtain ⟨h₁, hh₁_nc, hf₁h, hdf₂h⟩ := hcirc hf₁.1 hf₁_diff hf₁.2 hf₂_diff hf₂.2 heq₁
  obtain ⟨h₂, hh₂_nc, hf₂h, hdf₁h⟩ := hcirc hf₂.1 hf₂_diff hf₂.2 hf₁_diff hf₁.2 heq₂
  have hsum₁ (z : Fin n → ℂ) :
      R₂₁ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) *
        Complex.exp (I * (MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂)) +
      R₂₂ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) *
        Complex.exp (I * (MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁)) -
      (R₂₃ * Complex.exp (I * MvPolynomial.eval (z + c) h₂) + R₂₄) *
        Complex.exp (I * MvPolynomial.eval (z + c) h₂) = 1 := by
    refine (deriv_trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
      (MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁))
      (MvPolynomial.eval z h₁) (MvPolynomial.eval (z + c) h₂)).mp ?_
    rw [← firstPartial_cos_sin_mvPolynomial h₁ D₁₁ D₁₂ T₁ z, ← funext hf₁h,
      firstPartial_shift hf₁_diff c z, hdf₁h (z + c)]
  have hsum₂ (z : Fin n → ℂ) :
      R₂₁ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₂) *
        Complex.exp (I * (MvPolynomial.eval z h₂ + MvPolynomial.eval (z + c) h₁)) +
      R₂₂ * MvPolynomial.eval z (MvPolynomial.pderiv 0 h₂) *
        Complex.exp (I * (MvPolynomial.eval (z + c) h₁ - MvPolynomial.eval z h₂)) -
      (R₂₃ * Complex.exp (I * MvPolynomial.eval (z + c) h₁) + R₂₄) *
        Complex.exp (I * MvPolynomial.eval (z + c) h₁) = 1 := by
    refine (deriv_trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε
      (MvPolynomial.eval z (MvPolynomial.pderiv 0 h₂))
      (MvPolynomial.eval z h₂) (MvPolynomial.eval (z + c) h₁)).mp ?_
    rw [← firstPartial_cos_sin_mvPolynomial h₂ D₁₁ D₁₂ T₁ z, ← funext hf₂h,
      firstPartial_shift hf₂_diff c z, hdf₂h (z + c)]
  have hdich₁ := pde_diff_unit_sum_step hR₂₁ hR₂₂ hR₂₃ hh₂_nc hsum₁
  have hdich₂ := pde_diff_unit_sum_step hR₂₁ hR₂₂ hR₂₃ hh₁_nc hsum₂
  have hvec2 (z : Fin n → ℂ) : (z + c) + c = z + (2 : ℂ) • c := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rcases hdich₁ with ⟨hu₁, ξ₁, hξ₁⟩ | ⟨hu₁, ξ₁, hξ₁⟩ <;>
    rcases hdich₂ with ⟨hu₂, ξ₂, hξ₂⟩ | ⟨hu₂, ξ₂, hξ₂⟩
  · -- Case 4 (Branch ii): h₁(z) + h₂(z+c) = ξ₁ and h₂(z) + h₁(z+c) = ξ₂
    obtain ⟨⟨m₁, hm₁⟩, _⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const one_ne_zero hu₁
    let a₀ : ℂ := m₁ / R₂₁
    have hpderiv₁ : MvPolynomial.pderiv 0 h₁ = MvPolynomial.C a₀ := by
      dsimp [a₀]
      calc MvPolynomial.pderiv 0 h₁
          = MvPolynomial.C R₂₁⁻¹ * (MvPolynomial.C R₂₁ * MvPolynomial.pderiv 0 h₁) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hR₂₁, map_one, one_mul]
        _ = MvPolynomial.C (m₁ / R₂₁) := by rw [hm₁, ← map_mul, div_eq_inv_mul]
    have h2sub (z : Fin n → ℂ) :
        MvPolynomial.eval (z + (2 : ℂ) • c) h₁ - MvPolynomial.eval z h₁ = ξ₂ - ξ₁ := by
      have h1 := hξ₁ z
      have h2 := hξ₂ (z + c)
      rw [hvec2 z] at h2
      linear_combination h2 - h1
    obtain ⟨a_lin, Ψ, ha0_eq, hac_eq, hΨ_per, hΨ_pderiv, hh₁_decomp⟩ :=
      exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const hc hpderiv₁ h2sub
    have hΨ_sub (z : Fin n → ℂ) : MvPolynomial.eval (z - c) Ψ = MvPolynomial.eval z Ψ := by
      have h := hΨ_per (z - c); rw [sub_add_cancel] at h; exact h.symm
    have hh₁_eval (z : Fin n → ℂ) :
        MvPolynomial.eval z h₁ = linearForm a_lin z + MvPolynomial.eval z Ψ := by
      rw [hh₁_decomp]; simp [linearForm_def]
    let b₁ : ℂ := 0
    let b₂ : ℂ := -(ξ₁ + linearForm a_lin c)
    have hh₂_eval (z : Fin n → ℂ) :
        MvPolynomial.eval z h₂ = -linearForm a_lin z - MvPolynomial.eval z Ψ - b₂ := by
      have h := hξ₁ (z - c)
      rw [sub_add_cancel, hh₁_eval (z - c), linearForm_sub, hΨ_sub z] at h
      dsimp [b₂]; linear_combination h
    have hh₂_poly : h₂ = -(∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) - Ψ -
        MvPolynomial.C b₂ := by
      apply MvPolynomial.funext; intro z
      rw [hh₂_eval z]; simp [linearForm_def]
    have hL_pderiv : MvPolynomial.pderiv 0
        (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) =
        MvPolynomial.C (a_lin 0) := by
      have hp := congr_arg (MvPolynomial.pderiv (0 : Fin n)) hh₁_decomp
      rw [hpderiv₁, map_add, hΨ_pderiv, add_zero, ← ha0_eq] at hp
      exact hp.symm
    have hpderiv₂ : MvPolynomial.pderiv 0 h₂ = MvPolynomial.C (-a_lin 0) := by
      rw [hh₂_poly, map_sub, map_sub, MvPolynomial.pderiv_C, sub_zero, hΨ_pderiv, sub_zero,
        map_neg, hL_pderiv, map_neg]
    have hsum_z1 (z : Fin n → ℂ) :
        MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂ =
          -linearForm a_lin c + b₁ - b₂ := by
      rw [hh₁_eval z, hh₂_eval (z + c), linearForm_add, isShiftPeriodicPoly_iff.mp hΨ_per z]
      dsimp [b₁]; ring
    have hsum_z2 (z : Fin n → ℂ) :
        MvPolynomial.eval z h₂ + MvPolynomial.eval (z + c) h₁ =
          linearForm a_lin c + b₁ - b₂ := by
      rw [hh₂_eval z, hh₁_eval (z + c), linearForm_add, isShiftPeriodicPoly_iff.mp hΨ_per z]
      dsimp [b₁]; ring
    have hr₁ : R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 := by
      have h := hu₁ 0
      simp only [map_mul, map_add, MvPolynomial.eval_C, eval_shiftMvPoly, hpderiv₁,
        ← ha0_eq] at h
      rwa [hsum_z1 0] at h
    have hr₂ : -R₂₁ * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 := by
      have h := hu₂ 0
      simp only [map_mul, map_add, MvPolynomial.eval_C, eval_shiftMvPoly, hpderiv₂] at h
      rw [hsum_z2 0] at h
      linear_combination h
    have ha0_ne : a_lin 0 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hr₁)
    have hrem₁ (z : Fin n → ℂ) :
        R₂₄ * Complex.exp (-I * MvPolynomial.eval (z + c) h₂) =
          R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) - R₂₃ := by
      have hz := hsum₁ z
      have hp1 : MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) = a_lin 0 := by
        rw [hpderiv₁, MvPolynomial.eval_C, ha0_eq]
      rw [hp1, hsum_z1 z, hr₁] at hz
      have hdiff_phase : MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁ =
          2 * MvPolynomial.eval (z + c) h₂ + (linearForm a_lin c - b₁ + b₂) := by
        linear_combination -(hsum_z1 z)
      rw [hdiff_phase] at hz
      have hexp_split : Complex.exp (I * (2 * MvPolynomial.eval (z + c) h₂ +
          (linearForm a_lin c - b₁ + b₂))) =
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hexp_inv : Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) = 1 := by
        rw [← Complex.exp_add, show I * MvPolynomial.eval (z + c) h₂ +
          -I * MvPolynomial.eval (z + c) h₂ = 0 by ring, Complex.exp_zero]
      rw [hexp_split] at hz
      have hmul := congr_arg
        (fun x ↦ x * Complex.exp (-I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂))
        (sub_eq_zero.mpr hz)
      have hsimp : (1 + R₂₂ * a_lin 0 * (Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂)) -
          (R₂₃ * Complex.exp (I * MvPolynomial.eval (z + c) h₂) + R₂₄) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) - 1) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) =
          (R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) - R₂₃) *
            (Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
              Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) ^ 2 -
          (R₂₄ * Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) *
            (Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
              Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) := by ring
      rw [hsimp, zero_mul, zero_mul, hexp_inv] at hmul
      linear_combination -hmul
    obtain ⟨hK₁, hT₂_zero⟩ :=
      shiftT2_eq_zero_of_exp_eq_const hab hΔ hα0 hαab hsym hε hh₂_nc hrem₁
    have hr₃ : R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = R₂₃ :=
      sub_eq_zero.mp hK₁
    have hexp_2Lc : Complex.exp (2 * I * linearForm a_lin c) = -1 := by
      have hprod : (-R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂))) *
          Complex.exp (2 * I * linearForm a_lin c) =
          -R₂₁ * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
      have hlhs : -R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = -1 := by
        linear_combination -hr₁
      rw [hlhs, hr₂] at hprod
      linear_combination -hprod
    have hr₄ : -R₂₂ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = R₂₃ := by
      have hrel : Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          Complex.exp (2 * I * linearForm a_lin c) *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_2Lc] at hrel
      linear_combination hr₃ - R₂₂ * a_lin 0 * hrel
    have ha0_sq : (a_lin 0) ^ 2 = R₂₃ / (R₂₁ * R₂₂) := by
      have hmul := congr_arg₂ (· * ·) hr₁ hr₃
      have hexp0 : (R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂))) *
          (R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂))) =
          (R₂₁ * R₂₂) * (a_lin 0) ^ 2 *
            (Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) *
              Complex.exp (I * (linearForm a_lin c - b₁ + b₂))) := by ring
      have he1 : Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 := by
        rw [← Complex.exp_add, show I * (-linearForm a_lin c + b₁ - b₂) +
          I * (linearForm a_lin c - b₁ + b₂) = 0 by ring, Complex.exp_zero]
      rw [hexp0, he1, mul_one, one_mul] at hmul
      exact eq_div_of_mul_eq (mul_ne_zero hR₂₁ hR₂₂) (by linear_combination hmul)
    have hexp_2b : Complex.exp (2 * I * (b₁ - b₂)) = -R₂₂ / (R₂₁ * R₂₃) := by
      have hrel : Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) =
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) *
            Complex.exp (2 * I * (b₁ - b₂)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h1 : R₂₁ * R₂₃ * Complex.exp (2 * I * (b₁ - b₂)) *
          (-R₂₂ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂))) =
          -R₂₂ * R₂₃ * (R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂))) := by
        rw [hrel]; ring
      rw [hr₄, hr₁, mul_one] at h1
      have h2 : Complex.exp (2 * I * (b₁ - b₂)) * (R₂₁ * R₂₃) = -R₂₂ :=
        mul_right_cancel₀ hR₂₃ (by linear_combination h1)
      exact eq_div_of_mul_eq (mul_ne_zero hR₂₁ hR₂₃) h2
    refine ⟨hT₂_zero, a_lin, Ψ, b₁, b₂, ha0_ne, hΨ_per, hΨ_pderiv, ha0_sq, Or.inr
      ⟨fun z ↦ ?_, fun z ↦ ?_, hexp_2b, hexp_2Lc, hr₁, hr₂, hr₃, hr₄⟩⟩
    · have hf := hf₁h (z - c)
      rw [sub_add_cancel, hh₁_eval (z - c), linearForm_sub, hΨ_sub z] at hf
      rw [hf, show linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁ =
        linearForm a_lin z - linearForm a_lin c + MvPolynomial.eval z Ψ by dsimp [b₁]; ring]
    · have hf := hf₂h (z - c)
      rw [sub_add_cancel, hh₂_eval (z - c), linearForm_sub, hΨ_sub z] at hf
      have hneg_phase : -((linearForm a_lin z - linearForm a_lin c)) - MvPolynomial.eval z Ψ - b₂ =
          -(linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) := by ring
      rw [hneg_phase, Complex.cos_neg, Complex.sin_neg] at hf
      linear_combination hf
  · -- Case 3: h₁(z) + h₂(z+c) = ξ₁ and h₁(z+c) - h₂(z) = ξ₂
    exfalso
    refine hh₁_nc ⟨(ξ₁ + ξ₂) / 2, eq_C_of_eval_shift_two_add_eq_const (c := c) fun z ↦ ?_⟩
    have h1 := hξ₁ z
    have h2 := hξ₂ (z + c)
    rw [hvec2 z] at h2
    linear_combination h1 + h2
  · -- Case 2: h₂(z+c) - h₁(z) = ξ₁ and h₂(z) + h₁(z+c) = ξ₂
    exfalso
    refine hh₂_nc ⟨(ξ₁ + ξ₂) / 2, eq_C_of_eval_shift_two_add_eq_const (c := c) fun z ↦ ?_⟩
    have h1 := hξ₁ (z + c)
    have h2 := hξ₂ z
    rw [hvec2 z] at h1
    linear_combination h1 + h2
  · -- Case 1 (Branch i): h₂(z+c) - h₁(z) = ξ₁ and h₁(z+c) - h₂(z) = ξ₂
    obtain ⟨⟨m₁, hm₁⟩, _⟩ := eq_C_of_mvPolynomial_mul_exp_eq_const one_ne_zero hu₁
    let a₀ : ℂ := m₁ / R₂₂
    have hpderiv₁ : MvPolynomial.pderiv 0 h₁ = MvPolynomial.C a₀ := by
      dsimp [a₀]
      calc MvPolynomial.pderiv 0 h₁
          = MvPolynomial.C R₂₂⁻¹ * (MvPolynomial.C R₂₂ * MvPolynomial.pderiv 0 h₁) := by
              rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hR₂₂, map_one, one_mul]
        _ = MvPolynomial.C (m₁ / R₂₂) := by rw [hm₁, ← map_mul, div_eq_inv_mul]
    have h2sub (z : Fin n → ℂ) :
        MvPolynomial.eval (z + (2 : ℂ) • c) h₁ - MvPolynomial.eval z h₁ = ξ₁ + ξ₂ := by
      have h1 := hξ₁ z
      have h2 := hξ₂ (z + c)
      rw [hvec2 z] at h2
      linear_combination h1 + h2
    obtain ⟨a_lin, Ψ, ha0_eq, _, hΨ_per, hΨ_pderiv, hh₁_decomp⟩ :=
      exists_linear_add_periodic_firstPartial_zero_of_eval_shift_two_sub_eq_const hc hpderiv₁ h2sub
    have hΨ_sub (z : Fin n → ℂ) : MvPolynomial.eval (z - c) Ψ = MvPolynomial.eval z Ψ := by
      have h := hΨ_per (z - c); rw [sub_add_cancel] at h; exact h.symm
    have hh₁_eval (z : Fin n → ℂ) :
        MvPolynomial.eval z h₁ = linearForm a_lin z + MvPolynomial.eval z Ψ := by
      rw [hh₁_decomp]; simp [linearForm_def]
    let b₁ : ℂ := 0
    let b₂ : ℂ := ξ₁ - linearForm a_lin c
    have hh₂_eval (z : Fin n → ℂ) :
        MvPolynomial.eval z h₂ = linearForm a_lin z + MvPolynomial.eval z Ψ + b₂ := by
      have h := hξ₁ (z - c)
      rw [sub_add_cancel, hh₁_eval (z - c), linearForm_sub, hΨ_sub z] at h
      dsimp [b₂]; linear_combination h
    have hh₂_poly : h₂ = (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ +
        MvPolynomial.C b₂ := by
      apply MvPolynomial.funext; intro z
      rw [hh₂_eval z]; simp [linearForm_def]
    have hpderiv₂ : MvPolynomial.pderiv 0 h₂ = MvPolynomial.C (a_lin 0) := by
      rw [hh₂_poly, map_add, MvPolynomial.pderiv_C, add_zero, ← hh₁_decomp, hpderiv₁, ha0_eq]
    have hdiff_z1 (z : Fin n → ℂ) :
        MvPolynomial.eval (z + c) h₂ - MvPolynomial.eval z h₁ =
          linearForm a_lin c - b₁ + b₂ := by
      rw [hh₂_eval (z + c), hh₁_eval z, linearForm_add, isShiftPeriodicPoly_iff.mp hΨ_per z]
      dsimp [b₁]; ring
    have hdiff_z2 (z : Fin n → ℂ) :
        MvPolynomial.eval (z + c) h₁ - MvPolynomial.eval z h₂ =
          linearForm a_lin c + b₁ - b₂ := by
      rw [hh₁_eval (z + c), hh₂_eval z, linearForm_add, isShiftPeriodicPoly_iff.mp hΨ_per z]
      dsimp [b₁]; ring
    have hr₁ : R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 := by
      have h := hu₁ 0
      simp only [map_mul, map_sub, MvPolynomial.eval_C, eval_shiftMvPoly, hpderiv₁,
        ← ha0_eq] at h
      rwa [hdiff_z1 0] at h
    have hr₂ : R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 := by
      have h := hu₂ 0
      simp only [map_mul, map_sub, MvPolynomial.eval_C, eval_shiftMvPoly, hpderiv₂] at h
      rwa [hdiff_z2 0] at h
    have ha0_ne : a_lin 0 ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hr₁)
    have hrem₁ (z : Fin n → ℂ) :
        R₂₄ * Complex.exp (-I * MvPolynomial.eval (z + c) h₂) =
          R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) - R₂₃ := by
      have hz := hsum₁ z
      have hp1 : MvPolynomial.eval z (MvPolynomial.pderiv 0 h₁) = a_lin 0 := by
        rw [hpderiv₁, MvPolynomial.eval_C, ha0_eq]
      rw [hp1, hdiff_z1 z, hr₁] at hz
      have hsum_phase : MvPolynomial.eval z h₁ + MvPolynomial.eval (z + c) h₂ =
          2 * MvPolynomial.eval (z + c) h₂ + (-linearForm a_lin c + b₁ - b₂) := by
        linear_combination -(hdiff_z1 z)
      rw [hsum_phase] at hz
      have hexp_split : Complex.exp (I * (2 * MvPolynomial.eval (z + c) h₂ +
          (-linearForm a_lin c + b₁ - b₂))) =
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have hexp_inv : Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) = 1 := by
        rw [← Complex.exp_add, show I * MvPolynomial.eval (z + c) h₂ +
          -I * MvPolynomial.eval (z + c) h₂ = 0 by ring, Complex.exp_zero]
      rw [hexp_split] at hz
      have hmul := congr_arg
        (fun x ↦ x * Complex.exp (-I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂))
        (sub_eq_zero.mpr hz)
      have hsimp : (R₂₁ * a_lin 0 * (Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂)) + 1 -
          (R₂₃ * Complex.exp (I * MvPolynomial.eval (z + c) h₂) + R₂₄) *
            Complex.exp (I * MvPolynomial.eval (z + c) h₂) - 1) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) *
          Complex.exp (-I * MvPolynomial.eval (z + c) h₂) =
          (R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) - R₂₃) *
            (Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
              Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) ^ 2 -
          (R₂₄ * Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) *
            (Complex.exp (I * MvPolynomial.eval (z + c) h₂) *
              Complex.exp (-I * MvPolynomial.eval (z + c) h₂)) := by ring
      rw [hsimp, zero_mul, zero_mul, hexp_inv] at hmul
      linear_combination -hmul
    obtain ⟨hK₁, hT₂_zero⟩ :=
      shiftT2_eq_zero_of_exp_eq_const hab hΔ hα0 hαab hsym hε hh₂_nc hrem₁
    have hr₃ : R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = R₂₃ :=
      sub_eq_zero.mp hK₁
    have hexp_2b : Complex.exp (2 * I * (b₁ - b₂)) = 1 := by
      have hprod : (R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂))) *
          Complex.exp (2 * I * (b₁ - b₂)) =
          R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) := by
        rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
      rw [hr₁, one_mul, hr₂] at hprod
      exact hprod
    have hr₄ : R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = R₂₃ := by
      have hrel : Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) =
          Complex.exp (2 * I * (b₁ - b₂)) *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp_2b, one_mul] at hrel
      rwa [← hrel]
    have ha0_sq : (a_lin 0) ^ 2 = R₂₃ / (R₂₁ * R₂₂) := by
      have hmul := congr_arg₂ (· * ·) hr₁ hr₃
      have hexp0 : (R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂))) *
          (R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂))) =
          (R₂₁ * R₂₂) * (a_lin 0) ^ 2 *
            (Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) *
              Complex.exp (I * (-linearForm a_lin c + b₁ - b₂))) := by ring
      have he1 : Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 := by
        rw [← Complex.exp_add, show I * (linearForm a_lin c - b₁ + b₂) +
          I * (-linearForm a_lin c + b₁ - b₂) = 0 by ring, Complex.exp_zero]
      rw [hexp0, he1, mul_one, one_mul] at hmul
      exact eq_div_of_mul_eq (mul_ne_zero hR₂₁ hR₂₂) (by linear_combination hmul)
    have hexp_2Lc : Complex.exp (2 * I * linearForm a_lin c) = R₂₁ / (R₂₂ * R₂₃) := by
      have hrel : Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) =
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) *
            Complex.exp (2 * I * linearForm a_lin c) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h1 : R₂₂ * R₂₃ * Complex.exp (2 * I * linearForm a_lin c) *
          (R₂₁ * a_lin 0 * Complex.exp (I * (-linearForm a_lin c - b₁ + b₂))) =
          R₂₁ * R₂₃ * (R₂₂ * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂))) := by
        rw [hrel]; ring
      rw [hr₄, hr₁, mul_one] at h1
      have h2 : Complex.exp (2 * I * linearForm a_lin c) * (R₂₂ * R₂₃) = R₂₁ :=
        mul_right_cancel₀ hR₂₃ (by linear_combination h1)
      exact eq_div_of_mul_eq (mul_ne_zero hR₂₂ hR₂₃) h2
    refine ⟨hT₂_zero, a_lin, Ψ, b₁, b₂, ha0_ne, hΨ_per, hΨ_pderiv, ha0_sq, Or.inl
      ⟨fun z ↦ ?_, fun z ↦ ?_, hexp_2b, hexp_2Lc, hr₁, hr₂, hr₃, hr₄⟩⟩
    · have hf := hf₁h (z - c)
      rw [sub_add_cancel, hh₁_eval (z - c), linearForm_sub, hΨ_sub z] at hf
      rw [hf, show linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁ =
        linearForm a_lin z - linearForm a_lin c + MvPolynomial.eval z Ψ by dsimp [b₁]; ring]
    · have hf := hf₂h (z - c)
      rw [sub_add_cancel, hh₂_eval (z - c), linearForm_sub, hΨ_sub z] at hf
      rw [hf, show linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂ =
        linearForm a_lin z - linearForm a_lin c + MvPolynomial.eval z Ψ + b₂ by ring]

/-- **Canonical `+`-branch classification for general quadratic PDE-difference systems**:
characterizes finite-order transcendental entire solutions `(f₁, f₂)` to the general quadratic
partial differential-difference system on `Fin n → ℂ` (`[NeZero n]`) under `c ≠ 0`, `ab ≠ 0`,
`Δ ≠ 0`, `α^2 ≠ 0, ab`, and `symEigenDiscr a α b ≠ 0`. -/
theorem theorem_3_3 {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) :
    shiftT2 a α b β γ = 0 ∧
      ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
        a_lin 0 ≠ 0 ∧
        IsShiftPeriodicPoly c Ψ ∧
        MvPolynomial.pderiv 0 Ψ = 0 ∧
        (a_lin 0) ^ 2 = ratioR23 a α b β γ C /
          (ratioR21 a α b β γ C * ratioR22 a α b β γ C) ∧
        (((∀ z, f₁ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
          Complex.exp (2 * I * linearForm a_lin c) = ratioR21 a α b β γ C /
            (ratioR22 a α b β γ C * ratioR23 a α b β γ C) ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23 a α b β γ C ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C) ∨
        ((∀ z, f₁ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = -ratioR22 a α b β γ C /
            (ratioR21 a α b β γ C * ratioR23 a α b β γ C) ∧
          Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
          -ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C ∧
          -ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C)) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one, ratioR21Signed_one, ratioR22Signed_one,
    ratioR23Signed_one] using
    theorem_3_3Signed hc hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1) hf₁ hf₂ heq₁ heq₂

private lemma pderiv0_aeval_polynomial (A : MvPolynomial (Fin 2) ℂ) (R : Polynomial ℂ) :
    MvPolynomial.pderiv 0 (Polynomial.aeval A R) =
      Polynomial.aeval A R.derivative * MvPolynomial.pderiv 0 A := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
  | monomial m a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X, Polynomial.derivative_C_mul_X_pow]
    cases m with
    | zero => simp
    | succ k =>
      change MvPolynomial.pderiv 0 (MvPolynomial.C a * A ^ (k + 1)) = _
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one]
      have hcast : ((k : MvPolynomial (Fin 2) ℂ) + 1) = MvPolynomial.C ((k : ℂ) + 1) := by
        rw [map_add, map_natCast, map_one]
      rw [hcast]; ring

private lemma eq_C_of_isShiftPeriodicPoly_of_pderiv_zero_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {Ψ : MvPolynomial (Fin 2) ℂ} (hper : IsShiftPeriodicPoly c Ψ)
    (hp0 : MvPolynomial.pderiv 0 Ψ = 0) :
    ∃ w : ℂ, Ψ = MvPolynomial.C w := by
  obtain ⟨R, hR⟩ := exists_univariate_of_isShiftPeriodicPoly_dim2 hc1 hper
  let A : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (c 1) * MvPolynomial.X 0 - MvPolynomial.C (c 0) * MvPolynomial.X 1
  have hpA : MvPolynomial.pderiv 0 A = MvPolynomial.C (c 1) := by
    simp [A, MvPolynomial.pderiv_X]
  have hder_zero : R.derivative = 0 := by
    apply Polynomial.funext; intro t
    have hp_eq : MvPolynomial.pderiv 0 (Polynomial.aeval A R) = 0 := by rw [← hR, hp0]
    rw [pderiv0_aeval_polynomial, hpA] at hp_eq
    have hev := congr_arg (MvPolynomial.eval (![t / c 1, 0] : Fin 2 → ℂ)) hp_eq
    have hcomp : (MvPolynomial.aeval (![t / c 1, 0] : Fin 2 → ℂ)).comp (Polynomial.aeval A) =
        Polynomial.aeval t := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, Polynomial.aeval_X, A, map_sub, map_mul,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, sub_zero]
      change c 1 * (t / c 1) = t
      exact mul_div_cancel₀ t hc1
    have hAe : MvPolynomial.eval (![t / c 1, 0] : Fin 2 → ℂ) (Polynomial.aeval A R.derivative) =
        R.derivative.eval t := AlgHom.congr_fun hcomp R.derivative
    simp only [map_mul, map_zero, hAe, MvPolynomial.eval_C] at hev
    rw [Polynomial.eval_zero]
    exact (mul_eq_zero.mp hev).resolve_right hc1
  have hdeg0 : R.natDegree = 0 := by
    by_contra hne
    exact (Polynomial.derivative_ne_zero.mpr hne) hder_zero
  refine ⟨R.coeff 0, ?_⟩
  conv_lhs =>
    rw [hR, Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq]

/-- **Signed dimension $n = 2$ specialization for PDE-difference systems**: when
`c : Fin 2 → ℂ` satisfies `c 1 ≠ 0`, any `c`-periodic polynomial `Ψ` with `∂Ψ/∂z₁ = 0` is
constant and is absorbed into the constants `b₁, b₂`, recovering the purely affine phase
`L(z) - L(c) + b_k`. -/
theorem theorem_3_3Signed_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {f₁ f₂ : (Fin 2 → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) :
    shiftT2 a α b β γ = 0 ∧
      ∃ (a_lin : Fin 2 → ℂ) (b₁ b₂ : ℂ),
        a_lin 0 ≠ 0 ∧
        (a_lin 0) ^ 2 = ratioR23Signed ε a α b β γ C /
          (ratioR21Signed ε a α b β γ C * ratioR22Signed ε a α b β γ C) ∧
        (((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
          Complex.exp (2 * I * linearForm a_lin c) = ratioR21Signed ε a α b β γ C /
            (ratioR22Signed ε a α b β γ C * ratioR23Signed ε a α b β γ C) ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23Signed ε a α b β γ C ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C) ∨
        ((∀ z, f₁ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11Signed ε a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) +
              coeffD12Signed ε a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = -ratioR22Signed ε a α b β γ C /
            (ratioR21Signed ε a α b β γ C * ratioR23Signed ε a α b β γ C) ∧
          Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
          ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
          -ratioR21Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C ∧
          -ratioR22Signed ε a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C)) := by
  obtain ⟨hT₂, a_lin, Ψ, b₁, b₂, ha0_ne, hper, hp0, ha0_sq, hbranches⟩ :=
    theorem_3_3Signed (fun h0 ↦ hc1 (by simp [h0])) hab hΔ hα0 hαab hsym hε hf₁ hf₂ heq₁ heq₂
  obtain ⟨w, rfl⟩ := eq_C_of_isShiftPeriodicPoly_of_pderiv_zero_dim2 hc1 hper hp0
  have hsub (b₁' b₂' : ℂ) : (b₁' + w) - (b₂' + w) = b₁' - b₂' := by ring
  refine ⟨hT₂, a_lin, b₁ + w, b₂ + w, ha0_ne, ha0_sq, ?_⟩
  rcases hbranches with ⟨hf₁_b, hf₂_b, h1, h2, h3, h4, h5, h6⟩ |
    ⟨hf₁_b, hf₂_b, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl
      ⟨fun z ↦ by simpa only [MvPolynomial.eval_C,
          show linearForm a_lin z + w - linearForm a_lin c + b₁ =
            linearForm a_lin z - linearForm a_lin c + (b₁ + w) by ring] using hf₁_b z,
        fun z ↦ by simpa only [MvPolynomial.eval_C,
          show linearForm a_lin z + w - linearForm a_lin c + b₂ =
            linearForm a_lin z - linearForm a_lin c + (b₂ + w) by ring] using hf₂_b z,
        by simpa only [hsub] using h1, h2,
        by convert h3 using 3; ring, by convert h4 using 3; ring,
        by convert h5 using 3; ring, by convert h6 using 3; ring⟩
  · exact Or.inr
      ⟨fun z ↦ by simpa only [MvPolynomial.eval_C,
          show linearForm a_lin z + w - linearForm a_lin c + b₁ =
            linearForm a_lin z - linearForm a_lin c + (b₁ + w) by ring] using hf₁_b z,
        fun z ↦ by simpa only [MvPolynomial.eval_C,
          show linearForm a_lin z + w - linearForm a_lin c + b₂ =
            linearForm a_lin z - linearForm a_lin c + (b₂ + w) by ring] using hf₂_b z,
        by simpa only [hsub] using h1, h2,
        by convert h3 using 3; ring, by convert h4 using 3; ring,
        by convert h5 using 3; ring, by convert h6 using 3; ring⟩

/-- **Canonical `+`-branch dimension $n = 2$ specialization for PDE-difference systems**: when
`c : Fin 2 → ℂ` satisfies `c 1 ≠ 0`, any finite-order transcendental entire solution pair has a
purely affine trigonometric form. -/
theorem theorem_3_3_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    {f₁ f₂ : (Fin 2 → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0)
    (heq₂ : ∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) :
    shiftT2 a α b β γ = 0 ∧
      ∃ (a_lin : Fin 2 → ℂ) (b₁ b₂ : ℂ),
        a_lin 0 ≠ 0 ∧
        (a_lin 0) ^ 2 = ratioR23 a α b β γ C / (ratioR21 a α b β γ C * ratioR22 a α b β γ C) ∧
        (((∀ z, f₁ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
          Complex.exp (2 * I * linearForm a_lin c) = ratioR21 a α b β γ C /
            (ratioR22 a α b β γ C * ratioR23 a α b β γ C) ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23 a α b β γ C ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C) ∨
        ((∀ z, f₁ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁) +
              shiftT1 a α b β γ) ∧
          (∀ z, f₂ z = coeffD11 a α b β γ C *
              Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) +
              coeffD12 a α b β γ C *
                Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂) +
              shiftT1 a α b β γ) ∧
          Complex.exp (2 * I * (b₁ - b₂)) = -ratioR22 a α b β γ C /
            (ratioR21 a α b β γ C * ratioR23 a α b β γ C) ∧
          Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
          ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
          -ratioR21 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
          ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C ∧
          -ratioR22 a α b β γ C * a_lin 0 *
            Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C)) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one, ratioR21Signed_one, ratioR22Signed_one,
    ratioR23Signed_one] using
    theorem_3_3Signed_dim2 hc1 hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hf₁ hf₂ heq₁ heq₂

end Papers.arxiv_2404_11102
