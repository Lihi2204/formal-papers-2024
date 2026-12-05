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

public import Papers.arxiv_2404_11102.DifferentialSystems

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Converse Sufficiency and Homogeneous Corollary 3.2 for PDE-Difference Systems

This module formalizes under standard Lean axioms the converse sufficiency theorems for both
branches of Theorem 3.3 and the homogeneous specialization Corollary 3.2 (including the
$\mathbb{C}^2$ affine-phase specialization and homogeneous converses) from Subsection 3.3 of
`arXiv:2404.11102`:

* **Converse sufficiency for Theorem 3.3** (`pde_difference_system_of_branch_oneSigned`,
  `pde_difference_system_of_branch_twoSigned`, `pde_difference_system_of_branch_one`,
  `pde_difference_system_of_branch_two`): given `T₂ = 0`, `IsShiftPeriodicPoly c Ψ` with
  `MvPolynomial.pderiv 0 Ψ = 0`, and the unsquared exponential identities on the ratios `R₂₁`,
  `R₂₂`, `R₂₃`, the explicit trigonometric formulas define finite-order transcendental entire
  solutions to the general quadratic partial differential-difference system.
* **Homogeneous specialization (Corollary 3.2)** (`corollary_3_2Signed`, `corollary_3_2`,
  `corollary_3_2_dim2`, `hom_pde_difference_system_of_branch_oneSigned`,
  `hom_pde_difference_system_of_branch_twoSigned`, `hom_pde_difference_system_of_branch_one`,
  `hom_pde_difference_system_of_branch_two`) at $\beta = \gamma = 0$, $C = -1$.

## Main declarations

All public declarations live in `namespace Papers.«arxiv-2404.11102»`:

* `pde_difference_system_of_branch_oneSigned`, `pde_difference_system_of_branch_twoSigned`,
  `pde_difference_system_of_branch_one`, `pde_difference_system_of_branch_two`
* `corollary_3_2Signed`, `corollary_3_2`, `corollary_3_2_dim2`
* `hom_pde_difference_system_of_branch_oneSigned`,
  `hom_pde_difference_system_of_branch_twoSigned`, `hom_pde_difference_system_of_branch_one`,
  `hom_pde_difference_system_of_branch_two`

## Source correspondence

In `arXiv:2404.11102`, Subsection 3.3:
* Theorem 3.3 converse (`\label{th-2.3}`, lines 1019--1049):
  `pde_difference_system_of_branch_oneSigned`, `pde_difference_system_of_branch_twoSigned`,
  `pde_difference_system_of_branch_one`, `pde_difference_system_of_branch_two`.
* Corollary 3.2 (`\label{cor-2.3}`, lines 1252--1282): `corollary_3_2Signed`, `corollary_3_2`,
  `corollary_3_2_dim2`, and the homogeneous converse theorems.
-/

public section

namespace Papers.arxiv_2404_11102

open Complex

/-! ### 1. Converse Sufficiency for Theorem 3.3 -/

private lemma coeffD11Signed_or_coeffD12Signed_ne_zero_pde {ε a α b β γ C : ℂ} (hab : a * b ≠ 0)
    (hΔ : companionDet a α b β γ C ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1) :
    coeffD11Signed ε a α b β γ C ≠ 0 ∨ -coeffD12Signed ε a α b β γ C ≠ 0 := by
  by_contra h; push Not at h
  exact I_mul_coeffD11Signed_sub_ne_zero hab hΔ hα0 hαab hsym hε
    (by simp [h.1, neg_eq_zero.mp h.2])

private lemma not_const_phase_of_pderiv0_ne_zero {n : ℕ} [NeZero n] (a_lin : Fin n → ℂ)
    {Ψ : MvPolynomial (Fin n) ℂ} (ha0 : a_lin 0 ≠ 0) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (b₀ : ℂ) :
    ¬ ∃ w : ℂ, (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ +
      MvPolynomial.C b₀ = MvPolynomial.C w := by
  rintro ⟨w, hw⟩
  have hp := congr_arg (MvPolynomial.pderiv (0 : Fin n)) hw
  rw [map_add, map_add, map_sum, MvPolynomial.pderiv_C, add_zero, hp0, add_zero,
    MvPolynomial.pderiv_C] at hp
  have hsum : (∑ r : Fin n, MvPolynomial.pderiv 0
      (MvPolynomial.C (a_lin r) * MvPolynomial.X r)) = MvPolynomial.C (a_lin 0) := by
    have hterm (r : Fin n) : MvPolynomial.pderiv (0 : Fin n)
        (MvPolynomial.C (a_lin r) * MvPolynomial.X r) =
        if r = 0 then MvPolynomial.C (a_lin 0) else 0 := by
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with hr
      · subst hr; rw [mul_one]
      · rw [mul_zero]
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (0 : Fin n))]
  rw [hsum] at hp
  exact ha0 (by simpa using congr_arg (MvPolynomial.eval (0 : Fin n → ℂ)) hp)

private lemma firstPartial_phase_const_cos_sin {n : ℕ} [NeZero n]
    (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (c₀ D₁₁ D₁₂ T₁ : ℂ) (z : Fin n → ℂ) :
    firstPartial (fun w ↦ D₁₁ * Complex.cos (linearForm a_lin w + MvPolynomial.eval w Ψ + c₀) -
      D₁₂ * Complex.sin (linearForm a_lin w + MvPolynomial.eval w Ψ + c₀) + T₁) z =
      (-D₁₁ * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ + c₀) -
        D₁₂ * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ + c₀)) * a_lin 0 := by
  let P : MvPolynomial (Fin n) ℂ :=
    (∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r) + Ψ + MvPolynomial.C c₀
  have hPeval (w : Fin n → ℂ) :
      MvPolynomial.eval w P = linearForm a_lin w + MvPolynomial.eval w Ψ + c₀ := by
    simp [P, linearForm_def]
  have hdP := MvPolynomial.differentiable_eval P z
  have hdc : DifferentiableAt ℂ (fun w ↦ Complex.cos (MvPolynomial.eval w P)) z :=
    Complex.differentiable_cos.differentiableAt.comp z hdP
  have hds : DifferentiableAt ℂ (fun w ↦ Complex.sin (MvPolynomial.eval w P)) z :=
    Complex.differentiable_sin.differentiableAt.comp z hdP
  have hd1 : DifferentiableAt ℂ (fun w ↦ D₁₁ * Complex.cos (MvPolynomial.eval w P)) z :=
    hdc.const_mul D₁₁
  have hd2 : DifferentiableAt ℂ (fun w ↦ D₁₂ * Complex.sin (MvPolynomial.eval w P)) z :=
    hds.const_mul D₁₂
  have hsub : DifferentiableAt ℂ
      (fun w ↦ D₁₁ * Complex.cos (MvPolynomial.eval w P) -
        D₁₂ * Complex.sin (MvPolynomial.eval w P)) z := hd1.sub hd2
  have hfn : (fun w ↦ D₁₁ * Complex.cos (linearForm a_lin w + MvPolynomial.eval w Ψ + c₀) -
      D₁₂ * Complex.sin (linearForm a_lin w + MvPolynomial.eval w Ψ + c₀) + T₁) =
      fun w ↦ (D₁₁ * Complex.cos (MvPolynomial.eval w P) -
        D₁₂ * Complex.sin (MvPolynomial.eval w P)) + T₁ := by
    ext w; simp only [hPeval]
  have hpP : MvPolynomial.eval z (MvPolynomial.pderiv 0 P) = a_lin 0 := by
    have hder : MvPolynomial.pderiv 0 P =
        ∑ r : Fin n, MvPolynomial.pderiv 0 (MvPolynomial.C (a_lin r) * MvPolynomial.X r) := by
      dsimp [P]; rw [map_add, map_add, MvPolynomial.pderiv_C, add_zero, hp0, add_zero, map_sum]
    rw [hder, map_sum, Finset.sum_eq_single 0]
    · simp [MvPolynomial.pderiv_X]
    · intro r _ hr
      simp [MvPolynomial.pderiv_X, hr]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin n)) h0
  rw [hfn, firstPartial_add hsub (differentiableAt_const T₁), firstPartial_const,
    add_zero, firstPartial_sub hd1 hd2, firstPartial_const_mul D₁₁ hdc,
    firstPartial_const_mul D₁₂ hds, firstPartial_cos_comp hdP, firstPartial_sin_comp hdP,
    firstPartial_mvPolynomial_eval, hpP, hPeval z]
  ring

private lemma finiteOrderTranscendentalEntire_pde_trig {n : ℕ} [NeZero n]
    (a_lin : Fin n → ℂ) {Ψ : MvPolynomial (Fin n) ℂ}
    (ha0 : a_lin 0 ≠ 0) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (c : Fin n → ℂ) (d₁ d₂ t₀ b₀ : ℂ) (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    IsFiniteOrderTranscendentalEntire (fun z ↦
      d₁ * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) +
        d₂ * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) +
        t₀) := by
  let L_poly : MvPolynomial (Fin n) ℂ := ∑ r : Fin n, MvPolynomial.C (a_lin r) * MvPolynomial.X r
  have hfe := isFiniteOrderTranscendentalEntire_cos_sin_of_not_const
    (P := L_poly + Ψ + MvPolynomial.C (b₀ - linearForm a_lin c))
    (c₁ := d₁) (c₂ := d₂) (c₃ := t₀) hd
    (not_const_phase_of_pderiv0_ne_zero a_lin ha0 hp0 (b₀ - linearForm a_lin c))
  have hfe' : (fun z ↦
      d₁ * Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) +
        d₂ * Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) +
        t₀) =
      fun z ↦ d₁ * Complex.cos
          (MvPolynomial.eval z (L_poly + Ψ + MvPolynomial.C (b₀ - linearForm a_lin c))) +
        d₂ * Complex.sin
          (MvPolynomial.eval z (L_poly + Ψ + MvPolynomial.C (b₀ - linearForm a_lin c))) + t₀ := by
    ext z
    have hL : MvPolynomial.eval z L_poly = linearForm a_lin z := by simp [L_poly, linearForm_def]
    simp only [map_add, hL, MvPolynomial.eval_C]
    have harg : linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀ =
        linearForm a_lin z + MvPolynomial.eval z Ψ + (b₀ - linearForm a_lin c) := by ring
    rw [harg]
  rwa [hfe']

/-- **Converse sufficiency for Branch (i) of the signed PDE-difference classification**: given
`T₂ = 0`, `IsShiftPeriodicPoly c Ψ` with `MvPolynomial.pderiv 0 Ψ = 0`, and the unsquared
compatibility exponential identities, the Branch-(i) pair `(f₁, f₂)` consists of finite-order
transcendental entire functions solving the general quadratic partial differential-difference
system. -/
theorem pde_difference_system_of_branch_oneSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hε : ε ^ 2 = 1) (hT₂ : shiftT2 a α b β γ = 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h22_a : ratioR22Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1)
    (h22_b : ratioR22Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_a : ratioR21Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23Signed ε a α b β γ C)
    (h21_b : ratioR21Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11Signed ε a α b β γ C * Complex.cos θ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ + shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11Signed ε a α b β γ C * Complex.cos θ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ + shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) := by
  intro f₁ f₂
  have ha0 : a_lin 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h22_a)
  have hD_nz := coeffD11Signed_or_coeffD12Signed_ne_zero_pde hab hΔ hα0 hαab hsym hε
  have mkFE (b₀ : ℂ) : IsFiniteOrderTranscendentalEntire (fun z ↦
      coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₀) +
        shiftT1 a α b β γ) := by
    have hfe := finiteOrderTranscendentalEntire_pde_trig a_lin ha0 hp0 c
      (coeffD11Signed ε a α b β γ C) (-coeffD12Signed ε a α b β γ C) (shiftT1 a α b β γ) b₀ hD_nz
    convert hfe using 1; ext z; ring
  have hR24 : ratioR24Signed ε a α b β γ C = 0 := by
    rw [ratioR24Signed_def, hT₂, mul_zero, zero_div]
  have hstep (θ₁ θ₂ : ℂ)
      (h22 : ratioR22Signed ε a α b β γ C * a_lin 0 * Complex.exp (I * (θ₂ - θ₁)) = 1)
      (h21 : ratioR21Signed ε a α b β γ C * a_lin 0 * Complex.exp (I * (θ₁ - θ₂)) =
        ratioR23Signed ε a α b β γ C) :
      (-coeffD11Signed ε a α b β γ C * Complex.sin θ₁ -
          coeffD12Signed ε a α b β γ C * Complex.cos θ₁) * a_lin 0 =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
    rw [deriv_trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε, hR24, add_zero, h22]
    have hexp : Complex.exp (I * (θ₁ + θ₂)) =
        Complex.exp (I * (θ₁ - θ₂)) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc (ratioR21Signed ε a α b β γ C * a_lin 0), h21]; ring
  refine ⟨mkFE b₁, mkFE b₂, fun z ↦ ?_, fun z ↦ ?_⟩
  · let θ₂ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₁
    let θ₁ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
    have hf₁_val : f₁ (z + c) = coeffD11Signed ε a α b β γ C * Complex.cos θ₂ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT1 a α b β γ := by
      dsimp only [f₁, θ₂]
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ -
          linearForm a_lin c + b₁ = linearForm a_lin z + MvPolynomial.eval z Ψ + b₁ := by
        rw [linearForm_add, hper z]; ring
      rw [harg]
    have hfp₂ : firstPartial f₂ z = coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      have harg_eq : f₂ = fun w ↦ coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin w + MvPolynomial.eval w Ψ +
            (b₂ - linearForm a_lin c)) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin w + MvPolynomial.eval w Ψ +
              (b₂ - linearForm a_lin c)) + shiftT1 a α b β γ := by
        ext w; dsimp only [f₂]
        have harg : linearForm a_lin w + MvPolynomial.eval w Ψ - linearForm a_lin c + b₂ =
            linearForm a_lin w + MvPolynomial.eval w Ψ + (b₂ - linearForm a_lin c) := by ring
        rw [harg]
      rw [harg_eq, firstPartial_phase_const_cos_sin a_lin Ψ hp0]
      have hcos_eq :
          linearForm a_lin z + MvPolynomial.eval z Ψ + (b₂ - linearForm a_lin c) = θ₁ := by
        dsimp [θ₁]; ring
      rw [hcos_eq]
      exact hstep θ₁ θ₂
        (by have hθ : I * (θ₂ - θ₁) = I * (linearForm a_lin c + b₁ - b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h22_b)
        (by have hθ : I * (θ₁ - θ₂) = I * (-linearForm a_lin c - b₁ + b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h21_b)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₁ (z + c)) (firstPartial f₂ z)).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, hf₁_val, hfp₂⟩
  · let θ₂ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₂
    let θ₁ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
    have hf₂_val : f₂ (z + c) = coeffD11Signed ε a α b β γ C * Complex.cos θ₂ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT1 a α b β γ := by
      dsimp only [f₂, θ₂]
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ -
          linearForm a_lin c + b₂ = linearForm a_lin z + MvPolynomial.eval z Ψ + b₂ := by
        rw [linearForm_add, hper z]; ring
      rw [harg]
    have hfp₁ : firstPartial f₁ z = coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      have harg_eq : f₁ = fun w ↦ coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin w + MvPolynomial.eval w Ψ +
            (b₁ - linearForm a_lin c)) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin w + MvPolynomial.eval w Ψ +
              (b₁ - linearForm a_lin c)) + shiftT1 a α b β γ := by
        ext w; dsimp only [f₁]
        have harg : linearForm a_lin w + MvPolynomial.eval w Ψ - linearForm a_lin c + b₁ =
            linearForm a_lin w + MvPolynomial.eval w Ψ + (b₁ - linearForm a_lin c) := by ring
        rw [harg]
      rw [harg_eq, firstPartial_phase_const_cos_sin a_lin Ψ hp0]
      have hcos_eq :
          linearForm a_lin z + MvPolynomial.eval z Ψ + (b₁ - linearForm a_lin c) = θ₁ := by
        dsimp [θ₁]; ring
      rw [hcos_eq]
      exact hstep θ₁ θ₂
        (by have hθ : I * (θ₂ - θ₁) = I * (linearForm a_lin c - b₁ + b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h22_a)
        (by have hθ : I * (θ₁ - θ₂) = I * (-linearForm a_lin c + b₁ - b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h21_a)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₂ (z + c)) (firstPartial f₁ z)).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, hf₂_val, hfp₁⟩

/-- **Converse sufficiency for Branch (ii) of the signed PDE-difference classification**: given
`T₂ = 0`, `IsShiftPeriodicPoly c Ψ` with `MvPolynomial.pderiv 0 Ψ = 0`, and the unsquared
opposite-sign exponential identities, the Branch-(ii) pair `(f₁, f₂)` consists of finite-order
transcendental entire functions solving the general quadratic partial differential-difference
system. -/
theorem pde_difference_system_of_branch_twoSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hε : ε ^ 2 = 1) (hT₂ : shiftT2 a α b β γ = 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h21_a : ratioR21Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_b : -ratioR21Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h22_a : ratioR22Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C)
    (h22_b : -ratioR22Signed ε a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23Signed ε a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11Signed ε a α b β γ C * Complex.cos θ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ + shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11Signed ε a α b β γ C * Complex.cos θ +
        coeffD12Signed ε a α b β γ C * Complex.sin θ + shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) := by
  intro f₁ f₂
  have ha0 : a_lin 0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one h21_a)
  have hD_nz := coeffD11Signed_or_coeffD12Signed_ne_zero_pde hab hΔ hα0 hαab hsym hε
  have hf₁_fe : IsFiniteOrderTranscendentalEntire f₁ := by
    have hfe := finiteOrderTranscendentalEntire_pde_trig a_lin ha0 hp0 c
      (coeffD11Signed ε a α b β γ C) (-coeffD12Signed ε a α b β γ C) (shiftT1 a α b β γ) b₁ hD_nz
    convert hfe using 1; ext z; simp only [f₁]; ring
  have hf₂_fe : IsFiniteOrderTranscendentalEntire f₂ := by
    have hD_nz' : coeffD11Signed ε a α b β γ C ≠ 0 ∨ coeffD12Signed ε a α b β γ C ≠ 0 :=
      hD_nz.imp_right fun h h0 ↦ h (by simp [h0])
    have hfe := finiteOrderTranscendentalEntire_pde_trig a_lin ha0 hp0 c
      (coeffD11Signed ε a α b β γ C) (coeffD12Signed ε a α b β γ C) (shiftT1 a α b β γ) b₂ hD_nz'
    convert hfe using 1
  have hR24 : ratioR24Signed ε a α b β γ C = 0 := by
    rw [ratioR24Signed_def, hT₂, mul_zero, zero_div]
  have hstep (dθ₁ θ₁ θ₂ : ℂ)
      (h21 : ratioR21Signed ε a α b β γ C * dθ₁ * Complex.exp (I * (θ₁ + θ₂)) = 1)
      (h22 : ratioR22Signed ε a α b β γ C * dθ₁ * Complex.exp (-I * (θ₁ + θ₂)) =
        ratioR23Signed ε a α b β γ C) :
      (-coeffD11Signed ε a α b β γ C * Complex.sin θ₁ -
          coeffD12Signed ε a α b β γ C * Complex.cos θ₁) * dθ₁ =
        coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
          coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
    rw [deriv_trig_eq_iff_exp_sum_oneSigned hab hΔ hα0 hαab hsym hε, hR24, add_zero, h21]
    have hexp : Complex.exp (I * (θ₂ - θ₁)) =
        Complex.exp (-I * (θ₁ + θ₂)) * (Complex.exp (I * θ₂) * Complex.exp (I * θ₂)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc (ratioR22Signed ε a α b β γ C * dθ₁), h22]; ring
  have hlin_neg (w : Fin n → ℂ) : linearForm (-a_lin) w = -linearForm a_lin w := by
    simp [linearForm_def, Finset.sum_neg_distrib]
  refine ⟨hf₁_fe, hf₂_fe, fun z ↦ ?_, fun z ↦ ?_⟩
  · let θ₂ := linearForm a_lin z + MvPolynomial.eval z Ψ + b₁
    let θ₁ := -(linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂)
    have hf₁_val : f₁ (z + c) = coeffD11Signed ε a α b β γ C * Complex.cos θ₂ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT1 a α b β γ := by
      dsimp only [f₁, θ₂]
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ -
          linearForm a_lin c + b₁ = linearForm a_lin z + MvPolynomial.eval z Ψ + b₁ := by
        rw [linearForm_add, hper z]; ring
      rw [harg]
    have hf₂_eq : f₂ = fun w ↦ coeffD11Signed ε a α b β γ C *
        Complex.cos (linearForm (-a_lin) w + MvPolynomial.eval w (-Ψ) +
          (linearForm a_lin c - b₂)) -
        coeffD12Signed ε a α b β γ C *
          Complex.sin (linearForm (-a_lin) w + MvPolynomial.eval w (-Ψ) +
            (linearForm a_lin c - b₂)) + shiftT1 a α b β γ := by
      ext w; dsimp only [f₂]
      have harg : linearForm (-a_lin) w + MvPolynomial.eval w (-Ψ) + (linearForm a_lin c - b₂) =
          -(linearForm a_lin w + MvPolynomial.eval w Ψ - linearForm a_lin c + b₂) := by
        rw [hlin_neg, map_neg]; ring
      rw [harg, Complex.cos_neg, Complex.sin_neg]; ring
    have hfp₂ : firstPartial f₂ z = coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      rw [hf₂_eq, firstPartial_phase_const_cos_sin (-a_lin) (-Ψ) (by rw [map_neg, hp0, neg_zero])]
      have harg_z : linearForm (-a_lin) z + MvPolynomial.eval z (-Ψ) +
          (linearForm a_lin c - b₂) = θ₁ := by
        rw [hlin_neg, map_neg]; dsimp [θ₁]; ring
      have ha0_neg : (-a_lin) 0 = -a_lin 0 := rfl
      rw [harg_z, ha0_neg]
      exact hstep (-a_lin 0) θ₁ θ₂
        (by have hθ : θ₁ + θ₂ = linearForm a_lin c + b₁ - b₂ := by dsimp [θ₁, θ₂]; ring
            rw [hθ, mul_neg, ← neg_mul]; exact h21_b)
        (by have hθ : -I * (θ₁ + θ₂) = I * (-linearForm a_lin c - b₁ + b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ, mul_neg, ← neg_mul]; exact h22_b)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₁ (z + c)) (firstPartial f₂ z)).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, hf₁_val, hfp₂⟩
  · let θ₂ := -(linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)
    let θ₁ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
    have hf₂_val : f₂ (z + c) = coeffD11Signed ε a α b β γ C * Complex.cos θ₂ -
        coeffD12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT1 a α b β γ := by
      dsimp only [f₂, θ₂]
      have harg : linearForm a_lin (z + c) + MvPolynomial.eval (z + c) Ψ -
          linearForm a_lin c + b₂ = -(-(linearForm a_lin z + MvPolynomial.eval z Ψ + b₂)) := by
        rw [linearForm_add, hper z]; ring
      rw [harg, Complex.cos_neg, Complex.sin_neg]; ring
    have hfp₁ : firstPartial f₁ z = coeffE11Signed ε a α b β γ C * Complex.cos θ₂ +
        coeffE12Signed ε a α b β γ C * Complex.sin θ₂ + shiftT2 a α b β γ := by
      have harg_eq : f₁ = fun w ↦ coeffD11Signed ε a α b β γ C *
          Complex.cos (linearForm a_lin w + MvPolynomial.eval w Ψ +
            (b₁ - linearForm a_lin c)) -
          coeffD12Signed ε a α b β γ C *
            Complex.sin (linearForm a_lin w + MvPolynomial.eval w Ψ +
              (b₁ - linearForm a_lin c)) + shiftT1 a α b β γ := by
        ext w; dsimp only [f₁]
        have harg : linearForm a_lin w + MvPolynomial.eval w Ψ - linearForm a_lin c + b₁ =
            linearForm a_lin w + MvPolynomial.eval w Ψ + (b₁ - linearForm a_lin c) := by ring
        rw [harg]
      rw [harg_eq, firstPartial_phase_const_cos_sin a_lin Ψ hp0]
      have hcos_eq :
          linearForm a_lin z + MvPolynomial.eval z Ψ + (b₁ - linearForm a_lin c) = θ₁ := by
        dsimp [θ₁]; ring
      rw [hcos_eq]
      exact hstep (a_lin 0) θ₁ θ₂
        (by have hθ : θ₁ + θ₂ = -linearForm a_lin c + b₁ - b₂ := by dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h21_a)
        (by have hθ : -I * (θ₁ + θ₂) = I * (linearForm a_lin c - b₁ + b₂) := by
              dsimp [θ₁, θ₂]; ring
            rw [hθ]; exact h22_a)
    exact (exists_circular_coords_iff hΔ hα0 hαab hsym hε (f₂ (z + c)) (firstPartial f₁ z)).mpr
      ⟨Complex.cos θ₂, Complex.sin θ₂, Complex.cos_sq_add_sin_sq θ₂, hf₂_val, hfp₁⟩

/-- **Converse sufficiency for Branch (i) of the canonical `+`-branch PDE-difference
classification**. -/
theorem pde_difference_system_of_branch_one {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hT₂ : shiftT2 a α b β γ = 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h22_a : ratioR22 a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1)
    (h22_b : ratioR22 a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_a : ratioR21 a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = ratioR23 a α b β γ C)
    (h21_b : ratioR21 a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11 a α b β γ C * Complex.cos θ - coeffD12 a α b β γ C * Complex.sin θ +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11 a α b β γ C * Complex.cos θ - coeffD12 a α b β γ C * Complex.sin θ +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one] using
    pde_difference_system_of_branch_oneSigned hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hT₂ hper hp0 (by simpa only [ratioR22Signed_one] using h22_a)
      (by simpa only [ratioR22Signed_one] using h22_b)
      (by simpa only [ratioR21Signed_one, ratioR23Signed_one] using h21_a)
      (by simpa only [ratioR21Signed_one, ratioR23Signed_one] using h21_b)

/-- **Converse sufficiency for Branch (ii) of the canonical `+`-branch PDE-difference
classification**. -/
theorem pde_difference_system_of_branch_two {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b β γ C : ℂ} (hab : a * b ≠ 0) (hΔ : companionDet a α b β γ C ≠ 0)
    (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b) (hsym : symEigenDiscr a α b ≠ 0)
    (hT₂ : shiftT2 a α b β γ = 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h21_a : ratioR21 a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_b : -ratioR21 a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h22_a : ratioR22 a α b β γ C * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C)
    (h22_b : -ratioR22 a α b β γ C * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = ratioR23 a α b β γ C) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffD11 a α b β γ C * Complex.cos θ - coeffD12 a α b β γ C * Complex.sin θ +
        shiftT1 a α b β γ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffD11 a α b β γ C * Complex.cos θ + coeffD12 a α b β γ C * Complex.sin θ +
        shiftT1 a α b β γ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, quadPoly a α b β γ C (f₁ (z + c)) (firstPartial f₂ z) = 0) ∧
      (∀ z, quadPoly a α b β γ C (f₂ (z + c)) (firstPartial f₁ z) = 0) := by
  simpa only [coeffD11Signed_one, coeffD12Signed_one] using
    pde_difference_system_of_branch_twoSigned hab hΔ hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hT₂ hper hp0 (by simpa only [ratioR21Signed_one] using h21_a)
      (by simpa only [ratioR21Signed_one] using h21_b)
      (by simpa only [ratioR22Signed_one, ratioR23Signed_one] using h22_a)
      (by simpa only [ratioR22Signed_one, ratioR23Signed_one] using h22_b)

/-! ### 2. Corollary 3.2 (Homogeneous PDE-Difference Specialization and Converse) -/

/-- **Signed homogeneous quadratic trinomial PDE-difference specialization ($\varepsilon^2 = 1$)**:
characterizes finite-order transcendental entire solutions `(f₁, f₂)` to
`a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z + b * firstPartial f₂ z ^ 2 = 1`
and its symmetric swap. -/
theorem corollary_3_2Signed {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
      b * firstPartial f₂ z ^ 2 = 1)
    (heq₂ : ∀ z, a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
      b * firstPartial f₁ z ^ 2 = 1) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      a_lin 0 ≠ 0 ∧
      IsShiftPeriodicPoly c Ψ ∧
      MvPolynomial.pderiv 0 Ψ = 0 ∧
      (a_lin 0) ^ 2 = homRatioR23Signed ε a α b /
        (homRatioR21Signed ε a α b * homRatioR22Signed ε a α b) ∧
      (((∀ z, f₁ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
            coeffA12Signed ε a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) -
            coeffA12Signed ε a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
        Complex.exp (2 * I * linearForm a_lin c) = homRatioR21Signed ε a α b /
          (homRatioR22Signed ε a α b * homRatioR23Signed ε a α b) ∧
        homRatioR22Signed ε a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
        homRatioR22Signed ε a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR21Signed ε a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = homRatioR23Signed ε a α b ∧
        homRatioR21Signed ε a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b) ∨
      ((∀ z, f₁ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
            coeffA12Signed ε a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11Signed ε a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
            coeffA12Signed ε a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = -homRatioR22Signed ε a α b /
          (homRatioR21Signed ε a α b * homRatioR23Signed ε a α b) ∧
        Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
        homRatioR21Signed ε a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        -homRatioR21Signed ε a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR22Signed ε a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b ∧
        -homRatioR22Signed ε a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b)) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  obtain ⟨_, a_lin, Ψ, b₁, b₂, ha0, hper, hp0, ha0_sq, hbranches⟩ :=
    theorem_3_3Signed hc hab hΔ hα0 hαab hsym hε hf₁ hf₂
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₁ z)
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₂ z)
  refine ⟨a_lin, Ψ, b₁, b₂, ha0, hper, hp0, ?_, ?_⟩
  · simpa only [ratioR21Signed_hom ε hαab, ratioR22Signed_hom ε hαab, ratioR23Signed_hom ε hαab]
      using ha0_sq
  · simpa only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero, add_zero,
      ratioR21Signed_hom ε hαab, ratioR22Signed_hom ε hαab, ratioR23Signed_hom ε hαab]
      using hbranches

/-- **Canonical `+`-branch homogeneous quadratic trinomial PDE-difference specialization**:
characterizes finite-order transcendental entire solutions `(f₁, f₂)` to
`a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z + b * firstPartial f₂ z ^ 2 = 1`
and its symmetric swap. -/
theorem corollary_3_2 {n : ℕ} [NeZero n] {c : Fin n → ℂ} (hc : c ≠ 0)
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {f₁ f₂ : (Fin n → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
      b * firstPartial f₂ z ^ 2 = 1)
    (heq₂ : ∀ z, a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
      b * firstPartial f₁ z ^ 2 = 1) :
    ∃ (a_lin : Fin n → ℂ) (Ψ : MvPolynomial (Fin n) ℂ) (b₁ b₂ : ℂ),
      a_lin 0 ≠ 0 ∧
      IsShiftPeriodicPoly c Ψ ∧
      MvPolynomial.pderiv 0 Ψ = 0 ∧
      (a_lin 0) ^ 2 = homRatioR23 a α b / (homRatioR21 a α b * homRatioR22 a α b) ∧
      (((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
        Complex.exp (2 * I * linearForm a_lin c) = homRatioR21 a α b /
          (homRatioR22 a α b * homRatioR23 a α b) ∧
        homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
        homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR21 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = homRatioR23 a α b ∧
        homRatioR21 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b) ∨
      ((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂) +
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = -homRatioR22 a α b /
          (homRatioR21 a α b * homRatioR23 a α b) ∧
        Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
        homRatioR21 a α b * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        -homRatioR21 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR22 a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b ∧
        -homRatioR22 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b)) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one, homRatioR21Signed_one, homRatioR22Signed_one,
    homRatioR23Signed_one] using
    corollary_3_2Signed hc hab hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1) hf₁ hf₂ heq₁ heq₂

/-- **Dimension $n = 2$ homogeneous PDE-difference specialization**: when `c : Fin 2 → ℂ` satisfies
`c 1 ≠ 0`, the periodic phase `Ψ` is constant and absorbed into `b₁, b₂`, recovering the purely
affine trigonometric form. -/
theorem corollary_3_2_dim2 {c : Fin 2 → ℂ} (hc1 : c 1 ≠ 0)
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {f₁ f₂ : (Fin 2 → ℂ) → ℂ}
    (hf₁ : IsFiniteOrderTranscendentalEntire f₁) (hf₂ : IsFiniteOrderTranscendentalEntire f₂)
    (heq₁ : ∀ z, a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
      b * firstPartial f₂ z ^ 2 = 1)
    (heq₂ : ∀ z, a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
      b * firstPartial f₁ z ^ 2 = 1) :
    ∃ (a_lin : Fin 2 → ℂ) (b₁ b₂ : ℂ),
      a_lin 0 ≠ 0 ∧
      (a_lin 0) ^ 2 = homRatioR23 a α b / (homRatioR21 a α b * homRatioR22 a α b) ∧
      (((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = 1 ∧
        Complex.exp (2 * I * linearForm a_lin c) = homRatioR21 a α b /
          (homRatioR22 a α b * homRatioR23 a α b) ∧
        homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1 ∧
        homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR21 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = homRatioR23 a α b ∧
        homRatioR21 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b) ∨
      ((∀ z, f₁ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z - linearForm a_lin c + b₁) -
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z - linearForm a_lin c + b₁)) ∧
        (∀ z, f₂ z = coeffA11 a α b *
            Complex.cos (linearForm a_lin z - linearForm a_lin c + b₂) +
            coeffA12 a α b *
              Complex.sin (linearForm a_lin z - linearForm a_lin c + b₂)) ∧
        Complex.exp (2 * I * (b₁ - b₂)) = -homRatioR22 a α b /
          (homRatioR21 a α b * homRatioR23 a α b) ∧
        Complex.exp (2 * I * linearForm a_lin c) = -1 ∧
        homRatioR21 a α b * a_lin 0 * Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1 ∧
        -homRatioR21 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1 ∧
        homRatioR22 a α b * a_lin 0 *
          Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b ∧
        -homRatioR22 a α b * a_lin 0 *
          Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b)) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  obtain ⟨_, a_lin, b₁, b₂, ha0, ha0_sq, hbranches⟩ :=
    theorem_3_3_dim2 hc1 hab hΔ hα0 hαab hsym hf₁ hf₂
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₁ z)
      (fun z ↦ by rw [quadPoly_def]; linear_combination heq₂ z)
  refine ⟨a_lin, b₁, b₂, ha0, ?_, ?_⟩
  · simpa only [ratioR21_hom hαab, ratioR22_hom hαab, ratioR23_hom hαab] using ha0_sq
  · simpa only [coeffD11_hom hαab, coeffD12_hom hαab, shiftT1_zero_zero, add_zero,
      ratioR21_hom hαab, ratioR22_hom hαab, ratioR23_hom hαab] using hbranches

/-- **Converse sufficiency for Branch (i) of the signed homogeneous PDE-difference
classification ($\varepsilon^2 = 1$)**. -/
theorem hom_pde_difference_system_of_branch_oneSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h22_a : homRatioR22Signed ε a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1)
    (h22_b : homRatioR22Signed ε a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_a : homRatioR21Signed ε a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = homRatioR23Signed ε a α b)
    (h21_b : homRatioR21Signed ε a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffA11Signed ε a α b * Complex.cos θ - coeffA12Signed ε a α b * Complex.sin θ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffA11Signed ε a α b * Complex.cos θ - coeffA12Signed ε a α b * Complex.sin θ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z,
        a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
          b * firstPartial f₂ z ^ 2 = 1) ∧
      (∀ z,
        a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
          b * firstPartial f₁ z ^ 2 = 1) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hmain := pde_difference_system_of_branch_oneSigned hab hΔ hα0 hαab hsym hε
    (shiftT2_zero_zero a α b) hper hp0
    (by rwa [ratioR22Signed_hom ε hαab]) (by rwa [ratioR22Signed_hom ε hαab])
    (by rwa [ratioR21Signed_hom ε hαab, ratioR23Signed_hom ε hαab])
    (by rwa [ratioR21Signed_hom ε hαab, ratioR23Signed_hom ε hαab])
  simp only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero,
    add_zero] at hmain
  exact ⟨hmain.1, hmain.2.1,
    fun z ↦ by have hq := hmain.2.2.1 z; rw [quadPoly_def] at hq; linear_combination hq,
    fun z ↦ by have hq := hmain.2.2.2 z; rw [quadPoly_def] at hq; linear_combination hq⟩

/-- **Converse sufficiency for Branch (ii) of the signed homogeneous PDE-difference
classification ($\varepsilon^2 = 1$)**. -/
theorem hom_pde_difference_system_of_branch_twoSigned {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {ε a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0) (hε : ε ^ 2 = 1)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h21_a : homRatioR21Signed ε a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_b : -homRatioR21Signed ε a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h22_a : homRatioR22Signed ε a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b)
    (h22_b : -homRatioR22Signed ε a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23Signed ε a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffA11Signed ε a α b * Complex.cos θ - coeffA12Signed ε a α b * Complex.sin θ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffA11Signed ε a α b * Complex.cos θ + coeffA12Signed ε a α b * Complex.sin θ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z,
        a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
          b * firstPartial f₂ z ^ 2 = 1) ∧
      (∀ z,
        a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
          b * firstPartial f₁ z ^ 2 = 1) := by
  have hΔ : companionDet a α b 0 0 (-1) ≠ 0 := by
    rw [companionDet_hom, neg_ne_zero, quadDiscr_def]; exact sub_ne_zero.mpr hαab.symm
  have hmain := pde_difference_system_of_branch_twoSigned hab hΔ hα0 hαab hsym hε
    (shiftT2_zero_zero a α b) hper hp0
    (by rwa [ratioR21Signed_hom ε hαab]) (by rwa [ratioR21Signed_hom ε hαab])
    (by rwa [ratioR22Signed_hom ε hαab, ratioR23Signed_hom ε hαab])
    (by rwa [ratioR22Signed_hom ε hαab, ratioR23Signed_hom ε hαab])
  simp only [coeffD11Signed_hom ε hαab, coeffD12Signed_hom ε hαab, shiftT1_zero_zero,
    add_zero] at hmain
  exact ⟨hmain.1, hmain.2.1,
    fun z ↦ by have hq := hmain.2.2.1 z; rw [quadPoly_def] at hq; linear_combination hq,
    fun z ↦ by have hq := hmain.2.2.2 z; rw [quadPoly_def] at hq; linear_combination hq⟩

/-- **Converse sufficiency for Branch (i) of the canonical `+`-branch homogeneous PDE-difference
classification**. -/
theorem hom_pde_difference_system_of_branch_one {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h22_a : homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = 1)
    (h22_b : homRatioR22 a α b * a_lin 0 * Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_a : homRatioR21 a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = homRatioR23 a α b)
    (h21_b : homRatioR21 a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffA11 a α b * Complex.cos θ - coeffA12 a α b * Complex.sin θ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffA11 a α b * Complex.cos θ - coeffA12 a α b * Complex.sin θ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
        b * firstPartial f₂ z ^ 2 = 1) ∧
      (∀ z, a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
        b * firstPartial f₁ z ^ 2 = 1) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one] using
    hom_pde_difference_system_of_branch_oneSigned hab hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hper hp0 (by simpa only [homRatioR22Signed_one] using h22_a)
      (by simpa only [homRatioR22Signed_one] using h22_b)
      (by simpa only [homRatioR21Signed_one, homRatioR23Signed_one] using h21_a)
      (by simpa only [homRatioR21Signed_one, homRatioR23Signed_one] using h21_b)

/-- **Converse sufficiency for Branch (ii) of the canonical `+`-branch homogeneous PDE-difference
classification**. -/
theorem hom_pde_difference_system_of_branch_two {n : ℕ} [NeZero n] {c : Fin n → ℂ}
    {a α b : ℂ} (hab : a * b ≠ 0) (hα0 : α ^ 2 ≠ 0) (hαab : α ^ 2 ≠ a * b)
    (hsym : symEigenDiscr a α b ≠ 0)
    {a_lin : Fin n → ℂ} {Ψ : MvPolynomial (Fin n) ℂ} {b₁ b₂ : ℂ}
    (hper : IsShiftPeriodicPoly c Ψ) (hp0 : MvPolynomial.pderiv 0 Ψ = 0)
    (h21_a : homRatioR21 a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c + b₁ - b₂)) = 1)
    (h21_b : -homRatioR21 a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c + b₁ - b₂)) = 1)
    (h22_a : homRatioR22 a α b * a_lin 0 *
      Complex.exp (I * (linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b)
    (h22_b : -homRatioR22 a α b * a_lin 0 *
      Complex.exp (I * (-linearForm a_lin c - b₁ + b₂)) = homRatioR23 a α b) :
    let f₁ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₁
      coeffA11 a α b * Complex.cos θ - coeffA12 a α b * Complex.sin θ
    let f₂ : (Fin n → ℂ) → ℂ := fun z ↦
      let θ := linearForm a_lin z + MvPolynomial.eval z Ψ - linearForm a_lin c + b₂
      coeffA11 a α b * Complex.cos θ + coeffA12 a α b * Complex.sin θ
    IsFiniteOrderTranscendentalEntire f₁ ∧ IsFiniteOrderTranscendentalEntire f₂ ∧
      (∀ z, a * f₁ (z + c) ^ 2 + 2 * α * f₁ (z + c) * firstPartial f₂ z +
        b * firstPartial f₂ z ^ 2 = 1) ∧
      (∀ z, a * f₂ (z + c) ^ 2 + 2 * α * f₂ (z + c) * firstPartial f₁ z +
        b * firstPartial f₁ z ^ 2 = 1) := by
  simpa only [coeffA11Signed_one, coeffA12Signed_one] using
    hom_pde_difference_system_of_branch_twoSigned hab hα0 hαab hsym (by norm_num : (1 : ℂ) ^ 2 = 1)
      hper hp0 (by simpa only [homRatioR21Signed_one] using h21_a)
      (by simpa only [homRatioR21Signed_one] using h21_b)
      (by simpa only [homRatioR22Signed_one, homRatioR23Signed_one] using h22_a)
      (by simpa only [homRatioR22Signed_one, homRatioR23Signed_one] using h22_b)

end Papers.arxiv_2404_11102
