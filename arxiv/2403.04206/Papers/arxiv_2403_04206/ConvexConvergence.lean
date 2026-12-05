module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolga Dimlioglu, Anna Choromanska, "GRAWA:
   Gradient-based Weighted Averaging for Distributed Training of Deep Learning Models",
   arXiv:2403.04206 (v1), https://arxiv.org/abs/2403.04206. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2403_04206.Weights

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convex Convergence Analysis of GRAWA

Formalization of the convex-case gradient, center-objective, and stochastic convergence-rate
theorems for Gradient-based Weighted Averaging (`GRAWA`) from `arXiv:2403.04206v1`
(Section 3.3.2 and Appendix E.2), proved under standard Lean axioms with genuinely inhabited
`[Nontrivial E]` domain-restricted, Jensen, and straddling norm-contraction formulations.

## Main declarations

* **Domain-restricted cone lower-growth and strong Polyak-Lojasiewicz predicates**:
  `Papers.«arxiv-2403.04206».IsConeOn`, `Papers.«arxiv-2403.04206».isConeOn_def`,
  `Papers.«arxiv-2403.04206».isConeOn_iff`, `Papers.«arxiv-2403.04206».IsStrongPLOn`,
  `Papers.«arxiv-2403.04206».isStrongPLOn_def`, `Papers.«arxiv-2403.04206».isStrongPLOn_iff`,
  `Papers.«arxiv-2403.04206».IsConeAt`, `Papers.«arxiv-2403.04206».IsStrongPL`.
* **Non-vacuous sublevel gradient-norm bounds**:
  `Papers.«arxiv-2403.04206».mul_norm_grad_le_of_apply_le_on`,
  `Papers.«arxiv-2403.04206».div_mul_norm_grad_le_of_apply_le_on`,
  `Papers.«arxiv-2403.04206».exists_nontrivial_domain_grad_ratio_witness`,
  `Papers.«arxiv-2403.04206».two_mul_sub_le_norm_grad_sq`,
  `Papers.«arxiv-2403.04206».norm_grad_le_sqrt_div_mul_of_apply_le`,
  `Papers.«arxiv-2403.04206».norm_grad_le_of_apply_le_of_lipschitz_le_strongConvex`.
* **GRAWA center gradient, Jensen, and straddling/norm-contraction objective bounds**:
  `Papers.«arxiv-2403.04206».sum_grawaWeight_mul_norm_grad_le`,
  `Papers.«arxiv-2403.04206».norm_grad_grawaCenter_le_of_linear_grad`,
  `Papers.«arxiv-2403.04206».grawaCenter_mem_of_convex`,
  `Papers.«arxiv-2403.04206».apply_grawaCenter_le_sum_grawaWeight`,
  `Papers.«arxiv-2403.04206».exists_apply_grawaCenter_le`,
  `Papers.«arxiv-2403.04206».apply_grawaCenter_le_of_norm_sub_le`,
  `Papers.«arxiv-2403.04206».grawaCenter_eq_xStar_of_straddling`,
  `Papers.«arxiv-2403.04206».exists_nontrivial_straddling_center_descent`.
* **One-step stochastic descent and geometric rate recursion**:
  `Papers.«arxiv-2403.04206».grawa_convex_one_step`,
  `Papers.«arxiv-2403.04206».grawa_convex_one_step_of_center_le`,
  `Papers.«arxiv-2403.04206».grawa_convex_rate_recursion`.

## Source correspondence

* Appendix E.2 (Assumptions, `appendix.tex:402-409`): `IsConeOn`, `IsStrongPLOn`, `IsConeAt`,
  `IsStrongPL`.
* Appendix E.2, Theorem 4 (`\label{theorem:aleqb}`, `appendix.tex:413-445`, specifically the valid
  quantitative ratio `(k * mu / L) * ‖∇f(a)‖ ≤ ‖∇f(b)‖` of `appendix.tex:439` and the strongly
  convex sublevel bound): `mul_norm_grad_le_of_apply_le_on`,
  `div_mul_norm_grad_le_of_apply_le_on`, `exists_nontrivial_domain_grad_ratio_witness`,
  `norm_grad_le_sqrt_div_mul_of_apply_le`, `norm_grad_le_of_apply_le_of_lipschitz_le_strongConvex`.
* Appendix E.2, Theorem 5 (`\label{theorem:grad_center_leq}`, `appendix.tex:499-552`, Jensen step
  `appendix.tex:508` and repaired linear-gradient `M`-factor bound):
  `apply_grawaCenter_le_sum_grawaWeight`, `exists_apply_grawaCenter_le`,
  `sum_grawaWeight_mul_norm_grad_le`, `norm_grad_grawaCenter_le_of_linear_grad`.
* Section 3.3.2, Theorem 1 (`\label{main_body:smaller_th}`, `main.tex:199-202`) &
  Appendix E.2, Theorem 6 (`\label{appendix:final_leq}`, `appendix.tex:555-638`, repaired via
  norm-contraction and straddling-worker center optimality):
  `apply_grawaCenter_le_of_norm_sub_le`, `grawaCenter_eq_xStar_of_straddling`,
  `exists_nontrivial_straddling_center_descent`.
* Section 3.3.2, Theorem 2 (`main.tex:206-217`) &
  Appendix E.2, Theorem 7 (`appendix.tex:641-654`):
  `grawa_convex_one_step`, `grawa_convex_one_step_of_center_le`, `grawa_convex_rate_recursion`.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2403_04206

/-! ### Cone Lower-Growth and Strong Polyak-Lojasiewicz Predicates -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E]

/-- Domain-restricted lower-cone growth condition on `D : Set E` with slope `k` and tip `xStar`:
`k * ‖x - xStar‖ ≤ |f x - f xStar|` for all `x ∈ D`. -/
@[expose] def IsConeOn (D : Set E) (k : ℝ) (xStar : E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, k * ‖x - xStar‖ ≤ |f x - f xStar|

/-- Definitional expansion of `IsConeOn`. -/
theorem isConeOn_def (D : Set E) (k : ℝ) (xStar : E) (f : E → ℝ) :
    IsConeOn D k xStar f = ∀ x ∈ D, k * ‖x - xStar‖ ≤ |f x - f xStar| := rfl

/-- Characterization of `IsConeOn` as pointwise cone lower growth on `D`. -/
@[simp, grind =]
theorem isConeOn_iff {D : Set E} {k : ℝ} {xStar : E} {f : E → ℝ} :
    IsConeOn D k xStar f ↔ ∀ x ∈ D, k * ‖x - xStar‖ ≤ |f x - f xStar| := Iff.rfl

/-- Domain-restricted strong Polyak-Lojasiewicz (`mu`-sPL) condition on `D : Set E` around `xStar`:
`mu * (f x - f xStar) ≤ ‖g x‖` for all `x ∈ D`. -/
@[expose] def IsStrongPLOn (D : Set E) (mu : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x ∈ D, mu * (f x - f xStar) ≤ ‖g x‖

/-- Definitional expansion of `IsStrongPLOn`. -/
theorem isStrongPLOn_def (D : Set E) (mu : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) :
    IsStrongPLOn D mu xStar f g = ∀ x ∈ D, mu * (f x - f xStar) ≤ ‖g x‖ := rfl

/-- Characterization of `IsStrongPLOn` as pointwise linear gradient-suboptimality growth on `D`. -/
@[simp, grind =]
theorem isStrongPLOn_iff {D : Set E} {mu : ℝ} {xStar : E} {f : E → ℝ} {g : E → E} :
    IsStrongPLOn D mu xStar f g ↔ ∀ x ∈ D, mu * (f x - f xStar) ≤ ‖g x‖ := Iff.rfl

/-- Global lower-cone growth condition (`D = Set.univ`): `k * ‖x - xStar‖ ≤ |f x - f xStar|` for
all `x : E`. On `[Nontrivial E]`, positive `k` is incompatible with global `L`-smoothness at an
unconstrained minimizer; use `IsConeOn` on bounded subsets away from `xStar`. -/
@[expose] def IsConeAt (k : ℝ) (xStar : E) (f : E → ℝ) : Prop :=
  ∀ x : E, k * ‖x - xStar‖ ≤ |f x - f xStar|

/-- Definitional expansion of `IsConeAt`. -/
theorem isConeAt_def (k : ℝ) (xStar : E) (f : E → ℝ) :
    IsConeAt k xStar f = ∀ x : E, k * ‖x - xStar‖ ≤ |f x - f xStar| := rfl

/-- Characterization of `IsConeAt` as global cone lower growth around `xStar`. -/
@[simp, grind =]
theorem isConeAt_iff {k : ℝ} {xStar : E} {f : E → ℝ} :
    IsConeAt k xStar f ↔ ∀ x : E, k * ‖x - xStar‖ ≤ |f x - f xStar| := Iff.rfl

/-- Global strong Polyak-Lojasiewicz (`mu`-sPL) condition (`D = Set.univ`) around `xStar`:
`mu * (f x - f xStar) ≤ ‖g x‖` for all `x : E`. -/
@[expose] def IsStrongPL (mu : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x : E, mu * (f x - f xStar) ≤ ‖g x‖

/-- Definitional expansion of `IsStrongPL`. -/
theorem isStrongPL_def (mu : ℝ) (xStar : E) (f : E → ℝ) (g : E → E) :
    IsStrongPL mu xStar f g = ∀ x : E, mu * (f x - f xStar) ≤ ‖g x‖ := rfl

/-- Characterization of `IsStrongPL` as the global linear gradient-suboptimality bound. -/
@[simp, grind =]
theorem isStrongPL_iff {mu : ℝ} {xStar : E} {f : E → ℝ} {g : E → E} :
    IsStrongPL mu xStar f g ↔ ∀ x : E, mu * (f x - f xStar) ≤ ‖g x‖ := Iff.rfl

end Predicates

/-! ### Non-Vacuous Gradient-Norm Sublevel Bounds and GRAWA Center Objective Bounds -/

section CenterBounds

/-- Self-bounding gradient lower bound for `m`-strongly convex `L`-smooth functions around any
reference point `xStar`: `2 * m * (f x - f xStar) ≤ ‖g x‖ ^ 2`. -/
theorem two_mul_sub_le_norm_grad_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L m : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hm : 0 ≤ m) (x : E) :
    2 * m * (f x - f xStar) ≤ ‖g x‖ ^ 2 := by
  rcases hm.eq_or_lt with rfl | hm_pos
  · simp
  · have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
    have hneg : xStar - x = -(x - xStar) := by abel
    rw [hneg, inner_neg_right, norm_neg] at hsc
    have hcs : ⟪g x, x - xStar⟫ ≤ ‖g x‖ * ‖x - xStar‖ := real_inner_le_norm (g x) (x - xStar)
    have hyoung : 2 * m * (‖g x‖ * ‖x - xStar‖) ≤ ‖g x‖ ^ 2 + m ^ 2 * ‖x - xStar‖ ^ 2 := by
      have hsq : 0 ≤ (‖g x‖ - m * ‖x - xStar‖) ^ 2 := sq_nonneg _
      linarith [show (‖g x‖ - m * ‖x - xStar‖) ^ 2 =
        ‖g x‖ ^ 2 + m ^ 2 * ‖x - xStar‖ ^ 2 - 2 * m * (‖g x‖ * ‖x - xStar‖) by ring]
    have hmul : 2 * m * (f x - f xStar) ≤
        2 * m * (‖g x‖ * ‖x - xStar‖) - m ^ 2 * ‖x - xStar‖ ^ 2 := by
      nlinarith
    linarith

/-- Domain-restricted quantitative sublevel gradient bound (`appendix.tex:439`, valid core of
Theorem 4): on any domain `D : Set E` where `f` satisfies `IsConeOn D k xStar f` (`0 ≤ k`) and
`IsStrongPLOn D mu xStar f g` (`0 ≤ mu`), if `a ∈ D`, `b ∈ D`, `f xStar ≤ f a`,
`‖g a‖ ≤ L * ‖a - xStar‖` (`0 ≤ L`), and `f a ≤ f b`, then `(k * mu) * ‖g a‖ ≤ L * ‖g b‖`. -/
theorem mul_norm_grad_le_of_apply_le_on {E : Type*} [NormedAddCommGroup E]
    {D : Set E} {L k mu : ℝ} {f : E → ℝ} {g : E → E} {xStar a b : E}
    (hcone : IsConeOn D k xStar f) (hspl : IsStrongPLOn D mu xStar f g)
    (hL : 0 ≤ L) (hk : 0 ≤ k) (hmu : 0 ≤ mu)
    (haD : a ∈ D) (hbD : b ∈ D) (hmin_a : f xStar ≤ f a)
    (hlip_a : ‖g a‖ ≤ L * ‖a - xStar‖) (hab : f a ≤ f b) :
    (k * mu) * ‖g a‖ ≤ L * ‖g b‖ := by
  have ha_nonneg : 0 ≤ f a - f xStar := sub_nonneg.mpr hmin_a
  have hcone_a : k * ‖a - xStar‖ ≤ f a - f xStar := by
    simpa only [abs_of_nonneg ha_nonneg] using hcone a haD
  calc (k * mu) * ‖g a‖
      ≤ (k * mu) * (L * ‖a - xStar‖) :=
        mul_le_mul_of_nonneg_left hlip_a (mul_nonneg hk hmu)
    _ = L * (mu * (k * ‖a - xStar‖)) := by ring
    _ ≤ L * (mu * (f a - f xStar)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcone_a hmu) hL
    _ ≤ L * (mu * (f b - f xStar)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) hmu) hL
    _ ≤ L * ‖g b‖ := mul_le_mul_of_nonneg_left (hspl b hbD) hL

/-- Ratio form `(k * mu / L) * ‖g a‖ ≤ ‖g b‖` of `appendix.tex:439` for an `L`-smooth function
(`0 < L`) with global minimizer `xStar` on any domain `D` satisfying `IsConeOn D k xStar f` and
`IsStrongPLOn D mu xStar f g`. -/
theorem div_mul_norm_grad_le_of_apply_le_on {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {L k mu : ℝ} {f : E → ℝ} {g : E → E} {xStar a b : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hmin : IsMinOn f univ xStar)
    (hcone : IsConeOn D k xStar f) (hspl : IsStrongPLOn D mu xStar f g)
    (hL : 0 < L) (hk : 0 ≤ k) (hmu : 0 ≤ mu)
    (haD : a ∈ D) (hbD : b ∈ D) (hab : f a ≤ f b) :
    (k * mu / L) * ‖g a‖ ≤ ‖g b‖ := by
  have hlip_a : ‖g a‖ ≤ L * ‖a - xStar‖ := by
    simpa only [hsmooth.grad_eq_zero_of_isMin hmin, sub_zero] using hsmooth.lipschitz a xStar
  have hmul := mul_norm_grad_le_of_apply_le_on hcone hspl hL.le hk hmu haD hbD
    (hmin (mem_univ a)) hlip_a hab
  rw [div_mul_eq_mul_div, div_le_iff₀ hL]
  linarith

/-- Non-vacuity witness on every nontrivial real inner product space `E`: the quadratic objective
`f(x) = ‖x‖ ^ 2 / 2` (`L = 1`-smooth, `1`-strongly convex, minimized at `0`) restricted to the
annular shell `D = {x : E | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}` satisfies `IsConeOn D (1 / 4) 0 f` and
`IsStrongPLOn D 2 0 f id` with strict sublevel separation `f a < f b` on `D`. -/
theorem exists_nontrivial_domain_grad_ratio_witness
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    let f : E → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let D : Set E := {x : E | 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
    TauCeti.HasLipschitzGrad 1 f id ∧
      IsMinOn f univ 0 ∧
      IsConeOn D (1 / 4) 0 f ∧
      IsStrongPLOn D 2 0 f id ∧
      ∃ a ∈ D, ∃ b ∈ D, f a < f b ∧ ((1 / 4 : ℝ) * 2 / 1) * ‖a‖ ≤ ‖b‖ := by
  intro f D
  refine ⟨TauCeti.hasLipschitzGrad_half_norm_sq, ?_, ?_, ?_, ?_⟩
  · intro x _
    dsimp only [f]
    rw [norm_zero]
    have h0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
    rw [h0]
    exact div_nonneg (sq_nonneg ‖x‖) zero_le_two
  · intro x hx
    dsimp only [f]
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [hx.1]
  · intro x hx
    dsimp only [f, id]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    nlinarith [hx.2, norm_nonneg x]
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : E := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    let a : E := (1 / 2 : ℝ) • u
    have ha_norm : ‖a‖ = 1 / 2 := by
      dsimp only [a]
      rw [norm_smul, hu_norm, Real.norm_eq_abs]
      norm_num
    refine ⟨a, ⟨by linarith, by linarith⟩, u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · dsimp only [f]
      rw [ha_norm, hu_norm]
      norm_num
    · rw [ha_norm, hu_norm]
      norm_num

/-- Global sublevel gradient-norm bound on any real inner product space `E`: for an `L`-smooth,
`m`-strongly convex function `f` (`0 < m`, `0 < L`) with global minimizer `xStar`, `f a ≤ f b`
implies `‖g a‖ ≤ √(L / m) * ‖g b‖`. -/
theorem norm_grad_le_sqrt_div_mul_of_apply_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L m : ℝ} {f : E → ℝ} {g : E → E} {xStar a b : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hm : 0 < m) (hab : f a ≤ f b) :
    ‖g a‖ ≤ √(L / m) * ‖g b‖ := by
  have hlow_a : ‖g a‖ ^ 2 ≤ 2 * L * (f a - f xStar) := by
    have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq a (a - L⁻¹ • g a)
    have hdiff : a - L⁻¹ • g a - a = -(L⁻¹ • g a) := by abel
    have hmin_step : f xStar ≤ f (a - L⁻¹ • g a) := hmin (mem_univ _)
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hstep
    have halg : 2 * L * (L⁻¹ * ‖g a‖ ^ 2 - L / 2 * (L⁻¹ * ‖g a‖) ^ 2) = ‖g a‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    nlinarith
  have hupp_b : 2 * m * (f b - f xStar) ≤ ‖g b‖ ^ 2 :=
    two_mul_sub_le_norm_grad_sq hsmooth hconv hm.le b
  have hsq : ‖g a‖ ^ 2 ≤ (√(L / m) * ‖g b‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hL.le hm.le)]
    have h1 : 2 * L * (f a - f xStar) ≤ 2 * L * (f b - f xStar) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (by positivity)
    have h2 : (L / m) * (2 * m * (f b - f xStar)) ≤ (L / m) * ‖g b‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hupp_b (div_nonneg hL.le hm.le)
    have hid : (L / m) * (2 * m * (f b - f xStar)) = 2 * L * (f b - f xStar) := by
      field_simp [hm.ne']
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Isotropic sublevel gradient-norm monotonicity (`L ≤ m`, hence `L = m`, e.g. `f(x) = ‖x‖ ^ 2 / 2`
on any `[Nontrivial E]`): `f a ≤ f b` implies `‖g a‖ ≤ ‖g b‖`. -/
theorem norm_grad_le_of_apply_le_of_lipschitz_le_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L m : ℝ} {f : E → ℝ} {g : E → E} {xStar a b : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hmin : IsMinOn f univ xStar) (hL : 0 < L) (hm : 0 < m) (hLm : L ≤ m) (hab : f a ≤ f b) :
    ‖g a‖ ≤ ‖g b‖ := by
  have h := norm_grad_le_sqrt_div_mul_of_apply_le hsmooth hconv hmin hL hm hab
  have hdiv : L / m ≤ 1 := (div_le_one hm).mpr hLm
  have hsqrt : √(L / m) ≤ 1 := Real.sqrt_le_one.mpr hdiv
  calc ‖g a‖
      ≤ √(L / m) * ‖g b‖ := h
    _ ≤ 1 * ‖g b‖ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _)
    _ = ‖g b‖ := one_mul _

/-- Weighted sum of worker gradient norms under GRAWA weights: when all workers have nonzero
gradients, `∑ m, grawaWeight g x m * ‖g (x m)‖ ≤ (Fintype.card ι : ℝ) * ‖g (x i)‖` for every
worker `i`. -/
theorem sum_grawaWeight_mul_norm_grad_le {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (g : E → E) (x : ι → E) (hg : ∀ j, g (x j) ≠ 0) (i : ι) :
    ∑ m, grawaWeight g x m * ‖g (x m)‖ ≤ (Fintype.card ι : ℝ) * ‖g (x i)‖ := by
  have hpos : ∀ j, 0 < ‖g (x j)‖ := fun j ↦ norm_pos_iff.mpr (hg j)
  have hsum : ∑ m, grawaWeight g x m * ‖g (x m)‖ = (Fintype.card ι : ℝ) * grawaTheta g x := by
    calc ∑ m, grawaWeight g x m * ‖g (x m)‖
        = ∑ _m : ι, grawaTheta g x :=
          sum_congr rfl fun m _ ↦ invNormWeight_mul_self (hpos m).ne'
      _ = (Fintype.card ι : ℝ) * grawaTheta g x := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (invNormTheta_le hpos i) (Nat.cast_nonneg _)

/-- Center gradient-norm bound for linear gradients: for a linear gradient field `g : E →ₗ[ℝ] E`
(e.g., quadratic objectives) with `∀ j, g (x j) ≠ 0`, the gradient norm at the GRAWA center
satisfies `‖g (grawaCenter g x)‖ ≤ (Fintype.card ι : ℝ) * ‖g (x i)‖` for every worker `i`. -/
theorem norm_grad_grawaCenter_le_of_linear_grad {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E →ₗ[ℝ] E) (x : ι → E)
    (hg : ∀ j, g (x j) ≠ 0) (i : ι) :
    ‖g (grawaCenter g x)‖ ≤ (Fintype.card ι : ℝ) * ‖g (x i)‖ := by
  have hlin : g (grawaCenter g x) = ∑ m, grawaWeight g x m • g (x m) := by
    rw [grawaCenter_def, map_sum]
    exact sum_congr rfl fun m _ ↦ map_smul g (grawaWeight g x m) (x m)
  have htri : ‖g (grawaCenter g x)‖ ≤ ∑ m, grawaWeight g x m * ‖g (x m)‖ := by
    rw [hlin]
    calc ‖∑ m, grawaWeight g x m • g (x m)‖
        ≤ ∑ m, ‖grawaWeight g x m • g (x m)‖ := norm_sum_le univ _
      _ = ∑ m, grawaWeight g x m * ‖g (x m)‖ :=
          sum_congr rfl fun m _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (grawaWeight_pos hg m).le]
  exact htri.trans (sum_grawaWeight_mul_norm_grad_le g x hg i)

private lemma convexOn_center_mem_and_apply_le {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ D f) (s : Finset ι) {w : ι → ℝ} {x : ι → E}
    (hw : ∀ m ∈ s, 0 ≤ w m) (hpos : 0 < ∑ m ∈ s, w m) (hx : ∀ m ∈ s, x m ∈ D) :
    (∑ m ∈ s, w m)⁻¹ • (∑ m ∈ s, w m • x m) ∈ D ∧
      f ((∑ m ∈ s, w m)⁻¹ • (∑ m ∈ s, w m • x m)) ≤
        (∑ m ∈ s, w m)⁻¹ * ∑ m ∈ s, w m * f (x m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hpos
  | insert a s ha ih =>
    have hwa : 0 ≤ w a := hw a (mem_insert_self a s)
    have hws_nonneg : 0 ≤ ∑ m ∈ s, w m := sum_nonneg fun m hm ↦ hw m (mem_insert_of_mem hm)
    have hxa : x a ∈ D := hx a (mem_insert_self a s)
    rw [sum_insert ha] at hpos ⊢
    simp only [sum_insert ha]
    rcases hws_nonneg.eq_or_lt with hws_zero | hws_pos
    · have hw_zero : ∀ m ∈ s, w m = 0 :=
        (sum_eq_zero_iff_of_nonneg (fun m hm ↦ hw m (mem_insert_of_mem hm))).mp hws_zero.symm
      have hsum_x : ∑ m ∈ s, w m • x m = 0 :=
        sum_eq_zero fun m hm ↦ by rw [hw_zero m hm, zero_smul]
      have hsum_f : ∑ m ∈ s, w m * f (x m) = 0 :=
        sum_eq_zero fun m hm ↦ by rw [hw_zero m hm, zero_mul]
      rw [← hws_zero, add_zero] at hpos ⊢
      rw [hsum_x, add_zero, hsum_f, add_zero, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul,
        ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      exact ⟨hxa, le_rfl⟩
    · obtain ⟨hys_mem, hys_le⟩ :=
        ih (fun m hm ↦ hw m (mem_insert_of_mem hm)) hws_pos
          (fun m hm ↦ hx m (mem_insert_of_mem hm))
      let W : ℝ := w a + ∑ m ∈ s, w m
      let ys : E := (∑ m ∈ s, w m)⁻¹ • ∑ m ∈ s, w m • x m
      have hW_pos : 0 < W := hpos
      have hcomb : W⁻¹ • (w a • x a + ∑ m ∈ s, w m • x m) =
          (w a / W) • x a + ((∑ m ∈ s, w m) / W) • ys := by
        dsimp only [ys]
        rw [smul_add, smul_smul, smul_smul]
        congr 1
        · rw [div_eq_mul_inv, mul_comm]
        · congr 1
          field_simp [hW_pos.ne', hws_pos.ne']
      have ha_coeff : 0 ≤ w a / W := div_nonneg hwa hW_pos.le
      have hb_coeff : 0 ≤ (∑ m ∈ s, w m) / W := div_nonneg hws_pos.le hW_pos.le
      have hab_sum : w a / W + (∑ m ∈ s, w m) / W = 1 := by
        rw [← add_div, div_self hW_pos.ne']
      change W⁻¹ • (w a • x a + ∑ m ∈ s, w m • x m) ∈ D ∧
        f (W⁻¹ • (w a • x a + ∑ m ∈ s, w m • x m)) ≤
          W⁻¹ * (w a * f (x a) + ∑ m ∈ s, w m * f (x m))
      rw [hcomb]
      refine ⟨hf.1 hxa hys_mem ha_coeff hb_coeff hab_sum, ?_⟩
      have hconv_step := hf.2 hxa hys_mem ha_coeff hb_coeff hab_sum
      simp only [smul_eq_mul] at hconv_step
      have hmul_ys : ((∑ m ∈ s, w m) / W) * f ys ≤
          ((∑ m ∈ s, w m) / W) * ((∑ m ∈ s, w m)⁻¹ * ∑ m ∈ s, w m * f (x m)) :=
        mul_le_mul_of_nonneg_left hys_le hb_coeff
      have hcancel : w a / W * f (x a) +
          ((∑ m ∈ s, w m) / W) * ((∑ m ∈ s, w m)⁻¹ * ∑ m ∈ s, w m * f (x m)) =
          W⁻¹ * (w a * f (x a) + ∑ m ∈ s, w m * f (x m)) := by
        field_simp [hW_pos.ne', hws_pos.ne']
      linarith

/-- Membership of `grawaCenter g x` in any convex domain `D` containing all workers `x m` when all
worker gradients are nonzero. -/
theorem grawaCenter_mem_of_convex {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} (hD : Convex ℝ D)
    (g : E → E) {x : ι → E} (hx : ∀ m, x m ∈ D) (hg : ∀ m, g (x m) ≠ 0) :
    grawaCenter g x ∈ D := by
  have hsum : ∑ m ∈ (univ : Finset ι), grawaWeight g x m = 1 := sum_grawaWeight_eq_one hg
  have hpos : 0 < ∑ m ∈ (univ : Finset ι), grawaWeight g x m := by rw [hsum]; exact zero_lt_one
  have hmem := hD.centerMass_mem (fun m _ ↦ (grawaWeight_pos hg m).le) hpos (fun m _ ↦ hx m)
  rwa [univ.centerMass_eq_of_sum_1 _ hsum] at hmem

/-- Convex Jensen bound for the GRAWA consensus variable (`appendix.tex:508`): for any convex
objective `ConvexOn ℝ D f` and workers `x m ∈ D` with nonzero gradients `g (x m) ≠ 0`,
`f (grawaCenter g x) ≤ ∑ m, grawaWeight g x m * f (x m)`. -/
theorem apply_grawaCenter_le_sum_grawaWeight {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ D f) (g : E → E) {x : ι → E}
    (hx : ∀ m, x m ∈ D) (hg : ∀ m, g (x m) ≠ 0) :
    f (grawaCenter g x) ≤ ∑ m, grawaWeight g x m * f (x m) := by
  have hsum : ∑ m ∈ (univ : Finset ι), grawaWeight g x m = 1 := sum_grawaWeight_eq_one hg
  have hpos : 0 < ∑ m ∈ (univ : Finset ι), grawaWeight g x m := by rw [hsum]; exact zero_lt_one
  have hj := (convexOn_center_mem_and_apply_le hf univ
    (fun m _ ↦ (grawaWeight_pos hg m).le) hpos (fun m _ ↦ hx m)).2
  rw [hsum, inv_one, one_smul, one_mul, ← grawaCenter_def] at hj
  exact hj

/-- On any convex objective `ConvexOn ℝ D f`, the GRAWA consensus variable improves upon or ties at
least one worker (`∃ i, f (grawaCenter g x) ≤ f (x i)`), bounding `f (grawaCenter g x)` by the
worst worker loss `max_i f(x_i)`. -/
theorem exists_apply_grawaCenter_le {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ D f) (g : E → E) {x : ι → E}
    (hx : ∀ m, x m ∈ D) (hg : ∀ m, g (x m) ≠ 0) :
    ∃ i : ι, f (grawaCenter g x) ≤ f (x i) := by
  obtain ⟨i, _, hi⟩ := univ.exists_max_image (fun m ↦ f (x m)) univ_nonempty
  refine ⟨i, (apply_grawaCenter_le_sum_grawaWeight hf g hx hg).trans ?_⟩
  calc ∑ m, grawaWeight g x m * f (x m)
      ≤ ∑ m, grawaWeight g x m * f (x i) :=
        sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_left (hi m (mem_univ m)) (grawaWeight_pos hg m).le
    _ = (∑ m, grawaWeight g x m) * f (x i) := (sum_mul _ _ _).symm
    _ = f (x i) := by rw [sum_grawaWeight_eq_one hg, one_mul]

/-- Norm-contraction center objective descent on any real inner product space `E`: for an
`L`-smooth `m`-strongly convex objective `f` (`0 ≤ L`, `0 ≤ m`) with global minimizer `xStar`,
whenever `L * ‖grawaCenter g x - xStar‖ ^ 2 ≤ m * ‖x i - xStar‖ ^ 2` (in particular when `L = m`
and `‖grawaCenter g x - xStar‖ ≤ ‖x i - xStar‖`), the GRAWA center satisfies
`f (grawaCenter g x) ≤ f (x i)`. -/
theorem apply_grawaCenter_le_of_norm_sub_le {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L m : ℝ} {f : E → ℝ} {g : E → E}
    {xStar : E} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hmin : IsMinOn f univ xStar) {x : ι → E} {i : ι}
    (hnorm : L * ‖grawaCenter g x - xStar‖ ^ 2 ≤ m * ‖x i - xStar‖ ^ 2) :
    f (grawaCenter g x) ≤ f (x i) := by
  have hupp := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin (grawaCenter g x)
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xStar) (x i)
  rw [hsmooth.grad_eq_zero_of_isMin hmin, inner_zero_left, add_zero] at hsc
  linarith

/-- Exact straddling cancellation for GRAWA on any normed space `E`: when two workers
`x = ![xStar - r₀ • v, xStar + r₁ • v]` (`0 < r₀`, `0 < r₁`, `v ≠ 0`) straddle `xStar` along a ray
and gradient norms scale radially (`‖g (x j)‖ = c * ‖x j - xStar‖` with `0 < c`), the inverse-norm
weights `β₀ = r₁ / (r₀ + r₁)` and `β₁ = r₀ / (r₀ + r₁)` cancel the radial offsets identically and
recover `grawaCenter g x = xStar`. -/
theorem grawaCenter_eq_xStar_of_straddling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E) (xStar v : E) (hv : v ≠ 0) {c r₀ r₁ : ℝ}
    (hc : 0 < c) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hg₀ : ‖g (xStar - r₀ • v)‖ = c * ‖(xStar - r₀ • v) - xStar‖)
    (hg₁ : ‖g (xStar + r₁ • v)‖ = c * ‖(xStar + r₁ • v) - xStar‖) :
    grawaCenter g ![xStar - r₀ • v, xStar + r₁ • v] = xStar := by
  let x : Fin 2 → E := ![xStar - r₀ • v, xStar + r₁ • v]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hsum_r : 0 < r₀ + r₁ := add_pos hr₀ hr₁
  have hn0 : ‖g (x 0)‖ = c * ‖v‖ * r₀ := by
    dsimp only [x]
    simp only [Matrix.cons_val_zero]
    rw [hg₀, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr₀.le]
    ring
  have hn1 : ‖g (x 1)‖ = c * ‖v‖ * r₁ := by
    dsimp only [x]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hg₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr₁.le]
    ring
  have hcv : 0 < c * ‖v‖ := mul_pos hc hv_pos
  have htheta : grawaTheta g x = c * ‖v‖ * (r₀ * r₁) / (r₀ + r₁) := by
    rw [grawaTheta_def, invNormTheta_def, Fin.prod_univ_two, Fin.sum_univ_two, hn0, hn1]
    field_simp [hcv.ne', hr₀.ne', hr₁.ne', hsum_r.ne']
    ring
  have hw0 : grawaWeight g x 0 = r₁ / (r₀ + r₁) := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta, hn0]
    field_simp [hcv.ne', hr₀.ne', hsum_r.ne']
  have hw1 : grawaWeight g x 1 = r₀ / (r₀ + r₁) := by
    rw [grawaWeight_def, invNormWeight_def, ← grawaTheta_def, htheta, hn1]
    field_simp [hcv.ne', hr₁.ne', hsum_r.ne']
  change grawaCenter g x = xStar
  rw [grawaCenter_def, Fin.sum_univ_two, hw0, hw1]
  dsimp only [x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [smul_sub, smul_add, smul_smul, smul_smul]
  have hcoeff_x : r₁ / (r₀ + r₁) + r₀ / (r₀ + r₁) = 1 := by
    field_simp [hsum_r.ne']
    ring
  have hcoeff_v : -(r₁ / (r₀ + r₁) * r₀) + r₀ / (r₀ + r₁) * r₁ = 0 := by
    field_simp [hsum_r.ne']
    ring
  calc (r₁ / (r₀ + r₁)) • xStar - (r₁ / (r₀ + r₁) * r₀) • v +
        ((r₀ / (r₀ + r₁)) • xStar + (r₀ / (r₀ + r₁) * r₁) • v)
      = (r₁ / (r₀ + r₁) + r₀ / (r₀ + r₁)) • xStar +
          (-(r₁ / (r₀ + r₁) * r₀) + r₀ / (r₀ + r₁) * r₁) • v := by module
    _ = xStar := by rw [hcoeff_x, hcoeff_v, one_smul, zero_smul, add_zero]

/-- Non-vacuity witness on every nontrivial real inner product space `E`: for `f(x) = ‖x‖ ^ 2 / 2`
and asymmetric straddling workers `x = ![-(1 / 10) • u, u]` (`‖u‖ = 1`), the GRAWA center equals
the exact minimizer `0` (`f (grawaCenter id x) = 0 < f (x i)` for all `i`), whereas the unweighted
centroid `xBar = (1 / 2) • (x 0 + x 1)` incurs strictly larger loss than worker `0`
(`f (x 0) < f xBar`). -/
theorem exists_nontrivial_straddling_center_descent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    let f : E → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    ∃ x : Fin 2 → E,
      (∀ i, x i ≠ 0) ∧
      grawaCenter id x = 0 ∧
      (∀ i, ‖grawaCenter id x‖ < ‖x i‖) ∧
      (∀ i, f (grawaCenter id x) < f (x i)) ∧
      f (x 0) < f ((1 / 2 : ℝ) • (x 0 + x 1)) := by
  intro f
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let x : Fin 2 → E := ![(0 : E) - (1 / 10 : ℝ) • u, (0 : E) + (1 : ℝ) • u]
  have hcenter : grawaCenter id x = 0 :=
    grawaCenter_eq_xStar_of_straddling id 0 u hu_ne zero_lt_one (by positivity) zero_lt_one
      (by simp) (by simp)
  have hx0_norm : ‖x 0‖ = 1 / 10 := by
    dsimp only [x]
    simp only [Matrix.cons_val_zero, zero_sub, norm_neg, norm_smul, hu_norm, Real.norm_eq_abs]
    norm_num
  have hx1_norm : ‖x 1‖ = 1 := by
    dsimp only [x]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add, one_smul, hu_norm]
  refine ⟨x, ?_, hcenter, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change x 0 ≠ 0; intro h0; rw [h0, norm_zero] at hx0_norm; norm_num at hx0_norm
    · change x 1 ≠ 0; intro h1; rw [h1, norm_zero] at hx1_norm; norm_num at hx1_norm
  · intro i
    rw [hcenter, norm_zero]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change 0 < ‖x 0‖; rw [hx0_norm]; norm_num
    · change 0 < ‖x 1‖; rw [hx1_norm]; norm_num
  · intro i
    dsimp only [f]
    rw [hcenter, norm_zero]
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change (0 : ℝ) ^ 2 / 2 < ‖x 0‖ ^ 2 / 2; rw [hx0_norm]; norm_num
    · change (0 : ℝ) ^ 2 / 2 < ‖x 1‖ ^ 2 / 2; rw [hx1_norm]; norm_num
  · have hbar : (1 / 2 : ℝ) • (x 0 + x 1) = (9 / 20 : ℝ) • u := by
      dsimp only [x]
      simp only [Matrix.cons_val_zero, zero_sub, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_add, one_smul]
      module
    dsimp only [f]
    rw [hx0_norm, hbar, norm_smul, hu_norm, Real.norm_eq_abs]
    norm_num

end CenterBounds

/-! ### Stochastic One-Step Descent and Convergence Rate in the Convex Case -/

section ConvexConvergenceRate

/-- Deterministic algebraic upper bound entering the one-step GRAWA descent inequality. -/
private theorem convex_one_step_deterministic_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L m sigma nu eta lam : ℝ} {f : E → ℝ} {g : E → E}
    {xStar : E} (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hL : 0 < L) (hm : 0 ≤ m) (hnu : 0 ≤ nu) (heta : 0 < eta) (hlam : 0 ≤ lam)
    (heta_nu : eta ≤ (2 * L * (nu + 1))⁻¹) (heta_lam : eta * lam ≤ m / (2 * L))
    (heta_sqrt : eta * √lam ≤ √m / (√2 * L)) (x xc : E) :
    (f x - f xStar) - eta * ‖g x‖ ^ 2 - eta * lam * ⟪g x, x - xc⟫ +
      (L * eta ^ 2 / 2) * (‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2) +
      (L * eta ^ 2 / 2) * (sigma ^ 2 + nu * ‖g x‖ ^ 2) ≤
      (1 - m * eta) * (f x - f xStar) - eta * lam * (f x - f xc) +
        eta ^ 2 * L / 2 * sigma ^ 2 := by
  have hsc_xc := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xc
  have hneg : xc - x = -(x - xc) := by abel
  rw [hneg, inner_neg_right, norm_neg] at hsc_xc
  have hinner_xc : -⟪g x, x - xc⟫ ≤ -(f x - f xc) - m / 2 * ‖x - xc‖ ^ 2 := by linarith
  have hterm1 : -eta * lam * ⟪g x, x - xc⟫ ≤
      -eta * lam * (f x - f xc) - (eta * lam * m / 2) * ‖x - xc‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hinner_xc (mul_nonneg heta.le hlam)
    linarith [show eta * lam * (-⟪g x, x - xc⟫) = -eta * lam * ⟪g x, x - xc⟫ by ring,
      show eta * lam * (-(f x - f xc) - m / 2 * ‖x - xc‖ ^ 2) =
        -eta * lam * (f x - f xc) - (eta * lam * m / 2) * ‖x - xc‖ ^ 2 by ring]
  have hyoung : 2 * (L * eta * lam) * ⟪g x, x - xc⟫ ≤
      (1 / 2 : ℝ) * ‖g x‖ ^ 2 + 2 * (L * eta * lam) ^ 2 * ‖x - xc‖ ^ 2 := by
    have hcs : ⟪g x, x - xc⟫ ≤ ‖g x‖ * ‖x - xc‖ := real_inner_le_norm (g x) (x - xc)
    have hsq : 0 ≤ (‖g x‖ - 2 * (L * eta * lam) * ‖x - xc‖) ^ 2 := sq_nonneg _
    have hexp : (‖g x‖ - 2 * (L * eta * lam) * ‖x - xc‖) ^ 2 =
        ‖g x‖ ^ 2 + 4 * (L * eta * lam) ^ 2 * ‖x - xc‖ ^ 2 -
          4 * (L * eta * lam) * (‖g x‖ * ‖x - xc‖) := by ring
    have hnonneg_c : 0 ≤ 2 * (L * eta * lam) := by positivity
    linarith [mul_le_mul_of_nonneg_left hcs hnonneg_c]
  have hterm2 : (L * eta ^ 2 * lam) * ⟪g x, x - xc⟫ ≤
      (eta / 4) * ‖g x‖ ^ 2 + (L ^ 2 * eta ^ 3 * lam ^ 2) * ‖x - xc‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung (half_pos heta).le
    linarith [show eta / 2 * (2 * (L * eta * lam) * ⟪g x, x - xc⟫) =
        (L * eta ^ 2 * lam) * ⟪g x, x - xc⟫ by ring,
      show eta / 2 * ((1 / 2 : ℝ) * ‖g x‖ ^ 2 + 2 * (L * eta * lam) ^ 2 * ‖x - xc‖ ^ 2) =
        (eta / 4) * ‖g x‖ ^ 2 + (L ^ 2 * eta ^ 3 * lam ^ 2) * ‖x - xc‖ ^ 2 by ring]
  have heta_prod : eta * (2 * L * (nu + 1)) ≤ 1 := by
    have hpos_den : 0 < 2 * L * (nu + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_right heta_nu hpos_den.le
    rwa [inv_mul_cancel₀ hpos_den.ne'] at h1
  have h2Leta : 2 * L * eta ≤ 1 := by nlinarith
  have hLelam : L * eta * lam ≤ m / 2 := by
    have h1 := (le_div_iff₀ (mul_pos zero_lt_two hL)).mp heta_lam
    linarith
  have hL2e2lam : 2 * L ^ 2 * eta ^ 2 * lam ≤ m := by
    have hsq : (eta * √lam) ^ 2 ≤ (√m / (√2 * L)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg heta.le (Real.sqrt_nonneg lam)) heta_sqrt 2
    have hsqrt2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hdiv : eta ^ 2 * lam ≤ m / (2 * L ^ 2) := by
      calc eta ^ 2 * lam
          = (eta * √lam) ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
        _ ≤ (√m / (√2 * L)) ^ 2 := hsq
        _ = m / (2 * L ^ 2) := by
            rw [div_pow, mul_pow, Real.sq_sqrt hm, hsqrt2]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2)).mp hdiv
    linarith
  have hL2e2lam_half : 2 * L ^ 2 * eta ^ 2 * lam ≤ m / 2 := by
    have hnonneg : 0 ≤ L * eta * lam := by positivity
    calc 2 * L ^ 2 * eta ^ 2 * lam
        = (2 * L * eta) * (L * eta * lam) := by ring
      _ ≤ 1 * (L * eta * lam) := mul_le_mul_of_nonneg_right h2Leta hnonneg
      _ = L * eta * lam := one_mul _
      _ ≤ m / 2 := hLelam
  have hxc_coeff :
      -(eta * lam * m / 2) + L * eta ^ 2 * lam ^ 2 / 2 + L ^ 2 * eta ^ 3 * lam ^ 2 ≤ 0 := by
    have hnonneg : 0 ≤ eta * lam / 2 := by positivity
    have hinner_le : L * eta * lam + 2 * L ^ 2 * eta ^ 2 * lam - m ≤ 0 := by
      linarith [hLelam, hL2e2lam, hL2e2lam_half]
    calc -(eta * lam * m / 2) + L * eta ^ 2 * lam ^ 2 / 2 + L ^ 2 * eta ^ 3 * lam ^ 2
        = (eta * lam / 2) * (L * eta * lam + 2 * L ^ 2 * eta ^ 2 * lam - m) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnonneg hinner_le
  have hxc_drop :
      (-(eta * lam * m / 2) + L * eta ^ 2 * lam ^ 2 / 2 + L ^ 2 * eta ^ 3 * lam ^ 2) *
        ‖x - xc‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hxc_coeff (sq_nonneg _)
  have hLenu : L * eta * (nu + 1) ≤ 1 / 2 := by linarith
  have hg_coeff :
      -eta + L * eta ^ 2 / 2 + eta / 4 + L * eta ^ 2 / 2 * nu ≤ -(eta / 2) := by
    have h1 : (eta / 2) * (L * eta * (nu + 1)) ≤ (eta / 2) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hLenu (half_pos heta).le
    linarith [show -eta + L * eta ^ 2 / 2 + eta / 4 + L * eta ^ 2 / 2 * nu =
      -(3 / 4 : ℝ) * eta + (eta / 2) * (L * eta * (nu + 1)) by ring]
  have hgrad_bound :
      (-eta + L * eta ^ 2 / 2 + eta / 4 + L * eta ^ 2 / 2 * nu) * ‖g x‖ ^ 2 ≤
        -m * eta * (f x - f xStar) := by
    have h1 := mul_le_mul_of_nonneg_right hg_coeff (sq_nonneg ‖g x‖)
    have h2 := mul_le_mul_of_nonneg_left
      (two_mul_sub_le_norm_grad_sq (xStar := xStar) hsmooth hconv hm x) (half_pos heta).le
    linarith
  linarith

/-- One-step expected suboptimality descent for the stochastic GRAWA update
`grawaIterStep eta lam (gTilde ω) x xc` on an `m`-strongly convex `L`-smooth objective `f` with
global minimizer `xStar`. -/
theorem grawa_convex_one_step {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {L m sigma nu eta lam : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hL : 0 < L) (hm : 0 ≤ m) (hnu : 0 ≤ nu) (heta : 0 < eta) (hlam : 0 ≤ lam)
    (heta_nu : eta ≤ (2 * L * (nu + 1))⁻¹) (heta_lam : eta * lam ≤ m / (2 * L))
    (heta_sqrt : eta * √lam ≤ √m / (√2 * L)) (x xc : E) (gTilde : Ω → E)
    (hint_g : Integrable gTilde ℙ) (hunbiased : ∫ ω, gTilde ω ∂ℙ = g x)
    (hint_var : Integrable (fun ω ↦ ‖gTilde ω - g x‖ ^ 2) ℙ)
    (hvar : ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + nu * ‖g x‖ ^ 2)
    (hint_f : Integrable (fun ω ↦ f (grawaIterStep eta lam (gTilde ω) x xc)) ℙ) :
    ∫ ω, (f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar) ∂ℙ ≤
      (1 - m * eta) * (f x - f xStar) - eta * lam * (f x - f xc) +
        eta ^ 2 * L / 2 * sigma ^ 2 := by
  let δ : Ω → E := fun ω ↦ gTilde ω - g x
  let d : E := g x + lam • (x - xc)
  let v : E := (-eta) • g x + (L * eta ^ 2) • d
  let c₀ : ℝ :=
    (f x - f xStar) - eta * ‖g x‖ ^ 2 - eta * lam * ⟪g x, x - xc⟫ +
      (L * eta ^ 2 / 2) * (‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2)
  have hpointwise : ∀ ω : Ω,
      f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar ≤
        c₀ + ⟪δ ω, v⟫ + (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2 := by
    intro ω
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x
      (grawaIterStep eta lam (gTilde ω) x xc)
    have hstep_diff : grawaIterStep eta lam (gTilde ω) x xc - x = -(eta • (δ ω + d)) := by
      rw [grawaIterStep_def]
      dsimp only [δ, d]
      module
    have hstep_inner : ⟪g x, grawaIterStep eta lam (gTilde ω) x xc - x⟫ =
        -eta * (⟪g x, δ ω⟫ + ‖g x‖ ^ 2 + lam * ⟪g x, x - xc⟫) := by
      rw [hstep_diff, inner_neg_right, real_inner_smul_right, inner_add_right]
      dsimp only [d]
      rw [inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right]
      ring
    have hstep_norm : ‖grawaIterStep eta lam (gTilde ω) x xc - x‖ ^ 2 =
        eta ^ 2 * (‖δ ω‖ ^ 2 + 2 * ⟪δ ω, d⟫ +
          (‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2)) := by
      rw [hstep_diff, norm_neg, norm_smul, Real.norm_of_nonneg heta.le, mul_pow,
        norm_add_sq_real]
      have hd_sq : ‖d‖ ^ 2 = ‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2 := by
        dsimp only [d]
        rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hlam, mul_pow]
        ring
      rw [hd_sq]
    have hv_inner : ⟪δ ω, v⟫ = -eta * ⟪g x, δ ω⟫ + (L * eta ^ 2) * ⟪δ ω, d⟫ := by
      dsimp only [v]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm (δ ω) (g x)]
    have halg :
        f x + -eta * (⟪g x, δ ω⟫ + ‖g x‖ ^ 2 + lam * ⟪g x, x - xc⟫) +
            L / 2 * (eta ^ 2 * (‖δ ω‖ ^ 2 + 2 * ⟪δ ω, d⟫ +
              (‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2))) - f xStar =
          (f x - f xStar - eta * ‖g x‖ ^ 2 - eta * lam * ⟪g x, x - xc⟫ +
            L * eta ^ 2 / 2 * (‖g x‖ ^ 2 + 2 * lam * ⟪g x, x - xc⟫ + lam ^ 2 * ‖x - xc‖ ^ 2)) +
            (-eta * ⟪g x, δ ω⟫ + L * eta ^ 2 * ⟪δ ω, d⟫) +
            L * eta ^ 2 / 2 * ‖δ ω‖ ^ 2 := by ring
    rw [hstep_inner, hstep_norm] at hdesc
    dsimp only [c₀]
    rw [hv_inner]
    linarith
  have hint_δ : Integrable δ ℙ := hint_g.sub (integrable_const (g x))
  have hint_inner : Integrable (fun ω ↦ ⟪δ ω, v⟫) ℙ := by
    have hT := (innerSL ℝ v).integrable_comp hint_δ
    refine hT.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [innerSL_apply_apply, real_inner_comm]
  have hint_lhs : Integrable (fun ω ↦ f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar) ℙ :=
    hint_f.sub (integrable_const (f xStar))
  have hint_rhs : Integrable (fun ω ↦ c₀ + ⟪δ ω, v⟫ + (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2) ℙ :=
    ((integrable_const c₀).add hint_inner).add (hint_var.const_mul (L * eta ^ 2 / 2))
  have hint_δ_zero : ∫ ω, δ ω ∂ℙ = 0 := by
    dsimp only [δ]
    rw [integral_sub hint_g (integrable_const (g x)), hunbiased, integral_const, probReal_univ,
      one_smul, sub_self]
  have hint_inner_zero : ∫ ω, ⟪δ ω, v⟫ ∂ℙ = 0 := by
    have hcomm := (innerSL ℝ v).integral_comp_comm hint_δ
    have hcongr : ∫ ω, ⟪δ ω, v⟫ ∂ℙ = ∫ ω, (innerSL ℝ v) (δ ω) ∂ℙ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        simp [innerSL_apply_apply, real_inner_comm])
    rw [hcongr, hcomm, hint_δ_zero, map_zero]
  have hrhs_eval :
      ∫ ω, (c₀ + ⟪δ ω, v⟫ + (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2) ∂ℙ =
        c₀ + (L * eta ^ 2 / 2) * ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ := by
    calc ∫ ω, (c₀ + ⟪δ ω, v⟫ + (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2) ∂ℙ
        = (∫ ω, (c₀ + ⟪δ ω, v⟫) ∂ℙ) + ∫ ω, (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2 ∂ℙ :=
          integral_add ((integrable_const c₀).add hint_inner)
            (hint_var.const_mul (L * eta ^ 2 / 2))
      _ = (∫ _ : Ω, c₀ ∂ℙ) + (∫ ω, ⟪δ ω, v⟫ ∂ℙ) +
            (L * eta ^ 2 / 2) * ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ := by
          rw [integral_add (integrable_const c₀) hint_inner, integral_const_mul]
      _ = c₀ + (L * eta ^ 2 / 2) * ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ := by
          rw [integral_const, probReal_univ, one_smul, hint_inner_zero, add_zero]
  have hcoef : 0 ≤ L * eta ^ 2 / 2 := by positivity
  have hmono : ∫ ω, (f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar) ∂ℙ ≤
      c₀ + (L * eta ^ 2 / 2) * (sigma ^ 2 + nu * ‖g x‖ ^ 2) := by
    calc ∫ ω, (f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar) ∂ℙ
        ≤ ∫ ω, (c₀ + ⟪δ ω, v⟫ + (L * eta ^ 2 / 2) * ‖δ ω‖ ^ 2) ∂ℙ :=
          integral_mono hint_lhs hint_rhs hpointwise
      _ = c₀ + (L * eta ^ 2 / 2) * ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ := hrhs_eval
      _ ≤ c₀ + (L * eta ^ 2 / 2) * (sigma ^ 2 + nu * ‖g x‖ ^ 2) := by gcongr
  exact hmono.trans
    (convex_one_step_deterministic_bound hsmooth hconv hL hm hnu heta hlam heta_nu heta_lam
      heta_sqrt x xc)

/-- One-step expected suboptimality contraction when the center variable `xc` improves upon the
current iterate (`f xc ≤ f x`), dropping `- eta * lam * (f x - f xc)`. -/
theorem grawa_convex_one_step_of_center_le {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ω] {ℙ : Measure Ω}
    [IsProbabilityMeasure ℙ] {L m sigma nu eta lam : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hconv : StrongConvexOn univ m f)
    (hL : 0 < L) (hm : 0 ≤ m) (hnu : 0 ≤ nu) (heta : 0 < eta) (hlam : 0 ≤ lam)
    (heta_nu : eta ≤ (2 * L * (nu + 1))⁻¹) (heta_lam : eta * lam ≤ m / (2 * L))
    (heta_sqrt : eta * √lam ≤ √m / (√2 * L)) (x xc : E) (hcenter : f xc ≤ f x)
    (gTilde : Ω → E) (hint_g : Integrable gTilde ℙ) (hunbiased : ∫ ω, gTilde ω ∂ℙ = g x)
    (hint_var : Integrable (fun ω ↦ ‖gTilde ω - g x‖ ^ 2) ℙ)
    (hvar : ∫ ω, ‖gTilde ω - g x‖ ^ 2 ∂ℙ ≤ sigma ^ 2 + nu * ‖g x‖ ^ 2)
    (hint_f : Integrable (fun ω ↦ f (grawaIterStep eta lam (gTilde ω) x xc)) ℙ) :
    ∫ ω, (f (grawaIterStep eta lam (gTilde ω) x xc) - f xStar) ∂ℙ ≤
      (1 - m * eta) * (f x - f xStar) + eta ^ 2 * L / 2 * sigma ^ 2 := by
  have hone := grawa_convex_one_step (xStar := xStar) hsmooth hconv hL hm hnu heta hlam
    heta_nu heta_lam heta_sqrt x xc gTilde hint_g hunbiased hint_var hvar hint_f
  have hnonneg : 0 ≤ eta * lam * (f x - f xc) :=
    mul_nonneg (mul_nonneg heta.le hlam) (sub_nonneg.mpr hcenter)
  linarith

/-- Geometric-series unrolling of the one-step strongly convex SGD/GRAWA contraction
`e (t + 1) ≤ (1 - m * eta) * e t + eta ^ 2 * L / 2 * sigma ^ 2`, yielding the steady-state
noise floor `eta * L / (2 * m) * sigma ^ 2` (`main.tex` line 215, `appendix.tex` line 648). -/
theorem grawa_convex_rate_recursion {m eta L sigma : ℝ} (hm : 0 < m) (heta : 0 < eta)
    (hL : 0 ≤ L) (hstep : m * eta ≤ 1) {e : ℕ → ℝ}
    (hrec : ∀ t : ℕ, e (t + 1) ≤ (1 - m * eta) * e t + eta ^ 2 * L / 2 * sigma ^ 2) (t : ℕ) :
    e t ≤ (1 - m * eta) ^ t * e 0 + eta * L / (2 * m) * sigma ^ 2 := by
  have hstat :
      (1 - m * eta) * (eta * L / (2 * m) * sigma ^ 2) + eta ^ 2 * L / 2 * sigma ^ 2 =
        eta * L / (2 * m) * sigma ^ 2 := by
    field_simp [hm.ne']
    ring
  induction t with
  | zero =>
    have hfloor : 0 ≤ eta * L / (2 * m) * sigma ^ 2 := by positivity
    simpa only [pow_zero, one_mul] using le_add_of_nonneg_right hfloor
  | succ k ih =>
    have hq : 0 ≤ 1 - m * eta := sub_nonneg.mpr hstep
    calc e (k + 1)
        ≤ (1 - m * eta) * e k + eta ^ 2 * L / 2 * sigma ^ 2 := hrec k
      _ ≤ (1 - m * eta) * ((1 - m * eta) ^ k * e 0 + eta * L / (2 * m) * sigma ^ 2) +
            eta ^ 2 * L / 2 * sigma ^ 2 := by gcongr
      _ = (1 - m * eta) ^ (k + 1) * e 0 +
            ((1 - m * eta) * (eta * L / (2 * m) * sigma ^ 2) + eta ^ 2 * L / 2 * sigma ^ 2) := by
          rw [pow_succ']
          ring
      _ = (1 - m * eta) ^ (k + 1) * e 0 + eta * L / (2 * m) * sigma ^ 2 := by
          rw [hstat]

end ConvexConvergenceRate

end Papers.arxiv_2403_04206

end
