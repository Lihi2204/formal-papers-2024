module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuelei Lin, Jiamei Dong, Sean Hon, "A
   single-sided all-at-once preconditioning for linear system from a non-local evolutionary
   equation with weakly singular kernels", arXiv:2404.13974 (v1),
   https://arxiv.org/abs/2404.13974. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_13974.ConditionBound
public import Papers.arxiv_2404_13974.ResidualBound
public import Papers.arxiv_2404_13974.SpatialSchemes

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Two-Dimensional Benchmark Identities and End-to-End Shifted-Grünwald Convergence

This module establishes the continuous Caputo and Riesz fractional-calculus identities for the
two-dimensional benchmark problem in Section 5, wires the concrete
Meerschaert–Tadjeran shifted Grünwald discretization end-to-end into the GMRES residual and uniform
condition-number bounds, verifies unconditional joint non-vacuity on a non-degenerate $2 \times 2$
space-time grid, and records concrete shifted-Grünwald counterexamples for the two unscaled /
$\eta < \sqrt{3}/2$ discrepancies in Xuelei Lin, Jiamei Dong, and Sean Hon (`arXiv:2404.13974v1`)
under standard Lean axioms.

## Main declarations

- **2D benchmark PDE & end-to-end convergence (Section 5)**:
  `Papers.arxiv_2404_13974.caputoDeriv`, `Papers.arxiv_2404_13974.rieszDeriv`,
  `Papers.arxiv_2404_13974.example2DSolution`, `Papers.arxiv_2404_13974.example2DRhs`,
  `Papers.arxiv_2404_13974.example2DSolution_init`,
  `Papers.arxiv_2404_13974.example2DSolution_boundary`,
  `Papers.arxiv_2404_13974.caputo_integral_rpow_add_one`,
  `Papers.arxiv_2404_13974.caputoDeriv_example2DSolution`,
  `Papers.arxiv_2404_13974.rieszDeriv_sq_mul_one_sub_sq`,
  `Papers.arxiv_2404_13974.example2DSolution_eq_pde`,
  `Papers.arxiv_2404_13974.example2D_shiftedGrunwald_preconditioned_convergence`,
  `Papers.arxiv_2404_13974.nonvacuity_preconditioned_convergence_2d`.
- **Concrete shifted-Grünwald counterexamples**:
  `Papers.arxiv_2404_13974.shiftedGrunwald_unscaled_minEigenvalue_false`,
  `Papers.arxiv_2404_13974.shiftedGrunwald_printed_nu_at_half_false`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2404.13974v1`), Section 1 (`\label{tsfde}`, lines 115–125) and Section 5
  (`\label{example_2D}`, lines 914–1055).
- `shiftedGrunwald_unscaled_minEigenvalue_false` and `shiftedGrunwald_printed_nu_at_half_false`
  give concrete shifted-Grünwald realizations of the two statement discrepancies documented in
  `Papers/arxiv_2404_13974/README.md` (`## Formalization Notes`).
-/

public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2404_13974

/-! ### 1. Two-Dimensional Analytical Benchmark Identities -/

section Example2D

/-- Continuous Caputo fractional time derivative of order $\alpha$ over $[0, t]$. -/
noncomputable def caputoDeriv (α : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ * ∫ s in (0 : ℝ)..t, deriv v s * (t - s) ^ (-α)

theorem caputoDeriv_def (α : ℝ) (v : ℝ → ℝ) (t : ℝ) : caputoDeriv α v t =
    (Real.Gamma (1 - α))⁻¹ * ∫ s in (0 : ℝ)..t, deriv v s * (t - s) ^ (-α) := by rfl

/-- Continuous Riesz fractional space derivative of order $\beta$ on $(a_{\mathrm{lo}},
a_{\mathrm{hi}})$. -/
noncomputable def rieszDeriv (β a_lo a_hi : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-1 / (2 * Real.cos (β * Real.pi / 2) * Real.Gamma (2 - β))) *
    deriv (deriv (fun y ↦ ∫ ξ in a_lo..a_hi, v ξ / |y - ξ| ^ (β - 1))) x

theorem rieszDeriv_def (β a_lo a_hi : ℝ) (v : ℝ → ℝ) (x : ℝ) : rieszDeriv β a_lo a_hi v x =
    (-1 / (2 * Real.cos (β * Real.pi / 2) * Real.Gamma (2 - β))) *
      deriv (deriv (fun y ↦ ∫ ξ in a_lo..a_hi, v ξ / |y - ξ| ^ (β - 1))) x := by rfl

/-- Exact solution $u(x_1, x_2, t) = t^{\alpha+1} x_1^2 (1 - x_1)^2 x_2^2 (1 - x_2)^2$. -/
noncomputable def example2DSolution (α x₁ x₂ t : ℝ) : ℝ :=
  t ^ (α + 1) * (x₁ ^ 2 * (1 - x₁) ^ 2) * (x₂ ^ 2 * (1 - x₂) ^ 2)

theorem example2DSolution_def (α x₁ x₂ t : ℝ) : example2DSolution α x₁ x₂ t =
    t ^ (α + 1) * (x₁ ^ 2 * (1 - x₁) ^ 2) * (x₂ ^ 2 * (1 - x₂) ^ 2) := by rfl

/-- Forcing term $f(x_1, x_2, t)$ of the two-dimensional fractional diffusion benchmark. -/
noncomputable def example2DRhs (α β₁ β₂ x₁ x₂ t : ℝ) : ℝ :=
  (t ^ (α + 1) / (2 * Real.cos (β₁ * Real.pi / 2))) *
    ((2 * (x₁ ^ (2 - β₁) + (1 - x₁) ^ (2 - β₁)) / Real.Gamma (3 - β₁) -
      12 * (x₁ ^ (3 - β₁) + (1 - x₁) ^ (3 - β₁)) / Real.Gamma (4 - β₁) +
      (24 / Real.Gamma (5 - β₁)) * (x₁ ^ (4 - β₁) + (1 - x₁) ^ (4 - β₁))) *
      (x₂ ^ 2 * (1 - x₂) ^ 2)) +
  (t ^ (α + 1) / (2 * Real.cos (β₂ * Real.pi / 2))) *
    ((2 * (x₂ ^ (2 - β₂) + (1 - x₂) ^ (2 - β₂)) / Real.Gamma (3 - β₂) -
      12 * (x₂ ^ (3 - β₂) + (1 - x₂) ^ (3 - β₂)) / Real.Gamma (4 - β₂) +
      24 * (x₂ ^ (4 - β₂) + (1 - x₂) ^ (4 - β₂)) / Real.Gamma (5 - β₂)) *
      (x₁ ^ 2 * (1 - x₁) ^ 2)) +
  Real.Gamma (α + 2) * t * x₁ ^ 2 * (1 - x₁) ^ 2 * x₂ ^ 2 * (1 - x₂) ^ 2

theorem example2DRhs_def (α β₁ β₂ x₁ x₂ t : ℝ) : example2DRhs α β₁ β₂ x₁ x₂ t =
    (t ^ (α + 1) / (2 * Real.cos (β₁ * Real.pi / 2))) *
      ((2 * (x₁ ^ (2 - β₁) + (1 - x₁) ^ (2 - β₁)) / Real.Gamma (3 - β₁) -
        12 * (x₁ ^ (3 - β₁) + (1 - x₁) ^ (3 - β₁)) / Real.Gamma (4 - β₁) +
        (24 / Real.Gamma (5 - β₁)) * (x₁ ^ (4 - β₁) + (1 - x₁) ^ (4 - β₁))) *
        (x₂ ^ 2 * (1 - x₂) ^ 2)) +
    (t ^ (α + 1) / (2 * Real.cos (β₂ * Real.pi / 2))) *
      ((2 * (x₂ ^ (2 - β₂) + (1 - x₂) ^ (2 - β₂)) / Real.Gamma (3 - β₂) -
        12 * (x₂ ^ (3 - β₂) + (1 - x₂) ^ (3 - β₂)) / Real.Gamma (4 - β₂) +
        24 * (x₂ ^ (4 - β₂) + (1 - x₂) ^ (4 - β₂)) / Real.Gamma (5 - β₂)) *
        (x₁ ^ 2 * (1 - x₁) ^ 2)) +
    Real.Gamma (α + 2) * t * x₁ ^ 2 * (1 - x₁) ^ 2 * x₂ ^ 2 * (1 - x₂) ^ 2 := by rfl

/-- Homogeneous initial condition $u(x_1, x_2, 0) = 0$ for $\alpha + 1 \ne 0$. -/
@[simp, grind =] theorem example2DSolution_init {α : ℝ} (hα : α + 1 ≠ 0) (x₁ x₂ : ℝ) :
    example2DSolution α x₁ x₂ 0 = 0 := by simp [example2DSolution_def, Real.zero_rpow hα]

/-- Homogeneous Dirichlet boundary conditions on $\partial ((0, 1)^2)$ for `example2DSolution`. -/
theorem example2DSolution_boundary (α x₁ x₂ t : ℝ) (hb : x₁ = 0 ∨ x₁ = 1 ∨ x₂ = 0 ∨ x₂ = 1) :
    example2DSolution α x₁ x₂ t = 0 := by
  rcases hb with rfl | rfl | rfl | rfl <;> simp [example2DSolution_def]

private lemma scaled_beta_intervalIntegral {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    IntervalIntegrable (fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) MeasureTheory.volume 0 t ∧
      (∫ s in (0 : ℝ)..t, s ^ (a - 1) * (t - s) ^ (b - 1)) =
        t ^ (a + b - 1) * ProbabilityTheory.beta a b := by
  let f₀ : ℝ → ℝ := fun u ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)
  have hf₀_int : IntervalIntegrable f₀ MeasureTheory.volume 0 1 :=
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩
  have hcomp_int : IntervalIntegrable (fun s : ℝ ↦ t ^ (a + b - 2) * f₀ (t⁻¹ * s))
      MeasureTheory.volume 0 t := by
    have h1 := hf₀_int.comp_mul_left (c := t⁻¹)
    rw [zero_div, div_inv_eq_mul, one_mul] at h1; exact h1.const_mul (t ^ (a + b - 2))
  have heq : Set.EqOn (fun s : ℝ ↦ t ^ (a + b - 2) * f₀ (t⁻¹ * s))
      (fun s : ℝ ↦ s ^ (a - 1) * (t - s) ^ (b - 1)) (Set.Ioo 0 t) := fun s hs ↦ by
    dsimp [f₀]; have hts_pos : 0 < t - s := sub_pos.mpr hs.2
    rw [Real.mul_rpow (inv_nonneg.mpr ht.le) hs.1.le,
      show 1 - t⁻¹ * s = t⁻¹ * (t - s) by field_simp,
      Real.mul_rpow (inv_nonneg.mpr ht.le) hts_pos.le, Real.inv_rpow ht.le, Real.inv_rpow ht.le,
      ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
      show t ^ (a + b - 2) *
          (t ^ (-(a - 1)) * s ^ (a - 1) * (t ^ (-(b - 1)) * (t - s) ^ (b - 1))) =
        (t ^ (a + b - 2) * t ^ (-(a - 1)) * t ^ (-(b - 1))) * (s ^ (a - 1) * (t - s) ^ (b - 1))
        by ring,
      ← Real.rpow_add ht, ← Real.rpow_add ht, show a + b - 2 + -(a - 1) + -(b - 1) = 0 by ring,
      Real.rpow_zero, one_mul]
  refine ⟨hcomp_int.congr_uIoo (by rwa [Set.uIoo_of_le ht.le]), ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le ht.le heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (f := f₀) (inv_ne_zero ht.ne')]
  simp only [mul_zero, inv_inv, smul_eq_mul, inv_mul_cancel₀ ht.ne']
  rw [show (∫ x in (0 : ℝ)..1, f₀ x) = ProbabilityTheory.beta a b from
      TauCeti.integral_rpow_mul_one_sub_rpow ha hb,
    show t ^ (a + b - 2) * (t * ProbabilityTheory.beta a b) =
      (t ^ (a + b - 2) * t ^ (1 : ℝ)) * ProbabilityTheory.beta a b by rw [Real.rpow_one]; ring,
    ← Real.rpow_add ht, show a + b - 2 + 1 = a + b - 1 by ring]

/-- Caputo temporal integral identity $\frac{1}{\Gamma(1-\alpha)} \int_0^t (\alpha + 1) s^\alpha
(t - s)^{-\alpha}\,ds = \Gamma(\alpha + 2) t$ for $\alpha \in (0, 1)$ and $t > 0$. -/
theorem caputo_integral_rpow_add_one {α t : ℝ} (hα : α ∈ Set.Ioo 0 1) (ht : 0 < t) :
    (1 / Real.Gamma (1 - α)) * ∫ s in (0 : ℝ)..t, ((α + 1) * s ^ α) * (t - s) ^ (-α) =
      Real.Gamma (α + 2) * t := by
  have hbeta := (scaled_beta_intervalIntegral (a := α + 1) (b := 1 - α)
    (by linarith [hα.1]) (by linarith [hα.2]) ht).2
  have hrew : (∫ s in (0 : ℝ)..t, ((α + 1) * s ^ α) * (t - s) ^ (-α)) =
      (α + 1) * ∫ s in (0 : ℝ)..t, s ^ ((α + 1) - 1) * (t - s) ^ ((1 - α) - 1) := by
    simp_rw [add_sub_cancel_right, show (1 - α) - 1 = -α by ring, mul_assoc]
    exact intervalIntegral.integral_const_mul (α + 1) _
  have hG2 : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by linarith [hα.1])]
  have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hα.2])).ne'
  rw [hrew, hbeta, ProbabilityTheory.beta, show α + 1 + (1 - α) - 1 = 1 by ring, Real.rpow_one,
    show α + 1 + (1 - α) = 2 by ring, Real.Gamma_two, div_one, hG2]; field_simp

/-- Evaluation of `caputoDeriv` on `example2DSolution` for $\alpha \in (0, 1)$ and $t > 0$. -/
theorem caputoDeriv_example2DSolution {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ x₂ : ℝ) {t : ℝ}
    (ht : 0 < t) : caputoDeriv α (fun s ↦ example2DSolution α x₁ x₂ s) t =
      Real.Gamma (α + 2) * t * x₁ ^ 2 * (1 - x₁) ^ 2 * x₂ ^ 2 * (1 - x₂) ^ 2 := by
  let C : ℝ := (x₁ ^ 2 * (1 - x₁) ^ 2) * (x₂ ^ 2 * (1 - x₂) ^ 2)
  have hderiv : ∀ s : ℝ, deriv (fun r ↦ example2DSolution α x₁ x₂ r) s = C * ((α + 1) * s ^ α) :=
    fun s ↦ by
      have heq_sol : (fun r ↦ example2DSolution α x₁ x₂ r) = fun r ↦ r ^ (α + 1) * C := by
        ext r; dsimp [C]; rw [example2DSolution_def, mul_assoc]
      have hd := (Real.hasDerivAt_rpow_const (x := s)
        (Or.inr (show 1 ≤ α + 1 by linarith [hα.1]))).mul_const C
      rw [heq_sol, hd.deriv, add_sub_cancel_right, mul_comm]
  rw [caputoDeriv_def]; simp_rw [hderiv, mul_assoc]; rw [intervalIntegral.integral_const_mul]
  have hcap := caputo_integral_rpow_add_one hα ht; rw [one_div] at hcap
  have hpull : (∫ s in (0 : ℝ)..t, (α + 1) * (s ^ α * (t - s) ^ (-α))) =
      ∫ s in (0 : ℝ)..t, ((α + 1) * s ^ α) * (t - s) ^ (-α) := by simp_rw [mul_assoc]
  rw [hpull, show (Real.Gamma (1 - α))⁻¹ * (C *
      ∫ s in (0 : ℝ)..t, ((α + 1) * s ^ α) * (t - s) ^ (-α)) =
      C * ((Real.Gamma (1 - α))⁻¹ *
        ∫ s in (0 : ℝ)..t, ((α + 1) * s ^ α) * (t - s) ^ (-α)) by ring, hcap]; dsimp [C]; ring

private lemma riesz_left_half_integral {β y : ℝ} (hβ : β ∈ Set.Ioo 1 2) (hy : 0 < y) :
    IntervalIntegrable (fun ξ : ℝ ↦ (ξ ^ 2 * (1 - ξ) ^ 2) / |y - ξ| ^ (β - 1))
      MeasureTheory.volume 0 y ∧
      (∫ ξ in (0 : ℝ)..y, (ξ ^ 2 * (1 - ξ) ^ 2) / |y - ξ| ^ (β - 1)) =
        ProbabilityTheory.beta 3 (2 - β) * y ^ (4 - β) -
          2 * ProbabilityTheory.beta 4 (2 - β) * y ^ (5 - β) +
          ProbabilityTheory.beta 5 (2 - β) * y ^ (6 - β) := by
  have hb2 : 0 < 2 - β := by linarith [hβ.2]
  obtain ⟨hi2, hv2⟩ := scaled_beta_intervalIntegral (a := 3) (b := 2 - β) (by norm_num) hb2 hy
  obtain ⟨hi3, hv3⟩ := scaled_beta_intervalIntegral (a := 4) (b := 2 - β) (by norm_num) hb2 hy
  obtain ⟨hi4, hv4⟩ := scaled_beta_intervalIntegral (a := 5) (b := 2 - β) (by norm_num) hb2 hy
  let g : ℝ → ℝ := fun ξ ↦ ξ ^ ((3 : ℝ) - 1) * (y - ξ) ^ ((2 - β) - 1) -
    2 * (ξ ^ ((4 : ℝ) - 1) * (y - ξ) ^ ((2 - β) - 1)) +
    ξ ^ ((5 : ℝ) - 1) * (y - ξ) ^ ((2 - β) - 1)
  have hg_int := (hi2.sub (hi3.const_mul 2)).add hi4
  have heq : Set.EqOn g (fun ξ : ℝ ↦ (ξ ^ 2 * (1 - ξ) ^ 2) / |y - ξ| ^ (β - 1))
      (Set.Ioo 0 y) := fun ξ hξ ↦ by
    dsimp [g]; have hyξ_pos : 0 < y - ξ := sub_pos.mpr hξ.2
    rw [abs_of_pos hyξ_pos, show (2 - β) - 1 = -(β - 1) by ring, Real.rpow_neg hyξ_pos.le,
      show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, show (4 : ℝ) - 1 = (3 : ℕ) by norm_num,
      show (5 : ℝ) - 1 = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      Real.rpow_natCast, div_eq_mul_inv]; ring
  refine ⟨hg_int.congr_uIoo (by rwa [Set.uIoo_of_le hy.le]), ?_⟩
  rw [← intervalIntegral.integral_congr_Ioo_of_le hy.le heq]; dsimp [g]
  rw [intervalIntegral.integral_add (hi2.sub (hi3.const_mul 2)) hi4,
    intervalIntegral.integral_sub hi2 (hi3.const_mul 2), intervalIntegral.integral_const_mul,
    hv2, hv3, hv4]; ring_nf

private lemma cos_beta_pi_div_two_neg_ex {β : ℝ} (hβ : β ∈ Set.Ioo 1 2) :
    Real.cos (β * Real.pi / 2) < 0 := by
  have hpi := Real.pi_pos
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [hβ.1]) (by nlinarith [hβ.2])

/-- Evaluation of the 1D Riesz derivative of $x \mapsto x^2 (1 - x)^2$ on $(0, 1)$. -/
theorem rieszDeriv_sq_mul_one_sub_sq {β x : ℝ} (hβ : β ∈ Set.Ioo 1 2) (hx : x ∈ Set.Ioo 0 1) :
    rieszDeriv β 0 1 (fun ξ ↦ ξ ^ 2 * (1 - ξ) ^ 2) x =
      -(1 / (2 * Real.cos (β * Real.pi / 2))) *
        (2 * (x ^ (2 - β) + (1 - x) ^ (2 - β)) / Real.Gamma (3 - β) -
          12 * (x ^ (3 - β) + (1 - x) ^ (3 - β)) / Real.Gamma (4 - β) +
          24 * (x ^ (4 - β) + (1 - x) ^ (4 - β)) / Real.Gamma (5 - β)) := by
  let P : ℝ → ℝ := fun y ↦ ProbabilityTheory.beta 3 (2 - β) * y ^ (4 - β) -
    2 * ProbabilityTheory.beta 4 (2 - β) * y ^ (5 - β) +
    ProbabilityTheory.beta 5 (2 - β) * y ^ (6 - β)
  let I : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..1, (ξ ^ 2 * (1 - ξ) ^ 2) / |y - ξ| ^ (β - 1)
  have hI_eq : ∀ y ∈ Set.Ioo (0 : ℝ) 1, I y = P y + P (1 - y) := fun y hy ↦ by
    obtain ⟨hL_int, hL_val⟩ := riesz_left_half_integral hβ hy.1
    obtain ⟨hR0_int, hR0_val⟩ := riesz_left_half_integral hβ (sub_pos.mpr hy.2)
    let kfun : ℝ → ℝ := fun ξ ↦ (ξ ^ 2 * (1 - ξ) ^ 2) / |y - ξ| ^ (β - 1)
    have hsym : ∀ η : ℝ, kfun (1 - η) = (η ^ 2 * (1 - η) ^ 2) / |(1 - y) - η| ^ (β - 1) :=
      fun η ↦ by dsimp [kfun]; rw [show y - (1 - η) = -((1 - y) - η) by ring, abs_neg]; ring_nf
    have hR_int : IntervalIntegrable kfun MeasureTheory.volume y 1 := by
      have hc := (hR0_int.comp_sub_left 1).symm; simp only [sub_zero, sub_sub_cancel] at hc
      exact hc.congr_uIoo fun ξ _ ↦ by simpa only [sub_sub_cancel] using (hsym (1 - ξ)).symm
    have hR_val : (∫ ξ in y..1, kfun ξ) = P (1 - y) := by
      have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1 - y) kfun 1
      simp only [sub_zero, sub_sub_cancel] at hsub; rw [← hsub]; simp_rw [hsym]; exact hR0_val
    dsimp [I]
    rw [← intervalIntegral.integral_add_adjacent_intervals hL_int hR_int, hL_val, hR_val]
  let P' : ℝ → ℝ := fun y ↦ ProbabilityTheory.beta 3 (2 - β) * (4 - β) * y ^ (3 - β) -
    2 * ProbabilityTheory.beta 4 (2 - β) * (5 - β) * y ^ (4 - β) +
    ProbabilityTheory.beta 5 (2 - β) * (6 - β) * y ^ (5 - β)
  let P'' : ℝ → ℝ := fun y ↦ ProbabilityTheory.beta 3 (2 - β) * (4 - β) * (3 - β) * y ^ (2 - β) -
    2 * ProbabilityTheory.beta 4 (2 - β) * (5 - β) * (4 - β) * y ^ (3 - β) +
    ProbabilityTheory.beta 5 (2 - β) * (6 - β) * (5 - β) * y ^ (4 - β)
  have dr (p c : ℝ) {y : ℝ} (hy : 0 < y) :=
    (Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).const_mul c
  have hP_d1 : ∀ y > 0, HasDerivAt P (P' y) y := fun y hy ↦ by
    convert ((dr (4 - β) _ hy).sub (dr (5 - β) _ hy)).add (dr (6 - β) _ hy) using 1
    dsimp [P']; ring_nf
  have hP_d2 : ∀ y > 0, HasDerivAt P' (P'' y) y := fun y hy ↦ by
    convert ((dr (3 - β) _ hy).sub (dr (4 - β) _ hy)).add (dr (5 - β) _ hy) using 1
    dsimp [P'']; ring_nf
  have hd1_Ioo : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun z ↦ P z + P (1 - z)) (P' y - P' (1 - y)) y := fun y hy ↦ by
    have hcomp : HasDerivAt (fun z ↦ P (1 - z)) (P' (1 - y) * (0 - 1)) y :=
      (hP_d1 (1 - y) (sub_pos.mpr hy.2)).comp y
        ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y))
    convert (hP_d1 y hy.1).add hcomp using 1; ring
  have hd2_x : HasDerivAt (fun y ↦ P' y - P' (1 - y)) (P'' x + P'' (1 - x)) x := by
    have hcomp : HasDerivAt (fun z ↦ P' (1 - z)) (P'' (1 - x) * (0 - 1)) x :=
      (hP_d2 (1 - x) (sub_pos.mpr hx.2)).comp x
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    convert (hP_d2 x hx.1).sub hcomp using 1; ring
  have hev1 : I =ᶠ[nhds x] fun z ↦ P z + P (1 - z) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hI_eq
  have hev2 : deriv I =ᶠ[nhds x] fun y ↦ P' y - P' (1 - y) := by
    filter_upwards [hev1.deriv, isOpen_Ioo.mem_nhds hx] with y hy_eq hy_mem
    exact hy_eq.trans (hd1_Ioo y hy_mem).deriv
  have hderiv2 : deriv (deriv I) x = P'' x + P'' (1 - x) := hev2.deriv_eq.trans hd2_x.deriv
  have hbeta_step : ∀ m : ℕ,
      ProbabilityTheory.beta (m + 3 : ℝ) (2 - β) * ((m + 4 : ℝ) - β) * ((m + 3 : ℝ) - β) =
        Real.Gamma (m + 3 : ℝ) * Real.Gamma (2 - β) / Real.Gamma ((m + 3 : ℝ) - β) := fun m ↦ by
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [ProbabilityTheory.beta, show (m + 3 : ℝ) + (2 - β) = ((m + 4 : ℝ) - β) + 1 by ring,
      Real.Gamma_add_one (by linarith [hβ.2]),
      show ((m + 4 : ℝ) - β) = ((m + 3 : ℝ) - β) + 1 by ring,
      Real.Gamma_add_one (by linarith [hβ.2])]
    have : Real.Gamma ((m + 3 : ℝ) - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.2])).ne'
    have : (m + 3 : ℝ) - β ≠ 0 := by linarith [hβ.2]
    have : ((m + 3 : ℝ) - β) + 1 ≠ 0 := by linarith [hβ.2]
    field_simp
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; ring
  have hG4 : Real.Gamma 4 = 6 := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG3]; ring
  have hG5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hG4]; ring
  have hc1 := hbeta_step 0; norm_num [hG3] at hc1
  have hc2 := hbeta_step 1; norm_num [hG4] at hc2
  have hc3 := hbeta_step 2; norm_num [hG5] at hc3
  rw [rieszDeriv_def]
  change (-1 / (2 * Real.cos (β * Real.pi / 2) * Real.Gamma (2 - β))) * deriv (deriv I) x = _
  rw [hderiv2]; dsimp [P'']
  rw [show 2 * ProbabilityTheory.beta 4 (2 - β) * (5 - β) * (4 - β) =
      2 * (ProbabilityTheory.beta 4 (2 - β) * (5 - β) * (4 - β)) by ring, hc1, hc2, hc3]
  have hG2 : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.2])).ne'
  have hcos : Real.cos (β * Real.pi / 2) ≠ 0 := (cos_beta_pi_div_two_neg_ex hβ).ne
  field_simp; ring

private lemma rieszDeriv_const_mul (β a_lo a_hi c : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    rieszDeriv β a_lo a_hi (fun ξ ↦ c * v ξ) x = c * rieszDeriv β a_lo a_hi v x := by
  rw [rieszDeriv_def, rieszDeriv_def]
  have hint : (fun y ↦ ∫ ξ in a_lo..a_hi, (c * v ξ) / |y - ξ| ^ (β - 1)) =
      fun y ↦ c * ∫ ξ in a_lo..a_hi, v ξ / |y - ξ| ^ (β - 1) := by
    ext y; simp_rw [mul_div_assoc]; exact intervalIntegral.integral_const_mul c _
  rw [hint, deriv_const_mul_field' c, deriv_const_mul_field c]; ring

/-- Exact satisfaction of the 2D space-time fractional PDE on $(0, 1)^2 \times (0, \infty)$. -/
theorem example2DSolution_eq_pde {α β₁ β₂ x₁ x₂ t : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hβ₁ : β₁ ∈ Set.Ioo 1 2) (hβ₂ : β₂ ∈ Set.Ioo 1 2)
    (hx₁ : x₁ ∈ Set.Ioo 0 1) (hx₂ : x₂ ∈ Set.Ioo 0 1) (ht : 0 < t) :
    caputoDeriv α (fun s ↦ example2DSolution α x₁ x₂ s) t =
      rieszDeriv β₁ 0 1 (fun ξ ↦ example2DSolution α ξ x₂ t) x₁ +
        rieszDeriv β₂ 0 1 (fun ξ ↦ example2DSolution α x₁ ξ t) x₂ +
        example2DRhs α β₁ β₂ x₁ x₂ t := by
  have hr1 : rieszDeriv β₁ 0 1 (fun ξ ↦ example2DSolution α ξ x₂ t) x₁ =
      (t ^ (α + 1) * (x₂ ^ 2 * (1 - x₂) ^ 2)) *
        rieszDeriv β₁ 0 1 (fun ξ ↦ ξ ^ 2 * (1 - ξ) ^ 2) x₁ := by
    rw [← rieszDeriv_const_mul]; congr 1; ext ξ; rw [example2DSolution_def]; ring
  have hr2 : rieszDeriv β₂ 0 1 (fun ξ ↦ example2DSolution α x₁ ξ t) x₂ =
      (t ^ (α + 1) * (x₁ ^ 2 * (1 - x₁) ^ 2)) *
        rieszDeriv β₂ 0 1 (fun ξ ↦ ξ ^ 2 * (1 - ξ) ^ 2) x₂ := by
    rw [← rieszDeriv_const_mul]; congr 1
  rw [caputoDeriv_example2DSolution hα x₁ x₂ ht, hr1, hr2,
    rieszDeriv_sq_mul_one_sub_sq hβ₁ hx₁, rieszDeriv_sq_mul_one_sub_sq hβ₂ hx₂, example2DRhs_def]
  ring

/-- End-to-end unconditional specialization of the single-sided and two-sided $\tau$-preconditioned
GMRES theory to the two-dimensional ($d = 2$, $T = 1$, $\Omega = (0, 1)^2$, $c_1 = c_2 = 1$)
discretization using the concrete Meerschaert–Tadjeran shifted Grünwald weights for arbitrary
$\alpha \in (0, 1)$, $\beta_1, \beta_2 \in (1, 2)$, and positive grid sizes $N, m_1, m_2 \in
\mathbb{N}^+$. -/
theorem example2D_shiftedGrunwald_preconditioned_convergence {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {β : Fin 2 → ℝ} (hβ : ∀ i, β i ∈ Set.Ioo 1 2) (N : ℕ+) (m : Fin 2 → ℕ+)
    (f uHat₀ : EuclideanSpace ℝ (GridIndex (fun i ↦ (m i : ℕ)) × Fin (N : ℕ))) (j : ℕ) :
    let w : Fin 2 → ℕ → ℝ := fun i ↦ shiftedGrunwaldWeight (β i)
    let mNat : Fin 2 → ℕ := fun i ↦ (m i : ℕ)
    let cUnit : Fin 2 → ℝ := fun _ ↦ 1
    let aLo : Fin 2 → ℝ := fun _ ↦ 0
    let aHi : Fin 2 → ℝ := fun _ ↦ 1
    let u₀ := (rightPreconditioner (N : ℕ) cUnit aLo aHi β w mNat)⁻¹.toEuclideanLin uHat₀
    IsUnit (allAtOnceMatrix α 1 (N : ℕ) cUnit aLo aHi β w mNat) ∧
      0 < unscaledTauMinBound aLo aHi β w ∧
      unscaledTauMinBound aLo aHi β w •
          (1 : Matrix (GridIndex mNat) (GridIndex mNat) ℝ) ≤
        tauSpatialMatrix cUnit aLo aHi β w mNat ∧
      ‖singleSidedResidual α 1 (N : ℕ) cUnit aLo aHi β w mNat f u₀ j‖ ≤
        (1 / Real.sqrt (unscaledTauMinBound aLo aHi β w)) *
          ‖twoSidedResidual α 1 (N : ℕ) cUnit aLo aHi β w mNat f uHat₀ j‖ ∧
      (twoSidedMatrix α 1 (N : ℕ) cUnit aLo aHi β w mNat).l2CondNumber ≤ 3 ∧
      (⨆ p : ℕ+ × (Fin 2 → ℕ+),
        (twoSidedMatrix α 1 (p.1 : ℕ) cUnit aLo aHi β w
          (fun i ↦ (p.2 i : ℕ))).l2CondNumber) ≤ 3 := by
  intro w mNat cUnit aLo aHi u₀
  have hw : ∀ i : Fin 2, IsSpatialSchemeWeights (β i) (w i) :=
    fun i ↦ isSpatialSchemeWeights_shiftedGrunwald (hβ i)
  have hc : ∀ i : Fin 2, 0 < cUnit i := fun _ ↦ zero_lt_one
  have ha : ∀ i : Fin 2, aLo i < aHi i := fun _ ↦ zero_lt_one
  refine ⟨isUnit_allAtOnceMatrix hα zero_lt_one N.pos β w mNat hc ha hw,
    unscaledTauMinBound_pos β w ha hw,
    ?_,
    norm_singleSidedResidual_unit_le_div_sqrt_unscaledTauMinBound hα zero_lt_one N.pos
      β w mNat ha hw f uHat₀ j,
    l2CondNumber_twoSidedMatrix_le_three hα zero_lt_one N.pos hw hc ha mNat,
    sSup_l2CondNumber_twoSidedMatrix_le_three hα zero_lt_one hw hc ha⟩
  rw [unscaledTauMinBound_def]
  exact tauMinBound_smul_one_le_tauSpatialMatrix β w mNat hc ha hw

/-- Unconditional non-degenerate ($d = 2$, $N = 2$, $m_1 = m_2 = 2$, $\alpha = 1/2$,
$\beta_1 = \beta_2 = 3/2$, $f \ne 0$) witness verifying all standing hypotheses and headline
conclusions simultaneously without unproved local `Prop` binders. -/
theorem nonvacuity_preconditioned_convergence_2d :
    let w : Fin 2 → ℕ → ℝ := fun _ ↦ shiftedGrunwaldWeight (3 / 2)
    let m : Fin 2 → ℕ := fun _ ↦ 2
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let aLo : Fin 2 → ℝ := fun _ ↦ 0
    let aHi : Fin 2 → ℝ := fun _ ↦ 1
    let f : EuclideanSpace ℝ (GridIndex m × Fin 2) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let u₀ := (rightPreconditioner 2 c aLo aHi (fun _ ↦ 3 / 2) w m)⁻¹.toEuclideanLin 0
    (∀ i, IsSpatialSchemeWeights (3 / 2) (w i)) ∧ f ≠ 0 ∧
      IsUnit (allAtOnceMatrix (1 / 2) 1 2 c aLo aHi (fun _ ↦ 3 / 2) w m) ∧
      0 < unscaledTauMinBound aLo aHi (fun _ ↦ 3 / 2) w ∧
      ‖singleSidedResidual (1 / 2) 1 2 c aLo aHi (fun _ ↦ 3 / 2) w m f u₀ 1‖ ≤
        (1 / Real.sqrt (unscaledTauMinBound aLo aHi (fun _ ↦ 3 / 2) w)) *
          ‖twoSidedResidual (1 / 2) 1 2 c aLo aHi (fun _ ↦ 3 / 2) w m f 0 1‖ ∧
      (twoSidedMatrix (1 / 2) 1 2 c aLo aHi (fun _ ↦ 3 / 2) w m).l2CondNumber ≤ 3 := by
  intro w m c aLo aHi f u₀
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hβ : ∀ _ : Fin 2, (3 / 2 : ℝ) ∈ Set.Ioo 1 2 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hw : ∀ i : Fin 2, IsSpatialSchemeWeights (3 / 2) (w i) :=
    fun i ↦ isSpatialSchemeWeights_shiftedGrunwald (hβ i)
  have hf_ne : f ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) (fun _ ↦ 0, 0)
    norm_num [f] at h0
  obtain ⟨hUnit, hcPos, _, hRes, hCond, _⟩ :=
    example2D_shiftedGrunwald_preconditioned_convergence hα hβ 2 (fun _ ↦ 2) f 0 1
  exact ⟨hw, hf_ne, hUnit, hcPos, hRes, hCond⟩

/-- Concrete shifted-Grünwald realization ($m_1 = 2$, $\beta_1 = 3/2$) refuting both the
diffusion-omitted diagonalization identity and the unscaled Rayleigh/eigenvalue lower bound
$\check{c}_{\mathrm{unscaled}}$. -/
theorem shiftedGrunwald_unscaled_minEigenvalue_false :
    let w : Fin 1 → ℕ → ℝ := fun _ ↦ shiftedGrunwaldWeight (3 / 2)
    let m : Fin 1 → ℕ := fun _ ↦ 2
    ∃ c₁ : ℝ, 0 < c₁ ∧
      tauSpatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m ≠
        (Real.sqrt 3 / 2) • (multiSineTransform m *
          unscaledTauLambdaMatrix (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m *
          multiSineTransform m) ∧
      ∃ v : GridIndex m → ℝ, v ⬝ᵥ v = 1 ∧
        v ⬝ᵥ (tauSpatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m *ᵥ v) <
          unscaledTauMinBound (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w := by
  intro w m
  have hw : ∀ i : Fin 1, IsSpatialSchemeWeights (3 / 2) (w i) :=
    fun _ ↦ isSpatialSchemeWeights_shiftedGrunwald ⟨by norm_num, by norm_num⟩
  let B₁ := tauSpatialMatrix (fun _ : Fin 1 ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m
  have hB₁_pd : B₁.PosDef := posDef_tauSpatialMatrix (fun _ ↦ 3 / 2) w m
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hw
  let x₀ : GridIndex m := fun _ ↦ ⟨0, by dsimp [m]; norm_num⟩
  let v : GridIndex m → ℝ := Pi.single x₀ (1 : ℝ)
  have hv_ne : v ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (by simpa [v] using congrFun h x₀)
  have hvv : v ⬝ᵥ v = 1 := by
    rw [dotProduct, Finset.sum_eq_single x₀]
    · simp [v]
    · intro y _ hy; simp [v, Pi.single_eq_of_ne hy]
    · intro hx; exact (hx (Finset.mem_univ x₀)).elim
  have hq_pos : 0 < star v ⬝ᵥ (B₁ *ᵥ v) := hB₁_pd.dotProduct_mulVec_pos hv_ne
  rw [star_trivial] at hq_pos
  have hC₀ : 0 < unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w :=
    unscaledTauMinBound_pos (fun _ ↦ 3 / 2) w (fun _ ↦ zero_lt_one) hw
  let c₁ : ℝ := unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w /
    (2 * (v ⬝ᵥ (B₁ *ᵥ v)))
  have hc₁_pos : 0 < c₁ := div_pos hC₀ (by positivity)
  have hscale_B : tauSpatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m =
      c₁ • B₁ := by
    ext x y
    simp only [B₁, tauSpatialMatrix_def, tauSpatialMatrixEta_def, spatialScale_def,
      Matrix.smul_apply, Fin.sum_univ_one, smul_eq_mul]
    ring
  have hray : v ⬝ᵥ (tauSpatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w m *ᵥ
      v) < unscaledTauMinBound (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w := by
    rw [hscale_B, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hval : c₁ * (v ⬝ᵥ (B₁ *ᵥ v)) =
        unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w / 2 := by
      dsimp only [c₁]; field_simp [hq_pos.ne']
    linarith
  refine ⟨c₁, hc₁_pos, ?_, v, hvv, hray⟩
  intro hEq
  rw [← tauSpatialMatrix_unit_eq_unscaled_conj] at hEq
  have hray1 : unscaledTauMinBound (fun _ : Fin 1 ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w ≤
      v ⬝ᵥ (B₁ *ᵥ v) := by
    have hle := tauMinBound_smul_one_le_tauSpatialMatrix (c := fun _ ↦ 1) (a_lo := fun _ ↦ 0)
      (a_hi := fun _ ↦ 1) (fun _ ↦ 3 / 2) w m (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one) hw
    have hnonneg := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg v
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hvv, mul_one, sub_nonneg, ← unscaledTauMinBound_def] at hnonneg
    exact hnonneg
  linarith [show v ⬝ᵥ (tauSpatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 3 / 2) w
      m *ᵥ v) = v ⬝ᵥ (B₁ *ᵥ v) by rw [hEq]]

/-- Concrete shifted-Grünwald realization ($\beta_1 = 3/2$, $\eta = 1/2$, $\alpha = 1/2$) showing
that the literal upper Loewner bound $((3/(2\eta)) \max\{1/(2\eta), 2\eta, 1\}) \mathbf{I}$ fails
at $\eta = 1/2$. -/
theorem shiftedGrunwald_printed_nu_at_half_false :
    let w : Fin 1 → ℕ → ℝ := fun _ ↦ shiftedGrunwaldWeight (3 / 2)
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ¬ (twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
            (fun _ ↦ 3 / 2) w (fun _ ↦ 1) *
          (twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
            (fun _ ↦ 3 / 2) w (fun _ ↦ 1))ᵀ ≤
        ((3 / (2 * (1 / 2 : ℝ))) *
          max (max (1 / (2 * (1 / 2 : ℝ))) (2 * (1 / 2 : ℝ))) 1) •
          (1 : Matrix (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1)
            (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1) ℝ)) := by
  intro w
  have hw : ∀ i : Fin 1, IsSpatialSchemeWeights (3 / 2) (w i) :=
    fun _ ↦ isSpatialSchemeWeights_shiftedGrunwald ⟨by norm_num, by norm_num⟩
  have hw₀ : 0 < shiftedGrunwaldWeight (3 / 2) 0 := (hw 0).w_zero_pos
  let l₀ : ℝ := l1Weight (1 / 2) 1 1 0
  have hl₀ : 0 < l₀ := l1Weight_zero_pos ⟨by norm_num, by norm_num⟩ zero_lt_one Nat.one_pos
  let c₁ : ℝ := (10 * l₀) / shiftedGrunwaldWeight (3 / 2) 0
  refine ⟨c₁, by positivity, fun hle ↦ ?_⟩
  let x₀ : GridIndex (fun _ : Fin 1 ↦ 1) := fun _ ↦ 0
  let p₀ : GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1 := (x₀, 0)
  have hmul1 : ∀ X Y : Matrix (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1)
      (GridIndex (fun _ : Fin 1 ↦ 1) × Fin 1) ℝ, (X * Y) p₀ p₀ = X p₀ p₀ * Y p₀ p₀ :=
    fun X Y ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single p₀
        (fun b _ hb ↦ (hb (Subsingleton.elim b p₀)).elim)
        (fun h ↦ (h (Finset.mem_univ p₀)).elim)]
  have hmulX : ∀ X Y : Matrix (GridIndex (fun _ : Fin 1 ↦ 1))
      (GridIndex (fun _ : Fin 1 ↦ 1)) ℝ, (X * Y) x₀ x₀ = X x₀ x₀ * Y x₀ x₀ :=
    fun X Y ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single x₀
        (fun b _ hb ↦ (hb (Subsingleton.elim b x₀)).elim)
        (fun h ↦ (h (Finset.mem_univ x₀)).elim)]
  have hscale : spatialScale c₁ 0 2 (3 / 2) 1 = c₁ := by
    rw [spatialScale_def, spatialStep_def]; norm_num
  have hc₁_mul : c₁ * shiftedGrunwaldWeight (3 / 2) 0 = 10 * l₀ := div_mul_cancel₀ _ hw₀.ne'
  let B_eta := tauSpatialMatrixEta (1 / 2) (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
  have hBeta_pd : B_eta.PosDef := posDef_tauSpatialMatrixEta (by norm_num)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1) (fun _ ↦ by positivity) (fun _ ↦ by norm_num) hw
  have hBeta_entry : B_eta x₀ x₀ = 5 * l₀ := by
    change tauSpatialMatrixEta (1 / 2) (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 3 / 2) w (fun _ ↦ 1) x₀ x₀ = 5 * l₀
    rw [tauSpatialMatrixEta_def, Matrix.smul_apply, Fin.sum_univ_one, Matrix.smul_apply,
      hscale, kroneckerInsert_apply, ite_eq_left_iff.mpr fun h ↦ (h fun _ _ ↦ rfl).elim,
      Matrix.tauMatrix_apply]
    have hx : (x₀ 0).1 = 0 := rfl
    simp only [hx, Nat.cast_zero, sub_self, Int.natAbs_zero, smul_eq_mul]
    norm_num; dsimp only [w]; linarith [hc₁_mul]
  have hB_entry : spatialMatrix (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
      (fun _ ↦ 3 / 2) w (fun _ ↦ 1) x₀ x₀ = 10 * l₀ := by
    rw [spatialMatrix_def, Fin.sum_univ_one, Matrix.smul_apply, hscale, kroneckerInsert_apply,
      ite_eq_left_iff.mpr fun h ↦ (h fun _ _ ↦ rfl).elim, spatialToeplitz_apply]
    have hx : (x₀ 0).1 = 0 := rfl
    simp only [hx, Nat.cast_zero, sub_self, Int.natAbs_zero, smul_eq_mul]
    dsimp only [w]; exact hc₁_mul
  let S := CFC.sqrt B_eta
  have hS_unit : IsUnit S := hBeta_pd.isStrictlyPositive.isUnit_cfcSqrt B_eta
  have hS_sq : S x₀ x₀ * S x₀ x₀ = 5 * l₀ := by
    have hsq := congrFun (congrFun (CFC.sqrt_mul_sqrt_self B_eta hBeta_pd.posSemidef.nonneg) x₀) x₀
    rwa [hmulX, hBeta_entry] at hsq
  have hSinv_mul : S⁻¹ x₀ x₀ * S x₀ x₀ = 1 := by
    have hm := congrFun (congrFun
      (Matrix.nonsing_inv_mul S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)) x₀) x₀
    rwa [hmulX, Matrix.one_apply_eq] at hm
  let Pl := leftPreconditionerEta (1 / 2) (1 / 2) 1 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
  let Pr := rightPreconditionerEta (1 / 2) 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
  let A := allAtOnceMatrix (1 / 2) 1 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
  let M := twoSidedMatrixEta (1 / 2) (1 / 2) 1 1 (fun _ ↦ c₁) (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
  have hA_p : A p₀ p₀ = 11 * l₀ := by
    rw [show A = _ from allAtOnceMatrix_def _ _ _ _ _ _ _ _ _, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, hB_entry, Matrix.one_apply_eq,
      Matrix.one_apply_eq, temporalToeplitz_diag]
    change 10 * l₀ * 1 + 1 * l₀ = 11 * l₀; ring
  have hPr_p : Pr p₀ p₀ = S x₀ x₀ := by
    rw [show Pr = _ from rightPreconditionerEta_def _ _ _ _ _ _ _ _, Matrix.kroneckerMap_apply,
      Matrix.one_apply_eq, mul_one]
  have hPl_p : Pl p₀ p₀ = S⁻¹ x₀ x₀ * l₀ + S x₀ x₀ := by
    rw [show Pl = _ from leftPreconditionerEta_def _ _ _ _ _ _ _ _ _ _, Matrix.add_apply,
      Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, temporalToeplitz_diag,
      Matrix.one_apply_eq, mul_one]
  have hPl_unit : IsUnit Pl := isUnit_leftPreconditionerEta (by norm_num)
    ⟨by norm_num, by norm_num⟩ zero_lt_one Nat.one_pos (fun _ ↦ 3 / 2) w (fun _ ↦ 1)
    (fun _ ↦ by positivity) (fun _ ↦ by norm_num) hw
  have hPr_unit : IsUnit Pr := isUnit_rightPreconditionerEta (by norm_num) 1
    (fun _ ↦ 3 / 2) w (fun _ ↦ 1) (fun _ ↦ by positivity) (fun _ ↦ by norm_num) hw
  have hPl_inv_p : Pl⁻¹ p₀ p₀ * Pl p₀ p₀ = 1 := by
    have hm := congrFun (congrFun
      (Matrix.nonsing_inv_mul Pl ((Matrix.isUnit_iff_isUnit_det Pl).mp hPl_unit)) p₀) p₀
    rwa [hmul1, Matrix.one_apply_eq] at hm
  have hPr_inv_p : Pr⁻¹ p₀ p₀ * Pr p₀ p₀ = 1 := by
    have hm := congrFun (congrFun
      (Matrix.nonsing_inv_mul Pr ((Matrix.isUnit_iff_isUnit_det Pr).mp hPr_unit)) p₀) p₀
    rwa [hmul1, Matrix.one_apply_eq] at hm
  have hPlPr : Pl p₀ p₀ * Pr p₀ p₀ = 6 * l₀ := by
    rw [hPl_p, hPr_p, add_mul, mul_right_comm, hSinv_mul, one_mul, hS_sq]; ring
  have hM_p : M p₀ p₀ = 11 / 6 := by
    have hm : M p₀ p₀ = Pl⁻¹ p₀ p₀ * A p₀ p₀ * Pr⁻¹ p₀ p₀ := by
      rw [show M = Pl⁻¹ * A * Pr⁻¹ from twoSidedMatrixEta_def _ _ _ _ _ _ _ _ _ _, hmul1, hmul1]
    apply mul_right_cancel₀ (show (6 * l₀ : ℝ) ≠ 0 by positivity)
    calc M p₀ p₀ * (6 * l₀)
        = (Pl⁻¹ p₀ p₀ * Pl p₀ p₀) * (Pr⁻¹ p₀ p₀ * Pr p₀ p₀) * A p₀ p₀ := by rw [hm, ← hPlPr]; ring
      _ = (11 / 6) * (6 * l₀) := by rw [hPl_inv_p, hPr_inv_p, one_mul, one_mul, hA_p]; ring
  have hleM : M * Mᵀ ≤
      ((3 / (2 * (1 / 2 : ℝ))) *
        max (max (1 / (2 * (1 / 2 : ℝ))) (2 * (1 / 2 : ℝ))) 1) • 1 := hle
  have hdiag := (Matrix.le_iff.mp hleM).diag_nonneg (i := p₀)
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    hmul1, Matrix.transpose_apply, hM_p] at hdiag
  norm_num at hdiag

end Example2D

end Papers.arxiv_2404_13974
