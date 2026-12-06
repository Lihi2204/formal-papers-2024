module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Menon, Celia Anteneodo, "Random search
   with resetting in heterogeneous environments", arXiv:2408.04726 (v1),
   https://arxiv.org/abs/2408.04726v1, DOI: https://doi.org/10.1103/PhysRevE.110.054111. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04726.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Approximations and Semi-Infinite Limit for Heterogeneous Resetting MFPT

Large-`r` WKB approximation, small-`r` perturbation expansion, semi-infinite domain limit
(`L → ∞`), Laplace-domain renewal representation, and boundary-case counterexamples for
one-dimensional heterogeneous diffusion with stochastic resetting under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_04726.wkbCoeff`, `Papers.arxiv_2408_04726.wkbLargeRApprox`,
  `Papers.arxiv_2408_04726.wkbLargeRApprox_zero`,
  `Papers.arxiv_2408_04726.deriv_wkbLargeRApprox_right`,
  `Papers.arxiv_2408_04726.wkbLargeRApprox_one`,
  `Papers.arxiv_2408_04726.wkbAnsatz_operator_residual`,
  `Papers.arxiv_2408_04726.wkbAnsatz_operator_residual_one`: first-order large-`r` WKB
  approximation, boundary conditions, Stratonovich exactness, and spatial operator residual.
- `Papers.arxiv_2408_04726.unperturbedMFPT`, `Papers.arxiv_2408_04726.perturbationGreen`,
  `Papers.arxiv_2408_04726.perturbationCoeff`,
  `Papers.arxiv_2408_04726.mfptSpatialOp_unperturbedMFPT`,
  `Papers.arxiv_2408_04726.mfptSpatialOp_perturbationCoeff_succ`,
  `Papers.arxiv_2408_04726.homo_first_order_threshold`: small-`r` perturbation hierarchy,
  Green's function ODE verification, and homogeneous threshold `x₀ / L < 1 - 1 / √5`.
- `Papers.arxiv_2408_04726.semiInfiniteWkbMFPT`,
  `Papers.arxiv_2408_04726.tendsto_wkbLargeRApprox_atTop`,
  `Papers.arxiv_2408_04726.semiInfiniteWkbMFPT_const`,
  `Papers.arxiv_2408_04726.noResetLaplaceSurvival`,
  `Papers.arxiv_2408_04726.resetLaplaceSurvival`,
  `Papers.arxiv_2408_04726.tendsto_resetLaplaceSurvival_nhdsGT_zero`: semi-infinite `L → ∞`
  limit and Stratonovich renewal relation.
- `Papers.arxiv_2408_04726.paperNoResetLaplaceSurvival`,
  `Papers.arxiv_2408_04726.paper_eq611_false_sign`,
  `Papers.arxiv_2408_04726.paper_eq607_distinct_x0_xr`: counterexamples documenting the sign
  and `x₀ ≠ x_r` discrepancies in the printed semi-infinite renewal formulas.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  Section `sec:abritray A`, Eqs. (`eq:wkb-sol`)–(`eq:sign`), lines 403–460;
  Section `sec:unbounded`, Eq. (`eq:Tlarge`), lines 577–613;
  Appendix `app:asymptotic`, Eqs. (`eq:diferential-wkb-eps`)–(`eq:pert-greenf`), lines 722–818.

## Formalization Notes

- `MAIN.tex`, line 611: the no-reset Laplace survival probability `Q̃₀(x₀, s)` is printed with a
  positive exponent `+√s y(x₀)` instead of `-√s y(x₀)` (`paper_eq611_false_sign`).
- `MAIN.tex`, line 607: the renewal quotient numerator evaluates `Q̃₀` at `x_r` rather than `x₀`,
  which holds when `x_r = x₀` but fails for `x_r ≠ x₀` (`paper_eq607_distinct_x0_xr`).
-/

namespace Papers.arxiv_2408_04726

open Real Set MeasureTheory Filter Topology intervalIntegral

public section

/-! ### Large-`r` WKB Approximation -/

/-- WKB boundary coefficient `C_A(y, r, L) = (A - 1) D'(L) sinh(√r y) + 4 √(r D(L)) cosh(√r y)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wkbCoeff (D : ℝ → ℝ) (A y r L : ℝ) : ℝ :=
  (A - 1) * deriv D L * Real.sinh (Real.sqrt r * y) +
    4 * Real.sqrt (r * D L) * Real.cosh (Real.sqrt r * y)

theorem wkbCoeff_def (D : ℝ → ℝ) (A y r L : ℝ) :
    wkbCoeff D A y r L = (A - 1) * deriv D L * Real.sinh (Real.sqrt r * y) +
      4 * Real.sqrt (r * D L) * Real.cosh (Real.sqrt r * y) := rfl

/-- First-order large-`r` WKB approximation `T^l(x₀)` for the MFPT on `[0, L]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def wkbLargeRApprox (D : ℝ → ℝ) (A r L x_r x₀ : ℝ) : ℝ :=
  ((D 0 / D x_r) ^ ((A - 1) / 4) * wkbCoeff D A (travelTime D L - travelTime D 0) r L -
      (D x₀ / D x_r) ^ ((A - 1) / 4) * wkbCoeff D A (travelTime D L - travelTime D x₀) r L) /
    (r * wkbCoeff D A (travelTime D L - travelTime D x_r) r L)

theorem wkbLargeRApprox_def (D : ℝ → ℝ) (A r L x_r x₀ : ℝ) :
    wkbLargeRApprox D A r L x_r x₀ =
      ((D 0 / D x_r) ^ ((A - 1) / 4) * wkbCoeff D A (travelTime D L - travelTime D 0) r L -
          (D x₀ / D x_r) ^ ((A - 1) / 4) * wkbCoeff D A (travelTime D L - travelTime D x₀) r L) /
        (r * wkbCoeff D A (travelTime D L - travelTime D x_r) r L) := rfl

/-- Absorbing boundary condition `T^l(0) = 0` for the WKB approximation. -/
@[simp] theorem wkbLargeRApprox_zero (D : ℝ → ℝ) (A r L x_r : ℝ) :
    wkbLargeRApprox D A r L x_r 0 = 0 := by simp [wkbLargeRApprox_def]

private lemma hasDerivAt_wkbCoeff_travelTime {D : ℝ → ℝ} {A r L x₀ : ℝ}
    (hy : HasDerivAt (travelTime D) (D x₀ ^ (-(1 / 2 : ℝ))) x₀) :
    HasDerivAt (fun u ↦ wkbCoeff D A (travelTime D L - travelTime D u) r L)
      (((A - 1) * deriv D L * Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x₀)) +
          4 * Real.sqrt (r * D L) * Real.sinh (Real.sqrt r * (travelTime D L - travelTime D x₀))) *
        (Real.sqrt r * (-D x₀ ^ (-(1 / 2 : ℝ))))) x₀ := by
  have h1 := (hy.const_sub (travelTime D L)).const_mul (Real.sqrt r)
  convert (((Real.hasDerivAt_sinh _).comp x₀ h1).const_mul ((A - 1) * deriv D L)).add
    (((Real.hasDerivAt_cosh _).comp x₀ h1).const_mul (4 * Real.sqrt (r * D L))) using 1
  · ext u; simp [wkbCoeff_def]
  · ring

/-- Reflecting boundary condition `dT^l/dx₀|_{x₀ = L} = 0` for the WKB approximation. -/
theorem deriv_wkbLargeRApprox_right {D : ℝ → ℝ} {A r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r)
    (hD_cont : ∃ b > L, ContinuousOn D (Icc 0 b) ∧ ∀ u ∈ Icc 0 b, 0 < D u)
    (hD_diff : DifferentiableAt ℝ D L) : deriv (wkbLargeRApprox D A r L x_r) L = 0 := by
  obtain ⟨b, hbL, hcont, hpos⟩ := hD_cont
  have hLb : L ∈ Ioo (min 0 b) (max 0 b) := by
    rw [min_eq_left (le_trans hL.le hbL.le), max_eq_right (le_trans hL.le hbL.le)]; exact ⟨hL, hbL⟩
  have hDL : 0 < D L := hpos L ⟨hL.le, hbL.le⟩
  have hc := hasDerivAt_wkbCoeff_travelTime (A := A) (r := r) (L := L)
    (hasDerivAt_travelTime ((uIcc_of_le (le_trans hL.le hbL.le)) ▸ hcont)
      ((uIcc_of_le (le_trans hL.le hbL.le)) ▸ hpos) left_mem_uIcc hLb)
  by_cases hDxr : D x_r = 0
  · set c₀ : ℝ := (0 : ℝ) ^ ((A - 1) / 4)
    have hfull : HasDerivAt (wkbLargeRApprox D A r L x_r) _ L :=
      (((hasDerivAt_const L (c₀ * wkbCoeff D A (travelTime D L - travelTime D 0) r L)).sub
          (hc.const_mul c₀)).div_const
        (r * wkbCoeff D A (travelTime D L - travelTime D x_r) r L)).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ by simp [wkbLargeRApprox_def, hDxr, c₀])
    rw [hfull.deriv]
    by_cases hA1 : (A - 1) / 4 = 0
    · have hA_eq : A = 1 := by linarith
      subst hA_eq
      simp [c₀]
    · simp [c₀, zero_rpow hA1]
  · set α : ℝ := (A - 1) / 4; have hdiv_ne : D L / D x_r ≠ 0 := div_ne_zero hDL.ne' hDxr
    have hp : HasDerivAt (fun u ↦ (D u / D x_r) ^ α)
        (α * (D L / D x_r) ^ (α - 1) * (deriv D L / D x_r)) L := by
      convert ((hD_diff.hasDerivAt.div_const (D x_r)).rpow_const (Or.inl hdiv_ne)) using 1; ring
    have hfull : HasDerivAt (wkbLargeRApprox D A r L x_r) _ L :=
      ((hasDerivAt_const L ((D 0 / D x_r) ^ α *
          wkbCoeff D A (travelTime D L - travelTime D 0) r L)).sub
        (hp.mul hc)).div_const (r * wkbCoeff D A (travelTime D L - travelTime D x_r) r L)
    rw [hfull.deriv]
    have hpow_rel : (D L / D x_r) ^ (α - 1) * (D L / D x_r) = (D L / D x_r) ^ α := by
      rw [← rpow_add_one hdiv_ne]; ring_nf
    have hsqrt_rel : Real.sqrt (r * D L) * (D L)⁻¹ = Real.sqrt r * D L ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_mul hr.le, Real.sqrt_eq_rpow (D L), ← rpow_neg_one, mul_assoc,
        ← rpow_add hDL, show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num]
    simp only [wkbCoeff_def, sub_self, mul_zero, Real.sinh_zero, zero_add, add_zero,
      Real.cosh_zero, mul_one]
    have hnum : (α * (D L / D x_r) ^ (α - 1) * (deriv D L / D x_r)) * (4 * Real.sqrt (r * D L)) +
        (D L / D x_r) ^ α *
          ((A - 1) * deriv D L * (Real.sqrt r * (-D L ^ (-(1 / 2 : ℝ))))) = 0 := by
      calc _ = (4 * α) * ((D L / D x_r) ^ (α - 1) * (D L / D x_r)) * deriv D L *
              (Real.sqrt (r * D L) * (D L)⁻¹) -
            (D L / D x_r) ^ α * (A - 1) * deriv D L * (Real.sqrt r * D L ^ (-(1 / 2 : ℝ))) := by
              field_simp [hDL.ne', hDxr]; ring
        _ = 0 := by rw [hpow_rel, hsqrt_rel, show 4 * α = A - 1 by dsimp [α]; ring]; ring
    rw [hnum, sub_self, zero_div]

/-- At `A = 1` (Stratonovich), the WKB approximation reduces to the exact Stratonovich MFPT. -/
theorem wkbLargeRApprox_one {D : ℝ → ℝ} {r L x_r x₀ : ℝ} (hr : 0 < r) (hDL : 0 < D L) :
    wkbLargeRApprox D 1 r L x_r x₀ =
      (Real.cosh (Real.sqrt r * travelTime D L) -
          Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x₀))) /
        (r * Real.cosh (Real.sqrt r * (travelTime D L - travelTime D x_r))) := by
  have hc_ne : 4 * Real.sqrt (r * D L) ≠ 0 := by positivity
  simp only [wkbLargeRApprox_def, wkbCoeff_def, sub_self, zero_mul, zero_add, travelTime_zero,
    sub_zero, zero_div, rpow_zero, one_mul]; field_simp [hc_ne]

/-- Exact spatial operator residual of the WKB ansatz
`g(x) = D(x)^((A - 1) / 4) * exp(s √r y(x))` (`s ∈ {-1, 1}`). -/
theorem wkbAnsatz_operator_residual {D : ℝ → ℝ} {A r s x : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : 0 ≤ r)
    (hD_cont : ∃ a b, ContinuousOn D (uIcc a b) ∧ (∀ u ∈ uIcc a b, 0 < D u) ∧
      (0 : ℝ) ∈ uIcc a b ∧ x ∈ Ioo (min a b) (max a b))
    (hD_diff : ∀ᶠ u in nhds x, DifferentiableAt ℝ D u)
    (hD''_diff : DifferentiableAt ℝ (deriv D) x) :
    mfptSpatialOp D A
        (fun u ↦ D u ^ ((A - 1) / 4) * Real.exp (s * Real.sqrt r * travelTime D u)) x -
      r * (D x ^ ((A - 1) / 4) * Real.exp (s * Real.sqrt r * travelTime D x)) =
      ((A - 1) / 4) * (-((A + 1) / 4) * deriv D x ^ 2 / D x + deriv (deriv D) x) *
        (D x ^ ((A - 1) / 4) * Real.exp (s * Real.sqrt r * travelTime D x)) := by
  obtain ⟨a, b, hcont, hpos, h0, hx⟩ := hD_cont
  have hDx : 0 < D x := hpos x (Ioo_subset_Icc_self hx)
  have hD_nhds : ∀ᶠ u in nhds x, 0 < D u :=
    (hD_diff.self_of_nhds).continuousAt.eventually (lt_mem_nhds hDx)
  have hy_nhds : ∀ᶠ u in nhds x, HasDerivAt (travelTime D) (D u ^ (-(1 / 2 : ℝ))) u := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu; exact hasDerivAt_travelTime hcont hpos h0 hu
  set α : ℝ := (A - 1) / 4; set κ : ℝ := s * Real.sqrt r
  have hg_deriv : ∀ᶠ u in nhds x,
      deriv (fun v ↦ D v ^ α * Real.exp (κ * travelTime D v)) u =
        (α * D u ^ (α - 1) * deriv D u + κ * D u ^ (α - 1 / 2)) *
          Real.exp (κ * travelTime D u) := by
    filter_upwards [hD_diff, hD_nhds, hy_nhds] with u hDu hDu_pos hyu
    have hp1 : HasDerivAt (fun v ↦ D v ^ α) (α * D u ^ (α - 1) * deriv D u) u := by
      convert (hDu.hasDerivAt.rpow_const (Or.inl hDu_pos.ne')) using 1; ring
    have hp2 : HasDerivAt (fun v ↦ Real.exp (κ * travelTime D v))
        (Real.exp (κ * travelTime D u) * (κ * D u ^ (-(1 / 2 : ℝ)))) u :=
      (Real.hasDerivAt_exp _).comp u (hyu.const_mul κ)
    have hp_prod : HasDerivAt (fun v ↦ D v ^ α * Real.exp (κ * travelTime D v))
        (α * D u ^ (α - 1) * deriv D u * Real.exp (κ * travelTime D u) +
          D u ^ α * (Real.exp (κ * travelTime D u) * (κ * D u ^ (-(1 / 2 : ℝ))))) u :=
      hp1.mul hp2
    rw [hp_prod.deriv, show D u ^ α * (Real.exp (κ * travelTime D u) *
        (κ * D u ^ (-(1 / 2 : ℝ)))) = κ * (D u ^ α * D u ^ (-(1 / 2 : ℝ))) *
          Real.exp (κ * travelTime D u) by ring,
      ← rpow_add hDu_pos, show α + -(1 / 2 : ℝ) = α - 1 / 2 by ring]; ring
  have hflux_eq :
      (fun u ↦ D u ^ (1 - A / 2) *
          deriv (fun v ↦ D v ^ α * Real.exp (κ * travelTime D v)) u) =ᶠ[nhds x]
        (fun u ↦ (α * D u ^ (-(A + 1) / 4) * deriv D u + κ * D u ^ (-α)) *
          Real.exp (κ * travelTime D u)) := by
    filter_upwards [hg_deriv, hD_nhds] with u hgu hDu_pos
    have h1 : D u ^ (1 - A / 2) * D u ^ (α - 1) = D u ^ (-(A + 1) / 4) := by
      rw [← rpow_add hDu_pos]; congr 1; simp only [α]; ring
    have h2 : D u ^ (1 - A / 2) * D u ^ (α - 1 / 2) = D u ^ (-α) := by
      rw [← rpow_add hDu_pos]; congr 1; simp only [α]; ring
    rw [hgu]; calc _ = (α * (D u ^ (1 - A / 2) * D u ^ (α - 1)) * deriv D u +
          κ * (D u ^ (1 - A / 2) * D u ^ (α - 1 / 2))) * Real.exp (κ * travelTime D u) := by ring
      _ = _ := by rw [h1, h2]
  have hDx_diff : DifferentiableAt ℝ D x := hD_diff.self_of_nhds
  have ha1 : HasDerivAt (fun u ↦ α * D u ^ (-(A + 1) / 4))
      (α * (-(A + 1) / 4) * D x ^ (-(A + 1) / 4 - 1) * deriv D x) x := by
    convert ((hDx_diff.hasDerivAt.rpow_const (Or.inl hDx.ne')).const_mul α) using 1; ring
  have ha2 : HasDerivAt (fun u ↦ κ * D u ^ (-α)) (κ * (-α) * D x ^ (-α - 1) * deriv D x) x := by
    convert ((hDx_diff.hasDerivAt.rpow_const (Or.inl hDx.ne')).const_mul κ) using 1; ring
  have hexp_x : HasDerivAt (fun u ↦ Real.exp (κ * travelTime D u))
      (Real.exp (κ * travelTime D x) * (κ * D x ^ (-(1 / 2 : ℝ)))) x :=
    (Real.hasDerivAt_exp _).comp x ((hy_nhds.self_of_nhds).const_mul κ)
  have hflux_deriv : HasDerivAt
      (fun u ↦ (α * D u ^ (-(A + 1) / 4) * deriv D u + κ * D u ^ (-α)) *
        Real.exp (κ * travelTime D u)) _ x :=
    ((ha1.mul hD''_diff.hasDerivAt).add ha2).mul hexp_x
  rw [mfptSpatialOp_def, hflux_eq.deriv_eq, hflux_deriv.deriv]
  have hcross : D x ^ (-(A + 1) / 4) * D x ^ (-(1 / 2 : ℝ)) = D x ^ (-α - 1) := by
    rw [← rpow_add hDx]; congr 1; simp only [α]; ring
  have hp_sq : D x ^ (A / 2) * D x ^ (-(A + 1) / 4 - 1) = D x ^ α * (D x)⁻¹ := by
    rw [← rpow_add hDx, ← rpow_neg_one, ← rpow_add hDx]; congr 1; simp only [α]; ring
  have hp_d2 : D x ^ (A / 2) * D x ^ (-(A + 1) / 4) = D x ^ α := by
    rw [← rpow_add hDx]; congr 1; simp only [α]; ring
  have hp_r : D x ^ (A / 2) * (D x ^ (-α) * D x ^ (-(1 / 2 : ℝ))) = D x ^ α := by
    rw [← rpow_add hDx, ← rpow_add hDx]; congr 1; simp only [α]; ring
  have hκ2 : κ ^ 2 = r := by simp only [κ]; rcases hs with rfl | rfl <;> simp [Real.sq_sqrt hr]
  dsimp only [Pi.mul_apply, Pi.add_apply]
  calc _ = (α * (-(A + 1) / 4) * (D x ^ (A / 2) * D x ^ (-(A + 1) / 4 - 1)) * deriv D x ^ 2 +
          α * (D x ^ (A / 2) * D x ^ (-(A + 1) / 4)) * deriv (deriv D) x +
          α * κ * D x ^ (A / 2) * deriv D x *
            (D x ^ (-(A + 1) / 4) * D x ^ (-(1 / 2 : ℝ)) - D x ^ (-α - 1)) +
          (κ ^ 2 * (D x ^ (A / 2) * (D x ^ (-α) * D x ^ (-(1 / 2 : ℝ)))) - r * D x ^ α)) *
          Real.exp (κ * travelTime D x) := by ring
    _ = _ := by
      rw [hcross, sub_self, hp_sq, hp_d2, hp_r, hκ2]; simp only [α, κ, div_eq_mul_inv]; ring

/-- Within Stratonovich (`A = 1`), the WKB ansatz solves `mfptSpatialOp D 1 g x - r g x = 0`. -/
theorem wkbAnsatz_operator_residual_one {D : ℝ → ℝ} {r s x : ℝ}
    (hs : s = 1 ∨ s = -1) (hr : 0 ≤ r)
    (hD_cont : ∃ a b, ContinuousOn D (uIcc a b) ∧ (∀ u ∈ uIcc a b, 0 < D u) ∧
      (0 : ℝ) ∈ uIcc a b ∧ x ∈ Ioo (min a b) (max a b))
    (hD_diff : ∀ᶠ u in nhds x, DifferentiableAt ℝ D u)
    (hD''_diff : DifferentiableAt ℝ (deriv D) x) :
    mfptSpatialOp D 1 (fun u ↦ Real.exp (s * Real.sqrt r * travelTime D u)) x -
      r * Real.exp (s * Real.sqrt r * travelTime D x) = 0 := by
  have h := wkbAnsatz_operator_residual (A := 1) hs hr hD_cont hD_diff hD''_diff
  norm_num at h; exact h

/-! ### Small-`r` Perturbation Series -/

/-- Zeroth-order (`r = 0`) unperturbed MFPT solution `T₀(x₀)` on `[0, L]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def unperturbedMFPT (D : ℝ → ℝ) (A L x₀ : ℝ) : ℝ :=
  (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2))) * (∫ x' in (0 : ℝ)..x₀, D x' ^ (-1 + A / 2)) -
    ∫ x'' in (0 : ℝ)..x₀, D x'' ^ (-1 + A / 2) * (∫ x' in (0 : ℝ)..x'', D x' ^ (-(A / 2)))

theorem unperturbedMFPT_def (D : ℝ → ℝ) (A L x₀ : ℝ) :
    unperturbedMFPT D A L x₀ =
      (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2))) * (∫ x' in (0 : ℝ)..x₀, D x' ^ (-1 + A / 2)) -
        ∫ x'' in (0 : ℝ)..x₀, D x'' ^ (-1 + A / 2) * (∫ x' in (0 : ℝ)..x'', D x' ^ (-(A / 2))) :=
  rfl

/-- Green's function `G(x₀ | ξ) = -∫₀^{min(x₀, ξ)} D(x')^(A/2 - 1) dx'` on `[0, L]`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbationGreen (D : ℝ → ℝ) (A x₀ ξ : ℝ) : ℝ :=
  -∫ x' in (0 : ℝ)..min x₀ ξ, D x' ^ (A / 2 - 1)

theorem perturbationGreen_def (D : ℝ → ℝ) (A x₀ ξ : ℝ) :
    perturbationGreen D A x₀ ξ = -∫ x' in (0 : ℝ)..min x₀ ξ, D x' ^ (A / 2 - 1) := rfl

/-- Recursive small-`r` perturbation coefficients `T_n(x₀)` in `T(x₀) = ∑_{n=0}^∞ r^n T_n(x₀)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def perturbationCoeff (D : ℝ → ℝ) (A L x_r : ℝ) : ℕ → ℝ → ℝ
  | 0, x₀ => unperturbedMFPT D A L x₀
  | n + 1, x₀ =>
    ∫ ξ in (0 : ℝ)..L, perturbationGreen D A x₀ ξ * D ξ ^ (-(A / 2)) *
      (perturbationCoeff D A L x_r n ξ - perturbationCoeff D A L x_r n x_r)

@[simp] theorem perturbationCoeff_zero (D : ℝ → ℝ) (A L x_r x₀ : ℝ) :
    perturbationCoeff D A L x_r 0 x₀ = unperturbedMFPT D A L x₀ := rfl

@[simp] theorem perturbationCoeff_succ (D : ℝ → ℝ) (A L x_r : ℝ) (n : ℕ) (x₀ : ℝ) :
    perturbationCoeff D A L x_r (n + 1) x₀ =
      ∫ ξ in (0 : ℝ)..L, perturbationGreen D A x₀ ξ * D ξ ^ (-(A / 2)) *
        (perturbationCoeff D A L x_r n ξ - perturbationCoeff D A L x_r n x_r) := rfl

/-- Absorbing boundary condition `T₀(0) = 0` for the unperturbed MFPT. -/
@[simp] theorem unperturbedMFPT_zero (D : ℝ → ℝ) (A L : ℝ) : unperturbedMFPT D A L 0 = 0 := by
  simp [unperturbedMFPT_def]

private noncomputable def pertGain (D : ℝ → ℝ) (A x : ℝ) : ℝ :=
  ∫ x' in (0 : ℝ)..x, D x' ^ (A / 2 - 1)

private noncomputable def pertSource (D : ℝ → ℝ) (A L x_r : ℝ) (n : ℕ) (ξ : ℝ) : ℝ :=
  D ξ ^ (-(A / 2)) * (perturbationCoeff D A L x_r n ξ - perturbationCoeff D A L x_r n x_r)

private lemma continuousOn_rpow_of_pos {D : ℝ → ℝ} {s : Set ℝ}
    (hD_cont : ContinuousOn D s) (hD_pos : ∀ u ∈ s, 0 < D u) (p : ℝ) :
    ContinuousOn (fun u ↦ D u ^ p) s :=
  fun u hu ↦ (hD_cont u hu).rpow_const (Or.inl (hD_pos u hu).ne')

private lemma continuousOn_prim_Icc {f : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b)) :
    ContinuousOn (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (Icc 0 b) := by
  have hu : uIcc 0 b = Icc 0 b := uIcc_of_le hb; rw [← hu]
  exact intervalIntegral.continuousOn_primitive_interval' (hu ▸ hf).intervalIntegrable left_mem_uIcc

private lemma hasDerivAt_prim_Ioo {f : ℝ → ℝ} {b x : ℝ}
    (hb : 0 ≤ b) (hf : ContinuousOn f (Icc 0 b)) (hx : x ∈ Ioo 0 b) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, f t) (f x) x :=
  integral_hasDerivAt_right
    ((((uIcc_of_le hb) ▸ hf).mono (uIcc_subset_uIcc left_mem_uIcc
      ((uIcc_of_le hb) ▸ Ioo_subset_Icc_self hx))).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    ((hf.mono Ioo_subset_Icc_self).continuousAt (Ioo_mem_nhds hx.1 hx.2))

/-- Continuity of the unperturbed MFPT `T₀` on `[0, L]`. -/
theorem continuousOn_unperturbedMFPT {D : ℝ → ℝ} {A L : ℝ}
    (hL : 0 ≤ L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u) :
    ContinuousOn (unperturbedMFPT D A L) (Icc 0 L) := by
  have hc1 := continuousOn_rpow_of_pos hD_cont hD_pos (-1 + A / 2)
  exact ((continuousOn_prim_Icc hL hc1).const_mul _).sub
    (continuousOn_prim_Icc hL (hc1.mul (continuousOn_prim_Icc hL
      (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))))))

private lemma hasDerivAt_unperturbedMFPT {D : ℝ → ℝ} {A L b x₀ : ℝ}
    (hb : 0 ≤ b) (hD_cont : ContinuousOn D (Icc 0 b)) (hD_pos : ∀ u ∈ Icc 0 b, 0 < D u)
    (hx₀ : x₀ ∈ Ioo 0 b) :
    HasDerivAt (unperturbedMFPT D A L) (D x₀ ^ (-1 + A / 2) *
      ((∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2))) - ∫ x' in (0 : ℝ)..x₀, D x' ^ (-(A / 2)))) x₀ := by
  have hc1 := continuousOn_rpow_of_pos hD_cont hD_pos (-1 + A / 2)
  have hc2 := continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))
  convert ((hasDerivAt_prim_Ioo hb hc1 hx₀).const_mul
      (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2)))).sub
      (hasDerivAt_prim_Ioo hb (hc1.mul (continuousOn_prim_Icc hb hc2)) hx₀) using 1
  · ext u; simp [unperturbedMFPT_def]
  · dsimp only [Pi.mul_apply]; ring

/-- Reflecting boundary condition `T₀'(L) = 0` for the unperturbed MFPT. -/
theorem deriv_unperturbedMFPT_right {D : ℝ → ℝ} {A L : ℝ}
    (hL : 0 < L) (hD_cont : ∃ b > L, ContinuousOn D (Icc 0 b) ∧ ∀ u ∈ Icc 0 b, 0 < D u) :
    deriv (unperturbedMFPT D A L) L = 0 := by
  obtain ⟨b, hbL, hcont, hpos⟩ := hD_cont
  rw [(hasDerivAt_unperturbedMFPT (A := A) (L := L) (le_trans hL.le hbL.le) hcont hpos
    ⟨hL, hbL⟩).deriv]; simp

/-- The unperturbed MFPT `T₀` satisfies `mfptSpatialOp D A T₀ x₀ = -1` on `(0, L)`. -/
theorem mfptSpatialOp_unperturbedMFPT {D : ℝ → ℝ} {A L x₀ : ℝ}
    (hL : 0 < L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u)
    (hx₀ : x₀ ∈ Ioo 0 L) : mfptSpatialOp D A (unperturbedMFPT D A L) x₀ = -1 := by
  have hDx₀ : 0 < D x₀ := hD_pos x₀ (Ioo_subset_Icc_self hx₀)
  have h_eq : (fun u ↦ D u ^ (1 - A / 2) * deriv (unperturbedMFPT D A L) u) =ᶠ[nhds x₀]
      (fun u ↦ (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2))) -
        ∫ x' in (0 : ℝ)..u, D x' ^ (-(A / 2))) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with u hu
    have hDu : 0 < D u := hD_pos u (Ioo_subset_Icc_self hu)
    rw [(hasDerivAt_unperturbedMFPT hL.le hD_cont hD_pos hu).deriv, ← mul_assoc,
      ← rpow_add hDu, show 1 - A / 2 + (-1 + A / 2) = 0 by ring, rpow_zero, one_mul]
  have hd_rhs : HasDerivAt (fun u ↦ (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2))) -
      ∫ x' in (0 : ℝ)..u, D x' ^ (-(A / 2))) (-D x₀ ^ (-(A / 2))) x₀ := by
    convert (hasDerivAt_const x₀ (∫ x'' in (0 : ℝ)..L, D x'' ^ (-(A / 2)))).sub
      (hasDerivAt_prim_Ioo hL.le (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))) hx₀) using 1
    ring
  rw [mfptSpatialOp_def, h_eq.deriv_eq, hd_rhs.deriv, mul_neg,
    ← rpow_add hDx₀, show A / 2 + -(A / 2) = 0 by ring, rpow_zero]

/-- Absorbing boundary condition `T_{n+1}(0) = 0` for higher-order perturbation coefficients. -/
theorem perturbationCoeff_succ_zero {D : ℝ → ℝ} {A L x_r : ℝ} (hL : 0 ≤ L) (n : ℕ) :
    perturbationCoeff D A L x_r (n + 1) 0 = 0 := by
  rw [perturbationCoeff_succ, integral_congr (fun ξ hξ ↦ by
      rw [uIcc_of_le hL] at hξ; simp [perturbationGreen_def, min_eq_left hξ.1] :
      ∀ ξ ∈ uIcc 0 L, perturbationGreen D A 0 ξ * D ξ ^ (-(A / 2)) *
        (perturbationCoeff D A L x_r n ξ - perturbationCoeff D A L x_r n x_r) = 0),
    intervalIntegral.integral_zero]

private lemma tail_integral_eq_sub {h : ℝ → ℝ} {L u : ℝ}
    (hh_cont : ContinuousOn h (Icc 0 L)) (hu : u ∈ Icc 0 L) :
    (∫ ξ in u..L, h ξ) = (∫ ξ in (0 : ℝ)..L, h ξ) - ∫ ξ in (0 : ℝ)..u, h ξ := by
  have h1 : IntervalIntegrable h volume 0 u :=
    ((uIcc_of_le hu.1) ▸ hh_cont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable
  have h2 : IntervalIntegrable h volume u L :=
    ((uIcc_of_le hu.2) ▸ hh_cont.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable
  rw [← integral_add_adjacent_intervals h1 h2]; ring

private lemma perturbationCoeff_succ_eq_split {D : ℝ → ℝ} {A L x_r x₀ : ℝ}
    (hL : 0 ≤ L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u)
    {n : ℕ} (hn_cont : ContinuousOn (perturbationCoeff D A L x_r n) (Icc 0 L))
    (hx₀ : x₀ ∈ Icc 0 L) :
    perturbationCoeff D A L x_r (n + 1) x₀ =
      -(∫ ξ in (0 : ℝ)..x₀, pertGain D A ξ * pertSource D A L x_r n ξ) -
        pertGain D A x₀ * (∫ ξ in x₀..L, pertSource D A L x_r n ξ) := by
  have hh_cont : ContinuousOn (pertSource D A L x_r n) (Icc 0 L) :=
    (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))).mul (hn_cont.sub continuousOn_const)
  have hG_cont : ContinuousOn (fun ξ ↦ perturbationGreen D A x₀ ξ) (Icc 0 L) :=
    ((continuousOn_prim_Icc hL (continuousOn_rpow_of_pos hD_cont hD_pos (A / 2 - 1))).comp
      (continuous_const.min continuous_id).continuousOn
      fun ξ (hξ : ξ ∈ Icc 0 L) ↦ ⟨le_min hx₀.1 hξ.1, min_le_of_left_le hx₀.2⟩).neg
  have htot := hG_cont.mul hh_cont
  have hu_0x : uIcc 0 x₀ = Icc 0 x₀ := uIcc_of_le hx₀.1
  have hu_xL : uIcc x₀ L = Icc x₀ L := uIcc_of_le hx₀.2
  have hint1 : IntervalIntegrable
      (fun ξ ↦ perturbationGreen D A x₀ ξ * pertSource D A L x_r n ξ) volume 0 x₀ :=
    (hu_0x ▸ htot.mono (Icc_subset_Icc_right hx₀.2)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun ξ ↦ perturbationGreen D A x₀ ξ * pertSource D A L x_r n ξ) volume x₀ L :=
    (hu_xL ▸ htot.mono (Icc_subset_Icc_left hx₀.1)).intervalIntegrable
  rw [perturbationCoeff_succ, integral_congr (fun ξ _ ↦ by dsimp [pertSource]; ring :
      ∀ ξ ∈ uIcc 0 L, perturbationGreen D A x₀ ξ * D ξ ^ (-(A / 2)) *
        (perturbationCoeff D A L x_r n ξ - perturbationCoeff D A L x_r n x_r) =
      perturbationGreen D A x₀ ξ * pertSource D A L x_r n ξ),
    ← integral_add_adjacent_intervals hint1 hint2]
  have h_left : (∫ ξ in (0 : ℝ)..x₀, perturbationGreen D A x₀ ξ * pertSource D A L x_r n ξ) =
      -(∫ ξ in (0 : ℝ)..x₀, pertGain D A ξ * pertSource D A L x_r n ξ) := by
    rw [← intervalIntegral.integral_neg]; exact integral_congr fun ξ hξ ↦ by
      rw [hu_0x] at hξ; simp only [perturbationGreen_def, pertGain, min_eq_right hξ.2, neg_mul]
  have h_right : (∫ ξ in x₀..L, perturbationGreen D A x₀ ξ * pertSource D A L x_r n ξ) =
      -pertGain D A x₀ * (∫ ξ in x₀..L, pertSource D A L x_r n ξ) := by
    rw [← intervalIntegral.integral_const_mul]; exact integral_congr fun ξ hξ ↦ by
      rw [hu_xL] at hξ; simp only [perturbationGreen_def, pertGain, min_eq_left hξ.1]
  rw [h_left, h_right]; ring

/-- Continuity of every perturbation coefficient `T_n` on `[0, L]`. -/
theorem continuousOn_perturbationCoeff {D : ℝ → ℝ} {A L x_r : ℝ}
    (hL : 0 ≤ L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u)
    (n : ℕ) : ContinuousOn (perturbationCoeff D A L x_r n) (Icc 0 L) := by
  induction n with
  | zero => exact continuousOn_unperturbedMFPT hL hD_cont hD_pos
  | succ n ih =>
    have hh_cont : ContinuousOn (pertSource D A L x_r n) (Icc 0 L) :=
      (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))).mul (ih.sub continuousOn_const)
    have hI_g : ContinuousOn (pertGain D A) (Icc 0 L) :=
      continuousOn_prim_Icc hL (continuousOn_rpow_of_pos hD_cont hD_pos (A / 2 - 1))
    have hsplit : ContinuousOn
        (fun x₀ ↦ -(∫ ξ in (0 : ℝ)..x₀, pertGain D A ξ * pertSource D A L x_r n ξ) -
          pertGain D A x₀ * ((∫ ξ in (0 : ℝ)..L, pertSource D A L x_r n ξ) -
            ∫ ξ in (0 : ℝ)..x₀, pertSource D A L x_r n ξ)) (Icc 0 L) :=
      (continuousOn_prim_Icc hL (hI_g.mul hh_cont)).neg.sub
        (hI_g.mul (continuousOn_const.sub (continuousOn_prim_Icc hL hh_cont)))
    exact hsplit.congr fun x₀ hx₀ ↦ by
      rw [perturbationCoeff_succ_eq_split hL hD_cont hD_pos ih hx₀,
        tail_integral_eq_sub hh_cont hx₀]

private lemma hasDerivAt_perturbationCoeff_succ {D : ℝ → ℝ} {A L x_r x₀ : ℝ}
    (hL : 0 < L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u)
    (hx₀ : x₀ ∈ Ioo 0 L) (n : ℕ) :
    HasDerivAt (perturbationCoeff D A L x_r (n + 1))
      (-D x₀ ^ (A / 2 - 1) * ∫ ξ in x₀..L, pertSource D A L x_r n ξ) x₀ := by
  have hn_cont := continuousOn_perturbationCoeff (A := A) (x_r := x_r) hL.le hD_cont hD_pos n
  have hc_g := continuousOn_rpow_of_pos hD_cont hD_pos (A / 2 - 1)
  have hh_cont : ContinuousOn (pertSource D A L x_r n) (Icc 0 L) :=
    (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))).mul (hn_cont.sub continuousOn_const)
  set H_L := ∫ ξ in (0 : ℝ)..L, pertSource D A L x_r n ξ
  have h_eq : perturbationCoeff D A L x_r (n + 1) =ᶠ[nhds x₀]
      fun u ↦ -(∫ ξ in (0 : ℝ)..u, pertGain D A ξ * pertSource D A L x_r n ξ) -
        pertGain D A u * (H_L - ∫ ξ in (0 : ℝ)..u, pertSource D A L x_r n ξ) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with u hu
    rw [perturbationCoeff_succ_eq_split hL.le hD_cont hD_pos hn_cont (Ioo_subset_Icc_self hu),
      tail_integral_eq_sub hh_cont (Ioo_subset_Icc_self hu)]
  have hd1 := (hasDerivAt_prim_Ioo hL.le ((continuousOn_prim_Icc hL.le hc_g).mul hh_cont) hx₀).neg
  have hd2 := (hasDerivAt_prim_Ioo hL.le hc_g hx₀).mul
    ((hasDerivAt_const x₀ H_L).sub (hasDerivAt_prim_Ioo hL.le hh_cont hx₀))
  convert (hd1.sub hd2).congr_of_eventuallyEq h_eq using 1
  rw [tail_integral_eq_sub hh_cont (Ioo_subset_Icc_self hx₀)]; dsimp [pertGain, H_L]; ring

/-- Reflecting boundary condition `T_{n+1}'(L) = 0` for higher-order perturbation coefficients. -/
theorem deriv_perturbationCoeff_succ_right {D : ℝ → ℝ} {A L x_r : ℝ}
    (hL : 0 < L) (hD_cont : ∃ b > L, ContinuousOn D (Icc 0 b) ∧ ∀ u ∈ Icc 0 b, 0 < D u)
    (n : ℕ) : deriv (perturbationCoeff D A L x_r (n + 1)) L = 0 := by
  obtain ⟨b, hbL, hcont_b, hpos_b⟩ := hD_cont
  have hcont : ContinuousOn D (Icc 0 L) := hcont_b.mono (Icc_subset_Icc_right hbL.le)
  have hpos : ∀ u ∈ Icc 0 L, 0 < D u := fun u hu ↦ hpos_b u (Icc_subset_Icc_right hbL.le hu)
  have hn_cont := continuousOn_perturbationCoeff (A := A) (x_r := x_r) hL.le hcont hpos n
  have hc_g := continuousOn_rpow_of_pos hcont hpos (A / 2 - 1)
  have hh_cont : ContinuousOn (pertSource D A L x_r n) (Icc 0 L) :=
    (continuousOn_rpow_of_pos hcont hpos (-(A / 2))).mul (hn_cont.sub continuousOn_const)
  have hT_cont := continuousOn_perturbationCoeff (A := A) (x_r := x_r) hL.le hcont hpos (n + 1)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_g
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont
  set M : ℝ := max Mg 0 * max Mh 0
  have hM_nonneg : 0 ≤ M := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have h_right_const : ∀ u ≥ L,
      perturbationCoeff D A L x_r (n + 1) u = perturbationCoeff D A L x_r (n + 1) L := fun u hu ↦
    integral_congr fun ξ hξ ↦ by
      rw [uIcc_of_le hL.le] at hξ
      simp only [perturbationGreen_def, min_eq_right (le_trans hξ.2 hu), min_eq_right hξ.2]
  have h_left_bound : ∀ u ∈ Ioo 0 L,
      ‖perturbationCoeff D A L x_r (n + 1) u - perturbationCoeff D A L x_r (n + 1) L‖ ≤
        M * ‖u - L‖ ^ 2 := by
    intro u hu
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (perturbationCoeff D A L x_r (n + 1))
      (fun c ↦ -D c ^ (A / 2 - 1) * ∫ ξ in c..L, pertSource D A L x_r n ξ) hu.2
      (hT_cont.mono (Icc_subset_Icc_left hu.1.le))
      (fun c hc ↦ hasDerivAt_perturbationCoeff_succ hL hcont hpos ⟨lt_trans hu.1 hc.1, hc.2⟩ n)
    have hc_cc : c ∈ Icc 0 L := ⟨le_trans hu.1.le hc.1.le, hc.2.le⟩
    have hg_le : ‖-D c ^ (A / 2 - 1)‖ ≤ max Mg 0 := by
      rw [norm_neg]; exact le_trans (hMg c hc_cc) (le_max_left _ _)
    have hint_le : ‖∫ ξ in c..L, pertSource D A L x_r n ξ‖ ≤ max Mh 0 * |L - c| :=
      norm_integral_le_of_norm_le_const fun ξ hξ ↦ by
        rw [uIoc_of_le hc.2.le] at hξ
        exact le_trans (hMh ξ ⟨le_trans hc_cc.1 hξ.1.le, hξ.2⟩) (le_max_left _ _)
    have hdiff_eq : perturbationCoeff D A L x_r (n + 1) u - perturbationCoeff D A L x_r (n + 1) L =
        -(-D c ^ (A / 2 - 1) * ∫ ξ in c..L, pertSource D A L x_r n ξ) * (L - u) := by
      have h1 := (div_eq_iff (sub_ne_zero.mpr hu.2.ne')).mp hslope.symm; linarith
    have hLc : |L - c| ≤ ‖u - L‖ := by
      rw [abs_of_pos (sub_pos.mpr hc.2), Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos (sub_pos.mpr hu.2)]; linarith [hc.1]
    calc _ = ‖-D c ^ (A / 2 - 1)‖ * ‖∫ ξ in c..L, pertSource D A L x_r n ξ‖ * ‖L - u‖ := by
            rw [hdiff_eq, norm_mul, norm_neg, norm_mul]
      _ ≤ max Mg 0 * (max Mh 0 * |L - c|) * ‖u - L‖ := by rw [norm_sub_rev L u]; gcongr
      _ ≤ max Mg 0 * (max Mh 0 * ‖u - L‖) * ‖u - L‖ := by gcongr
      _ = M * ‖u - L‖ ^ 2 := by dsimp [M]; ring
  have hd : HasDerivAt (perturbationCoeff D A L x_r (n + 1)) 0 L := by
    rw [hasDerivAt_iff_tendsto]
    have hlim : Tendsto (fun u ↦ M * ‖u - L‖) (nhds L) (nhds 0) := by
      have h0 : Tendsto (fun u ↦ M * ‖u - L‖) (nhds L) (nhds (M * ‖L - L‖)) :=
        ((tendsto_id : Tendsto id (nhds L) (nhds L)).sub tendsto_const_nhds).norm.const_mul M
      simpa using h0
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioi_mem_nhds hL] with u hu0
    rw [smul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
    rcases le_or_gt L u with hLu | huL
    · rw [h_right_const u hLu, sub_self, norm_zero, mul_zero]
      exact mul_nonneg hM_nonneg (norm_nonneg _)
    · have hne : ‖u - L‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr huL.ne)
      calc _ ≤ ‖u - L‖⁻¹ * (M * ‖u - L‖ ^ 2) := by gcongr; exact h_left_bound u ⟨hu0, huL⟩
        _ = M * ‖u - L‖ := by field_simp [hne]
  exact hd.deriv

/-- Every recursive perturbation coefficient `T_{n+1}` solves
`mfptSpatialOp D A T_{n+1} x₀ = T_n(x₀) - T_n(x_r)` on `(0, L)`. -/
theorem mfptSpatialOp_perturbationCoeff_succ {D : ℝ → ℝ} {A L x_r x₀ : ℝ}
    (hL : 0 < L) (hD_cont : ContinuousOn D (Icc 0 L)) (hD_pos : ∀ u ∈ Icc 0 L, 0 < D u)
    (hx₀ : x₀ ∈ Ioo 0 L) (n : ℕ) :
    mfptSpatialOp D A (perturbationCoeff D A L x_r (n + 1)) x₀ =
      perturbationCoeff D A L x_r n x₀ - perturbationCoeff D A L x_r n x_r := by
  have hDx₀ : 0 < D x₀ := hD_pos x₀ (Ioo_subset_Icc_self hx₀)
  have hn_cont := continuousOn_perturbationCoeff (A := A) (x_r := x_r) hL.le hD_cont hD_pos n
  have hh_cont : ContinuousOn (pertSource D A L x_r n) (Icc 0 L) :=
    (continuousOn_rpow_of_pos hD_cont hD_pos (-(A / 2))).mul (hn_cont.sub continuousOn_const)
  set H_L := ∫ ξ in (0 : ℝ)..L, pertSource D A L x_r n ξ
  have h_eq :
      (fun u ↦ D u ^ (1 - A / 2) * deriv (perturbationCoeff D A L x_r (n + 1)) u) =ᶠ[nhds x₀]
        (fun u ↦ (∫ ξ in (0 : ℝ)..u, pertSource D A L x_r n ξ) - H_L) := by
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with u hu
    have hDu : 0 < D u := hD_pos u (Ioo_subset_Icc_self hu)
    rw [(hasDerivAt_perturbationCoeff_succ hL hD_cont hD_pos hu n).deriv,
      tail_integral_eq_sub hh_cont (Ioo_subset_Icc_self hu)]
    calc _ = (D u ^ (1 - A / 2) * D u ^ (A / 2 - 1)) *
            ((∫ ξ in (0 : ℝ)..u, pertSource D A L x_r n ξ) - H_L) := by ring
      _ = _ := by rw [← rpow_add hDu, show 1 - A / 2 + (A / 2 - 1) = 0 by ring, rpow_zero, one_mul]
  rw [mfptSpatialOp_def, h_eq.deriv_eq,
    ((hasDerivAt_prim_Ioo hL.le hh_cont hx₀).sub_const H_L).deriv]
  dsimp [pertSource]
  rw [← mul_assoc, ← rpow_add hDx₀, show A / 2 + -(A / 2) = 0 by ring, rpow_zero, one_mul]

/-- Closed-form unperturbed MFPT `T₀(x₀) = x₀ (2L - x₀) / (2 D₀)` for homogeneous diffusivity. -/
theorem unperturbedMFPT_const {D₀ A L x₀ : ℝ} (hD₀ : 0 < D₀) :
    unperturbedMFPT (fun _ ↦ D₀) A L x₀ = x₀ * (2 * L - x₀) / (2 * D₀) := by
  simp only [unperturbedMFPT_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hpow : D₀ ^ (-(A / 2)) * D₀ ^ (-1 + A / 2) = D₀⁻¹ := by
    rw [← rpow_add hD₀, show -(A / 2) + (-1 + A / 2) = -1 by ring, rpow_neg_one]
  rw [integral_congr (fun x'' _ ↦ by
      calc D₀ ^ (-1 + A / 2) * (x'' * D₀ ^ (-(A / 2)))
          = (D₀ ^ (-(A / 2)) * D₀ ^ (-1 + A / 2)) * x'' := by ring
        _ = D₀⁻¹ * x'' := by rw [hpow] :
      ∀ x'' ∈ uIcc 0 x₀, D₀ ^ (-1 + A / 2) * (x'' * D₀ ^ (-(A / 2))) = D₀⁻¹ * x''),
    intervalIntegral.integral_const_mul, integral_id]
  calc _ = L * x₀ * (D₀ ^ (-(A / 2)) * D₀ ^ (-1 + A / 2)) - D₀⁻¹ * (x₀ ^ 2 / 2) := by ring
    _ = _ := by rw [hpow]; field_simp [hD₀.ne']

/-- Closed-form first-order perturbation coefficient `T₁(x₀)` at `x_r = x₀` for homogeneous
diffusivity `D(x) = D₀`. -/
theorem perturbationCoeff_one_const_self {D₀ A L x₀ : ℝ} (hD₀ : 0 < D₀) (hx₀ : x₀ ∈ Icc 0 L) :
    perturbationCoeff (fun _ ↦ D₀) A L x₀ 1 x₀ =
      x₀ * (2 * L - x₀) * (L ^ 2 - 5 * (L - x₀) ^ 2) / (24 * D₀ ^ 2) := by
  have hL : 0 ≤ L := le_trans hx₀.1 hx₀.2
  have hc0 : ContinuousOn (perturbationCoeff (fun _ ↦ D₀) A L x₀ 0) (Icc 0 L) :=
    continuousOn_unperturbedMFPT hL continuousOn_const (fun _ _ ↦ hD₀)
  rw [perturbationCoeff_succ_eq_split hL continuousOn_const (fun _ _ ↦ hD₀) hc0 hx₀]
  have hpow : D₀ ^ (A / 2 - 1) * D₀ ^ (-(A / 2)) = D₀⁻¹ := by
    rw [← rpow_add hD₀, show A / 2 - 1 + -(A / 2) = -1 by ring, rpow_neg_one]
  have h_left_eq :
      (∫ ξ in (0 : ℝ)..x₀, pertGain (fun _ ↦ D₀) A ξ * pertSource (fun _ ↦ D₀) A L x₀ 0 ξ) =
        (D₀⁻¹ / (2 * D₀)) *
          ∫ ξ in (0 : ℝ)..x₀, (2 * L * ξ ^ 2 - 1 * ξ ^ 3 - x₀ * (2 * L - x₀) * ξ) := by
    rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun ξ _ ↦ ?_
    simp only [pertGain, pertSource, perturbationCoeff_zero, unperturbedMFPT_const hD₀,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc _ = (D₀ ^ (A / 2 - 1) * D₀ ^ (-(A / 2))) / (2 * D₀) *
            (2 * L * ξ ^ 2 - 1 * ξ ^ 3 - x₀ * (2 * L - x₀) * ξ) := by ring
      _ = _ := by rw [hpow]
  have h_right_eq :
      pertGain (fun _ ↦ D₀) A x₀ * (∫ ξ in x₀..L, pertSource (fun _ ↦ D₀) A L x₀ 0 ξ) =
        (D₀⁻¹ / (2 * D₀)) *
          ∫ ξ in x₀..L, (2 * L * x₀ * ξ - x₀ * ξ ^ 2 - x₀ ^ 2 * (2 * L - x₀)) := by
    simp only [pertGain, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [← intervalIntegral.integral_const_mul (r := x₀ * D₀ ^ (A / 2 - 1)),
      ← intervalIntegral.integral_const_mul (r := D₀⁻¹ / (2 * D₀))]
    refine integral_congr fun ξ _ ↦ ?_
    simp only [pertSource, perturbationCoeff_zero, unperturbedMFPT_const hD₀]
    calc _ = (D₀ ^ (A / 2 - 1) * D₀ ^ (-(A / 2))) / (2 * D₀) *
            (2 * L * x₀ * ξ - x₀ * ξ ^ 2 - x₀ ^ 2 * (2 * L - x₀)) := by ring
      _ = _ := by rw [hpow]
  have hint1 : (∫ ξ in (0 : ℝ)..x₀, (2 * L * ξ ^ 2 - 1 * ξ ^ 3 - x₀ * (2 * L - x₀) * ξ)) =
      2 * L * ((x₀ ^ 3 - 0 ^ 3) / 3) - 1 * ((x₀ ^ 4 - 0 ^ 4) / 4) -
        x₀ * (2 * L - x₀) * ((x₀ ^ 2 - 0 ^ 2) / 2) := by
    have h1 : IntervalIntegrable (fun ξ ↦ 2 * L * ξ ^ 2) volume 0 x₀ :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 x₀
    have h2 : IntervalIntegrable (fun ξ ↦ (1 : ℝ) * ξ ^ 3) volume 0 x₀ :=
      (continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 x₀
    have h3 : IntervalIntegrable (fun ξ ↦ x₀ * (2 * L - x₀) * ξ) volume 0 x₀ :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 x₀
    rw [integral_sub (h1.sub h2) h3, integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_id]; norm_num
  have hint2 : (∫ ξ in x₀..L, (2 * L * x₀ * ξ - x₀ * ξ ^ 2 - x₀ ^ 2 * (2 * L - x₀))) =
      2 * L * x₀ * ((L ^ 2 - x₀ ^ 2) / 2) - x₀ * ((L ^ 3 - x₀ ^ 3) / 3) -
        (L - x₀) * (x₀ ^ 2 * (2 * L - x₀)) := by
    have h1 : IntervalIntegrable (fun ξ ↦ 2 * L * x₀ * ξ) volume x₀ L :=
      (continuous_const.mul continuous_id).intervalIntegrable x₀ L
    have h2 : IntervalIntegrable (fun ξ ↦ x₀ * ξ ^ 2) volume x₀ L :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable x₀ L
    rw [integral_sub (h1.sub h2) intervalIntegrable_const, integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [h_left_eq, h_right_eq, hint1, hint2]; field_simp [hD₀.ne']; ring

private lemma homo_quad_sign_iff {L x₀ : ℝ} (hL : 0 < L) (hx₀ : x₀ ∈ Ioo 0 L) :
    (L ^ 2 - 5 * (L - x₀) ^ 2 < 0 ↔ x₀ / L < 1 - 1 / Real.sqrt 5) ∧
      (L ^ 2 - 5 * (L - x₀) ^ 2 = 0 ↔ x₀ / L = 1 - 1 / Real.sqrt 5) := by
  have hLx : 0 < L - x₀ := sub_pos.mpr hx₀.2
  have hsqrt5 : 0 < Real.sqrt 5 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrel : (1 - x₀ / L) * Real.sqrt 5 = (Real.sqrt 5 * (L - x₀)) / L := by field_simp [hL.ne']
  have hlt_side : L < Real.sqrt 5 * (L - x₀) ↔ x₀ / L < 1 - 1 / Real.sqrt 5 := by
    constructor <;> intro h
    · have h1 : 1 / Real.sqrt 5 < 1 - x₀ / L := by
        rw [div_lt_iff₀ hsqrt5, hrel, lt_div_iff₀ hL, one_mul]; exact h
      linarith
    · have h1 : 1 / Real.sqrt 5 < 1 - x₀ / L := by linarith
      rw [div_lt_iff₀ hsqrt5, hrel, lt_div_iff₀ hL, one_mul] at h1; exact h1
  have heq_side : L = Real.sqrt 5 * (L - x₀) ↔ x₀ / L = 1 - 1 / Real.sqrt 5 := by
    constructor <;> intro h
    · have h1 : 1 / Real.sqrt 5 = 1 - x₀ / L := by
        rw [div_eq_iff hsqrt5.ne', hrel, eq_div_iff hL.ne', one_mul]; exact h
      linarith
    · have h1 : 1 / Real.sqrt 5 = 1 - x₀ / L := by linarith
      rw [div_eq_iff hsqrt5.ne', hrel, eq_div_iff hL.ne', one_mul] at h1; exact h1
  refine ⟨?_, ?_⟩
  · rw [← hlt_side]; constructor
    · intro h; have : L ^ 2 < (Real.sqrt 5 * (L - x₀)) ^ 2 := by rw [mul_pow, hsq5]; linarith
      nlinarith [mul_pos hsqrt5 hLx]
    · intro h; have : L ^ 2 < (Real.sqrt 5 * (L - x₀)) ^ 2 := by nlinarith [mul_pos hsqrt5 hLx]
      rw [mul_pow, hsq5] at this; linarith
  · rw [← heq_side]; constructor
    · intro h; have : L ^ 2 = (Real.sqrt 5 * (L - x₀)) ^ 2 := by rw [mul_pow, hsq5]; linarith
      nlinarith [mul_pos hsqrt5 hLx]
    · intro h; have h2 : L ^ 2 = (Real.sqrt 5 * (L - x₀)) ^ 2 := congrArg (· ^ 2) h
      rw [mul_pow, hsq5] at h2; linarith

/-- In a homogeneous medium (`D(x) = D₀`), stochastic resetting reduces the MFPT for small `r`
(`T₁(x₀) < 0`) if and only if `x₀ / L < 1 - 1 / √5`. -/
theorem homo_first_order_threshold {D₀ A L x₀ : ℝ}
    (hL : 0 < L) (hD₀ : 0 < D₀) (hx₀ : x₀ ∈ Ioo 0 L) :
    perturbationCoeff (fun _ ↦ D₀) A L x₀ 1 x₀ < 0 ↔ x₀ / L < 1 - 1 / Real.sqrt 5 := by
  rw [perturbationCoeff_one_const_self hD₀ (Ioo_subset_Icc_self hx₀),
    div_lt_iff₀ (by positivity : 0 < 24 * D₀ ^ 2), zero_mul, mul_neg_iff]
  have hpos_pref : 0 < x₀ * (2 * L - x₀) := mul_pos hx₀.1 (by linarith [hx₀.1, hx₀.2])
  exact ⟨by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [(homo_quad_sign_iff hL hx₀).1.mp h2, by linarith],
    fun h ↦ Or.inl ⟨hpos_pref, (homo_quad_sign_iff hL hx₀).1.mpr h⟩⟩

/-- Critical boundary `T₁(x₀) = 0 ↔ x₀ / L = 1 - 1 / √5` in homogeneous media. -/
theorem homo_first_order_threshold_eq {D₀ A L x₀ : ℝ}
    (hL : 0 < L) (hD₀ : 0 < D₀) (hx₀ : x₀ ∈ Ioo 0 L) :
    perturbationCoeff (fun _ ↦ D₀) A L x₀ 1 x₀ = 0 ↔ x₀ / L = 1 - 1 / Real.sqrt 5 := by
  rw [perturbationCoeff_one_const_self hD₀ (Ioo_subset_Icc_self hx₀), div_eq_zero_iff, mul_eq_zero]
  have hpos_pref : x₀ * (2 * L - x₀) ≠ 0 := (mul_pos hx₀.1 (by linarith [hx₀.1, hx₀.2])).ne'
  have hpos_den : (24 * D₀ ^ 2 : ℝ) ≠ 0 := by positivity
  exact ⟨by rintro ((h1 | h2) | h3); exacts [False.elim (hpos_pref h1),
      (homo_quad_sign_iff hL hx₀).2.mp h2, False.elim (hpos_den h3)],
    fun h ↦ Or.inl (Or.inr ((homo_quad_sign_iff hL hx₀).2.mpr h))⟩

/-! ### Semi-Infinite Limit `L → ∞` and Renewal Theory -/

/-- Semi-infinite (`L → ∞`) WKB MFPT expression `T^l(x₀)` (`eq:Tlarge`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def semiInfiniteWkbMFPT (D : ℝ → ℝ) (A r x_r x₀ : ℝ) : ℝ :=
  ((D 0) ^ ((A - 1) / 4) * Real.exp (Real.sqrt r * travelTime D x_r) -
      (D x₀) ^ ((A - 1) / 4) * Real.exp (Real.sqrt r * (travelTime D x_r - travelTime D x₀))) /
    (r * (D x_r) ^ ((A - 1) / 4))

theorem semiInfiniteWkbMFPT_def (D : ℝ → ℝ) (A r x_r x₀ : ℝ) :
    semiInfiniteWkbMFPT D A r x_r x₀ =
      ((D 0) ^ ((A - 1) / 4) * Real.exp (Real.sqrt r * travelTime D x_r) -
          (D x₀) ^ ((A - 1) / 4) * Real.exp (Real.sqrt r * (travelTime D x_r - travelTime D x₀))) /
        (r * (D x_r) ^ ((A - 1) / 4)) := rfl

private lemma tendsto_wkbCoeff_normalized (D : ℝ → ℝ) (A r y : ℝ)
    (hr : 0 < r) (hy_top : Tendsto (travelTime D) atTop atTop)
    (hD_pos : ∀ᶠ L in atTop, 0 < D L) {c : ℝ}
    (hD_ratio : Tendsto (fun L ↦ (A - 1) * deriv D L / Real.sqrt (r * D L)) atTop (nhds c)) :
    Tendsto (fun L ↦ wkbCoeff D A (travelTime D L - y) r L /
        (2 * Real.sqrt (r * D L) * Real.exp (Real.sqrt r * travelTime D L)))
      atTop (nhds ((c / 4 + 1) * Real.exp (-Real.sqrt r * y))) := by
  have hα : Tendsto (fun L ↦ (A - 1) * deriv D L / (4 * Real.sqrt (r * D L)))
      atTop (nhds (c / 4)) := by convert hD_ratio.div_const 4 using 1; ext L; ring
  have hexp_bot : Tendsto
      (fun L ↦ Real.exp (-2 * Real.sqrt r * travelTime D L + Real.sqrt r * y)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.atBot_add
      ((tendsto_const_nhds_iff.mpr rfl).neg_mul_atTop
        (show -2 * Real.sqrt r < 0 by linarith [Real.sqrt_pos.mpr hr]) hy_top)
      tendsto_const_nhds)
  have hlim : Tendsto
      (fun L ↦ ((A - 1) * deriv D L / (4 * Real.sqrt (r * D L)) + 1) *
          Real.exp (-Real.sqrt r * y) +
        (1 - (A - 1) * deriv D L / (4 * Real.sqrt (r * D L))) *
          Real.exp (-2 * Real.sqrt r * travelTime D L + Real.sqrt r * y))
      atTop (nhds ((c / 4 + 1) * Real.exp (-Real.sqrt r * y) + (1 - c / 4) * 0)) :=
    ((hα.add_const 1).mul_const _).add ((tendsto_const_nhds.sub hα).mul hexp_bot)
  rw [mul_zero, add_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [hD_pos] with L hDL
  have hsq_ne : Real.sqrt (r * D L) ≠ 0 := by positivity
  have hexp_ne : Real.exp (Real.sqrt r * travelTime D L) ≠ 0 := Real.exp_ne_zero _
  have h_exp1 : Real.exp (Real.sqrt r * (travelTime D L - y)) *
      (Real.exp (Real.sqrt r * travelTime D L))⁻¹ = Real.exp (-Real.sqrt r * y) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have h_exp2 : Real.exp (-(Real.sqrt r * (travelTime D L - y))) *
      (Real.exp (Real.sqrt r * travelTime D L))⁻¹ =
        Real.exp (-2 * Real.sqrt r * travelTime D L + Real.sqrt r * y) := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [wkbCoeff_def, Real.sinh_eq, Real.cosh_eq, ← h_exp1, ← h_exp2]
  field_simp [hsq_ne, hexp_ne]; ring

/-- As `L → ∞`, `wkbLargeRApprox` converges to `semiInfiniteWkbMFPT`. -/
theorem tendsto_wkbLargeRApprox_atTop {D : ℝ → ℝ} {A r x_r x₀ c : ℝ}
    (hr : 0 < r) (hD0 : 0 < D 0) (hDxr : 0 < D x_r) (hDx₀ : 0 < D x₀)
    (hy_top : Tendsto (travelTime D) atTop atTop)
    (hD_pos : ∀ᶠ L in atTop, 0 < D L) (hc : c ≠ -4)
    (hD_ratio : Tendsto (fun L ↦ (A - 1) * deriv D L / Real.sqrt (r * D L)) atTop (nhds c)) :
    Tendsto (fun L ↦ wkbLargeRApprox D A r L x_r x₀) atTop
      (nhds (semiInfiniteWkbMFPT D A r x_r x₀)) := by
  have h0 := tendsto_wkbCoeff_normalized D A r (travelTime D 0) hr hy_top hD_pos hD_ratio
  have hx₀_lim := tendsto_wkbCoeff_normalized D A r (travelTime D x₀) hr hy_top hD_pos hD_ratio
  have hxr_lim := tendsto_wkbCoeff_normalized D A r (travelTime D x_r) hr hy_top hD_pos hD_ratio
  have hc4 : c / 4 + 1 ≠ 0 := by intro h; apply hc; linarith
  have hc4' : c + 4 ≠ 0 := by intro h; apply hc; linarith
  have hquot := ((h0.const_mul ((D 0 / D x_r) ^ ((A - 1) / 4))).sub
    (hx₀_lim.const_mul ((D x₀ / D x_r) ^ ((A - 1) / 4)))).div (hxr_lim.const_mul r)
    (mul_ne_zero hr.ne' (mul_ne_zero hc4 (Real.exp_ne_zero _)))
  have h_val :
      ((D 0 / D x_r) ^ ((A - 1) / 4) * ((c / 4 + 1) * Real.exp (-Real.sqrt r * travelTime D 0)) -
          (D x₀ / D x_r) ^ ((A - 1) / 4) *
            ((c / 4 + 1) * Real.exp (-Real.sqrt r * travelTime D x₀))) /
        (r * ((c / 4 + 1) * Real.exp (-Real.sqrt r * travelTime D x_r))) =
      semiInfiniteWkbMFPT D A r x_r x₀ := by
    rw [semiInfiniteWkbMFPT_def, Real.div_rpow hD0.le hDxr.le, Real.div_rpow hDx₀.le hDxr.le,
      travelTime_zero, mul_zero, Real.exp_zero, mul_one, mul_sub, Real.exp_sub, neg_mul, neg_mul,
      Real.exp_neg, Real.exp_neg]
    have hDxr_pow : (D x_r) ^ ((A - 1) / 4) ≠ 0 := (rpow_pos_of_pos hDxr _).ne'
    have hexp_xr : Real.exp (Real.sqrt r * travelTime D x_r) ≠ 0 := Real.exp_ne_zero _
    have hexp_x₀ : Real.exp (Real.sqrt r * travelTime D x₀) ≠ 0 := Real.exp_ne_zero _
    field_simp [hr.ne', hc4', hDxr_pow, hexp_xr, hexp_x₀]
  rw [h_val] at hquot; refine hquot.congr' ?_
  filter_upwards [hD_pos] with L hDL
  have h_scale : 2 * Real.sqrt (r * D L) * Real.exp (Real.sqrt r * travelTime D L) ≠ 0 := by
    positivity
  dsimp only [Pi.div_apply, wkbLargeRApprox_def]; field_simp [h_scale]

/-- Homogeneous limit (`D(x) = D₀`) of `semiInfiniteWkbMFPT` (Evans-Majumdar 2011). -/
theorem semiInfiniteWkbMFPT_const {D₀ A r x_r x₀ : ℝ} (hD₀ : 0 < D₀) (hr : 0 ≤ r) :
    semiInfiniteWkbMFPT (fun _ ↦ D₀) A r x_r x₀ =
      (Real.exp (Real.sqrt (r / D₀) * x_r) - Real.exp (Real.sqrt (r / D₀) * (x_r - x₀))) / r := by
  have h_y : ∀ x : ℝ, Real.sqrt r * travelTime (fun _ ↦ D₀) x = Real.sqrt (r / D₀) * x := by
    intro x; simp only [travelTime_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [Real.sqrt_div hr, Real.sqrt_eq_rpow D₀, rpow_neg hD₀.le]; ring
  have hpow_ne : D₀ ^ ((A - 1) / 4) ≠ 0 := (rpow_pos_of_pos hD₀ _).ne'
  simp only [semiInfiniteWkbMFPT_def, mul_sub, h_y]; field_simp [hpow_ne]

/-- Laplace-transformed survival probability without resetting
`Q̃₀(x₀, s) = (1 - exp(-√s y(x₀))) / s`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def noResetLaplaceSurvival (D : ℝ → ℝ) (x₀ s : ℝ) : ℝ :=
  (1 - Real.exp (-Real.sqrt s * travelTime D x₀)) / s

theorem noResetLaplaceSurvival_def (D : ℝ → ℝ) (x₀ s : ℝ) :
    noResetLaplaceSurvival D x₀ s = (1 - Real.exp (-Real.sqrt s * travelTime D x₀)) / s := rfl

/-- Laplace-transformed survival probability under stochastic resetting at rate `r` to `x_r`:
`Q̃(x₀, s) = Q̃₀(x₀, r + s) / (1 - r Q̃₀(x_r, r + s))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def resetLaplaceSurvival (D : ℝ → ℝ) (r x_r x₀ s : ℝ) : ℝ :=
  noResetLaplaceSurvival D x₀ (r + s) / (1 - r * noResetLaplaceSurvival D x_r (r + s))

theorem resetLaplaceSurvival_def (D : ℝ → ℝ) (r x_r x₀ s : ℝ) :
    resetLaplaceSurvival D r x_r x₀ s =
      noResetLaplaceSurvival D x₀ (r + s) / (1 - r * noResetLaplaceSurvival D x_r (r + s)) := rfl

/-- Renewal-theory limit `lim_{s → 0⁺} Q̃(x₀, s) = T^l(x₀)` for `A = 1`. -/
theorem tendsto_resetLaplaceSurvival_nhdsGT_zero {D : ℝ → ℝ} {r x_r x₀ : ℝ} (hr : 0 < r) :
    Tendsto (resetLaplaceSurvival D r x_r x₀) (nhdsWithin 0 (Ioi 0))
      (nhds (semiInfiniteWkbMFPT D 1 r x_r x₀)) := by
  have h_noReset : ∀ x : ℝ, Tendsto (fun s ↦ noResetLaplaceSurvival D x (r + s)) (nhds 0)
      (nhds ((1 - Real.exp (-Real.sqrt r * travelTime D x)) / r)) := by
    intro x
    have h_add : Tendsto (fun s ↦ r + s) (nhds 0) (nhds r) := by
      simpa using
        (tendsto_const_nhds (x := r)).add (tendsto_id : Tendsto id (nhds (0 : ℝ)) (nhds 0))
    have h_cont : ContinuousAt (noResetLaplaceSurvival D x) r :=
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        ((Real.continuous_sqrt.continuousAt.neg).mul continuousAt_const))).div
        continuousAt_id hr.ne'
    exact h_cont.tendsto.comp h_add
  have h_den : Tendsto (fun s ↦ 1 - r * noResetLaplaceSurvival D x_r (r + s)) (nhds 0)
      (nhds (Real.exp (-Real.sqrt r * travelTime D x_r))) := by
    convert tendsto_const_nhds.sub ((h_noReset x_r).const_mul r) using 2; field_simp [hr.ne']; ring
  have h_quot := (h_noReset x₀).div h_den (Real.exp_ne_zero _)
  have h_eq : ((1 - Real.exp (-Real.sqrt r * travelTime D x₀)) / r) /
      Real.exp (-Real.sqrt r * travelTime D x_r) = semiInfiniteWkbMFPT D 1 r x_r x₀ := by
    have hpow : ∀ y : ℝ, y ^ ((1 - 1 : ℝ) / 4) = 1 := fun y ↦ by norm_num
    rw [semiInfiniteWkbMFPT_def, hpow, hpow, hpow, mul_sub, Real.exp_sub, neg_mul, neg_mul,
      Real.exp_neg, Real.exp_neg]; field_simp [hr.ne', Real.exp_ne_zero _]
  rw [h_eq] at h_quot; exact h_quot.mono_left nhdsWithin_le_nhds

/-- Verbatim printed Laplace-transformed survival probability without resetting in `MAIN.tex`,
line 611, which contains a `+√s` sign typo in the exponential. -/
@[expose, nolint defsWithUnderscore]
noncomputable def paperNoResetLaplaceSurvival (D : ℝ → ℝ) (x₀ s : ℝ) : ℝ :=
  (1 - Real.exp (Real.sqrt s * travelTime D x₀)) / s

theorem paperNoResetLaplaceSurvival_def (D : ℝ → ℝ) (x₀ s : ℝ) :
    paperNoResetLaplaceSurvival D x₀ s = (1 - Real.exp (Real.sqrt s * travelTime D x₀)) / s := rfl

/-- Counterexample to `MAIN.tex`, line 611: with the printed `+√s` sign, `Q̃₀(1, 1) < 0` and the
`s → 0⁺` renewal limit is `exp(-1) - 1 < 0`, whereas the true MFPT is `exp(1) - 1 > 0`. -/
theorem paper_eq611_false_sign :
    paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 1 < 0 ∧
      Tendsto (fun s ↦ paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s) /
          (1 - 1 * paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s)))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp (-1) - 1)) ∧
      Real.exp (-1) - 1 < 0 ∧ 0 < semiInfiniteWkbMFPT (fun _ ↦ 1) 1 1 1 1 := by
  have hy1 : travelTime (fun _ ↦ (1 : ℝ)) 1 = 1 := by
    simp [travelTime_def, intervalIntegral.integral_const]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [paperNoResetLaplaceSurvival_def, hy1, Real.sqrt_one, one_mul, div_one, sub_neg]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  · have h_num : ContinuousAt (fun s ↦ paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s)) 0 :=
      (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        ((Real.continuous_sqrt.continuousAt.comp
          (continuous_const.add continuous_id).continuousAt).mul continuousAt_const))).div
        (continuous_const.add continuous_id).continuousAt (by norm_num)
    have h_cont : ContinuousAt (fun s ↦ paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s) /
          (1 - 1 * paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s))) 0 := by
      refine h_num.div (continuousAt_const.sub (continuousAt_const.mul h_num)) ?_
      simp only [paperNoResetLaplaceSurvival_def, add_zero, hy1, Real.sqrt_one, one_mul, div_one]
      linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
    have h_val : paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + 0) /
        (1 - 1 * paperNoResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + 0)) = Real.exp (-1) - 1 := by
      simp only [paperNoResetLaplaceSurvival_def, add_zero, hy1, Real.sqrt_one, one_mul, div_one,
        Real.exp_neg]; field_simp [Real.exp_ne_zero 1]; ring
    rw [← h_val]; exact h_cont.tendsto.mono_left nhdsWithin_le_nhds
  · rw [sub_neg, Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr zero_lt_one)
  · simp only [semiInfiniteWkbMFPT_const zero_lt_one zero_le_one, div_one, Real.sqrt_one, one_mul,
      sub_self, Real.exp_zero, sub_pos]; exact Real.one_lt_exp_iff.mpr zero_lt_one

/-- Counterexample to `MAIN.tex`, line 607: evaluating the numerator at `x_r = 1` instead of
`x₀ = 2` gives `exp(1) - 1`, which differs from the true MFPT `exp(1) - exp(-1)`. -/
theorem paper_eq607_distinct_x0_xr :
    Tendsto (fun s ↦ noResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s) /
        (1 - 1 * noResetLaplaceSurvival (fun _ ↦ 1) 1 (1 + s)))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp 1 - 1)) ∧
      semiInfiniteWkbMFPT (fun _ ↦ 1) 1 1 1 2 = Real.exp 1 - Real.exp (-1) ∧
      Real.exp 1 - 1 ≠ semiInfiniteWkbMFPT (fun _ ↦ 1) 1 1 1 2 := by
  have h1 := tendsto_resetLaplaceSurvival_nhdsGT_zero (D := fun _ ↦ (1 : ℝ)) (r := 1)
    (x_r := 1) (x₀ := 1) zero_lt_one
  have h_val1 : semiInfiniteWkbMFPT (fun _ ↦ 1) 1 1 1 1 = Real.exp 1 - 1 := by
    simp [semiInfiniteWkbMFPT_const zero_lt_one zero_le_one]
  have h_val2 : semiInfiniteWkbMFPT (fun _ ↦ 1) 1 1 1 2 = Real.exp 1 - Real.exp (-1) := by
    simp only [semiInfiniteWkbMFPT_const zero_lt_one zero_le_one, div_one, Real.sqrt_one, one_mul]
    norm_num
  rw [h_val1] at h1; refine ⟨h1, h_val2, ?_⟩
  rw [h_val2]; intro heq; have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end

end Papers.arxiv_2408_04726
