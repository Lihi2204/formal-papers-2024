module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_10284.Defs

/-!
# Coordinate Transformation Identity, Cell Traces, and Broken Poincaré Inequality

Formalizes the 1D coordinate-transformation differential identity (`\eqref{eq3-1}` to
`\eqref{eq3-2}`), cellwise endpoint trace inequalities, and the global telescoping broken
Poincaré inequality on `BrokenH2 x`.

## Main declarations

* **Coordinate transformation (`\eqref{eq3-1}`–`\eqref{eq3-2}`)**: `coordTransform_ode_identity`.
* **Cell trace & broken Poincaré inequalities**: `sq_integral_abs_le`,
  `integral_cellRep_sq_le_leftTrace`, `leftTrace_sq_le`, `rightTrace_sq_le`,
  `sqrt_eps_mul_leftTrace_sq_le`, `sqrt_eps_mul_rightTrace_sq_le`, `brokenL2NormSq_le_poincare`.

## Source correspondence

* Section 2.2 (`anonymous-submission-latex-2025.tex:193-201`): `coordTransform_ode_identity`.
* Appendix B (`appendix.tex:75-90`, `appendix.tex:183-198`): broken Sobolev trace and Poincaré
  estimates supporting Lemmas 1 and 2.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284

/-! ### Section 1: 1D Coordinate Transformation Differential Identity -/

section CoordTransformODE

/-- **1D Coordinate Transformation ODE Equivalence (`\eqref{eq3-1}` to `\eqref{eq3-2}`)**:
under `y(t) = ∫_{x₀}^t (a(s))⁻¹ ds` with `a` continuous and everywhere nonvanishing, a twice
differentiable profile `v` satisfies `-v''(y(t)) + a(t) b(t) v(y(t)) = a(t) f(t)` if and only if
`u(t) = v(y(t))` satisfies `-(a · u')'(t) + b(t) u(t) = f(t)`. -/
theorem coordTransform_ode_identity {a b f v : ℝ → ℝ} (haCont : Continuous a)
    (haNe : ∀ s : ℝ, a s ≠ 0) (hv1 : Differentiable ℝ v) (hv2 : Differentiable ℝ (deriv v))
    (x₀ t : ℝ) :
    -(deriv (fun s ↦ a s * deriv (fun r ↦ v (coordTransform a x₀ r)) s) t) +
        b t * v (coordTransform a x₀ t) = f t ↔
      -(deriv (deriv v) (coordTransform a x₀ t)) +
        (a t * b t) * v (coordTransform a x₀ t) = a t * f t := by
  let y : ℝ → ℝ := coordTransform a x₀
  let u : ℝ → ℝ := fun s ↦ v (y s)
  have hu_deriv : ∀ s : ℝ, deriv u s = deriv v (y s) * (a s)⁻¹ := fun s ↦
    ((hv1 (y s)).hasDerivAt.comp s (hasDerivAt_coordTransform haCont haNe x₀ s)).deriv
  have hau_eq : (fun s ↦ a s * deriv u s) = fun s ↦ deriv v (y s) := by
    ext s
    rw [hu_deriv s, mul_comm (deriv v (y s)) _, ← mul_assoc, mul_inv_cancel₀ (haNe s), one_mul]
  have hd2 : deriv (fun s ↦ a s * deriv u s) t = deriv (deriv v) (y t) * (a t)⁻¹ := by
    rw [hau_eq]
    exact ((hv2 (y t)).hasDerivAt.comp t (hasDerivAt_coordTransform haCont haNe x₀ t)).deriv
  change -(deriv (fun s ↦ a s * deriv u s) t) + b t * v (y t) = f t ↔
    -(deriv (deriv v) (y t)) + (a t * b t) * v (y t) = a t * f t
  rw [hd2]
  constructor
  · intro h
    have hmul := congrArg (fun z ↦ a t * z) h
    have h1 : a t * (-(deriv (deriv v) (y t) * (a t)⁻¹) + b t * v (y t)) =
        -(deriv (deriv v) (y t)) + (a t * b t) * v (y t) := by
      have hinv : a t * (a t)⁻¹ = 1 := mul_inv_cancel₀ (haNe t)
      calc a t * (-(deriv (deriv v) (y t) * (a t)⁻¹) + b t * v (y t))
          = -(deriv (deriv v) (y t) * (a t * (a t)⁻¹)) + (a t * b t) * v (y t) := by ring
        _ = -(deriv (deriv v) (y t)) + (a t * b t) * v (y t) := by rw [hinv, mul_one]
    linarith
  · intro h
    have hmul := congrArg (fun z ↦ (a t)⁻¹ * z) h
    have hinv : (a t)⁻¹ * a t = 1 := inv_mul_cancel₀ (haNe t)
    have h1 : (a t)⁻¹ * (-(deriv (deriv v) (y t)) + (a t * b t) * v (y t)) =
        -(deriv (deriv v) (y t) * (a t)⁻¹) + b t * v (y t) := by
      calc (a t)⁻¹ * (-(deriv (deriv v) (y t)) + (a t * b t) * v (y t))
          = -(deriv (deriv v) (y t) * (a t)⁻¹) + ((a t)⁻¹ * a t) * b t * v (y t) := by ring
        _ = -(deriv (deriv v) (y t) * (a t)⁻¹) + b t * v (y t) := by rw [hinv, one_mul]
    have h2 : (a t)⁻¹ * (a t * f t) = f t := by
      rw [← mul_assoc, hinv, one_mul]
    linarith

end CoordTransformODE

/-! ### Section 2: Cellwise Trace Inequalities and Global Broken Poincaré Bound -/

section CellTraceAndPoincare

/-- Elementary Cauchy–Schwarz inequality on `[α, β]` (`α ≤ β`) for continuous `g`:
`(∫_α^β |g(s)| ds)^2 ≤ (β - α) * ∫_α^β g(s)^2 ds`. -/
theorem sq_integral_abs_le {α β : ℝ} (hαβ : α ≤ β) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in α..β, |g s|) ^ 2 ≤ (β - α) * ∫ s in α..β, g s ^ 2 := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · simp
  let w : ℝ := β - α
  have hw : 0 < w := sub_pos.mpr hlt
  let I : ℝ := ∫ s in α..β, |g s|
  have hcont_abs : Continuous (fun s ↦ |g s|) := hg.abs
  have hcont_sq : Continuous (fun s ↦ g s ^ 2) := hg.pow 2
  have hnonneg : 0 ≤ ∫ s in α..β, (w * |g s| - I) ^ 2 :=
    intervalIntegral.integral_nonneg hαβ fun s _ ↦ sq_nonneg _
  have h1 : IntervalIntegrable (fun s ↦ w ^ 2 * g s ^ 2) volume α β :=
    (hcont_sq.const_mul (w ^ 2)).intervalIntegrable α β
  have h2 : IntervalIntegrable (fun s ↦ -(2 * w * I) * |g s|) volume α β :=
    (hcont_abs.const_mul (-(2 * w * I))).intervalIntegrable α β
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ I ^ 2) volume α β :=
    continuous_const.intervalIntegrable α β
  have hexpand :
      (fun s ↦ (w * |g s| - I) ^ 2) =
        fun s ↦ (w ^ 2 * g s ^ 2 + -(2 * w * I) * |g s|) + I ^ 2 := by
    ext s
    have habs2 : |g s| ^ 2 = g s ^ 2 := sq_abs (g s)
    calc (w * |g s| - I) ^ 2
        = w ^ 2 * |g s| ^ 2 - 2 * w * I * |g s| + I ^ 2 := by ring
      _ = (w ^ 2 * g s ^ 2 + -(2 * w * I) * |g s|) + I ^ 2 := by rw [habs2]; ring
  rw [hexpand, intervalIntegral.integral_add (h1.add h2) h3, intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hnonneg
  change 0 ≤ w ^ 2 * (∫ s in α..β, g s ^ 2) + -(2 * w * I) * I + w * I ^ 2 at hnonneg
  have hfactor : w * (w * (∫ s in α..β, g s ^ 2) - I ^ 2) =
      w ^ 2 * (∫ s in α..β, g s ^ 2) + -(2 * w * I) * I + w * I ^ 2 := by ring
  rw [← hfactor] at hnonneg
  have hdiff : 0 ≤ w * (∫ s in α..β, g s ^ 2) - I ^ 2 :=
    nonneg_of_mul_nonneg_right hnonneg hw
  linarith

/-- Cell $L^2$ norm squared of `cellDerivRep` equals the weak gradient norm squared. -/
theorem cellDerivRep_sq_eq_gradient_sq {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ∫ t in (x j.castSucc)..(x j.succ), cellDerivRep hx u j t ^ 2 =
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
  rw [integral_cell_gradient_sq_eq hx u j]
  have hle := (hx.apply_castSucc_lt_succ j).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine integral_congr_ae ?_
  have hrestrict : volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) =
      volume.restrict (cellInterval x j : Set ℝ) := by
    rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
  rw [hrestrict]
  filter_upwards [cellDerivRep_ae_eq_gradient hx u j] with t ht
  rw [ht]

/-- Cell $L^2$ norm squared of `cellRep` equals the weak value norm squared. -/
theorem cellRep_sq_eq_value_sq {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ∫ t in (x j.castSucc)..(x j.succ), cellRep hx u j t ^ 2 =
      ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by
  rw [integral_cell_value_sq_eq hx u j]
  have hle := (hx.apply_castSucc_lt_succ j).le
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  refine integral_congr_ae ?_
  have hrestrict : volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) =
      volume.restrict (cellInterval x j : Set ℝ) := by
    rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
  rw [hrestrict]
  filter_upwards [cellRep_ae_eq_value hx u j] with t ht
  rw [ht]

/-- Closed cell interval `[x_j, x_{j+1}]` is contained in `[a, b]`. -/
theorem cellIcc_subset_Icc {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (j : Fin M) :
    Set.Icc (x j.castSucc) (x j.succ) ⊆ Set.Icc a b := by
  intro _ ht
  have h0 : a ≤ x j.castSucc := by
    rw [← hx.isIntervalSubdivision.apply_zero]
    exact hx.isIntervalSubdivision.monotone (Fin.zero_le _)
  have h1 : x j.succ ≤ b := by
    rw [← hx.isIntervalSubdivision.apply_last]
    exact hx.isIntervalSubdivision.monotone (Fin.le_last _)
  exact ⟨h0.trans ht.1, ht.2.trans h1⟩

private lemma cellRep_sub_leftTrace_sq_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M)
    {t : ℝ} (ht : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    (cellRep hx u j t - leftTrace hx u j) ^ 2 ≤
      cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hlt
    (TauCeti.Wkp.lowerOrder 1 (u j)) ⟨x j.castSucc, Set.left_mem_Icc.2 hlt.le⟩ ⟨t, ht⟩
  have hrep_t : cellRep hx u j t =
      TauCeti.W1p.intervalRepresentativeL hlt (TauCeti.Wkp.lowerOrder 1 (u j)) ⟨t, ht⟩ := by
    rw [cellRep_def, Set.projIcc_of_mem hlt.le ht]
  rw [← hrep_t, ← leftTrace_def hx] at hftc
  have hae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc (x j.castSucc) (x j.succ))] cellDerivRep hx u j := by
    have hrestrict : volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) =
        volume.restrict (cellInterval x j : Set ℝ) := by
      rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
    rw [hrestrict]
    exact cellDerivRep_ae_eq_gradient hx u j
  have hint_eq : ∫ s in (x j.castSucc)..t,
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) s =
      ∫ s in (x j.castSucc)..t, cellDerivRep hx u j s := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae (hae.filter_mono (ae_mono (Measure.restrict_mono
      (Set.Ioc_subset_Ioc_right ht.2) le_rfl)))
  rw [hint_eq] at hftc
  have habs1 : |cellRep hx u j t - leftTrace hx u j| ≤
      ∫ s in (x j.castSucc)..t, |cellDerivRep hx u j s| := by
    rw [← hftc]
    exact intervalIntegral.abs_integral_le_integral_abs ht.1
  have habs2 : ∫ s in (x j.castSucc)..t, |cellDerivRep hx u j s| ≤
      ∫ s in (x j.castSucc)..(x j.succ), |cellDerivRep hx u j s| :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (ae_of_all _ fun _ ↦ abs_nonneg _)
      ((continuous_cellDerivRep hx u j).abs.intervalIntegrable (μ := volume) _ _)
  have hsq : (cellRep hx u j t - leftTrace hx u j) ^ 2 ≤
      (∫ s in (x j.castSucc)..(x j.succ), |cellDerivRep hx u j s|) ^ 2 := by
    rw [← sq_abs (cellRep hx u j t - leftTrace hx u j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs1.trans habs2) 2
  refine hsq.trans ?_
  rw [cellWidth_def, ← cellDerivRep_sq_eq_gradient_sq hx u j]
  exact sq_integral_abs_le hlt.le (continuous_cellDerivRep hx u j)

/-- Cell $L^2$ norm squared bounded by left endpoint trace and $H^1$ seminorm. -/
theorem integral_cellRep_sq_le_leftTrace
    {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤
      2 * cellWidth x j * leftTrace hx u j ^ 2 +
        2 * cellWidth x j ^ 2 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hpt : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      cellRep hx u j t ^ 2 ≤
        2 * leftTrace hx u j ^ 2 +
          2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    intro t ht
    have hdiff := cellRep_sub_leftTrace_sq_le hx u j ht
    have hsq : cellRep hx u j t ^ 2 ≤
        2 * leftTrace hx u j ^ 2 + 2 * (cellRep hx u j t - leftTrace hx u j) ^ 2 := by
      nlinarith [sq_nonneg (cellRep hx u j t - 2 * leftTrace hx u j)]
    linarith
  rw [← cellRep_sq_eq_value_sq hx u j]
  have hint := intervalIntegral.integral_mono_on hlt.le
    (((continuous_cellRep hx u j).pow 2).intervalIntegrable (μ := volume) _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, ← cellWidth_def] at hint
  dsimp only [Pi.pow_apply] at hint
  linarith

/-- Left endpoint trace squared bounded by cell $L^2$ and $H^1$ norms:
`u_j(x_j^+)^2 ≤ (2 / w_j) ‖u_j‖_{L^2}^2 + 2 w_j ‖u'_j‖_{L^2}^2`. -/
theorem leftTrace_sq_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    leftTrace hx u j ^ 2 ≤
      (2 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hw : 0 < cellWidth x j := cellWidth_pos hx j
  have hpt : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      leftTrace hx u j ^ 2 ≤
        2 * cellRep hx u j t ^ 2 +
          2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    intro t ht
    have hdiff := cellRep_sub_leftTrace_sq_le hx u j ht
    have hsq : leftTrace hx u j ^ 2 ≤
        2 * cellRep hx u j t ^ 2 + 2 * (cellRep hx u j t - leftTrace hx u j) ^ 2 := by
      nlinarith [sq_nonneg (leftTrace hx u j - 2 * cellRep hx u j t)]
    linarith
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ leftTrace hx u j ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    continuous_const.intervalIntegrable (μ := volume) _ _
  have hi1 : IntervalIntegrable (fun t ↦ 2 * cellRep hx u j t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (((continuous_cellRep hx u j).pow 2).const_mul 2).intervalIntegrable (μ := volume) _ _
  have hi2 : IntervalIntegrable
      (fun _ : ℝ ↦ 2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    continuous_const.intervalIntegrable (μ := volume) _ _
  have hint := intervalIntegral.integral_mono_on hlt.le hi0 (hi1.add hi2) hpt
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
    ← cellWidth_def, cellRep_sq_eq_value_sq hx u j] at hint
  have hdiv := div_le_div_of_nonneg_right hint hw.le
  have h1 : cellWidth x j * leftTrace hx u j ^ 2 / cellWidth x j = leftTrace hx u j ^ 2 := by
    field_simp [hw.ne']
  have h2 : (2 * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
      cellWidth x j * (2 * cellWidth x j *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2)) / cellWidth x j =
      (2 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    field_simp [hw.ne']
  linarith

/-- Right endpoint trace squared bounded by cell $L^2$ and $H^1$ norms:
`u_j(x_{j+1}^-)^2 ≤ (4 / w_j) ‖u_j‖_{L^2}^2 + 6 w_j ‖u'_j‖_{L^2}^2`. -/
theorem rightTrace_sq_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M) :
    rightTrace hx u j ^ 2 ≤
      (4 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        6 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
  have hftc := integral_cell_gradient_eq_sub hx u j
  have hae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioc (x j.castSucc) (x j.succ))] cellDerivRep hx u j := by
    have hrestrict : volume.restrict (Set.Ioc (x j.castSucc) (x j.succ)) =
        volume.restrict (cellInterval x j : Set ℝ) := by
      rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
    rw [hrestrict]
    exact cellDerivRep_ae_eq_gradient hx u j
  have hint_eq : ∫ t in (x j.castSucc)..(x j.succ),
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j)) t =
      ∫ t in (x j.castSucc)..(x j.succ), cellDerivRep hx u j t := by
    have hle := (hx.apply_castSucc_lt_succ j).le
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact integral_congr_ae hae
  rw [hint_eq] at hftc
  have hdiff_sq : (rightTrace hx u j - leftTrace hx u j) ^ 2 ≤
      cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    rw [← hftc, ← sq_abs]
    have habs : |∫ t in (x j.castSucc)..(x j.succ), cellDerivRep hx u j t| ≤
        ∫ t in (x j.castSucc)..(x j.succ), |cellDerivRep hx u j t| :=
      intervalIntegral.abs_integral_le_integral_abs (hx.apply_castSucc_lt_succ j).le
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
    rw [cellWidth_def, ← cellDerivRep_sq_eq_gradient_sq hx u j]
    exact sq_integral_abs_le (hx.apply_castSucc_lt_succ j).le (continuous_cellDerivRep hx u j)
  have hleft := leftTrace_sq_le hx u j
  have hsq : rightTrace hx u j ^ 2 ≤
      2 * leftTrace hx u j ^ 2 + 2 * (rightTrace hx u j - leftTrace hx u j) ^ 2 := by
    nlinarith [sq_nonneg (rightTrace hx u j - 2 * leftTrace hx u j)]
  have hmul : 2 * leftTrace hx u j ^ 2 ≤
      2 * ((2 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hleft (by norm_num)
  have halg :
      2 * ((2 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
          2 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) +
        2 * (cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) =
      (4 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        6 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    ring
  linarith

private lemma cellRep_sq_sub_leftTrace_sq {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M)
    {t : ℝ} (ht : t ∈ Set.Icc (x j.castSucc) (x j.succ)) :
    cellRep hx u j t ^ 2 - leftTrace hx u j ^ 2 =
      ∫ s in (x j.castSucc)..t, 2 * cellRep hx u j s * cellDerivRep hx u j s := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt_t
  · simp
  have hderiv : ∀ s ∈ Set.Ioo (x j.castSucc) t,
      HasDerivAt (fun r ↦ cellRep hx u j r ^ 2)
        (2 * cellRep hx u j s * cellDerivRep hx u j s) s := fun s hs ↦ by
    have hsIoo : s ∈ Set.Ioo (x j.castSucc) (x j.succ) := ⟨hs.1, hs.2.trans_le ht.2⟩
    convert (hasDerivAt_cellRep hx u j hsIoo).pow 2 using 1
    ring
  have hint : IntervalIntegrable (fun s ↦ 2 * cellRep hx u j s * cellDerivRep hx u j s)
      volume (x j.castSucc) t :=
    ((continuous_const.mul (continuous_cellRep hx u j)).mul
      (continuous_cellDerivRep hx u j)).intervalIntegrable (μ := volume) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt_t hderiv hint
    ((continuous_cellRep hx u j).pow 2).continuousAt.continuousWithinAt
    ((continuous_cellRep hx u j).pow 2).continuousAt.continuousWithinAt
  simpa only [Pi.pow_apply, cellRep_left hx] using hftc.symm

/-- $\varepsilon$-weighted left endpoint trace bound for `0 < eps ≤ 1`:
`√eps * u_j(x_j^+)^2 ≤ (1 / w_j + 1) * (eps * ‖u'_j‖_{L^2}^2 + ‖u_j‖_{L^2}^2)`. -/
theorem sqrt_eps_mul_leftTrace_sq_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    Real.sqrt eps * leftTrace hx u j ^ 2 ≤
      (1 / cellWidth x j + 1) *
        (eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 +
          ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hw : 0 < cellWidth x j := cellWidth_pos hx j
  have hsr_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps0
  have hsr_le : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps1
  have hsr_sq : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps0.le
  have hpt : ∀ t ∈ Set.Icc (x j.castSucc) (x j.succ),
      Real.sqrt eps * leftTrace hx u j ^ 2 ≤
        Real.sqrt eps * cellRep hx u j t ^ 2 +
          ∫ s in (x j.castSucc)..(x j.succ),
            (cellRep hx u j s ^ 2 + eps * cellDerivRep hx u j s ^ 2) := by
    intro t ht
    have hftc := cellRep_sq_sub_leftTrace_sq hx u j ht
    have habs : leftTrace hx u j ^ 2 - cellRep hx u j t ^ 2 ≤
        ∫ s in (x j.castSucc)..t, |2 * cellRep hx u j s * cellDerivRep hx u j s| := by
      have hneg : leftTrace hx u j ^ 2 - cellRep hx u j t ^ 2 =
          -(∫ s in (x j.castSucc)..t, 2 * cellRep hx u j s * cellDerivRep hx u j s) := by linarith
      rw [hneg]
      exact (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs ht.1)
    have hmono : ∫ s in (x j.castSucc)..t, |2 * cellRep hx u j s * cellDerivRep hx u j s| ≤
        ∫ s in (x j.castSucc)..(x j.succ), |2 * cellRep hx u j s * cellDerivRep hx u j s| :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (ae_of_all _ fun _ ↦ abs_nonneg _)
        (((continuous_const.mul (continuous_cellRep hx u j)).mul
          (continuous_cellDerivRep hx u j)).abs.intervalIntegrable (μ := volume) _ _)
    have hmul_sr : Real.sqrt eps * (leftTrace hx u j ^ 2 - cellRep hx u j t ^ 2) ≤
        ∫ s in (x j.castSucc)..(x j.succ),
          (cellRep hx u j s ^ 2 + eps * cellDerivRep hx u j s ^ 2) := by
      refine (mul_le_mul_of_nonneg_left (habs.trans hmono) hsr_pos.le).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hlt.le
        ((((continuous_const.mul (continuous_cellRep hx u j)).mul
          (continuous_cellDerivRep hx u j)).abs.const_mul (Real.sqrt eps)).intervalIntegrable
            (μ := volume) _ _)
        ((((continuous_cellRep hx u j).pow 2).add
          (((continuous_cellDerivRep hx u j).pow 2).const_mul eps)).intervalIntegrable
            (μ := volume) _ _)
        fun s _ ↦ ?_
      have habs_prod : |2 * cellRep hx u j s * cellDerivRep hx u j s| =
          2 * |cellRep hx u j s| * |cellDerivRep hx u j s| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [habs_prod]
      have hy := sq_nonneg (|cellRep hx u j s| - Real.sqrt eps * |cellDerivRep hx u j s|)
      have hsq1 : |cellRep hx u j s| ^ 2 = cellRep hx u j s ^ 2 := sq_abs _
      have hsq2 : (Real.sqrt eps * |cellDerivRep hx u j s|) ^ 2 =
          eps * cellDerivRep hx u j s ^ 2 := by
        rw [mul_pow, hsr_sq, sq_abs]
      nlinarith
    linarith
  have hi1 : IntervalIntegrable (fun t ↦ Real.sqrt eps * cellRep hx u j t ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (((continuous_cellRep hx u j).pow 2).const_mul (Real.sqrt eps)).intervalIntegrable
      (μ := volume) _ _
  have hi2 : IntervalIntegrable
      (fun _ : ℝ ↦ ∫ s in (x j.castSucc)..(x j.succ),
        (cellRep hx u j s ^ 2 + eps * cellDerivRep hx u j s ^ 2))
      volume (x j.castSucc) (x j.succ) :=
    continuous_const.intervalIntegrable (μ := volume) _ _
  have hi3 : IntervalIntegrable
      (fun _ : ℝ ↦ Real.sqrt eps * leftTrace hx u j ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    continuous_const.intervalIntegrable (μ := volume) _ _
  have hint := intervalIntegral.integral_mono_on hlt.le hi3 (hi1.add hi2) hpt
  have hj1 : IntervalIntegrable (fun s ↦ cellRep hx u j s ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    ((continuous_cellRep hx u j).pow 2).intervalIntegrable (μ := volume) _ _
  have hj2 : IntervalIntegrable (fun s ↦ eps * cellDerivRep hx u j s ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (((continuous_cellDerivRep hx u j).pow 2).const_mul eps).intervalIntegrable (μ := volume) _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hj1 hj2] at hint
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hint
  rw [← cellWidth_def, cellRep_sq_eq_value_sq hx u j, cellDerivRep_sq_eq_gradient_sq hx u j] at hint
  have hdiv := div_le_div_of_nonneg_right hint hw.le
  have h1 : Real.sqrt eps * (cellWidth x j * leftTrace hx u j ^ 2) / cellWidth x j =
      Real.sqrt eps * leftTrace hx u j ^ 2 := by field_simp [hw.ne']
  have h2 : (Real.sqrt eps * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
      cellWidth x j * (‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2)) / cellWidth x j =
      (Real.sqrt eps / cellWidth x j + 1) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    field_simp [hw.ne']
    ring
  have hv_nn : 0 ≤ ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := sq_nonneg _
  have hg_nn : 0 ≤ ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := sq_nonneg _
  have hsr_div : Real.sqrt eps / cellWidth x j ≤ 1 / cellWidth x j :=
    div_le_div_of_nonneg_right hsr_le hw.le
  have hmul_v : (Real.sqrt eps / cellWidth x j + 1) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤
      (1 / cellWidth x j + 1) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hv_nn
  have hmul_g : eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤
      (1 / cellWidth x j + 1) *
        (eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) :=
    le_mul_of_one_le_left (mul_nonneg heps0.le hg_nn) (le_add_of_nonneg_left (by positivity))
  linarith

/-- $\varepsilon$-weighted right endpoint trace bound for `0 < eps ≤ 1`:
`√eps * u_j(x_{j+1}^-)^2 ≤ (1 / w_j + 2) * (eps * ‖u'_j‖_{L^2}^2 + ‖u_j‖_{L^2}^2)`. -/
theorem sqrt_eps_mul_rightTrace_sq_le {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (u : BrokenH2 x) (j : Fin M)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1) :
    Real.sqrt eps * rightTrace hx u j ^ 2 ≤
      (1 / cellWidth x j + 2) *
        (eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 +
          ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) := by
  have hlt := hx.apply_castSucc_lt_succ j
  have hsr_sq : Real.sqrt eps ^ 2 = eps := Real.sq_sqrt heps0.le
  have hftc_right := cellRep_sq_sub_leftTrace_sq hx u j (Set.right_mem_Icc.2 hlt.le)
  rw [cellRep_right] at hftc_right
  have habs : rightTrace hx u j ^ 2 - leftTrace hx u j ^ 2 ≤
      ∫ s in (x j.castSucc)..(x j.succ), |2 * cellRep hx u j s * cellDerivRep hx u j s| := by
    rw [hftc_right]
    exact (le_abs_self _).trans (intervalIntegral.abs_integral_le_integral_abs hlt.le)
  have hj1 : IntervalIntegrable (fun s ↦ cellRep hx u j s ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    ((continuous_cellRep hx u j).pow 2).intervalIntegrable (μ := volume) _ _
  have hj2 : IntervalIntegrable (fun s ↦ eps * cellDerivRep hx u j s ^ 2)
      volume (x j.castSucc) (x j.succ) :=
    (((continuous_cellDerivRep hx u j).pow 2).const_mul eps).intervalIntegrable (μ := volume) _ _
  have hmul_sr : Real.sqrt eps * (rightTrace hx u j ^ 2 - leftTrace hx u j ^ 2) ≤
      ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 +
        eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
    rw [← cellRep_sq_eq_value_sq hx u j, ← cellDerivRep_sq_eq_gradient_sq hx u j,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hj1 hj2]
    refine (mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg eps)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlt.le
      ((((continuous_const.mul (continuous_cellRep hx u j)).mul
        (continuous_cellDerivRep hx u j)).abs.const_mul (Real.sqrt eps)).intervalIntegrable
          (μ := volume) _ _)
      (hj1.add hj2) fun s _ ↦ ?_
    have habs_prod : |2 * cellRep hx u j s * cellDerivRep hx u j s| =
        2 * |cellRep hx u j s| * |cellDerivRep hx u j s| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [habs_prod]
    have hy := sq_nonneg (|cellRep hx u j s| - Real.sqrt eps * |cellDerivRep hx u j s|)
    have hsq1 : |cellRep hx u j s| ^ 2 = cellRep hx u j s ^ 2 := sq_abs _
    have hsq2 : (Real.sqrt eps * |cellDerivRep hx u j s|) ^ 2 =
        eps * cellDerivRep hx u j s ^ 2 := by rw [mul_pow, hsr_sq, sq_abs]
    nlinarith
  have hleft := sqrt_eps_mul_leftTrace_sq_le hx u j heps0 heps1
  have hv_nn : 0 ≤ ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := sq_nonneg _
  have hg_nn : 0 ≤ ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := sq_nonneg _
  linarith

private lemma leftTrace_telescope_eq {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x)
    (k : ℕ) (hk : k < M) :
    leftTrace hx u ⟨k, hk⟩ = leftBdyTrace hx hM u +
      ∑ m ∈ Finset.range k,
        (if hm : m < M - 1 then
          interiorJump hx u ⟨m, hm⟩ + (rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩)
        else 0) := by
  induction k with
  | zero => simp [leftBdyTrace_def]
  | succ m ih =>
    have hm1 : m < M - 1 := by omega
    have hite :
        (if hm : m < M - 1 then
          interiorJump hx u ⟨m, hm⟩ +
            (rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩)
        else 0) =
        interiorJump hx u ⟨m, hm1⟩ +
          (rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩) := by
      split_ifs
      rfl
    rw [Finset.sum_range_succ, hite, ← add_assoc, ← ih (by omega)]
    have hjmp : interiorJump hx u ⟨m, hm1⟩ =
        leftTrace hx u ⟨m + 1, hk⟩ - rightTrace hx u ⟨m, by omega⟩ := rfl
    linarith

/-- **Global Broken Poincaré Inequality on `BrokenH2 x`**:
`brokenL2NormSq u ≤ 6(b - a) u(a^+)^2 + 6M(b - a) ∑_i [u]|_{x_{i+1}}^2 + 8(b - a)^2 |u|_{1,*}^2`.
-/
theorem brokenL2NormSq_le_poincare {M : ℕ} {a b : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M) (u : BrokenH2 x) :
    brokenL2NormSq u ≤
      6 * (b - a) * leftBdyTrace hx hM u ^ 2 +
        6 * (M : ℝ) * (b - a) * ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 +
        8 * (b - a) ^ 2 * brokenH1SemiNormSq u := by
  have hba : 0 < b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.sum_pos (fun j _ ↦ cellWidth_pos hx j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hcell_diff : ∀ m : Fin M,
      (rightTrace hx u m - leftTrace hx u m) ^ 2 ≤
        cellWidth x m * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u m))‖ ^ 2 := fun m ↦ by
    have hftc := integral_cell_gradient_eq_sub hx u m
    have hae : (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u m)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioc (x m.castSucc) (x m.succ))] cellDerivRep hx u m := by
      have hrestrict : volume.restrict (Set.Ioc (x m.castSucc) (x m.succ)) =
          volume.restrict (cellInterval x m : Set ℝ) := by
        rw [coe_cellInterval, restrict_Ioo_eq_restrict_Ioc]
      rw [hrestrict]
      exact cellDerivRep_ae_eq_gradient hx u m
    have hint_eq : ∫ t in (x m.castSucc)..(x m.succ),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u m)) t =
        ∫ t in (x m.castSucc)..(x m.succ), cellDerivRep hx u m t := by
      have hle := (hx.apply_castSucc_lt_succ m).le
      rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
      exact integral_congr_ae hae
    rw [hint_eq] at hftc
    rw [← hftc, ← sq_abs]
    have habs : |∫ t in (x m.castSucc)..(x m.succ), cellDerivRep hx u m t| ≤
        ∫ t in (x m.castSucc)..(x m.succ), |cellDerivRep hx u m t| :=
      intervalIntegral.abs_integral_le_integral_abs (hx.apply_castSucc_lt_succ m).le
    refine (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans ?_
    rw [cellWidth_def, ← cellDerivRep_sq_eq_gradient_sq hx u m]
    exact sq_integral_abs_le (hx.apply_castSucc_lt_succ m).le (continuous_cellDerivRep hx u m)
  have hleft_bd : ∀ j : Fin M,
      leftTrace hx u j ^ 2 ≤
        3 * leftBdyTrace hx hM u ^ 2 +
          3 * (M : ℝ) * ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 +
          3 * (b - a) * brokenH1SemiNormSq u := fun j ↦ by
    have hjM : j.val < M := j.isLt
    have htel := leftTrace_telescope_eq hx hM u j.val hjM
    have hsplit_sum : ∑ m ∈ Finset.range j.val,
        (if hm : m < M - 1 then
          interiorJump hx u ⟨m, hm⟩ + (rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩)
        else 0) =
        (∑ m ∈ Finset.range j.val, if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0) +
        (∑ m ∈ Finset.range j.val,
          if hm : m < M - 1 then rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit_sum] at htel
    set S₁ : ℝ := ∑ m ∈ Finset.range j.val,
      if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0
    set S₂ : ℝ := ∑ m ∈ Finset.range j.val,
      if hm : m < M - 1 then
        rightTrace hx u ⟨m, by omega⟩ - leftTrace hx u ⟨m, by omega⟩
      else 0
    have h3 : (leftBdyTrace hx hM u + (S₁ + S₂)) ^ 2 ≤
        3 * leftBdyTrace hx hM u ^ 2 + 3 * S₁ ^ 2 + 3 * S₂ ^ 2 := by
      nlinarith [sq_nonneg (leftBdyTrace hx hM u - S₁), sq_nonneg (leftBdyTrace hx hM u - S₂),
        sq_nonneg (S₁ - S₂)]
    have hS₁ : S₁ ^ 2 ≤ (M : ℝ) * ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range j.val)
        (fun _ ↦ (1 : ℝ))
        (fun m ↦ if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one] at hcs
      have hsub : ∑ m ∈ Finset.range j.val,
          (if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0) ^ 2 ≤
          ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 := by
        have hle_card : j.val ≤ M - 1 := by omega
        calc ∑ m ∈ Finset.range j.val,
              (if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0) ^ 2
            ≤ ∑ m ∈ Finset.range (M - 1),
                (if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ else 0) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_card)
                fun _ _ _ ↦ sq_nonneg _
          _ = ∑ m ∈ Finset.range (M - 1),
                if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hmm : m < M - 1 := Finset.mem_range.mp hm
              simp [hmm]
          _ = ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 := by
              symm
              calc ∑ i : Fin (M - 1), interiorJump hx u i ^ 2
                  = ∑ i : Fin (M - 1),
                      if hm : i.val < M - 1 then interiorJump hx u ⟨i.val, hm⟩ ^ 2 else 0 :=
                    Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
                _ = ∑ m ∈ Finset.range (M - 1),
                      if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ ^ 2 else 0 :=
                    Fin.sum_univ_eq_sum_range
                      (fun m ↦ if hm : m < M - 1 then interiorJump hx u ⟨m, hm⟩ ^ 2 else 0) (M - 1)
      have hj_le : (j.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast j.isLt.le
      have hsum_nn : 0 ≤ ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (interiorJump hx u i)
      nlinarith
    have hS₂ : S₂ ^ 2 ≤ (b - a) * brokenH1SemiNormSq u := by
      let δ : Fin M → ℝ := fun m ↦ if m.val < j.val then rightTrace hx u m - leftTrace hx u m else 0
      have heq2 : S₂ = ∑ m : Fin M, δ m := by
        symm
        calc ∑ m : Fin M, δ m
            = ∑ m : Fin M, if hk : m.val < M then δ ⟨m.val, hk⟩ else 0 :=
              Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]
          _ = ∑ k ∈ Finset.range M, if hk : k < M then δ ⟨k, hk⟩ else 0 :=
              Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < M then δ ⟨k, hk⟩ else 0) M
          _ = S₂ := by
              have hsub_r : Finset.range j.val ⊆ Finset.range M := Finset.range_mono j.isLt.le
              rw [← Finset.sum_subset hsub_r]
              · refine Finset.sum_congr rfl fun m hm ↦ ?_
                have hmj : m < j.val := Finset.mem_range.mp hm
                have hm1 : m < M - 1 := by omega
                dsimp only [δ]
                split_ifs with h1
                · rfl
                · exfalso; exact h1 (by omega)
              · intro m hm hnot
                have hnotj : ¬ m < j.val := fun h ↦ hnot (Finset.mem_range.mpr h)
                dsimp only [δ]
                split_ifs
                · rfl
                · rfl
      have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun m : Fin M ↦ Real.sqrt (cellWidth x m))
        (fun m : Fin M ↦ δ m / Real.sqrt (cellWidth x m))
      have hprod : ∑ m : Fin M, Real.sqrt (cellWidth x m) * (δ m / Real.sqrt (cellWidth x m)) =
          S₂ := by
        rw [heq2]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsr : Real.sqrt (cellWidth x m) ≠ 0 :=
          (Real.sqrt_pos.mpr (cellWidth_pos hx m)).ne'
        field_simp [hsr]
      have hsum_w : ∑ m : Fin M, Real.sqrt (cellWidth x m) ^ 2 = b - a := by
        simp_rw [fun m ↦ Real.sq_sqrt (cellWidth_pos hx m).le]
        exact sum_cellWidth_eq hx
      have hsum_d : ∑ m : Fin M, (δ m / Real.sqrt (cellWidth x m)) ^ 2 ≤ brokenH1SemiNormSq u := by
        rw [brokenH1SemiNormSq_def]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [div_pow, Real.sq_sqrt (cellWidth_pos hx m).le]
        dsimp only [δ]
        split_ifs with hmj
        · rw [div_le_iff₀ (cellWidth_pos hx m), mul_comm]
          exact hcell_diff m
        · simp
      rw [hprod, hsum_w] at hcs2
      nlinarith
    rw [htel]
    nlinarith
  rw [brokenL2NormSq_def]
  calc ∑ j : Fin M, ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2
      ≤ ∑ j : Fin M, (2 * cellWidth x j * leftTrace hx u j ^ 2 +
          2 * cellWidth x j ^ 2 * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ integral_cellRep_sq_le_leftTrace hx u j
    _ = ∑ j : Fin M, 2 * cellWidth x j * leftTrace hx u j ^ 2 +
          ∑ j : Fin M, 2 * cellWidth x j ^ 2 *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 :=
        Finset.sum_add_distrib
    _ ≤ ∑ j : Fin M, 2 * cellWidth x j *
          (3 * leftBdyTrace hx hM u ^ 2 +
            3 * (M : ℝ) * ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 +
            3 * (b - a) * brokenH1SemiNormSq u) +
          ∑ j : Fin M, 2 * (b - a) ^ 2 *
            ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 := by
        refine add_le_add
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hleft_bd j) (by linarith [cellWidth_pos hx j]))
          (Finset.sum_le_sum fun j _ ↦ ?_)
        have hw_le : cellWidth x j ≤ b - a := by
          rw [← sum_cellWidth_eq hx]
          exact Finset.single_le_sum (fun k _ ↦ (cellWidth_pos hx k).le) (Finset.mem_univ j)
        have hw2 : cellWidth x j ^ 2 ≤ (b - a) ^ 2 :=
          pow_le_pow_left₀ (cellWidth_pos hx j).le hw_le 2
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 6 * (b - a) * leftBdyTrace hx hM u ^ 2 +
          6 * (M : ℝ) * (b - a) * ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 +
          8 * (b - a) ^ 2 * brokenH1SemiNormSq u := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_cellWidth_eq hx,
          ← brokenH1SemiNormSq_def]
        ring

end CellTraceAndPoincare

end Papers.arxiv_2409_10284

end
