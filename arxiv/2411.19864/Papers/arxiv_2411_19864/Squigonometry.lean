module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "An Elementary Proof of a Remarkable Relation Between the Squircle and
   Lemniscate", arXiv:2411.19864 (v1), https://arxiv.org/abs/2411.19864, DOI:
   https://doi.org/10.1080/0025570X.2026.2649689. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19864.Defs
public import Papers.arxiv_2411_19864.PolarAndMain
public import Papers.arxiv_2411_19864.SiegelAlternate
public import Papers.arxiv_2411_19864.LemniscateTrig

/-!
# Squircle Trigonometric Functions (`cos4`, `sin4`, `tan4`), `slh`, and Analytic Identities

This module formalizes the squigonometric functions `cos4`, `sin4`, `tan4`, the hyperbolic
lemniscate sine `slh`, Keplerian motion on the squircle (`Remark \ref{lemni_squircle_physics}`),
the main analytic relation `cl (√2 t) = (cos₄² t - sin₄² t) / (cos₄² t + sin₄² t)`
(`Theorem \ref{squig_relation}`, Equation `(9)`), and the hyperbolic lemniscate sine identities
`tan₄ t = slh t = ((1 + cl²(t / √2)) sl(t / √2)) / (√2 cl(t / √2))` (`\label{hyperbolic_eqn}`,
Equations `(11)` and `(12)`) from Section 3 of Z. Fiedorowicz and M. V. Ramalingam, *An Elementary
Proof of a Remarkable Relation Between the Squircle and Lemniscate* (`arXiv:2411.19864v1`).

## Main definitions and results

* `Papers.arxiv_2411_19864.squircleAngle`: the Keplerian polar angle `α(t)` solving
  `2 a(α) = t` on `ℝ`.
* `Papers.arxiv_2411_19864.cos4`, `Papers.arxiv_2411_19864.sin4`,
  `Papers.arxiv_2411_19864.tan4`: the `4`-trigonometric (squigonometric) functions.
* `Papers.arxiv_2411_19864.arcslh`, `Papers.arxiv_2411_19864.slh`: the inverse and direct
  hyperbolic lemniscate sine functions.
* `Papers.arxiv_2411_19864.keplerian_areal_velocity`: Keplerian areal velocity `1 / 2` along
  `(cos4 t, sin4 t)` (`Remark \ref{lemni_squircle_physics}`).
* `Papers.arxiv_2411_19864.squig_relation`: `Theorem \ref{squig_relation}`, proving
  `cl (√2 t) = (cos4 t ^ 2 - sin4 t ^ 2) / (cos4 t ^ 2 + sin4 t ^ 2)` for all `t : ℝ`.
* `Papers.arxiv_2411_19864.tan4_eq_slh`, `Papers.arxiv_2411_19864.slh_eq_cl_sl`,
  `Papers.arxiv_2411_19864.tan4_eq_cl_sl`: Equations `(11)` and `(12)`.

## Source correspondence

* `lemni_squircle_v7.tex`, Section 1 Equation `(4)`, Section 2
  `Remark \ref{lemni_squircle_physics}`, and Section 3 `Theorem \ref{squig_relation}` and
  Equations `(\ref{hyperbolic_eqn})`–`(12)`.
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2411_19864

/-! ### Keplerian polar angle `squircleAngle` and squigonometric functions `cos4`, `sin4`, `tan4` -/

/-- Twice the squircular sector area `α ↦ 2 a(α) = √2 ∫₀^α (1 + cos²(2θ))⁻¹/² dθ`. -/
noncomputable def squircleAreaTwice (α : ℝ) : ℝ :=
  2 * squircleSectorArea α

theorem squircleAreaTwice_def (α : ℝ) :
    squircleAreaTwice α = 2 * squircleSectorArea α := rfl

@[simp]
theorem squircleAreaTwice_zero : squircleAreaTwice 0 = 0 := by
  simp [squircleAreaTwice_def]

/-- Derivative `d/dα (2 a(α)) = squirclePolarRadiusSq α = √2 / √(1 + cos²(2α))`. -/
theorem hasDerivAt_squircleAreaTwice (α : ℝ) :
    HasDerivAt squircleAreaTwice (squirclePolarRadiusSq α) α := by
  have hcont : Continuous (fun θ : ℝ ↦ 1 / √(1 + Real.cos (2 * θ) ^ 2)) := by
    refine Continuous.div continuous_const ?_ fun θ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact Continuous.sqrt (continuous_const.add
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
  have hftc : HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..x, 1 / √(1 + Real.cos (2 * θ) ^ 2))
      (1 / √(1 + Real.cos (2 * α) ^ 2)) α :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 α)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  rw [funext squircleAreaTwice_def, funext squircleSectorArea_def]
  convert (hftc.const_mul (1 / √2)).const_mul 2 using 1
  rw [squirclePolarRadiusSq_def]
  have h2_ne : (√2 : ℝ) ≠ 0 := by positivity
  have hsq_ne : √(1 + Real.cos (2 * α) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp
  rw [Real.sq_sqrt zero_le_two]

theorem strictMono_squircleAreaTwice : StrictMono squircleAreaTwice :=
  strictMono_of_deriv_pos fun α ↦ by
    rw [(hasDerivAt_squircleAreaTwice α).deriv]
    exact squirclePolarRadiusSq_pos α

theorem continuous_squircleAreaTwice : Continuous squircleAreaTwice :=
  continuous_iff_continuousAt.mpr fun α ↦ (hasDerivAt_squircleAreaTwice α).continuousAt

theorem squircleAreaTwice_pi_div_four :
    squircleAreaTwice (π / 4) = TauCeti.Real.lemniscateConstant * √2 / 4 := by
  rw [squircleAreaTwice_def]
  linarith [squircle_area_eq]

/-- Oddness `squircleAreaTwice (-α) = -squircleAreaTwice α`. -/
theorem squircleAreaTwice_neg (α : ℝ) :
    squircleAreaTwice (-α) = -squircleAreaTwice α := by
  have h_deriv : ∀ x : ℝ,
      HasDerivAt (fun t ↦ squircleAreaTwice (-t) + squircleAreaTwice t) 0 x := by
    intro x
    have h1 := (hasDerivAt_squircleAreaTwice (-x)).comp x (hasDerivAt_neg x)
    have h2 := hasDerivAt_squircleAreaTwice x
    have hfun : (fun t ↦ squircleAreaTwice (-t) + squircleAreaTwice t) =
        squircleAreaTwice ∘ Neg.neg + squircleAreaTwice := rfl
    rw [hfun]
    convert h1.add h2 using 1
    rw [squirclePolarRadiusSq_def, squirclePolarRadiusSq_def,
      show 2 * -x = -(2 * x) by ring, Real.cos_neg]
    ring
  have hconst : ∀ x : ℝ, squircleAreaTwice (-x) + squircleAreaTwice x = 0 := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ squircleAreaTwice (-t) + squircleAreaTwice t) (fun _ ↦ 0) hx
        (continuous_iff_continuousAt.mpr fun t ↦ (h_deriv t).continuousAt).continuousOn
        (fun t _ ↦ h_deriv t)
      have hne : 0 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
      rw [eq_comm, div_eq_iff hne, zero_mul] at hslope
      simp at hslope
      linarith
    · simp
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ squircleAreaTwice (-t) + squircleAreaTwice t) (fun _ ↦ 0) hx
        (continuous_iff_continuousAt.mpr fun t ↦ (h_deriv t).continuousAt).continuousOn
        (fun t _ ↦ h_deriv t)
      have hne : x - 0 ≠ 0 := sub_ne_zero.mpr hx.ne'
      rw [eq_comm, div_eq_iff hne, zero_mul] at hslope
      simp at hslope
      linarith
  linarith [hconst α]

/-- Quarter-turn translation `squircleAreaTwice (α + π / 2) = squircleAreaTwice α + ϖ √2 / 2`. -/
theorem squircleAreaTwice_add_pi_div_two (α : ℝ) :
    squircleAreaTwice (α + π / 2) =
      squircleAreaTwice α + TauCeti.Real.lemniscateConstant * √2 / 2 := by
  have h_deriv : ∀ x : ℝ, HasDerivAt
      (fun t ↦ squircleAreaTwice (t + π / 2) - squircleAreaTwice t) 0 x := by
    intro x
    have h1 := (hasDerivAt_squircleAreaTwice (x + π / 2)).comp x
      ((hasDerivAt_id' x).add_const (π / 2))
    have h2 := hasDerivAt_squircleAreaTwice x
    have hfun : (fun t ↦ squircleAreaTwice (t + π / 2) - squircleAreaTwice t) =
        (squircleAreaTwice ∘ fun y ↦ y + π / 2) - squircleAreaTwice := rfl
    rw [hfun]
    convert h1.sub h2 using 1
    rw [squirclePolarRadiusSq_def, squirclePolarRadiusSq_def,
      show 2 * (x + π / 2) = 2 * x + π by ring, Real.cos_add_pi, neg_sq]
    ring
  have h_at_neg : squircleAreaTwice (-(π / 4) + π / 2) - squircleAreaTwice (-(π / 4)) =
      TauCeti.Real.lemniscateConstant * √2 / 2 := by
    rw [show -(π / 4) + π / 2 = π / 4 by ring, squircleAreaTwice_neg,
      squircleAreaTwice_pi_div_four]
    ring
  have hconst : ∀ x : ℝ,
      squircleAreaTwice (x + π / 2) - squircleAreaTwice x =
        squircleAreaTwice (-(π / 4) + π / 2) - squircleAreaTwice (-(π / 4)) := by
    intro x
    rcases lt_trichotomy x (-(π / 4)) with hx | rfl | hx
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ squircleAreaTwice (t + π / 2) - squircleAreaTwice t) (fun _ ↦ 0) hx
        (continuous_iff_continuousAt.mpr fun t ↦ (h_deriv t).continuousAt).continuousOn
        (fun t _ ↦ h_deriv t)
      have hne : -(π / 4) - x ≠ 0 := sub_ne_zero.mpr hx.ne'
      rw [eq_comm, div_eq_iff hne, zero_mul] at hslope
      linarith
    · rfl
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ squircleAreaTwice (t + π / 2) - squircleAreaTwice t) (fun _ ↦ 0) hx
        (continuous_iff_continuousAt.mpr fun t ↦ (h_deriv t).continuousAt).continuousOn
        (fun t _ ↦ h_deriv t)
      have hne : x - -(π / 4) ≠ 0 := sub_ne_zero.mpr hx.ne'
      rw [eq_comm, div_eq_iff hne, zero_mul] at hslope
      linarith
  linarith [hconst α, h_at_neg]

theorem squircleAreaTwice_pi_div_two :
    squircleAreaTwice (π / 2) = TauCeti.Real.lemniscateConstant * √2 / 2 := by
  have h := squircleAreaTwice_add_pi_div_two 0
  simpa using h

theorem surjective_squircleAreaTwice : Function.Surjective squircleAreaTwice := by
  have hge : ∀ α : ℝ, 0 ≤ α → α ≤ squircleAreaTwice α := by
    intro α hα
    rcases eq_or_lt_of_le hα with rfl | hpos
    · simp
    · obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope squircleAreaTwice
        squirclePolarRadiusSq hpos continuous_squircleAreaTwice.continuousOn
        fun x _ ↦ hasDerivAt_squircleAreaTwice x
      have h1 : 1 ≤ squirclePolarRadiusSq c := by
        rw [squirclePolarRadiusSq_def, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)), one_mul]
        refine Real.sqrt_le_sqrt ?_
        have hcos1 : Real.cos (2 * c) ^ 2 ≤ 1 := by
          have := Real.cos_le_one (2 * c)
          have := Real.neg_one_le_cos (2 * c)
          nlinarith
        linarith
      rw [squircleAreaTwice_zero, sub_zero, sub_zero, eq_comm, div_eq_iff hpos.ne'] at hslope
      nlinarith
  have htop : Tendsto squircleAreaTwice atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop 0 |>.mono fun x hx ↦ hge x hx) tendsto_id
  have hbot : Tendsto squircleAreaTwice atBot atBot := by
    have heq : squircleAreaTwice = fun x ↦ -squircleAreaTwice (-x) := by
      ext x
      rw [squircleAreaTwice_neg, neg_neg]
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp (htop.comp tendsto_neg_atBot_atTop)
  exact continuous_squircleAreaTwice.surjective htop hbot

/-- The Keplerian polar angle `squircleAngle t : ℝ` solving `2 a(α) = t`. -/
noncomputable def squircleAngle (t : ℝ) : ℝ :=
  Function.invFun squircleAreaTwice t

theorem squircleAreaTwice_squircleAngle (t : ℝ) :
    squircleAreaTwice (squircleAngle t) = t :=
  Function.rightInverse_invFun surjective_squircleAreaTwice t

theorem squircleAngle_squircleAreaTwice (α : ℝ) :
    squircleAngle (squircleAreaTwice α) = α :=
  Function.leftInverse_invFun strictMono_squircleAreaTwice.injective α

@[simp]
theorem squircleAngle_zero : squircleAngle 0 = 0 := by
  conv_lhs => rw [← squircleAreaTwice_zero]
  exact squircleAngle_squircleAreaTwice 0

theorem squircleAngle_quarter_period :
    squircleAngle (TauCeti.Real.lemniscateConstant * √2 / 4) = π / 4 := by
  rw [← squircleAreaTwice_pi_div_four, squircleAngle_squircleAreaTwice]

theorem squircleAngle_half_period :
    squircleAngle (TauCeti.Real.lemniscateConstant * √2 / 2) = π / 2 := by
  rw [← squircleAreaTwice_pi_div_two, squircleAngle_squircleAreaTwice]

theorem squircleAngle_neg (t : ℝ) : squircleAngle (-t) = -squircleAngle t := by
  apply strictMono_squircleAreaTwice.injective
  rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_neg, squircleAreaTwice_squircleAngle]

theorem squircleAngle_add_half_period (t : ℝ) :
    squircleAngle (t + TauCeti.Real.lemniscateConstant * √2 / 2) = squircleAngle t + π / 2 := by
  apply strictMono_squircleAreaTwice.injective
  rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_add_pi_div_two,
    squircleAreaTwice_squircleAngle]

theorem squircleAngle_add_period (t : ℝ) :
    squircleAngle (t + TauCeti.Real.lemniscateConstant * √2) = squircleAngle t + π := by
  rw [show t + TauCeti.Real.lemniscateConstant * √2 =
    (t + TauCeti.Real.lemniscateConstant * √2 / 2) +
      TauCeti.Real.lemniscateConstant * √2 / 2 by ring,
    squircleAngle_add_half_period, squircleAngle_add_half_period]
  ring

/-- The `4`-cosine (squircle cosine) function `cos₄(t)` (`Section 1` & `Section 3`). -/
noncomputable def cos4 (t : ℝ) : ℝ :=
  squirclePolarParam (squircleAngle t) 0

/-- The `4`-sine (squircle sine) function `sin₄(t)` (`Section 1` & `Section 3`). -/
noncomputable def sin4 (t : ℝ) : ℝ :=
  squirclePolarParam (squircleAngle t) 1

/-- The `4`-tangent (squircle tangent) function `tan₄(t) = sin₄(t) / cos₄(t)` (`Section 3`). -/
noncomputable def tan4 (t : ℝ) : ℝ :=
  sin4 t / cos4 t

theorem cos4_def (t : ℝ) :
    cos4 t = √(squirclePolarRadiusSq (squircleAngle t)) * Real.cos (squircleAngle t) := rfl

theorem sin4_def (t : ℝ) :
    sin4 t = √(squirclePolarRadiusSq (squircleAngle t)) * Real.sin (squircleAngle t) := rfl

theorem tan4_def (t : ℝ) : tan4 t = sin4 t / cos4 t := rfl

/-- Squircle identity `cos₄⁴(t) + sin₄⁴(t) = 1` for all `t : ℝ`. -/
theorem cos4_pow_four_add_sin4_pow_four (t : ℝ) :
    cos4 t ^ 4 + sin4 t ^ 4 = 1 := by
  set α := squircleAngle t
  rw [cos4_def, sin4_def, mul_pow, mul_pow, ← mul_add]
  have hr_pos : 0 < squirclePolarRadiusSq α := squirclePolarRadiusSq_pos α
  have hr_sq : √(squirclePolarRadiusSq α) ^ 4 = squirclePolarRadiusSq α ^ 2 := by
    calc
      √(squirclePolarRadiusSq α) ^ 4 = (√(squirclePolarRadiusSq α) ^ 2) ^ 2 := by ring
      _ = squirclePolarRadiusSq α ^ 2 := by rw [Real.sq_sqrt hr_pos.le]
  have hsum4 : Real.cos α ^ 4 + Real.sin α ^ 4 = (1 + Real.cos (2 * α) ^ 2) / 2 := by
    have hc2 : Real.cos α ^ 2 = (1 + Real.cos (2 * α)) / 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq α]
    have hs2 : Real.sin α ^ 2 = (1 - Real.cos (2 * α)) / 2 := by
      rw [Real.cos_two_mul]
      linarith [Real.cos_sq_add_sin_sq α]
    calc
      Real.cos α ^ 4 + Real.sin α ^ 4 = (Real.cos α ^ 2) ^ 2 + (Real.sin α ^ 2) ^ 2 := by ring
      _ = ((1 + Real.cos (2 * α)) / 2) ^ 2 + ((1 - Real.cos (2 * α)) / 2) ^ 2 := by
            rw [hc2, hs2]
      _ = (1 + Real.cos (2 * α) ^ 2) / 2 := by ring
  rw [hr_sq, hsum4, squirclePolarRadiusSq_def, div_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (by positivity)]
  have hden : 1 + Real.cos (2 * α) ^ 2 ≠ 0 := by positivity
  field_simp

@[simp]
theorem cos4_zero : cos4 0 = 1 := by
  simp [cos4_def, squirclePolarRadiusSq_def]
  norm_num

@[simp]
theorem sin4_zero : sin4 0 = 0 := by
  simp [sin4_def]

theorem cos4_even (t : ℝ) : cos4 (-t) = cos4 t := by
  simp [cos4_def, squircleAngle_neg, squirclePolarRadiusSq_def, show 2 * -squircleAngle t =
    -(2 * squircleAngle t) by ring]

theorem sin4_odd (t : ℝ) : sin4 (-t) = -sin4 t := by
  simp [sin4_def, squircleAngle_neg, squirclePolarRadiusSq_def, show 2 * -squircleAngle t =
    -(2 * squircleAngle t) by ring]

/-- Kepler's second law (`Remark \ref{lemni_squircle_physics}`): the radial sector area
`a(squircleAngle t) = t / 2` is swept out at constant rate `1 / 2`. -/
theorem keplerian_areal_velocity (t : ℝ) :
    HasDerivAt (fun s ↦ squircleSectorArea (squircleAngle s)) (1 / 2) t := by
  have heq : (fun s ↦ squircleSectorArea (squircleAngle s)) = fun s ↦ s / 2 := by
    ext s
    have h := squircleAreaTwice_squircleAngle s
    rw [squircleAreaTwice_def] at h
    linarith
  rw [heq]
  simpa using (hasDerivAt_id' t).div_const 2

/-! ### Main analytic relation (`Theorem \ref{squig_relation}`, Eq. 9) -/

/-- `Theorem \ref{squig_relation}` (Equation 9): for every real number `t`,
`cl (√2 t) = (cos₄²(t) - sin₄²(t)) / (cos₄²(t) + sin₄²(t))`. -/
theorem squig_relation (t : ℝ) :
    cl (√2 * t) = (cos4 t ^ 2 - sin4 t ^ 2) / (cos4 t ^ 2 + sin4 t ^ 2) := by
  have h_rhs : ∀ s : ℝ,
      (cos4 s ^ 2 - sin4 s ^ 2) / (cos4 s ^ 2 + sin4 s ^ 2) =
        Real.cos (2 * squircleAngle s) := by
    intro s
    set α := squircleAngle s
    have hr_pos : 0 < squirclePolarRadiusSq α := squirclePolarRadiusSq_pos α
    have hr_ne : √(squirclePolarRadiusSq α) ^ 2 ≠ 0 := by
      rw [Real.sq_sqrt hr_pos.le]
      exact hr_pos.ne'
    rw [cos4_def, sin4_def, mul_pow, mul_pow, ← mul_sub, ← mul_add,
      mul_div_mul_left _ _ hr_ne, Real.cos_sq_add_sin_sq, div_one, Real.cos_two_mul]
    linarith [Real.cos_sq_add_sin_sq α]
  rw [h_rhs]
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := TauCeti.Real.lemniscateConstant_pos
  have hP : 0 < ϖ * √2 := by positivity
  have h_first_octant : ∀ s ∈ Icc (0 : ℝ) (ϖ * √2 / 4),
      cl (√2 * s) = Real.cos (2 * squircleAngle s) := by
    intro s hs
    set α := squircleAngle s
    have hα0 : 0 ≤ α := by
      rw [← squircleAngle_zero]
      exact strictMono_squircleAreaTwice.le_iff_le.mp
        (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.1)
    have hα1 : α ≤ π / 4 := by
      rw [← squircleAngle_quarter_period]
      exact strictMono_squircleAreaTwice.le_iff_le.mp
        (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.2)
    have harea : 2 * squircleSectorArea α = s := squircleAreaTwice_squircleAngle s
    have hmain := main_result_polar hα0 hα1
    rw [harea] at hmain
    have hβ_mem := correspondingLemniscateAngle_mem_Icc hα0 hα1
    have hcos_nn : 0 ≤ Real.cos (2 * α) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hacl_eq : acl (Real.cos (2 * α)) = √2 * s := by
      rw [acl_def,
        ← setIntegral_Ioo_lemniscate_radial_eq_intervalIntegral (Real.cos_le_one (2 * α)),
        ← Real.sqrt_sq hcos_nn, ← cos_two_mul_correspondingLemniscateAngle α,
        ← lemniscateArcLengthFromP_eq_radial hβ_mem.1 hβ_mem.2]
      linarith
    have hsqrt_s0 : 0 ≤ √2 * s := mul_nonneg (Real.sqrt_nonneg 2) hs.1
    have hsqrt_s1 : √2 * s ≤ ϖ / 2 := by
      calc
        √2 * s ≤ √2 * (ϖ * √2 / 4) := by nlinarith [hs.2]
        _ = ϖ * (√2 ^ 2) / 4 := by ring
        _ = ϖ / 2 := by rw [Real.sq_sqrt zero_le_two]; ring
    rw [cl_eq_clBase hsqrt_s0 hsqrt_s1, ← hacl_eq,
      clBase_acl hcos_nn (Real.cos_le_one _)]
  have h_first_quad : ∀ s ∈ Icc (0 : ℝ) (ϖ * √2 / 2),
      cl (√2 * s) = Real.cos (2 * squircleAngle s) := by
    intro s hs
    by_cases hs_oct : s ≤ ϖ * √2 / 4
    · exact h_first_octant s ⟨hs.1, hs_oct⟩
    · set s' := ϖ * √2 / 2 - s
      have hs' : s' ∈ Icc (0 : ℝ) (ϖ * √2 / 4) := by
        dsimp [s']
        exact ⟨by linarith [hs.2], by linarith [not_le.mp hs_oct]⟩
      have hα_compl : squircleAngle s = π / 2 - squircleAngle s' := by
        have h := squircleAngle_add_half_period (-s')
        have h1 : -s' + ϖ * √2 / 2 = s := by dsimp [s']; ring
        rw [h1, squircleAngle_neg] at h
        linarith
      have hcl_compl : cl (√2 * s) = -cl (√2 * s') := by
        have h1 : √2 * s = ϖ - √2 * s' := by
          dsimp [s']
          calc
            √2 * s = ϖ * (√2 ^ 2) / 2 - √2 * (ϖ * √2 / 2 - s) := by ring
            _ = ϖ - √2 * (ϖ * √2 / 2 - s) := by rw [Real.sq_sqrt zero_le_two]; ring
        rw [h1, ← cl_even, show -(ϖ - √2 * s') = √2 * s' + ϖ - 2 * ϖ by ring]
        have hper := cl_periodic (√2 * s' + ϖ - 2 * ϖ)
        have h2 : √2 * s' + ϖ - 2 * ϖ + 2 * ϖ = √2 * s' + ϖ := by ring
        rw [h2, cl_half_period] at hper
        linarith
      rw [hcl_compl, h_first_octant s' hs', hα_compl,
        show 2 * (π / 2 - squircleAngle s') = π - 2 * squircleAngle s' by ring,
        Real.cos_pi_sub]
  have h_fund : ∀ s ∈ Icc (-(ϖ * √2 / 2)) (ϖ * √2 / 2),
      cl (√2 * s) = Real.cos (2 * squircleAngle s) := by
    intro s hs
    by_cases hs0 : 0 ≤ s
    · exact h_first_quad s ⟨hs0, hs.2⟩
    · have h1 := h_first_quad (-s) ⟨by linarith, by linarith [hs.1]⟩
      rw [show √2 * -s = -(√2 * s) by ring, cl_even, squircleAngle_neg,
        show 2 * -squircleAngle s = -(2 * squircleAngle s) by ring, Real.cos_neg] at h1
      exact h1
  set P := ϖ * √2
  set Q := P / 2
  set k : ℤ := ⌊(t + Q) / P⌋
  set s : ℝ := t - P * ↑k
  have hk_def : (k : ℝ) = ↑⌊(t + Q) / P⌋ := rfl
  have hQ : 2 * Q = P := by dsimp [Q]; ring
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hs_mem : s ∈ Icc (-Q) Q := by
    refine ⟨?_, ?_⟩
    · have := Int.floor_le ((t + Q) / P)
      have hmul := mul_le_mul_of_nonneg_left this hP.le
      rw [mul_div_cancel₀ _ hP.ne'] at hmul
      dsimp [s]
      rw [hk_def]
      linarith [hQ, hQ0]
    · have := Int.lt_floor_add_one ((t + Q) / P)
      have hmul := mul_lt_mul_of_pos_left this hP
      rw [mul_div_cancel₀ _ hP.ne', mul_add, mul_one] at hmul
      dsimp [s]
      rw [hk_def]
      linarith [hQ, hQ0]
  have ht_eq : t = s + P * ↑k := by
    dsimp [s]
    ring
  have hshift_nat : ∀ m : ℕ, ∀ x : ℝ,
      cl (√2 * (x + P * (m : ℝ))) = cl (√2 * x) ∧
        Real.cos (2 * squircleAngle (x + P * (m : ℝ))) = Real.cos (2 * squircleAngle x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
        intro x
        rw [Nat.cast_succ,
          show x + P * ((m : ℝ) + 1) = (x + P * (m : ℝ)) + P by ring]
        refine ⟨?_, ?_⟩
        · have h2p : √2 * ((x + P * (m : ℝ)) + P) =
              √2 * (x + P * (m : ℝ)) + 2 * ϖ := by
            dsimp [P]
            calc
              √2 * ((x + ϖ * √2 * (m : ℝ)) + ϖ * √2)
                = √2 * (x + ϖ * √2 * (m : ℝ)) + ϖ * (√2 ^ 2) := by ring
              _ = √2 * (x + ϖ * √2 * (m : ℝ)) + 2 * ϖ := by rw [Real.sq_sqrt zero_le_two]; ring
          rw [h2p, cl_periodic, (ih x).1]
        · have hpi : squircleAngle ((x + P * (m : ℝ)) + P) =
              squircleAngle (x + P * (m : ℝ)) + π := by
            dsimp [P]
            exact squircleAngle_add_period _
          rw [hpi,
            show 2 * (squircleAngle (x + P * (m : ℝ)) + π) =
              2 * squircleAngle (x + P * (m : ℝ)) + 2 * π by ring,
            Real.cos_add_two_pi, (ih x).2]
  have hshift : ∀ n : ℤ, ∀ x : ℝ,
      cl (√2 * (x + P * ↑n)) = cl (√2 * x) ∧
        Real.cos (2 * squircleAngle (x + P * ↑n)) = Real.cos (2 * squircleAngle x) := by
    intro n x
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hshift_nat m x
    · push_cast
      have h1 := (hshift_nat m (x + P * -(m : ℝ))).1
      have h2 := (hshift_nat m (x + P * -(m : ℝ))).2
      have heq : x + P * -(m : ℝ) + P * (m : ℝ) = x := by ring
      rw [heq] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
  rw [ht_eq, (hshift k s).1, (hshift k s).2]
  exact h_fund s hs_mem

/-! ### Hyperbolic lemniscate sine `slh` and Equations `(11)`–`(12)` -/

/-- The inverse hyperbolic lemniscate sine `arcslh V = ∫₀^V (1 + v⁴)⁻¹/² dv` (`Section 3`). -/
noncomputable def arcslh (V : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..V, 1 / √(1 + v ^ 4)

/-- The hyperbolic lemniscate sine function `slh t = tan (squircleAngle t)` (`Section 3`),
inverting `V ↦ ∫₀^V (1 + v⁴)⁻¹/² dv` on `(-ϖ √2 / 2, ϖ √2 / 2)`. -/
noncomputable def slh (t : ℝ) : ℝ :=
  Real.tan (squircleAngle t)

theorem arcslh_def (V : ℝ) : arcslh V = ∫ v in (0 : ℝ)..V, 1 / √(1 + v ^ 4) := rfl

theorem slh_def (t : ℝ) : slh t = Real.tan (squircleAngle t) := rfl

/-- `arcslh (slh t) = t` for every `t ∈ (-ϖ √2 / 2, ϖ √2 / 2)`. -/
theorem arcslh_slh {t : ℝ}
    (ht0 : -(TauCeti.Real.lemniscateConstant * √2 / 2) < t)
    (ht1 : t < TauCeti.Real.lemniscateConstant * √2 / 2) :
    arcslh (slh t) = t := by
  have hα0 : -π / 2 < squircleAngle t := by
    rw [show (-π / 2 : ℝ) = -(π / 2) by ring, ← squircleAngle_half_period, ← squircleAngle_neg]
    exact strictMono_squircleAreaTwice.lt_iff_lt.mp
      (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact ht0)
  have hα1 : squircleAngle t < π / 2 := by
    rw [← squircleAngle_half_period]
    exact strictMono_squircleAreaTwice.lt_iff_lt.mp
      (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact ht1)
  rw [arcslh_def, slh_def, ← squircleSectorArea_eq_tangent_integral hα0 hα1,
    ← squircleAreaTwice_def, squircleAreaTwice_squircleAngle]

/-- `slh (arcslh V) = V` for every real `V`. -/
theorem slh_arcslh (V : ℝ) : slh (arcslh V) = V := by
  have hα0 : -π / 2 < Real.arctan V := by
    linarith [Real.neg_pi_div_two_lt_arctan V]
  have hα1 : Real.arctan V < π / 2 := Real.arctan_lt_pi_div_two V
  have h1 := squircleSectorArea_eq_tangent_integral hα0 hα1
  rw [Real.tan_arctan, ← squircleAreaTwice_def, ← arcslh_def] at h1
  rw [slh_def, ← h1, squircleAngle_squircleAreaTwice, Real.tan_arctan]

/-- Equation `(11)`: `tan₄(t) = slh(t)` for all `t : ℝ`. -/
theorem tan4_eq_slh (t : ℝ) : tan4 t = slh t := by
  set α := squircleAngle t
  have hr_pos : 0 < squirclePolarRadiusSq α := squirclePolarRadiusSq_pos α
  have hr_ne : √(squirclePolarRadiusSq α) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
  rw [tan4_def, sin4_def, cos4_def, slh_def, mul_div_mul_left _ _ hr_ne,
    Real.tan_eq_sin_div_cos]

/-- Lemniscate duplication formula on `[0, ϖ / 4]`:
`cl (2u) = (cl⁴ u + 2 cl² u - 1) / (1 + 2 cl² u - cl⁴ u)`. -/
private theorem cl_two_mul_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ TauCeti.Real.lemniscateConstant / 4) :
    cl (2 * u) = (cl u ^ 4 + 2 * cl u ^ 2 - 1) / (1 + 2 * cl u ^ 2 - cl u ^ 4) := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := TauCeti.Real.lemniscateConstant_pos
  set x := cl u
  have hx_eq : x = clBase u := cl_eq_clBase hu0 (by linarith)
  have hx_mem : x ∈ Icc 0 1 := hx_eq ▸ clBase_mem_Icc hu0 (by linarith)
  have hx_low : √2 - 1 ≤ x ^ 2 := by
    have hpyth := cl_sq_add_sl_sq_add_mul_sq u
    have hsl_nn : 0 ≤ sl u := by
      rw [sl_def, cl_eq_clBase (u := ϖ / 2 - u) (by linarith) (by linarith)]
      exact (clBase_mem_Icc (u := ϖ / 2 - u) (by linarith) (by linarith)).1
    have hsl_le : sl u ≤ x := by
      rw [hx_eq, sl_def, cl_eq_clBase (u := ϖ / 2 - u) (by linarith) (by linarith)]
      by_contra hlt
      have hlt' : clBase u < clBase (ϖ / 2 - u) := not_le.mp hlt
      have hacl := strictAntiOn_acl
        (clBase_mem_Icc hu0 (by linarith))
        (clBase_mem_Icc (u := ϖ / 2 - u) (by linarith) (by linarith)) hlt'
      rw [acl_clBase (u := ϖ / 2 - u) (by linarith) (by linarith),
        acl_clBase hu0 (by linarith)] at hacl
      linarith
    have hsq_le : sl u ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hsl_nn hsl_le 2
    have hquad : 2 ≤ (x ^ 2 + 1) ^ 2 := by nlinarith
    have hroot : √2 ≤ x ^ 2 + 1 := by
      have h1 := Real.sqrt_le_sqrt hquad
      rwa [Real.sqrt_sq (by positivity)] at h1
    linarith
  let W : ℝ → ℝ := fun z ↦ (z ^ 4 + 2 * z ^ 2 - 1) / (1 + 2 * z ^ 2 - z ^ 4)
  have hden_pos : ∀ z ∈ Icc (0 : ℝ) 1, 0 < 1 + 2 * z ^ 2 - z ^ 4 := by
    intro z hz
    have : z ^ 4 ≤ z ^ 2 := by
      have : z ^ 2 ≤ 1 := pow_le_one₀ hz.1 hz.2
      nlinarith [sq_nonneg z]
    linarith [sq_nonneg z]
  have hW_mem : ∀ z ∈ Icc (0 : ℝ) 1, √2 - 1 ≤ z ^ 2 → W z ∈ Icc 0 1 := by
    intro z hz hzl
    have hd := hden_pos z hz
    have hnum0 : 0 ≤ z ^ 4 + 2 * z ^ 2 - 1 := by
      have h1 : 2 ≤ (z ^ 2 + 1) ^ 2 := by
        have h2 : √2 ≤ z ^ 2 + 1 := by linarith
        have := pow_le_pow_left₀ (by positivity) h2 2
        rwa [Real.sq_sqrt zero_le_two] at this
      linarith
    refine ⟨div_nonneg hnum0 hd.le, ?_⟩
    rw [div_le_one hd]
    have : z ^ 4 ≤ 1 := pow_le_one₀ hz.1 hz.2
    linarith
  have h_id : ∀ z ∈ Icc (0 : ℝ) 1, √2 - 1 ≤ z ^ 2 → acl (W z) - 2 * acl z = 0 := by
    intro z hz hzl
    have hcont_den : Continuous (fun r : ℝ ↦ √(1 - r ^ 4)) := by fun_prop
    have hmeas : Measurable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) :=
      measurable_const.div hcont_den.measurable
    have h_deriv : ∀ w ∈ Ioo z 1,
        HasDerivAt (fun t ↦ acl (W t) - 2 * acl t) 0 w := by
      intro w hw
      have hw0 : 0 < w := lt_of_le_of_lt hz.1 hw.1
      have hw1 : w < 1 := hw.2
      have hwl : √2 - 1 < w ^ 2 := lt_of_le_of_lt hzl (pow_lt_pow_left₀ hw.1 hz.1 (by norm_num))
      have hWw : W w ∈ Ioo 0 1 := by
        have hm := hW_mem w ⟨hw0.le, hw1.le⟩ hwl.le
        refine ⟨?_, ?_⟩
        · dsimp [W]
          refine div_pos ?_ (hden_pos w ⟨hw0.le, hw1.le⟩)
          have h1 : 2 < (w ^ 2 + 1) ^ 2 := by
            have h2 : √2 < w ^ 2 + 1 := by linarith
            have := pow_lt_pow_left₀ h2 (by positivity) (by norm_num : 2 ≠ 0)
            rwa [Real.sq_sqrt zero_le_two] at this
          linarith
        · dsimp [W]
          rw [div_lt_one (hden_pos w ⟨hw0.le, hw1.le⟩)]
          have : w ^ 4 < 1 := pow_lt_one₀ hw0.le hw1 (by norm_num)
          linarith
      have hd_acl : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt acl (-(1 / √(1 - y ^ 4))) y := by
        intro y hy
        have hcont_inner : ContinuousOn (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) (uIcc 0 y) := by
          rw [uIcc_of_le hy.1.le]
          refine ContinuousOn.div continuousOn_const hcont_den.continuousOn fun r hr ↦ ?_
          have hr4 : r ^ 4 < 1 := pow_lt_one₀ hr.1 (lt_of_le_of_lt hr.2 hy.2) (by norm_num)
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
        have hftc : HasDerivAt (fun s ↦ acl 0 - ∫ r in (0 : ℝ)..s, 1 / √(1 - r ^ 4))
            (-(1 / √(1 - y ^ 4))) y := by
          have h1 := intervalIntegral.integral_hasDerivAt_right
            hcont_inner.intervalIntegrable hmeas.stronglyMeasurable.stronglyMeasurableAtFilter ?_
          · simpa using h1.const_sub (acl 0)
          · have hy4 : y ^ 4 < 1 := pow_lt_one₀ hy.1.le hy.2 (by norm_num)
            refine ContinuousAt.div continuousAt_const ?_ (Real.sqrt_pos.mpr (by linarith)).ne'
            exact ContinuousAt.sqrt (continuousAt_const.sub (continuousAt_id.pow 4))
        refine hftc.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
        have hi_0s : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.1.le).mpr
            (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_right hs.2.le))
        have hi_s1 : IntervalIntegrable (fun r : ℝ ↦ 1 / √(1 - r ^ 4)) volume s 1 :=
          (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr
            (integrableOn_Ioo_lemniscate_radial.mono_set (Ioo_subset_Ioo_left hs.1.le))
        rw [acl_def, acl_def, ← intervalIntegral.integral_add_adjacent_intervals hi_0s hi_s1]
        ring
      have hd_W : HasDerivAt W
          (8 * w * (1 + w ^ 4) / (1 + 2 * w ^ 2 - w ^ 4) ^ 2) w := by
        have hd_sq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * w) w := by
          have h := (hasDerivAt_id' w).pow 2
          norm_num at h
          exact h
        have hd_4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * w ^ 3) w := by
          have h := (hasDerivAt_id' w).pow 4
          norm_num at h
          exact h
        have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 2 * t ^ 2 - 1)
            (4 * w ^ 3 + 2 * (2 * w)) w :=
          (hd_4.add (hd_sq.const_mul 2)).sub_const 1
        have hd_den : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t ^ 2 - t ^ 4)
            (2 * (2 * w) - 4 * w ^ 3) w :=
          ((hd_sq.const_mul 2).const_add 1).sub hd_4
        have hq := hd_num.div hd_den (hden_pos w ⟨hw0.le, hw1.le⟩).ne'
        convert hq using 1
        have hd_ne : 1 + 2 * w ^ 2 - w ^ 4 ≠ 0 := (hden_pos w ⟨hw0.le, hw1.le⟩).ne'
        field_simp
        ring
      have hd1 := (hd_acl (W w) hWw).comp w hd_W
      have hd2 := (hd_acl w ⟨hw0, hw1⟩).const_mul 2
      have hsub := hd1.sub hd2
      have hsq14 : √(1 - w ^ 4) ^ 2 = 1 - w ^ 4 :=
        Real.sq_sqrt (by have : w ^ 4 ≤ 1 := pow_le_one₀ hw0.le hw1.le; linarith)
      have h1mW4 : 1 - W w ^ 4 =
          (4 * w * √(1 - w ^ 4) * (1 + w ^ 4) / (1 + 2 * w ^ 2 - w ^ 4) ^ 2) ^ 2 := by
        dsimp [W]
        have hd_ne : 1 + 2 * w ^ 2 - w ^ 4 ≠ 0 := (hden_pos w ⟨hw0.le, hw1.le⟩).ne'
        rw [div_pow, div_pow, one_sub_div (pow_ne_zero 4 hd_ne),
          div_eq_div_iff (pow_ne_zero 4 hd_ne) (pow_ne_zero 2 (pow_ne_zero 2 hd_ne)),
          mul_pow, mul_pow, mul_pow, hsq14]
        ring
      have hden_nn : 0 ≤ 4 * w * √(1 - w ^ 4) * (1 + w ^ 4) / (1 + 2 * w ^ 2 - w ^ 4) ^ 2 := by
        positivity
      have hval : -(1 / √(1 - W w ^ 4)) *
          (8 * w * (1 + w ^ 4) / (1 + 2 * w ^ 2 - w ^ 4) ^ 2) -
          2 * -(1 / √(1 - w ^ 4)) = 0 := by
        rw [h1mW4, Real.sqrt_sq hden_nn, one_div_div, sub_eq_zero,
          neg_mul, mul_neg, neg_inj, div_mul_div_comm, mul_one_div]
        have hw_ne : w ≠ 0 := hw0.ne'
        have h14_ne : √(1 - w ^ 4) ≠ 0 := by
          have : w ^ 4 < 1 := pow_lt_one₀ hw0.le hw1 (by norm_num)
          exact (Real.sqrt_pos.mpr (by linarith)).ne'
        have h1p_ne : 1 + w ^ 4 ≠ 0 := by positivity
        have hd_ne : 1 + 2 * w ^ 2 - w ^ 4 ≠ 0 := (hden_pos w ⟨hw0.le, hw1.le⟩).ne'
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [hval] at hsub
      exact hsub
    have hcont_diff : ContinuousOn (fun t ↦ acl (W t) - 2 * acl t) (Icc z 1) := by
      refine ContinuousOn.sub ?_ (continuousOn_const.mul (continuousOn_acl.mono
        (Icc_subset_Icc_left hz.1)))
      refine continuousOn_acl.comp ?_ (fun t ht ↦ hW_mem t
        ⟨le_trans hz.1 ht.1, ht.2⟩
        (le_trans hzl (pow_le_pow_left₀ hz.1 ht.1 2)))
      exact ContinuousOn.div
        ((continuous_id.pow 4).add (continuous_const.mul (continuous_id.pow 2)) |>.sub
          continuous_const).continuousOn
        ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sub
          (continuous_id.pow 4)).continuousOn
        fun t ht ↦ (hden_pos t ⟨le_trans hz.1 ht.1, ht.2⟩).ne'
    rcases eq_or_lt_of_le hz.2 with rfl | hz1
    · have hW1 : W 1 = 1 := by norm_num [W]
      rw [hW1, acl_one]
      ring
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun t ↦ acl (W t) - 2 * acl t) (fun _ ↦ 0) hz1 hcont_diff h_deriv
      have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.ne'
      have hW1 : W 1 = 1 := by norm_num [W]
      rw [eq_comm, div_eq_iff hne, zero_mul, hW1, acl_one] at hslope
      linarith
  have h2u_mem : 2 * u ∈ Icc 0 (ϖ / 2) := ⟨by linarith, by linarith⟩
  have hacl_W : acl (W x) = 2 * u := by
    have h1 := h_id x hx_mem hx_low
    have hacl_x : acl x = u := by
      rw [hx_eq]
      exact acl_clBase hu0 (by linarith)
    linarith
  rw [cl_eq_clBase h2u_mem.1 h2u_mem.2, ← hacl_W,
    clBase_acl (hW_mem x hx_mem hx_low).1 (hW_mem x hx_mem hx_low).2]

/-- Equation `(12)` (hyperbolic lemniscate sine form): for every `t ∈ (-ϖ √2 / 2, ϖ √2 / 2)`,
`slh t = ((1 + cl²(t / √2)) sl(t / √2)) / (√2 cl(t / √2))`. -/
theorem slh_eq_cl_sl {t : ℝ}
    (ht0 : -(TauCeti.Real.lemniscateConstant * √2 / 2) < t)
    (ht1 : t < TauCeti.Real.lemniscateConstant * √2 / 2) :
    slh t = ((1 + cl (t / √2) ^ 2) * sl (t / √2)) / (√2 * cl (t / √2)) := by
  set ϖ := TauCeti.Real.lemniscateConstant
  have hϖ : 0 < ϖ := TauCeti.Real.lemniscateConstant_pos
  have h2_pos : (0 : ℝ) < √2 := by positivity
  have h2_ne : (√2 : ℝ) ≠ 0 := h2_pos.ne'
  have h_pos_half : ∀ s ∈ Icc (0 : ℝ) (ϖ * √2 / 4),
      slh s = ((1 + cl (s / √2) ^ 2) * sl (s / √2)) / (√2 * cl (s / √2)) := by
    intro s hs
    set u := s / √2
    have hu0 : 0 ≤ u := div_nonneg hs.1 h2_pos.le
    have hu1 : u ≤ ϖ / 4 := by
      dsimp [u]
      rw [div_le_div_iff₀ h2_pos (by norm_num)]
      calc
        s * 4 ≤ (ϖ * √2 / 4) * 4 := by linarith [hs.2]
        _ = ϖ * √2 := by ring
    have hcl_pos : 0 < cl u := by
      rw [cl_eq_clBase hu0 (by linarith)]
      by_contra hle
      have hcl0 : clBase u = 0 := le_antisymm (not_lt.mp hle) (clBase_mem_Icc hu0 (by linarith)).1
      have hacl := acl_clBase hu0 (by linarith)
      rw [hcl0, acl_zero] at hacl
      linarith
    have hsl_nn : 0 ≤ sl u := by
      rw [sl_def, cl_eq_clBase (by linarith) (by linarith)]
      exact (clBase_mem_Icc (by linarith) (by linarith)).1
    have hslh_nn : 0 ≤ slh s := by
      rw [slh_def]
      have hα0 : 0 ≤ squircleAngle s := by
        rw [← squircleAngle_zero]
        exact strictMono_squircleAreaTwice.le_iff_le.mp
          (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.1)
      have hα1 : squircleAngle s ≤ π / 4 := by
        rw [← squircleAngle_quarter_period]
        exact strictMono_squircleAreaTwice.le_iff_le.mp
          (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.2)
      exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα0 (by linarith)
    set R := ((1 + cl u ^ 2) * sl u) / (√2 * cl u)
    have hR_nn : 0 ≤ R := by
      dsimp [R]
      positivity
    have hpyth := cl_sq_add_sl_sq_add_mul_sq u
    have hsl_sq : sl u ^ 2 = (1 - cl u ^ 2) / (1 + cl u ^ 2) := by
      have h1p : 1 + cl u ^ 2 ≠ 0 := by positivity
      field_simp
      linarith
    have hR_ratio : (1 - R ^ 2) / (1 + R ^ 2) = cl (2 * u) := by
      rw [cl_two_mul_of_mem_Icc hu0 hu1]
      dsimp [R]
      rw [div_pow, mul_pow, mul_pow, hsl_sq, Real.sq_sqrt zero_le_two]
      have hcl_ne : cl u ^ 2 ≠ 0 := by positivity
      have h1p : 1 + cl u ^ 2 ≠ 0 := by positivity
      have hden1 : 1 + (1 + cl u ^ 2) ^ 2 * ((1 - cl u ^ 2) / (1 + cl u ^ 2)) /
          (2 * cl u ^ 2) ≠ 0 := by
        have hnn : 0 ≤ (1 + cl u ^ 2) ^ 2 * ((1 - cl u ^ 2) / (1 + cl u ^ 2)) /
            (2 * cl u ^ 2) := by
          rw [← hsl_sq]
          positivity
        linarith
      have hden2 : 1 + 2 * cl u ^ 2 - cl u ^ 4 ≠ 0 := by
        have : cl u ^ 4 ≤ cl u ^ 2 := by
          have hle1 : cl u ≤ 1 := by
            rw [cl_eq_clBase hu0 (by linarith)]
            exact (clBase_mem_Icc hu0 (by linarith)).2
          have : cl u ^ 2 ≤ 1 := pow_le_one₀ hcl_pos.le hle1
          nlinarith [sq_nonneg (cl u)]
        linarith [sq_nonneg (cl u)]
      field_simp
      ring
    have hslh_ratio : (1 - slh s ^ 2) / (1 + slh s ^ 2) = cl (2 * u) := by
      have h2u : √2 * s = 2 * u := by
        dsimp [u]
        have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
        calc
          √2 * s = (√2 * √2) * (s / √2) := by
                rw [mul_assoc, mul_div_cancel₀ _ h2_ne]
          _ = 2 * (s / √2) := by rw [hsq]
      rw [← h2u, squig_relation s, ← tan4_eq_slh s, tan4_def, div_pow]
      have hcos_ne : cos4 s ≠ 0 := by
        rw [cos4_def]
        have hα0 : 0 ≤ squircleAngle s := by
          rw [← squircleAngle_zero]
          exact strictMono_squircleAreaTwice.le_iff_le.mp
            (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.1)
        have hα1 : squircleAngle s ≤ π / 4 := by
          rw [← squircleAngle_quarter_period]
          exact strictMono_squircleAreaTwice.le_iff_le.mp
            (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.2)
        have hcos_pos : 0 < Real.cos (squircleAngle s) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        exact mul_ne_zero (Real.sqrt_pos.mpr (squirclePolarRadiusSq_pos _)).ne' hcos_pos.ne'
      have hcos2 : cos4 s ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
      have hden1 : 1 + sin4 s ^ 2 / cos4 s ^ 2 ≠ 0 := by positivity
      have hden2 : cos4 s ^ 2 + sin4 s ^ 2 ≠ 0 := by positivity
      field_simp
    have hsq_eq : slh s ^ 2 = R ^ 2 := by
      have h_eq : (1 - R ^ 2) / (1 + R ^ 2) = (1 - slh s ^ 2) / (1 + slh s ^ 2) := by
        rw [hR_ratio, hslh_ratio]
      have hd1 : 1 + R ^ 2 ≠ 0 := by positivity
      have hd2 : 1 + slh s ^ 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2] at h_eq
      linarith
    have h1 := congr_arg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq hslh_nn, Real.sqrt_sq hR_nn] at h1
  have h_pos_full : ∀ s ∈ Ico (0 : ℝ) (ϖ * √2 / 2),
      slh s = ((1 + cl (s / √2) ^ 2) * sl (s / √2)) / (√2 * cl (s / √2)) := by
    intro s hs
    by_cases hs_oct : s ≤ ϖ * √2 / 4
    · exact h_pos_half s ⟨hs.1, hs_oct⟩
    · set s' := ϖ * √2 / 2 - s
      have hs'0 : 0 < s' := by dsimp [s']; linarith [hs.2]
      have hs'1 : s' ≤ ϖ * √2 / 4 := by dsimp [s']; linarith [not_le.mp hs_oct]
      have hrec := h_pos_half s' ⟨hs'0.le, hs'1⟩
      set u := s / √2
      have hu0 : ϖ / 4 < u := by
        dsimp [u]
        rw [lt_div_iff₀ h2_pos]
        calc
          ϖ / 4 * √2 = ϖ * √2 / 4 := by ring
          _ < s := not_le.mp hs_oct
      have hu1 : u < ϖ / 2 := by
        dsimp [u]
        rw [div_lt_iff₀ h2_pos]
        linarith [hs.2]
      have hs'_div : s' / √2 = ϖ / 2 - u := by
        dsimp [s', u]
        calc
          (ϖ * √2 / 2 - s) / √2 = (ϖ * √2 / 2) / √2 - s / √2 := sub_div _ _ _
          _ = ϖ / 2 - s / √2 := by
                congr 1
                field_simp
      have hcl_s' : cl (s' / √2) = sl u := by
        rw [hs'_div, sl_def]
      have hsl_s' : sl (s' / √2) = cl u := by
        rw [hs'_div, sl_def, show ϖ / 2 - (ϖ / 2 - u) = u by ring]
      have hα_s' : squircleAngle s' = π / 2 - squircleAngle s := by
        have h := squircleAngle_add_half_period (-s')
        have h1 : -s' + ϖ * √2 / 2 = s := by dsimp [s']; ring
        rw [h1, squircleAngle_neg] at h
        linarith
      have hslh_prod : slh s' * slh s = 1 := by
        rw [slh_def, slh_def, hα_s', Real.tan_pi_div_two_sub, inv_mul_cancel₀]
        have hα0 : 0 < squircleAngle s := by
          rw [← squircleAngle_zero]
          exact strictMono_squircleAreaTwice.lt_iff_lt.mp
            (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle];
                linarith [hs.1, hs_oct])
        have hα1 : squircleAngle s < π / 2 := by
          rw [← squircleAngle_half_period]
          exact strictMono_squircleAreaTwice.lt_iff_lt.mp
            (by rw [squircleAreaTwice_squircleAngle, squircleAreaTwice_squircleAngle]; exact hs.2)
        exact (Real.tan_pos_of_pos_of_lt_pi_div_two hα0 hα1).ne'
      have hcl_pos : 0 < cl u := by
        rw [cl_eq_clBase (by linarith) hu1.le]
        by_contra hle
        have hcl0 : clBase u = 0 :=
          le_antisymm (not_lt.mp hle) (clBase_mem_Icc (by linarith) hu1.le).1
        have hacl := acl_clBase (by linarith) hu1.le
        rw [hcl0, acl_zero] at hacl
        linarith
      have hsl_pos : 0 < sl u := by
        rw [← hcl_s', hs'_div, cl_eq_clBase (by linarith) (by linarith)]
        by_contra hle
        have hsl0 : clBase (ϖ / 2 - u) = 0 :=
          le_antisymm (not_lt.mp hle)
            (clBase_mem_Icc (u := ϖ / 2 - u) (by linarith) (by linarith)).1
        have hacl := acl_clBase (u := ϖ / 2 - u) (by linarith) (by linarith)
        rw [hsl0, acl_zero] at hacl
        linarith
      have hpyth := cl_sq_add_sl_sq_add_mul_sq u
      have hprod2 : (1 + cl u ^ 2) * (1 + sl u ^ 2) = 2 := by linarith
      rw [hrec, hcl_s', hsl_s'] at hslh_prod
      have h1c : 1 + cl u ^ 2 ≠ 0 := by positivity
      have h1s : 1 + sl u ^ 2 ≠ 0 := by positivity
      have hcl_ne : cl u ≠ 0 := hcl_pos.ne'
      have hsl_ne : sl u ≠ 0 := hsl_pos.ne'
      have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc
        slh s = (slh s' * slh s) / slh s' := by
          have hs'_ne : slh s' ≠ 0 := by
            rw [hrec, hcl_s', hsl_s']
            positivity
          field_simp
        _ = 1 / (((1 + sl u ^ 2) * cl u) / (√2 * sl u)) := by
          rw [hrec, hcl_s', hsl_s', hslh_prod]
        _ = ((1 + cl u ^ 2) * sl u) / (√2 * cl u) := by
          field_simp
          nlinarith
  by_cases ht_nn : 0 ≤ t
  · exact h_pos_full t ⟨ht_nn, ht1⟩
  · have ht_neg : t < 0 := not_le.mp ht_nn
    have hneg := h_pos_full (-t) ⟨by linarith, by linarith⟩
    have hslh_neg : slh (-t) = -slh t := by
      rw [slh_def, slh_def, squircleAngle_neg, Real.tan_neg]
    have hdiv_neg : (-t) / √2 = -(t / √2) := neg_div _ _
    rw [hslh_neg, hdiv_neg, cl_even, sl_odd] at hneg
    ring_nf at hneg ⊢
    linarith

/-- Equation `(12)` (squircle tangent form): for every `t ∈ (-ϖ √2 / 2, ϖ √2 / 2)`,
`tan₄(t) = ((1 + cl²(t / √2)) sl(t / √2)) / (√2 cl(t / √2))`. -/
theorem tan4_eq_cl_sl {t : ℝ}
    (ht0 : -(TauCeti.Real.lemniscateConstant * √2 / 2) < t)
    (ht1 : t < TauCeti.Real.lemniscateConstant * √2 / 2) :
    tan4 t = ((1 + cl (t / √2) ^ 2) * sl (t / √2)) / (√2 * cl (t / √2)) := by
  rw [tan4_eq_slh t]
  exact slh_eq_cl_sl ht0 ht1

end Papers.arxiv_2411_19864
