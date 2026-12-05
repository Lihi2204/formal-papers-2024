module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shock Formation Time Bounds for Relativistic Cosmological Dust (`arXiv:2405.03431v1`)

Characteristic shock-formation estimates for quiet relativistic dust (`K = 0`) on decelerated
power-law FLRW spacetimes `-dt² + t^{2α} g` (`0 < α ≤ 1/2`), proved under standard Lean axioms.

## Main declarations

- `dustCharSpeed`, `dustDampingRhs`, `IsDustVelocitySolution`, `dustCharVelRhs`,
  `dustCharacteristic_conserved_velocity`, `dustCharacteristic_of_isDustVelocitySolution`.
- `dustExactCharHalf`, `dustUpperCurve`, `dustOffsetM`, `dustLowerCurve`, `dustBreakingTimeHalf`,
  `exists_dust_characteristic_intersection_half`,
  `tendsto_dustBreakingTimeCorrection_smallAmplitude`.
- `dustCharVelRhs_sub_ge`, `dustSubcriticalUpperCurve`, `dustBreakingTimeSubcritical`,
  `exists_dust_characteristic_intersection_subcritical`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

private lemma eq_of_hasDerivAt_zero_on_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s) {t : ℝ} (ht : t ∈ Set.Icc a b) : f t = f a := by
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
      (fun s hs ↦ (hf s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hf s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]

private lemma le_of_hasDerivAt_nonneg_on_Icc {a b : ℝ} {f f' : ℝ → ℝ} (hab : a ≤ b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Set.Ioo a b, 0 ≤ f' s) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt) (fun s hs ↦ hf s ⟨hs.1.le, hs.2.le⟩)
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_nonneg (hc_eq ▸ hf' c hc_mem) hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul; linarith

private lemma lt_of_hasDerivAt_pos_on_Icc {a b : ℝ} {f f' : ℝ → ℝ} (hab : a < b)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s) (hf' : ∀ s ∈ Set.Ioo a b, 0 < f' s) :
    f a < f b := by
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' hab
    (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt) (fun s hs ↦ hf s ⟨hs.1.le, hs.2.le⟩)
  linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp (hc_eq ▸ hf' c hc_mem)]

/-! ### Decoupled dust velocity PDE and characteristic speed -/

/-- Characteristic propagation speed `(√(t^{2α} u² + 1))⁻¹ u` of the decoupled relativistic dust
velocity equation on `-dt² + t^{2α} dx²`. -/
def dustCharSpeed (α t u : ℝ) : ℝ := (Real.sqrt (t ^ (2 * α) * u ^ 2 + 1))⁻¹ * u
theorem dustCharSpeed_def :
    dustCharSpeed = fun α t u ↦ (Real.sqrt (t ^ (2 * α) * u ^ 2 + 1))⁻¹ * u := by rfl
@[simp, grind =] theorem dustCharSpeed_apply (α t u : ℝ) :
    dustCharSpeed α t u = (Real.sqrt (t ^ (2 * α) * u ^ 2 + 1))⁻¹ * u := by rfl

/-- Cosmological expansion damping term `-2 α t⁻¹ u` in the decoupled dust velocity equation. -/
def dustDampingRhs (α t u : ℝ) : ℝ := -2 * α * t⁻¹ * u
theorem dustDampingRhs_def : dustDampingRhs = fun α t u ↦ -2 * α * t⁻¹ * u := by rfl
@[simp, grind =] theorem dustDampingRhs_apply (α t u : ℝ) :
    dustDampingRhs α t u = -2 * α * t⁻¹ * u := by rfl

/-- Classical solution predicate for the decoupled relativistic dust fluid velocity equation
`∂_t u + (√(t^{2α} u² + 1))⁻¹ u ∂_x u = -2 α t⁻¹ u` for `t ≥ 1` and `x ∈ ℝ`. -/
def IsDustVelocitySolution (α : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ≥ 1, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x)
    (dustDampingRhs α t (u t x) - dustCharSpeed α t (u t x) * deriv (u t) x) t
@[simp, grind =] theorem isDustVelocitySolution_iff (α : ℝ) (u : ℝ → ℝ → ℝ) :
    IsDustVelocitySolution α u ↔ ∀ t ≥ 1, ∀ x : ℝ, HasDerivAt (fun s ↦ u s x)
      (dustDampingRhs α t (u t x) - dustCharSpeed α t (u t x) * deriv (u t) x) t := by rfl

/-- Explicit right-hand side `(u₀(x_i) t^{-2α}) / √(1 + t^{-2α} u₀(x_i)²)` of the dust
characteristic ODE after substituting the conserved quantity `t^{2α} u = u₀(x_i)`. -/
def dustCharVelRhs (α u₀_xi t : ℝ) : ℝ :=
  (u₀_xi * t ^ (-2 * α)) / Real.sqrt (1 + t ^ (-2 * α) * u₀_xi ^ 2)
theorem dustCharVelRhs_def : dustCharVelRhs = fun α u₀_xi t ↦
    (u₀_xi * t ^ (-2 * α)) / Real.sqrt (1 + t ^ (-2 * α) * u₀_xi ^ 2) := by rfl
@[simp, grind =] theorem dustCharVelRhs_apply (α u₀_xi t : ℝ) : dustCharVelRhs α u₀_xi t =
    (u₀_xi * t ^ (-2 * α)) / Real.sqrt (1 + t ^ (-2 * α) * u₀_xi ^ 2) := by rfl

/-- Evaluating `dustCharSpeed` on `u₀_xi * t^{-2α}` for `t > 0` yields `dustCharVelRhs`. -/
theorem dustCharSpeed_eq_dustCharVelRhs (α u₀_xi : ℝ) {t : ℝ} (ht : 0 < t) :
    dustCharSpeed α t (u₀_xi * t ^ (-2 * α)) = dustCharVelRhs α u₀_xi t := by
  have hmul : t ^ (2 * α) * t ^ (-2 * α) = 1 := by rw [← Real.rpow_add ht]; simp
  have hrad : t ^ (2 * α) * (u₀_xi * t ^ (-2 * α)) ^ 2 + 1 = 1 + t ^ (-2 * α) * u₀_xi ^ 2 := by
    calc t ^ (2 * α) * (u₀_xi * t ^ (-2 * α)) ^ 2 + 1
        = (t ^ (2 * α) * t ^ (-2 * α)) * (t ^ (-2 * α) * u₀_xi ^ 2) + 1 := by ring
      _ = 1 + t ^ (-2 * α) * u₀_xi ^ 2 := by rw [hmul]; ring
  rw [dustCharSpeed_apply, dustCharVelRhs_apply, hrad, inv_mul_eq_div]

/-! ### Conserved rescaled velocity and PDE-to-characteristic ODE bridge -/

/-- Along `[1, T]`, if `w(1) = u₀_xi` and `w'(t) = -2 α t⁻¹ w(t)`, then `t^{2α} w(t) = u₀_xi`,
`w(t) = u₀_xi t^{-2α}`, and the characteristic speed equals `dustCharVelRhs α u₀_xi t`. -/
theorem dustCharacteristic_conserved_velocity (α u₀_xi T : ℝ) (w : ℝ → ℝ)
    (hw1 : w 1 = u₀_xi) (hw_ode : ∀ t ∈ Set.Icc 1 T, HasDerivAt w (dustDampingRhs α t (w t)) t)
    {t : ℝ} (ht : t ∈ Set.Icc 1 T) :
    t ^ (2 * α) * w t = u₀_xi ∧ w t = u₀_xi * t ^ (-2 * α) ∧
      dustCharSpeed α t (w t) = dustCharVelRhs α u₀_xi t := by
  have hg_deriv : ∀ s ∈ Set.Icc 1 T, HasDerivAt (fun r ↦ r ^ (2 * α) * w r) 0 s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
    have hrpow := Real.hasDerivAt_rpow_const (p := 2 * α) (Or.inl hs_pos.ne')
    have hpow_sub : s ^ (2 * α - 1) = s ^ (2 * α) * s⁻¹ := by
      rw [Real.rpow_sub hs_pos, Real.rpow_one, div_eq_mul_inv]
    have hzero : 2 * α * s ^ (2 * α - 1) * w s + s ^ (2 * α) * dustDampingRhs α s (w s) = 0 := by
      rw [dustDampingRhs_apply, hpow_sub]; ring
    exact hzero ▸ hrpow.mul (hw_ode s hs)
  have hcons : t ^ (2 * α) * w t = u₀_xi := by
    simpa [hw1] using eq_of_hasDerivAt_zero_on_Icc hg_deriv ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hw_eq : w t = u₀_xi * t ^ (-2 * α) := by
    have hmul : t ^ (2 * α) * t ^ (-2 * α) = 1 := by rw [← Real.rpow_add ht_pos]; simp
    calc w t = (t ^ (2 * α) * t ^ (-2 * α)) * w t := by rw [hmul, one_mul]
      _ = (t ^ (2 * α) * w t) * t ^ (-2 * α) := by ring
      _ = u₀_xi * t ^ (-2 * α) := by rw [hcons]
  exact ⟨hcons, hw_eq, by rw [hw_eq, dustCharSpeed_eq_dustCharVelRhs α u₀_xi ht_pos]⟩

/-- Chain-rule bridge from `IsDustVelocitySolution` to the characteristic ODE: along any curve
`x_curve` solving `x'(t) = dustCharSpeed α t (u t (x(t)))` on `[1, T]` with `x(1) = x_i`,
`u(t, x(t))` obeys the damping ODE, `t^{2α} u(t, x(t)) = u(1, x_i)`, and `x_curve` satisfies
`x'(t) = dustCharVelRhs α (u 1 x_i) t`. -/
theorem dustCharacteristic_of_isDustVelocitySolution (α T x_i : ℝ)
    (u : ℝ → ℝ → ℝ) (x_curve : ℝ → ℝ)
    (hu_diff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hu_sol : IsDustVelocitySolution α u) (hx_init : x_curve 1 = x_i)
    (hx_ode : ∀ t ∈ Set.Icc 1 T, HasDerivAt x_curve (dustCharSpeed α t (u t (x_curve t))) t)
    {t : ℝ} (ht : t ∈ Set.Icc 1 T) :
    HasDerivAt (fun s ↦ u s (x_curve s)) (dustDampingRhs α t (u t (x_curve t))) t ∧
      t ^ (2 * α) * u t (x_curve t) = u 1 x_i ∧
      u t (x_curve t) = u 1 x_i * t ^ (-2 * α) ∧
      HasDerivAt x_curve (dustCharVelRhs α (u 1 x_i) t) t := by
  have hw_ode : ∀ s ∈ Set.Icc 1 T,
      HasDerivAt (fun r ↦ u r (x_curve r)) (dustDampingRhs α s (u s (x_curve s))) s := by
    intro s hs
    have hmem : (s, x_curve s) ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) :=
      ⟨lt_of_lt_of_le zero_lt_one hs.1, trivial⟩
    have hL := (hu_diff.differentiableAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).hasFDerivAt
    set L := fderiv ℝ (Function.uncurry u) (s, x_curve s)
    have h_t_dir : HasDerivAt (fun r ↦ u r (x_curve s)) (L (1, 0)) s :=
      hL.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s (x_curve s))) rfl
    have h_x_dir : HasDerivAt (u s) (L (0, 1)) (x_curve s) :=
      hL.comp_hasDerivAt_of_eq (x_curve s)
        ((hasDerivAt_const (x_curve s) s).prodMk (hasDerivAt_id' (x_curve s))) rfl
    have hL10 := h_t_dir.unique (hu_sol s hs.1 (x_curve s))
    have hL01 : L (0, 1) = deriv (u s) (x_curve s) := h_x_dir.deriv.symm
    set c := dustCharSpeed α s (u s (x_curve s))
    have h_curve : HasDerivAt (fun r ↦ u r (x_curve r)) (L (1, c)) s :=
      hL.comp_hasDerivAt_of_eq s ((hasDerivAt_id' s).prodMk (hx_ode s hs)) rfl
    have hdecomp : ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hLc : L (1, c) = dustDampingRhs α s (u s (x_curve s)) := by
      rw [hdecomp, map_add, map_smul, smul_eq_mul, hL10, hL01]; ring
    exact hLc ▸ h_curve
  obtain ⟨hcons, hu_eq, hspeed⟩ := dustCharacteristic_conserved_velocity α (u 1 x_i) T
    (fun r ↦ u r (x_curve r)) (by rw [hx_init]) hw_ode ht
  exact ⟨hw_ode t ht, hcons, hu_eq, hspeed ▸ hx_ode t ht⟩

/-- Specialization of `dustCharacteristic_of_isDustVelocitySolution` to `C¹` velocity fields. -/
theorem dustCharacteristic_of_contDiff (α T x_i : ℝ) (u : ℝ → ℝ → ℝ) (x_curve : ℝ → ℝ)
    (hu_reg : ContDiff ℝ 1 (Function.uncurry u)) (hu_sol : IsDustVelocitySolution α u)
    (hx_init : x_curve 1 = x_i)
    (hx_ode : ∀ t ∈ Set.Icc 1 T, HasDerivAt x_curve (dustCharSpeed α t (u t (x_curve t))) t)
    {t : ℝ} (ht : t ∈ Set.Icc 1 T) :
    HasDerivAt (fun s ↦ u s (x_curve s)) (dustDampingRhs α t (u t (x_curve t))) t ∧
      t ^ (2 * α) * u t (x_curve t) = u 1 x_i ∧ u t (x_curve t) = u 1 x_i * t ^ (-2 * α) ∧
      HasDerivAt x_curve (dustCharVelRhs α (u 1 x_i) t) t := by
  exact dustCharacteristic_of_isDustVelocitySolution α T x_i u x_curve
    (hu_reg.differentiable one_ne_zero).differentiableOn hu_sol hx_init hx_ode ht

/-- Homogeneous tilted dust profiles `u(t, x) = c t^{-2α}` solve `IsDustVelocitySolution`. -/
theorem isDustVelocitySolution_homogeneous (α c : ℝ) :
    DifferentiableOn ℝ (Function.uncurry (fun t (_ : ℝ) ↦ c * t ^ (-2 * α)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      IsDustVelocitySolution α (fun t (_ : ℝ) ↦ c * t ^ (-2 * α)) := by
  refine ⟨fun p hp ↦ (DifferentiableAt.const_mul
    (differentiableAt_fst.rpow_const (Or.inl (hp.1 : 0 < p.1).ne')) c).differentiableWithinAt, ?_⟩
  rw [isDustVelocitySolution_iff]; intro t ht x
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpow_sub : t ^ (-2 * α - 1) = t ^ (-2 * α) * t⁻¹ := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one, div_eq_mul_inv]
  have heq : c * (-2 * α * t ^ (-2 * α - 1)) = dustDampingRhs α t (c * t ^ (-2 * α)) -
      dustCharSpeed α t (c * t ^ (-2 * α)) * deriv (fun _ : ℝ ↦ c * t ^ (-2 * α)) x := by
    rw [deriv_const, mul_zero, sub_zero, dustDampingRhs_apply, hpow_sub]; ring
  exact heq ▸ (Real.hasDerivAt_rpow_const (p := -2 * α) (Or.inl ht_pos.ne')).const_mul c

/-! ### Critical `α = 1/2` exact characteristics and enveloping curves -/

/-- Exact closed-form dust characteristic trajectory emanating from `x_i` at `t = 1` with initial
velocity `y = u₀(x_i)` for `α = 1/2`. -/
def dustExactCharHalf (x_i y t : ℝ) : ℝ :=
  x_i + 2 * y * Real.log ((Real.sqrt t + Real.sqrt (t + y ^ 2)) / (1 + Real.sqrt (1 + y ^ 2)))
theorem dustExactCharHalf_def : dustExactCharHalf = fun x_i y t ↦
    x_i + 2 * y * Real.log ((Real.sqrt t + Real.sqrt (t + y ^ 2)) /
      (1 + Real.sqrt (1 + y ^ 2))) := by rfl
@[simp, grind =] theorem dustExactCharHalf_apply (x_i y t : ℝ) : dustExactCharHalf x_i y t =
    x_i + 2 * y * Real.log ((Real.sqrt t + Real.sqrt (t + y ^ 2)) /
      (1 + Real.sqrt (1 + y ^ 2))) := by rfl
theorem dustExactCharHalf_one (x_i y : ℝ) : dustExactCharHalf x_i y 1 = x_i := by
  have hden : 1 + Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
  simp [dustExactCharHalf_apply, div_self hden]

/-- For every `t > 0`, `dustExactCharHalf x_i y` solves `x'(t) = dustCharVelRhs (1 / 2) y t`. -/
theorem hasDerivAt_dustExactCharHalf (x_i y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dustExactCharHalf x_i y) (dustCharVelRhs (1 / 2) y t) t := by
  have hty_pos : 0 < t + y ^ 2 := by positivity
  have hnum_pos : 0 < Real.sqrt t + Real.sqrt (t + y ^ 2) := by positivity
  have hden_pos : 0 < 1 + Real.sqrt (1 + y ^ 2) := by positivity
  have hquot_pos := div_pos hnum_pos hden_pos
  have hd_sqrt_ty :
      HasDerivAt (fun s ↦ Real.sqrt (s + y ^ 2)) (1 / (2 * Real.sqrt (t + y ^ 2)) * 1) t :=
    (Real.hasDerivAt_sqrt hty_pos.ne').comp t ((hasDerivAt_id' t).add_const (y ^ 2))
  have hd_quot := ((Real.hasDerivAt_sqrt ht.ne').add hd_sqrt_ty).div_const
    (1 + Real.sqrt (1 + y ^ 2))
  have hd_full := (hasDerivAt_const t x_i).add
    (((Real.hasDerivAt_log hquot_pos.ne').comp t hd_quot).const_mul (2 * y))
  have hderiv_eq :
      0 + 2 * y * (((Real.sqrt t + Real.sqrt (t + y ^ 2)) / (1 + Real.sqrt (1 + y ^ 2)))⁻¹ *
        ((1 / (2 * Real.sqrt t) + 1 / (2 * Real.sqrt (t + y ^ 2)) * 1) /
          (1 + Real.sqrt (1 + y ^ 2)))) = dustCharVelRhs (1 / 2) y t := by
    have hrpow : t ^ (-2 * (1 / 2 : ℝ)) = t⁻¹ := by norm_num; exact Real.rpow_neg_one t
    have hrad_eq : 1 + t⁻¹ * y ^ 2 = (t + y ^ 2) / t := by field_simp [ht.ne']
    rw [dustCharVelRhs_apply, hrpow, hrad_eq, Real.sqrt_div hty_pos.le]
    field_simp [(Real.sqrt_pos.mpr ht).ne', (Real.sqrt_pos.mpr hty_pos).ne',
      hnum_pos.ne', hden_pos.ne', ht.ne']
    rw [Real.sq_sqrt ht.le]; ring
  rw [dustExactCharHalf_def, ← hderiv_eq]; exact hd_full

/-- Uniqueness of the `α = 1/2` characteristic trajectory on `[1, T]`. -/
theorem eq_dustExactCharHalf_of_hasDerivAt (x_i y T : ℝ) (x_curve : ℝ → ℝ) (hx1 : x_curve 1 = x_i)
    (hx_ode : ∀ t ∈ Set.Icc 1 T, HasDerivAt x_curve (dustCharVelRhs (1 / 2) y t) t)
    {t : ℝ} (ht : t ∈ Set.Icc 1 T) : x_curve t = dustExactCharHalf x_i y t := by
  have hdiff : ∀ s ∈ Set.Icc 1 T, HasDerivAt (fun r ↦ x_curve r - dustExactCharHalf x_i y r) 0 s :=
    fun s hs ↦ by
      have h := (hx_ode s hs).sub (hasDerivAt_dustExactCharHalf x_i y (zero_lt_one.trans_le hs.1))
      rwa [sub_self] at h
  have hzero := eq_of_hasDerivAt_zero_on_Icc hdiff ht
  rw [hx1, dustExactCharHalf_one, sub_self] at hzero; exact sub_eq_zero.mp hzero

/-- Logarithmic upper enveloping curve `γ_i^+(t) = y log t + x_i` for `α = 1/2`. -/
def dustUpperCurve (x_i y t : ℝ) : ℝ := y * Real.log t + x_i
theorem dustUpperCurve_def : dustUpperCurve = fun x_i y t ↦ y * Real.log t + x_i := by rfl
@[simp, grind =] theorem dustUpperCurve_apply (x_i y t : ℝ) :
    dustUpperCurve x_i y t = y * Real.log t + x_i := by rfl

/-- Asymptotic envelope offset `m(y) = |2 y log(2 y^{-2} (-1 + √(y² + 1)))|`. -/
def dustOffsetM (y : ℝ) : ℝ :=
  |2 * y * Real.log (2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1)))|
theorem dustOffsetM_def : dustOffsetM = fun y ↦
    |2 * y * Real.log (2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1)))| := by rfl
@[simp, grind =] theorem dustOffsetM_apply (y : ℝ) : dustOffsetM y =
    |2 * y * Real.log (2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1)))| := by rfl

/-- Logarithmic lower enveloping curve `γ_i^-(t) = γ_i^+(t) - m(y)` for `α = 1/2`. -/
def dustLowerCurve (x_i y t : ℝ) : ℝ := dustUpperCurve x_i y t - dustOffsetM y
theorem dustLowerCurve_def :
    dustLowerCurve = fun x_i y t ↦ dustUpperCurve x_i y t - dustOffsetM y := by rfl
@[simp, grind =] theorem dustLowerCurve_apply (x_i y t : ℝ) :
    dustLowerCurve x_i y t = dustUpperCurve x_i y t - dustOffsetM y := by rfl

private lemma dustOffsetArg_eq_two_div {y : ℝ} (hy : 0 < y) :
    2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1)) = 2 / (1 + Real.sqrt (y ^ 2 + 1)) := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hden_ne : 1 + Real.sqrt (y ^ 2 + 1) ≠ 0 := by positivity
  have hrpow : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    have h2 : (-2 : ℝ) = ((-2 : ℤ) : ℝ) := by norm_num
    rw [h2, Real.rpow_intCast, zpow_neg, zpow_two, sq]
  have hconj : (-1 + Real.sqrt (y ^ 2 + 1)) * (1 + Real.sqrt (y ^ 2 + 1)) = y ^ 2 := by
    linarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ y ^ 2 + 1)]
  rw [hrpow, eq_div_iff hden_ne]
  calc 2 * (y ^ 2)⁻¹ * (-1 + Real.sqrt (y ^ 2 + 1)) * (1 + Real.sqrt (y ^ 2 + 1))
      = 2 * (y ^ 2)⁻¹ * ((-1 + Real.sqrt (y ^ 2 + 1)) * (1 + Real.sqrt (y ^ 2 + 1))) := by ring
    _ = 2 * (y ^ 2)⁻¹ * y ^ 2 := by rw [hconj]
    _ = 2 := by field_simp [hy_ne]

private lemma dustOffsetLog_neg {y : ℝ} (hy : 0 < y) :
    Real.log (2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1))) < 0 := by
  have hgt1 : 1 < Real.sqrt (y ^ 2 + 1) := (Real.lt_sqrt zero_le_one).mpr (by nlinarith)
  rw [dustOffsetArg_eq_two_div hy]
  exact Real.log_neg (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))

/-- Sign-resolved formula for `dustOffsetM y` when `y > 0`. -/
theorem dustOffsetM_eq_neg_two_mul_log {y : ℝ} (hy : 0 < y) :
    dustOffsetM y = -2 * y * Real.log (2 * y ^ (-2 : ℝ) * (-1 + Real.sqrt (y ^ 2 + 1))) := by
  have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * y) (dustOffsetLog_neg hy)
  rw [dustOffsetM_apply, abs_of_neg hneg]; ring

/-- Strict positivity `0 < m(y)` for `y > 0`. -/
theorem dustOffsetM_pos {y : ℝ} (hy : 0 < y) : 0 < dustOffsetM y := by
  have hlog := dustOffsetLog_neg hy
  rw [dustOffsetM_eq_neg_two_mul_log hy]; nlinarith

private lemma dustExactCharHalf_eq_upper_add (x_i : ℝ) {y t : ℝ} (ht : 0 < t) :
    dustExactCharHalf x_i y t = dustUpperCurve x_i y t +
      2 * y * Real.log ((1 + Real.sqrt (1 + y ^ 2 / t)) / (1 + Real.sqrt (1 + y ^ 2))) := by
  have hfactor : Real.sqrt (t + y ^ 2) = Real.sqrt t * Real.sqrt (1 + y ^ 2 / t) := by
    have heq : t + y ^ 2 = t * (1 + y ^ 2 / t) := by field_simp [ht.ne']
    rw [heq, Real.sqrt_mul ht.le]
  have hquot : (Real.sqrt t + Real.sqrt (t + y ^ 2)) / (1 + Real.sqrt (1 + y ^ 2)) =
      Real.sqrt t * ((1 + Real.sqrt (1 + y ^ 2 / t)) / (1 + Real.sqrt (1 + y ^ 2))) := by
    rw [hfactor]; ring
  have hinner : (1 + Real.sqrt (1 + y ^ 2 / t)) / (1 + Real.sqrt (1 + y ^ 2)) ≠ 0 := by positivity
  rw [dustExactCharHalf_apply, dustUpperCurve_apply, hquot,
    Real.log_mul (Real.sqrt_pos.mpr ht).ne' hinner, Real.log_sqrt ht.le]; ring

/-- Strict upper bound `x^i(t) < γ_i^+(t)` for `y > 0` and `t > 1`. -/
theorem dustExactCharHalf_lt_dustUpperCurve (x_i : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 1 < t) :
    dustExactCharHalf x_i y t < dustUpperCurve x_i y t := by
  rw [dustExactCharHalf_eq_upper_add x_i (zero_lt_one.trans ht)]
  have hsqrt_lt : Real.sqrt (1 + y ^ 2 / t) < Real.sqrt (1 + y ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith [div_lt_self (sq_pos_of_pos hy) ht])
  have hquot_lt1 : (1 + Real.sqrt (1 + y ^ 2 / t)) / (1 + Real.sqrt (1 + y ^ 2)) < 1 :=
    (div_lt_one (by positivity)).mpr (by linarith)
  linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 2 * y)
    (Real.log_neg (by positivity) hquot_lt1)]

/-- Strict lower bound `γ_i^-(t) < x^i(t)` for `y > 0` and `t > 0`. -/
theorem dustLowerCurve_lt_dustExactCharHalf (x_i : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    dustLowerCurve x_i y t < dustExactCharHalf x_i y t := by
  rw [dustLowerCurve_apply, dustOffsetM_eq_neg_two_mul_log hy,
    dustExactCharHalf_eq_upper_add x_i ht, dustOffsetArg_eq_two_div hy]
  have h1_lt : 1 < Real.sqrt (1 + y ^ 2 / t) :=
    (Real.lt_sqrt zero_le_one).mpr (by linarith [div_pos (sq_pos_of_pos hy) ht])
  have hden_eq : 1 + Real.sqrt (y ^ 2 + 1) = 1 + Real.sqrt (1 + y ^ 2) := by ring_nf
  rw [hden_eq]
  have hlog_lt := Real.log_lt_log (by positivity) (div_lt_div_of_pos_right
    (by linarith : (2 : ℝ) < 1 + Real.sqrt (1 + y ^ 2 / t))
    (by positivity : 0 < 1 + Real.sqrt (1 + y ^ 2)))
  nlinarith

/-- Non-strict lower bound `γ_i^-(t) ≤ x^i(t)` for `y > 0` and `t > 0`. -/
theorem dustLowerCurve_le_dustExactCharHalf (x_i : ℝ) {y t : ℝ} (hy : 0 < y) (ht : 0 < t) :
    dustLowerCurve x_i y t ≤ dustExactCharHalf x_i y t := by
  exact (dustLowerCurve_lt_dustExactCharHalf x_i hy ht).le

/-- Initial velocity difference `Δ(u₀) = u₀(x₂) - u₀(x₁)` between `x₁` and `x₂`. -/
def dustVelDelta (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ := u₀ x₂ - u₀ x₁
theorem dustVelDelta_def : dustVelDelta = fun u₀ x₁ x₂ ↦ u₀ x₂ - u₀ x₁ := by rfl
@[simp, grind =] theorem dustVelDelta_apply (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    dustVelDelta u₀ x₁ x₂ = u₀ x₂ - u₀ x₁ := by rfl

/-- Explicit upper bound `T_+` on the shock formation time for `α = 1/2` relativistic dust. -/
def dustBreakingTimeHalf (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  Real.exp (-(x₂ - x₁) / dustVelDelta u₀ x₁ x₂) *
    Real.exp (dustOffsetM (u₀ x₁) / (-dustVelDelta u₀ x₁ x₂))
theorem dustBreakingTimeHalf_def : dustBreakingTimeHalf = fun u₀ x₁ x₂ ↦
    Real.exp (-(x₂ - x₁) / dustVelDelta u₀ x₁ x₂) *
      Real.exp (dustOffsetM (u₀ x₁) / (-dustVelDelta u₀ x₁ x₂)) := by rfl
@[simp, grind =] theorem dustBreakingTimeHalf_apply (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    dustBreakingTimeHalf u₀ x₁ x₂ = Real.exp (-(x₂ - x₁) / dustVelDelta u₀ x₁ x₂) *
      Real.exp (dustOffsetM (u₀ x₁) / (-dustVelDelta u₀ x₁ x₂)) := by rfl

/-- For `x₁ < x₂` and `u₀(x₁) > u₀(x₂)` with `u₀(x₁) > 0`, `1 < T_+`. -/
theorem one_lt_dustBreakingTimeHalf (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (hu₁ : 0 < u₀ x₁) (hu₁₂ : u₀ x₂ < u₀ x₁) :
    1 < dustBreakingTimeHalf u₀ x₁ x₂ := by
  rw [dustBreakingTimeHalf_apply, ← Real.exp_add]
  have hneg : 0 < -dustVelDelta u₀ x₁ x₂ := by rw [dustVelDelta_apply]; linarith
  have hpos1 : 0 < -(x₂ - x₁) / dustVelDelta u₀ x₁ x₂ := by
    rw [neg_div, ← div_neg]; exact div_pos (sub_pos.mpr hx) hneg
  exact Real.one_lt_exp_iff.mpr (add_pos hpos1 (div_pos (dustOffsetM_pos hu₁) hneg))

/-- The enveloping curves `γ₁^-` and `γ₂^+` intersect at `T_+ = dustBreakingTimeHalf`. -/
theorem dustLowerCurve_eq_dustUpperCurve_at_breakingTime (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hu₁₂ : u₀ x₂ < u₀ x₁) :
    dustLowerCurve x₁ (u₀ x₁) (dustBreakingTimeHalf u₀ x₁ x₂) =
      dustUpperCurve x₂ (u₀ x₂) (dustBreakingTimeHalf u₀ x₁ x₂) := by
  have hne : dustVelDelta u₀ x₁ x₂ ≠ 0 := by rw [dustVelDelta_apply]; linarith
  have hlog : Real.log (dustBreakingTimeHalf u₀ x₁ x₂) =
      -(x₂ - x₁) / dustVelDelta u₀ x₁ x₂ + dustOffsetM (u₀ x₁) / (-dustVelDelta u₀ x₁ x₂) := by
    rw [dustBreakingTimeHalf_apply, ← Real.exp_add, Real.log_exp]
  rw [dustLowerCurve_apply, dustUpperCurve_apply, dustUpperCurve_apply, hlog]
  rw [dustVelDelta_apply] at hne ⊢; field_simp [hne]; ring

/-- For `x₁ < x₂` and `u₀(x₁) > u₀(x₂) > 0`, `α = 1/2` characteristics meet in `(1, T_+)`. -/
theorem exists_dust_characteristic_intersection_half (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (hu₂ : 0 < u₀ x₂) (hu₁₂ : u₀ x₂ < u₀ x₁) :
    ∃ t_star ∈ Set.Ioo 1 (dustBreakingTimeHalf u₀ x₁ x₂),
      dustExactCharHalf x₁ (u₀ x₁) t_star = dustExactCharHalf x₂ (u₀ x₂) t_star := by
  have hu₁ : 0 < u₀ x₁ := hu₂.trans hu₁₂
  set T := dustBreakingTimeHalf u₀ x₁ x₂
  have hT : 1 < T := one_lt_dustBreakingTimeHalf u₀ hx hu₁ hu₁₂
  let d : ℝ → ℝ := fun t ↦ dustExactCharHalf x₂ (u₀ x₂) t - dustExactCharHalf x₁ (u₀ x₁) t
  have hd_cont : ContinuousOn d (Set.Icc 1 T) := fun t ht ↦
    ((hasDerivAt_dustExactCharHalf x₂ (u₀ x₂) (lt_of_lt_of_le zero_lt_one ht.1)).sub
      (hasDerivAt_dustExactCharHalf x₁ (u₀ x₁)
        (lt_of_lt_of_le zero_lt_one ht.1))).continuousAt.continuousWithinAt
  have hd1 : 0 < d 1 := by simp only [d, dustExactCharHalf_one]; linarith
  have hdT : d T < 0 := by
    linarith [dustExactCharHalf_lt_dustUpperCurve x₂ hu₂ hT,
      dustLowerCurve_lt_dustExactCharHalf x₁ hu₁ (zero_lt_one.trans hT),
      dustLowerCurve_eq_dustUpperCurve_at_breakingTime u₀ hu₁₂, show d T =
        dustExactCharHalf x₂ (u₀ x₂) T - dustExactCharHalf x₁ (u₀ x₁) T from rfl]
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc' hT.le hd_cont ⟨hdT.le, hd1.le⟩
  have ht_ne1 : t_star ≠ 1 := by rintro rfl; linarith
  have ht_neT : t_star ≠ T := by rintro rfl; linarith
  exact ⟨t_star, ⟨lt_of_le_of_ne ht_mem.1 ht_ne1.symm, lt_of_le_of_ne ht_mem.2 ht_neT⟩,
    (sub_eq_zero.mp ht_zero).symm⟩

/-- Finite-time shock-formation obstruction for smooth `α = 1/2` solutions of the dust PDE. -/
theorem not_exists_dust_characteristics_half (u : ℝ → ℝ → ℝ) {x₁ x₂ : ℝ}
    (hu_diff : DifferentiableOn ℝ (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    (hu_sol : IsDustVelocitySolution (1 / 2) u)
    (hx : x₁ < x₂) (hu₂ : 0 < u 1 x₂) (hu₁₂ : u 1 x₂ < u 1 x₁) :
    ¬ ∃ x₁_curve x₂_curve : ℝ → ℝ, x₁_curve 1 = x₁ ∧ x₂_curve 1 = x₂ ∧
        (∀ t ∈ Set.Icc 1 (dustBreakingTimeHalf (u 1) x₁ x₂),
          HasDerivAt x₁_curve (dustCharSpeed (1 / 2) t (u t (x₁_curve t))) t) ∧
        (∀ t ∈ Set.Icc 1 (dustBreakingTimeHalf (u 1) x₁ x₂),
          HasDerivAt x₂_curve (dustCharSpeed (1 / 2) t (u t (x₂_curve t))) t) := by
  rintro ⟨x₁_curve, x₂_curve, hx₁_1, hx₂_1, hx₁_ode, hx₂_ode⟩
  set T := dustBreakingTimeHalf (u 1) x₁ x₂
  obtain ⟨t_star, ht_oo, hmeet⟩ := exists_dust_characteristic_intersection_half (u 1) hx hu₂ hu₁₂
  have ht_cc : t_star ∈ Set.Icc 1 T := ⟨ht_oo.1.le, ht_oo.2.le⟩
  have h_char (xi : ℝ) (xc : ℝ → ℝ) (h1 : xc 1 = xi)
      (hode : ∀ t ∈ Set.Icc 1 T, HasDerivAt xc (dustCharSpeed (1 / 2) t (u t (xc t))) t) :
      xc t_star = dustExactCharHalf xi (u 1 xi) t_star ∧
        t_star ^ (2 * (1 / 2 : ℝ)) * u t_star (xc t_star) = u 1 xi :=
    ⟨eq_dustExactCharHalf_of_hasDerivAt xi (u 1 xi) T xc h1 (fun s hs ↦
      (dustCharacteristic_of_isDustVelocitySolution (1 / 2) T xi u xc
        hu_diff hu_sol h1 hode hs).2.2.2) ht_cc,
      (dustCharacteristic_of_isDustVelocitySolution (1 / 2) T xi u xc
        hu_diff hu_sol h1 hode ht_cc).2.1⟩
  obtain ⟨heq₁, hcons₁⟩ := h_char x₁ x₁_curve hx₁_1 hx₁_ode
  obtain ⟨heq₂, hcons₂⟩ := h_char x₂ x₂_curve hx₂_1 hx₂_ode
  have hcurve_eq : x₁_curve t_star = x₂_curve t_star := by rw [heq₁, heq₂, hmeet]
  rw [hcurve_eq] at hcons₁; linarith

/-- Small-amplitude limit `exp(m(λ u₀(x₁)) / (-Δ(λ u₀))) → 1` as `λ → 0⁺`. -/
theorem tendsto_dustBreakingTimeCorrection_smallAmplitude (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hu₁ : 0 < u₀ x₁) (hu₁₂ : u₀ x₂ < u₀ x₁) :
    Filter.Tendsto (fun lam : ℝ ↦ Real.exp (dustOffsetM (lam * u₀ x₁) /
      (-dustVelDelta (fun x ↦ lam * u₀ x) x₁ x₂))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  set y₁ := u₀ x₁; set δ := u₀ x₁ - u₀ x₂
  have hδ : 0 < δ := sub_pos.mpr hu₁₂
  let g : ℝ → ℝ := fun lam ↦
    Real.exp ((-2 * y₁ * Real.log (2 / (1 + Real.sqrt ((lam * y₁) ^ 2 + 1)))) / δ)
  have hg_cont : ContinuousAt g 0 := by
    have hrad : ContinuousAt (fun lam : ℝ ↦ (lam * y₁) ^ 2 + 1) 0 := by fun_prop
    have hquot : ContinuousAt (fun lam : ℝ ↦ 2 / (1 + Real.sqrt ((lam * y₁) ^ 2 + 1))) 0 :=
      continuousAt_const.div (continuousAt_const.add hrad.sqrt) (by positivity)
    exact Real.continuous_exp.continuousAt.comp
      ((continuousAt_const.mul (hquot.log (by positivity))).div_const δ)
  have hg0 : g 0 = 1 := by norm_num [g]
  refine (hg0 ▸ hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hly_pos : 0 < lam * y₁ := mul_pos hlam hu₁
  have hdelta : -dustVelDelta (fun x ↦ lam * u₀ x) x₁ x₂ = lam * δ := by
    simp only [dustVelDelta_apply, δ]; ring
  simp only [g]
  rw [dustOffsetM_eq_neg_two_mul_log hly_pos, dustOffsetArg_eq_two_div hly_pos, hdelta]
  congr 1; field_simp [hlam.ne', hδ.ne']

/-! ### Subcritical `0 < α < 1/2` characteristic bounds and intersection -/

private lemma relativistic_speed_sub_ge {z₁ z₂ : ℝ} (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) :
    (z₁ - z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) ≤
      z₁ / Real.sqrt (1 + z₁ ^ 2) - z₂ / Real.sqrt (1 + z₂ ^ 2) := by
  set f₁ := z₁ / Real.sqrt (1 + z₁ ^ 2); set f₂ := z₂ / Real.sqrt (1 + z₂ ^ 2)
  have hz₁ : 0 < z₁ := hz₂.trans hz₁₂
  have hsum_pos : 0 < f₁ + f₂ := add_pos (div_pos hz₁ (by positivity)) (div_pos hz₂ (by positivity))
  have hf₁_le : f₁ ≤ z₁ :=
    div_le_self hz₁.le ((Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith))
  have hf₂_le : f₂ ≤ z₂ :=
    div_le_self hz₂.le ((Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith))
  have hsq_diff : f₁ ^ 2 - f₂ ^ 2 = (z₁ ^ 2 - z₂ ^ 2) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2)) := by
    simp only [f₁, f₂, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + z₁ ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + z₂ ^ 2)]; field_simp; ring
  have h1 : (f₁ - f₂) * (f₁ + f₂) = f₁ ^ 2 - f₂ ^ 2 := by ring
  have hfactor : f₁ - f₂ =
      ((z₁ - z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2))) * ((z₁ + z₂) / (f₁ + f₂)) := by
    calc f₁ - f₂
        = (f₁ ^ 2 - f₂ ^ 2) / (f₁ + f₂) := by rw [← h1, mul_div_cancel_right₀ _ hsum_pos.ne']
      _ = ((z₁ ^ 2 - z₂ ^ 2) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2))) / (f₁ + f₂) := by rw [hsq_diff]
      _ = ((z₁ - z₂) / ((1 + z₁ ^ 2) * (1 + z₂ ^ 2))) * ((z₁ + z₂) / (f₁ + f₂)) := by ring
  rw [hfactor]
  exact le_mul_of_one_le_right (div_nonneg (sub_nonneg.mpr hz₁₂.le) (by positivity))
    ((one_le_div hsum_pos).mpr (by linarith))

/-- Lower bound on the characteristic velocity difference for `α > 0`, `y₁ > y₂ > 0`, and `t ≥ 1`:
`dustCharVelRhs α y₁ t - dustCharVelRhs α y₂ t ≥ ((y₁ - y₂) / ((1 + y₁²)(1 + y₂²))) t^{-2α}`. -/
theorem dustCharVelRhs_sub_ge {α y₁ y₂ t : ℝ}
    (hα : 0 < α) (hy₂ : 0 < y₂) (hy₁₂ : y₂ < y₁) (ht : 1 ≤ t) :
    ((y₁ - y₂) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))) * t ^ (-2 * α) ≤
      dustCharVelRhs α y₁ t - dustCharVelRhs α y₂ t := by
  have hy₁ : 0 < y₁ := hy₂.trans hy₁₂
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hrpow_pos : 0 < t ^ (-α) := Real.rpow_pos_of_pos ht_pos (-α)
  have hrpow_le1 : t ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hrpow_sq : t ^ (-α) * t ^ (-α) = t ^ (-2 * α) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  set z₁ := y₁ * t ^ (-α); set z₂ := y₂ * t ^ (-α)
  have hz₂ : 0 < z₂ := mul_pos hy₂ hrpow_pos
  have hz₁₂ : z₂ < z₁ := mul_lt_mul_of_pos_right hy₁₂ hrpow_pos
  have hsq1 : z₁ ^ 2 ≤ y₁ ^ 2 := sq_le_sq' (by linarith) (mul_le_of_le_one_right hy₁.le hrpow_le1)
  have hsq2 : z₂ ^ 2 ≤ y₂ ^ 2 := sq_le_sq' (by linarith) (mul_le_of_le_one_right hy₂.le hrpow_le1)
  have hden_le : (1 + z₁ ^ 2) * (1 + z₂ ^ 2) ≤ (1 + y₁ ^ 2) * (1 + y₂ ^ 2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hrew (y : ℝ) : dustCharVelRhs α y t =
      t ^ (-α) * ((y * t ^ (-α)) / Real.sqrt (1 + (y * t ^ (-α)) ^ 2)) := by
    rw [dustCharVelRhs_apply]
    have hnum : y * t ^ (-2 * α) = t ^ (-α) * (y * t ^ (-α)) := by rw [← hrpow_sq]; ring
    have hrad : t ^ (-2 * α) * y ^ 2 = (y * t ^ (-α)) ^ 2 := by rw [← hrpow_sq]; ring
    rw [hnum, hrad, mul_div_assoc]
  rw [hrew y₁, hrew y₂, ← mul_sub]
  have hdiv_le := div_le_div_of_nonneg_left (sub_nonneg.mpr hz₁₂.le) (by positivity) hden_le
  have hstep := mul_le_mul_of_nonneg_left
    (hdiv_le.trans (relativistic_speed_sub_ge hz₂ hz₁₂)) hrpow_pos.le
  have heq : (y₁ - y₂) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2)) * t ^ (-2 * α) =
      t ^ (-α) * ((z₁ - z₂) / ((1 + y₁ ^ 2) * (1 + y₂ ^ 2))) := by
    simp only [z₁, z₂, ← hrpow_sq]; ring
  exact heq ▸ hstep

private lemma hasDerivAt_subcriticalModel {α s : ℝ} (c : ℝ) (hα : α < 1 / 2) (hs : 0 < s) :
    HasDerivAt (fun r ↦ c * ((r ^ (1 - 2 * α) - 1) / (1 - 2 * α))) (c * s ^ (-2 * α)) s := by
  have h12 : (1 - 2 * α) ≠ 0 := by linarith
  have hrpow : HasDerivAt (fun r ↦ r ^ (1 - 2 * α)) ((1 - 2 * α) * s ^ (-2 * α)) s := by
    have hexp : (1 - 2 * α) - 1 = -2 * α := by ring
    rw [← hexp]; exact Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hd_eq : c * ((1 - 2 * α) * s ^ (-2 * α) / (1 - 2 * α)) = c * s ^ (-2 * α) := by
    field_simp [h12]
  exact hd_eq ▸ (((hrpow.sub_const 1).div_const (1 - 2 * α)).const_mul c)

/-- Algebraic upper enveloping curve `γ_i^+(t) = x_i + y (t^{1 - 2α} - 1) / (1 - 2α)` for
subcritical `0 < α < 1/2` dust characteristics. -/
def dustSubcriticalUpperCurve (α x_i y t : ℝ) : ℝ :=
  x_i + y * ((t ^ (1 - 2 * α) - 1) / (1 - 2 * α))
theorem dustSubcriticalUpperCurve_def : dustSubcriticalUpperCurve = fun α x_i y t ↦
    x_i + y * ((t ^ (1 - 2 * α) - 1) / (1 - 2 * α)) := by rfl
@[simp, grind =] theorem dustSubcriticalUpperCurve_apply (α x_i y t : ℝ) :
    dustSubcriticalUpperCurve α x_i y t = x_i + y * ((t ^ (1 - 2 * α) - 1) / (1 - 2 * α)) := by rfl

/-- For `α < 1/2`, `y > 0`, and `T > 1`, any characteristic `x_curve` starting at `x_i` is strictly
bounded above at `T` by `dustSubcriticalUpperCurve α x_i y T`. -/
theorem lt_dustSubcriticalUpperCurve_of_hasDerivAt {α x_i y T : ℝ}
    (hα_half : α < 1 / 2) (hy : 0 < y) (hT : 1 < T) (x_curve : ℝ → ℝ) (hx1 : x_curve 1 = x_i)
    (hx_ode : ∀ t ∈ Set.Icc 1 T, HasDerivAt x_curve (dustCharVelRhs α y t) t) :
    x_curve T < dustSubcriticalUpperCurve α x_i y T := by
  let f : ℝ → ℝ := fun t ↦ dustSubcriticalUpperCurve α x_i y t - x_curve t
  let f' : ℝ → ℝ := fun t ↦ y * t ^ (-2 * α) - dustCharVelRhs α y t
  have hf_deriv : ∀ s ∈ Set.Icc 1 T, HasDerivAt f (f' s) s := by
    intro s hs
    have hupper : HasDerivAt (dustSubcriticalUpperCurve α x_i y) (y * s ^ (-2 * α)) s := by
      have h2 := (hasDerivAt_const s x_i).add
        (hasDerivAt_subcriticalModel y hα_half (lt_of_lt_of_le zero_lt_one hs.1))
      rw [zero_add] at h2
      rw [dustSubcriticalUpperCurve_def]; exact h2
    exact hupper.sub (hx_ode s hs)
  have hf'_pos : ∀ s ∈ Set.Ioo 1 T, 0 < f' s := by
    intro s hs
    have hrpow_pos : 0 < s ^ (-2 * α) := Real.rpow_pos_of_pos (zero_lt_one.trans hs.1) (-2 * α)
    have hpos : 0 < s ^ (-2 * α) * y ^ 2 := mul_pos hrpow_pos (sq_pos_of_pos hy)
    have hlt : dustCharVelRhs α y s < y * s ^ (-2 * α) := by
      rw [dustCharVelRhs_apply]
      exact div_lt_self (mul_pos hy hrpow_pos) ((Real.lt_sqrt zero_le_one).mpr (by linarith))
    simp only [f']; linarith
  have hlt := lt_of_hasDerivAt_pos_on_Icc hT hf_deriv hf'_pos
  have hf1 : f 1 = 0 := by simp [f, dustSubcriticalUpperCurve_apply, hx1]
  rw [hf1] at hlt; exact sub_pos.mp hlt

/-- Explicit upper bound on the characteristic intersection time for subcritical `0 < α < 1/2`
relativistic dust. -/
def dustBreakingTimeSubcritical (α : ℝ) (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (1 + 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) /
    (u₀ x₁ - u₀ x₂)) ^ ((1 - 2 * α)⁻¹)
theorem dustBreakingTimeSubcritical_def : dustBreakingTimeSubcritical = fun α u₀ x₁ x₂ ↦
    (1 + 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) /
      (u₀ x₁ - u₀ x₂)) ^ ((1 - 2 * α)⁻¹) := by rfl
@[simp, grind =] theorem dustBreakingTimeSubcritical_apply (α : ℝ) (u₀ : ℝ → ℝ) (x₁ x₂ : ℝ) :
    dustBreakingTimeSubcritical α u₀ x₁ x₂ =
      (1 + 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) /
        (u₀ x₁ - u₀ x₂)) ^ ((1 - 2 * α)⁻¹) := by rfl

/-- For `α < 1/2`, `x₁ < x₂`, and `u₀(x₁) > u₀(x₂)`, `1 < dustBreakingTimeSubcritical`. -/
theorem one_lt_dustBreakingTimeSubcritical {α : ℝ} (hα_half : α < 1 / 2)
    (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ} (hx : x₁ < x₂) (hu₁₂ : u₀ x₂ < u₀ x₁) :
    1 < dustBreakingTimeSubcritical α u₀ x₁ x₂ := by
  have h12 : 0 < 1 - 2 * α := by linarith
  have hterm_pos :
      0 < 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) / (u₀ x₁ - u₀ x₂) :=
    div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hx)) (by positivity)) (sub_pos.mpr hu₁₂)
  rw [dustBreakingTimeSubcritical_apply]
  exact Real.one_lt_rpow (by linarith) (inv_pos.mpr h12)

/-- Subcritical `0 < α < 1/2` dust characteristic intersection: for `x₁ < x₂` and
`u₀(x₁) > u₀(x₂) > 0`, any pair of characteristic trajectories from `x₁, x₂` intersects at some
`t_* ∈ (1, dustBreakingTimeSubcritical α u₀ x₁ x₂)`. -/
theorem exists_dust_characteristic_intersection_subcritical {α : ℝ}
    (hα₀ : 0 < α) (hα_half : α < 1 / 2) (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (hu₂ : 0 < u₀ x₂) (hu₁₂ : u₀ x₂ < u₀ x₁) (x₁_curve x₂_curve : ℝ → ℝ)
    (hx₁_init : x₁_curve 1 = x₁) (hx₂_init : x₂_curve 1 = x₂)
    (hx₁_ode : ∀ t ∈ Set.Icc 1 (dustBreakingTimeSubcritical α u₀ x₁ x₂),
      HasDerivAt x₁_curve (dustCharVelRhs α (u₀ x₁) t) t)
    (hx₂_ode : ∀ t ∈ Set.Icc 1 (dustBreakingTimeSubcritical α u₀ x₁ x₂),
      HasDerivAt x₂_curve (dustCharVelRhs α (u₀ x₂) t) t) :
    ∃ t_star ∈ Set.Ioo 1 (dustBreakingTimeSubcritical α u₀ x₁ x₂),
      x₁_curve t_star = x₂_curve t_star := by
  set T := dustBreakingTimeSubcritical α u₀ x₁ x₂
  have hT : 1 < T := one_lt_dustBreakingTimeSubcritical hα_half u₀ hx hu₁₂
  have h12 : 0 < 1 - 2 * α := by linarith
  set c := (u₀ x₁ - u₀ x₂) / ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2))
  let g : ℝ → ℝ := fun t ↦ (x₁_curve t - x₂_curve t) - c * ((t ^ (1 - 2 * α) - 1) / (1 - 2 * α))
  let g' : ℝ → ℝ := fun t ↦
    (dustCharVelRhs α (u₀ x₁) t - dustCharVelRhs α (u₀ x₂) t) - c * t ^ (-2 * α)
  have hg_deriv : ∀ s ∈ Set.Icc 1 T, HasDerivAt g (g' s) s := fun s hs ↦
    ((hx₁_ode s hs).sub (hx₂_ode s hs)).sub
      (hasDerivAt_subcriticalModel c hα_half (lt_of_lt_of_le zero_lt_one hs.1))
  have hg_le := le_of_hasDerivAt_nonneg_on_Icc hT.le hg_deriv fun s hs ↦
    sub_nonneg.mpr (dustCharVelRhs_sub_ge hα₀ hu₂ hu₁₂ hs.1.le)
  have hg1 : g 1 = x₁ - x₂ := by simp [g, hx₁_init, hx₂_init]
  have hT_pow : T ^ (1 - 2 * α) =
      1 + 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) / (u₀ x₁ - u₀ x₂) := by
    have hquot_pos : 0 < 2 * (1 - 2 * α) * (x₂ - x₁) * ((1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2)) /
        (u₀ x₁ - u₀ x₂) := div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hx))
          (by positivity)) (sub_pos.mpr hu₁₂)
    simp only [T, dustBreakingTimeSubcritical_apply]
    rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ h12.ne', Real.rpow_one]
  have hmodel_T : c * ((T ^ (1 - 2 * α) - 1) / (1 - 2 * α)) = 2 * (x₂ - x₁) := by
    have hu_ne : u₀ x₁ - u₀ x₂ ≠ 0 := (sub_pos.mpr hu₁₂).ne'
    have hden_ne : (1 + u₀ x₁ ^ 2) * (1 + u₀ x₂ ^ 2) ≠ 0 := by positivity
    rw [hT_pow]; simp only [c]; field_simp [h12.ne', hu_ne, hden_ne]; ring
  have hgT : g T = (x₁_curve T - x₂_curve T) - 2 * (x₂ - x₁) := by simp only [g, hmodel_T]
  let d : ℝ → ℝ := fun t ↦ x₂_curve t - x₁_curve t
  have hd_cont : ContinuousOn d (Set.Icc 1 T) := fun s hs ↦
    ((hx₂_ode s hs).sub (hx₁_ode s hs)).continuousAt.continuousWithinAt
  have hd1 : 0 < d 1 := by simp only [d, hx₁_init, hx₂_init]; linarith
  have hdT : d T < 0 := by simp only [d]; linarith
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc' hT.le hd_cont ⟨hdT.le, hd1.le⟩
  have ht_ne1 : t_star ≠ 1 := by rintro rfl; linarith
  have ht_neT : t_star ≠ T := by rintro rfl; linarith
  exact ⟨t_star, ⟨lt_of_le_of_ne ht_mem.1 ht_ne1.symm, lt_of_le_of_ne ht_mem.2 ht_neT⟩,
    (sub_eq_zero.mp ht_zero).symm⟩

/-- Existence of a smooth characteristic trajectory on `(0, ∞)` emanating from `x_i` at `t = 1`. -/
theorem exists_dust_characteristic_traj (α x_i y : ℝ) :
    ∃ x_curve : ℝ → ℝ, x_curve 1 = x_i ∧ ∀ t > 0, HasDerivAt x_curve (dustCharVelRhs α y t) t := by
  have hcont_at (s : ℝ) (hs : 0 < s) : ContinuousAt (dustCharVelRhs α y) s := by
    have hrpow : ContinuousAt (fun r : ℝ ↦ r ^ (-2 * α)) s :=
      continuousAt_id.rpow_const (Or.inl hs.ne')
    rw [dustCharVelRhs_def]
    exact (continuousAt_const.mul hrpow).div
      (continuousAt_const.add (hrpow.mul continuousAt_const)).sqrt (by positivity)
  refine ⟨fun t ↦ x_i + ∫ s in (1 : ℝ)..t, dustCharVelRhs α y s, by simp, fun t ht ↦ ?_⟩
  have huIcc : ContinuousOn (dustCharVelRhs α y) (Set.uIcc 1 t) := fun s hs ↦
    (hcont_at s (lt_of_lt_of_le (lt_min zero_lt_one ht) hs.1)).continuousWithinAt
  have hcont_ioi : ContinuousOn (dustCharVelRhs α y) (Set.Ioi 0) := fun s hs ↦
    (hcont_at s hs).continuousWithinAt
  have hd := (hasDerivAt_const t x_i).add (intervalIntegral.integral_hasDerivAt_right
    huIcc.intervalIntegrable (hcont_ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hcont_at t ht))
  rwa [zero_add] at hd

/-- Unconditional subcritical `0 < α < 1/2` characteristic existence and intersection. -/
theorem exists_dust_characteristic_curves_and_intersection_subcritical {α : ℝ}
    (hα₀ : 0 < α) (hα_half : α < 1 / 2) (u₀ : ℝ → ℝ) {x₁ x₂ : ℝ}
    (hx : x₁ < x₂) (hu₂ : 0 < u₀ x₂) (hu₁₂ : u₀ x₂ < u₀ x₁) :
    ∃ x₁_curve x₂_curve : ℝ → ℝ, x₁_curve 1 = x₁ ∧ x₂_curve 1 = x₂ ∧
      (∀ t > 0, HasDerivAt x₁_curve (dustCharVelRhs α (u₀ x₁) t) t) ∧
      (∀ t > 0, HasDerivAt x₂_curve (dustCharVelRhs α (u₀ x₂) t) t) ∧
      ∃ t_star ∈ Set.Ioo 1 (dustBreakingTimeSubcritical α u₀ x₁ x₂),
        x₁_curve t_star = x₂_curve t_star := by
  obtain ⟨x₁_curve, hx₁_1, hx₁_ode⟩ := exists_dust_characteristic_traj α x₁ (u₀ x₁)
  obtain ⟨x₂_curve, hx₂_1, hx₂_ode⟩ := exists_dust_characteristic_traj α x₂ (u₀ x₂)
  exact ⟨x₁_curve, x₂_curve, hx₁_1, hx₂_1, hx₁_ode, hx₂_ode,
    exists_dust_characteristic_intersection_subcritical hα₀ hα_half u₀ hx hu₂ hu₁₂
      x₁_curve x₂_curve hx₁_1 hx₂_1 (fun t ht ↦ hx₁_ode t (lt_of_lt_of_le zero_lt_one ht.1))
      (fun t ht ↦ hx₂_ode t (lt_of_lt_of_le zero_lt_one ht.1))⟩

end Papers.arxiv_2405_03431
