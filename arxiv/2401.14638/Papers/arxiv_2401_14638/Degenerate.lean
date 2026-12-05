module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Pucci
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import Papers.arxiv_2401_14638.Defs
public import Papers.arxiv_2401_14638.Aleksandrov
public import Papers.arxiv_2401_14638.MeasureEstimates
public import Papers.arxiv_2401_14638.Covering
import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Papers.arxiv_2401_14638.DegenerateMeasure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative


/-!
# Degenerate Elliptic Equations: Counterexample and Interior Hölder Estimate

This module completes the formalization of Section 4 of Héctor A. Chang-Lara, *A Visual Approach
to the Regularity Theory for Fully Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`), under
standard Lean axioms:

- `interior_holder_deg_counterexample`: counterexample showing that the literal statement of
  Theorem 4.1 (`thm:int_hold_est_deg`) without a `\gamma` term on the right-hand side fails for
  every `\gamma > 0`, `\alpha \in (0, 1)`, and `C \ge 1`.
- `interior_holder_deg`: the repaired interior Hölder estimate (Imbert–Silvestre) adding
  `ENNReal.ofReal \gamma` to the right-hand side.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix Topology Pointwise
open Filter MeasureTheory Metric Set TauCeti.PDE

/-! ### Private Rescaling Helper for Two-Sided Forcing -/

section Helpers

variable {n : ℕ}

private noncomputable def degStdE0 [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (0 : Fin n) (1 : ℝ)

private lemma norm_degStdE0 [NeZero n] : ‖(degStdE0 : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  simp [degStdE0]


/-- Rescaling bundle for `v(z) = a * (u(r • z + x₀) - c)` (`a ≠ 0`) when `u` solves both Pucci
inequalities with forcing `f ≥ 0`. -/
private lemma rescale_deg_pucci_of_f [NeZero n] {lam Lam R S r a c γ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hr : 0 < r) (ha : a ≠ 0)
    (hsub : ball x₀ (r * S) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (hu_c1 : ContDiffOn ℝ 1 u (ball 0 R))
    (hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 R | γ < ‖gradient u x‖}))
    (hf_cont : ContinuousOn f (ball 0 R)) (hf_nn : ∀ x ∈ ball 0 R, 0 ≤ f x)
    (hpucci : ∀ x ∈ ball 0 R, γ < ‖gradient u x‖ →
      pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
      -f x ≤ pucciMax lam Lam (hessianMatrix u x)) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a * (u (r • z + x₀) - c)
    ContDiffOn ℝ 1 v (ball 0 S) ∧
    ContDiffOn ℝ 2 v ({z ∈ ball 0 S | (|a| * r * γ) < ‖gradient v z‖}) ∧
    eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (ENNReal.ofReal n)
        (volume.restrict ({z ∈ ball 0 S | (|a| * r * γ) < ‖gradient v z‖})) ≤
      ENNReal.ofReal (|a| * r) *
        eLpNorm f (ENNReal.ofReal n) (volume.restrict ({x ∈ ball 0 R | γ < ‖gradient u x‖})) := by
  intro v
  have ha_pos : 0 < |a| := abs_pos.2 ha
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r • z + x₀
  have hφ_maps : MapsTo φ (ball 0 S) (ball 0 R) := fun z hz =>
    hsub ((image_affine_ball x₀ hr S) ▸ ⟨z, hz, rfl⟩)
  have hφ_c : ContDiff ℝ 2 φ := (contDiff_id.const_smul r).add contDiff_const
  have hv_c1 : ContDiffOn ℝ 1 v (ball 0 S) :=
    contDiffOn_const.mul ((hu_c1.comp (hφ_c.of_le (by decide)).contDiffOn hφ_maps).sub
      contDiffOn_const)
  let Uu := {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R | γ < ‖gradient u x‖}
  let Uv := {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) S | (|a| * r * γ) < ‖gradient v z‖}
  have hUu_open : IsOpen Uu := isOpen_grad_gt isOpen_ball hu_c1 γ
  have hUv_open : IsOpen Uv := isOpen_grad_gt isOpen_ball hv_c1 (|a| * r * γ)
  have hUv_maps : MapsTo φ Uv Uu := fun z hz => by
    refine ⟨hφ_maps hz.1, ?_⟩
    have hg := gradient_comp_affine_scale (a := a) (m := c)
      ((hu_c1.contDiffAt (isOpen_ball.mem_nhds (hφ_maps hz.1))).differentiableAt one_ne_zero)
    have hgt := hz.2
    rw [show gradient v z = (a * r) • gradient u (φ z) from hg, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hr] at hgt
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < |a| * r)).1 hgt
  have hv_c2 : ContDiffOn ℝ 2 v Uv :=
    contDiffOn_const.mul ((hu_c2.comp hφ_c.contDiffOn hUv_maps).sub contDiffOn_const)
  have hv_meas : AEStronglyMeasurable
      (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (volume.restrict Uv) :=
    ((continuousOn_pucciMin_hessian hlam hlamLam hUv_open hv_c2).sup
      continuousOn_const).aestronglyMeasurable hUv_open.measurableSet
  have hf_meas : AEStronglyMeasurable f (volume.restrict Uu) :=
    (hf_cont.mono (fun _ hx => hx.1 : Uu ⊆ ball 0 R)).aestronglyMeasurable hUu_open.measurableSet
  have hle : ∀ z ∈ Uv, max (pucciMin lam Lam (hessianMatrix v z)) 0 ≤
      (|a| * r ^ 2) * f (φ z) := fun z hz => by
    have hx := hUv_maps hz
    have hu_at : ContDiffAt ℝ 2 u (φ z) := hu_c2.contDiffAt (hUu_open.mem_nhds hx)
    rw [show v = fun t => a * (u (r • t + x₀) - c) from rfl, hessianMatrix_comp_affine_scale hu_at]
    have hp := hpucci _ hx.1 hx.2
    have hf0 := hf_nn _ hx.1
    refine max_le ?_ (by positivity)
    rcases le_or_gt 0 a with ha0 | ha0
    · rw [abs_of_nonneg ha0, pucciMin_smul_of_nonneg hlamLam (by positivity)]
      exact mul_le_mul_of_nonneg_left hp.1 (by positivity)
    · have hnonpos : a * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha0.le (sq_nonneg r)
      rw [abs_of_neg ha0, pucciMin_smul_of_nonpos hlamLam hnonpos]
      have hmul := mul_le_mul_of_nonpos_left hp.2 hnonpos
      linarith
  have himg : φ '' Uv ⊆ Uu := by rintro _ ⟨z, hz, rfl⟩; exact hUv_maps hz
  have hlp := eLpNorm_le_of_comp_affine hUv_open.measurableSet hUu_open.measurableSet
    hr (by positivity) himg hv_meas hf_meas (fun _ _ => le_max_right _ _)
    (fun _ hx => hf_nn _ hx.1) hle
  have hcoef : |a| * r ^ 2 * r⁻¹ = |a| * r := by field_simp [hr.ne']
  rw [hcoef] at hlp
  exact ⟨hv_c1, hv_c2, hlp⟩


end Helpers

/-! ### Counterexample to Literal Theorem 4.1 (`thm:int_hold_est_deg`) -/

section Counterexample

variable {n : ℕ}

/-- **Counterexample to literal Theorem 4.1 (`thm:int_hold_est_deg`)**: Without an additive `γ`
term on the right-hand side, the interior Hölder estimate fails for every `γ > 0`, `α ∈ (0, 1)`,
and `C ≥ 1`. -/
theorem interior_holder_deg_counterexample [NeZero n] {lam Lam γ α C : ℝ}
    (_hlam : 0 < lam) (_hlamLam : lam ≤ Lam) (hγ : 0 < γ)
    (hα0 : 0 < α) (_hα1 : α < 1) (hC : 1 ≤ C) :
    ∃ u f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ⊤ u ∧
      f = 0 ∧
      ContinuousOn f (ball 0 1) ∧
      (∀ x ∈ ball 0 1, 0 ≤ f x) ∧
      {x ∈ ball 0 1 | γ < ‖gradient u x‖} = ∅ ∧
      (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ →
        pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
        -f x ≤ pucciMax lam Lam (hessianMatrix u x)) ∧
      ENNReal.ofReal C *
          (osc u (ball 0 1) +
            eLpNorm f (ENNReal.ofReal n)
              (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))) <
        ⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r) := by
  have hC_pos : 0 < C := lt_of_lt_of_le one_pos hC
  set r₀ : ℝ := min (1 / 2) ((2 * C) ^ (-α⁻¹))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hr₀_pow : 2 * C ≤ r₀ ^ (-α) := by
    have hpow := Real.rpow_le_rpow_of_nonpos hr₀_pos (min_le_right _ _) (neg_nonpos.2 hα0.le)
    have heq : ((2 * C) ^ (-α⁻¹)) ^ (-α) = 2 * C := by
      rw [← Real.rpow_mul (by linarith), neg_mul_neg, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
    linarith
  set ε : ℝ := r₀ / (2 * Real.pi)
  have hε_pos : 0 < ε := div_pos hr₀_pos (by positivity)
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun x => γ * ε * Real.sin (x.ofLp 0 / ε)
  let f : EuclideanSpace ℝ (Fin n) → ℝ := 0
  have hu_smooth : ContDiff ℝ ⊤ u :=
    contDiff_const.mul (Real.contDiff_sin.comp
      ((EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.div_const ε))
  have hgrad_u : ∀ x : EuclideanSpace ℝ (Fin n),
      gradient u x = (γ * Real.cos (x.ofLp 0 / ε)) • degStdE0 := fun x => by
    have hdual_eq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) degStdE0 =
        EuclideanSpace.proj (0 : Fin n) := by
      ext v; simp [degStdE0, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    have hproj_fd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) degStdE0) x := by
      rw [hdual_eq]
      exact (EuclideanSpace.proj (0 : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
    have hsin : HasDerivAt (fun t : ℝ => γ * ε * Real.sin (t / ε))
        (γ * Real.cos (x.ofLp 0 / ε)) (x.ofLp 0) := by
      have h1 := ((Real.hasDerivAt_sin (x.ofLp 0 / ε)).comp (x.ofLp 0)
        ((hasDerivAt_id (x.ofLp 0)).div_const ε)).const_mul (γ * ε)
      have hval : γ * ε * (Real.cos (x.ofLp 0 / ε) * (1 / ε)) = γ * Real.cos (x.ofLp 0 / ε) := by
        field_simp [hε_pos.ne']
      simpa only [Function.comp_def, id_eq, hval] using h1
    have hcomp := hsin.comp_hasFDerivAt x hproj_fd
    rw [← map_smul] at hcomp
    exact (hasGradientAt_iff_hasFDerivAt.2 hcomp).gradient
  have hempty : {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro _
    rw [hgrad_u x, norm_smul, norm_degStdE0, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hγ]
    calc γ * |Real.cos (x.ofLp 0 / ε)| ≤ γ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hγ.le
      _ = γ := mul_one γ
  have hosc_B1 : osc u (ball 0 1) ≤ ENNReal.ofReal (2 * γ * ε) := by
    have hle := osc_le_of_bounds (u := u) (S := ball 0 1) (a := -(γ * ε)) (b := γ * ε)
      (fun x _ => by nlinarith [Real.neg_one_le_sin (x.ofLp 0 / ε), mul_pos hγ hε_pos])
      (fun x _ => by nlinarith [Real.sin_le_one (x.ofLp 0 / ε), mul_pos hγ hε_pos])
    simpa [show γ * ε - -(γ * ε) = 2 * γ * ε by ring] using hle
  have hosc_r₀ : ENNReal.ofReal (2 * γ * ε) ≤ osc u (ball 0 r₀) := by
    let p : EuclideanSpace ℝ (Fin n) := (Real.pi / 2 * ε) • degStdE0
    let q : EuclideanSpace ℝ (Fin n) := -(Real.pi / 2 * ε) • degStdE0
    have hpi_eq : Real.pi / 2 * ε = r₀ / 4 := by
      dsimp only [ε]; have := Real.pi_pos; field_simp [this.ne']; ring
    have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      rw [mem_ball_zero_iff]
      simp only [p, norm_smul, norm_degStdE0, mul_one]
      rw [Real.norm_of_nonneg (by positivity), hpi_eq]; linarith
    have hq_ball : q ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀ := by
      rw [mem_ball_zero_iff]
      simp only [q, norm_smul, norm_degStdE0, mul_one, Real.norm_eq_abs, abs_neg]
      rw [abs_of_pos (by positivity : 0 < Real.pi / 2 * ε), hpi_eq]; linarith
    have he0_0 : (degStdE0 : EuclideanSpace ℝ (Fin n)).ofLp 0 = 1 := by simp [degStdE0]
    have hup : u p = γ * ε := by
      dsimp only [u, p]; rw [PiLp.smul_apply, smul_eq_mul, he0_0, mul_one,
        mul_div_cancel_right₀ _ hε_pos.ne', Real.sin_pi_div_two, mul_one]
    have huq : u q = -(γ * ε) := by
      dsimp only [u, q]; rw [PiLp.smul_apply, smul_eq_mul, he0_0, mul_one, neg_div,
        mul_div_cancel_right₀ _ hε_pos.ne', Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one]
    have hdiff : |u p - u q| = 2 * γ * ε := by
      rw [hup, huq, sub_neg_eq_add, show γ * ε + γ * ε = 2 * γ * ε by ring,
        abs_of_pos (by positivity)]
    rw [← hdiff]; exact ofReal_abs_sub_le_osc hq_ball hp_ball
  refine ⟨u, f, hu_smooth, rfl, continuousOn_const, fun _ _ => le_rfl, hempty, ?_, ?_⟩
  · intro x hx hgt
    have hmem : x ∈ ({y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u y‖}) := ⟨hx, hgt⟩
    rw [hempty] at hmem; exact hmem.elim
  · rw [show eLpNorm f (ENNReal.ofReal n)
        (volume.restrict ({x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 |
          γ < ‖gradient u x‖})) = 0 from eLpNorm_zero, add_zero]
    have hstrict : ENNReal.ofReal (C * (2 * γ * ε)) < ENNReal.ofReal (2 * C * (2 * γ * ε)) := by
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]; nlinarith [mul_pos hγ hε_pos]
    calc ENNReal.ofReal C * osc u (ball 0 1)
        ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * γ * ε) := by gcongr
      _ = ENNReal.ofReal (C * (2 * γ * ε)) := (ENNReal.ofReal_mul hC_pos.le).symm
      _ < ENNReal.ofReal (2 * C * (2 * γ * ε)) := hstrict
      _ ≤ ENNReal.ofReal (r₀ ^ (-α) * (2 * γ * ε)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hr₀_pow (by positivity))
      _ = ENNReal.ofReal (r₀ ^ (-α)) * ENNReal.ofReal (2 * γ * ε) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (r₀ ^ (-α)) * osc u (ball 0 r₀) := by gcongr
      _ ≤ ⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r) :=
          le_iSup₂_of_le r₀ ⟨hr₀_pos, hr₀_lt1⟩ le_rfl

end Counterexample

/-! ### Repaired Theorem 4.1 (`thm:int_hold_est_deg`): Interior Hölder Estimate -/

section Theorem41

variable {n : ℕ}

/-- Degenerate localized measure estimate combining `localization_estimate_large_grad` and
`measure_estimate_deg_pucci`. -/
private theorem localized_measure_estimate_deg [NeZero n] {lam Lam ρ : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) (hρ0 : 0 < ρ) (hρ1 : ρ < 1 / 2) :
    ∃ δ γ_loc η M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ_loc ∧ 0 < η ∧ η < 1 ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) γ_loc,
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 1, 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          (∃ x ∈ closedBall 0 (1 / 2 : ℝ), u x ≤ 1) →
          ENNReal.ofReal η * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) ≤
            volume ({x ∈ ball 0 ρ | u x ≤ M}) := by
  obtain ⟨δ₁, γ₁, M₀, hδ₁0, hδ₁1, hγ₁0, hM₀1, hloc⟩ :=
    localization_estimate_large_grad (n := n) hlam hlamLam (half_pos hρ0) (by linarith)
  obtain ⟨γ₀, hγ₀0, habp_all⟩ := measure_estimate_deg_pucci (n := n)
  obtain ⟨δ₂, θ, η₀, M₁, hδ₂0, hδ₂1, hθ0, hθ1, hη₀0, _, hM₁1, habp⟩ := habp_all hlam hlamLam
  set V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal
  obtain ⟨hV₁_pos, hV₁_eq⟩ := unitBall_vol_pos_and_eq (n := n)
  change 0 < V₁ at hV₁_pos
  set δ : ℝ := min δ₁ δ₂
  set γ_loc : ℝ := min γ₁ γ₀
  set M : ℝ := M₁ * M₀ / θ
  set η : ℝ := min (1 / 2) (η₀ / ((2 : ℝ) ^ n * V₁))
  refine ⟨δ, γ_loc, η, M, lt_min hδ₁0 hδ₂0, lt_of_le_of_lt (min_le_left _ _) hδ₁1,
    lt_min hγ₁0 hγ₀0, lt_min (by norm_num) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), (one_le_div hθ0).2 (by nlinarith), ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_nn hlp hmin
  obtain ⟨x₀, hx₀_cb, hux₀⟩ := hloc γ ⟨hγ.1, hγ.2.trans (min_le_left _ _)⟩ u hu_c1 hu_c2 hu_nn
    (hlp.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) hmin
  have hρ2_pos : 0 < ρ / 2 := half_pos hρ0
  have hball_sub_ρ : ball x₀ (ρ / 2) ⊆ ball 0 ρ := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy; rw [mem_closedBall_zero_iff] at hx₀_cb
    rw [mem_ball_zero_iff]
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := add_halves ρ
  have hball_sub_1 : ball x₀ (ρ / 2 * 1) ⊆ ball 0 1 := by
    rw [mul_one]; exact hball_sub_ρ.trans (ball_subset_ball (by linarith))
  set a : ℝ := θ / M₀
  have ha_pos : 0 < a := div_pos hθ0 (lt_of_lt_of_le one_pos hM₀1)
  have ha_le1 : a ≤ 1 := (div_le_one (lt_of_lt_of_le one_pos hM₀1)).2 (by linarith)
  obtain ⟨hv_c1, hv_c2, hv_lp0⟩ :=
    rescale_deg_pucci (c := 0) hlam hlamLam hρ2_pos ha_pos hball_sub_1 hu_c1 hu_c2
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => (ρ / 2) • z + x₀
  have hφ_ball : φ '' ball 0 1 = ball x₀ (ρ / 2) := by
    simpa [φ] using image_affine_ball x₀ hρ2_pos 1
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => a * (u (φ z) - 0)
  have hv_nn : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ v z := fun z hz => by
    simp only [v, sub_zero]
    exact mul_nonneg ha_pos.le
      (hu_nn _ (hball_sub_1 (by rw [mul_one]; exact hφ_ball ▸ ⟨z, hz, rfl⟩)))
  have hv0 : v 0 ≤ θ := by
    simp only [v, φ, smul_zero, zero_add, sub_zero, a]
    calc (θ / M₀) * u x₀ ≤ (θ / M₀) * M₀ := mul_le_mul_of_nonneg_left hux₀ ha_pos.le
      _ = θ := div_mul_cancel₀ θ (by linarith)
  have har_le1 : a * (ρ / 2) ≤ 1 := by nlinarith
  have hγv_mem : a * (ρ / 2) * γ ∈ Set.Icc (0 : ℝ) γ₀ :=
    ⟨mul_nonneg (mul_nonneg ha_pos.le hρ2_pos.le) hγ.1,
      by nlinarith [hγ.1, hγ.2.trans (min_le_right _ _)]⟩
  have hv_lp : eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (ENNReal.ofReal n)
      (volume.restrict ({z ∈ ball 0 1 | (a * (ρ / 2) * γ) < ‖gradient v z‖})) ≤
      ENNReal.ofReal δ₂ :=
    calc _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal δ₂ :=
            hv_lp0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal har_le1)
              (hlp.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
      _ = ENNReal.ofReal δ₂ := by rw [ENNReal.ofReal_one, one_mul]
  have hv_vol := habp _ hγv_mem v hv_c1 hv_c2 hv_nn hv_lp hv0
  have hpush_sub : φ '' {z ∈ ball 0 1 | v z ≤ M₁} ⊆ {y ∈ ball 0 ρ | u y ≤ M} := by
    rintro _ ⟨z, ⟨hz, hvz⟩, rfl⟩
    refine ⟨hball_sub_ρ (hφ_ball ▸ ⟨z, hz, rfl⟩), ?_⟩
    simp only [v, sub_zero, a] at hvz
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le one_pos hM₀1
    have := mul_le_mul_of_nonneg_left hvz (div_nonneg hM₀_pos.le hθ0.le)
    have hcancel : (M₀ / θ) * ((θ / M₀) * u (φ z)) = u (φ z) := by
      field_simp [hθ0.ne', hM₀_pos.ne']
    have hrhs : (M₀ / θ) * M₁ = M := by dsimp only [M]; ring
    linarith
  calc ENNReal.ofReal η * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ)
      ≤ ENNReal.ofReal (η₀ / ((2 : ℝ) ^ n * V₁)) *
          (ENNReal.ofReal (ρ ^ n) * ENNReal.ofReal V₁) := by
        rw [volume_ball_eq_pow_mul 0 hρ0.le, hV₁_eq]; gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal ((ρ / 2) ^ n) * ENNReal.ofReal η₀ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [div_pow]; field_simp [hV₁_pos.ne']
    _ ≤ ENNReal.ofReal ((ρ / 2) ^ n) * volume ({z ∈ ball 0 1 | v z ≤ M₁}) := by gcongr
    _ = volume (φ '' {z ∈ ball 0 1 | v z ≤ M₁}) := (volume_image_affine x₀ hρ2_pos _).symm
    _ ≤ volume ({x ∈ ball 0 ρ | u x ≤ M}) := measure_mono hpush_sub

/-- One-step degenerate diminish of distribution on `B_{3√n}` via dyadic decomposition. -/
private theorem diminish_distribution_deg_step [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ γ_d η_c M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ_d ∧ 0 < η_c ∧ η_c < 1 ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) γ_d,
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 (3 * Real.sqrt n)) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 (3 * Real.sqrt n) | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 (3 * Real.sqrt n) | γ < ‖gradient u x‖})) ≤
            ENNReal.ofReal δ →
          (∃ x ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 1) →
          volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x}) ≤
            ENNReal.ofReal (1 - η_c) *
              volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
  set R₀ : ℝ := 3 * Real.sqrt n
  have hR₀_pos : 0 < R₀ := by positivity
  set ρ₀ : ℝ := 1 / (6 * Real.sqrt n)
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρ₀1 : ρ₀ < 1 / 2 := by
    dsimp only [ρ₀]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨δ₀, γ₀, η₀, M, hδ₀0, hδ₀1, hγ₀0, hη₀0, hη₀1, hM1, hloc⟩ :=
    localized_measure_estimate_deg (n := n) hlam hlamLam hρ₀0 hρ₀1
  set V₁ : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 : ℝ))).toReal
  obtain ⟨hV₁_pos, hV₁_eq⟩ := unitBall_vol_pos_and_eq (n := n)
  have hV_le1 : V₁ / (2 : ℝ) ^ n ≤ 1 := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ⊆ openCube 0 1 := by
      simpa using ball_subset_openCube (0 : EuclideanSpace ℝ (Fin n)) 1
    have hvol := measure_mono (μ := volume) hsub
    rw [volume_ball_eq_pow_mul 0 (by norm_num), hV₁_eq, volume_openCube 0 zero_le_one, one_pow,
      ← ENNReal.ofReal_mul (by positivity)] at hvol
    have hreal := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hvol
    simpa [div_eq_mul_inv, mul_comm] using hreal
  set η_c : ℝ := η₀ * (V₁ / (2 : ℝ) ^ n)
  set δ : ℝ := δ₀ / R₀
  set γ_d : ℝ := γ₀ / R₀
  refine ⟨δ, γ_d, η_c, M, div_pos hδ₀0 hR₀_pos, (div_lt_one hR₀_pos).2 (by linarith),
    div_pos hγ₀0 hR₀_pos, by positivity,
    lt_of_le_of_lt (mul_le_of_le_one_right hη₀0.le hV_le1) hη₀1, hM1, ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_nn hlp ⟨x_low, hx_low_Q, hux_low⟩
  let U := {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀ | 1 < u x}
  have hU_open : IsOpen U := isOpen_lt_on_open isOpen_ball hu_c1.continuousOn 1
  obtain ⟨s, hs_sub, hs_par, _, _, _, hs_vol⟩ := dyadic_decomposition_open_subset hU_open
  have hcube_dens : ∀ p : s, ENNReal.ofReal η_c * volume (dyadicOpenCube p.1.1 p.1.2.1) ≤
      volume ({x | u x ≤ M} ∩ dyadicOpenCube p.1.1 p.1.2.1) := by
    intro ⟨⟨k, ⟨m, hm⟩⟩, hp⟩
    have hk_ne0 : k ≠ 0 := fun hk0 => by
      subst hk0
      have hx_in : x_low ∈ dyadicClosedCube 0 m := by
        rw [dyadicClosedCube_def, dyadicCenter_zero m hm]; simpa using hx_low_Q
      linarith [(hs_sub ⟨0, ⟨m, hm⟩⟩ hp hx_in).2]
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne0
    have hpar_not : ¬ dyadicClosedCube k' (dyadicParent m) ⊆ U :=
      hs_par ⟨k, ⟨m, hm⟩⟩ hp k' hk'
    have hpar_sub_R₀ :
        dyadicClosedCube k' (dyadicParent m) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R₀ :=
      fun y hy => by
        have h2 := closedCube_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
          (dyadicClosedCube_subset_unit (dyadicParent_lt (by simpa [hk'] using hm)) hy)
        rw [mem_closedBall_zero_iff] at h2; rw [mem_ball_zero_iff]
        dsimp only [R₀]; linarith [Real.sqrt_pos.2 hn_pos]
    obtain ⟨y_low, hy_low_par, hy_low_notU⟩ := Set.not_subset.1 hpar_not
    have huy_low : u y_low ≤ 1 := by
      by_contra hgt; push Not at hgt; exact hy_low_notU ⟨hpar_sub_R₀ hy_low_par, hgt⟩
    set ℓ : ℝ := 1 / (2 : ℝ) ^ k
    have hℓ_pos : 0 < ℓ := by dsimp only [ℓ]; positivity
    have hℓ_le1 : ℓ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    set R_c : ℝ := 3 * ℓ * Real.sqrt n
    have hRc_pos : 0 < R_c := by positivity
    have hRc_le : R_c ≤ R₀ := by dsimp only [R_c, R₀]; nlinarith [Real.sqrt_nonneg n]
    set x_c := dyadicCenter k m
    have hball_sub : ball x_c (R_c * 1) ⊆ ball 0 R₀ := by
      rw [mul_one]; exact dyadic_ball_subset_big_ball hm
    obtain ⟨hv_c1, hv_c2, hv_lp0⟩ :=
      rescale_deg_pucci (c := 0) hlam hlamLam hRc_pos one_pos hball_sub hu_c1 hu_c2
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => R_c • z + x_c
    have hφ_ball : φ '' ball 0 1 = ball x_c R_c := by
      simpa [φ] using image_affine_ball x_c hRc_pos 1
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun z => 1 * (u (φ z) - 0)
    have hv_nn : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ v z := fun z hz => by
      simpa [v] using hu_nn _ (hball_sub (by rw [mul_one]; exact hφ_ball ▸ ⟨z, hz, rfl⟩))
    have hγv_mem : 1 * R_c * γ ∈ Set.Icc (0 : ℝ) γ₀ := by
      rw [one_mul]; refine ⟨mul_nonneg hRc_pos.le hγ.1, ?_⟩
      calc R_c * γ ≤ R₀ * γ_d := mul_le_mul hRc_le hγ.2 hγ.1 hR₀_pos.le
        _ = γ₀ := mul_div_cancel₀ γ₀ hR₀_pos.ne'
    have hv_lp : eLpNorm (fun z => max (pucciMin lam Lam (hessianMatrix v z)) 0) (ENNReal.ofReal n)
        (volume.restrict ({z ∈ ball 0 1 | (1 * R_c * γ) < ‖gradient v z‖})) ≤ ENNReal.ofReal δ₀ :=
      calc _ ≤ ENNReal.ofReal R₀ * ENNReal.ofReal δ :=
              hv_lp0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : 1 * R_c ≤ R₀)) hlp)
        _ = ENNReal.ofReal δ₀ := by
              rw [← ENNReal.ofReal_mul hR₀_pos.le, mul_div_cancel₀ δ₀ hR₀_pos.ne']
    have hv_min : ∃ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), v z ≤ 1 := by
      refine ⟨R_c⁻¹ • (y_low - x_c), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hRc_pos.le)]
        have hy_cb := dyadicParent_subset_closedBall k' m hy_low_par
        have hdist : ‖y_low - x_c‖ ≤ R_c / 2 := by
          have h1 := mem_closedBall.1 hy_cb
          rw [dist_eq_norm, show k' + 1 = k from hk'.symm] at h1
          simpa [x_c, R_c, ℓ] using h1
        calc R_c⁻¹ * ‖y_low - x_c‖ ≤ R_c⁻¹ * (R_c / 2) :=
              mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hRc_pos.le)
          _ = 1 / 2 := by field_simp [hRc_pos.ne']
      · have hφz : φ (R_c⁻¹ • (y_low - x_c)) = y_low := by simp [φ, smul_smul, hRc_pos.ne']
        simpa [v, hφz] using huy_low
    have hvol_v := hloc _ hγv_mem v hv_c1 hv_c2 hv_nn hv_lp hv_min
    have hρ_eq : R_c * ρ₀ = ℓ / 2 := by
      dsimp only [R_c, ρ₀]; have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
      field_simp [hsq]; ring
    have hpush_sub : φ '' {z ∈ ball 0 ρ₀ | v z ≤ M} ⊆ {x | u x ≤ M} ∩ dyadicOpenCube k m := by
      rintro _ ⟨z, ⟨hz, hvz⟩, rfl⟩
      refine ⟨by simpa [v] using hvz, ?_⟩
      rw [dyadicOpenCube_def]
      refine ball_subset_openCube x_c ℓ ?_
      rw [← hρ_eq, ← image_affine_ball x_c hRc_pos ρ₀]; exact ⟨z, hz, rfl⟩
    calc ENNReal.ofReal η_c * volume (dyadicOpenCube k m)
        = ENNReal.ofReal (η₀ * (V₁ / (2 : ℝ) ^ n)) * ENNReal.ofReal (ℓ ^ n) := by
          rw [dyadicOpenCube_def, volume_openCube x_c hℓ_pos.le]
      _ = ENNReal.ofReal (R_c ^ n) * (ENNReal.ofReal η₀ *
            (ENNReal.ofReal (ρ₀ ^ n) * ENNReal.ofReal V₁)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hpow : R_c ^ n * ρ₀ ^ n = ℓ ^ n / (2 : ℝ) ^ n := by rw [← mul_pow, hρ_eq, div_pow]
          calc η₀ * (V₁ / 2 ^ n) * ℓ ^ n = η₀ * V₁ * (ℓ ^ n / 2 ^ n) := by ring
            _ = η₀ * V₁ * (R_c ^ n * ρ₀ ^ n) := by rw [← hpow]
            _ = R_c ^ n * (η₀ * (ρ₀ ^ n * V₁)) := by ring
      _ = ENNReal.ofReal (R_c ^ n) *
            (ENNReal.ofReal η₀ * volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ₀)) := by
          rw [volume_ball_eq_pow_mul 0 hρ₀0.le, hV₁_eq]
      _ ≤ ENNReal.ofReal (R_c ^ n) * volume ({z ∈ ball 0 ρ₀ | v z ≤ M}) := by gcongr
      _ = volume (φ '' {z ∈ ball 0 ρ₀ | v z ≤ M}) := (volume_image_affine x_c hRc_pos _).symm
      _ ≤ volume ({x | u x ≤ M} ∩ dyadicOpenCube k m) := measure_mono hpush_sub
  have hQ1_sub_R₀ : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 R₀ := fun x hx => by
    have h1 := closedCube_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_le_one
      (openCube_subset_closedCube 0 1 hx)
    rw [mem_closedBall_zero_iff] at h1; rw [mem_ball_zero_iff]
    dsimp only [R₀]; linarith [Real.sqrt_pos.2 hn_pos]
  have hU_inter_eq : U ∩ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 =
      {x ∈ openCube 0 1 | 1 < u x} := by
    ext x; simp only [U, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h2, h1⟩ => ⟨⟨hQ1_sub_R₀ h2, h1⟩, h2⟩⟩
  have hsum_le : ENNReal.ofReal η_c *
      volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) ≤
      volume ({x | u x ≤ M} ∩ (U ∩ openCube 0 1)) := by
    rw [← hU_inter_eq, hs_vol {x | u x ≤ M}]
    have htot := hs_vol Set.univ; simp_rw [univ_inter] at htot
    rw [htot, ← ENNReal.tsum_mul_left]; exact tsum_le_tsum hcube_dens
  have hdisj_split : Disjoint ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x})
      ({x | u x ≤ M} ∩ (U ∩ openCube 0 1)) :=
    Set.disjoint_left.2 fun _ hx1 hx2 => not_le.2 hx1.2 hx2.1
  have hunion_eq : ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x}) ∪
      ({x | u x ≤ M} ∩ (U ∩ openCube 0 1)) =
      {x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x} := by
    ext x; simp only [mem_union, mem_inter_iff, mem_ofPred_eq, U]
    constructor
    · rintro (⟨hxQ, hxM⟩ | ⟨_, ⟨_, hx1⟩, hxQ⟩)
      · exact ⟨hxQ, by linarith⟩
      · exact ⟨hxQ, hx1⟩
    · rintro ⟨hxQ, hx1⟩
      by_cases h : M < u x
      · exact Or.inl ⟨hxQ, h⟩
      · exact Or.inr ⟨not_lt.1 h, ⟨hQ1_sub_R₀ hxQ, hx1⟩, hxQ⟩
  have hmeas_mid :
      MeasurableSet ({x | u x ≤ M} ∩ (U ∩ openCube (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have heq : {x | u x ≤ M} ∩ (U ∩ openCube (0 : EuclideanSpace ℝ (Fin n)) 1) =
        {x ∈ U ∩ openCube 0 1 | u x ≤ M} := by ext x; simp [and_comm]
    rw [heq]
    exact measurableSet_le_on_open (hU_open.inter (isOpen_openCube 0 1))
      (hu_c1.continuousOn.mono fun _ hx => hx.1.1) M
  have hfin : volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) ≠ ⊤ := by
    have hle : volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) ≤
        volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_mono fun _ hx => hx.1
    rw [volume_openCube 0 zero_le_one, one_pow, ENNReal.ofReal_one] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hvol_add := measure_union (μ := volume) hdisj_split hmeas_mid; rw [hunion_eq] at hvol_add
  have hcomb : volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x}) +
      ENNReal.ofReal η_c * volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) ≤
      ENNReal.ofReal (1 - η_c) *
        volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) +
      ENNReal.ofReal η_c * volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) := by
    have hsum1 : ENNReal.ofReal (1 - η_c) + ENNReal.ofReal η_c = 1 := by
      have hηc0 : 0 < η_c := by positivity
      have hηc1 : η_c < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hη₀0.le hV_le1) hη₀1
      rw [← ENNReal.ofReal_add (by linarith) hηc0.le, sub_add_cancel, ENNReal.ofReal_one]
    calc volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x}) +
          ENNReal.ofReal η_c *
            volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x})
        ≤ volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < u x}) +
          volume ({x | u x ≤ M} ∩ (U ∩ openCube 0 1)) := add_le_add le_rfl hsum_le
      _ = volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) := hvol_add.symm
      _ = (ENNReal.ofReal (1 - η_c) + ENNReal.ofReal η_c) *
          volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x}) := by
          rw [hsum1, one_mul]
      _ = _ := add_mul _ _ _
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)).1 hcomb

/-- Iterated degenerate diminish of distribution: `|{u > M^k} ∩ Q₁| ≤ (1 - η_c)^k`. -/
private theorem diminish_distribution_deg_pow [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ δ γ_d η_c M : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ_d ∧ 0 < η_c ∧ η_c < 1 ∧ 1 ≤ M ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) γ_d,
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 (3 * Real.sqrt n)) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 (3 * Real.sqrt n) | γ < ‖gradient u x‖}) →
          (∀ x ∈ ball 0 (3 * Real.sqrt n), 0 ≤ u x) →
          eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix u x)) 0)
            (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 (3 * Real.sqrt n) | γ < ‖gradient u x‖})) ≤
            ENNReal.ofReal δ →
          (∃ x ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1, u x ≤ 1) →
          ∀ k : ℕ, volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M ^ k < u x}) ≤
            ENNReal.ofReal ((1 - η_c) ^ k) := by
  obtain ⟨δ, γ_d, η_c, M, hδ0, hδ1, hγd0, hηc0, hηc1, hM1, hstep⟩ :=
    diminish_distribution_deg_step (n := n) hlam hlamLam
  refine ⟨δ, γ_d, η_c, M, hδ0, hδ1, hγd0, hηc0, hηc1, hM1, ?_⟩
  intro γ hγ u hu_c1 hu_c2 hu_nn hlp hmin k
  induction k with
  | zero =>
    simp only [pow_zero, ENNReal.ofReal_one]
    calc volume ({x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < u x})
        ≤ volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := measure_mono fun _ hx => hx.1
      _ = 1 := by rw [volume_openCube 0 zero_le_one, one_pow, ENNReal.ofReal_one]
  | succ k ih =>
    set a : ℝ := (M ^ k)⁻¹
    have hMk_ge1 : 1 ≤ M ^ k := one_le_pow₀ hM1
    have ha_pos : 0 < a := inv_pos.2 (lt_of_lt_of_le one_pos hMk_ge1)
    have ha_le1 : a ≤ 1 := inv_le_one_of_one_le₀ hMk_ge1
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) (1 * (3 * Real.sqrt n)) ⊆
        ball 0 (3 * Real.sqrt n) := by rw [one_mul]
    obtain ⟨hv_c1, hv_c2, hv_lp0⟩ :=
      rescale_deg_pucci (c := 0) hlam hlamLam one_pos ha_pos hsub hu_c1 hu_c2
    let v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => a * (u ((1 : ℝ) • x + 0) - 0)
    have hv_nn : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n), 0 ≤ v x :=
      fun x hx => by
        simp only [v, one_smul, add_zero, sub_zero]; exact mul_nonneg ha_pos.le (hu_nn x hx)
    have hv_lp : eLpNorm (fun x => max (pucciMin lam Lam (hessianMatrix v x)) 0) (ENNReal.ofReal n)
        (volume.restrict ({x ∈ ball 0 (3 * Real.sqrt n) | (a * 1 * γ) < ‖gradient v x‖})) ≤
        ENNReal.ofReal δ :=
      calc _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal δ :=
              hv_lp0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith : a * 1 ≤ 1)) hlp)
        _ = ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]
    have hv_min : ∃ x ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1, v x ≤ 1 := by
      rcases hmin with ⟨x, hx, hux⟩
      exact ⟨x, hx, by simp only [v, one_smul, add_zero, sub_zero]; nlinarith⟩
    have hγv_mem : a * 1 * γ ∈ Set.Icc (0 : ℝ) γ_d := by
      rw [mul_one]; exact ⟨mul_nonneg ha_pos.le hγ.1, by nlinarith [hγ.1, hγ.2]⟩
    have hst := hstep _ hγv_mem v hv_c1 hv_c2 hv_nn hv_lp hv_min
    have heq1 : {x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M ^ (k + 1) < u x} =
        {x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M < v x} := by
      ext x; simp only [mem_ofPred_eq, v, one_smul, add_zero, sub_zero, a]
      refine and_congr_right fun _ => ?_
      rw [pow_succ', mul_comm M (M ^ k), ← lt_div_iff₀' (lt_of_lt_of_le one_pos hMk_ge1),
        div_eq_inv_mul]
    have heq2 : {x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | M ^ k < u x} =
        {x ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 < v x} := by
      ext x; simp only [mem_ofPred_eq, v, one_smul, add_zero, sub_zero, a]
      refine and_congr_right fun _ => ?_
      rw [← mul_lt_mul_iff_right₀ ha_pos, inv_mul_cancel₀ (lt_of_lt_of_le one_pos hMk_ge1).ne']
    rw [heq1]; rw [← heq2] at hst
    calc _ ≤ ENNReal.ofReal (1 - η_c) * ENNReal.ofReal ((1 - η_c) ^ k) :=
            hst.trans (by gcongr)
      _ = ENNReal.ofReal ((1 - η_c) ^ (k + 1)) := by
            rw [← ENNReal.ofReal_mul (by linarith), pow_succ']

/-- Degenerate diminish of oscillation on `B₁` with `0 < ρ < 1 - θ < 1`. -/
private theorem diminish_osc_deg [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ ρ θ δ γ_osc : ℝ, 0 < ρ ∧ ρ < 1 - θ ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ δ < 1 ∧ 0 < γ_osc ∧
      ∀ γ ∈ Set.Icc (0 : ℝ) γ_osc,
        ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          ContinuousOn f (ball 0 1) →
          (∀ x ∈ ball 0 1, 0 ≤ f x) →
          (∀ x ∈ ball 0 1, 0 ≤ u x ∧ u x ≤ 1) →
          (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ →
            pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
            -f x ≤ pucciMax lam Lam (hessianMatrix u x)) →
          eLpNorm f (ENNReal.ofReal n)
            (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal δ →
          osc u (ball 0 ρ) ≤ ENNReal.ofReal (1 - θ) := by
  obtain ⟨δ_d, γ_d, η_c, M, hδd0, hδd1, hγd0, hηc0, hηc1, hM1, hpow⟩ :=
    diminish_distribution_deg_pow (n := n) hlam hlamLam
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
    (show 1 - η_c < 1 by linarith)
  have hsqn_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos n)
  set R₀ : ℝ := 3 * Real.sqrt n
  have hR₀_ge3 : 3 ≤ R₀ := by dsimp only [R₀]; linarith
  have hR₀_pos : 0 < R₀ := by linarith
  set A : ℝ := 4 * M ^ k₀
  have hMk_ge1 : 1 ≤ M ^ k₀ := one_le_pow₀ hM1
  have hA_ge4 : 4 ≤ A := by dsimp only [A]; linarith
  have hA_pos : 0 < A := by linarith
  set ρ : ℝ := 1 / (6 * Real.sqrt n)
  set θ : ℝ := A⁻¹
  set δ : ℝ := δ_d / A
  set γ_osc : ℝ := γ_d / A
  have hθ0 : 0 < θ := inv_pos.2 hA_pos
  have hθ_le : θ ≤ 1 / 4 := by
    dsimp only [θ]; rw [inv_le_comm₀ hA_pos (by norm_num)]; linarith
  have hρ_le : ρ ≤ 1 / 6 := by
    dsimp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨ρ, θ, δ, γ_osc, by positivity, by linarith, hθ0, by linarith, div_pos hδd0 hA_pos,
    (div_lt_one hA_pos).2 (by linarith), div_pos hγd0 hA_pos, ?_⟩
  intro γ hγ u f hu_c1 hu_c2 hf_cont hf_nn hu_bnd hpucci hflp
  have hkey : ∀ (a c₀ : ℝ), |a| = A →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ a * (u x - c₀)) →
      ENNReal.ofReal (1 / 2) ≤ volume ({y ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 |
        M ^ k₀ < a * (u (R₀⁻¹ • y) - c₀)}) →
      ∀ y ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1, 1 < a * (u (R₀⁻¹ • y) - c₀) := by
    intro a c₀ ha_abs hw_nn hvol_half
    by_contra hnot; push Not at hnot; obtain ⟨y₀, hy₀_Q, hwy₀⟩ := hnot
    have ha_ne : a ≠ 0 := by intro h0; rw [h0, abs_zero] at ha_abs; linarith
    have hball_eq : ball (0 : EuclideanSpace ℝ (Fin n)) (R₀⁻¹ * R₀) ⊆ ball 0 1 := by
      rw [inv_mul_cancel₀ hR₀_pos.ne']
    obtain ⟨hw_c1, hw_c2, hw_lp0⟩ := rescale_deg_pucci_of_f (c := c₀) hlam hlamLam
      (inv_pos.2 hR₀_pos) ha_ne hball_eq hu_c1 hu_c2 hf_cont hf_nn hpucci
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun y => a * (u (R₀⁻¹ • y + 0) - c₀)
    have hR1 : R₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hw_nn' : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R₀, 0 ≤ w y := fun y hy =>
      hw_nn _ (by
        rw [add_zero, mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hy
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₀_pos.le)]
        calc R₀⁻¹ * ‖y‖ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_left hy (inv_pos.2 hR₀_pos)
          _ = 1 := inv_mul_cancel₀ hR₀_pos.ne')
    have hw_lp : eLpNorm (fun y => max (pucciMin lam Lam (hessianMatrix w y)) 0) (ENNReal.ofReal n)
        (volume.restrict ({y ∈ ball 0 R₀ | (|a| * R₀⁻¹ * γ) < ‖gradient w y‖})) ≤
        ENNReal.ofReal δ_d :=
      calc _ ≤ ENNReal.ofReal A * ENNReal.ofReal δ :=
              hw_lp0.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by rw [ha_abs]; nlinarith)) hflp)
        _ = ENNReal.ofReal δ_d := by
              rw [← ENNReal.ofReal_mul hA_pos.le, mul_div_cancel₀ δ_d hA_pos.ne']
    have hγw_mem : |a| * R₀⁻¹ * γ ∈ Set.Icc (0 : ℝ) γ_d := by
      rw [ha_abs]
      refine ⟨mul_nonneg (mul_nonneg hA_pos.le (inv_nonneg.2 hR₀_pos.le)) hγ.1, ?_⟩
      have h1 : A * γ ≤ γ_d :=
        (mul_le_mul_of_nonneg_left hγ.2 hA_pos.le).trans (mul_div_cancel₀ γ_d hA_pos.ne').le
      calc A * R₀⁻¹ * γ = R₀⁻¹ * (A * γ) := by ring
        _ ≤ 1 * γ_d := mul_le_mul hR1 h1 (mul_nonneg hA_pos.le hγ.1) zero_le_one
        _ = γ_d := one_mul _
    have hres := hpow _ hγw_mem w hw_c1 hw_c2 hw_nn' hw_lp ⟨y₀, hy₀_Q, by simpa [w] using hwy₀⟩ k₀
    have hreal := (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (sub_nonneg.2 hηc1.le) k₀)).1
      (hvol_half.trans (by simpa [w] using hres))
    linarith
  have hsplit_vol : ENNReal.ofReal (1 / 2) ≤
      volume ({y ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | u (R₀⁻¹ • y) ≤ 1 / 2}) ∨
      ENNReal.ofReal (1 / 2) ≤
      volume ({y ∈ openCube (0 : EuclideanSpace ℝ (Fin n)) 1 | 1 / 2 < u (R₀⁻¹ • y)}) := by
    by_contra hboth; push Not at hboth
    have hcov : openCube (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆
        {y ∈ openCube 0 1 | u (R₀⁻¹ • y) ≤ 1 / 2} ∪ {y ∈ openCube 0 1 | 1 / 2 < u (R₀⁻¹ • y)} :=
      fun y hy => by rcases le_or_gt (u (R₀⁻¹ • y)) (1 / 2) with h | h <;> tauto
    have h1 : ENNReal.ofReal (1 : ℝ) < ENNReal.ofReal (1 : ℝ) :=
      calc ENNReal.ofReal (1 : ℝ) = volume (openCube (0 : EuclideanSpace ℝ (Fin n)) 1) := by
            rw [volume_openCube 0 zero_le_one, one_pow]
        _ ≤ volume _ + volume _ := (measure_mono hcov).trans (measure_union_le _ _)
        _ < ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := ENNReal.add_lt_add hboth.1 hboth.2
        _ = ENNReal.ofReal (1 : ℝ) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact lt_irrefl _ h1
  have hball_to_cube : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ,
      R₀ • x ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1 := fun x hx => by
    refine openCube_subset_closedCube 0 1 (ball_subset_openCube 0 1 ?_)
    rw [mem_ball_zero_iff] at hx ⊢; rw [norm_smul, Real.norm_of_nonneg hR₀_pos.le]
    have hprod : R₀ * ρ = 1 / 2 := by
      dsimp only [R₀, ρ]
      have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos n))).ne'
      field_simp [hsq]; ring
    calc R₀ * ‖x‖ < R₀ * ρ := mul_lt_mul_of_pos_left hx hR₀_pos
      _ = 1 / 2 := hprod
  rcases hsplit_vol with hcase1 | hcase2
  · have hbound := hkey (-A) 1 (by rw [abs_neg, abs_of_pos hA_pos])
      (fun x hx => by nlinarith [(hu_bnd x hx).2])
      (hcase1.trans (measure_mono fun y ⟨hyQ, hy_le⟩ =>
        ⟨hyQ, by dsimp only [A]; nlinarith [hMk_ge1]⟩))
    simpa using osc_le_of_bounds (u := u) (S := ball 0 ρ) (a := 0) (b := 1 - θ)
      (fun x hx => (hu_bnd x (ball_subset_ball (by linarith) hx)).1)
      (fun x hx => by
        have h1 := hbound (R₀ • x) (hball_to_cube x hx)
        rw [smul_smul, inv_mul_cancel₀ hR₀_pos.ne', one_smul] at h1
        have := mul_lt_mul_of_pos_left h1 hθ0
        dsimp only [θ] at this ⊢
        have hc : A⁻¹ * ((-A) * (u x - 1)) = 1 - u x := by field_simp [hA_pos.ne']; ring
        linarith)
  · have hbound := hkey A 0 (abs_of_pos hA_pos)
      (fun x hx => by rw [sub_zero]; exact mul_nonneg hA_pos.le (hu_bnd x hx).1)
      (hcase2.trans (measure_mono fun y ⟨hyQ, hy_gt⟩ =>
        ⟨hyQ, by dsimp only [A]; nlinarith [hMk_ge1]⟩))
    exact osc_le_of_bounds (u := u) (S := ball 0 ρ) (a := θ) (b := 1)
      (fun x hx => by
        have h1 := hbound (R₀ • x) (hball_to_cube x hx)
        rw [smul_smul, inv_mul_cancel₀ hR₀_pos.ne', one_smul, sub_zero] at h1
        have := mul_lt_mul_of_pos_left h1 hθ0
        dsimp only [θ] at this ⊢
        rw [inv_mul_cancel_left₀ hA_pos.ne', mul_one] at this; exact this.le)
      (fun x hx => (hu_bnd x (ball_subset_ball (by linarith) hx)).2)

/-- Single induction step `osc u (B_{ρ^k}) ≤ (1-θ)^k m → osc u (B_{ρ^(k+1)}) ≤ (1-θ)^(k+1) m`. -/
private lemma interior_holder_deg_step [NeZero n] {lam Lam ρ θ δ γ_osc γ m : ℝ}
    (hlamLam : lam ≤ Lam)
    (hρ0 : 0 < ρ) (hρ_lt : ρ < 1 - θ) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ) (hm_pos : 0 < m)
    (hdim : ∀ γ' ∈ Set.Icc (0 : ℝ) γ_osc, ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiffOn ℝ 1 u (ball 0 1) → ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ' < ‖gradient u x‖}) →
      ContinuousOn f (ball 0 1) → (∀ x ∈ ball 0 1, 0 ≤ f x) →
      (∀ x ∈ ball 0 1, 0 ≤ u x ∧ u x ≤ 1) →
      (∀ x ∈ ball 0 1, γ' < ‖gradient u x‖ →
        pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧ -f x ≤ pucciMax lam Lam (hessianMatrix u x)) →
      eLpNorm f (ENNReal.ofReal n) (volume.restrict ({x ∈ ball 0 1 | γ' < ‖gradient u x‖})) ≤
        ENNReal.ofReal δ → osc u (ball 0 ρ) ≤ ENNReal.ofReal (1 - θ))
    {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c1 : ContDiffOn ℝ 1 u (ball 0 1))
    (hu_c2 : ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))
    (hf_cont : ContinuousOn f (ball 0 1)) (hf_nn : ∀ x ∈ ball 0 1, 0 ≤ f x)
    (hpucci : ∀ x ∈ ball 0 1, γ < ‖gradient u x‖ →
      pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧ -f x ≤ pucciMax lam Lam (hessianMatrix u x))
    (hγ_le : γ / m ≤ γ_osc)
    (hflp_le : eLpNorm f (ENNReal.ofReal n)
      (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖})) ≤ ENNReal.ofReal (δ * m))
    {k : ℕ} (ih : osc u (ball 0 (ρ ^ k)) ≤ ENNReal.ofReal ((1 - θ) ^ k * m)) :
    osc u (ball 0 (ρ ^ (k + 1))) ≤ ENNReal.ofReal ((1 - θ) ^ (k + 1) * m) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set r_k : ℝ := ρ ^ k
  set m_k : ℝ := (1 - θ) ^ k * m
  have hrk_pos : 0 < r_k := pow_pos hρ0 k
  have hrk_le1 : r_k ≤ 1 := pow_le_one₀ hρ0.le (by linarith)
  have hmk_pos : 0 < m_k := mul_pos (pow_pos h1θ k) hm_pos
  have hratio_le1 : r_k / (1 - θ) ^ k ≤ 1 :=
    (div_le_one (pow_pos h1θ k)).2 (pow_le_pow_left₀ hρ0.le hρ_lt.le k)
  obtain ⟨c_k, hck_bnd, _⟩ :=
    exists_shift_nonneg_le_of_osc_le (Metric.nonempty_ball.2 hrk_pos) hmk_pos.le ih
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z => r_k • z + 0
  have hφ_ball : φ '' ball 0 1 = ball 0 r_k := by
    simpa [φ] using image_affine_ball (0 : EuclideanSpace ℝ (Fin n)) hrk_pos 1
  have hφ_maps1 : MapsTo φ (ball 0 1) (ball 0 1) := fun z hz =>
    ball_subset_ball hrk_le1 (hφ_ball ▸ ⟨z, hz, rfl⟩)
  let Uu := {x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖}
  have hUu_open : IsOpen Uu := isOpen_grad_gt isOpen_ball hu_c1 γ
  let u_k : EuclideanSpace ℝ (Fin n) → ℝ := fun z => m_k⁻¹ * (u (φ z) - c_k)
  let f_k : EuclideanSpace ℝ (Fin n) → ℝ := fun z => m_k⁻¹ * r_k ^ 2 * f (φ z)
  let γ_k : ℝ := m_k⁻¹ * r_k * γ
  let Uk := {z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ_k < ‖gradient u_k z‖}
  have hφ_c : ContDiff ℝ 2 φ := (contDiff_id.const_smul r_k).add contDiff_const
  have huk_c1 : ContDiffOn ℝ 1 u_k (ball 0 1) :=
    contDiffOn_const.mul ((hu_c1.comp (hφ_c.of_le (by decide)).contDiffOn hφ_maps1).sub
      contDiffOn_const)
  have hUk_open : IsOpen Uk := isOpen_grad_gt isOpen_ball huk_c1 γ_k
  have hUk_maps : MapsTo φ Uk Uu := fun z hz => by
    refine ⟨hφ_maps1 hz.1, ?_⟩
    have hg := gradient_comp_affine_scale (a := m_k⁻¹) (m := c_k)
      ((hu_c1.contDiffAt (isOpen_ball.mem_nhds (hφ_maps1 hz.1))).differentiableAt one_ne_zero)
    have hgt := hz.2
    rw [show gradient u_k z = (m_k⁻¹ * r_k) • gradient u (φ z) from hg, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hgt
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < m_k⁻¹ * r_k)).1 hgt
  have huk_c2 : ContDiffOn ℝ 2 u_k Uk :=
    contDiffOn_const.mul ((hu_c2.comp hφ_c.contDiffOn hUk_maps).sub contDiffOn_const)
  have hfk_cont : ContinuousOn f_k (ball 0 1) :=
    continuousOn_const.mul (hf_cont.comp hφ_c.continuous.continuousOn hφ_maps1)
  have hfk_nn : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ f_k z := fun z hz =>
    mul_nonneg (by positivity) (hf_nn _ (hφ_maps1 hz))
  have huk_bnd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ u_k z ∧ u_k z ≤ 1 :=
    fun z hz => by
      have h := hck_bnd (φ z) (hφ_ball ▸ ⟨z, hz, rfl⟩)
      exact ⟨mul_nonneg (inv_nonneg.2 hmk_pos.le) h.1, by
        dsimp only [u_k]; rw [← div_eq_inv_mul, div_le_one hmk_pos]; exact h.2⟩
  have huk_pucci : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, γ_k < ‖gradient u_k z‖ →
      pucciMin lam Lam (hessianMatrix u_k z) ≤ f_k z ∧
      -f_k z ≤ pucciMax lam Lam (hessianMatrix u_k z) := fun z hz hgt => by
    have hx := hUk_maps ⟨hz, hgt⟩
    have hu_at : ContDiffAt ℝ 2 u (φ z) := hu_c2.contDiffAt (hUu_open.mem_nhds hx)
    rw [show u_k = fun w => m_k⁻¹ * (u (r_k • w + 0) - c_k) from rfl,
      hessianMatrix_comp_affine_scale hu_at,
      pucciMin_smul_of_nonneg hlamLam (by positivity),
      pucciMax_smul_of_nonneg hlamLam (by positivity)]
    have hp := hpucci _ hx.1 hx.2
    have hmul2 := mul_le_mul_of_nonneg_left hp.2 (by positivity : (0 : ℝ) ≤ m_k⁻¹ * r_k ^ 2)
    exact ⟨mul_le_mul_of_nonneg_left hp.1 (by positivity), by dsimp only [f_k]; linarith⟩
  have hγk_mem : γ_k ∈ Set.Icc (0 : ℝ) γ_osc := by
    refine ⟨by positivity, ?_⟩
    rw [show γ_k = (r_k / (1 - θ) ^ k) * (γ / m) by
      dsimp only [γ_k, m_k]; field_simp [hm_pos.ne', (pow_pos h1θ k).ne']]
    calc _ ≤ 1 * γ_osc := mul_le_mul hratio_le1 hγ_le (div_nonneg hγ hm_pos.le) zero_le_one
      _ = γ_osc := one_mul _
  have hfk_lp : eLpNorm f_k (ENNReal.ofReal n) (volume.restrict Uk) ≤ ENNReal.ofReal δ := by
    have hfk_meas : AEStronglyMeasurable f_k (volume.restrict Uk) :=
      (hfk_cont.mono (fun _ hz => hz.1 : Uk ⊆ ball 0 1)).aestronglyMeasurable hUk_open.measurableSet
    have hf_meas : AEStronglyMeasurable f (volume.restrict Uu) :=
      (hf_cont.mono (fun _ hx => hx.1 : Uu ⊆ ball 0 1)).aestronglyMeasurable hUu_open.measurableSet
    have himg : φ '' Uk ⊆ Uu := by rintro _ ⟨z, hz, rfl⟩; exact hUk_maps hz
    have hle_m : m_k⁻¹ * r_k ^ 2 * r_k⁻¹ ≤ m⁻¹ := by
      rw [show m_k⁻¹ * r_k ^ 2 * r_k⁻¹ = (r_k / (1 - θ) ^ k) * m⁻¹ by
        dsimp only [m_k]; field_simp [hrk_pos.ne', hm_pos.ne', (pow_pos h1θ k).ne']]
      exact mul_le_of_le_one_left (inv_nonneg.2 hm_pos.le) hratio_le1
    calc eLpNorm f_k (ENNReal.ofReal n) (volume.restrict Uk)
        ≤ ENNReal.ofReal ((m_k⁻¹ * r_k ^ 2) * r_k⁻¹) *
            eLpNorm f (ENNReal.ofReal n) (volume.restrict Uu) :=
          eLpNorm_le_of_comp_affine hUk_open.measurableSet hUu_open.measurableSet
            hrk_pos (by positivity) himg hfk_meas hf_meas
            (fun z hz => hfk_nn z hz.1) (fun _ hx => hf_nn _ hx.1) (fun _ _ => le_rfl)
      _ ≤ ENNReal.ofReal m⁻¹ * ENNReal.ofReal (δ * m) := by gcongr
      _ = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le)]; congr 1; field_simp [hm_pos.ne']
  have hdim_k := hdim γ_k hγk_mem u_k f_k huk_c1 huk_c2 hfk_cont hfk_nn huk_bnd huk_pucci hfk_lp
  have hosc_scale : osc u (ball 0 (ρ ^ (k + 1))) = ENNReal.ofReal m_k * osc u_k (ball 0 ρ) := by
    have h1 : osc u_k (ball 0 ρ) = ENNReal.ofReal m_k⁻¹ * osc u (ball 0 (r_k * ρ)) := by
      dsimp only [u_k, φ]
      rw [osc_const_mul (inv_nonneg.2 hmk_pos.le), osc_sub_const,
        osc_comp_affine_ball u 0 hrk_pos ρ]
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul hmk_pos.le, mul_inv_cancel₀ hmk_pos.ne',
      ENNReal.ofReal_one, one_mul, pow_succ]
  rw [hosc_scale]
  calc ENNReal.ofReal m_k * osc u_k (ball 0 ρ)
      ≤ ENNReal.ofReal m_k * ENNReal.ofReal (1 - θ) := by gcongr
    _ = ENNReal.ofReal ((1 - θ) ^ (k + 1) * m) := by
        rw [← ENNReal.ofReal_mul hmk_pos.le]; congr 1; dsimp only [m_k]; rw [pow_succ]; ring

/-- **Repaired Theorem 4.1 (`thm:int_hold_est_deg`, Imbert–Silvestre Interior Hölder Estimate)**:
Given ellipticity constants `0 < λ ≤ Λ`, there exist `α ∈ (0, 1)` and `C ≥ 1` such that for any
`γ ≥ 0`, any `u ∈ C¹(B₁) ∩ C²({|∇u| > γ} ∩ B₁)`, and any nonnegative `f ∈ C(B₁)` satisfying
`𝒫⁻_{λ,Λ}(D²u) ≤ f` and `𝒫⁺_{λ,Λ}(D²u) ≥ -f` on `{|∇u| > γ} ∩ B₁`, we have
`\sup_{r ∈ (0, 1)} r^{-α} \mathrm{osc}_{B_r} u ≤ C (\mathrm{osc}_{B_1} u + γ + ‖f‖_{L^n})`. -/
theorem interior_holder_deg [NeZero n] {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ γ : ℝ, 0 ≤ γ →
        ∀ u f : EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiffOn ℝ 1 u (ball 0 1) →
          ContDiffOn ℝ 2 u ({x ∈ ball 0 1 | γ < ‖gradient u x‖}) →
          ContinuousOn f (ball 0 1) →
          (∀ x ∈ ball 0 1, 0 ≤ f x) →
          (∀ x ∈ ball 0 1, γ < ‖gradient u x‖ →
            pucciMin lam Lam (hessianMatrix u x) ≤ f x ∧
            -f x ≤ pucciMax lam Lam (hessianMatrix u x)) →
          (⨆ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)) ≤
            ENNReal.ofReal C *
              (osc u (ball 0 1) + ENNReal.ofReal γ +
                eLpNorm f (ENNReal.ofReal n)
                  (volume.restrict ({x ∈ ball 0 1 | γ < ‖gradient u x‖}))) := by
  obtain ⟨ρ, θ, δ, γ_osc, hρ0, hρ_lt, hθ0, hθ1, hδ0, _, hγ_pos, hdim⟩ :=
    diminish_osc_deg (n := n) hlam hlamLam
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  have hlogρ : Real.log ρ < 0 := Real.log_neg hρ0 (by linarith)
  have hlogθ : Real.log (1 - θ) < 0 := Real.log_neg h1θ (by linarith)
  set α : ℝ := Real.log (1 - θ) / Real.log ρ
  have hα0 : 0 < α := div_pos_of_neg_of_neg hlogθ hlogρ
  have hα1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one_of_neg hlogρ]; exact Real.log_lt_log hρ0 hρ_lt
  set K : ℝ := max 1 (max γ_osc⁻¹ δ⁻¹)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := lt_of_lt_of_le one_pos hK1
  set C : ℝ := (1 - θ)⁻¹ * K
  have hC1 : 1 ≤ C := by
    have h1 : 1 ≤ (1 - θ)⁻¹ := (one_le_inv₀ h1θ).2 (by linarith)
    nlinarith
  refine ⟨α, C, hα0, hα1, hC1, ?_⟩
  intro γ hγ u f hu_c1 hu_c2 hf_cont hf_nn hpucci
  set A : ℝ≥0∞ := osc u (ball 0 1) + ENNReal.ofReal γ +
    eLpNorm f (ENNReal.ofReal n)
      (volume.restrict ({x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖}))
  by_cases hA_top : A = ⊤
  · rw [hA_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (lt_of_lt_of_le one_pos hC1)).ne']
    exact le_top
  by_cases hA_zero : A = 0
  · have hosc0 : osc u (ball 0 1) = 0 :=
      le_zero_iff.1 ((le_trans le_self_add le_self_add).trans hA_zero.le)
    refine iSup₂_le fun r hr => ?_
    rw [le_zero_iff.1 ((osc_mono u (ball_subset_ball hr.2.le)).trans hosc0.le), mul_zero]
    exact bot_le
  have hA_toReal_pos : 0 < A.toReal := ENNReal.toReal_pos hA_zero hA_top
  have hA_eq : A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA_top).symm
  set m : ℝ := K * A.toReal
  have hm_pos : 0 < m := mul_pos hK_pos hA_toReal_pos
  have hosc_le_m : osc u (ball 0 1) ≤ ENNReal.ofReal m := by
    have h1 : osc u (ball 0 1) ≤ ENNReal.ofReal A.toReal := by
      rw [← hA_eq]; exact le_trans le_self_add le_self_add
    exact h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hγ_le_m : γ / m ≤ γ_osc := by
    have h1 : ENNReal.ofReal γ ≤ ENNReal.ofReal A.toReal := by
      rw [← hA_eq]; exact le_trans le_add_self le_self_add
    have hγ_le_A : γ ≤ A.toReal := (ENNReal.ofReal_le_ofReal_iff hA_toReal_pos.le).1 h1
    have hK_ge : γ_osc⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hm_pos]
    calc γ ≤ A.toReal := hγ_le_A
      _ = γ_osc * (γ_osc⁻¹ * A.toReal) := by field_simp [hγ_pos.ne']
      _ ≤ γ_osc * (K * A.toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hA_toReal_pos.le) hγ_pos.le
  have hflp_le_m : eLpNorm f (ENNReal.ofReal n)
      (volume.restrict ({x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖})) ≤
      ENNReal.ofReal (δ * m) := by
    have h1 : eLpNorm f (ENNReal.ofReal n)
        (volume.restrict ({x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 | γ < ‖gradient u x‖})) ≤
        ENNReal.ofReal A.toReal := by rw [← hA_eq]; exact le_add_self
    have hK_ge : δ⁻¹ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    calc A.toReal = δ * (δ⁻¹ * A.toReal) := by field_simp [hδ0.ne']
      _ ≤ δ * (K * A.toReal) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_ge hA_toReal_pos.le) hδ0.le
  have hpow_osc : ∀ k : ℕ, osc u (ball 0 (ρ ^ k)) ≤ ENNReal.ofReal ((1 - θ) ^ k * m) := fun k => by
    induction k with
    | zero => simpa using hosc_le_m
    | succ k ih =>
      exact interior_holder_deg_step hlamLam hρ0 hρ_lt hθ0 hθ1 hγ hm_pos hdim
        hu_c1 hu_c2 hf_cont hf_nn hpucci hγ_le_m hflp_le_m ih
  refine iSup₂_le fun r hr => ?_
  have hr0 : 0 < r := hr.1
  have hlogr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr.2.le
  set k : ℕ := ⌊Real.log r / Real.log ρ⌋₊
  have hk_le : (k : ℝ) ≤ Real.log r / Real.log ρ :=
    Nat.floor_le (div_nonneg_of_nonpos hlogr hlogρ.le)
  have hlt_k1 : Real.log r / Real.log ρ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hr_le_ρk : r ≤ ρ ^ k := by
    calc r = Real.exp (Real.log r) := (Real.exp_log hr0).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log ρ) := Real.exp_le_exp.2 ((le_div_iff_of_neg hlogρ).1 hk_le)
      _ = ρ ^ k := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρ0, mul_comm]
  have hρk1_lt_r : ρ ^ (k + 1) < r := by
    calc ρ ^ (k + 1) = Real.exp (((k : ℝ) + 1) * Real.log ρ) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_def_of_pos hρ0, mul_comm]
      _ < Real.exp (Real.log r) := Real.exp_lt_exp.2 ((div_lt_iff_of_neg hlogρ).1 hlt_k1)
      _ = r := Real.exp_log hr0
  have hρα : ρ ^ α = 1 - θ := by
    rw [Real.rpow_def_of_pos hρ0, show α = Real.log (1 - θ) / Real.log ρ from rfl,
      mul_div_cancel₀ _ hlogρ.ne, Real.exp_log h1θ]
  have hpow_le : (1 - θ) ^ k ≤ (1 - θ)⁻¹ * r ^ α := by
    have h1 : (ρ ^ (k + 1)) ^ α = (1 - θ) ^ (k + 1) := by
      rw [← Real.rpow_natCast ρ (k + 1), ← Real.rpow_mul hρ0.le, mul_comm ((k + 1 : ℕ) : ℝ) α,
        Real.rpow_mul hρ0.le, hρα, Real.rpow_natCast]
    rw [show (1 - θ) ^ k = (1 - θ)⁻¹ * (ρ ^ (k + 1)) ^ α by
      rw [h1, pow_succ', inv_mul_cancel_left₀ h1θ.ne']]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hρ0.le _) hρk1_lt_r.le hα0.le) (inv_nonneg.2 h1θ.le)
  calc ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 r)
      ≤ ENNReal.ofReal (r ^ (-α)) * osc u (ball 0 (ρ ^ k)) := by
        gcongr; exact osc_mono u (ball_subset_ball hr_le_ρk)
    _ ≤ ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal ((1 - θ) ^ k * m) := by
        gcongr; exact hpow_osc k
    _ ≤ ENNReal.ofReal (r ^ (-α)) * ENNReal.ofReal ((1 - θ)⁻¹ * r ^ α * m) := by gcongr
    _ = ENNReal.ofReal C * A := by
        rw [hA_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hrc : r ^ (-α) * r ^ α = 1 := by
          rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
        dsimp only [C, m]
        calc r ^ (-α) * ((1 - θ)⁻¹ * r ^ α * (K * A.toReal))
            = (r ^ (-α) * r ^ α) * ((1 - θ)⁻¹ * K * A.toReal) := by ring
          _ = (1 - θ)⁻¹ * K * A.toReal := by rw [hrc, one_mul]

end Theorem41

end Papers.arxiv_2401_14638
