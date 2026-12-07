module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v2), https://arxiv.org/abs/2408.11171v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP
public import PaperLib.Analysis.LaplaceTransform.BromwichDelay

import PaperLib.Analysis.ODE.ConstantCoeffBVP
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace-Transform PDE-to-ODE Proofs for Hyperbolic and Neutral DNWR and NNWR

Authentic Laplace-transform derivation of Sections 3 and 4 (Theorems 3–6) of `arXiv:2408.11171v2`
for Dirichlet-Neumann and Neumann-Neumann waveform relaxation (DNWR and NNWR) applied to the
homogeneous hyperbolic and neutral delay PDEs on bounded subdomains `(-a, 0)` and `(0, b)`.
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter LaplaceTransform MeasureTheory Set Topology

/-! ### 1. Shared Generic Bounded-Interval Laplace-ODE BVP Solver -/

/-- Left Dirichlet ODE uniqueness on `[-a, 0]` (`a > 0`): `y = intervalDirichletLeft a ω h_hat`. -/
theorem interval_ode_dirichlet_left {a : ℝ} (ha : 0 < a) {y y' : ℝ → ℂ} {ω h_hat : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hcont : ContinuousOn y (Icc (-a) 0))
    (hy_left : y (-a) = 0) (hy_zero : y 0 = h_hat)
    (hy : ∀ x ∈ Ioo (-a) 0, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Ioo (-a) 0, HasDerivAt y' (ω ^ 2 * y x) x) :
    ∀ x ∈ Icc (-a) 0, y x = intervalDirichletLeft a ω h_hat x := fun x hx ↦ by
  rw [ODE.eq_sinh_add_of_zero_left_of_deriv_deriv_eq ha hsa hcont hy_left hy hy' x hx,
    hy_zero, intervalDirichletLeft_apply, mul_div_assoc]

/-- Left Dirichlet ODE interface flux on `[-a, 0]`: `q = h_hat * ω * Complex.coth (ω * a)`. -/
theorem interval_ode_dirichlet_left_deriv {a : ℝ} (ha : 0 < a) {y y' : ℝ → ℂ} {ω h_hat q : ℂ}
    (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0)
    (hcont : ContinuousOn y (Icc (-a) 0)) (hy_left : y (-a) = 0) (hy_zero : y 0 = h_hat)
    (hy : ∀ x ∈ Ioo (-a) 0, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Ioo (-a) 0, HasDerivAt y' (ω ^ 2 * y x) x)
    (hneu : HasDerivWithinAt y q (Icc (-a) 0) 0) : q = h_hat * ω * Complex.coth (ω * a) := by
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hsa
  have h0 := ODE.eq_sinh_add_of_zero_left_of_hasDerivWithinAt_zero ha hsa hca hcont hy_left hy hy'
    hneu 0 (right_mem_Icc.mpr (neg_nonpos.mpr ha.le))
  rw [hy_zero, Complex.ofReal_zero, zero_add] at h0; rw [Complex.coth_def]
  have hmul : h_hat * (ω * Complex.cosh (ω * a)) = q * Complex.sinh (ω * a) := by
    rw [h0]; field_simp [hω, hca]
  field_simp [hsa]; linear_combination -hmul

/-- Right Dirichlet ODE uniqueness on `[0, b]` (`b > 0`): `y = intervalDirichletRight b ω h_hat`. -/
theorem interval_ode_dirichlet_right {b : ℝ} (hb : 0 < b) {y y' : ℝ → ℂ} {ω h_hat : ℂ}
    (hsb : Complex.sinh (ω * b) ≠ 0) (hcont : ContinuousOn y (Icc 0 b))
    (hy_right : y b = 0) (hy_zero : y 0 = h_hat)
    (hy : ∀ x ∈ Ioo 0 b, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Ioo 0 b, HasDerivAt y' (ω ^ 2 * y x) x) :
    ∀ x ∈ Icc 0 b, y x = intervalDirichletRight b ω h_hat x := fun x hx ↦ by
  rw [ODE.eq_sinh_sub_of_zero_right_of_deriv_deriv_eq hb hsb hcont hy_right hy hy' x hx,
    hy_zero, intervalDirichletRight_apply, mul_div_assoc]

/-- Right Dirichlet ODE interface flux on `[0, b]`: `q = -h_hat * ω * Complex.coth (ω * b)`. -/
theorem interval_ode_dirichlet_right_deriv {b : ℝ} (hb : 0 < b) {y y' : ℝ → ℂ} {ω h_hat q : ℂ}
    (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0)
    (hcont : ContinuousOn y (Icc 0 b)) (hy_right : y b = 0) (hy_zero : y 0 = h_hat)
    (hy : ∀ x ∈ Ioo 0 b, HasDerivAt y (y' x) x)
    (hy' : ∀ x ∈ Ioo 0 b, HasDerivAt y' (ω ^ 2 * y x) x)
    (hneu : HasDerivWithinAt y q (Icc 0 b) 0) : q = -h_hat * ω * Complex.coth (ω * b) := by
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hsb
  have h0 := ODE.eq_sinh_sub_of_zero_right_of_hasDerivWithinAt_zero hb hsb hcb hcont hy_right hy hy'
    hneu 0 (left_mem_Icc.mpr hb.le)
  rw [hy_zero, Complex.ofReal_zero, sub_zero] at h0; rw [Complex.coth_def]
  have hmul : h_hat * (ω * Complex.cosh (ω * b)) = -q * Complex.sinh (ω * b) := by
    rw [h0]; field_simp [hω, hcb]
  field_simp [hsb]; linear_combination hmul

/-- DNWR right Neumann ODE uniqueness on `[0, b]` (`b > 0`). -/
theorem interval_ode_dnwr_neumann_right (a : ℝ) {b : ℝ} (hb : 0 < b) {y y' : ℝ → ℂ}
    {ω h_hat q : ℂ} (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0)
    (hcont : ContinuousOn y (Icc 0 b)) (hy_right : y b = 0)
    (hy : ∀ x ∈ Ioo 0 b, HasDerivAt y (y' x) x) (hy' : ∀ x ∈ Ioo 0 b, HasDerivAt y' (ω ^ 2 * y x) x)
    (hneu : HasDerivWithinAt y q (Icc 0 b) 0) (hq : q = h_hat * ω * Complex.coth (ω * a)) :
    ∀ x ∈ Icc 0 b, y x = intervalDNWRNeumannRight a b ω h_hat x := fun x hx ↦ by
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hsb
  rw [ODE.eq_sinh_sub_of_zero_right_of_hasDerivWithinAt_zero hb hsb hcb hcont hy_right hy hy' hneu
    x hx, hq, intervalDNWRNeumannRight_apply]; field_simp [hω, hcb]

/-- NNWR left Neumann ODE uniqueness on `[-a, 0]` (`a > 0`). -/
theorem interval_ode_nnwr_neumann_left {a : ℝ} (b : ℝ) (ha : 0 < a) {φ₁ φ₁' : ℝ → ℂ}
    {ω g_hat q₁ q₂ : ℂ} (hsa : Complex.sinh (ω * a) ≠ 0) (hca : Complex.cosh (ω * a) ≠ 0)
    (hcont : ContinuousOn φ₁ (Icc (-a) 0)) (hφ_left : φ₁ (-a) = 0)
    (hφ : ∀ x ∈ Ioo (-a) 0, HasDerivAt φ₁ (φ₁' x) x)
    (hφ' : ∀ x ∈ Ioo (-a) 0, HasDerivAt φ₁' (ω ^ 2 * φ₁ x) x)
    (hneu : HasDerivWithinAt φ₁ (q₁ - q₂) (Icc (-a) 0) 0)
    (hq₁ : q₁ = g_hat * ω * Complex.coth (ω * a)) (hq₂ : q₂ = -g_hat * ω * Complex.coth (ω * b)) :
    ∀ x ∈ Icc (-a) 0, φ₁ x = intervalNNWRNeumannLeft a b ω g_hat x := fun x hx ↦ by
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hsa
  rw [ODE.eq_sinh_add_of_zero_left_of_hasDerivWithinAt_zero ha hsa hca hcont hφ_left hφ hφ' hneu
    x hx, hq₁, hq₂, intervalNNWRNeumannLeft_apply, intervalNNWRPsi_apply]; field_simp [hω,
      hca]; ring

/-- NNWR right Neumann ODE uniqueness on `[0, b]` (`b > 0`). -/
theorem interval_ode_nnwr_neumann_right (a : ℝ) {b : ℝ} (hb : 0 < b) {φ₂ φ₂' : ℝ → ℂ}
    {ω g_hat q₁ q₂ : ℂ} (hsb : Complex.sinh (ω * b) ≠ 0) (hcb : Complex.cosh (ω * b) ≠ 0)
    (hcont : ContinuousOn φ₂ (Icc 0 b)) (hφ_right : φ₂ b = 0)
    (hφ : ∀ x ∈ Ioo 0 b, HasDerivAt φ₂ (φ₂' x) x)
    (hφ' : ∀ x ∈ Ioo 0 b, HasDerivAt φ₂' (ω ^ 2 * φ₂ x) x)
    (hneu : HasDerivWithinAt φ₂ (-(q₁ - q₂)) (Icc 0 b) 0)
    (hq₁ : q₁ = g_hat * ω * Complex.coth (ω * a)) (hq₂ : q₂ = -g_hat * ω * Complex.coth (ω * b)) :
    ∀ x ∈ Icc 0 b, φ₂ x = intervalNNWRNeumannRight a b ω g_hat x := fun x hx ↦ by
  have hω : ω ≠ 0 := fun h ↦ by simp [h] at hsb
  rw [ODE.eq_sinh_sub_of_zero_right_of_hasDerivWithinAt_zero hb hsb hcb hcont hφ_right hφ hφ' hneu
    x hx, hq₁, hq₂, intervalNNWRNeumannRight_apply, intervalNNWRPsi_apply]; field_simp [hω,
      hcb]; ring

/-! ### 2. Shared Spatial-Laplace Regularity & Private Generic Solvers -/

/-- Shared time-slice, boundary-flux, and spatial Laplace-transform regularity on `[p, q]`. -/
def HasIntervalLaplaceReg (p q s : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc p q, ContinuousOn (u x) (Ici 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
  (ContinuousOn (boundarySpatialDeriv u (Icc p q) 0) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Icc p q) 0 t‖)
      (Ioi 0)) ∧
  ContinuousOn (fun x ↦ laplaceTransform (u x) (s : ℂ)) (Icc p q) ∧
  (∀ x ∈ Ioo p q, HasDerivAt (fun y ↦ laplaceTransform (u y) (s : ℂ))
    (laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
  (∀ x ∈ Ioo p q, HasDerivAt (fun y ↦ laplaceTransform (spatialDeriv u y) (s : ℂ))
    (laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
  HasDerivWithinAt (fun y ↦ laplaceTransform (u y) (s : ℂ))
    (laplaceTransform (boundarySpatialDeriv u (Icc p q) 0) (s : ℂ)) (Icc p q) 0

/-- Characterization of `HasIntervalLaplaceReg`. -/
@[simp, grind =]
theorem hasIntervalLaplaceReg_iff (p q s : ℝ) (u : ℝ → ℝ → ℝ) : HasIntervalLaplaceReg p q s u ↔
    (∀ x ∈ Icc p q, ContinuousOn (u x) (Ici 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
    (ContinuousOn (boundarySpatialDeriv u (Icc p q) 0) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Icc p q) 0 t‖)
        (Ioi 0)) ∧
    ContinuousOn (fun x ↦ laplaceTransform (u x) (s : ℂ)) (Icc p q) ∧
    (∀ x ∈ Ioo p q, HasDerivAt (fun y ↦ laplaceTransform (u y) (s : ℂ))
      (laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
    (∀ x ∈ Ioo p q, HasDerivAt (fun y ↦ laplaceTransform (spatialDeriv u y) (s : ℂ))
      (laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
    HasDerivWithinAt (fun y ↦ laplaceTransform (u y) (s : ℂ))
      (laplaceTransform (boundarySpatialDeriv u (Icc p q) 0) (s : ℂ)) (Icc p q) 0 := by rfl

private lemma laplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    laplaceTransform (fun t ↦ c * f t) s = (c : ℂ) * laplaceTransform f s := by
  rw [laplaceTransform_def, laplaceTransform_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
private lemma laplaceTransform_neg (f : ℝ → ℝ) (s : ℂ) :
    laplaceTransform (fun t ↦ -f t) s = -laplaceTransform f s := by
  simpa using laplaceTransform_const_mul (-1) f s
private lemma integrableOn_cexp_ofReal {f : ℝ → ℝ} {s : ℝ}
    (hm : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  refine hf.mono' (((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable
    measurableSet_Ioi).mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re,
    Complex.norm_real, neg_mul]
private lemma integrableOn_cexp_cont {f : ℝ → ℝ} {s : ℝ} (hc : ContinuousOn f (Ioi 0))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
  integrableOn_cexp_ofReal
    ((Complex.continuous_ofReal.comp_continuousOn hc).aestronglyMeasurable measurableSet_Ioi) hf
private lemma integrableOn_cexp_delay {f : ℝ → ℝ} (τ s : ℝ) (hzero : ∀ t ≤ 0, f t = 0)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f (t - τ) : ℂ)) (Ioi 0) := by
  have hsh : Integrable (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (τ : ℂ)) * Set.indicator
      (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ)) * (f u : ℂ)) (t - τ)) volume :=
    (((integrable_indicator_iff measurableSet_Ioi).mpr hf).comp_sub_right τ).const_mul _
  refine (hsh.integrableOn (s := Ioi 0)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; by_cases ht : τ < t
  · rw [Set.indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr ht)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [Set.indicator_of_notMem (mt mem_Ioi.mp (by linarith)), mul_zero,
      hzero (t - τ) (by linarith), Complex.ofReal_zero, mul_zero]
private lemma integrableOn_cexp_smul {f : ℝ → ℝ} {s : ℝ} (c : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((c * f t : ℝ) : ℂ)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul (c : ℂ)) (fun _ _ ↦ by push_cast; ring) measurableSet_Ioi
private lemma integrableOn_cexp_sub {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((f t - g t : ℝ) : ℂ)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.sub hg)
    (fun _ _ ↦ by dsimp only [Pi.sub_apply]; push_cast; ring) measurableSet_Ioi
private lemma laplaceTransform_add {f g : ℝ → ℝ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi (0 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi (0 : ℝ))) :
    laplaceTransform (fun t ↦ f t + g t) s = laplaceTransform f s + laplaceTransform g s := by
  rw [laplaceTransform_def, laplaceTransform_def, laplaceTransform_def, ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
private lemma laplaceTransform_sub {f g : ℝ → ℝ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi (0 : ℝ)))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi (0 : ℝ))) :
    laplaceTransform (fun t ↦ f t - g t) s = laplaceTransform f s - laplaceTransform g s := by
  rw [laplaceTransform_def, laplaceTransform_def, laplaceTransform_def, ← integral_sub hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
private lemma laplaceTransform_congr_Ioi {f g : ℝ → ℝ} (s : ℂ) (h : ∀ t > 0, f t = g t) :
    laplaceTransform f s = laplaceTransform g s := by
  rw [laplaceTransform_def, laplaceTransform_def]; exact setIntegral_congr_fun measurableSet_Ioi
    fun t ht ↦ by rw [h t ht]
private lemma laplaceTransform_eq_zero_of_Ioi {f : ℝ → ℝ} (s : ℂ) (h : ∀ t > 0, f t = 0) :
    laplaceTransform f s = 0 := by
  rw [laplaceTransform_def]; exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
    rw [h t ht, Complex.ofReal_zero, mul_zero]
private lemma lerch_geom_of_trace {s₁ ρ : ℝ} {h : ℕ → ℝ → ℝ} {e₁ : ℕ → ℝ → ℝ → ℝ}
    (hsc : ∀ j : ℕ, ContinuousOn (e₁ (j + 1) 0) (Ici 0))
    (hsi : ∀ j : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₁ * t)) * ‖e₁ (j + 1) 0 t‖) (Ioi 0))
    (htr : ∀ j : ℕ, ∀ t > 0, e₁ (j + 1) 0 t = h j t)
    (hlap : ∀ s ≥ s₁, ∀ k : ℕ, laplaceTransform (h k) (s : ℂ) =
      ((ρ : ℂ) ^ k) * laplaceTransform (h 0) (s : ℂ)) :
    ∀ k : ℕ, ∀ t > 0, h k t = ρ ^ k * h 0 t := by
  have hc (j : ℕ) : ContinuousOn (h j) (Ioi 0) :=
    ((hsc j).mono Ioi_subset_Ici_self).congr fun u hu ↦ (htr j u hu).symm
  have hi (j : ℕ) : IntegrableOn (fun u ↦ Real.exp (-(s₁ * u)) * h j u) (Ioi 0) := by
    refine (hsi j).mono' (((Continuous.continuousOn (by fun_prop)).mul
      (hc j)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simp [abs_of_pos (Real.exp_pos _), htr j u hu]
  intro k t ht; refine eq_pow_mul_of_laplace_eq (hc k) (hc 0) (hi k) (hi 0) (fun s hs ↦ ?_) t ht
  apply Complex.ofReal_injective
  have hof (j : ℕ) : ((∫ u in Ioi (0 : ℝ), Real.exp (-(s * u)) * h j u : ℝ) : ℂ) =
      laplaceTransform (h j) (s : ℂ) := by
    rw [laplaceTransform_ofReal, realLaplaceTransform_def]; simp_rw [neg_mul]
  rw [hof k, hlap s hs k, ← hof 0]; push_cast; ring
private structure IntervalLaplaceData (p q outer : ℝ) (ω : ℂ) (s : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  outer_zero : ∀ t > 0, u outer t = 0
  reg : HasIntervalLaplaceReg p q s u
  ode : ∀ x ∈ Ioo p q, HasDerivAt (fun y ↦ laplaceTransform (spatialDeriv u y) (s : ℂ))
    (ω ^ 2 * laplaceTransform (u x) (s : ℂ)) x
private lemma mkILD {p q outer : ℝ} {ω : ℂ} {s : ℝ} {u : ℝ → ℝ → ℝ}
    (hout : ∀ t > 0, u outer t = 0) (hreg : HasIntervalLaplaceReg p q s u)
    (hode : ∀ x ∈ Ioo p q, laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      ω ^ 2 * laplaceTransform (u x) (s : ℂ)) : IntervalLaplaceData p q outer ω s u :=
  ⟨hout, hreg, fun x hx ↦ by rw [← hode x hx]; exact hreg.2.2.2.2.1 x hx⟩
private lemma trace_cexp_of_reg {p q s : ℝ} {u : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hreg : HasIntervalLaplaceReg p q s u) (h0 : (0 : ℝ) ∈ Icc p q) (htr : ∀ t > 0, u 0 t = g t) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0) :=
  integrableOn_cexp_cont (((hreg.1 0 h0).1.mono Ioi_subset_Ici_self).congr
    fun t ht ↦ (htr t ht).symm) ((hreg.1 0 h0).2.congr_fun
    (fun t ht ↦ by dsimp only; rw [htr t ht]) measurableSet_Ioi)
private lemma re_mul_pos {ω : ℂ} {a : ℝ} (hω : 0 < ω.re) (ha : 0 < a) : 0 < (ω * a).re := by
  rw [Complex.re_mul_ofReal]; exact mul_pos hω ha
private lemma generic_dnwr_laplace_proof {a b θ : ℝ} {ω : ℝ → ℂ} {s₁ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω : ∀ s ≥ s₁, 0 < (ω s).re)
    (he₁ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData (-a) 0 (-a) (ω s) s (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData 0 b b (ω s) s (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ s ≥ s₁, ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (ω s) (laplaceTransform (h k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDNWRNeumannRight a b (ω s) (laplaceTransform (h k) (s : ℂ)) x) ∧
      laplaceTransform (h k) (s : ℂ) =
        intervalDNWRFactor (θ : ℂ) a b (ω s) ^ k * laplaceTransform (h 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ s₁, ∀ k : ℕ, laplaceTransform (h k) (s : ℂ) =
        ((1 - 2 * θ) ^ k : ℂ) * laplaceTransform (h 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t)) := by
  have h0a : (0 : ℝ) ∈ Icc (-a) 0 := right_mem_Icc.mpr (neg_nonpos.mpr ha.le)
  have h0b : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  let hsub (s : ℝ) (hs : s ≥ s₁) (k : ℕ) :=
    let d₁ := he₁ s hs k; let d₂ := he₂ s hs k
    let haω := re_mul_pos (hω s hs) ha; let hbω := re_mul_pos (hω s hs) hb
    let hsa := Complex.sinh_ne_zero_of_re_pos haω
    let hL₁ := laplaceTransform_eq_zero_of_Ioi (s : ℂ) d₁.outer_zero
    let h0₁ := laplaceTransform_congr_Ioi (s : ℂ) (he₁_trace k)
    let hq₁ := interval_ode_dirichlet_left_deriv ha hsa (Complex.cosh_ne_zero_of_re_pos haω)
      d₁.reg.2.2.1 hL₁ h0₁ d₁.reg.2.2.2.1 d₁.ode d₁.reg.2.2.2.2.2
    And.intro (interval_ode_dirichlet_left ha hsa d₁.reg.2.2.1 hL₁ h0₁ d₁.reg.2.2.2.1 d₁.ode)
      (interval_ode_dnwr_neumann_right a hb (Complex.sinh_ne_zero_of_re_pos hbω)
        (Complex.cosh_ne_zero_of_re_pos hbω) d₂.reg.2.2.1
        (laplaceTransform_eq_zero_of_Ioi (s : ℂ) d₂.outer_zero) d₂.reg.2.2.2.1 d₂.ode
        ((laplaceTransform_congr_Ioi (s : ℂ) (he₂_flux k)) ▸ d₂.reg.2.2.2.2.2) hq₁)
  have hiter (s : ℝ) (hs : s ≥ s₁) : ∀ k : ℕ, laplaceTransform (h k) (s : ℂ) =
      intervalDNWRFactor (θ : ℂ) a b (ω s) ^ k * laplaceTransform (h 0) (s : ℂ) :=
    laplace_interval_dnwr_iter (θ : ℂ) a b (ω s) (fun j ↦ laplaceTransform (h j) (s : ℂ))
      fun k ↦ by
        rw [laplaceTransform_congr_Ioi (s : ℂ) fun t ht ↦ by rw [hupd k t ht, dnwrUpdate_apply],
          laplaceTransform_add (integrableOn_cexp_smul (1 - θ) (trace_cexp_of_reg
            (he₁ s hs k).reg h0a (he₁_trace k))) (integrableOn_cexp_smul θ
            (trace_cexp_of_reg (he₂ s hs k).reg h0b fun _ _ ↦ rfl)),
          laplaceTransform_const_mul (1 - θ), laplaceTransform_const_mul θ, (hsub s hs k).2 0 h0b]
        push_cast; ring
  refine ⟨fun s hs k ↦ ⟨(hsub s hs k).1, (hsub s hs k).2, hiter s hs k⟩, ?_⟩
  rintro rfl
  have hsymm (s : ℝ) (hs : s ≥ s₁) (k : ℕ) : laplaceTransform (h k) (s : ℂ) =
      ((1 - 2 * θ) ^ k : ℂ) * laplaceTransform (h 0) (s : ℂ) := by
    have haω := re_mul_pos (hω s hs) ha
    rw [hiter s hs k, intervalDNWRFactor_self (θ : ℂ) (Complex.sinh_ne_zero_of_re_pos haω)
      (Complex.cosh_ne_zero_of_re_pos haω)]
  exact ⟨hsymm, lerch_geom_of_trace (fun j ↦ ((he₁ s₁ le_rfl j).reg.1 0 h0a).1)
    (fun j ↦ ((he₁ s₁ le_rfl j).reg.1 0 h0a).2) he₁_trace
    (fun s hs k ↦ by simpa using hsymm s hs k)⟩

private lemma generic_nnwr_laplace_proof {a b θ : ℝ} {ω : ℝ → ℂ} {s₁ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hω : ∀ s ≥ s₁, 0 < (ω s).re)
    (he₁ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData (-a) 0 (-a) (ω s) s (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData 0 b b (ω s) s (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData (-a) 0 (-a) (ω s) s (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ s ≥ s₁, ∀ k : ℕ, IntervalLaplaceData 0 b b (ω s) s (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ s ≥ s₁, ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (ω s) (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDirichletRight b (ω s) (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc (-a) 0, laplaceTransform (φ₁ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannLeft a b (ω s) (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (φ₂ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannRight a b (ω s) (laplaceTransform (g k) (s : ℂ)) x) ∧
      laplaceTransform (g k) (s : ℂ) =
        intervalNNWRFactor (θ : ℂ) a b (ω s) ^ k * laplaceTransform (g 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ s₁, ∀ k : ℕ, laplaceTransform (g k) (s : ℂ) =
        ((1 - 4 * θ) ^ k : ℂ) * laplaceTransform (g 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t)) := by
  have h0a : (0 : ℝ) ∈ Icc (-a) 0 := right_mem_Icc.mpr (neg_nonpos.mpr ha.le)
  have h0b : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  let hsub (s : ℝ) (hs : s ≥ s₁) (k : ℕ) :=
    let d₁ := he₁ s hs k; let d₂ := he₂ s hs k; let p₁ := hφ₁ s hs k; let p₂ := hφ₂ s hs k
    let haω := re_mul_pos (hω s hs) ha; let hbω := re_mul_pos (hω s hs) hb
    let hsa := Complex.sinh_ne_zero_of_re_pos haω; let hca := Complex.cosh_ne_zero_of_re_pos haω
    let hsb := Complex.sinh_ne_zero_of_re_pos hbω; let hcb := Complex.cosh_ne_zero_of_re_pos hbω
    let hL₁ := laplaceTransform_eq_zero_of_Ioi (s : ℂ) d₁.outer_zero
    let h0₁ := laplaceTransform_congr_Ioi (s : ℂ) (he₁_trace k)
    let hR₂ := laplaceTransform_eq_zero_of_Ioi (s : ℂ) d₂.outer_zero
    let h0₂ := laplaceTransform_congr_Ioi (s : ℂ) (he₂_trace k)
    let hq₁ := interval_ode_dirichlet_left_deriv ha hsa hca d₁.reg.2.2.1 hL₁ h0₁
      d₁.reg.2.2.2.1 d₁.ode d₁.reg.2.2.2.2.2
    let hq₂ := interval_ode_dirichlet_right_deriv hb hsb hcb d₂.reg.2.2.1 hR₂ h0₂
      d₂.reg.2.2.2.1 d₂.ode d₂.reg.2.2.2.2.2
    let b₁ := laplaceTransform (boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0) (s : ℂ)
    let b₂ := laplaceTransform (boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0) (s : ℂ)
    let hjump : laplaceTransform (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t) (s : ℂ) = b₁ - b₂ :=
      laplaceTransform_sub (integrableOn_cexp_cont d₁.reg.2.1.1 d₁.reg.2.1.2)
        (integrableOn_cexp_cont d₂.reg.2.1.1 d₂.reg.2.1.2)
    let hneu₁ : HasDerivWithinAt (fun y ↦ laplaceTransform (φ₁ (k + 1) y) (s : ℂ))
        (b₁ - b₂) (Icc (-a) 0) 0 := by
      have hc := laplaceTransform_congr_Ioi (s : ℂ) (hφ₁_flux k)
      rw [hjump] at hc; exact hc ▸ p₁.reg.2.2.2.2.2
    let hneu₂ : HasDerivWithinAt (fun y ↦ laplaceTransform (φ₂ (k + 1) y) (s : ℂ))
        (-(b₁ - b₂)) (Icc 0 b) 0 := by
      have hc := laplaceTransform_congr_Ioi (s : ℂ) (hφ₂_flux k)
      rw [laplaceTransform_neg, hjump] at hc; exact hc ▸ p₂.reg.2.2.2.2.2
    And.intro (interval_ode_dirichlet_left ha hsa d₁.reg.2.2.1 hL₁ h0₁ d₁.reg.2.2.2.1 d₁.ode)
      (And.intro (interval_ode_dirichlet_right hb hsb d₂.reg.2.2.1 hR₂ h0₂ d₂.reg.2.2.2.1 d₂.ode)
        (And.intro (interval_ode_nnwr_neumann_left b ha hsa hca p₁.reg.2.2.1
            (laplaceTransform_eq_zero_of_Ioi (s : ℂ) p₁.outer_zero) p₁.reg.2.2.2.1 p₁.ode hneu₁
            hq₁ hq₂) (interval_ode_nnwr_neumann_right a hb hsb hcb p₂.reg.2.2.1
            (laplaceTransform_eq_zero_of_Ioi (s : ℂ) p₂.outer_zero) p₂.reg.2.2.2.1 p₂.ode hneu₂
            hq₁ hq₂)))
  have hiter (s : ℝ) (hs : s ≥ s₁) : ∀ k : ℕ, laplaceTransform (g k) (s : ℂ) =
      intervalNNWRFactor (θ : ℂ) a b (ω s) ^ k * laplaceTransform (g 0) (s : ℂ) := by
    have haω := re_mul_pos (hω s hs) ha; have hbω := re_mul_pos (hω s hs) hb
    refine laplace_interval_nnwr_iter (θ : ℂ) (Complex.sinh_ne_zero_of_re_pos haω)
      (Complex.cosh_ne_zero_of_re_pos haω) (Complex.sinh_ne_zero_of_re_pos hbω)
      (Complex.cosh_ne_zero_of_re_pos hbω) (fun j ↦ laplaceTransform (g j) (s : ℂ)) fun k ↦ ?_
    have p₁_c := trace_cexp_of_reg (hφ₁ s hs k).reg h0a fun _ _ ↦ rfl
    have p₂_c := trace_cexp_of_reg (hφ₂ s hs k).reg h0b fun _ _ ↦ rfl
    rw [laplaceTransform_congr_Ioi (s : ℂ) fun t ht ↦ by rw [hupd k t ht, nnwrUpdate_apply],
      laplaceTransform_sub (trace_cexp_of_reg (he₁ s hs k).reg h0a (he₁_trace k))
        (integrableOn_cexp_smul θ (IntegrableOn.congr_fun (p₁_c.add p₂_c) (fun _ _ ↦ by
          dsimp only [Pi.add_apply]; push_cast; ring) measurableSet_Ioi)),
      laplaceTransform_const_mul θ, laplaceTransform_add p₁_c p₂_c,
      (hsub s hs k).2.2.1 0 h0a, (hsub s hs k).2.2.2 0 h0b]
  refine ⟨fun s hs k ↦ ⟨(hsub s hs k).1, (hsub s hs k).2.1, (hsub s hs k).2.2.1,
    (hsub s hs k).2.2.2, hiter s hs k⟩, ?_⟩
  rintro rfl
  have hsymm (s : ℝ) (hs : s ≥ s₁) (k : ℕ) : laplaceTransform (g k) (s : ℂ) =
      ((1 - 4 * θ) ^ k : ℂ) * laplaceTransform (g 0) (s : ℂ) := by
    have haω := re_mul_pos (hω s hs) ha
    rw [hiter s hs k, intervalNNWRFactor_self (θ : ℂ) (Complex.sinh_ne_zero_of_re_pos haω)
      (Complex.cosh_ne_zero_of_re_pos haω)]
  exact ⟨hsymm, lerch_geom_of_trace (fun j ↦ ((he₁ s₁ le_rfl j).reg.1 0 h0a).1)
    (fun j ↦ ((he₁ s₁ le_rfl j).reg.1 0 h0a).2) he₁_trace
    (fun s hs k ↦ by simpa using hsymm s hs k)⟩

private lemma lerch_scale_seq {p q s₁ ρ : ℝ} {u : ℕ → ℝ → ℝ → ℝ}
    (hreg : ∀ k : ℕ, HasIntervalLaplaceReg p q s₁ (u (k + 1)))
    (hlap : ∀ s ≥ s₁, ∀ k : ℕ, ∀ x ∈ Icc p q,
      laplaceTransform (u (k + 1) x) (s : ℂ) =
        ((ρ ^ k : ℝ) : ℂ) * laplaceTransform (u 1 x) (s : ℂ)) :
    ∀ k : ℕ, ∀ x ∈ Icc p q, ∀ t > 0, u (k + 1) x t = ρ ^ k * u 1 x t := by
  intro k x hx t ht
  have hc (j : ℕ) : ContinuousOn (u (j + 1) x) (Ioi 0) :=
    ((hreg j).1 x hx).1.mono Ioi_subset_Ici_self
  have hi (j : ℕ) : IntegrableOn (fun r ↦ Real.exp (-(s₁ * r)) * u (j + 1) x r) (Ioi 0) := by
    refine ((hreg j).1 x hx).2.mono' (((Continuous.continuousOn (by fun_prop)).mul
      (hc j)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
    simp [abs_of_pos (Real.exp_pos _)]
  refine eq_pow_mul_of_laplace_eq (hc k) (hc 0) (hi k) (hi 0) (fun s hs ↦ ?_) t ht
  apply Complex.ofReal_injective
  have hof (j : ℕ) : ((∫ r in Ioi (0 : ℝ), Real.exp (-(s * r)) * u (j + 1) x r : ℝ) : ℂ) =
      laplaceTransform (u (j + 1) x) (s : ℂ) := by
    rw [laplaceTransform_ofReal, realLaplaceTransform_def]; simp_rw [neg_mul]
  rw [hof k, hlap s hs k x hx, ← hof 0]; push_cast; ring

private lemma tendsto_zero_of_pow_mul {ρ : ℝ} (hρ : |ρ| < 1) {f : ℕ → ℝ → ℝ}
    (hpow : ∀ k : ℕ, ∀ t > 0, f k t = ρ ^ k * f 0 t) :
    ∀ t > 0, Tendsto (fun k ↦ f k t) atTop (𝓝 0) := by
  intro t ht
  have hstep : ∀ k : ℕ, ∀ r ∈ Ioo 0 (t + 1), f (k + 1) r = ρ * f k r := fun k r hr ↦ by
    rw [hpow (k + 1) r hr.1, hpow k r hr.1, pow_succ']; ring
  exact tendsto_geometric_of_iter hρ hstep ⟨ht, by linarith⟩

private lemma tendsto_zero_of_succ_pow_mul_on {p q ρ : ℝ} (hρ : |ρ| < 1) {u : ℕ → ℝ → ℝ → ℝ}
    (hpow : ∀ k : ℕ, ∀ x ∈ Icc p q, ∀ t > 0, u (k + 1) x t = ρ ^ k * u 1 x t) :
    ∀ x ∈ Icc p q, ∀ t > 0, Tendsto (fun k ↦ u k x t) atTop (𝓝 0) := by
  intro x hx t ht
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_zero_of_pow_mul hρ (f := fun k r ↦ u (k + 1) x r)
    (fun k r hr ↦ hpow k x hx r hr) t ht

private lemma succ_eq_zero_of_pow_mul {p q ρ : ℝ} (hρ : ρ = 0) {u : ℕ → ℝ → ℝ → ℝ}
    (hpow : ∀ k : ℕ, ∀ x ∈ Icc p q, ∀ t > 0, u (k + 1) x t = ρ ^ k * u 1 x t) :
    ∀ k ≥ 2, ∀ x ∈ Icc p q, ∀ t > 0, u k x t = 0 := by
  intro k hk x hx t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hpow (m + 1) x hx t ht, hρ, zero_pow (Nat.succ_ne_zero m), zero_mul]

/-! ### 3. Section 3: Hyperbolic Delay PDE Laplace-Transform Proofs (Theorems 3–4) -/

/-- Shared second-order temporal slice regularity on `Ioo p q` for hyperbolic admissibility. -/
def HasHyperbolicSliceReg (p q s : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo p q, ContinuousOn (timeDeriv u x) (Ici 0) ∧
    (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
    (∀ t > 0, HasDerivAt (timeDeriv u x) (timeDeriv2 u x t) t) ∧
    ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv2 u x t‖) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
    Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ Real.exp (-(s * t)) * timeDeriv u x t) atTop (𝓝 0)

/-- Characterization of `HasHyperbolicSliceReg`. -/
@[simp, grind =]
theorem hasHyperbolicSliceReg_iff (p q s : ℝ) (u : ℝ → ℝ → ℝ) : HasHyperbolicSliceReg p q s u ↔
    ∀ x ∈ Ioo p q, ContinuousOn (timeDeriv u x) (Ici 0) ∧
      (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
      (∀ t > 0, HasDerivAt (timeDeriv u x) (timeDeriv2 u x t) t) ∧
      ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv2 u x t‖) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
      Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ Real.exp (-(s * t)) * timeDeriv u x t) atTop (𝓝 0) := by rfl

/-- Laplace-transform admissibility on `[-a, 0]` for the homogeneous hyperbolic delay PDE. -/
def IsLaplaceAdmissibleHyperbolicLeft (a c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo (-a) 0, timeDeriv u x 0 = 0) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
  ∀ s ≥ s₀, HasHyperbolicSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u

/-- Definitional unfolding of `IsLaplaceAdmissibleHyperbolicLeft`. -/
theorem isLaplaceAdmissibleHyperbolicLeft_def (a c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ u =
      ((∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo (-a) 0, timeDeriv u x 0 = 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
      ∀ s ≥ s₀, HasHyperbolicSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u) := by rfl

/-- Characterization of `IsLaplaceAdmissibleHyperbolicLeft`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleHyperbolicLeft_iff (a c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ u ↔
      (∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo (-a) 0, timeDeriv u x 0 = 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
      ∀ s ≥ s₀, HasHyperbolicSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u := by rfl

/-- Laplace-transform admissibility on `[0, b]` for the homogeneous hyperbolic delay PDE. -/
def IsLaplaceAdmissibleHyperbolicRight (b c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo 0 b, timeDeriv u x 0 = 0) ∧
  (∀ x ∈ Ioo 0 b, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
  ∀ s ≥ s₀, HasHyperbolicSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u

/-- Definitional unfolding of `IsLaplaceAdmissibleHyperbolicRight`. -/
theorem isLaplaceAdmissibleHyperbolicRight_def (b c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ u =
      ((∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo 0 b, timeDeriv u x 0 = 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
      ∀ s ≥ s₀, HasHyperbolicSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u) := by rfl

/-- Characterization of `IsLaplaceAdmissibleHyperbolicRight`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleHyperbolicRight_iff (b c lam τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ u ↔
      (∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧ (∀ x ∈ Ioo 0 b, timeDeriv u x 0 = 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
      ∀ s ≥ s₀, HasHyperbolicSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u := by rfl

private lemma re_hyperbolicDispersion_ofReal_pos {c lam τ s : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ)
    (hs : |lam| + 1 ≤ s) : 0 < (hyperbolicDispersion c lam τ (s : ℂ)).re := by
  have hs_pos : 0 < s := by linarith [abs_nonneg lam]
  have hr₀ : 0 < 1 - lam * Real.exp (-(τ * s)) / s ^ 2 := by
    rw [sub_pos, div_lt_one (pow_pos hs_pos 2)]
    have hle : lam * Real.exp (-(τ * s)) ≤ |lam| * 1 := (le_abs_self _).trans (by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hτ hs_pos.le))) (abs_nonneg _))
    nlinarith [abs_nonneg lam]
  rw [hyperbolicDispersion_apply, show 1 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ)) /
      (s : ℂ) ^ 2 = ((1 - lam * Real.exp (-(τ * s)) / s ^ 2 : ℝ) : ℂ) by push_cast; simp [neg_mul],
    ← Complex.ofReal_div, show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) by push_cast; rfl,
    ← Complex.ofReal_cpow hr₀.le, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (div_pos hs_pos hc) (Real.rpow_pos_of_pos hr₀ _)
private lemma laplaceTransform_spatialDeriv2_of_hyperbolic {p q c lam τ s : ℝ}
    {u : ℝ → ℝ → ℝ} {x : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hs : |lam| + 1 ≤ s)
    (hx : x ∈ Ioo p q) (hzero : ∀ t ≤ 0, u x t = 0) (hvel0 : timeDeriv u x 0 = 0)
    (hpde : ∀ t > 0, hyperbolicDelayOp c lam τ u x t = 0)
    (hsreg : HasHyperbolicSliceReg p q s u) (hcont : ContinuousOn (u x) (Ici 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      hyperbolicDispersion c lam τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) := by
  have hs_pos : 0 < s := by linarith [abs_nonneg lam]
  have ht := hsreg x hx; have hu_c := integrableOn_cexp_cont (hcont.mono Ioi_subset_Ici_self) hu_int
  have hmeas_utt : AEStronglyMeasurable (fun t : ℝ ↦ (timeDeriv2 u x t : ℂ))
      (volume.restrict (Ioi 0)) :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_deriv (timeDeriv u x))).aestronglyMeasurable).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
      rw [← (ht.2.2.1 t ht0).deriv]; rfl)
  have hutt_c := integrableOn_cexp_ofReal hmeas_utt ht.2.2.2.2.2.1
  have huxx_c := integrableOn_cexp_cont ht.2.2.2.1 ht.2.2.2.2.2.2.1
  have hlap_tt := laplaceTransform_second_deriv_eq_of_zero (s := (s : ℂ))
    hcont ht.1 ht.2.1 ht.2.2.1 (hzero 0 le_rfl) hvel0 hu_int ht.2.2.2.2.1
    ht.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2
  have hpde_lap := laplaceTransform_eq_zero_of_Ioi (s : ℂ) hpde
  have hpde_expand : laplaceTransform (fun t ↦ hyperbolicDelayOp c lam τ u x t) (s : ℂ) =
      laplaceTransform (timeDeriv2 u x) (s : ℂ) -
        (c : ℂ) ^ 2 * laplaceTransform (spatialDeriv2 u x) (s : ℂ) -
        (lam : ℂ) * laplaceTransform (fun t ↦ u x (t - τ)) (s : ℂ) := by
    simp_rw [hyperbolicDelayOp_apply]
    have h1 := integrableOn_cexp_sub hutt_c (integrableOn_cexp_smul (c ^ 2) huxx_c)
    rw [laplaceTransform_sub h1 (integrableOn_cexp_smul lam (integrableOn_cexp_delay τ s hzero
      hu_c)), laplaceTransform_sub hutt_c (integrableOn_cexp_smul (c ^ 2) huxx_c),
      laplaceTransform_const_mul (c ^ 2), laplaceTransform_const_mul lam]; push_cast; ring
  rw [hpde_expand, hlap_tt, laplaceTransform_sub_delay (u x) hτ (s : ℂ) hzero hu_c] at hpde_lap
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hsq := hyperbolicDispersion_sq hc.ne' lam τ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
  rw [show -(s : ℂ) * (τ : ℂ) = -(τ : ℂ) * (s : ℂ) by ring] at hpde_lap
  calc (c : ℂ) ^ 2 * laplaceTransform (spatialDeriv2 u x) (s : ℂ)
      = ((s : ℂ) ^ 2 - (lam : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ))) *
          laplaceTransform (u x) (s : ℂ) := by linear_combination -hpde_lap
    _ = _ := by rw [← hsq]; ring

/-- **Hyperbolic PDE-to-ODE reduction (left subdomain `[-a, 0]`)**. -/
theorem laplace_hyperbolic_ode_left {a c lam τ s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ u)
    {s : ℝ} (hs : max s₀ (|lam| + 1) ≤ s) {x : ℝ} (hx : x ∈ Ioo (-a) 0) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      hyperbolicDispersion c lam τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) :=
  let ⟨hzero, hvel0, hpde, _, hlap⟩ := hu
  let ⟨hsreg, hreg⟩ := hlap s ((le_max_left _ _).trans hs)
  laplaceTransform_spatialDeriv2_of_hyperbolic hc hτ ((le_max_right _ _).trans hs) hx
    (hzero x (Ioo_subset_Icc_self hx)) (hvel0 x hx) (hpde x hx) hsreg
    (hreg.1 x (Ioo_subset_Icc_self hx)).1 (hreg.1 x (Ioo_subset_Icc_self hx)).2

/-- **Hyperbolic PDE-to-ODE reduction (right subdomain `[0, b]`)**. -/
theorem laplace_hyperbolic_ode_right {b c lam τ s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ u)
    {s : ℝ} (hs : max s₀ (|lam| + 1) ≤ s) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      hyperbolicDispersion c lam τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) :=
  let ⟨hzero, hvel0, hpde, _, hlap⟩ := hu
  let ⟨hsreg, hreg⟩ := hlap s ((le_max_left _ _).trans hs)
  laplaceTransform_spatialDeriv2_of_hyperbolic hc hτ ((le_max_right _ _).trans hs) hx
    (hzero x (Ioo_subset_Icc_self hx)) (hvel0 x hx) (hpde x hx) hsreg
    (hreg.1 x (Ioo_subset_Icc_self hx)).1 (hreg.1 x (Ioo_subset_Icc_self hx)).2

/-- **Theorem 3 (Hyperbolic DNWR via Laplace Transform + Lerch Uniqueness)**. -/
theorem hyperbolic_dnwr_laplace_proof {a b c lam τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ s ≥ max s₀ (|lam| + 1), ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (h k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDNWRNeumannRight a b (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (h k) (s : ℂ)) x) ∧
      laplaceTransform (h k) (s : ℂ) =
        intervalDNWRFactor (θ : ℂ) a b (hyperbolicDispersion c lam τ (s : ℂ)) ^ k *
          laplaceTransform (h 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ max s₀ (|lam| + 1), ∀ k : ℕ, laplaceTransform (h k) (s : ℂ) =
        ((1 - 2 * θ) ^ k : ℂ) * laplaceTransform (h 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t)) :=
  generic_dnwr_laplace_proof ha hb
    (fun _ hs ↦ re_hyperbolicDispersion_ofReal_pos hc hτ ((le_max_right _ _).trans hs))
    (fun _ hs k ↦ mkILD (he₁ k).2.2.2.1 ((he₁ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_left hc hτ (he₁ k) hs hx) he₁_trace
    (fun _ hs k ↦ mkILD (he₂ k).2.2.2.1 ((he₂ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_right hc hτ (he₂ k) hs hx) he₂_flux hupd

/-- **Theorem 4 (Hyperbolic NNWR via Laplace Transform + Lerch Uniqueness)**. -/
theorem hyperbolic_nnwr_laplace_proof {a b c lam τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ s ≥ max s₀ (|lam| + 1), ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDirichletRight b (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc (-a) 0, laplaceTransform (φ₁ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannLeft a b (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (φ₂ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannRight a b (hyperbolicDispersion c lam τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      laplaceTransform (g k) (s : ℂ) =
        intervalNNWRFactor (θ : ℂ) a b (hyperbolicDispersion c lam τ (s : ℂ)) ^ k *
          laplaceTransform (g 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ max s₀ (|lam| + 1), ∀ k : ℕ, laplaceTransform (g k) (s : ℂ) =
        ((1 - 4 * θ) ^ k : ℂ) * laplaceTransform (g 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t)) :=
  generic_nnwr_laplace_proof ha hb
    (fun _ hs ↦ re_hyperbolicDispersion_ofReal_pos hc hτ ((le_max_right _ _).trans hs))
    (fun _ hs k ↦ mkILD (he₁ k).2.2.2.1 ((he₁ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_left hc hτ (he₁ k) hs hx) he₁_trace
    (fun _ hs k ↦ mkILD (he₂ k).2.2.2.1 ((he₂ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_right hc hτ (he₂ k) hs hx) he₂_trace
    (fun _ hs k ↦ mkILD (hφ₁ k).2.2.2.1 ((hφ₁ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_left hc hτ (hφ₁ k) hs hx) hφ₁_flux
    (fun _ hs k ↦ mkILD (hφ₂ k).2.2.2.1 ((hφ₂ k).2.2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_hyperbolic_ode_right hc hτ (hφ₂ k) hs hx) hφ₂_flux hupd

private lemma hyperbolic_dnwr_laplace_scales {a b c lam τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ (k + 1) x t = (1 - 2 * θ) ^ k * e₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ (k + 1) x t = (1 - 2 * θ) ^ k * e₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha
  let s₁ : ℝ := max s₀ (|lam| + 1)
  have hs₀ : s₀ ≤ s₁ := le_max_left _ _
  have hmain := hyperbolic_dnwr_laplace_proof ha hb hc hτ he₁ he₁_trace he₂ he₂_flux hupd
  obtain ⟨hlap_h, htime_h⟩ := hmain.2 hab
  refine ⟨htime_h, lerch_scale_seq (fun k ↦ ((he₁ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((he₂ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_⟩
  · rw [(hmain.1 s hs k).1 x hx, (hmain.1 s hs 0).1 x hx, hlap_h s hs k]
    simp only [intervalDirichletLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.1 x hx, (hmain.1 s hs 0).2.1 x hx, hlap_h s hs k]
    simp only [intervalDNWRNeumannRight_apply]; push_cast; ring

/-- Equal-subdomain (`a = b`) hyperbolic DNWR linear convergence on `(0, ∞)` deduced from
`hyperbolic_dnwr_laplace_proof` for `θ ∈ (0, 1) \ {1 / 2}`. -/
theorem hyperbolic_dnwr_laplace_linear_convergence {a b c lam τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ_half : θ ≠ 1 / 2)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t > 0, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
      (∀ t > 0, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) := by
  obtain ⟨hh, he₁_s, he₂_s⟩ :=
    hyperbolic_dnwr_laplace_scales ha hab hc hτ he₁ he₁_trace he₂ he₂_flux hupd
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  exact ⟨abs_one_sub_two_mul_pos hθ_half, hlt,
    fun k t ht ↦ by rw [hh k t ht, abs_mul, abs_pow],
    tendsto_zero_of_pow_mul hlt hh,
    tendsto_zero_of_succ_pow_mul_on hlt he₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt he₂_s⟩

/-- Equal-subdomain (`a = b`) hyperbolic DNWR two-iteration convergence on `(0, ∞)` deduced from
`hyperbolic_dnwr_laplace_proof` at `θ = 1 / 2`. -/
theorem hyperbolic_dnwr_laplace_two_iter_convergence {a b c lam τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ) (hθ : θ = 1 / 2)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ k ≥ 1, ∀ t > 0, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ k x t = 0) := by
  obtain ⟨hh, he₁_s, he₂_s⟩ :=
    hyperbolic_dnwr_laplace_scales ha hab hc hτ he₁ he₁_trace he₂ he₂_flux hupd
  have hρ : 1 - 2 * θ = 0 := by rw [hθ, one_sub_two_mul_half]
  exact ⟨fun k hk t ht ↦ by rw [hh k t ht, hρ, zero_pow (by omega), zero_mul],
    succ_eq_zero_of_pow_mul hρ he₁_s, succ_eq_zero_of_pow_mul hρ he₂_s⟩

private lemma hyperbolic_nnwr_laplace_scales {a b c lam τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ (k + 1) x t = (1 - 4 * θ) ^ k * e₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ (k + 1) x t = (1 - 4 * θ) ^ k * e₂ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, φ₁ (k + 1) x t = (1 - 4 * θ) ^ k * φ₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, φ₂ (k + 1) x t = (1 - 4 * θ) ^ k * φ₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha
  let s₁ : ℝ := max s₀ (|lam| + 1)
  have hs₀ : s₀ ≤ s₁ := le_max_left _ _
  have hmain := hyperbolic_nnwr_laplace_proof ha hb hc hτ he₁ he₁_trace he₂ he₂_trace
    hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  obtain ⟨hlap_g, htime_g⟩ := hmain.2 hab
  refine ⟨htime_g, lerch_scale_seq (fun k ↦ ((he₁ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((he₂ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((hφ₁ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((hφ₂ k).2.2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_⟩
  · rw [(hmain.1 s hs k).1 x hx, (hmain.1 s hs 0).1 x hx, hlap_g s hs k]
    simp only [intervalDirichletLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.1 x hx, (hmain.1 s hs 0).2.1 x hx, hlap_g s hs k]
    simp only [intervalDirichletRight_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.2.1 x hx, (hmain.1 s hs 0).2.2.1 x hx, hlap_g s hs k]
    simp only [intervalNNWRNeumannLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.2.2.1 x hx, (hmain.1 s hs 0).2.2.2.1 x hx, hlap_g s hs k]
    simp only [intervalNNWRNeumannRight_apply]; push_cast; ring

/-- Equal-subdomain (`a = b`) hyperbolic NNWR linear convergence on `(0, ∞)` deduced from
`hyperbolic_nnwr_laplace_proof` for `θ ∈ (0, 1 / 2) \ {1 / 4}`. -/
theorem hyperbolic_nnwr_laplace_linear_convergence {a b c lam τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) (hθ_quarter : θ ≠ 1 / 4)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t > 0, |g k t| = |1 - 4 * θ| ^ k * |g 0 t|) ∧
      (∀ t > 0, Tendsto (fun k ↦ g k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ φ₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ φ₂ k x t) atTop (𝓝 0)) := by
  obtain ⟨hg, he₁_s, he₂_s, hφ₁_s, hφ₂_s⟩ := hyperbolic_nnwr_laplace_scales ha hab hc hτ
    he₁ he₁_trace he₂ he₂_trace hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  exact ⟨abs_one_sub_four_mul_pos hθ_quarter, hlt,
    fun k t ht ↦ by rw [hg k t ht, abs_mul, abs_pow],
    tendsto_zero_of_pow_mul hlt hg,
    tendsto_zero_of_succ_pow_mul_on hlt he₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt he₂_s,
    tendsto_zero_of_succ_pow_mul_on hlt hφ₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt hφ₂_s⟩

/-- Equal-subdomain (`a = b`) hyperbolic NNWR two-iteration convergence on `(0, ∞)` deduced from
`hyperbolic_nnwr_laplace_proof` at `θ = 1 / 4`. -/
theorem hyperbolic_nnwr_laplace_two_iter_convergence {a b c lam τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hc : 0 < c) (hτ : 0 ≤ τ) (hθ : θ = 1 / 4)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicLeft a c lam τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleHyperbolicRight b c lam τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ k ≥ 1, ∀ t > 0, g k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, φ₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, φ₂ k x t = 0) := by
  obtain ⟨hg, he₁_s, he₂_s, hφ₁_s, hφ₂_s⟩ := hyperbolic_nnwr_laplace_scales ha hab hc hτ
    he₁ he₁_trace he₂ he₂_trace hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  have hρ : 1 - 4 * θ = 0 := by rw [hθ, one_sub_four_mul_quarter]
  exact ⟨fun k hk t ht ↦ by rw [hg k t ht, hρ, zero_pow (by omega), zero_mul],
    succ_eq_zero_of_pow_mul hρ he₁_s, succ_eq_zero_of_pow_mul hρ he₂_s,
    succ_eq_zero_of_pow_mul hρ hφ₁_s, succ_eq_zero_of_pow_mul hρ hφ₂_s⟩

/-! ### 4. Section 4: Neutral Delay PDE Laplace-Transform Proofs (Theorems 5–6) -/

/-- Shared first-order temporal slice regularity on `Ioo p q` for neutral admissibility. -/
def HasNeutralSliceReg (p q s : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ioo p q, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
    ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
    Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)

/-- Characterization of `HasNeutralSliceReg`. -/
@[simp, grind =]
theorem hasNeutralSliceReg_iff (p q s : ℝ) (u : ℝ → ℝ → ℝ) : HasNeutralSliceReg p q s u ↔
    ∀ x ∈ Ioo p q, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
      ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
      Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0) := by rfl

/-- Laplace-transform admissibility on `[-a, 0]` for the homogeneous neutral delay PDE. -/
def IsLaplaceAdmissibleNeutralLeft (a μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧
  (∀ x ∈ Ioo (-a) 0, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
  ∀ s ≥ s₀, HasNeutralSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u

/-- Definitional unfolding of `IsLaplaceAdmissibleNeutralLeft`. -/
theorem isLaplaceAdmissibleNeutralLeft_def (a μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ u =
      ((∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
      ∀ s ≥ s₀, HasNeutralSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u) := by rfl

/-- Characterization of `IsLaplaceAdmissibleNeutralLeft`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleNeutralLeft_iff (a μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ u ↔
      (∀ x ∈ Icc (-a) 0, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x ∈ Ioo (-a) 0, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u (-a) t = 0) ∧
      ∀ s ≥ s₀, HasNeutralSliceReg (-a) 0 s u ∧ HasIntervalLaplaceReg (-a) 0 s u := by rfl

/-- Laplace-transform admissibility on `[0, b]` for the homogeneous neutral delay PDE. -/
def IsLaplaceAdmissibleNeutralRight (b μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧
  (∀ x ∈ Ioo 0 b, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
  ∀ s ≥ s₀, HasNeutralSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u

/-- Definitional unfolding of `IsLaplaceAdmissibleNeutralRight`. -/
theorem isLaplaceAdmissibleNeutralRight_def (b μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ u =
      ((∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
      ∀ s ≥ s₀, HasNeutralSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u) := by rfl

/-- Characterization of `IsLaplaceAdmissibleNeutralRight`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleNeutralRight_iff (b μ c r d τ s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ u ↔
      (∀ x ∈ Icc 0 b, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x ∈ Ioo 0 b, ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) ∧ (∀ t > 0, u b t = 0) ∧
      ∀ s ≥ s₀, HasNeutralSliceReg 0 b s u ∧ HasIntervalLaplaceReg 0 b s u := by rfl

private lemma re_neutralDispersion_ofReal_pos {μ c r d τ s : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hs : |r| + |d| + 1 ≤ s) : 0 < (neutralDispersion μ c r d τ (s : ℂ)).re := by
  have hexp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hτ (by linarith [abs_nonneg r, abs_nonneg d])))
  have hd_le : d * Real.exp (-(τ * s)) ≤ |d| := (le_abs_self _).trans (by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hexp (abs_nonneg d)).trans_eq (mul_one _))
  have hnum : 0 < s - r - d * Real.exp (-(τ * s)) := by linarith [le_abs_self r]
  exact re_neutralDispersion_pos hμ (by
    rw [show ((s : ℂ) - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ))) /
        (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * (s : ℂ))) = (((s - r -
        d * Real.exp (-(τ * s))) / (1 + c ^ 2 * Real.exp (-(τ * s))) : ℝ) : ℂ) by
      push_cast; simp [neg_mul]]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl (div_pos hnum (by positivity))))
private lemma spatialDeriv2_eq_zero_of_Ioo {p q : ℝ} {u : ℝ → ℝ → ℝ}
    (hzero : ∀ x ∈ Icc p q, ∀ t ≤ 0, u x t = 0) {x : ℝ} (hx : x ∈ Ioo p q) {t : ℝ} (ht : t ≤ 0) :
    spatialDeriv2 u x t = 0 := by
  have h1 (y : ℝ) (hy : y ∈ Ioo p q) : deriv (fun z ↦ u z t) y = 0 := by
    have heq : (fun z ↦ u z t) =ᶠ[𝓝 y] 0 :=
      Eventually.mono (Ioo_mem_nhds hy.1 hy.2) fun z hz ↦ hzero z (Ioo_subset_Icc_self hz) t ht
    simp [heq.deriv_eq]
  have h2 : deriv (fun z ↦ u z t) =ᶠ[𝓝 x] 0 := Eventually.mono (Ioo_mem_nhds hx.1 hx.2) h1
  simp [spatialDeriv2_apply, h2.deriv_eq]
private lemma laplaceTransform_spatialDeriv2_of_neutral {p q μ c r d τ s : ℝ}
    {u : ℝ → ℝ → ℝ} {x : ℝ} (hμ : 0 < μ) (hτ : 0 ≤ τ) (hx : x ∈ Ioo p q)
    (hzero : ∀ t ≤ 0, u x t = 0) (hzero_xx : ∀ t ≤ 0, spatialDeriv2 u x t = 0)
    (hpde : ∀ t > 0, neutralDelayOp μ c r d τ u x t = 0) (hsreg : HasNeutralSliceReg p q s u)
    (hcont : ContinuousOn (u x) (Ici 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      neutralDispersion μ c r d τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) := by
  have ht := hsreg x hx; have hu_c := integrableOn_cexp_cont (hcont.mono Ioi_subset_Ici_self) hu_int
  have hmeas_ut : AEStronglyMeasurable (fun t : ℝ ↦ (timeDeriv u x t : ℂ))
      (volume.restrict (Ioi 0)) := by
    simp_rw [timeDeriv_apply]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_deriv (u x))).aestronglyMeasurable
  have hut_c := integrableOn_cexp_ofReal hmeas_ut ht.2.2.1
  have huxx_c := integrableOn_cexp_cont ht.2.1 ht.2.2.2.1
  have hlap_t := laplaceTransform_deriv_eq_of_zero (s := (s : ℂ))
    hcont ht.1 (hzero 0 le_rfl) hu_int ht.2.2.1 ht.2.2.2.2
  have hpde_lap := laplaceTransform_eq_zero_of_Ioi (s : ℂ) hpde
  have hpde_expand : laplaceTransform (fun t ↦ neutralDelayOp μ c r d τ u x t) (s : ℂ) =
      laplaceTransform (timeDeriv u x) (s : ℂ) -
        (μ : ℂ) ^ 2 * laplaceTransform (spatialDeriv2 u x) (s : ℂ) -
        (μ : ℂ) ^ 2 * (c : ℂ) ^ 2 * laplaceTransform (fun t ↦ spatialDeriv2 u x (t - τ)) (s : ℂ) -
        (r : ℂ) * laplaceTransform (u x) (s : ℂ) -
        (d : ℂ) * laplaceTransform (fun t ↦ u x (t - τ)) (s : ℂ) := by
    simp_rw [neutralDelayOp_apply]
    have h1 := integrableOn_cexp_sub hut_c (integrableOn_cexp_smul (μ ^ 2) huxx_c)
    have h2d := integrableOn_cexp_smul (μ ^ 2 * c ^ 2) (integrableOn_cexp_delay τ s hzero_xx huxx_c)
    have h2 := integrableOn_cexp_sub h1 h2d
    rw [laplaceTransform_sub (integrableOn_cexp_sub h2 (integrableOn_cexp_smul r hu_c))
        (integrableOn_cexp_smul d (integrableOn_cexp_delay τ s hzero hu_c)),
      laplaceTransform_sub h2 (integrableOn_cexp_smul r hu_c), laplaceTransform_sub h1 h2d,
      laplaceTransform_sub hut_c (integrableOn_cexp_smul (μ ^ 2) huxx_c),
      laplaceTransform_const_mul (μ ^ 2), laplaceTransform_const_mul (μ ^ 2 * c ^ 2),
      laplaceTransform_const_mul r, laplaceTransform_const_mul d]; push_cast; ring
  rw [hpde_expand, hlap_t, laplaceTransform_sub_delay (u x) hτ (s : ℂ) hzero hu_c,
    laplaceTransform_sub_delay (spatialDeriv2 u x) hτ (s : ℂ) hzero_xx huxx_c] at hpde_lap
  have hden_ne : (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * (s : ℂ))) ≠ 0 := by
    rw [show 1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * (s : ℂ)) =
      ((1 + c ^ 2 * Real.exp (-(τ * s)) : ℝ) : ℂ) by push_cast; simp [neg_mul]]
    exact Complex.ofReal_ne_zero.mpr (by positivity : 0 < 1 + c ^ 2 * Real.exp (-(τ * s))).ne'
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hμ.ne')) hden_ne)
  have hsq := neutralDispersion_sq hμ.ne' c r d τ hden_ne
  rw [show -(s : ℂ) * (τ : ℂ) = -(τ : ℂ) * (s : ℂ) by ring] at hpde_lap
  calc ((μ : ℂ) ^ 2 * (1 + (c : ℂ) ^ 2 * Complex.exp (-(τ : ℂ) * (s : ℂ)))) *
          laplaceTransform (spatialDeriv2 u x) (s : ℂ)
      = ((s : ℂ) - (r : ℂ) - (d : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ))) *
          laplaceTransform (u x) (s : ℂ) := by linear_combination -hpde_lap
    _ = _ := by rw [← hsq]; ring

/-- **Neutral PDE-to-ODE reduction (left subdomain `[-a, 0]`)**. -/
theorem laplace_neutral_ode_left {a μ c r d τ s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ u)
    {s : ℝ} (hs : max s₀ (|r| + |d| + 1) ≤ s) {x : ℝ} (hx : x ∈ Ioo (-a) 0) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      neutralDispersion μ c r d τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) :=
  let ⟨hzero, hpde, _, hlap⟩ := hu
  let ⟨hsreg, hreg⟩ := hlap s ((le_max_left _ _).trans hs)
  laplaceTransform_spatialDeriv2_of_neutral hμ hτ hx (hzero x (Ioo_subset_Icc_self hx))
    (fun _ hle ↦ spatialDeriv2_eq_zero_of_Ioo hzero hx hle) (hpde x hx) hsreg
    (hreg.1 x (Ioo_subset_Icc_self hx)).1 (hreg.1 x (Ioo_subset_Icc_self hx)).2

/-- **Neutral PDE-to-ODE reduction (right subdomain `[0, b]`)**. -/
theorem laplace_neutral_ode_right {b μ c r d τ s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hμ : 0 < μ) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ u)
    {s : ℝ} (hs : max s₀ (|r| + |d| + 1) ≤ s) {x : ℝ} (hx : x ∈ Ioo 0 b) :
    laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      neutralDispersion μ c r d τ (s : ℂ) ^ 2 * laplaceTransform (u x) (s : ℂ) :=
  let ⟨hzero, hpde, _, hlap⟩ := hu
  let ⟨hsreg, hreg⟩ := hlap s ((le_max_left _ _).trans hs)
  laplaceTransform_spatialDeriv2_of_neutral hμ hτ hx (hzero x (Ioo_subset_Icc_self hx))
    (fun _ hle ↦ spatialDeriv2_eq_zero_of_Ioo hzero hx hle) (hpde x hx) hsreg
    (hreg.1 x (Ioo_subset_Icc_self hx)).1 (hreg.1 x (Ioo_subset_Icc_self hx)).2

/-- **Theorem 5 (Neutral DNWR via Laplace Transform + Lerch Uniqueness)**. -/
theorem neutral_dnwr_laplace_proof {a b μ c r d τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ s ≥ max s₀ (|r| + |d| + 1), ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (h k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDNWRNeumannRight a b (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (h k) (s : ℂ)) x) ∧
      laplaceTransform (h k) (s : ℂ) =
        (1 - (θ : ℂ) - (θ : ℂ) *
          (Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * a) /
            Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * b))) ^ k *
          laplaceTransform (h 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ max s₀ (|r| + |d| + 1), ∀ k : ℕ, laplaceTransform (h k) (s : ℂ) =
        ((1 - 2 * θ) ^ k : ℂ) * laplaceTransform (h 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t)) := by
  have hmain := generic_dnwr_laplace_proof ha hb
    (fun _ hs ↦ re_neutralDispersion_ofReal_pos hμ hτ ((le_max_right _ _).trans hs))
    (fun _ hs k ↦ mkILD (he₁ k).2.2.1 ((he₁ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_left hμ hτ (he₁ k) hs hx) he₁_trace
    (fun _ hs k ↦ mkILD (he₂ k).2.2.1 ((he₂ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_right hμ hτ (he₂ k) hs hx) he₂_flux hupd
  refine ⟨fun s hs k ↦ ?_, hmain.2⟩
  obtain ⟨h₁, h₂, hiter⟩ := hmain.1 s hs k
  have hbω := re_mul_pos
    (re_neutralDispersion_ofReal_pos (c := c) hμ hτ ((le_max_right _ _).trans hs)) hb
  rw [intervalDNWRFactor_eq_coth_div (θ : ℂ) a
    (Complex.sinh_ne_zero_of_re_pos hbω) (Complex.cosh_ne_zero_of_re_pos hbω)] at hiter
  exact ⟨h₁, h₂, hiter⟩

/-- **Theorem 6 (Neutral NNWR via Laplace Transform + Lerch Uniqueness)**. -/
theorem neutral_nnwr_laplace_proof {a b μ c r d τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ s ≥ max s₀ (|r| + |d| + 1), ∀ k : ℕ,
      (∀ x ∈ Icc (-a) 0, laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        intervalDirichletLeft a (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        intervalDirichletRight b (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc (-a) 0, laplaceTransform (φ₁ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannLeft a b (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ∈ Icc 0 b, laplaceTransform (φ₂ (k + 1) x) (s : ℂ) =
        intervalNNWRNeumannRight a b (neutralDispersion μ c r d τ (s : ℂ))
          (laplaceTransform (g k) (s : ℂ)) x) ∧
      laplaceTransform (g k) (s : ℂ) =
        (1 - (θ : ℂ) * (2 +
          Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * a) /
            Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * b) +
          Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * b) /
            Complex.coth (neutralDispersion μ c r d τ (s : ℂ) * a))) ^ k *
          laplaceTransform (g 0) (s : ℂ)) ∧
    (a = b → (∀ s ≥ max s₀ (|r| + |d| + 1), ∀ k : ℕ, laplaceTransform (g k) (s : ℂ) =
        ((1 - 4 * θ) ^ k : ℂ) * laplaceTransform (g 0) (s : ℂ)) ∧
      (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t)) := by
  have hmain := generic_nnwr_laplace_proof ha hb
    (fun _ hs ↦ re_neutralDispersion_ofReal_pos hμ hτ ((le_max_right _ _).trans hs))
    (fun _ hs k ↦ mkILD (he₁ k).2.2.1 ((he₁ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_left hμ hτ (he₁ k) hs hx) he₁_trace
    (fun _ hs k ↦ mkILD (he₂ k).2.2.1 ((he₂ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_right hμ hτ (he₂ k) hs hx) he₂_trace
    (fun _ hs k ↦ mkILD (hφ₁ k).2.2.1 ((hφ₁ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_left hμ hτ (hφ₁ k) hs hx) hφ₁_flux
    (fun _ hs k ↦ mkILD (hφ₂ k).2.2.1 ((hφ₂ k).2.2.2 _ ((le_max_left _ _).trans hs)).2
      fun _ hx ↦ laplace_neutral_ode_right hμ hτ (hφ₂ k) hs hx) hφ₂_flux hupd
  refine ⟨fun s hs k ↦ ?_, hmain.2⟩
  obtain ⟨h₁, h₂, h₃, h₄, hiter⟩ := hmain.1 s hs k
  have haω := re_mul_pos
    (re_neutralDispersion_ofReal_pos (c := c) hμ hτ ((le_max_right _ _).trans hs)) ha
  have hbω := re_mul_pos
    (re_neutralDispersion_ofReal_pos (c := c) hμ hτ ((le_max_right _ _).trans hs)) hb
  rw [intervalNNWRFactor_eq_coth_div (θ : ℂ)
    (Complex.sinh_ne_zero_of_re_pos haω) (Complex.cosh_ne_zero_of_re_pos haω)
    (Complex.sinh_ne_zero_of_re_pos hbω) (Complex.cosh_ne_zero_of_re_pos hbω)] at hiter
  exact ⟨h₁, h₂, h₃, h₄, hiter⟩

private lemma neutral_dnwr_laplace_scales {a b μ c r d τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ (k + 1) x t = (1 - 2 * θ) ^ k * e₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ (k + 1) x t = (1 - 2 * θ) ^ k * e₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha
  let s₁ : ℝ := max s₀ (|r| + |d| + 1)
  have hs₀ : s₀ ≤ s₁ := le_max_left _ _
  have hmain := neutral_dnwr_laplace_proof ha hb hμ hτ he₁ he₁_trace he₂ he₂_flux hupd
  obtain ⟨hlap_h, htime_h⟩ := hmain.2 hab
  refine ⟨htime_h, lerch_scale_seq (fun k ↦ ((he₁ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((he₂ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_⟩
  · rw [(hmain.1 s hs k).1 x hx, (hmain.1 s hs 0).1 x hx, hlap_h s hs k]
    simp only [intervalDirichletLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.1 x hx, (hmain.1 s hs 0).2.1 x hx, hlap_h s hs k]
    simp only [intervalDNWRNeumannRight_apply]; push_cast; ring

/-- Equal-subdomain (`a = b`) neutral DNWR linear convergence on `(0, ∞)` deduced from
`neutral_dnwr_laplace_proof` for `θ ∈ (0, 1) \ {1 / 2}`. -/
theorem neutral_dnwr_laplace_linear_convergence {a b μ c r d τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ_half : θ ≠ 1 / 2)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t > 0, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
      (∀ t > 0, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) := by
  obtain ⟨hh, he₁_s, he₂_s⟩ :=
    neutral_dnwr_laplace_scales ha hab hμ hτ he₁ he₁_trace he₂ he₂_flux hupd
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  exact ⟨abs_one_sub_two_mul_pos hθ_half, hlt,
    fun k t ht ↦ by rw [hh k t ht, abs_mul, abs_pow],
    tendsto_zero_of_pow_mul hlt hh,
    tendsto_zero_of_succ_pow_mul_on hlt he₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt he₂_s⟩

/-- Equal-subdomain (`a = b`) neutral DNWR two-iteration convergence on `(0, ∞)` deduced from
`neutral_dnwr_laplace_proof` at `θ = 1 / 2`. -/
theorem neutral_dnwr_laplace_two_iter_convergence {a b μ c r d τ s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ) (hθ : θ = 1 / 2)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) 0) t) :
    (∀ k ≥ 1, ∀ t > 0, h k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ k x t = 0) := by
  obtain ⟨hh, he₁_s, he₂_s⟩ :=
    neutral_dnwr_laplace_scales ha hab hμ hτ he₁ he₁_trace he₂ he₂_flux hupd
  have hρ : 1 - 2 * θ = 0 := by rw [hθ, one_sub_two_mul_half]
  exact ⟨fun k hk t ht ↦ by rw [hh k t ht, hρ, zero_pow (by omega), zero_mul],
    succ_eq_zero_of_pow_mul hρ he₁_s, succ_eq_zero_of_pow_mul hρ he₂_s⟩

private lemma neutral_nnwr_laplace_scales {a b μ c r d τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ (k + 1) x t = (1 - 4 * θ) ^ k * e₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ (k + 1) x t = (1 - 4 * θ) ^ k * e₂ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc (-a) 0, ∀ t > 0, φ₁ (k + 1) x t = (1 - 4 * θ) ^ k * φ₁ 1 x t) ∧
    (∀ k : ℕ, ∀ x ∈ Icc 0 b, ∀ t > 0, φ₂ (k + 1) x t = (1 - 4 * θ) ^ k * φ₂ 1 x t) := by
  have hb : 0 < b := hab ▸ ha
  let s₁ : ℝ := max s₀ (|r| + |d| + 1)
  have hs₀ : s₀ ≤ s₁ := le_max_left _ _
  have hmain := neutral_nnwr_laplace_proof ha hb hμ hτ he₁ he₁_trace he₂ he₂_trace
    hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  obtain ⟨hlap_g, htime_g⟩ := hmain.2 hab
  refine ⟨htime_g, lerch_scale_seq (fun k ↦ ((he₁ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((he₂ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((hφ₁ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_,
    lerch_scale_seq (fun k ↦ ((hφ₂ k).2.2.2 s₁ hs₀).2) fun s hs k x hx ↦ ?_⟩
  · rw [(hmain.1 s hs k).1 x hx, (hmain.1 s hs 0).1 x hx, hlap_g s hs k]
    simp only [intervalDirichletLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.1 x hx, (hmain.1 s hs 0).2.1 x hx, hlap_g s hs k]
    simp only [intervalDirichletRight_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.2.1 x hx, (hmain.1 s hs 0).2.2.1 x hx, hlap_g s hs k]
    simp only [intervalNNWRNeumannLeft_apply]; push_cast; ring
  · rw [(hmain.1 s hs k).2.2.2.1 x hx, (hmain.1 s hs 0).2.2.2.1 x hx, hlap_g s hs k]
    simp only [intervalNNWRNeumannRight_apply]; push_cast; ring

/-- Equal-subdomain (`a = b`) neutral NNWR linear convergence on `(0, ∞)` deduced from
`neutral_nnwr_laplace_proof` for `θ ∈ (0, 1 / 2) \ {1 / 4}`. -/
theorem neutral_nnwr_laplace_linear_convergence {a b μ c r d τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) (hθ_quarter : θ ≠ 1 / 4)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1 ∧
      (∀ k : ℕ, ∀ t > 0, |g k t| = |1 - 4 * θ| ^ k * |g 0 t|) ∧
      (∀ t > 0, Tendsto (fun k ↦ g k t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ e₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ e₂ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc (-a) 0, ∀ t > 0, Tendsto (fun k ↦ φ₁ k x t) atTop (𝓝 0)) ∧
      (∀ x ∈ Icc 0 b, ∀ t > 0, Tendsto (fun k ↦ φ₂ k x t) atTop (𝓝 0)) := by
  obtain ⟨hg, he₁_s, he₂_s, hφ₁_s, hφ₂_s⟩ := neutral_nnwr_laplace_scales ha hab hμ hτ
    he₁ he₁_trace he₂ he₂_trace hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  exact ⟨abs_one_sub_four_mul_pos hθ_quarter, hlt,
    fun k t ht ↦ by rw [hg k t ht, abs_mul, abs_pow],
    tendsto_zero_of_pow_mul hlt hg,
    tendsto_zero_of_succ_pow_mul_on hlt he₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt he₂_s,
    tendsto_zero_of_succ_pow_mul_on hlt hφ₁_s,
    tendsto_zero_of_succ_pow_mul_on hlt hφ₂_s⟩

/-- Equal-subdomain (`a = b`) neutral NNWR two-iteration convergence on `(0, ∞)` deduced from
`neutral_nnwr_laplace_proof` at `θ = 1 / 4`. -/
theorem neutral_nnwr_laplace_two_iter_convergence {a b μ c r d τ s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ}
    (ha : 0 < a) (hab : a = b) (hμ : 0 < μ) (hτ : 0 ≤ τ) (hθ : θ = 1 / 4)
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) 0 t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) 0 t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralLeft a μ c r d τ s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₁ (k + 1)) (Icc (-a) 0) 0 t =
      boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleNeutralRight b μ c r d τ s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0, boundarySpatialDeriv (φ₂ (k + 1)) (Icc 0 b) 0 t =
      -(boundarySpatialDeriv (e₁ (k + 1)) (Icc (-a) 0) 0 t -
        boundarySpatialDeriv (e₂ (k + 1)) (Icc 0 b) 0 t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) 0) (φ₂ (k + 1) 0) t) :
    (∀ k ≥ 1, ∀ t > 0, g k t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, e₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, e₂ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc (-a) 0, ∀ t > 0, φ₁ k x t = 0) ∧
      (∀ k ≥ 2, ∀ x ∈ Icc 0 b, ∀ t > 0, φ₂ k x t = 0) := by
  obtain ⟨hg, he₁_s, he₂_s, hφ₁_s, hφ₂_s⟩ := neutral_nnwr_laplace_scales ha hab hμ hτ
    he₁ he₁_trace he₂ he₂_trace hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd
  have hρ : 1 - 4 * θ = 0 := by rw [hθ, one_sub_four_mul_quarter]
  exact ⟨fun k hk t ht ↦ by rw [hg k t ht, hρ, zero_pow (by omega), zero_mul],
    succ_eq_zero_of_pow_mul hρ he₁_s, succ_eq_zero_of_pow_mul hρ he₂_s,
    succ_eq_zero_of_pow_mul hρ hφ₁_s, succ_eq_zero_of_pow_mul hρ hφ₂_s⟩

end Papers.arxiv_2408_11171
