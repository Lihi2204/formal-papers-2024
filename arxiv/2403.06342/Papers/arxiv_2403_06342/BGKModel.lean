module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun,
   Eunbyung Park, Youngjoon Hong, "Separable Physics-Informed Neural Networks for Solving the
   BGK Model of the Boltzmann Equation", arXiv:2403.06342, https://arxiv.org/abs/2403.06342,
   DOI: https://doi.org/10.1137/24m1668809. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.NonlinearKineticDecoupling.PenroseStability
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# BGK Model, Macroscopic Moments, and PINN Loss Functionals

Formalization of Sections 2.1, 2.2, 3.1.1, and 3.2.1 of `main.tex`
(`arXiv:2403.06342`, standard Lean axioms): weight and moments (`bgkWeight`, `velocityMoment`,
`macroscopicDensity`, `macroscopicVelocity`, `macroscopicTemperature`, time-space wrappers),
`MeasureTheory.globalMaxwellian` general-$d$ and 3D moment recovery (`bgkMaxwellianOf`), BGK
operator/solution/splitting (`bgkOperator`, `IsBGKSolution`, `IsBGKBoundarySatisfied`,
`maxwellianSplitEval`), and PINN $L^p$ losses (`pinnLpComponentLoss`, `pinnTotalLpLoss`).
-/

public section

namespace Papers.arxiv_2403_06342
open MeasureTheory Real

/-! ### Part 1: BGK Weight and Velocity Moments -/

section Moments
/-- Polynomial velocity weight $\phi(v) = 1 + \lVert v \rVert^2$ on $\mathbb{R}^3$. -/
noncomputable def bgkWeight (v : EuclideanSpace ℝ (Fin 3)) : ℝ := 1 + ‖v‖ ^ 2
lemma bgkWeight_def : bgkWeight = fun v : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖v‖ ^ 2 := by rfl
@[simp, grind =] lemma bgkWeight_apply (v : EuclideanSpace ℝ (Fin 3)) :
    bgkWeight v = 1 + ‖v‖ ^ 2 := by rfl
lemma bgkWeight_pos (v : EuclideanSpace ℝ (Fin 3)) : 0 < bgkWeight v := by
  rw [bgkWeight_apply]; positivity
lemma one_le_bgkWeight (v : EuclideanSpace ℝ (Fin 3)) : 1 ≤ bgkWeight v := by
  rw [bgkWeight_apply]; linarith [sq_nonneg ‖v‖]
lemma continuous_bgkWeight : Continuous bgkWeight := by rw [bgkWeight_def]; fun_prop
lemma measurable_bgkWeight : Measurable bgkWeight := continuous_bgkWeight.measurable

/-- Velocity moment $m_{ijk}(g) = \int_{\mathbb{R}^3} g(v) v_x^i v_y^j v_z^k \, dv$. -/
noncomputable def velocityMoment (i j k : ℕ) (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, g v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k
lemma velocityMoment_def (i j k : ℕ) : velocityMoment i j k = fun g :
    EuclideanSpace ℝ (Fin 3) → ℝ ↦ ∫ v, g v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k := by rfl
@[simp, grind =] lemma velocityMoment_apply (i j k : ℕ) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    velocityMoment i j k g = ∫ v, g v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k := by rfl
lemma velocityMoment_zero (i j k : ℕ) : velocityMoment i j k 0 = 0 := by
  simp [velocityMoment_apply]
lemma velocityMoment_add (i j k : ℕ) {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : Integrable (fun v ↦ g₁ v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k) volume)
    (h₂ : Integrable (fun v ↦ g₂ v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k) volume) :
    velocityMoment i j k (g₁ + g₂) = velocityMoment i j k g₁ + velocityMoment i j k g₂ := by
  rw [velocityMoment_apply, velocityMoment_apply, velocityMoment_apply, ← integral_add h₁ h₂]
  exact integral_congr_ae (.of_forall fun v ↦ by dsimp only [Pi.add_apply]; ring)
lemma velocityMoment_smul (i j k : ℕ) (c : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    velocityMoment i j k (c • g) = c * velocityMoment i j k g := by
  rw [velocityMoment_apply, velocityMoment_apply, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun v ↦ by dsimp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Macroscopic mass density $\rho(g) = \int_{\mathbb{R}^3} g(v) \, dv$. -/
noncomputable def macroscopicDensity (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ v, g v
lemma macroscopicDensity_def :
    macroscopicDensity = fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦ ∫ v, g v := by rfl
@[simp, grind =] lemma macroscopicDensity_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    macroscopicDensity g = ∫ v, g v := by rfl
lemma velocityMoment_zero_zero_zero (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    velocityMoment 0 0 0 g = macroscopicDensity g := by
  simp [velocityMoment_apply, macroscopicDensity_apply]

/-- Macroscopic bulk velocity $\mathbf{u}(g) = \rho(g)^{-1} \int_{\mathbb{R}^3} g(v) v \, dv$
(totalized to $0$ when `macroscopicDensity g = 0`). -/
noncomputable def macroscopicVelocity (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) := (macroscopicDensity g)⁻¹ • ∫ v, g v • v
lemma macroscopicVelocity_def : macroscopicVelocity =
    fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦ (macroscopicDensity g)⁻¹ • ∫ v, g v • v := by rfl
@[simp, grind =] lemma macroscopicVelocity_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    macroscopicVelocity g = (∫ v, g v)⁻¹ • ∫ v, g v • v := by rfl
lemma macroscopicVelocity_coord {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable (fun v ↦ g v • v) volume) (i : Fin 3) :
    macroscopicVelocity g i = (macroscopicDensity g)⁻¹ * ∫ v, g v * v i := by
  rw [macroscopicVelocity_apply, PiLp.smul_apply, smul_eq_mul, macroscopicDensity_apply]
  have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).integral_comp_comm hg
  simpa [PiLp.proj_apply, smul_eq_mul] using congr_arg ((∫ v, g v)⁻¹ * ·) hproj.symm
lemma macroscopicDensity_mul_macroscopicVelocity_coord {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : Integrable (fun v ↦ g v • v) volume) (hρ : macroscopicDensity g ≠ 0) (i : Fin 3) :
    macroscopicDensity g * macroscopicVelocity g i = ∫ v, g v * v i := by
  rw [macroscopicVelocity_coord hg i, mul_inv_cancel_left₀ hρ]

/-- Macroscopic temperature
$T(g) = \frac{1}{3}(\rho(g)^{-1} \int \lVert v \rVert^2 g(v)\,dv - \lVert \mathbf{u}(g) \rVert^2)$
(totalized to $0$ when `macroscopicDensity g = 0`). -/
noncomputable def macroscopicTemperature (g : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ((macroscopicDensity g)⁻¹ * (∫ v, ‖v‖ ^ 2 * g v) - ‖macroscopicVelocity g‖ ^ 2)
lemma macroscopicTemperature_def :
    macroscopicTemperature = fun g : EuclideanSpace ℝ (Fin 3) → ℝ ↦ (1 / 3 : ℝ) *
      ((macroscopicDensity g)⁻¹ * (∫ v, ‖v‖ ^ 2 * g v) - ‖macroscopicVelocity g‖ ^ 2) := by rfl
@[simp, grind =] lemma macroscopicTemperature_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    macroscopicTemperature g = (1 / 3 : ℝ) * ((∫ v, g v)⁻¹ * (∫ v, ‖v‖ ^ 2 * g v) -
      ‖(∫ v, g v)⁻¹ • ∫ v, g v • v‖ ^ 2) := by rfl
lemma integral_norm_sq_mul_eq_velocityMoments {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h0 : Integrable (fun v ↦ g v * (v 0) ^ 2) volume)
    (h1 : Integrable (fun v ↦ g v * (v 1) ^ 2) volume)
    (h2 : Integrable (fun v ↦ g v * (v 2) ^ 2) volume) : (∫ v, ‖v‖ ^ 2 * g v) =
      velocityMoment 2 0 0 g + velocityMoment 0 2 0 g + velocityMoment 0 0 2 g := by
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 2 * g v) =
      fun v ↦ g v * (v 0) ^ 2 + g v * (v 1) ^ 2 + g v * (v 2) ^ 2 := by
    ext v; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring
  have h01 : Integrable (fun v ↦ g v * (v 0) ^ 2 + g v * (v 1) ^ 2) volume := h0.add h1
  rw [heq, integral_add h01 h2, integral_add h0 h1]; simp [velocityMoment_apply]

section TimeSpaceWrappers
variable {d : ℕ}
/-- Time-space $(i, j, k)$-th velocity moment $m_{ijk}(t, x)$. -/
noncomputable def timeSpaceVelocityMoment (i j k : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := velocityMoment i j k (f t x)
lemma timeSpaceVelocityMoment_def (i j k : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    timeSpaceVelocityMoment i j k f = fun t x ↦ velocityMoment i j k (f t x) := by rfl
@[simp, grind =] lemma timeSpaceVelocityMoment_apply (i j k : ℕ)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : timeSpaceVelocityMoment i j k f t x =
      ∫ v, f t x v * (v 0) ^ i * (v 1) ^ j * (v 2) ^ k := by rfl
section DensityVelTemp
variable (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
/-- Time-space macroscopic density $\rho(t, x)$. -/
noncomputable def densityAt (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  macroscopicDensity (f t x)
lemma densityAt_def : densityAt f = fun t x ↦ macroscopicDensity (f t x) := by rfl
@[simp, grind =] lemma densityAt_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    densityAt f t x = ∫ v, f t x v := by rfl
/-- Time-space macroscopic velocity $\mathbf{u}(t, x)$. -/
noncomputable def velocityAt (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 3) :=
  macroscopicVelocity (f t x)
lemma velocityAt_def : velocityAt f = fun t x ↦ macroscopicVelocity (f t x) := by rfl
@[simp, grind =] lemma velocityAt_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    velocityAt f t x = (∫ v, f t x v)⁻¹ • ∫ v, f t x v • v := by rfl
/-- Time-space macroscopic temperature $T(t, x)$. -/
noncomputable def temperatureAt (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  macroscopicTemperature (f t x)
lemma temperatureAt_def : temperatureAt f = fun t x ↦ macroscopicTemperature (f t x) := by rfl
@[simp, grind =] lemma temperatureAt_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    temperatureAt f t x = (1 / 3 : ℝ) * ((∫ v, f t x v)⁻¹ * (∫ v, ‖v‖ ^ 2 * f t x v) -
      ‖(∫ v, f t x v)⁻¹ • ∫ v, f t x v • v‖ ^ 2) := by rfl
end DensityVelTemp
end TimeSpaceWrappers
end Moments

/-! ### Part 2: Maxwellian Distribution and Exact Equilibrium Moments -/

section MaxwellianMoments
/-- Local thermodynamic equilibrium Maxwellian $M[f](t, x, v)$ associated to $f$. -/
noncomputable def bgkMaxwellianOf {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  globalMaxwellian (densityAt f t x) (velocityAt f t x) (temperatureAt f t x) v
lemma bgkMaxwellianOf_def {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : bgkMaxwellianOf f =
      fun t x v ↦ globalMaxwellian (densityAt f t x) (velocityAt f t x) (temperatureAt f t x) v :=
  by rfl
@[grind =] lemma bgkMaxwellianOf_apply {d : ℕ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    bgkMaxwellianOf f t x v =
      globalMaxwellian (densityAt f t x) (velocityAt f t x) (temperatureAt f t x) v := by rfl

private lemma integrable_smul_standardMaxwellian (d : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d w • w) volume := by
  refine (integrable_rpow_norm_standardMaxwellian d 1).mono'
    ((contDiff_standardMaxwellian d).continuous.smul continuous_id).aestronglyMeasurable
    (.of_forall fun w ↦ ?_)
  have hn : 0 ≤ standardMaxwellian d w := (globalMaxwellian_pos one_pos one_pos 0 w).le
  rw [norm_smul, Real.norm_of_nonneg hn, Real.rpow_one]; nlinarith [sq_nonneg (‖w‖ - 1 / 2)]
private lemma integrable_norm_sq_standardMaxwellian (d : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2 * standardMaxwellian d w) volume := by
  refine (integrable_rpow_norm_standardMaxwellian d 1).mono' ((continuous_norm.pow 2).mul
    (contDiff_standardMaxwellian d).continuous).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have hn : 0 ≤ standardMaxwellian d w := (globalMaxwellian_pos one_pos one_pos 0 w).le
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hn), Real.rpow_one]; nlinarith
private lemma integrable_inner_standardMaxwellian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun w ↦ inner ℝ u w * standardMaxwellian d w) volume := by
  refine ((integrable_rpow_norm_standardMaxwellian d 1).const_mul ‖u‖).mono'
    ((continuous_const.inner continuous_id).mul
      (contDiff_standardMaxwellian d).continuous).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have hn : 0 ≤ standardMaxwellian d w := (globalMaxwellian_pos one_pos one_pos 0 w).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, Real.rpow_one]
  have hin : |inner ℝ u w| ≤ ‖u‖ * (1 + ‖w‖ ^ 2) := (abs_real_inner_le_norm u w).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖w‖ - 1 / 2)]) (norm_nonneg u))
  nlinarith
private lemma integral_inner_standardMaxwellian {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (∫ w, inner ℝ u w * standardMaxwellian d w) = 0 := by
  have hneg := integral_neg_eq_self (fun w ↦ inner ℝ u w * standardMaxwellian d w) volume
  have heq : (fun w ↦ inner ℝ u (-w) * standardMaxwellian d (-w)) =
      fun w ↦ -(inner ℝ u w * standardMaxwellian d w) := funext fun w ↦ by
    simp [inner_neg_right, standardMaxwellian_apply, globalMaxwellian_apply]
  rw [heq, integral_neg] at hneg; linarith
private lemma integrable_iff_comp_add_sqrt_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 < T) :
    Integrable F volume ↔ Integrable (fun w ↦ F (u + Real.sqrt T • w)) volume := by
  rw [integrable_comp_smul_iff volume (fun y ↦ F (u + y)) (ne_of_gt (Real.sqrt_pos.mpr hT))]
  refine ⟨fun h ↦ h.comp_add_left u, fun h ↦ ?_⟩
  rw [show F = fun v ↦ F (u + (-u + v)) from funext fun v ↦ by simp]; exact h.comp_add_left (-u)
private lemma integral_eq_sqrt_pow_mul_integral {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 < T) :
    (∫ v, F v) = Real.sqrt T ^ d • ∫ w, F (u + Real.sqrt T • w) := by
  have hs_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hshift := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin d) ↦ F (u + y)) (Real.sqrt T) (hR := hs_pos.le)
  rw [finrank_euclideanSpace_fin] at hshift
  rw [hshift, smul_smul, mul_inv_cancel₀ (pow_ne_zero d (ne_of_gt hs_pos)), one_smul]
  exact (integral_add_left_eq_self F (μ := volume) u).symm

section GenDim
variable {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
private lemma globalMaxwellian_add_sqrt_smul {T : ℝ} (hT : 0 < T)
    (w : EuclideanSpace ℝ (Fin d)) : globalMaxwellian ρ u T (u + Real.sqrt T • w) =
      ρ * (Real.sqrt T ^ d)⁻¹ * standardMaxwellian d w := by
  have hexp : -‖(u + Real.sqrt T • w) - u‖ ^ 2 / (2 * T) = -‖w‖ ^ 2 / 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg T), mul_pow,
      Real.sq_sqrt hT.le]; field_simp [hT.ne']
  have hpow : (2 * Real.pi * T) ^ (-(d : ℝ) / 2) =
      (Real.sqrt T ^ d)⁻¹ * (2 * Real.pi) ^ (-(d : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hT.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hT.le, ← Real.rpow_neg hT.le,
      show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring, neg_div]; ring
  rw [globalMaxwellian_apply, standardMaxwellian_apply, globalMaxwellian_apply, sub_zero, hexp,
    hpow]; simp only [mul_one, one_mul]; ring
private lemma maxwellian_shift_smul_eq {T : ℝ} (hT : 0 < T) :
    (fun w ↦ globalMaxwellian ρ u T (u + Real.sqrt T • w) • (u + Real.sqrt T • w)) =
      fun w ↦ (ρ * (Real.sqrt T ^ d)⁻¹) •
        (standardMaxwellian d w • u + Real.sqrt T • (standardMaxwellian d w • w)) := by
  ext w i; rw [globalMaxwellian_add_sqrt_smul ρ u hT]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
private lemma maxwellian_shift_norm_sq_eq {T : ℝ} (hT : 0 < T) :
    (fun w ↦ ‖u + Real.sqrt T • w‖ ^ 2 * globalMaxwellian ρ u T (u + Real.sqrt T • w)) =
      fun w ↦ (ρ * (Real.sqrt T ^ d)⁻¹) * (‖u‖ ^ 2 * standardMaxwellian d w +
        (2 * Real.sqrt T) * (inner ℝ u w * standardMaxwellian d w) +
        T * (‖w‖ ^ 2 * standardMaxwellian d w)) := by
  ext w; rw [globalMaxwellian_add_sqrt_smul ρ u hT, norm_add_sq_real, inner_smul_right, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg T), mul_pow, Real.sq_sqrt hT.le]; ring

/-- Integrability of `globalMaxwellian ρ u T` in any dimension $d$ for $T > 0$. -/
theorem integrable_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    Integrable (globalMaxwellian ρ u T) volume := by
  rw [integrable_iff_comp_add_sqrt_smul (globalMaxwellian ρ u T) u hT]
  simp_rw [globalMaxwellian_add_sqrt_smul ρ u hT]
  exact (integrable_standardMaxwellian d).const_mul _

/-- Integrability of $v \mapsto M_{\rho, u, T}(v) \cdot v$ in any dimension $d$ for $T > 0$. -/
theorem integrable_smul_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ globalMaxwellian ρ u T v • v) volume := by
  rw [integrable_iff_comp_add_sqrt_smul (fun v ↦ globalMaxwellian ρ u T v • v) u hT,
    maxwellian_shift_smul_eq ρ u hT]
  have h2 : Integrable (fun w ↦ Real.sqrt T • (standardMaxwellian d w • w)) volume :=
    (integrable_smul_standardMaxwellian d).smul (Real.sqrt T)
  have h12 : Integrable (fun w ↦
      standardMaxwellian d w • u + Real.sqrt T • (standardMaxwellian d w • w)) volume :=
    ((integrable_standardMaxwellian d).smul_const u).add h2
  exact h12.smul (ρ * (Real.sqrt T ^ d)⁻¹)

/-- Integrability of $v \mapsto \lVert v \rVert^2 M_{\rho, u, T}(v)$ for $T > 0$. -/
theorem integrable_norm_sq_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * globalMaxwellian ρ u T v) volume := by
  rw [integrable_iff_comp_add_sqrt_smul (fun v ↦ ‖v‖ ^ 2 * globalMaxwellian ρ u T v) u hT,
    maxwellian_shift_norm_sq_eq ρ u hT]
  have h12 : Integrable (fun w ↦ ‖u‖ ^ 2 * standardMaxwellian d w +
      2 * Real.sqrt T * (inner ℝ u w * standardMaxwellian d w)) volume :=
    ((integrable_standardMaxwellian d).const_mul _).add
      ((integrable_inner_standardMaxwellian u).const_mul _)
  exact (h12.add ((integrable_norm_sq_standardMaxwellian d).const_mul T)).const_mul _

/-- Zeroth moment $\int_{\mathbb{R}^d} M_{\rho, u, T}(v) \, dv = \rho$ for $T > 0$. -/
theorem integral_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    (∫ v, globalMaxwellian ρ u T v) = ρ := by
  rw [integral_eq_sqrt_pow_mul_integral (globalMaxwellian ρ u T) u hT]
  simp_rw [globalMaxwellian_add_sqrt_smul ρ u hT, integral_const_mul, integral_standardMaxwellian]
  rw [smul_eq_mul, mul_one]; field_simp [pow_ne_zero d (ne_of_gt (Real.sqrt_pos.mpr hT))]

/-- First moment $\int_{\mathbb{R}^d} M_{\rho, u, T}(v) v \, dv = \rho u$ for $T > 0$. -/
theorem integral_smul_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    (∫ v, globalMaxwellian ρ u T v • v) = ρ • u := by
  rw [integral_eq_sqrt_pow_mul_integral (fun v ↦ globalMaxwellian ρ u T v • v) u hT,
    maxwellian_shift_smul_eq ρ u hT]
  have h1 : Integrable (fun w ↦ standardMaxwellian d w • u) volume :=
    (integrable_standardMaxwellian d).smul_const u
  have h2 : Integrable (fun w ↦ Real.sqrt T • (standardMaxwellian d w • w)) volume :=
    (integrable_smul_standardMaxwellian d).smul (Real.sqrt T)
  rw [integral_smul, integral_add h1 h2, integral_smul_const, integral_standardMaxwellian,
    one_smul, integral_smul, integral_smul_standardMaxwellian, smul_zero, add_zero, smul_smul]
  congr 1; field_simp [pow_ne_zero d (ne_of_gt (Real.sqrt_pos.mpr hT))]

/-- Second moment $\int_{\mathbb{R}^d} \lVert v \rVert^2 M_{\rho, u, T}(v) \, dv =
\rho (d T + \lVert u \rVert^2)$ for $T > 0$. -/
theorem integral_norm_sq_globalMaxwellian {T : ℝ} (hT : 0 < T) :
    (∫ v, ‖v‖ ^ 2 * globalMaxwellian ρ u T v) = ρ * ((d : ℝ) * T + ‖u‖ ^ 2) := by
  rw [integral_eq_sqrt_pow_mul_integral (fun v ↦ ‖v‖ ^ 2 * globalMaxwellian ρ u T v) u hT,
    maxwellian_shift_norm_sq_eq ρ u hT]
  have h1 := (integrable_standardMaxwellian d).const_mul (‖u‖ ^ 2)
  have h2 := (integrable_inner_standardMaxwellian u).const_mul (2 * Real.sqrt T)
  have h3 := (integrable_norm_sq_standardMaxwellian d).const_mul T
  have h12 : Integrable (fun w ↦ ‖u‖ ^ 2 * standardMaxwellian d w +
      2 * Real.sqrt T * (inner ℝ u w * standardMaxwellian d w)) volume := h1.add h2
  rw [integral_const_mul, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_standardMaxwellian,
    integral_inner_standardMaxwellian, integral_norm_sq_standardMaxwellian, smul_eq_mul]
  field_simp [pow_ne_zero d (ne_of_gt (Real.sqrt_pos.mpr hT))]; ring
end GenDim

/-- Integrability of `(1 + ‖v‖ ^ 2) * M_{\rho, u, T}(v)` on $\mathbb{R}^3$ for $T > 0$. -/
theorem integrable_bgkWeight_mul_globalMaxwellian (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    Integrable (fun v ↦ bgkWeight v * globalMaxwellian ρ u T v) volume := by
  rw [show (fun v ↦ bgkWeight v * globalMaxwellian ρ u T v) =
    fun v ↦ globalMaxwellian ρ u T v + ‖v‖ ^ 2 * globalMaxwellian ρ u T v from
      funext fun v ↦ by rw [bgkWeight_apply]; ring]
  exact (integrable_globalMaxwellian ρ u hT).add (integrable_norm_sq_globalMaxwellian ρ u hT)
/-- Second moment $\int_{\mathbb{R}^3} \lVert v \rVert^2 M_{\rho, u, T}(v) \, dv =
\rho (3 T + \lVert u \rVert^2)$ on $\mathbb{R}^3$ for $T > 0$. -/
theorem integral_norm_sq_globalMaxwellian_three (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) :
    (∫ v, ‖v‖ ^ 2 * globalMaxwellian ρ u T v) = ρ * (3 * T + ‖u‖ ^ 2) := by
  simpa using integral_norm_sq_globalMaxwellian (d := 3) ρ u hT
/-- Macroscopic density recovery $\rho(M_{\rho, u, T}) = \rho$ for $T > 0$. -/
theorem macroscopicDensity_globalMaxwellian (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {T : ℝ} (hT : 0 < T) : macroscopicDensity (globalMaxwellian ρ u T) = ρ := by
  rw [macroscopicDensity_apply, integral_globalMaxwellian ρ u hT]
/-- Macroscopic velocity recovery $\mathbf{u}(M_{\rho, u, T}) = u$ for $\rho \ne 0$
and $T > 0$. -/
theorem macroscopicVelocity_globalMaxwellian {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    macroscopicVelocity (globalMaxwellian ρ u T) = u := by
  rw [macroscopicVelocity_apply, integral_globalMaxwellian ρ u hT,
    integral_smul_globalMaxwellian ρ u hT, smul_smul, inv_mul_cancel₀ hρ, one_smul]
/-- Macroscopic temperature recovery $T(M_{\rho, u, T}) = T$ for $\rho \ne 0$ and $T > 0$. -/
theorem macroscopicTemperature_globalMaxwellian {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 < T) :
    macroscopicTemperature (globalMaxwellian ρ u T) = T := by
  rw [macroscopicTemperature_apply, integral_globalMaxwellian ρ u hT,
    integral_norm_sq_globalMaxwellian_three ρ u hT, integral_smul_globalMaxwellian ρ u hT,
    smul_smul, inv_mul_cancel₀ hρ, one_smul]
  field_simp [hρ]; ring
end MaxwellianMoments

/-! ### Part 3: BGK PDE Operator and Maxwellian Splitting -/

section BGKOperatorAndSplitting
variable {d : ℕ}

section BGKDef
variable (hd : d ≤ 3) (Kn : ℝ)
/-- BGK integro-differential operator
$\mathcal{L}_{\mathrm{BGK}}[f](t, x, v) = \partial_t f + v \cdot \nabla_x f -
\mathrm{Kn}^{-1}(M[f] - f)$ for $d \le 3$. -/
noncomputable def bgkOperator (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun τ ↦ f τ x v) t + (∑ i : Fin d, v ⟨i.1, lt_of_lt_of_le i.isLt hd⟩ *
    fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single i 1)) -
    Kn⁻¹ * (bgkMaxwellianOf f t x v - f t x v)
lemma bgkOperator_def (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    bgkOperator hd Kn f = fun t x v ↦ deriv (fun τ ↦ f τ x v) t +
      (∑ i : Fin d, v ⟨i.1, lt_of_lt_of_le i.isLt hd⟩ *
        fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single i 1)) -
      Kn⁻¹ * (bgkMaxwellianOf f t x v - f t x v) := by rfl
@[grind =] lemma bgkOperator_apply (f : ℝ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin 3)) : bgkOperator hd Kn f t x v = deriv (fun τ ↦ f τ x v) t +
      (∑ i : Fin d, v ⟨i.1, lt_of_lt_of_le i.isLt hd⟩ *
        fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single i 1)) -
      Kn⁻¹ * (bgkMaxwellianOf f t x v - f t x v) := by rfl
lemma bgkOperator_eq_zero_iff (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    bgkOperator hd Kn f t x v = 0 ↔ deriv (fun τ ↦ f τ x v) t +
      (∑ i : Fin d, v ⟨i.1, lt_of_lt_of_le i.isLt hd⟩ *
        fderiv ℝ (fun y ↦ f t y v) x (EuclideanSpace.single i 1)) =
      Kn⁻¹ * (bgkMaxwellianOf f t x v - f t x v) := by rw [bgkOperator_apply, sub_eq_zero]

/-- Classical BGK solution predicate on $(0, \infty) \times \Omega \times \mathbb{R}^3$. -/
def IsBGKSolution (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  0 < Kn ∧ (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, 0 ≤ f t x v) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (f t x) volume) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (fun v ↦ f t x v • v) volume) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v) volume) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, 0 < densityAt f t x) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, 0 < temperatureAt f t x) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, DifferentiableAt ℝ (fun τ ↦ f τ x v) t) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
    (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, bgkOperator hd Kn f t x v = 0)
@[grind =] lemma isBGKSolution_iff (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBGKSolution hd Kn Ω f ↔ 0 < Kn ∧ (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, 0 ≤ f t x v) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (f t x) volume) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (fun v ↦ f t x v • v) volume) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, Integrable (fun v ↦ ‖v‖ ^ 2 * f t x v) volume) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, 0 < densityAt f t x) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, 0 < temperatureAt f t x) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, DifferentiableAt ℝ (fun τ ↦ f τ x v) t) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
      (∀ t, 0 < t → ∀ x ∈ Ω, ∀ v, bgkOperator hd Kn f t x v = 0) := by rfl
lemma IsBGKSolution.bgkOperator_eq_zero {hd : d ≤ 3} {Kn : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsBGKSolution hd Kn Ω f) {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Ω) (v : EuclideanSpace ℝ (Fin 3)) : bgkOperator hd Kn f t x v = 0 :=
  (isBGKSolution_iff hd Kn Ω f).mp hf |>.2.2.2.2.2.2.2.2.2 t ht x hx v
end BGKDef

/-- Boundary condition satisfaction $\mathcal{B}[f](t, x, v) = 0$ on
$(0, \infty) \times \partial \Omega \times \mathbb{R}^3$. -/
def IsBGKBoundarySatisfied
    (B : (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x ∈ frontier Ω, ∀ v : EuclideanSpace ℝ (Fin 3), B f t x v = 0
@[simp, grind =] lemma isBGKBoundarySatisfied_iff
    (B : (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) →
      ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsBGKBoundarySatisfied B Ω f ↔
      ∀ t, 0 < t → ∀ x ∈ frontier Ω, ∀ v : EuclideanSpace ℝ (Fin 3), B f t x v = 0 := by rfl

/-- Non-vacuity: a constant Maxwellian ($\rho \ne 0, T > 0, \mathrm{Kn} \in \mathbb{R}$)
solves BGK. -/
theorem bgkOperator_const_globalMaxwellian (hd : d ≤ 3) {Kn ρ T : ℝ}
    (hρ : ρ ≠ 0) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin 3)) :
    bgkOperator hd Kn (fun _ _ w ↦ globalMaxwellian ρ u T w) t x v = 0 := by
  rw [bgkOperator_apply, show bgkMaxwellianOf (fun _ _ w ↦ globalMaxwellian ρ u T w) t x v =
    globalMaxwellian ρ u T v by
      rw [bgkMaxwellianOf_apply, densityAt_def, velocityAt_def, temperatureAt_def,
        macroscopicDensity_globalMaxwellian ρ u hT,
        macroscopicVelocity_globalMaxwellian hρ u hT,
        macroscopicTemperature_globalMaxwellian hρ u hT]]; simp

/-- Non-vacuity: any constant Maxwellian ($\rho, T, \mathrm{Kn} > 0$) satisfies
`IsBGKSolution` on any $\Omega \subseteq \mathbb{R}^d$. -/
theorem isBGKSolution_const_globalMaxwellian (hd : d ≤ 3) {Kn ρ T : ℝ}
    (hKn : 0 < Kn) (hρ : 0 < ρ) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin 3))
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsBGKSolution hd Kn Ω (fun _ _ w ↦ globalMaxwellian ρ u T w) := by
  rw [isBGKSolution_iff]
  refine ⟨hKn, fun _ _ _ _ v ↦ (globalMaxwellian_pos hρ hT u v).le,
    fun _ _ _ _ ↦ integrable_globalMaxwellian ρ u hT,
    fun _ _ _ _ ↦ integrable_smul_globalMaxwellian ρ u hT,
    fun _ _ _ _ ↦ integrable_norm_sq_globalMaxwellian ρ u hT,
    fun _ _ _ _ ↦ by rw [densityAt_def, macroscopicDensity_globalMaxwellian ρ u hT]; exact hρ,
    fun _ _ _ _ ↦ by
      rw [temperatureAt_def, macroscopicTemperature_globalMaxwellian hρ.ne' u hT]; exact hT,
    fun _ _ _ _ _ ↦ differentiableAt_const _, fun _ _ _ _ _ ↦ differentiableAt_const _,
    fun t _ x _ v ↦ bgkOperator_const_globalMaxwellian hd hρ.ne' hT u t x v⟩

section Splitting
variable (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
  (T : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
  (fNeq : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
/-- Maxwellian splitting (`eq:maxwellian_splitting`):
$f(t, x, v) = M[\rho(t, x), \mathbf{u}(t, x), T(t, x)](v) + \alpha f^{\mathrm{neq}}(t, x, v)$. -/
noncomputable def maxwellianSplitEval (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  globalMaxwellian (ρ t x) (u t x) (T t x) v + α * fNeq t x v
lemma maxwellianSplitEval_def : maxwellianSplitEval ρ u T α fNeq =
    fun t x v ↦ globalMaxwellian (ρ t x) (u t x) (T t x) v + α * fNeq t x v := by rfl
@[grind =] lemma maxwellianSplitEval_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin 3)) : maxwellianSplitEval ρ u T α fNeq t x v =
      globalMaxwellian (ρ t x) (u t x) (T t x) v + α * fNeq t x v := by rfl
/-- Exact zeroth moment splitting identity for `maxwellianSplitEval`. -/
theorem macroscopicDensity_maxwellianSplit (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT : 0 < T t x) (hNeq : Integrable (fNeq t x) volume) :
    macroscopicDensity (maxwellianSplitEval ρ u T α fNeq t x) =
      ρ t x + α * macroscopicDensity (fNeq t x) := by
  rw [macroscopicDensity_apply, macroscopicDensity_apply]; simp_rw [maxwellianSplitEval_apply]
  rw [integral_add (integrable_globalMaxwellian (ρ t x) (u t x) hT) (hNeq.const_mul α),
    integral_globalMaxwellian (ρ t x) (u t x) hT, integral_const_mul]
/-- Exact first moment splitting identity for `maxwellianSplitEval`. -/
theorem integral_smul_maxwellianSplit (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT : 0 < T t x) (hNeq : Integrable (fun v ↦ fNeq t x v • v) volume) :
    (∫ v, maxwellianSplitEval ρ u T α fNeq t x v • v) =
      ρ t x • u t x + α • ∫ v, fNeq t x v • v := by
  have heq : (fun v ↦ maxwellianSplitEval ρ u T α fNeq t x v • v) =
      fun v ↦ globalMaxwellian (ρ t x) (u t x) (T t x) v • v + α • (fNeq t x v • v) := by
    ext v i; rw [maxwellianSplitEval_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hNeq' : Integrable (fun v ↦ α • (fNeq t x v • v)) volume := hNeq.smul α
  rw [heq, integral_add (integrable_smul_globalMaxwellian (ρ t x) (u t x) hT) hNeq',
    integral_smul_globalMaxwellian (ρ t x) (u t x) hT, integral_smul]
/-- Exact second moment splitting identity for `maxwellianSplitEval`. -/
theorem integral_norm_sq_maxwellianSplit (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hT : 0 < T t x) (hNeq : Integrable (fun v ↦ ‖v‖ ^ 2 * fNeq t x v) volume) :
    (∫ v, ‖v‖ ^ 2 * maxwellianSplitEval ρ u T α fNeq t x v) =
      ρ t x * (3 * T t x + ‖u t x‖ ^ 2) + α * ∫ v, ‖v‖ ^ 2 * fNeq t x v := by
  have heq : (fun v ↦ ‖v‖ ^ 2 * maxwellianSplitEval ρ u T α fNeq t x v) =
      fun v ↦ ‖v‖ ^ 2 * globalMaxwellian (ρ t x) (u t x) (T t x) v +
        α * (‖v‖ ^ 2 * fNeq t x v) := by ext v; rw [maxwellianSplitEval_apply]; ring
  rw [heq, integral_add (integrable_norm_sq_globalMaxwellian (ρ t x) (u t x) hT)
      (hNeq.const_mul α),
    integral_norm_sq_globalMaxwellian_three (ρ t x) (u t x) hT, integral_const_mul]
end Splitting
end BGKOperatorAndSplitting

/-! ### Part 4: PINN Continuous $L^p$ Loss Functionals -/

section PINNContinuousLpLoss
section ComponentLoss
variable {Z U W : Type*} [MeasurableSpace Z] [SeminormedAddCommGroup W] (μ : Measure Z)
/-- General continuous $L^p$ loss component $\int_Z \lVert \mathrm{op}(u)(z) \rVert^p \, d\mu(z)$
corresponding to `eq:Lp`. -/
noncomputable def pinnLpComponentLoss (p : ℝ) (op : U → Z → W) (u : U) : ℝ := ∫ z, ‖op u z‖ ^ p ∂μ
lemma pinnLpComponentLoss_def (p : ℝ) (op : U → Z → W) :
    pinnLpComponentLoss μ p op = fun u ↦ ∫ z, ‖op u z‖ ^ p ∂μ := by rfl
@[simp, grind =] lemma pinnLpComponentLoss_apply (p : ℝ) (op : U → Z → W) (u : U) :
    pinnLpComponentLoss μ p op u = ∫ z, ‖op u z‖ ^ p ∂μ := by rfl
lemma pinnLpComponentLoss_nonneg {p : ℝ} (op : U → Z → W) (u : U) :
    0 ≤ pinnLpComponentLoss μ p op u := by
  rw [pinnLpComponentLoss_apply]; exact integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) p
lemma pinnLpComponentLoss_eq_zero_of_ae_zero {p : ℝ} (hp : 0 < p) (op : U → Z → W) (u : U)
    (hzero : ∀ᵐ z ∂μ, op u z = 0) : pinnLpComponentLoss μ p op u = 0 := by
  rw [pinnLpComponentLoss_apply]
  have hae : (fun z ↦ ‖op u z‖ ^ p) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hzero] with z hz; rw [hz, norm_zero, Real.zero_rpow hp.ne']
  rw [integral_congr_ae hae, integral_zero]
end ComponentLoss

section BGKLpLosses
variable {d : ℕ} (hd : d ≤ 3) (Kn : ℝ)
  (B : (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) →
    ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
  (f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ)
  (μ_r μ_bc : Measure (ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3)))
  (μ_ic : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3)))
  (p lam_r lam_bc lam_ic : ℝ)
/-- Continuous $L^p$ PDE residual loss $\mathcal{L}_r(f)$. -/
noncomputable def pinnResidualLpLoss
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  pinnLpComponentLoss μ_r p (fun g z ↦ bgkOperator hd Kn g z.1 z.2.1 z.2.2) f
lemma pinnResidualLpLoss_def : pinnResidualLpLoss hd Kn μ_r p = fun f ↦
    pinnLpComponentLoss μ_r p (fun g z ↦ bgkOperator hd Kn g z.1 z.2.1 z.2.2) f := by rfl
@[simp, grind =] lemma pinnResidualLpLoss_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    pinnResidualLpLoss hd Kn μ_r p f = ∫ z, ‖bgkOperator hd Kn f z.1 z.2.1 z.2.2‖ ^ p ∂μ_r := by
  rfl
/-- Continuous $L^p$ boundary loss $\mathcal{L}_{\mathrm{bc}}(f)$. -/
noncomputable def pinnBoundaryLpLoss
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  pinnLpComponentLoss μ_bc p (fun g z ↦ B g z.1 z.2.1 z.2.2) f
lemma pinnBoundaryLpLoss_def : pinnBoundaryLpLoss B μ_bc p =
    fun f ↦ pinnLpComponentLoss μ_bc p (fun g z ↦ B g z.1 z.2.1 z.2.2) f := by rfl
@[simp, grind =] lemma pinnBoundaryLpLoss_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    pinnBoundaryLpLoss B μ_bc p f = ∫ z, ‖B f z.1 z.2.1 z.2.2‖ ^ p ∂μ_bc := by rfl
/-- Continuous $L^p$ initial-condition loss $\mathcal{L}_{\mathrm{ic}}(f)$. -/
noncomputable def pinnInitialLpLoss
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  pinnLpComponentLoss μ_ic p (fun g z ↦ g 0 z.1 z.2 - f₀ z.1 z.2) f
lemma pinnInitialLpLoss_def : pinnInitialLpLoss f₀ μ_ic p =
    fun f ↦ pinnLpComponentLoss μ_ic p (fun g z ↦ g 0 z.1 z.2 - f₀ z.1 z.2) f := by rfl
@[simp, grind =] lemma pinnInitialLpLoss_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    pinnInitialLpLoss f₀ μ_ic p f = ∫ z, ‖f 0 z.1 z.2 - f₀ z.1 z.2‖ ^ p ∂μ_ic := by rfl
lemma pinnInitialLpLoss_eq_physicsResidual
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    pinnInitialLpLoss f₀ μ_ic p f = ∫ z, ‖NeuralNetwork.physicsResidual id
      (Function.uncurry f₀) (Function.uncurry (f 0)) z‖ ^ p ∂μ_ic := by
  rw [pinnInitialLpLoss_apply]; rfl
/-- Weighted total PINN continuous $L^p$ loss (`eq:pinn_loss`). -/
noncomputable def pinnTotalLpLoss
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  lam_r * pinnResidualLpLoss hd Kn μ_r p f + lam_bc * pinnBoundaryLpLoss B μ_bc p f +
    lam_ic * pinnInitialLpLoss f₀ μ_ic p f
lemma pinnTotalLpLoss_def : pinnTotalLpLoss hd Kn B f₀ μ_r μ_bc μ_ic p lam_r lam_bc lam_ic =
    fun f ↦ lam_r * pinnResidualLpLoss hd Kn μ_r p f +
      lam_bc * pinnBoundaryLpLoss B μ_bc p f + lam_ic * pinnInitialLpLoss f₀ μ_ic p f := by rfl
@[grind =] lemma pinnTotalLpLoss_apply
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    pinnTotalLpLoss hd Kn B f₀ μ_r μ_bc μ_ic p lam_r lam_bc lam_ic f =
      lam_r * pinnResidualLpLoss hd Kn μ_r p f +
        lam_bc * pinnBoundaryLpLoss B μ_bc p f + lam_ic * pinnInitialLpLoss f₀ μ_ic p f := by rfl

lemma pinnResidualLpLoss_nonneg {p : ℝ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ pinnResidualLpLoss hd Kn μ_r p f := pinnLpComponentLoss_nonneg μ_r _ f
lemma pinnBoundaryLpLoss_nonneg {p : ℝ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ pinnBoundaryLpLoss B μ_bc p f := pinnLpComponentLoss_nonneg μ_bc _ f
lemma pinnInitialLpLoss_nonneg {p : ℝ}
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ pinnInitialLpLoss f₀ μ_ic p f := pinnLpComponentLoss_nonneg μ_ic _ f
/-- Nonnegativity of `pinnTotalLpLoss` for any real exponent $p$ and nonnegative weights. -/
theorem pinnTotalLpLoss_nonneg {p lam_r lam_bc lam_ic : ℝ}
    (hr : 0 ≤ lam_r) (hbc : 0 ≤ lam_bc) (hic : 0 ≤ lam_ic)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    0 ≤ pinnTotalLpLoss hd Kn B f₀ μ_r μ_bc μ_ic p lam_r lam_bc lam_ic f := by
  rw [pinnTotalLpLoss_apply]
  have h1 := pinnResidualLpLoss_nonneg hd Kn μ_r (p := p) f
  have h2 := pinnBoundaryLpLoss_nonneg B μ_bc (p := p) f
  have h3 := pinnInitialLpLoss_nonneg f₀ μ_ic (p := p) f; positivity

section ZeroLoss
variable {hd : d ≤ 3} {Kn : ℝ}
  {B : (ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ) →
    ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ}
  {f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ}
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {p : ℝ}
  {f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3) → ℝ}
/-- Vanishing of `pinnResidualLpLoss` for $p > 0$ and exact BGK solutions. -/
theorem pinnResidualLpLoss_eq_zero_of_isBGKSolution (hp : 0 < p)
    (hsol : IsBGKSolution hd Kn Ω f) (hsupp : ∀ᵐ z ∂μ_r, 0 < z.1 ∧ z.2.1 ∈ Ω) :
    pinnResidualLpLoss hd Kn μ_r p f = 0 :=
  pinnLpComponentLoss_eq_zero_of_ae_zero μ_r hp _ f
    (by filter_upwards [hsupp] with z hz; exact hsol.bgkOperator_eq_zero hz.1 hz.2 z.2.2)
/-- Vanishing of `pinnBoundaryLpLoss` for $p > 0$ under exact boundary satisfaction. -/
theorem pinnBoundaryLpLoss_eq_zero_of_isBGKBoundarySatisfied (hp : 0 < p)
    (hbc : IsBGKBoundarySatisfied B Ω f) (hsupp : ∀ᵐ z ∂μ_bc, 0 < z.1 ∧ z.2.1 ∈ frontier Ω) :
    pinnBoundaryLpLoss B μ_bc p f = 0 :=
  pinnLpComponentLoss_eq_zero_of_ae_zero μ_bc hp _ f
    (by filter_upwards [hsupp] with z hz; exact hbc z.1 hz.1 z.2.1 hz.2 z.2.2)
/-- Vanishing of `pinnInitialLpLoss` for $p > 0$ under exact initial condition matching. -/
theorem pinnInitialLpLoss_eq_zero_of_eq (hp : 0 < p)
    (hic : ∀ x ∈ Ω, ∀ v, f 0 x v = f₀ x v) (hsupp : ∀ᵐ z ∂μ_ic, z.1 ∈ Ω) :
    pinnInitialLpLoss f₀ μ_ic p f = 0 :=
  pinnLpComponentLoss_eq_zero_of_ae_zero μ_ic hp _ f
    (by filter_upwards [hsupp] with z hz; exact sub_eq_zero.mpr (hic z.1 hz z.2))
/-- Vanishing of `pinnTotalLpLoss` for exact BGK solutions ($p > 0$). -/
theorem pinnTotalLpLoss_eq_zero_of_exact (hp : 0 < p) (lam_r lam_bc lam_ic : ℝ)
    (hsol : IsBGKSolution hd Kn Ω f) (hbc : IsBGKBoundarySatisfied B Ω f)
    (hic : ∀ x ∈ Ω, ∀ v, f 0 x v = f₀ x v) (hsupp_r : ∀ᵐ z ∂μ_r, 0 < z.1 ∧ z.2.1 ∈ Ω)
    (hsupp_bc : ∀ᵐ z ∂μ_bc, 0 < z.1 ∧ z.2.1 ∈ frontier Ω) (hsupp_ic : ∀ᵐ z ∂μ_ic, z.1 ∈ Ω) :
    pinnTotalLpLoss hd Kn B f₀ μ_r μ_bc μ_ic p lam_r lam_bc lam_ic f = 0 := by
  rw [pinnTotalLpLoss_apply, pinnResidualLpLoss_eq_zero_of_isBGKSolution μ_r hp hsol hsupp_r,
    pinnBoundaryLpLoss_eq_zero_of_isBGKBoundarySatisfied μ_bc hp hbc hsupp_bc,
    pinnInitialLpLoss_eq_zero_of_eq μ_ic hp hic hsupp_ic]; ring
end ZeroLoss
end BGKLpLosses
end PINNContinuousLpLoss
end Papers.arxiv_2403_06342
