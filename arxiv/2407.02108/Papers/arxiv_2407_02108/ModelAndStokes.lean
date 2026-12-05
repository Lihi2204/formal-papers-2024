module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, "Numerical Simulation of
   Polarized Light and Temperature with a Refractive Interface", arXiv:2407.02108,
   https://arxiv.org/abs/2407.02108. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fundamental Equations, Spherical Refraction, and Stokes Systems

Formalization of Sections 2 and 3 (and Planck derivative bounds from Section 9) of Olivier
Pironneau's paper *Numerical Simulation of Polarized Light and Temperature with a Refractive
Interface* (`arXiv:2407.02108`), using standard Lean axioms:

1. Rescaled Planck function $B_\nu(T) = \nu^3 (e^{\nu/T} - 1)^{-1}$, refracted Planck function
   $\tilde{B}_\nu(T) = B_\nu(T) / n^2$, monotonicity, continuity, asymptotic growth, and first
   and second temperature derivatives with continuity and uniform bounds on compact rectangles.
2. Spherical coordinate frame $(\boldsymbol{\omega}, \mathbf{s}_1, \hat{\boldsymbol{\theta}})$
   in `EuclideanSpace ℝ (Fin 3)` and the stratified refraction identity reducing the angular
   gradient to $\partial_z \log n \cdot \partial_\mu((1 - \mu^2)\tilde{I})$.
3. Rayleigh and isotropic phase matrices $\mathbf{Z}_R, \mathbf{Z}_I$, absorption/scattering
   coefficients $\kappa_a, \kappa_s$, equivalence of the $(I_l, I_r)$ and $(I, Q)$ Stokes systems,
   and zero solutions of the autonomous $U, V$ equations.
4. Thermal equilibrium lemma integrating the radiative transfer system over $\mu \in [-1, 1]$
   and $\nu \in (0, \infty)$.
-/

public section
namespace Papers.arxiv_2407_02108
noncomputable section

open MeasureTheory Filter
open scoped Real Topology InnerProductSpace

-- ## 1. Rescaled Planck Function and Temperature Derivatives

/-- Rescaled Planck function $B_\nu(T) = \nu^3 (e^{\nu/T} - 1)^{-1}$ for $T, \nu > 0$,
else $0$. -/
def rescaledPlanck (ν T : ℝ) : ℝ :=
  if 0 < T ∧ 0 < ν then ν ^ 3 / (Real.exp (ν / T) - 1) else 0

/-- Definitional unfolding of `rescaledPlanck`. -/
theorem rescaledPlanck_def : rescaledPlanck = fun ν T ↦
    if 0 < T ∧ 0 < ν then ν ^ 3 / (Real.exp (ν / T) - 1) else 0 := (rfl)

/-- Evaluation formula for `rescaledPlanck`. -/
@[simp, grind =] theorem rescaledPlanck_apply (ν T : ℝ) : rescaledPlanck ν T =
    if 0 < T ∧ 0 < ν then ν ^ 3 / (Real.exp (ν / T) - 1) else 0 := (rfl)

/-- Refracted Planck source $\tilde{B}_\nu(T) = B_\nu(T) / n^2$. -/
def tildePlanck (n ν T : ℝ) : ℝ := rescaledPlanck ν T / n ^ 2

/-- Definitional unfolding of `tildePlanck`. -/
theorem tildePlanck_def : tildePlanck = fun n ν T ↦ rescaledPlanck ν T / n ^ 2 := (rfl)

/-- Evaluation formula for `tildePlanck`. -/
@[simp, grind =] theorem tildePlanck_apply (n ν T : ℝ) :
    tildePlanck n ν T = rescaledPlanck ν T / n ^ 2 := (rfl)

/-- Strict positivity of `rescaledPlanck` for positive frequency and temperature. -/
theorem rescaledPlanck_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < rescaledPlanck ν T := by
  rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hν⟩ h)]
  exact div_pos (pow_pos hν 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT)))

/-- Nonnegativity of `rescaledPlanck` everywhere. -/
theorem rescaledPlanck_nonneg (ν T : ℝ) : 0 ≤ rescaledPlanck ν T := by
  by_cases h : 0 < T ∧ 0 < ν
  · exact (rescaledPlanck_pos h.2 h.1).le
  · simp [h]

/-- Vanishing of `rescaledPlanck` at zero temperature. -/
theorem rescaledPlanck_zero_temp (ν : ℝ) : rescaledPlanck ν 0 = 0 := by simp

/-- Vanishing of `rescaledPlanck` at nonpositive temperature. -/
theorem rescaledPlanck_nonpos_temp {ν T : ℝ} (hT : T ≤ 0) : rescaledPlanck ν T = 0 := by
  rw [rescaledPlanck_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hT.not_gt)]

/-- Strict monotonicity of $T \mapsto B_\nu(T)$ on $[0, \infty)$ for $\nu > 0$. -/
theorem strictMonoOn_rescaledPlanck_temp {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (rescaledPlanck ν) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hT₁) with rfl | hT₁_pos
  · simpa using rescaledPlanck_pos hν hlt
  · have hT₂_pos : 0 < T₂ := hT₁_pos.trans hlt
    rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT₁_pos, hν⟩ h),
      rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT₂_pos, hν⟩ h)]
    exact div_lt_div_of_pos_left (pow_pos hν 3)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT₂_pos)))
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hν hT₁_pos hlt)) 1)

/-- Strict monotonicity of $T \mapsto \tilde{B}_\nu(T)$ on $[0, \infty)$ for $\nu > 0,
n \neq 0$. -/
theorem strictMonoOn_tildePlanck_temp {n ν : ℝ} (hn : n ≠ 0) (hν : 0 < ν) :
    StrictMonoOn (tildePlanck n ν) (Set.Ici 0) := by
  intro T₁ hT₁ T₂ hT₂ hlt; simp only [tildePlanck_apply]
  exact div_lt_div_of_pos_right (strictMonoOn_rescaledPlanck_temp hν hT₁ hT₂ hlt)
    (sq_pos_of_ne_zero hn)

private theorem tendsto_rescaledPlanck_zero_right {ν : ℝ} (hν : 0 < ν) :
    Tendsto (rescaledPlanck ν) (𝓝[>] 0) (𝓝 0) := by
  have heq : rescaledPlanck ν =ᶠ[𝓝[>] 0] fun T ↦ ν ^ 3 * (Real.exp (ν / T) - 1)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    rw [rescaledPlanck_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Set.mem_Ioi.mp hT, hν⟩ h), div_eq_mul_inv]
  refine Tendsto.congr' heq.symm ?_
  have hdiv : Tendsto (fun T : ℝ ↦ ν / T) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hν tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp (ν / T) - 1) (𝓝[>] 0) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_atTop_add_const_right (𝓝[>] 0) (-1) (Real.tendsto_exp_atTop.comp hdiv)
  simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hexp)

/-- Continuity of $T \mapsto B_\nu(T)$ on $[0, \infty)$ for $\nu > 0$. -/
theorem continuousOn_rescaledPlanck_temp {ν : ℝ} (hν : 0 < ν) :
    ContinuousOn (rescaledPlanck ν) (Set.Ici 0) := by
  intro T hT
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hT) with rfl | hTpos
  · rw [ContinuousWithinAt, rescaledPlanck_zero_temp,
      show Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 from by ext x; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_union]
    refine Tendsto.sup ?_ (tendsto_rescaledPlanck_zero_right hν)
    rw [nhdsWithin_singleton]
    simpa [rescaledPlanck_zero_temp] using tendsto_pure_nhds (rescaledPlanck ν) 0
  · have heq : rescaledPlanck ν =ᶠ[𝓝 T] fun t ↦ ν ^ 3 / (Real.exp (ν / t) - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hTpos] with t ht
      rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Set.mem_Ioi.mp ht, hν⟩ h)]
    have hden : Real.exp (ν / T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hTpos))).ne'
    have hcont : ContinuousAt (fun t ↦ ν ^ 3 / (Real.exp (ν / t) - 1)) T :=
      ContinuousAt.div continuousAt_const ((Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id hTpos.ne')).sub continuousAt_const) hden
    exact (hcont.congr heq.symm).continuousWithinAt

/-- Divergence $B_\nu(T) \to \infty$ as $T \to \infty$ for $\nu > 0$. -/
theorem tendsto_rescaledPlanck_atTop {ν : ℝ} (hν : 0 < ν) :
    Tendsto (rescaledPlanck ν) atTop atTop := by
  have heq : rescaledPlanck ν =ᶠ[atTop] fun T ↦ ν ^ 3 * (Real.exp (ν / T) - 1)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hT, hν⟩ h), div_eq_mul_inv]
  refine Tendsto.congr' heq.symm ?_
  have hexp0 : Tendsto (fun T : ℝ ↦ Real.exp (ν / T) - 1) atTop (𝓝 0) := by
    simpa [Real.exp_zero] using (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_id)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hexp_pos : ∀ᶠ T in atTop, 0 < Real.exp (ν / T) - 1 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))
  exact Filter.Tendsto.const_mul_atTop (pow_pos hν 3) (tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hexp0 hexp_pos))

private theorem hasDerivAt_exp_div {ν T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t ↦ Real.exp (ν / t)) (Real.exp (ν / T) * (-ν / T ^ 2)) T := by
  have hu : HasDerivAt (fun t ↦ ν / t) (-ν / T ^ 2) T := by
    simpa [div_eq_mul_inv, neg_div] using (hasDerivAt_inv hT.ne').const_mul ν
  exact (Real.hasDerivAt_exp (ν / T)).comp T hu

/-- First temperature derivative of `rescaledPlanck` for $\nu, T > 0$. -/
theorem hasDerivAt_rescaledPlanck_temp {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (rescaledPlanck ν)
      (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) T := by
  have heq : rescaledPlanck ν =ᶠ[𝓝 T] fun t ↦ ν ^ 3 / (Real.exp (ν / t) - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hT] with t ht
    rw [rescaledPlanck_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Set.mem_Ioi.mp ht, hν⟩ h)]
  have hden : Real.exp (ν / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))).ne'
  have he := (hasDerivAt_exp_div (ν := ν) hT).sub_const 1
  refine (((hasDerivAt_const T (ν ^ 3)).div he hden).congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hT.ne', hden]; ring

/-- Strict positivity of the temperature derivative of `rescaledPlanck` for $\nu, T > 0$. -/
theorem hasDerivAt_rescaledPlanck_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    ∃ d, HasDerivAt (rescaledPlanck ν) d T ∧ 0 < d :=
  ⟨_, hasDerivAt_rescaledPlanck_temp hν hT, div_pos (mul_pos (pow_pos hν 4) (Real.exp_pos _))
    (mul_pos (pow_pos hT 2)
      (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))) 2))⟩

/-- Exact value of `deriv (rescaledPlanck ν) T` for $\nu, T > 0$. -/
theorem deriv_rescaledPlanck_temp {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    deriv (rescaledPlanck ν) T =
      ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2) :=
  (hasDerivAt_rescaledPlanck_temp hν hT).deriv

/-- Strict positivity of `deriv (rescaledPlanck ν) T` for $\nu, T > 0$. -/
theorem deriv_rescaledPlanck_temp_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < deriv (rescaledPlanck ν) T := by
  obtain ⟨d, hd, hdpos⟩ := hasDerivAt_rescaledPlanck_pos hν hT; rwa [hd.deriv]

/-- Second temperature derivative of `rescaledPlanck` for $\nu, T > 0$. -/
theorem hasDerivAt_deriv_rescaledPlanck_temp {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (deriv (rescaledPlanck ν))
      (ν ^ 4 * Real.exp (ν / T) *
        (ν * (Real.exp (ν / T) + 1) - 2 * T * (Real.exp (ν / T) - 1)) /
        (T ^ 4 * (Real.exp (ν / T) - 1) ^ 3)) T := by
  have heq : deriv (rescaledPlanck ν) =ᶠ[𝓝 T]
      fun t ↦ ν ^ 4 * Real.exp (ν / t) / (t ^ 2 * (Real.exp (ν / t) - 1) ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds hT] with t ht
    exact deriv_rescaledPlanck_temp hν (Set.mem_Ioi.mp ht)
  have hden1 : Real.exp (ν / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))).ne'
  have he := hasDerivAt_exp_div (ν := ν) hT
  have hden := (hasDerivAt_pow 2 T).mul ((he.sub_const 1).pow 2)
  have hden_ne : T ^ 2 * (Real.exp (ν / T) - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hT.ne') (pow_ne_zero 2 hden1)
  refine (((he.const_mul (ν ^ 4)).div hden hden_ne).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hT.ne', hden1]; ring

/-- Closed-form formula for the second temperature derivative of `rescaledPlanck`. -/
theorem deriv2_rescaledPlanck_eq {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    deriv (deriv (rescaledPlanck ν)) T =
      ν ^ 4 * Real.exp (ν / T) *
        (ν * (Real.exp (ν / T) + 1) - 2 * T * (Real.exp (ν / T) - 1)) /
        (T ^ 4 * (Real.exp (ν / T) - 1) ^ 3) :=
  (hasDerivAt_deriv_rescaledPlanck_temp hν hT).deriv

/-- Joint continuity of $(\nu, T) \mapsto \partial_{TT} B_\nu(T)$ on
$[\nu_m, \nu_M] \times [T_m, T_M]$ for $\nu_m, T_m > 0$. -/
theorem continuousOn_deriv2_rescaledPlanck {ν_m ν_M T_m T_M : ℝ} (hν : 0 < ν_m) (hT : 0 < T_m) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (rescaledPlanck p.1)) p.2)
      (Set.Icc ν_m ν_M ×ˢ Set.Icc T_m T_M) := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ p.1 ^ 4 * Real.exp (p.1 / p.2) *
      (p.1 * (Real.exp (p.1 / p.2) + 1) - 2 * p.2 * (Real.exp (p.1 / p.2) - 1)) /
      (p.2 ^ 4 * (Real.exp (p.1 / p.2) - 1) ^ 3)) ?_ fun p hp ↦
    deriv2_rescaledPlanck_eq (hν.trans_le hp.1.1) (hT.trans_le hp.2.1)
  intro p hp
  have hp1 : 0 < p.1 := hν.trans_le hp.1.1
  have hp2 : 0 < p.2 := hT.trans_le hp.2.1
  have hden1 : Real.exp (p.1 / p.2) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hp1 hp2))).ne'
  have hnum : ContinuousAt (fun q : ℝ × ℝ ↦ q.1 ^ 4 * Real.exp (q.1 / q.2) *
      (q.1 * (Real.exp (q.1 / q.2) + 1) - 2 * q.2 * (Real.exp (q.1 / q.2) - 1))) p := by
    fun_prop (disch := exact hp2.ne')
  have hden : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 ^ 4 * (Real.exp (q.1 / q.2) - 1) ^ 3) p := by
    fun_prop (disch := exact hp2.ne')
  exact (hnum.div hden
    (mul_ne_zero (pow_ne_zero 4 hp2.ne') (pow_ne_zero 3 hden1))).continuousWithinAt

/-- Uniform boundedness of $\partial_{TT} B_\nu(T)$ on $[\nu_m, \nu_M] \times [T_m, T_M]$
for $\nu_m, T_m > 0$. -/
theorem exists_bound_deriv2_rescaledPlanck {ν_m ν_M T_m T_M : ℝ} (hν : 0 < ν_m) (hT : 0 < T_m) :
    ∃ M : ℝ, ∀ ν ∈ Set.Icc ν_m ν_M, ∀ T ∈ Set.Icc T_m T_M,
      |deriv (deriv (rescaledPlanck ν)) T| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_deriv2_rescaledPlanck (ν_M := ν_M) (T_M := T_M) hν hT)
  exact ⟨M, fun ν hν_mem T hT_mem ↦ by simpa [Real.norm_eq_abs] using hM (ν, T) ⟨hν_mem, hT_mem⟩⟩

-- ## 2. Spherical Coordinates and Stratified Refraction Identity

/-- Unit direction vector $\boldsymbol{\omega}(\theta, \varphi)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
def sphereDir (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- Definitional unfolding of `sphereDir`. -/
theorem sphereDir_def : sphereDir = fun θ φ ↦
    WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := (rfl)

/-- Evaluation formula for `sphereDir`. -/
@[simp, grind =] theorem sphereDir_apply (θ φ : ℝ) : sphereDir θ φ =
    WithLp.toLp 2 ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := (rfl)

/-- Azimuthal unit vector $\mathbf{s}_1(\varphi) = (-\sin\varphi, \cos\varphi, 0)$. -/
def azimuthUnit (φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0]

/-- Definitional unfolding of `azimuthUnit`. -/
theorem azimuthUnit_def :
    azimuthUnit = fun φ ↦ WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := (rfl)

/-- Evaluation formula for `azimuthUnit`. -/
@[simp, grind =] theorem azimuthUnit_apply (φ : ℝ) :
    azimuthUnit φ = WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := (rfl)

/-- Polar unit vector $\hat{\boldsymbol{\theta}} = (\cos\theta\cos\varphi,
\cos\theta\sin\varphi, -\sin\theta)$. -/
def polarUnit (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ]

/-- Definitional unfolding of `polarUnit`. -/
theorem polarUnit_def : polarUnit = fun θ φ ↦
    WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := (rfl)

/-- Evaluation formula for `polarUnit`. -/
@[simp, grind =] theorem polarUnit_apply (θ φ : ℝ) : polarUnit θ φ =
    WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, -Real.sin θ] := (rfl)

/-- Unit norm of `sphereDir θ φ`. -/
theorem norm_sphereDir (θ φ : ℝ) : ‖sphereDir θ φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [sphereDir_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (Real.sin θ) ^ 2 * Real.cos_sq_add_sin_sq φ + Real.sin_sq_add_cos_sq θ

/-- Unit norm of `azimuthUnit φ`. -/
theorem norm_azimuthUnit (φ : ℝ) : ‖azimuthUnit φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [azimuthUnit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.sin_sq_add_cos_sq φ

/-- Unit norm of `polarUnit θ φ`. -/
theorem norm_polarUnit (θ φ : ℝ) : ‖polarUnit θ φ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [polarUnit_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (Real.cos θ) ^ 2 * Real.cos_sq_add_sin_sq φ + Real.cos_sq_add_sin_sq θ

/-- Orthogonality $\langle \boldsymbol{\omega}(\theta,\varphi), \mathbf{s}_1(\varphi)\rangle =
0$. -/
theorem inner_sphereDir_azimuthUnit (θ φ : ℝ) : ⟪sphereDir θ φ, azimuthUnit φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphereDir_apply, azimuthUnit_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Vector identity $\cos\theta\,\boldsymbol{\omega} - \mathbf{k} =
\sin\theta\,\hat{\boldsymbol{\theta}}$. -/
theorem cos_smul_sphereDir_sub_basis2 (θ φ : ℝ) :
    Real.cos θ • sphereDir θ φ - EuclideanSpace.basisFun (Fin 3) ℝ 2 =
      Real.sin θ • polarUnit θ φ := by
  ext i; fin_cases i
  · simp [EuclideanSpace.basisFun_apply]; ring
  · simp [EuclideanSpace.basisFun_apply]; ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sphereDir_apply,
      Matrix.cons_val, EuclideanSpace.basisFun_apply, PiLp.single_apply, polarUnit_apply]
    norm_num; have := Real.sin_sq_add_cos_sq θ; linarith [sq (Real.sin θ), sq (Real.cos θ)]

/-- Product-rule derivative of $\mu \mapsto (1 - \mu^2) f(\mu)$. -/
theorem hasDerivAt_one_sub_sq_mul {f : ℝ → ℝ} {f' μ : ℝ} (hf : HasDerivAt f f' μ) :
    HasDerivAt (fun m ↦ (1 - m ^ 2) * f m) ((1 - μ ^ 2) * f' - 2 * μ * f μ) μ :=
  (((hasDerivAt_pow 2 μ).const_sub 1).mul hf).congr_deriv (by ring)

/-- Derivative identity $\partial_\mu((1-\mu^2)f(\mu)) = (1-\mu^2)f'(\mu) - 2\mu f(\mu)$. -/
theorem deriv_one_sub_sq_mul {f : ℝ → ℝ} {f' μ : ℝ} (hf : HasDerivAt f f' μ) :
    deriv (fun m ↦ (1 - m ^ 2) * f m) μ = (1 - μ ^ 2) * f' - 2 * μ * f μ :=
  (hasDerivAt_one_sub_sq_mul hf).deriv

/-- Stratified refraction identity (Section 2, L201-209): when $n$ depends only on $z$ and
$\tilde{I}(\theta, \varphi) = f(\cos\theta)$ is azimuthally symmetric, the spherical angular
refraction operator reduces to $(\partial_z \log n)\,\partial_\mu((1 - \mu^2) f(\mu))$ at
$\mu = \cos\theta$. -/
theorem spherical_refraction_eq_stratified {f : ℝ → ℝ} {f' θ φ lognDeriv : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hf : HasDerivAt f f' (Real.cos θ)) :
    let gradZ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, lognDeriv]
    (Real.sin θ)⁻¹ * deriv (fun t ↦ f (Real.cos t) *
        ⟪Real.cos t • sphereDir t φ - EuclideanSpace.basisFun (Fin 3) ℝ 2, gradZ⟫_ℝ) θ +
      (Real.sin θ)⁻¹ * deriv (fun p ↦ f (Real.cos θ) * ⟪azimuthUnit p, gradZ⟫_ℝ) φ =
      lognDeriv * deriv (fun μ ↦ (1 - μ ^ 2) * f μ) (Real.cos θ) := by
  intro gradZ
  have hinner_az : ∀ p : ℝ, ⟪azimuthUnit p, gradZ⟫_ℝ = 0 := fun p ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [gradZ, azimuthUnit_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hinner_polar : ∀ t : ℝ,
      ⟪Real.cos t • sphereDir t φ - EuclideanSpace.basisFun (Fin 3) ℝ 2, gradZ⟫_ℝ =
        -lognDeriv * (1 - Real.cos t ^ 2) := fun t ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [gradZ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sphereDir_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hterm2 : deriv (fun p ↦ f (Real.cos θ) * ⟪azimuthUnit p, gradZ⟫_ℝ) φ = 0 := by
    rw [show (fun p ↦ f (Real.cos θ) * ⟪azimuthUnit p, gradZ⟫_ℝ) = fun _ ↦ 0 from
      funext fun p ↦ by rw [hinner_az p, mul_zero], deriv_const']
  have hfun1 : (fun t ↦ f (Real.cos t) *
        ⟪Real.cos t • sphereDir t φ - EuclideanSpace.basisFun (Fin 3) ℝ 2, gradZ⟫_ℝ) =
      fun t ↦ -lognDeriv * ((1 - Real.cos t ^ 2) * f (Real.cos t)) :=
    funext fun t ↦ by rw [hinner_polar t]; ring
  have hcomp := (hasDerivAt_one_sub_sq_mul hf).comp θ (Real.hasDerivAt_cos θ)
  have hderiv1 : HasDerivAt (fun t ↦ f (Real.cos t) *
        ⟪Real.cos t • sphereDir t φ - EuclideanSpace.basisFun (Fin 3) ℝ 2, gradZ⟫_ℝ)
      (Real.sin θ * (lognDeriv * deriv (fun μ ↦ (1 - μ ^ 2) * f μ) (Real.cos θ))) θ := by
    rw [hfun1]
    refine (hcomp.const_mul (-lognDeriv)).congr_deriv ?_
    rw [deriv_one_sub_sq_mul hf]; ring
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  rw [hterm2, hderiv1.deriv, mul_zero, add_zero, inv_mul_cancel_left₀ hsin_ne]

-- ## 3. Legendre Polynomial, Phase Matrices, and (I_l, I_r) <-> (I, Q) Equivalence

/-- Second Legendre polynomial $P_2(\mu) = \frac{1}{2}(3\mu^2 - 1)$. -/
def legendreP2 (μ : ℝ) : ℝ := (Polynomial.legendre 2).eval μ

/-- Definitional unfolding of `legendreP2`. -/
theorem legendreP2_def : legendreP2 = fun μ ↦ (Polynomial.legendre 2).eval μ := (rfl)

/-- Evaluation formula for `legendreP2`. -/
@[simp, grind =]
theorem legendreP2_apply (μ : ℝ) : legendreP2 μ = (Polynomial.legendre 2).eval μ := (rfl)

/-- Explicit quadratic expression $P_2(\mu) = (3\mu^2 - 1)/2$. -/
theorem legendreP2_eq (μ : ℝ) : legendreP2 μ = (3 * μ ^ 2 - 1) / 2 := by
  rw [legendreP2_apply, Polynomial.legendre_two]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]; ring

private theorem continuous_legendreP2 : Continuous legendreP2 := by
  rw [show legendreP2 = fun μ ↦ (3 * μ ^ 2 - 1) / 2 from funext legendreP2_eq]; fun_prop

/-- Vanishing integral $\int_{-1}^1 P_2(\mu)\,d\mu = 0$. -/
theorem integral_legendreP2 : ∫ μ in (-1 : ℝ)..1, legendreP2 μ = 0 := by
  rw [show legendreP2 = fun μ ↦ (3 * μ ^ 2 - 1) / 2 from funext legendreP2_eq]
  have hderiv : ∀ μ ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (x ^ 3 - x) / 2) ((3 * μ ^ 2 - 1) / 2) μ := fun μ _ ↦
    (((hasDerivAt_pow 3 μ).sub (hasDerivAt_id μ)).div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun μ : ℝ ↦ (3 * μ ^ 2 - 1) / 2).intervalIntegrable (-1) 1)]
  norm_num

/-- Absorption coefficient $\kappa_a = \kappa (1 - a_s)$. -/
def absorptionCoeff (κ a_s : ℝ) : ℝ := κ * (1 - a_s)

/-- Definitional unfolding of `absorptionCoeff`. -/
theorem absorptionCoeff_def : absorptionCoeff = fun κ a_s ↦ κ * (1 - a_s) := (rfl)

/-- Evaluation formula for `absorptionCoeff`. -/
@[simp, grind =]
theorem absorptionCoeff_apply (κ a_s : ℝ) : absorptionCoeff κ a_s = κ * (1 - a_s) := (rfl)

/-- Scattering coefficient $\kappa_s = \kappa a_s$. -/
def scatteringCoeff (κ a_s : ℝ) : ℝ := κ * a_s

/-- Definitional unfolding of `scatteringCoeff`. -/
theorem scatteringCoeff_def : scatteringCoeff = fun κ a_s ↦ κ * a_s := (rfl)

/-- Evaluation formula for `scatteringCoeff`. -/
@[simp, grind =]
theorem scatteringCoeff_apply (κ a_s : ℝ) : scatteringCoeff κ a_s = κ * a_s := (rfl)

/-- Conservation identity $\kappa_a + \kappa_s = \kappa$. -/
theorem absorptionCoeff_add_scatteringCoeff (κ a_s : ℝ) :
    absorptionCoeff κ a_s + scatteringCoeff κ a_s = κ := by
  simp only [absorptionCoeff_apply, scatteringCoeff_apply]; ring

/-- Difference identity $\kappa_a = \kappa - \kappa_s$. -/
theorem absorptionCoeff_eq_sub (κ a_s : ℝ) :
    absorptionCoeff κ a_s = κ - scatteringCoeff κ a_s := by
  simp only [absorptionCoeff_apply, scatteringCoeff_apply]; ring

/-- Rayleigh scattering phase matrix $\mathbf{Z}_R(\mu, \mu')$ for $(I_l, I_r)$. -/
def rayleighPhaseMatrix (μ μ' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (3 / 2 : ℝ) • !![2 * (1 - μ ^ 2) * (1 - μ' ^ 2) + μ ^ 2 * μ' ^ 2, μ ^ 2; μ' ^ 2, 1]

/-- Definitional unfolding of `rayleighPhaseMatrix`. -/
theorem rayleighPhaseMatrix_def : rayleighPhaseMatrix = fun μ μ' ↦
    (3 / 2 : ℝ) • !![2 * (1 - μ ^ 2) * (1 - μ' ^ 2) + μ ^ 2 * μ' ^ 2, μ ^ 2; μ' ^ 2, 1] := (rfl)

/-- Evaluation formula for `rayleighPhaseMatrix`. -/
@[simp, grind =] theorem rayleighPhaseMatrix_apply (μ μ' : ℝ) : rayleighPhaseMatrix μ μ' =
    (3 / 2 : ℝ) • !![2 * (1 - μ ^ 2) * (1 - μ' ^ 2) + μ ^ 2 * μ' ^ 2, μ ^ 2; μ' ^ 2, 1] := (rfl)

/-- Isotropic phase matrix $\mathbf{Z}_I = \frac{1}{2}\begin{bmatrix}1&1\\1&1\end{bmatrix}$. -/
def isotropicPhaseMatrix : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • !![1, 1; 1, 1]

/-- Definitional unfolding of `isotropicPhaseMatrix`. -/
theorem isotropicPhaseMatrix_def : isotropicPhaseMatrix = (1 / 2 : ℝ) • !![1, 1; 1, 1] := (rfl)

/-- Entrywise evaluation formula for `isotropicPhaseMatrix`. -/
@[simp, grind =] theorem isotropicPhaseMatrix_apply (i j : Fin 2) :
    isotropicPhaseMatrix i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> simp [isotropicPhaseMatrix_def]

/-- Combined Rayleigh-isotropic phase matrix $\beta \mathbf{Z}_R(\mu,\mu') +
(1 - \beta)\mathbf{Z}_I$. -/
def combinedPhaseMatrix (β μ μ' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  β • rayleighPhaseMatrix μ μ' + (1 - β) • isotropicPhaseMatrix

/-- Definitional unfolding of `combinedPhaseMatrix`. -/
theorem combinedPhaseMatrix_def : combinedPhaseMatrix = fun β μ μ' ↦
    β • rayleighPhaseMatrix μ μ' + (1 - β) • isotropicPhaseMatrix := (rfl)

/-- Evaluation formula for `combinedPhaseMatrix`. -/
@[simp, grind =] theorem combinedPhaseMatrix_apply (β μ μ' : ℝ) : combinedPhaseMatrix β μ μ' =
    β • rayleighPhaseMatrix μ μ' + (1 - β) • isotropicPhaseMatrix := (rfl)

/-- Nonnegativity of all entries of `rayleighPhaseMatrix` for $\mu, \mu' \in [-1, 1]$. -/
theorem rayleighPhaseMatrix_nonneg {μ μ' : ℝ}
    (hμ : μ ∈ Set.Icc (-1) 1) (hμ' : μ' ∈ Set.Icc (-1) 1) (i j : Fin 2) :
    0 ≤ rayleighPhaseMatrix μ μ' i j := by
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have h2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, rayleighPhaseMatrix_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      smul_eq_mul]; positivity
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, rayleighPhaseMatrix_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, smul_eq_mul]; positivity
  · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, rayleighPhaseMatrix_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, smul_eq_mul]; positivity
  · simp only [Fin.mk_one, Fin.isValue, rayleighPhaseMatrix_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]; norm_num

/-- Nonnegativity of `combinedPhaseMatrix` for $\beta \in [0, 1], \mu, \mu' \in [-1, 1]$. -/
theorem combinedPhaseMatrix_nonneg {β μ μ' : ℝ} (hβ : β ∈ Set.Icc 0 1)
    (hμ : μ ∈ Set.Icc (-1) 1) (hμ' : μ' ∈ Set.Icc (-1) 1) (i j : Fin 2) :
    0 ≤ combinedPhaseMatrix β μ μ' i j := by
  simp only [combinedPhaseMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    isotropicPhaseMatrix_apply]
  have h1 : 0 ≤ β := hβ.1
  have h2 : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hR := rayleighPhaseMatrix_nonneg hμ hμ' i j
  positivity

/-- Right-hand side source vector of the stratified $(I_l, I_r)$ system. -/
def ilIrSource (κ a_s β tildeB : ℝ) (Il Ir : ℝ → ℝ) (μ : ℝ) : Fin 2 → ℝ :=
  ![(3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * Il μ' + μ ^ 2 * Ir μ')) +
      ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
      (absorptionCoeff κ a_s / 2) * tildeB,
    (3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * Il μ' + Ir μ')) +
      ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
      (absorptionCoeff κ a_s / 2) * tildeB]

/-- Definitional unfolding of `ilIrSource`. -/
theorem ilIrSource_def : ilIrSource = fun κ a_s β tildeB Il Ir μ ↦
    ![(3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1,
        ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * Il μ' + μ ^ 2 * Ir μ')) +
        ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
        (absorptionCoeff κ a_s / 2) * tildeB,
      (3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * Il μ' + Ir μ')) +
        ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
        (absorptionCoeff κ a_s / 2) * tildeB] := (rfl)

/-- Evaluation formula for `ilIrSource`. -/
@[simp, grind =] theorem ilIrSource_apply (κ a_s β tildeB : ℝ) (Il Ir : ℝ → ℝ) (μ : ℝ) :
    ilIrSource κ a_s β tildeB Il Ir μ =
      ![(3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1,
          ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * Il μ' + μ ^ 2 * Ir μ')) +
          ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
          (absorptionCoeff κ a_s / 2) * tildeB,
        (3 * β * scatteringCoeff κ a_s / 8) * (∫ μ' in (-1 : ℝ)..1, (μ' ^ 2 * Il μ' + Ir μ')) +
          ((1 - β) * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ')) +
          (absorptionCoeff κ a_s / 2) * tildeB] := (rfl)

/-- Right-hand side source vector of the stratified $(I, Q)$ system. -/
def iqSource (κ a_s β tildeB : ℝ) (I Q : ℝ → ℝ) (μ : ℝ) : Fin 2 → ℝ :=
  ![absorptionCoeff κ a_s * tildeB + (scatteringCoeff κ a_s / 2) * (∫ μ' in (-1 : ℝ)..1, I μ') +
      (β * scatteringCoeff κ a_s / 4) * legendreP2 μ *
        (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ')),
    -(β * scatteringCoeff κ a_s / 4) * (1 - legendreP2 μ) *
      (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ'))]

/-- Definitional unfolding of `iqSource`. -/
theorem iqSource_def : iqSource = fun κ a_s β tildeB I Q μ ↦
    ![absorptionCoeff κ a_s * tildeB +
        (scatteringCoeff κ a_s / 2) * (∫ μ' in (-1 : ℝ)..1, I μ') +
        (β * scatteringCoeff κ a_s / 4) * legendreP2 μ *
          (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ')),
      -(β * scatteringCoeff κ a_s / 4) * (1 - legendreP2 μ) *
        (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ'))] := (rfl)

/-- Evaluation formula for `iqSource`. -/
@[simp, grind =] theorem iqSource_apply (κ a_s β tildeB : ℝ) (I Q : ℝ → ℝ) (μ : ℝ) :
    iqSource κ a_s β tildeB I Q μ =
      ![absorptionCoeff κ a_s * tildeB +
          (scatteringCoeff κ a_s / 2) * (∫ μ' in (-1 : ℝ)..1, I μ') +
          (β * scatteringCoeff κ a_s / 4) * legendreP2 μ *
            (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ')),
        -(β * scatteringCoeff κ a_s / 4) * (1 - legendreP2 μ) *
          (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * I μ' - (1 - legendreP2 μ') * Q μ'))] := (rfl)

/-- Equivalence of source operators under $(I, Q) = (I_l + I_r, I_l - I_r)$. -/
theorem iqSource_eq_ilIrSource (κ a_s β tildeB : ℝ) {Il Ir : ℝ → ℝ}
    (hIl : IntervalIntegrable Il volume (-1) 1) (hIr : IntervalIntegrable Ir volume (-1) 1)
    (hIl2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * Il μ') volume (-1) 1)
    (_hIr2 : IntervalIntegrable (fun μ' ↦ μ' ^ 2 * Ir μ') volume (-1) 1) (μ : ℝ) :
    iqSource κ a_s β tildeB (fun μ' ↦ Il μ' + Ir μ') (fun μ' ↦ Il μ' - Ir μ') μ 0 =
        ilIrSource κ a_s β tildeB Il Ir μ 0 + ilIrSource κ a_s β tildeB Il Ir μ 1 ∧
      iqSource κ a_s β tildeB (fun μ' ↦ Il μ' + Ir μ') (fun μ' ↦ Il μ' - Ir μ') μ 1 =
        ilIrSource κ a_s β tildeB Il Ir μ 0 - ilIrSource κ a_s β tildeB Il Ir μ 1 := by
  have hint_l : ∫ μ' in (-1 : ℝ)..1,
      ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * Il μ' + μ ^ 2 * Ir μ') =
      2 * (1 - μ ^ 2) * (∫ μ' in (-1 : ℝ)..1, Il μ') +
        (3 * μ ^ 2 - 2) * (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * Il μ') +
        μ ^ 2 * (∫ μ' in (-1 : ℝ)..1, Ir μ') := by
    rw [show (fun μ' ↦ ((2 * (1 - μ' ^ 2) * (1 - μ ^ 2) + μ' ^ 2 * μ ^ 2) * Il μ' +
        μ ^ 2 * Ir μ')) = fun μ' ↦ (2 * (1 - μ ^ 2)) * Il μ' +
        (3 * μ ^ 2 - 2) * (μ' ^ 2 * Il μ') + μ ^ 2 * Ir μ' from funext fun μ' ↦ by ring,
      intervalIntegral.integral_add ((hIl.const_mul _).add (hIl2.const_mul _)) (hIr.const_mul _),
      intervalIntegral.integral_add (hIl.const_mul _) (hIl2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hint_q : ∫ μ' in (-1 : ℝ)..1,
      (legendreP2 μ' * (Il μ' + Ir μ') - (1 - legendreP2 μ') * (Il μ' - Ir μ')) =
      (-2) * (∫ μ' in (-1 : ℝ)..1, Il μ') + 3 * (∫ μ' in (-1 : ℝ)..1, μ' ^ 2 * Il μ') +
        (∫ μ' in (-1 : ℝ)..1, Ir μ') := by
    rw [show (fun μ' ↦ legendreP2 μ' * (Il μ' + Ir μ') - (1 - legendreP2 μ') * (Il μ' - Ir μ')) =
        fun μ' ↦ (-2 : ℝ) * Il μ' + 3 * (μ' ^ 2 * Il μ') + Ir μ' from
        funext fun μ' ↦ by rw [legendreP2_eq]; ring,
      intervalIntegral.integral_add ((hIl.const_mul _).add (hIl2.const_mul _)) hIr,
      intervalIntegral.integral_add (hIl.const_mul _) (hIl2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [iqSource_apply, ilIrSource_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [intervalIntegral.integral_add hIl hIr, intervalIntegral.integral_add hIl2 hIr,
    hint_l, hint_q]
  simp only [legendreP2_eq, absorptionCoeff_apply, scatteringCoeff_apply]
  constructor <;> ring

/-- Zero solves the autonomous stratified equations for Stokes components $U$ and $V$. -/
theorem stokesUV_zero_solution (lognDeriv κ : ℝ → ℝ) {U V : ℝ → ℝ → ℝ}
    (hU : ∀ z μ, U z μ = 0) (hV : ∀ z μ, V z μ = 0) (z μ : ℝ) :
    (μ * deriv (fun s ↦ U s μ) z +
        lognDeriv z * deriv (fun m ↦ (1 - m ^ 2) * U z m) μ + κ z * U z μ = 0) ∧
      (μ * deriv (fun s ↦ V s μ) z +
        lognDeriv z * deriv (fun m ↦ (1 - m ^ 2) * V z m) μ + κ z * V z μ =
        (μ / 2) * ∫ μ' in (-1 : ℝ)..1, μ' * V z μ') := by
  rw [show (fun s ↦ U s μ) = fun _ ↦ 0 from funext fun s ↦ hU s μ,
    show (fun m ↦ (1 - m ^ 2) * U z m) = fun _ ↦ 0 from funext fun m ↦ by simp [hU z m],
    show (fun s ↦ V s μ) = fun _ ↦ 0 from funext fun s ↦ hV s μ,
    show (fun m ↦ (1 - m ^ 2) * V z m) = fun _ ↦ 0 from funext fun m ↦ by simp [hV z m],
    show (fun μ' ↦ μ' * V z μ') = fun _ ↦ 0 from funext fun μ' ↦ by simp [hV z μ']]
  simp [hU z μ, hV z μ]

-- ## 4. Thermal Equilibrium Lemma (Section 3, L288-309)

private theorem intervalIntegrable_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    IntervalIntegrable f volume (-1) 1 :=
  (Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hf).intervalIntegrable

private theorem flux_integral_linear_step {c₀ c₂ lognDeriv κ : ℝ} {f g : ℝ → ℝ}
    (hf_int : IntervalIntegrable f volume (-1) 1) (hg_int : IntervalIntegrable g volume (-1) 1)
    (hg_zero : ∫ μ in (-1 : ℝ)..1, g μ = 0) :
    ∫ μ in (-1 : ℝ)..1, ((c₀ + c₂ * legendreP2 μ) - (lognDeriv * g μ + κ * f μ)) =
      2 * c₀ - κ * ∫ μ in (-1 : ℝ)..1, f μ := by
  have hint_src : IntervalIntegrable (fun μ ↦ c₀ + c₂ * legendreP2 μ) volume (-1) 1 :=
    (continuousOn_const.add
      (continuousOn_const.mul continuous_legendreP2.continuousOn)).intervalIntegrable
  have hint_c : ∫ μ in (-1 : ℝ)..1, (c₀ + c₂ * legendreP2 μ) = 2 * c₀ := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_legendreP2.intervalIntegrable (-1) 1).const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_legendreP2]
    norm_num
  have hint_d : ∫ μ in (-1 : ℝ)..1, (lognDeriv * g μ + κ * f μ) =
      κ * ∫ μ in (-1 : ℝ)..1, f μ := by
    rw [intervalIntegral.integral_add (hg_int.const_mul _) (hf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hg_zero]; ring
  rw [intervalIntegral.integral_sub hint_src ((hg_int.const_mul _).add (hf_int.const_mul _)),
    hint_c, hint_d]

/-- Vanishing of $\int_{-1}^1 \partial_\mu((1 - \mu^2) f(\mu))\,d\mu = 0$ by the fundamental
theorem of calculus. -/
theorem integral_deriv_one_sub_sq_mul_eq_zero {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1) 1))
    (hf_diff : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ f μ)
    (hf_int : IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * f μ)) volume (-1) 1) :
    ∫ μ in (-1 : ℝ)..1, deriv (fun μ ↦ (1 - μ ^ 2) * f μ) μ = 0 := by
  have hcont : ContinuousOn (fun μ ↦ (1 - μ ^ 2) * f μ) (Set.uIcc (-1) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact ((continuous_const.sub (continuous_pow 2)).continuousOn).mul hf_cont
  have hdiff : ∀ μ ∈ Set.uIoo (-1 : ℝ) 1,
      DifferentiableAt ℝ (fun m ↦ (1 - m ^ 2) * f m) μ := fun μ hμ ↦ by
    rw [Set.uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    exact ((differentiableAt_const _).sub ((differentiableAt_id (𝕜 := ℝ)).pow 2)).mul
      (hf_diff μ hμ)
  rw [intervalIntegral.integral_deriv_eq_sub_uIoo hcont hdiff hf_int]; norm_num

/-- Monochromatic flux divergence identity for the $(I, Q)$ system:
$\frac{1}{2}\int_{-1}^1 \mu \partial_z \tilde{I}\,d\mu = \kappa_a(\tilde{B}_\nu -
\frac{1}{2}\int_{-1}^1 \tilde{I}\,d\mu)$. -/
theorem flux_deriv_eq_of_lq {κ a_s β tildeB lognDeriv : ℝ} {tildeI tildeQ dIdz : ℝ → ℝ}
    (hI_cont : ContinuousOn tildeI (Set.Icc (-1) 1))
    (hI_diff : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ tildeI μ)
    (hI_deriv_int : IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * tildeI μ)) volume (-1) 1)
    (h_lq : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIdz μ + lognDeriv * deriv (fun m ↦ (1 - m ^ 2) * tildeI m) μ + κ * tildeI μ =
        iqSource κ a_s β tildeB tildeI tildeQ μ 0) :
    (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ * dIdz μ =
      absorptionCoeff κ a_s * (tildeB - (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, tildeI μ) := by
  let c₀ := absorptionCoeff κ a_s * tildeB +
    (scatteringCoeff κ a_s / 2) * (∫ μ' in (-1 : ℝ)..1, tildeI μ')
  let c₂ := (β * scatteringCoeff κ a_s / 4) *
    (∫ μ' in (-1 : ℝ)..1, (legendreP2 μ' * tildeI μ' - (1 - legendreP2 μ') * tildeQ μ'))
  have hcongr : ∫ μ in (-1 : ℝ)..1, μ * dIdz μ = ∫ μ in (-1 : ℝ)..1, ((c₀ + c₂ * legendreP2 μ) -
      (lognDeriv * deriv (fun m ↦ (1 - m ^ 2) * tildeI m) μ + κ * tildeI μ)) := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have hμeq := h_lq μ hμ
    simp only [iqSource_apply, Matrix.cons_val_zero] at hμeq; dsimp only [c₀, c₂]; linarith
  rw [hcongr, flux_integral_linear_step (intervalIntegrable_Icc hI_cont) hI_deriv_int
    (integral_deriv_one_sub_sq_mul_eq_zero hI_cont hI_diff hI_deriv_int)]
  dsimp only [c₀]; simp only [absorptionCoeff_apply, scatteringCoeff_apply]; ring

/-- Monochromatic flux divergence identity for the $(I_l, I_r)$ system. -/
theorem flux_deriv_eq_of_lllreq {κ a_s β tildeB lognDeriv : ℝ} {Il Ir dIldz dIrdz : ℝ → ℝ}
    (hIl_cont : ContinuousOn Il (Set.Icc (-1) 1)) (hIr_cont : ContinuousOn Ir (Set.Icc (-1) 1))
    (hIl_diff : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ Il μ)
    (hIr_diff : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ Ir μ)
    (hIl_deriv_int : IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * Il μ)) volume (-1) 1)
    (hIr_deriv_int : IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * Ir μ)) volume (-1) 1)
    (h_l : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIldz μ + lognDeriv * deriv (fun m ↦ (1 - m ^ 2) * Il m) μ + κ * Il μ =
        ilIrSource κ a_s β tildeB Il Ir μ 0)
    (h_r : ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIrdz μ + lognDeriv * deriv (fun m ↦ (1 - m ^ 2) * Ir m) μ + κ * Ir μ =
        ilIrSource κ a_s β tildeB Il Ir μ 1) :
    (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ * (dIldz μ + dIrdz μ) =
      absorptionCoeff κ a_s * (tildeB - (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, (Il μ + Ir μ)) := by
  have hIl_int := intervalIntegrable_Icc hIl_cont
  have hIr_int := intervalIntegrable_Icc hIr_cont
  have hIl2_int := intervalIntegrable_Icc ((continuous_pow 2).continuousOn.mul hIl_cont)
  have hIr2_int := intervalIntegrable_Icc ((continuous_pow 2).continuousOn.mul hIr_cont)
  let c₀ := absorptionCoeff κ a_s * tildeB +
    (scatteringCoeff κ a_s / 2) * (∫ μ' in (-1 : ℝ)..1, (Il μ' + Ir μ'))
  let c₂ := (β * scatteringCoeff κ a_s / 4) * (∫ μ' in (-1 : ℝ)..1,
    (legendreP2 μ' * (Il μ' + Ir μ') - (1 - legendreP2 μ') * (Il μ' - Ir μ')))
  have hcongr : ∫ μ in (-1 : ℝ)..1, μ * (dIldz μ + dIrdz μ) =
      ∫ μ in (-1 : ℝ)..1, ((c₀ + c₂ * legendreP2 μ) -
        (lognDeriv * (deriv (fun m ↦ (1 - m ^ 2) * Il m) μ +
          deriv (fun m ↦ (1 - m ^ 2) * Ir m) μ) + κ * (Il μ + Ir μ))) := by
    refine intervalIntegral.integral_congr fun μ hμ ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hμ
    have heq0 := (iqSource_eq_ilIrSource κ a_s β tildeB hIl_int hIr_int hIl2_int hIr2_int μ).1
    simp only [iqSource_apply, Matrix.cons_val_zero] at heq0
    have hl := h_l μ hμ; have hr := h_r μ hμ; dsimp only [c₀, c₂]; linarith
  have hg_zero : ∫ μ in (-1 : ℝ)..1, (deriv (fun m ↦ (1 - m ^ 2) * Il m) μ +
      deriv (fun m ↦ (1 - m ^ 2) * Ir m) μ) = 0 := by
    rw [intervalIntegral.integral_add hIl_deriv_int hIr_deriv_int,
      integral_deriv_one_sub_sq_mul_eq_zero hIl_cont hIl_diff hIl_deriv_int,
      integral_deriv_one_sub_sq_mul_eq_zero hIr_cont hIr_diff hIr_deriv_int, add_zero]
  rw [hcongr, flux_integral_linear_step (hIl_int.add hIr_int)
    (hIl_deriv_int.add hIr_deriv_int) hg_zero]
  dsimp only [c₀]; simp only [absorptionCoeff_apply, scatteringCoeff_apply]; ring

/-- Thermal equilibrium lemma for `\eqref{lq}` (Section 3, L288-296): when the radiative
flux divergence vanishes, $\int_{\mathbb{R}_+} \kappa_a(\tilde{B}_\nu -
\frac{1}{2}\int_{-1}^1 \tilde{I}\,d\mu)\,d\nu = 0$. -/
theorem thermal_equilibrium_of_lq
    {κ a_s β tildeB lognDeriv : ℝ → ℝ} {tildeI tildeQ dIdz : ℝ → ℝ → ℝ}
    (hI_cont : ∀ ν ∈ Set.Ioi (0 : ℝ), ContinuousOn (tildeI ν) (Set.Icc (-1) 1))
    (hI_diff : ∀ ν ∈ Set.Ioi (0 : ℝ),
      ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (tildeI ν) μ)
    (hI_deriv_int : ∀ ν ∈ Set.Ioi (0 : ℝ),
      IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * tildeI ν μ)) volume (-1) 1)
    (h_lq : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIdz ν μ + lognDeriv ν * deriv (fun m ↦ (1 - m ^ 2) * tildeI ν m) μ +
        κ ν * tildeI ν μ =
        iqSource (κ ν) (a_s ν) (β ν) (tildeB ν) (tildeI ν) (tildeQ ν) μ 0)
    (h_flux : ∫ ν in Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, μ * dIdz ν μ) = 0) :
    ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν) (a_s ν) *
        (tildeB ν - (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, tildeI ν μ) = 0 := by
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ ?_).trans h_flux
  exact (flux_deriv_eq_of_lq (hI_cont ν hν) (hI_diff ν hν)
    (hI_deriv_int ν hν) (h_lq ν hν)).symm

/-- Thermal equilibrium lemma for `\eqref{lllreq}` (Section 3, L288-296): when the radiative
flux divergence vanishes for $\tilde{I} = \tilde{I}_l + \tilde{I}_r$,
$\int_{\mathbb{R}_+} \kappa_a(\tilde{B}_\nu -
\frac{1}{2}\int_{-1}^1 (\tilde{I}_l + \tilde{I}_r)\,d\mu)\,d\nu = 0$. -/
theorem thermal_equilibrium_of_lllreq
    {κ a_s β tildeB lognDeriv : ℝ → ℝ} {Il Ir dIldz dIrdz : ℝ → ℝ → ℝ}
    (hIl_cont : ∀ ν ∈ Set.Ioi (0 : ℝ), ContinuousOn (Il ν) (Set.Icc (-1) 1))
    (hIr_cont : ∀ ν ∈ Set.Ioi (0 : ℝ), ContinuousOn (Ir ν) (Set.Icc (-1) 1))
    (hIl_diff : ∀ ν ∈ Set.Ioi (0 : ℝ),
      ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (Il ν) μ)
    (hIr_diff : ∀ ν ∈ Set.Ioi (0 : ℝ),
      ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (Ir ν) μ)
    (hIl_deriv_int : ∀ ν ∈ Set.Ioi (0 : ℝ),
      IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * Il ν μ)) volume (-1) 1)
    (hIr_deriv_int : ∀ ν ∈ Set.Ioi (0 : ℝ),
      IntervalIntegrable (deriv (fun μ ↦ (1 - μ ^ 2) * Ir ν μ)) volume (-1) 1)
    (h_l : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIldz ν μ + lognDeriv ν * deriv (fun m ↦ (1 - m ^ 2) * Il ν m) μ +
        κ ν * Il ν μ =
        ilIrSource (κ ν) (a_s ν) (β ν) (tildeB ν) (Il ν) (Ir ν) μ 0)
    (h_r : ∀ ν ∈ Set.Ioi (0 : ℝ), ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
      μ * dIrdz ν μ + lognDeriv ν * deriv (fun m ↦ (1 - m ^ 2) * Ir ν m) μ +
        κ ν * Ir ν μ =
        ilIrSource (κ ν) (a_s ν) (β ν) (tildeB ν) (Il ν) (Ir ν) μ 1)
    (h_flux : ∫ ν in Set.Ioi (0 : ℝ),
      (1 / 2 : ℝ) * (∫ μ in (-1 : ℝ)..1, μ * (dIldz ν μ + dIrdz ν μ)) = 0) :
    ∫ ν in Set.Ioi (0 : ℝ), absorptionCoeff (κ ν) (a_s ν) *
        (tildeB ν - (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, (Il ν μ + Ir ν μ)) = 0 := by
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun ν hν ↦ ?_).trans h_flux
  exact (flux_deriv_eq_of_lllreq (hIl_cont ν hν) (hIr_cont ν hν) (hIl_diff ν hν)
    (hIr_diff ν hν) (hIl_deriv_int ν hν) (hIr_deriv_int ν hν) (h_l ν hν) (h_r ν hν)).symm

end
end Papers.arxiv_2407_02108
end
