module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_01271.MobiusTransformations
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEMeasurableOrder
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spherical Kernel Integrals and Forelli–Rudin Asymptotics

Formalizes the spherical kernel bounds and Forelli–Rudin / Stoll Ahlfors-bracket trichotomy from
M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher
dimensions"* (`arXiv:2410.01271v1`), proved unconditionally under standard Lean axioms
(`main.tex`, L979–1056), together with counterexamples for the
three formalization notes (`Prop3`, `prop3a`, `ocrna1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology Interval

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Spherical integrals and master zonal trichotomy -/

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-- Canonical north-pole unit vector $e_n \in \mathbb{S}^{n-1} \subset \mathbb{R}^n$ (`n ≥ 1`). -/
def unitLast (n : ℕ) [NeZero n] : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]; exact norm_euclideanSpace_single_one _⟩

/-- Definitional formula for `unitLast`. -/
theorem unitLast_def (n : ℕ) [NeZero n] :
    unitLast n = ⟨EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ),
      by rw [mem_sphere_zero_iff_norm]; exact norm_euclideanSpace_single_one _⟩ := by rfl

/-- Underlying vector of `unitLast`. -/
@[simp] theorem coe_unitLast (n : ℕ) [NeZero n] :
    ((unitLast n : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) =
      EuclideanSpace.single ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ (1 : ℝ) := by rfl

/-- Normalized spherical modulus integral
$I_\omega(x) = \int_{\mathbb{S}^{n-1}} \omega(\|e - t\|) / \|x - t\|^n\,d\sigma(t)$. -/
def sphereModulusIntegral {n : ℕ} (ω : ℝ → ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ω ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ /
      ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ n ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional equation for `sphereModulusIntegral`. -/
theorem sphereModulusIntegral_def {n : ℕ} (ω : ℝ → ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    sphereModulusIntegral ω e x = ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ω ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ /
        ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ n
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- Normalized spherical power integral
$I_\alpha(x) = \int_{\mathbb{S}^{n-1}} \|e - t\|^\alpha / \|x - t\|^n\,d\sigma(t)$. -/
def spherePowerIntegral {n : ℕ} (α : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ ^ α /
      ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ n ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional equation for `spherePowerIntegral`. -/
theorem spherePowerIntegral_def {n : ℕ} (α : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    spherePowerIntegral α e x = ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ ^ α /
        ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ n
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rfl

/-- `spherePowerIntegral` is `sphereModulusIntegral` with $\omega(s) = s^\alpha$. -/
theorem spherePowerIntegral_eq_modulus {n : ℕ} (α : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    spherePowerIntegral α e x = sphereModulusIntegral (fun s ↦ s ^ α) e x := by rfl

/-- Normalized shifted-exponent spherical power integral
$J_\alpha^\beta(x) = \int_{\mathbb{S}^{n-1}} \|e - t\|^\beta / \|x - t\|^{n+\alpha}\,d\sigma(t)$. -/
def shiftedSpherePowerIntegral {n : ℕ} (α β : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ ^ β /
      ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + α)
    ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional equation for `shiftedSpherePowerIntegral`. -/
theorem shiftedSpherePowerIntegral_def {n : ℕ} (α β : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (x : EuclideanSpace ℝ (Fin n)) :
    shiftedSpherePowerIntegral α β e x = ∫ t : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      ‖(e : EuclideanSpace ℝ (Fin n)) - (t : EuclideanSpace ℝ (Fin n))‖ ^ β /
        ‖x - (t : EuclideanSpace ℝ (Fin n))‖ ^ ((n : ℝ) + α)
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by rfl

private lemma isFiniteMeasure_toSphere (m : ℕ) :
    IsFiniteMeasure (volume : Measure (Euc (m + 1))).toSphere :=
  ⟨by rw [MvPolynomial.toSphere_volume_fin_succ_univ]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_uniformSphereMeasure_eq_inv_smul_toSphere {n : ℕ} (hn : 1 ≤ n)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : sphere (0 : Euc n) 1 → G) :
    ∫ t, g t ∂uniformSphereMeasure (Euc n) =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ • ∫ t, g t ∂(volume : Measure (Euc n)).toSphere := by
  cases n with
  | zero => omega
  | succ m =>
    have hpos := TauCeti.roundSphereVolume_pos m
    rw [MvPolynomial.toSphere_volume_fin_succ_eq_smul_uniformSphereMeasure m, integral_smul_measure,
      ENNReal.toReal_ofReal hpos.le, smul_smul, Nat.succ_sub_one, inv_mul_cancel₀ hpos.ne',
      one_smul]

private lemma norm_sub_unit_mem_Icc {n : ℕ} (e t : sphere (0 : Euc n) 1) :
    ‖(e : Euc n) - (t : Euc n)‖ ∈ Icc (0 : ℝ) 2 :=
  ⟨norm_nonneg _, (norm_sub_le _ _).trans
    (by rw [norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere t]; norm_num)⟩

private lemma norm_sub_unit_eq_sqrt {n : ℕ} (e t : sphere (0 : Euc n) 1) :
    ‖(e : Euc n) - (t : Euc n)‖ = Real.sqrt (2 * (1 - inner ℝ (e : Euc n) (t : Euc n))) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, norm_eq_of_mem_sphere e,
    norm_eq_of_mem_sphere t]; congr 1; ring

private lemma norm_smul_unit_sub_sq {n : ℕ} (r : ℝ) (e t : sphere (0 : Euc n) 1) :
    ‖r • (e : Euc n) - (t : Euc n)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * inner ℝ (e : Euc n) (t : Euc n) := by
  rw [norm_sub_sq_real, norm_smul, norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere t,
    real_inner_smul_left, Real.norm_eq_abs, mul_one, sq_abs]; ring

private lemma norm_smul_unit_sub_ge {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (e t : sphere (0 : Euc n) 1) :
    1 - r ≤ ‖r • (e : Euc n) - (t : Euc n)‖ := by
  have htri := norm_sub_norm_le (t : Euc n) (r • (e : Euc n))
  rw [norm_sub_rev, norm_eq_of_mem_sphere t, norm_smul, norm_eq_of_mem_sphere e,
    Real.norm_of_nonneg hr, mul_one] at htri; linarith

private lemma inner_unit_mem_Icc {n : ℕ} (e t : sphere (0 : Euc n) 1) :
    inner ℝ (e : Euc n) (t : Euc n) ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (e : Euc n) (t : Euc n)
  rw [norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere t, mul_one] at h; exact abs_le.mp h

private lemma exists_mem_Ioo_neg_log_ge (M : ℝ) :
    ∃ r ∈ Ioo (1 / 2 : ℝ) 1, max 1 M = -Real.log (1 - r) := by
  let L := max 1 M
  refine ⟨1 - Real.exp (-L), ⟨?_, by linarith [Real.exp_pos (-L)]⟩,
    by rw [show 1 - (1 - Real.exp (-L)) = Real.exp (-L) by ring, Real.log_exp, neg_neg]⟩
  have h1 : Real.exp (-L) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith [le_max_left 1 M])
  have h2 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num), one_div, inv_inv]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  linarith

private lemma uIcc_sub (a b c d : ℝ) (hab : a ≤ b) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
    uIcc c d ⊆ uIcc a b :=
  uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])

private lemma intervalIntegrable_jacobi_of_continuousOn {m : ℕ} (hm : 1 ≤ m) {K : ℝ → ℝ}
    (hK : ContinuousOn K (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (fun s : ℝ ↦ K s * (1 - s ^ 2) ^ (((m : ℝ) - 2) / 2)) volume (-1) 1 := by
  let ξ := unitLast (m + 1); have := isFiniteMeasure_toSphere m
  have hcont : Continuous (fun η : sphere (0 : Euc (m + 1)) 1 ↦
      K (inner ℝ (ξ : Euc (m + 1)) (η : Euc (m + 1)))) :=
    hK.comp_continuous (continuous_const.inner continuous_subtype_val) (inner_unit_mem_Icc ξ)
  exact (MvPolynomial.integrable_toSphere_comp_inner_iff hm ξ
    ((hK.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mp
    (integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ))

private lemma rpow_pinch_of_mem_Icc (a b : ℝ) {x : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b) (p : ℝ) :
    min (a ^ p) (b ^ p) ≤ x ^ p ∧ x ^ p ≤ max (a ^ p) (b ^ p) := by
  have hxp : 0 < x := ha.trans_le hx.1
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1 hp),
      (Real.rpow_le_rpow hxp.le hx.2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hxp hx.2 hp.le),
      (Real.rpow_le_rpow_of_nonpos ha hx.1 hp.le).trans (le_max_left _ _)⟩

private lemma jacobi_neg_half_integral_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ (((m : ℝ) - 2) / 2) := by
  let ν : ℝ := ((m : ℝ) - 2) / 2
  have hint := intervalIntegrable_jacobi_of_continuousOn hm
    (K := fun _ ↦ (1 : ℝ)) continuousOn_const
  simp only [one_mul] at hint
  have hsymm : (∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ ν) = ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ ν := by
    have h := (intervalIntegral.integral_comp_neg (fun s : ℝ ↦ (1 - s ^ 2) ^ ν)
      (a := -1) (b := 0)).symm
    simp only [neg_sq, neg_zero, neg_neg] at h; exact h
  have h1 := uIcc_sub (-1) 1 (-1) 0 (by norm_num) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h2 := uIcc_sub (-1) 1 0 1 (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set h1) (hint.mono_set h2)
  have htot := MvPolynomial.integral_toSphere_comp_inner hm (unitLast (m + 1))
    (K := fun _ ↦ (1 : ℝ)) (by simpa only [one_mul] using hint)
  simp only [integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ, smul_eq_mul,
    mul_one, one_mul] at htot
  nlinarith [TauCeti.roundSphereVolume_pos m, TauCeti.roundSphereVolume_pos (m - 1)]

/-- Master zonal spherical kernel integral
$\int_{\mathbb{S}^m} \|e - t\|^\beta (1 + \tau^2 - 2\tau\langle e, t\rangle)^{-p/2}\,dS(t)$
with respect to unnormalized surface measure on $\mathbb{S}^m \subset \mathbb{R}^{m+1}$. -/
def zonalKernelIntegral (m : ℕ) (β p : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (τ : ℝ) : ℝ :=
  ∫ t : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    ‖(e : EuclideanSpace ℝ (Fin (m + 1))) - (t : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ β *
      (1 + τ ^ 2 - 2 * τ *
        inner ℝ (e : EuclideanSpace ℝ (Fin (m + 1))) (t : EuclideanSpace ℝ (Fin (m + 1)))) ^
        (-p / 2)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere

/-- Definitional equation for `zonalKernelIntegral`. -/
theorem zonalKernelIntegral_def (m : ℕ) (β p : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (τ : ℝ) :
    zonalKernelIntegral m β p e τ =
      ∫ t : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        ‖(e : EuclideanSpace ℝ (Fin (m + 1))) - (t : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ β *
          (1 + τ ^ 2 - 2 * τ *
            inner ℝ (e : EuclideanSpace ℝ (Fin (m + 1))) (t : EuclideanSpace ℝ (Fin (m + 1)))) ^
            (-p / 2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by rfl

/-- Reduction of `zonalKernelIntegral` to a one-dimensional weighted integral over $[-1, 1]$ via
the Funk–Hecke / slice formula. -/
theorem zonalKernelIntegral_eq_one_dim {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β) (p : ℝ)
    (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    zonalKernelIntegral m β p e τ = TauCeti.roundSphereVolume (m - 1) *
      ∫ s in (-1 : ℝ)..1, (2 * (1 - s)) ^ (β / 2) * (1 + τ ^ 2 - 2 * τ * s) ^ (-p / 2) *
        (1 - s ^ 2) ^ (((m : ℝ) - 2) / 2) := by
  let K : ℝ → ℝ := fun s ↦ (2 * (1 - s)) ^ (β / 2) * (1 + τ ^ 2 - 2 * τ * s) ^ (-p / 2)
  have hK : ContinuousOn K (Icc (-1 : ℝ) 1) :=
    (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)).mul
      (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
        Or.inl (by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ.2), hτ.1, hs.2]))
  have hcongr : ∀ t : sphere (0 : Euc (m + 1)) 1,
      ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ β *
        (1 + τ ^ 2 - 2 * τ * inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1))) ^ (-p / 2) =
      K (inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1))) := fun t ↦ by
    have hnn : 0 ≤ 2 * (1 - inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1))) := by
      linarith [(inner_unit_mem_Icc e t).2]
    rw [norm_sub_unit_eq_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn,
      show (1 : ℝ) / 2 * β = β / 2 by ring]
  simp only [zonalKernelIntegral, hcongr]
  exact MvPolynomial.integral_toSphere_comp_inner hm e
    (intervalIntegrable_jacobi_of_continuousOn hm hK)

private lemma zonalKernel_intervalIntegrable {q p τ a b : ℝ} (hq : -1 < q)
    (hτ : τ ∈ Ico (0 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2)) volume a b := by
  have hden : ContinuousOn (fun u : ℝ ↦ ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.rpow_const (by fun_prop) fun u hu ↦
      Or.inl (by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ.2), hu.1, ha, hτ.1])
  simpa only [mul_comm (_ ^ q)] using
    (intervalIntegral.intervalIntegrable_rpow' hq).continuousOn_mul hden

private lemma zonal1D_nonneg (q p : ℝ) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) :
    0 ≤ ∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2) :=
  intervalIntegral.integral_nonneg zero_le_one fun u hu ↦ mul_nonneg (Real.rpow_nonneg hu.1 _)
    (Real.rpow_nonneg (by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ.2), hτ.1, hu.1]) _)

private lemma zonal1D_pinch_near {q p τ : ℝ} (hq : -1 < q) (hτ : τ ∈ Ico (1 / 2 : ℝ) 1) :
    min 1 ((3 : ℝ) ^ (-p / 2)) *
        ((1 - τ) ^ (2 * q + 2 - p) / (q + 1) + ∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2)) ≤
      ∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2) ∧
    (∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2)) ≤
      max 1 ((3 : ℝ) ^ (-p / 2)) *
        ((1 - τ) ^ (2 * q + 2 - p) / (q + 1) + ∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2)) := by
  set δ := 1 - τ; have hτ01 : τ ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
  have hδ : 0 < δ := sub_pos.mpr hτ.2; have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hδ2_lt1 : δ ^ 2 < 1 := by dsimp [δ]; nlinarith [hτ.1, hτ.2]
  have hq1 : 0 < q + 1 := by linarith
  have hg1 := zonalKernel_intervalIntegrable (p := p) hq hτ01 le_rfl hδ2.le
  have hg2 := zonalKernel_intervalIntegrable (p := p) hq hτ01 hδ2.le hδ2_lt1.le
  change _ ≤ ∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2) ∧ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hint_uq : ∫ u in (0 : ℝ)..(δ ^ 2), u ^ q = δ ^ (2 * q + 2) / (q + 1) := by
    rw [integral_rpow (Or.inl hq), Real.zero_rpow hq1.ne', sub_zero,
      show δ ^ 2 = δ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hδ.le,
      show (2 : ℝ) * (q + 1) = 2 * q + 2 by ring]
  have hexp : δ ^ (-p) * (δ ^ (2 * q + 2) / (q + 1)) = δ ^ (2 * q + 2 - p) / (q + 1) := by
    rw [← mul_div_assoc, ← Real.rpow_add hδ]; congr 2; ring
  have hpt1 : ∀ u ∈ Icc (0 : ℝ) (δ ^ 2),
      min 1 ((3 : ℝ) ^ (-p / 2)) * δ ^ (-p) * u ^ q ≤ u ^ q * (δ ^ 2 + 2 * τ * u) ^ (-p / 2) ∧
      u ^ q * (δ ^ 2 + 2 * τ * u) ^ (-p / 2) ≤ max 1 ((3 : ℝ) ^ (-p / 2)) * δ ^ (-p) * u ^ q := by
    intro u hu; have h2τ : 0 ≤ 2 * τ := by linarith [hτ.1]
    have hmem : 1 + 2 * τ * u / δ ^ 2 ∈ Icc (1 : ℝ) 3 :=
      ⟨by linarith [div_nonneg (mul_nonneg h2τ hu.1) hδ2.le], by
        linarith [(div_le_iff₀ hδ2).mpr
          (by nlinarith [hu.2, hτ.1, hτ.2] : 2 * τ * u ≤ 2 * δ ^ 2)]⟩
    have hp := rpow_pinch_of_mem_Icc 1 3 one_pos hmem (-p / 2); rw [Real.one_rpow] at hp
    have hd2p : (δ ^ 2) ^ (-p / 2) = δ ^ (-p) := by
      rw [show δ ^ 2 = δ ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hδ.le]; congr 1; ring
    rw [show δ ^ 2 + 2 * τ * u = δ ^ 2 * (1 + 2 * τ * u / δ ^ 2) by field_simp [hδ2.ne'],
      Real.mul_rpow hδ2.le (by linarith [hmem.1]), hd2p]
    have hnn := mul_nonneg (Real.rpow_nonneg hu.1 q) (Real.rpow_nonneg hδ.le (-p))
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hp.1 hnn],
      by nlinarith [mul_le_mul_of_nonneg_left hp.2 hnn]⟩
  have h1_lo := intervalIntegral.integral_mono_on hδ2.le
    ((intervalIntegral.intervalIntegrable_rpow' hq).const_mul
      (min 1 ((3 : ℝ) ^ (-p / 2)) * δ ^ (-p)))
    hg1 fun u hu ↦ (hpt1 u hu).1
  have h1_hi := intervalIntegral.integral_mono_on hδ2.le hg1
    ((intervalIntegral.intervalIntegrable_rpow' hq).const_mul
      (max 1 ((3 : ℝ) ^ (-p / 2)) * δ ^ (-p)))
    fun u hu ↦ (hpt1 u hu).2
  rw [intervalIntegral.integral_const_mul, hint_uq, mul_assoc, hexp] at h1_lo h1_hi
  have hγ_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (q - p / 2)) volume (δ ^ 2) 1 :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 ↦ by
      rw [uIcc_of_le hδ2_lt1.le] at h0; linarith [h0.1])
  have hpt2 : ∀ u ∈ Icc (δ ^ 2) 1,
      min 1 ((3 : ℝ) ^ (-p / 2)) * u ^ (q - p / 2) ≤ u ^ q * (δ ^ 2 + 2 * τ * u) ^ (-p / 2) ∧
      u ^ q * (δ ^ 2 + 2 * τ * u) ^ (-p / 2) ≤ max 1 ((3 : ℝ) ^ (-p / 2)) * u ^ (q - p / 2) := by
    intro u hu; have hu_pos : 0 < u := hδ2.trans_le hu.1
    have hmem : (δ ^ 2 + 2 * τ * u) / u ∈ Icc (1 : ℝ) 3 :=
      ⟨(le_div_iff₀ hu_pos).mpr (by nlinarith [hτ.1, hu_pos, sq_nonneg δ]),
        (div_le_iff₀ hu_pos).mpr (by nlinarith [hu.1, hu_pos, hτ.2])⟩
    have hp := rpow_pinch_of_mem_Icc 1 3 one_pos hmem (-p / 2); rw [Real.one_rpow] at hp
    rw [show δ ^ 2 + 2 * τ * u = u * ((δ ^ 2 + 2 * τ * u) / u) by field_simp [hu_pos.ne'],
      Real.mul_rpow hu_pos.le (by linarith [hmem.1]), ← mul_assoc, ← Real.rpow_add hu_pos,
      show q + -p / 2 = q - p / 2 by ring]
    have hun := Real.rpow_nonneg hu_pos.le (q - p / 2)
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hp.1 hun],
      by nlinarith [mul_le_mul_of_nonneg_left hp.2 hun]⟩
  have h2_lo := intervalIntegral.integral_mono_on hδ2_lt1.le (hγ_int.const_mul _) hg2
    fun u hu ↦ (hpt2 u hu).1
  have h2_hi := intervalIntegral.integral_mono_on hδ2_lt1.le hg2 (hγ_int.const_mul _)
    fun u hu ↦ (hpt2 u hu).2
  rw [intervalIntegral.integral_const_mul] at h2_lo h2_hi; exact ⟨by linarith, by linarith⟩

private lemma zonalKernelIntegral_master_pinch {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β) (p : ℝ) :
    ∃ A₁ > 0, ∃ M > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      (∀ (e : sphere (0 : Euc (m + 1)) 1), ∀ τ ∈ Ico (0 : ℝ) 1,
        A₁ ≤ zonalKernelIntegral m β p e τ) ∧
      (∀ (e : sphere (0 : Euc (m + 1)) 1), ∀ τ ∈ Icc (0 : ℝ) (1 / 2),
        zonalKernelIntegral m β p e τ ≤ M) ∧
      (∀ (e : sphere (0 : Euc (m + 1)) 1), ∀ τ ∈ Ico (1 / 2 : ℝ) 1,
        let S := (1 - τ) ^ ((m : ℝ) + β - p) / (((m : ℝ) - 2 + β) / 2 + 1) +
          ∫ u in ((1 - τ) ^ 2)..1, u ^ (((m : ℝ) - 2 + β) / 2 - p / 2)
        A₁ + C₁ * S ≤ zonalKernelIntegral m β p e τ ∧
          zonalKernelIntegral m β p e τ ≤ M + C₂ * S) := by
  let ν : ℝ := ((m : ℝ) - 2) / 2; let q : ℝ := ((m : ℝ) - 2 + β) / 2
  have hq : -1 < q := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; dsimp [q]; linarith
  have hq1 : 0 < q + 1 := by linarith
  have hneg_pos := jacobi_neg_half_integral_pos hm; have hω := TauCeti.roundSphereVolume_pos (m - 1)
  let w_neg := ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ ν
  let n_lo := (2 : ℝ) ^ (β / 2) * min 1 ((4 : ℝ) ^ (-p / 2))
  let n_hi := (2 : ℝ) ^ β * max 1 ((4 : ℝ) ^ (-p / 2))
  let p_lo := (2 : ℝ) ^ (β / 2) * min 1 ((2 : ℝ) ^ ν)
  let p_hi := (2 : ℝ) ^ (β / 2) * max 1 ((2 : ℝ) ^ ν)
  have hn_lo : 0 < n_lo := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _))
  have hn_hi : 0 < n_hi := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hp_lo : 0 < p_lo := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (lt_min one_pos (Real.rpow_pos_of_pos two_pos _))
  have hp_hi : 0 < p_hi := mul_pos (Real.rpow_pos_of_pos two_pos _)
    (lt_of_lt_of_le one_pos (le_max_left _ _))
  let A₁ := TauCeti.roundSphereVolume (m - 1) * (n_lo * w_neg)
  let A₂ := TauCeti.roundSphereVolume (m - 1) * (n_hi * w_neg)
  let B₁ := TauCeti.roundSphereVolume (m - 1) * p_lo
  let B₂ := TauCeti.roundSphereVolume (m - 1) * p_hi
  have hall : ∀ (e : sphere (0 : Euc (m + 1)) 1), ∀ τ ∈ Ico (0 : ℝ) 1,
      A₁ + B₁ * ∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2) ≤
        zonalKernelIntegral m β p e τ ∧
      zonalKernelIntegral m β p e τ ≤
        A₂ + B₂ * ∫ u in (0 : ℝ)..1, u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2) := by
    intro e τ hτ; rw [zonalKernelIntegral_eq_one_dim hm hβ p e hτ]
    let F : ℝ → ℝ := fun s ↦
      (2 * (1 - s)) ^ (β / 2) * (1 + τ ^ 2 - 2 * τ * s) ^ (-p / 2) * (1 - s ^ 2) ^ ν
    have hint_F : IntervalIntegrable F volume (-1) 1 :=
      intervalIntegrable_jacobi_of_continuousOn hm
        ((ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by linarith)).mul
          (ContinuousOn.rpow_const (by fun_prop) fun s hs ↦
            Or.inl (by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ.2), hτ.1, hs.2])))
    have hsub1 := uIcc_sub (-1) 1 (-1) 0 (by norm_num)
      ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hsub2 := uIcc_sub (-1) 1 0 1 (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    have hF_neg := hint_F.mono_set hsub1; have hF_pos := hint_F.mono_set hsub2
    have hj_neg : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ ν) volume (-1) 0 := by
      simpa only [one_mul] using (intervalIntegrable_jacobi_of_continuousOn hm
        (K := fun _ ↦ (1 : ℝ)) continuousOn_const).mono_set hsub1
    rw [← intervalIntegral.integral_add_adjacent_intervals hF_neg hF_pos]
    have h_neg : n_lo * w_neg ≤ ∫ s in (-1 : ℝ)..0, F s ∧
        (∫ s in (-1 : ℝ)..0, F s) ≤ n_hi * w_neg := by
      have hpt : ∀ s ∈ Icc (-1 : ℝ) 0,
          n_lo ≤ (2 * (1 - s)) ^ (β / 2) * (1 + τ ^ 2 - 2 * τ * s) ^ (-p / 2) ∧
          (2 * (1 - s)) ^ (β / 2) * (1 + τ ^ 2 - 2 * τ * s) ^ (-p / 2) ≤ n_hi := fun s hs ↦ by
        have hp := rpow_pinch_of_mem_Icc 1 4 one_pos (x := 1 + τ ^ 2 - 2 * τ * s)
          ⟨by nlinarith [hτ.1, hs.2], by nlinarith [hτ.1, hτ.2, hs.1, hs.2]⟩ (-p / 2)
        rw [Real.one_rpow] at hp
        have hb_lo : (2 : ℝ) ^ (β / 2) ≤ (2 * (1 - s)) ^ (β / 2) :=
          Real.rpow_le_rpow two_pos.le (by linarith [hs.2]) (by linarith)
        have hb_hi : (2 * (1 - s)) ^ (β / 2) ≤ (2 : ℝ) ^ β :=
          (Real.rpow_le_rpow (y := 4) (by linarith [hs.2]) (by linarith [hs.1])
            (by linarith)).trans_eq (by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
              ring_nf)
        exact ⟨mul_le_mul hb_lo hp.1 (le_min zero_le_one (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg (by linarith [hs.2]) _),
          mul_le_mul hb_hi hp.2 (Real.rpow_nonneg (by nlinarith [hτ.1, hs.2]) _)
            (Real.rpow_nonneg two_pos.le _)⟩
      refine ⟨?_, ?_⟩ <;> (dsimp only [w_neg]; rw [← intervalIntegral.integral_const_mul])
      · exact intervalIntegral.integral_mono_on (by norm_num) (hj_neg.const_mul _) hF_neg
          fun s hs ↦ mul_le_mul_of_nonneg_right (hpt s hs).1
            (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
      · exact intervalIntegral.integral_mono_on (by norm_num) hF_neg (hj_neg.const_mul _)
          fun s hs ↦ mul_le_mul_of_nonneg_right (hpt s hs).2
            (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
    have hsub : (∫ s in (0 : ℝ)..1, F s) = ∫ u in (0 : ℝ)..1, F (1 - u) := by
      rw [intervalIntegral.integral_comp_sub_left]; norm_num
    let g : ℝ → ℝ := fun u ↦ u ^ q * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2)
    have hg_int := zonalKernel_intervalIntegrable (p := p) hq hτ le_rfl zero_le_one
    have hint_Fu : IntervalIntegrable (fun u ↦ F (1 - u)) volume 0 1 := by
      have := (hF_pos.comp_sub_left (1 : ℝ)).symm; norm_num at this; exact this
    have h_pos : p_lo * ∫ u in (0 : ℝ)..1, g u ≤ ∫ u in (0 : ℝ)..1, F (1 - u) ∧
        (∫ u in (0 : ℝ)..1, F (1 - u)) ≤ p_hi * ∫ u in (0 : ℝ)..1, g u := by
      have hae : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
          p_lo * g u ≤ F (1 - u) ∧ F (1 - u) ≤ p_hi * g u := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have hp2u := rpow_pinch_of_mem_Icc 1 2 one_pos (x := 2 - u)
          ⟨by linarith [hu.2], by linarith [hu.1]⟩ ν; rw [Real.one_rpow] at hp2u
        have hid : F (1 - u) = ((2 : ℝ) ^ (β / 2) * (2 - u) ^ ν) * g u := by
          dsimp only [F, g]
          rw [show 1 - (1 - u) = u by ring,
            show 1 + τ ^ 2 - 2 * τ * (1 - u) = (1 - τ) ^ 2 + 2 * τ * u by ring,
            show 1 - (1 - u) ^ 2 = u * (2 - u) by ring,
            Real.mul_rpow two_pos.le hu.1.le, Real.mul_rpow hu.1.le (by linarith [hu.2])]
          have hpow : u ^ (β / 2) * u ^ ν = u ^ q := by
            rw [← Real.rpow_add hu.1]; congr 1; dsimp only [q, ν]; ring
          linear_combination
            ((2 : ℝ) ^ (β / 2) * (2 - u) ^ ν * ((1 - τ) ^ 2 + 2 * τ * u) ^ (-p / 2)) * hpow
        have hg_nn : 0 ≤ g u := mul_nonneg (Real.rpow_nonneg hu.1.le _)
          (Real.rpow_nonneg (by nlinarith [sq_pos_of_pos (sub_pos.mpr hτ.2), hτ.1, hu.1]) _)
        rw [hid]
        exact ⟨mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp2u.1 (Real.rpow_nonneg two_pos.le _)) hg_nn,
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp2u.2 (Real.rpow_nonneg two_pos.le _)) hg_nn⟩
      refine ⟨?_, ?_⟩ <;> rw [← intervalIntegral.integral_const_mul]
      · exact intervalIntegral.integral_mono_ae_restrict zero_le_one (hg_int.const_mul _) hint_Fu
          (hae.mono fun _ h ↦ h.1)
      · exact intervalIntegral.integral_mono_ae_restrict zero_le_one hint_Fu (hg_int.const_mul _)
          (hae.mono fun _ h ↦ h.2)
    rw [hsub]; dsimp only [A₁, A₂, B₁, B₂]
    constructor <;> nlinarith [h_neg.1, h_neg.2, h_pos.1, h_pos.2, hω]
  let d_lo := min 1 ((3 : ℝ) ^ (-p / 2)); let d_hi := max 1 ((3 : ℝ) ^ (-p / 2))
  let M := A₂ + B₂ * (max ((1 / 4 : ℝ) ^ (-p / 2)) ((9 / 4 : ℝ) ^ (-p / 2)) / (q + 1))
  have hd_lo : 0 < d_lo := lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hd_hi : 0 < d_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax4 : 0 < max ((1 / 4 : ℝ) ^ (-p / 2)) ((9 / 4 : ℝ) ^ (-p / 2)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hA₁ : 0 < A₁ := by positivity
  have hA₂ : 0 < A₂ := by positivity
  refine ⟨A₁, hA₁, M, by positivity, B₁ * d_lo, by positivity, B₂ * d_hi, by positivity,
    fun e τ hτ ↦ by nlinarith [(hall e τ hτ).1, hB₁, zonal1D_nonneg q p hτ],
    fun e τ hτ ↦ ?_, fun e τ hτ ↦ ?_⟩
  · have hτ01 : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
    have hint_uq : ∫ u in (0 : ℝ)..1, u ^ q = 1 / (q + 1) := by
      rw [integral_rpow (Or.inl hq), Real.one_rpow, Real.zero_rpow hq1.ne', sub_zero]
    have hle := intervalIntegral.integral_mono_on zero_le_one
      (zonalKernel_intervalIntegrable hq hτ01 le_rfl zero_le_one)
      ((intervalIntegral.intervalIntegrable_rpow' hq).const_mul
        (max ((1 / 4 : ℝ) ^ (-p / 2)) ((9 / 4 : ℝ) ^ (-p / 2)))) fun u hu ↦ by
      have hp := rpow_pinch_of_mem_Icc (1 / 4) (9 / 4) (by norm_num) (x := (1 - τ) ^ 2 + 2 * τ * u)
        ⟨by nlinarith [hτ.1, hτ.2, hu.1], by nlinarith [hτ.1, hτ.2, hu.2]⟩ (-p / 2)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hp.2 (Real.rpow_nonneg hu.1 _)
    rw [intervalIntegral.integral_const_mul, hint_uq, mul_one_div] at hle
    dsimp only [M]; nlinarith [(hall e τ hτ01).2, hB₂, hle]
  · obtain ⟨hl, hu⟩ := hall e τ ⟨by linarith [hτ.1], hτ.2⟩
    obtain ⟨hJ_lo, hJ_hi⟩ := zonal1D_pinch_near (p := p) hq hτ
    rw [show 2 * q + 2 - p = (m : ℝ) + β - p by dsimp [q]; ring] at hJ_lo hJ_hi
    have hA2M : A₂ ≤ M := by dsimp [M]; linarith [mul_nonneg hB₂.le (div_nonneg hmax4.le hq1.le)]
    exact ⟨by nlinarith [hl, hB₁, hJ_lo], by nlinarith [hu, hB₂, hJ_hi, hA2M]⟩

/-- Supercritical regime ($m + \beta - p < 0$): `zonalKernelIntegral` has two-sided power bounds
of order $(1 - \tau)^{m + \beta - p}$ uniformly on $\mathbb{S}^m \times [0, 1)$. -/
theorem zonalKernelIntegral_supercritical {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β)
    {p : ℝ} (hp : (m : ℝ) + β - p < 0) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ∀ τ ∈ Ico (0 : ℝ) 1,
        c₁ * (1 - τ) ^ ((m : ℝ) + β - p) ≤ zonalKernelIntegral m β p e τ ∧
          zonalKernelIntegral m β p e τ ≤ c₂ * (1 - τ) ^ ((m : ℝ) + β - p) := by
  let κ : ℝ := (m : ℝ) + β - p; let q : ℝ := ((m : ℝ) - 2 + β) / 2
  have hq1 : 0 < q + 1 := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; dsimp [q]; linarith
  have hneg : 0 < -(q - p / 2 + 1) := by dsimp [q]; linarith
  obtain ⟨A₁, hA₁, M, hM, C₁, hC₁, C₂, hC₂, hall_lo, hhalf, hnear⟩ :=
    zonalKernelIntegral_master_pinch hm hβ p
  let c₁ := min (A₁ * (1 / 2 : ℝ) ^ (-κ)) (C₁ / (q + 1))
  let c₂ := M + C₂ * (1 / (q + 1) + 1 / (-(q - p / 2 + 1)))
  refine ⟨c₁, lt_min (mul_pos hA₁ (Real.rpow_pos_of_pos (by norm_num) _)) (by positivity),
    c₂, by positivity, fun e τ hτ ↦ ?_⟩
  have hδ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h1_le : (1 : ℝ) ≤ (1 - τ) ^ κ :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ (by linarith [hτ.1]) hp.le
  rcases le_or_gt τ (1 / 2) with hτ2 | hτ2
  · have hle_half : (1 - τ) ^ κ ≤ (1 / 2 : ℝ) ^ κ :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) hp.le
    have hM_le : M ≤ c₂ := by
      have : 0 ≤ C₂ * (1 / (q + 1) + 1 / (-(q - p / 2 + 1))) := by positivity
      dsimp [c₂]; linarith
    refine ⟨?_, (hhalf e τ ⟨hτ.1, hτ2⟩).trans (by nlinarith [hM_le, h1_le, hM])⟩
    calc c₁ * (1 - τ) ^ κ ≤ A₁ * (1 / 2 : ℝ) ^ (-κ) * (1 / 2 : ℝ) ^ κ :=
          mul_le_mul (min_le_left _ _) hle_half (Real.rpow_nonneg hδ.le _) (by positivity)
      _ = A₁ := by rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), neg_add_cancel,
            Real.rpow_zero, mul_one]
      _ ≤ _ := hall_lo e τ hτ
  · obtain ⟨hl, hu⟩ := hnear e τ ⟨hτ2.le, hτ.2⟩
    have hδ2_lt1 : (1 - τ) ^ 2 < 1 := by nlinarith [hτ2, hτ.2]
    have heval : ∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2) =
        ((1 - τ) ^ κ - 1) / (-(q - p / 2 + 1)) := by
      rw [integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hδ2_lt1.le] at h0; linarith [h0.1, sq_pos_of_pos hδ]⟩),
        Real.one_rpow, show (1 - τ) ^ 2 = (1 - τ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul hδ.le,
        show (2 : ℝ) * (q - p / 2 + 1) = κ by dsimp [κ, q]; ring]
      field_simp [hneg.ne', (by linarith : q - p / 2 + 1 ≠ 0)]; ring
    have hrem_nn : 0 ≤ ∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2) :=
      intervalIntegral.integral_nonneg hδ2_lt1.le fun u hu ↦
        Real.rpow_nonneg ((sq_nonneg _).trans hu.1) _
    have hrem_hi : (∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2)) ≤
        (1 - τ) ^ κ / (-(q - p / 2 + 1)) := by
      rw [heval]; exact div_le_div_of_nonneg_right (by linarith) hneg.le
    refine ⟨?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_right
        (min_le_right (A₁ * (1 / 2 : ℝ) ^ (-κ)) (C₁ / (q + 1))) (Real.rpow_nonneg hδ.le κ)
      have hmul : C₁ / (q + 1) * (1 - τ) ^ κ = C₁ * ((1 - τ) ^ κ / (q + 1)) := by ring
      dsimp only [q] at h1 hmul hrem_nn; nlinarith [hl, hA₁, hC₁, h1, hmul, hrem_nn]
    · have hS : (1 - τ) ^ κ / (q + 1) + ∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2) ≤
          (1 / (q + 1) + 1 / (-(q - p / 2 + 1))) * (1 - τ) ^ κ := by
        linarith [hrem_hi, show (1 - τ) ^ κ / (q + 1) + (1 - τ) ^ κ / (-(q - p / 2 + 1)) =
          (1 / (q + 1) + 1 / (-(q - p / 2 + 1))) * (1 - τ) ^ κ by ring]
      dsimp only [c₂, q] at hS ⊢; nlinarith [hu, hM, hC₂, hS, h1_le]

/-- Critical regime ($m + \beta - p = 0$): `zonalKernelIntegral` satisfies two-sided logarithmic
bounds in $1 - \tau$ uniformly on $\mathbb{S}^m$. -/
theorem zonalKernelIntegral_critical {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β)
    {p : ℝ} (hp : (m : ℝ) + β - p = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ∀ τ ∈ Ico (1 / 2 : ℝ) 1,
        c₁ * (-Real.log (1 - τ)) ≤ zonalKernelIntegral m β p e τ) ∧
      (∀ (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ∀ τ ∈ Ico (0 : ℝ) 1,
        zonalKernelIntegral m β p e τ ≤ c₂ * (1 - Real.log (1 - τ))) := by
  let q : ℝ := ((m : ℝ) - 2 + β) / 2
  have hq1 : 0 < q + 1 := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; dsimp [q]; linarith
  have hγ : q - p / 2 = -1 := by dsimp [q]; linarith
  obtain ⟨A₁, hA₁, M, hM, C₁, hC₁, C₂, hC₂, _, hhalf, hnear⟩ :=
    zonalKernelIntegral_master_pinch hm hβ p
  have heval_log : ∀ {δ : ℝ}, 0 < δ → ∫ u in (δ ^ 2)..1, u ^ (q - p / 2) = -2 * Real.log δ := by
    intro δ hδ
    have hcongr : (fun u : ℝ ↦ u ^ (q - p / 2)) = fun u : ℝ ↦ u⁻¹ := by
      ext u; rw [hγ, Real.rpow_neg_one]
    rw [hcongr, integral_inv_of_pos (sq_pos_of_pos hδ) one_pos, one_div, Real.log_inv,
      Real.log_pow]; ring
  let c₂ := max (M + C₂ / (q + 1)) (2 * C₂)
  refine ⟨2 * C₁, by positivity, c₂, by positivity, fun e τ hτ ↦ ?_, fun e τ hτ ↦ ?_⟩
  · have hl := (hnear e τ hτ).1
    rw [hp, Real.rpow_zero, heval_log (sub_pos.mpr hτ.2)] at hl
    have h1q : 0 ≤ (1 : ℝ) / (((m : ℝ) - 2 + β) / 2 + 1) := div_nonneg zero_le_one hq1.le
    nlinarith [hl, hA₁, hC₁, h1q]
  · have hlog : Real.log (1 - τ) ≤ 0 :=
      Real.log_nonpos (sub_nonneg.mpr hτ.2.le) (by linarith [hτ.1])
    rcases le_or_gt τ (1 / 2) with hτ2 | hτ2
    · have hMc : M ≤ c₂ :=
        (by linarith [div_nonneg hC₂.le hq1.le] : M ≤ M + C₂ / (q + 1)).trans (le_max_left _ _)
      nlinarith [hhalf e τ ⟨hτ.1, hτ2⟩, hMc, hM, hlog]
    · have hu := (hnear e τ ⟨hτ2.le, hτ.2⟩).2
      rw [hp, Real.rpow_zero, heval_log (sub_pos.mpr hτ.2)] at hu
      have hrew : M + C₂ * (1 / (((m : ℝ) - 2 + β) / 2 + 1) + -2 * Real.log (1 - τ)) =
          M + C₂ / (q + 1) + 2 * C₂ * (-Real.log (1 - τ)) := by dsimp [q]; ring
      nlinarith [hu, hrew, le_max_left (M + C₂ / (q + 1)) (2 * C₂),
        le_max_right (M + C₂ / (q + 1)) (2 * C₂), hlog]

/-- Subcritical regime ($m + \beta - p > 0$): `zonalKernelIntegral` is uniformly bounded above
and below by positive constants on $\mathbb{S}^m \times [0, 1)$. -/
theorem zonalKernelIntegral_subcritical {m : ℕ} (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β)
    {p : ℝ} (hp : 0 < (m : ℝ) + β - p) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), ∀ τ ∈ Ico (0 : ℝ) 1,
        c₁ ≤ zonalKernelIntegral m β p e τ ∧ zonalKernelIntegral m β p e τ ≤ c₂ := by
  let q : ℝ := ((m : ℝ) - 2 + β) / 2
  have hq1 : 0 < q + 1 := by have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; dsimp [q]; linarith
  have hγ : -1 < q - p / 2 := by dsimp [q]; linarith
  have hγ1 : 0 < q - p / 2 + 1 := by linarith
  obtain ⟨A₁, hA₁, M, hM, _, _, C₂, hC₂, hall_lo, hhalf, hnear⟩ :=
    zonalKernelIntegral_master_pinch hm hβ p
  let c₂ := M + C₂ * (1 / (q + 1) + 1 / (q - p / 2 + 1))
  refine ⟨A₁, hA₁, c₂, by positivity, fun e τ hτ ↦ ⟨hall_lo e τ hτ, ?_⟩⟩
  rcases le_or_gt τ (1 / 2) with hτ2 | hτ2
  · exact (hhalf e τ ⟨hτ.1, hτ2⟩).trans (by
      have : 0 ≤ C₂ * (1 / (q + 1) + 1 / (q - p / 2 + 1)) := by positivity
      dsimp [c₂]; linarith)
  · have hu := (hnear e τ ⟨hτ2.le, hτ.2⟩).2
    have h1 : (1 - τ) ^ ((m : ℝ) + β - p) / (q + 1) ≤ 1 / (q + 1) :=
      div_le_div_of_nonneg_right
        (Real.rpow_le_one (sub_pos.mpr hτ.2).le (by linarith [hτ.1]) hp.le) hq1.le
    have hrem : (∫ u in ((1 - τ) ^ 2)..1, u ^ (q - p / 2)) ≤ 1 / (q - p / 2 + 1) := by
      rw [integral_rpow (Or.inl hγ), Real.one_rpow]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.rpow_nonneg (sq_nonneg (1 - τ)) (q - p / 2 + 1)]) hγ1.le
    dsimp only [c₂, q] at h1 hrem ⊢; nlinarith [hu, hC₂, h1, hrem]

private lemma shiftedSpherePowerIntegral_radial_eq_zonal {m : ℕ} (α β : ℝ)
    (e : sphere (0 : Euc (m + 1)) 1) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    shiftedSpherePowerIntegral α β e (r • (e : Euc (m + 1))) =
      (TauCeti.roundSphereVolume m)⁻¹ * zonalKernelIntegral m β ((m + 1 : ℕ) + α) e r := by
  rw [shiftedSpherePowerIntegral_def,
    integral_uniformSphereMeasure_eq_inv_smul_toSphere (Nat.succ_pos m), smul_eq_mul]
  dsimp only [zonalKernelIntegral]; congr 1
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  have hpos : 0 < ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ :=
    (sub_pos.mpr hr.2).trans_le (norm_smul_unit_sub_ge hr.1 e t)
  rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, ← norm_smul_unit_sub_sq r e t,
    show ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ 2 =
      ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul hpos.le,
    show (2 : ℝ) * (-(((m + 1 : ℕ) : ℝ) + α) / 2) = -(((m + 1 : ℕ) : ℝ) + α) by ring]

/-! ### Section 2: Spherical power and modulus bounds (`prop2a`, `Prop3`, `prop3a`) -/

/-- General supercritical bound on `shiftedSpherePowerIntegral`: for $n \ge 2$, $\beta \ge 0$, and
$1 + \alpha - \beta > 0$, $J_\alpha^\beta(r e) \le C / (1 - r)^{1 + \alpha - \beta}$ on
$\mathbb{S}^{n-1} \times [0, 1)$. -/
theorem shiftedSpherePowerIntegral_radial_le_general {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hβ : 0 ≤ β) (hκ : 0 < 1 + α - β) :
    ∃ C > 0, ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ r ∈ Ico (0 : ℝ) 1,
      shiftedSpherePowerIntegral α β e (r • (e : EuclideanSpace ℝ (Fin n))) ≤
        C / (1 - r) ^ (1 + α - β) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨_, _, c₂, hc₂, hsup⟩ := zonalKernelIntegral_supercritical (m := m) (by omega) hβ
      (p := ((m + 1 : ℕ) : ℝ) + α) (by push_cast; linarith)
    have hω := TauCeti.roundSphereVolume_pos m
    refine ⟨(TauCeti.roundSphereVolume m)⁻¹ * c₂, by positivity, fun e r hr ↦ ?_⟩
    rw [shiftedSpherePowerIntegral_radial_eq_zonal α β e hr]
    have hub := (hsup e r hr).2
    rw [show (1 - r) ^ ((m : ℝ) + β - (((m + 1 : ℕ) : ℝ) + α)) =
        ((1 - r) ^ (1 + α - β))⁻¹ by
          rw [← Real.rpow_neg (sub_pos.mpr hr.2).le]; congr 1; push_cast; ring,
      ← div_eq_mul_inv] at hub
    exact (mul_le_mul_of_nonneg_left hub (inv_nonneg.mpr hω.le)).trans_eq (by ring)

/-- Radial Hölder spherical kernel bound (`Proposition \ref{prop2a}`): for $n \ge 2$ and
$0 < \alpha < 1$, $I_\alpha(r e) \le C / (1 - r)^{1 - \alpha}$ on
$\mathbb{S}^{n-1} \times [0, 1)$. -/
theorem spherePowerIntegral_radial_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ r ∈ Ico (0 : ℝ) 1,
      spherePowerIntegral α e (r • (e : EuclideanSpace ℝ (Fin n))) ≤ C / (1 - r) ^ (1 - α) := by
  obtain ⟨C, hC, hbound⟩ :=
    shiftedSpherePowerIntegral_radial_le_general hn (α := 0) (β := α) hα₀.le (by linarith)
  refine ⟨C, hC, fun e r hr ↦ ?_⟩
  have hrel : spherePowerIntegral α e (r • (e : Euc n)) =
      shiftedSpherePowerIntegral 0 α e (r • (e : Euc n)) := by
    simp only [spherePowerIntegral_def, shiftedSpherePowerIntegral_def, add_zero, Real.rpow_natCast]
  simpa only [hrel, add_zero] using hbound e r hr

/-- **Counterexample to unconditioned `Proposition \ref{Prop3}`**: for $n \ge 2$ and
$\omega = \mathrm{id}$, $I_\omega(r e) \ge c_0 (-\log(1 - r))$ diverges while
$\omega(1 - r)/(1 - r) = 1$. -/
theorem sphereModulusIntegral_lipschitz_counterexample {n : ℕ} (hn : 2 ≤ n)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∃ c₀ > 0, ∀ r ∈ Ico (1 / 2 : ℝ) 1,
      c₀ * (-Real.log (1 - r)) ≤
        sphereModulusIntegral id e (r • (e : EuclideanSpace ℝ (Fin n)))) ∧
    (∀ c : ℝ, ∃ r ∈ Ioo (1 / 2 : ℝ) 1,
      c * (id (1 - r) / (1 - r)) <
        sphereModulusIntegral id e (r • (e : EuclideanSpace ℝ (Fin n)))) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨c₁, hc₁, _, _, hcrit_lo, _⟩ := zonalKernelIntegral_critical (m := m) (by omega)
      zero_le_one (p := ((m + 1 : ℕ) : ℝ)) (by push_cast; ring)
    have hω := TauCeti.roundSphereVolume_pos m
    let c₀ := (TauCeti.roundSphereVolume m)⁻¹ * c₁; have hc₀ : 0 < c₀ := by positivity
    have hlo : ∀ r ∈ Ico (1 / 2 : ℝ) 1,
        c₀ * (-Real.log (1 - r)) ≤ sphereModulusIntegral id e (r • (e : Euc (m + 1))) := by
      intro r hr
      have hrel : sphereModulusIntegral id e (r • (e : Euc (m + 1))) =
          shiftedSpherePowerIntegral 0 1 e (r • (e : Euc (m + 1))) := by
        simp only [sphereModulusIntegral_def, shiftedSpherePowerIntegral_def, id_eq,
          Real.rpow_one, add_zero, Real.rpow_natCast]
      rw [hrel, shiftedSpherePowerIntegral_radial_eq_zonal 0 1 e ⟨by linarith [hr.1], hr.2⟩,
        add_zero]
      exact (by dsimp [c₀]; ring : c₀ * (-Real.log (1 - r)) =
        (TauCeti.roundSphereVolume m)⁻¹ * (c₁ * (-Real.log (1 - r)))).trans_le
        (mul_le_mul_of_nonneg_left (hcrit_lo e r hr) (inv_nonneg.mpr hω.le))
    refine ⟨⟨c₀, hc₀, hlo⟩, fun c ↦ ?_⟩
    obtain ⟨r, hr_mem, hlog⟩ := exists_mem_Ioo_neg_log_ge ((|c| + 1) / c₀)
    refine ⟨r, hr_mem, ?_⟩
    rw [show id (1 - r) / (1 - r) = 1 from div_self (sub_pos.mpr hr_mem.2).ne', mul_one]
    exact (by rw [← hlog]; linarith [(div_le_iff₀ hc₀).mp (le_max_right 1 ((|c| + 1) / c₀)),
      le_abs_self c] : c < c₀ * (-Real.log (1 - r))).trans_le (hlo r ⟨hr_mem.1.le, hr_mem.2⟩)

/-- **Repaired reverse-Dini / Bari–Stechkin estimate (`Proposition \ref{Prop3}`)**: for $n \ge 2$
and any nonnegative nondecreasing semi-concave modulus $\omega$ on $[0, 2]$ satisfying
$\int_\delta^2 \omega(s)/s^2\,ds \le C_0\,\omega(\delta)/\delta$ ($\delta \in (0, 1)$),
$I_\omega(r e) \le C\,\omega(1 - r) / (1 - r)$ uniformly on $\mathbb{S}^{n-1} \times [0, 1)$. -/
theorem sphereModulusIntegral_radial_le_of_reverseDini {n : ℕ} (hn : 2 ≤ n) {ω : ℝ → ℝ}
    (hmono : MonotoneOn ω (Icc 0 2)) (hnn : ∀ s ∈ Icc (0 : ℝ) 2, 0 ≤ ω s)
    (hanti : AntitoneOn (fun s ↦ ω s / s) (Ioc 0 2)) {C₀ : ℝ}
    (hdini : ∀ δ ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable (fun s ↦ ω s / s ^ 2) volume δ 2 ∧
        ∫ s in δ..2, ω s / s ^ 2 ≤ C₀ * (ω δ / δ)) :
    ∃ C > 0, ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ r ∈ Ico (0 : ℝ) 1,
      sphereModulusIntegral ω e (r • (e : EuclideanSpace ℝ (Fin n))) ≤
        C * (ω (1 - r) / (1 - r)) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hω_top : ∀ r ∈ Ico (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 2, ω s ≤ 2 * (ω (1 - r) / (1 - r)) := by
      intro r hr s hs
      have h1r : 1 - r ∈ Ioc (0 : ℝ) 2 := ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩
      have hω1r := hnn (1 - r) ⟨h1r.1.le, h1r.2⟩
      rcases le_or_gt s (1 - r) with hs_le | hs_gt
      · have := (le_div_iff₀ h1r.1).mpr
          (by nlinarith [hω1r, hr.1] : ω (1 - r) * (1 - r) ≤ ω (1 - r))
        linarith [hmono hs ⟨h1r.1.le, h1r.2⟩ hs_le, div_nonneg hω1r h1r.1.le]
      · have := (div_le_iff₀ (h1r.1.trans hs_gt)).mp (hanti h1r ⟨h1r.1.trans hs_gt, hs.2⟩ hs_gt.le)
        nlinarith [hs.2, div_nonneg hω1r h1r.1.le]
    let ωc : ℝ → ℝ := fun x ↦ ω (max 0 (min 2 x))
    have hωc_mono : Monotone ωc := fun a b hab ↦
      hmono ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        (max_le_max le_rfl (min_le_min le_rfl hab))
    have hωc_eq : ∀ s ∈ Icc (0 : ℝ) 2, ωc s = ω s := fun s hs ↦ by
      dsimp [ωc]; rw [min_eq_right hs.2, max_eq_right hs.1]
    let ν : ℝ := ((m : ℝ) - 2) / 2; let p_hi := max 1 ((2 : ℝ) ^ ν)
    have hp_hi : 0 < p_hi := lt_of_lt_of_le one_pos (le_max_left _ _)
    let w_neg := ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ ν
    have hw_neg := jacobi_neg_half_integral_pos hm
    have hσ := TauCeti.roundSphereVolume_pos m; have hσ1 := TauCeti.roundSphereVolume_pos (m - 1)
    let C_far : ℝ := (2 : ℝ) ^ (m + 2)
    let C_near : ℝ := (TauCeti.roundSphereVolume m)⁻¹ * TauCeti.roundSphereVolume (m - 1) *
      (2 * w_neg + p_hi * ((2 : ℝ) ^ ((2 - (m : ℝ)) / 2) *
        (1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * C₀))) + 1
    refine ⟨max C_far C_near, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun e r hr ↦ ?_⟩
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr.2
    have hω1r_nn := hnn (1 - r) ⟨h1r_pos.le, by linarith [hr.1]⟩
    have hquot_nn : 0 ≤ ω (1 - r) / (1 - r) := div_nonneg hω1r_nn h1r_pos.le
    rcases le_or_gt r (1 / 2) with hr_half | hr_half
    · let μ := uniformSphereMeasure (Euc (m + 1))
      have hmeas : Measurable (fun t : sphere (0 : Euc (m + 1)) 1 ↦
          ω ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
            ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1)) := by
        have heq : (fun t : sphere (0 : Euc (m + 1)) 1 ↦
            ω ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
              ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1)) =
            fun t : sphere (0 : Euc (m + 1)) 1 ↦
              ωc ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
                ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1) := by
          ext t; rw [hωc_eq _ (norm_sub_unit_mem_Icc e t)]
        rw [heq]
        exact (hωc_mono.measurable.comp
          (continuous_const.sub continuous_subtype_val).norm.measurable).div
          ((continuous_const.sub continuous_subtype_val).norm.pow (m + 1)).measurable
      have hbound : ∀ t : sphere (0 : Euc (m + 1)) 1,
          ω ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
            ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1) ≤
            C_far * (ω (1 - r) / (1 - r)) := fun t ↦
        (div_le_div₀ (by positivity) (hω_top r hr _ (norm_sub_unit_mem_Icc e t)) (by positivity)
          (pow_le_pow_left₀ (by norm_num)
            ((by linarith : (1 / 2 : ℝ) ≤ 1 - r).trans
              (norm_smul_unit_sub_ge hr.1 e t)) _)).trans_eq
          (by dsimp [C_far]; rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]; ring)
      have hint : Integrable (fun t : sphere (0 : Euc (m + 1)) 1 ↦
          ω ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
            ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1)) μ :=
        Integrable.of_bound hmeas.aestronglyMeasurable (C_far * (ω (1 - r) / (1 - r)))
          (ae_of_all _ fun t ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg
              (div_nonneg (hnn _ (norm_sub_unit_mem_Icc e t)) (by positivity))]
            exact hbound t)
      exact ((integral_mono hint (integrable_const (C_far * (ω (1 - r) / (1 - r))))
        hbound).trans_eq (by simp [μ])).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hquot_nn)
    · rw [sphereModulusIntegral_def,
        integral_uniformSphereMeasure_eq_inv_smul_toSphere (Nat.succ_pos m), smul_eq_mul,
        Nat.succ_sub_one]
      let K : ℝ → ℝ := fun s ↦ ωc (Real.sqrt (2 * (1 - s))) /
        ((1 + r ^ 2 - 2 * r * s) ^ (((m + 1 : ℕ) : ℝ) / 2))
      have hcongr_sph : ∀ t : sphere (0 : Euc (m + 1)) 1,
          ω ‖(e : Euc (m + 1)) - (t : Euc (m + 1))‖ /
            ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (m + 1) =
          K (inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1))) := fun t ↦ by
        have hsq : Real.sqrt (2 * (1 - inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1)))) ∈
            Icc (0 : ℝ) 2 := ⟨Real.sqrt_nonneg _,
          by rw [Real.sqrt_le_left (by norm_num)]; nlinarith [(inner_unit_mem_Icc e t).1]⟩
        rw [norm_sub_unit_eq_sqrt, ← hωc_eq _ hsq]; congr 1
        rw [← Real.rpow_natCast, ← norm_smul_unit_sub_sq r e t,
          show ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ 2 =
            ‖r • (e : Euc (m + 1)) - (t : Euc (m + 1))‖ ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ two_ne_zero]
      have := isFiniteMeasure_toSphere m
      have hK_meas : Measurable K :=
        (hωc_mono.measurable.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))).div
          (by fun_prop)
      have hK_int : Integrable (fun t : sphere (0 : Euc (m + 1)) 1 ↦
          K (inner ℝ (e : Euc (m + 1)) (t : Euc (m + 1))))
          (volume : Measure (Euc (m + 1))).toSphere :=
        Integrable.of_bound (hK_meas.comp
          (continuous_const.inner continuous_subtype_val).measurable).aestronglyMeasurable
          (ω 2 / (1 - r) ^ (m + 1)) (ae_of_all _ fun t ↦ by
            have hd := norm_sub_unit_mem_Icc e t
            rw [← hcongr_sph t, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg (hnn _ hd) (by positivity))]
            exact div_le_div₀ (hnn 2 ⟨by norm_num, le_rfl⟩) (hmono hd ⟨by norm_num, le_rfl⟩ hd.2)
              (by positivity) (pow_le_pow_left₀ h1r_pos.le (norm_smul_unit_sub_ge hr.1 e t) _))
      have hint_1d := (MvPolynomial.integrable_toSphere_comp_inner_iff hm e
        hK_meas.aestronglyMeasurable).mp hK_int
      simp_rw [hcongr_sph]; rw [MvPolynomial.integral_toSphere_comp_inner hm e hint_1d]
      have hs1 := uIcc_sub (-1) 1 (-1) 0 (by norm_num)
        ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      have hs2 := uIcc_sub (-1) 1 0 1 (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      have hint_neg := hint_1d.mono_set hs1; have hint_pos := hint_1d.mono_set hs2
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
      have hj_neg : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ ν) volume (-1) 0 := by
        simpa only [one_mul] using (intervalIntegrable_jacobi_of_continuousOn hm
          (K := fun _ ↦ (1 : ℝ)) continuousOn_const).mono_set hs1
      have h_neg_le : (∫ s in (-1 : ℝ)..0, K s * (1 - s ^ 2) ^ ν) ≤
          2 * w_neg * (ω (1 - r) / (1 - r)) := by
        refine (intervalIntegral.integral_mono_on (by norm_num) hint_neg
          (hj_neg.const_mul (2 * (ω (1 - r) / (1 - r)))) fun s hs ↦
          mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)).trans_eq
          (by rw [intervalIntegral.integral_const_mul]; dsimp [w_neg]; ring)
        dsimp only [K]
        have hsq : Real.sqrt (2 * (1 - s)) ∈ Icc (0 : ℝ) 2 :=
          ⟨Real.sqrt_nonneg _, by rw [Real.sqrt_le_left (by norm_num)]; nlinarith [hs.1]⟩
        rw [hωc_eq _ hsq]
        exact (div_le_self (hnn _ hsq)
          (Real.one_le_rpow (by nlinarith [hr.1, hs.2]) (by positivity))).trans (hω_top r hr _ hsq)
      let H : ℝ → ℝ := fun s ↦ K s * (1 - s) ^ ν
      have hH_int : IntervalIntegrable H volume 0 1 := by
        have hfac : ContinuousOn (fun s : ℝ ↦ (1 + s) ^ (-ν)) (uIcc 0 1) := by
          rw [uIcc_of_le zero_le_one]
          exact ContinuousOn.rpow_const (by fun_prop) fun s hs ↦ Or.inl (by linarith [hs.1])
        refine (hint_pos.continuousOn_mul hfac).congr_ae ?_
        rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        dsimp only [H]
        rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
          Real.mul_rpow (by linarith [hs.2]) (by linarith [hs.1])]
        have hcan : (1 + s) ^ (-ν) * (1 + s) ^ (((m : ℝ) - 2) / 2) = 1 := by
          rw [← Real.rpow_add (by linarith [hs.1])]; dsimp only [ν]
          rw [neg_add_cancel, Real.rpow_zero]
        linear_combination (K s * (1 - s) ^ ν) * hcan
      have hKH_le : (∫ s in (0 : ℝ)..1, K s * (1 - s ^ 2) ^ ν) ≤
          p_hi * ∫ s in (0 : ℝ)..1, H s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict zero_le_one hint_pos
          (hH_int.const_mul _) ?_
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hp := rpow_pinch_of_mem_Icc 1 2 one_pos (x := 1 + s)
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ ν; rw [Real.one_rpow] at hp
        have hsq : Real.sqrt (2 * (1 - s)) ∈ Icc (0 : ℝ) 2 :=
          ⟨Real.sqrt_nonneg _, by rw [Real.sqrt_le_left (by norm_num)]; nlinarith [hs.1]⟩
        have hK_nn : 0 ≤ K s := by
          dsimp only [K]; rw [hωc_eq _ hsq]
          exact div_nonneg (hnn _ hsq)
            (Real.rpow_nonneg (by nlinarith [sq_pos_of_pos h1r_pos, hr.1, hs.2]) _)
        rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring,
          Real.mul_rpow (by linarith [hs.2]) (by linarith [hs.1])]
        dsimp only [H, p_hi]
        have h1 := mul_le_mul_of_nonneg_right hp.2
          (mul_nonneg hK_nn (Real.rpow_nonneg (show 0 ≤ 1 - s by linarith [hs.2]) ν))
        linarith [h1, show K s * ((1 - s) ^ ν * (1 + s) ^ ν) = (1 + s) ^ ν * (K s * (1 - s) ^ ν) by
          ring]
      let φ : ℝ → ℝ := fun τ ↦ 1 - τ ^ 2 / 2
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hsq2_le2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h1r_lt_sq2 : 1 - r < Real.sqrt 2 := by
        linarith [(Real.lt_sqrt (by norm_num)).mpr (by norm_num : (1 / 2 : ℝ) ^ 2 < 2)]
      have hφ_deriv : ∀ τ ∈ Ioo (0 : ℝ) (Real.sqrt 2), HasDerivAt φ (-τ) τ := fun τ _ ↦ by
        simpa [φ, show 2 * τ ^ (2 - 1) / 2 = τ by ring] using
          ((hasDerivAt_pow 2 τ).div_const 2).const_sub 1
      have hφ0 : φ 0 = 1 := by simp [φ]
      have hφsq2 : φ (Real.sqrt 2) = 0 := by dsimp [φ]; rw [Real.sq_sqrt two_pos.le]; norm_num
      have hH_eq_τ : (∫ s in (0 : ℝ)..1, H s) = ∫ τ in (0 : ℝ)..(Real.sqrt 2), τ * H (φ τ) := by
        have h1 := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonpos (g := H)
          (by fun_prop) hφ_deriv (fun τ hτ ↦ by linarith [hτ.1]) hsq2_pos.le
        rw [hφ0, hφsq2] at h1; simp only [smul_eq_mul, neg_mul, integral_neg, neg_inj] at h1
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le hsq2_pos.le,
          ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← h1]
      have hτH_int : IntervalIntegrable (fun τ ↦ τ * H (φ τ)) volume 0 (Real.sqrt 2) := by
        have hneg := (MeasureTheory.integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos (g := H)
          (by fun_prop) hφ_deriv (fun τ hτ ↦ by linarith [hτ.1]) hsq2_pos.le).mpr (by
            rw [hφ0, hφsq2, integrableOn_Icc_iff_integrableOn_Ioc]; exact hH_int.1)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsq2_pos.le]
        exact (hneg.neg.congr_fun (fun τ _ ↦ by simp [smul_eq_mul]) measurableSet_Icc).mono_set
          Ioc_subset_Icc_self
      have hτH_int1 := hτH_int.mono_set (uIcc_sub 0 (Real.sqrt 2) 0 (1 - r) hsq2_pos.le
        ⟨le_rfl, hsq2_pos.le⟩ ⟨h1r_pos.le, h1r_lt_sq2.le⟩)
      have hτH_int2 := hτH_int.mono_set (uIcc_sub 0 (Real.sqrt 2) (1 - r) (Real.sqrt 2) hsq2_pos.le
        ⟨h1r_pos.le, h1r_lt_sq2.le⟩ ⟨hsq2_pos.le, le_rfl⟩)
      have hτH_simp : ∀ τ ∈ Ioo (0 : ℝ) (Real.sqrt 2),
          τ * H (φ τ) = (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) *
            (ω τ * τ ^ (m - 1) / ((1 - r) ^ 2 + r * τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)) := by
        intro τ hτ
        have hpow_ν : (τ ^ 2 / 2) ^ ν = (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * τ ^ (2 * ν) := by
          rw [Real.div_rpow (sq_nonneg τ) two_pos.le, show τ ^ 2 = τ ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul hτ.1.le, div_eq_mul_inv, ← Real.rpow_neg two_pos.le,
            show -ν = (2 - (m : ℝ)) / 2 by dsimp [ν]; ring, mul_comm]
        have hpow_m : τ * τ ^ (2 * ν) = τ ^ (m - 1) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one τ]
          rw [← Real.rpow_add hτ.1, show 1 + 2 * ν = ((m - 1 : ℕ) : ℝ) by
            dsimp [ν]; rw [Nat.cast_sub hm, Nat.cast_one]; ring, Real.rpow_natCast]
        dsimp only [H, K]
        rw [show 1 - φ τ = τ ^ 2 / 2 by dsimp [φ]; ring, show 2 * (τ ^ 2 / 2) = τ ^ 2 by ring,
          Real.sqrt_sq hτ.1.le, hωc_eq τ ⟨hτ.1.le, hτ.2.le.trans hsq2_le2⟩,
          show 1 + r ^ 2 - 2 * r * φ τ = (1 - r) ^ 2 + r * τ ^ 2 by dsimp [φ]; ring, hpow_ν]
        linear_combination ((2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * ω τ /
          ((1 - r) ^ 2 + r * τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)) * hpow_m
      have hpiece1 : (∫ τ in (0 : ℝ)..(1 - r), τ * H (φ τ)) ≤
          (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (ω (1 - r) / (1 - r)) := by
        let c₁ := (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (ω (1 - r) / (1 - r) ^ (m + 1))
        have hmono1 : (∫ τ in (0 : ℝ)..(1 - r), τ * H (φ τ)) ≤
            ∫ τ in (0 : ℝ)..(1 - r), c₁ * τ ^ (m - 1) := by
          refine intervalIntegral.integral_mono_ae_restrict h1r_pos.le hτH_int1
            ((continuous_const.mul (continuous_pow (m - 1))).intervalIntegrable _ _) ?_
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          rw [hτH_simp τ ⟨hτ.1, hτ.2.trans h1r_lt_sq2⟩]
          have hden_ge : (1 - r) ^ (m + 1) ≤
              ((1 - r) ^ 2 + r * τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
            (by rw [show (1 - r) ^ 2 = (1 - r) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul h1r_pos.le,
                mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast] :
              (1 - r) ^ (m + 1) = ((1 - r) ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2)).trans_le
              (Real.rpow_le_rpow (sq_nonneg _) (by nlinarith [hr.1, sq_nonneg τ]) (by positivity))
          have hω_le := hmono ⟨hτ.1.le, hτ.2.le.trans (by linarith [hr.1])⟩
            ⟨h1r_pos.le, by linarith [hr.1]⟩ hτ.2.le
          dsimp [c₁]; rw [mul_assoc, div_mul_eq_mul_div]
          exact mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg hω1r_nn (pow_nonneg hτ.1.le _))
            (mul_le_mul_of_nonneg_right hω_le (pow_nonneg hτ.1.le _)) (by positivity) hden_ge)
            (Real.rpow_nonneg two_pos.le _)
        have heval1 : ∫ τ in (0 : ℝ)..(1 - r), c₁ * τ ^ (m - 1) =
            (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (ω (1 - r) / (1 - r)) / (m : ℝ) := by
          rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero,
            show m - 1 + 1 = m by omega, Nat.cast_sub hm, Nat.cast_one]
          dsimp [c₁]; rw [pow_succ]
          field_simp [h1r_pos.ne', (Nat.cast_pos.mpr (by omega : 0 < m)).ne']; ring
        exact hmono1.trans (heval1 ▸ div_le_self
          (mul_nonneg (Real.rpow_nonneg two_pos.le _) hquot_nn) (Nat.one_le_cast.mpr hm))
      have hpiece2 : (∫ τ in (1 - r)..(Real.sqrt 2), τ * H (φ τ)) ≤
          (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
            C₀ * (ω (1 - r) / (1 - r)) := by
        obtain ⟨hdini_int, hdini_le⟩ := hdini (1 - r) ⟨h1r_pos, by linarith [hr_half]⟩
        have hdini_sub := hdini_int.mono_set (uIcc_sub (1 - r) 2 (1 - r) (Real.sqrt 2)
          (by linarith [hr.1]) ⟨le_rfl, by linarith [hr.1]⟩ ⟨h1r_lt_sq2.le, hsq2_le2⟩)
        have hdini_tail := hdini_int.mono_set (uIcc_sub (1 - r) 2 (Real.sqrt 2) 2
          (by linarith [hr.1]) ⟨h1r_lt_sq2.le, hsq2_le2⟩ ⟨by linarith [hr.1], le_rfl⟩)
        let c₂ := (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2)
        have hmono2 : (∫ τ in (1 - r)..(Real.sqrt 2), τ * H (φ τ)) ≤
            c₂ * ∫ τ in (1 - r)..(Real.sqrt 2), ω τ / τ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_ae_restrict h1r_lt_sq2.le hτH_int2
            (hdini_sub.const_mul _) ?_
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
          have hτ_pos : 0 < τ := h1r_pos.trans hτ.1; rw [hτH_simp τ ⟨hτ_pos, hτ.2⟩]
          have hden_ge : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) * τ ^ (m + 1) ≤
              ((1 - r) ^ 2 + r * τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
            have heq : (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) / 2)) * τ ^ (m + 1) =
                (τ ^ 2 / 2) ^ (((m + 1 : ℕ) : ℝ) / 2) := by
              rw [Real.div_rpow (sq_nonneg τ) two_pos.le, show τ ^ 2 = τ ^ (2 : ℝ) by norm_num,
                ← Real.rpow_mul hτ_pos.le, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast,
                Real.rpow_neg two_pos.le, ← div_eq_inv_mul]
            exact heq.trans_le (Real.rpow_le_rpow (by positivity)
              (by nlinarith [sq_nonneg (1 - r), sq_nonneg τ, hr_half]) (by positivity))
          have hdiv_le : ω τ * τ ^ (m - 1) /
              ((1 - r) ^ 2 + r * τ ^ 2) ^ (((m + 1 : ℕ) : ℝ) / 2) ≤
              (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * (ω τ / τ ^ 2) :=
            (div_le_div_of_nonneg_left
              (mul_nonneg (hnn τ ⟨hτ_pos.le, hτ.2.le.trans hsq2_le2⟩) (pow_nonneg hτ_pos.le _))
              (by positivity) hden_ge).trans_eq (by
                rw [Real.rpow_neg two_pos.le, show m + 1 = (m - 1) + 2 by omega, pow_add]
                field_simp [hτ_pos.ne', (Real.rpow_pos_of_pos two_pos _).ne'])
          dsimp [c₂]; rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg two_pos.le _)
        have htail_nn : 0 ≤ ∫ τ in (Real.sqrt 2)..2, ω τ / τ ^ 2 :=
          intervalIntegral.integral_nonneg hsq2_le2 fun τ hτ ↦
            div_nonneg (hnn τ ⟨hsq2_pos.le.trans hτ.1, hτ.2⟩) (sq_nonneg τ)
        have hsub_le : (∫ τ in (1 - r)..(Real.sqrt 2), ω τ / τ ^ 2) ≤
            C₀ * (ω (1 - r) / (1 - r)) := by
          linarith [intervalIntegral.integral_add_adjacent_intervals hdini_sub hdini_tail]
        exact hmono2.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq
          (by dsimp [c₂]; ring))
      have hH_le : (∫ s in (0 : ℝ)..1, H s) ≤
          (2 : ℝ) ^ ((2 - (m : ℝ)) / 2) * (1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * C₀) *
            (ω (1 - r) / (1 - r)) := by
        rw [hH_eq_τ, ← intervalIntegral.integral_add_adjacent_intervals hτH_int1 hτH_int2]
        linarith [hpiece1, hpiece2]
      have hpos_le : (∫ s in (0 : ℝ)..1, K s * (1 - s ^ 2) ^ ν) ≤
          p_hi * ((2 : ℝ) ^ ((2 - (m : ℝ)) / 2) *
            (1 + (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * C₀)) * (ω (1 - r) / (1 - r)) :=
        hKH_le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hH_le hp_hi.le)
      have hcoef_nn : 0 ≤ (TauCeti.roundSphereVolume m)⁻¹ * TauCeti.roundSphereVolume (m - 1) := by
        positivity
      exact (by dsimp [C_near]; nlinarith [h_neg_le, hpos_le, hcoef_nn, hquot_nn] :
          (TauCeti.roundSphereVolume m)⁻¹ * (TauCeti.roundSphereVolume (m - 1) *
            ((∫ s in (-1 : ℝ)..0, K s * (1 - s ^ 2) ^ ν) +
              ∫ s in (0 : ℝ)..1, K s * (1 - s ^ 2) ^ ν)) ≤ C_near * (ω (1 - r) / (1 - r))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hquot_nn)

/-- **Counterexample to the printed exponent in `Proposition \ref{prop3a}`**: for $n \ge 2$ and
$\alpha = \beta = 1$, $J_1^1(r e) \ge c_0 / (1 - r)$ diverges while
$c / (1 - r)^{\beta - 1 - \alpha} = c(1 - r) \to 0$. -/
theorem shiftedSpherePowerIntegral_printed_exponent_counterexample {n : ℕ} (hn : 2 ≤ n)
    (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (∃ c₀ > 0, ∀ r ∈ Ico (0 : ℝ) 1,
      c₀ / (1 - r) ≤ shiftedSpherePowerIntegral 1 1 e (r • (e : EuclideanSpace ℝ (Fin n)))) ∧
    (∀ c : ℝ, ∃ r ∈ Ioo (0 : ℝ) 1,
      c / (1 - r) ^ ((1 : ℝ) - 1 - 1) <
        shiftedSpherePowerIntegral 1 1 e (r • (e : EuclideanSpace ℝ (Fin n)))) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨c₁, hc₁, _, _, hsup⟩ := zonalKernelIntegral_supercritical (m := m) (by omega)
      zero_le_one (p := ((m + 1 : ℕ) : ℝ) + 1) (by push_cast; linarith)
    have hω := TauCeti.roundSphereVolume_pos m
    let c₀ := (TauCeti.roundSphereVolume m)⁻¹ * c₁; have hc₀ : 0 < c₀ := by positivity
    have hlo : ∀ r ∈ Ico (0 : ℝ) 1,
        c₀ / (1 - r) ≤ shiftedSpherePowerIntegral 1 1 e (r • (e : Euc (m + 1))) := by
      intro r hr; rw [shiftedSpherePowerIntegral_radial_eq_zonal 1 1 e hr]
      have hlb := (hsup e r hr).1
      rw [show (m : ℝ) + 1 - (((m + 1 : ℕ) : ℝ) + 1) = -1 by push_cast; ring,
        Real.rpow_neg_one, ← div_eq_mul_inv] at hlb
      exact (by dsimp [c₀]; ring : c₀ / (1 - r) =
        (TauCeti.roundSphereVolume m)⁻¹ * (c₁ / (1 - r))).trans_le
        (mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hω.le))
    refine ⟨⟨c₀, hc₀, hlo⟩, fun c ↦ ?_⟩
    let δ := min (1 / 2 : ℝ) (c₀ / (2 * (|c| + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hr_mem : 1 - δ ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left (1 / 2 : ℝ) (c₀ / (2 * (|c| + 1)))], by linarith⟩
    refine ⟨1 - δ, hr_mem, ?_⟩
    have h1r : 1 - (1 - δ) = δ := by ring
    rw [h1r, show (1 : ℝ) - 1 - 1 = -1 by norm_num, Real.rpow_neg_one, div_inv_eq_mul]
    have h1 : (|c| + 1) * δ ≤ c₀ / 2 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c| + 1))).mp
        (min_le_right (1 / 2 : ℝ) (c₀ / (2 * (|c| + 1))))]
    have hstep : c * δ < c₀ / δ := (lt_div_iff₀ hδ_pos).mpr (by
      have h2 : c * δ ^ 2 ≤ |c| * δ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg δ)
      have h3 : δ ^ 2 ≤ δ := by nlinarith [min_le_left (1 / 2 : ℝ) (c₀ / (2 * (|c| + 1)))]
      nlinarith [abs_nonneg c])
    have hlo' := hlo (1 - δ) ⟨hr_mem.1.le, hr_mem.2⟩; rw [h1r] at hlo'
    exact hstep.trans_le hlo'

/-- **Repaired `Proposition \ref{prop3a}`**: for $n \ge 2$, $\alpha > 0$, and $0 < \beta \le 1$,
$J_\alpha^\beta(r e) \le C / (1 - r)^{1 + \alpha - \beta}$ and
$(1 - r)^\alpha J_\alpha^\beta(r e) \le C (1 - r)^{\beta - 1}$. -/
theorem shiftedSpherePowerIntegral_radial_le {n : ℕ} (hn : 2 ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ₁ : β ≤ 1) :
    ∃ C > 0, ∀ (e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1), ∀ r ∈ Ico (0 : ℝ) 1,
      shiftedSpherePowerIntegral α β e (r • (e : EuclideanSpace ℝ (Fin n))) ≤
        C / (1 - r) ^ (1 + α - β) ∧
      (1 - r) ^ α * shiftedSpherePowerIntegral α β e (r • (e : EuclideanSpace ℝ (Fin n))) ≤
        C * (1 - r) ^ (β - 1) := by
  obtain ⟨C, hC, hbound⟩ :=
    shiftedSpherePowerIntegral_radial_le_general hn (α := α) (β := β) hβ₀.le (by linarith)
  refine ⟨C, hC, fun e r hr ↦ ⟨hbound e r hr, ?_⟩⟩
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  calc (1 - r) ^ α * shiftedSpherePowerIntegral α β e (r • (e : Euc n))
      ≤ (1 - r) ^ α * (C / (1 - r) ^ (1 + α - β)) :=
        mul_le_mul_of_nonneg_left (hbound e r hr) (Real.rpow_nonneg h1r.le _)
    _ = C * ((1 - r) ^ α * (1 - r) ^ (-(1 + α - β))) := by rw [Real.rpow_neg h1r.le]; ring
    _ = C * (1 - r) ^ (β - 1) := by rw [← Real.rpow_add h1r]; congr 2; ring

/-! ### Section 3: Ahlfors-bracket sphere integral (`Lemma \ref{ocrna1}`) -/

/-- Ahlfors-bracket spherical integral
$D_s(x, \rho) = \int_{\mathbb{S}^{n-1}} [x, \rho\xi]^{-s}\,dS(\xi)$. -/
def bracketSphereIntegral {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : ℝ :=
  ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (mobiusBracket x (ρ • (ξ : EuclideanSpace ℝ (Fin n)))) ^ (-s)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional equation for `bracketSphereIntegral`. -/
theorem bracketSphereIntegral_def {n : ℕ} (s : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    bracketSphereIntegral s x ρ = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (mobiusBracket x (ρ • (ξ : EuclideanSpace ℝ (Fin n)))) ^ (-s)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by rfl

private lemma bracketSphereIntegral_eq_zonal {m : ℕ} (s : ℝ) (x : Euc (m + 1)) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    ∃ e : sphere (0 : Euc (m + 1)) 1,
      bracketSphereIntegral s x ρ = zonalKernelIntegral m 0 s e (‖x‖ * ρ) := by
  by_cases hx0 : x = 0
  · refine ⟨unitLast (m + 1), ?_⟩
    subst hx0; rw [bracketSphereIntegral_def]; dsimp only [zonalKernelIntegral]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ by simp [mobiusBracket_zero_left])
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let e : sphere (0 : Euc (m + 1)) 1 := ⟨‖x‖⁻¹ • x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']⟩
    refine ⟨e, ?_⟩
    rw [bracketSphereIntegral_def]; dsimp only [zonalKernelIntegral]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_); dsimp only
    have hsq : mobiusBracketSq x (ρ • (ξ : Euc (m + 1))) =
        1 + (‖x‖ * ρ) ^ 2 - 2 * (‖x‖ * ρ) * inner ℝ (e : Euc (m + 1)) (ξ : Euc (m + 1)) := by
      rw [mobiusBracketSq_def, norm_smul, Real.norm_of_nonneg hρ, norm_eq_of_mem_sphere ξ,
        mul_one, real_inner_smul_right]
      have hx_eq : x = ‖x‖ • (e : Euc (m + 1)) := by
        dsimp [e]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
      conv_lhs => enter [2, 2, 2]; rw [hx_eq]
      rw [real_inner_smul_left]; ring
    rw [mobiusBracket_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (mobiusBracketSq_nonneg _ _),
      show (1 : ℝ) / 2 * -s = -s / 2 by ring, hsq, Real.rpow_zero, one_mul]

/-- **Counterexample to fixed-$r$ divergence in `Lemma` (`\ref{ocrna1}`)**: for fixed
$\|x\| \in (1/2, 1)$ and $s \ge 0$, $D_s(x, \rho) \le |\mathbb{S}^{n-1}| / (1 - \|x\|)^s$
for all $\rho \in (1/2, 1)$. -/
theorem bracketSphereIntegral_fixed_r_counterexample {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 ≤ s)
    {x : EuclideanSpace ℝ (Fin n)} (hx_lo : 1 / 2 < ‖x‖) (hx_hi : ‖x‖ < 1) :
    (∀ ρ ∈ Ioo (1 / 2 : ℝ) 1,
      bracketSphereIntegral s x ρ ≤ TauCeti.roundSphereVolume (n - 1) / (1 - ‖x‖) ^ s) ∧
    ((n : ℝ) - 1 < s → ∀ c > 0, ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1,
      bracketSphereIntegral s x ρ < c / (1 - ρ) ^ (s - (n : ℝ) + 1)) ∧
    (s = (n : ℝ) - 1 → ∀ c > 0, ∃ ρ ∈ Ioo (1 / 2 : ℝ) 1,
      bracketSphereIntegral s x ρ < c * (-Real.log (1 - ρ))) := by
  cases n with
  | zero => omega
  | succ m =>
    have h1r_pos : 0 < 1 - ‖x‖ := sub_pos.mpr hx_hi; have := isFiniteMeasure_toSphere m
    have hub : ∀ ρ ∈ Ioo (1 / 2 : ℝ) 1,
        bracketSphereIntegral s x ρ ≤ TauCeti.roundSphereVolume m / (1 - ‖x‖) ^ s := by
      intro ρ hρ; rw [bracketSphereIntegral_def]
      have hcont : Continuous (fun ξ : sphere (0 : Euc (m + 1)) 1 ↦
          (mobiusBracket x (ρ • (ξ : Euc (m + 1)))) ^ (-s)) :=
        Continuous.rpow_const (by simp_rw [mobiusBracket_def, mobiusBracketSq_def]; fun_prop)
          fun ξ ↦ Or.inl (mobiusBracket_pos_of_lt_of_le hx_hi (by
            rw [norm_smul, Real.norm_of_nonneg (by linarith [hρ.1]), norm_eq_of_mem_sphere ξ,
              mul_one]; exact hρ.2.le)).ne'
      refine (integral_mono (integrableOn_univ.mp
        (hcont.continuousOn.integrableOn_compact isCompact_univ)) (integrable_const _) fun ξ ↦
        Real.rpow_le_rpow_of_nonpos h1r_pos ?_ (neg_nonpos.mpr hs)).trans_eq (by
          rw [integral_const, MvPolynomial.toSphere_volume_fin_succ_real_univ, smul_eq_mul,
            Real.rpow_neg h1r_pos.le, div_eq_mul_inv])
      have hcs := one_sub_norm_mul_sq_le_mobiusBracketSq x (ρ • (ξ : Euc (m + 1)))
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hρ.1]),
        norm_eq_of_mem_sphere ξ, mul_one] at hcs
      rw [mobiusBracket_def]
      exact (Real.sqrt_sq h1r_pos.le).symm.trans_le (Real.sqrt_le_sqrt
        ((sq_le_sq' (by nlinarith [norm_nonneg x, hρ.2])
          (by nlinarith [norm_nonneg x, hρ.2])).trans hcs))
    refine ⟨by simpa only [Nat.succ_sub_one] using hub, fun hgt c hc ↦ ?_, fun _ c hc ↦ ?_⟩
    · let B := TauCeti.roundSphereVolume m / (1 - ‖x‖) ^ s + 1
      have hB : 0 < B := by have := TauCeti.roundSphereVolume_pos m; positivity
      let γ := s - ((m + 1 : ℕ) : ℝ) + 1; have hγ : 0 < γ := by dsimp [γ]; linarith
      let δ := min (1 / 4 : ℝ) ((c / B) ^ γ⁻¹)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hc hB) _)
      have hρ_mem : 1 - δ ∈ Ioo (1 / 2 : ℝ) 1 :=
        ⟨by linarith [min_le_left (1 / 4 : ℝ) ((c / B) ^ γ⁻¹)], by linarith⟩
      refine ⟨1 - δ, hρ_mem, ?_⟩
      have hδγ : δ ^ γ ≤ c / B :=
        (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hγ.le).trans_eq
          (by rw [← Real.rpow_mul (div_pos hc hB).le, inv_mul_cancel₀ hγ.ne', Real.rpow_one])
      have hB_le : B ≤ c / (1 - (1 - δ)) ^ γ := by
        rw [show 1 - (1 - δ) = δ by ring, le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _)]
        linarith [(le_div_iff₀ hB).mp hδγ]
      exact (hub (1 - δ) hρ_mem).trans_lt (by dsimp [B, γ] at hB_le ⊢; linarith)
    · let B := TauCeti.roundSphereVolume m / (1 - ‖x‖) ^ s + 1
      obtain ⟨ρ, hρ_mem, hlog⟩ := exists_mem_Ioo_neg_log_ge (B / c)
      refine ⟨ρ, hρ_mem, (hub ρ hρ_mem).trans_lt ?_⟩
      have hB_le : B ≤ c * (-Real.log (1 - ρ)) := by
        rw [← hlog]; linarith [(div_le_iff₀ hc).mp (le_max_right 1 (B / c))]
      dsimp [B] at hB_le; linarith

/-- **Counterexample to the logarithm sign in `Lemma` (`\ref{ocrna1}`)**: for $n \ge 2$,
$\|x\| < 1$, and $\rho \in (1/2, 1)$, $D_{n-1}(x, \rho) > 0$ whereas $\log(1 - \rho) < 0$. -/
theorem bracketSphereIntegral_critical_log_sign_counterexample {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    0 < bracketSphereIntegral ((n : ℝ) - 1) x ρ ∧ Real.log (1 - ρ) < 0 := by
  cases n with
  | zero => omega
  | succ m =>
    refine ⟨?_, Real.log_neg (sub_pos.mpr hρ.2) (by linarith [hρ.1])⟩
    obtain ⟨A₁, hA₁, _, _, _, _, _, _, hall_lo, _, _⟩ :=
      zonalKernelIntegral_master_pinch (m := m) (by omega) le_rfl (((m + 1 : ℕ) : ℝ) - 1)
    obtain ⟨e, heq⟩ :=
      bracketSphereIntegral_eq_zonal (((m + 1 : ℕ) : ℝ) - 1) x (ρ := ρ) (by linarith [hρ.1])
    rw [heq]
    exact hA₁.trans_le (hall_lo e (‖x‖ * ρ) ⟨mul_nonneg (norm_nonneg x) (by linarith [hρ.1]),
      by nlinarith [norm_nonneg x, hx, hρ.1, hρ.2]⟩)

/-- **Repaired Forelli–Rudin / Stoll trichotomy, supercritical case (`s > n - 1`)** in
$1 - \|x\|\rho$. -/
theorem bracketSphereIntegral_product_supercritical {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : (n : ℝ) - 1 < s) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ : ℝ,
      0 ≤ ρ → ‖x‖ * ρ < 1 →
        c₁ / (1 - ‖x‖ * ρ) ^ (s - (n : ℝ) + 1) ≤ bracketSphereIntegral s x ρ ∧
        bracketSphereIntegral s x ρ ≤ c₂ / (1 - ‖x‖ * ρ) ^ (s - (n : ℝ) + 1) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨c₁, hc₁, c₂, hc₂, hsup⟩ := zonalKernelIntegral_supercritical (m := m) (by omega)
      le_rfl (p := s) (by push_cast at hs; linarith)
    refine ⟨c₁, hc₁, c₂, hc₂, fun x ρ hρ hxρ ↦ ?_⟩
    obtain ⟨e, heq⟩ := bracketSphereIntegral_eq_zonal s x (ρ := ρ) hρ; rw [heq]
    have hexp : (1 - ‖x‖ * ρ) ^ ((m : ℝ) + 0 - s) =
        ((1 - ‖x‖ * ρ) ^ (s - ((m + 1 : ℕ) : ℝ) + 1))⁻¹ := by
      rw [← Real.rpow_neg (sub_pos.mpr hxρ).le]; congr 1; push_cast; ring
    simpa only [hexp, ← div_eq_mul_inv] using hsup e (‖x‖ * ρ) ⟨mul_nonneg (norm_nonneg x) hρ, hxρ⟩

/-- **Repaired Forelli–Rudin / Stoll trichotomy, critical case (`s = n - 1`)** in
$1 - \|x\|\rho$ with $-\log(1 - \|x\|\rho)$. -/
theorem bracketSphereIntegral_product_critical {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      (∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ : ℝ,
        0 ≤ ρ → 1 / 2 ≤ ‖x‖ * ρ → ‖x‖ * ρ < 1 →
          c₁ * (-Real.log (1 - ‖x‖ * ρ)) ≤ bracketSphereIntegral ((n : ℝ) - 1) x ρ) ∧
      (∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ : ℝ,
        0 ≤ ρ → ‖x‖ * ρ < 1 →
          bracketSphereIntegral ((n : ℝ) - 1) x ρ ≤ c₂ * (1 - Real.log (1 - ‖x‖ * ρ))) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨c₁, hc₁, c₂, hc₂, hlo, hhi⟩ := zonalKernelIntegral_critical (m := m) (by omega)
      le_rfl (p := ((m + 1 : ℕ) : ℝ) - 1) (by push_cast; ring)
    refine ⟨c₁, hc₁, c₂, hc₂, fun x ρ hρ hlo' hhi' ↦ ?_, fun x ρ hρ hhi' ↦ ?_⟩
    · obtain ⟨e, heq⟩ := bracketSphereIntegral_eq_zonal (((m + 1 : ℕ) : ℝ) - 1) x (ρ := ρ) hρ
      rw [heq]; exact hlo e (‖x‖ * ρ) ⟨hlo', hhi'⟩
    · obtain ⟨e, heq⟩ := bracketSphereIntegral_eq_zonal (((m + 1 : ℕ) : ℝ) - 1) x (ρ := ρ) hρ
      rw [heq]; exact hhi e (‖x‖ * ρ) ⟨mul_nonneg (norm_nonneg x) hρ, hhi'⟩

/-- **Repaired Forelli–Rudin / Stoll trichotomy, subcritical case (`s < n - 1`)** in
$1 - \|x\|\rho$. -/
theorem bracketSphereIntegral_product_subcritical {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s < (n : ℝ) - 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ : ℝ,
      0 ≤ ρ → ‖x‖ * ρ < 1 →
        c₁ ≤ bracketSphereIntegral s x ρ ∧ bracketSphereIntegral s x ρ ≤ c₂ := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨c₁, hc₁, c₂, hc₂, hsub⟩ := zonalKernelIntegral_subcritical (m := m) (by omega)
      le_rfl (p := s) (by push_cast at hs; linarith)
    refine ⟨c₁, hc₁, c₂, hc₂, fun x ρ hρ hxρ ↦ ?_⟩
    obtain ⟨e, heq⟩ := bracketSphereIntegral_eq_zonal s x (ρ := ρ) hρ
    rw [heq]; exact hsub e (‖x‖ * ρ) ⟨mul_nonneg (norm_nonneg x) hρ, hxρ⟩

/-- **Diagonal Forelli–Rudin / Stoll trichotomy** along $\|x\| = \rho \in [1/2, 1)$ across all
three regimes $s > n - 1$, $s = n - 1$, and $s < n - 1$. -/
theorem bracketSphereIntegral_diagonal_trichotomy {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    ((n : ℝ) - 1 < s →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1,
        ‖x‖ = ρ →
          c₁ / (1 - ρ) ^ (s - (n : ℝ) + 1) ≤ bracketSphereIntegral s x ρ ∧
          bracketSphereIntegral s x ρ ≤ c₂ / (1 - ρ) ^ (s - (n : ℝ) + 1)) ∧
    (s = (n : ℝ) - 1 →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1,
        ‖x‖ = ρ →
          c₁ * (-Real.log (1 - ρ)) ≤ bracketSphereIntegral s x ρ ∧
          bracketSphereIntegral s x ρ ≤ c₂ * (1 - Real.log (1 - ρ))) ∧
    (s < (n : ℝ) - 1 →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ (x : EuclideanSpace ℝ (Fin n)), ∀ ρ ∈ Ico (1 / 2 : ℝ) 1,
        ‖x‖ = ρ →
          c₁ ≤ bracketSphereIntegral s x ρ ∧ bracketSphereIntegral s x ρ ≤ c₂) := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨a₁, ha₁, a₂, ha₂, hsup⟩ := bracketSphereIntegral_product_supercritical hn hs
    let γ := s - (n : ℝ) + 1; have hγ : 0 < γ := by dsimp [γ]; linarith
    refine ⟨a₁ / (2 : ℝ) ^ γ, by positivity, a₂, ha₂, fun x ρ hρ hnorm ↦ ?_⟩
    obtain ⟨hl, hu⟩ := hsup x ρ (by linarith [hρ.1]) (by rw [hnorm]; nlinarith [hρ.1, hρ.2])
    rw [hnorm, show 1 - ρ * ρ = (1 - ρ) * (1 + ρ) by ring] at hl hu
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hpow_le : ((1 - ρ) * (1 + ρ)) ^ γ ≤ (2 : ℝ) ^ γ * (1 - ρ) ^ γ := by
      rw [Real.mul_rpow h1ρ.le (by linarith [hρ.1]), mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by linarith [hρ.1]) (by linarith [hρ.2]) hγ.le)
        (Real.rpow_nonneg h1ρ.le _)
    have hpow_ge : (1 - ρ) ^ γ ≤ ((1 - ρ) * (1 + ρ)) ^ γ :=
      Real.rpow_le_rpow h1ρ.le (by nlinarith [h1ρ, hρ.1]) hγ.le
    refine ⟨?_, hu.trans (div_le_div_of_nonneg_left ha₂.le (Real.rpow_pos_of_pos h1ρ _) hpow_ge)⟩
    rw [div_div]
    exact (div_le_div_of_nonneg_left ha₁.le (Real.rpow_pos_of_pos (by nlinarith [h1ρ, hρ.1]) _)
      hpow_le).trans hl
  · subst hs
    obtain ⟨a₁, ha₁, a₂, ha₂, hlo, hhi⟩ := bracketSphereIntegral_product_critical hn
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨A₁, hA₁, _, _, _, _, _, _, hall_lo, _, _⟩ :=
        zonalKernelIntegral_master_pinch (m := m) (by omega) le_rfl (((m + 1 : ℕ) : ℝ) - 1)
      have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
      let θ := min (A₁ / Real.log 4) (a₁ / 2)
      refine ⟨θ, lt_min (div_pos hA₁ hlog4) (half_pos ha₁), a₂, ha₂, fun x ρ hρ hnorm ↦ ?_⟩
      have hρ2_hi : ‖x‖ * ρ < 1 := by rw [hnorm]; nlinarith [hρ.1, hρ.2]
      have hu := hhi x ρ (by linarith [hρ.1]) hρ2_hi
      set t := 1 - ρ; have ht_pos : 0 < t := sub_pos.mpr hρ.2
      have hneg_log_nn : 0 ≤ -Real.log t := by
        linarith [Real.log_nonpos ht_pos.le (by linarith [hρ.1])]
      have hlog_upper : -Real.log (1 - ‖x‖ * ρ) ≤ -Real.log t := by
        linarith [Real.log_le_log ht_pos (y := 1 - ‖x‖ * ρ)
          (by rw [hnorm]; dsimp [t]; nlinarith [hρ.1, hρ.2])]
      refine ⟨?_, hu.trans (by nlinarith [ha₂, hlog_upper])⟩
      rcases le_or_gt t (1 / 4) with ht4 | ht4
      · have hρ2_lo : 1 / 2 ≤ ‖x‖ * ρ := by rw [hnorm]; dsimp [t] at ht4; nlinarith
        have hprod_le : 1 - ‖x‖ * ρ ≤ Real.sqrt t := by
          have : 1 - ‖x‖ * ρ ≤ 2 * t := by rw [hnorm]; dsimp [t]; nlinarith [hρ.2]
          linarith [(Real.le_sqrt (by linarith) ht_pos.le).mpr (by nlinarith : (2 * t) ^ 2 ≤ t)]
        have h1 : (1 / 2 : ℝ) * (-Real.log t) ≤ -Real.log (1 - ‖x‖ * ρ) := by
          have := Real.log_le_log (sub_pos.mpr hρ2_hi) hprod_le
          rw [Real.log_sqrt ht_pos.le] at this; linarith
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hneg_log_nn).trans
          ((by nlinarith [ha₁, h1] : a₁ / 2 * (-Real.log t) ≤ a₁ * (-Real.log (1 - ‖x‖ * ρ))).trans
            (hlo x ρ (by linarith [hρ.1]) hρ2_lo hρ2_hi))
      · obtain ⟨e, heq⟩ :=
          bracketSphereIntegral_eq_zonal (((m + 1 : ℕ) : ℝ) - 1) x (ρ := ρ) (by linarith [hρ.1])
        have hlog_le : -Real.log t ≤ Real.log 4 := by
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) ht4.le
          rw [one_div, Real.log_inv] at this; linarith
        rw [heq]
        exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hneg_log_nn).trans
          ((mul_le_mul_of_nonneg_left hlog_le (div_pos hA₁ hlog4).le).trans
            ((div_mul_cancel₀ _ hlog4.ne').trans_le
              (hall_lo e (‖x‖ * ρ) ⟨mul_nonneg (norm_nonneg x) (by linarith [hρ.1]), hρ2_hi⟩)))
  · obtain ⟨c₁, hc₁, c₂, hc₂, hsub⟩ := bracketSphereIntegral_product_subcritical hn hs
    exact ⟨c₁, hc₁, c₂, hc₂, fun x ρ hρ hnorm ↦
      hsub x ρ (by linarith [hρ.1]) (by rw [hnorm]; nlinarith [hρ.1, hρ.2])⟩

end Papers.arxiv_2410_01271
