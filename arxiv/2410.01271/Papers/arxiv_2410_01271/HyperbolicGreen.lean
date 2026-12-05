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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2410_01271.MobiusTransformations
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Hyperbolic Green Function and Stoll's Sub-ball Representation Formula

This module formalizes the radial hyperbolic Green profile $g(r, t)$, unit-ball profile
$g(r) = g(r, 1)$, hyperbolic Green kernel $G_h(x, y)$, its harmonicity, boundary and origin
asymptotics, integrability on sub-balls, and Stoll's sub-ball representation formula
(`\ref{HypBr}`, with the corrected sign and a concrete counterexample) from M. Mateljević,
N. Mutavdžić, and B. Purtić, *"Green function for $T_\alpha$-Laplacian in higher dimensions"*
(`arXiv:2410.01271v1`, `main.tex` lines 383–393 and 422–432), unconditionally under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01271.hyperbolicGreenProfile`,
  `Papers.arxiv_2410_01271.hyperbolicGreenProfileUnit`,
  `Papers.arxiv_2410_01271.hyperbolicGreenKernel`: the radial Green profile $g(r, t)$,
  unit-ball profile $g(r) = g(r, 1)$, and hyperbolic Green kernel $G_h(x, y) = g(\|\varphi_y(x)\|)$.
* `Papers.arxiv_2410_01271.tAlphaOp_hyperbolicGreenProfile_eq_zero`,
  `Papers.arxiv_2410_01271.hyperbolicLaplacian_hyperbolicGreenProfile_eq_zero`: $T_{n - 2}$- and
  $\Delta_h$-harmonicity of $x \mapsto g(\|x\|, r)$ away from the origin.
* `Papers.arxiv_2410_01271.hyperbolicGreenProfileUnit_asymp_boundary`,
  `Papers.arxiv_2410_01271.hyperbolicGreenProfile_le_inv_pow`,
  `Papers.arxiv_2410_01271.hyperbolicGreenProfileUnit_le_global`,
  `Papers.arxiv_2410_01271.integrableOn_hyperbolicGreenProfile_ball`: boundary/origin bounds and
  ball integrability of the radial hyperbolic Green profile.
* `Papers.arxiv_2410_01271.stoll_hyperbolic_subball_formula`: Stoll's Lemma 3.2 (`\ref{HypBr}`)
  with the corrected minus sign on the hyperbolic Green integral, together with
  `Papers.arxiv_2410_01271.stoll_hyperbolic_subball_sign_counterexample`.

## Source correspondence

* `main.tex` lines 383–393: `hyperbolicGreenProfile`, `hyperbolicGreenProfileUnit`,
  `hyperbolicGreenKernel`, `hyperbolicGreenKernel_eq_profile_mobiusMap`,
  `hyperbolicGreenKernel_comm`.
* `main.tex` lines 422–432 (`\ref{HypBr}`): `stoll_hyperbolic_subball_formula`,
  `stoll_hyperbolic_subball_sign_counterexample`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2410_01271

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private lemma toSphere_real_univ_eq_roundSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (Euc n)).toSphere.real univ = TauCeti.roundSphereVolume (n - 1) := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    show (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 by norm_cast; omega,
    ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (n - 1),
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos (n - 1)).le]

private lemma continuousOn_hyperbolicLaplacian {n : ℕ} {u : Euc n → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) :
    ContinuousOn (hyperbolicLaplacian u) (ball 0 1) := by
  have : hyperbolicLaplacian u = fun x ↦ (1 - ‖x‖ ^ 2) * tAlphaOp ((n : ℝ) - 2) u x :=
    funext (hyperbolicLaplacian_eq_mul_tAlphaOp u)
  rw [this]
  exact (continuousOn_const.sub (continuousOn_id.norm.pow 2)).mul
    (continuousOn_tAlphaOp _ hu isOpen_ball)

private lemma ball_diff_zero_ae_eq {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    (ball (0 : Euc n) r \ {0}) =ᵐ[volume] ball (0 : Euc n) r := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [ae_eq_set]
  exact ⟨by simp, measure_mono_null (fun x hx ↦ by
    by_contra hx0; exact hx.2 ⟨hx.1, hx0⟩) (measure_singleton (0 : Euc n))⟩

/-! ### 1. Hyperbolic Green Profile `g(r, t)` and Kernel `G_h(x, y)` -/

section GreenProfile

/-- Radial hyperbolic Green profile
$g(r, t) = \int_r^t \frac{(1 - s^2)^{n - 2}}{s^{n - 1}}\,ds$. -/
def hyperbolicGreenProfile (n : ℕ) (r t : ℝ) : ℝ :=
  ∫ s in r..t, (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)

/-- Definitional unfolding of `hyperbolicGreenProfile`. -/
theorem hyperbolicGreenProfile_def (n : ℕ) :
    hyperbolicGreenProfile n = fun r t ↦ ∫ s in r..t, (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1) := by
  ext r t; rw [hyperbolicGreenProfile]

/-- Pointwise evaluation of `hyperbolicGreenProfile`. -/
theorem hyperbolicGreenProfile_apply (n : ℕ) (r t : ℝ) :
    hyperbolicGreenProfile n r t = ∫ s in r..t, (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1) := by
  rw [hyperbolicGreenProfile]

/-- Unit-ball hyperbolic Green profile $g(r) = g(r, 1)$. -/
def hyperbolicGreenProfileUnit (n : ℕ) (r : ℝ) : ℝ :=
  hyperbolicGreenProfile n r 1

/-- Definitional unfolding of `hyperbolicGreenProfileUnit`. -/
theorem hyperbolicGreenProfileUnit_def (n : ℕ) :
    hyperbolicGreenProfileUnit n = fun r ↦ hyperbolicGreenProfile n r 1 := by
  ext r; rw [hyperbolicGreenProfileUnit]

/-- Pointwise evaluation of `hyperbolicGreenProfileUnit`. -/
theorem hyperbolicGreenProfileUnit_apply (n : ℕ) (r : ℝ) :
    hyperbolicGreenProfileUnit n r = hyperbolicGreenProfile n r 1 := by
  rw [hyperbolicGreenProfileUnit]

/-- Hyperbolic Green function $G_h(x, y) = g(\|x - y\| / [x, y])$ on $\mathbb{B}^n$. -/
def hyperbolicGreenKernel (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  hyperbolicGreenProfileUnit n (‖x - y‖ / mobiusBracket x y)

/-- Definitional unfolding of `hyperbolicGreenKernel`. -/
theorem hyperbolicGreenKernel_def (n : ℕ) :
    hyperbolicGreenKernel n = fun x y ↦
      hyperbolicGreenProfileUnit n (‖x - y‖ / mobiusBracket x y) := by
  ext x y; rw [hyperbolicGreenKernel]

/-- Pointwise evaluation of `hyperbolicGreenKernel`. -/
theorem hyperbolicGreenKernel_apply (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    hyperbolicGreenKernel n x y = hyperbolicGreenProfileUnit n (‖x - y‖ / mobiusBracket x y) := by
  rw [hyperbolicGreenKernel]

/-- Vanishing on the boundary $|x| = r$: $g(r, r) = 0$. -/
@[simp] theorem hyperbolicGreenProfile_self (n : ℕ) (r : ℝ) :
    hyperbolicGreenProfile n r r = 0 := by
  simp [hyperbolicGreenProfile_apply]

/-- Vanishing of the unit-ball profile at $r = 1$: $g(1) = 0$. -/
@[simp] theorem hyperbolicGreenProfileUnit_one (n : ℕ) :
    hyperbolicGreenProfileUnit n 1 = 0 :=
  hyperbolicGreenProfile_self n 1

/-- Symmetry of the hyperbolic Green kernel: $G_h(x, y) = G_h(y, x)$. -/
theorem hyperbolicGreenKernel_comm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    hyperbolicGreenKernel n x y = hyperbolicGreenKernel n y x := by
  rw [hyperbolicGreenKernel_apply, hyperbolicGreenKernel_apply, norm_sub_rev, mobiusBracket_comm]

/-- Left evaluation at the origin: $G_h(0, y) = g(\|y\|)$. -/
@[simp] theorem hyperbolicGreenKernel_zero_left (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    hyperbolicGreenKernel n 0 y = hyperbolicGreenProfileUnit n ‖y‖ := by
  simp [hyperbolicGreenKernel_apply]

/-- Right evaluation at the origin: $G_h(x, 0) = g(\|x\|)$. -/
@[simp] theorem hyperbolicGreenKernel_zero_right (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicGreenKernel n x 0 = hyperbolicGreenProfileUnit n ‖x‖ := by
  simp [hyperbolicGreenKernel_apply]

/-- Möbius-map identity $G_h(x, y) = g(\|\varphi_y(x)\|)$ whenever $[y, x]^2 \ne 0$. -/
theorem hyperbolicGreenKernel_eq_profile_mobiusMap {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq y x ≠ 0) :
    hyperbolicGreenKernel n x y = hyperbolicGreenProfileUnit n ‖mobiusMap y x‖ := by
  rw [hyperbolicGreenKernel_apply, norm_mobiusMap h, mobiusBracket_comm]

/-- Symmetric Möbius-map identity $G_h(x, y) = g(\|\varphi_x(y)\|)$ whenever $[x, y]^2 \ne 0$. -/
theorem hyperbolicGreenKernel_eq_profile_mobiusMap_left {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : mobiusBracketSq x y ≠ 0) :
    hyperbolicGreenKernel n x y = hyperbolicGreenProfileUnit n ‖mobiusMap x y‖ := by
  rw [hyperbolicGreenKernel_comm, hyperbolicGreenKernel_eq_profile_mobiusMap h]

private lemma continuousOn_greenIntegrand (n : ℕ) :
    ContinuousOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)) (Ioi 0) :=
  ((continuousOn_const.sub (continuousOn_pow 2)).pow _).div (continuousOn_pow _) fun _ hs ↦
    pow_ne_zero _ (mem_Ioi.mp hs).ne'

private lemma intervalIntegrable_greenIntegrand (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)) volume a b := by
  refine (continuousOn_greenIntegrand n).mono (fun s hs ↦ ?_) |>.intervalIntegrable
  have hmin : 0 < min a b := lt_min ha hb
  exact lt_of_lt_of_le hmin hs.1

/-- Nonnegativity of $g(r, t)$ for $0 < r \le t \le 1$. -/
theorem hyperbolicGreenProfile_nonneg {n : ℕ} {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    0 ≤ hyperbolicGreenProfile n r t := by
  rw [hyperbolicGreenProfile_apply]
  refine intervalIntegral.integral_nonneg hrt fun s hs ↦ ?_
  have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
  have hs1 : s ≤ 1 := hs.2.trans ht
  exact div_nonneg (pow_nonneg (by nlinarith) _) (pow_nonneg hs0.le _)

/-- Nonnegativity of $g(r) = g(r, 1)$ for $0 < r \le 1$. -/
theorem hyperbolicGreenProfileUnit_nonneg {n : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    0 ≤ hyperbolicGreenProfileUnit n r :=
  hyperbolicGreenProfile_nonneg hr hr1 le_rfl

/-- Strict positivity of $g(r, t)$ for $0 < r < t \le 1$. -/
theorem hyperbolicGreenProfile_pos {n : ℕ} {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t ≤ 1) :
    0 < hyperbolicGreenProfile n r t := by
  rw [hyperbolicGreenProfile_apply]
  refine intervalIntegral.integral_pos hrt
    ((continuousOn_greenIntegrand n).mono fun s hs ↦ lt_of_lt_of_le hr hs.1)
    (fun s hs ↦ div_nonneg (pow_nonneg (by nlinarith [hs.1, hs.2.trans ht]) _)
      (pow_nonneg (hr.trans hs.1).le _))
    ⟨(r + t) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have hm0 : 0 < (r + t) / 2 := by linarith
  have hm1 : (r + t) / 2 < 1 := by linarith
  exact div_pos (pow_pos (by nlinarith) _) (pow_pos hm0 _)

/-- Monotonicity of $g(r, t)$ in the upper endpoint $t \in [r, 1]$. -/
theorem hyperbolicGreenProfile_mono_right {n : ℕ} {r t₁ t₂ : ℝ} (hr : 0 < r) (h1 : r ≤ t₁)
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1) :
    hyperbolicGreenProfile n r t₁ ≤ hyperbolicGreenProfile n r t₂ := by
  have ht₁ : 0 < t₁ := lt_of_lt_of_le hr h1
  have ht₂ : 0 < t₂ := lt_of_lt_of_le ht₁ h12
  have hnn := hyperbolicGreenProfile_nonneg (n := n) ht₁ h12 h2
  rw [hyperbolicGreenProfile_apply] at hnn
  rw [hyperbolicGreenProfile_apply, hyperbolicGreenProfile_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_greenIntegrand n hr ht₁)
      (intervalIntegrable_greenIntegrand n ht₁ ht₂)]
  linarith

/-- Comparison $g(r, t) \le g(r)$ for $0 < r \le t \le 1$. -/
theorem hyperbolicGreenProfile_le_unit {n : ℕ} {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    hyperbolicGreenProfile n r t ≤ hyperbolicGreenProfileUnit n r :=
  hyperbolicGreenProfile_mono_right hr hrt ht le_rfl

private lemma stronglyMeasurable_greenIntegrand (n : ℕ) :
    StronglyMeasurable (fun s : ℝ ↦ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)) :=
  (((measurable_const.sub (measurable_id.pow_const 2)).pow_const _).div
    (measurable_id.pow_const _)).stronglyMeasurable

/-- Derivative of $r \mapsto g(r, t)$ for $r > 0$ and $t > 0$. -/
theorem hasDerivAt_hyperbolicGreenProfile {n : ℕ} {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun u ↦ hyperbolicGreenProfile n u t) (-((1 - r ^ 2) ^ (n - 2) / r ^ (n - 1))) r :=
  by
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)) r :=
    (continuousOn_greenIntegrand n).continuousAt (Ioi_mem_nhds hr)
  rw [show (fun u ↦ hyperbolicGreenProfile n u t) =
      fun u ↦ ∫ s in u..t, (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1) from
    funext fun u ↦ hyperbolicGreenProfile_apply n u t]
  exact intervalIntegral.integral_hasDerivAt_left (intervalIntegrable_greenIntegrand n hr ht)
    (stronglyMeasurable_greenIntegrand n).stronglyMeasurableAtFilter hcont

/-- Continuity of $t \mapsto g(r, t)$ on $(0, \infty)$ for fixed $r > 0$. -/
theorem continuousOn_hyperbolicGreenProfile_right {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun t ↦ hyperbolicGreenProfile n r t) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hcont : ContinuousAt (fun s : ℝ ↦ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1)) t :=
    (continuousOn_greenIntegrand n).continuousAt (Ioi_mem_nhds ht0)
  rw [show (fun s ↦ hyperbolicGreenProfile n r s) =
      fun s ↦ ∫ x in r..s, (1 - x ^ 2) ^ (n - 2) / x ^ (n - 1) from
    funext fun s ↦ hyperbolicGreenProfile_apply n r s]
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_greenIntegrand n hr ht0)
    (stronglyMeasurable_greenIntegrand n).stronglyMeasurableAtFilter hcont).continuousAt
    |>.continuousWithinAt

/-- Derivative of the squared-radius profile $u \mapsto g(\sqrt{u}, t)$ on $u > 0$ ($n \ge 1$). -/
private lemma hasDerivAt_hyperbolicGreenProfile_sqrt {n : ℕ} (hn : 1 ≤ n) {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) :
    HasDerivAt (fun v ↦ hyperbolicGreenProfile n (Real.sqrt v) t)
      (-((1 : ℝ) / 2) * (1 - u) ^ (n - 2) * u ^ (-(n : ℝ) / 2)) u := by
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hcomp := (hasDerivAt_hyperbolicGreenProfile (n := n) hsq_pos ht).comp u
    (Real.hasDerivAt_sqrt hu.ne')
  refine hcomp.congr_deriv ?_
  rw [Real.sq_sqrt hu.le]
  have hpow : Real.sqrt u ^ (n - 1) * Real.sqrt u = u ^ ((n : ℝ) / 2) := by
    rw [← pow_succ, Nat.sub_add_cancel hn, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hu.le]
    congr 1; ring
  have hneg : u ^ (-(n : ℝ) / 2) = (u ^ ((n : ℝ) / 2))⁻¹ := by
    rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hu.le]
  rw [hneg, ← hpow]
  field_simp [hsq_pos.ne']

/-- Smoothness ($C^2$) of $u \mapsto g(\sqrt{u}, t)$ at every $u > 0$ ($n \ge 1$). -/
private lemma contDiffAt_hyperbolicGreenProfile_sqrt {n : ℕ} (hn : 1 ≤ n) {u t : ℝ}
    (hu : 0 < u) (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun v ↦ hyperbolicGreenProfile n (Real.sqrt v) t) u := by
  let f : ℝ → ℝ := fun v ↦ hyperbolicGreenProfile n (Real.sqrt v) t
  let g : ℝ → ℝ := fun v ↦ -((1 : ℝ) / 2) * (1 - v) ^ (n - 2) * v ^ (-(n : ℝ) / 2)
  have hfd : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt f (g v) v := fun v hv ↦
    hasDerivAt_hyperbolicGreenProfile_sqrt hn hv ht
  have hg_cd : ContDiffOn ℝ (1 : ℕ) g (Ioi 0) := fun v hv ↦ by
    have hv0 : (v : ℝ) ≠ 0 := (mem_Ioi.mp hv).ne'
    exact ((contDiffAt_const.mul ((contDiffAt_const.sub contDiffAt_id).pow _)).mul
      (contDiffAt_id.rpow_const_of_ne hv0)).contDiffWithinAt
  have hf_cd : ContDiffOn ℝ 2 f (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun v hv ↦ (hfd v hv).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h; simp at h
    · exact hg_cd.congr fun v hv ↦ (hfd v hv).deriv
  exact hf_cd.contDiffAt (Ioi_mem_nhds hu)

/-- $C^2$ regularity of $x \mapsto g(\|x\|, r)$ on $\mathbb{B}^n \setminus \{0\}$ ($n \ge 1$). -/
theorem contDiffOn_hyperbolicGreenProfile_norm {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ hyperbolicGreenProfile n ‖x‖ r)
      (ball 0 1 \ {0}) := by
  intro x hx
  have hx0 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hx.2))
  have hcomp : ContDiffAt ℝ 2
      (fun y : Euc n ↦ hyperbolicGreenProfile n (Real.sqrt (‖y‖ ^ 2)) r) x :=
    (contDiffAt_hyperbolicGreenProfile_sqrt hn hx0 hr).comp x (contDiff_norm_sq ℝ).contDiffAt
  have heq : (fun y : Euc n ↦ hyperbolicGreenProfile n (Real.sqrt (‖y‖ ^ 2)) r) =
      fun y ↦ hyperbolicGreenProfile n ‖y‖ r := by
    funext y; rw [Real.sqrt_sq (norm_nonneg y)]
  rw [heq] at hcomp
  exact hcomp.contDiffWithinAt

/-- Euler radial derivative of $x \mapsto g(\|x\|, r)$ away from the origin. -/
theorem radialDeriv_hyperbolicGreenProfile {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    radialDeriv (fun y : EuclideanSpace ℝ (Fin n) ↦ hyperbolicGreenProfile n ‖y‖ r) x =
      -((1 - ‖x‖ ^ 2) ^ (n - 2) / ‖x‖ ^ (n - 2)) := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have heq : (fun y : Euc n ↦ hyperbolicGreenProfile n ‖y‖ r) =
      fun y ↦ hyperbolicGreenProfile n (Real.sqrt (‖y‖ ^ 2)) r := by
    funext y; rw [Real.sqrt_sq (norm_nonneg y)]
  have hd := hasDerivAt_hyperbolicGreenProfile_sqrt (n := n) (by omega) hsq_pos hr
  rw [heq, radialDeriv_comp_norm_sq hd.differentiableAt, hd.deriv]
  have hrpow : (‖x‖ ^ 2) ^ (-(n : ℝ) / 2) = (‖x‖ ^ n)⁻¹ := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnorm_pos.le,
      show (2 : ℕ) * (-(n : ℝ) / 2) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg hnorm_pos.le, Real.rpow_natCast]
  have hpow : ‖x‖ ^ n = ‖x‖ ^ 2 * ‖x‖ ^ (n - 2) := by
    rw [← pow_add, show 2 + (n - 2) = n by omega]
  rw [hrpow, hpow]
  field_simp [hnorm_pos.ne']

/-- The radial hyperbolic Green profile is $T_{n - 2}$-harmonic away from the origin. -/
theorem tAlphaOp_hyperbolicGreenProfile_eq_zero {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    tAlphaOp ((n : ℝ) - 2)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ hyperbolicGreenProfile n ‖y‖ r) x = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnorm_pos
  set u : ℝ := ‖x‖ ^ 2
  let f : ℝ → ℝ := fun v ↦ hyperbolicGreenProfile n (Real.sqrt v) r
  let g : ℝ → ℝ := fun v ↦ -((1 : ℝ) / 2) * (1 - v) ^ (n - 2) * v ^ (-(n : ℝ) / 2)
  have heq : (fun y : Euc n ↦ hyperbolicGreenProfile n ‖y‖ r) = fun y ↦ f (‖y‖ ^ 2) := by
    funext y; dsimp only [f]; rw [Real.sqrt_sq (norm_nonneg y)]
  rw [heq, tAlphaOp_comp_norm_sq ((n : ℝ) - 2) (contDiffAt_hyperbolicGreenProfile_sqrt hn1 hu hr)]
  have hd1 : deriv f u = g u := (hasDerivAt_hyperbolicGreenProfile_sqrt hn1 hu hr).deriv
  have hev : deriv f =ᶠ[𝓝 u] g := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (hasDerivAt_hyperbolicGreenProfile_sqrt hn1 hv hr).deriv
  have hd1sub : HasDerivAt (fun v : ℝ ↦ (1 - v) ^ (n - 2))
      (-(((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3))) u := by
    have h := (hasDerivAt_pow (n - 2) (1 - u)).comp u ((hasDerivAt_id u).const_sub 1)
    have hidx : n - 2 - 1 = n - 3 := by omega
    rw [hidx] at h
    exact h.congr_deriv (by ring)
  have hdpow : HasDerivAt (fun v : ℝ ↦ v ^ (-(n : ℝ) / 2))
      ((-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hdg : HasDerivAt g
      ((-((1 : ℝ) / 2) * -(((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3))) * u ^ (-(n : ℝ) / 2) +
        (-((1 : ℝ) / 2) * (1 - u) ^ (n - 2)) * ((-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2 - 1))) u :=
    (hd1sub.const_mul (-((1 : ℝ) / 2))).mul hdpow
  have hd2 : deriv (deriv f) u =
      (-((1 : ℝ) / 2) * -(((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3))) * u ^ (-(n : ℝ) / 2) +
        (-((1 : ℝ) / 2) * (1 - u) ^ (n - 2)) * ((-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2 - 1)) := by
    rw [hev.deriv_eq, hdg.deriv]
  have hurpow : u * u ^ (-(n : ℝ) / 2 - 1) = u ^ (-(n : ℝ) / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hu.ne']; congr 1; ring
  have hterm1 : (1 - u) * (((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3)) =
      ((n : ℝ) - 2) * (1 - u) ^ (n - 2) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · norm_num
    · have hsub : (n - 3) + 1 = n - 2 := by omega
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn]; norm_num
      rw [hcast, ← mul_assoc, mul_comm (1 - u), mul_assoc, mul_comm (1 - u), ← pow_succ, hsub]
  rw [hd1, hd2]
  dsimp only [g]
  calc
    4 * (u * (1 - u) *
          ((-((1 : ℝ) / 2) * -(((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3))) * u ^ (-(n : ℝ) / 2) +
            (-((1 : ℝ) / 2) * (1 - u) ^ (n - 2)) * ((-(n : ℝ) / 2) * u ^ (-(n : ℝ) / 2 - 1))) +
        ((n : ℝ) / 2 - ((n : ℝ) / 2 - ((n : ℝ) - 2)) * u) *
          (-((1 : ℝ) / 2) * (1 - u) ^ (n - 2) * u ^ (-(n : ℝ) / 2)) +
        ((n : ℝ) - 2 - ((n : ℝ) - 2)) * ((n : ℝ) - 2) / 4 * f u)
      = 4 * ((1 / 2) * u * ((1 - u) * (((n - 2 : ℕ) : ℝ) * (1 - u) ^ (n - 3))) *
            u ^ (-(n : ℝ) / 2) +
          (1 / 2) * ((n : ℝ) / 2) * (1 - u) * (1 - u) ^ (n - 2) * (u * u ^ (-(n : ℝ) / 2 - 1)) -
          (1 / 2) * ((n : ℝ) / 2 - ((n : ℝ) / 2 - ((n : ℝ) - 2)) * u) * (1 - u) ^ (n - 2) *
            u ^ (-(n : ℝ) / 2)) := by ring
    _ = 0 := by rw [hterm1, hurpow]; ring

/-- The radial hyperbolic Green profile is $\Delta_h$-harmonic away from the origin. -/
theorem hyperbolicLaplacian_hyperbolicGreenProfile_eq_zero {n : ℕ} (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    hyperbolicLaplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ hyperbolicGreenProfile n ‖y‖ r) x = 0 :=
  by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_hyperbolicGreenProfile_eq_zero hn hr hx,
    mul_zero]

/-- Boundary asymptotics of $g(r) = g(r, 1)$ for $n \ge 3$ and $0 < r \le 1$:
$(1 - r)^{n - 1} / (n - 1) \le g(r) \le 2^{n - 2}(1 - r)^{n - 1} / ((n - 1) r^{n - 1})$. -/
theorem hyperbolicGreenProfileUnit_asymp_boundary {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (1 - r) ^ (n - 1) / ((n : ℝ) - 1) ≤ hyperbolicGreenProfileUnit n r ∧
      hyperbolicGreenProfileUnit n r ≤
        2 ^ (n - 2) * (1 - r) ^ (n - 1) / (((n : ℝ) - 1) * r ^ (n - 1)) := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hne : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hci : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (n - 2)) volume r 1 :=
    ((continuous_const.sub continuous_id).pow (n - 2)).intervalIntegrable r 1
  have hpow_int : ∫ s in r..1, (1 - s) ^ (n - 2) = (1 - r) ^ (n - 1) / ((n : ℝ) - 1) := by
    have hd : ∀ s ∈ uIcc r 1,
        HasDerivAt (fun t : ℝ ↦ -((1 - t) ^ (n - 1) / ((n : ℝ) - 1))) ((1 - s) ^ (n - 2)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n - 1))
          (-(((n - 1 : ℕ) : ℝ) * (1 - s) ^ (n - 2))) s := by
        have h := (hasDerivAt_pow (n - 1) (1 - s)).comp s ((hasDerivAt_id s).const_sub 1)
        have hidx : n - 1 - 1 = n - 2 := by omega
        rw [hidx] at h
        exact h.congr_deriv (by ring)
      refine (h1.div_const ((n : ℝ) - 1)).neg.congr_deriv ?_
      rw [hn1]; field_simp [hne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci]
    have h0 : (0 : ℝ) ^ (n - 1) = 0 := zero_pow (by omega)
    simp [h0]
  have hgi := intervalIntegrable_greenIntegrand n hr0 zero_lt_one
  constructor
  · rw [← hpow_int, hyperbolicGreenProfileUnit_apply, hyperbolicGreenProfile_apply]
    refine intervalIntegral.integral_mono_on hr1 hci hgi fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le hr0 hs.1
    have hspow_le : s ^ (n - 1) ≤ 1 := pow_le_one₀ hs0.le hs.2
    have h1s : 1 - s ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have hnum : (1 - s) ^ (n - 2) ≤ (1 - s ^ 2) ^ (n - 2) :=
      pow_le_pow_left₀ (by linarith [hs.2]) h1s _
    calc (1 - s) ^ (n - 2)
        = (1 - s) ^ (n - 2) / 1 := (div_one _).symm
      _ ≤ (1 - s ^ 2) ^ (n - 2) / s ^ (n - 1) :=
          div_le_div₀ (pow_nonneg (by nlinarith [hs.1, hs.2]) _) hnum (pow_pos hs0 _) hspow_le
  · rw [hyperbolicGreenProfileUnit_apply, hyperbolicGreenProfile_apply]
    have hrpow : 0 < r ^ (n - 1) := pow_pos hr0 _
    have hconst : ∫ s in r..1, (2 ^ (n - 2) / r ^ (n - 1)) * (1 - s) ^ (n - 2) =
        2 ^ (n - 2) * (1 - r) ^ (n - 1) / (((n : ℝ) - 1) * r ^ (n - 1)) := by
      rw [intervalIntegral.integral_const_mul, hpow_int]; field_simp [hne, hrpow.ne']
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hr1 hgi (hci.const_mul _) fun s hs ↦ ?_
    have h1s : 1 - s ^ 2 ≤ 2 * (1 - s) := by nlinarith [hs.1, hs.2]
    have hnum : (1 - s ^ 2) ^ (n - 2) ≤ 2 ^ (n - 2) * (1 - s) ^ (n - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by nlinarith [hs.1, hs.2]) h1s _
    have hden : r ^ (n - 1) ≤ s ^ (n - 1) := pow_le_pow_left₀ hr0.le hs.1 _
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by linarith [hs.2]) _))
      hnum hrpow hden

/-- Origin upper bound $g(r, t) \le \frac{1}{(n - 2) r^{n - 2}}$ for $n \ge 3$ and
$0 < r \le t \le 1$. -/
theorem hyperbolicGreenProfile_le_inv_pow {n : ℕ} (hn : 3 ≤ n) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    hyperbolicGreenProfile n r t ≤ 1 / (((n : ℝ) - 2) * r ^ (n - 2)) := by
  have ht0 : 0 < t := lt_of_lt_of_le hr hrt
  have hgi := intervalIntegrable_greenIntegrand n hr ht0
  have hinv_cont : ContinuousOn (fun s : ℝ ↦ (s ^ (n - 1))⁻¹) (uIcc r t) :=
    (continuousOn_pow (n - 1)).inv₀ fun s hs ↦
      pow_ne_zero _ (lt_of_lt_of_le (lt_min hr ht0) hs.1).ne'
  have hpow_int : ∫ s in r..t, (s ^ (n - 1))⁻¹ =
      (r ^ (n - 2))⁻¹ / ((n : ℝ) - 2) - (t ^ (n - 2))⁻¹ / ((n : ℝ) - 2) := by
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hne : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd : ∀ s ∈ uIcc r t,
        HasDerivAt (fun u : ℝ ↦ -((u ^ (n - 2))⁻¹ / ((n : ℝ) - 2))) ((s ^ (n - 1))⁻¹) s := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le (lt_min hr ht0) hs.1
      have h1 : HasDerivAt (fun u : ℝ ↦ (u ^ (n - 2))⁻¹)
          (-(((n - 2 : ℕ) : ℝ) * s ^ (n - 3)) / (s ^ (n - 2)) ^ 2) s :=
        (hasDerivAt_pow (n - 2) s).inv (pow_ne_zero _ hs0.ne')
      refine (h1.div_const ((n : ℝ) - 2)).neg.congr_deriv ?_
      rw [hn2]
      have hpow1 : s ^ (n - 1) * s ^ (n - 3) = (s ^ (n - 2)) ^ 2 := by
        rw [← pow_add, ← pow_mul, show (n - 1) + (n - 3) = (n - 2) * 2 by omega]
      field_simp [hne, hs0.ne']
      linarith [hpow1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hinv_cont.intervalIntegrable]
    ring
  have hmono : hyperbolicGreenProfile n r t ≤ ∫ s in r..t, (s ^ (n - 1))⁻¹ := by
    rw [hyperbolicGreenProfile_apply]
    refine intervalIntegral.integral_mono_on hrt hgi hinv_cont.intervalIntegrable fun s hs ↦ ?_
    have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
    have hle1 : (1 - s ^ 2) ^ (n - 2) ≤ 1 := pow_le_one₀ (by nlinarith [hs.1, hs.2.trans ht])
      (by nlinarith [hs0])
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg hs0.le _)) hle1
  have hpos_t : 0 ≤ (t ^ (n - 2))⁻¹ / ((n : ℝ) - 2) := by
    have : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    exact div_nonneg (inv_nonneg.mpr (pow_nonneg ht0.le _)) this.le
  calc hyperbolicGreenProfile n r t
      ≤ (r ^ (n - 2))⁻¹ / ((n : ℝ) - 2) - (t ^ (n - 2))⁻¹ / ((n : ℝ) - 2) := hpow_int ▸ hmono
    _ ≤ (r ^ (n - 2))⁻¹ / ((n : ℝ) - 2) := sub_le_self _ hpos_t
    _ = 1 / (((n : ℝ) - 2) * r ^ (n - 2)) := by field_simp

/-- Uniform global upper bound
$g(r) \le \frac{2^{n - 1}}{n - 2} \frac{(1 - r^2)^{n - 1}}{r^{n - 2}}$ for $n \ge 3$,
$0 < r \le 1$. -/
theorem hyperbolicGreenProfileUnit_le_global {n : ℕ} (hn : 3 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    hyperbolicGreenProfileUnit n r ≤
      (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - r ^ 2) ^ (n - 1) / r ^ (n - 2)) := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  by_cases hhalf : r ≤ 1 / 2
  · have h1r : (1 : ℝ) / 2 ≤ 1 - r ^ 2 := by nlinarith
    have hpow : (1 : ℝ) ≤ 2 ^ (n - 1) * (1 - r ^ 2) ^ (n - 1) := by
      rw [← mul_pow]; exact one_le_pow₀ (by linarith)
    calc hyperbolicGreenProfileUnit n r
        ≤ 1 / (((n : ℝ) - 2) * r ^ (n - 2)) :=
          hyperbolicGreenProfile_le_inv_pow hn hr0 hr1 le_rfl
      _ ≤ (2 ^ (n - 1) * (1 - r ^ 2) ^ (n - 1)) / (((n : ℝ) - 2) * r ^ (n - 2)) :=
          div_le_div_of_nonneg_right hpow (mul_nonneg hn2.le (pow_nonneg hr0.le _))
      _ = (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - r ^ 2) ^ (n - 1) / r ^ (n - 2)) := by
          field_simp [hn2.ne', (pow_pos hr0 (n - 2)).ne']
  · push Not at hhalf
    have hbd := (hyperbolicGreenProfileUnit_asymp_boundary hn hr0 hr1).2
    have h1r : 1 - r ≤ 1 - r ^ 2 := by nlinarith
    have hnum : (1 - r) ^ (n - 1) ≤ (1 - r ^ 2) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith) h1r _
    have hden1 : ((n : ℝ) - 2) * ((1 / 2) * r ^ (n - 2)) ≤ ((n : ℝ) - 1) * r ^ (n - 1) := by
      have hrp : r ^ (n - 1) = r * r ^ (n - 2) := by
        rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega]
      rw [hrp]
      have h1 : (1 / 2) * r ^ (n - 2) ≤ r * r ^ (n - 2) :=
        mul_le_mul_of_nonneg_right hhalf.le (pow_nonneg hr0.le _)
      nlinarith [pow_pos hr0 (n - 2)]
    have hden_pos : 0 < ((n : ℝ) - 2) * ((1 / 2) * r ^ (n - 2)) :=
      mul_pos hn2 (mul_pos (by norm_num) (pow_pos hr0 _))
    have h2pow : 2 ^ (n - 1) = (2 : ℝ) * 2 ^ (n - 2) := by
      rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega]
    calc hyperbolicGreenProfileUnit n r
        ≤ 2 ^ (n - 2) * (1 - r) ^ (n - 1) / (((n : ℝ) - 1) * r ^ (n - 1)) := hbd
      _ ≤ 2 ^ (n - 2) * (1 - r ^ 2) ^ (n - 1) / (((n : ℝ) - 2) * ((1 / 2) * r ^ (n - 2))) :=
          div_le_div₀ (mul_nonneg (pow_nonneg (by norm_num) _)
            (pow_nonneg (by nlinarith) _))
            (mul_le_mul_of_nonneg_left hnum (pow_nonneg (by norm_num) _)) hden_pos hden1
      _ = (2 ^ (n - 1) / ((n : ℝ) - 2)) * ((1 - r ^ 2) ^ (n - 1) / r ^ (n - 2)) := by
          rw [h2pow]; field_simp [hn2.ne', (pow_pos hr0 (n - 2)).ne']

/-- Uniform bound $r^{n - 1} g(r, t) \le 2 \sqrt{r}$ (for $n = 2$) or $r / (n - 2)$ (for $n \ge 3$),
giving a single $r$-decay bound valid for all $n \ge 2$ and $0 < r \le t \le 1$. -/
private lemma pow_mul_hyperbolicGreenProfile_le {n : ℕ} (hn : 2 ≤ n) {r t : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 1) :
    r ^ (n - 1) * hyperbolicGreenProfile n r t ≤ 2 * Real.sqrt r := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have ht0 : 0 < t := lt_of_lt_of_le hr hrt
    have hgi := intervalIntegrable_greenIntegrand 2 hr ht0
    have hsq_cont : ContinuousOn (fun s : ℝ ↦ (Real.sqrt r)⁻¹ * (Real.sqrt s)⁻¹) (uIcc r t) :=
      continuousOn_const.mul (continuousOn_id.sqrt.inv₀ fun s hs ↦
        (Real.sqrt_pos.mpr (lt_of_lt_of_le (lt_min hr ht0) hs.1)).ne')
    have hbound : hyperbolicGreenProfile 2 r t ≤
        ∫ s in r..t, (Real.sqrt r)⁻¹ * (Real.sqrt s)⁻¹ := by
      rw [hyperbolicGreenProfile_apply]
      refine intervalIntegral.integral_mono_on hrt hgi hsq_cont.intervalIntegrable fun s hs ↦ ?_
      have hs0 : 0 < s := lt_of_lt_of_le hr hs.1
      have hsq_le : Real.sqrt r ≤ Real.sqrt s := Real.sqrt_le_sqrt hs.1
      simp only [Nat.sub_self, pow_zero, show 2 - 1 = 1 by rfl, pow_one, one_div]
      rw [← mul_inv, inv_le_inv₀ hs0 (mul_pos (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hs0))]
      calc Real.sqrt r * Real.sqrt s ≤ Real.sqrt s * Real.sqrt s :=
            mul_le_mul_of_nonneg_right hsq_le (Real.sqrt_nonneg s)
        _ = s := Real.mul_self_sqrt hs0.le
    have hint_sq : ∫ s in r..t, (Real.sqrt s)⁻¹ = 2 * Real.sqrt t - 2 * Real.sqrt r := by
      have hd : ∀ s ∈ uIcc r t, HasDerivAt (fun u ↦ 2 * Real.sqrt u) (Real.sqrt s)⁻¹ s := by
        intro s hs
        have hs0 : 0 < s := lt_of_lt_of_le (lt_min hr ht0) hs.1
        refine ((Real.hasDerivAt_sqrt hs0.ne').const_mul 2).congr_deriv ?_
        field_simp [(Real.sqrt_pos.mpr hs0).ne']
      have hc : ContinuousOn (fun s : ℝ ↦ (Real.sqrt s)⁻¹) (uIcc r t) :=
        continuousOn_id.sqrt.inv₀ fun s hs ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (lt_min hr ht0) hs.1)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    rw [intervalIntegral.integral_const_mul, hint_sq] at hbound
    have hrt1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht
    have hmul := mul_le_mul_of_nonneg_left hbound hr.le
    simp only [show 2 - 1 = 1 by rfl, pow_one]
    have hr_div : r * (Real.sqrt r)⁻¹ = Real.sqrt r :=
      calc r * (Real.sqrt r)⁻¹ = (Real.sqrt r * Real.sqrt r) * (Real.sqrt r)⁻¹ := by
              rw [Real.mul_self_sqrt hr.le]
        _ = Real.sqrt r := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', mul_one]
    calc r * hyperbolicGreenProfile 2 r t
        ≤ r * ((Real.sqrt r)⁻¹ * (2 * Real.sqrt t - 2 * Real.sqrt r)) := hmul
      _ = Real.sqrt r * (2 * Real.sqrt t - 2 * Real.sqrt r) := by rw [← mul_assoc, hr_div]
      _ ≤ Real.sqrt r * 2 := by nlinarith [Real.sqrt_nonneg r, hrt1]
      _ = 2 * Real.sqrt r := mul_comm _ _
  · have h3 : 3 ≤ n := hn3
    have hle := hyperbolicGreenProfile_le_inv_pow h3 hr hrt ht
    have hrpow : r ^ (n - 1) = r * r ^ (n - 2) := by
      rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega]
    have hn2 : (1 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
      linarith
    have hsq_le : r ≤ Real.sqrt r := by
      have hr1 : r ≤ 1 := hrt.trans ht
      have := Real.sqrt_le_sqrt (show r ^ 2 ≤ r by nlinarith)
      rwa [Real.sqrt_sq hr.le] at this
    calc r ^ (n - 1) * hyperbolicGreenProfile n r t
        ≤ r ^ (n - 1) * (1 / (((n : ℝ) - 2) * r ^ (n - 2))) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hr.le _)
      _ = r / ((n : ℝ) - 2) := by rw [hrpow]; field_simp [(pow_pos hr (n - 2)).ne']
      _ ≤ r := div_le_self hr.le hn2
      _ ≤ 2 * Real.sqrt r := by linarith [Real.sqrt_nonneg r]

/-- Integrability of the radial hyperbolic Green profile $x \mapsto g(\|x\|, r)$ on $r\mathbb{B}^n$
for $n \ge 2$ and $0 < r \le 1$. -/
theorem integrableOn_hyperbolicGreenProfile_ball {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ hyperbolicGreenProfile n ‖x‖ r) (ball 0 r) :=
  by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hrad : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ (Euc n) - 1) *
      hyperbolicGreenProfile n s r) (Ioo 0 r) := by
    rw [finrank_euclideanSpace_fin]
    refine Integrable.mono' (integrableOn_const (C := 2 * Real.sqrt r) measure_Ioo_lt_top.ne) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      refine (continuousOn_pow (n - 1)).mul fun s hs ↦ ?_
      exact (hasDerivAt_hyperbolicGreenProfile (n := n) hs.1 hr0).continuousAt.continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hnn : 0 ≤ s ^ (n - 1) * hyperbolicGreenProfile n s r :=
        mul_nonneg (pow_nonneg hs.1.le _) (hyperbolicGreenProfile_nonneg hs.1 hs.2.le hr1)
      rw [Real.norm_of_nonneg hnn]
      exact (pow_mul_hyperbolicGreenProfile_le hn hs.1 hs.2.le hr1).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2.le) (by norm_num))
  simpa only [sub_zero, smul_eq_mul] using
    (TauCeti.integrableOn_fun_norm_sub_addHaar (μ := (volume : Measure (Euc n)))
      (f := fun s ↦ hyperbolicGreenProfile n s r) (c := 0) (r := r)).mpr hrad

end GreenProfile

/-! ### 2. Stoll's Lemma 3.2 (`\ref{HypBr}`) and Sign Counterexample -/

section StollSubball

private lemma integrable_toSphere_of_continuous {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : sphere (0 : Euc n) 1 → F} (hf : Continuous f) :
    Integrable f (volume : Measure (Euc n)).toSphere := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ζ ↦ hC ζ (mem_univ ζ))

private lemma stoll_annulus_identity {n : ℕ} (hn : 2 ≤ n) {u : Euc n → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r < 1) :
    -(∫ ζ : sphere (0 : Euc n) 1, u (r • ζ.1) ∂(volume : Measure (Euc n)).toSphere) +
      (∫ ζ : sphere (0 : Euc n) 1, u (ε • ζ.1) ∂(volume : Measure (Euc n)).toSphere) +
      ε ^ (n - 2) * (1 - ε ^ 2) ^ (-((n : ℝ) - 2)) * hyperbolicGreenProfile n ε r *
        (∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε • ζ.1)
          ∂(volume : Measure (Euc n)).toSphere) =
    -∫ x in ball (0 : Euc n) r \ ball (0 : Euc n) ε,
      hyperbolicGreenProfile n ‖x‖ r * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n := by
  have hr0 : 0 < r := hε.trans hεr
  have hε1 : ε < 1 := hεr.trans hr1
  let v : Euc n → ℝ := fun y ↦ hyperbolicGreenProfile n ‖y‖ r
  have hv_cd : ContDiffOn ℝ 2 v (ball 0 1 \ {0}) :=
    contDiffOn_hyperbolicGreenProfile_norm (by omega) hr0
  have hv_harm : ∀ x ∈ ball (0 : Euc n) 1 \ {0}, tAlphaOp ((n : ℝ) - 2) v x = 0 := fun x hx ↦
    tAlphaOp_hyperbolicGreenProfile_eq_zero hn hr0 (by simpa using hx.2)
  have hgr := weighted_green_annulus_of_tAlphaOp_right_eq_zero hn ((n : ℝ) - 2) hu hv_cd hv_harm
    hε hεr hr1
  have hcancel : ∀ {s : ℝ}, 0 < s → s < 1 →
      s ^ (n - 2) * (1 - s ^ 2) ^ (-((n : ℝ) - 2)) *
        (-((1 - s ^ 2) ^ (n - 2) / s ^ (n - 2))) = -1 := fun {s} hs0 hs1 ↦ by
    have h1s : 0 < 1 - s ^ 2 := by nlinarith
    rw [Real.rpow_neg h1s.le,
      show (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hn]; norm_num, Real.rpow_natCast]
    field_simp [hs0.ne', h1s.ne']
  have hnorm_smul : ∀ {s : ℝ} (hs : 0 < s) (ζ : sphere (0 : Euc n) 1), ‖s • ζ.1‖ = s :=
    fun {s} hs ζ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs.le]
  have hr_sph :
      r ^ (n - 2) * (1 - r ^ 2) ^ (-((n : ℝ) - 2)) *
        ∫ ζ : sphere (0 : Euc n) 1,
          (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
          ∂(volume : Measure (Euc n)).toSphere =
      -∫ ζ : sphere (0 : Euc n) 1, u (r • ζ.1) ∂(volume : Measure (Euc n)).toSphere := by
    have hpt : ∀ ζ : sphere (0 : Euc n) 1,
        u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1) =
          (-((1 - r ^ 2) ^ (n - 2) / r ^ (n - 2))) * u (r • ζ.1) := fun ζ ↦ by
      have hnr := hnorm_smul hr0 ζ
      have hne : r • ζ.1 ≠ 0 := by rw [← norm_ne_zero_iff, hnr]; exact hr0.ne'
      rw [radialDeriv_hyperbolicGreenProfile hn hr0 hne, hnr]
      dsimp only [v]; rw [hnr, hyperbolicGreenProfile_self]; ring
    simp_rw [hpt, integral_const_mul]
    rw [← mul_assoc, hcancel hr0 hr1, neg_one_mul]
  have hε_sph :
      ε ^ (n - 2) * (1 - ε ^ 2) ^ (-((n : ℝ) - 2)) *
        ∫ ζ : sphere (0 : Euc n) 1,
          (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
          ∂(volume : Measure (Euc n)).toSphere =
      -(∫ ζ : sphere (0 : Euc n) 1, u (ε • ζ.1) ∂(volume : Measure (Euc n)).toSphere) -
        ε ^ (n - 2) * (1 - ε ^ 2) ^ (-((n : ℝ) - 2)) * hyperbolicGreenProfile n ε r *
          (∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε • ζ.1)
            ∂(volume : Measure (Euc n)).toSphere) := by
    have hpt : ∀ ζ : sphere (0 : Euc n) 1,
        u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1) =
          (-((1 - ε ^ 2) ^ (n - 2) / ε ^ (n - 2))) * u (ε • ζ.1) -
            hyperbolicGreenProfile n ε r * radialDeriv u (ε • ζ.1) := fun ζ ↦ by
      have hnε := hnorm_smul hε ζ
      have hne : ε • ζ.1 ≠ 0 := by rw [← norm_ne_zero_iff, hnε]; exact hε.ne'
      rw [radialDeriv_hyperbolicGreenProfile hn hr0 hne, hnε]
      dsimp only [v]; rw [hnε]; ring
    have hmem : ∀ ζ : sphere (0 : Euc n) 1, ε • ζ.1 ∈ ball (0 : Euc n) 1 := fun ζ ↦ by
      rw [mem_ball_zero_iff, hnorm_smul hε ζ]; exact hε1
    have hint1 : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦ u (ε • ζ.1))
        (volume : Measure (Euc n)).toSphere :=
      integrable_toSphere_of_continuous
        (hu.continuousOn.comp_continuous ((continuous_const_smul ε).comp continuous_subtype_val)
          hmem)
    have hint2 : Integrable (fun ζ : sphere (0 : Euc n) 1 ↦ radialDeriv u (ε • ζ.1))
        (volume : Measure (Euc n)).toSphere :=
      integrable_toSphere_of_continuous
        ((continuousOn_radialDeriv (hu.of_le (by norm_num)) isOpen_ball).comp_continuous
          ((continuous_const_smul ε).comp continuous_subtype_val) hmem)
    simp_rw [hpt]
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, mul_sub, ← mul_assoc, hcancel hε hε1, neg_one_mul]
    ring
  have hvol : ∫ x in ball (0 : Euc n) r \ ball (0 : Euc n) ε,
      tAlphaOp ((n : ℝ) - 2) u x * v x * (1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 2) - 1) =
      ∫ x in ball (0 : Euc n) r \ ball (0 : Euc n) ε,
        hyperbolicGreenProfile n ‖x‖ r * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp (ball_subset_ball hr1.le hx.1)
    have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hrpow : (1 - ‖x‖ ^ 2) ^ (-((n : ℝ) - 2) - 1) = (1 - ‖x‖ ^ 2) / (1 - ‖x‖ ^ 2) ^ n := by
      rw [show -((n : ℝ) - 2) - 1 = 1 - (n : ℝ) by ring, Real.rpow_sub h1x, Real.rpow_one,
        Real.rpow_natCast]
    dsimp only [v]
    rw [hrpow, hyperbolicLaplacian_eq_mul_tAlphaOp]; ring
  rw [hr_sph, hε_sph, hvol] at hgr
  linarith

/-- **Stoll's Sub-ball Representation Formula** (`main.tex` `\ref{HypBr}`, Stoll Lemma 3.2, with
the corrected minus sign before the hyperbolic Green volume integral):
for $n \ge 2$, $u \in C^2(\mathbb{B}^n)$, and $0 < r < 1$,
$$u(0) = \omega_{n - 1}^{-1} \int_{\mathbb{S}^{n - 1}} u(r\zeta)\,dS(\zeta)
  - \omega_{n - 1}^{-1} \int_{r\mathbb{B}^n} g(\|x\|, r)\,
    \frac{\Delta_h u(x)}{(1 - \|x\|^2)^n}\,dV(x).$$ -/
theorem stoll_hyperbolic_subball_formula {n : ℕ} (hn : 2 ≤ n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    u 0 =
      (TauCeti.roundSphereVolume (n - 1))⁻¹ *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere -
      (TauCeti.roundSphereVolume (n - 1))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
          hyperbolicGreenProfile n ‖x‖ r * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n := by
  have : Nontrivial (Euc n) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let F : Euc n → ℝ := fun x ↦
    hyperbolicGreenProfile n ‖x‖ r * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n
  have hω_eq : (volume : Measure (Euc n)).toSphere.real univ = TauCeti.roundSphereVolume (n - 1) :=
    toSphere_real_univ_eq_roundSphereVolume (by omega)
  have hω_pos : 0 < TauCeti.roundSphereVolume (n - 1) := TauCeti.roundSphereVolume_pos (n - 1)
  have hΔ_cont : ContinuousOn (fun x : Euc n ↦ hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n)
      (closedBall 0 r) := by
    have hsub : closedBall (0 : Euc n) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    refine ((continuousOn_hyperbolicLaplacian hu).mono hsub).div
      ((continuousOn_const.sub (continuousOn_id.norm.pow 2)).pow n)
      fun x hx ↦ pow_ne_zero n (by nlinarith [mem_ball_zero_iff.mp (hsub hx), norm_nonneg x])
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc n) r).exists_bound_of_continuousOn hΔ_cont
  set M := max M₀ 0
  have hF_int : IntegrableOn F (ball 0 r) := by
    have hF_meas : AEStronglyMeasurable F (volume.restrict (ball 0 r)) := by
      rw [← Measure.restrict_congr_set (ball_diff_zero_ae_eq (by omega) r)]
      have hv_c : ContinuousOn (fun x : Euc n ↦ hyperbolicGreenProfile n ‖x‖ r)
          (ball (0 : Euc n) r \ {0}) :=
        (contDiffOn_hyperbolicGreenProfile_norm (by omega) hr0).continuousOn.mono
          (sdiff_subset_sdiff_left (ball_subset_ball hr1.le))
      have hmul : ContinuousOn (fun x : Euc n ↦ hyperbolicGreenProfile n ‖x‖ r *
          (hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n)) (ball (0 : Euc n) r \ {0}) :=
        hv_c.mul (hΔ_cont.mono (sdiff_subset.trans ball_subset_closedBall))
      exact (hmul.congr fun x _ ↦ by dsimp only [F]; ring).aestronglyMeasurable
        (measurableSet_ball.diff (measurableSet_singleton 0))
    refine ((integrableOn_hyperbolicGreenProfile_ball hn hr0 hr1.le).const_mul M).mono' hF_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))] with x hx hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx0)
    have hg_nn : 0 ≤ hyperbolicGreenProfile n ‖x‖ r :=
      hyperbolicGreenProfile_nonneg hnorm_pos (mem_ball_zero_iff.mp hx).le hr1.le
    rw [show F x = hyperbolicGreenProfile n ‖x‖ r *
      (hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ n) by dsimp only [F]; ring,
      norm_mul, Real.norm_of_nonneg hg_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hM₀ x (ball_subset_closedBall hx)).trans (le_max_left _ _)) hg_nn
  let ε : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos hr0 (by positivity)
  have hε_lt : ∀ k, ε k < r := fun k ↦ by
    dsimp only [ε]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; nlinarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [ε, div_eq_mul_inv, mul_zero] using h1.const_mul r
  have hlim_u : Tendsto (fun k ↦ ∫ ζ : sphere (0 : Euc n) 1, u (ε k • ζ.1)
      ∂(volume : Measure (Euc n)).toSphere) atTop
      (𝓝 (TauCeti.roundSphereVolume (n - 1) * u 0)) := by
    have hcu := (hu.continuousOn.mono (closedBall_subset_ball hr1)).integral_toSphere_smul
      (μ := volume)
    have h0 := (hcu.continuousWithinAt (show (0 : ℝ) ∈ Icc 0 r from ⟨le_rfl, hr0.le⟩)).tendsto
    have hcomp := h0.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim
      (Eventually.of_forall fun k ↦ ⟨(hε_pos k).le, (hε_lt k).le⟩))
    simpa only [Function.comp_def, zero_smul, integral_const, smul_eq_mul, hω_eq] using hcomp
  have hlim_R : Tendsto (fun k ↦ (ε k) ^ (n - 2) * (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) *
      hyperbolicGreenProfile n (ε k) r *
      (∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε k • ζ.1)
        ∂(volume : Measure (Euc n)).toSphere)) atTop (𝓝 0) := by
    have hgu_cont : ContinuousOn (gradient u) (closedBall 0 r) :=
      ((toDual ℝ (Euc n)).symm.continuous.comp_continuousOn
        (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))).mono
        (closedBall_subset_ball hr1)
    obtain ⟨G₀, hG₀⟩ := (isCompact_closedBall (0 : Euc n) r).exists_bound_of_continuousOn hgu_cont
    set G := max G₀ 0
    have hbd_k : ∀ k : ℕ, ‖(ε k) ^ (n - 2) * (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) *
        hyperbolicGreenProfile n (ε k) r *
        (∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε k • ζ.1)
          ∂(volume : Measure (Euc n)).toSphere)‖ ≤
        (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) * (2 * Real.sqrt (ε k)) *
          (TauCeti.roundSphereVolume (n - 1) * G) := fun k ↦ by
      have hε0 := hε_pos k
      have hεr := hε_lt k
      have h1ε : 0 < 1 - (ε k) ^ 2 := by nlinarith [hεr.trans hr1]
      have hR_le : ‖∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε k • ζ.1)
          ∂(volume : Measure (Euc n)).toSphere‖ ≤
          ε k * (TauCeti.roundSphereVolume (n - 1) * G) := by
        calc _ ≤ ∫ ζ : sphere (0 : Euc n) 1, ‖radialDeriv u (ε k • ζ.1)‖
                ∂(volume : Measure (Euc n)).toSphere := norm_integral_le_integral_norm _
          _ ≤ ∫ _ : sphere (0 : Euc n) 1, (ε k * G) ∂(volume : Measure (Euc n)).toSphere := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                (integrable_const _) (ae_of_all _ fun ζ ↦ ?_)
              have hnε : ‖ε k • ζ.1‖ = ε k := by
                rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hε0.le]
              have hmem : ε k • ζ.1 ∈ closedBall (0 : Euc n) r :=
                mem_closedBall_zero_iff.mpr (by rw [hnε]; exact hεr.le)
              dsimp only; rw [radialDeriv_apply]
              calc ‖⟪ε k • ζ.1, gradient u (ε k • ζ.1)⟫_ℝ‖
                  ≤ ‖ε k • ζ.1‖ * ‖gradient u (ε k • ζ.1)‖ := abs_real_inner_le_norm _ _
                _ ≤ ε k * G := by
                    rw [hnε]
                    exact mul_le_mul_of_nonneg_left ((hG₀ _ hmem).trans (le_max_left _ _)) hε0.le
          _ = ε k * (TauCeti.roundSphereVolume (n - 1) * G) := by
              rw [integral_const, smul_eq_mul, hω_eq]; ring
      have hnn1 : 0 ≤ (ε k) ^ (n - 2) * (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) *
          hyperbolicGreenProfile n (ε k) r :=
        mul_nonneg (mul_nonneg (pow_nonneg hε0.le _) (Real.rpow_nonneg h1ε.le _))
          (hyperbolicGreenProfile_nonneg hε0 hεr.le hr1.le)
      have hpow_ε : (ε k) ^ (n - 2) * ε k = (ε k) ^ (n - 1) := by
        rw [← pow_succ, show (n - 2) + 1 = n - 1 by omega]
      calc _ = ((ε k) ^ (n - 2) * (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) *
              hyperbolicGreenProfile n (ε k) r) *
              ‖∫ ζ : sphere (0 : Euc n) 1, radialDeriv u (ε k • ζ.1)
                ∂(volume : Measure (Euc n)).toSphere‖ := by
            rw [norm_mul, Real.norm_of_nonneg hnn1]
        _ ≤ _ := mul_le_mul_of_nonneg_left hR_le hnn1
        _ = (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) *
              ((ε k) ^ (n - 1) * hyperbolicGreenProfile n (ε k) r) *
              (TauCeti.roundSphereVolume (n - 1) * G) := by rw [← hpow_ε]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_mul_hyperbolicGreenProfile_le hn hε0 hεr.le hr1.le)
              (Real.rpow_nonneg h1ε.le _)) (mul_nonneg hω_pos.le (le_max_right _ _))
    have hlim_bd : Tendsto (fun k ↦ (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2)) * (2 * Real.sqrt (ε k)) *
        (TauCeti.roundSphereVolume (n - 1) * G)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ 1 - (ε k) ^ 2) atTop (𝓝 (1 - (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (hε_lim.pow 2)
      have h1 : Tendsto (fun k ↦ (1 - (ε k) ^ 2) ^ (-((n : ℝ) - 2))) atTop (𝓝 1) := by
        simpa using hsub.rpow_const (p := -((n : ℝ) - 2)) (Or.inl (by norm_num))
      have h2 : Tendsto (fun k ↦ 2 * Real.sqrt (ε k)) atTop (𝓝 0) := by
        simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim).const_mul 2
      simpa using (h1.mul h2).mul_const (TauCeti.roundSphereVolume (n - 1) * G)
    exact squeeze_zero_norm hbd_k hlim_bd
  have hlim_vol : Tendsto (fun k ↦ -∫ x in ball (0 : Euc n) r \ ball (0 : Euc n) (ε k), F x) atTop
      (𝓝 (-∫ x in ball (0 : Euc n) r, F x)) := by
    refine Tendsto.neg ?_
    simp_rw [show ∀ k, ∫ x in ball (0 : Euc n) r \ ball (0 : Euc n) (ε k), F x =
        ∫ x in ball (0 : Euc n) r, (ball (0 : Euc n) (ε k))ᶜ.indicator F x from
      fun k ↦ by rw [setIntegral_indicator measurableSet_ball.compl, Set.sdiff_eq]]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
      (fun k ↦ hF_int.aestronglyMeasurable.indicator measurableSet_ball.compl) hF_int.norm
      (fun k ↦ ae_of_all _ fun x ↦ by
        by_cases hx : x ∈ (ball (0 : Euc n) (ε k))ᶜ <;> simp [hx]) ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : Euc n)))]
      with x hx
    have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (by simpa using hx)
    have hev : ∀ᶠ k in atTop, (ball (0 : Euc n) (ε k))ᶜ.indicator F x = F x := by
      filter_upwards [hε_lim.eventually (gt_mem_nhds hx0)] with k hk
      rw [indicator_of_mem (by simp [not_lt.mpr hk.le])]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hmain : -(∫ ζ : sphere (0 : Euc n) 1, u (r • ζ.1) ∂(volume : Measure (Euc n)).toSphere) +
      TauCeti.roundSphereVolume (n - 1) * u 0 = -∫ x in ball (0 : Euc n) r, F x :=
    tendsto_nhds_unique (by simpa using (tendsto_const_nhds.add hlim_u).add hlim_R)
      (hlim_vol.congr fun k ↦ (stoll_annulus_identity hn hu (hε_pos k) (hε_lt k) hr1).symm)
  have hsol : TauCeti.roundSphereVolume (n - 1) * u 0 =
      (∫ ζ : sphere (0 : Euc n) 1, u (r • ζ.1) ∂(volume : Measure (Euc n)).toSphere) -
        ∫ x in ball (0 : Euc n) r, F x := by linarith
  calc u 0 = (TauCeti.roundSphereVolume (n - 1))⁻¹ * (TauCeti.roundSphereVolume (n - 1) * u 0) := by
        field_simp [hω_pos.ne']
    _ = _ := by rw [hsol]; dsimp only [F]; ring

/-- Concrete counterexample on $\mathbb{B}^3$ with $u(x) = \|x\|^2 \in C^2(\mathbb{B}^3)$ and
$r = 1/2$ certifying that the printed `+` sign in `main.tex` line 426 (`\ref{HypBr}`) fails
strictly. -/
theorem stoll_hyperbolic_subball_sign_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let r : ℝ := 1 / 2
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      u 0 ≠
        (TauCeti.roundSphereVolume 2)⁻¹ *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, u (r • ζ.1)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere +
        (TauCeti.roundSphereVolume 2)⁻¹ *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r,
            hyperbolicGreenProfile 3 ‖x‖ r * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ 3 := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let u : X → ℝ := fun x ↦ ‖x‖ ^ 2
  have hu : ContDiffOn ℝ 2 u (ball 0 1) := (contDiff_norm_sq ℝ).contDiffOn
  refine ⟨hu, ?_⟩
  have hform := stoll_hyperbolic_subball_formula (n := 3) (by decide) hu (r := 1 / 2)
    (by norm_num) (by norm_num)
  have hu0 : u 0 = 0 := by simp [u]
  have hsph : (TauCeti.roundSphereVolume 2)⁻¹ *
      ∫ ζ : sphere (0 : X) 1, u ((1 / 2 : ℝ) • ζ.1) ∂(volume : Measure X).toSphere = 1 / 4 := by
    have hpt : ∀ ζ : sphere (0 : X) 1, u ((1 / 2 : ℝ) • ζ.1) = 1 / 4 := fun ζ ↦ by
      dsimp only [u]
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg (by norm_num)]
      norm_num
    simp_rw [hpt]
    rw [integral_const, smul_eq_mul, toSphere_real_univ_eq_roundSphereVolume (by decide)]
    have hpos := (TauCeti.roundSphereVolume_pos 2).ne'
    field_simp [hpos]
  rw [hu0, show (3 - 1 : ℕ) = 2 by rfl, hsph] at hform
  change u 0 ≠ (TauCeti.roundSphereVolume 2)⁻¹ *
      ∫ ζ : sphere (0 : X) 1, u ((1 / 2 : ℝ) • ζ.1) ∂(volume : Measure X).toSphere +
    (TauCeti.roundSphereVolume 2)⁻¹ *
      ∫ x in ball (0 : X) (1 / 2),
        hyperbolicGreenProfile 3 ‖x‖ (1 / 2) * hyperbolicLaplacian u x / (1 - ‖x‖ ^ 2) ^ 3
  rw [hu0, hsph]
  linarith

end StollSubball

end Papers.arxiv_2410_01271
