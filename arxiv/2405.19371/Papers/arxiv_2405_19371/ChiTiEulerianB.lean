module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ducharme, "Unifying trigonometric
   and hyperbolic function derivatives via negative integer order polylogarithms",
   arXiv:2405.19371 (v1), https://arxiv.org/abs/2405.19371. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

/-!
# Legendre Chi Function, Inverse Tangent Integral, and Eulerian Numbers of Type B

This module formalizes Section 3 of Andrew Ducharme's paper *Unifying trigonometric and
hyperbolic function derivatives via negative integer order polylogarithms* (`arXiv:2405.19371v1`),
under standard Lean axioms:

1. Definitions and basic identities for the Legendre chi function $\chi_s(z)$ and the inverse
   tangent integral $\mathrm{Ti}_s(z)$ in terms of `TauCeti.Polylog.polylog`, including parity,
   rotation $\mathrm{Ti}_s(z) = -i \chi_s(iz)$, power series expansions on the open unit disk
   for negative integer orders, unit-interval evaluations $\chi_1(x) = \mathrm{arctanh}(x)$ and
   $\mathrm{Ti}_1(x) = \arctan(x)$, analyticity away from $\pm 1$ and $\pm i$, and the Euler
   differential operator recurrences.
2. Eulerian numbers of type B ($S(n, k)$, OEIS A060187), their single-sum alternating binomial
   formula, boundary values, symmetry $S(n, n + 2 - k) = S(n, k)$, and triangular recurrence.
3. Closed-form rational expressions for $\chi_{-n}(z)$ and $\mathrm{Ti}_{-n}(z)$ for
   $n \in \mathbb{N}$ together with explicit evaluations for $n = 0, 1, 2, 3, 4$.
-/

namespace Papers.arxiv_2405_19371

public section

/-! ### 1. Legendre Chi Function and Inverse Tangent Integral -/

/-- The Legendre chi function
$\chi_s(z) = \frac{1}{2}\bigl(\mathrm{Li}_s(z) - \mathrm{Li}_s(-z)\bigr)$. -/
noncomputable def legendreChi (s : ℤ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (TauCeti.Polylog.polylog s z - TauCeti.Polylog.polylog s (-z))

/-- The inverse tangent integral
$\mathrm{Ti}_s(z) = \frac{1}{2i}\bigl(\mathrm{Li}_s(iz) - \mathrm{Li}_s(-iz)\bigr)$. -/
noncomputable def inverseTangentIntegral (s : ℤ) (z : ℂ) : ℂ :=
  (1 / (2 * Complex.I)) *
    (TauCeti.Polylog.polylog s (Complex.I * z) - TauCeti.Polylog.polylog s (-(Complex.I * z)))

/-- Function-level unfolding of `legendreChi`. -/
theorem legendreChi_def :
    legendreChi = fun s z ↦
      (1 / 2 : ℂ) * (TauCeti.Polylog.polylog s z - TauCeti.Polylog.polylog s (-z)) := by
  unfold legendreChi
  rfl

/-- Pointwise unfolding of `legendreChi`. -/
@[simp, grind =]
theorem legendreChi_apply (s : ℤ) (z : ℂ) :
    legendreChi s z =
      (1 / 2 : ℂ) * (TauCeti.Polylog.polylog s z - TauCeti.Polylog.polylog s (-z)) := by
  unfold legendreChi
  rfl

/-- Function-level unfolding of `inverseTangentIntegral`. -/
theorem inverseTangentIntegral_def :
    inverseTangentIntegral = fun s z ↦
      (1 / (2 * Complex.I)) *
        (TauCeti.Polylog.polylog s (Complex.I * z) -
          TauCeti.Polylog.polylog s (-(Complex.I * z))) := by
  unfold inverseTangentIntegral
  rfl

/-- Pointwise unfolding of `inverseTangentIntegral`. -/
@[simp, grind =]
theorem inverseTangentIntegral_apply (s : ℤ) (z : ℂ) :
    inverseTangentIntegral s z =
      (1 / (2 * Complex.I)) *
        (TauCeti.Polylog.polylog s (Complex.I * z) -
          TauCeti.Polylog.polylog s (-(Complex.I * z))) := by
  unfold inverseTangentIntegral
  rfl

/-- Evaluation of $\chi_s$ at $0$. -/
theorem legendreChi_zero (s : ℤ) : legendreChi s 0 = 0 := by
  simp [TauCeti.Polylog.polylog_zero]

/-- Evaluation of $\mathrm{Ti}_s$ at $0$. -/
theorem inverseTangentIntegral_zero (s : ℤ) : inverseTangentIntegral s 0 = 0 := by
  simp [TauCeti.Polylog.polylog_zero]

/-- Oddness of $\chi_s(z)$ in $z$. -/
theorem legendreChi_neg (s : ℤ) (z : ℂ) : legendreChi s (-z) = -legendreChi s z := by
  simp only [legendreChi_apply, neg_neg]
  ring

/-- Oddness of $\mathrm{Ti}_s(z)$ in $z$. -/
theorem inverseTangentIntegral_neg (s : ℤ) (z : ℂ) :
    inverseTangentIntegral s (-z) = -inverseTangentIntegral s z := by
  simp only [inverseTangentIntegral_apply, mul_neg, neg_neg]
  ring

/-- Rotation relation $\mathrm{Ti}_s(z) = -i \chi_s(iz)$ between $\mathrm{Ti}_s$ and $\chi_s$. -/
theorem inverseTangentIntegral_eq_neg_I_mul_legendreChi (s : ℤ) (z : ℂ) :
    inverseTangentIntegral s z = -Complex.I * legendreChi s (Complex.I * z) := by
  simp only [inverseTangentIntegral_apply, legendreChi_apply]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem hasSum_polylog_neg_nat (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (k + 1 : ℂ) ^ n * z ^ (k + 1)) (TauCeti.Polylog.polylog (-(n : ℤ)) z) := by
  induction n generalizing z with
  | zero =>
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left z
    have hrew : (fun k : ℕ ↦ (k + 1 : ℂ) ^ 0 * z ^ (k + 1)) = fun k : ℕ ↦ z * z ^ k := by
      ext k; rw [pow_zero, one_mul, pow_succ']
    rw [hrew, Nat.cast_zero, neg_zero, TauCeti.Polylog.polylog_zero_weight, div_eq_mul_inv]
    exact hg
  | succ n ih =>
    let r : ℝ := (‖z‖ + 1) / 2
    have hr0 : 0 < r := by have := norm_nonneg z; dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hzr : ‖z‖ < r := by dsimp [r]; linarith
    let g : ℕ → ℂ → ℂ := fun k w ↦ (k + 1 : ℂ) ^ n * w ^ (k + 1)
    let g' : ℕ → ℂ → ℂ := fun k w ↦ (k + 1 : ℂ) ^ (n + 1) * w ^ k
    let u : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) ^ (n + 1) * r ^ k
    have hu_base : Summable (fun k : ℕ ↦ (k : ℝ) ^ (n + 1) * r ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one (n + 1)
        (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
    have hu_shift : Summable (fun k : ℕ ↦ (k + 1 : ℝ) ^ (n + 1) * r ^ (k + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hu_base
    have hu : Summable u := by
      refine (hu_shift.div_const r).congr fun k ↦ ?_
      dsimp [u]
      rw [pow_succ r k, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']
    have hnorm_le : ∀ (k : ℕ) (w : ℂ), ‖w‖ ≤ r → ‖g' k w‖ ≤ u k := by
      intro k w hw
      dsimp [g', u]
      have hcast : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by exact_mod_cast Complex.norm_natCast (k + 1)
      rw [norm_mul, norm_pow, norm_pow, hcast]
      gcongr
    have hderiv_tsum : HasDerivAt (fun w ↦ ∑' k : ℕ, g k w) (∑' k : ℕ, g' k z) z := by
      refine hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
        (convex_ball (0 : ℂ) r).isPreconnected (fun k w _ ↦ ?_)
        (fun k w hw ↦ hnorm_le k w (mem_ball_zero_iff.mp hw).le)
        (mem_ball_zero_iff.mpr hzr) (ih hz).summable (mem_ball_zero_iff.mpr hzr)
      convert (hasDerivAt_pow (k + 1) w).const_mul ((k + 1 : ℂ) ^ n) using 1
      dsimp [g']; push_cast; rw [pow_succ]; ring
    have heq_ball : ∀ w ∈ Metric.ball (0 : ℂ) r,
        TauCeti.Polylog.polylog (-(n : ℤ)) w = ∑' k : ℕ, g k w :=
      fun w hw ↦ (ih (lt_trans (mem_ball_zero_iff.mp hw) hr1)).tsum_eq.symm
    have hderiv_poly := hderiv_tsum.congr_of_eventuallyEq
      ((Metric.isOpen_ball.eventually_mem (mem_ball_zero_iff.mpr hzr)).mono heq_ball)
    have hsum_g' : Summable (fun k : ℕ ↦ g' k z) :=
      Summable.of_norm_bounded hu fun k ↦ hnorm_le k z hzr.le
    have hrew : (fun k : ℕ ↦ (k + 1 : ℂ) ^ (n + 1) * z ^ (k + 1)) = fun k : ℕ ↦ z * g' k z := by
      ext k; dsimp [g']; rw [pow_succ']; ring
    rw [hrew, TauCeti.Polylog.polylog_neg_nat_succ, hderiv_poly.deriv]
    exact hsum_g'.hasSum.mul_left z

/-- Power series expansion of $\chi_{-n}(z)$ on the open unit disk $\|z\| < 1$. -/
theorem hasSum_legendreChi_neg_nat (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (2 * k + 1 : ℂ) ^ n * z ^ (2 * k + 1))
      (legendreChi (-(n : ℤ)) z) := by
  have h1 := hasSum_polylog_neg_nat n hz
  have h2 := hasSum_polylog_neg_nat n (by simpa using hz : ‖-z‖ < 1)
  have hcomb : HasSum (fun m : ℕ ↦
      (1 / 2 : ℂ) * ((m + 1 : ℂ) ^ n * z ^ (m + 1) - (m + 1 : ℂ) ^ n * (-z) ^ (m + 1)))
      (legendreChi (-(n : ℤ)) z) := by
    rw [legendreChi_apply]
    exact (h1.sub h2).mul_left (1 / 2 : ℂ)
  let e : ℕ → ℕ := fun k ↦ 2 * k
  have hinj : Function.Injective e := fun a b h ↦ by dsimp [e] at h; omega
  have hcomp : ((fun m : ℕ ↦
      (1 / 2 : ℂ) * ((m + 1 : ℂ) ^ n * z ^ (m + 1) - (m + 1 : ℂ) ^ n * (-z) ^ (m + 1))) ∘ e) =
      fun k : ℕ ↦ (2 * k + 1 : ℂ) ^ n * z ^ (2 * k + 1) := by
    ext k; dsimp [e, Function.comp]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [hodd.neg_pow]; push_cast; ring
  rw [← hcomp]
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mpr hcomb
  have heven : Even (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact False.elim (hm ⟨k, by dsimp [e]; omega⟩)
    · exact ⟨k + 1, by omega⟩
  rw [heven.neg_pow, sub_self, mul_zero]

/-- Power series expansion of $\mathrm{Ti}_{-n}(z)$ on the open unit disk $\|z\| < 1$. -/
theorem hasSum_inverseTangentIntegral_neg_nat (n : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * (2 * k + 1 : ℂ) ^ n * z ^ (2 * k + 1))
      (inverseTangentIntegral (-(n : ℤ)) z) := by
  have hIz : ‖Complex.I * z‖ < 1 := by simpa [Complex.norm_I] using hz
  have h := (hasSum_legendreChi_neg_nat n hIz).mul_left (-Complex.I)
  rw [← inverseTangentIntegral_eq_neg_I_mul_legendreChi] at h
  refine h.congr_fun fun k ↦ ?_
  have hIp : -Complex.I * Complex.I ^ (2 * k + 1) = (-1 : ℂ) ^ k := by
    rw [pow_succ, pow_mul, Complex.I_sq]
    simp only [neg_mul]
    calc
      -(Complex.I * ((-1 : ℂ) ^ k * Complex.I)) = -(Complex.I ^ 2 * (-1 : ℂ) ^ k) := by ring
      _ = (-1 : ℂ) ^ k := by rw [Complex.I_sq]; ring
  calc
    (-1 : ℂ) ^ k * (2 * k + 1 : ℂ) ^ n * z ^ (2 * k + 1)
      = (-Complex.I * Complex.I ^ (2 * k + 1)) * (2 * k + 1 : ℂ) ^ n * z ^ (2 * k + 1) := by
        rw [hIp]
    _ = -Complex.I * ((2 * k + 1 : ℂ) ^ n * (Complex.I * z) ^ (2 * k + 1)) := by
        rw [mul_pow]; ring

/-- Unit-interval identity $\chi_1(x) = \mathrm{arctanh}(x)$ for $|x| < 1$. -/
theorem legendreChi_one_ofReal {x : ℝ} (hx : |x| < 1) :
    legendreChi 1 (x : ℂ) = (Real.artanh x : ℂ) := by
  rw [abs_lt] at hx
  rw [legendreChi_apply, TauCeti.Polylog.polylog_one, TauCeti.Polylog.polylog_one,
    Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩]
  have hp : (1 : ℂ) - -((x : ℂ)) = ((1 + x : ℝ) : ℂ) := by push_cast; ring
  have hm : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [hp, hm, ← Complex.ofReal_log (by linarith : 0 ≤ 1 + x),
    ← Complex.ofReal_log (by linarith : 0 ≤ 1 - x), Real.log_div (by linarith) (by linarith)]
  push_cast; ring

/-- Unit-interval identity $\mathrm{Ti}_1(x) = \arctan(x)$ for $|x| < 1$. -/
theorem inverseTangentIntegral_one_ofReal {x : ℝ} (hx : |x| < 1) :
    inverseTangentIntegral 1 (x : ℂ) = (Real.arctan x : ℂ) := by
  rw [abs_lt] at hx
  let g : ℝ → ℂ := fun t ↦ inverseTangentIntegral 1 (t : ℂ) - (Real.arctan t : ℂ)
  have hg_deriv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g 0 t := by
    intro t _
    have hm_slit : 1 - Complex.I * (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hp_slit : 1 + Complex.I * (t : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
    have hd_log1 : HasDerivAt (fun s : ℝ ↦ Complex.log (1 - Complex.I * (s : ℂ)))
        ((1 - Complex.I * (t : ℂ))⁻¹ * (-Complex.I)) t := by
      have hcomp := (Complex.hasDerivAt_log hm_slit).comp (t : ℂ)
        (((hasDerivAt_id (t : ℂ)).const_mul Complex.I).const_sub 1)
      simpa [Function.comp] using hcomp.comp_ofReal
    have hd_log2 : HasDerivAt (fun s : ℝ ↦ Complex.log (1 + Complex.I * (s : ℂ)))
        ((1 + Complex.I * (t : ℂ))⁻¹ * Complex.I) t := by
      have hcomp := (Complex.hasDerivAt_log hp_slit).comp (t : ℂ)
        (((hasDerivAt_id (t : ℂ)).const_mul Complex.I).const_add 1)
      simpa [Function.comp] using hcomp.comp_ofReal
    have hd_atan : HasDerivAt (fun s : ℝ ↦ (Real.arctan s : ℂ))
        ((1 / (1 + t ^ 2) : ℝ) : ℂ) t := by
      simpa using (Real.hasDerivAt_arctan t).ofReal_comp
    have hfun : g = fun s : ℝ ↦
        (1 / (2 * Complex.I)) *
          (-Complex.log (1 - Complex.I * (s : ℂ)) + Complex.log (1 + Complex.I * (s : ℂ))) -
          (Real.arctan s : ℂ) := by
      ext s; dsimp [g]
      rw [inverseTangentIntegral_apply, TauCeti.Polylog.polylog_one, TauCeti.Polylog.polylog_one]
      rw [show (1 : ℂ) - -(Complex.I * (s : ℂ)) = 1 + Complex.I * (s : ℂ) by ring]; ring
    rw [hfun]
    convert ((hd_log1.neg.add hd_log2).const_mul (1 / (2 * Complex.I))).sub hd_atan using 1
    have h1 : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hm_slit
    have h2 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hp_slit
    have h3 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
      rw [show 1 + (t : ℂ) ^ 2 = (1 - Complex.I * (t : ℂ)) * (1 + Complex.I * (t : ℂ)) by
        ring_nf; simp [Complex.I_sq]]
      exact mul_ne_zero h1 h2
    push_cast; field_simp [Complex.I_ne_zero, h1, h2, h3]; ring_nf; simp [Complex.I_sq]
  have hconst : g x = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hg_deriv t ht).deriv) hx ⟨by norm_num, by norm_num⟩
  have hg0 : g 0 = 0 := by dsimp [g]; simp
  exact sub_eq_zero.mp (hconst.trans hg0)

/-- Analyticity of $\chi_{-n}$ on $\mathbb{C} \setminus \{1, -1\}$. -/
theorem analyticAt_legendreChi_neg_nat (n : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    AnalyticAt ℂ (legendreChi (-(n : ℤ))) z := by
  have h1 := TauCeti.Polylog.analyticAt_polylog_neg_nat n hz1
  have hneg : -z ≠ 1 := fun h ↦ hz2 (by linear_combination -h)
  have h2 := (TauCeti.Polylog.analyticAt_polylog_neg_nat n hneg).comp analyticAt_id.neg
  have hsub : AnalyticAt ℂ
      (fun w ↦ (1 / 2 : ℂ) * (TauCeti.Polylog.polylog (-(n : ℤ)) w -
        TauCeti.Polylog.polylog (-(n : ℤ)) (-w))) z :=
    analyticAt_const.mul (h1.sub h2)
  simpa [legendreChi_def] using hsub

private theorem I_mul_ne_one {z : ℂ} (hz : z ≠ -Complex.I) : Complex.I * z ≠ 1 := by
  intro h
  have := congrArg (fun w ↦ -Complex.I * w) h
  simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_one] at this
  exact hz this

private theorem I_mul_ne_neg_one {z : ℂ} (hz : z ≠ Complex.I) : Complex.I * z ≠ -1 := by
  intro h
  have := congrArg (fun w ↦ -Complex.I * w) h
  simp only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul, mul_neg, mul_one] at this
  exact hz this

/-- Analyticity of $\mathrm{Ti}_{-n}$ on $\mathbb{C} \setminus \{i, -i\}$. -/
theorem analyticAt_inverseTangentIntegral_neg_nat (n : ℕ) {z : ℂ}
    (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    AnalyticAt ℂ (inverseTangentIntegral (-(n : ℤ))) z := by
  have hchi := (analyticAt_legendreChi_neg_nat n (I_mul_ne_one hz2) (I_mul_ne_neg_one hz1)).comp
    (analyticAt_const.mul analyticAt_id)
  have hfun : inverseTangentIntegral (-(n : ℤ)) =
      fun w ↦ -Complex.I * legendreChi (-(n : ℤ)) (Complex.I * w) := by
    ext w; exact inverseTangentIntegral_eq_neg_I_mul_legendreChi (-(n : ℤ)) w
  rw [hfun]
  exact analyticAt_const.mul hchi

/-- Euler differential operator recursion $\chi_{-(n+1)}(z) = z \frac{d}{dz} \chi_{-n}(z)$
away from $z = \pm 1$. -/
theorem legendreChi_neg_nat_succ (n : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-((n + 1 : ℕ) : ℤ)) z = z * deriv (legendreChi (-(n : ℤ))) z := by
  have hneg : -z ≠ 1 := fun h ↦ hz2 (by linear_combination -h)
  have hd1 := (TauCeti.Polylog.analyticAt_polylog_neg_nat n hz1).differentiableAt.hasDerivAt
  have hd2 := ((TauCeti.Polylog.analyticAt_polylog_neg_nat n hneg).differentiableAt.hasDerivAt).comp
    z (hasDerivAt_neg z)
  have hd_chi : HasDerivAt (legendreChi (-(n : ℤ)))
      ((1 / 2 : ℂ) * (deriv (TauCeti.Polylog.polylog (-(n : ℤ))) z -
        deriv (TauCeti.Polylog.polylog (-(n : ℤ))) (-z) * (-1))) z := by
    have hfun : legendreChi (-(n : ℤ)) = fun w ↦
        (1 / 2 : ℂ) * (TauCeti.Polylog.polylog (-(n : ℤ)) w -
          TauCeti.Polylog.polylog (-(n : ℤ)) (-w)) := by
      ext w; exact legendreChi_apply (-(n : ℤ)) w
    rw [hfun]
    exact (hd1.sub hd2).const_mul (1 / 2 : ℂ)
  rw [hd_chi.deriv, legendreChi_apply, TauCeti.Polylog.polylog_neg_nat_succ,
    TauCeti.Polylog.polylog_neg_nat_succ]
  ring

/-- Euler differential operator recursion
$\mathrm{Ti}_{-(n+1)}(z) = z \frac{d}{dz} \mathrm{Ti}_{-n}(z)$ away from $z = \pm i$. -/
theorem inverseTangentIntegral_neg_nat_succ (n : ℕ) {z : ℂ}
    (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-((n + 1 : ℕ) : ℤ)) z =
      z * deriv (inverseTangentIntegral (-(n : ℤ))) z := by
  have hIz1 := I_mul_ne_one hz2
  have hIz2 := I_mul_ne_neg_one hz1
  have hd_chi := (analyticAt_legendreChi_neg_nat n hIz1 hIz2).differentiableAt.hasDerivAt
  have hd_mul : HasDerivAt (fun w : ℂ ↦ Complex.I * w) Complex.I z := by
    simpa using (hasDerivAt_id z).const_mul Complex.I
  have hd_ti : HasDerivAt (inverseTangentIntegral (-(n : ℤ)))
      (-Complex.I * (deriv (legendreChi (-(n : ℤ))) (Complex.I * z) * Complex.I)) z := by
    have hfun : inverseTangentIntegral (-(n : ℤ)) =
        fun w ↦ -Complex.I * legendreChi (-(n : ℤ)) (Complex.I * w) := by
      ext w; exact inverseTangentIntegral_eq_neg_I_mul_legendreChi (-(n : ℤ)) w
    rw [hfun]
    exact (hd_chi.comp z hd_mul).const_mul (-Complex.I)
  rw [hd_ti.deriv, inverseTangentIntegral_eq_neg_I_mul_legendreChi,
    legendreChi_neg_nat_succ n hIz1 hIz2]
  ring

/-! ### 2. Eulerian Numbers of Type B (OEIS A060187) -/

/-- Eulerian numbers of type B (OEIS A060187), defined by the alternating binomial sum
$S(n, k) = \sum_{j = 1}^{k} (-1)^{k - j} \binom{n + 1}{k - j} (2j - 1)^n$. -/
def eulerianTypeB (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 k,
    (-1 : ℤ) ^ (k - j) * (Nat.choose (n + 1) (k - j) : ℤ) * (2 * (j : ℤ) - 1) ^ n

/-- Function-level unfolding of `eulerianTypeB`. -/
theorem eulerianTypeB_def :
    eulerianTypeB = fun n k ↦
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (k - j) * (Nat.choose (n + 1) (k - j) : ℤ) * (2 * (j : ℤ) - 1) ^ n := by
  unfold eulerianTypeB; rfl

/-- Pointwise unfolding of `eulerianTypeB`. -/
@[simp, grind =]
theorem eulerianTypeB_apply (n k : ℕ) :
    eulerianTypeB n k =
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (k - j) * (Nat.choose (n + 1) (k - j) : ℤ) * (2 * (j : ℤ) - 1) ^ n := by
  unfold eulerianTypeB; rfl

/-- Boundary value $S(n, 0) = 0$. -/
theorem eulerianTypeB_zero_right (n : ℕ) : eulerianTypeB n 0 = 0 := by simp [eulerianTypeB_apply]

/-- Boundary value $S(n, 1) = 1$. -/
theorem eulerianTypeB_one_right (n : ℕ) : eulerianTypeB n 1 = 1 := by simp [eulerianTypeB_apply]

private theorem nat_succ_mul_choose_succ_nat (n m : ℕ) :
    (m + 1) * Nat.choose (n + 1) (m + 1) = (n + 1 - m) * Nat.choose (n + 1) m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2)]
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      have h1 := ih m; have h2 := ih (m + 1)
      rw [Nat.choose_succ_succ (n + 1) (m + 1), Nat.choose_succ_succ (n + 1) m]
      by_cases hm : m + 1 ≤ n + 1
      · have hL : (m + 1 + 1) * (Nat.choose (n + 1) (m + 1) + Nat.choose (n + 1) (m + 2)) =
            ((m + 1) * Nat.choose (n + 1) (m + 1) + Nat.choose (n + 1) (m + 1)) +
              (m + 2) * Nat.choose (n + 1) (m + 2) := by ring
        have hR1 : n + 1 + 1 - (m + 1) = n + 1 - m := by omega
        have hR2 : n + 1 - m = (n + 1 - (m + 1)) + 1 := by omega
        rw [hL, h1, h2, hR1, hR2]; ring
      · have hc1 : Nat.choose (n + 1) (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hc2 : Nat.choose (n + 1) (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hs1 : n + 1 + 1 - (m + 1) = 0 := by omega
        simp [hc1, hc2, hs1]

/-- Triangular recurrence for Eulerian numbers of type B:
$S(n + 1, k + 1) = (2k + 1) S(n, k + 1) + (2n - 2k + 3) S(n, k)$. -/
theorem eulerianTypeB_succ_succ (n k : ℕ) :
    eulerianTypeB (n + 1) (k + 1) =
      (2 * (k : ℤ) + 1) * eulerianTypeB n (k + 1) +
        (2 * (n : ℤ) - 2 * (k : ℤ) + 3) * eulerianTypeB n k := by
  simp only [eulerianTypeB_apply]
  have hIcc_split : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc_split, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htop_lhs :
      (-1 : ℤ) ^ (k + 1 - (k + 1)) * (Nat.choose (n + 2) (k + 1 - (k + 1)) : ℤ) *
        (2 * ((k + 1 : ℕ) : ℤ) - 1) ^ (n + 1) = (2 * (k : ℤ) + 1) ^ (n + 1) := by
    simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_add]
    ring
  have htop_rhs :
      (-1 : ℤ) ^ (k + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1 - (k + 1)) : ℤ) *
        (2 * ((k + 1 : ℕ) : ℤ) - 1) ^ n = (2 * (k : ℤ) + 1) ^ n := by
    simp only [Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_add]
    ring
  rw [htop_lhs, htop_rhs, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 2) (k + 1 - j) : ℤ) *
          (2 * (j : ℤ) - 1) ^ (n + 1) =
      (∑ j ∈ Finset.Icc 1 k,
        (2 * (k : ℤ) + 1) * ((-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) *
          (2 * (j : ℤ) - 1) ^ n)) +
      (∑ j ∈ Finset.Icc 1 k,
        (2 * (n : ℤ) - 2 * (k : ℤ) + 3) * ((-1 : ℤ) ^ (k - j) *
          (Nat.choose (n + 1) (k - j) : ℤ) * (2 * (j : ℤ) - 1) ^ n)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hsub : k + 1 - j = (k - j) + 1 := by omega
    have hpascal :
        (Nat.choose (n + 2) (k + 1 - j) : ℤ) =
          (Nat.choose (n + 1) (k - j) : ℤ) + (Nat.choose (n + 1) (k + 1 - j) : ℤ) := by
      rw [hsub, Nat.choose_succ_succ]; push_cast; ring
    have hpow_neg : (-1 : ℤ) ^ (k + 1 - j) = -((-1 : ℤ) ^ (k - j)) := by
      rw [hsub, pow_succ]; ring
    have hbinom_rel : ((k + 1 - j : ℕ) : ℤ) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) =
        ((n + 1 - (k - j) : ℕ) : ℤ) * (Nat.choose (n + 1) (k - j) : ℤ) := by
      rw [hsub]; exact_mod_cast nat_succ_mul_choose_succ_nat n (k - j)
    have hj_cast : (j : ℤ) = (k : ℤ) - ((k - j : ℕ) : ℤ) := by
      have hcast : (k : ℤ) = ((k - j : ℕ) : ℤ) + (j : ℤ) := by
        exact_mod_cast (Nat.sub_add_cancel hjk).symm
      linarith
    rw [hpascal, pow_succ]
    have hident :
        (-1 : ℤ) ^ (k + 1 - j) *
            ((Nat.choose (n + 1) (k - j) : ℤ) + (Nat.choose (n + 1) (k + 1 - j) : ℤ)) *
            ((2 * (j : ℤ) - 1) ^ n * (2 * (j : ℤ) - 1)) -
          ((2 * (k : ℤ) + 1) *
              ((-1 : ℤ) ^ (k + 1 - j) * (Nat.choose (n + 1) (k + 1 - j) : ℤ) *
                (2 * (j : ℤ) - 1) ^ n) +
            (2 * (n : ℤ) - 2 * (k : ℤ) + 3) *
              ((-1 : ℤ) ^ (k - j) * (Nat.choose (n + 1) (k - j) : ℤ) *
                (2 * (j : ℤ) - 1) ^ n)) = 0 := by
      rw [hpow_neg, hj_cast]
      by_cases hkm : k - j ≤ n + 1
      · have hcast_sub : ((n + 1 - (k - j) : ℕ) : ℤ) = (n : ℤ) + 1 - ((k - j : ℕ) : ℤ) := by
          omega
        have hcast_lhs : ((k + 1 - j : ℕ) : ℤ) = ((k - j : ℕ) : ℤ) + 1 := by omega
        rw [hcast_sub, hcast_lhs] at hbinom_rel
        linear_combination 2 * (-1 : ℤ) ^ (k - j) *
          (2 * ((k : ℤ) - ((k - j : ℕ) : ℤ)) - 1) ^ n * hbinom_rel
      · have hch1 : Nat.choose (n + 1) (k - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch2 : Nat.choose (n + 1) (k + 1 - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hch1, hch2]
    linarith
  have hsum_eq' :
      ∑ x ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - x) *
          ↑(Nat.choose (n + (1 + 1)) (k + 1 - x)) * (2 * (x : ℤ) - 1) ^ (n + 1) =
      (∑ i ∈ Finset.Icc 1 k, (2 * (k : ℤ) + 1) *
          ((-1 : ℤ) ^ (k + 1 - i) * ↑(Nat.choose (n + 1) (k + 1 - i)) *
            (2 * (i : ℤ) - 1) ^ n)) +
      (∑ i ∈ Finset.Icc 1 k, (2 * (n : ℤ) - 2 * (k : ℤ) + 3) *
          ((-1 : ℤ) ^ (k - i) * ↑(Nat.choose (n + 1) (k - i)) * (2 * (i : ℤ) - 1) ^ n)) :=
    hsum_eq
  rw [hsum_eq']; ring

/-- Vanishing $S(n, k) = 0$ for $k > n + 1$. -/
theorem eulerianTypeB_eq_zero_of_gt {n k : ℕ} (hk : n + 1 < k) : eulerianTypeB n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    simp only [eulerianTypeB_apply, zero_add, pow_zero, mul_one]
    have hsplit : Finset.Icc 1 (m + 2) =
        insert (m + 2) (insert (m + 1) (Finset.Icc 1 m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hrest :
        ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (m + 2 - j) * (Nat.choose 1 (m + 2 - j) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      simp [Nat.choose_eq_zero_of_lt (by omega : 1 < m + 2 - j)]
    rw [hrest]
    have hs2 : m + 2 - (m + 1) = 1 := by omega
    simp [hs2]
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [eulerianTypeB_succ_succ, ih (by omega), ih (by omega)]; ring

/-- Boundary value $S(n, n + 1) = 1$. -/
theorem eulerianTypeB_self_succ (n : ℕ) : eulerianTypeB n (n + 1) = 1 := by
  induction n with
  | zero => simp [eulerianTypeB_apply]
  | succ n ih =>
    rw [eulerianTypeB_succ_succ, eulerianTypeB_eq_zero_of_gt (by omega), ih]
    push_cast; ring

/-- Row symmetry $S(n, n + 2 - k) = S(n, k)$ for $1 \le k \le n + 1$. -/
theorem eulerianTypeB_symm {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) :
    eulerianTypeB n (n + 2 - k) = eulerianTypeB n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 1 := by omega
    subst hk; rfl
  | succ n ih =>
    by_cases hk_one : k = 1
    · subst hk_one
      rw [show n + 1 + 2 - 1 = n + 2 by omega, eulerianTypeB_one_right, eulerianTypeB_self_succ]
    · by_cases hk_top : k = n + 2
      · subst hk_top
        rw [show n + 1 + 2 - (n + 2) = 1 by omega, eulerianTypeB_one_right,
          eulerianTypeB_self_succ]
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [show n + 1 + 2 - (m + 1) = (n + 1 - m) + 1 by omega,
          eulerianTypeB_succ_succ, eulerianTypeB_succ_succ]
        have ih1 : eulerianTypeB n (n + 1 - m + 1) = eulerianTypeB n m := by
          rw [show n + 1 - m + 1 = n + 2 - m by omega]; exact ih (by omega) (by omega)
        have ih2 : eulerianTypeB n (n + 1 - m) = eulerianTypeB n (m + 1) := by
          rw [show n + 1 - m = n + 2 - (m + 1) by omega]; exact ih (by omega) (by omega)
        rw [ih1, ih2, show ((n + 1 - m : ℕ) : ℤ) = (n : ℤ) + 1 - (m : ℤ) by omega]
        ring

/-- Nonnegativity $0 \le S(n, k)$ for all $n, k \in \mathbb{N}$. -/
theorem eulerianTypeB_nonneg (n k : ℕ) : 0 ≤ eulerianTypeB n k := by
  induction n generalizing k with
  | zero =>
    rcases le_or_gt k 1 with hk | hk
    · interval_cases k <;> simp
    · rw [eulerianTypeB_eq_zero_of_gt (by omega)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases le_or_gt (k + 1) (n + 2) with hk | hk
      · rw [eulerianTypeB_succ_succ]
        have h1 : 0 ≤ 2 * (k : ℤ) + 1 := by omega
        have h2 : 0 ≤ 2 * (n : ℤ) - 2 * (k : ℤ) + 3 := by omega
        exact add_nonneg (mul_nonneg h1 (ih (k + 1))) (mul_nonneg h2 (ih k))
      · rw [eulerianTypeB_eq_zero_of_gt (by omega)]

/-! ### 3. Closed Rational Forms and Explicit Evaluations -/

private theorem legendreChi_neg_nat_poly_step (m : ℕ) (w : ℂ) :
    w * (∑ k ∈ Finset.Icc 1 (m + 1),
        (eulerianTypeB m k : ℂ) * ((2 * k - 1 : ℕ) : ℂ) * w ^ (2 * k - 2)) * (1 - w ^ 2) +
      2 * (m + 1 : ℂ) * w ^ 2 *
        (∑ k ∈ Finset.Icc 1 (m + 1), (eulerianTypeB m k : ℂ) * w ^ (2 * k - 1)) =
    ∑ k ∈ Finset.Icc 1 (m + 2), (eulerianTypeB (m + 1) k : ℂ) * w ^ (2 * k - 1) := by
  have hwP' :
      w * (∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * ((2 * k - 1 : ℕ) : ℂ) * w ^ (2 * k - 2)) =
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * (2 * (k : ℤ) - 1 : ℂ) * w ^ (2 * k - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hcast : ((2 * k - 1 : ℕ) : ℂ) = (2 * (k : ℤ) - 1 : ℂ) := by
      have : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
      exact_mod_cast this
    have hpow_idx : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    rw [hcast, hpow_idx, pow_succ]
    ring
  have hstep1 :
      w * (∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * ((2 * k - 1 : ℕ) : ℂ) * w ^ (2 * k - 2)) * (1 - w ^ 2) +
        2 * (m + 1 : ℂ) * w ^ 2 *
          (∑ k ∈ Finset.Icc 1 (m + 1), (eulerianTypeB m k : ℂ) * w ^ (2 * k - 1)) =
        (∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * (2 * (k : ℤ) - 1 : ℂ) * w ^ (2 * k - 1)) +
        (∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * (2 * (m : ℤ) - 2 * (k : ℤ) + 3 : ℂ) * w ^ (2 * k + 1)) := by
    rw [hwP']
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_idx : 2 * k + 1 = (2 * k - 1) + 2 := by omega
    rw [hpow_idx, pow_add]
    push_cast
    ring
  have hshift :
      ∑ k ∈ Finset.Icc 1 (m + 1),
        (eulerianTypeB m k : ℂ) * (2 * (m : ℤ) - 2 * (k : ℤ) + 3 : ℂ) * w ^ (2 * k + 1) =
      ∑ j ∈ Finset.Icc 2 (m + 2),
        (eulerianTypeB m (j - 1) : ℂ) * (2 * (m : ℤ) - 2 * ((j - 1 : ℕ) : ℤ) + 3 : ℂ) *
          w ^ (2 * j - 1) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro _ _ _ _ h
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      have hs : k + 1 - 1 = k := by omega
      have hp : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hs, hp]
  rw [hstep1, hshift]
  have hIcc1 : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc2 : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hIcc3 : Finset.Icc 1 (m + 2) = insert 1 (insert (m + 2) (Finset.Icc 2 (m + 1))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc1, hIcc2, hIcc3, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h1_term :
      (eulerianTypeB m 1 : ℂ) * (2 * (1 : ℤ) - 1 : ℂ) * w ^ (2 * 1 - 1) =
        (eulerianTypeB (m + 1) 1 : ℂ) * w ^ (2 * 1 - 1) := by
    simp; ring
  have htop_term :
      (eulerianTypeB m (m + 2 - 1) : ℂ) *
          (2 * (m : ℤ) - 2 * ((m + 2 - 1 : ℕ) : ℤ) + 3 : ℂ) * w ^ (2 * (m + 2) - 1) =
        (eulerianTypeB (m + 1) (m + 2) : ℂ) * w ^ (2 * (m + 2) - 1) := by
    have hs : m + 2 - 1 = m + 1 := by omega
    rw [hs, eulerianTypeB_self_succ, eulerianTypeB_self_succ]
    push_cast; ring
  have hmid :
      (∑ j ∈ Finset.Icc 2 (m + 1),
        (eulerianTypeB m j : ℂ) * (2 * (j : ℤ) - 1 : ℂ) * w ^ (2 * j - 1)) +
      (∑ j ∈ Finset.Icc 2 (m + 1),
        (eulerianTypeB m (j - 1) : ℂ) * (2 * (m : ℤ) - 2 * ((j - 1 : ℕ) : ℤ) + 3 : ℂ) *
          w ^ (2 * j - 1)) =
      ∑ j ∈ Finset.Icc 2 (m + 1), (eulerianTypeB (m + 1) j : ℂ) * w ^ (2 * j - 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hs : k + 1 - 1 = k := by omega
    rw [hs, eulerianTypeB_succ_succ]
    push_cast; ring
  linear_combination h1_term + htop_term + hmid

/-- Closed rational form of $\chi_{-n}(z)$ for $n \in \mathbb{N}$ and $z \ne \pm 1$:
$\chi_{-n}(z) = \frac{1}{(1 - z^2)^{n+1}} \sum_{k=1}^{n+1} S(n, k) z^{2k - 1}$. -/
theorem legendreChi_neg_nat_eq_sum (n : ℕ) {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-(n : ℤ)) z =
      (1 / (1 - z ^ 2) ^ (n + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), (eulerianTypeB n k : ℂ) * z ^ (2 * k - 1) := by
  let P : ℕ → ℂ → ℂ := fun m w ↦
    ∑ k ∈ Finset.Icc 1 (m + 1), (eulerianTypeB m k : ℂ) * w ^ (2 * k - 1)
  have hmain : ∀ m : ℕ, ∀ w : ℂ, w ≠ 1 → w ≠ -1 →
      legendreChi (-(m : ℤ)) w = (1 / (1 - w ^ 2) ^ (m + 1)) * P m w := by
    intro m
    induction m with
    | zero =>
      intro w hw1 hw2
      dsimp [P]
      simp only [Finset.Icc_self, Finset.sum_singleton,
        eulerianTypeB_one_right, Int.cast_one, one_mul, pow_one]
      rw [legendreChi_apply, TauCeti.Polylog.polylog_zero_weight,
        TauCeti.Polylog.polylog_zero_weight]
      have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
      have hw2' : 1 + w ≠ 0 := fun h ↦ hw2 (by linear_combination h)
      have hsq : 1 - w ^ 2 ≠ 0 := by
        rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
        exact mul_ne_zero hw1' hw2'
      field_simp [hw1', hw2', hsq]; ring
    | succ m ih =>
      intro w hw1 hw2
      let U : Set ℂ := {u : ℂ | u ≠ 1 ∧ u ≠ -1}
      have hU_open : IsOpen U := isOpen_ne.inter isOpen_ne
      let P' : ℂ → ℂ := fun u ↦
        ∑ k ∈ Finset.Icc 1 (m + 1),
          (eulerianTypeB m k : ℂ) * ((2 * k - 1 : ℕ) : ℂ) * u ^ (2 * k - 2)
      have hd_P : HasDerivAt (P m) (P' w) w := by
        dsimp [P, P']
        exact HasDerivAt.fun_sum fun k hk ↦ by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hsub : 2 * k - 1 - 1 = 2 * k - 2 := by omega
          have hpow := (hasDerivAt_pow (2 * k - 1) w).const_mul (eulerianTypeB m k : ℂ)
          rw [hsub] at hpow
          convert hpow using 1; ring
      have hd_den : HasDerivAt (fun u : ℂ ↦ (1 - u ^ 2) ^ (m + 1))
          ((m + 1 : ℂ) * (1 - w ^ 2) ^ m * (-2 * w)) w := by
        have hbase : HasDerivAt (fun u : ℂ ↦ 1 - u ^ 2) (0 - 2 * w) w :=
          (hasDerivAt_const w (1 : ℂ)).sub (by simpa using hasDerivAt_pow 2 w)
        have hcomp : HasDerivAt ((fun x : ℂ ↦ x ^ (m + 1)) ∘ (fun u : ℂ ↦ 1 - u ^ 2))
            ((↑(m + 1) * (1 - w ^ 2) ^ (m + 1 - 1)) * (0 - 2 * w)) w :=
          (hasDerivAt_pow (m + 1) (1 - w ^ 2)).comp w hbase
        change HasDerivAt (fun u : ℂ ↦ (1 - u ^ 2) ^ (m + 1))
            ((↑(m + 1) * (1 - w ^ 2) ^ (m + 1 - 1)) * (0 - 2 * w)) w at hcomp
        convert hcomp using 1
        rw [Nat.add_sub_cancel]; push_cast; ring
      have hsq_ne : 1 - w ^ 2 ≠ 0 := by
        rw [show 1 - w ^ 2 = (1 - w) * (1 + w) by ring]
        exact mul_ne_zero (sub_ne_zero.mpr hw1.symm) fun h ↦ hw2 (by linear_combination h)
      have hden_ne : (1 - w ^ 2) ^ (m + 1) ≠ 0 := pow_ne_zero _ hsq_ne
      have hd_quot := hd_P.div hd_den hden_ne
      have heq_U : ∀ u ∈ U, legendreChi (-(m : ℤ)) u = P m u / (1 - u ^ 2) ^ (m + 1) :=
        fun u hu ↦ by rw [ih u hu.1 hu.2, one_div_mul_eq_div]
      have hd_chi := hd_quot.congr_of_eventuallyEq ((hU_open.eventually_mem ⟨hw1, hw2⟩).mono heq_U)
      rw [legendreChi_neg_nat_succ m hw1 hw2, hd_chi.deriv]
      dsimp [P, P']
      rw [← legendreChi_neg_nat_poly_step m w]
      have hpow_step : ((1 - w ^ 2) ^ (m + 1)) ^ 2 = (1 - w ^ 2) ^ (m + 2) * (1 - w ^ 2) ^ m := by
        rw [← pow_mul, ← pow_add]; congr 1; omega
      rw [hpow_step]
      have hm_ne : (1 - w ^ 2) ^ m ≠ 0 := pow_ne_zero m hsq_ne
      have hm2_ne : (1 - w ^ 2) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hsq_ne
      field_simp [hsq_ne, hm_ne, hm2_ne]; ring
  exact hmain n z hz1 hz2

/-- Closed rational form of $\mathrm{Ti}_{-n}(z)$ for $n \in \mathbb{N}$ and $z \ne \pm i$:
$\mathrm{Ti}_{-n}(z) = -\frac{1}{(1 + z^2)^{n+1}} \sum_{k=1}^{n+1} (-1)^k S(n, k) z^{2k - 1}$. -/
theorem inverseTangentIntegral_neg_nat_eq_sum (n : ℕ) {z : ℂ}
    (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-(n : ℤ)) z =
      -(1 / (1 + z ^ 2) ^ (n + 1)) *
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * z ^ (2 * k - 1) := by
  rw [inverseTangentIntegral_eq_neg_I_mul_legendreChi,
    legendreChi_neg_nat_eq_sum n (I_mul_ne_one hz2) (I_mul_ne_neg_one hz1)]
  have hIsq : 1 - (Complex.I * z) ^ 2 = 1 + z ^ 2 := by ring_nf; simp [Complex.I_sq]
  rw [hIsq, mul_left_comm, Finset.mul_sum]
  have hsum :
      ∑ k ∈ Finset.Icc 1 (n + 1),
        -Complex.I * ((eulerianTypeB n k : ℂ) * (Complex.I * z) ^ (2 * k - 1)) =
      -(∑ k ∈ Finset.Icc 1 (n + 1),
        (-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * z ^ (2 * k - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hidx : 2 * k = (2 * k - 1) + 1 := by omega
    have hIpow : -Complex.I * Complex.I ^ (2 * k - 1) = -((-1 : ℂ) ^ k) := by
      calc
        -Complex.I * Complex.I ^ (2 * k - 1) = -(Complex.I ^ ((2 * k - 1) + 1)) := by
          rw [pow_succ]; ring
        _ = -(Complex.I ^ (2 * k)) := by rw [← hidx]
        _ = -((-1 : ℂ) ^ k) := by rw [pow_mul, Complex.I_sq]
    calc
      -Complex.I * ((eulerianTypeB n k : ℂ) * (Complex.I * z) ^ (2 * k - 1))
        = (-Complex.I * Complex.I ^ (2 * k - 1)) * (eulerianTypeB n k : ℂ) * z ^ (2 * k - 1) := by
          rw [mul_pow]; ring
      _ = -((-1 : ℂ) ^ k * (eulerianTypeB n k : ℂ) * z ^ (2 * k - 1)) := by rw [hIpow]; ring
  rw [hsum]; ring

private theorem eulerianTypeB_table_0 : eulerianTypeB 0 1 = 1 := by simp
private theorem eulerianTypeB_table_1 : eulerianTypeB 1 1 = 1 ∧ eulerianTypeB 1 2 = 1 := by decide
private theorem eulerianTypeB_table_2 :
    eulerianTypeB 2 1 = 1 ∧ eulerianTypeB 2 2 = 6 ∧ eulerianTypeB 2 3 = 1 := by decide
private theorem eulerianTypeB_table_3 :
    eulerianTypeB 3 1 = 1 ∧ eulerianTypeB 3 2 = 23 ∧
      eulerianTypeB 3 3 = 23 ∧ eulerianTypeB 3 4 = 1 := by decide
private theorem eulerianTypeB_table_4 :
    eulerianTypeB 4 1 = 1 ∧ eulerianTypeB 4 2 = 76 ∧ eulerianTypeB 4 3 = 230 ∧
      eulerianTypeB 4 4 = 76 ∧ eulerianTypeB 4 5 = 1 := by decide

/-- Explicit rational formula $\chi_0(z) = \frac{z}{1 - z^2}$. -/
theorem legendreChi_zero_weight {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi 0 z = z / (1 - z ^ 2) := by
  have h := legendreChi_neg_nat_eq_sum 0 hz1 hz2
  rw [Nat.cast_zero, neg_zero] at h
  rw [h, Finset.Icc_self, Finset.sum_singleton, eulerianTypeB_table_0]
  norm_num; ring

/-- Explicit rational formula $\chi_{-1}(z) = \frac{z + z^3}{(1 - z^2)^2}$. -/
theorem legendreChi_neg_one {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-1) z = (z + z ^ 3) / (1 - z ^ 2) ^ 2 := by
  have h := legendreChi_neg_nat_eq_sum 1 hz1 hz2
  rcases eulerianTypeB_table_1 with ⟨h1, h2⟩
  rw [Nat.cast_one] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, h1, h2]
  norm_num; ring

/-- Explicit rational formula $\chi_{-2}(z) = \frac{z + 6 z^3 + z^5}{(1 - z^2)^3}$. -/
theorem legendreChi_neg_two {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-2) z = (z + 6 * z ^ 3 + z ^ 5) / (1 - z ^ 2) ^ 3 := by
  have h := legendreChi_neg_nat_eq_sum 2 hz1 hz2
  rcases eulerianTypeB_table_2 with ⟨h1, h2, h3⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton, h1, h2, h3]
  norm_num; ring

/-- Explicit rational formula
$\chi_{-3}(z) = \frac{z + 23 z^3 + 23 z^5 + z^7}{(1 - z^2)^4}$. -/
theorem legendreChi_neg_three {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-3) z = (z + 23 * z ^ 3 + 23 * z ^ 5 + z ^ 7) / (1 - z ^ 2) ^ 4 := by
  have h := legendreChi_neg_nat_eq_sum 3 hz1 hz2
  rcases eulerianTypeB_table_3 with ⟨h1, h2, h3, h4⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, h1, h2, h3, h4]
  norm_num; ring

/-- Explicit rational formula
$\chi_{-4}(z) = \frac{z + 76 z^3 + 230 z^5 + 76 z^7 + z^9}{(1 - z^2)^5}$. -/
theorem legendreChi_neg_four {z : ℂ} (hz1 : z ≠ 1) (hz2 : z ≠ -1) :
    legendreChi (-4) z =
      (z + 76 * z ^ 3 + 230 * z ^ 5 + 76 * z ^ 7 + z ^ 9) / (1 - z ^ 2) ^ 5 := by
  have h := legendreChi_neg_nat_eq_sum 4 hz1 hz2
  rcases eulerianTypeB_table_4 with ⟨h1, h2, h3, h4, h5⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton, h1, h2, h3, h4, h5]
  norm_num; ring

/-- Explicit rational formula $\mathrm{Ti}_0(z) = \frac{z}{1 + z^2}$. -/
theorem inverseTangentIntegral_zero_weight {z : ℂ} (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral 0 z = z / (1 + z ^ 2) := by
  have h := inverseTangentIntegral_neg_nat_eq_sum 0 hz1 hz2
  rw [Nat.cast_zero, neg_zero] at h
  rw [h, Finset.Icc_self, Finset.sum_singleton, eulerianTypeB_table_0]
  norm_num; ring

/-- Explicit rational formula $\mathrm{Ti}_{-1}(z) = \frac{z - z^3}{(1 + z^2)^2}$. -/
theorem inverseTangentIntegral_neg_one {z : ℂ} (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-1) z = (z - z ^ 3) / (1 + z ^ 2) ^ 2 := by
  have h := inverseTangentIntegral_neg_nat_eq_sum 1 hz1 hz2
  rcases eulerianTypeB_table_1 with ⟨h1, h2⟩
  rw [Nat.cast_one] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, h1, h2]
  norm_num; ring

/-- Explicit rational formula $\mathrm{Ti}_{-2}(z) = \frac{z - 6 z^3 + z^5}{(1 + z^2)^3}$. -/
theorem inverseTangentIntegral_neg_two {z : ℂ} (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-2) z = (z - 6 * z ^ 3 + z ^ 5) / (1 + z ^ 2) ^ 3 := by
  have h := inverseTangentIntegral_neg_nat_eq_sum 2 hz1 hz2
  rcases eulerianTypeB_table_2 with ⟨h1, h2, h3⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton, h1, h2, h3]
  norm_num; ring

/-- Explicit rational formula
$\mathrm{Ti}_{-3}(z) = \frac{z - 23 z^3 + 23 z^5 - z^7}{(1 + z^2)^4}$. -/
theorem inverseTangentIntegral_neg_three {z : ℂ} (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-3) z =
      (z - 23 * z ^ 3 + 23 * z ^ 5 - z ^ 7) / (1 + z ^ 2) ^ 4 := by
  have h := inverseTangentIntegral_neg_nat_eq_sum 3 hz1 hz2
  rcases eulerianTypeB_table_3 with ⟨h1, h2, h3, h4⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton, h1, h2, h3, h4]
  norm_num; ring

/-- Explicit rational formula
$\mathrm{Ti}_{-4}(z) = \frac{z - 76 z^3 + 230 z^5 - 76 z^7 + z^9}{(1 + z^2)^5}$. -/
theorem inverseTangentIntegral_neg_four {z : ℂ} (hz1 : z ≠ Complex.I) (hz2 : z ≠ -Complex.I) :
    inverseTangentIntegral (-4) z =
      (z - 76 * z ^ 3 + 230 * z ^ 5 - 76 * z ^ 7 + z ^ 9) / (1 + z ^ 2) ^ 5 := by
  have h := inverseTangentIntegral_neg_nat_eq_sum 4 hz1 hz2
  rcases eulerianTypeB_table_4 with ⟨h1, h2, h3, h4, h5⟩
  rw [Nat.cast_ofNat] at h
  rw [h, Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton, h1, h2, h3, h4, h5]
  norm_num; ring

end

end Papers.arxiv_2405_19371
