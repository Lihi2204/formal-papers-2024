module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Grunwald, Grzegorz Serafin, "Explicit
   bounds for Bell numbers and their ratios", arXiv:2408.14182,
   https://arxiv.org/abs/2408.14182, DOI: https://doi.org/10.1016/j.jmaa.2025.129527. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14182.CauchyContour
public import Papers.arxiv_2408_14182.SpecialSequence

import Mathlib.Analysis.Convex.Deriv

/-!
# Saddle-Point Integrand Decomposition and Taylor Remainder Bounds for $J_1$

This module formalizes the saddle-point phase decomposition, polynomial Taylor approximation, and
pointwise multivariate remainder estimates for the vertical contour integral $J_1$
(`bellContourJ1`) from Section 3 of `arXiv:2408.14182`:

* The quadratic, cubic, and quartic saddle-point coefficients $a(R) = e^R(1 + 1/R)$ (`saddleA`),
  $c_3(R) = -e^R(1 - 2/R^2)$ (`saddleC3`), and $c_4(R) = e^R(1 + 6/R^3)$ (`saddleC4`), together
  with positivity and comparison estimates for $R \ge 5$.
* The oscillatory and real-amplitude remainder phases $F_1(R, t)$ (`saddleF1`) and $F_2(R, t)$
  (`saddleF2`), the fourth- and sixth-degree saddle-point polynomial $P(R, t)$ (`saddlePoly`), and
  the non-Gaussian integrand remainder $\bigl(e^{F_2(R, t)} \cos F_1(R, t) - 1\bigr) - P(R, t)$
  (`saddleRem`).
* Explicit closed-form Taylor remainder inequalities on $[0, \varepsilon]$ for $R \ge 5$ and
  $\varepsilon < 1$ (`abs_saddleRem_le`), the Gaussian moment identity for $Q(R)$
  (`bellAuxQ_eq_one_add_moments`), and the normalized saddle-point integral representation of
  $\mathrm{Re}(J_1) / E_n$ (`re_bellContourJ1_div_bellAsympE_eq`).

## Main declarations

* `saddleA`, `saddleA_def`, `saddleC3`, `saddleC3_def`, `saddleC4`, `saddleC4_def`: saddle-point
  derivative coefficients at $z = R$.
* `saddleF1`, `saddleF1_def`, `saddleF2`, `saddleF2_def`, `saddlePoly`, `saddlePoly_def`,
  `saddleRem`, `saddleRem_def`: phase functions, polynomial approximation, and remainder term.
* `abs_saddleRem_le`: explicit pointwise upper bound on $|R_{\mathrm{rem}}(R, t)|$ for
  $0 \le t \le \varepsilon < 1$ and $R \ge 5$.
* `bellAuxQ_eq_one_add_moments`: expresses `bellAuxQ R` in terms of `saddleA`, `saddleC3`, and
  `saddleC4`.
* `re_bellContourJ1_div_bellAsympE_eq`: expresses $\mathrm{Re}(J_1) / E_n$ as a normalized
  saddle-point integral on $[0, \varepsilon]$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
  Section 3):
  - `\label{ind:1}`, `\label{eq:aux5}` (lines 467--485): `saddleA`,
    `saddleC3`, `saddleC4`, `saddleF1`, `saddleF2`, `re_bellContourJ1_div_bellAsympE_eq`.
  - Proof of `\label{prop:J_1}` (lines 493--549, 570--578): `saddlePoly`, `saddleRem`,
    `abs_saddleRem_le`, `bellAuxQ_eq_one_add_moments`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open MeasureTheory Real Set
open scoped Interval

/-! ### Elementary Taylor remainder inequalities -/

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hcont : ContinuousOn f (Ici 0) :=
    (Differentiable.continuous fun x ↦ (hd x).differentiableAt).continuousOn
  have hdiff : DifferentiableOn ℝ f (interior (Ici 0)) := fun x _ ↦
    (hd x).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont hdiff
    fun x hx ↦ by rw [interior_Ici] at hx; rw [(hd x).deriv]; exact hpos x hx.le
  simpa [hf0] using hmono self_mem_Ici ht ht

private lemma trig_taylor_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ cos t - 1 + t ^ 2 / 2 ∧
    cos t - 1 + t ^ 2 / 2 ≤ t ^ 4 / 24 ∧
    -t ^ 6 / 720 ≤ cos t - 1 + t ^ 2 / 2 - t ^ 4 / 24 ∧
    sin t - t + t ^ 3 / 6 ≤ t ^ 5 / 120 ∧
    t ^ 5 / 120 - t ^ 7 / 5040 ≤ sin t - t + t ^ 3 / 6 := by
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ (hasDerivAt_id u).sub (hasDerivAt_sin u)) (fun u _ ↦ by linarith [cos_le_one u]) hx
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - 1 + x ^ 2 / 2 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ (((hasDerivAt_cos u).sub (hasDerivAt_const u 1)).add
        ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by ring)) (fun u hu ↦ h2 u hu) hx
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - x + x ^ 3 / 6 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ (((hasDerivAt_sin u).sub (hasDerivAt_id u)).add
        ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv (by ring)) (fun u hu ↦ h3 u hu) hx
  have h5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - cos x - x ^ 2 / 2 + x ^ 4 / 24 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ ((((hasDerivAt_const u 1).sub (hasDerivAt_cos u)).sub
        ((hasDerivAt_pow 2 u).div_const 2)).add
        ((hasDerivAt_pow 4 u).div_const 24)).congr_deriv (by ring)) (fun u hu ↦ h4 u hu) hx
  have h6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - sin x - x ^ 3 / 6 + x ^ 5 / 120 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ ((((hasDerivAt_id u).sub (hasDerivAt_sin u)).sub
        ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)).congr_deriv (by ring)) (fun u hu ↦ h5 u hu) hx
  have h7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ (((((hasDerivAt_cos u).sub (hasDerivAt_const u 1)).add
        ((hasDerivAt_pow 2 u).div_const 2)).sub
        ((hasDerivAt_pow 4 u).div_const 24)).add
        ((hasDerivAt_pow 6 u).div_const 720)).congr_deriv (by ring)) (fun u hu ↦ h6 u hu) hx
  have h8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 := fun x hx ↦
    nonneg_of_hasDerivAt_nonneg (by simp)
      (fun u ↦ (((((hasDerivAt_sin u).sub (hasDerivAt_id u)).add
        ((hasDerivAt_pow 3 u).div_const 6)).sub
        ((hasDerivAt_pow 5 u).div_const 120)).add
        ((hasDerivAt_pow 7 u).div_const 5040)).congr_deriv (by ring)) (fun u hu ↦ h7 u hu) hx
  exact ⟨h3 t ht, by linarith [h5 t ht], by linarith [h7 t ht], by linarith [h6 t ht],
    by linarith [h8 t ht]⟩

private lemma abs_cos_sub_one_add_half_sq_le (x : ℝ) :
    |cos x - 1 + x ^ 2 / 2| ≤ x ^ 4 / 24 := by
  have heq : cos x - 1 + x ^ 2 / 2 = cos |x| - 1 + |x| ^ 2 / 2 := by rw [cos_abs, sq_abs]
  have h4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = x ^ 4 := by rw [sq_abs]; ring
  obtain ⟨hlo, hhi, -, -, -⟩ := trig_taylor_bounds (abs_nonneg x)
  rw [heq, abs_of_nonneg hlo, ← h4]
  exact hhi

private lemma arctan_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ arctan u - u + u ^ 3 / 3 ∧ arctan u - u + u ^ 3 / 3 ≤ u ^ 5 / 5 := by
  have hd_g : ∀ x : ℝ, HasDerivAt (fun s ↦ arctan s - s + s ^ 3 / 3)
      (x ^ 4 / (1 + x ^ 2)) x := fun x ↦ by
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    refine (((hasDerivAt_arctan x).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv ?_
    field_simp [h1]; ring
  refine ⟨nonneg_of_hasDerivAt_nonneg (by simp) hd_g (fun _ _ ↦ by positivity) hu, ?_⟩
  have hd_sub : ∀ x : ℝ, HasDerivAt (fun s ↦ s ^ 5 / 5 - (arctan s - s + s ^ 3 / 3))
      (x ^ 6 / (1 + x ^ 2)) x := fun x ↦ by
    have h1 : 1 + x ^ 2 ≠ 0 := by positivity
    refine (((hasDerivAt_pow 5 x).div_const 5).sub (hd_g x)).congr_deriv ?_
    field_simp [h1]; ring
  linarith [nonneg_of_hasDerivAt_nonneg (by simp) hd_sub (fun _ _ ↦ by positivity) hu]

private lemma log_one_add_taylor_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ log (1 + v) - v + v ^ 2 / 2 ∧ log (1 + v) - v + v ^ 2 / 2 ≤ v ^ 3 / 3 := by
  have hcont_lo : ContinuousOn (fun s ↦ log (1 + s) - s + s ^ 2 / 2) (Ici 0) := by
    refine ((ContinuousOn.log (continuous_const.add continuous_id).continuousOn ?_).sub
      continuousOn_id).add ((continuous_pow 2).div_const 2).continuousOn
    intro s hs; change 1 + s ≠ 0; linarith [mem_Ici.mp hs]
  have hd_lo : ∀ x : ℝ, 0 < x → HasDerivAt (fun s ↦ log (1 + s) - s + s ^ 2 / 2)
      (x ^ 2 / (1 + x)) x := fun x hx ↦ by
    have h1 : 1 + x ≠ 0 := by linarith
    refine ((((hasDerivAt_id' x).const_add 1).log h1).sub (hasDerivAt_id' x) |>.add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv ?_
    field_simp [h1]; ring
  constructor
  · have hmono : MonotoneOn (fun s ↦ log (1 + s) - s + s ^ 2 / 2) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_lo
        (fun x hx ↦ (hd_lo x (by simpa using hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Ici, mem_Ioi] at hx; rw [(hd_lo x hx).deriv]
          exact div_nonneg (sq_nonneg x) (by linarith)
    simpa using hmono self_mem_Ici hv hv
  · have hcont_hi : ContinuousOn (fun s ↦ s ^ 3 / 3 - (log (1 + s) - s + s ^ 2 / 2)) (Ici 0) :=
      ((continuous_pow 3).div_const 3).continuousOn.sub hcont_lo
    have hd_hi : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun s ↦ s ^ 3 / 3 - (log (1 + s) - s + s ^ 2 / 2))
          (x ^ 3 / (1 + x)) x := fun x hx ↦ by
      have h1 : 1 + x ≠ 0 := by linarith
      refine (((hasDerivAt_pow 3 x).div_const 3).sub (hd_lo x hx)).congr_deriv ?_
      field_simp [h1]; ring
    have hmono : MonotoneOn (fun s ↦ s ^ 3 / 3 - (log (1 + s) - s + s ^ 2 / 2)) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_hi
        (fun x hx ↦ (hd_hi x (by simpa using hx)).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by rw [interior_Ici, mem_Ioi] at hx; rw [(hd_hi x hx).deriv]; positivity
    have h0 := hmono self_mem_Ici hv hv
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero,
      log_one, sub_zero] at h0
    linarith

private lemma exp_sub_one_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ exp y - 1 ∧ exp y - 1 ≤ y * exp y ∧
    0 ≤ exp y - 1 - y ∧ exp y - 1 - y ≤ y ^ 2 / 2 * exp y := by
  have h1 : 0 ≤ exp y - 1 := by linarith [one_le_exp hy]
  have h2 : exp y - 1 ≤ y * exp y := by
    have hneg : 1 - y ≤ exp (-y) := by simpa [sub_eq_add_neg, add_comm] using add_one_le_exp (-y)
    have hmul := mul_le_mul_of_nonneg_right hneg (exp_nonneg y)
    rw [sub_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero] at hmul
    linarith
  have h3 : 0 ≤ exp y - 1 - y := by linarith [add_one_le_exp y]
  have h4 : exp y - 1 - y ≤ y ^ 2 / 2 * exp y := by
    have hd_phi : ∀ u : ℝ, HasDerivAt (fun s ↦ s ^ 2 / 2 + (1 + s) * exp (-s) - 1)
        (u * (1 - exp (-u))) u := fun u ↦
      ((((hasDerivAt_pow 2 u).div_const 2).add
        (((hasDerivAt_id' u).const_add 1).mul (hasDerivAt_neg u).exp)).sub
        (hasDerivAt_const u 1)).congr_deriv (by ring)
    have hphi : 0 ≤ y ^ 2 / 2 + (1 + y) * exp (-y) - 1 :=
      nonneg_of_hasDerivAt_nonneg (by simp) hd_phi
        (fun u hu ↦ mul_nonneg hu (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))) hy
    have hmul := mul_le_mul_of_nonneg_right hphi (exp_nonneg y)
    have hsimp : (y ^ 2 / 2 + (1 + y) * exp (-y) - 1) * exp y =
        y ^ 2 / 2 * exp y - (exp y - 1 - y) := by
      calc (y ^ 2 / 2 + (1 + y) * exp (-y) - 1) * exp y
          = y ^ 2 / 2 * exp y + (1 + y) * (exp (-y) * exp y) - exp y := by ring
        _ = y ^ 2 / 2 * exp y - (exp y - 1 - y) := by rw [← exp_add, neg_add_cancel, exp_zero]; ring
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### Saddle-point coefficients, phase functions, and continuity -/

/-- Second-derivative curvature coefficient $a(R) = e^R (1 + 1/R) = -F''(0)$ at the saddle point
$z = R$. -/
noncomputable def saddleA (R : ℝ) : ℝ :=
  exp R * (1 + 1 / R)

/-- Definitional expansion of `saddleA`. -/
lemma saddleA_def (R : ℝ) : saddleA R = exp R * (1 + 1 / R) := by
  rfl

/-- Positivity of `saddleA R` for $R > 0$. -/
lemma saddleA_pos {R : ℝ} (hR : 0 < R) : 0 < saddleA R := by
  unfold saddleA; positivity

/-- Lower bound $e^R \le a(R)$ for $R > 0$. -/
lemma exp_le_saddleA {R : ℝ} (hR : 0 < R) : exp R ≤ saddleA R := by
  unfold saddleA
  linarith [show 0 < exp R * (1 / R) by positivity]

/-- Upper bound $a(R) \le \frac{6}{5} e^R$ for $R \ge 5$. -/
lemma saddleA_le {R : ℝ} (hR : 5 ≤ R) : saddleA R ≤ 6 / 5 * exp R := by
  unfold saddleA
  have h1R : 1 / R ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) hR
  nlinarith [exp_pos R]

/-- Real third-derivative coefficient $c_3(R) = -e^R (1 - 2/R^2)$ (so $F^{(3)}(0) = i c_3(R)$). -/
noncomputable def saddleC3 (R : ℝ) : ℝ :=
  -exp R * (1 - 2 / R ^ 2)

/-- Definitional expansion of `saddleC3`. -/
lemma saddleC3_def (R : ℝ) : saddleC3 R = -exp R * (1 - 2 / R ^ 2) := by
  rfl

/-- Squared comparison $c_3(R)^2 \le a(R)^2$ for $R \ge 5$. -/
lemma saddleC3_sq_le_saddleA_sq {R : ℝ} (hR : 5 ≤ R) : saddleC3 R ^ 2 ≤ saddleA R ^ 2 := by
  have hR2 : 25 ≤ R ^ 2 := by nlinarith
  have habs : |saddleC3 R| ≤ saddleA R := by
    unfold saddleC3 saddleA
    have h2R : 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [abs_mul, abs_neg, abs_of_pos (exp_pos R), abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left
      (by linarith [show 0 ≤ 2 / R ^ 2 by positivity, show 0 ≤ 1 / R by positivity])
      (exp_nonneg R)
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Fourth-derivative coefficient $c_4(R) = e^R (1 + 6/R^3) = F^{(4)}(0)$ at the saddle point. -/
noncomputable def saddleC4 (R : ℝ) : ℝ :=
  exp R * (1 + 6 / R ^ 3)

/-- Definitional expansion of `saddleC4`. -/
lemma saddleC4_def (R : ℝ) : saddleC4 R = exp R * (1 + 6 / R ^ 3) := by
  rfl

/-- Nonnegativity of `saddleC4 R` for $R > 0$. -/
lemma saddleC4_nonneg {R : ℝ} (hR : 0 < R) : 0 ≤ saddleC4 R := by
  unfold saddleC4; positivity

/-- Comparison $c_4(R) \le a(R)$ for $R \ge 5$. -/
lemma saddleC4_le_saddleA {R : ℝ} (hR : 5 ≤ R) : saddleC4 R ≤ saddleA R := by
  have hR0 : 0 < R := by linarith
  have hR2 : 25 ≤ R ^ 2 := by nlinarith
  unfold saddleC4 saddleA
  have hdiv : 6 / R ^ 3 ≤ 1 / R := by rw [div_le_div_iff₀ (by positivity) hR0]; nlinarith
  nlinarith [exp_pos R]

/-- Oscillatory imaginary-part phase remainder
$F_1(R, t) = e^R ((\sin t - t) - R (\arctan(t / R) - t / R))$. -/
noncomputable def saddleF1 (R t : ℝ) : ℝ :=
  exp R * ((sin t - t) - R * (arctan (t / R) - t / R))

/-- Definitional expansion of `saddleF1`. -/
lemma saddleF1_def (R t : ℝ) :
    saddleF1 R t = exp R * ((sin t - t) - R * (arctan (t / R) - t / R)) := by
  rfl

/-- Continuity of `saddleF1 R`. -/
lemma continuous_saddleF1 (R : ℝ) : Continuous (saddleF1 R) := by
  unfold saddleF1; fun_prop

/-- Real-part logarithmic-cosine phase remainder
$F_2(R, t) = e^R ((\cos t - 1 + t^2 / 2) - \frac{R}{2} (\log(1 + t^2 / R^2) - t^2 / R^2))$. -/
noncomputable def saddleF2 (R t : ℝ) : ℝ :=
  exp R * ((cos t - 1 + t ^ 2 / 2) - R / 2 * (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2))

/-- Definitional expansion of `saddleF2`. -/
lemma saddleF2_def (R t : ℝ) :
    saddleF2 R t =
      exp R * ((cos t - 1 + t ^ 2 / 2) - R / 2 * (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2)) := by
  rfl

/-- Continuity of `saddleF2 R`. -/
lemma continuous_saddleF2 (R : ℝ) : Continuous (saddleF2 R) := by
  unfold saddleF2
  refine Continuous.mul continuous_const (Continuous.sub (by fun_prop)
    (Continuous.mul continuous_const (Continuous.sub (Continuous.log (by fun_prop) ?_)
      (by fun_prop))))
  intro t; positivity

/-- Fourth- and sixth-degree saddle-point Taylor polynomial
$P(R, t) = c_4(R) t^4 / 24 - c_3(R)^2 t^6 / 72$. -/
noncomputable def saddlePoly (R t : ℝ) : ℝ :=
  saddleC4 R * t ^ 4 / 24 - saddleC3 R ^ 2 * t ^ 6 / 72

/-- Definitional expansion of `saddlePoly`. -/
lemma saddlePoly_def (R t : ℝ) :
    saddlePoly R t = saddleC4 R * t ^ 4 / 24 - saddleC3 R ^ 2 * t ^ 6 / 72 := by
  rfl

/-- Continuity of `saddlePoly R`. -/
lemma continuous_saddlePoly (R : ℝ) : Continuous (saddlePoly R) := by
  unfold saddlePoly; fun_prop

/-- Non-Gaussian saddle-point integrand remainder
$R_{\mathrm{rem}}(R, t) = (e^{F_2(R, t)} \cos F_1(R, t) - 1) - P(R, t)$. -/
noncomputable def saddleRem (R t : ℝ) : ℝ :=
  (exp (saddleF2 R t) * cos (saddleF1 R t) - 1) - saddlePoly R t

/-- Definitional expansion of `saddleRem`. -/
lemma saddleRem_def (R t : ℝ) :
    saddleRem R t = (exp (saddleF2 R t) * cos (saddleF1 R t) - 1) - saddlePoly R t := by
  rfl

/-- Continuity of `saddleRem R`. -/
lemma continuous_saddleRem (R : ℝ) : Continuous (saddleRem R) := by
  unfold saddleRem
  exact (((Real.continuous_exp.comp (continuous_saddleF2 R)).mul
    (Real.continuous_cos.comp (continuous_saddleF1 R))).sub continuous_const).sub
    (continuous_saddlePoly R)

/-! ### Pointwise Taylor remainder bounds -/

private lemma saddleF1_bounds {R t : ℝ} (hR : 5 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |saddleF1 R t| ≤ |saddleC3 R| * t ^ 3 / 6 ∧
    |saddleC3 R| * t ^ 3 / 6 ≤ exp R * t ^ 3 / 6 ∧
    |saddleF1 R t - saddleC3 R * t ^ 3 / 6| ≤ exp R * t ^ 5 / 120 := by
  have hR0 : 0 < R := by linarith
  have hexp : 0 < exp R := exp_pos R
  obtain ⟨-, -, -, hsin_hi, hsin_lo⟩ := trig_taylor_bounds ht0
  obtain ⟨hatn_lo, hatn_hi⟩ := arctan_taylor_bounds (div_nonneg ht0 hR0.le)
  have ht7_le : t ^ 7 ≤ t ^ 5 := by nlinarith [show t ^ 2 ≤ 1 by nlinarith, pow_nonneg ht0 5]
  have hR4 : (625 : ℝ) ≤ R ^ 4 := by
    calc (625 : ℝ) = 5 ^ 4 := by norm_num
      _ ≤ R ^ 4 := pow_le_pow_left₀ (by norm_num) hR 4
  have hB_lo : 0 ≤ R * (arctan (t / R) - t / R) + t ^ 3 / (3 * R ^ 2) := by
    convert mul_nonneg hR0.le hatn_lo using 1; field_simp [hR0.ne']
  have hB_hi : R * (arctan (t / R) - t / R) + t ^ 3 / (3 * R ^ 2) ≤ t ^ 5 / 3125 := by
    have hmul := mul_le_mul_of_nonneg_left hatn_hi hR0.le
    have h1 : R * ((t / R) ^ 5 / 5) = t ^ 5 / (5 * R ^ 4) := by field_simp [hR0.ne']
    have h2 : t ^ 5 / (5 * R ^ 4) ≤ t ^ 5 / 3125 :=
      div_le_div_of_nonneg_left (pow_nonneg ht0 5) (by norm_num) (by linarith)
    have h3 : R * (arctan (t / R) - t / R + (t / R) ^ 3 / 3) =
        R * (arctan (t / R) - t / R) + t ^ 3 / (3 * R ^ 2) := by field_simp [hR0.ne']
    linarith
  have hdiff_eq : saddleF1 R t - saddleC3 R * t ^ 3 / 6 =
      exp R * ((sin t - t + t ^ 3 / 6) -
        (R * (arctan (t / R) - t / R) + t ^ 3 / (3 * R ^ 2))) := by
    dsimp [saddleF1, saddleC3]; field_simp [hR0.ne']; ring
  have hdiff_lo : 0 ≤ saddleF1 R t - saddleC3 R * t ^ 3 / 6 := by
    rw [hdiff_eq]; exact mul_nonneg hexp.le (by linarith)
  have hdiff_hi : saddleF1 R t - saddleC3 R * t ^ 3 / 6 ≤ exp R * t ^ 5 / 120 := by
    rw [hdiff_eq]
    have hinner : (sin t - t + t ^ 3 / 6) -
        (R * (arctan (t / R) - t / R) + t ^ 3 / (3 * R ^ 2)) ≤ t ^ 5 / 120 := by linarith
    linarith [mul_le_mul_of_nonneg_left hinner hexp.le]
  have hR2 : (25 : ℝ) ≤ R ^ 2 := by nlinarith
  have hc3_neg : saddleC3 R ≤ 0 := by
    dsimp [saddleC3]
    have h2R : 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  have habs_c3 : |saddleC3 R| = -saddleC3 R := abs_of_nonpos hc3_neg
  have hc3_bound : |saddleC3 R| * t ^ 3 / 6 ≤ exp R * t ^ 3 / 6 := by
    rw [habs_c3]; dsimp [saddleC3]
    linarith [show 0 ≤ 2 / R ^ 2 * exp R * t ^ 3 by positivity]
  have hc3_ge : exp R * t ^ 5 / 120 ≤ |saddleC3 R| * t ^ 3 / 6 := by
    rw [habs_c3]; dsimp [saddleC3]
    have ht5_3 : t ^ 5 ≤ t ^ 3 := by nlinarith [show t ^ 2 ≤ 1 by nlinarith, pow_nonneg ht0 3]
    have h2R : 2 / R ^ 2 ≤ 2 / 25 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR2
    have h1 : (23 / 25 : ℝ) ≤ 1 - 2 / R ^ 2 := by linarith
    have h2 : exp R * t ^ 5 / 120 ≤ exp R * (23 / 25) * t ^ 3 / 6 := by
      nlinarith [pow_nonneg ht0 3]
    have h3 : exp R * (23 / 25) * t ^ 3 / 6 ≤ -(-exp R * (1 - 2 / R ^ 2)) * t ^ 3 / 6 := by
      linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hexp.le (pow_nonneg ht0 3))]
    linarith
  refine ⟨?_, hc3_bound, ?_⟩
  · rw [abs_le]; rw [habs_c3] at hc3_ge ⊢; constructor <;> linarith
  · rw [abs_of_nonneg hdiff_lo]; exact hdiff_hi

private lemma saddleF2_bounds {R t : ℝ} (hR : 5 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ saddleF2 R t ∧
    saddleF2 R t ≤ 2 / 45 * exp R * t ^ 4 ∧
    |saddleF2 R t - saddleC4 R * t ^ 4 / 24| ≤ 3 / 2080 * exp R * t ^ 6 := by
  have hR0 : 0 < R := by linarith
  have hexp : 0 < exp R := exp_pos R
  obtain ⟨-, hcos_hi, hcos_lo, -, -⟩ := trig_taylor_bounds ht0
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_add_taylor_bounds (by positivity : 0 ≤ t ^ 2 / R ^ 2)
  have hR3 : (125 : ℝ) ≤ R ^ 3 := by
    calc (125 : ℝ) = 5 ^ 3 := by norm_num
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by norm_num) hR 3
  have hR5 : (3125 : ℝ) ≤ R ^ 5 := by
    calc (3125 : ℝ) = 5 ^ 5 := by norm_num
      _ ≤ R ^ 5 := pow_le_pow_left₀ (by norm_num) hR 5
  have hdiff_eq : saddleF2 R t - saddleC4 R * t ^ 4 / 24 =
      exp R * ((cos t - 1 + t ^ 2 / 2 - t ^ 4 / 24) -
        (R / 2 * (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2 + (t ^ 2 / R ^ 2) ^ 2 / 2))) := by
    dsimp [saddleF2, saddleC4]; field_simp [hR0.ne']; ring
  have hE_lo : 0 ≤ R / 2 *
      (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2 + (t ^ 2 / R ^ 2) ^ 2 / 2) :=
    mul_nonneg (by positivity) hlog_lo
  have hE_hi : R / 2 *
      (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2 + (t ^ 2 / R ^ 2) ^ 2 / 2) ≤ t ^ 6 / 18750 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_hi (by positivity : 0 ≤ R / 2)
    have h1 : R / 2 * ((t ^ 2 / R ^ 2) ^ 3 / 3) = t ^ 6 / (6 * R ^ 5) := by
      field_simp [hR0.ne']; ring
    have h2 : t ^ 6 / (6 * R ^ 5) ≤ t ^ 6 / 18750 :=
      div_le_div_of_nonneg_left (pow_nonneg ht0 6) (by norm_num) (by linarith)
    linarith
  have hdiff_nonpos : saddleF2 R t - saddleC4 R * t ^ 4 / 24 ≤ 0 := by
    rw [hdiff_eq]; exact mul_nonpos_of_nonneg_of_nonpos hexp.le (by linarith)
  have hdiff_ge : -(3 / 2080 * exp R * t ^ 6) ≤ saddleF2 R t - saddleC4 R * t ^ 4 / 24 := by
    rw [hdiff_eq]
    have hinner : -(3 / 2080 * t ^ 6) ≤ (cos t - 1 + t ^ 2 / 2 - t ^ 4 / 24) -
        (R / 2 * (log (1 + t ^ 2 / R ^ 2) - t ^ 2 / R ^ 2 + (t ^ 2 / R ^ 2) ^ 2 / 2)) := by
      linarith [pow_nonneg ht0 6]
    linarith [mul_le_mul_of_nonneg_left hinner hexp.le]
  have hc4_hi : saddleC4 R * t ^ 4 / 24 ≤ 2 / 45 * exp R * t ^ 4 := by
    dsimp [saddleC4]
    have h6R : 6 / R ^ 3 ≤ 6 / 125 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR3
    nlinarith [mul_nonneg hexp.le (pow_nonneg ht0 4)]
  have hF2_nonneg : 0 ≤ saddleF2 R t := by
    have ht6_4 : t ^ 6 ≤ t ^ 4 := by nlinarith [show t ^ 2 ≤ 1 by nlinarith, pow_nonneg ht0 4]
    have hc4_lo : exp R * t ^ 4 / 24 ≤ saddleC4 R * t ^ 4 / 24 := by
      dsimp [saddleC4]; linarith [show 0 ≤ exp R * (6 / R ^ 3) * t ^ 4 by positivity]
    nlinarith [pow_nonneg ht0 4]
  refine ⟨hF2_nonneg, by linarith, ?_⟩
  rw [abs_of_nonpos hdiff_nonpos]; linarith

/-- Explicit pointwise bound on the saddle-point remainder `saddleRem R t` for $R \ge 5$,
$\varepsilon < 1$, and $0 \le t \le \varepsilon$. -/
lemma abs_saddleRem_le {R ε t : ℝ} (hR : 5 ≤ R) (hε_lt : ε < 1) (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    |saddleRem R t| ≤
      exp (exp R * ε ^ 4 / 22) *
        (exp (4 * R) / 31104 * t ^ 12 + exp (2 * R) / 416 * t ^ 8 +
          exp (3 * R) / 1620 * t ^ 10 + 3 * exp R / 2080 * t ^ 6) := by
  have ht1 : t ≤ 1 := htε.trans hε_lt.le
  obtain ⟨hf1_c3, hc3_hi, hf1_rem⟩ := saddleF1_bounds hR ht0 ht1
  obtain ⟨hf2_lo, hf2_hi, hf2_rem⟩ := saddleF2_bounds hR ht0 ht1
  obtain ⟨hexp1_lo, hexp1_hi, hexp2_lo, hexp2_hi⟩ := exp_sub_one_bounds hf2_lo
  have hf1_hi : |saddleF1 R t| ≤ exp R * t ^ 3 / 6 := hf1_c3.trans hc3_hi
  have hε0 : 0 ≤ ε := ht0.trans htε
  have hexp_f2_le : exp (saddleF2 R t) ≤ exp (exp R * ε ^ 4 / 22) :=
    exp_le_exp.mpr <| hf2_hi.trans <| (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ht0 htε 4) (by positivity)).trans
      (by nlinarith [mul_nonneg (exp_nonneg R) (pow_nonneg hε0 4)])
  have hone_le_exp : 1 ≤ exp (exp R * ε ^ 4 / 22) := one_le_exp (by positivity)
  have hexp2 : exp (2 * R) = exp R ^ 2 := by simpa using exp_nat_mul R 2
  have hexp3 : exp (3 * R) = exp R ^ 3 := by simpa using exp_nat_mul R 3
  have hexp4 : exp (4 * R) = exp R ^ 4 := by simpa using exp_nat_mul R 4
  have hdecomp : saddleRem R t =
      exp (saddleF2 R t) * (cos (saddleF1 R t) - 1 + saddleF1 R t ^ 2 / 2) +
      (exp (saddleF2 R t) - 1 - saddleF2 R t) +
      saddleF1 R t ^ 2 / 2 * (1 - exp (saddleF2 R t)) +
      (saddleF2 R t - saddleC4 R * t ^ 4 / 24) -
      1 / 2 * (saddleF1 R t - saddleC3 R * t ^ 3 / 6) *
        (saddleF1 R t + saddleC3 R * t ^ 3 / 6) := by dsimp [saddleRem, saddlePoly]; ring
  have hf1_pow4 : saddleF1 R t ^ 4 ≤ (exp R * t ^ 3 / 6) ^ 4 := by
    have habs4 : |saddleF1 R t| ^ 4 = saddleF1 R t ^ 4 := by
      calc |saddleF1 R t| ^ 4 = (|saddleF1 R t| ^ 2) ^ 2 := by ring
        _ = saddleF1 R t ^ 4 := by rw [sq_abs]; ring
    simpa [habs4] using pow_le_pow_left₀ (abs_nonneg _) hf1_hi 4
  have hf1_pow2 : saddleF1 R t ^ 2 ≤ (exp R * t ^ 3 / 6) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hf1_hi 2
  have hb1 : |exp (saddleF2 R t) * (cos (saddleF1 R t) - 1 + saddleF1 R t ^ 2 / 2)| ≤
      exp (exp R * ε ^ 4 / 22) * (exp (4 * R) / 31104 * t ^ 12) := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    have hcos4 : |cos (saddleF1 R t) - 1 + saddleF1 R t ^ 2 / 2| ≤ (exp R * t ^ 3 / 6) ^ 4 / 24 :=
      (abs_cos_sub_one_add_half_sq_le _).trans (by linarith)
    refine (mul_le_mul hexp_f2_le hcos4 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [hexp4]; ring
  have hb2 : |exp (saddleF2 R t) - 1 - saddleF2 R t| ≤
      exp (exp R * ε ^ 4 / 22) * (2 / 2025 * exp (2 * R) * t ^ 8) := by
    rw [abs_of_nonneg hexp2_lo]
    have hsq : saddleF2 R t ^ 2 / 2 ≤ (2 / 45 * exp R * t ^ 4) ^ 2 / 2 := by
      linarith [pow_le_pow_left₀ hf2_lo hf2_hi 2]
    refine (hexp2_hi.trans (mul_le_mul hsq hexp_f2_le (exp_nonneg _) (by positivity))).trans_eq ?_
    rw [hexp2]; ring
  have hb3 : |saddleF1 R t ^ 2 / 2 * (1 - exp (saddleF2 R t))| ≤
      exp (exp R * ε ^ 4 / 22) * (exp (3 * R) / 1620 * t ^ 10) := by
    have habs_exp : |1 - exp (saddleF2 R t)| = exp (saddleF2 R t) - 1 := by
      rw [abs_sub_comm, abs_of_nonneg hexp1_lo]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ saddleF1 R t ^ 2 / 2), habs_exp]
    have hsq : saddleF1 R t ^ 2 / 2 ≤ (exp R * t ^ 3 / 6) ^ 2 / 2 := by linarith
    have hprod := mul_le_mul hf2_hi hexp_f2_le (exp_nonneg _) (by positivity)
    refine (mul_le_mul hsq (hexp1_hi.trans hprod) hexp1_lo (by positivity)).trans_eq ?_
    rw [hexp3]; ring
  have hb4 : |saddleF2 R t - saddleC4 R * t ^ 4 / 24| ≤
      exp (exp R * ε ^ 4 / 22) * (3 * exp R / 2080 * t ^ 6) := by
    calc |saddleF2 R t - saddleC4 R * t ^ 4 / 24|
        ≤ 1 * (3 / 2080 * exp R * t ^ 6) := by linarith
      _ ≤ exp (exp R * ε ^ 4 / 22) * (3 / 2080 * exp R * t ^ 6) :=
          mul_le_mul_of_nonneg_right hone_le_exp (by positivity)
      _ = exp (exp R * ε ^ 4 / 22) * (3 * exp R / 2080 * t ^ 6) := by ring
  have hb5 : |1 / 2 * (saddleF1 R t - saddleC3 R * t ^ 3 / 6) *
      (saddleF1 R t + saddleC3 R * t ^ 3 / 6)| ≤
      exp (exp R * ε ^ 4 / 22) * (1 / 720 * exp (2 * R) * t ^ 8) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |saddleF1 R t + saddleC3 R * t ^ 3 / 6| ≤ 2 * (exp R * t ^ 3 / 6) := by
      have hc3_abs : |saddleC3 R * t ^ 3 / 6| = |saddleC3 R| * t ^ 3 / 6 := by
        rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg ht0 3),
          abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith [abs_add_le (saddleF1 R t) (saddleC3 R * t ^ 3 / 6)]
    have hmul := mul_le_mul hf1_rem hsum (abs_nonneg _) (by positivity)
    calc 1 / 2 * |saddleF1 R t - saddleC3 R * t ^ 3 / 6| *
          |saddleF1 R t + saddleC3 R * t ^ 3 / 6|
        ≤ 1 * (1 / 2 * ((exp R * t ^ 5 / 120) * (2 * (exp R * t ^ 3 / 6)))) := by linarith
      _ ≤ exp (exp R * ε ^ 4 / 22) *
            (1 / 2 * ((exp R * t ^ 5 / 120) * (2 * (exp R * t ^ 3 / 6)))) :=
          mul_le_mul_of_nonneg_right hone_le_exp (by positivity)
      _ = exp (exp R * ε ^ 4 / 22) * (1 / 720 * exp (2 * R) * t ^ 8) := by rw [hexp2]; ring
  have htri : |saddleRem R t| ≤
      |exp (saddleF2 R t) * (cos (saddleF1 R t) - 1 + saddleF1 R t ^ 2 / 2)| +
      |exp (saddleF2 R t) - 1 - saddleF2 R t| +
      |saddleF1 R t ^ 2 / 2 * (1 - exp (saddleF2 R t))| +
      |saddleF2 R t - saddleC4 R * t ^ 4 / 24| +
      |1 / 2 * (saddleF1 R t - saddleC3 R * t ^ 3 / 6) *
        (saddleF1 R t + saddleC3 R * t ^ 3 / 6)| := by
    rw [hdecomp]
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  have h8 : (2 / 2025 + 1 / 720 : ℝ) * exp (2 * R) * t ^ 8 ≤ exp (2 * R) / 416 * t ^ 8 := by
    nlinarith [mul_nonneg (exp_nonneg (2 * R)) (pow_nonneg ht0 8)]
  linarith [mul_le_mul_of_nonneg_left h8 (exp_nonneg (exp R * ε ^ 4 / 22))]

/-! ### Moment identity for `bellAuxQ` and normalized integral formula for $J_1 / E_n$ -/

/-- Algebraic identity expressing `bellAuxQ R` in terms of the fourth and sixth Gaussian moment
ratios $c_4(R) / (8 a(R)^2)$ and $5 c_3(R)^2 / (24 a(R)^3)$ for $R > 0$. -/
lemma bellAuxQ_eq_one_add_moments {R : ℝ} (hR : 0 < R) :
    bellAuxQ R =
      1 + (saddleC4 R / (8 * saddleA R ^ 2) - 5 * saddleC3 R ^ 2 / (24 * saddleA R ^ 3)) := by
  have hR0 : R ≠ 0 := hR.ne'
  have h1R : 1 + 1 / R ≠ 0 := by positivity
  have hexp : exp R ≠ 0 := exp_ne_zero R
  rw [bellAuxQ_def]
  dsimp [saddleA, saddleC3, saddleC4]
  rw [exp_neg]
  field_simp [hR0, h1R, hexp]
  ring

/-- Normalized saddle-point integral representation of $\mathrm{Re}(J_1) / E_n$ at
$R = W_0(n + 1)$ for $\varepsilon \ge 0$. -/
lemma re_bellContourJ1_div_bellAsympE_eq {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    (bellContourJ1 n (lambertW ((n : ℝ) + 1)) ε).re / bellAsympE n =
      sqrt (2 * saddleA (lambertW ((n : ℝ) + 1)) / Real.pi) *
        ∫ t in (0 : ℝ)..ε,
          exp (-saddleA (lambertW ((n : ℝ) + 1)) * t ^ 2 / 2) *
            (exp (saddleF2 (lambertW ((n : ℝ) + 1)) t) *
              cos (saddleF1 (lambertW ((n : ℝ) + 1)) t)) := by
  set R : ℝ := lambertW ((n : ℝ) + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hR0 : 0 < R := lambertW_pos hn1
  have hmul : R * exp R = (n : ℝ) + 1 := lambertW_mul_exp (by linarith [exp_pos (-1)])
  have ha : 0 < saddleA R := saddleA_pos hR0
  rw [re_bellContourJ1_eq_integral hR0 hε]
  have hint_eq : ∀ t : ℝ,
      exp (exp R * cos t - ((n : ℝ) + 1) * log (sqrt (R ^ 2 + t ^ 2))) *
          cos (exp R * sin t - ((n : ℝ) + 1) * arctan (t / R)) =
        exp (exp R - ((n : ℝ) + 1) * log R) *
          (exp (-saddleA R * t ^ 2 / 2) * (exp (saddleF2 R t) * cos (saddleF1 R t))) := by
    intro t
    have hcos_arg : exp R * sin t - ((n : ℝ) + 1) * arctan (t / R) = saddleF1 R t := by
      dsimp [saddleF1]; rw [← hmul]; field_simp [hR0.ne']; ring
    have hlog_eq : log (sqrt (R ^ 2 + t ^ 2)) = log R + 1 / 2 * log (1 + t ^ 2 / R ^ 2) := by
      have hsq : R ^ 2 + t ^ 2 = R ^ 2 * (1 + t ^ 2 / R ^ 2) := by field_simp [hR0.ne']
      have h1pos : 0 < 1 + t ^ 2 / R ^ 2 := by positivity
      rw [hsq, sqrt_mul (sq_nonneg R), sqrt_sq hR0.le,
        log_mul hR0.ne' (sqrt_pos.mpr h1pos).ne', log_sqrt h1pos.le]
      ring
    have hexp_arg : exp R * cos t - ((n : ℝ) + 1) * log (sqrt (R ^ 2 + t ^ 2)) =
        (exp R - ((n : ℝ) + 1) * log R) + (-saddleA R * t ^ 2 / 2 + saddleF2 R t) := by
      dsimp [saddleA, saddleF2]; rw [hlog_eq, ← hmul]; field_simp [hR0.ne']; ring
    rw [hcos_arg, hexp_arg, exp_add, exp_add]; ring
  simp_rw [hint_eq, intervalIntegral.integral_const_mul]
  have hpref : (n.factorial : ℝ) / (Real.pi * exp 1) * exp (exp R - ((n : ℝ) + 1) * log R) /
      bellAsympE n = sqrt (2 * saddleA R / Real.pi) := by
    rw [bellAsympE_def]
    change (n.factorial : ℝ) / (Real.pi * exp 1) * exp (exp R - ((n : ℝ) + 1) * log R) /
        ((n.factorial : ℝ) * exp (exp R - 1) /
          (R ^ n * sqrt (2 * Real.pi * ((n : ℝ) + 1) * (R + 1)))) = _
    have hexp_f0 : exp (exp R - ((n : ℝ) + 1) * log R) = exp (exp R) / (R ^ n * R) := by
      rw [exp_sub, show ((n : ℝ) + 1) * log R = ((n + 1 : ℕ) : ℝ) * log R by push_cast; ring,
        exp_nat_mul, exp_log hR0, pow_succ]
    have hexp_e1 : exp (exp R - 1) = exp (exp R) / exp 1 := exp_sub _ _
    have hrad : sqrt (2 * Real.pi * ((n : ℝ) + 1) * (R + 1)) =
        R * (sqrt Real.pi * sqrt (2 * saddleA R)) := by
      have heq : 2 * Real.pi * ((n : ℝ) + 1) * (R + 1) =
          R ^ 2 * (Real.pi * (2 * saddleA R)) := by
        dsimp [saddleA]; rw [← hmul]; field_simp [hR0.ne']
      rw [heq, sqrt_mul (sq_nonneg R), sqrt_sq hR0.le, sqrt_mul pi_pos.le]
    have hpi_sq : Real.pi = sqrt Real.pi * sqrt Real.pi := (mul_self_sqrt pi_pos.le).symm
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hRn_ne : R ^ n ≠ 0 := pow_ne_zero n hR0.ne'
    have hspi_ne : sqrt Real.pi ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
    rw [hexp_f0, hexp_e1, hrad, sqrt_div (by positivity) Real.pi]
    conv_lhs => enter [1, 1, 2, 1]; rw [hpi_sq]
    field_simp [hfac_ne, hR0.ne', hRn_ne, hspi_ne, exp_ne_zero 1, exp_ne_zero (exp R),
      (sqrt_pos.mpr (mul_pos zero_lt_two ha)).ne']
  calc (n.factorial : ℝ) / (Real.pi * exp 1) *
        (exp (exp R - ((n : ℝ) + 1) * log R) *
          ∫ t in (0 : ℝ)..ε, exp (-saddleA R * t ^ 2 / 2) *
            (exp (saddleF2 R t) * cos (saddleF1 R t))) / bellAsympE n
      = ((n.factorial : ℝ) / (Real.pi * exp 1) *
          exp (exp R - ((n : ℝ) + 1) * log R) / bellAsympE n) *
        ∫ t in (0 : ℝ)..ε, exp (-saddleA R * t ^ 2 / 2) *
          (exp (saddleF2 R t) * cos (saddleF1 R t)) := by ring
    _ = _ := by rw [hpref]

end Papers.arxiv_2408_14182
