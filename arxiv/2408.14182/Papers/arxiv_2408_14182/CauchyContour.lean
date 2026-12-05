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

public import Papers.arxiv_2408_14182.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Cauchy Integral Representation and Four-Curve Contour Deformation for Bell Numbers

This module formalizes the complex contour integral representation and four-piece contour
deformation for the Bell numbers $B_n$ (`Nat.bell n`) from Section 3 of `arXiv:2408.14182`:

* The Cauchy integrand $\frac{\exp(e^z - 1)}{z^{n+1}}$ (`bellContourIntegrand`) and the
  circle integral identity
  $$B_n = \frac{n!}{2 \pi i} \oint_{|z| = R} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$$
  for every $R > 0$ (`bell_eq_circleIntegral`).
* The four parameterized contour segments $\Gamma_1, \Gamma_2, \Gamma_3, \Gamma_4$
  (`bellCurve1`--`bellCurve4`), their derivatives, and the corresponding path
  integrals $J_1, J_2, J_3, J_4$ (`bellContourJ1`--`bellContourJ4`).
* The contour deformation identity $B_n = J_1 + J_2 + J_3 + J_4$ for $0 < \varepsilon < R$
  (`bell_eq_add_bellContour`).
* Reduction of $J_1$ to a real symmetric integral on $[0, \varepsilon]$, together with vanishing of
  $\mathrm{Im}(J_1)$ (`bellContourJ1_eq_ofReal_integral`, `im_bellContourJ1_eq_zero`,
  `re_bellContourJ1_eq_integral`).
* Combined integral representation and norm upper bound for $J_2 + J_3$
  (`bellContourJ2_add_J3_eq_integral`, `norm_bellContourJ2_add_J3_le`) and norm
  upper bound for $J_4$ (`norm_bellContourJ4_le`).

## Main declarations

* `bellContourIntegrand`, `bellContourIntegrand_def`: the Cauchy integrand
  $\exp(e^z - 1) / z^{n+1}$.
* `bellCurve1`, `bellCurve1_def`, `deriv_bellCurve1`, `bellCurve2`, `bellCurve2_def`,
  `deriv_bellCurve2`, `bellCurve3`, `bellCurve3_def`, `deriv_bellCurve3`, `bellCurve4`,
  `bellCurve4_def`, `deriv_bellCurve4`: parameterized curves $\gamma_1, \gamma_2, \gamma_3,
  \gamma_4$ and their derivatives.
* `bellContourJ1`, `bellContourJ1_def`, `bellContourJ2`, `bellContourJ2_def`, `bellContourJ3`,
  `bellContourJ3_def`, `bellContourJ4`, `bellContourJ4_def`: contour path integrals
  $J_1, J_2, J_3, J_4$.
* `bell_eq_circleIntegral`: Cauchy circle integral representation of $B_n$.
* `bell_eq_add_bellContour`: four-curve contour deformation $B_n = J_1 + J_2 + J_3 + J_4$.
* `bellContourJ1_eq_ofReal_integral`, `im_bellContourJ1_eq_zero`,
  `re_bellContourJ1_eq_integral`: real one-dimensional integral formula for $J_1$.
* `bellContourJ2_add_J3_eq_integral`, `norm_bellContourJ2_add_J3_le`: combined
  integral formula and norm bound for $J_2 + J_3$.
* `norm_bellContourJ4_le`: symmetric real-integral norm bound for $J_4$.

## Source correspondence

* `Bounds_for_Bell_numbers_-_final.tex` (`arXiv:2408.14182`,
  Section 3):
  - `\label{eq:2}` (line 386): `bellContourIntegrand`, `bellContourIntegrand_def`,
    `bell_eq_circleIntegral`.
  - `\label{Gamma1}`--`\label{Gamma4}` (lines 391--394): `bellCurve1`--`bellCurve4`,
    `bellCurve1_def`--`bellCurve4_def`, `deriv_bellCurve1`--`deriv_bellCurve4`.
  - `\label{eq:3}` (lines 439--444): `bellContourJ1`--`bellContourJ4`,
    `bellContourJ1_def`--`bellContourJ4_def`, `bell_eq_add_bellContour`.
  - Section 3, $J_1$ real integral reduction (lines 461--465):
    `bellContourJ1_eq_ofReal_integral`, `im_bellContourJ1_eq_zero`,
    `re_bellContourJ1_eq_integral`.
  - Section 3, $J_2 + J_3$ reduction and modulus bound (lines 603--615):
    `bellContourJ2_add_J3_eq_integral`, `norm_bellContourJ2_add_J3_le`.
  - Section 3, $J_4$ modulus bound (lines 643--648): `norm_bellContourJ4_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14182

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-! ### Cauchy integrand, parameterized contour curves, and path integrals -/

/-- Cauchy integrand $\frac{\exp(e^z - 1)}{z^{n+1}}$ for the $n$th Bell number. -/
noncomputable def bellContourIntegrand (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.exp z - 1) / z ^ (n + 1)

/-- Definitional unfolding of `bellContourIntegrand`. -/
theorem bellContourIntegrand_def (n : ℕ) (z : ℂ) :
    bellContourIntegrand n z = Complex.exp (Complex.exp z - 1) / z ^ (n + 1) := by
  rfl

/-- Vertical contour segment $\gamma_1(t) = R + i t$ for $t \in (-\varepsilon, \varepsilon)$. -/
def bellCurve1 (R t : ℝ) : ℂ :=
  (R : ℂ) + Complex.I * (t : ℂ)

/-- Definitional unfolding of `bellCurve1`. -/
theorem bellCurve1_def (R t : ℝ) :
    bellCurve1 R t = (R : ℂ) + Complex.I * (t : ℂ) := by
  rfl

/-- Upper horizontal contour segment $\gamma_2(t) = (R - t) + i \varepsilon$ for
$t \in (0, R - \sqrt{R^2 - \varepsilon^2})$. -/
def bellCurve2 (R ε t : ℝ) : ℂ :=
  ((R - t : ℝ) : ℂ) + Complex.I * (ε : ℂ)

/-- Definitional unfolding of `bellCurve2`. -/
theorem bellCurve2_def (R ε t : ℝ) :
    bellCurve2 R ε t = ((R - t : ℝ) : ℂ) + Complex.I * (ε : ℂ) := by
  rfl

/-- Lower horizontal contour segment $\gamma_3(t) = t - i \varepsilon$ for
$t \in (\sqrt{R^2 - \varepsilon^2}, R)$. -/
def bellCurve3 (ε t : ℝ) : ℂ :=
  (t : ℂ) - Complex.I * (ε : ℂ)

/-- Definitional unfolding of `bellCurve3`. -/
theorem bellCurve3_def (ε t : ℝ) :
    bellCurve3 ε t = (t : ℂ) - Complex.I * (ε : ℂ) := by
  rfl

/-- Circular arc $\gamma_4(t) = R e^{i t}$ of radius $R$. -/
noncomputable def bellCurve4 (R t : ℝ) : ℂ :=
  (R : ℂ) * Complex.exp (Complex.I * (t : ℂ))

/-- Definitional unfolding of `bellCurve4`. -/
theorem bellCurve4_def (R t : ℝ) :
    bellCurve4 R t = (R : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
  rfl

private lemma bellCurve4_eq_circleMap (R t : ℝ) :
    bellCurve4 R t = circleMap 0 R t := by
  simp [bellCurve4, circleMap, mul_comm Complex.I]

private lemma hasDerivAt_bellCurve1 (R t : ℝ) :
    HasDerivAt (bellCurve1 R) Complex.I t :=
  (((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).const_add (R : ℂ)).congr_deriv (by simp)

private lemma hasDerivAt_bellCurve2 (R ε t : ℝ) :
    HasDerivAt (bellCurve2 R ε) (-1) t :=
  ((((hasDerivAt_const t R).sub (hasDerivAt_id t)).ofReal_comp).add_const
    (Complex.I * (ε : ℂ))).congr_deriv (by simp)

private lemma hasDerivAt_bellCurve3 (ε t : ℝ) :
    HasDerivAt (bellCurve3 ε) 1 t :=
  ((hasDerivAt_id t).ofReal_comp.sub_const (Complex.I * (ε : ℂ))).congr_deriv (by simp)

private lemma hasDerivAt_bellCurve4 (R t : ℝ) :
    HasDerivAt (bellCurve4 R) (Complex.I * bellCurve4 R t) t := by
  rw [funext (bellCurve4_eq_circleMap R), mul_comm]
  exact hasDerivAt_circleMap 0 R t

private lemma continuous_bellCurve1 (R : ℝ) : Continuous (bellCurve1 R) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_bellCurve1 R t).differentiableAt

private lemma continuous_bellCurve2 (R ε : ℝ) : Continuous (bellCurve2 R ε) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_bellCurve2 R ε t).differentiableAt

private lemma continuous_bellCurve3 (ε : ℝ) : Continuous (bellCurve3 ε) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_bellCurve3 ε t).differentiableAt

private lemma continuous_bellCurve4 (R : ℝ) : Continuous (bellCurve4 R) :=
  Differentiable.continuous fun t ↦ (hasDerivAt_bellCurve4 R t).differentiableAt

/-- Derivative of the vertical segment $\gamma_1(t) = R + i t$: $\gamma_1'(t) = i$. -/
@[simp]
theorem deriv_bellCurve1 (R t : ℝ) : deriv (bellCurve1 R) t = Complex.I :=
  (hasDerivAt_bellCurve1 R t).deriv

/-- Derivative of the upper horizontal segment $\gamma_2(t) = (R - t) + i \varepsilon$:
$\gamma_2'(t) = -1$. -/
@[simp]
theorem deriv_bellCurve2 (R ε t : ℝ) : deriv (bellCurve2 R ε) t = -1 :=
  (hasDerivAt_bellCurve2 R ε t).deriv

/-- Derivative of the lower horizontal segment $\gamma_3(t) = t - i \varepsilon$:
$\gamma_3'(t) = 1$. -/
@[simp]
theorem deriv_bellCurve3 (ε t : ℝ) : deriv (bellCurve3 ε) t = 1 :=
  (hasDerivAt_bellCurve3 ε t).deriv

/-- Derivative of the circular arc $\gamma_4(t) = R e^{i t}$: $\gamma_4'(t) = i \gamma_4(t)$. -/
@[simp]
theorem deriv_bellCurve4 (R t : ℝ) : deriv (bellCurve4 R) t = Complex.I * bellCurve4 R t :=
  (hasDerivAt_bellCurve4 R t).deriv

/-- Contour integral $J_1 = \frac{n!}{2 \pi i} \int_{\Gamma_1} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$
along the vertical saddle-point segment $\Gamma_1$. -/
noncomputable def bellContourJ1 (n : ℕ) (R ε : ℝ) : ℂ :=
  ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ t in (-ε)..ε, bellContourIntegrand n (bellCurve1 R t) * deriv (bellCurve1 R) t

/-- Definitional unfolding of `bellContourJ1`. -/
theorem bellContourJ1_def (n : ℕ) (R ε : ℝ) :
    bellContourJ1 n R ε =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in (-ε)..ε, bellContourIntegrand n (bellCurve1 R t) * deriv (bellCurve1 R) t := by
  rfl

/-- Contour integral $J_2 = \frac{n!}{2 \pi i} \int_{\Gamma_2} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$
along the upper horizontal segment $\Gamma_2$. -/
noncomputable def bellContourJ2 (n : ℕ) (R ε : ℝ) : ℂ :=
  ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ t in (0 : ℝ)..(R - Real.sqrt (R ^ 2 - ε ^ 2)),
      bellContourIntegrand n (bellCurve2 R ε t) * deriv (bellCurve2 R ε) t

/-- Definitional unfolding of `bellContourJ2`. -/
theorem bellContourJ2_def (n : ℕ) (R ε : ℝ) :
    bellContourJ2 n R ε =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in (0 : ℝ)..(R - Real.sqrt (R ^ 2 - ε ^ 2)),
          bellContourIntegrand n (bellCurve2 R ε t) * deriv (bellCurve2 R ε) t := by
  rfl

/-- Contour integral $J_3 = \frac{n!}{2 \pi i} \int_{\Gamma_3} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$
along the lower horizontal segment $\Gamma_3$. -/
noncomputable def bellContourJ3 (n : ℕ) (R ε : ℝ) : ℂ :=
  ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ t in Real.sqrt (R ^ 2 - ε ^ 2)..R,
      bellContourIntegrand n (bellCurve3 ε t) * deriv (bellCurve3 ε) t

/-- Definitional unfolding of `bellContourJ3`. -/
theorem bellContourJ3_def (n : ℕ) (R ε : ℝ) :
    bellContourJ3 n R ε =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in Real.sqrt (R ^ 2 - ε ^ 2)..R,
          bellContourIntegrand n (bellCurve3 ε t) * deriv (bellCurve3 ε) t := by
  rfl

/-- Contour integral $J_4 = \frac{n!}{2 \pi i} \int_{\Gamma_4} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$
along the complementary circular arc $\Gamma_4$. -/
noncomputable def bellContourJ4 (n : ℕ) (R ε : ℝ) : ℂ :=
  ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∫ t in Real.arcsin (ε / R)..(2 * Real.pi - Real.arcsin (ε / R)),
      bellContourIntegrand n (bellCurve4 R t) * deriv (bellCurve4 R) t

/-- Definitional unfolding of `bellContourJ4`. -/
theorem bellContourJ4_def (n : ℕ) (R ε : ℝ) :
    bellContourJ4 n R ε =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in Real.arcsin (ε / R)..(2 * Real.pi - Real.arcsin (ε / R)),
          bellContourIntegrand n (bellCurve4 R t) * deriv (bellCurve4 R) t := by
  rfl

/-! ### Uniform Laurent series interchange and Cauchy circle integral -/

private lemma continuousAt_bellContourIntegrand (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (bellContourIntegrand n) z := by
  have hexp : Continuous (fun w : ℂ ↦ Complex.exp (Complex.exp w - 1)) :=
    Complex.continuous_exp.comp (Complex.continuous_exp.sub continuous_const)
  exact hexp.continuousAt.div (continuous_pow (n + 1)).continuousAt (pow_ne_zero (n + 1) hz)

private lemma hasSum_intervalIntegral_bellContourIntegrand (n : ℕ) {γ w : ℝ → ℂ}
    {a b r R_max : ℝ} (hr : 0 < r) (hR_max : 0 ≤ R_max)
    (hγ : ContinuousOn γ (Set.uIcc a b)) (hw : ContinuousOn w (Set.uIcc a b))
    (hnorm : ∀ t ∈ Set.uIcc a b, r ≤ ‖γ t‖ ∧ ‖γ t‖ ≤ R_max) :
    HasSum
      (fun k : ℕ ↦ ((Nat.bell k : ℂ) / (k.factorial : ℂ)) *
        ∫ t in a..b, (γ t ^ k / γ t ^ (n + 1)) * w t)
      (∫ t in a..b, bellContourIntegrand n (γ t) * w t) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_uIcc.bddAbove_image hw.norm
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hw_le : ∀ t ∈ Set.uIcc a b, ‖w t‖ ≤ M := fun t ht ↦
    (hM₀ (Set.mem_image_of_mem (fun s ↦ ‖w s‖) ht)).trans (le_max_left M₀ 0)
  let B : ℕ → ℝ := fun k ↦ (((Nat.bell k : ℝ) * R_max ^ k / (k.factorial : ℝ)) / r ^ (n + 1)) * M
  let F : ℕ → ℝ → ℂ := fun k t ↦
    ((Nat.bell k : ℂ) / (k.factorial : ℂ)) * ((γ t ^ k / γ t ^ (n + 1)) * w t)
  have hdom : HasSum (fun k : ℕ ↦ ∫ t in a..b, F k t)
      (∫ t in a..b, bellContourIntegrand n (γ t) * w t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ B k) ?_ ?_ ?_ ?_ ?_
    · intro k
      have hcont_F : ContinuousOn (F k) (Set.uIcc a b) := by
        refine continuousOn_const.mul ((ContinuousOn.div (hγ.pow k) (hγ.pow (n + 1)) ?_).mul hw)
        intro t ht
        have hgt : 0 < ‖γ t‖ := hr.trans_le (hnorm t ht).1
        exact pow_ne_zero (n + 1) (norm_pos_iff.mp hgt)
      exact (hcont_F.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · intro k
      refine ae_of_all _ fun t ht ↦ ?_
      have ht' : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht
      obtain ⟨hlo, hhi⟩ := hnorm t ht'
      have hpow_k : ‖γ t‖ ^ k ≤ R_max ^ k := pow_le_pow_left₀ (norm_nonneg _) hhi k
      have hpow_n : r ^ (n + 1) ≤ ‖γ t‖ ^ (n + 1) := pow_le_pow_left₀ hr.le hlo (n + 1)
      have hquot : ‖γ t ^ k / γ t ^ (n + 1)‖ ≤ R_max ^ k / r ^ (n + 1) := by
        rw [norm_div, norm_pow, norm_pow]
        exact div_le_div₀ (pow_nonneg hR_max k) hpow_k (pow_pos hr (n + 1)) hpow_n
      calc
        ‖F k t‖ = ((Nat.bell k : ℝ) / (k.factorial : ℝ)) *
            (‖γ t ^ k / γ t ^ (n + 1)‖ * ‖w t‖) := by
          simp only [F, norm_mul, norm_div, Complex.norm_natCast]
        _ ≤ ((Nat.bell k : ℝ) / (k.factorial : ℝ)) * ((R_max ^ k / r ^ (n + 1)) * M) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hquot (hw_le t ht') (norm_nonneg _) (by positivity)
        _ = B k := by
          dsimp [B]
          ring
    · exact ae_of_all _ fun _ _ ↦
        (((summable_bell_div_factorial R_max).div_const (r ^ (n + 1))).mul_right M)
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t ht ↦ ?_
      have hsum := ((hasSum_complex_bell_div_factorial (γ t)).div_const
        (γ t ^ (n + 1))).mul_right (w t)
      refine hsum.congr_fun fun k ↦ ?_
      dsimp [F]
      ring
  simpa only [F, intervalIntegral.integral_const_mul] using hdom

/-- Cauchy circle integral formula for the Bell numbers: for every $n \in \mathbb{N}$ and $R > 0$,
$B_n = \frac{n!}{2 \pi i} \oint_{|z| = R} \frac{\exp(e^z - 1)}{z^{n+1}}\,dz$. -/
theorem bell_eq_circleIntegral {n : ℕ} {R : ℝ} (hR : 0 < R) :
    (Nat.bell n : ℂ) =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ z in C(0, R), bellContourIntegrand n z := by
  have hser : HasSum
      (fun k : ℕ ↦ ((Nat.bell k : ℂ) / (k.factorial : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 R θ ^ k / circleMap 0 R θ ^ (n + 1)) * deriv (circleMap 0 R) θ)
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        bellContourIntegrand n (circleMap 0 R θ) * deriv (circleMap 0 R) θ) := by
    refine hasSum_intervalIntegral_bellContourIntegrand n hR hR.le
      (continuous_circleMap 0 R).continuousOn ?_ ?_
    · rw [funext (deriv_circleMap 0 R)]
      exact ((continuous_circleMap 0 R).mul continuous_const).continuousOn
    · intro θ _
      simp [norm_circleMap_zero, abs_of_pos hR]
  have hterm : ∀ k : ℕ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (circleMap 0 R θ ^ k / circleMap 0 R θ ^ (n + 1)) * deriv (circleMap 0 R) θ) =
        if k = n then 2 * (Real.pi : ℂ) * Complex.I else 0 := by
    intro k
    have hci : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 R θ ^ k / circleMap 0 R θ ^ (n + 1)) * deriv (circleMap 0 R) θ) =
        ∮ z in C(0, R), (z ^ k / z ^ (n + 1)) := by
      simp only [circleIntegral, smul_eq_mul, mul_comm]
    rw [hci]
    by_cases hkn : k = n
    · subst hkn
      have hcongr : (∮ z in C(0, R), (z ^ k / z ^ (k + 1))) = ∮ z in C(0, R), (z - 0)⁻¹ := by
        refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
        have hz0 : z ≠ 0 := by
          intro h0
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
          linarith
        rw [sub_zero, pow_succ, ← div_div, div_self (pow_ne_zero k hz0), one_div]
      simp only [↓reduceIte]
      rw [hcongr, circleIntegral.integral_sub_center_inv 0 hR.ne']
    · simp only [hkn, ↓reduceIte]
      have hm_ne : ((k : ℤ) - (n : ℤ) - 1) ≠ -1 := by omega
      have hcongr : (∮ z in C(0, R), (z ^ k / z ^ (n + 1))) =
          ∮ z in C(0, R), (z - 0) ^ ((k : ℤ) - (n : ℤ) - 1) := by
        refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
        have hz0 : z ≠ 0 := by
          intro h0
          rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
          linarith
        have hexp_eq : (k : ℤ) - (n : ℤ) - 1 = (k : ℤ) - ((n + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [sub_zero, hexp_eq, zpow_sub₀ hz0, zpow_natCast, zpow_natCast]
      rw [hcongr]
      exact circleIntegral.integral_sub_zpow_of_ne hm_ne 0 0 R
  have hsingle : HasSum
      (fun k : ℕ ↦ ((Nat.bell k : ℂ) / (k.factorial : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (circleMap 0 R θ ^ k / circleMap 0 R θ ^ (n + 1)) * deriv (circleMap 0 R) θ)
      (((Nat.bell n : ℂ) / (n.factorial : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    simp_rw [hterm]
    convert hasSum_single n (fun k hkn ↦ ?_) using 1
    · simp
    · simp [hkn]
  have heq : (∮ z in C(0, R), bellContourIntegrand n z) =
      (((Nat.bell n : ℂ) / (n.factorial : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    have hci : (∮ z in C(0, R), bellContourIntegrand n z) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          bellContourIntegrand n (circleMap 0 R θ) * deriv (circleMap 0 R) θ := by
      simp only [circleIntegral, smul_eq_mul, mul_comm]
    rw [hci]
    exact hser.unique hsingle
  rw [heq]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  field_simp [hfac, h2piI]

/-! ### Right half-plane antiderivatives and four-curve contour deformation -/

private noncomputable def bellTermPrimitive (n k : ℕ) (z : ℂ) : ℂ :=
  if k = n then Complex.log z else z ^ ((k : ℤ) - (n : ℤ)) / ((k : ℤ) - (n : ℤ))

private lemma hasDerivAt_bellTermPrimitive (n k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (bellTermPrimitive n k) (z ^ k / z ^ (n + 1)) z := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  by_cases hkn : k = n
  · subst hkn
    have hprim : bellTermPrimitive k k = Complex.log := by
      ext w
      simp [bellTermPrimitive]
    rw [hprim]
    refine (Complex.hasDerivAt_log (Or.inl hz)).congr_deriv ?_
    rw [pow_succ, ← div_div, div_self (pow_ne_zero k hz0), one_div]
  · let m : ℤ := (k : ℤ) - (n : ℤ)
    have hprim : bellTermPrimitive n k = fun w : ℂ ↦ w ^ m / (m : ℂ) := by
      ext w
      simp [bellTermPrimitive, hkn, m]
    rw [hprim]
    have hm : m ≠ 0 := sub_ne_zero.mpr (Int.ofNat_inj.not.mpr hkn)
    have hmc : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    refine ((hasDerivAt_zpow m z (Or.inl hz0)).div_const (m : ℂ)).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ hmc]
    have hexp_eq : m - 1 = (k : ℤ) - ((n + 1 : ℕ) : ℤ) := by
      dsimp [m]
      omega
    rw [hexp_eq, zpow_sub₀ hz0, zpow_natCast, zpow_natCast]

private lemma integral_bellTerm_eq_sub (n k : ℕ) {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : ∀ t, HasDerivAt γ (deriv γ t) t) (hd_cont : Continuous (deriv γ))
    (hre : ∀ t ∈ Set.uIcc a b, 0 < (γ t).re) :
    (∫ t in a..b, (γ t ^ k / γ t ^ (n + 1)) * deriv γ t) =
      bellTermPrimitive n k (γ b) - bellTermPrimitive n k (γ a) := by
  have hγ_cont : Continuous γ := Differentiable.continuous fun t ↦ (hγ t).differentiableAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hasDerivAt_bellTermPrimitive n k (hre t ht)).comp t (hγ t)) ?_
  refine (ContinuousOn.mul ?_ hd_cont.continuousOn).intervalIntegrable
  refine ContinuousOn.div (hγ_cont.continuousOn.pow k) (hγ_cont.continuousOn.pow (n + 1)) ?_
  intro t ht
  have hz0 : γ t ≠ 0 := by
    intro h0
    have hpos := hre t ht
    rw [h0, zero_re] at hpos
    exact lt_irrefl 0 hpos
  exact pow_ne_zero (n + 1) hz0

private lemma re_and_norm_bellCurves {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    let s := Real.sqrt (R ^ 2 - ε ^ 2)
    let δ := Real.arcsin (ε / R)
    (∀ t ∈ Set.uIcc (-ε) ε, 0 < (bellCurve1 R t).re ∧
      s ≤ ‖bellCurve1 R t‖ ∧ ‖bellCurve1 R t‖ ≤ R + ε) ∧
    (∀ t ∈ Set.uIcc (0 : ℝ) (R - s), 0 < (bellCurve2 R ε t).re ∧
      s ≤ ‖bellCurve2 R ε t‖ ∧ ‖bellCurve2 R ε t‖ ≤ R + ε) ∧
    (∀ t ∈ Set.uIcc s R, 0 < (bellCurve3 ε t).re ∧
      s ≤ ‖bellCurve3 ε t‖ ∧ ‖bellCurve3 ε t‖ ≤ R + ε) ∧
    (∀ t ∈ Set.uIcc (-δ) δ, 0 < (bellCurve4 R t).re ∧
      s ≤ ‖bellCurve4 R t‖ ∧ ‖bellCurve4 R t‖ ≤ R + ε) := by
  have hR : 0 < R := hε.trans hεR
  have hdiff : 0 < R ^ 2 - ε ^ 2 := by nlinarith [pow_lt_pow_left₀ hεR hε.le (by norm_num : 2 ≠ 0)]
  have hs_pos : 0 < Real.sqrt (R ^ 2 - ε ^ 2) := Real.sqrt_pos.mpr hdiff
  have hs_lt : Real.sqrt (R ^ 2 - ε ^ 2) < R :=
    (Real.sqrt_lt_sqrt hdiff.le (by nlinarith [sq_pos_of_pos hε])).trans_eq (Real.sqrt_sq hR.le)
  have hδ_pos : 0 < Real.arcsin (ε / R) := Real.arcsin_pos.mpr (div_pos hε hR)
  have hδ_lt : Real.arcsin (ε / R) < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hR).mpr hεR)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Set.uIcc_of_le (by linarith)] at ht
    refine ⟨by simpa [bellCurve1] using hR, hs_lt.le.trans ?_, ?_⟩
    · simpa [bellCurve1, abs_of_pos hR] using Complex.abs_re_le_norm (bellCurve1 R t)
    · calc
        ‖(R : ℂ) + Complex.I * (t : ℂ)‖ ≤ ‖(R : ℂ)‖ + ‖Complex.I * (t : ℂ)‖ := norm_add_le _ _
        _ = R + |t| := by simp [abs_of_pos hR]
        _ ≤ R + ε := by linarith [abs_le.mpr ht]
  · rw [Set.uIcc_of_le (by linarith)] at ht
    have hRt : Real.sqrt (R ^ 2 - ε ^ 2) ≤ R - t := by linarith [ht.2]
    have hre_eq : (bellCurve2 R ε t).re = R - t := by simp [bellCurve2]
    refine ⟨by linarith, hRt.trans ((le_abs_self _).trans ?_), ?_⟩
    · simpa [hre_eq] using Complex.abs_re_le_norm (bellCurve2 R ε t)
    · calc
        ‖((R - t : ℝ) : ℂ) + Complex.I * (ε : ℂ)‖ ≤
            ‖((R - t : ℝ) : ℂ)‖ + ‖Complex.I * (ε : ℂ)‖ := norm_add_le _ _
        _ = (R - t) + ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_mul, norm_I,
            one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ R + ε := by linarith [ht.1]
  · rw [Set.uIcc_of_le hs_lt.le] at ht
    have hre_eq : (bellCurve3 ε t).re = t := by simp [bellCurve3]
    refine ⟨by linarith [ht.1], ht.1.trans ((le_abs_self t).trans ?_), ?_⟩
    · simpa [hre_eq] using Complex.abs_re_le_norm (bellCurve3 ε t)
    · calc
        ‖(t : ℂ) - Complex.I * (ε : ℂ)‖ ≤ ‖(t : ℂ)‖ + ‖Complex.I * (ε : ℂ)‖ := norm_sub_le _ _
        _ = t + ε := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1]), norm_mul,
            norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        _ ≤ R + ε := by linarith [ht.2]
  · rw [Set.uIcc_of_le (by linarith)] at ht
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hexp_t : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I]
      simp [mul_comm]
    have hre_eq : (bellCurve4 R t).re = R * Real.cos t := by
      rw [bellCurve4_def, hexp_t]
      simp only [mul_add, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero]
    have hn : ‖bellCurve4 R t‖ = R := by
      rw [bellCurve4_eq_circleMap, norm_circleMap_zero, abs_of_pos hR]
    rw [hre_eq, hn]
    exact ⟨mul_pos hR hcos_pos, hs_lt.le, by linarith⟩

/-- Four-curve contour deformation identity for the Bell numbers: for every $n \in \mathbb{N}$ and
$0 < \varepsilon < R$, $B_n = J_1 + J_2 + J_3 + J_4$. -/
theorem bell_eq_add_bellContour {n : ℕ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    (Nat.bell n : ℂ) =
      bellContourJ1 n R ε + bellContourJ2 n R ε + bellContourJ3 n R ε + bellContourJ4 n R ε := by
  have hR : 0 < R := hε.trans hεR
  let s : ℝ := Real.sqrt (R ^ 2 - ε ^ 2)
  let δ : ℝ := Real.arcsin (ε / R)
  have hdiff_pos : 0 < R ^ 2 - ε ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hεR hε.le (by norm_num : 2 ≠ 0)]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdiff_pos
  have hεR_div_lt : ε / R < 1 := (div_lt_one hR).mpr hεR
  have hsin_δ : R * Real.sin δ = ε := by
    dsimp [δ]
    rw [Real.sin_arcsin (by linarith [div_pos hε hR]) hεR_div_lt.le, mul_div_cancel₀ ε hR.ne']
  have hcos_δ : R * Real.cos δ = s := by
    dsimp [δ, s]
    rw [Real.cos_arcsin, show 1 - (ε / R) ^ 2 = (R ^ 2 - ε ^ 2) / R ^ 2 by field_simp [hR.ne'],
      Real.sqrt_div hdiff_pos.le, Real.sqrt_sq hR.le, mul_div_cancel₀ _ hR.ne']
  have hend_4_pos : bellCurve4 R δ = bellCurve2 R ε (R - s) := by
    rw [bellCurve4_def, bellCurve2_def, mul_comm Complex.I, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← hcos_δ, ← hsin_δ]
  have hend_4_neg : bellCurve4 R (-δ) = bellCurve3 ε s := by
    rw [bellCurve4_def, bellCurve3_def, mul_comm Complex.I, Complex.exp_mul_I]
    apply Complex.ext <;> simp [← hcos_δ, ← hsin_δ]
  have hend_31 : bellCurve3 ε R = bellCurve1 R (-ε) := by
    simp [bellCurve3_def, bellCurve1_def, sub_eq_add_neg]
  have hend_12 : bellCurve1 R ε = bellCurve2 R ε 0 := by simp [bellCurve1_def, bellCurve2_def]
  obtain ⟨hb1, hb2, hb3, hb4⟩ := re_and_norm_bellCurves hε hεR
  have hRmax : 0 ≤ R + ε := by positivity
  have hd1 : Continuous (deriv (bellCurve1 R)) :=
    (funext (deriv_bellCurve1 R)) ▸ continuous_const
  have hd2 : Continuous (deriv (bellCurve2 R ε)) :=
    (funext (deriv_bellCurve2 R ε)) ▸ continuous_const
  have hd3 : Continuous (deriv (bellCurve3 ε)) :=
    (funext (deriv_bellCurve3 ε)) ▸ continuous_const
  have hd4 : Continuous (deriv (bellCurve4 R)) :=
    (funext (deriv_bellCurve4 R)) ▸ continuous_const.mul (continuous_bellCurve4 R)
  have hsum1 := hasSum_intervalIntegral_bellContourIntegrand n hs_pos hRmax
    (continuous_bellCurve1 R).continuousOn hd1.continuousOn (fun t ht ↦ (hb1 t ht).2)
  have hsum2 := hasSum_intervalIntegral_bellContourIntegrand n hs_pos hRmax
    (continuous_bellCurve2 R ε).continuousOn hd2.continuousOn (fun t ht ↦ (hb2 t ht).2)
  have hsum3 := hasSum_intervalIntegral_bellContourIntegrand n hs_pos hRmax
    (continuous_bellCurve3 ε).continuousOn hd3.continuousOn (fun t ht ↦ (hb3 t ht).2)
  have hsum4 := hasSum_intervalIntegral_bellContourIntegrand n hs_pos hRmax
    (continuous_bellCurve4 R).continuousOn hd4.continuousOn (fun t ht ↦ (hb4 t ht).2)
  have hsum123 : HasSum
      (fun k : ℕ ↦ ((Nat.bell k : ℂ) / (k.factorial : ℂ)) *
        ∫ t in (-δ)..δ, (bellCurve4 R t ^ k / bellCurve4 R t ^ (n + 1)) * deriv (bellCurve4 R) t)
      ((∫ t in (-ε)..ε, bellContourIntegrand n (bellCurve1 R t) * deriv (bellCurve1 R) t) +
        (∫ t in (0 : ℝ)..(R - s),
          bellContourIntegrand n (bellCurve2 R ε t) * deriv (bellCurve2 R ε) t) +
        (∫ t in s..R, bellContourIntegrand n (bellCurve3 ε t) * deriv (bellCurve3 ε) t)) :=
    ((hsum1.add hsum2).add hsum3).congr_fun fun k ↦ by
      have hi1 := integral_bellTerm_eq_sub n k
        (fun t ↦ deriv_bellCurve1 R t ▸ hasDerivAt_bellCurve1 R t) hd1 (fun t ht ↦ (hb1 t ht).1)
      have hi2 := integral_bellTerm_eq_sub n k
        (fun t ↦ deriv_bellCurve2 R ε t ▸ hasDerivAt_bellCurve2 R ε t) hd2 (fun t ht ↦ (hb2 t ht).1)
      have hi3 := integral_bellTerm_eq_sub n k
        (fun t ↦ deriv_bellCurve3 ε t ▸ hasDerivAt_bellCurve3 ε t) hd3 (fun t ht ↦ (hb3 t ht).1)
      have hi4 := integral_bellTerm_eq_sub n k
        (fun t ↦ deriv_bellCurve4 R t ▸ hasDerivAt_bellCurve4 R t) hd4 (fun t ht ↦ (hb4 t ht).1)
      rw [hi1, hi2, hi3, hi4, hend_4_pos, hend_4_neg, hend_31, hend_12]
      ring
  have hdeform := hsum123.unique hsum4
  let φ : ℝ → ℂ := fun t ↦ bellContourIntegrand n (bellCurve4 R t) * deriv (bellCurve4 R) t
  have hφ_cont : Continuous φ := by
    refine Continuous.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_) hd4
    have hz0 : bellCurve4 R t ≠ 0 :=
      (bellCurve4_eq_circleMap R t).symm ▸ circleMap_ne_center hR.ne'
    exact (continuousAt_bellContourIntegrand n hz0).comp (continuous_bellCurve4 R).continuousAt
  have hφ_per : Function.Periodic φ (2 * Real.pi) := fun t ↦ by
    simp only [φ, deriv_bellCurve4, bellCurve4_eq_circleMap, periodic_circleMap 0 R t]
  have hadj : (∫ t in (-δ)..δ, φ t) + (∫ t in δ..(2 * Real.pi - δ), φ t) =
      ∫ t in (-δ)..(2 * Real.pi - δ), φ t :=
    intervalIntegral.integral_add_adjacent_intervals
      (hφ_cont.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _)
  have hper_eq : (∫ t in (-δ)..(2 * Real.pi - δ), φ t) = ∫ t in (0 : ℝ)..(2 * Real.pi), φ t := by
    simpa [show -δ + 2 * Real.pi = 2 * Real.pi - δ by ring] using
      hφ_per.intervalIntegral_add_eq (-δ) 0
  have hcircle_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), φ t) =
      ∮ z in C(0, R), bellContourIntegrand n z := by
    simp only [circleIntegral, φ]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [deriv_bellCurve4, bellCurve4_eq_circleMap, deriv_circleMap, smul_eq_mul]
    ring
  rw [bell_eq_circleIntegral hR, ← hcircle_eq, ← hper_eq, ← hadj]
  dsimp [φ]
  rw [← hdeform, bellContourJ1_def, bellContourJ2_def, bellContourJ3_def, bellContourJ4_def]
  dsimp [s, δ]
  ring

/-! ### Downstream 1D integral reductions and modulus bounds -/

/-- Exact evaluation of $J_1$ as a real integral on $[0, \varepsilon]$: for $R > 0$ and
$\varepsilon \ge 0$,
$$J_1 = \frac{n!}{\pi e} \int_0^\varepsilon
  \exp\!\left(e^R \cos t - (n + 1) \ln \sqrt{R^2 + t^2}\right)
  \cos\!\left(e^R \sin t - (n + 1) \arctan(t / R)\right) dt.$$ -/
theorem bellContourJ1_eq_ofReal_integral {n : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    bellContourJ1 n R ε =
      (((n.factorial : ℝ) / (Real.pi * Real.exp 1) *
        ∫ t in (0 : ℝ)..ε,
          Real.exp (Real.exp R * Real.cos t -
            ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))) *
          Real.cos (Real.exp R * Real.sin t -
            ((n : ℝ) + 1) * Real.arctan (t / R))) : ℂ) := by
  let A : ℝ → ℝ := fun t ↦
    Real.exp R * Real.cos t - ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))
  let B : ℝ → ℝ := fun t ↦
    Real.exp R * Real.sin t - ((n : ℝ) + 1) * Real.arctan (t / R)
  let g : ℝ → ℂ := fun t ↦ bellContourIntegrand n (bellCurve1 R t)
  have hg_cont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hz0 : bellCurve1 R t ≠ 0 := by
      intro h0
      have hre0 := congr_arg Complex.re h0
      simp only [bellCurve1, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im,
        sub_zero, add_zero, zero_re] at hre0
      linarith
    exact (continuousAt_bellContourIntegrand n hz0).comp (continuous_bellCurve1 R).continuousAt
  have hg_polar : ∀ t : ℝ,
      g t = (Real.exp (-1) : ℂ) *
        ((Real.exp (A t) : ℂ) * ((Real.cos (B t) : ℂ) + (Real.sin (B t) : ℂ) * Complex.I)) := by
    intro t
    let z : ℂ := bellCurve1 R t
    have hz_re : z.re = R := by simp [z, bellCurve1]
    have hz_im : z.im = t := by simp [z, bellCurve1]
    have hz0 : z ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hz_re
      linarith
    have hnorm : ‖z‖ = Real.sqrt (R ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im, sq, sq]
    have harg : z.arg = Real.arctan (t / R) := by
      have habs : |z.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hz_re.symm ▸ hR))
      refine Real.arctan_eq_of_tan_eq ?_ (abs_lt.mp habs) |>.symm
      rw [Complex.tan_arg, hz_im, hz_re]
    have hlog : Complex.log z =
        (Real.log (Real.sqrt (R ^ 2 + t ^ 2)) : ℂ) + (Real.arctan (t / R) : ℂ) * Complex.I := by
      rw [Complex.log, hnorm, harg]
    have hz_pow : z ^ (n + 1) = Complex.exp (((n + 1 : ℕ) : ℂ) * Complex.log z) := by
      conv_lhs => rw [← Complex.exp_log hz0, ← Complex.exp_nat_mul]
    have hexp_z : Complex.exp z =
        ((Real.exp R * Real.cos t : ℝ) : ℂ) + ((Real.exp R * Real.sin t : ℝ) : ℂ) * Complex.I := by
      have hz_eq : z = (R : ℂ) + (t : ℂ) * Complex.I := by
        simp [z, bellCurve1, mul_comm]
      rw [hz_eq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      push_cast
      ring
    dsimp [g]
    rw [bellContourIntegrand_def]
    change Complex.exp (Complex.exp z - 1) / z ^ (n + 1) = _
    rw [hz_pow, ← Complex.exp_sub]
    have hexp_arg : Complex.exp z - 1 - ((n + 1 : ℕ) : ℂ) * Complex.log z =
        ((-1 : ℝ) : ℂ) + ((A t : ℂ) + (B t : ℂ) * Complex.I) := by
      rw [hexp_z, hlog]
      dsimp [A, B]
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hint_neg : IntervalIntegrable g volume (-ε) 0 := by
    refine ((hg_cont.continuousOn (s := Set.univ)).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le (neg_nonpos.mpr hε)]
    exact Set.subset_univ _
  have hint_pos : IntervalIntegrable g volume 0 ε := by
    refine ((hg_cont.continuousOn (s := Set.univ)).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hε]
    exact Set.subset_univ _
  have hint_comp_neg : IntervalIntegrable (fun t : ℝ ↦ g (-t)) volume 0 ε :=
    (hg_cont.comp continuous_neg : Continuous fun t : ℝ ↦ g (-t)).intervalIntegrable 0 ε
  have hsplit : (∫ t in (-ε)..ε, g t) = (∫ t in (0 : ℝ)..ε, (g (-t) + g t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos]
    have hcomp : (∫ t in (-ε)..(0 : ℝ), g t) = ∫ t in (0 : ℝ)..ε, g (-t) := by
      simp [intervalIntegral.integral_comp_neg]
    rw [hcomp, ← intervalIntegral.integral_add hint_comp_neg hint_pos]
  have hsum_even : ∀ t : ℝ,
      g (-t) + g t =
        (2 * Real.exp (-1) : ℂ) * ((Real.exp (A t) * Real.cos (B t) : ℝ) : ℂ) := by
    intro t
    have hA_even : A (-t) = A t := by simp [A, Real.cos_neg]
    have hB_odd : B (-t) = -B t := by
      dsimp [B]
      rw [Real.sin_neg, neg_div, Real.arctan_neg]
      ring
    rw [hg_polar (-t), hg_polar t, hA_even, hB_odd, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [bellContourJ1_def]
  simp only [deriv_bellCurve1, intervalIntegral.integral_mul_const]
  change ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((∫ t in (-ε)..ε, g t) * Complex.I) = _
  rw [hsplit, intervalIntegral.integral_congr fun t _ ↦ hsum_even t,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Real.exp_neg,
    Complex.ofReal_inv]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have he1 : ((Real.exp 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero 1)
  dsimp [A, B]
  push_cast
  field_simp [hpi, he1, Complex.I_ne_zero]

/-- The saddle-point integral $J_1$ is purely real ($\mathrm{Im}(J_1) = 0$) whenever $R > 0$ and
$\varepsilon \ge 0$. -/
theorem im_bellContourJ1_eq_zero {n : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    (bellContourJ1 n R ε).im = 0 := by
  rw [bellContourJ1_eq_ofReal_integral hR hε, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Real part formula for $J_1$: for $R > 0$ and $\varepsilon \ge 0$,
$$\mathrm{Re}(J_1) = \frac{n!}{\pi e} \int_0^\varepsilon
  \exp\!\left(e^R \cos t - (n + 1) \ln \sqrt{R^2 + t^2}\right)
  \cos\!\left(e^R \sin t - (n + 1) \arctan(t / R)\right) dt.$$ -/
theorem re_bellContourJ1_eq_integral {n : ℕ} {R ε : ℝ} (hR : 0 < R) (hε : 0 ≤ ε) :
    (bellContourJ1 n R ε).re =
      (n.factorial : ℝ) / (Real.pi * Real.exp 1) *
        ∫ t in (0 : ℝ)..ε,
          Real.exp (Real.exp R * Real.cos t -
            ((n : ℝ) + 1) * Real.log (Real.sqrt (R ^ 2 + t ^ 2))) *
          Real.cos (Real.exp R * Real.sin t -
            ((n : ℝ) + 1) * Real.arctan (t / R)) := by
  rw [bellContourJ1_eq_ofReal_integral hR hε, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma continuous_bellContourIntegrand_bellCurve3 (n : ℕ) {b : ℝ} (hb : b ≠ 0) :
    Continuous (fun t : ℝ ↦ bellContourIntegrand n (bellCurve3 b t)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hz0 : bellCurve3 b t ≠ 0 := fun h0 ↦ hb (by simpa [bellCurve3] using congr_arg Complex.im h0)
  exact (continuousAt_bellContourIntegrand n hz0).comp (continuous_bellCurve3 b).continuousAt

/-- Combined horizontal contour integral formula for $J_2 + J_3$: for $0 < \varepsilon < R$,
$$J_2 + J_3 = \frac{n!}{2 \pi i} \int_{\sqrt{R^2 - \varepsilon^2}}^R
  \left(\frac{\exp(e^{t - i \varepsilon} - 1)}{(t - i \varepsilon)^{n+1}} -
    \frac{\exp(e^{t + i \varepsilon} - 1)}{(t + i \varepsilon)^{n+1}}\right) dt.$$ -/
theorem bellContourJ2_add_J3_eq_integral {n : ℕ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    bellContourJ2 n R ε + bellContourJ3 n R ε =
      ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ t in Real.sqrt (R ^ 2 - ε ^ 2)..R,
          (bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ)) -
            bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))) := by
  let s : ℝ := Real.sqrt (R ^ 2 - ε ^ 2)
  have hR : 0 < R := hε.trans hεR
  have hdiff_pos : 0 < R ^ 2 - ε ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hεR hε.le (by norm_num : 2 ≠ 0)]
  have hs_le_R : s ≤ R :=
    (Real.sqrt_lt_sqrt hdiff_pos.le (by nlinarith [sq_pos_of_pos hε])).le.trans
      (Real.sqrt_sq hR.le).le
  have hcurve3_neg : ∀ t : ℝ, bellCurve3 (-ε) t = (t : ℂ) + Complex.I * (ε : ℂ) := fun t ↦ by
    simp [bellCurve3_def]
  have hcont_pos' : ContinuousOn
      (fun t : ℝ ↦ bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))) (Set.uIcc s R) := by
    rw [Set.uIcc_of_le hs_le_R]
    simpa only [hcurve3_neg] using
      (continuous_bellContourIntegrand_bellCurve3 n (neg_ne_zero.mpr hε.ne')).continuousOn
  have hcont_neg' : ContinuousOn
      (fun t : ℝ ↦ bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ))) (Set.uIcc s R) := by
    rw [Set.uIcc_of_le hs_le_R]
    simpa only [bellCurve3_def] using
      (continuous_bellContourIntegrand_bellCurve3 n hε.ne').continuousOn
  have hJ2_sub :
      (∫ u in (0 : ℝ)..(R - s),
          bellContourIntegrand n (bellCurve2 R ε u) * deriv (bellCurve2 R ε) u) =
        -∫ t in s..R, bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ)) := by
    simp only [deriv_bellCurve2, mul_neg, mul_one, intervalIntegral.integral_neg, neg_inj,
      bellCurve2_def]
    simpa [show R - (R - s) = s by ring] using
      intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))) R
        (a := 0) (b := R - s)
  rw [bellContourJ2_def, bellContourJ3_def]
  change ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∫ u in (0 : ℝ)..(R - s),
        bellContourIntegrand n (bellCurve2 R ε u) * deriv (bellCurve2 R ε) u) +
    ((n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      (∫ t in s..R, bellContourIntegrand n (bellCurve3 ε t) * deriv (bellCurve3 ε) t) = _
  rw [hJ2_sub]
  simp only [deriv_bellCurve3, mul_one, bellCurve3_def]
  rw [← mul_add, add_comm (-_), ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub hcont_neg'.intervalIntegrable hcont_pos'.intervalIntegrable]

/-- Modulus upper bound for $J_2 + J_3$: for $0 < \varepsilon < R$,
$$\|J_2 + J_3\| \le \frac{n!}{\pi e} \int_{\sqrt{R^2 - \varepsilon^2}}^R
  \frac{\exp(e^t \cos \varepsilon)}{\sqrt{t^2 + \varepsilon^2}^{\,n+1}}\,dt.$$ -/
theorem norm_bellContourJ2_add_J3_le {n : ℕ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ‖bellContourJ2 n R ε + bellContourJ3 n R ε‖ ≤
      ((n.factorial : ℝ) / (Real.pi * Real.exp 1)) *
        ∫ t in Real.sqrt (R ^ 2 - ε ^ 2)..R,
          Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1) := by
  rw [bellContourJ2_add_J3_eq_integral hε hεR, norm_mul]
  let s : ℝ := Real.sqrt (R ^ 2 - ε ^ 2)
  have hR : 0 < R := hε.trans hεR
  have hdiff_pos : 0 < R ^ 2 - ε ^ 2 := by
    nlinarith [pow_lt_pow_left₀ hεR hε.le (by norm_num : 2 ≠ 0)]
  have hs_le_R : s ≤ R :=
    (Real.sqrt_lt_sqrt hdiff_pos.le (by nlinarith [sq_pos_of_pos hε])).le.trans
      (Real.sqrt_sq hR.le).le
  have hpref : ‖(n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ =
      (n.factorial : ℝ) / (2 * Real.pi) := by simp [abs_of_pos Real.pi_pos]
  rw [hpref]
  have hnorm_pm : ∀ (t b : ℝ), |b| = ε →
      ‖bellContourIntegrand n ((t : ℂ) + Complex.I * (b : ℂ))‖ =
        (Real.exp 1)⁻¹ * (Real.exp (Real.exp t * Real.cos ε) /
          Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1)) := by
    intro t b hb
    let z : ℂ := (t : ℂ) + Complex.I * (b : ℂ)
    have hz_norm : ‖z‖ = Real.sqrt (t ^ 2 + ε ^ 2) := by
      have hb2 : b ^ 2 = ε ^ 2 := by rw [← sq_abs, hb]
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [z, ← sq, hb2]
    have hexp_re : (Complex.exp z - 1).re = Real.exp t * Real.cos ε - 1 := by
      have hz_eq : z = (t : ℂ) + (b : ℂ) * Complex.I := by simp [z, mul_comm]
      have hcos_b : Real.cos b = Real.cos ε := by rw [← Real.cos_abs, hb]
      rw [sub_re, one_re, hz_eq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [mul_add, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero, hcos_b]
    rw [bellContourIntegrand_def, norm_div, Complex.norm_exp, hexp_re, norm_pow, hz_norm,
      Real.exp_sub]
    ring
  have hpt : ∀ t ∈ Set.Icc s R,
      ‖bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ)) -
          bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))‖ ≤
        (2 * (Real.exp 1)⁻¹) * (Real.exp (Real.exp t * Real.cos ε) /
          Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1)) := fun t _ ↦ by
    have hsub_eq : (t : ℂ) - Complex.I * (ε : ℂ) = (t : ℂ) + Complex.I * ((-ε : ℝ) : ℂ) := by
      push_cast; ring
    refine (norm_sub_le _ _).trans_eq ?_
    rw [hsub_eq, hnorm_pm t (-ε) (by rw [abs_neg, abs_of_pos hε]), hnorm_pm t ε (abs_of_pos hε)]
    ring
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ ‖bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ)) -
        bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))‖) volume s R := by
    refine Continuous.intervalIntegrable ?_ s R
    have heq_fn : (fun t : ℝ ↦ ‖bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ)) -
        bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ))‖) =
      fun t : ℝ ↦ ‖bellContourIntegrand n (bellCurve3 ε t) -
        bellContourIntegrand n (bellCurve3 (-ε) t)‖ := by ext t; simp [bellCurve3_def]
    rw [heq_fn]
    exact Continuous.norm ((continuous_bellContourIntegrand_bellCurve3 n hε.ne').sub
      (continuous_bellContourIntegrand_bellCurve3 n (neg_ne_zero.mpr hε.ne')))
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (2 * (Real.exp 1)⁻¹) * (Real.exp (Real.exp t * Real.cos ε) /
        Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1))) volume s R :=
    (continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero (n + 1) (Real.sqrt_pos.mpr (by positivity)).ne')).intervalIntegrable s R
  have hint_le :
      ‖∫ t in s..R, (bellContourIntegrand n ((t : ℂ) - Complex.I * (ε : ℂ)) -
          bellContourIntegrand n ((t : ℂ) + Complex.I * (ε : ℂ)))‖ ≤
        (2 * (Real.exp 1)⁻¹) * ∫ t in s..R,
          Real.exp (Real.exp t * Real.cos ε) / Real.sqrt (t ^ 2 + ε ^ 2) ^ (n + 1) :=
    (intervalIntegral.norm_integral_le_integral_norm hs_le_R).trans
      ((intervalIntegral.integral_mono_on hs_le_R hint_lhs hint_rhs hpt).trans_eq
        (intervalIntegral.integral_const_mul _ _))
  have hcoef : ((n.factorial : ℝ) / (2 * Real.pi)) * (2 * (Real.exp 1)⁻¹) =
      (n.factorial : ℝ) / (Real.pi * Real.exp 1) := by
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1]
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  rw [← mul_assoc, hcoef]

/-- Modulus upper bound for the circular arc integral $J_4$: for $0 < \varepsilon < R$,
$$\|J_4\| \le \frac{n!}{\pi e R^n} \int_{\arcsin(\varepsilon / R)}^\pi
  \exp\!\left(e^{R \cos t} \cos(R \sin t)\right) dt.$$ -/
theorem norm_bellContourJ4_le {n : ℕ} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R) :
    ‖bellContourJ4 n R ε‖ ≤
      ((n.factorial : ℝ) / (Real.pi * Real.exp 1 * R ^ n)) *
        ∫ t in Real.arcsin (ε / R)..Real.pi,
          Real.exp (Real.exp (R * Real.cos t) * Real.cos (R * Real.sin t)) := by
  let δ : ℝ := Real.arcsin (ε / R)
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (Real.exp (R * Real.cos t) * Real.cos (R * Real.sin t))
  have hR : 0 < R := hε.trans hεR
  have hδ_pos : 0 < δ := Real.arcsin_pos.mpr (div_pos hε hR)
  have hδ_lt : δ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hR).mpr hεR)
  have hδ_le_2pi : δ ≤ 2 * Real.pi - δ := by linarith
  have hψ_cont : Continuous ψ := by fun_prop
  have hnorm_pt : ∀ t : ℝ,
      ‖bellContourIntegrand n (bellCurve4 R t) * deriv (bellCurve4 R) t‖ =
        (1 / (Real.exp 1 * R ^ n)) * ψ t := by
    intro t
    have hz_norm : ‖bellCurve4 R t‖ = R := by
      rw [bellCurve4_eq_circleMap, norm_circleMap_zero, abs_of_pos hR]
    have hd_norm : ‖deriv (bellCurve4 R) t‖ = R := by
      rw [deriv_bellCurve4, norm_mul, norm_I, one_mul, hz_norm]
    have hexp_re : (Complex.exp (bellCurve4 R t) - 1).re =
        Real.exp (R * Real.cos t) * Real.cos (R * Real.sin t) - 1 := by
      have hz_eq : bellCurve4 R t =
          ((R * Real.cos t : ℝ) : ℂ) + ((R * Real.sin t : ℝ) : ℂ) * Complex.I := by
        rw [bellCurve4_def, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]
        push_cast; ring
      rw [sub_re, one_re, hz_eq, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [mul_add, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
        zero_mul, add_zero]
    rw [norm_mul, hd_norm, bellContourIntegrand_def, norm_div, Complex.norm_exp, hexp_re,
      norm_pow, hz_norm, Real.exp_sub, pow_succ]
    dsimp [ψ]
    field_simp [hR.ne', Real.exp_ne_zero 1]
  have hsymm : (∫ t in δ..(2 * Real.pi - δ), ψ t) = 2 * ∫ t in δ..Real.pi, ψ t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_cont.intervalIntegrable δ Real.pi)
      (hψ_cont.intervalIntegrable Real.pi (2 * Real.pi - δ))]
    have hcomp := intervalIntegral.integral_comp_sub_left ψ (2 * Real.pi) (a := δ) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    have heq2 : (∫ t in Real.pi..(2 * Real.pi - δ), ψ t) = ∫ t in δ..Real.pi, ψ t := by
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp [ψ]; rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg, Real.cos_neg]
    rw [heq2, two_mul]
  rw [bellContourJ4_def, norm_mul]
  have hpref : ‖(n.factorial : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)‖ =
      (n.factorial : ℝ) / (2 * Real.pi) := by simp [abs_of_pos Real.pi_pos]
  rw [hpref]
  have hint_le :
      ‖∫ t in δ..(2 * Real.pi - δ),
          bellContourIntegrand n (bellCurve4 R t) * deriv (bellCurve4 R) t‖ ≤
        (1 / (Real.exp 1 * R ^ n)) * (2 * ∫ t in δ..Real.pi, ψ t) :=
    (intervalIntegral.norm_integral_le_integral_norm hδ_le_2pi).trans_eq
      ((intervalIntegral.integral_congr fun t _ ↦ hnorm_pt t).trans
        ((intervalIntegral.integral_const_mul _ _).trans (congr_arg _ hsymm)))
  have hcoef : ((n.factorial : ℝ) / (2 * Real.pi)) * ((1 / (Real.exp 1 * R ^ n)) * 2) =
      (n.factorial : ℝ) / (Real.pi * Real.exp 1 * R ^ n) := by
    field_simp [Real.pi_ne_zero, Real.exp_ne_zero 1, pow_ne_zero n hR.ne']
  refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq ?_
  dsimp [δ, ψ]
  rw [← hcoef]
  ring

end Papers.arxiv_2408_14182
