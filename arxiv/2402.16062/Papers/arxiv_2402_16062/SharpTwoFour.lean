module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16062.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Papers.arxiv_2402_16062.KernelPDE
import Papers.arxiv_2402_16062.MobiusChange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Sharp $L^\infty$ Gradient Estimates for $2$- and $4$-Harmonic Functions

This module formalizes Section 3 of David Kalaj, *Sharp pointwise estimate of $\alpha$-harmonic
functions* (`arXiv:2402.16062`), proving sharp pointwise gradient bounds for $2$-harmonic and
$4$-harmonic Poisson integrals of $L^\infty(\mathbb{T})$ boundary functions under standard Lean
axioms:

1. The conjectural $L^\infty(\mathbb{T})$ sharp gradient constant `sharpGradConjectureBound`
   and predicate `SharpGradConjecture`, together with its algebraic simplifications at
   $\alpha = 2$ and $\alpha = 4$.
2. The angular integral functional `phiFunc`, its symmetry properties ($\pi$-periodicity,
   evenness, and reflection across $\pi/2$), exact closed-form elementary evaluations and
   derivatives at $\alpha = 2$ and $\alpha = 4$, and monotonicity on $[0, \pi/2]$.
3. Sharp pointwise gradient bounds and explicit $L^\infty(\mathbb{T})$ extremals at every point
   $z \in \mathbb{D}$ for $\alpha = 2$ (`theorem_sec3_two`, `theorem_sec3_two_sharp`) and
   $\alpha = 4$ (`theorem_sec3_four`, `theorem_sec3_four_sharp`), confirming
   `SharpGradConjecture 2` and `SharpGradConjecture 4`.

## Main declarations

* `Papers.arxiv_2402_16062.sharpGradConjectureBound`,
  `Papers.arxiv_2402_16062.sharpGradConjectureBound_two`,
  `Papers.arxiv_2402_16062.sharpGradConjectureBound_four`,
  `Papers.arxiv_2402_16062.SharpGradConjecture`.
* `Papers.arxiv_2402_16062.phiFunc`, `Papers.arxiv_2402_16062.phiFunc_periodic`,
  `Papers.arxiv_2402_16062.phiFunc_neg`, `Papers.arxiv_2402_16062.phiFunc_pi_sub`,
  `Papers.arxiv_2402_16062.phiFunc_pi_div_two_two`,
  `Papers.arxiv_2402_16062.phiFunc_pi_div_two_four`,
  `Papers.arxiv_2402_16062.hasDerivAt_phiFunc_two`,
  `Papers.arxiv_2402_16062.hasDerivAt_phiFunc_four`,
  `Papers.arxiv_2402_16062.monotoneOn_phiFunc_two`,
  `Papers.arxiv_2402_16062.monotoneOn_phiFunc_four`.
* `Papers.arxiv_2402_16062.circleLpNorm_one_realDeriv_alphaPoissonKernel`,
  `Papers.arxiv_2402_16062.theorem_sec3_two`,
  `Papers.arxiv_2402_16062.theorem_sec3_two_sharp`,
  `Papers.arxiv_2402_16062.theorem_sec3_four`,
  `Papers.arxiv_2402_16062.theorem_sec3_four_sharp`,
  `Papers.arxiv_2402_16062.sharpGradConjecture_two`,
  `Papers.arxiv_2402_16062.sharpGradConjecture_four`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 3, Remark 3.1: `sharpGradConjectureBound`, `SharpGradConjecture`,
    `sharpGradConjecture_two`, `sharpGradConjecture_four`.
  - Section 3 ($\Phi(t)$ and its derivatives for $\alpha = 2, 4$): `phiFunc`,
    `hasDerivAt_phiFunc_two`, `hasDerivAt_phiFunc_four`, `monotoneOn_phiFunc_two`,
    `monotoneOn_phiFunc_four`.
  - Section 3, Theorem 3.2 (corrected from $|f(z)|$ to $|Df(z)|$): `theorem_sec3_two`,
    `theorem_sec3_two_sharp`, `theorem_sec3_four`, `theorem_sec3_four_sharp`.

## Formalization Notes

* In Section 3, the theorem statement writes $|f(z)|$ on the left-hand side instead of
  $|Df(z)|$ (`‖fderiv ℝ (alphaPoissonIntegral α f) z‖`), whereas the surrounding Remark 3.1
  and the proof bound the differential norm $|Df(z)|$ via $\Phi(t)$. This module formalizes
  the gradient estimate and proves it sharp.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Conjectural Sharp $L^\infty$ Gradient Bound -/

section ConjectureBound

/-- The conjectural sharp $L^\infty(\mathbb{T})$ gradient bound constant
$$\frac{\Gamma(1 + \alpha/2)^2}{\Gamma(1 + \alpha)}
  \frac{(1 + r)^{2 + \alpha} - (1 - r)^{2 + \alpha}}{\pi r (1 - r^2)}.$$ -/
def sharpGradConjectureBound (α r : ℝ) : ℝ :=
  alphaPoissonNormConst α * ((1 + r) ^ (2 + α) - (1 - r) ^ (2 + α)) / (π * r * (1 - r ^ 2))

/-- Definitional expansion of `sharpGradConjectureBound`. -/
theorem sharpGradConjectureBound_def (α r : ℝ) :
    sharpGradConjectureBound α r =
      alphaPoissonNormConst α * ((1 + r) ^ (2 + α) - (1 - r) ^ (2 + α)) /
        (π * r * (1 - r ^ 2)) := by rfl

/-- Simplification of `sharpGradConjectureBound` at $\alpha = 2$ for $r \ne 0$. -/
theorem sharpGradConjectureBound_two {r : ℝ} (hr : r ≠ 0) :
    sharpGradConjectureBound 2 r = 4 * (1 + r ^ 2) / (π * (1 - r ^ 2)) := by
  rw [sharpGradConjectureBound_def, alphaPoissonNormConst_two]
  have h4 : (2 + 2 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
  rw [h4, Real.rpow_natCast, Real.rpow_natCast]
  have hnum : (1 + r) ^ 4 - (1 - r) ^ 4 = 8 * r * (1 + r ^ 2) := by ring
  rw [hnum]
  by_cases h1 : 1 - r ^ 2 = 0
  · simp [h1]
  · field_simp [hr, Real.pi_ne_zero, h1]
    ring

/-- Simplification of `sharpGradConjectureBound` at $\alpha = 4$ for $r \ne 0$. -/
theorem sharpGradConjectureBound_four {r : ℝ} (hr : r ≠ 0) :
    sharpGradConjectureBound 4 r = (6 + 20 * r ^ 2 + 6 * r ^ 4) / (3 * π * (1 - r ^ 2)) := by
  rw [sharpGradConjectureBound_def, alphaPoissonNormConst_four]
  have h6 : (2 + 4 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, Real.rpow_natCast, Real.rpow_natCast]
  have hnum : (1 + r) ^ 6 - (1 - r) ^ 6 = 2 * r * (6 + 20 * r ^ 2 + 6 * r ^ 4) := by ring
  rw [hnum]
  by_cases h1 : 1 - r ^ 2 = 0
  · simp [h1]
  · field_simp [hr, Real.pi_ne_zero, h1]
    ring

/-- Conjectural sharp pointwise gradient estimate for $\alpha$-harmonic Poisson integrals of
$L^\infty(\mathbb{T})$ boundary functions at nonzero points $z \in \mathbb{D}$. -/
def SharpGradConjecture (α : ℝ) : Prop :=
  ∀ {f : ℂ → ℂ}, MemLp f ⊤ unitCircleMeasure →
    ∀ {z : ℂ}, z ∈ openUnitDisk → z ≠ 0 →
      ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
        sharpGradConjectureBound α ‖z‖ * circleLpNorm ⊤ f

/-- Definitional characterization of `SharpGradConjecture`. -/
theorem sharpGradConjecture_iff (α : ℝ) :
    SharpGradConjecture α ↔
      ∀ {f : ℂ → ℂ}, MemLp f ⊤ unitCircleMeasure →
        ∀ {z : ℂ}, z ∈ openUnitDisk → z ≠ 0 →
          ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤
            sharpGradConjectureBound α ‖z‖ * circleLpNorm ⊤ f := by rfl

end ConjectureBound

/-! ### 2. The Angular Integral Functional $\Phi(\alpha, r, t)$ and Symmetries -/

section PhiFunc

/-- The angular integral functional
$$\Phi(\alpha, r, t) = \int_{-\pi}^{\pi} |(2 + \alpha)\cos(b + t) - \alpha r \cos t|
  \,\frac{(1 + r^2 + 2r \cos b)^{\alpha/2}}{1 - r^2}\,db.$$ -/
def phiFunc (α r t : ℝ) : ℝ :=
  ∫ b in (-π)..π, |(2 + α) * Real.cos (b + t) - α * r * Real.cos t| *
    ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2))

/-- Definitional expansion of `phiFunc`. -/
theorem phiFunc_def (α r t : ℝ) :
    phiFunc α r t =
      ∫ b in (-π)..π, |(2 + α) * Real.cos (b + t) - α * r * Real.cos t| *
        ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2)) := by rfl

/-- `phiFunc α r` is $\pi$-periodic in the angle variable $t$. -/
theorem phiFunc_periodic (α r : ℝ) : Function.Periodic (phiFunc α r) π := by
  intro t
  rw [phiFunc_def, phiFunc_def]
  congr 1; ext b
  rw [show b + (t + π) = (b + t) + π by ring, Real.cos_add_pi, Real.cos_add_pi]
  congr 1
  rw [show (2 + α) * -Real.cos (b + t) - α * r * -Real.cos t =
    -((2 + α) * Real.cos (b + t) - α * r * Real.cos t) by ring, abs_neg]

/-- `phiFunc α r` is even in the angle variable $t$. -/
theorem phiFunc_neg (α r t : ℝ) : phiFunc α r (-t) = phiFunc α r t := by
  rw [phiFunc_def, phiFunc_def]
  have h := intervalIntegral.integral_comp_neg
    (f := fun b ↦ |(2 + α) * Real.cos (b + -t) - α * r * Real.cos (-t)| *
      ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2)))
    (a := -π) (b := π)
  rw [neg_neg] at h
  rw [← h]
  congr 1; ext b
  rw [show -b + -t = -(b + t) by ring, Real.cos_neg, Real.cos_neg, Real.cos_neg]

/-- `phiFunc α r` is symmetric across $t = \pi/2$:
$\Phi(\alpha, r, \pi - t) = \Phi(\alpha, r, t)$. -/
theorem phiFunc_pi_sub (α r t : ℝ) : phiFunc α r (π - t) = phiFunc α r t := by
  rw [show π - t = -t + π by ring, phiFunc_periodic α r (-t), phiFunc_neg]

/-- Any monotone `phiFunc α r` on $[0, \pi/2]$ attains its global maximum at $t = \pi/2$. -/
theorem phiFunc_le_of_monotoneOn {α r : ℝ}
    (hmono : MonotoneOn (phiFunc α r) (Icc 0 (π / 2))) (t : ℝ) :
    phiFunc α r t ≤ phiFunc α r (π / 2) := by
  set k : ℤ := ⌊t / π⌋
  set s : ℝ := t - (k : ℝ) * π
  have hpi : 0 < π := Real.pi_pos
  have hs0 : 0 ≤ s := by
    have hk : (k : ℝ) ≤ t / π := Int.floor_le (t / π)
    have hmul : (k : ℝ) * π ≤ t := (le_div_iff₀ hpi).mp hk
    linarith
  have hs1 : s < π := by
    have hk : t / π < (k : ℝ) + 1 := Int.lt_floor_add_one (t / π)
    have hmul : t < ((k : ℝ) + 1) * π := (div_lt_iff₀ hpi).mp hk
    linarith
  have hper : phiFunc α r t = phiFunc α r s := by
    have ht : t = s + (k : ℝ) * π := by simp only [s]; ring
    rw [ht]
    exact (phiFunc_periodic α r).int_mul k s
  rw [hper]
  by_cases hle : s ≤ π / 2
  · exact hmono ⟨hs0, hle⟩ ⟨by linarith, le_rfl⟩ hle
  · have hmem : π - s ∈ Icc 0 (π / 2) := ⟨by linarith, by linarith⟩
    rw [← phiFunc_pi_sub α r s]
    exact hmono hmem ⟨by linarith, le_rfl⟩ hmem.2

/-! ### 3. Elementary Trigonometric Integrals and Splitting Identity -/

private lemma poisson_denom_pos_of_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos b := by
  have hcos : -1 ≤ Real.cos b := Real.neg_one_le_cos b
  nlinarith

private lemma integral_cos_poly (B0 B1 B2 B3 a : ℝ) :
    ∫ u in (0 : ℝ)..a,
        (B0 + B1 * Real.cos u + B2 * Real.cos u ^ 2 + B3 * Real.cos u ^ 3) =
      (B0 + B2 / 2) * a +
        (B1 + B2 / 2 * Real.cos a + B3 * (2 / 3 + Real.cos a ^ 2 / 3)) * Real.sin a := by
  let G : ℝ → ℝ := fun u ↦
    (B0 + B2 / 2) * u + (B1 + B3) * Real.sin u +
      B2 / 2 * Real.sin u * Real.cos u - B3 / 3 * Real.sin u ^ 3
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) a,
      HasDerivAt G (B0 + B1 * Real.cos u + B2 * Real.cos u ^ 2 + B3 * Real.cos u ^ 3) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ (B0 + B2 / 2) * x) (B0 + B2 / 2) u := by
      simpa using (hasDerivAt_id u).const_mul (B0 + B2 / 2)
    have h2 : HasDerivAt (fun x : ℝ ↦ (B1 + B3) * Real.sin x) ((B1 + B3) * Real.cos u) u :=
      (Real.hasDerivAt_sin u).const_mul (B1 + B3)
    have h3 : HasDerivAt (fun x : ℝ ↦ B2 / 2 * Real.sin x * Real.cos x)
        ((B2 / 2 * Real.cos u) * Real.cos u + B2 / 2 * Real.sin u * (-Real.sin u)) u :=
      ((Real.hasDerivAt_sin u).const_mul (B2 / 2)).mul (Real.hasDerivAt_cos u)
    have h4 : HasDerivAt (fun x : ℝ ↦ B3 / 3 * Real.sin x ^ 3)
        (B3 / 3 * (3 * Real.sin u ^ 2 * Real.cos u)) u := by
      simpa using ((Real.hasDerivAt_sin u).pow 3).const_mul (B3 / 3)
    have hG := ((h1.add h2).add h3).sub h4
    refine hG.congr_deriv ?_
    linear_combination -(B2 / 2 + B3 * Real.cos u) * Real.sin_sq u
  have hcont : Continuous
      (fun u ↦ B0 + B1 * Real.cos u + B2 * Real.cos u ^ 2 + B3 * Real.cos u ^ 3) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)]
  simp only [G, Real.sin_zero, mul_zero, add_zero, zero_pow (by norm_num : 3 ≠ 0), sub_zero]
  have hsq : Real.sin a ^ 2 = 1 - Real.cos a ^ 2 := Real.sin_sq a
  have hpow3 : Real.sin a ^ 3 = (1 - Real.cos a ^ 2) * Real.sin a := by
    calc Real.sin a ^ 3 = Real.sin a ^ 2 * Real.sin a := by ring
      _ = (1 - Real.cos a ^ 2) * Real.sin a := by rw [hsq]
  rw [hpow3]
  ring

private lemma integral_neg_to_pos_eq_double {g : ℝ → ℝ} (hg : Continuous g) (a : ℝ) :
    ∫ u in (-a)..a, g u = ∫ u in (0 : ℝ)..a, (g u + g (-u)) := by
  have hsplit : (∫ u in (-a)..0, g u) + (∫ u in (0 : ℝ)..a, g u) = ∫ u in (-a)..a, g u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-a) 0) (hg.intervalIntegrable 0 a)
  have hneg : ∫ u in (0 : ℝ)..a, g (-u) = ∫ u in (-a)..0, g u := by
    rw [intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := a), neg_zero]
  have hgneg : Continuous (fun u : ℝ ↦ g (-u)) := by fun_prop
  rw [← hsplit, ← hneg, add_comm,
    ← intervalIntegral.integral_add (hg.intervalIntegrable 0 a) (hgneg.intervalIntegrable 0 a)]

private lemma phiFunc_split {α r : ℝ} (hα : 0 ≤ α) (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    let θ := Real.arccos (α * r * Real.cos t / (2 + α))
    let F : ℝ → ℝ := fun b ↦
      ((2 + α) * Real.cos (b + t) - α * r * Real.cos t) *
        ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2))
    phiFunc α r t =
      2 * (∫ u in (0 : ℝ)..θ, (F (u - t) + F (-u - t))) -
        ∫ b in (0 : ℝ)..π, (F b + F (-b)) := by
  intro θ F
  have h2α : 0 < 2 + α := by linarith
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  set c : ℝ := α * r * Real.cos t / (2 + α)
  have hc_abs : |c| < 1 := by
    rw [abs_div, abs_of_pos h2α, div_lt_one h2α]
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h1 : |α * r * Real.cos t| = α * r * |Real.cos t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hr0]
    have har : α * r ≤ α := mul_le_of_le_one_right hα hr1.le
    have hprod : α * r * |Real.cos t| ≤ α * r :=
      mul_le_of_le_one_right (mul_nonneg hα hr0) hcos
    linarith
  have hc_lo : -1 ≤ c := (abs_lt.mp hc_abs).1.le
  have hc_hi : c ≤ 1 := (abs_lt.mp hc_abs).2.le
  have hθ_lo : 0 ≤ θ := Real.arccos_nonneg c
  have hθ_hi : θ ≤ π := Real.arccos_le_pi c
  have hcos_θ : Real.cos θ = c := Real.cos_arccos hc_lo hc_hi
  have hweight_nonneg : ∀ b : ℝ,
      0 ≤ (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2) := fun b ↦
    div_nonneg (Real.rpow_nonneg (poisson_denom_pos_of_nonneg hr0 hr1 b).le _) hM.le
  have hF_cont : Continuous F := by
    refine Continuous.mul ?_ ?_
    · fun_prop
    · refine Continuous.div_const ?_ _
      exact Continuous.rpow_const (by fun_prop) fun b ↦
        Or.inl (poisson_denom_pos_of_nonneg hr0 hr1 b).ne'
  have habs_F : ∀ b : ℝ,
      |(2 + α) * Real.cos (b + t) - α * r * Real.cos t| *
        ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2) / (1 - r ^ 2)) = |F b| := fun b ↦ by
    simp only [F, abs_mul, abs_of_nonneg (hweight_nonneg b)]
  have hF_per : Function.Periodic F (2 * π) := fun b ↦ by
    simp only [F]
    rw [show b + 2 * π + t = (b + t) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_add_two_pi]
  have habs_per : Function.Periodic (fun b ↦ |F b|) (2 * π) := fun b ↦ by
    dsimp only; rw [hF_per b]
  have hphi_eq : phiFunc α r t = ∫ b in (-t - θ)..(-t - θ + 2 * π), |F b| := by
    rw [phiFunc_def]
    simp_rw [habs_F]
    have hshift := habs_per.intervalIntegral_add_eq (-π) (-t - θ)
    rw [show -π + 2 * π = π by ring] at hshift
    exact hshift
  have hfull_eq : ∫ b in (-π)..π, F b = ∫ b in (-t - θ)..(-t - θ + 2 * π), F b := by
    have hshift := hF_per.intervalIntegral_add_eq (-π) (-t - θ)
    rw [show -π + 2 * π = π by ring] at hshift
    exact hshift
  have hpos_on : ∀ b ∈ uIcc (-t - θ) (-t + θ), |F b| = F b := by
    intro b hb
    rw [uIcc_of_le (by linarith)] at hb
    refine abs_of_nonneg (mul_nonneg ?_ (hweight_nonneg b))
    have hbt : |b + t| ≤ θ := abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hcos_ge : c ≤ Real.cos (b + t) := by
      rw [← hcos_θ, ← Real.cos_abs (b + t)]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, hbt.trans hθ_hi⟩ ⟨hθ_lo, hθ_hi⟩ hbt
    have hmul : α * r * Real.cos t ≤ (2 + α) * Real.cos (b + t) := by
      have := (div_le_iff₀ h2α).mp hcos_ge
      linarith
    linarith
  have hneg_on : ∀ b ∈ uIcc (-t + θ) (-t - θ + 2 * π), |F b| = -F b := by
    intro b hb
    rw [uIcc_of_le (by linarith)] at hb
    refine abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ?_ (hweight_nonneg b))
    have hu_lo : θ ≤ b + t := by linarith [hb.1]
    have hu_hi : b + t ≤ 2 * π - θ := by linarith [hb.2]
    have hcos_le : Real.cos (b + t) ≤ c := by
      rw [← hcos_θ]
      by_cases hle : b + t ≤ π
      · exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_lo, hθ_hi⟩ ⟨by linarith, hle⟩ hu_lo
      · have hsym : Real.cos (b + t) = Real.cos (2 * π - (b + t)) := by
          rw [show 2 * π - (b + t) = -(b + t) + 2 * π by ring, Real.cos_add_two_pi, Real.cos_neg]
        rw [hsym]
        exact Real.strictAntiOn_cos.antitoneOn ⟨hθ_lo, hθ_hi⟩
          ⟨by linarith, by linarith⟩ (by linarith)
    have hmul : (2 + α) * Real.cos (b + t) ≤ α * r * Real.cos t := by
      have := (le_div_iff₀ h2α).mp hcos_le
      linarith
    linarith
  have habs_cont : Continuous (fun b ↦ |F b|) := continuous_abs.comp hF_cont
  have hsplit_abs :
      ∫ b in (-t - θ)..(-t - θ + 2 * π), |F b| =
        (∫ b in (-t - θ)..(-t + θ), |F b|) +
          (∫ b in (-t + θ)..(-t - θ + 2 * π), |F b|) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (habs_cont.intervalIntegrable _ _) (habs_cont.intervalIntegrable _ _)).symm
  have hsplit_F :
      ∫ b in (-t - θ)..(-t - θ + 2 * π), F b =
        (∫ b in (-t - θ)..(-t + θ), F b) +
          (∫ b in (-t + θ)..(-t - θ + 2 * π), F b) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hF_cont.intervalIntegrable _ _) (hF_cont.intervalIntegrable _ _)).symm
  have hint1 : ∫ b in (-t - θ)..(-t + θ), |F b| = ∫ b in (-t - θ)..(-t + θ), F b :=
    intervalIntegral.integral_congr hpos_on
  have hint2 :
      ∫ b in (-t + θ)..(-t - θ + 2 * π), |F b| =
        -(∫ b in (-t + θ)..(-t - θ + 2 * π), F b) := by
    rw [intervalIntegral.integral_congr hneg_on, intervalIntegral.integral_neg]
  have hcomb :
      phiFunc α r t = 2 * (∫ b in (-t - θ)..(-t + θ), F b) - ∫ b in (-π)..π, F b := by
    rw [hphi_eq, hsplit_abs, hint1, hint2, hfull_eq, hsplit_F]
    ring
  have hshift_first :
      ∫ b in (-t - θ)..(-t + θ), F b = ∫ u in (-θ)..θ, F (u - t) := by
    have h := intervalIntegral.integral_comp_sub_right F t (a := -θ) (b := θ)
    rw [show -θ - t = -t - θ by ring, show θ - t = -t + θ by ring] at h
    exact h.symm
  have hFt_cont : Continuous (fun u : ℝ ↦ F (u - t)) := by fun_prop
  rw [hcomb, hshift_first, integral_neg_to_pos_eq_double hFt_cont θ,
    integral_neg_to_pos_eq_double hF_cont π]

/-! ### 4. Closed-Form Evaluations and Derivatives for $\alpha = 2$ and $\alpha = 4$ -/

private def phiTwoClosed (r x : ℝ) : ℝ :=
  (-16 * (1 - r ^ 2) * x * Real.arcsin x +
    (16 * (1 + r ^ 2) - 32 * x ^ 2) * Real.sqrt (1 - x ^ 2)) / (1 - r ^ 2)

private def phiFourClosed (r x : ℝ) : ℝ :=
  (-24 * (2 - r ^ 2 - r ^ 4) * x * Real.arcsin x +
    (24 + 80 * r ^ 2 + 24 * r ^ 4 - 56 * r ^ 2 * x ^ 2 - 72 * x ^ 4) *
      Real.sqrt (1 - x ^ 2)) / (1 - r ^ 2)

private lemma phiFunc_two_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    phiFunc 2 r t = phiTwoClosed r (1 / 2 * r * Real.cos t) := by
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hM_ne : 1 - r ^ 2 ≠ 0 := hM.ne'
  set x : ℝ := 1 / 2 * r * Real.cos t
  set θ : ℝ := Real.arccos x
  have hx_eq : 2 * r * Real.cos t / (2 + 2) = x := by simp only [x]; ring
  have hx_abs : |x| < 1 := by
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h1 : |x| = 1 / 2 * r * |Real.cos t| := by
      simp only [x, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hr0]
    rw [h1]; nlinarith
  have hcos_θ : Real.cos θ = x := Real.cos_arccos (abs_lt.mp hx_abs).1.le (abs_lt.mp hx_abs).2.le
  have hsin_θ : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hθ_eq : θ = π / 2 - Real.arcsin x := Real.arccos_eq_pi_div_two_sub_arcsin x
  have hsplit := phiFunc_split (α := 2) (by norm_num) hr0 hr1 t
  dsimp only at hsplit
  rw [hx_eq] at hsplit
  rw [hsplit]
  set F : ℝ → ℝ := fun b ↦
    ((2 + 2 : ℝ) * Real.cos (b + t) - 2 * r * Real.cos t) *
      ((1 + r ^ 2 + 2 * r * Real.cos b) ^ ((2 : ℝ) / 2) / (1 - r ^ 2))
  have hF_simp : ∀ b : ℝ, F b =
      (1 - r ^ 2)⁻¹ * ((4 * Real.cos (b + t) - 2 * r * Real.cos t) *
        (1 + r ^ 2 + 2 * r * Real.cos b)) := fun b ↦ by
    simp only [F]
    have hpow : (1 + r ^ 2 + 2 * r * Real.cos b) ^ ((2 : ℝ) / 2) =
        1 + r ^ 2 + 2 * r * Real.cos b := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    rw [hpow]; ring
  have hpart1 : ∀ u : ℝ, F (u - t) + F (-u - t) = (1 - r ^ 2)⁻¹ *
      ((-4 * r * (1 + r ^ 2) * Real.cos t) +
        (8 * (1 + r ^ 2) - 8 * r ^ 2 * Real.cos t ^ 2) * Real.cos u +
        (16 * r * Real.cos t) * Real.cos u ^ 2 + 0 * Real.cos u ^ 3) := fun u ↦ by
    rw [hF_simp (u - t), hF_simp (-u - t)]
    have h1 : u - t + t = u := by ring
    have h2 : -u - t + t = -u := by ring
    have h3 : -u - t = -(u + t) := by ring
    rw [h1, h2, h3, Real.cos_neg, Real.cos_neg, Real.cos_sub, Real.cos_add]
    ring
  have hpart2 : ∀ b : ℝ, F b + F (-b) = (1 - r ^ 2)⁻¹ *
      ((-4 * r * (1 + r ^ 2) * Real.cos t) +
        (8 * (1 + r ^ 2) - 8 * r ^ 2) * Real.cos t * Real.cos b +
        (16 * r * Real.cos t) * Real.cos b ^ 2 + 0 * Real.cos b ^ 3) := fun b ↦ by
    rw [hF_simp b, hF_simp (-b), Real.cos_neg, Real.cos_add,
      show -b + t = t - b by ring, Real.cos_sub]
    ring
  have hI1 : ∫ u in (0 : ℝ)..θ, (F (u - t) + F (-u - t)) =
      (1 - r ^ 2)⁻¹ *
        ((4 * r * (1 - r ^ 2) * Real.cos t) * θ +
          (8 * (1 + r ^ 2) - 4 * r ^ 2 * Real.cos t ^ 2) * Real.sin θ) := by
    simp_rw [hpart1]
    rw [intervalIntegral.integral_const_mul, integral_cos_poly]
    congr 1
    rw [hcos_θ]
    simp only [x]
    ring
  have hI2 : ∫ b in (0 : ℝ)..π, (F b + F (-b)) =
      (1 - r ^ 2)⁻¹ * (4 * r * (1 - r ^ 2) * Real.cos t * π) := by
    simp_rw [hpart2]
    rw [intervalIntegral.integral_const_mul, integral_cos_poly, Real.sin_pi]
    congr 1; ring
  change 2 * (∫ u in (0 : ℝ)..θ, (F (u - t) + F (-u - t))) -
    ∫ b in (0 : ℝ)..π, (F b + F (-b)) = phiTwoClosed r x
  rw [hI1, hI2, hsin_θ, hθ_eq]
  simp only [phiTwoClosed, x]
  field_simp [hM_ne]
  ring

private lemma phiFunc_four_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    phiFunc 4 r t = phiFourClosed r (2 / 3 * r * Real.cos t) := by
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hM_ne : 1 - r ^ 2 ≠ 0 := hM.ne'
  set x : ℝ := 2 / 3 * r * Real.cos t
  set θ : ℝ := Real.arccos x
  have hx_eq : 4 * r * Real.cos t / (2 + 4) = x := by simp only [x]; ring
  have hx_abs : |x| < 1 := by
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h1 : |x| = 2 / 3 * r * |Real.cos t| := by
      simp only [x, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg hr0]
    rw [h1]; nlinarith
  have hcos_θ : Real.cos θ = x := Real.cos_arccos (abs_lt.mp hx_abs).1.le (abs_lt.mp hx_abs).2.le
  have hsin_θ : Real.sin θ = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hθ_eq : θ = π / 2 - Real.arcsin x := Real.arccos_eq_pi_div_two_sub_arcsin x
  have hsplit := phiFunc_split (α := 4) (by norm_num) hr0 hr1 t
  dsimp only at hsplit
  rw [hx_eq] at hsplit
  rw [hsplit]
  set F : ℝ → ℝ := fun b ↦
    ((2 + 4 : ℝ) * Real.cos (b + t) - 4 * r * Real.cos t) *
      ((1 + r ^ 2 + 2 * r * Real.cos b) ^ ((4 : ℝ) / 2) / (1 - r ^ 2))
  have hF_simp : ∀ b : ℝ, F b =
      (1 - r ^ 2)⁻¹ * ((6 * Real.cos (b + t) - 4 * r * Real.cos t) *
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ 2) := fun b ↦ by
    simp only [F]
    have hpow : (1 + r ^ 2 + 2 * r * Real.cos b) ^ ((4 : ℝ) / 2) =
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ 2 := by
      rw [show (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]; ring
  set c : ℝ := Real.cos t
  set A0 : ℝ := (1 + r ^ 2) ^ 2 + 4 * r ^ 2 * (1 - c ^ 2)
  set A1 : ℝ := 4 * r * (1 + r ^ 2) * c
  set A2 : ℝ := 4 * r ^ 2 * (2 * c ^ 2 - 1)
  have hpart1 : ∀ u : ℝ, F (u - t) + F (-u - t) = (1 - r ^ 2)⁻¹ *
      ((-8 * r * c * A0) +
        (12 * A0 - 8 * r * c * A1) * Real.cos u +
        (12 * A1 - 8 * r * c * A2) * Real.cos u ^ 2 +
        (12 * A2) * Real.cos u ^ 3) := fun u ↦ by
    rw [hF_simp (u - t), hF_simp (-u - t)]
    have h1 : u - t + t = u := by ring
    have h2 : -u - t + t = -u := by ring
    have h3 : -u - t = -(u + t) := by ring
    rw [h1, h2, h3, Real.cos_neg, Real.cos_neg, Real.cos_sub, Real.cos_add]
    have hst : Real.sin t ^ 2 = 1 - c ^ 2 := Real.sin_sq t
    have hsu : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := Real.sin_sq u
    simp only [A0, A1, A2, c]
    linear_combination (1 - r ^ 2)⁻¹ * (48 * r ^ 2 * Real.cos u - 32 * r ^ 3 * Real.cos t) *
      (Real.sin u ^ 2 * hst + (1 - Real.cos t ^ 2) * hsu)
  have hpart2 : ∀ b : ℝ, F b + F (-b) = (1 - r ^ 2)⁻¹ *
      ((-8 * r * (1 + r ^ 2) ^ 2 * c) +
        (12 * (1 + r ^ 2) ^ 2 - 32 * r ^ 2 * (1 + r ^ 2)) * c * Real.cos b +
        (48 * r * (1 + r ^ 2) - 32 * r ^ 3) * c * Real.cos b ^ 2 +
        (48 * r ^ 2 * c) * Real.cos b ^ 3) := fun b ↦ by
    rw [hF_simp b, hF_simp (-b), Real.cos_neg, Real.cos_add,
      show -b + t = t - b by ring, Real.cos_sub]
    simp only [c]
    ring
  have hI1 : ∫ u in (0 : ℝ)..θ, (F (u - t) + F (-u - t)) =
      (1 - r ^ 2)⁻¹ *
        (((-8 * r * c * A0) + (12 * A1 - 8 * r * c * A2) / 2) * θ +
          ((12 * A0 - 8 * r * c * A1) + (12 * A1 - 8 * r * c * A2) / 2 * Real.cos θ +
            (12 * A2) * (2 / 3 + Real.cos θ ^ 2 / 3)) * Real.sin θ) := by
    simp_rw [hpart1]
    rw [intervalIntegral.integral_const_mul, integral_cos_poly]
  have hI2 : ∫ b in (0 : ℝ)..π, (F b + F (-b)) =
      (1 - r ^ 2)⁻¹ * (8 * r * (2 - r ^ 2 - r ^ 4) * c * π) := by
    simp_rw [hpart2]
    rw [intervalIntegral.integral_const_mul, integral_cos_poly, Real.sin_pi]
    congr 1; ring
  change 2 * (∫ u in (0 : ℝ)..θ, (F (u - t) + F (-u - t))) -
    ∫ b in (0 : ℝ)..π, (F b + F (-b)) = phiFourClosed r x
  rw [hI1, hI2, hcos_θ, hsin_θ, hθ_eq]
  simp only [phiFourClosed, A0, A1, A2, x, c]
  field_simp [hM_ne]
  ring

/-- Value of `phiFunc 2 r` at $t = \pi/2$ for $r \in [0, 1)$. -/
theorem phiFunc_pi_div_two_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    phiFunc 2 r (π / 2) = 16 * (1 + r ^ 2) / (1 - r ^ 2) := by
  rw [phiFunc_two_eq hr0 hr1 (π / 2)]
  simp [phiTwoClosed, Real.cos_pi_div_two]

/-- Value of `phiFunc 4 r` at $t = \pi/2$ for $r \in [0, 1)$. -/
theorem phiFunc_pi_div_two_four {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    phiFunc 4 r (π / 2) = 4 * (6 + 20 * r ^ 2 + 6 * r ^ 4) / (1 - r ^ 2) := by
  rw [phiFunc_four_eq hr0 hr1 (π / 2)]
  simp only [phiFourClosed, Real.cos_pi_div_two, mul_zero, Real.arcsin_zero, zero_pow two_ne_zero,
    zero_pow (by norm_num : 4 ≠ 0), sub_zero, Real.sqrt_one, mul_one, zero_add]
  ring

private lemma hasDerivAt_sqrt_one_sub_sq {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2))
      ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2))) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hinner : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    refine h.congr_deriv ?_
    simp
  simpa [div_eq_mul_inv] using hinner.sqrt h1x.ne'

private lemma hasDerivAt_phiTwoClosed {r x : ℝ} (hr1 : r < 1) (hr0 : 0 ≤ r) (hx : |x| < 1) :
    HasDerivAt (phiTwoClosed r)
      ((-16 * (1 - r ^ 2) * Real.arcsin x - 96 * x * Real.sqrt (1 - x ^ 2)) / (1 - r ^ 2)) x := by
  have hM : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have h_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hx).1]) (by linarith [(abs_lt.mp hx).2])
  have h_sqrt := hasDerivAt_sqrt_one_sub_sq hx
  have hterm1 : HasDerivAt (fun y : ℝ ↦ -16 * (1 - r ^ 2) * y * Real.arcsin y)
      ((-16 * (1 - r ^ 2) * 1) * Real.arcsin x +
        (-16 * (1 - r ^ 2) * x) * (1 / Real.sqrt (1 - x ^ 2))) x :=
    ((hasDerivAt_id x).const_mul (-16 * (1 - r ^ 2))).mul h_asin
  have hpoly : HasDerivAt (fun y : ℝ ↦ 16 * (1 + r ^ 2) - 32 * y ^ 2) (-64 * x) x := by
    have h := (hasDerivAt_const x (16 * (1 + r ^ 2))).sub ((hasDerivAt_pow 2 x).const_mul 32)
    refine h.congr_deriv ?_
    simp; ring
  have hterm2 : HasDerivAt (fun y : ℝ ↦ (16 * (1 + r ^ 2) - 32 * y ^ 2) * Real.sqrt (1 - y ^ 2))
      ((-64 * x) * Real.sqrt (1 - x ^ 2) +
        (16 * (1 + r ^ 2) - 32 * x ^ 2) * ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hpoly.mul h_sqrt
  have htot := (hterm1.add hterm2).div_const (1 - r ^ 2)
  refine htot.congr_deriv ?_
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  field_simp [hM, hs_ne]
  linear_combination (-64 * x + 96 * x) * hsq

private lemma hasDerivAt_phiFourClosed {r x : ℝ} (hr1 : r < 1) (hr0 : 0 ≤ r) (hx : |x| < 1) :
    HasDerivAt (phiFourClosed r)
      ((-24 * (2 - r ^ 2 - r ^ 4) * Real.arcsin x -
        24 * x * (3 + 7 * r ^ 2 + 15 * x ^ 2) * Real.sqrt (1 - x ^ 2)) / (1 - r ^ 2)) x := by
  have hM : 1 - r ^ 2 ≠ 0 := by nlinarith
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [abs_lt.mp hx]
  have hs_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
  have h_asin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin (by linarith [(abs_lt.mp hx).1]) (by linarith [(abs_lt.mp hx).2])
  have h_sqrt := hasDerivAt_sqrt_one_sub_sq hx
  have hterm1 : HasDerivAt (fun y : ℝ ↦ -24 * (2 - r ^ 2 - r ^ 4) * y * Real.arcsin y)
      ((-24 * (2 - r ^ 2 - r ^ 4) * 1) * Real.arcsin x +
        (-24 * (2 - r ^ 2 - r ^ 4) * x) * (1 / Real.sqrt (1 - x ^ 2))) x :=
    ((hasDerivAt_id x).const_mul (-24 * (2 - r ^ 2 - r ^ 4))).mul h_asin
  have hpoly : HasDerivAt
      (fun y : ℝ ↦ 24 + 80 * r ^ 2 + 24 * r ^ 4 - 56 * r ^ 2 * y ^ 2 - 72 * y ^ 4)
      (-112 * r ^ 2 * x - 288 * x ^ 3) x := by
    have h := ((hasDerivAt_const x (24 + 80 * r ^ 2 + 24 * r ^ 4)).sub
      ((hasDerivAt_pow 2 x).const_mul (56 * r ^ 2))).sub ((hasDerivAt_pow 4 x).const_mul 72)
    refine h.congr_deriv ?_
    simp; ring
  have hterm2 : HasDerivAt
      (fun y : ℝ ↦ (24 + 80 * r ^ 2 + 24 * r ^ 4 - 56 * r ^ 2 * y ^ 2 - 72 * y ^ 4) *
        Real.sqrt (1 - y ^ 2))
      ((-112 * r ^ 2 * x - 288 * x ^ 3) * Real.sqrt (1 - x ^ 2) +
        (24 + 80 * r ^ 2 + 24 * r ^ 4 - 56 * r ^ 2 * x ^ 2 - 72 * x ^ 4) *
          ((-2 * x) / (2 * Real.sqrt (1 - x ^ 2)))) x :=
    hpoly.mul h_sqrt
  have htot := (hterm1.add hterm2).div_const (1 - r ^ 2)
  refine htot.congr_deriv ?_
  have hsq : Real.sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  field_simp [hM, hs_ne]
  linear_combination (72 * x + 56 * r ^ 2 * x + 72 * x ^ 3) * hsq

/-- Exact derivative of `phiFunc 2 r` for $r \in [0, 1)$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_phiFunc_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (phiFunc 2 r)
      (4 * r * (2 * (1 - r ^ 2) * Real.arcsin (1 / 2 * r * Real.cos t) +
        3 * r * Real.cos t * Real.sqrt (4 - r ^ 2 * Real.cos t ^ 2)) * Real.sin t /
        (1 - r ^ 2)) t := by
  have hfun : phiFunc 2 r = fun s ↦ phiTwoClosed r (1 / 2 * r * Real.cos s) :=
    funext (phiFunc_two_eq hr0 hr1)
  rw [hfun]
  have hx_abs : |1 / 2 * r * Real.cos t| < 1 := by
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h1 : |1 / 2 * r * Real.cos t| = 1 / 2 * r * |Real.cos t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg hr0]
    rw [h1]; nlinarith
  have hinner :
      HasDerivAt (fun s : ℝ ↦ 1 / 2 * r * Real.cos s) (-(1 / 2 * r * Real.sin t)) t := by
    simpa using (Real.hasDerivAt_cos t).const_mul (1 / 2 * r)
  have hcomp := (hasDerivAt_phiTwoClosed hr1 hr0 hx_abs).comp t hinner
  refine hcomp.congr_deriv ?_
  have hsqrt : Real.sqrt (4 - r ^ 2 * Real.cos t ^ 2) =
      2 * Real.sqrt (1 - (1 / 2 * r * Real.cos t) ^ 2) := by
    have h4 : 4 - r ^ 2 * Real.cos t ^ 2 = 2 ^ 2 * (1 - (1 / 2 * r * Real.cos t) ^ 2) := by ring
    rw [h4, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  ring

/-- Exact derivative of `phiFunc 4 r` for $r \in [0, 1)$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_phiFunc_four {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    HasDerivAt (phiFunc 4 r)
      (16 * r / (27 * (1 - r ^ 2)) *
        (27 * (2 - r ^ 2 - r ^ 4) * Real.arcsin (2 / 3 * r * Real.cos t) * Real.sin t +
          r * Real.sqrt (9 - 4 * r ^ 2 * Real.cos t ^ 2) *
            (9 + 31 * r ^ 2 + 10 * r ^ 2 * Real.cos (2 * t)) * Real.sin (2 * t))) t := by
  have hfun : phiFunc 4 r = fun s ↦ phiFourClosed r (2 / 3 * r * Real.cos s) :=
    funext (phiFunc_four_eq hr0 hr1)
  rw [hfun]
  have hx_abs : |2 / 3 * r * Real.cos t| < 1 := by
    have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have h1 : |2 / 3 * r * Real.cos t| = 2 / 3 * r * |Real.cos t| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg hr0]
    rw [h1]; nlinarith
  have hinner :
      HasDerivAt (fun s : ℝ ↦ 2 / 3 * r * Real.cos s) (-(2 / 3 * r * Real.sin t)) t := by
    simpa using (Real.hasDerivAt_cos t).const_mul (2 / 3 * r)
  have hcomp := (hasDerivAt_phiFourClosed hr1 hr0 hx_abs).comp t hinner
  refine hcomp.congr_deriv ?_
  have hM : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hsqrt : Real.sqrt (9 - 4 * r ^ 2 * Real.cos t ^ 2) =
      3 * Real.sqrt (1 - (2 / 3 * r * Real.cos t) ^ 2) := by
    have h9 : 9 - 4 * r ^ 2 * Real.cos t ^ 2 = 3 ^ 2 * (1 - (2 / 3 * r * Real.cos t) ^ 2) := by
      ring
    rw [h9, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [hsqrt, Real.cos_two_mul, Real.sin_two_mul]
  field_simp [hM]
  ring

/-- `phiFunc 2 r` is monotonically increasing on $[0, \pi/2]$ for every $r \in [0, 1)$. -/
theorem monotoneOn_phiFunc_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MonotoneOn (phiFunc 2 r) (Icc 0 (π / 2)) := by
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (phiFunc 2 r) t :=
    fun t ↦ (hasDerivAt_phiFunc_two hr0 hr1 t).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdiff t).differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_phiFunc_two hr0 hr1 t).deriv]
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
  have hasin : 0 ≤ Real.arcsin (1 / 2 * r * Real.cos t) :=
    Real.arcsin_nonneg.mpr (by positivity)
  positivity

/-- `phiFunc 4 r` is monotonically increasing on $[0, \pi/2]$ for every $r \in [0, 1)$. -/
theorem monotoneOn_phiFunc_four {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MonotoneOn (phiFunc 4 r) (Icc 0 (π / 2)) := by
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ (phiFunc 4 r) t :=
    fun t ↦ (hasDerivAt_phiFunc_four hr0 hr1 t).differentiableAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
    (fun t _ ↦ (hdiff t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdiff t).differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [(hasDerivAt_phiFunc_four hr0 hr1 t).deriv]
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hpoly_r : 0 ≤ 2 - r ^ 2 - r ^ 4 := by nlinarith
  have hcos : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hsin : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_mem_Icc ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
  have hsin2 : 0 ≤ Real.sin (2 * t) := by
    rw [Real.sin_two_mul]; positivity
  have hbracket : 0 ≤ 9 + 31 * r ^ 2 + 10 * r ^ 2 * Real.cos (2 * t) := by
    have hneg1 : -1 ≤ Real.cos (2 * t) := Real.neg_one_le_cos (2 * t)
    nlinarith
  have hasin : 0 ≤ Real.arcsin (2 / 3 * r * Real.cos t) :=
    Real.arcsin_nonneg.mpr (by positivity)
  positivity

/-- Global upper bound on `phiFunc 2 r` for every $r \in [0, 1)$ and $t \in \mathbb{R}$. -/
theorem phiFunc_two_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    phiFunc 2 r t ≤ 16 * (1 + r ^ 2) / (1 - r ^ 2) := by
  calc phiFunc 2 r t ≤ phiFunc 2 r (π / 2) :=
        phiFunc_le_of_monotoneOn (monotoneOn_phiFunc_two hr0 hr1) t
    _ = 16 * (1 + r ^ 2) / (1 - r ^ 2) := phiFunc_pi_div_two_two hr0 hr1

/-- Global upper bound on `phiFunc 4 r` for every $r \in [0, 1)$ and $t \in \mathbb{R}$. -/
theorem phiFunc_four_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    phiFunc 4 r t ≤ 4 * (6 + 20 * r ^ 2 + 6 * r ^ 4) / (1 - r ^ 2) := by
  calc phiFunc 4 r t ≤ phiFunc 4 r (π / 2) :=
        phiFunc_le_of_monotoneOn (monotoneOn_phiFunc_four hr0 hr1) t
    _ = 4 * (6 + 20 * r ^ 2 + 6 * r ^ 4) / (1 - r ^ 2) := phiFunc_pi_div_two_four hr0 hr1

end PhiFunc

/-! ### 5. Bridge to the Kernel Derivative $L^1(\mathbb{T})$ Norm and Sharp Bounds -/

section SharpBounds

private lemma realDeriv_eq_alphaKernelDerivExpr_ae (α : ℝ) {z : ℂ} (hz : z ∈ openUnitDisk)
    (τ : ℝ) :
    (fun ζ ↦ (((2 * planarWirtingerDerivBar
      (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) =ᵐ[unitCircleMeasure]
      fun ζ ↦ (((alphaKernelDerivExpr α z ζ * unitCircleParam (-τ)).re : ℝ) : ℂ) := by
  filter_upwards [ae_mem_unitCircleSet] with ζ hζ
  rw [two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz hζ,
    ← alphaKernelDerivExpr_def]

/-- Exact $L^1(\mathbb{T})$ norm of the directional kernel derivative in terms of `phiFunc`:
$$\|\Re(2\partial_{\bar z}(K_\alpha(z\bar\zeta)) e^{-i\tau})\|_{L^1(\mathbb{T})}
  = \frac{c_\alpha}{2\pi}\,\Phi(\alpha, |z|, \tau - \arg z).$$ -/
theorem circleLpNorm_one_realDeriv_alphaPoissonKernel {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) (τ : ℝ) :
    circleLpNorm 1 (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) =
      alphaPoissonNormConst α / (2 * π) * phiFunc α ‖z‖ (τ - z.arg) := by
  have hint : Integrable (fun ζ ↦
      (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
        unitCircleParam (-τ)).re : ℝ) : ℂ)) unitCircleMeasure :=
    integrable_realDeriv_alphaPoissonKernel α hz (unitCircleParam (-τ))
  rw [circleLpNorm_one_eq_intervalIntegral hint]
  have heq_int : ∫ t in (0 : ℝ)..(2 * π),
      ‖(((2 * planarWirtingerDerivBar
        (fun w ↦ (alphaPoissonKernel α (w * star (unitCircleParam t)) : ℂ)) z *
          unitCircleParam (-τ)).re : ℝ) : ℂ)‖ =
      ∫ t in (0 : ℝ)..(2 * π),
        |(alphaKernelDerivExpr α z (unitCircleParam t) * unitCircleParam (-τ)).re| ^ (1 : ℝ) := by
    congr 1; ext t
    rw [two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz
        (unitCircleParam_mem_unitCircleSet t),
      ← alphaKernelDerivExpr_def, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one]
  rw [heq_int, integral_abs_re_alphaKernelDerivExpr_rpow_eq (q := 1) hα hz τ]
  have h1 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
  have h2 : (1 : ℝ) * (1 + α / 2) - 1 = α / 2 := by ring
  rw [Real.rpow_one, h1, Real.rpow_one]
  simp_rw [Real.rpow_one, h2, abs_sub_comm (α * ‖z‖ * Real.cos (τ - z.arg))]
  set g : ℝ → ℝ := fun b ↦
    |(2 + α) * Real.cos (b + (τ - z.arg)) - α * ‖z‖ * Real.cos (τ - z.arg)| *
      (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (α / 2)
  have hg_per : Function.Periodic g (2 * π) := fun b ↦ by
    simp only [g]
    rw [show b + 2 * π + (τ - z.arg) = (b + (τ - z.arg)) + 2 * π by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  have hper_eq : ∫ b in (0 : ℝ)..(2 * π), g b = ∫ b in (-π)..π, g b := by
    have h := hg_per.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at h
    exact h.symm
  rw [hper_eq, phiFunc_def]
  have hdiv : ∫ b in (-π)..π, g b / (1 - ‖z‖ ^ 2) =
      (∫ b in (-π)..π, g b) / (1 - ‖z‖ ^ 2) :=
    intervalIntegral.integral_div (1 - ‖z‖ ^ 2) g
  have hrew : (fun b ↦ |(2 + α) * Real.cos (b + (τ - z.arg)) - α * ‖z‖ * Real.cos (τ - z.arg)| *
      ((1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (α / 2) / (1 - ‖z‖ ^ 2))) =
      fun b ↦ g b / (1 - ‖z‖ ^ 2) := by
    ext b; simp only [g]; ring
  rw [hrew, hdiv]
  ring

private lemma measurable_re_alphaKernelDerivExpr (α : ℝ) (z : ℂ) (τ : ℝ) :
    Measurable (fun ζ : ℂ ↦ (alphaKernelDerivExpr α z ζ * unitCircleParam (-τ)).re) := by
  have h1 : Measurable (fun ζ : ℂ ↦ alphaKernelDerivExpr α z ζ) := by
    simp_rw [alphaKernelDerivExpr_def]
    fun_prop
  exact Complex.measurable_re.comp (h1.mul measurable_const)

private lemma exists_extremal_alphaPoissonIntegral {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) {M : ℝ} (hM : 0 ≤ M)
    (hupper : ∀ t : ℝ, alphaPoissonNormConst α / (2 * π) * phiFunc α ‖z‖ t ≤ M)
    (hattain : alphaPoissonNormConst α / (2 * π) * phiFunc α ‖z‖ (π / 2) = M) :
    ∃ f : ℂ → ℂ, MemLp f ⊤ unitCircleMeasure ∧ circleLpNorm ⊤ f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ = M := by
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  set τ : ℝ := z.arg + π / 2
  set h : ℂ → ℝ := fun ζ ↦ (alphaKernelDerivExpr α z ζ * unitCircleParam (-τ)).re
  set f : ℂ → ℂ := fun ζ ↦ if 0 ≤ h ζ then (1 : ℂ) else (-1 : ℂ)
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const (measurable_re_alphaKernelDerivExpr α z τ))
      measurable_const measurable_const
  have hf_norm : ∀ ζ : ℂ, ‖f ζ‖ = 1 := fun ζ ↦ by
    simp only [f]
    split_ifs <;> simp
  have hf_mem : MemLp f ⊤ unitCircleMeasure :=
    MemLp.of_bound hf_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ζ ↦ (hf_norm ζ).le)
  have hf_lp : circleLpNorm ⊤ f = 1 := by
    apply le_antisymm
    · exact circleLpNorm_top_le_of_ae zero_le_one hf_mem.aestronglyMeasurable
        (Eventually.of_forall fun ζ ↦ (hf_norm ζ).le)
    · obtain ⟨ζ, hζ⟩ := (ae_norm_le_circleLpNorm_top hf_mem).exists
      rwa [hf_norm ζ] at hζ
  have hle : ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ ≤ M := by
    have hbound := norm_fderiv_alphaPoissonIntegral_le (α := α) (p := ⊤) (q := 1) hf_mem hz hM
      fun σ ↦ by
        rw [circleLpNorm_one_realDeriv_alphaPoissonKernel hα hz σ]
        exact hupper (σ - z.arg)
    rwa [hf_lp, mul_one] at hbound
  have hge : M ≤ ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ := by
    have hf_int : Integrable f unitCircleMeasure := hf_mem.integrable le_top
    have hdir_le : ‖fderiv ℝ (alphaPoissonIntegral α f) z (unitCircleParam τ)‖ ≤
        ‖fderiv ℝ (alphaPoissonIntegral α f) z‖ := by
      have := (fderiv ℝ (alphaPoissonIntegral α f) z).le_opNorm (unitCircleParam τ)
      rwa [norm_unitCircleParam, mul_one] at this
    refine le_trans ?_ hdir_le
    rw [fderiv_alphaPoissonIntegral_apply α hf_int hz (unitCircleParam τ), star_unitCircleParam]
    have hae : (fun ζ ↦ (((2 * planarWirtingerDerivBar
        (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
          unitCircleParam (-τ)).re : ℝ) : ℂ) * f ζ) =ᵐ[unitCircleMeasure]
        fun ζ ↦ ((|h ζ| : ℝ) : ℂ) := by
      filter_upwards [realDeriv_eq_alphaKernelDerivExpr_ae α hz τ] with ζ hζ
      rw [hζ]
      simp only [f, h]
      split_ifs with hnonneg
      · rw [mul_one, abs_of_nonneg hnonneg]
      · rw [abs_of_neg (not_le.mp hnonneg)]
        push_cast; ring
    rw [integral_congr_ae hae, integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun ζ ↦ abs_nonneg _)]
    have hnorm_eq : ∫ ζ, |h ζ| ∂unitCircleMeasure =
        circleLpNorm 1 (fun ζ ↦
          (((2 * planarWirtingerDerivBar (fun w ↦ (alphaPoissonKernel α (w * star ζ) : ℂ)) z *
            unitCircleParam (-τ)).re : ℝ) : ℂ)) := by
      have hint_k := integrable_realDeriv_alphaPoissonKernel α hz (unitCircleParam (-τ))
      rw [circleLpNorm_one_eq_intervalIntegral hint_k, integral_unitCircleMeasure_eq, smul_eq_mul]
      congr 1; congr 1; ext t
      rw [two_mul_planarWirtingerDerivBar_alphaPoissonKernel_mul_star α hz
          (unitCircleParam_mem_unitCircleSet t),
        ← alphaKernelDerivExpr_def, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, circleLpNorm_one_realDeriv_alphaPoissonKernel hα hz τ,
      show τ - z.arg = π / 2 by simp only [τ]; ring, hattain]
  exact ⟨f, hf_mem, hf_lp, le_antisymm hle hge⟩

/-- Sharp pointwise gradient estimate for $2$-harmonic Poisson integrals of $L^\infty(\mathbb{T})$
boundary functions: for every $z \in \mathbb{D}$,
$$\|D P_2[f^\ast](z)\| \le \frac{4(1 + |z|^2)}{\pi(1 - |z|^2)}\,\|f^\ast\|_\infty.$$ -/
theorem theorem_sec3_two {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral 2 f) z‖ ≤
      4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) * circleLpNorm ⊤ f := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hM : 0 ≤ 4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) := by positivity
  refine norm_fderiv_alphaPoissonIntegral_le (α := 2) (p := ⊤) (q := 1) hf hz hM fun τ ↦ ?_
  rw [circleLpNorm_one_realDeriv_alphaPoissonKernel (by norm_num) hz τ, alphaPoissonNormConst_two]
  have hphi := phiFunc_two_le hr0 hr1 (τ - z.arg)
  calc (1 / 2 : ℝ) / (2 * π) * phiFunc 2 ‖z‖ (τ - z.arg)
      ≤ (1 / 2 : ℝ) / (2 * π) * (16 * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
    _ = 4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) := by
        field_simp [Real.pi_ne_zero, h1.ne']; ring

/-- Sharpness of the $2$-harmonic $L^\infty(\mathbb{T})$ gradient bound at every
$z \in \mathbb{D}$: there exists $f \in L^\infty(\mathbb{T})$ with $\|f\|_\infty = 1$ achieving
equality. -/
theorem theorem_sec3_two_sharp {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ, MemLp f ⊤ unitCircleMeasure ∧ circleLpNorm ⊤ f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral 2 f) z‖ = 4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hM : 0 ≤ 4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) := by positivity
  refine exists_extremal_alphaPoissonIntegral (α := 2) (by norm_num) hz hM (fun t ↦ ?_) ?_
  · rw [alphaPoissonNormConst_two]
    calc (1 / 2 : ℝ) / (2 * π) * phiFunc 2 ‖z‖ t
        ≤ (1 / 2 : ℝ) / (2 * π) * (16 * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (phiFunc_two_le hr0 hr1 t) (by positivity)
      _ = 4 * (1 + ‖z‖ ^ 2) / (π * (1 - ‖z‖ ^ 2)) := by
          field_simp [Real.pi_ne_zero, h1.ne']; ring
  · rw [alphaPoissonNormConst_two, phiFunc_pi_div_two_two hr0 hr1]
    field_simp [Real.pi_ne_zero, h1.ne']; ring

/-- Sharp pointwise gradient estimate for $4$-harmonic Poisson integrals of $L^\infty(\mathbb{T})$
boundary functions: for every $z \in \mathbb{D}$,
$$\|D P_4[f^\ast](z)\| \le \frac{6 + 20|z|^2 + 6|z|^4}{3\pi(1 - |z|^2)}\,\|f^\ast\|_\infty.$$ -/
theorem theorem_sec3_four {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    ‖fderiv ℝ (alphaPoissonIntegral 4 f) z‖ ≤
      (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) * circleLpNorm ⊤ f := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hM : 0 ≤ (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) := by positivity
  refine norm_fderiv_alphaPoissonIntegral_le (α := 4) (p := ⊤) (q := 1) hf hz hM fun τ ↦ ?_
  rw [circleLpNorm_one_realDeriv_alphaPoissonKernel (by norm_num) hz τ,
    alphaPoissonNormConst_four]
  have hphi := phiFunc_four_le hr0 hr1 (τ - z.arg)
  calc (1 / 6 : ℝ) / (2 * π) * phiFunc 4 ‖z‖ (τ - z.arg)
      ≤ (1 / 6 : ℝ) / (2 * π) * (4 * (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (1 - ‖z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hphi (by positivity)
    _ = (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) := by
        field_simp [Real.pi_ne_zero, h1.ne']; ring

/-- Sharpness of the $4$-harmonic $L^\infty(\mathbb{T})$ gradient bound at every
$z \in \mathbb{D}$: there exists $f \in L^\infty(\mathbb{T})$ with $\|f\|_\infty = 1$ achieving
equality. -/
theorem theorem_sec3_four_sharp {z : ℂ} (hz : z ∈ openUnitDisk) :
    ∃ f : ℂ → ℂ, MemLp f ⊤ unitCircleMeasure ∧ circleLpNorm ⊤ f = 1 ∧
      ‖fderiv ℝ (alphaPoissonIntegral 4 f) z‖ =
        (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hM : 0 ≤ (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) := by positivity
  refine exists_extremal_alphaPoissonIntegral (α := 4) (by norm_num) hz hM (fun t ↦ ?_) ?_
  · rw [alphaPoissonNormConst_four]
    calc (1 / 6 : ℝ) / (2 * π) * phiFunc 4 ‖z‖ t
        ≤ (1 / 6 : ℝ) / (2 * π) * (4 * (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (1 - ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (phiFunc_four_le hr0 hr1 t) (by positivity)
      _ = (6 + 20 * ‖z‖ ^ 2 + 6 * ‖z‖ ^ 4) / (3 * π * (1 - ‖z‖ ^ 2)) := by
          field_simp [Real.pi_ne_zero, h1.ne']; ring
  · rw [alphaPoissonNormConst_four, phiFunc_pi_div_two_four hr0 hr1]
    field_simp [Real.pi_ne_zero, h1.ne']; ring

/-- Confirmation of `SharpGradConjecture` at $\alpha = 2$. -/
theorem sharpGradConjecture_two : SharpGradConjecture 2 := by
  intro f hf z hz hzne
  rw [sharpGradConjectureBound_two (norm_ne_zero_iff.mpr hzne)]
  exact theorem_sec3_two hf hz

/-- Confirmation of `SharpGradConjecture` at $\alpha = 4$. -/
theorem sharpGradConjecture_four : SharpGradConjecture 4 := by
  intro f hf z hz hzne
  rw [sharpGradConjectureBound_four (norm_ne_zero_iff.mpr hzne)]
  exact theorem_sec3_four hf hz

end SharpBounds

end Papers.arxiv_2402_16062
