module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan R. Potts, "Aggregation-diffusion
   in heterogeneous environments", arXiv:2409.10147 (v1), https://arxiv.org/abs/2409.10147v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10147.SingleClump
public import Papers.arxiv_2409_10147.EnergyDissipation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Homogeneous-Landscape Energy Minimizer and Dispersion Relation

Formalizes the homogeneous-landscape linear stability dispersion relation, general symmetric
homogeneous steady-state profile, mass normalization, boundary continuity, non-existence of
continuous positive profiles with support radius exceeding $r_0$, exact energy evaluation,
Proposition 3 (strict local energy minimality of `homogMinimizerProfile` at $r = r_0$), and
the large-$\gamma$ saturation limit from Section 4 and Appendix B of Jonathan R. Potts,
"Aggregation-diffusion in heterogeneous environments" (`arXiv:2409.10147v1`), under standard
Lean axioms.

## Main declarations

- `homogDispersionEigenvalue` and `homogDispersionEigenvalue_pos_iff`: linear stability
  eigenvalue $\lambda(\kappa) = \kappa^2[(\gamma - 1) - \kappa^2(\gamma\sigma^2/2)] p/2$ and
  its positivity characterization.
- `homogGeneralProfile`, `homogGeneralAlpha0`, `totalMass_homogGeneralProfile_eq_p_iff`, and
  `continuous_homogGeneralProfile_iff`: general homogeneous steady state (`eq:ustarx_hom`),
  mass normalization (`eq:alpha0_hom`), and continuity criterion at $\pm r$.
- `homogContinuousQ`, `homogContinuousQ_unique`, and
  `no_continuous_positive_homogGeneralProfile_of_gt`: unique continuous amplitude for $r < r_0$
  and non-existence of continuous positive steady states for $r > r_0$.
- `homogGeneralEnergy`, `fourthOrderEnergy_homogMinimizerProfile_eq`,
  `fourthOrderEnergy_homogGeneralProfile_eq`, `homogContinuousQ_gt_of_lt`, and
  `homog_minimizer_strict_min`: exact fourth-order energy formulas and Proposition 3
  (`prop:hom`).
- `fourthOrder_large_gamma_potential_tendsto`: large-$\gamma$ saturation limit of the
  fourth-order chemical potential from Section 4.

## Source correspondence

- `adh_potts.tex`, Section 4 (`sec:scl`, line 423): large-$\gamma$
  saturation limit of Equation (`eq:adfo_ss`).
- Appendix B (`sec:AppB`, lines 614–667): dispersion eigenvalue (line 616), Equations
  (`eq:ustarx_hom`), (`eq:alpha0_hom`), (`eq:ustarx_homr0_app`), (`eq:energy_exp`), and
  Proposition 3 (`prop:hom`).
-/

namespace Papers.arxiv_2409_10147

open MeasureTheory Set

public section

/-! ### Linear Stability Dispersion Relation (Appendix B, line 616) -/

/-- Linear stability growth rate
$\lambda(\kappa) = \kappa^2[(\gamma - 1) - \kappa^2(\gamma\sigma^2/2)] p/2$
for wavenumber $\kappa$ around the homogeneous steady state (Appendix B, line 616). -/
noncomputable def homogDispersionEigenvalue (p γ sigma kappa : ℝ) : ℝ :=
  kappa ^ 2 * ((γ - 1) - kappa ^ 2 * (γ * sigma ^ 2 / 2)) * (p / 2)

theorem homogDispersionEigenvalue_def (p γ sigma kappa : ℝ) :
    homogDispersionEigenvalue p γ sigma kappa =
      kappa ^ 2 * ((γ - 1) - kappa ^ 2 * (γ * sigma ^ 2 / 2)) * (p / 2) := by
  unfold homogDispersionEigenvalue
  rfl

/-- Positivity of the linear stability eigenvalue for $p > 0$, $\gamma > 1$, $\sigma > 0$, and
$\kappa \neq 0$: $\lambda(\kappa) > 0 \iff \kappa^2 < \frac{2(\gamma - 1)}{\gamma\sigma^2}$. -/
theorem homogDispersionEigenvalue_pos_iff {p γ sigma kappa : ℝ}
    (hp : 0 < p) (hγ : 1 < γ) (hsigma : 0 < sigma) (hkappa : kappa ≠ 0) :
    0 < homogDispersionEigenvalue p γ sigma kappa ↔
      kappa ^ 2 < 2 * (γ - 1) / (γ * sigma ^ 2) := by
  rw [homogDispersionEigenvalue_def]
  have hk2 : 0 < kappa ^ 2 := sq_pos_of_ne_zero hkappa
  have hp2 : 0 < p / 2 := half_pos hp
  have hγpos : 0 < γ := by linarith
  have hgs : 0 < γ * sigma ^ 2 := by positivity
  constructor
  · intro hpos
    have h1 : 0 < kappa ^ 2 * ((γ - 1) - kappa ^ 2 * (γ * sigma ^ 2 / 2)) :=
      pos_of_mul_pos_left hpos hp2.le
    have h2 : 0 < (γ - 1) - kappa ^ 2 * (γ * sigma ^ 2 / 2) :=
      pos_of_mul_pos_right h1 hk2.le
    rw [lt_div_iff₀ hgs]
    linarith
  · intro hlt
    rw [lt_div_iff₀ hgs] at hlt
    have h2 : 0 < (γ - 1) - kappa ^ 2 * (γ * sigma ^ 2 / 2) := by linarith
    exact mul_pos (mul_pos hk2 h2) hp2

/-! ### General Homogeneous Steady State (`eq:ustarx_hom`, `eq:alpha0_hom`) -/

/-- General symmetric homogeneous-landscape steady-state profile
$u_\ast(x) = (\alpha_0 + Q\cos(x\pi/r_0)) \mathbf{1}_{|x| < r}$ from Equation
(`eq:ustarx_hom`). -/
noncomputable def homogGeneralProfile (α₀ Q r₀ r x : ℝ) : ℝ :=
  if |x| < r then α₀ + Q * Real.cos (x * Real.pi / r₀) else 0

theorem homogGeneralProfile_def (α₀ Q r₀ r x : ℝ) :
    homogGeneralProfile α₀ Q r₀ r x =
      if |x| < r then α₀ + Q * Real.cos (x * Real.pi / r₀) else 0 := by
  unfold homogGeneralProfile
  rfl

private lemma homogGeneralProfile_of_lt {α₀ Q r₀ r x : ℝ} (hx : |x| < r) :
    homogGeneralProfile α₀ Q r₀ r x = α₀ + Q * Real.cos (x * Real.pi / r₀) := by
  rw [homogGeneralProfile_def, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]

private lemma homogGeneralProfile_of_ge {α₀ Q r₀ r x : ℝ} (hx : r ≤ |x|) :
    homogGeneralProfile α₀ Q r₀ r x = 0 := by
  rw [homogGeneralProfile_def, ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hx h).elim)]

/-- Mass normalization formula
$\alpha_0 = \frac{p}{2r} - \frac{Q r_0}{\pi r}\sin\left(\frac{r\pi}{r_0}\right)$
from Equation (`eq:alpha0_hom`). -/
noncomputable def homogGeneralAlpha0 (p Q r₀ r : ℝ) : ℝ :=
  p / (2 * r) - (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)

theorem homogGeneralAlpha0_def (p Q r₀ r : ℝ) :
    homogGeneralAlpha0 p Q r₀ r =
      p / (2 * r) - (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀) := by
  unfold homogGeneralAlpha0
  rfl

private lemma integral_cos_mul_symm {ω : ℝ} (hω : ω ≠ 0) (a : ℝ) :
    ∫ x in (-a)..a, Real.cos (ω * x) = 2 * Real.sin (ω * a) / ω := by
  have hd : ∀ x ∈ uIcc (-a) a,
      HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y ↦ ω * y) ω x := by simpa using (hasDerivAt_id x).const_mul ω
    have hsin : HasDerivAt (fun y ↦ Real.sin (ω * y) / ω) (Real.cos (ω * x) * ω / ω) x := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin (ω * x)).comp x hlin).div_const ω
    convert hsin using 1; field_simp [hω]
  have hint : IntervalIntegrable (fun x ↦ Real.cos (ω * x)) volume (-a) a :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_neg, Real.sin_neg]; ring

private lemma totalMass_eq_intervalIntegral_symm {u : ℝ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hsupp : ∀ x, r < |x| → u x = 0) :
    totalMass u = ∫ x in (-r)..r, u x := by
  have hind : u = (Icc (-r) r).indicator u := by
    ext x; rw [Set.indicator_apply]
    by_cases hx : x ∈ Icc (-r) r
    · simp [hx]
    · have hgt : r < |x| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with hlt | hgt
        · rw [abs_of_neg (by linarith)]; linarith
        · exact lt_of_lt_of_le hgt (le_abs_self x)
      simp [hx, hsupp x hgt]
  rw [totalMass_def]; conv_lhs => rw [hind]
  rw [integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith)]

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma continuous_if_abs_le {v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hv : Continuous v) (hva : v a = 0) (hvna : v (-a) = 0) :
    Continuous (fun x ↦ if |x| ≤ a then v x else 0) := by
  have heq : (fun x ↦ if |x| ≤ a then v x else 0) =
      fun x ↦ if x ∈ Icc (-a) a then v x else 0 := by ext x; simp [abs_le]
  rw [heq]; refine Continuous.if (fun x hx ↦ ?_) hv continuous_zero
  change x ∈ frontier (Icc (-a) a) at hx
  rw [frontier_Icc (by linarith : -a ≤ a)] at hx
  rcases hx with rfl | rfl
  · exact hvna
  · exact hva

/-- Mass normalization equivalence (`eq:alpha0_hom`): for $r_0 > 0$ and $r > 0$,
$\int_{-\infty}^\infty u_\ast(x)\,\mathrm{d}x = p$ if and only if
$\alpha_0 = \mathrm{homogGeneralAlpha0}(p, Q, r_0, r)$. -/
theorem totalMass_homogGeneralProfile_eq_p_iff {r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (p α₀ Q : ℝ) :
    totalMass (homogGeneralProfile α₀ Q r₀ r) = p ↔
      α₀ = homogGeneralAlpha0 p Q r₀ r := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2r : 2 * r ≠ 0 := by positivity
  rw [totalMass_eq_intervalIntegral_symm hr.le]
  · have hcongr : ∀ x ∈ Ioo (-r) r,
        homogGeneralProfile α₀ Q r₀ r x = α₀ + Q * Real.cos ((Real.pi / r₀) * x) := by
      intro x hx; rw [homogGeneralProfile_of_lt (abs_lt.mpr hx)]
      have harg : x * Real.pi / r₀ = (Real.pi / r₀) * x := by ring
      rw [harg]
    rw [intervalIntegral_congr_Ioo (by linarith) hcongr]
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ Q * Real.cos ((Real.pi / r₀) * x))
        volume (-r) r := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_mul_symm (div_ne_zero hpi hr₀.ne') r]
    have hmass :
        (r - -r) • α₀ + Q * (2 * Real.sin ((Real.pi / r₀) * r) / (Real.pi / r₀)) =
        2 * r * (α₀ + (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀)) := by
      simp only [smul_eq_mul]
      have harg : (Real.pi / r₀) * r = r * Real.pi / r₀ := by ring
      rw [harg]; field_simp [hpi, hr₀.ne', hr.ne']; ring
    rw [hmass, homogGeneralAlpha0_def]
    constructor
    · intro h
      have hdiv : α₀ + (Q * r₀ / (Real.pi * r)) * Real.sin (r * Real.pi / r₀) = p / (2 * r) := by
        field_simp [h2r] at h ⊢; linarith
      linarith
    · intro h; rw [h]; field_simp [h2r]; ring
  · intro x hx; exact homogGeneralProfile_of_ge hx.le

/-- Global continuity criterion for `homogGeneralProfile`: for $r > 0$, $u_\ast$ is continuous on
$\mathbb{R}$ if and only if $\alpha_0 + Q \cos(r\pi/r_0) = 0$. -/
theorem continuous_homogGeneralProfile_iff {r : ℝ} (hr : 0 < r) (α₀ Q r₀ : ℝ) :
    Continuous (homogGeneralProfile α₀ Q r₀ r) ↔
      α₀ + Q * Real.cos (r * Real.pi / r₀) = 0 := by
  let v : ℝ → ℝ := fun x ↦ α₀ + Q * Real.cos (x * Real.pi / r₀)
  have hv_cont : Continuous v := by fun_prop
  constructor
  · intro hcont
    have hr_val : homogGeneralProfile α₀ Q r₀ r r = 0 :=
      homogGeneralProfile_of_ge (abs_of_pos hr).ge
    have hne : Filter.NeBot (nhdsWithin r (Ioo (-r) r)) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (closure_Ioo (by linarith : (-r : ℝ) ≠ r) ▸ right_mem_Icc.mpr (by linarith : -r ≤ r))
    have hlim1 : Filter.Tendsto (homogGeneralProfile α₀ Q r₀ r)
        (nhdsWithin r (Ioo (-r) r)) (nhds 0) := by
      rw [← hr_val]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim2 : Filter.Tendsto (homogGeneralProfile α₀ Q r₀ r)
        (nhdsWithin r (Ioo (-r) r)) (nhds (v r)) := by
      refine (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (homogGeneralProfile_of_lt (abs_lt.mpr hx)).symm
    exact tendsto_nhds_unique hlim2 hlim1
  · intro hvr
    have hvnr : v (-r) = 0 := by
      have hev : v (-r) = v r := by
        simp [v, neg_div]
      rw [hev]
      exact hvr
    have heq : homogGeneralProfile α₀ Q r₀ r = fun x ↦ if |x| ≤ r then v x else 0 := by
      ext x
      by_cases hxr : |x| ≤ r
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxr).elim)]
        rcases lt_or_eq_of_le hxr with hlt | heq_abs
        · exact homogGeneralProfile_of_lt hlt
        · rw [homogGeneralProfile_of_ge heq_abs.ge]
          rcases abs_eq hr.le |>.mp heq_abs with rfl | rfl
          · exact hvr.symm
          · exact hvnr.symm
      · rw [homogGeneralProfile_of_ge (not_le.mp hxr).le,
          ite_eq_right_iff.mpr (fun h ↦ (hxr h).elim)]
    rw [heq]
    exact continuous_if_abs_le hr.le hv_cont hvr hvnr

/-- Continuous-profile cosine amplitude $Q$ from Appendix B (line 652, with
$\varepsilon = r_0 - r$):
$Q = p \left[\frac{2r_0}{\pi}\sin\left(\frac{(r_0 - r)\pi}{r_0}\right) -
2r\cos\left(\frac{r\pi}{r_0}\right)\right]^{-1}$. -/
noncomputable def homogContinuousQ (p r₀ r : ℝ) : ℝ :=
  p / ((2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
    2 * r * Real.cos (r * Real.pi / r₀))

theorem homogContinuousQ_def (p r₀ r : ℝ) :
    homogContinuousQ p r₀ r =
      p / ((2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
        2 * r * Real.cos (r * Real.pi / r₀)) := by
  unfold homogContinuousQ; rfl

/-- Uniqueness of $(Q, \alpha_0)$ for a continuous homogeneous steady state of mass $p$ when
$0 < r < r_0$ and the denominator is nonzero (Appendix B, line 652). -/
theorem homogContinuousQ_unique {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀)
    (hdenom : (2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
      2 * r * Real.cos (r * Real.pi / r₀) ≠ 0)
    {p α₀ Q : ℝ}
    (h : totalMass (homogGeneralProfile α₀ Q r₀ r) = p ∧
      Continuous (homogGeneralProfile α₀ Q r₀ r)) :
    Q = homogContinuousQ p r₀ r ∧ α₀ = -Q * Real.cos (r * Real.pi / r₀) := by
  have hr₀ : 0 < r₀ := lt_trans hr hrr₀
  have hα₀_mass : α₀ = homogGeneralAlpha0 p Q r₀ r :=
    (totalMass_homogGeneralProfile_eq_p_iff hr₀ hr p α₀ Q).mp h.1
  have hα₀_cont : α₀ + Q * Real.cos (r * Real.pi / r₀) = 0 :=
    (continuous_homogGeneralProfile_iff hr α₀ Q r₀).mp h.2
  have hα₀_eq : α₀ = -Q * Real.cos (r * Real.pi / r₀) := by linarith
  have hsin_eq : Real.sin (r * Real.pi / r₀) = Real.sin ((r₀ - r) * Real.pi / r₀) := by
    have harg : (r₀ - r) * Real.pi / r₀ = Real.pi - r * Real.pi / r₀ := by
      field_simp [hr₀.ne']
    rw [harg, Real.sin_pi_sub]
  rw [homogGeneralAlpha0_def, hsin_eq] at hα₀_mass
  have hlin : Q * ((2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
      2 * r * Real.cos (r * Real.pi / r₀)) = p := by
    have hmul : 2 * r * (-Q * Real.cos (r * Real.pi / r₀)) =
        2 * r * (p / (2 * r) - (Q * r₀ / (Real.pi * r)) * Real.sin ((r₀ - r) * Real.pi / r₀)) := by
      rw [← hα₀_eq, hα₀_mass]
    have h2r : 2 * r ≠ 0 := by positivity
    field_simp [h2r, Real.pi_ne_zero] at hmul
    have harg2 : Real.pi * (r₀ - r) / r₀ = (r₀ - r) * Real.pi / r₀ := by ring
    rw [harg2] at hmul
    apply mul_right_cancel₀ Real.pi_ne_zero
    field_simp [Real.pi_ne_zero]
    have harg3 : Real.pi * r / r₀ = r * Real.pi / r₀ := by ring
    rw [harg2, harg3]
    linarith
  exact ⟨by rw [homogContinuousQ_def]; exact eq_div_of_mul_eq hdenom hlin, hα₀_eq⟩

/-- Non-existence of continuous positive homogeneous steady states for $r > r_0$ (Appendix B,
line 641). -/
theorem no_continuous_positive_homogGeneralProfile_of_gt {p r₀ r : ℝ}
    (_hp : 0 < p) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) :
    ¬∃ α₀ Q : ℝ,
      Continuous (homogGeneralProfile α₀ Q r₀ r) ∧
      totalMass (homogGeneralProfile α₀ Q r₀ r) = p ∧
      ∀ x ∈ Set.Ioo (-r) r, 0 < homogGeneralProfile α₀ Q r₀ r x := by
  rintro ⟨α₀, Q, hcont, _, hpos⟩
  have hr : 0 < r := lt_trans hr₀ hr₀r
  have hα₀_cont : α₀ + Q * Real.cos (r * Real.pi / r₀) = 0 :=
    (continuous_homogGeneralProfile_iff hr α₀ Q r₀).mp hcont
  have hα₀ : α₀ = -Q * Real.cos (r * Real.pi / r₀) := by linarith
  have hu0 : 0 < homogGeneralProfile α₀ Q r₀ r 0 := hpos 0 ⟨by linarith, hr⟩
  rw [homogGeneralProfile_of_lt (by simpa using hr)] at hu0
  have hu0' : 0 < Q * (1 - Real.cos (r * Real.pi / r₀)) := by
    have heq : α₀ + Q * Real.cos (0 * Real.pi / r₀) =
        Q * (1 - Real.cos (r * Real.pi / r₀)) := by
      rw [hα₀]; simp only [zero_mul, zero_div, Real.cos_zero]; ring
    rwa [heq] at hu0
  have hQ_pos : 0 < Q := by
    by_contra hQ_nonpos; push Not at hQ_nonpos
    have h1cos : 0 ≤ 1 - Real.cos (r * Real.pi / r₀) := sub_nonneg.mpr (Real.cos_le_one _)
    linarith [mul_nonpos_of_nonpos_of_nonneg hQ_nonpos h1cos]
  have hur₀ : 0 < homogGeneralProfile α₀ Q r₀ r r₀ := hpos r₀ ⟨by linarith, hr₀r⟩
  rw [homogGeneralProfile_of_lt (by rw [abs_of_pos hr₀]; exact hr₀r)] at hur₀
  have harg : r₀ * Real.pi / r₀ = Real.pi := mul_div_cancel_left₀ Real.pi hr₀.ne'
  have hur₀' : 0 < -Q * (1 + Real.cos (r * Real.pi / r₀)) := by
    have heq : α₀ + Q * Real.cos (r₀ * Real.pi / r₀) =
        -Q * (1 + Real.cos (r * Real.pi / r₀)) := by
      rw [hα₀, harg, Real.cos_pi]; ring
    rwa [heq] at hur₀
  have h1cos' : 0 ≤ 1 + Real.cos (r * Real.pi / r₀) := by
    linarith [Real.neg_one_le_cos (r * Real.pi / r₀)]
  nlinarith

/-! ### Exact Energy Evaluation & Proposition 3 (`prop:hom`) -/

/-- Exact fourth-order energy functional evaluated on `homogGeneralProfile` with mass $p$ on
$(-r, r)$ from Appendix B (line 643, with $\varepsilon = r_0 - r$):
$E[u_\ast]_{r = r_0 - \varepsilon} = (\gamma - 1)\left[\frac{Q r_0 p}{\pi r}
\sin\left(\frac{(r_0 - r)\pi}{r_0}\right) - \frac{p^2}{2r}\right]$. -/
noncomputable def homogGeneralEnergy (p γ Q r₀ r : ℝ) : ℝ :=
  (γ - 1) * ((Q * r₀ * p / (Real.pi * r)) * Real.sin ((r₀ - r) * Real.pi / r₀) - p ^ 2 / (2 * r))

theorem homogGeneralEnergy_def (p γ Q r₀ r : ℝ) :
    homogGeneralEnergy p γ Q r₀ r =
      (γ - 1) * ((Q * r₀ * p / (Real.pi * r)) * Real.sin ((r₀ - r) * Real.pi / r₀) -
        p ^ 2 / (2 * r)) := by
  unfold homogGeneralEnergy; rfl

private lemma iteratedDeriv_two_affine_cos (α₀ Q ω x : ℝ) :
    iteratedDeriv 2 (fun y ↦ α₀ + Q * Real.cos (ω * y)) x =
      -ω ^ 2 * (Q * Real.cos (ω * x)) := by
  have hd1 : ∀ y, HasDerivAt (fun z ↦ α₀ + Q * Real.cos (ω * z))
      (-Q * ω * Real.sin (ω * y)) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ ω * z) ω y := by
      simpa using (hasDerivAt_id y).const_mul ω
    have hcos : HasDerivAt (fun z ↦ Q * Real.cos (ω * z)) (Q * (-Real.sin (ω * y) * ω)) y := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (ω * y)).comp y hlin).const_mul Q
    convert (hasDerivAt_const y α₀).add hcos using 1; ring
  have hd2 : HasDerivAt (fun y ↦ -Q * ω * Real.sin (ω * y))
      (-ω ^ 2 * (Q * Real.cos (ω * x))) x := by
    have hlin : HasDerivAt (fun z ↦ ω * z) ω x := by
      simpa using (hasDerivAt_id x).const_mul ω
    have hsin : HasDerivAt (fun y ↦ -Q * ω * Real.sin (ω * y))
        (-Q * ω * (Real.cos (ω * x) * ω)) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin (ω * x)).comp x hlin).const_mul (-Q * ω)
    convert hsin using 1; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun y ↦ α₀ + Q * Real.cos (ω * y)) = fun y ↦ -Q * ω * Real.sin (ω * y) from
      funext fun y ↦ (hd1 y).deriv]
  exact hd2.deriv

private lemma fourthOrderPotential_affine_cos {γ sigma α₀ Q x : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) :
    let r₀ := homogScaleRadius γ sigma
    let uIn : ℝ → ℝ := fun y ↦ α₀ + Q * Real.cos ((Real.pi / r₀) * y)
    (1 - γ) * uIn x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 uIn x = (1 - γ) * α₀ := by
  intro r₀ uIn
  dsimp [uIn]
  rw [iteratedDeriv_two_affine_cos]
  have hr₀_pos : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  have hr₀_sq : r₀ ^ 2 = Real.pi ^ 2 * (γ * sigma ^ 2 / (2 * (γ - 1))) :=
    homogScaleRadius_sq hγ hsigma
  have hγsub : 0 < γ - 1 := by linarith
  have hmode : (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2 = γ - 1 := by
    rw [div_pow, hr₀_sq]
    field_simp [hsigma.ne', hγsub.ne', Real.pi_ne_zero]
  calc (1 - γ) * (α₀ + Q * Real.cos (Real.pi / r₀ * x)) -
        (γ * sigma ^ 2 / 2) * (-(Real.pi / r₀) ^ 2 * (Q * Real.cos (Real.pi / r₀ * x)))
      = (1 - γ) * α₀ +
          ((1 - γ) + (γ * sigma ^ 2 / 2) * (Real.pi / r₀) ^ 2) *
            (Q * Real.cos (Real.pi / r₀ * x)) := by ring
    _ = (1 - γ) * α₀ := by
          rw [hmode]
          ring

/-- Exact fourth-order energy of `homogMinimizerProfile` at $r = r_0$ (Appendix B, line 639):
$E[u_\ast]_{r = r_0} = \frac{(1 - \gamma) p^2}{2 r_0}$. -/
theorem fourthOrderEnergy_homogMinimizerProfile_eq {γ sigma : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) (p : ℝ) :
    let r₀ := homogScaleRadius γ sigma
    ∫ x in (-r₀)..r₀,
      homogMinimizerProfile p γ sigma x *
        ((1 - γ) * homogMinimizerProfile p γ sigma x -
          (γ * sigma ^ 2 / 2) * iteratedDeriv 2 (homogMinimizerProfile p γ sigma) x) =
      (1 - γ) * p ^ 2 / (2 * r₀) := by
  intro r₀
  have hr₀ : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  set u := homogMinimizerProfile p γ sigma
  let uIn : ℝ → ℝ := fun y ↦ (p / (2 * r₀)) + (p / (2 * r₀)) * Real.cos ((Real.pi / r₀) * y)
  have hcongr : ∀ x ∈ Ioo (-r₀) r₀,
      u x * ((1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x) =
        u x * ((1 - γ) * (p / (2 * r₀))) := by
    intro x hx
    have hxabs : |x| < r₀ := abs_lt.mpr hx
    have hev : u =ᶠ[nhds x] uIn := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hxabs] with y hy
      dsimp [u, uIn]
      rw [homogMinimizerProfile_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)]
      have harg : y * Real.pi / r₀ = (Real.pi / r₀) * y := by ring
      rw [harg]
      ring
    rw [hev.iteratedDeriv_eq 2, hev.eq_of_nhds, fourthOrderPotential_affine_cos hγ hsigma]
  rw [intervalIntegral_congr_Ioo (by linarith) hcongr, intervalIntegral.integral_mul_const,
    ← totalMass_eq_intervalIntegral_symm hr₀.le]
  · rw [totalMass_homogMinimizerProfile hγ hsigma p]
    ring
  · intro x hx
    dsimp [u]
    rw [homogMinimizerProfile_def]
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr hx.le h).elim)]

/-- Exact fourth-order energy of `homogGeneralProfile` on $(-r, r)$ with mass $p$ (Appendix B,
line 643):
$E[u_\ast]_{r = r_0 - \varepsilon} = \mathrm{homogGeneralEnergy}(p, \gamma, Q, r_0, r)$. -/
theorem fourthOrderEnergy_homogGeneralProfile_eq {γ sigma r : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) (hr : 0 < r) (_hrr₀ : r < homogScaleRadius γ sigma)
    {p α₀ Q : ℝ} (hα₀ : α₀ = homogGeneralAlpha0 p Q (homogScaleRadius γ sigma) r) :
    ∫ x in (-r)..r,
      homogGeneralProfile α₀ Q (homogScaleRadius γ sigma) r x *
        ((1 - γ) * homogGeneralProfile α₀ Q (homogScaleRadius γ sigma) r x -
          (γ * sigma ^ 2 / 2) *
            iteratedDeriv 2 (homogGeneralProfile α₀ Q (homogScaleRadius γ sigma) r) x) =
      homogGeneralEnergy p γ Q (homogScaleRadius γ sigma) r := by
  set r₀ := homogScaleRadius γ sigma
  have hr₀ : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  set u := homogGeneralProfile α₀ Q r₀ r
  let uIn : ℝ → ℝ := fun y ↦ α₀ + Q * Real.cos ((Real.pi / r₀) * y)
  have hcongr : ∀ x ∈ Ioo (-r) r,
      u x * ((1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x) =
        u x * ((1 - γ) * α₀) := by
    intro x hx
    have hxabs : |x| < r := abs_lt.mpr hx
    have hev : u =ᶠ[nhds x] uIn := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hxabs] with y hy
      dsimp [u, uIn]
      rw [homogGeneralProfile_of_lt hy]
      have harg : y * Real.pi / r₀ = (Real.pi / r₀) * y := by ring
      rw [harg]
    rw [hev.iteratedDeriv_eq 2, hev.eq_of_nhds, fourthOrderPotential_affine_cos hγ hsigma]
  have hmass : (∫ x in (-r)..r, u x) = p := by
    rw [← totalMass_eq_intervalIntegral_symm hr.le (fun _ hx ↦ homogGeneralProfile_of_ge hx.le)]
    exact (totalMass_homogGeneralProfile_eq_p_iff hr₀ hr p α₀ Q).mpr hα₀
  have hsin_eq : Real.sin (r * Real.pi / r₀) = Real.sin ((r₀ - r) * Real.pi / r₀) := by
    have harg : (r₀ - r) * Real.pi / r₀ = Real.pi - r * Real.pi / r₀ := by
      field_simp [hr₀.ne']
    rw [harg, Real.sin_pi_sub]
  rw [intervalIntegral_congr_Ioo (by linarith) hcongr, intervalIntegral.integral_mul_const, hmass,
    hα₀, homogGeneralAlpha0_def, homogGeneralEnergy_def, hsin_eq]
  ring

private lemma homogContinuousQ_denom_factor {r₀ r : ℝ} (hr₀ : 0 < r₀) :
    let t := (r₀ - r) * Real.pi / r₀
    (2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
        2 * r * Real.cos (r * Real.pi / r₀) =
      r₀ * ((2 / Real.pi) * Real.sin t + 2 * (1 - t / Real.pi) * Real.cos t) := by
  intro t
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_eq : r = r₀ * (1 - t / Real.pi) := by
    dsimp [t]
    field_simp [hr₀.ne', hpi]
    ring
  have hcos_eq : Real.cos (r * Real.pi / r₀) = -Real.cos t := by
    have harg : r * Real.pi / r₀ = Real.pi - t := by
      rw [hr_eq]
      field_simp [hr₀.ne', hpi]
    rw [harg, Real.cos_pi_sub]
  have hsin_t : Real.sin ((r₀ - r₀ * (1 - t / Real.pi)) * Real.pi / r₀) = Real.sin t := by
    congr 1
    field_simp [hr₀.ne', hpi]
    ring
  rw [hcos_eq]
  conv_lhs => rw [hr_eq]
  rw [hsin_t]
  ring

private lemma homogContinuousQ_denom_bounds {r₀ r : ℝ} (hr : 0 < r) (hrr₀ : r < r₀) :
    0 < (2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
        2 * r * Real.cos (r * Real.pi / r₀) ∧
      (2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
          2 * r * Real.cos (r * Real.pi / r₀) < 2 * r₀ := by
  have hr₀ : 0 < r₀ := lt_trans hr hrr₀
  set t := (r₀ - r) * Real.pi / r₀
  have ht0 : 0 < t := div_pos (mul_pos (by linarith) Real.pi_pos) hr₀
  have htpi : t < Real.pi := by
    dsimp [t]
    rw [div_lt_iff₀ hr₀]
    nlinarith [Real.pi_pos]
  let g : ℝ → ℝ := fun s ↦ (2 / Real.pi) * Real.sin s + 2 * (1 - s / Real.pi) * Real.cos s
  have hg_deriv : ∀ s, HasDerivAt g (-2 * (1 - s / Real.pi) * Real.sin s) s := by
    intro s
    have hd1 : HasDerivAt (fun y ↦ (2 / Real.pi) * Real.sin y) ((2 / Real.pi) * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul (2 / Real.pi)
    have hd2a : HasDerivAt (fun y ↦ 2 * (1 - y / Real.pi)) (2 * (0 - 1 / Real.pi)) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const Real.pi)).const_mul 2
    have hd2 : HasDerivAt (fun y ↦ 2 * (1 - y / Real.pi) * Real.cos y)
        (2 * (0 - 1 / Real.pi) * Real.cos s + 2 * (1 - s / Real.pi) * (-Real.sin s)) s :=
      hd2a.mul (Real.hasDerivAt_cos s)
    convert hd1.add hd2 using 1
    ring
  have hg_anti : StrictAntiOn g (Icc 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hg_deriv s).deriv]
    have h1 : 0 < 1 - s / Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hs.2)
    have h2 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
    nlinarith
  have hg0 : g 0 = 2 := by
    dsimp [g]
    simp
  have hgpi : g Real.pi = 0 := by
    dsimp [g]
    simp
  have hgt_pos : 0 < g t := by
    rw [← hgpi]
    exact hg_anti ⟨ht0.le, htpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ htpi
  have hgt_lt : g t < 2 := by
    rw [← hg0]
    exact hg_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht0.le, htpi.le⟩ ht0
  rw [homogContinuousQ_denom_factor hr₀]
  exact ⟨mul_pos hr₀ hgt_pos, by nlinarith⟩

/-- Amplitude lower bound $Q > \frac{p}{2r_0}$ for continuous profiles with $0 < r < r_0$ and
$p > 0$ (Appendix B, lines 656–658). -/
theorem homogContinuousQ_gt_of_lt {p r₀ r : ℝ} (hp : 0 < p) (hr : 0 < r) (hrr₀ : r < r₀) :
    p / (2 * r₀) < homogContinuousQ p r₀ r := by
  rcases homogContinuousQ_denom_bounds hr hrr₀ with ⟨hpos, hlt⟩
  rw [homogContinuousQ_def]
  exact div_lt_div_of_pos_left hp hpos hlt

private lemma sin_sub_mul_cos_pos {t : ℝ} (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < Real.sin t - t * Real.cos t := by
  by_cases hpi2 : Real.pi / 2 ≤ t
  · have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
    have hcos : Real.cos t ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hpi2 (by linarith [Real.pi_pos])
    nlinarith
  · push Not at hpi2
    let h : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
    have hh_deriv : ∀ s, HasDerivAt h (s * Real.sin s) s := by
      intro s
      have hd : HasDerivAt (fun y ↦ y * Real.cos y)
          (1 * Real.cos s + s * (-Real.sin s)) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
      convert (Real.hasDerivAt_sin s).sub hd using 1
      ring
    have hh_mono : StrictMonoOn h (Icc 0 (Real.pi / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
        (fun s _ ↦ (hh_deriv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs
      rw [(hh_deriv s).deriv]
      exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos]))
    have hh0 : h 0 = 0 := by simp [h]
    rw [← hh0]
    exact hh_mono ⟨le_rfl, half_pos Real.pi_pos |>.le⟩ ⟨ht0.le, hpi2.le⟩ ht0

/-- **Proposition 3 (`prop:hom`)**: for $\gamma > 1$, $\sigma > 0$, $p > 0$, and any $0 < r < r_0$,
the continuous homogeneous profile on $(-r, r)$ has strictly greater energy than the minimizer
at $r = r_0$:
$E[u_\ast]_{r = r_0} = \frac{(1 - \gamma)p^2}{2r_0} < E[u_\ast]_{r}$. -/
theorem homog_minimizer_strict_min {γ sigma p r : ℝ}
    (hγ : 1 < γ) (hsigma : 0 < sigma) (hp : 0 < p) (hr : 0 < r)
    (hrr₀ : r < homogScaleRadius γ sigma) :
    (1 - γ) * p ^ 2 / (2 * homogScaleRadius γ sigma) <
      homogGeneralEnergy p γ (homogContinuousQ p (homogScaleRadius γ sigma) r)
        (homogScaleRadius γ sigma) r := by
  set r₀ := homogScaleRadius γ sigma
  have hr₀ : 0 < r₀ := homogScaleRadius_pos hγ hsigma
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  set t := (r₀ - r) * Real.pi / r₀
  have ht0 : 0 < t := div_pos (mul_pos (by linarith) Real.pi_pos) hr₀
  have htpi : t < Real.pi := by
    dsimp [t]
    rw [div_lt_iff₀ hr₀]
    nlinarith [Real.pi_pos]
  set denom := (2 * r₀ / Real.pi) * Real.sin ((r₀ - r) * Real.pi / r₀) -
    2 * r * Real.cos (r * Real.pi / r₀)
  have hdenom_pos : 0 < denom := (homogContinuousQ_denom_bounds hr hrr₀).1
  set g := (2 / Real.pi) * Real.sin t + 2 * (1 - t / Real.pi) * Real.cos t
  have hdenom_eq : denom = r₀ * g := homogContinuousQ_denom_factor hr₀
  have hg_pos : 0 < g := by
    rw [hdenom_eq] at hdenom_pos
    exact pos_of_mul_pos_right hdenom_pos hr₀.le
  have hdiff_id :
      homogGeneralEnergy p γ (homogContinuousQ p r₀ r) r₀ r -
        (1 - γ) * p ^ 2 / (2 * r₀) =
      ((γ - 1) * p ^ 2 * (1 - t / Real.pi) * (Real.sin t - t * Real.cos t)) /
        (Real.pi * r * g) := by
    rw [homogGeneralEnergy_def, homogContinuousQ_def]
    change (γ - 1) * ((p / denom * r₀ * p / (Real.pi * r)) * Real.sin t - p ^ 2 / (2 * r)) -
      (1 - γ) * p ^ 2 / (2 * r₀) = _
    rw [hdenom_eq]
    have hr_eq : r = r₀ * (1 - t / Real.pi) := by
      dsimp [t]
      field_simp [hr₀.ne', hpi]
      ring
    have hden_ne : Real.pi * Real.cos t + Real.sin t - t * Real.cos t ≠ 0 := by
      intro h0
      apply hg_pos.ne'
      dsimp [g]
      field_simp [hpi]
      linarith
    have hg_eq : g = 2 * (Real.pi * Real.cos t + Real.sin t - t * Real.cos t) / Real.pi := by
      dsimp [g]
      field_simp [hpi]
      ring
    have h1t_ne : 1 - t / Real.pi ≠ 0 := sub_ne_zero.mpr ((div_lt_one Real.pi_pos).mpr htpi).ne'
    clear_value t
    conv_lhs => rw [hr_eq, hg_eq]
    conv_rhs => rw [hr_eq, hg_eq]
    field_simp [hr₀.ne', h1t_ne, hpi]
    have hD : Real.pi * Real.cos t + Real.sin t - Real.cos t * t ≠ 0 := by
      intro h0
      apply hden_ne
      linear_combination h0
    field_simp [hD]
    ring
  rw [← sub_pos, hdiff_id]
  have hγsub : 0 < γ - 1 := by linarith
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have h1t_pos : 0 < 1 - t / Real.pi := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr htpi)
  have hsc_pos : 0 < Real.sin t - t * Real.cos t := sin_sub_mul_cos_pos ht0 htpi
  exact div_pos (by positivity) (by positivity)

/-! ### Large-$\gamma$ Saturation Limit (Section 4, line 423) -/

/-- Large-$\gamma$ saturation limit from Section 4 (line 423): dividing the fourth-order
steady-state chemical potential $(1 - \gamma) u(x) - \frac{\gamma\sigma^2}{2} u''(x) - A(x)$ by
$\gamma$ and sending $\gamma \to \infty$ eliminates the environmental landscape $A(x)$,
converging to $-u(x) - \frac{\sigma^2}{2} u''(x)$. -/
theorem fourthOrder_large_gamma_potential_tendsto (u : ℝ → ℝ) (sigma : ℝ) (A : ℝ → ℝ) (x : ℝ) :
    Filter.Tendsto
      (fun γ ↦ γ⁻¹ * ((1 - γ) * u x - (γ * sigma ^ 2 / 2) * iteratedDeriv 2 u x - A x))
      Filter.atTop
      (nhds (-u x - (sigma ^ 2 / 2) * iteratedDeriv 2 u x)) := by
  have hlim : Filter.Tendsto
      (fun γ : ℝ ↦ (u x - A x) * γ⁻¹ + (-u x - (sigma ^ 2 / 2) * iteratedDeriv 2 u x))
      Filter.atTop
      (nhds ((u x - A x) * 0 + (-u x - (sigma ^ 2 / 2) * iteratedDeriv 2 u x))) :=
    (tendsto_inv_atTop_zero.const_mul (u x - A x)).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with γ hγ
  field_simp [hγ]
  ring

end

end Papers.arxiv_2409_10147
