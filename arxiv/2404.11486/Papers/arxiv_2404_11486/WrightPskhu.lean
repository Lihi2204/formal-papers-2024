module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "On the non-local problem for Boussinesq type fractional equation",
   arXiv:2404.11486 (v1), https://arxiv.org/abs/2404.11486. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Wright Function and Pskhu–Stanković Integral Transform

Formalizes the Wright function $\phi(\delta, \beta; z)$ and the Pskhu–Stanković integral transform
$P^{\xi, \eta}$ from Section 2 of Ashurov–Fayziev–Khudoykulova (`arXiv:2404.11486v1`), proved in
standard Lean axioms:

1. **Wright function (`wrightPhi`, `realWrightPhi`)**: power-series definitions, origin values,
   real-to-complex coercion, absolute convergence, log-polar Hankel contour representation, entire
   analyticity on $\mathbb{C}$, and $C^\infty$ smoothness on $\mathbb{R}$ for $\delta > -1$.
2. **Divergence for $\alpha \in (1, 2)$ (`not_summable_wrightPhi_term_of_alpha_mem_Ioo`)**: for
   every $\alpha \in (1, 2)$, $\beta \in \mathbb{R}$, and $z \ne 0$, the series with parameter
   $\delta = -\alpha < -1$ diverges (including at $-s / t^\alpha$ for $s, t > 0$ and at $\alpha =
   3 / 2$, $\beta = -1 / 2$).
3. **Super-exponential decay and Pskhu–Stanković transform (`pskhuTransform`)**: for $0 < \xi < 1$,
   shifting the Hankel contour yields $|\phi(-\xi, \beta; -u)| \le C \exp(-c\,u^{1/(1 - \xi)})$ on
   $[0, \infty)$; Fubini's theorem and strip analytic continuation of the Laplace–Gamma integral
   evaluate $P^{\xi, \beta}[s^{\gamma - 1}](t)$ and
   $P^{\xi, \eta}[s^{\mu - 1} E_{\rho, \mu}(\lambda s^\rho)](t)$, yielding exponential ($0 < \alpha
   < 1$) and half-order cosine ($0 < \alpha < 2$, covering $\alpha \in (1, 2)$) subordination
   formulas for $t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha)$.

## Main declarations

- `Papers.arxiv_2404_11486.wrightPhi`, `Papers.arxiv_2404_11486.realWrightPhi`,
  `Papers.arxiv_2404_11486.summable_norm_wrightPhi_term`,
  `Papers.arxiv_2404_11486.hasSum_wrightPhi`, `Papers.arxiv_2404_11486.hasSum_realWrightPhi`,
  `Papers.arxiv_2404_11486.analyticOnNhd_wrightPhi`,
  `Papers.arxiv_2404_11486.contDiff_realWrightPhi`
- `Papers.arxiv_2404_11486.wrightPhi_eq_hankelLogPolarIntegral`,
  `Papers.arxiv_2404_11486.wrightPhi_neg_eq_hankelLogPolarIntegral`,
  `Papers.arxiv_2404_11486.exists_abs_realWrightPhi_neg_le_exp`
- `Papers.arxiv_2404_11486.not_summable_wrightPhi_term_of_alpha_mem_Ioo`,
  `Papers.arxiv_2404_11486.not_summable_realWrightPhi_term_of_alpha_mem_Ioo`,
  `Papers.arxiv_2404_11486.not_summable_pskhuKernel_series_of_alpha_mem_Ioo`,
  `Papers.arxiv_2404_11486.not_summable_realWrightPhi_term_three_halves`
- `Papers.arxiv_2404_11486.pskhuTransform`, `Papers.arxiv_2404_11486.pskhuTransform_rpow`,
  `Papers.arxiv_2404_11486.integrableOn_pskhuTransform_rpow`,
  `Papers.arxiv_2404_11486.integrableOn_pskhuTransform_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2404_11486.pskhuTransform_rpow_mul_mittagLeffler`,
  `Papers.arxiv_2404_11486.pskhuTransform_exp_neg`,
  `Papers.arxiv_2404_11486.pskhuTransform_cos`, `Papers.arxiv_2404_11486.pskhuTransform_cos_one`

## Source correspondence

* `main.tex` (`arXiv:2404.11486v1`, Section 2, lines 223–302):
  Wright function (`wrightPhi`, `realWrightPhi`), Pskhu–Stanković transform (`pskhuTransform`),
  `\label{equal}` (`integrableOn_pskhuTransform_rpow`, `pskhuTransform_rpow`), and `\label{opert}`
  (`pskhuTransform_rpow_mul_mittagLeffler`, `pskhuTransform_exp_neg`, `pskhuTransform_cos`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Real Topology

namespace Papers.arxiv_2404_11486

/-! ### Complex and Real Wright Functions -/

/-- Complex Wright function
$\phi(\delta, \beta; z) = \sum_{k=0}^\infty \frac{z^k}{k!\,\Gamma(\beta + \delta k)}$. -/
noncomputable def wrightPhi (δ β : ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ)))

/-- Definitional unfolding of `wrightPhi`. -/
lemma wrightPhi_def (δ β : ℝ) (z : ℂ) : wrightPhi δ β z =
    ∑' k : ℕ, z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ))) := rfl

/-- Origin value $\phi(\delta, \beta; 0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem wrightPhi_zero (δ β : ℝ) : wrightPhi δ β 0 = (Complex.Gamma (β : ℂ))⁻¹ := by
  rw [wrightPhi_def, tsum_eq_single 0]
  · simp [one_div]
  · exact fun k hk ↦ by simp [zero_pow hk]

/-- Real Wright function $\phi(\delta, \beta; x)$, defined as `(wrightPhi δ β (x : ℂ)).re`. -/
noncomputable def realWrightPhi (δ β x : ℝ) : ℝ := (wrightPhi δ β (x : ℂ)).re

/-- Definitional unfolding of `realWrightPhi`. -/
lemma realWrightPhi_def (δ β x : ℝ) : realWrightPhi δ β x = (wrightPhi δ β (x : ℂ)).re := rfl

/-- Real origin value $\phi(\delta, \beta; 0) = \Gamma(\beta)^{-1}$. -/
@[simp, grind =]
theorem realWrightPhi_zero (δ β : ℝ) : realWrightPhi δ β 0 = (Real.Gamma β)⁻¹ := by
  rw [realWrightPhi_def, Complex.ofReal_zero, wrightPhi_zero, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma ofReal_wrightPhi_term (δ β x : ℝ) (k : ℕ) :
    ((x ^ k / ((k.factorial : ℝ) * Real.Gamma (β + δ * (k : ℝ))) : ℝ) : ℂ) =
      (x : ℂ) ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ))) := by
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.Gamma_ofReal]; push_cast; rfl

/-- Coercion identity `(realWrightPhi δ β x : ℂ) = wrightPhi δ β (x : ℂ)`. -/
@[simp, norm_cast]
theorem ofReal_realWrightPhi (δ β x : ℝ) : (realWrightPhi δ β x : ℂ) = wrightPhi δ β (x : ℂ) := by
  have hval : wrightPhi δ β (x : ℂ) =
      ((∑' k : ℕ, x ^ k / ((k.factorial : ℝ) * Real.Gamma (β + δ * (k : ℝ))) : ℝ) : ℂ) := by
    rw [wrightPhi_def, ← funext (ofReal_wrightPhi_term δ β x), Complex.ofReal_tsum]
  rw [realWrightPhi_def, hval, Complex.ofReal_re]

/-! ### Hankel Series Domination, Absolute Convergence, Entireness, and Smoothness (`δ > -1`) -/

private lemma re_exp_ofReal_add_mul_I (u θ : ℝ) :
    (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)).re = Real.exp u * Real.cos θ := by
  rw [Complex.exp_add, Complex.mul_re, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring

private lemma re_exp_mul_ofReal_add_mul_I (ξ u θ : ℝ) :
    (Complex.exp ((ξ : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I))).re =
      Real.exp (ξ * u) * Real.cos (ξ * θ) := by
  rw [show (ξ : ℂ) * ((u : ℂ) + (θ : ℂ) * Complex.I) =
    ((ξ * u : ℝ) : ℂ) + ((ξ * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, re_exp_ofReal_add_mul_I]

private lemma const_mul_hankelLogPolarIntegral (c : ℂ) (a φ : ℝ) (F : ℂ → ℂ) :
    c * Complex.hankelLogPolarIntegral a φ F =
      Complex.hankelLogPolarIntegral a φ (fun w ↦ c * F w) := by
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def, mul_add, mul_sub,
    mul_left_comm c Complex.I, integral_const_mul, integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma norm_hankelLogPolarIntegral_le (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) (F : ℂ → ℂ) :
    ‖Complex.hankelLogPolarIntegral a φ F‖ ≤
      (∫ u in Set.Ioi a, ‖F ((u : ℂ) + (φ : ℂ) * Complex.I)‖) +
        (∫ u in Set.Ioi a, ‖F ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)‖) +
        ∫ θ in Set.Ioc (-φ) φ, ‖F ((a : ℂ) + (θ : ℂ) * Complex.I)‖ := by
  rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le (by linarith : -φ ≤ φ)]
  have htri1 := norm_add_le
    ((∫ u in Set.Ioi a, F ((u : ℂ) + (φ : ℂ) * Complex.I)) -
      ∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * Complex.I))
    (Complex.I * ∫ θ in Set.Ioc (-φ) φ, F ((a : ℂ) + (θ : ℂ) * Complex.I))
  have htri2 := norm_sub_le (∫ u in Set.Ioi a, F ((u : ℂ) + (φ : ℂ) * Complex.I))
    (∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * Complex.I))
  rw [norm_mul, Complex.norm_I, one_mul] at htri1
  have hn1 : ‖∫ u in Set.Ioi a, F ((u : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
      ∫ u in Set.Ioi a, ‖F ((u : ℂ) + (φ : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
  have hn2 : ‖∫ u in Set.Ioi a, F ((u : ℂ) - (φ : ℂ) * Complex.I)‖ ≤
      ∫ u in Set.Ioi a, ‖F ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)‖ := by
    rw [show (fun u : ℝ ↦ F ((u : ℂ) - (φ : ℂ) * Complex.I)) =
      fun u : ℝ ↦ F ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I) by ext u; congr 1; push_cast; ring]
    exact norm_integral_le_integral_norm _
  have hn3 : ‖∫ θ in Set.Ioc (-φ) φ, F ((a : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
      ∫ θ in Set.Ioc (-φ) φ, ‖F ((a : ℂ) + (θ : ℂ) * Complex.I)‖ :=
    norm_integral_le_integral_norm _
  linarith

private noncomputable def wrightHankelTerm (δ β : ℝ) (z : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  z ^ k / (k.factorial : ℂ) *
    Complex.exp (Complex.exp w + (1 - ((β : ℂ) + (δ : ℂ) * (k : ℂ))) * w)

@[fun_prop]
private lemma continuous_wrightHankelTerm (δ β : ℝ) (z : ℂ) (k : ℕ) :
    Continuous (wrightHankelTerm δ β z k) := by unfold wrightHankelTerm; fun_prop

private lemma wrightHankelTerm_eq (δ β : ℝ) (z : ℂ) (k : ℕ) (w : ℂ) :
    wrightHankelTerm δ β z k w =
      ((z * Complex.exp (-(δ : ℂ) * w)) ^ k / (k.factorial : ℂ)) *
        Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) := by
  dsimp only [wrightHankelTerm]; rw [mul_pow, ← Complex.exp_nat_mul]
  rw [← show Complex.exp ((k : ℂ) * (-(δ : ℂ) * w)) *
    Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) =
    Complex.exp (Complex.exp w + (1 - ((β : ℂ) + (δ : ℂ) * (k : ℂ))) * w) by
      rw [← Complex.exp_add]; exact congrArg Complex.exp (by ring)]; ring

private lemma hasSum_wrightHankelTerm (δ β : ℝ) (z w : ℂ) :
    HasSum (fun k : ℕ ↦ wrightHankelTerm δ β z k w)
      (Complex.exp (Complex.exp w + z * Complex.exp (-(δ : ℂ) * w) + (1 - (β : ℂ)) * w)) := by
  have hexp : HasSum (fun k : ℕ ↦ (z * Complex.exp (-(δ : ℂ) * w)) ^ k / (k.factorial : ℂ))
      (Complex.exp (z * Complex.exp (-(δ : ℂ) * w))) := by
    simpa only [← Complex.exp_eq_exp_ℂ] using
      NormedSpace.expSeries_div_hasSum_exp (z * Complex.exp (-(δ : ℂ) * w))
  have hmul := hexp.mul_right (Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w))
  rw [show Complex.exp (z * Complex.exp (-(δ : ℂ) * w)) *
    Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) =
    Complex.exp (Complex.exp w + z * Complex.exp (-(δ : ℂ) * w) + (1 - (β : ℂ)) * w) by
      rw [← Complex.exp_add]; exact congrArg Complex.exp (by ring)] at hmul
  exact hmul.congr_fun fun k ↦ wrightHankelTerm_eq δ β z k w

private lemma norm_wrightHankelTerm_point (δ β : ℝ) (z : ℂ) (k : ℕ) (u θ : ℝ) :
    ‖wrightHankelTerm δ β z k ((u : ℂ) + (θ : ℂ) * Complex.I)‖ =
      ((‖z‖ * Real.exp (-δ * u)) ^ k / (k.factorial : ℝ)) *
        Real.exp (Real.exp u * Real.cos θ + (1 - β) * u) := by
  dsimp only [wrightHankelTerm]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_exp, mul_pow,
    ← Real.exp_nat_mul]
  rw [show (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) +
      (1 - ((β : ℂ) + (δ : ℂ) * (k : ℂ))) * ((u : ℂ) + (θ : ℂ) * Complex.I)).re =
      (k : ℝ) * (-δ * u) + (Real.exp u * Real.cos θ + (1 - β) * u) by
    rw [Complex.add_re, re_exp_ofReal_add_mul_I]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero, sub_zero, Complex.I_re,
      Complex.I_im, mul_one, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.mul_im, zero_add, zero_sub]; ring, Real.exp_add]; ring

private lemma sum_norm_wrightHankelTerm_le (δ β : ℝ) (z : ℂ) (u θ : ℝ) (s : Finset ℕ) :
    ∑ k ∈ s, ‖wrightHankelTerm δ β z k ((u : ℂ) + (θ : ℂ) * Complex.I)‖ ≤
      Real.exp (Real.exp u * Real.cos θ + ‖z‖ * Real.exp (-δ * u) + (1 - β) * u) := by
  have hexp : HasSum (fun k : ℕ ↦ (‖z‖ * Real.exp (-δ * u)) ^ k / (k.factorial : ℝ))
      (Real.exp (‖z‖ * Real.exp (-δ * u))) := by
    simpa only [← Real.exp_eq_exp_ℝ] using
      NormedSpace.expSeries_div_hasSum_exp (‖z‖ * Real.exp (-δ * u))
  have hsum_le := sum_le_hasSum s (fun k _ ↦ by positivity) hexp
  simp_rw [norm_wrightHankelTerm_point, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]; exact congrArg Real.exp (by ring)

private lemma integrableOn_wrightHankelMajorant {δ κ : ℝ} (hδ : -1 < δ) (hκ : κ < 0)
    (R M a : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (-δ * u) + M * u))
      (Set.Ioi a) := by
  have h1 : Tendsto (fun u : ℝ ↦ R * Real.exp ((-δ - 1) * u)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := R)).mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id))
  have h2 : Tendsto (fun u : ℝ ↦ (M + 1) * (u * Real.exp (-u))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M + 1)).mul
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.congr fun u ↦ by simp)
  have hlim : Tendsto (fun u : ℝ ↦
      κ + R * Real.exp ((-δ - 1) * u) + (M + 1) * (u * Real.exp (-u))) atTop (𝓝 κ) := by
    simpa using (tendsto_const_nhds.add h1).add h2
  have hdom : ∀ᶠ u : ℝ in atTop,
      Real.exp (κ * Real.exp u + R * Real.exp (-δ * u) + M * u) ≤ Real.exp (-u) := by
    filter_upwards [hlim.eventually (gt_mem_nhds hκ)] with u hu
    refine Real.exp_le_exp.mpr ?_
    have hprod := mul_neg_of_neg_of_pos hu (Real.exp_pos u)
    have hexpand : (κ + R * Real.exp ((-δ - 1) * u) + (M + 1) * (u * Real.exp (-u))) * Real.exp u =
        κ * Real.exp u + R * Real.exp (-δ * u) + (M + 1) * u := by
      calc (κ + R * Real.exp ((-δ - 1) * u) + (M + 1) * (u * Real.exp (-u))) * Real.exp u
          = κ * Real.exp u + R * (Real.exp ((-δ - 1) * u) * Real.exp u) +
              (M + 1) * u * (Real.exp (-u) * Real.exp u) := by ring
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
              show (-δ - 1) * u + u = -δ * u by ring]
    linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp hdom
  let b : ℝ := max a B
  have hIoc : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (-δ * u) + M * u))
      (Set.Ioc a b) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (κ * Real.exp u + R * Real.exp (-δ * u) + M * u))
      (Set.Ioi b) := by
    refine (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) b).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [neg_one_mul] using hB u ((le_max_right a B).trans (mem_Ioi.mp hu).le)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (le_max_left a B)]; exact hIoc.union hIoi

private lemma cos_neg_of_mem_Ioo_pi_div_two_pi {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) :
    Real.cos φ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hφ₁ (by linarith)

private lemma integrableOn_wrightHankelTerm_ray {δ φ : ℝ} (hδ : -1 < δ)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β a : ℝ) (z : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ wrightHankelTerm δ β z k ((u : ℂ) + (σ : ℂ) * Complex.I))
      (Set.Ioi a) := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  refine (integrableOn_wrightHankelMajorant hδ (cos_neg_of_mem_Ioo_pi_div_two_pi hφ₁ hφ₂)
    ‖z‖ (1 - β) a).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  simpa [hcos, mul_comm (Real.exp u)] using sum_norm_wrightHankelTerm_le δ β z u σ {k}

private lemma summable_integral_norm_wrightHankelTerm_ray {δ φ : ℝ} (hδ : -1 < δ)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β a : ℝ) (z : ℂ) (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    Summable fun k : ℕ ↦
      ∫ u in Set.Ioi a, ‖wrightHankelTerm δ β z k ((u : ℂ) + (σ : ℂ) * Complex.I)‖ := by
  have hcos : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  let G : ℝ → ℝ := fun u ↦
    Real.exp (Real.cos φ * Real.exp u + ‖z‖ * Real.exp (-δ * u) + (1 - β) * u)
  have hG : IntegrableOn G (Set.Ioi a) :=
    integrableOn_wrightHankelMajorant hδ (cos_neg_of_mem_Ioo_pi_div_two_pi hφ₁ hφ₂) ‖z‖ (1 - β) a
  refine summable_of_sum_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (c := ∫ u in Set.Ioi a, G u) fun s ↦ ?_
  rw [← integral_finsetSum s fun k _ ↦
    (integrableOn_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z σ hσ k).norm]
  refine setIntegral_mono_on
    (integrable_finsetSum s fun k _ ↦
      (integrableOn_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z σ hσ k).norm)
    hG measurableSet_Ioi fun u _ ↦ ?_
  simpa [G, hcos, mul_comm (Real.exp u)] using sum_norm_wrightHankelTerm_le δ β z u σ s

private lemma summable_integral_norm_wrightHankelTerm_arc (δ β a φ : ℝ) (z : ℂ) :
    Summable fun k : ℕ ↦
      ∫ θ in Set.Ioc (-φ) φ, ‖wrightHankelTerm δ β z k ((a : ℂ) + (θ : ℂ) * Complex.I)‖ := by
  let B : ℝ := Real.exp (Real.exp a + ‖z‖ * Real.exp (-δ * a) + (1 - β) * a)
  have hB : IntegrableOn (fun _ : ℝ ↦ B) (Set.Ioc (-φ) φ) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine summable_of_sum_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (c := ∫ _ in Set.Ioc (-φ) φ, B) fun s ↦ ?_
  have hint (k : ℕ) : IntegrableOn
      (fun θ : ℝ ↦ ‖wrightHankelTerm δ β z k ((a : ℂ) + (θ : ℂ) * Complex.I)‖) (Set.Ioc (-φ) φ) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← integral_finsetSum s fun k _ ↦ hint k]
  refine setIntegral_mono_on (integrable_finsetSum s fun k _ ↦ hint k) hB measurableSet_Ioc
    fun θ _ ↦ (sum_norm_wrightHankelTerm_le δ β z a θ s).trans (Real.exp_le_exp.mpr ?_)
  linarith [mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)]

private lemma wrightPhi_term_eq_hankel {φ : ℝ} (hφ₁ : π / 2 < φ) (hφ₂ : φ < π)
    (δ β a : ℝ) (z : ℂ) (k : ℕ) :
    z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ))) =
      (2 * (π : ℂ) * Complex.I)⁻¹ *
        Complex.hankelLogPolarIntegral a φ (wrightHankelTerm δ β z k) := by
  rw [div_mul_eq_div_div, div_eq_mul_inv,
    Complex.inv_Gamma_eq_hankelLogPolarIntegral a hφ₁ hφ₂ ((β : ℂ) + (δ : ℂ) * (k : ℂ)),
    mul_left_comm, const_mul_hankelLogPolarIntegral]; rfl

/-- For $\delta > -1$, the general term of the complex Wright series is norm-summable for every
$\beta \in \mathbb{R}$ and $z \in \mathbb{C}$. -/
theorem summable_norm_wrightPhi_term {δ : ℝ} (hδ : -1 < δ) (β : ℝ) (z : ℂ) :
    Summable fun k : ℕ ↦
      ‖z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ)))‖ := by
  let φ : ℝ := 3 * π / 4
  have hφ₁ : π / 2 < φ := by dsimp only [φ]; linarith [Real.pi_pos]
  have hφ₂ : φ < π := by dsimp only [φ]; linarith [Real.pi_pos]
  have hs₁ := summable_integral_norm_wrightHankelTerm_ray hδ hφ₁ hφ₂ β 0 z φ (Or.inl rfl)
  have hs₂ := summable_integral_norm_wrightHankelTerm_ray hδ hφ₁ hφ₂ β 0 z (-φ) (Or.inr rfl)
  have hs₃ := summable_integral_norm_wrightHankelTerm_arc δ β 0 φ z
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (((hs₁.add hs₂).add hs₃).mul_left ‖(2 * (π : ℂ) * Complex.I)⁻¹‖)
  rw [wrightPhi_term_eq_hankel hφ₁ hφ₂ δ β 0 z k, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_hankelLogPolarIntegral_le 0 (by linarith [Real.pi_pos]) _) (norm_nonneg _)

/-- For $\delta > -1$, the Wright power series sums to `wrightPhi δ β z`. -/
theorem hasSum_wrightPhi {δ : ℝ} (hδ : -1 < δ) (β : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦
      z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ))))
      (wrightPhi δ β z) := (summable_norm_wrightPhi_term hδ β z).of_norm.hasSum

/-- For $\delta > -1$, the real Wright general term is norm-summable for every $\beta, x \in
\mathbb{R}$. -/
theorem summable_norm_realWrightPhi_term {δ : ℝ} (hδ : -1 < δ) (β x : ℝ) :
    Summable fun k : ℕ ↦ ‖x ^ k / ((k.factorial : ℝ) * Real.Gamma (β + δ * (k : ℝ)))‖ :=
  (summable_norm_wrightPhi_term hδ β (x : ℂ)).congr fun k ↦ by
    rw [← ofReal_wrightPhi_term, Complex.norm_real]

/-- For $\delta > -1$, the real Wright power series sums to `realWrightPhi δ β x`. -/
theorem hasSum_realWrightPhi {δ : ℝ} (hδ : -1 < δ) (β x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / ((k.factorial : ℝ) * Real.Gamma (β + δ * (k : ℝ))))
      (realWrightPhi δ β x) := by
  refine Complex.hasSum_ofReal.mp ?_
  rw [ofReal_realWrightPhi]
  exact (hasSum_wrightPhi hδ β (x : ℂ)).congr_fun (ofReal_wrightPhi_term δ β x)

/-- For $\delta > -1$, `wrightPhi δ β` is analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_wrightPhi {δ : ℝ} (hδ : -1 < δ) (β : ℝ) :
    AnalyticOnNhd ℂ (wrightPhi δ β) Set.univ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
    ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + (δ : ℂ) * (k : ℂ)))⁻¹
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ p.le_radius_of_summable_norm ?_
    refine (summable_norm_wrightPhi_term hδ β (Complex.ofReal r.1)).congr fun k ↦ ?_
    dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_norm, div_eq_inv_mul, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg r.2]; rfl
  have hp : HasFPowerSeriesOnBall (wrightPhi δ β) p 0 ⊤ := by
    have h0 := p.hasFPowerSeriesOnBall (by simp [hrad]); rw [hrad] at h0
    refine h0.congr fun z _ ↦ ?_
    rw [FormalMultilinearSeries.sum, wrightPhi_def]; congr 1; ext k; dsimp only [p]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul]
  exact fun _ _ ↦ hp.analyticAt_of_mem (by simp)

/-- For $\delta > -1$, `wrightPhi δ β` is entire on $\mathbb{C}$. -/
theorem differentiable_wrightPhi {δ : ℝ} (hδ : -1 < δ) (β : ℝ) :
    Differentiable ℂ (wrightPhi δ β) :=
  fun z ↦ (analyticOnNhd_wrightPhi hδ β z (mem_univ z)).differentiableAt

/-- For $\delta > -1$, `realWrightPhi δ β` is $C^\infty$-smooth on $\mathbb{R}$. -/
theorem contDiff_realWrightPhi {δ : ℝ} (hδ : -1 < δ) (β : ℝ) :
    ContDiff ℝ ∞ (realWrightPhi δ β) :=
  Complex.reCLM.contDiff.comp (((contDiff_iff_contDiffAt.mpr fun z ↦
    (analyticOnNhd_wrightPhi hδ β z (mem_univ z)).contDiffAt).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)

/-- Log-polar Hankel contour representation of the Wright function for $\delta > -1$,
$\beta \in \mathbb{R}$, $a \in \mathbb{R}$, $\varphi \in (\pi / 2, \pi)$, and $z \in \mathbb{C}$:
$$\phi(\delta, \beta; z) = \frac{1}{2\pi\mathrm{i}} \int_{H(a, \varphi)}
  \exp\!\bigl(\mathrm{e}^w + z\,\mathrm{e}^{-\delta w} + (1 - \beta) w\bigr)\,\mathrm{d}w.$$ -/
theorem wrightPhi_eq_hankelLogPolarIntegral {δ φ : ℝ} (hδ : -1 < δ)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β a : ℝ) (z : ℂ) :
    wrightPhi δ β z = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a φ (fun w ↦
        Complex.exp (Complex.exp w + z * Complex.exp (-(δ : ℂ) * w) + (1 - (β : ℂ)) * w)) := by
  let G : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp w + z * Complex.exp (-(δ : ℂ) * w) + (1 - (β : ℂ)) * w)
  have hle : -φ ≤ φ := by linarith [Real.pi_pos]
  have htsum_eq (w : ℂ) : (∑' k : ℕ, wrightHankelTerm δ β z k w) = G w :=
    (hasSum_wrightHankelTerm δ β z w).tsum_eq
  have hray₁ := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z φ (Or.inl rfl) k)
    (summable_integral_norm_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z φ (Or.inl rfl))
  have hray₂ : HasSum (fun k : ℕ ↦
      ∫ u in Set.Ioi a, wrightHankelTerm δ β z k ((u : ℂ) - (φ : ℂ) * Complex.I))
      (∫ u in Set.Ioi a, G ((u : ℂ) - (φ : ℂ) * Complex.I)) := by
    have h0 := hasSum_integral_of_summable_integral_norm
      (fun k ↦ integrableOn_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z (-φ) (Or.inr rfl) k)
      (summable_integral_norm_wrightHankelTerm_ray hδ hφ₁ hφ₂ β a z (-φ) (Or.inr rfl))
    simp_rw [htsum_eq, show ∀ u : ℝ, (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I =
      (u : ℂ) - (φ : ℂ) * Complex.I from fun u ↦ by push_cast; ring] at h0
    exact h0
  have harc := hasSum_integral_of_summable_integral_norm
    (fun k ↦ (Continuous.continuousOn (by fun_prop) :
      ContinuousOn (fun θ : ℝ ↦ wrightHankelTerm δ β z k ((a : ℂ) + (θ : ℂ) * Complex.I))
        (Set.Icc (-φ) φ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (summable_integral_norm_wrightHankelTerm_arc δ β a φ z)
  simp_rw [htsum_eq] at hray₁ harc
  have hcomb := ((hray₁.sub hray₂).add (harc.mul_left Complex.I)).mul_left
    (2 * (π : ℂ) * Complex.I)⁻¹
  refine (hasSum_wrightPhi hδ β z).unique ((hcomb.congr_fun fun k ↦ ?_).trans_eq ?_)
  · rw [wrightPhi_term_eq_hankel hφ₁ hφ₂ δ β a z k, Complex.hankelLogPolarIntegral_def,
      intervalIntegral.integral_of_le hle]
  · rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]

/-- Specialization of `wrightPhi_eq_hankelLogPolarIntegral` to negative parameter $\delta = -\xi$
with $\xi < 1$. -/
theorem wrightPhi_neg_eq_hankelLogPolarIntegral {ξ φ : ℝ} (hξ₁ : ξ < 1)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (β a : ℝ) (z : ℂ) :
    wrightPhi (-ξ) β z = (2 * (π : ℂ) * Complex.I)⁻¹ *
      Complex.hankelLogPolarIntegral a φ (fun w ↦
        Complex.exp (Complex.exp w + z * Complex.exp ((ξ : ℂ) * w) + (1 - (β : ℂ)) * w)) := by
  rw [wrightPhi_eq_hankelLogPolarIntegral (by linarith) hφ₁ hφ₂ β a z]
  congr 2; ext w; rw [Complex.ofReal_neg, neg_neg]

/-! ### Divergence of the Wright Power Series for `δ = -α` with `α ∈ (1, 2)` -/

private lemma inv_gamma_eq_sin_div_pi_mul_gamma_one_sub {s : ℝ} (hs : s < 1) :
    (Real.Gamma s)⁻¹ = Real.sin (π * s) / π * Real.Gamma (1 - s) := by
  have hG1 : 0 < Real.Gamma (1 - s) := Real.Gamma_pos_of_pos (by linarith)
  have hrefl := Real.Gamma_mul_Gamma_one_sub s
  by_cases hsin : Real.sin (π * s) = 0
  · rw [hsin, div_zero] at hrefl
    rcases mul_eq_zero.mp hrefl with hGs | hG1_zero
    · simp [hGs, hsin]
    · exact absurd hG1_zero hG1.ne'
  · have hGs_ne : Real.Gamma s ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hrefl; exact div_ne_zero Real.pi_ne_zero hsin hrefl.symm
    rw [eq_div_iff hsin] at hrefl
    field_simp [hGs_ne, Real.pi_ne_zero]; linear_combination hrefl.symm

private lemma gamma_mul_gamma_le_gamma_add {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Real.Gamma a * Real.Gamma b ≤ Real.Gamma (a + b) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha0) (by simpa using hb0)
  have hnorm := congrArg norm hbeta
  rw [norm_mul, norm_mul, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    show (a : ℂ) + (b : ℂ) = ((a + b : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos ha0).le,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos hb0).le,
    Real.norm_of_nonneg (Real.Gamma_pos_of_pos (add_pos ha0 hb0)).le] at hnorm
  have hbeta_le : ‖Complex.betaIntegral (a : ℂ) (b : ℂ)‖ ≤ 1 := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine (norm_setIntegral_le_of_norm_le_const (C := 1) measure_Ioo_lt_top fun x hx ↦ ?_).trans
      (by simp)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hx.2])]
    rw [show ((a : ℂ) - 1).re = a - 1 by simp, show ((b : ℂ) - 1).re = b - 1 by simp]
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by linarith))).trans
      (Real.rpow_le_one hx.1.le hx.2.le (by linarith))
  nlinarith [Real.Gamma_pos_of_pos (add_pos ha0 hb0)]

private lemma abs_sin_pi_mul_lt_imp_exists_int {x ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hsin : |Real.sin (π * x)| < Real.sin (π * ε)) : ∃ n : ℤ, |x - (n : ℝ)| < ε := by
  let n : ℤ := ⌊x + 1 / 2⌋
  refine ⟨n, ?_⟩
  have habs_le : |x - (n : ℝ)| ≤ 1 / 2 := abs_le.mpr
    ⟨by dsimp only [n]; linarith [Int.floor_le (x + 1 / 2)],
      by dsimp only [n]; linarith [Int.lt_floor_add_one (x + 1 / 2)]⟩
  have hshift : |Real.sin (π * x)| = Real.sin (π * |x - (n : ℝ)|) := by
    rw [show π * x = π * (x - (n : ℝ)) + (n : ℝ) * π by ring, Real.sin_add_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hle_pi : π * |x - (n : ℝ)| ≤ π := by nlinarith [Real.pi_pos]
    rcases le_total 0 (x - (n : ℝ)) with hnn | hnp
    · rw [abs_of_nonneg hnn] at hle_pi ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi)
    · rw [show π * (x - (n : ℝ)) = -(π * |x - (n : ℝ)|) by rw [abs_of_nonpos hnp]; ring,
        Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle_pi)
  rw [hshift] at hsin
  by_contra hge; push Not at hge
  have hpiε : 0 < π * ε := mul_pos Real.pi_pos hε₀
  linarith [Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hge Real.pi_pos.le)]

private lemma exists_pair_sin_pi_lb {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2) (β : ℝ) (k : ℕ) :
    ∃ j : ℕ, (j = k ∨ j = k + 1) ∧
      Real.sin (π * (min (α - 1) (2 - α) / 3)) ≤ |Real.sin (π * (β - α * (j : ℝ)))| := by
  let ε : ℝ := min (α - 1) (2 - α) / 3
  have hε₀ : 0 < ε := div_pos (lt_min (by linarith [hα.1]) (by linarith [hα.2])) (by norm_num)
  have hε₁ : ε < 1 / 2 := by
    have hmin : min (α - 1) (2 - α) ≤ α - 1 := min_le_left _ _; dsimp only [ε]; linarith [hα.2]
  by_contra hall; push Not at hall
  obtain ⟨n₁, hn₁⟩ := abs_sin_pi_mul_lt_imp_exists_int hε₀ hε₁ (hall k (Or.inl rfl))
  obtain ⟨n₂, hn₂⟩ := abs_sin_pi_mul_lt_imp_exists_int hε₀ hε₁ (hall (k + 1) (Or.inr rfl))
  have hdiff : |α - ((n₁ - n₂ : ℤ) : ℝ)| < 2 * ε := by
    rw [show α - ((n₁ - n₂ : ℤ) : ℝ) =
      (β - α * (k : ℝ) - (n₁ : ℝ)) - (β - α * ((k + 1 : ℕ) : ℝ) - (n₂ : ℝ)) by push_cast; ring]
    exact (abs_sub _ _).trans_lt (by linarith)
  rcases le_or_gt (n₁ - n₂) 1 with hm | hm
  · have hm' : ((n₁ - n₂ : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hm
    have hmin : min (α - 1) (2 - α) ≤ α - 1 := min_le_left _ _
    dsimp only [ε] at hdiff ⊢; linarith [hα.1, hα.2, le_abs_self (α - ((n₁ - n₂ : ℤ) : ℝ))]
  · have hm2 : (2 : ℝ) ≤ ((n₁ - n₂ : ℤ) : ℝ) := by exact_mod_cast (show 2 ≤ n₁ - n₂ by omega)
    have hmin : min (α - 1) (2 - α) ≤ 2 - α := min_le_right _ _
    dsimp only [ε] at hdiff ⊢; linarith [hα.1, hα.2, neg_le_abs (α - ((n₁ - n₂ : ℤ) : ℝ))]

/-- For every $\alpha \in (1, 2)$, $\beta \in \mathbb{R}$, and nonzero $z \in \mathbb{C}$, the
Wright series with parameter $\delta = -\alpha < -1$ is not summable. -/
theorem not_summable_wrightPhi_term_of_alpha_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2)
    (β : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable fun k : ℕ ↦
      z ^ k / ((k.factorial : ℂ) * Complex.Gamma ((β : ℂ) + ((-α : ℝ) : ℂ) * (k : ℂ))) := by
  intro hsum
  let ε : ℝ := min (α - 1) (2 - α) / 3
  have hε₀ : 0 < ε := div_pos (lt_min (by linarith [hα.1]) (by linarith [hα.2])) (by norm_num)
  have hε₁ : ε < 1 / 2 := by
    have hmin : min (α - 1) (2 - α) ≤ α - 1 := min_le_left _ _; dsimp only [ε]; linarith [hα.2]
  let c₀ : ℝ := Real.sin (π * ε) / π
  have hc₀ : 0 < c₀ := div_pos
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])) Real.pi_pos
  let δ₀ : ℝ := α - 1
  have hδ₀ : 0 < δ₀ := by dsimp only [δ₀]; linarith [hα.1]
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv_sum := Complex.summable_pow_div_norm_Gamma (α := (δ₀ : ℂ)) (by simpa using hδ₀)
    (-β : ℂ) (R := ‖z‖⁻¹) (by positivity)
  have hlin_tend : Tendsto (fun j : ℕ ↦ δ₀ * (j : ℝ) - β) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop' hδ₀).atTop_add tendsto_const_nhds
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    (hinv_sum.tendsto_atTop_zero.eventually (gt_mem_nhds hc₀)).and (hlin_tend.eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hsum.norm.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨j, hjk, hj_sin⟩ := exists_pair_sin_pi_lb hα β (max N₁ N₂)
  have hkj : max N₁ N₂ ≤ j := by rcases hjk with rfl | rfl <;> omega
  obtain ⟨hj_inv, hj_ge1⟩ := hN₁ j ((le_max_left N₁ N₂).trans hkj)
  have hj_lt1 := hN₂ j ((le_max_right N₁ N₂).trans hkj)
  have hs_lt1 : β - α * (j : ℝ) < 1 := by
    have h1 : 1 ≤ δ₀ * (j : ℝ) - β := hj_ge1
    dsimp only [δ₀] at h1; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hG_inv : |(Real.Gamma (β - α * (j : ℝ)))⁻¹| =
      |Real.sin (π * (β - α * (j : ℝ)))| / π * Real.Gamma (1 - (β - α * (j : ℝ))) := by
    rw [inv_gamma_eq_sin_div_pi_mul_gamma_one_sub hs_lt1, abs_mul, abs_div,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
  have hfac_le : (j.factorial : ℝ) * Real.Gamma (δ₀ * (j : ℝ) - β) ≤
      Real.Gamma (1 - (β - α * (j : ℝ))) := by
    rw [← Real.Gamma_nat_eq_factorial,
      ← show ((j : ℝ) + 1) + (δ₀ * (j : ℝ) - β) = 1 - (β - α * (j : ℝ)) by dsimp only [δ₀]; ring]
    exact gamma_mul_gamma_le_gamma_add (by linarith [Nat.cast_nonneg (α := ℝ) j]) hj_ge1
  have hGδ_pos : 0 < Real.Gamma (δ₀ * (j : ℝ) - β) := Real.Gamma_pos_of_pos (by linarith)
  rw [show ‖Complex.Gamma ((δ₀ : ℂ) * (j : ℂ) + (-β : ℂ))‖ = Real.Gamma (δ₀ * (j : ℝ) - β) by
    rw [show (δ₀ : ℂ) * (j : ℂ) + (-β : ℂ) = ((δ₀ * (j : ℝ) - β : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGδ_pos.le]] at hj_inv
  have hprod_ge : 1 ≤ c₀ * (‖z‖ ^ j * Real.Gamma (δ₀ * (j : ℝ) - β)) := by
    have h2 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hGδ_pos).mp hj_inv).le
      (pow_nonneg hnorm_pos.le j)
    have hcancel : ‖z‖ ^ j * (‖z‖⁻¹) ^ j = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hnorm_pos.ne', one_pow]
    linarith
  have hterm_ge : 1 ≤
      ‖z ^ j / ((j.factorial : ℂ) * Complex.Gamma ((β : ℂ) + ((-α : ℝ) : ℂ) * (j : ℂ)))‖ := by
    rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      show ‖Complex.Gamma ((β : ℂ) + ((-α : ℝ) : ℂ) * (j : ℂ))‖ =
        |Real.Gamma (β - α * (j : ℝ))| by
        rw [show (β : ℂ) + ((-α : ℝ) : ℂ) * (j : ℂ) = ((β - α * (j : ℝ) : ℝ) : ℂ) by
          push_cast; ring, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs],
      div_mul_eq_div_div, div_eq_mul_inv, ← abs_inv, hG_inv]
    have hc₀_le : c₀ ≤ |Real.sin (π * (β - α * (j : ℝ)))| / π :=
      div_le_div_of_nonneg_right hj_sin Real.pi_pos.le
    have hratio : Real.Gamma (δ₀ * (j : ℝ) - β) ≤
        Real.Gamma (1 - (β - α * (j : ℝ))) / (j.factorial : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr j.factorial_pos)).mpr (by linarith)
    calc 1 ≤ c₀ * (‖z‖ ^ j * Real.Gamma (δ₀ * (j : ℝ) - β)) := hprod_ge
      _ ≤ (|Real.sin (π * (β - α * (j : ℝ)))| / π) *
            (‖z‖ ^ j * (Real.Gamma (1 - (β - α * (j : ℝ))) / (j.factorial : ℝ))) :=
          mul_le_mul hc₀_le (mul_le_mul_of_nonneg_left hratio (by positivity))
            (by positivity) (by positivity)
      _ = ‖z‖ ^ j / (j.factorial : ℝ) *
            (|Real.sin (π * (β - α * (j : ℝ)))| / π * Real.Gamma (1 - (β - α * (j : ℝ)))) := by
          ring
  linarith

/-- Real counterpart of `not_summable_wrightPhi_term_of_alpha_mem_Ioo`: for every $\alpha \in
(1, 2)$, $\beta \in \mathbb{R}$, and $x \ne 0$, the real Wright series at $\delta = -\alpha$ is not
summable. -/
theorem not_summable_realWrightPhi_term_of_alpha_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2)
    (β : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ¬ Summable fun k : ℕ ↦ x ^ k / ((k.factorial : ℝ) * Real.Gamma (β - α * (k : ℝ))) := by
  intro hsum
  refine not_summable_wrightPhi_term_of_alpha_mem_Ioo hα β (Complex.ofReal_ne_zero.mpr hx) ?_
  refine (Complex.hasSum_ofReal.mpr hsum.hasSum).summable.congr fun k ↦ ?_
  simpa [sub_eq_add_neg, neg_mul] using ofReal_wrightPhi_term (-α) β x k

/-- For every $\alpha \in (1, 2)$, $\beta \in \mathbb{R}$, and $s, t > 0$, the Wright power series
for $\phi(-\alpha, \beta; -s / t^\alpha)$ diverges. -/
theorem not_summable_pskhuKernel_series_of_alpha_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2)
    (β : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ¬ Summable fun k : ℕ ↦
      (-s / t ^ α) ^ k / ((k.factorial : ℝ) * Real.Gamma (β - α * (k : ℝ))) :=
  not_summable_realWrightPhi_term_of_alpha_mem_Ioo hα β
    (div_ne_zero (neg_ne_zero.mpr hs.ne') (Real.rpow_pos_of_pos ht α).ne')

/-- Concrete witness at $\alpha = 3 / 2 \in (1, 2)$ and $\beta = 1 - \alpha = -1 / 2$: for every
nonzero $x \in \mathbb{R}$, the Wright series for $\phi(-3 / 2, -1 / 2; x)$ diverges. -/
theorem not_summable_realWrightPhi_term_three_halves {x : ℝ} (hx : x ≠ 0) :
    (3 / 2 : ℝ) ∈ Set.Ioo (1 : ℝ) 2 ∧
      ¬ Summable fun k : ℕ ↦
        x ^ k / ((k.factorial : ℝ) * Real.Gamma ((1 - 3 / 2 : ℝ) - (3 / 2 : ℝ) * (k : ℝ))) :=
  ⟨⟨by norm_num, by norm_num⟩,
    not_summable_realWrightPhi_term_of_alpha_mem_Ioo ⟨by norm_num, by norm_num⟩ (1 - 3 / 2) hx⟩

/-! ### Super-Exponential Negative-Axis Decay for `0 < ξ < 1` -/

private noncomputable def pskhuHankelAngle (ξ : ℝ) : ℝ := (π / 2 + min π (π / (2 * ξ))) / 2

private lemma pskhuHankelAngle_bounds {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) :
    π / 2 < pskhuHankelAngle ξ ∧ pskhuHankelAngle ξ < π ∧
      0 < ξ * pskhuHankelAngle ξ ∧ ξ * pskhuHankelAngle ξ < π / 2 := by
  have hpi2ξ : π / 2 < π / (2 * ξ) := by
    rw [div_lt_div_iff₀ two_pos (by positivity)]; nlinarith [Real.pi_pos]
  have hmin_gt : π / 2 < min π (π / (2 * ξ)) := lt_min (by linarith [Real.pi_pos]) hpi2ξ
  have hφ₁ : π / 2 < pskhuHankelAngle ξ := by dsimp only [pskhuHankelAngle]; linarith
  have hφ_lt_min : pskhuHankelAngle ξ < min π (π / (2 * ξ)) := by
    dsimp only [pskhuHankelAngle]; linarith
  have hφ_xi := (lt_div_iff₀ (by positivity : 0 < 2 * ξ)).mp (hφ_lt_min.trans_le (min_le_right _ _))
  exact ⟨hφ₁, hφ_lt_min.trans_le (min_le_left _ _), mul_pos hξ₀ (by linarith [Real.pi_pos]),
    by linarith⟩

private lemma lin_sub_mul_exp_le {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) {a : ℝ} (ha : 0 ≤ a) :
    M * a - δ * Real.exp a ≤ (M + 1) * Real.log ((M + 1) / δ) := by
  let A : ℝ := M + 1
  have hA : 0 < A := by dsimp only [A]; linarith
  have hexp := Real.add_one_le_exp (a - Real.log (A / δ))
  rw [Real.exp_sub, Real.exp_log (div_pos hA hδ), div_div_eq_mul_div] at hexp
  have hmul := (le_div_iff₀ hA).mp hexp
  have hMa : M * a ≤ A * a := by dsimp only [A]; nlinarith
  dsimp only [A] at hmul hMa; linarith

private lemma norm_pskhuHankelKernel_le {ξ φ β u v θ : ℝ} (hξ₀ : 0 < ξ)
    (hξφ : ξ * φ < π / 2) (hu : 0 ≤ u) (hθ : |θ| ≤ φ) :
    ‖Complex.exp (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) +
        (-(u : ℂ)) * Complex.exp ((ξ : ℂ) * ((v : ℂ) + (θ : ℂ) * Complex.I)) +
        (1 - (β : ℂ)) * ((v : ℂ) + (θ : ℂ) * Complex.I))‖ ≤
      Real.exp (Real.exp v * Real.cos θ - u * Real.cos (ξ * φ) * Real.exp (ξ * v) +
        (1 - β) * v) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hlin : ((1 - (β : ℂ)) * ((v : ℂ) + (θ : ℂ) * Complex.I)).re = (1 - β) * v := by
    simp [Complex.mul_re]
  rw [Complex.add_re, Complex.add_re, re_exp_ofReal_add_mul_I, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
    re_exp_mul_ofReal_add_mul_I, hlin]
  have hcos : Real.cos (ξ * φ) ≤ Real.cos (ξ * θ) := by
    rw [← Real.cos_abs (ξ * θ)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_mul, abs_of_pos hξ₀]; exact mul_le_mul_of_nonneg_left hθ hξ₀.le
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos hu)
    (Real.exp_pos (ξ * v)).le
  linarith

/-- Super-exponential negative-axis decay of the Wright function for $0 < \xi < 1$ and $\beta \in
\mathbb{R}$: there exist constants $C > 0$ and $c > 0$ such that for all $u \ge 0$,
$$|\phi(-\xi, \beta; -u)| \le C \exp\!\bigl(-c\,u^{1 / (1 - \xi)}\bigr).$$ -/
theorem exists_abs_realWrightPhi_neg_le_exp {ξ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (β : ℝ) :
    ∃ C > 0, ∃ c > 0, ∀ u : ℝ, 0 ≤ u →
      |realWrightPhi (-ξ) β (-u)| ≤ C * Real.exp (-c * u ^ ((1 - ξ)⁻¹)) := by
  let φ : ℝ := pskhuHankelAngle ξ
  obtain ⟨hφ₁, hφ₂, _, hξφ₁⟩ := pskhuHankelAngle_bounds hξ₀ hξ₁
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have h1ξ : 0 < 1 - ξ := by linarith
  let κ₁ : ℝ := -Real.cos φ
  have hκ₁ : 0 < κ₁ := neg_pos.mpr (cos_neg_of_mem_Ioo_pi_div_two_pi hφ₁ hφ₂)
  let κ₂ : ℝ := Real.cos (ξ * φ)
  have hκ₂ : 0 < κ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hξ₀ hφ_pos], hξφ₁⟩
  let M : ℝ := |1 - β|
  let B_arc : ℝ := (M + 1) * Real.log ((M + 1) / (1 / 2))
  have hint_ray0 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(κ₁ / 2) * Real.exp v + M * v))
      (Set.Ioi 0) := by
    simpa [zero_mul, add_zero] using integrableOn_wrightHankelMajorant (δ := 0) (κ := -(κ₁ / 2))
      (by norm_num) (by linarith [hκ₁]) 0 M 0
  let I₀ : ℝ := ∫ v in Set.Ioi (0 : ℝ), Real.exp (-(κ₁ / 2) * Real.exp v + M * v)
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let κ₀ : ℝ := min (1 / 2) (κ₁ / 2)
  have hκ₀ : 0 < κ₀ := lt_min (by norm_num) (by positivity)
  let c₁ : ℝ := (κ₂ / 2) ^ ((1 - ξ)⁻¹)
  let c : ℝ := κ₀ * c₁
  have hc : 0 < c := mul_pos hκ₀ (Real.rpow_pos_of_pos (by positivity) _)
  let C_hi : ℝ := (2 * π)⁻¹ * (2 * I₀ + 2 * φ * Real.exp B_arc) + 1
  have hC_hi_pos : 0 < C_hi := by dsimp only [C_hi]; positivity
  let U₀ : ℝ := 2 / κ₂
  have hcont : ContinuousOn (fun u : ℝ ↦
      |realWrightPhi (-ξ) β (-u)| * Real.exp (c * u ^ ((1 - ξ)⁻¹))) (Set.Icc 0 U₀) :=
    (((contDiff_realWrightPhi (δ := -ξ) (by linarith) β).continuous.comp
      continuous_neg).abs.continuousOn).mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (inv_nonneg.mpr h1ξ.le))))
  obtain ⟨C_lo, hC_lo⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C : ℝ := max C_hi (max C_lo 0 + 1)
  refine ⟨C, lt_of_lt_of_le hC_hi_pos (le_max_left _ _), c, hc, fun u hu ↦ ?_⟩
  rcases le_or_gt u U₀ with hu_lo | hu_hi
  · have hbd := hC_lo u ⟨hu, hu_lo⟩
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)] at hbd
    have hC_le : C_lo ≤ C := (le_max_left C_lo 0).trans
      ((by linarith : max C_lo 0 ≤ max C_lo 0 + 1).trans (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_right (hbd.trans hC_le)
      (Real.exp_pos (-c * u ^ ((1 - ξ)⁻¹))).le
    rwa [mul_assoc, ← Real.exp_add,
      show c * u ^ ((1 - ξ)⁻¹) + -c * u ^ ((1 - ξ)⁻¹) = 0 by ring, Real.exp_zero, mul_one] at hmul
  · have hku : 1 < (κ₂ / 2) * u := by
      have h1 : U₀ < u := hu_hi; dsimp only [U₀] at h1; linarith [(div_lt_iff₀ hκ₂).mp h1]
    let a : ℝ := (1 - ξ)⁻¹ * Real.log ((κ₂ / 2) * u)
    have ha_pos : 0 < a := mul_pos (inv_pos.mpr h1ξ) (Real.log_pos hku)
    have hexp_1ξ : Real.exp ((1 - ξ) * a) = (κ₂ / 2) * u := by
      dsimp only [a]; rw [← mul_assoc, mul_inv_cancel₀ h1ξ.ne', one_mul, Real.exp_log (by linarith)]
    have hexp_a : Real.exp a = c₁ * u ^ ((1 - ξ)⁻¹) := by
      dsimp only [a, c₁]
      rw [← Real.mul_rpow (by positivity) hu, Real.rpow_def_of_pos (by linarith), mul_comm]
    have h_uκ₂ : u * κ₂ * Real.exp (ξ * a) = 2 * Real.exp a := by
      rw [show u * κ₂ = 2 * Real.exp ((1 - ξ) * a) by linarith [hexp_1ξ], mul_assoc, ← Real.exp_add]
      congr 2; ring
    let H : ℂ → ℂ := fun w ↦
      Complex.exp (Complex.exp w + (-(u : ℂ)) * Complex.exp ((ξ : ℂ) * w) + (1 - (β : ℂ)) * w)
    have habs_le_norm : |realWrightPhi (-ξ) β (-u)| ≤ ‖wrightPhi (-ξ) β (-(u : ℂ))‖ := by
      rw [realWrightPhi_def, Complex.ofReal_neg]; exact Complex.abs_re_le_norm _
    have harc_bd : (∫ θ in Set.Ioc (-φ) φ, ‖H ((a : ℂ) + (θ : ℂ) * Complex.I)‖) ≤
        2 * φ * Real.exp B_arc * Real.exp (-κ₀ * Real.exp a) := by
      have hle : -φ ≤ φ := by linarith
      rw [← intervalIntegral.integral_of_le hle]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := -φ) (b := φ) (C := Real.exp B_arc * Real.exp (-κ₀ * Real.exp a))
        (f := fun θ : ℝ ↦ ‖H ((a : ℂ) + (θ : ℂ) * Complex.I)‖) fun θ hθ ↦ ?_
      · rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ norm_nonneg _),
          sub_neg_eq_add, abs_of_pos (by linarith)] at hbd
        linarith
      · rw [uIoc_of_le hle] at hθ; rw [Real.norm_of_nonneg (norm_nonneg _)]
        refine (norm_pskhuHankelKernel_le hξ₀ hξφ₁ hu (abs_le.mpr ⟨hθ.1.le, hθ.2⟩)).trans ?_
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hcos1 := mul_le_of_le_one_right (Real.exp_pos a).le (Real.cos_le_one θ)
        have hlin_M := mul_le_mul_of_nonneg_right (le_abs_self (1 - β)) ha_pos.le
        have h_abs := lin_sub_mul_exp_le (abs_nonneg (1 - β)) (by norm_num : (0 : ℝ) < 1 / 2)
          ha_pos.le
        have hκ₀_le := mul_le_mul_of_nonneg_right (min_le_left (1 / 2) (κ₁ / 2)) (Real.exp_pos a).le
        dsimp only [κ₂] at h_uκ₂; dsimp only [M, B_arc, κ₀] at h_abs hlin_M hκ₀_le ⊢; linarith
    have hray_bd (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
        (∫ v in Set.Ioi a, ‖H ((v : ℂ) + (σ : ℂ) * Complex.I)‖) ≤
          I₀ * Real.exp (-κ₀ * Real.exp a) := by
      have hσ_abs : |σ| ≤ φ := by rcases hσ with rfl | rfl <;> simp [abs_of_pos hφ_pos]
      have hcos_σ : Real.cos σ = -κ₁ := by rcases hσ with rfl | rfl <;> simp [κ₁]
      have hpt (v : ℝ) (hv : v ∈ Set.Ioi a) :
          ‖H ((v : ℂ) + (σ : ℂ) * Complex.I)‖ ≤
            Real.exp (-κ₀ * Real.exp a) * Real.exp (-(κ₁ / 2) * Real.exp v + M * v) := by
        have hv_gt : a < v := mem_Ioi.mp hv
        refine (norm_pskhuHankelKernel_le hξ₀ hξφ₁ hu hσ_abs).trans ?_
        rw [hcos_σ, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hv_pos : 0 < v := ha_pos.trans hv_gt
        have hnonneg_u : 0 ≤ u * Real.cos (ξ * φ) * Real.exp (ξ * v) := by positivity
        have hexp_av : Real.exp a ≤ Real.exp v := Real.exp_le_exp.mpr hv_gt.le
        have hlin_v := mul_le_mul_of_nonneg_right (le_abs_self (1 - β)) hv_pos.le
        have hκ₀_le := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (κ₁ / 2))
          (Real.exp_pos a).le
        dsimp only [M, κ₀] at hlin_v hκ₀_le ⊢; nlinarith
      have hmaj_a := hint_ray0.mono_set (Set.Ioi_subset_Ioi ha_pos.le)
      have hint_lhs : IntegrableOn (fun v : ℝ ↦ ‖H ((v : ℂ) + (σ : ℂ) * Complex.I)‖)
          (Set.Ioi a) := by
        refine (hmaj_a.const_mul (Real.exp (-κ₀ * Real.exp a))).mono'
          (Continuous.aestronglyMeasurable (by dsimp only [H]; fun_prop)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v hv
      have hmono := setIntegral_mono_on hint_lhs (hmaj_a.const_mul (Real.exp (-κ₀ * Real.exp a)))
        measurableSet_Ioi hpt
      rw [integral_const_mul] at hmono
      have hsub_I₀ : (∫ v in Set.Ioi a, Real.exp (-(κ₁ / 2) * Real.exp v + M * v)) ≤ I₀ :=
        setIntegral_mono_set hint_ray0 (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hv ↦ ha_pos.trans hv)
      nlinarith [Real.exp_pos (-κ₀ * Real.exp a)]
    have hnorm_tot : ‖wrightPhi (-ξ) β (-(u : ℂ))‖ ≤ C_hi * Real.exp (-c * u ^ ((1 - ξ)⁻¹)) := by
      rw [wrightPhi_neg_eq_hankelLogPolarIntegral hξ₁ hφ₁ hφ₂ β a (-(u : ℂ)), norm_mul,
        show ‖(2 * (π : ℂ) * Complex.I)⁻¹‖ = (2 * π)⁻¹ by
          rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]]
      have hhank := (norm_hankelLogPolarIntegral_le a hφ_pos.le H).trans
        (add_le_add (add_le_add (hray_bd φ (Or.inl rfl)) (hray_bd (-φ) (Or.inr rfl))) harc_bd)
      have hmul := mul_le_mul_of_nonneg_left hhank (by positivity : 0 ≤ (2 * π)⁻¹)
      have hexp_eq : Real.exp (-κ₀ * Real.exp a) = Real.exp (-c * u ^ ((1 - ξ)⁻¹)) := by
        rw [hexp_a]; dsimp only [c]; congr 1; ring
      rw [show (2 * π)⁻¹ * ((I₀ * Real.exp (-κ₀ * Real.exp a) +
          I₀ * Real.exp (-κ₀ * Real.exp a)) +
          2 * φ * Real.exp B_arc * Real.exp (-κ₀ * Real.exp a)) =
          (2 * π)⁻¹ * (2 * I₀ + 2 * φ * Real.exp B_arc) * Real.exp (-c * u ^ ((1 - ξ)⁻¹)) by
        rw [← hexp_eq]; ring] at hmul
      dsimp only [C_hi]; linarith [Real.exp_pos (-c * u ^ ((1 - ξ)⁻¹))]
    exact habs_le_norm.trans (hnorm_tot.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))

/-! ### Strip Laplace–Gamma Identity and Pskhu–Stanković Integral Transform (`0 < ξ < 1`) -/

/-- Pskhu–Stanković integral transform
$$(P^{\xi, \beta} h)(t) = t^{\beta - 1} \int_{(0, \infty)} h(s)\,
  \phi\!\left(-\xi, \beta; -\frac{s}{t^\xi}\right) \mathrm{d}s.$$ -/
noncomputable def pskhuTransform (ξ β : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (β - 1) * ∫ s in Set.Ioi (0 : ℝ), h s * realWrightPhi (-ξ) β (-s / t ^ ξ)

/-- Definitional unfolding of `pskhuTransform`. -/
lemma pskhuTransform_def (ξ β : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    pskhuTransform ξ β h t =
      t ^ (β - 1) * ∫ s in Set.Ioi (0 : ℝ), h s * realWrightPhi (-ξ) β (-s / t ^ ξ) := rfl

private lemma ofReal_setIntegral_Ioi (g : ℝ → ℝ) :
    ((∫ r in Set.Ioi (0 : ℝ), g r : ℝ) : ℂ) = ∫ r in Set.Ioi (0 : ℝ), ((g r : ℝ) : ℂ) :=
  integral_ofReal.symm

private lemma integrableOn_rpow_mul_exp_neg_mul {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ (γ - 1) * Real.exp (-(c * r))) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun r : ℝ ↦ Real.exp (-(c * r)) * (c * r) ^ (γ - 1)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun v : ℝ ↦ Real.exp (-v) * v ^ (γ - 1)) 0 hc).mpr
      (by simpa [mul_zero] using Real.GammaIntegral_convergent hγ)
  refine IntegrableOn.congr_fun (h1.const_mul (c ^ (-(γ - 1)))) (fun r hr ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hc.le (mem_Ioi.mp hr).le]
  have hc_pow : c ^ (-(γ - 1)) * c ^ (γ - 1) = 1 := by
    rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
  linear_combination (r ^ (γ - 1) * Real.exp (-(c * r))) * hc_pow

private lemma integrableOn_rpow_mul_exp_neg_mul_rpow_ge_one {p q c : ℝ} (hp : 1 ≤ p)
    (hq : -1 < q) (hc : 0 < c) :
    IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-c * r ^ p)) (Set.Ioi 0) := by
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-c * r ^ p)) (Set.Ioc 0 1) := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hq)).mono'
      ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (mem_Ioc.mp hr).1.ne').mul
        (Continuous.continuousOn (Real.continuous_exp.comp
          (continuous_const.mul (Real.continuous_rpow_const (by linarith)))))
        |>.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := (mem_Ioc.mp hr).1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 q),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hr0 q).le
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_pos_of_pos hr0 p]))
  have hIoi : IntegrableOn (fun r : ℝ ↦ r ^ q * Real.exp (-c * r ^ p)) (Set.Ioi 1) := by
    let m : ℝ := max q 0 + 1
    refine ((integrableOn_rpow_mul_exp_neg_mul (by positivity : 0 < m) hc).mono_set
      (Set.Ioi_subset_Ioi zero_le_one)).mono'
      ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦
        Or.inl (zero_lt_one.trans (mem_Ioi.mp hr)).ne').mul
        (Continuous.continuousOn (Real.continuous_exp.comp
          (continuous_const.mul (Real.continuous_rpow_const (by linarith)))))
        |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr1 : 1 < r := mem_Ioi.mp hr
    have hr0 : 0 < r := zero_lt_one.trans hr1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 q),
      abs_of_pos (Real.exp_pos _)]
    have hq_le : r ^ q ≤ r ^ (m - 1) := by
      dsimp only [m]; rw [add_sub_cancel_right]
      exact Real.rpow_le_rpow_of_exponent_le hr1.le (le_max_left q 0)
    have hp_ge : r ≤ r ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1.le hp
    exact mul_le_mul hq_le (Real.exp_le_exp.mpr (by nlinarith))
      (Real.exp_pos _).le (Real.rpow_pos_of_pos hr0 _).le
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hIoc.union hIoi

private lemma integrableOn_cpow_mul_cexp_neg_mul {γ : ℝ} (hγ : 0 < γ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun r : ℝ ↦ ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * z)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul hγ hz).mono'
    (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hr).le _),
    Complex.norm_exp, show (-(r : ℂ) * z).re = -(z.re * r) by simp [Complex.mul_re]; ring]

private lemma differentiableOn_laplaceGamma_rightHalfPlane {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ r in Set.Ioi (0 : ℝ), ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * z))
      {z : ℂ | 0 < z.re} := by
  intro z₀ (hz₀ : 0 < z₀.re)
  let δ : ℝ := z₀.re / 2
  have hδ : 0 < δ := half_pos hz₀
  have hball_re : ∀ z ∈ Metric.ball z₀ δ, δ < z.re := fun z hz ↦ by
    have h1 : |z.re - z₀.re| < δ :=
      (show |z.re - z₀.re| ≤ ‖z - z₀‖ by simpa using Complex.abs_re_le_norm (z - z₀)).trans_lt
        (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have h2 := (abs_lt.mp h1).1; dsimp only [δ] at h2 ⊢; linarith
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z r ↦ ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * z))
    (F' := fun z r ↦ ((r ^ (γ - 1) : ℝ) : ℂ) * (-(r : ℂ) * Complex.exp (-(r : ℂ) * z)))
    (bound := fun r : ℝ ↦ r ^ ((γ + 1) - 1) * Real.exp (-(δ * r))) (Metric.ball_mem_nhds z₀ hδ)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hδ) fun z hz ↦
      (integrableOn_cpow_mul_cexp_neg_mul hγ (hδ.trans (hball_re z hz))).aestronglyMeasurable)
    (integrableOn_cpow_mul_cexp_neg_mul hγ hz₀)
    (((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.rpow_const fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).mul
      (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr z hz
      have hr0 : 0 < r := mem_Ioi.mp hr
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _), Real.norm_of_nonneg hr0.le,
        Complex.norm_exp, ← mul_assoc, show r ^ (γ - 1) * r = r ^ ((γ + 1) - 1) by
          rw [← Real.rpow_add_one hr0.ne']; congr 1; ring]
      have hre : (-(r : ℂ) * z).re ≤ -(δ * r) := by
        rw [show (-(r : ℂ) * z).re = -(z.re * r) by simp [Complex.mul_re]; ring]
        nlinarith [hball_re z hz]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (Real.rpow_nonneg hr0.le _))
    (integrableOn_rpow_mul_exp_neg_mul (by linarith) hδ)
    (Eventually.of_forall fun r z _ ↦
      (((hasDerivAt_id z).const_mul (-(r : ℂ))).cexp.congr_deriv
        (by dsimp only [id]; ring)).const_mul ((r ^ (γ - 1) : ℝ) : ℂ))
  exact hdiff.2.differentiableAt.differentiableWithinAt

private lemma integral_rpow_mul_cexp_neg_cexp_strip {γ : ℝ} (hγ : 0 < γ) {ζ : ℂ}
    (hζ : |ζ.im| < π / 2) :
    ∫ r in Set.Ioi (0 : ℝ), ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.exp ζ) =
      Complex.Gamma (γ : ℂ) * Complex.exp (-(γ : ℂ) * ζ) := by
  let S : Set ℂ := {w : ℂ | |w.im| < π / 2}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    have heq : S = Complex.imCLM.toLinearMap ⁻¹' Set.Ioo (-(π / 2)) (π / 2) := by
      ext w; simp [S, abs_lt]
    rw [heq]; exact (convex_Ioo (-(π / 2)) (π / 2)).linear_preimage Complex.imCLM.toLinearMap
  have hexp_maps : Set.MapsTo Complex.exp S {z : ℂ | 0 < z.re} := fun w hw ↦ by
    change 0 < (Complex.exp w).re; rw [Complex.exp_re]
    exact mul_pos (Real.exp_pos w.re) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hw))
  let f : ℂ → ℂ := fun w ↦
    ∫ r in Set.Ioi (0 : ℝ), ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.exp w)
  let g : ℂ → ℂ := fun w ↦ Complex.Gamma (γ : ℂ) * Complex.exp (-(γ : ℂ) * w)
  have hf : AnalyticOnNhd ℂ f S :=
    ((differentiableOn_laplaceGamma_rightHalfPlane hγ).comp
      Complex.differentiable_exp.differentiableOn hexp_maps).analyticOnNhd hS_open
  have hg : AnalyticOnNhd ℂ g S :=
    (Differentiable.differentiableOn (by fun_prop)).analyticOnNhd hS_open
  have hreal (x : ℝ) : f (x : ℂ) = g (x : ℂ) := by
    dsimp only [f, g]
    have hcongr : (∫ r in Set.Ioi (0 : ℝ),
        ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.exp (x : ℂ))) =
        ((∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * Real.exp (-(Real.exp x * r)) : ℝ) : ℂ) := by
      rw [ofReal_setIntegral_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      exact congrArg (((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp ·) (by ring)
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ (Real.exp_pos x),
      one_div, Real.inv_rpow (Real.exp_pos x).le, ← Real.rpow_neg (Real.exp_pos x).le,
      Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp, Complex.ofReal_mul,
      Complex.ofReal_exp, ← Complex.Gamma_ofReal, mul_comm]
    exact congrArg (Complex.Gamma (γ : ℂ) * Complex.exp ·) (by push_cast; ring)
  have h0S : (0 : ℂ) ∈ S := by simp [S, Real.pi_pos]
  have hclos : (0 : ℂ) ∈ closure ({w : ℂ | f w = g w} \ {(0 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n ↦ ⟨hreal _, ?_⟩, ?_⟩
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.zero_re] at hre
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact hf.eqOn_of_preconnected_of_mem_closure hg hS_conv.isPreconnected h0S hclos hζ

private lemma integrable_pskhuFubini_piece {ξ φ γ : ℝ} (hξ₀ : 0 < ξ) (hφ : 0 < φ)
    (hξφ : ξ * φ < π / 2) (β : ℝ) (hγ : 0 < γ) {S : Set ℝ} (hS : MeasurableSet S)
    {v θ : ℝ → ℝ} (hv : Continuous v) (hθ : Continuous θ) (hv0 : ∀ y ∈ S, 0 ≤ v y)
    (hθφ : ∀ y ∈ S, |θ y| ≤ φ) {g : ℝ → ℝ} (hg : IntegrableOn g S)
    (hdom : ∀ y ∈ S, Real.exp (Real.exp (v y) * Real.cos (θ y) + (1 - β) * v y) ≤ g y) :
    Integrable (Function.uncurry fun r y : ℝ ↦ ((r ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.exp ((v y : ℂ) + (θ y : ℂ) * Complex.I) +
        (-(r : ℂ)) * Complex.exp ((ξ : ℂ) * ((v y : ℂ) + (θ y : ℂ) * Complex.I)) +
        (1 - (β : ℂ)) * ((v y : ℂ) + (θ y : ℂ) * Complex.I)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict S)) := by
  have hκ₂ : 0 < Real.cos (ξ * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hξ₀ hφ], hξφ⟩
  have hf₁ : Integrable (fun r : ℝ ↦ r ^ (γ - 1) * Real.exp (-(Real.cos (ξ * φ) * r)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := integrableOn_rpow_mul_exp_neg_mul hγ hκ₂
  have hmeas : AEStronglyMeasurable (Function.uncurry fun r y : ℝ ↦ ((r ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.exp ((v y : ℂ) + (θ y : ℂ) * Complex.I) +
        (-(r : ℂ)) * Complex.exp ((ξ : ℂ) * ((v y : ℂ) + (θ y : ℂ) * Complex.I)) +
        (1 - (β : ℂ)) * ((v y : ℂ) + (θ y : ℂ) * Complex.I)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have hc1 : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 ^ (γ - 1) : ℝ) : ℂ)) (Set.Ioi (0 : ℝ) ×ˢ S) :=
      Complex.continuous_ofReal.comp_continuousOn <|
        (continuous_fst.continuousOn (s := Set.Ioi (0 : ℝ) ×ˢ S)).rpow_const
          fun p hp ↦ Or.inl (mem_Ioi.mp hp.1).ne'
    have hc2 : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.exp ((v p.2 : ℂ) + (θ p.2 : ℂ) * Complex.I) +
          (-(p.1 : ℂ)) * Complex.exp ((ξ : ℂ) * ((v p.2 : ℂ) + (θ p.2 : ℂ) * Complex.I)) +
          (1 - (β : ℂ)) * ((v p.2 : ℂ) + (θ p.2 : ℂ) * Complex.I))) := by fun_prop
    exact (hc1.mul hc2.continuousOn).aestronglyMeasurable (measurableSet_Ioi.prod hS)
  refine (hf₁.mul_prod hg).mono' hmeas ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hS)] with p hp
  have hr : 0 < p.1 := mem_Ioi.mp hp.1
  have hv_nn : 0 ≤ v p.2 := hv0 p.2 hp.2
  dsimp only [Function.uncurry]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  have hbd := norm_pskhuHankelKernel_le hξ₀ hξφ hr.le (hθφ p.2 hp.2) (v := v p.2) (β := β)
  have hsub : p.1 * Real.cos (ξ * φ) * 1 ≤ p.1 * Real.cos (ξ * φ) * Real.exp (ξ * v p.2) :=
    mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) (by positivity)
  have hexp_le : Real.exp (Real.exp (v p.2) * Real.cos (θ p.2) -
      p.1 * Real.cos (ξ * φ) * Real.exp (ξ * v p.2) + (1 - β) * v p.2) ≤
      Real.exp (-(Real.cos (ξ * φ) * p.1)) * g p.2 := by
    refine (Real.exp_le_exp.mpr (show Real.exp (v p.2) * Real.cos (θ p.2) -
        p.1 * Real.cos (ξ * φ) * Real.exp (ξ * v p.2) + (1 - β) * v p.2 ≤
        -(Real.cos (ξ * φ) * p.1) + (Real.exp (v p.2) * Real.cos (θ p.2) + (1 - β) * v p.2) by
      linarith)).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hdom p.2 hp.2) (Real.exp_pos _).le
  calc p.1 ^ (γ - 1) * ‖Complex.exp _‖
      ≤ p.1 ^ (γ - 1) * (Real.exp (-(Real.cos (ξ * φ) * p.1)) * g p.2) :=
        mul_le_mul_of_nonneg_left (hbd.trans hexp_le) (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

private lemma integrable_pskhuFubini_ray {ξ φ γ : ℝ} (hξ₀ : 0 < ξ)
    (hφ₁ : π / 2 < φ) (hφ₂ : φ < π) (hξφ : ξ * φ < π / 2) (β : ℝ) (hγ : 0 < γ)
    (σ : ℝ) (hσ : σ = φ ∨ σ = -φ) :
    Integrable (Function.uncurry fun r u : ℝ ↦ ((r ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.exp ((u : ℂ) + (σ : ℂ) * Complex.I) +
        (-(r : ℂ)) * Complex.exp ((ξ : ℂ) * ((u : ℂ) + (σ : ℂ) * Complex.I)) +
        (1 - (β : ℂ)) * ((u : ℂ) + (σ : ℂ) * Complex.I)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hcos_σ : Real.cos σ = Real.cos φ := by rcases hσ with rfl | rfl <;> simp
  have hg : IntegrableOn (fun u : ℝ ↦ Real.exp (Real.cos φ * Real.exp u + (1 - β) * u))
      (Set.Ioi (0 : ℝ)) := by
    simpa [zero_mul, add_zero] using integrableOn_wrightHankelMajorant (δ := 0) (by norm_num)
      (cos_neg_of_mem_Ioo_pi_div_two_pi hφ₁ hφ₂) 0 (1 - β) 0
  exact integrable_pskhuFubini_piece hξ₀ hφ_pos hξφ β hγ measurableSet_Ioi continuous_id
    continuous_const (fun _ hu ↦ (mem_Ioi.mp hu).le)
    (fun _ _ ↦ by rcases hσ with rfl | rfl <;> simp [abs_of_pos hφ_pos]) hg
    (fun u _ ↦ le_of_eq (congrArg Real.exp (by rw [hcos_σ]; ring)))

private lemma integrable_pskhuFubini_arc {ξ φ γ : ℝ} (hξ₀ : 0 < ξ) (hφ : 0 < φ)
    (hξφ : ξ * φ < π / 2) (β : ℝ) (hγ : 0 < γ) :
    Integrable (Function.uncurry fun r θ : ℝ ↦ ((r ^ (γ - 1) : ℝ) : ℂ) *
      Complex.exp (Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) +
        (-(r : ℂ)) * Complex.exp ((ξ : ℂ) * (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) +
        (1 - (β : ℂ)) * (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (-φ) φ))) :=
  integrable_pskhuFubini_piece hξ₀ hφ hξφ β hγ measurableSet_Ioc continuous_const continuous_id
    (fun _ _ ↦ le_rfl) (fun _ hθ ↦ abs_le.mpr ⟨(mem_Ioc.mp hθ).1.le, (mem_Ioc.mp hθ).2⟩)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Real.exp 1))
    (fun θ _ ↦ Real.exp_le_exp.mpr (by
      rw [Real.exp_zero, one_mul, mul_zero, add_zero]; exact Real.cos_le_one θ))

private lemma integral_rpow_mul_realWrightPhi_neg_unit {ξ γ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1)
    (β : ℝ) (hγ : 0 < γ) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ (γ - 1) * realWrightPhi (-ξ) β (-r) =
      Real.Gamma γ / Real.Gamma (ξ * γ + β) := by
  apply Complex.ofReal_injective
  rw [ofReal_setIntegral_Ioi, setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
    rw [Complex.ofReal_mul, ofReal_realWrightPhi, Complex.ofReal_neg]]
  let φ : ℝ := pskhuHankelAngle ξ
  obtain ⟨hφ₁, hφ₂, _, hξφ₁⟩ := pskhuHankelAngle_bounds hξ₀ hξ₁
  have hφ_pos : 0 < φ := by linarith [Real.pi_pos]
  have hle : -φ ≤ φ := by linarith
  let K : ℝ → ℂ → ℂ := fun r w ↦ ((r ^ (γ - 1) : ℝ) : ℂ) *
    Complex.exp (Complex.exp w + (-(r : ℂ)) * Complex.exp ((ξ : ℂ) * w) + (1 - (β : ℂ)) * w)
  have hrep_int : (∫ r in Set.Ioi (0 : ℝ), ((r ^ (γ - 1) : ℝ) : ℂ) * wrightPhi (-ξ) β (-(r : ℂ))) =
      (2 * (π : ℂ) * Complex.I)⁻¹ * ∫ r in Set.Ioi (0 : ℝ),
        ((∫ u in Set.Ioi (0 : ℝ), K r ((u : ℂ) + (φ : ℂ) * Complex.I)) -
          (∫ u in Set.Ioi (0 : ℝ), K r ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) +
          Complex.I * ∫ θ in Set.Ioc (-φ) φ, K r (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [wrightPhi_neg_eq_hankelLogPolarIntegral hξ₁ hφ₁ hφ₂ β 0 (-(r : ℂ)), mul_left_comm,
      const_mul_hankelLogPolarIntegral, Complex.hankelLogPolarIntegral_def,
      intervalIntegral.integral_of_le hle]
    have hsub : (∫ u in Set.Ioi (0 : ℝ), K r ((u : ℂ) - (φ : ℂ) * Complex.I)) =
        ∫ u in Set.Ioi (0 : ℝ), K r ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ congrArg (K r) (by push_cast; ring)
    dsimp only [K] at hsub ⊢; rw [hsub]
  rw [hrep_int]
  have hp₁ := integrable_pskhuFubini_ray hξ₀ hφ₁ hφ₂ hξφ₁ β hγ φ (Or.inl rfl)
  have hp₂ := integrable_pskhuFubini_ray hξ₀ hφ₁ hφ₂ hξφ₁ β hγ (-φ) (Or.inr rfl)
  have hp₃ := integrable_pskhuFubini_arc hξ₀ hφ_pos hξφ₁ β hγ
  have hi₁ : Integrable (fun r : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      K r ((u : ℂ) + (φ : ℂ) * Complex.I)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hp₁.integral_prod_left
  have hi₂ : Integrable (fun r : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
      K r ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hp₂.integral_prod_left
  have hi₃ : Integrable (fun r : ℝ ↦ ∫ θ in Set.Ioc (-φ) φ,
      K r (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hp₃.integral_prod_left
  have hi₁₂ : Integrable (fun r : ℝ ↦ (∫ u in Set.Ioi (0 : ℝ),
      K r ((u : ℂ) + (φ : ℂ) * Complex.I)) -
      ∫ u in Set.Ioi (0 : ℝ), K r ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I))
      (volume.restrict (Set.Ioi (0 : ℝ))) := hi₁.sub hi₂
  rw [integral_add hi₁₂ (hi₃.const_mul Complex.I), integral_sub hi₁ hi₂,
    integral_const_mul Complex.I]
  dsimp only [K]
  rw [integral_integral_swap hp₁, integral_integral_swap hp₂, integral_integral_swap hp₃]
  let s : ℂ := ((ξ * γ + β : ℝ) : ℂ)
  have heval_w (w : ℂ) (hw : |w.im| ≤ φ) :
      (∫ r in Set.Ioi (0 : ℝ), K r w) =
        Complex.Gamma (γ : ℂ) * Complex.exp (Complex.exp w + (1 - s) * w) := by
    have hfac : (∫ r in Set.Ioi (0 : ℝ), K r w) =
        Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) *
          ∫ r in Set.Ioi (0 : ℝ),
            ((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp (-(r : ℂ) * Complex.exp ((ξ : ℂ) * w)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [K]; rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
      exact congrArg (((r ^ (γ - 1) : ℝ) : ℂ) * Complex.exp ·) (by ring)
    have him : |((ξ : ℂ) * w).im| < π / 2 := by
      rw [show ((ξ : ℂ) * w).im = ξ * w.im by simp [Complex.mul_im], abs_mul, abs_of_pos hξ₀]
      exact (mul_le_mul_of_nonneg_left hw hξ₀.le).trans_lt hξφ₁
    rw [hfac, integral_rpow_mul_cexp_neg_cexp_strip hγ him]
    calc Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) *
          (Complex.Gamma (γ : ℂ) * Complex.exp (-(γ : ℂ) * ((ξ : ℂ) * w)))
        = Complex.Gamma (γ : ℂ) * (Complex.exp (Complex.exp w + (1 - (β : ℂ)) * w) *
            Complex.exp (-(γ : ℂ) * ((ξ : ℂ) * w))) := by ring
      _ = Complex.Gamma (γ : ℂ) * Complex.exp (Complex.exp w + (1 - s) * w) := by
          rw [← Complex.exp_add]
          exact congrArg (Complex.Gamma (γ : ℂ) * Complex.exp ·)
            (by dsimp only [s]; push_cast; ring)
  have hEq₁ : (∫ u in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ),
      K r ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      ∫ u in Set.Ioi (0 : ℝ), Complex.Gamma (γ : ℂ) *
        Complex.exp (Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I) +
          (1 - s) * ((u : ℂ) + (φ : ℂ) * Complex.I)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ heval_w _ (by simp [abs_of_pos hφ_pos])
  have hEq₂ : (∫ u in Set.Ioi (0 : ℝ), ∫ r in Set.Ioi (0 : ℝ),
      K r ((u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I)) =
      ∫ u in Set.Ioi (0 : ℝ), Complex.Gamma (γ : ℂ) *
        Complex.exp (Complex.exp ((u : ℂ) - (φ : ℂ) * Complex.I) +
          (1 - s) * ((u : ℂ) - (φ : ℂ) * Complex.I)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show (u : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I = (u : ℂ) - (φ : ℂ) * Complex.I by
        push_cast; ring]
      exact heval_w _ (by simp [abs_of_pos hφ_pos])
  have hEq₃ : (∫ θ in Set.Ioc (-φ) φ, ∫ r in Set.Ioi (0 : ℝ),
      K r (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) =
      ∫ θ in -φ..φ, Complex.Gamma (γ : ℂ) *
        Complex.exp (Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) +
          (1 - s) * (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I)) := by
    rw [intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun θ hθ ↦
      heval_w _ (by simpa using abs_le.mpr ⟨hθ.1.le, hθ.2⟩)
  dsimp only [K] at hEq₁ hEq₂ hEq₃
  rw [hEq₁, hEq₂, hEq₃]
  change (2 * (π : ℂ) * Complex.I)⁻¹ * Complex.hankelLogPolarIntegral 0 φ (fun w ↦
    Complex.Gamma (γ : ℂ) * Complex.exp (Complex.exp w + (1 - s) * w)) = _
  rw [← const_mul_hankelLogPolarIntegral, mul_left_comm,
    ← Complex.inv_Gamma_eq_hankelLogPolarIntegral 0 hφ₁ hφ₂ s,
    Complex.ofReal_div, Complex.Gamma_ofReal, Complex.Gamma_ofReal, div_eq_mul_inv]

/-- Half-line integrability of $s \mapsto s^{\gamma - 1}\,\phi(-\xi, \beta; -s / t^\xi)$ for
$0 < \xi < 1$, $\beta \in \mathbb{R}$, $\gamma > 0$, and $t > 0$. -/
theorem integrableOn_pskhuTransform_rpow {ξ γ t : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (β : ℝ)
    (hγ : 0 < γ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s ^ (γ - 1) * realWrightPhi (-ξ) β (-s / t ^ ξ)) (Set.Ioi 0) := by
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_abs_realWrightPhi_neg_le_exp hξ₀ hξ₁ β
  have htξ : 0 < t ^ ξ := Real.rpow_pos_of_pos ht ξ
  let p : ℝ := (1 - ξ)⁻¹
  have hp : 1 ≤ p := by dsimp only [p]; rw [one_le_inv₀ (by linarith)]; linarith
  let b : ℝ := c * (t ^ ξ) ^ (-p)
  have hb : 0 < b := mul_pos hc (Real.rpow_pos_of_pos htξ _)
  have hdom := (integrableOn_rpow_mul_exp_neg_mul_rpow_ge_one hp (by linarith : -1 < γ - 1) hb)
    |>.const_mul C
  have hcont_w : Continuous (realWrightPhi (-ξ) β) :=
    (contDiff_realWrightPhi (δ := -ξ) (by linarith) β).continuous
  refine hdom.mono' (((continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul
    (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := mem_Ioi.mp hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _), neg_div]
  have hbd := hdecay (s / t ^ ξ) (div_nonneg hs0.le htξ.le)
  rw [show -c * (s / t ^ ξ) ^ p = -b * s ^ p by
    dsimp only [b]; rw [div_eq_mul_inv, Real.mul_rpow hs0.le (inv_nonneg.mpr htξ.le),
      Real.inv_rpow htξ.le, ← Real.rpow_neg htξ.le]; ring] at hbd
  calc s ^ (γ - 1) * |realWrightPhi (-ξ) β (-(s / t ^ ξ))|
      ≤ s ^ (γ - 1) * (C * Real.exp (-b * s ^ p)) :=
        mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos hs0 _).le
    _ = C * (s ^ (γ - 1) * Real.exp (-b * s ^ p)) := by ring

/-- Exact evaluation of the Pskhu–Stanković transform on power functions for $0 < \xi < 1$,
$\beta \in \mathbb{R}$, $\gamma > 0$, and $t > 0$:
$$P^{\xi, \beta}[s^{\gamma - 1}](t)
  = t^{\xi \gamma + \beta - 1} \frac{\Gamma(\gamma)}{\Gamma(\xi \gamma + \beta)}.$$ -/
theorem pskhuTransform_rpow {ξ γ t : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (β : ℝ)
    (hγ : 0 < γ) (ht : 0 < t) :
    pskhuTransform ξ β (fun s : ℝ ↦ s ^ (γ - 1)) t =
      t ^ (ξ * γ + β - 1) * (Real.Gamma γ / Real.Gamma (ξ * γ + β)) := by
  rw [pskhuTransform_def]
  have htξ : 0 < t ^ ξ := Real.rpow_pos_of_pos ht ξ
  let c : ℝ := (t ^ ξ)⁻¹
  have hc : 0 < c := inv_pos.mpr htξ
  have hcongr : (∫ s in Set.Ioi (0 : ℝ), s ^ (γ - 1) * realWrightPhi (-ξ) β (-s / t ^ ξ)) =
      (t ^ ξ) ^ (γ - 1) *
        ∫ s in Set.Ioi (0 : ℝ), (c * s) ^ (γ - 1) * realWrightPhi (-ξ) β (-(c * s)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [c]
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hs).le, Real.inv_rpow htξ.le, neg_div, div_eq_inv_mul,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos htξ _).ne', one_mul]
  rw [hcongr,
    integral_comp_mul_left_Ioi (fun r : ℝ ↦ r ^ (γ - 1) * realWrightPhi (-ξ) β (-r)) 0 hc,
    mul_zero, smul_eq_mul, integral_rpow_mul_realWrightPhi_neg_unit hξ₀ hξ₁ β hγ]
  dsimp only [c]; rw [inv_inv, ← Real.rpow_mul ht.le]
  rw [show t ^ (β - 1) * (t ^ (ξ * (γ - 1)) * (t ^ ξ * (Real.Gamma γ / Real.Gamma (ξ * γ + β)))) =
    (t ^ (β - 1) * t ^ (ξ * (γ - 1)) * t ^ ξ) * (Real.Gamma γ / Real.Gamma (ξ * γ + β)) by ring,
    ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 2; ring

/-! ### Mittag-Leffler Transform Formula (`\label{opert}`) and Subordination Corollaries -/

private noncomputable def pskhuMittagLefflerTerm (ξ η ρ μ lam t : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  (lam ^ n / Real.Gamma (ρ * (n : ℝ) + μ)) *
    (s ^ (ρ * (n : ℝ) + μ - 1) * realWrightPhi (-ξ) η (-s / t ^ ξ))

private lemma hasSum_pskhuMittagLefflerTerm {ρ : ℝ} (hρ : 0 < ρ) (ξ η μ lam t : ℝ)
    {s : ℝ} (hs : 0 < s) :
    HasSum (fun n : ℕ ↦ pskhuMittagLefflerTerm ξ η ρ μ lam t n s)
      (s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ) * realWrightPhi (-ξ) η (-s / t ^ ξ)) := by
  refine (((Real.hasSum_mittagLeffler hρ μ (lam * s ^ ρ)).mul_left (s ^ (μ - 1))).mul_right
    (realWrightPhi (-ξ) η (-s / t ^ ξ))).congr_fun fun n ↦ ?_
  dsimp only [pskhuMittagLefflerTerm]
  rw [mul_pow, ← Real.rpow_natCast (s ^ ρ), ← Real.rpow_mul hs.le,
    show s ^ (ρ * (n : ℝ) + μ - 1) = s ^ (μ - 1) * s ^ (ρ * (n : ℝ)) by
      rw [← Real.rpow_add hs]; congr 1; ring]; ring

private lemma summable_integral_norm_pskhuMittagLefflerTerm {ξ ρ μ t : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (η : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) (lam : ℝ) (ht : 0 < t) :
    Summable fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖pskhuMittagLefflerTerm ξ η ρ μ lam t n s‖ := by
  obtain ⟨C, _, c, hc, hdecay⟩ := exists_abs_realWrightPhi_neg_le_exp hξ₀ hξ₁ η
  have h1ξ : 0 < 1 - ξ := by linarith
  have htξ : 0 < t ^ ξ := Real.rpow_pos_of_pos ht ξ
  let p : ℝ := (1 - ξ)⁻¹
  have hp1 : 1 ≤ p := by dsimp only [p]; rw [one_le_inv₀ h1ξ]; linarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  let b : ℝ := c * (t ^ ξ) ^ (-p)
  have hb : 0 < b := mul_pos hc (Real.rpow_pos_of_pos htξ _)
  let q₀ : ℝ := b ^ (-(1 - ξ))
  have hq₀ : 0 < q₀ := Real.rpow_pos_of_pos hb _
  let K₀ : ℝ := C * (1 - ξ) * q₀ ^ μ
  let R : ℝ := |lam| * q₀ ^ ρ
  have hR_sum := Complex.summable_pow_div_norm_Gamma (α := ((ξ * ρ : ℝ) : ℂ))
    (by simpa using mul_pos hξ₀ hρ) ((ξ * μ : ℝ) : ℂ) (R := R) (by positivity)
  have hu_tend : Tendsto (fun n : ℕ ↦ (1 - ξ) * (ρ * (n : ℝ) + μ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop' hρ).atTop_add tendsto_const_nhds)
      |>.const_mul_atTop' h1ξ
  have hv_tend : Tendsto (fun n : ℕ ↦ ξ * (ρ * (n : ℝ) + μ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop.const_mul_atTop' hρ).atTop_add tendsto_const_nhds)
      |>.const_mul_atTop' hξ₀
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    (hu_tend.eventually_ge_atTop 1).and (hv_tend.eventually_ge_atTop 1)
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) ((hR_sum.mul_left K₀).comp_injective (add_left_injective N))
  let n : ℕ := k + N
  obtain ⟨hu_ge1, hv_ge1⟩ := hN n (Nat.le_add_left N k)
  let γn : ℝ := ρ * (n : ℝ) + μ
  have hγn : 0 < γn := by dsimp only [γn]; positivity
  have hGn_pos : 0 < Real.Gamma γn := Real.Gamma_pos_of_pos hγn
  have hint_term := ((integrableOn_pskhuTransform_rpow hξ₀ hξ₁ η hγn ht).const_mul
    (lam ^ n / Real.Gamma γn)).norm
  have hdom_int : IntegrableOn
      (fun s : ℝ ↦ (|lam| ^ n / Real.Gamma γn) * C * (s ^ (γn - 1) * Real.exp (-b * s ^ p)))
      (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow_ge_one hp1 (by linarith) hb).const_mul _
  have hint_le : (∫ s in Set.Ioi (0 : ℝ), ‖pskhuMittagLefflerTerm ξ η ρ μ lam t n s‖) ≤
      (|lam| ^ n / Real.Gamma γn) * C * (b ^ (-γn / p) * (1 / p) * Real.Gamma (γn / p)) := by
    have h1 := setIntegral_mono_on hint_term hdom_int measurableSet_Ioi fun s hs ↦ ?_
    · rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow hp0 (by linarith) hb,
        show γn - 1 + 1 = γn by ring] at h1; exact h1
    · have hs0 : 0 < s := mem_Ioi.mp hs
      dsimp only [pskhuMittagLefflerTerm, γn]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hGn_pos, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _), neg_div]
      have hbd := hdecay (s / t ^ ξ) (div_nonneg hs0.le htξ.le)
      rw [show -c * (s / t ^ ξ) ^ p = -b * s ^ p by
        dsimp only [b]; rw [div_eq_mul_inv, Real.mul_rpow hs0.le (inv_nonneg.mpr htξ.le),
          Real.inv_rpow htξ.le, ← Real.rpow_neg htξ.le]; ring] at hbd
      calc |lam| ^ n / Real.Gamma (ρ * (n : ℝ) + μ) *
            (s ^ (ρ * (n : ℝ) + μ - 1) * |realWrightPhi (-ξ) η (-(s / t ^ ξ))|)
          ≤ |lam| ^ n / Real.Gamma (ρ * (n : ℝ) + μ) *
              (s ^ (ρ * (n : ℝ) + μ - 1) * (C * Real.exp (-b * s ^ p))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos hs0 _).le) (by positivity)
        _ = _ := by ring
  have hp_div : γn / p = (1 - ξ) * γn := by dsimp only [p]; rw [div_inv_eq_mul, mul_comm]
  have hp_one_div : 1 / p = 1 - ξ := by dsimp only [p]; rw [one_div, inv_inv]
  have hb_pow : b ^ (-γn / p) = q₀ ^ μ * (q₀ ^ ρ) ^ n := by
    rw [neg_div, hp_div, show -((1 - ξ) * γn) = (-(1 - ξ)) * (ρ * (n : ℝ) + μ) by
      dsimp only [γn]; ring, Real.rpow_mul hb.le]
    dsimp only [q₀]; rw [add_comm, Real.rpow_add hq₀, Real.rpow_mul hq₀.le, Real.rpow_natCast]
  rw [hb_pow, hp_div, hp_one_div] at hint_le
  have hbeta_le : Real.Gamma ((1 - ξ) * γn) / Real.Gamma γn ≤ 1 / Real.Gamma (ξ * γn) := by
    rw [div_le_div_iff₀ hGn_pos (Real.Gamma_pos_of_pos (by dsimp only [γn]; linarith)), one_mul]
    have hsum_γ : (1 - ξ) * (ρ * (n : ℝ) + μ) + ξ * (ρ * (n : ℝ) + μ) = ρ * (n : ℝ) + μ := by ring
    dsimp only [γn]; simpa [hsum_γ] using gamma_mul_gamma_le_gamma_add hu_ge1 hv_ge1
  have hnorm_Gξ : ‖Complex.Gamma (((ξ * ρ : ℝ) : ℂ) * (n : ℂ) + ((ξ * μ : ℝ) : ℂ))‖ =
      Real.Gamma (ξ * γn) := by
    have hpos : 0 < ξ * γn := by dsimp only [γn]; linarith
    rw [show ((ξ * ρ : ℝ) : ℂ) * (n : ℂ) + ((ξ * μ : ℝ) : ℂ) = ((ξ * γn : ℝ) : ℂ) by
      dsimp only [γn]; push_cast; ring, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hpos).le]
  calc (∫ s in Set.Ioi (0 : ℝ), ‖pskhuMittagLefflerTerm ξ η ρ μ lam t n s‖)
      ≤ (|lam| ^ n / Real.Gamma γn) * C * (q₀ ^ μ * (q₀ ^ ρ) ^ n * (1 - ξ) *
          Real.Gamma ((1 - ξ) * γn)) := hint_le
    _ = K₀ * R ^ n * (Real.Gamma ((1 - ξ) * γn) / Real.Gamma γn) := by
        dsimp only [K₀, R]; rw [mul_pow]; ring
    _ ≤ K₀ * R ^ n * (1 / Real.Gamma (ξ * γn)) :=
        mul_le_mul_of_nonneg_left hbeta_le (by dsimp only [K₀, R]; positivity)
    _ = K₀ * (R ^ n / ‖Complex.Gamma (((ξ * ρ : ℝ) : ℂ) * (n : ℂ) + ((ξ * μ : ℝ) : ℂ))‖) := by
        rw [hnorm_Gξ]; ring

/-- Half-line integrability of $s \mapsto s^{\mu - 1} E_{\rho, \mu}(\lambda s^\rho)\,
\phi(-\xi, \eta; -s / t^\xi)$ for $0 < \xi < 1$, $\eta \in \mathbb{R}$, $\rho > 0$, $\mu > 0$,
$\lambda \in \mathbb{R}$, and $t > 0$. -/
theorem integrableOn_pskhuTransform_rpow_mul_mittagLeffler {ξ ρ μ t : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (η : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) (lam : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦
      s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ) * realWrightPhi (-ξ) η (-s / t ^ ξ))
      (Set.Ioi 0) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℝ := pskhuMittagLefflerTerm ξ η ρ μ lam t
  have hF_int (n : ℕ) : Integrable (F n) ν :=
    (integrableOn_pskhuTransform_rpow hξ₀ hξ₁ η (by positivity : 0 < ρ * (n : ℝ) + μ) ht)
      |>.const_mul (lam ^ n / Real.Gamma (ρ * (n : ℝ) + μ))
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂ν :=
    summable_integral_norm_pskhuMittagLefflerTerm hξ₀ hξ₁ η hρ hμ lam ht
  have hcont_w : Continuous (realWrightPhi (-ξ) η) :=
    (contDiff_realWrightPhi (δ := -ξ) (by linarith) η).continuous
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ) *
        realWrightPhi (-ξ) η (-s / t ^ ξ)) ν := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul ?_).mul
      (Continuous.continuousOn (by fun_prop))
    exact (Real.contDiff_mittagLeffler hρ μ).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'))
  refine ⟨hmeas, ?_⟩
  have hae : (fun s : ℝ ↦
      ‖s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ) * realWrightPhi (-ξ) η (-s / t ^ ξ)‖ₑ)
      ≤ᵐ[ν] fun s : ℝ ↦ ∑' n : ℕ, ‖F n s‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [← (hasSum_pskhuMittagLefflerTerm hρ ξ η μ lam t (mem_Ioi.mp hs)).tsum_eq]
    exact eNorm_tsum_le_tsum_eNorm (f := fun n ↦ F n s)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun n ↦ (hF_int n).1.eNorm]
  have hl (n : ℕ) : ∫⁻ s, ‖F n s‖ₑ ∂ν = ‖∫ s, ‖F n s‖ ∂ν‖ₑ := by
    dsimp only [ENorm.eNorm]
    rw [lintegral_coe_eq_integral _ (hF_int n).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp only [coe_nnNorm]
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Action of the Pskhu–Stanković transform on Mittag-Leffler power kernels for $0 < \xi < 1$,
$\eta \in \mathbb{R}$, $\rho > 0$, $\mu > 0$, $\lambda \in \mathbb{R}$, and $t > 0$:
$$P^{\xi, \eta}\!\bigl[s^{\mu - 1} E_{\rho, \mu}(\lambda s^\rho)\bigr](t)
  = t^{\mu \xi + \eta - 1} E_{\rho \xi,\, \mu \xi + \eta}(\lambda t^{\rho \xi}).$$ -/
theorem pskhuTransform_rpow_mul_mittagLeffler {ξ ρ μ t : ℝ}
    (hξ₀ : 0 < ξ) (hξ₁ : ξ < 1) (η : ℝ) (hρ : 0 < ρ) (hμ : 0 < μ) (lam : ℝ) (ht : 0 < t) :
    pskhuTransform ξ η (fun s : ℝ ↦ s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ)) t =
      t ^ (μ * ξ + η - 1) * Real.mittagLeffler (ρ * ξ) (μ * ξ + η) (lam * t ^ (ρ * ξ)) := by
  rw [pskhuTransform_def]
  let F : ℕ → ℝ → ℝ := pskhuMittagLefflerTerm ξ η ρ μ lam t
  have hF_int (n : ℕ) : IntegrableOn (F n) (Set.Ioi 0) :=
    (integrableOn_pskhuTransform_rpow hξ₀ hξ₁ η (by positivity : 0 < ρ * (n : ℝ) + μ) ht)
      |>.const_mul (lam ^ n / Real.Gamma (ρ * (n : ℝ) + μ))
  have htsum := hasSum_integral_of_summable_integral_norm hF_int
    (summable_integral_norm_pskhuMittagLefflerTerm hξ₀ hξ₁ η hρ hμ lam ht)
  have hint_eq : (∫ s in Set.Ioi (0 : ℝ),
      s ^ (μ - 1) * Real.mittagLeffler ρ μ (lam * s ^ ρ) * realWrightPhi (-ξ) η (-s / t ^ ξ)) =
      ∫ s in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      (hasSum_pskhuMittagLefflerTerm hρ ξ η μ lam t (mem_Ioi.mp hs)).tsum_eq.symm
  have hterm_int (n : ℕ) : (∫ s in Set.Ioi (0 : ℝ), F n s) =
      t ^ (μ * ξ) *
        ((lam * t ^ (ρ * ξ)) ^ n / Real.Gamma ((ρ * ξ) * (n : ℝ) + (μ * ξ + η))) := by
    let γn : ℝ := ρ * (n : ℝ) + μ
    have hγn : 0 < γn := by dsimp only [γn]; positivity
    have hGn : Real.Gamma γn ≠ 0 := (Real.Gamma_pos_of_pos hγn).ne'
    have hrpow := pskhuTransform_rpow hξ₀ hξ₁ η hγn ht
    rw [pskhuTransform_def] at hrpow
    have hunmul : (∫ s in Set.Ioi (0 : ℝ), s ^ (γn - 1) * realWrightPhi (-ξ) η (-s / t ^ ξ)) =
        t ^ (ξ * γn) * (Real.Gamma γn / Real.Gamma (ξ * γn + η)) := by
      have h1 := congrArg (fun y ↦ t ^ (-(η - 1)) * y) hrpow
      rw [← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul,
        ← mul_assoc, ← Real.rpow_add ht, show -(η - 1) + (ξ * γn + η - 1) = ξ * γn by ring] at h1
      exact h1
    dsimp only [F, pskhuMittagLefflerTerm]
    rw [integral_const_mul, hunmul, show t ^ (ξ * γn) = t ^ (μ * ξ) * (t ^ (ρ * ξ)) ^ n by
      rw [← Real.rpow_natCast (t ^ (ρ * ξ)), ← Real.rpow_mul ht.le, ← Real.rpow_add ht]
      congr 1; dsimp only [γn]; ring, mul_pow,
      show ξ * γn + η = (ρ * ξ) * (n : ℝ) + (μ * ξ + η) by dsimp only [γn]; ring]
    field_simp [hGn]; dsimp only [γn]
  have hml := (Real.hasSum_mittagLeffler (mul_pos hρ hξ₀) (μ * ξ + η) (lam * t ^ (ρ * ξ))).mul_left
    (t ^ (μ * ξ))
  rw [funext hterm_int] at htsum
  rw [hint_eq, htsum.unique hml, ← mul_assoc, ← Real.rpow_add ht]; congr 2; ring

/-- Exponential subordination identity for $0 < \alpha < 1$, $\beta \in \mathbb{R}$, and $t > 0$:
$$P^{\alpha, \beta - \alpha}[\mathrm{e}^{-s}](t) = t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha).$$ -/
theorem pskhuTransform_exp_neg {α t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (β : ℝ) (ht : 0 < t) :
    pskhuTransform α (β - α) (fun s : ℝ ↦ Real.exp (-s)) t =
      t ^ (β - 1) * Real.mittagLeffler α β (-t ^ α) := by
  have h := pskhuTransform_rpow_mul_mittagLeffler hα₀ hα₁ (β - α) zero_lt_one zero_lt_one (-1) ht
  have hlhs : pskhuTransform α (β - α)
      (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler 1 1 ((-1) * s ^ (1 : ℝ))) t =
      pskhuTransform α (β - α) (fun s : ℝ ↦ Real.exp (-s)) t := by
    rw [pskhuTransform_def, pskhuTransform_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, neg_one_mul, Real.mittagLeffler_one_one]
  rw [hlhs, one_mul, add_sub_cancel, neg_one_mul] at h; exact h

/-- Half-line integrability of the half-order cosine subordination integrand for $0 < \alpha < 2$,
$\beta \in \mathbb{R}$, and $t > 0$ (covering the full Boussinesq range $1 < \alpha < 2$). -/
theorem integrableOn_pskhuTransform_cos {α t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (β : ℝ)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ Real.cos s * realWrightPhi (-(α / 2)) (β - α / 2) (-s / t ^ (α / 2)))
      (Set.Ioi 0) := by
  refine (integrableOn_pskhuTransform_rpow_mul_mittagLeffler (ξ := α / 2) (by linarith)
    (by linarith) (β - α / 2) two_pos zero_lt_one (-1) ht).congr_fun (fun s _ ↦ ?_)
    measurableSet_Ioi
  dsimp only
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_two, neg_one_mul,
    Real.mittagLeffler_two_one_neg_sq]

/-- Half-order cosine subordination identity for $0 < \alpha < 2$, $\beta \in \mathbb{R}$, and
$t > 0$ (in particular for every $\alpha \in (1, 2)$):
$$P^{\alpha / 2,\, \beta - \alpha / 2}[\cos](t) = t^{\beta - 1} E_{\alpha, \beta}(-t^\alpha).$$ -/
theorem pskhuTransform_cos {α t : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (β : ℝ) (ht : 0 < t) :
    pskhuTransform (α / 2) (β - α / 2) Real.cos t =
      t ^ (β - 1) * Real.mittagLeffler α β (-t ^ α) := by
  have h := pskhuTransform_rpow_mul_mittagLeffler
    (ξ := α / 2) (by linarith) (by linarith) (β - α / 2) two_pos zero_lt_one (-1) ht
  have hlhs : pskhuTransform (α / 2) (β - α / 2)
      (fun s : ℝ ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler 2 1 ((-1) * s ^ (2 : ℝ))) t =
      pskhuTransform (α / 2) (β - α / 2) Real.cos t := by
    rw [pskhuTransform_def, pskhuTransform_def]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_two, neg_one_mul,
      Real.mittagLeffler_two_one_neg_sq]
  rw [hlhs, one_mul, add_sub_cancel, show (2 : ℝ) * (α / 2) = α by ring, neg_one_mul] at h
  exact h

/-- Specialization of `pskhuTransform_cos` at $\beta = 1$ for $\alpha \in (1, 2)$ and $t > 0$:
$$P^{\alpha / 2,\, 1 - \alpha / 2}[\cos](t) = E_{\alpha, 1}(-t^\alpha).$$ -/
theorem pskhuTransform_cos_one {α t : ℝ} (hα : α ∈ Set.Ioo (1 : ℝ) 2) (ht : 0 < t) :
    pskhuTransform (α / 2) (1 - α / 2) Real.cos t = Real.mittagLeffler α 1 (-t ^ α) := by
  simpa [sub_self, Real.rpow_zero, one_mul] using
    pskhuTransform_cos (by linarith [hα.1]) hα.2 1 ht

end Papers.arxiv_2404_11486
