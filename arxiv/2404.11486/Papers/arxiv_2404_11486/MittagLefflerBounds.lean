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

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Mittag-Leffler Bounds, Subordination, and Spectral Denominator Estimates

Establishes the Mittag-Leffler Beta-convolution and stable-subordinator integral identities, strict
two-sided bounds on $E_{\alpha, 1}$, $E_{\alpha, 2}$, and $E_{\alpha, 3}$ along the negative real
axis, and positivity, compact lower bounds, and asymptotic decay of the non-local fractional
Boussinesq spectral denominator in `arXiv:2404.11486v1`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_11486.mittagLeffler_eq_setIntegral_beta`,
  `Papers.arxiv_2404_11486.mittagLeffler_two_eq_setIntegral_one`,
  `Papers.arxiv_2404_11486.mittagLeffler_three_eq_setIntegral_one`: Beta-convolution parameter
  shift for `Real.mittagLeffler` and specializations to $\beta \in \{2, 3\}$.
- `Papers.arxiv_2404_11486.setIntegral_rpow_neg_mul_stableSubDensity`,
  `Papers.arxiv_2404_11486.mittagLeffler_neg_eq_subordination_two`,
  `Papers.arxiv_2404_11486.mittagLeffler_one_neg_sq_eq_setIntegral_cos`: negative moments of the
  one-sided $(\alpha / 2)$-stable subordinator density and order-$2$ / cosine subordination.
- `Papers.arxiv_2404_11486.mittagLeffler_neg_pos_of_ge_three_halves_mul`,
  `Papers.arxiv_2404_11486.mittagLeffler_pos_of_ge_three_halves_mul`: strict positivity
  $E_{\alpha, \beta}(x) > 0$ on $\mathbb{R}$ for $0 < \alpha < 2$ and
  $\beta \ge \frac{3}{2}\alpha$.
- `Papers.arxiv_2404_11486.abs_mittagLeffler_one_neg_rpow_lt_one`,
  `Papers.arxiv_2404_11486.abs_mittagLeffler_two_neg_rpow_lt_one`,
  `Papers.arxiv_2404_11486.mittagLeffler_three_neg_rpow_pos_and_lt_half`: strict bounds
  $|E_{\alpha, 1}(-t^\alpha)| < 1$, $|E_{\alpha, 2}(-t^\alpha)| < 1$, and
  $0 < E_{\alpha, 3}(-t^\alpha) < 1 / 2$ for $1 < \alpha < 2$ and $t > 0$.
- `Papers.arxiv_2404_11486.boussinesqDenom`,
  `Papers.arxiv_2404_11486.boussinesqDenom_pos`,
  `Papers.arxiv_2404_11486.exists_pos_le_boussinesqDenom_Icc`,
  `Papers.arxiv_2404_11486.exists_pos_lt_boussinesqDenom_Ioc`,
  `Papers.arxiv_2404_11486.boussinesqModalDenom_eq_boussinesqDenom`,
  `Papers.arxiv_2404_11486.exists_pos_lt_boussinesqModalDenom`,
  `Papers.arxiv_2404_11486.tendsto_boussinesqDenom_atTop`,
  `Papers.arxiv_2404_11486.not_exists_pos_lt_boussinesqDenom_Ioi`: non-local Boussinesq spectral
  denominator positivity, compact and modal lower bounds, and asymptotic decay at infinity.

## Source correspondence

- `main.tex` (`arXiv:2404.11486v1`, Section 2):
  - `\label{lem1}` (lines 252--267): `abs_mittagLeffler_one_neg_rpow_lt_one`.
  - `\label{lem2}` (lines 269--287): `abs_mittagLeffler_two_neg_rpow_lt_one`.
  - `\label{lem3}` (lines 289--309): `mittagLeffler_three_neg_rpow_pos_and_lt_half`.
  - `\label{lem4}` (lines 311--327): `boussinesqDenom`, `boussinesqDenom_pos`,
    `exists_pos_le_boussinesqDenom_Icc`, `exists_pos_lt_boussinesqDenom_Ioc`,
    `boussinesqModalDenom_eq_boussinesqDenom`, `exists_pos_lt_boussinesqModalDenom`,
    `tendsto_mittagLeffler_three_mul_one_sub_nhdsGT_zero`, `tendsto_boussinesqDenom_atTop`,
    `not_exists_pos_lt_boussinesqDenom_Ioi`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2404_11486

/-! ### Strict Positivity Helper for Integrals on Open Sets -/

private lemma setIntegral_pos_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf_int : IntegrableOn f U) (hf_nn : ∀ x ∈ U, 0 ≤ f x) {s₀ : ℝ} (hs₀ : s₀ ∈ U)
    (hcont : ContinuousAt f s₀) (hpos : 0 < f s₀) :
    0 < ∫ x in U, f x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hU.mem_nhds hs₀) (hcont.eventually (lt_mem_nhds (half_lt_self hpos))))
  let V : Set ℝ := Set.Ioo (s₀ - δ) (s₀ + δ)
  have hV_sub : V ⊆ U ∩ {x : ℝ | f s₀ / 2 < f x} := fun x hx ↦
    hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hVU : V ⊆ U := fun x hx ↦ (hV_sub hx).1
  have h1 : ∫ _ in V, (f s₀ / 2) ≤ ∫ x in V, f x :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hf_int.mono_set hVU)
      measurableSet_Ioo fun x hx ↦ (hV_sub hx).2.le
  have h2 : ∫ x in V, f x ≤ ∫ x in U, f x :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem hU.measurableSet hf_nn)
      (Eventually.of_forall hVU)
  have hval : ∫ _ in V, (f s₀ / 2) = (2 * δ) * (f s₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]; ring
  linarith [show 0 < (2 * δ) * (f s₀ / 2) by positivity]

/-! ### Beta-Convolution and Stable-Subordinator Subordination -/

private lemma betaShiftTerm_eq_on {α γ β x s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + γ)) =
      (x ^ n / Real.Gamma (α * n + γ)) *
        (s ^ ((α * n + γ) - 1) * (1 - s) ^ ((β - γ) - 1)) := by
  rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le]
  have hpow : s ^ (γ - 1) * s ^ (α * (n : ℝ)) = s ^ ((α * (n : ℝ) + γ) - 1) := by
    rw [← Real.rpow_add hs.1]; congr 1; ring
  linear_combination (x ^ n / Real.Gamma (α * n + γ)) * (1 - s) ^ (β - γ - 1) * hpow

private lemma integrableOn_betaShiftTerm {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hγβ : γ < β)
    (x : ℝ) (n : ℕ) :
    IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) *
      ((x * s ^ α) ^ n / Real.Gamma (α * n + γ))) (Set.Ioo 0 1) :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by positivity, sub_pos.mpr hγβ⟩).const_mul (x ^ n / Real.Gamma (α * n + γ)))
    (fun s hs ↦ (betaShiftTerm_eq_on hs n).symm) measurableSet_Ioo

private lemma setIntegral_betaShiftTerm {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hγβ : γ < β)
    (x : ℝ) (n : ℕ) :
    (∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) *
        ((x * s ^ α) ^ n / Real.Gamma (α * n + γ))) =
      Real.Gamma (β - γ) * (x ^ n / Real.Gamma (α * n + β)) := by
  have ha : 0 < α * (n : ℝ) + γ := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ betaShiftTerm_eq_on hs n,
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    TauCeti.integral_rpow_mul_one_sub_rpow ha (sub_pos.mpr hγβ), ProbabilityTheory.beta,
    show α * (n : ℝ) + γ + (β - γ) = α * (n : ℝ) + β by ring]
  field_simp [(Real.Gamma_pos_of_pos ha).ne']

/-- General Beta-integral parameter-shift identity for the real two-parameter Mittag-Leffler
function: for $\alpha > 0$, $0 < \gamma < \beta$, and $x \in \mathbb{R}$,
$$E_{\alpha, \beta}(x) = \frac{1}{\Gamma(\beta - \gamma)} \int_{(0, 1)}
  (1 - s)^{\beta - \gamma - 1} s^{\gamma - 1} E_{\alpha, \gamma}(x s^\alpha)\,\mathrm{d}s.$$ -/
theorem mittagLeffler_eq_setIntegral_beta {α γ β : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hγβ : γ < β) (x : ℝ) :
    Real.mittagLeffler α β x = (Real.Gamma (β - γ))⁻¹ *
      ∫ s in Set.Ioo (0 : ℝ) 1,
        (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) * Real.mittagLeffler α γ (x * s ^ α) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) * ((x * s ^ α) ^ n / Real.Gamma (α * n + γ))
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, ‖F n s‖ := by
    refine ((Real.hasSum_mittagLeffler hα β |x|).summable.mul_left (Real.Gamma (β - γ))).congr
      fun n ↦ ?_
    rw [← setIntegral_betaShiftTerm hα hγ hγβ |x| n]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
      abs_of_nonneg (Real.rpow_nonneg hs.1.le _), abs_of_nonneg (Real.rpow_nonneg hs.1.le _),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity))]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ integrableOn_betaShiftTerm hα hγ hγβ x n) hsum_norm
  have hint_eq : (∫ s in Set.Ioo (0 : ℝ) 1,
        (1 - s) ^ (β - γ - 1) * s ^ (γ - 1) * Real.mittagLeffler α γ (x * s ^ α)) =
      ∫ s in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n s :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      dsimp only [F]; rw [← (Real.hasSum_mittagLeffler hα γ (x * s ^ α)).tsum_eq, ← tsum_mul_left]
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Set.Ioo (0 : ℝ) 1, F n s)
      (Real.Gamma (β - γ) * Real.mittagLeffler α β x) := by
    rw [funext (setIntegral_betaShiftTerm hα hγ hγβ x)]
    exact (Real.hasSum_mittagLeffler hα β x).mul_left (Real.Gamma (β - γ))
  rw [hint_eq, htsum.unique hsum_val,
    inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos (sub_pos.mpr hγβ)).ne']

/-- Integral representation $E_{\alpha, 2}(x) = \int_{(0, 1)} E_{\alpha, 1}(x s^\alpha)\,
\mathrm{d}s$ for $\alpha > 0$ and $x \in \mathbb{R}$. -/
theorem mittagLeffler_two_eq_setIntegral_one {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Real.mittagLeffler α 2 x =
      ∫ s in Set.Ioo (0 : ℝ) 1, Real.mittagLeffler α 1 (x * s ^ α) := by
  rw [mittagLeffler_eq_setIntegral_beta hα zero_lt_one one_lt_two x,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, inv_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_zero, one_mul]

/-- Integral representation $E_{\alpha, 3}(x) = \int_{(0, 1)} (1 - s) E_{\alpha, 1}(x s^\alpha)\,
\mathrm{d}s$ for $\alpha > 0$ and $x \in \mathbb{R}$. -/
theorem mittagLeffler_three_eq_setIntegral_one {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Real.mittagLeffler α 3 x =
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) * Real.mittagLeffler α 1 (x * s ^ α) := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  rw [mittagLeffler_eq_setIntegral_beta hα zero_lt_one (by norm_num : (1 : ℝ) < 3) x,
    show (3 : ℝ) - 1 = 2 by norm_num, hG2, inv_one, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, sub_self, Real.rpow_one, Real.rpow_zero, mul_one]

/-- Exact negative moments of the unit-time one-sided $(\alpha / 2)$-stable subordinator density
for $0 < \alpha < 2$ and $q > 0$:
$$\int_{(0, \infty)} s^{-q}\,\eta_\alpha(1, s)\,\mathrm{d}s =
  \frac{\Gamma(2q / \alpha)}{(\alpha / 2)\,\Gamma(q)}.$$ -/
theorem setIntegral_rpow_neg_mul_stableSubDensity {α q : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hq : 0 < q) :
    ∫ s in Set.Ioi (0 : ℝ), s ^ (-q) * ProbabilityTheory.stableSubDensity α 1 s =
      Real.Gamma (2 * q / α) / (α / 2 * Real.Gamma q) := by
  have hΓq : 0 < Real.Gamma q := Real.Gamma_pos_of_pos hq
  have hint_lhs := ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity hα₀ hα₂ one_pos hq
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (p.2 ^ (q - 1) * Real.exp (-(p.2 * p.1)) * ProbabilityTheory.stableSubDensity α 1 p.1)) :=
    (((measurable_snd.pow_const (q - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((ProbabilityTheory.measurable_stableSubDensity α 1).comp measurable_fst)).ennreal_ofReal
  have hlhs_ofReal : ENNReal.ofReal (∫ s in Set.Ioi (0 : ℝ),
        s ^ (-q) * ProbabilityTheory.stableSubDensity α 1 s) =
      ENNReal.ofReal (Real.Gamma q)⁻¹ * ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(u * s)) *
          ProbabilityTheory.stableSubDensity α 1 s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.rpow_nonneg hs.le _) (ProbabilityTheory.stableSubDensity_nonneg α 1 s)),
      ← lintegral_const_mul _ (hmeas2.lintegral_prod_right' (ν := volume.restrict (Set.Ioi 0)))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_eq : s ^ (-q) = (Real.Gamma q)⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(u * s)) := by
      have hneg_eq : ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-(u * s)) =
          Real.Gamma q * s ^ (-q) := by
        rw [show s ^ (-q) = (1 / s) ^ q by rw [one_div, Real.inv_rpow hs.le, Real.rpow_neg hs.le],
          mul_comm (Real.Gamma q), ← Real.integral_rpow_mul_exp_neg_mul_Ioi hq hs]
        exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [mul_comm u s]
      rw [hneg_eq, inv_mul_cancel_left₀ hΓq.ne']
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (q - 1) * Real.exp (-(u * s))) (Set.Ioi 0) := by
      have h0 := (integrableOn_Ioi_comp_mul_left_iff (fun w : ℝ ↦ Real.exp (-w) * w ^ (q - 1))
        0 hs).mpr (by simpa [mul_zero] using Real.GammaIntegral_convergent hq)
      refine IntegrableOn.congr_fun (h0.const_mul ((s ^ (q - 1))⁻¹)) (fun u hu ↦ ?_)
        measurableSet_Ioi
      rw [Real.mul_rpow hs.le (mem_Ioi.mp hu).le, mul_comm s u]
      field_simp [(Real.rpow_pos_of_pos hs (q - 1)).ne']
    rw [hs_eq, mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le),
      ofReal_integral_eq_lintegral_ofReal (hint_u.mul_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
            (ProbabilityTheory.stableSubDensity_nonneg α 1 s))]
  have hswap : (∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ u in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (q - 1) * Real.exp (-(u * s)) *
          ProbabilityTheory.stableSubDensity α 1 s)) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (q - 1) * Real.exp (-u ^ (α / 2))) := by
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_s : Measurable (fun s : ℝ ↦
        Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity α 1 s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (ProbabilityTheory.measurable_stableSubDensity α 1)
    have hint_s : IntegrableOn (fun s : ℝ ↦
        Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity α 1 s) (Set.Ioi 0) := by
      refine (ProbabilityTheory.integrableOn_stableSubDensity α 1).mono'
        hm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.stableSubDensity_nonneg α 1 s))]
      exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg α 1 s)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hs.le]))
    rw [show (fun s : ℝ ↦ ENNReal.ofReal
          (u ^ (q - 1) * Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity α 1 s)) =
        fun s : ℝ ↦ ENNReal.ofReal (u ^ (q - 1)) *
          ENNReal.ofReal (Real.exp (-(u * s)) * ProbabilityTheory.stableSubDensity α 1 s) from
        funext fun s ↦ by rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)],
      lintegral_const_mul _ hm_s.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_s
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦
          mul_nonneg (Real.exp_pos _).le (ProbabilityTheory.stableSubDensity_nonneg α 1 s)),
      ProbabilityTheory.laplace_stableSubDensity hα₀ hα₂ one_pos hu.le, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have houter_val : ∫ u in Set.Ioi (0 : ℝ), u ^ (q - 1) * Real.exp (-u ^ (α / 2)) =
      (1 / (α / 2)) * Real.Gamma (2 * q / α) := by
    rw [integral_rpow_mul_exp_neg_rpow (by linarith) (by linarith)]
    congr 2; field_simp [hα₀.ne']; ring
  rw [hswap, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_rpow (by linarith) (by linarith))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le),
    houter_val, ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓq.le)] at hlhs_ofReal
  have hrhs_nn : 0 ≤ (Real.Gamma q)⁻¹ * (1 / (α / 2) * Real.Gamma (2 * q / α)) := by
    have : 0 < Real.Gamma (2 * q / α) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have heq := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (Real.rpow_nonneg hs.le _) (ProbabilityTheory.stableSubDensity_nonneg α 1 s))
    hrhs_nn).mp hlhs_ofReal
  rw [heq]; field_simp [hα₀.ne', hΓq.ne']

/-- Order-$2$ subordination formula for $E_{\alpha, \beta}(-x)$ against the one-sided
$(\alpha / 2)$-stable subordinator density ($0 < \alpha < 2$, $\beta > 0$, $x \ge 0$):
$$E_{\alpha, \beta}(-x) = \frac{\alpha}{2} \int_{(0, \infty)} s^{-\beta}
  E_{2, 2\beta / \alpha}(-x s^{-\alpha})\,\eta_\alpha(1, s)\,\mathrm{d}s.$$ -/
theorem mittagLeffler_neg_eq_subordination_two {α β x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ : 0 < β) (hx : 0 ≤ x) :
    Real.mittagLeffler α β (-x) = (α / 2) *
      ∫ s in Set.Ioi (0 : ℝ), s ^ (-β) *
        Real.mittagLeffler 2 (2 * β / α) (-x * s ^ (-α)) *
          ProbabilityTheory.stableSubDensity α 1 s := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    ((-x) ^ n / Real.Gamma (2 * (n : ℝ) + 2 * β / α)) *
      (s ^ (-(α * (n : ℝ) + β)) * ProbabilityTheory.stableSubDensity α 1 s)
  have hF_eq : ∀ s ∈ Set.Ioi (0 : ℝ), ∀ n : ℕ,
      s ^ (-β) * ((-x * s ^ (-α)) ^ n / Real.Gamma (2 * (n : ℝ) + 2 * β / α)) *
        ProbabilityTheory.stableSubDensity α 1 s = F n s := by
    intro s hs n; dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast (s ^ (-α)), ← Real.rpow_mul (mem_Ioi.mp hs).le]
    have hpow : s ^ (-β) * s ^ (-α * (n : ℝ)) = s ^ (-(α * (n : ℝ) + β)) := by
      rw [← Real.rpow_add (mem_Ioi.mp hs)]; congr 1; ring
    linear_combination ((-x) ^ n / Real.Gamma (2 * (n : ℝ) + 2 * β / α)) *
      ProbabilityTheory.stableSubDensity α 1 s * hpow
  have hF_val : ∀ y : ℝ, ∀ n : ℕ,
      (∫ s in Set.Ioi (0 : ℝ), (y ^ n / Real.Gamma (2 * (n : ℝ) + 2 * β / α)) *
        (s ^ (-(α * (n : ℝ) + β)) * ProbabilityTheory.stableSubDensity α 1 s)) =
        (α / 2)⁻¹ * (y ^ n / Real.Gamma (α * (n : ℝ) + β)) := by
    intro y n
    have hq : 0 < α * (n : ℝ) + β := by positivity
    rw [integral_const_mul, setIntegral_rpow_neg_mul_stableSubDensity hα₀ hα₂ hq,
      show 2 * (α * (n : ℝ) + β) / α = 2 * (n : ℝ) + 2 * β / α by field_simp [hα₀.ne']]
    field_simp [hα₀.ne', (Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (n : ℝ) + 2 * β / α)).ne',
      (Real.Gamma_pos_of_pos hq).ne']
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F n s‖ := by
    refine ((Real.hasSum_mittagLeffler hα₀ β x).summable.mul_left (α / 2)⁻¹).congr fun n ↦ ?_
    rw [← hF_val x n]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hx,
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s)]
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun n ↦ (ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity hα₀ hα₂ one_pos
      (by positivity)).const_mul _) hsum_norm
  have hint_eq : (∫ s in Set.Ioi (0 : ℝ), s ^ (-β) *
        Real.mittagLeffler 2 (2 * β / α) (-x * s ^ (-α)) *
          ProbabilityTheory.stableSubDensity α 1 s) =
      ∫ s in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [← (Real.hasSum_mittagLeffler zero_lt_two (2 * β / α) (-x * s ^ (-α))).tsum_eq,
      ← tsum_mul_left, ← tsum_mul_right]
    congr 1; ext n; exact hF_eq s hs n
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), F n s)
      ((α / 2)⁻¹ * Real.mittagLeffler α β (-x)) := by
    rw [funext (hF_val (-x))]; exact (Real.hasSum_mittagLeffler hα₀ β (-x)).mul_left (α / 2)⁻¹
  rw [hint_eq, htsum.unique hsum_val, mul_inv_cancel_left₀ (by positivity)]

/-- Integrability of the subordinated cosine kernel on $(0, \infty)$. -/
theorem integrableOn_cos_mul_stableSubDensity (α y : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      Real.cos (y * s ^ (-(α / 2))) * ProbabilityTheory.stableSubDensity α 1 s) (Set.Ioi 0) := by
  refine (ProbabilityTheory.integrableOn_stableSubDensity α 1).mono'
    (((Real.continuous_cos.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'))).mul
      (ProbabilityTheory.continuous_stableSubDensity α 1).continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s)]
  exact mul_le_of_le_one_left (ProbabilityTheory.stableSubDensity_nonneg α 1 s)
    (Real.abs_cos_le_one _)

/-- Cosine subordination representation of the one-parameter Mittag-Leffler function for
$0 < \alpha < 2$ and $y \in \mathbb{R}$:
$$E_{\alpha, 1}(-y^2) = \int_{(0, \infty)} \cos\!\bigl(y s^{-\alpha / 2}\bigr)\,
  \eta_\alpha(1, s)\,\mathrm{d}s.$$ -/
theorem mittagLeffler_one_neg_sq_eq_setIntegral_cos {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (y : ℝ) :
    Real.mittagLeffler α 1 (-y ^ 2) =
      ∫ s in Set.Ioi (0 : ℝ),
        Real.cos (y * s ^ (-(α / 2))) * ProbabilityTheory.stableSubDensity α 1 s := by
  let F : ℕ → ℝ → ℝ := fun n s ↦
    ((-y ^ 2) ^ n / Real.Gamma (2 * (n : ℝ) + 1)) *
      (s ^ (-(α * (n : ℝ))) * ProbabilityTheory.stableSubDensity α 1 s)
  have hmom : ∀ n : ℕ, ∫ s in Set.Ioi (0 : ℝ),
      s ^ (-(α * (n : ℝ))) * ProbabilityTheory.stableSubDensity α 1 s =
        Real.Gamma (2 * (n : ℝ) + 1) / Real.Gamma (α * (n : ℝ) + 1) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ProbabilityTheory.setIntegral_stableSubDensity_Ioi hα₀ hα₂ one_pos]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hq : 0 < α * (n : ℝ) := by positivity
      rw [setIntegral_rpow_neg_mul_stableSubDensity hα₀ hα₂ hq,
        show 2 * (α * (n : ℝ)) / α = 2 * (n : ℝ) by field_simp [hα₀.ne'],
        Real.Gamma_add_one (by positivity : (2 : ℝ) * (n : ℝ) ≠ 0), Real.Gamma_add_one hq.ne']
      field_simp [hα₀.ne', hn_pos.ne', (Real.Gamma_pos_of_pos hq).ne']
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Set.Ioi 0) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [F] using ProbabilityTheory.integrableOn_stableSubDensity α 1
    · have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      exact (ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity hα₀ hα₂ one_pos
        (by positivity)).const_mul _
  have hF_val : ∀ w : ℝ, ∀ n : ℕ,
      (∫ s in Set.Ioi (0 : ℝ), (w ^ n / Real.Gamma (2 * (n : ℝ) + 1)) *
        (s ^ (-(α * (n : ℝ))) * ProbabilityTheory.stableSubDensity α 1 s)) =
        w ^ n / Real.Gamma (α * (n : ℝ) + 1) := fun w n ↦ by
    rw [integral_const_mul, hmom n]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < 2 * (n : ℝ) + 1)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < α * (n : ℝ) + 1)).ne']
  have hsum_norm : Summable fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), ‖F n s‖ := by
    refine (Real.hasSum_mittagLeffler hα₀ 1 (y ^ 2)).summable.congr fun n ↦ ?_
    rw [← hF_val (y ^ 2) n]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg (sq_nonneg y),
      abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s)]
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hsum_norm
  have hint_eq : (∫ s in Set.Ioi (0 : ℝ),
        Real.cos (y * s ^ (-(α / 2))) * ProbabilityTheory.stableSubDensity α 1 s) =
      ∫ s in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hsq : -(y * s ^ (-(α / 2))) ^ 2 = -y ^ 2 * s ^ (-α) := by
      rw [mul_pow, ← Real.rpow_natCast (s ^ (-(α / 2))), ← Real.rpow_mul hs.le,
        show -(α / 2) * ((2 : ℕ) : ℝ) = -α by push_cast; ring]; ring
    rw [← Real.mittagLeffler_two_one_neg_sq, hsq,
      ← (Real.hasSum_mittagLeffler zero_lt_two 1 (-y ^ 2 * s ^ (-α))).tsum_eq, ← tsum_mul_right]
    congr 1; ext n; dsimp only [F]
    rw [mul_pow, ← Real.rpow_natCast (s ^ (-α)), ← Real.rpow_mul hs.le, neg_mul]; ring
  have hsum_val : HasSum (fun n : ℕ ↦ ∫ s in Set.Ioi (0 : ℝ), F n s)
      (Real.mittagLeffler α 1 (-y ^ 2)) := by
    rw [funext (hF_val (-y ^ 2))]; exact Real.hasSum_mittagLeffler hα₀ 1 (-y ^ 2)
  rw [hint_eq, htsum.unique hsum_val]

/-! ### Strict Bounds on $E_{\alpha, 1}$, $E_{\alpha, 2}$, and $E_{\alpha, 3}$ -/

/-- Strict unit bound $|E_{\alpha, 1}(-x)| < 1$ for all $0 < \alpha < 2$ and $x > 0$. -/
theorem abs_mittagLeffler_one_neg_lt_one {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hx : 0 < x) :
    |Real.mittagLeffler α 1 (-x)| < 1 := by
  let y : ℝ := Real.sqrt x
  have hy : 0 < y := Real.sqrt_pos.mpr hx
  have habs_le : |Real.mittagLeffler α 1 (-x)| ≤
      ∫ s in Set.Ioi (0 : ℝ),
        |Real.cos (y * s ^ (-(α / 2)))| * ProbabilityTheory.stableSubDensity α 1 s := by
    have hml : Real.mittagLeffler α 1 (-x) = ∫ s in Set.Ioi (0 : ℝ),
        Real.cos (y * s ^ (-(α / 2))) * ProbabilityTheory.stableSubDensity α 1 s := by
      simpa [y, Real.sq_sqrt hx.le] using mittagLeffler_one_neg_sq_eq_setIntegral_cos hα₀ hα₂ y
    rw [hml, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq
      (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s)]
  have hint_abs : IntegrableOn (fun s : ℝ ↦
      |Real.cos (y * s ^ (-(α / 2)))| * ProbabilityTheory.stableSubDensity α 1 s) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrableOn_cos_mul_stableSubDensity α y).norm (fun s _ ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s)]) measurableSet_Ioi
  let g : ℝ → ℝ := fun s ↦
    (1 - |Real.cos (y * s ^ (-(α / 2)))|) * ProbabilityTheory.stableSubDensity α 1 s
  have hg_int : IntegrableOn g (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((ProbabilityTheory.integrableOn_stableSubDensity α 1).sub hint_abs)
      (fun s _ ↦ by dsimp only [g, Pi.sub_apply]; ring) measurableSet_Ioi
  let s₀ : ℝ := (y / (π / 2)) ^ (2 / α)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos (by positivity) _
  have hs₀_arg : y * s₀ ^ (-(α / 2)) = π / 2 := by
    dsimp only [s₀]
    rw [← Real.rpow_mul (by positivity), show 2 / α * -(α / 2) = -1 by field_simp [hα₀.ne'],
      Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hy.ne']
  have hg_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), g s := by
    refine setIntegral_pos_of_isOpen isOpen_Ioi hg_int
      (fun s _ ↦ mul_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one _))
        (ProbabilityTheory.stableSubDensity_nonneg α 1 s)) hs₀
      (((continuousAt_const.sub (continuous_abs.continuousAt.comp
        (Real.continuous_cos.continuousAt.comp (continuousAt_const.mul
          (Real.continuousAt_rpow_const s₀ (-(α / 2)) (Or.inl hs₀.ne')))))).mul
        (ProbabilityTheory.continuous_stableSubDensity α 1).continuousAt)) ?_
    dsimp only [g]; rw [hs₀_arg, Real.cos_pi_div_two, abs_zero, sub_zero, one_mul]
    exact (ProbabilityTheory.stableSubDensity_pos_iff hα₀ hα₂ one_pos).mpr hs₀
  have hdiff : ∫ s in Set.Ioi (0 : ℝ), g s = 1 - ∫ s in Set.Ioi (0 : ℝ),
      |Real.cos (y * s ^ (-(α / 2)))| * ProbabilityTheory.stableSubDensity α 1 s := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ (by dsimp only [g]; ring :
      g s = ProbabilityTheory.stableSubDensity α 1 s -
        |Real.cos (y * s ^ (-(α / 2)))| * ProbabilityTheory.stableSubDensity α 1 s),
      integral_sub (ProbabilityTheory.integrableOn_stableSubDensity α 1) hint_abs,
      ProbabilityTheory.setIntegral_stableSubDensity_Ioi hα₀ hα₂ one_pos]
  linarith

/-- Strict unit bound $|E_{\alpha, 1}(-t^\alpha)| < 1$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem abs_mittagLeffler_one_neg_rpow_lt_one {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 < t) :
    |Real.mittagLeffler α 1 (-t ^ α)| < 1 :=
  abs_mittagLeffler_one_neg_lt_one (lt_trans zero_lt_one hα₁) hα₂ (Real.rpow_pos_of_pos ht α)

/-- Strict unit bound $|E_{\alpha, 2}(-x)| < 1$ for all $0 < \alpha < 2$ and $x > 0$. -/
theorem abs_mittagLeffler_two_neg_lt_one {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hx : 0 < x) :
    |Real.mittagLeffler α 2 (-x)| < 1 := by
  have hint_abs : IntegrableOn (fun s : ℝ ↦ |Real.mittagLeffler α 1 (-x * s ^ α)|) (Set.Ioo 0 1) :=
    (continuous_abs.comp_continuousOn
      ((Real.contDiff_mittagLeffler hα₀ 1).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr hα₀.le)))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have habs_le : |Real.mittagLeffler α 2 (-x)| ≤
      ∫ s in Set.Ioo (0 : ℝ) 1, |Real.mittagLeffler α 1 (-x * s ^ α)| := by
    rw [mittagLeffler_two_eq_setIntegral_one hα₀ (-x), ← Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (fun s : ℝ ↦ Real.mittagLeffler α 1 (-x * s ^ α))
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo 0 1) :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hg_pos : 0 < ∫ s in Set.Ioo (0 : ℝ) 1, (1 - |Real.mittagLeffler α 1 (-x * s ^ α)|) := by
    refine setIntegral_pos_of_isOpen isOpen_Ioo (h1_int.sub hint_abs) (fun s hs ↦ ?_)
      (s₀ := 1 / 2) (by norm_num)
      (continuousAt_const.sub (continuous_abs.continuousAt.comp
        ((Real.contDiff_mittagLeffler hα₀ 1).continuous.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_rpow_const (1 / 2) α (Or.inr hα₀.le)))))) ?_
    · have hlt := abs_mittagLeffler_one_neg_lt_one hα₀ hα₂
        (mul_pos hx (Real.rpow_pos_of_pos hs.1 α))
      rw [show -x * s ^ α = -(x * s ^ α) by ring]; linarith
    · have hlt := abs_mittagLeffler_one_neg_lt_one hα₀ hα₂
        (mul_pos hx (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) α))
      rw [show -x * (1 / 2 : ℝ) ^ α = -(x * (1 / 2 : ℝ) ^ α) by ring]; linarith
  rw [integral_sub h1_int hint_abs, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul] at hg_pos
  linarith

/-- Strict unit bound $|E_{\alpha, 2}(-t^\alpha)| < 1$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem abs_mittagLeffler_two_neg_rpow_lt_one {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 < t) :
    |Real.mittagLeffler α 2 (-t ^ α)| < 1 :=
  abs_mittagLeffler_two_neg_lt_one (lt_trans zero_lt_one hα₁) hα₂ (Real.rpow_pos_of_pos ht α)

/-- Strict upper bound $|E_{\alpha, 3}(-x)| < 1 / 2$ for all $0 < \alpha < 2$ and $x > 0$. -/
theorem abs_mittagLeffler_three_neg_lt_half {α x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hx : 0 < x) :
    |Real.mittagLeffler α 3 (-x)| < 1 / 2 := by
  have hint_abs : IntegrableOn (fun s : ℝ ↦ (1 - s) * |Real.mittagLeffler α 1 (-x * s ^ α)|)
      (Set.Ioo 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul (continuous_abs.comp_continuousOn
      ((Real.contDiff_mittagLeffler hα₀ 1).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun _ _ ↦ Or.inr hα₀.le))))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_lin : IntegrableOn (fun s : ℝ ↦ 1 - s) (Set.Ioo 0 1) :=
    (continuousOn_const.sub continuousOn_id).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have habs_le : |Real.mittagLeffler α 3 (-x)| ≤
      ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) * |Real.mittagLeffler α 1 (-x * s ^ α)| := by
    rw [mittagLeffler_three_eq_setIntegral_one hα₀ (-x), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq
      (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
  let g : ℝ → ℝ := fun s ↦ (1 - s) * (1 - |Real.mittagLeffler α 1 (-x * s ^ α)|)
  have hg_int : IntegrableOn g (Set.Ioo 0 1) :=
    IntegrableOn.congr_fun (hint_lin.sub hint_abs) (fun s _ ↦ by dsimp only [g, Pi.sub_apply]; ring)
      measurableSet_Ioo
  have hg_pos : 0 < ∫ s in Set.Ioo (0 : ℝ) 1, g s := by
    refine setIntegral_pos_of_isOpen isOpen_Ioo hg_int (fun s hs ↦ ?_) (s₀ := 1 / 2) (by norm_num)
      ((continuousAt_const.sub continuousAt_id).mul (continuousAt_const.sub
        (continuous_abs.continuousAt.comp
          ((Real.contDiff_mittagLeffler hα₀ 1).continuous.continuousAt.comp
            (continuousAt_const.mul (Real.continuousAt_rpow_const (1 / 2) α (Or.inr hα₀.le))))))) ?_
    · dsimp only [g]
      have hlt := abs_mittagLeffler_one_neg_lt_one hα₀ hα₂
        (mul_pos hx (Real.rpow_pos_of_pos hs.1 α))
      rw [show -x * s ^ α = -(x * s ^ α) by ring]
      exact mul_nonneg (sub_nonneg.mpr hs.2.le) (by linarith)
    · dsimp only [g]
      have hlt := abs_mittagLeffler_one_neg_lt_one hα₀ hα₂
        (mul_pos hx (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) α))
      rw [show -x * (1 / 2 : ℝ) ^ α = -(x * (1 / 2 : ℝ) ^ α) by ring]; nlinarith
  have hlin_val : ∫ s in Set.Ioo (0 : ℝ) 1, (1 - s) = 1 / 2 := by
    have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1) (b := 2) zero_lt_one zero_lt_two
    rw [intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      ProbabilityTheory.beta_one_left zero_lt_two] at hbeta
    refine (setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_).trans hbeta
    rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioo fun s _ ↦
      (by dsimp only [g]; ring : g s = (1 - s) - (1 - s) * |Real.mittagLeffler α 1 (-x * s ^ α)|),
    integral_sub hint_lin hint_abs, hlin_val] at hg_pos
  linarith

private lemma sq_mul_mittagLeffler_two_three_neg_sq (z : ℝ) :
    z ^ 2 * Real.mittagLeffler 2 3 (-z ^ 2) = 1 - Real.cos z := by
  have h := Real.mul_mittagLeffler_add_left (α := 2) zero_lt_two 1 (-z ^ 2)
  rw [show (2 : ℝ) + 1 = 3 by norm_num, Real.mittagLeffler_two_one_neg_sq, Real.Gamma_one,
    inv_one] at h
  linarith

private lemma mittagLeffler_two_three_neg_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.mittagLeffler 2 3 (-u) := by
  rcases hu.eq_or_lt with rfl | hpos
  · rw [neg_zero, Real.mittagLeffler_zero]
    exact inv_nonneg.mpr (Real.Gamma_pos_of_pos (by norm_num)).le
  · have h := sq_mul_mittagLeffler_two_three_neg_sq (Real.sqrt u)
    rw [Real.sq_sqrt hpos.le] at h
    nlinarith [sub_nonneg.mpr (Real.cos_le_one (Real.sqrt u))]

private lemma mittagLeffler_two_three_neg_pi_sq_pos :
    0 < Real.mittagLeffler 2 3 (-π ^ 2) := by
  have h := sq_mul_mittagLeffler_two_three_neg_sq π
  rw [Real.cos_pi] at h
  have hpi2 : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [show Real.mittagLeffler 2 3 (-π ^ 2) = 2 / π ^ 2 by field_simp [hpi2.ne']; linarith]
  positivity

private lemma mittagLeffler_three_halves_neg_pos {α ξ : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hξ : 0 < ξ) :
    0 < Real.mittagLeffler α (3 / 2 * α) (-ξ) := by
  have hsub := mittagLeffler_neg_eq_subordination_two hα₀ hα₂ (β := 3 / 2 * α) (by positivity)
    hξ.le
  rw [show 2 * (3 / 2 * α) / α = 3 by field_simp [hα₀.ne']] at hsub
  rw [hsub]; refine mul_pos (by positivity) ?_
  let g : ℝ → ℝ := fun s ↦ s ^ (-(3 / 2 * α)) *
    Real.mittagLeffler 2 3 (-ξ * s ^ (-α)) * ProbabilityTheory.stableSubDensity α 1 s
  have hbd : ∀ u ≥ 0, |Real.mittagLeffler 2 3 (-u)| ≤ 1 / 2 := by
    intro u hu
    rcases hu.eq_or_lt with rfl | hupos
    · have hG3 : Real.Gamma 3 = 2 := by
        rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
          show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
        norm_num
      rw [neg_zero, Real.mittagLeffler_zero, hG3]; norm_num
    · have h := sq_mul_mittagLeffler_two_three_neg_sq (Real.sqrt u)
      have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt u)
      rw [Real.sq_sqrt hupos.le] at h h1
      rw [abs_of_nonneg (mittagLeffler_two_three_neg_nonneg hupos.le)]; nlinarith
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    refine ((ProbabilityTheory.integrableOn_rpow_neg_mul_stableSubDensity hα₀ hα₂ one_pos
      (r := 3 / 2 * α) (by positivity)).const_mul (1 / 2)).mono'
      ((((ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne').mul
        ((Real.contDiff_mittagLeffler zero_lt_two 3).continuous.comp_continuousOn
          (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
            fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')))).mul
        (ProbabilityTheory.continuous_stableSubDensity α 1).continuousOn).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := mem_Ioi.mp hs
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs0 _),
      abs_of_nonneg (ProbabilityTheory.stableSubDensity_nonneg α 1 s),
      show -ξ * s ^ (-α) = -(ξ * s ^ (-α)) by ring]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbd _ (mul_nonneg hξ.le (Real.rpow_nonneg hs0.le _)))
        (Real.rpow_nonneg hs0.le _))
      (ProbabilityTheory.stableSubDensity_nonneg α 1 s)).trans_eq (by ring)
  let s₀ : ℝ := (Real.sqrt ξ / π) ^ (2 / α)
  have hs₀ : 0 < s₀ := Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.mpr hξ) Real.pi_pos) _
  have hs₀_arg : -ξ * s₀ ^ (-α) = -π ^ 2 := by
    dsimp only [s₀]
    rw [← Real.rpow_mul (by positivity), show 2 / α * -α = -2 by field_simp [hα₀.ne'],
      show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
      Real.rpow_natCast, div_pow, Real.sq_sqrt hξ.le, inv_div]
    field_simp [hξ.ne']
  refine setIntegral_pos_of_isOpen isOpen_Ioi hg_int (fun s hs ↦ ?_) hs₀
    ((((Real.continuousAt_rpow_const s₀ (-(3 / 2 * α)) (Or.inl hs₀.ne')).mul
      ((Real.contDiff_mittagLeffler zero_lt_two 3).continuous.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_rpow_const s₀ (-α) (Or.inl hs₀.ne'))))).mul
      (ProbabilityTheory.continuous_stableSubDensity α 1).continuousAt)) ?_
  · have hs0 : 0 < s := mem_Ioi.mp hs
    change 0 ≤ s ^ (-(3 / 2 * α)) *
      Real.mittagLeffler 2 3 (-ξ * s ^ (-α)) * ProbabilityTheory.stableSubDensity α 1 s
    rw [show -ξ * s ^ (-α) = -(ξ * s ^ (-α)) by ring]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _)
      (mittagLeffler_two_three_neg_nonneg (mul_nonneg hξ.le (Real.rpow_nonneg hs0.le _))))
      (ProbabilityTheory.stableSubDensity_nonneg α 1 s)
  · rw [hs₀_arg]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hs₀ _) mittagLeffler_two_three_neg_pi_sq_pos)
      ((ProbabilityTheory.stableSubDensity_pos_iff hα₀ hα₂ one_pos).mpr hs₀)

/-- Strict positivity $E_{\alpha, \beta}(-x) > 0$ for all $0 < \alpha < 2$,
$\beta \ge \frac{3}{2}\alpha$, and $x > 0$. -/
theorem mittagLeffler_neg_pos_of_ge_three_halves_mul {α β x : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ : 3 / 2 * α ≤ β) (hx : 0 < x) :
    0 < Real.mittagLeffler α β (-x) := by
  rcases hβ.eq_or_lt with rfl | hlt
  · exact mittagLeffler_three_halves_neg_pos hα₀ hα₂ hx
  · rw [mittagLeffler_eq_setIntegral_beta hα₀ (γ := 3 / 2 * α) (by positivity) hlt (-x)]
    refine mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (sub_pos.mpr hlt))) ?_
    let g : ℝ → ℝ := fun s ↦ (1 - s) ^ (β - 3 / 2 * α - 1) * s ^ (3 / 2 * α - 1) *
      Real.mittagLeffler α (3 / 2 * α) (-(x * s ^ α))
    have hcont_ml : ContinuousOn (fun s : ℝ ↦ Real.mittagLeffler α (3 / 2 * α) (-(x * s ^ α)))
        (Set.Icc 0 1) :=
      (Real.contDiff_mittagLeffler hα₀ (3 / 2 * α)).continuous.comp_continuousOn
        ((continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα₀.le)).neg)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_ml
    have hg_int : IntegrableOn g (Set.Ioo 0 1) := by
      refine (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
        (a := 3 / 2 * α) (b := β - 3 / 2 * α)).mpr
        ⟨by positivity, sub_pos.mpr hlt⟩).const_mul (max M 0)).mono'
        ((((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ Or.inl (sub_ne_zero.mpr (mem_Ioo.mp hs).2.ne')).mul
          (ContinuousOn.rpow_const continuousOn_id
            fun s hs ↦ Or.inl (mem_Ioo.mp hs).1.ne')).mul
          (hcont_ml.mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      dsimp only [g]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      exact (mul_le_mul_of_nonneg_left ((hM s (Ioo_subset_Icc_self hs)).trans (le_max_left M 0))
        (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (Real.rpow_nonneg hs.1.le _))).trans_eq (by ring)
    refine setIntegral_pos_of_isOpen isOpen_Ioo (hg_int.congr_fun
      (fun s _ ↦ by dsimp only [g]; rw [neg_mul]) measurableSet_Ioo)
      (fun s hs ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
        (Real.rpow_nonneg hs.1.le _))
        (by rw [neg_mul]
            exact (mittagLeffler_three_halves_neg_pos hα₀ hα₂
              (mul_pos hx (Real.rpow_pos_of_pos hs.1 α))).le))
      (s₀ := 1 / 2) (by norm_num)
      ((((Real.continuousAt_rpow_const (1 - 1 / 2) (β - 3 / 2 * α - 1)
          (Or.inl (by norm_num))).comp (continuousAt_const.sub continuousAt_id)).mul
        (Real.continuousAt_rpow_const (1 / 2) (3 / 2 * α - 1) (Or.inl (by norm_num)))).mul
        ((Real.contDiff_mittagLeffler hα₀ (3 / 2 * α)).continuous.continuousAt.comp
          (continuousAt_const.mul (Real.continuousAt_rpow_const (1 / 2) α (Or.inr hα₀.le)))))
      (by rw [neg_mul]
          exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (Real.rpow_pos_of_pos (by norm_num) _))
            (mittagLeffler_three_halves_neg_pos hα₀ hα₂
              (mul_pos hx (Real.rpow_pos_of_pos (by norm_num) α))))

/-- Strict positivity $E_{\alpha, \beta}(x) > 0$ on all of $\mathbb{R}$ whenever $0 < \alpha < 2$
and $\beta \ge \frac{3}{2}\alpha$. -/
theorem mittagLeffler_pos_of_ge_three_halves_mul {α β : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hβ : 3 / 2 * α ≤ β) (x : ℝ) :
    0 < Real.mittagLeffler α β x := by
  by_cases hx : 0 ≤ x
  · exact Real.mittagLeffler_pos hα₀ (lt_of_lt_of_le (by positivity) hβ) hx
  · push Not at hx
    simpa using mittagLeffler_neg_pos_of_ge_three_halves_mul hα₀ hα₂ hβ (neg_pos.mpr hx)

/-- Strict positivity $0 < E_{\alpha, 3}(-x)$ for $1 < \alpha < 2$ and $x > 0$. -/
theorem mittagLeffler_three_neg_pos {α x : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hx : 0 < x) :
    0 < Real.mittagLeffler α 3 (-x) :=
  mittagLeffler_neg_pos_of_ge_three_halves_mul (lt_trans zero_lt_one hα₁) hα₂ (by linarith) hx

/-- Strict positivity $0 < E_{\alpha, 3}(-t^\alpha)$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem mittagLeffler_three_neg_rpow_pos {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (ht : 0 < t) :
    0 < Real.mittagLeffler α 3 (-t ^ α) :=
  mittagLeffler_three_neg_pos hα₁ hα₂ (Real.rpow_pos_of_pos ht α)

/-- Strict upper bound $|E_{\alpha, 3}(-t^\alpha)| < 1 / 2$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem abs_mittagLeffler_three_neg_rpow_lt_half {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 < t) :
    |Real.mittagLeffler α 3 (-t ^ α)| < 1 / 2 :=
  abs_mittagLeffler_three_neg_lt_half (lt_trans zero_lt_one hα₁) hα₂ (Real.rpow_pos_of_pos ht α)

/-- Strict upper bound $E_{\alpha, 3}(-t^\alpha) < 1 / 2$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem mittagLeffler_three_neg_rpow_lt_half {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 < t) :
    Real.mittagLeffler α 3 (-t ^ α) < 1 / 2 :=
  (le_abs_self _).trans_lt (abs_mittagLeffler_three_neg_rpow_lt_half hα₁ hα₂ ht)

/-- Two-sided estimate $0 < E_{\alpha, 3}(-t^\alpha) < 1 / 2$ for $1 < \alpha < 2$ and $t > 0$. -/
theorem mittagLeffler_three_neg_rpow_pos_and_lt_half {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (ht : 0 < t) :
    0 < Real.mittagLeffler α 3 (-t ^ α) ∧ Real.mittagLeffler α 3 (-t ^ α) < 1 / 2 :=
  ⟨mittagLeffler_three_neg_rpow_pos hα₁ hα₂ ht, mittagLeffler_three_neg_rpow_lt_half hα₁ hα₂ ht⟩

/-! ### Non-Local Boussinesq Spectral Denominator and Asymptotic Decay -/

/-- The non-local Boussinesq spectral denominator
$$(E_{\alpha, 2}(-t^\alpha))^2 + E_{\alpha, 3}(-t^\alpha)\bigl(1 - E_{\alpha, 1}(-t^\alpha)\bigr)$$
arising in the Fourier representation of the non-local problem. -/
noncomputable def boussinesqDenom (α t : ℝ) : ℝ :=
  (Real.mittagLeffler α 2 (-t ^ α)) ^ 2 +
    Real.mittagLeffler α 3 (-t ^ α) * (1 - Real.mittagLeffler α 1 (-t ^ α))

/-- Unfolding lemma for `boussinesqDenom`. -/
theorem boussinesqDenom_def (α t : ℝ) :
    boussinesqDenom α t =
      (Real.mittagLeffler α 2 (-t ^ α)) ^ 2 +
        Real.mittagLeffler α 3 (-t ^ α) * (1 - Real.mittagLeffler α 1 (-t ^ α)) :=
  rfl

/-- Value of `boussinesqDenom` at $t = 0$ when $\alpha > 0$. -/
@[simp, grind =]
theorem boussinesqDenom_zero {α : ℝ} (hα : 0 < α) :
    boussinesqDenom α 0 = 1 := by
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  rw [boussinesqDenom_def, Real.zero_rpow hα.ne', neg_zero]
  simp_rw [Real.mittagLeffler_zero]
  rw [Real.Gamma_one, hG2, inv_one]; ring

/-- Continuity of `t ↦ boussinesqDenom α t` on $[0, \infty)$ for $\alpha > 0$. -/
theorem continuousOn_boussinesqDenom_Ici {α : ℝ} (hα : 0 < α) :
    ContinuousOn (boussinesqDenom α) (Set.Ici 0) := by
  have hrpow : ContinuousOn (fun t : ℝ ↦ -t ^ α) (Set.Ici 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα.le).neg
  exact (((Real.contDiff_mittagLeffler hα 2).continuous.comp_continuousOn hrpow).pow 2).add
    (((Real.contDiff_mittagLeffler hα 3).continuous.comp_continuousOn hrpow).mul
      (continuousOn_const.sub
        ((Real.contDiff_mittagLeffler hα 1).continuous.comp_continuousOn hrpow)))

/-- Strict positivity of `boussinesqDenom α t` for all $1 < \alpha < 2$ and $t \ge 0$. -/
theorem boussinesqDenom_pos {α t : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (ht : 0 ≤ t) :
    0 < boussinesqDenom α t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [boussinesqDenom_zero (lt_trans zero_lt_one hα₁)]; exact zero_lt_one
  · rw [boussinesqDenom_def]
    have hsq : 0 ≤ (Real.mittagLeffler α 2 (-t ^ α)) ^ 2 := sq_nonneg _
    have h3 : 0 < Real.mittagLeffler α 3 (-t ^ α) := mittagLeffler_three_neg_rpow_pos hα₁ hα₂ ht_pos
    have h1 : 0 < 1 - Real.mittagLeffler α 1 (-t ^ α) := by
      linarith [abs_mittagLeffler_one_neg_rpow_lt_one hα₁ hα₂ ht_pos,
        le_abs_self (Real.mittagLeffler α 1 (-t ^ α))]
    nlinarith

/-- Uniform positive lower bound $C_0 > 0$ for `boussinesqDenom α t` on every compact interval
$[0, M]$ ($M \ge 0$) when $1 < \alpha < 2$. -/
theorem exists_pos_le_boussinesqDenom_Icc {α M : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hM : 0 ≤ M) :
    ∃ C₀ > 0, ∀ t ∈ Set.Icc 0 M, C₀ ≤ boussinesqDenom α t := by
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hM)
    ((continuousOn_boussinesqDenom_Ici (lt_trans zero_lt_one hα₁)).mono fun _ ht ↦ ht.1)
  exact ⟨boussinesqDenom α t₀, boussinesqDenom_pos hα₁ hα₂ ht₀_mem.1, fun t ht ↦ ht₀_min ht⟩

/-- Strict uniform positive lower bound $C_0 > 0$ for `boussinesqDenom α t` on every bounded
half-open interval $(0, M]$ ($M > 0$) when $1 < \alpha < 2$. -/
theorem exists_pos_lt_boussinesqDenom_Ioc {α M : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) (hM : 0 < M) :
    ∃ C₀ > 0, ∀ t ∈ Set.Ioc 0 M, C₀ < boussinesqDenom α t := by
  obtain ⟨C₁, hC₁, hle⟩ := exists_pos_le_boussinesqDenom_Icc hα₁ hα₂ hM.le
  exact ⟨C₁ / 2, half_pos hC₁, fun t ht ↦
    (half_lt_self hC₁).trans_le (hle t (Ioc_subset_Icc_self ht))⟩

/-- Rewrites the modal spectral denominator at frequency parameter $\mu \ge 0$ and horizon
$T \ge 0$ in terms of `boussinesqDenom` via the scaling $t = \mu^{2 / \alpha} T$. -/
theorem boussinesqModalDenom_eq_boussinesqDenom {α μ T : ℝ} (hα : 0 < α) (hμ : 0 ≤ μ)
    (hT : 0 ≤ T) :
    (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)) ^ 2 +
        Real.mittagLeffler α 3 (-μ ^ 2 * T ^ α) *
          (1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)) =
      boussinesqDenom α (μ ^ (2 / α) * T) := by
  have hpow : -(μ ^ (2 / α) * T) ^ α = -μ ^ 2 * T ^ α := by
    rw [Real.mul_rpow (Real.rpow_nonneg hμ _) hT, ← Real.rpow_mul hμ,
      div_mul_cancel₀ 2 hα.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [boussinesqDenom_def, hpow]

/-- Uniform positive lower bound $C_0 > 0$ for the modal spectral denominator across bounded
positive frequencies $\mu \in (0, \nu]$ ($\nu > 0$, $T > 0$) when $1 < \alpha < 2$. -/
theorem exists_pos_lt_boussinesqModalDenom {α ν T : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2)
    (hν : 0 < ν) (hT : 0 < T) :
    ∃ C₀ > 0, ∀ μ ∈ Set.Ioc 0 ν,
      C₀ < (Real.mittagLeffler α 2 (-μ ^ 2 * T ^ α)) ^ 2 +
        Real.mittagLeffler α 3 (-μ ^ 2 * T ^ α) *
          (1 - Real.mittagLeffler α 1 (-μ ^ 2 * T ^ α)) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  obtain ⟨C₀, hC₀, hlt⟩ := exists_pos_lt_boussinesqDenom_Ioc hα₁ hα₂
    (mul_pos (Real.rpow_pos_of_pos hν (2 / α)) hT)
  refine ⟨C₀, hC₀, fun μ hμ ↦ ?_⟩
  rw [boussinesqModalDenom_eq_boussinesqDenom hα₀ hμ.1.le hT.le]
  exact hlt (μ ^ (2 / α) * T) ⟨mul_pos (Real.rpow_pos_of_pos hμ.1 _) hT,
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hμ.1.le hμ.2 (by positivity)) hT.le⟩

/-- The intermediate product $E_{\alpha, 3}(-t^\alpha)(1 - E_{\alpha, 1}(-t^\alpha))$ vanishes as
$t \to 0^+$, so it admits no positive uniform lower bound near $t = 0$. -/
theorem tendsto_mittagLeffler_three_mul_one_sub_nhdsGT_zero {α : ℝ} (hα₀ : 0 < α) :
    Tendsto (fun t : ℝ ↦
      Real.mittagLeffler α 3 (-t ^ α) * (1 - Real.mittagLeffler α 1 (-t ^ α)))
      (𝓝[>] 0) (𝓝 0) := by
  have hrpow : ContinuousAt (fun t : ℝ ↦ -t ^ α) 0 :=
    (Real.continuousAt_rpow_const 0 α (Or.inr hα₀.le)).neg
  have hcont : ContinuousAt (fun t : ℝ ↦
      Real.mittagLeffler α 3 (-t ^ α) * (1 - Real.mittagLeffler α 1 (-t ^ α))) 0 :=
    ((Real.contDiff_mittagLeffler hα₀ 3).continuous.continuousAt.comp hrpow).mul
      (continuousAt_const.sub
        ((Real.contDiff_mittagLeffler hα₀ 1).continuous.continuousAt.comp hrpow))
  have hval : Real.mittagLeffler α 3 (-(0 : ℝ) ^ α) *
      (1 - Real.mittagLeffler α 1 (-(0 : ℝ) ^ α)) = 0 := by
    rw [Real.zero_rpow hα₀.ne', neg_zero]
    simp_rw [Real.mittagLeffler_zero]
    rw [Real.Gamma_one, inv_one, sub_self, mul_zero]
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_mittagLeffler_neg_rpow_atTop {α : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (β : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.mittagLeffler α β (-t ^ α)) atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα₀ hα₂ β
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := C)).div_atTop
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_rpow_atTop hα₀)))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]; exact hbd (t ^ α) (Real.rpow_nonneg ht α)

/-- For $1 < \alpha < 2$, `boussinesqDenom α t` converges to $0$ as $t \to +\infty$. -/
theorem tendsto_boussinesqDenom_atTop {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    Tendsto (boussinesqDenom α) atTop (𝓝 0) := by
  have hα₀ : 0 < α := lt_trans zero_lt_one hα₁
  have h1 := tendsto_mittagLeffler_neg_rpow_atTop hα₀ hα₂ 1
  have h2 := tendsto_mittagLeffler_neg_rpow_atTop hα₀ hα₂ 2
  have h3 := tendsto_mittagLeffler_neg_rpow_atTop hα₀ hα₂ 3
  have hcomb := (h2.pow 2).add (h3.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1))
  rw [funext (boussinesqDenom_def α)]
  simpa using hcomb

/-- No positive constant $C_0 > 0$ can lower-bound `boussinesqDenom α t` uniformly on all of
$(0, \infty)$ when $1 < \alpha < 2$. -/
theorem not_exists_pos_lt_boussinesqDenom_Ioi {α : ℝ} (hα₁ : 1 < α) (hα₂ : α < 2) :
    ¬ ∃ C₀ > 0, ∀ t > 0, C₀ < boussinesqDenom α t := by
  rintro ⟨C₀, hC₀, hbd⟩
  have hev := (tendsto_boussinesqDenom_atTop hα₁ hα₂).eventually (gt_mem_nhds hC₀)
  obtain ⟨t, ht₁, ht₂⟩ := (eventually_gt_atTop (0 : ℝ)).and hev |>.exists
  exact lt_asymm (hbd t ht₁) ht₂

end Papers.arxiv_2404_11486
