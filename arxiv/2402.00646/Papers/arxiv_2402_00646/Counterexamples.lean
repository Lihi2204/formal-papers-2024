module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thien Duc Hua, Mohammadali Mohammadi, Hien
   Quoc Ngo, Michail Matthaiou, "Cell-Free Massive MIMO SWIPT with Beyond Diagonal
   Reconfigurable Intelligent Surfaces", arXiv:2402.00646 (v1),
   https://arxiv.org/abs/2402.00646, DOI: https://doi.org/10.1109/WCNC57260.2024.10571002.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00646.SystemModel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Source Discrepancy Counterexamples for BD-RIS-Assisted Cell-Free Massive MIMO SWIPT

Formalizes explicit, genuine-carrier counterexamples demonstrating the exact mathematical
discrepancies in `arXiv:2402.00646v1` (Section III, Section IV, Appendix A, and Appendix B).

## Main declarations

* `Papers.arxiv_2402_00646.logisticHarvestedPower`,
  `Papers.arxiv_2402_00646.logisticZeroInputOffset`,
  `Papers.arxiv_2402_00646.normalizedHarvestedEnergy`:
  the sigmoidal non-linear energy-harvesting power curve `\Lambda(E)` and normalized harvested
  energy `\Phi(E)`.
* `Papers.arxiv_2402_00646.counterexample_logistic_jensen_global_convexity`:
  strict failure of global convexity and the unrestricted Jensen lower bound for `\Lambda` and
  `\Phi` on the Section IV circuit parameters (`\xi = 150`, `\chi = 0.014`, `\phi = 0.024`) over a
  symmetric two-point probability distribution supported in `[\chi, \infty)`.
* `Papers.arxiv_2402_00646.counterexample_appendixA_cross_moment_factor`:
  exact evaluation `\mathbb{E}[2 a d] = 16 \neq 8` on non-degenerate BD-RIS system parameters
  (`L = 2`, `N = 2`, `\beta_{mj}^E = 1`, `\Omega_m = I_2`, `\Psi_j = I_2`, `\Theta = I_2`),
  demonstrating the missing factor of `2` in Appendix A `eq:Ex_2ad`.
* `Papers.arxiv_2402_00646.counterexample_appendixB_trace_parenthesization`:
  exact arithmetic discrepancy `4 - 2 / 4 = 7 / 2 \neq 1 / 2 = (4 - 2) / 4` between the literal
  parenthesization `(L - K / L)` in Appendix B and `(L - K) / L`.
* `Papers.arxiv_2402_00646.counterexample_eq_el_average_parenthesization`:
  exact arithmetic discrepancy `195 \neq 768` between the literal operator-precedence reading of
  `eq:El_average` and the parenthesized form used in `eq:El_average:PPZF`.

## Source correspondence

* `main.tex` (`arXiv:2402.00646v1`, Section III, lines 680–785;
  Section IV, lines 879–882; Appendix A, lines 1063–1070; Appendix B, lines 1110–1112):
  * Eq. (`eq:NLEH`, line 684) and Eq. (`eq:PsiEl`, line 690): `logisticHarvestedPower`,
    `logisticZeroInputOffset`, `normalizedHarvestedEnergy`.
  * Line 699, Eq. (`eq:Jensen`, line 703), Eq. (`eq:NLEH:av_bound`, line 759), and Section IV
    parameters (line 880): `counterexample_logistic_jensen_global_convexity`.
  * Appendix A, Eq. (`eq:Ex_2ad`, line 1066): `counterexample_appendixA_cross_moment_factor`.
  * Appendix B (line 1111): `counterexample_appendixB_trace_parenthesization`.
  * Section III, Eq. (`eq:El_average`, lines 713–722) vs. Eq. (`eq:El_average:PPZF`, lines
    768–778): `counterexample_eq_el_average_parenthesization`.

## Formalization Notes

* **Unrestricted convexity and Jensen lower bound on logistic EH (Section III, lines 699–707,
  759)**: The logistic function `\Lambda(E) = \phi / (1 + \exp(-\xi (E - \chi)))` is convex only
  on `(-\infty, \chi]` and strictly concave on `[\chi, \infty)`. On the Section IV circuit
  parameters (`\xi = 150`, `\chi = 0.014`, `\phi = 0.024`, line 880) and the two-point law
  `\frac{1}{2}\delta_{0.02} + \frac{1}{2}\delta_{0.04}` supported in `[\chi, \infty)`, Jensen's
  inequality reverses strictly (`counterexample_logistic_jensen_global_convexity`).
* **Missing factor of `2` in `\mathbb{E}\{2 a d\}` (Appendix A, `eq:Ex_2ad`, line 1066)**: The
  printed right-hand side `L^2 \beta_{mj}^E \mathrm{tr}(\Theta^H \Omega_m \Theta \Psi_j)` omits the
  leading factor `2`; for `L = N = 2` and identity matrices (`\beta_{mj}^E = 1`), the true
  expectation is `16` whereas the printed formula evaluates to `8`
  (`counterexample_appendixA_cross_moment_factor`).
* **Missing outer parentheses in Appendix B scalar prefactor (Appendix B, line 1111)**: The text
  prints `\mathbb{E}\{\mathbf{B}_m\} = (L - K/L)\mathbf{I}_L` rather than `((L - K)/L)\mathbf{I}_L`
  (`7/2 \neq 1/2` at `L = 4, K = 2`, `counterexample_appendixB_trace_parenthesization`).
* **Missing outer parentheses in `eq:El_average` (Section III, lines 713–722)**: Line 722 closes
  with `+ 1` without outer parentheses around the bracketed sum multiplied by
  `(\tau_c - \tau)\sigma_n^2`, differing from `eq:El_average:PPZF` (`195 \neq 768`,
  `counterexample_eq_el_average_parenthesization`).
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2402_00646

/-! ### 1. Logistic Non-Linear Energy Harvesting Model and Jensen Counterexample -/

/-- Traditional sigmoidal logistic energy-harvesting power curve
`\Lambda(E) = \phi / (1 + \exp(-\xi (E - \chi)))` with maximum DC output power `\phi` and circuit
parameters `\xi`, `\chi`. -/
@[expose] noncomputable def logisticHarvestedPower (φ ξ χ E : ℝ) : ℝ :=
  φ / (1 + Real.exp (-ξ * (E - χ)))

@[simp]
theorem logisticHarvestedPower_def (φ ξ χ E : ℝ) :
    logisticHarvestedPower φ ξ χ E = φ / (1 + Real.exp (-ξ * (E - χ))) := rfl

/-- Zero-input logistic response offset `\nu = 1 / (1 + \exp(\xi \chi))`. -/
@[expose] noncomputable def logisticZeroInputOffset (ξ χ : ℝ) : ℝ :=
  1 / (1 + Real.exp (ξ * χ))

@[simp]
theorem logisticZeroInputOffset_def (ξ χ : ℝ) :
    logisticZeroInputOffset ξ χ = 1 / (1 + Real.exp (ξ * χ)) := rfl

/-- Normalized harvested energy `\Phi(E) = (\Lambda(E) - \phi \nu) / (1 - \nu)` guaranteeing a zero
input-output response at `E = 0`. -/
@[expose] noncomputable def normalizedHarvestedEnergy (φ ξ χ E : ℝ) : ℝ :=
  (logisticHarvestedPower φ ξ χ E - φ * logisticZeroInputOffset ξ χ) /
    (1 - logisticZeroInputOffset ξ χ)

@[simp]
theorem normalizedHarvestedEnergy_def (φ ξ χ E : ℝ) :
    normalizedHarvestedEnergy φ ξ χ E =
      (logisticHarvestedPower φ ξ χ E - φ * logisticZeroInputOffset ξ χ) /
        (1 - logisticZeroInputOffset ξ χ) := rfl

private lemma exp_neg_zero_point_nine_ge : (343 / 1000 : ℝ) ≤ Real.exp (-0.9) := by
  have h1 : (0.7 : ℝ) ≤ Real.exp (-0.3) := by linarith [Real.add_one_le_exp (-0.3 : ℝ)]
  have h2 : (0.7 : ℝ) ^ 3 ≤ Real.exp (-0.3) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
  rw [← Real.exp_nat_mul] at h2
  have heq : ((3 : ℕ) : ℝ) * (-0.3) = -0.9 := by norm_num
  rw [heq] at h2
  linarith

private lemma exp_neg_two_point_four_le : Real.exp (-2.4) ≤ ((1.4 : ℝ) ^ 6)⁻¹ := by
  have h1 : (1.4 : ℝ) ≤ Real.exp 0.4 := by linarith [Real.add_one_le_exp (0.4 : ℝ)]
  have h2 : (1.4 : ℝ) ^ 6 ≤ Real.exp 0.4 ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at h2
  have heq : ((6 : ℕ) : ℝ) * 0.4 = 2.4 := by norm_num
  rw [heq] at h2
  have h3 : (Real.exp 2.4)⁻¹ ≤ ((1.4 : ℝ) ^ 6)⁻¹ :=
    inv_anti₀ (by norm_num) h2
  rwa [← Real.exp_neg] at h3

private lemma logistic_midpoint_strict_concave :
    (1 / 2 : ℝ) * logisticHarvestedPower 0.024 150 0.014 0.02 +
        (1 / 2 : ℝ) * logisticHarvestedPower 0.024 150 0.014 0.04 <
      logisticHarvestedPower 0.024 150 0.014 ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) := by
  simp only [logisticHarvestedPower_def]
  have he1 : -150 * ((0.02 : ℝ) - 0.014) = -0.9 := by norm_num
  have he2 : -150 * ((0.04 : ℝ) - 0.014) = -3.9 := by norm_num
  have he3 : -150 * (((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) - 0.014) = -2.4 := by norm_num
  rw [he1, he2, he3]
  have hterm1 : (0.024 : ℝ) / (1 + Real.exp (-0.9)) ≤ 0.024 / (1 + 343 / 1000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (add_le_add_right exp_neg_zero_point_nine_ge 1)
  have hterm2 : (0.024 : ℝ) / (1 + Real.exp (-3.9)) < 0.024 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.exp_pos (-3.9 : ℝ)]
  have hmid : (0.024 : ℝ) / (1 + ((1.4 : ℝ) ^ 6)⁻¹) ≤ 0.024 / (1 + Real.exp (-2.4)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (add_le_add_right exp_neg_two_point_four_le 1)
  linarith

/-- **Counterexample to Global Convexity and Unrestricted Jensen Lower Bound (`eq:Jensen`,
`eq:NLEH:av_bound`)**: on the Section IV circuit parameters (`\xi = 150`, `\chi = 0.014`,
`\phi = 0.024`) and the symmetric two-point probability measure
`\mu = \frac{1}{2}\delta_{0.02} + \frac{1}{2}\delta_{0.04}` supported inside `[\chi, \infty)`,
both `\Lambda` and `\Phi` strictly reverse Jensen's inequality. -/
theorem counterexample_logistic_jensen_global_convexity :
    let ξ : ℝ := 150
    let χ : ℝ := 0.014
    let φ : ℝ := 0.024
    let μ : Measure ℝ :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac (0.02 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (0.04 : ℝ)
    IsProbabilityMeasure μ ∧
      μ (Set.Ici χ) = 1 ∧
      (1 / 2 : ℝ) * logisticHarvestedPower φ ξ χ 0.02 +
          (1 / 2 : ℝ) * logisticHarvestedPower φ ξ χ 0.04 <
        logisticHarvestedPower φ ξ χ ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) ∧
      (1 / 2 : ℝ) * normalizedHarvestedEnergy φ ξ χ 0.02 +
          (1 / 2 : ℝ) * normalizedHarvestedEnergy φ ξ χ 0.04 <
        normalizedHarvestedEnergy φ ξ χ ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) ∧
      ∫ E, logisticHarvestedPower φ ξ χ E ∂μ <
        logisticHarvestedPower φ ξ χ (∫ E, E ∂μ) ∧
      ∫ E, normalizedHarvestedEnergy φ ξ χ E ∂μ <
        normalizedHarvestedEnergy φ ξ χ (∫ E, E ∂μ) := by
  intro ξ χ φ μ
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, ENNReal.inv_two_add_inv_two]
  have hsupp : μ (Set.Ici χ) = 1 := by
    have h1 : (0.02 : ℝ) ∈ Set.Ici χ := by norm_num [χ]
    have h2 : (0.04 : ℝ) ∈ Set.Ici χ := by norm_num [χ]
    simp [μ, h1, h2, ENNReal.inv_two_add_inv_two]
  have hΛ_mid :
      (1 / 2 : ℝ) * logisticHarvestedPower φ ξ χ 0.02 +
          (1 / 2 : ℝ) * logisticHarvestedPower φ ξ χ 0.04 <
        logisticHarvestedPower φ ξ χ ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) :=
    logistic_midpoint_strict_concave
  have hν_lt_one : logisticZeroInputOffset ξ χ < 1 := by
    simp only [logisticZeroInputOffset_def]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (ξ * χ)]
  have hden_pos : 0 < 1 - logisticZeroInputOffset ξ χ := sub_pos.mpr hν_lt_one
  have hΦ_mid :
      (1 / 2 : ℝ) * normalizedHarvestedEnergy φ ξ χ 0.02 +
          (1 / 2 : ℝ) * normalizedHarvestedEnergy φ ξ χ 0.04 <
        normalizedHarvestedEnergy φ ξ χ ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) := by
    simp only [normalizedHarvestedEnergy_def]
    have hnum :
        (1 / 2 : ℝ) * (logisticHarvestedPower φ ξ χ 0.02 - φ * logisticZeroInputOffset ξ χ) +
            (1 / 2 : ℝ) * (logisticHarvestedPower φ ξ χ 0.04 - φ * logisticZeroInputOffset ξ χ) <
          logisticHarvestedPower φ ξ χ ((1 / 2 : ℝ) * 0.02 + (1 / 2 : ℝ) * 0.04) -
            φ * logisticZeroInputOffset ξ χ := by
      linarith
    have hdiv := div_lt_div_of_pos_right hnum hden_pos
    convert hdiv using 1
    ring
  have hint_eval (f : ℝ → ℝ) : ∫ E, f E ∂μ = (1 / 2 : ℝ) * f 0.02 + (1 / 2 : ℝ) * f 0.04 := by
    dsimp [μ]
    have hi1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (0.02 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have hi2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (0.04 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  refine ⟨hprob, hsupp, hΛ_mid, hΦ_mid, ?_, ?_⟩
  · rw [hint_eval (logisticHarvestedPower φ ξ χ), hint_eval (fun E ↦ E)]
    exact hΛ_mid
  · rw [hint_eval (normalizedHarvestedEnergy φ ξ χ), hint_eval (fun E ↦ E)]
    exact hΦ_mid

/-! ### 2. Appendix A Cross-Moment Factor Discrepancy (`eq:Ex_2ad`) -/

private lemma integral_direct_normSq_two :
    ∫ hE : Fin 2 → ℂ, 2 * (∑ l : Fin 2, ‖hE l‖ ^ 2) ∂euDirectChannelLaw 2 1 = 4 := by
  rw [euDirectChannelLaw_def]
  simp only [Complex.ofReal_one, one_smul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun l _ ↦ by
    simpa using (integrable_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (1 : Matrix (Fin 2) (Fin 2) ℂ) l).const_mul 2]
  have hterm (l : Fin 2) :
      ∫ hE : Fin 2 → ℂ, 2 * ‖hE l‖ ^ 2 ∂properComplexGaussianMeasure 0
        (1 : Matrix (Fin 2) (Fin 2) ℂ) = 2 := by
    rw [integral_const_mul]
    have h := integral_norm_sq_sub_eval_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      Matrix.PosDef.one.posSemidef l
    simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] at h
    rw [h]
    norm_num
  simp [hterm]
  norm_num

private lemma integral_cascaded_normSq_two :
    ∫ q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ),
        (∑ l : Fin 2, ‖(q.1 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q.2)) l‖ ^ 2)
        ∂((apRisChannelConjLaw 2 2 1).prod (risEuChannelLaw 2 1)) = 4 := by
  let μH := apRisChannelConjLaw 2 2 1
  let μz := risEuChannelLaw 2 1
  have hpt :
      (fun q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦
        ∑ l : Fin 2, ‖(q.1 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q.2)) l‖ ^ 2) =
      fun q ↦ ∑ l : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        ((q.1 l a * star (q.1 l b)) * (q.2 a * star (q.2 b))).re := by
    funext q
    simp only [Matrix.one_mulVec]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hnorm : ‖(q.1 *ᵥ q.2) l‖ ^ 2 = ((q.1 *ᵥ q.2) l * star ((q.1 *ᵥ q.2) l)).re := by
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hnorm]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Complex.re_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    ring
  have hint (l a b : Fin 2) :
      Integrable (fun q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦
        ((q.1 l a * star (q.1 l b)) * (q.2 a * star (q.2 b))).re) (μH.prod μz) := by
    have hH : Integrable (fun H_adj : Matrix (Fin 2) (Fin 2) ℂ ↦ H_adj l a * star (H_adj l b))
        μH :=
      integrable_apRisChannelConjLaw_mul_conj 2 2 1 l l a b
    have hz : Integrable (fun z : Fin 2 → ℂ ↦ z a * star (z b)) μz := by
      dsimp [μz]
      rw [risEuChannelLaw_def]
      simpa using integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
    exact Complex.reCLM.integrable_comp (hH.mul_prod hz)
  change ∫ q, (∑ l : Fin 2, ‖(q.1 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q.2)) l‖ ^ 2)
    ∂(μH.prod μz) = 4
  rw [hpt, integral_finsetSum Finset.univ fun l _ ↦
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint l a b]
  simp_rw [integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦ hint _ a b,
    integral_finsetSum Finset.univ fun b _ ↦ hint _ _ b]
  have hterm (l a b : Fin 2) :
      ∫ q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ),
          ((q.1 l a * star (q.1 l b)) * (q.2 a * star (q.2 b))).re ∂(μH.prod μz) =
        if a = b then 1 else 0 := by
    have hH : Integrable (fun H_adj : Matrix (Fin 2) (Fin 2) ℂ ↦ H_adj l a * star (H_adj l b))
        μH :=
      integrable_apRisChannelConjLaw_mul_conj 2 2 1 l l a b
    have hz : Integrable (fun z : Fin 2 → ℂ ↦ z a * star (z b)) μz := by
      dsimp [μz]
      rw [risEuChannelLaw_def]
      simpa using integrable_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        (1 : Matrix (Fin 2) (Fin 2) ℂ) a b
    rw [← RCLike.re_eq_complex_re, integral_re (hH.mul_prod hz), RCLike.re_eq_complex_re,
      integral_prod_mul (fun H_adj : Matrix (Fin 2) (Fin 2) ℂ ↦ H_adj l a * star (H_adj l b))
        (fun z : Fin 2 → ℂ ↦ z a * star (z b))]
    have hH_val :
        ∫ H_adj : Matrix (Fin 2) (Fin 2) ℂ, H_adj l a * star (H_adj l b) ∂μH =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) b a := by
      simpa using integral_apRisChannelConjLaw_mul_conj 2 2 Matrix.PosDef.one.posSemidef l l a b
    have hz_val : ∫ z : Fin 2 → ℂ, z a * star (z b) ∂μz = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
      dsimp [μz]
      rw [risEuChannelLaw_def]
      simpa using integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
        Matrix.PosDef.one.posSemidef a b
    rw [hH_val, hz_val]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  simp_rw [hterm]
  simp
  norm_num

/-- **Counterexample to Appendix A Cross-Moment Formula (`eq:Ex_2ad`, line 1066)**: on genuine
non-degenerate BD-RIS system parameters `L = 2`, `N = 2`, `\beta_{mj}^E = 1`, `\Omega_m = I_2`,
`\Psi_j = I_2`, `\Theta = I_2`, the true expectation `\mathbb{E}[2 a d]` equals `16`, whereas the
printed right-hand side `L^2 \beta_{mj}^E \mathrm{tr}(\Theta^H \Omega_m \Theta \Psi_j)` evaluates to
`8`, confirming the omitted leading factor of `2`. -/
theorem counterexample_appendixA_cross_moment_factor :
    let L : ℕ := 2
    let N : ℕ := 2
    let βmjE : ℝ := 1
    let Ωm : Matrix (Fin N) (Fin N) ℂ := 1
    let Ψj : Matrix (Fin N) (Fin N) ℂ := 1
    let Θ : Matrix (Fin N) (Fin N) ℂ := 1
    let channelNormSq : (Fin L → ℂ) → ℝ := fun v ↦ ∑ l : Fin L, ‖v l‖ ^ 2
    let a : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) → ℝ := fun p ↦ channelNormSq p.1
    let d : (Fin L → ℂ) × Matrix (Fin L) (Fin N) ℂ × (Fin N → ℂ) → ℝ :=
      fun p ↦ channelNormSq (p.2.1 *ᵥ (Θ *ᵥ p.2.2))
    isBdRisScatteringMatrix Θ ∧
      Ωm.PosSemidef ∧
      Ψj.PosSemidef ∧
      0 < βmjE ∧
      ∫ p, 2 * a p * d p ∂euChannelProductLaw L N βmjE Ωm Ψj = 16 ∧
      (L : ℝ) ^ 2 * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re = 8 ∧
      ∫ p, 2 * a p * d p ∂euChannelProductLaw L N βmjE Ωm Ψj ≠
        (L : ℝ) ^ 2 * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re := by
  intro L N βmjE Ωm Ψj Θ channelNormSq a d
  have hint : ∫ p, 2 * a p * d p ∂euChannelProductLaw L N βmjE Ωm Ψj = 16 := by
    have hfn :
        (fun p : (Fin 2 → ℂ) × Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦ 2 * a p * d p) =
        fun p ↦ (2 * ∑ l : Fin 2, ‖p.1 l‖ ^ 2) *
          ∑ l : Fin 2, ‖(p.2.1 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ p.2.2)) l‖ ^ 2 := by
      funext p
      simp only [a, d, channelNormSq, Θ, mul_assoc]
      rfl
    change ∫ p, 2 * a p * d p ∂euChannelProductLaw 2 2 1 1 1 = 16
    rw [euChannelProductLaw_def, hfn,
      integral_prod_mul (fun hE : Fin 2 → ℂ ↦ 2 * ∑ l : Fin 2, ‖hE l‖ ^ 2)
        (fun q : Matrix (Fin 2) (Fin 2) ℂ × (Fin 2 → ℂ) ↦
          ∑ l : Fin 2, ‖(q.1 *ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ q.2)) l‖ ^ 2),
      integral_direct_normSq_two, integral_cascaded_normSq_two]
    norm_num
  have hrhs : (L : ℝ) ^ 2 * βmjE * (effectiveCascadedCov Θ Ωm Ψj).trace.re = 8 := by
    have hcov : effectiveCascadedCov Θ Ωm Ψj = 1 := by
      ext i j
      simp [effectiveCascadedCov_apply, Θ, Ωm, Ψj]
    rw [hcov]
    simp [L, βmjE]
    norm_num
  refine ⟨isBdRisScatteringMatrix_one N, Matrix.PosDef.one.posSemidef,
    Matrix.PosDef.one.posSemidef, zero_lt_one, hint, hrhs, ?_⟩
  rw [hint, hrhs]
  norm_num

/-! ### 3. Parenthesization Discrepancies in Appendix B and `eq:El_average` -/

/-- **Counterexample to Appendix B Scalar Prefactor Parenthesization (line 1111)**: for `L = 4`
and `K = 2` (`0 < K < L`), the literal printed expression `L - K / L` evaluates to `7 / 2`, whereas
`(L - K) / L` evaluates to `1 / 2`. -/
theorem counterexample_appendixB_trace_parenthesization :
    let L : ℕ := 4
    let K : ℕ := 2
    0 < K ∧ K < L ∧
      (L : ℝ) - (K : ℝ) / (L : ℝ) = 7 / 2 ∧
      ((L : ℝ) - (K : ℝ)) / (L : ℝ) = 1 / 2 ∧
      (L : ℝ) - (K : ℝ) / (L : ℝ) ≠ ((L : ℝ) - (K : ℝ)) / (L : ℝ) := by
  norm_num

/-- **Counterexample to Literal `eq:El_average` Precedence (lines 713–722 vs. `eq:El_average:PPZF`,
lines 768–778)**: without outer parentheses around the bracketed sum multiplied by
`(\tau_c - \tau)\sigma_n^2`, the literal expression evaluates to `195` on positive parameters
(`τc = 200`, `τ = 8`, `σnSq = 1`, `ρd = 1`, `T1 = 1`, `T2 = 1`, `T3 = 1`), whereas the parenthesized
form evaluates to `768`. -/
theorem counterexample_eq_el_average_parenthesization :
    let τc : ℝ := 200
    let τ : ℝ := 8
    let σnSq : ℝ := 1
    let ρd : ℝ := 1
    let T1 : ℝ := 1
    let T2 : ℝ := 1
    let T3 : ℝ := 1
    0 < τ ∧ τ < τc ∧ 0 < σnSq ∧ 0 < ρd ∧ 0 < T1 ∧ 0 < T2 ∧ 0 < T3 ∧
      (τc - τ) * σnSq * ρd * T1 + ρd * T2 + ρd * T3 + 1 = 195 ∧
      (τc - τ) * σnSq * ρd * (T1 + T2 + T3 + 1 / ρd) = 768 ∧
      (τc - τ) * σnSq * ρd * T1 + ρd * T2 + ρd * T3 + 1 ≠
        (τc - τ) * σnSq * ρd * (T1 + T2 + T3 + 1 / ρd) := by
  norm_num

end Papers.arxiv_2402_00646
