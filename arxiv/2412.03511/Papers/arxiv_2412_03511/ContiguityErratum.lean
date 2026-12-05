module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.Contiguity
public import Papers.arxiv_2412_03511.HighTempLowerBound

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Counterexample to Printed Equation (2.4) of `arXiv:2412.03511`

Genuine-carrier disproof (under standard Lean axioms) of printed Equation (2.4) (`main.tex`
lines 278–281) in Ahmed El Alaoui, *Near-optimal shattering in the Ising pure $p$-spin and rarity
of solutions returned by stable algorithms* (`arXiv:2412.03511`).

In `main.tex`, Eq. (2.4) prints the concentration upper bound
$\mathbb{P}_{\nu_{\mathrm{rd}}}(\frac{1}{N}|\log L_N| \ge t) \le
e^{-\beta^2 \xi(1) (t - o_N(1))^2 N / 2}$, inverting $\beta^2 \xi(1)$ relative to the true
Gaussian concentration exponent $N (t - o_N(1))_+^2 / (2 \beta^2 \xi(1))$. When $\beta > 1$ lies
in the subcritical regime $(0, \beta_c)$, e.g. $\beta = 21/20 < \beta_c(4)$ for the pure $4$-spin
model ($\xi(1) = 1$) at threshold $t = 30$, the single-spin lower bound $\log Z_N(\beta; \mathbf{G})
\ge \beta H_N(\sigma_0; \mathbf{G})$ gives a Gaussian lower tail whose decay rate
$(30 + \beta^2/2 + \log 2)^2 / (2\beta^2) < 445$ is strictly slower than the printed rate
$\beta^2 \cdot 30^2 / 2 > 492$, refuting Eq. (2.4) for every $o_N(1)$ error sequence.

## Main declarations

- `Papers.arxiv_2412_03511.nullMeasure_real_abs_log_likelihoodRatio_ge_gaussianQ`:
  exact Gaussian tail lower bound on $\nu_{\mathrm{rd}}(\frac{1}{N}|\log L_N| \ge t)$ for all
  $N \ge 1$, nontrivial finite-degree mixtures $\gamma$, $\beta > 0$, $\tau \in \mathbb{R}$,
  $t \ge 0$, and $\sigma_0 \in \{-1, +1\}^N$.
- `Papers.arxiv_2412_03511.not_printed_eq_2_4_likelihood_concentration`:
  explicit witness for $p = 4$, $\beta = 21/20 < \beta_c(4)$, $t = 30$, and $\tau = 0$ disproving
  printed Eq. (2.4) for every sequence $\eta_N \to 0$.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 2, Equation (2.4), lines 278–281: disproved by
    `not_printed_eq_2_4_likelihood_concentration` via
    `nullMeasure_real_abs_log_likelihoodRatio_ge_gaussianQ`.

## Formalization notes

Printed Equation (2.4) in `main.tex` (lines 278–281) is refuted by
`Papers.arxiv_2412_03511.not_printed_eq_2_4_likelihood_concentration`. See
`Papers.arxiv_2412_03511.nullMeasure_real_abs_log_likelihoodRatio_ge_le` in `Contiguity.lean` for
the true Gaussian concentration bound with $2\beta^2 \xi(1)$ in the denominator.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- Single-spin Gaussian tail lower bound for the normalized log-likelihood ratio under
$\nu_{\mathrm{rd}}$: for every $N \ge 1$, nontrivial finite-degree mixture $\gamma$, $\beta > 0$,
$\tau \in \mathbb{R}$, $t \ge 0$, and reference configuration $\sigma_0 \in \{-1, +1\}^N$,
$$Q\!\left(\frac{(t + \beta^2 \xi(1)/2 + \log 2)\sqrt{N}}{\beta\sqrt{\xi(1)}}\right) \le
\nu_{\mathrm{rd}}\!\left(\left\{\frac{1}{N}\left|\log \frac{\mathrm{d}\nu_{\mathrm{pl}}}
{\mathrm{d}\nu_{\mathrm{rd}}}\right| \ge t\right\}\right).$$ -/
theorem nullMeasure_real_abs_log_likelihoodRatio_ge_gaussianQ {N P : ℕ} (hN : 1 ≤ N) {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β : ℝ} (hβ : 0 < β) (τ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (σ₀ : Fin N → Bool) :
    gaussianQ
        ((t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) * Real.sqrt N /
          (β * Real.sqrt (pSpinCovSeries γ 1))) ≤
      (nullMeasure (N := N) (P := P) γ β τ).real
        {x : TripleSpace N P | t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|} := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hξ_pos : 0 < pSpinCovSeries γ 1 := hγ.covSeries_one_pos
  set c : ℝ := Real.sqrt ((N : ℝ) * pSpinCovSeries γ 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hNpos hξ_pos)
  let u : DisorderSpace N P := c⁻¹ • spinFeature (P := P) γ σ₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc_pos),
      norm_spinFeature hN hγ σ₀, inv_mul_cancel₀ hc_pos.ne']
  let L : StrongDual ℝ (DisorderSpace N P) := innerSL ℝ u
  have hmap : (stdGaussian (DisorderSpace N P)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, innerSL_apply_norm]
    congr 1; ext; simp [hu_norm]
  set x₀ : ℝ :=
    (t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) * Real.sqrt N /
      (β * Real.sqrt (pSpinCovSeries γ 1))
  let A : Set (DisorderSpace N P) := L ⁻¹' Set.Ioi x₀
  have hA_meas : MeasurableSet A := measurableSet_Ioi.preimage L.continuous.measurable
  have hQ_eq : gaussianQ x₀ = (stdGaussian (DisorderSpace N P)).real A := by
    rw [gaussianQ_eq_measureReal_Ioi, ← hmap, Measure.real_def, Measure.real_def,
      Measure.map_apply L.continuous.measurable measurableSet_Ioi]
  have hnull_eq :
      (stdGaussian (DisorderSpace N P)).real A =
        (nullMeasure (N := N) (P := P) γ β τ).real (Prod.fst ⁻¹' A) := by
    rw [← map_fst_nullMeasure (N := N) (P := P) γ β τ, Measure.real_def, Measure.real_def,
      Measure.map_apply measurable_fst hA_meas]
  have hsub :
      Prod.fst ⁻¹' A ⊆
        {x : TripleSpace N P |
          t ≤ |(1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x)|} := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_Ioi] at hx
    have hL_apply : L x.1 = c⁻¹ * hamiltonian γ x.1 σ₀ := by
      change ⟪u, x.1⟫ = _
      rw [inner_smul_left, RCLike.conj_to_real, hamiltonian_eq_inner_spinFeature]
    rw [hL_apply] at hx
    have hcx₀ : c * x₀ < hamiltonian γ x.1 σ₀ := by
      rwa [lt_inv_mul_iff₀ hc_pos] at hx
    have hc_prod : c = Real.sqrt N * Real.sqrt (pSpinCovSeries γ 1) :=
      Real.sqrt_mul hNpos.le (pSpinCovSeries γ 1)
    have hβH :
        (t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) * (N : ℝ) <
          β * hamiltonian γ x.1 σ₀ := by
      have hmul := mul_lt_mul_of_pos_left hcx₀ hβ
      have hLHS :
          β * (c * x₀) = (t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) * (N : ℝ) := by
        rw [hc_prod]
        dsimp only [x₀]
        have hξs_ne : Real.sqrt (pSpinCovSeries γ 1) ≠ 0 := (Real.sqrt_pos.mpr hξ_pos).ne'
        field_simp [hβ.ne', hξs_ne]
        exact Real.sq_sqrt hNpos.le
      linarith
    have hpart_ge : Real.exp (β * hamiltonian γ x.1 σ₀) ≤ partitionFn γ β x.1 := by
      rw [partitionFn_def]
      exact Finset.single_le_sum
        (fun σ _ ↦ (Real.exp_pos (β * hamiltonian γ x.1 σ)).le) (Finset.mem_univ σ₀)
    have hlog_part : β * hamiltonian γ x.1 σ₀ ≤ Real.log (partitionFn γ β x.1) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hpart_ge
    have hlog_lr :
        (1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x) =
          (1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) -
            (β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) := by
      rw [plantedLikelihoodRatio_def,
        Real.log_mul (pow_pos (by norm_num) N).ne'
          (mul_pos (partitionFn_pos γ β x.1) (Real.exp_pos _)).ne',
        Real.log_mul (partitionFn_ne_zero γ β x.1) (Real.exp_pos _).ne',
        Real.log_pow, Real.log_inv, Real.log_exp]
      field_simp [hNne]
      ring
    have hdiv :
        t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 <
          (1 / (N : ℝ)) * (β * hamiltonian γ x.1 σ₀) := by
      have h1 := mul_lt_mul_of_pos_left hβH (one_div_pos.mpr hNpos)
      calc t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2 =
          1 / (N : ℝ) * ((t + β ^ 2 * pSpinCovSeries γ 1 / 2 + Real.log 2) * (N : ℝ)) := by
            field_simp [hNne]
        _ < 1 / (N : ℝ) * (β * hamiltonian γ x.1 σ₀) := h1
    have hscaled :
        (1 / (N : ℝ)) * (β * hamiltonian γ x.1 σ₀) ≤
          (1 / (N : ℝ)) * Real.log (partitionFn γ β x.1) :=
      mul_le_mul_of_nonneg_left hlog_part (one_div_nonneg.mpr hNpos.le)
    have hgt : t < (1 / (N : ℝ)) * Real.log (plantedLikelihoodRatio γ β x) := by
      linarith
    rw [Set.mem_ofPred_eq, abs_of_nonneg (ht.trans hgt.le)]
    exact hgt.le
  exact hQ_eq.trans_le (hnull_eq.trans_le (measureReal_mono hsub (measure_ne_top _ _)))

/-- Explicit genuine-carrier counterexample disproving printed Eq. (2.4) (`main.tex` lines 278–281)
in `arXiv:2412.03511`: for the pure $4$-spin model ($\xi(1) = 1$) at subcritical inverse
temperature $\beta = 21/20 \in (0, \beta_c(4))$ and threshold $t = 30$, no sequence $\eta_N \to 0$
validates the printed inequality for all sufficiently large $N$. -/
theorem not_printed_eq_2_4_likelihood_concentration :
    (0 : ℝ) < 21 / 20 ∧ (21 / 20 : ℝ) < criticalInvTemp 4 (purePSpinWeights 4) ∧
      ¬ ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (nullMeasure (N := N) (P := 4) (purePSpinWeights 4) (21 / 20) 0).real
          {x : TripleSpace N 4 |
            30 ≤ |(1 / (N : ℝ)) *
              Real.log (plantedLikelihoodRatio (purePSpinWeights 4) (21 / 20) x)|} ≤
          Real.exp (-(21 / 20 : ℝ) ^ 2 * pSpinCovSeries (purePSpinWeights 4) 1 *
            (30 - η N) ^ 2 * (N : ℝ) / 2) := by
  have hcrit_ge := purePSpin_sub_exp_le_criticalInvTemp (p := 4) (by norm_num)
  have hsqrt_gt : (28 / 25 : ℝ) < Real.sqrt (2 * Real.log 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    linarith [Real.log_two_gt_d9]
  have hcoeff : (1 - (2 : ℝ)⁻¹ ^ 4 : ℝ) = 15 / 16 := by norm_num
  have hβ_lt : (21 / 20 : ℝ) < criticalInvTemp 4 (purePSpinWeights 4) := by
    have hmul : (21 / 20 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ 4) * Real.sqrt (2 * Real.log 2) := by
      rw [hcoeff]
      linarith
    exact hmul.trans_le hcrit_ge
  refine ⟨by norm_num, hβ_lt, ?_⟩
  rintro ⟨η, hη, N₀, hbound⟩
  have hγ : IsFiniteMixture 4 (purePSpinWeights 4) :=
    isFiniteMixture_purePSpinWeights (by norm_num)
  have hξ1 : pSpinCovSeries (purePSpinWeights 4) 1 = 1 := by simp
  set a : ℝ := (30 + (21 / 20 : ℝ) ^ 2 / 2 + Real.log 2) / (21 / 20 : ℝ)
  have ha_ge1 : (1 : ℝ) ≤ a := by
    have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    dsimp only [a]
    linarith
  have ha_lt : a < 149 / 5 := by
    have hlog_lt := Real.log_two_lt_d9
    dsimp only [a]
    linarith
  have ha_sq_lt : a ^ 2 / 2 < 445 := by
    have : a ^ 2 < (149 / 5 : ℝ) ^ 2 := by nlinarith
    linarith
  have hη_ev : ∀ᶠ N : ℕ in atTop, η N < 1 / 10 :=
    hη.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨N, hN_ge, hηN⟩ := (eventually_ge_atTop (max N₀ 1) |>.and hη_ev).exists
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN_ge
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN_ge
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hsqrtN_ge1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN_ge1
  have hsqrtN_le : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (N : ℝ) := Real.sqrt_sq hNpos.le
  have hlb := nullMeasure_real_abs_log_likelihoodRatio_ge_gaussianQ (N := N) (P := 4) hN1 hγ
    (by norm_num : (0 : ℝ) < 21 / 20) 0 (by norm_num : (0 : ℝ) ≤ 30) (fun _ ↦ true)
  have harg_eq :
      (30 + (21 / 20 : ℝ) ^ 2 * pSpinCovSeries (purePSpinWeights 4) 1 / 2 + Real.log 2) *
          Real.sqrt N / ((21 / 20 : ℝ) * Real.sqrt (pSpinCovSeries (purePSpinWeights 4) 1)) =
        a * Real.sqrt N := by
    rw [hξ1, mul_one, Real.sqrt_one, mul_one]
    dsimp only [a]
    ring
  rw [harg_eq] at hlb
  set x : ℝ := a * Real.sqrt N
  have hx_ge1 : 1 ≤ x := by nlinarith
  have hbirn := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ x
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hbirn
  have hsqrt_le : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hden_pos : 0 < Real.sqrt (x ^ 2 + 4) + x := by
    have := Real.sqrt_nonneg (x ^ 2 + 4)
    linarith
  have hden_le : Real.sqrt (x ^ 2 + 4) + x ≤ 2 * (x + 1) := by linarith
  have hpi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    linarith [Real.pi_lt_four]
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfrac_gt :
      1 / (3 * (30 * (N : ℝ) + 1)) <
        2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (x ^ 2 + 4) + x) := by
    have hx_lt : x < 30 * (N : ℝ) := by
      calc a * Real.sqrt N < (149 / 5 : ℝ) * Real.sqrt N :=
            mul_lt_mul_of_pos_right ha_lt (by positivity)
        _ ≤ 30 * (N : ℝ) := by nlinarith
    have hden2 : Real.sqrt (x ^ 2 + 4) + x < 2 * (30 * (N : ℝ) + 1) := by linarith
    have hinv_den : 1 / (2 * (30 * (N : ℝ) + 1)) < 1 / (Real.sqrt (x ^ 2 + 4) + x) :=
      one_div_lt_one_div_of_lt hden_pos hden2
    have hinv_pi : 1 / 3 < (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) hpi_pos]
      exact hpi_lt
    calc 1 / (3 * (30 * (N : ℝ) + 1)) =
        2 * (1 / 3) * (1 / (2 * (30 * (N : ℝ) + 1))) := by field_simp
      _ < 2 * (Real.sqrt (2 * Real.pi))⁻¹ * (1 / (Real.sqrt (x ^ 2 + 4) + x)) := by
          have h1 : 2 * (1 / 3) < 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by linarith
          exact mul_lt_mul' h1.le hinv_den (by positivity) (by positivity)
      _ = 2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (x ^ 2 + 4) + x) := by ring
  have hexp_ge : Real.exp (-445 * (N : ℝ)) ≤ Real.exp (-(x ^ 2 / 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hxsq : x ^ 2 = a ^ 2 * (N : ℝ) := by
      dsimp only [x]
      rw [mul_pow, Real.sq_sqrt hNpos.le]
    nlinarith
  have hQ_gt_lower :
      1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-445 * (N : ℝ)) < gaussianQ x := by
    have hexp_pos : 0 < Real.exp (-(x ^ 2 / 2)) := Real.exp_pos _
    have h1 :
        1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-445 * (N : ℝ)) <
          2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (x ^ 2 + 4) + x) *
            Real.exp (-(x ^ 2 / 2)) := by
      calc 1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-445 * (N : ℝ))
          ≤ 1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-(x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ < 2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (x ^ 2 + 4) + x) *
              Real.exp (-(x ^ 2 / 2)) :=
            mul_lt_mul_of_pos_right hfrac_gt hexp_pos
    calc 1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-445 * (N : ℝ))
        < 2 * (Real.sqrt (2 * Real.pi))⁻¹ / (Real.sqrt (x ^ 2 + 4) + x) *
            Real.exp (-(x ^ 2 / 2)) := h1
      _ = 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) /
            (Real.sqrt (x ^ 2 + 4) + x) := by ring
      _ < gaussianQ x := hbirn
  have hpoly_lt_exp : 3 * (30 * (N : ℝ) + 1) < Real.exp (47 * (N : ℝ)) := by
    have hlin : 1 + 23 * (N : ℝ) ≤ Real.exp (23 * (N : ℝ)) := by
      linarith [Real.add_one_le_exp (23 * (N : ℝ))]
    have hsq : (1 + 23 * (N : ℝ)) ^ 2 ≤ Real.exp (46 * (N : ℝ)) := by
      calc (1 + 23 * (N : ℝ)) ^ 2 ≤ Real.exp (23 * (N : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlin 2
        _ = Real.exp (23 * (N : ℝ) + 23 * (N : ℝ)) := by rw [sq, ← Real.exp_add]
        _ = Real.exp (46 * (N : ℝ)) := by ring_nf
    have hpoly : 3 * (30 * (N : ℝ) + 1) < (1 + 23 * (N : ℝ)) ^ 2 := by nlinarith
    have hexp_lt : Real.exp (46 * (N : ℝ)) < Real.exp (47 * (N : ℝ)) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact hpoly.trans (hsq.trans_lt hexp_lt)
  have hQ_gt_492 : Real.exp (-492 * (N : ℝ)) < gaussianQ x := by
    have hprod :
        Real.exp (-492 * (N : ℝ)) * (3 * (30 * (N : ℝ) + 1)) < Real.exp (-445 * (N : ℝ)) := by
      have h1 := mul_lt_mul_of_pos_left hpoly_lt_exp (Real.exp_pos (-492 * (N : ℝ)))
      rw [← Real.exp_add, show -492 * (N : ℝ) + 47 * (N : ℝ) = -445 * (N : ℝ) by ring] at h1
      exact h1
    have hden_pos' : 0 < 3 * (30 * (N : ℝ) + 1) := by positivity
    have hdiv :
        Real.exp (-492 * (N : ℝ)) <
          1 / (3 * (30 * (N : ℝ) + 1)) * Real.exp (-445 * (N : ℝ)) := by
      rw [one_div_mul_eq_div, lt_div_iff₀ hden_pos']
      exact hprod
    exact hdiv.trans hQ_gt_lower
  have hprinted_lt :
      Real.exp (-(21 / 20 : ℝ) ^ 2 * pSpinCovSeries (purePSpinWeights 4) 1 *
        (30 - η N) ^ 2 * (N : ℝ) / 2) < Real.exp (-492 * (N : ℝ)) := by
    rw [hξ1, mul_one]
    refine Real.exp_lt_exp.mpr ?_
    have hdiff : (299 / 10 : ℝ) < 30 - η N := by linarith
    have hsq : (299 / 10 : ℝ) ^ 2 < (30 - η N) ^ 2 := by nlinarith
    nlinarith
  have hub := hbound N hN₀
  linarith

end Papers.arxiv_2412_03511
