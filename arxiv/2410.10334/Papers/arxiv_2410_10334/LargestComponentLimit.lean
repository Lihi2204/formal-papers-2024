module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2410_10334.SheppLloydAnalytic

import PaperLib.Probability.CentralLimitTheorem.MomentConvergence
import PaperLib.Probability.Distributions.PoissonGaussianLimit
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.Moments.Determinacy

/-!
# Limiting Distribution of the Largest Component Size of Random `r = 2` Magical Squares

Formalizes the main theorem of Section 3 (`main.tex` L510–513, with the repaired $\sqrt{\pi}$
prefactor) of Souvik Ray, *Component Spectrum of Large Sparse Uniformly Random Magical Squares*
(`arXiv:2410.10334v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
building on `SheppLloydAnalytic`:

1. **Tightness on `[0, 1]` and limiting measure**: the empirical laws of $L(\mathcal{A}_n) / n$
   for $\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$ are supported on $[0, 1]$ and
   therefore tight; Prokhorov compactness extracts a subsequential probability limit
   `largestComponentLimitMeasure` ($\mathcal{L}$) supported on $[0, 1]$.
2. **Moments and weak convergence**: Billingsley moment convergence along the convergent
   subsequence identifies all integer moments of $\mathcal{L}$, and analytic moment determinacy
   on $[0, 1]$ upgrades moment convergence `tendsto_integral_largestComponentSize_div_pow` to full
   weak convergence `tendstoInDistribution_largestComponentSize_div`.
3. **Zero boundary mass on `{0}` and `{1}`**:
   - At `{1}`: log-convexity of $\Gamma$ implies $\Gamma(m)/\Gamma(m + 1/2) \le
     (m - 1/2)^{-1/2} \to 0$, forcing $\mathcal{L}(\{1\}) = 0$.
   - At `{0}`: expanding $\int_{[0, 1]} e^{-\lambda u}\, d\mathcal{L}(u)$ in moments and
     evaluating $\frac{1}{2} \int_0^\infty e^{-f(u)/2 - u} u^{-1}\, du = 1$ via the fundamental
     theorem of calculus yields $\int e^{-\lambda u}\, d\mathcal{L}(u) = \int_0^\infty g(u)
     \cos(2\sqrt{\lambda u})\, du$, which vanishes as $\lambda \to \infty$ by tail truncation
     and one integration by parts on $[\delta, M]$, forcing $\mathcal{L}(\{0\}) = 0$ and hence
     $\mathcal{L}((0, 1)) = 1$.

## Main declarations

* `Papers.arxiv_2410_10334.largestComponentLimitMeasure`,
  `Papers.arxiv_2410_10334.isProbabilityMeasure_largestComponentLimitMeasure`,
  `Papers.arxiv_2410_10334.largestComponentLimitMeasure_Icc_compl_eq_zero`,
  `Papers.arxiv_2410_10334.largestComponentLimitMeasure_Icc_eq_one`,
  `Papers.arxiv_2410_10334.largestComponentLimitMeasure_singleton_one`,
  `Papers.arxiv_2410_10334.largestComponentLimitMeasure_singleton_zero`,
  `Papers.arxiv_2410_10334.largestComponentLimitMeasure_Ioo_eq_one`.
* `Papers.arxiv_2410_10334.integrable_pow_largestComponentLimitMeasure`,
  `Papers.arxiv_2410_10334.integral_pow_largestComponentLimitMeasure`,
  `Papers.arxiv_2410_10334.setIntegral_Ioo_pow_largestComponentLimitMeasure`,
  `Papers.arxiv_2410_10334.eq_largestComponentLimitMeasure_of_forall_integral_pow_eq`,
  `Papers.arxiv_2410_10334.tendstoInDistribution_largestComponentSize_div`.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.10334v1`, Section 3):

* Section 3 main theorem (`main.tex` L510–513): `largestComponentLimitMeasure`,
  `isProbabilityMeasure_largestComponentLimitMeasure`, `largestComponentLimitMeasure_Ioo_eq_one`,
  `setIntegral_Ioo_pow_largestComponentLimitMeasure`,
  `eq_largestComponentLimitMeasure_of_forall_integral_pow_eq`,
  `tendstoInDistribution_largestComponentSize_div`.

## Formalization Notes

* **`main.tex` L512 (`arXiv:2410.10334v1`)**: The moment formula in the Section 3 theorem
  statement prints $\sqrt{e} / (2 \Gamma(m + 1/2))$ instead of $\sqrt{\pi} / (2 \Gamma(m + 1/2))$
  (an arithmetic slip when multiplying $(n!)^2 / H(n, 2) \sim \sqrt{\pi / e}\, n^{1/2}$ by
  $\gamma_m = \frac{\sqrt{e}}{2} \int_0^\infty e^{-f(u)/2 - u} u^{m-1}\, du$, where $\sqrt{e}$
  cancels and $\sqrt{\pi}$ survives). We formalize the true $\sqrt{\pi}$ moment identity in
  `integral_pow_largestComponentLimitMeasure` and
  `setIntegral_Ioo_pow_largestComponentLimitMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Tightness on `[0, 1]` and Subsequential Limit Construction -/

section LimitConstruction

private lemma largestComponentSize_div_mem_Icc (n : ℕ) (A : MagicSquare n 2) :
    (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast MagicSquare.largestComponentSize_le hn (by decide : 1 ≤ 2) A

private noncomputable def empiricalLargestProb (n : ℕ) : ProbabilityMeasure ℝ :=
  have : IsProbabilityMeasure
      ((MagicSquare.uniformMagicSquare n 2).map
        (fun A : MagicSquare n 2 ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
      inferInstance
  ((MagicSquare.uniformMagicSquare n 2).map
    (fun A : MagicSquare n 2 ↦
      (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ))).toProbabilityMeasure

private lemma empiricalLargestProb_Icc_compl_eq_zero (n : ℕ) :
    (empiricalLargestProb n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hX : AEMeasurable
      (fun A : MagicSquare n 2 ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ))
      (MagicSquare.uniformMagicSquare n 2) :=
    (measurable_of_finite _).aemeasurable
  have hpre :
      (fun A : MagicSquare n 2 ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ)) ⁻¹'
        (Set.Icc (0 : ℝ) 1)ᶜ = ∅ := by
    ext A
    simp [largestComponentSize_div_mem_Icc n A]
  change ((MagicSquare.uniformMagicSquare n 2).map
      (fun A : MagicSquare n 2 ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ)))
      (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Icc.compl, hpre, measure_empty]

private lemma isTightMeasureSet_empiricalLargest :
    IsTightMeasureSet (Set.range fun n : ℕ ↦ (empiricalLargestProb n : Measure ℝ)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε _
  refine ⟨Set.Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [empiricalLargestProb_Icc_compl_eq_zero n]
  exact bot_le

private lemma exists_tendsto_subseq_empiricalLargest :
    ∃ (ν : ProbabilityMeasure ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (fun k ↦ empiricalLargestProb (ψ k)) atTop (𝓝 ν) := by
  have hcomp : IsCompact (closure (Set.range empiricalLargestProb)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    refine isTightMeasureSet_empiricalLargest.subset ?_
    rintro _ ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (Set.mem_range_self n)
  exact ⟨ν, ψ, hψ_mono, hψ_lim⟩

private noncomputable def limitProbMeasure : ProbabilityMeasure ℝ :=
  Classical.choose exists_tendsto_subseq_empiricalLargest

/-- Limiting probability distribution $\mathcal{L}$ of $L(\mathcal{A}_n) / n$ for
$\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$ (`main.tex` L511). -/
noncomputable def largestComponentLimitMeasure : Measure ℝ :=
  (limitProbMeasure : Measure ℝ)

/-- `largestComponentLimitMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_largestComponentLimitMeasure :
    IsProbabilityMeasure largestComponentLimitMeasure := by
  change IsProbabilityMeasure (limitProbMeasure : Measure ℝ)
  infer_instance

private lemma exists_subseq_tendsto_largestComponentLimitMeasure :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun k ↦ empiricalLargestProb (ψ k)) atTop (𝓝 limitProbMeasure) :=
  Classical.choose_spec exists_tendsto_subseq_empiricalLargest

/-- `largestComponentLimitMeasure` assigns zero mass to `[0, 1]ᶜ`. -/
theorem largestComponentLimitMeasure_Icc_compl_eq_zero :
    largestComponentLimitMeasure (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  obtain ⟨ψ, _, hψ_lim⟩ := exists_subseq_tendsto_largestComponentLimitMeasure
  have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hψ_lim
    (G := (Set.Icc (0 : ℝ) 1)ᶜ) (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isOpen_compl
  have hzero : ∀ k : ℕ, (empiricalLargestProb (ψ k) : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 :=
    fun k ↦ empiricalLargestProb_Icc_compl_eq_zero (ψ k)
  simp_rw [hzero, liminf_const] at hle
  exact le_antisymm hle bot_le

/-- `largestComponentLimitMeasure` gives full probability mass `1` to `[0, 1]`. -/
theorem largestComponentLimitMeasure_Icc_eq_one :
    largestComponentLimitMeasure (Set.Icc (0 : ℝ) 1) = 1 := by
  have hadd := measure_add_measure_compl (μ := largestComponentLimitMeasure)
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [largestComponentLimitMeasure_Icc_compl_eq_zero, add_zero, measure_univ] at hadd
  exact hadd

private lemma ae_mem_Icc_largestComponentLimitMeasure :
    ∀ᵐ u ∂largestComponentLimitMeasure, u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  exact largestComponentLimitMeasure_Icc_compl_eq_zero

end LimitConstruction

/-! ### 2. Moments, Uniqueness, and Weak Convergence -/

section MomentsAndConvergence

/-- Every integer power $u \mapsto u^m$ is integrable under `largestComponentLimitMeasure`. -/
theorem integrable_pow_largestComponentLimitMeasure (m : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ m) largestComponentLimitMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hu.1]
  exact pow_le_one₀ hu.1 hu.2

/-- Moment identity (`main.tex` L512, with repaired $\sqrt{\pi}$ prefactor): for every $m \ge 1$,
$$\int_{\mathbb{R}} u^m \, d\mathcal{L}(u) =
\frac{\sqrt{\pi}}{2 \Gamma(m + 1/2)}
\int_0^\infty \exp\!\left(-\frac{1}{2} \int_u^\infty \frac{e^{-v}}{v}\,dv - u\right)
u^{m-1}\,du.$$ -/
theorem integral_pow_largestComponentLimitMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∫ u, u ^ m ∂largestComponentLimitMeasure =
      (Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) := by
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := exists_subseq_tendsto_largestComponentLimitMeasure
  let X : (n : ℕ) → MagicSquare n 2 → ℝ :=
    fun n A ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ)
  have hdist :
      TendstoInDistribution (fun k ↦ X (ψ k)) atTop (id : ℝ → ℝ)
        (fun k ↦ MagicSquare.uniformMagicSquare (ψ k) 2) largestComponentLimitMeasure :=
    { forall_aemeasurable := fun k ↦ (measurable_of_finite _).aemeasurable
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have hid : (largestComponentLimitMeasure.map id).toProbabilityMeasure = limitProbMeasure :=
          ProbabilityMeasure.toMeasure_injective Measure.map_id
        change Tendsto (fun k ↦ empiricalLargestProb (ψ k)) atTop
          (𝓝 (largestComponentLimitMeasure.map id).toProbabilityMeasure)
        rw [hid]
        exact hψ_lim }
  have hLq : ∃ C : ℝ, ∀ᶠ k in atTop,
      Integrable (fun A ↦ |X (ψ k) A| ^ ((m : ℝ) + 1)) (MagicSquare.uniformMagicSquare (ψ k) 2) ∧
        ∫ A, |X (ψ k) A| ^ ((m : ℝ) + 1) ∂MagicSquare.uniformMagicSquare (ψ k) 2 ≤ C := by
    refine ⟨1, Eventually.of_forall fun k ↦ ⟨Integrable.of_finite, ?_⟩⟩
    calc ∫ A, |X (ψ k) A| ^ ((m : ℝ) + 1) ∂MagicSquare.uniformMagicSquare (ψ k) 2
      _ ≤ ∫ _A : MagicSquare (ψ k) 2, (1 : ℝ) ∂MagicSquare.uniformMagicSquare (ψ k) 2 := by
          refine integral_mono Integrable.of_finite (integrable_const _) fun A ↦ ?_
          have hmem := largestComponentSize_div_mem_Icc (ψ k) A
          have habs : |X (ψ k) A| ≤ 1 := by
            rw [abs_of_nonneg hmem.1]
            exact hmem.2
          exact Real.rpow_le_one (abs_nonneg _) habs (by positivity)
      _ = 1 := by simp
  have hsub_lim :=
    (tendsto_integral_pow_of_tendstoInDistribution (lt_add_one (m : ℝ)) hdist hLq).2
  have hmom_sub := (tendsto_integral_largestComponentSize_div_pow hm).comp hψ_mono.tendsto_atTop
  exact tendsto_nhds_unique hsub_lim hmom_sub

/-- Moment-determinacy characterization (`main.tex` L511): any probability measure supported on
`[0, 1]` whose positive integer moments agree with `largestComponentLimitMeasure` coincides with
`largestComponentLimitMeasure`. -/
theorem eq_largestComponentLimitMeasure_of_forall_integral_pow_eq
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hmom : ∀ m : ℕ, 1 ≤ m →
      ∫ u, u ^ m ∂ν = ∫ u, u ^ m ∂largestComponentLimitMeasure) :
    ν = largestComponentLimitMeasure := by
  have hExp : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 →
      Integrable (fun u : ℝ ↦ Real.exp (1 * |u|)) μ := fun μ _ hμ ↦ by
    refine (integrable_const (Real.exp 1)).mono' (by fun_prop) ?_
    have hae : ∀ᵐ u ∂μ, u ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hμ
    filter_upwards [hae] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, abs_of_nonneg hu.1]
    exact Real.exp_le_exp.mpr hu.2
  refine TauCeti.Measure.ext_of_forall_integral_pow_eq_of_exists_integrable_exp
    ⟨1, one_pos, hExp ν hsupp⟩
    ⟨1, one_pos, hExp largestComponentLimitMeasure largestComponentLimitMeasure_Icc_compl_eq_zero⟩
    fun m ↦ ?_
  cases m with
  | zero => simp
  | succ k => exact hmom (k + 1) (Nat.succ_pos k)

/-- **Main Theorem of Section 3 (`main.tex` L510–513)**: for
$\mathcal{A}_n \sim \mathrm{Uniform}(\mathcal{M}(n, 2))$, the normalized largest component size
$L(\mathcal{A}_n) / n$ converges in distribution to `largestComponentLimitMeasure`. -/
theorem tendstoInDistribution_largestComponentSize_div :
    TendstoInDistribution
      (fun n (A : MagicSquare n 2) ↦ (MagicSquare.largestComponentSize A : ℝ) / (n : ℝ))
      atTop id (fun n ↦ MagicSquare.uniformMagicSquare n 2) largestComponentLimitMeasure := by
  have hExp : ∃ a : ℝ, 0 < a ∧
      Integrable (fun u : ℝ ↦ Real.exp (a * |u|)) largestComponentLimitMeasure := by
    refine ⟨1, one_pos, (integrable_const (Real.exp 1)).mono' (by fun_prop) ?_⟩
    filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, abs_of_nonneg hu.1]
    exact Real.exp_le_exp.mpr hu.2
  refine tendstoInDistribution_of_forall_tendsto_integral_pow
    (fun _ ↦ (measurable_of_finite _).aemeasurable) hExp
    (fun _ ↦ Eventually.of_forall fun _ ↦ Integrable.of_finite) fun m ↦ ?_
  cases m with
  | zero => simp
  | succ k =>
    rw [integral_pow_largestComponentLimitMeasure (Nat.succ_pos k)]
    exact tendsto_integral_largestComponentSize_div_pow (Nat.succ_pos k)

end MomentsAndConvergence

/-! ### 3. Zero Boundary Mass at `1` via Gamma Log-Convexity -/

section EndpointOne

private lemma measureReal_singleton_one_le_integral_pow (m : ℕ) :
    largestComponentLimitMeasure.real {(1 : ℝ)} ≤
      ∫ u, u ^ m ∂largestComponentLimitMeasure := by
  rw [← integral_indicator_one (measurableSet_singleton (1 : ℝ))]
  refine integral_mono_ae
    ((integrable_const (1 : ℝ)).indicator (measurableSet_singleton (1 : ℝ)))
    (integrable_pow_largestComponentLimitMeasure m) ?_
  filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
  by_cases h1 : u = 1
  · subst h1; simp
  · rw [Set.indicator_of_notMem h1]
    exact pow_nonneg hu.1 m

private lemma integral_exp_neg_expIntegralE1_mul_pow_le_gamma {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) ≤
      Real.Gamma (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [Real.Gamma_eq_integral hm_pos]
  have hi_lhs :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1))
        (Set.Ioi (0 : ℝ)) := by
    have hα : -1 - 1 / (2 * Real.exp 1) < ((m - 1 : ℕ) : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
      linarith
    refine (integrableOn_exp_neg_expIntegralE1_mul_rpow hα).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
  have hi_rhs :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((m : ℝ) - 1)) (Set.Ioi (0 : ℝ)) :=
    Real.GammaIntegral_convergent hm_pos
  refine setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
  have hE1 : 0 < expIntegralE1 u := expIntegralE1_pos hu
  have hexp : Real.exp (-expIntegralE1 u / 2 - u) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : u ^ (m - 1) = u ^ ((m : ℝ) - 1) := by
    rw [← Real.rpow_natCast u (m - 1), Nat.cast_sub hm, Nat.cast_one]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hu.le _)

private lemma gamma_div_gamma_add_half_le {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2) ≤ 1 / Real.sqrt ((m : ℝ) - 1 / 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hs : 0 < (m : ℝ) - 1 / 2 := by linarith
  have ht : 0 < (m : ℝ) + 1 / 2 := by linarith
  have hconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * ((m : ℝ) - 1 / 2) + (1 / 2 : ℝ) * ((m : ℝ) + 1 / 2) = (m : ℝ) := by
    ring
  rw [hmid] at hconv
  have hGm : 0 ≤ Real.Gamma (m : ℝ) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hGs_pos : 0 < Real.Gamma ((m : ℝ) - 1 / 2) := Real.Gamma_pos_of_pos hs
  have hGt_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos ht
  have hsq : Real.Gamma (m : ℝ) ^ 2 ≤
      Real.Gamma ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2) := by
    have hpow2 := pow_le_pow_left₀ hGm hconv 2
    rw [mul_pow, ← Real.rpow_natCast (Real.Gamma ((m : ℝ) - 1 / 2) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hGs_pos.le,
      ← Real.rpow_natCast (Real.Gamma ((m : ℝ) + 1 / 2) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hGt_pos.le] at hpow2
    norm_num at hpow2
    exact hpow2
  have hrec : ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2) = Real.Gamma ((m : ℝ) + 1 / 2) := by
    have hadd := Real.Gamma_add_one hs.ne'
    rw [show ((m : ℝ) - 1 / 2) + 1 = (m : ℝ) + 1 / 2 by ring] at hadd
    exact hadd.symm
  have hmul : ((m : ℝ) - 1 / 2) * Real.Gamma (m : ℝ) ^ 2 ≤ Real.Gamma ((m : ℝ) + 1 / 2) ^ 2 := by
    calc ((m : ℝ) - 1 / 2) * Real.Gamma (m : ℝ) ^ 2
      _ ≤ ((m : ℝ) - 1 / 2) * (Real.Gamma ((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) + 1 / 2)) :=
          mul_le_mul_of_nonneg_left hsq hs.le
      _ = (((m : ℝ) - 1 / 2) * Real.Gamma ((m : ℝ) - 1 / 2)) * Real.Gamma ((m : ℝ) + 1 / 2) := by
          ring
      _ = Real.Gamma ((m : ℝ) + 1 / 2) ^ 2 := by rw [hrec, sq]
  have hdiv : (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2)) ^ 2 ≤ 1 / ((m : ℝ) - 1 / 2) := by
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hGt_pos) hs]
    linarith
  have hsqrt := Real.le_sqrt_of_sq_le hdiv
  rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsqrt

/-- `largestComponentLimitMeasure` assigns zero mass to `{1}`. -/
theorem largestComponentLimitMeasure_singleton_one :
    largestComponentLimitMeasure {(1 : ℝ)} = 0 := by
  have hbound : ∀ m : ℕ, 1 ≤ m →
      largestComponentLimitMeasure.real {(1 : ℝ)} ≤
        (Real.sqrt Real.pi / 2) * (1 / Real.sqrt ((m : ℝ) - 1 / 2)) := fun m hm ↦ by
    have h1 := measureReal_singleton_one_le_integral_pow m
    rw [integral_pow_largestComponentLimitMeasure hm] at h1
    have h2 := integral_exp_neg_expIntegralE1_mul_pow_le_gamma hm
    have hGt_pos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have h3 : (Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) ≤
        (Real.sqrt Real.pi / 2) * (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2)) := by
      rw [show (Real.sqrt Real.pi / 2) * (Real.Gamma (m : ℝ) / Real.Gamma ((m : ℝ) + 1 / 2)) =
          (Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) * Real.Gamma (m : ℝ) by ring]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left (gamma_div_gamma_add_half_le hm)
      (by positivity)))
  have htend :
      Tendsto (fun m : ℕ ↦ (Real.sqrt Real.pi / 2) * (1 / Real.sqrt ((m : ℝ) - 1 / 2)))
        atTop (𝓝 0) := by
    have hsub : Tendsto (fun m : ℕ ↦ (m : ℝ) - 1 / 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun m : ℕ ↦ 1 / Real.sqrt ((m : ℝ) - 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hsub)
    simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt Real.pi / 2)).mul hdiv
  have hreal_le : largestComponentLimitMeasure.real {(1 : ℝ)} ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend
      ((eventually_ge_atTop 1).mono fun m hm ↦ hbound m hm)
  have hreal_eq : largestComponentLimitMeasure.real {(1 : ℝ)} = 0 :=
    le_antisymm hreal_le measureReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_eq
  exact hreal_eq.resolve_right (measure_ne_top _ _)

end EndpointOne

/-! ### 4. Zero Boundary Mass at `0` via Laplace Transform and Integration by Parts -/

section EndpointZero

private noncomputable def sheppLloydDensity (u : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-expIntegralE1 u / 2 - u) * u⁻¹

private lemma sheppLloydDensity_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ sheppLloydDensity u := by
  dsimp only [sheppLloydDensity]
  positivity

private lemma integrableOn_sheppLloydDensity :
    IntegrableOn sheppLloydDensity (Set.Ioi (0 : ℝ)) := by
  have hα : -1 - 1 / (2 * Real.exp 1) < (-1 : ℝ) := by
    have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
    linarith
  have hbase :
      IntegrableOn (fun u : ℝ ↦ Real.exp (-expIntegralE1 u / 2 - u) * u⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_neg_expIntegralE1_mul_rpow hα).congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg_one]
  refine (hbase.const_mul (1 / 2)).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [sheppLloydDensity]
  ring

private lemma integral_sheppLloydDensity_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u = 1 := by
  have hH_deriv : ∀ u : ℝ, 0 < u →
      HasDerivAt (fun x : ℝ ↦ Real.exp (-expIntegralE1 x / 2)) (sheppLloydDensity u) u :=
    fun u hu ↦ by
      have hd := ((hasDerivAt_expIntegralE1 hu).fun_neg.div_const 2).exp
      convert hd using 1
      dsimp only [sheppLloydDensity]
      rw [sub_eq_add_neg, Real.exp_add]
      ring
  let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have ha_pos (n : ℕ) : 0 < a n := by positivity
  have hab (n : ℕ) : a n ≤ b n := by
    dsimp only [a, b]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    exact hle.trans h1
  have hftc (n : ℕ) :
      ∫ u in a n..b n, sheppLloydDensity u =
        Real.exp (-expIntegralE1 (b n) / 2) - Real.exp (-expIntegralE1 (a n) / 2) := by
    have hint : IntervalIntegrable sheppLloydDensity volume (a n) (b n) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)]
      exact integrableOn_sheppLloydDensity.mono_set
        (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha_pos n).le))
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Real.exp (-expIntegralE1 x / 2)) (fun x hx ↦ ?_) hint
    rw [Set.uIcc_of_le (hab n)] at hx
    exact hH_deriv x ((ha_pos n).trans_le hx.1)
  have ha_lim : Tendsto (fun n : ℕ ↦ Real.exp (-expIntegralE1 (a n) / 2)) atTop (𝓝 0) := by
    have ha_nhds : Tendsto a atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall ha_pos)
    have hE1 := tendsto_expIntegralE1_nhdsGT_zero.comp ha_nhds
    have hneg : Tendsto (fun n : ℕ ↦ -expIntegralE1 (a n) / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp hE1).atBot_div_const zero_lt_two
    exact Real.tendsto_exp_atBot.comp hneg
  have hb_lim : Tendsto (fun n : ℕ ↦ Real.exp (-expIntegralE1 (b n) / 2)) atTop (𝓝 1) := by
    have hb_top : Tendsto b atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hE1 := tendsto_expIntegralE1_atTop.comp hb_top
    have hdiv : Tendsto (fun n : ℕ ↦ -expIntegralE1 (b n) / 2) atTop (𝓝 0) := by
      simpa using (hE1.neg).div_const 2
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdiv
  have hrhs_lim :
      Tendsto (fun n : ℕ ↦ ∫ u in a n..b n, sheppLloydDensity u) atTop (𝓝 1) := by
    simpa only [sub_zero] using (hb_lim.sub ha_lim).congr fun n ↦ (hftc n).symm
  have hlhs_lim :
      Tendsto (fun n : ℕ ↦ ∫ u in a n..b n, sheppLloydDensity u) atTop
        (𝓝 (∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u)) := by
    have hdc : Tendsto (fun n : ℕ ↦
          ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (a n) (b n)).indicator sheppLloydDensity u)
        atTop (𝓝 (∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u)) := by
      refine tendsto_integral_of_dominated_convergence (fun u ↦ ‖sheppLloydDensity u‖)
        (fun _ ↦ integrableOn_sheppLloydDensity.aestronglyMeasurable.indicator measurableSet_Ioc)
        integrableOn_sheppLloydDensity.norm
        (fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hev_a : ∀ᶠ n : ℕ in atTop, a n < u :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hu)
      have hb_top : Tendsto b atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hev_b : ∀ᶠ n : ℕ in atTop, u ≤ b n := hb_top.eventually (eventually_ge_atTop u)
      refine tendsto_const_nhds.congr' ((hev_a.and hev_b).mono fun n ⟨hna, hnb⟩ ↦ ?_)
      dsimp only
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hna, hnb⟩)]
    refine hdc.congr fun n ↦ ?_
    rw [intervalIntegral.integral_of_le (hab n), setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (ha_pos n).le))]
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

private lemma sqrt_pi_div_two_gamma_add_half {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2)) =
      (1 / 2) * ((4 : ℝ) ^ m * (m ! : ℝ) / ((2 * m)! : ℝ)) := by
  rw [Real.Gamma_nat_add_half m]
  have hfac_nat : (2 * m)! = (2 * m)‼ * (2 * m - 1)‼ := by
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * m - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)] at h
  rw [Nat.doubleFactorial_two_mul] at hfac_nat
  have hfac : ((2 * m)! : ℝ) = (2 : ℝ) ^ m * (m ! : ℝ) * ((2 * m - 1)‼ : ℝ) := by
    exact_mod_cast hfac_nat
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hdf : ((2 * m - 1)‼ : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [hfac, h4]
  field_simp [hpi, hdf]

private lemma factorial_mul_factorial_le_two_mul_factorial (m : ℕ) :
    m ! * m ! ≤ (2 * m)! := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
  rw [show 2 * m - m = m by omega] at h
  have hc : 1 ≤ (2 * m).choose m := Nat.choose_pos (by omega)
  nlinarith [Nat.factorial_pos m]

private lemma integrableOn_sheppLloydDensity_mul_pow (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ sheppLloydDensity u * u ^ m) (Set.Ioi (0 : ℝ)) := by
  cases m with
  | zero =>
    simpa only [pow_zero, mul_one] using integrableOn_sheppLloydDensity
  | succ k =>
    have hα : -1 - 1 / (2 * Real.exp 1) < (k : ℝ) := by
      have h0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hexp : 0 < 1 / (2 * Real.exp 1) := by positivity
      linarith
    have hbase := (integrableOn_exp_neg_expIntegralE1_mul_rpow hα).const_mul (1 / 2)
    refine hbase.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun u (hu : 0 < u) ↦ ?_)
    dsimp only [sheppLloydDensity]
    rw [Real.rpow_natCast, pow_succ]
    field_simp [hu.ne']

private lemma integral_exp_neg_mul_largestComponentLimitMeasure {lam : ℝ} (hlam : 0 < lam) :
    ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure =
      ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u)) := by
  let FL : ℕ → ℝ → ℝ := fun m u ↦ ((-lam) ^ m / (m ! : ℝ)) * u ^ m
  have hFL_sum : ∀ u : ℝ, HasSum (fun m : ℕ ↦ FL m u) (Real.exp (-lam * u)) := fun u ↦ by
    have h := NormedSpace.expSeries_div_hasSum_exp (-lam * u)
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr_fun fun m ↦ ?_
    dsimp only [FL]
    rw [mul_pow]
    ring
  have hFL_int : ∀ m : ℕ, Integrable (FL m) largestComponentLimitMeasure := fun m ↦
    (integrable_pow_largestComponentLimitMeasure m).const_mul _
  have hFL_norm : Summable fun m : ℕ ↦ ∫ u, ‖FL m u‖ ∂largestComponentLimitMeasure := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial lam)
    calc ∫ u, ‖FL m u‖ ∂largestComponentLimitMeasure
      _ ≤ ∫ _u : ℝ, lam ^ m / (m ! : ℝ) ∂largestComponentLimitMeasure := by
          refine integral_mono_ae (hFL_int m).norm (integrable_const _) ?_
          filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
          dsimp only [FL]
          rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hlam,
            abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_of_nonneg hu.1]
          exact mul_le_of_le_one_right (div_nonneg (pow_nonneg hlam.le m) (Nat.cast_nonneg _))
            (pow_le_one₀ hu.1 hu.2)
      _ = lam ^ m / (m ! : ℝ) := by simp
  have hLHS :
      ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure =
        ∑' m : ℕ, ((-lam) ^ m / (m ! : ℝ)) * ∫ u, u ^ m ∂largestComponentLimitMeasure := by
    have hts := (integral_tsum_of_summable_integral_norm hFL_int hFL_norm).symm
    have hpt : (fun u : ℝ ↦ ∑' m : ℕ, FL m u) = fun u : ℝ ↦ Real.exp (-lam * u) :=
      funext fun u ↦ (hFL_sum u).tsum_eq
    rw [hpt] at hts
    rw [hts]
    refine tsum_congr fun m ↦ ?_
    exact integral_const_mul _ _
  let FR : ℕ → ℝ → ℝ := fun m u ↦
    sheppLloydDensity u * ((-1) ^ m * ((4 : ℝ) ^ m * lam ^ m * u ^ m) / ((2 * m)! : ℝ))
  have hFR_sum : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasSum (fun m : ℕ ↦ FR m u) (sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u))) :=
    fun u (hu : 0 < u) ↦ by
      have hc := (Real.hasSum_cos (2 * Real.sqrt (lam * u))).mul_left (sheppLloydDensity u)
      refine hc.congr_fun fun m ↦ ?_
      dsimp only [FR]
      congr 1
      have hsq : (2 * Real.sqrt (lam * u)) ^ (2 * m) = (4 : ℝ) ^ m * lam ^ m * u ^ m := by
        rw [pow_mul, mul_pow, Real.sq_sqrt (mul_pos hlam hu).le]
        norm_num
        ring
      rw [hsq]
  have hFR_int : ∀ m : ℕ, IntegrableOn (FR m) (Set.Ioi (0 : ℝ)) := fun m ↦ by
    have hcon := (integrableOn_sheppLloydDensity_mul_pow m).const_mul
      ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * lam ^ m / ((2 * m)! : ℝ))
    refine hcon.congr (ae_of_all _ fun u ↦ ?_)
    dsimp only [FR]
    ring
  have hFR_norm :
      Summable fun m : ℕ ↦ ∫ u in Set.Ioi (0 : ℝ), ‖FR m u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (Real.summable_pow_div_factorial (4 * lam))
    have heq_norm :
        ∫ u in Set.Ioi (0 : ℝ), ‖FR m u‖ =
          ((4 : ℝ) ^ m * lam ^ m / ((2 * m)! : ℝ)) *
            ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ m := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      dsimp only [FR]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sheppLloydDensity_nonneg hu), abs_div,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ m * lam ^ m * u ^ m),
        abs_of_nonneg (Nat.cast_nonneg _)]
      ring
    rw [heq_norm]
    cases m with
    | zero =>
      simp [integral_sheppLloydDensity_Ioi]
    | succ k =>
      have hle_gamma :
          ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1) ≤
            (1 / 2 : ℝ) * Real.Gamma ((k + 1 : ℕ) : ℝ) := by
        have hstep :
            ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1) =
              (1 / 2 : ℝ) *
                ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ k := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
          dsimp only [sheppLloydDensity]
          rw [pow_succ]
          field_simp [hu.ne']
        rw [hstep]
        exact mul_le_mul_of_nonneg_left
          (integral_exp_neg_expIntegralE1_mul_pow_le_gamma (Nat.succ_pos k)) (by norm_num)
      have hGm : Real.Gamma ((k + 1 : ℕ) : ℝ) = (k ! : ℝ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
      have hfac_le : (k ! : ℝ) * ((k + 1)! : ℝ) ≤ ((2 * (k + 1))! : ℝ) := by
        have h1 : k ! ≤ (k + 1)! := Nat.factorial_le (Nat.le_succ k)
        have h2 := factorial_mul_factorial_le_two_mul_factorial (k + 1)
        exact_mod_cast (Nat.mul_le_mul_right ((k + 1)!) h1).trans h2
      have hdiv_le : (k ! : ℝ) / ((2 * (k + 1))! : ℝ) ≤ 1 / ((k + 1)! : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact hfac_le
      calc ((4 : ℝ) ^ (k + 1) * lam ^ (k + 1) / ((2 * (k + 1))! : ℝ)) *
            ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1)
        _ ≤ ((4 : ℝ) ^ (k + 1) * lam ^ (k + 1) / ((2 * (k + 1))! : ℝ)) *
              ((1 / 2 : ℝ) * Real.Gamma ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle_gamma (by positivity)
        _ ≤ ((4 : ℝ) ^ (k + 1) * lam ^ (k + 1) / ((2 * (k + 1))! : ℝ)) * (k ! : ℝ) := by
            rw [hGm]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            nlinarith [show (0 : ℝ) ≤ (k ! : ℝ) from Nat.cast_nonneg _]
        _ = (4 : ℝ) ^ (k + 1) * lam ^ (k + 1) * ((k ! : ℝ) / ((2 * (k + 1))! : ℝ)) := by ring
        _ ≤ (4 : ℝ) ^ (k + 1) * lam ^ (k + 1) * (1 / ((k + 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (4 * lam) ^ (k + 1) / ((k + 1)! : ℝ) := by rw [mul_pow]; ring
  have hRHS :
      ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u)) =
        ∑' m : ℕ, ∫ u in Set.Ioi (0 : ℝ), FR m u := by
    have hts := (integral_tsum_of_summable_integral_norm hFR_int hFR_norm).symm
    have hae :
        (fun u : ℝ ↦ ∑' m : ℕ, FR m u) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
          fun u : ℝ ↦ sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hFR_sum u hu).tsum_eq
    rw [integral_congr_ae hae] at hts
    exact hts
  rw [hLHS, hRHS]
  refine tsum_congr fun m ↦ ?_
  cases m with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_zero, mul_one,
      integral_const, smul_eq_mul, probReal_univ, FR]
    exact integral_sheppLloydDensity_Ioi.symm
  | succ k =>
    rw [integral_pow_largestComponentLimitMeasure (Nat.succ_pos k)]
    have hcoef :
        ((-lam) ^ (k + 1) / ((k + 1)! : ℝ)) *
            (Real.sqrt Real.pi / (2 * Real.Gamma (((k + 1 : ℕ) : ℝ) + 1 / 2))) =
          (1 / 2 : ℝ) *
            ((-1) ^ (k + 1) * (4 : ℝ) ^ (k + 1) * lam ^ (k + 1) / ((2 * (k + 1))! : ℝ)) := by
      rw [sqrt_pi_div_two_gamma_add_half (Nat.succ_pos k), neg_eq_neg_one_mul, mul_pow]
      field_simp
    have hint_eq :
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (k + 1 - 1) =
          2 * ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      dsimp only [sheppLloydDensity]
      rw [Nat.add_sub_cancel, pow_succ]
      field_simp [hu.ne']
    rw [← mul_assoc, hcoef, hint_eq]
    calc ((1 / 2 : ℝ) *
            ((-1) ^ (k + 1) * (4 : ℝ) ^ (k + 1) * lam ^ (k + 1) / ((2 * (k + 1))! : ℝ))) *
          (2 * ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1))
      _ = ((-1) ^ (k + 1) * ((4 : ℝ) ^ (k + 1) * lam ^ (k + 1)) / ((2 * (k + 1))! : ℝ)) *
            ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * u ^ (k + 1) := by ring
      _ = ∫ u in Set.Ioi (0 : ℝ), FR (k + 1) u := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          dsimp only [FR]
          ring

private lemma abs_intervalIntegral_sheppLloydDensity_mul_cos_le
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ K : ℝ, ∀ lam : ℝ, 0 < lam →
      |∫ u in δ..M, sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u))| ≤
        K / Real.sqrt lam := by
  let a : ℝ → ℝ := fun u ↦ (1 / 2) * Real.exp (-expIntegralE1 u / 2 - u)
  let a' : ℝ → ℝ := fun u ↦
    (1 / 2) * (Real.exp (-expIntegralE1 u / 2 - u) * (u⁻¹ * Real.exp (-u) / 2 - 1))
  let b : ℝ → ℝ := fun u ↦ u⁻¹ * Real.sqrt u
  let b' : ℝ → ℝ := fun u ↦ -(u ^ 2)⁻¹ * Real.sqrt u + u⁻¹ * (1 / (2 * Real.sqrt u))
  let h : ℝ → ℝ := fun u ↦ a u * b u
  let h' : ℝ → ℝ := fun u ↦ a' u * b u + a u * b' u
  have hh_eq : ∀ u : ℝ, h u = sheppLloydDensity u * Real.sqrt u := fun u ↦ by
    dsimp only [h, a, b, sheppLloydDensity]; ring
  have hE1_cont : ContinuousOn expIntegralE1 (Set.Icc δ M) := fun u hu ↦
    (hasDerivAt_expIntegralE1 (hδ.trans_le hu.1)).continuousAt.continuousWithinAt
  have ha_deriv : ∀ u : ℝ, 0 < u → HasDerivAt a (a' u) u := fun u hu ↦ by
    have hE1 := hasDerivAt_expIntegralE1 hu
    have h1 : HasDerivAt (fun x : ℝ ↦ -expIntegralE1 x / 2 - x)
        (u⁻¹ * Real.exp (-u) / 2 - 1) u := by
      refine ((hE1.fun_neg.div_const 2).fun_sub (hasDerivAt_id u)).congr_deriv ?_
      ring
    exact h1.exp.const_mul (1 / 2)
  have hb_deriv : ∀ u : ℝ, 0 < u → HasDerivAt b (b' u) u := fun u hu ↦
    (hasDerivAt_inv hu.ne').mul (Real.hasDerivAt_sqrt hu.ne')
  have hh_deriv : ∀ u : ℝ, 0 < u → HasDerivAt h (h' u) u := fun u hu ↦
    (ha_deriv u hu).mul (hb_deriv u hu)
  have hh'_cont : ContinuousOn h' (Set.Icc δ M) := by
    have hne : ∀ u ∈ Set.Icc δ M, u ≠ 0 := fun u hu ↦ (hδ.trans_le hu.1).ne'
    have hsq_ne : ∀ u ∈ Set.Icc δ M, 2 * Real.sqrt u ≠ 0 := fun u hu ↦
      mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hδ.trans_le hu.1)).ne'
    have hsq_pos_cont : ContinuousOn Real.sqrt (Set.Icc δ M) := Real.continuous_sqrt.continuousOn
    have hinv_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Icc δ M) := continuousOn_inv₀.mono hne
    have hinv2_cont : ContinuousOn (fun u : ℝ ↦ (u ^ 2)⁻¹) (Set.Icc δ M) :=
      (continuousOn_pow 2).inv₀ fun u hu ↦ pow_ne_zero 2 (hne u hu)
    have hexp_cont : ContinuousOn (fun u : ℝ ↦ Real.exp (-expIntegralE1 u / 2 - u))
        (Set.Icc δ M) :=
      (hE1_cont.neg.div_const 2 |>.sub continuousOn_id).rexp
    have ha_cont : ContinuousOn a (Set.Icc δ M) := continuousOn_const.mul hexp_cont
    have ha'_cont : ContinuousOn a' (Set.Icc δ M) := by
      refine continuousOn_const.mul (hexp_cont.mul ?_)
      exact ((hinv_cont.mul continuous_neg.rexp.continuousOn).div_const 2).sub continuousOn_const
    have hb_cont : ContinuousOn b (Set.Icc δ M) := hinv_cont.mul hsq_pos_cont
    have hb'_cont : ContinuousOn b' (Set.Icc δ M) := by
      refine (hinv2_cont.neg.mul hsq_pos_cont).add (hinv_cont.mul ?_)
      exact continuousOn_const.div (continuousOn_const.mul hsq_pos_cont) hsq_ne
    exact (ha'_cont.mul hb_cont).add (ha_cont.mul hb'_cont)
  have h_hint : IntervalIntegrable h' volume δ M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδM]
    exact (hh'_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨|h M| + |h δ| + ∫ u in δ..M, |h' u|, fun lam hlam ↦ ?_⟩
  let v : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.sqrt (lam * u))
  let v' : ℝ → ℝ := fun u ↦ Real.cos (2 * Real.sqrt (lam * u)) * (Real.sqrt lam / Real.sqrt u)
  have hv_deriv : ∀ u ∈ Set.uIcc δ M, HasDerivAt v (v' u) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hδM] at hu
    have hu0 : 0 < u := hδ.trans_le hu.1
    have hlu : lam * u ≠ 0 := (mul_pos hlam hu0).ne'
    have hd_mul : HasDerivAt (fun x : ℝ ↦ lam * x) lam u := by
      simpa using (hasDerivAt_id u).const_mul lam
    have hd_sq : HasDerivAt (fun x : ℝ ↦ 2 * Real.sqrt (lam * x))
        (Real.sqrt lam / Real.sqrt u) u := by
      convert (hd_mul.sqrt hlu).const_mul 2 using 1
      rw [Real.sqrt_mul hlam.le]
      have hsq_lam : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
      have hsq_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
      field_simp [hsq_lam, hsq_u]
      nlinarith [Real.mul_self_sqrt hlam.le]
    exact hd_sq.sin
  have hv'_cont : ContinuousOn v' (Set.Icc δ M) := by
    have hsq_ne : ∀ u ∈ Set.Icc δ M, Real.sqrt u ≠ 0 := fun u hu ↦
      (Real.sqrt_pos.mpr (hδ.trans_le hu.1)).ne'
    have hcos : ContinuousOn (fun u : ℝ ↦ Real.cos (2 * Real.sqrt (lam * u))) (Set.Icc δ M) :=
      (Real.continuous_cos.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousOn
    exact hcos.mul (continuousOn_const.div Real.continuous_sqrt.continuousOn hsq_ne)
  have hv'_int : IntervalIntegrable v' volume δ M := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδM]
    exact (hv'_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun u hu ↦ by
      rw [Set.uIcc_of_le hδM] at hu
      exact hh_deriv u (hδ.trans_le hu.1))
    hv_deriv h_hint hv'_int
  have hid :
      ∫ u in δ..M, h u * v' u =
        Real.sqrt lam * ∫ u in δ..M, sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hδM] at hu
    have hsq_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (hδ.trans_le hu.1)).ne'
    rw [hh_eq u]
    dsimp only [v']
    field_simp [hsq_u]
  rw [hid] at hibp
  have hsq_lam : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hnorm_eq :
      |∫ u in δ..M, sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u))| =
        |h M * v M - h δ * v δ - ∫ u in δ..M, h' u * v u| / Real.sqrt lam := by
    rw [← hibp, abs_mul, abs_of_pos hsq_lam, mul_div_cancel_left₀ _ hsq_lam.ne']
  rw [hnorm_eq]
  refine div_le_div_of_nonneg_right ?_ hsq_lam.le
  have hsin_le : ∀ u : ℝ, |v u| ≤ 1 := fun u ↦ Real.abs_sin_le_one _
  have hcont_abs : ContinuousOn (fun u ↦ |h' u * v u|) (Set.Icc δ M) :=
    (hh'_cont.mul (Real.continuous_sin.comp (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousOn).abs
  have hint_abs : IntervalIntegrable (fun u ↦ |h' u * v u|) volume δ M :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδM).mpr
      (hcont_abs.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hbound_int : |∫ u in δ..M, h' u * v u| ≤ ∫ u in δ..M, |h' u| := by
    calc |∫ u in δ..M, h' u * v u|
      _ ≤ ∫ u in δ..M, |h' u * v u| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.abs_integral_le_integral_abs hδM
      _ ≤ ∫ u in δ..M, |h' u| := by
          refine intervalIntegral.integral_mono_on hδM hint_abs h_hint.abs fun u _ ↦ ?_
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hsin_le u)
  calc |h M * v M - h δ * v δ - ∫ u in δ..M, h' u * v u|
    _ ≤ |h M * v M - h δ * v δ| + |∫ u in δ..M, h' u * v u| := abs_sub _ _
    _ ≤ (|h M * v M| + |h δ * v δ|) + ∫ u in δ..M, |h' u| :=
        add_le_add (abs_sub _ _) hbound_int
    _ ≤ (|h M| + |h δ|) + ∫ u in δ..M, |h' u| := by
        refine add_le_add (add_le_add ?_ ?_) le_rfl
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hsin_le M)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hsin_le δ)
    _ = |h M| + |h δ| + ∫ u in δ..M, |h' u| := by ring

private lemma tendsto_integral_sheppLloydDensity_Ioc_zero :
    Tendsto (fun δ : ℝ ↦ ∫ u in Set.Ioc (0 : ℝ) δ, sheppLloydDensity u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hdc : Tendsto (fun δ : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) δ).indicator sheppLloydDensity u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _u in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖sheppLloydDensity u‖)
      (Eventually.of_forall fun _ ↦
        integrableOn_sheppLloydDensity.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
        norm_indicator_le_norm_self _ _)
      integrableOn_sheppLloydDensity.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < u :=
      nhdsWithin_le_nhds (Iio_mem_nhds hu)
    refine tendsto_const_nhds.congr' (hev.mono fun δ hδu ↦ ?_)
    exact (Set.indicator_of_notMem
      (fun hmem ↦ hδu.not_ge (Set.mem_Ioc.mp hmem).2) _).symm
  simpa only [integral_zero] using hdc.congr'
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))).mono
      fun δ (hδ : 0 < δ) ↦ by
        rw [setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self])

private lemma tendsto_integral_sheppLloydDensity_Ioi_atTop :
    Tendsto (fun M : ℝ ↦ ∫ u in Set.Ioi M, sheppLloydDensity u) atTop (𝓝 0) := by
  have hdc : Tendsto (fun M : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ), (Set.Ioi M).indicator sheppLloydDensity u)
      atTop (𝓝 (∫ _u in Set.Ioi (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖sheppLloydDensity u‖)
      (Eventually.of_forall fun _ ↦
        integrableOn_sheppLloydDensity.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
        norm_indicator_le_norm_self _ _)
      integrableOn_sheppLloydDensity.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    have hev : ∀ᶠ M : ℝ in atTop, u ≤ M := eventually_ge_atTop u
    refine tendsto_const_nhds.congr' (hev.mono fun M huM ↦ ?_)
    exact (Set.indicator_of_notMem (fun hmem ↦ huM.not_gt hmem) _).symm
  simpa only [integral_zero] using hdc.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun M hM ↦ by
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hM)])

private lemma tendsto_integral_sheppLloydDensity_mul_cos_atTop :
    Tendsto (fun lam : ℝ ↦
        ∫ u in Set.Ioi (0 : ℝ), sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u)))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ_ev : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      (0 < δ ∧ δ < 1) ∧ ∫ u in Set.Ioc (0 : ℝ) δ, sheppLloydDensity u < ε / 3 :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := (0 : ℝ))).and
      (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))).and
      (tendsto_integral_sheppLloydDensity_Ioc_zero.eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))
  obtain ⟨δ, ⟨hδ_pos, hδ_lt⟩, hδ_int⟩ := hδ_ev.exists
  obtain ⟨M, hM_gt, hM_int⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and
      (tendsto_integral_sheppLloydDensity_Ioi_atTop.eventually
        (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))).exists
  have hδM : δ ≤ M := hδ_lt.le.trans hM_gt.le
  obtain ⟨K, hK⟩ := abs_intervalIntegral_sheppLloydDensity_mul_cos_le hδ_pos hδM
  have hK_lim : Tendsto (fun lam : ℝ ↦ K / Real.sqrt lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  obtain ⟨L, hL⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and
      (hK_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3)))).exists_forall_of_atTop
  refine ⟨L, fun lam hlam ↦ ?_⟩
  obtain ⟨hlam_pos, hlam_K⟩ := hL lam hlam
  let f : ℝ → ℝ := fun u ↦ sheppLloydDensity u * Real.cos (2 * Real.sqrt (lam * u))
  have hf_int : IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    have hcont : ContinuousOn f (Set.Ioi (0 : ℝ)) := by
      have hf_E1 : ContinuousOn expIntegralE1 (Set.Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦
        (hasDerivAt_expIntegralE1 hu).continuousAt.continuousWithinAt
      have hinv : ContinuousOn (fun u : ℝ ↦ u⁻¹) (Set.Ioi (0 : ℝ)) :=
        continuousOn_inv₀.mono fun _ (hu : 0 < _) ↦ hu.ne'
      have hdens : ContinuousOn sheppLloydDensity (Set.Ioi (0 : ℝ)) :=
        (continuousOn_const.mul ((hf_E1.neg.div_const 2 |>.sub continuousOn_id).rexp)).mul hinv
      exact hdens.mul (Real.continuous_cos.comp (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousOn
    refine integrableOn_sheppLloydDensity.mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sheppLloydDensity_nonneg hu)]
    exact mul_le_of_le_one_right (sheppLloydDensity_nonneg hu) (Real.abs_cos_le_one _)
  have hsplit1 :
      ∫ u in Set.Ioi (0 : ℝ), f u =
        (∫ u in Set.Ioc (0 : ℝ) δ, f u) + ∫ u in Set.Ioi δ, f u := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hf_int.mono_set Set.Ioc_subset_Ioi_self)
      (hf_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le]
  have hsplit2 :
      ∫ u in Set.Ioi δ, f u =
        (∫ u in Set.Ioc δ M, f u) + ∫ u in Set.Ioi M, f u := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
      (hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hδ_pos.le)))
      (hf_int.mono_set (Set.Ioi_subset_Ioi (hδ_pos.le.trans hδM))),
      Set.Ioc_union_Ioi_eq_Ioi hδM]
  have hb1 : |∫ u in Set.Ioc (0 : ℝ) δ, f u| ≤ ∫ u in Set.Ioc (0 : ℝ) δ, sheppLloydDensity u := by
    calc |∫ u in Set.Ioc (0 : ℝ) δ, f u|
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) δ, |f u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm f (μ := volume.restrict (Set.Ioc (0 : ℝ) δ))
      _ ≤ ∫ u in Set.Ioc (0 : ℝ) δ, sheppLloydDensity u := by
          refine setIntegral_mono_on (hf_int.mono_set Set.Ioc_subset_Ioi_self).abs
            (integrableOn_sheppLloydDensity.mono_set Set.Ioc_subset_Ioi_self)
            measurableSet_Ioc fun u hu ↦ ?_
          dsimp only [f]
          rw [abs_mul, abs_of_nonneg (sheppLloydDensity_nonneg hu.1)]
          exact mul_le_of_le_one_right (sheppLloydDensity_nonneg hu.1) (Real.abs_cos_le_one _)
  have hb2 : |∫ u in Set.Ioc δ M, f u| ≤ K / Real.sqrt lam := by
    rw [← intervalIntegral.integral_of_le hδM]
    exact hK lam hlam_pos
  have hb3 : |∫ u in Set.Ioi M, f u| ≤ ∫ u in Set.Ioi M, sheppLloydDensity u := by
    calc |∫ u in Set.Ioi M, f u|
      _ ≤ ∫ u in Set.Ioi M, |f u| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm f (μ := volume.restrict (Set.Ioi M))
      _ ≤ ∫ u in Set.Ioi M, sheppLloydDensity u := by
          refine setIntegral_mono_on
            (hf_int.mono_set (Set.Ioi_subset_Ioi (hδ_pos.le.trans hδM))).abs
            (integrableOn_sheppLloydDensity.mono_set
              (Set.Ioi_subset_Ioi (hδ_pos.le.trans hδM)))
            measurableSet_Ioi fun u (hu : M < u) ↦ ?_
          have hu0 : 0 < u := (hδ_pos.trans_le hδM).trans hu
          dsimp only [f]
          rw [abs_mul, abs_of_nonneg (sheppLloydDensity_nonneg hu0)]
          exact mul_le_of_le_one_right (sheppLloydDensity_nonneg hu0) (Real.abs_cos_le_one _)
  rw [Real.dist_eq, sub_zero, hsplit1, hsplit2]
  have htri :
      |(∫ u in Set.Ioc (0 : ℝ) δ, f u) +
          ((∫ u in Set.Ioc δ M, f u) + ∫ u in Set.Ioi M, f u)| ≤
        |∫ u in Set.Ioc (0 : ℝ) δ, f u| +
          (|∫ u in Set.Ioc δ M, f u| + |∫ u in Set.Ioi M, f u|) :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  linarith [htri, hb1, hb2, hb3, hδ_int, hM_int, hlam_K]

/-- `largestComponentLimitMeasure` assigns zero mass to `{0}`. -/
theorem largestComponentLimitMeasure_singleton_zero :
    largestComponentLimitMeasure {(0 : ℝ)} = 0 := by
  have hdom :
      Tendsto (fun lam : ℝ ↦ ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure)
        atTop (𝓝 (largestComponentLimitMeasure.real {(0 : ℝ)})) := by
    rw [← integral_indicator_one (measurableSet_singleton (0 : ℝ))]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun lam ↦ by fun_prop)
      ((eventually_ge_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
      (integrable_const (1 : ℝ)) ?_
    · filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [hu.1]
    · filter_upwards [ae_mem_Icc_largestComponentLimitMeasure] with u hu
      by_cases h0 : u = 0
      · subst h0; simp
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
        rw [Set.indicator_of_notMem h0]
        have hneg : Tendsto (fun lam : ℝ ↦ -lam * u) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_mul_const hu_pos
        exact Real.tendsto_exp_atBot.comp hneg
  have hcos :
      Tendsto (fun lam : ℝ ↦ ∫ u, Real.exp (-lam * u) ∂largestComponentLimitMeasure)
        atTop (𝓝 0) :=
    tendsto_integral_sheppLloydDensity_mul_cos_atTop.congr'
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hlam ↦
        (integral_exp_neg_mul_largestComponentLimitMeasure hlam).symm)
  have hreal_eq : largestComponentLimitMeasure.real {(0 : ℝ)} = 0 :=
    tendsto_nhds_unique hdom hcos
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal_eq
  exact hreal_eq.resolve_right (measure_ne_top _ _)

end EndpointZero

/-! ### 5. Support on `(0, 1)` and Section 3 Main Moment Identity -/

section OpenUnitIntervalSupport

/-- **Section 3 support theorem (`main.tex` L511)**: `largestComponentLimitMeasure` is supported
on the open unit interval `(0, 1)`, i.e. $\mathcal{L}((0, 1)) = 1$. -/
theorem largestComponentLimitMeasure_Ioo_eq_one :
    largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1) = 1 := by
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 ∪ ({(0 : ℝ)} ∪ {(1 : ℝ)}) := by
    intro u hu
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hu.2 with rfl | h1
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨h0, h1⟩
  have hnull : largestComponentLimitMeasure ({(0 : ℝ)} ∪ {(1 : ℝ)}) = 0 :=
    measure_union_null largestComponentLimitMeasure_singleton_zero
      largestComponentLimitMeasure_singleton_one
  have hge : 1 ≤ largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1) := by
    calc (1 : ℝ≥0∞)
      _ = largestComponentLimitMeasure (Set.Icc (0 : ℝ) 1) :=
          largestComponentLimitMeasure_Icc_eq_one.symm
      _ ≤ largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1 ∪ ({(0 : ℝ)} ∪ {(1 : ℝ)})) :=
          measure_mono hsub
      _ ≤ largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1) +
            largestComponentLimitMeasure ({(0 : ℝ)} ∪ {(1 : ℝ)}) :=
          measure_union_le _ _
      _ = largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1) := by rw [hnull, add_zero]
  exact le_antisymm (prob_le_one) hge

/-- **Section 3 Moment Identity (`main.tex` L512, with repaired $\sqrt{\pi}$ prefactor)**: for
every $m \ge 1$,
$$\int_{(0, 1)} u^m \, d\mathcal{L}(u) =
\frac{\sqrt{\pi}}{2 \Gamma(m + 1/2)}
\int_0^\infty \exp\!\left(-\frac{1}{2} \int_u^\infty \frac{e^{-v}}{v}\,dv - u\right)
u^{m-1}\,du.$$ -/
theorem setIntegral_Ioo_pow_largestComponentLimitMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ m ∂largestComponentLimitMeasure =
      (Real.sqrt Real.pi / (2 * Real.Gamma ((m : ℝ) + 1 / 2))) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-expIntegralE1 u / 2 - u) * u ^ (m - 1) := by
  have hcompl : largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have hadd := measure_add_measure_compl (μ := largestComponentLimitMeasure)
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [largestComponentLimitMeasure_Ioo_eq_one, measure_univ] at hadd
    have hadd' : (1 : ℝ≥0∞) + largestComponentLimitMeasure (Set.Ioo (0 : ℝ) 1)ᶜ = 1 + 0 := by
      simpa only [add_zero] using hadd
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd'
  have hae : ∀ᵐ u ∂largestComponentLimitMeasure, u ∉ Set.Ioo (0 : ℝ) 1 → u ^ m = 0 := by
    have hnot : ∀ᵐ u ∂largestComponentLimitMeasure, u ∈ Set.Ioo (0 : ℝ) 1 := ae_iff.mpr hcompl
    filter_upwards [hnot] with u hu hnot'
    exact absurd hu hnot'
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hae,
    integral_pow_largestComponentLimitMeasure hm]

end OpenUnitIntervalSupport

end Papers.arxiv_2410_10334

