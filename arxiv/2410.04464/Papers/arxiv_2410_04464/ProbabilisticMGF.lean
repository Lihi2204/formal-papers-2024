module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyu Wang, Yuankui Ma, Taekyun Kim, Dae
   San Kim, "Probabilistic degenerate Bernstein polynomials", arXiv:2410.04464,
   https://arxiv.org/abs/2410.04464. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.ComplexMGF
public import Papers.arxiv_2410_04464.DegeneratePrelims
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Moment Generating Series and Degenerate Exponential Moments of Random Variables

This module connects real random variables $Y$ whose moment generating function $E[e^{t Y}]$
exists in a neighborhood of the origin (`0 ∈ interior (ProbabilityTheory.integrableExpSet Y P)`) to
formal exponential generating series in $\mathbb{R}\llbracket X \rrbracket$, and evaluates the
formal degenerate moment generating series $E[e_\lambda^Y(X)]$ for deterministic, Poisson,
Bernoulli, and binomial random variables.

## Main declarations

- `Papers.arxiv_2410_04464.integrable_pow_of_zero_mem_interior_integrableExpSet`: finiteness of
  all positive integer moments of $Y$.
- `Papers.arxiv_2410_04464.integrable_degFallingFactorial_of_zero_mem_interior_integrableExpSet`:
  integrability of $(Y)_{n,\lambda}$.
- `Papers.arxiv_2410_04464.mgfSeries`: formal moment generating series
  $\sum_{n=0}^{\infty} E[Y^n] \frac{X^n}{n!}$.
- `Papers.arxiv_2410_04464.degMgfSeries`: formal degenerate moment generating series
  $\sum_{n=0}^{\infty} E[(Y)_{n,\lambda}] \frac{X^n}{n!}$.
- `Papers.arxiv_2410_04464.degMgfSeries_eq_subst_degLogSeries`: compositional identity
  $M_{Y,\lambda}(X) = M_Y(\log_\lambda(1 + X))$.
- `Papers.arxiv_2410_04464.hasSum_mgf_of_zero_mem_interior_integrableExpSet`: convergent Taylor
  expansion of `ProbabilityTheory.mgf Y P` around $0$.
- `Papers.arxiv_2410_04464.degMgfSeries_dirac_one`,
  `Papers.arxiv_2410_04464.degMgfSeries_poisson`,
  `Papers.arxiv_2410_04464.degMgfSeries_bernoulli`,
  `Papers.arxiv_2410_04464.degMgfSeries_binomial`: explicit formulas for deterministic $1$,
  Poisson($\alpha$), Bernoulli($p$), and Binomial($m, p$) distributions.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04464`, Sections 1–2):

- Equation `\eqref{7-1}`: `integrable_pow_of_zero_mem_interior_integrableExpSet`,
  `mgfSeries`, `hasSum_mgf_of_zero_mem_interior_integrableExpSet`.
- Equations `\eqref{11}`, `\eqref{18}`, `\eqref{24}` (degenerate MGF series): `degMgfSeries`,
  `degMgfSeries_eq_subst_degLogSeries`.
- Equation `\eqref{33}` (Poisson degenerate MGF): `degMgfSeries_poisson`.
- Equation `\eqref{37}` (Bernoulli degenerate MGF): `degMgfSeries_bernoulli`.
- Equation `\eqref{39}` (binomial degenerate MGF): `degMgfSeries_binomial`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology PowerSeries

namespace Papers.arxiv_2410_04464

/-! ### Moment integrability and formal moment generating series -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- If $0 \in \mathrm{int}(\{t \mid E[e^{t Y}] < \infty\})$, then $Y^n$ is integrable for
every $n \in \mathbb{N}$. -/
theorem integrable_pow_of_zero_mem_interior_integrableExpSet
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (n : ℕ) :
    Integrable (fun ω ↦ Y ω ^ n) P := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hY
  obtain ⟨r, hr0, hr⟩ := hY
  have hr2 : r / 2 ≠ 0 := by positivity
  have hpos : r / 2 ∈ ProbabilityTheory.integrableExpSet Y P :=
    hr (by simp [Metric.mem_ball, abs_of_pos hr0, half_lt_self hr0])
  have hneg : -(r / 2) ∈ ProbabilityTheory.integrableExpSet Y P :=
    hr (by simp [Metric.mem_ball, abs_of_pos hr0, half_lt_self hr0])
  exact ProbabilityTheory.integrable_pow_of_integrable_exp_mul hr2 hpos hneg n

/-- If $0 \in \mathrm{int}(\{t \mid E[e^{t Y}] < \infty\})$, then $(Y)_{n,\lambda}$ is
integrable for every $n \in \mathbb{N}$ and $\lambda \in \mathbb{R}$. -/
theorem integrable_degFallingFactorial_of_zero_mem_interior_integrableExpSet
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ degFallingFactorial (Y ω) lam n) P := by
  have heq :
      (fun ω ↦ degFallingFactorial (Y ω) lam n) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          degStirlingSecond n k lam *
            ∑ j ∈ Finset.range (k + 1), (Nat.signedStirlingFirst k j : ℝ) * Y ω ^ j := by
    ext ω
    rw [degFallingFactorial_eq_sum_degStirlingSecond]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [descPochhammer_eq_sum_signedStirlingFirst ℝ k, Polynomial.eval_finsetSum]
    simp
  rw [heq]
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty =>
    simp
  | @insert k s hks ihs =>
    simp only [Finset.sum_insert hks]
    refine Integrable.add (Integrable.const_mul ?_ _) ihs
    induction Finset.range (k + 1) using Finset.induction_on with
    | empty =>
      simp
    | @insert j t hjt iht =>
      simp only [Finset.sum_insert hjt]
      exact Integrable.add
        ((integrable_pow_of_zero_mem_interior_integrableExpSet hY j).const_mul _) iht

/-- The formal moment generating series
$M_Y(X) = \sum_{n=0}^{\infty} E[Y^n] \frac{X^n}{n!} \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def mgfSeries (Y : Ω → ℝ) (P : Measure Ω) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (∫ ω, Y ω ^ n ∂P) / (n.factorial : ℝ)

/-- Definitional unfolding of `mgfSeries`. -/
theorem mgfSeries_def (Y : Ω → ℝ) (P : Measure Ω) :
    mgfSeries Y P = PowerSeries.mk fun n ↦ (∫ ω, Y ω ^ n ∂P) / (n.factorial : ℝ) := rfl

/-- Coefficient of $X^n$ in `mgfSeries Y P`. -/
@[simp, grind =]
theorem coeff_mgfSeries (Y : Ω → ℝ) (P : Measure Ω) (n : ℕ) :
    PowerSeries.coeff n (mgfSeries Y P) = (∫ ω, Y ω ^ n ∂P) / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `mgfSeries Y P` is $1$ on a probability space. -/
@[simp]
theorem constantCoeff_mgfSeries (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P] :
    PowerSeries.constantCoeff (mgfSeries Y P) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mgfSeries]
  simp

/-- The formal degenerate moment generating series
$M_{Y,\lambda}(X) = \sum_{n=0}^{\infty} E[(Y)_{n,\lambda}] \frac{X^n}{n!} \in
\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def degMgfSeries (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (∫ ω, degFallingFactorial (Y ω) lam n ∂P) / (n.factorial : ℝ)

/-- Coefficient of $X^n$ in `degMgfSeries Y P lam`. -/
@[simp, grind =]
theorem coeff_degMgfSeries (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (degMgfSeries Y P lam) =
      (∫ ω, degFallingFactorial (Y ω) lam n ∂P) / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degMgfSeries Y P lam` is $1$ on a probability space. -/
@[simp]
theorem constantCoeff_degMgfSeries (Y : Ω → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (lam : ℝ) :
    PowerSeries.constantCoeff (degMgfSeries Y P lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degMgfSeries]
  simp

/-- Coefficient of $X^1$ in `degMgfSeries Y P lam` is $E[Y]$. -/
theorem coeff_one_degMgfSeries (Y : Ω → ℝ) (P : Measure Ω) (lam : ℝ) :
    PowerSeries.coeff 1 (degMgfSeries Y P lam) = ∫ ω, Y ω ∂P := by
  simp

/-- Classical specialization at $\lambda = 0$: $M_{Y,0}(X) = M_Y(X)$. -/
@[simp]
theorem degMgfSeries_zero_lam (Y : Ω → ℝ) (P : Measure Ω) :
    degMgfSeries Y P 0 = mgfSeries Y P := by
  ext n
  simp

/-- Compositional relation $M_{Y,\lambda}(X) = M_Y(\log_\lambda(1 + X))$. -/
theorem degMgfSeries_eq_subst_degLogSeries
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) (lam : ℝ) :
    degMgfSeries Y P lam = (mgfSeries Y P).subst (degLogSeries lam) := by
  have hsub := hasSubst_degLogSeries lam
  ext n
  rw [coeff_degMgfSeries, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · have hint :
        ∀ k : ℕ,
          Integrable (fun ω ↦ (Y ω ^ k / (k.factorial : ℝ)) *
            PowerSeries.coeff n ((degLogSeries lam) ^ k)) P := fun k ↦
      ((integrable_pow_of_zero_mem_interior_integrableExpSet hY k).div_const _).mul_const _
    have hint_sum :
        ∀ s : Finset ℕ,
          Integrable (fun ω ↦ ∑ k ∈ s, (Y ω ^ k / (k.factorial : ℝ)) *
            PowerSeries.coeff n ((degLogSeries lam) ^ k)) P := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert j t hjt iht =>
        simp_rw [Finset.sum_insert hjt]
        exact Integrable.add (hint j) iht
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k (mgfSeries Y P) • PowerSeries.coeff n ((degLogSeries lam) ^ k) =
        ∫ ω, ∑ k ∈ Finset.range (n + 1),
          (Y ω ^ k / (k.factorial : ℝ)) * PowerSeries.coeff n ((degLogSeries lam) ^ k) ∂P := by
      induction Finset.range (n + 1) using Finset.induction_on with
      | empty =>
        simp
      | @insert k s hks ihs =>
        rw [Finset.sum_insert hks, ihs]
        simp_rw [Finset.sum_insert hks]
        rw [MeasureTheory.integral_add (hint k) (hint_sum s)]
        congr 1
        rw [smul_eq_mul, coeff_mgfSeries, integral_mul_const, integral_div]
    rw [hsum]
    have hpt :
        ∀ ω,
          (∑ k ∈ Finset.range (n + 1),
            (Y ω ^ k / (k.factorial : ℝ)) * PowerSeries.coeff n ((degLogSeries lam) ^ k)) =
          (1 / (n.factorial : ℝ)) * degFallingFactorial (Y ω) lam n := by
      intro ω
      have hsub_ω :=
        congrArg (PowerSeries.coeff n)
          (subst_rescale_exp_degLogSeries (Y ω) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩)
      rw [PowerSeries.coeff_subst' hsub, coeff_degExpSeries] at hsub_ω
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))] at hsub_ω
      · simpa [PowerSeries.coeff_exp, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          hsub_ω
      · intro k hk
        simp only [Function.mem_support, ne_eq] at hk
        rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        by_contra hlt
        push Not at hlt
        apply hk
        rw [coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_degLogSeries lam) hlt,
          smul_zero]
    simp_rw [hpt]
    rw [integral_const_mul, one_div, div_eq_inv_mul]
  · intro k hk
    simp only [Function.mem_support, ne_eq] at hk
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    by_contra hlt
    push Not at hlt
    apply hk
    rw [coeff_pow_eq_zero_of_constantCoeff_zero (constantCoeff_degLogSeries lam) hlt, smul_zero]

/-- Analytic Taylor expansion $E[e^{t Y}] = \sum_{n=0}^{\infty} \frac{t^n}{n!} E[Y^n]$ on a
neighborhood of $t = 0$. -/
theorem hasSum_mgf_of_zero_mem_interior_integrableExpSet
    (hY : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P)) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n ↦ (∫ ω, Y ω ^ n ∂P) * t ^ n / (n.factorial : ℝ))
        (ProbabilityTheory.mgf Y P t) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hY
  obtain ⟨r, hr0, hr⟩ := hY
  refine ⟨r, hr0, fun t ht ↦ ?_⟩
  have hdiff : DifferentiableOn ℂ (ProbabilityTheory.complexMGF Y P) (Metric.ball (0 : ℂ) r) := by
    refine ProbabilityTheory.differentiableOn_complexMGF.mono fun z hz ↦ ?_
    simp only [Metric.mem_ball, dist_zero_right] at hz
    have hre : z.re ∈ interior (Metric.ball (0 : ℝ) r) := by
      rw [Metric.isOpen_ball.interior_eq]
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (Complex.abs_re_le_norm z).trans_lt hz
    exact interior_mono hr hre
  have hball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    simp [Metric.mem_ball, ht]
  have hsum_c := Complex.hasSum_taylorSeries_on_ball hdiff hball
  simp only [sub_zero] at hsum_c
  have hsum_re := Complex.reCLM.hasSum hsum_c
  rw [Complex.reCLM_apply, ProbabilityTheory.re_complexMGF_ofReal] at hsum_re
  convert hsum_re using 2 with n
  have hmem : (0 : ℂ).re ∈ interior (ProbabilityTheory.integrableExpSet Y P) := by
    have hY' : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet Y P) :=
      interior_mono hr (by
        rw [Metric.isOpen_ball.interior_eq]
        exact Metric.mem_ball_self hr0)
    simpa using hY'
  rw [ProbabilityTheory.iteratedDeriv_complexMGF hmem n]
  simp_rw [zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_pow]
  have hcast : (∫ x : Ω, ((Y x ^ n : ℝ) : ℂ) ∂P) = ((∫ x : Ω, Y x ^ n ∂P : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast]
  simp only [Complex.reCLM_apply, smul_eq_mul]
  norm_cast
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

end Moments

/-! ### Explicit evaluations for deterministic, Poisson, Bernoulli, and binomial variables -/

section Distributions

/-- The deterministic random variable $Y = 1$ has MGF integrable everywhere. -/
theorem zero_mem_interior_integrableExpSet_dirac_one :
    (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) (Measure.dirac 1)) := by
  have huniv : ProbabilityTheory.integrableExpSet (id : ℝ → ℝ) (Measure.dirac 1) = Set.univ := by
    ext t
    simp [ProbabilityTheory.integrableExpSet, integrable_dirac]
  rw [huniv, interior_univ]
  trivial

/-- Formal MGF series of the deterministic random variable $Y = 1$ is $\exp(X)$. -/
@[simp]
theorem mgfSeries_dirac_one :
    mgfSeries (id : ℝ → ℝ) (Measure.dirac 1) = PowerSeries.exp ℝ := by
  ext n
  simp [PowerSeries.coeff_exp, integral_dirac]

/-- Formal degenerate MGF series of $Y = 1$ is $e_\lambda(X)$. -/
@[simp]
theorem degMgfSeries_dirac_one (lam : ℝ) :
    degMgfSeries (id : ℝ → ℝ) (Measure.dirac 1) lam = degExpSeries 1 lam := by
  rw [degMgfSeries_eq_subst_degLogSeries zero_mem_interior_integrableExpSet_dirac_one,
    mgfSeries_dirac_one]
  simpa using subst_rescale_exp_degLogSeries (1 : ℝ) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩

/-- A Poisson random variable with parameter $\alpha \ge 0$ has MGF integrable everywhere. -/
theorem zero_mem_interior_integrableExpSet_poisson (α : ℝ≥0) :
    (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
        ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ))) := by
  have huniv :
      ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
          ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) =
        Set.univ := by
    ext t
    simp only [ProbabilityTheory.integrableExpSet, Set.mem_univ, iff_true]
    have hmgf :
        0 < ProbabilityTheory.mgf (fun x : ℝ ↦ x)
          ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) t := by
      rw [TauCeti.Probability.mgf_id_map_cast_poissonMeasure]
      exact Real.exp_pos _
    exact ProbabilityTheory.mgf_pos_iff.mp hmgf
  rw [huniv, interior_univ]
  trivial

/-- Formal MGF series of a Poisson($\alpha$) random variable is $\exp(\alpha(\exp(X) - 1))$. -/
theorem mgfSeries_poisson (α : ℝ≥0) :
    mgfSeries (id : ℝ → ℝ) ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (α : ℝ) * (PowerSeries.exp ℝ - 1)) := by
  have hbell := degBellSeries_eq_subst_exp (0 : ℝ) (α : ℝ)
  simp only [degExpSeries_zero_lam, PowerSeries.rescale_one, RingHom.id_apply] at hbell
  rw [← hbell]
  ext n
  simp only [coeff_mgfSeries, id_eq, PowerSeries.coeff_mk, degBellPoly_def,
    degStirlingSecond_zero_lam]
  have hmom :
      (∫ x : ℝ, x ^ n ∂((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ))) =
        ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * (α : ℝ) ^ k := by
    rw [integral_map (by fun_prop) (by fun_prop), ProbabilityTheory.integral_poissonMeasure]
    have hpow :
        ∀ m : ℕ,
          (Real.exp (-(α : ℝ)) * (α : ℝ) ^ m / (m.factorial : ℝ)) * ((m : ℝ) ^ n) =
          ∑ k ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n k : ℝ) *
              (Real.exp (-(α : ℝ)) * (α : ℝ) ^ m / (m.factorial : ℝ) *
                (m.descFactorial k : ℝ)) := by
      intro m
      have hm_expand :
          (m : ℝ) ^ n =
            ∑ k ∈ Finset.range (n + 1),
              (Nat.stirlingSecond n k : ℝ) * (m.descFactorial k : ℝ) := by
        have h1 := degFallingFactorial_eq_sum_degStirlingSecond (m : ℝ) (0 : ℝ) n
        simp only [degFallingFactorial_zero_lam, degStirlingSecond_zero_lam,
          descPochhammer_eval_eq_descFactorial] at h1
        exact h1
      rw [hm_expand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [smul_eq_mul, hpow]
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tsum_mul_left, (TauCeti.Probability.hasSum_descFactorial_poissonMeasure α k).tsum_eq]
    · intro k _
      exact ((TauCeti.Probability.hasSum_descFactorial_poissonMeasure α k).summable).mul_left _
  rw [hmom, map_div₀, map_one, map_natCast]
  ring

/-- Formal degenerate MGF series of a Poisson($\alpha$) random variable is
$\exp(\alpha(e_\lambda(X) - 1))$. -/
theorem degMgfSeries_poisson (α : ℝ≥0) (lam : ℝ) :
    degMgfSeries (id : ℝ → ℝ) ((ProbabilityTheory.poissonMeasure α).map (Nat.cast : ℕ → ℝ)) lam =
      (PowerSeries.exp ℝ).subst (PowerSeries.C (α : ℝ) * (degExpSeries 1 lam - 1)) := by
  have hsub1 :
      PowerSeries.HasSubst (PowerSeries.C (α : ℝ) * (PowerSeries.exp ℝ - 1)) :=
    PowerSeries.HasSubst.exp_sub_one.mul_right
  have hsub2 : PowerSeries.HasSubst (degLogSeries lam) := hasSubst_degLogSeries lam
  rw [degMgfSeries_eq_subst_degLogSeries (zero_mem_interior_integrableExpSet_poisson α),
    mgfSeries_poisson, PowerSeries.subst_comp_subst_apply hsub1 hsub2,
    PowerSeries.subst_mul hsub2, PowerSeries.subst_C, PowerSeries.subst_sub hsub2,
    ← PowerSeries.coe_substAlgHom hsub2, map_one, PowerSeries.coe_substAlgHom]
  have hexp1 :
      (PowerSeries.exp ℝ).subst (degLogSeries lam) = degExpSeries 1 lam := by
    simpa using subst_rescale_exp_degLogSeries (1 : ℝ) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩
  rw [hexp1]
  rfl

/-- A Bernoulli random variable with success probability $p \in [0, 1]$ has MGF integrable
everywhere. -/
theorem zero_mem_interior_integrableExpSet_bernoulli (p : unitInterval) :
    (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
        (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p)) := by
  have huniv :
      ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
          (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) =
        Set.univ := by
    ext t
    simp [ProbabilityTheory.integrableExpSet, ProbabilityTheory.integrable_bernoulliMeasure]
  rw [huniv, interior_univ]
  trivial

/-- Formal MGF series of a Bernoulli($p$) random variable is $1 + p(\exp(X) - 1)$. -/
theorem mgfSeries_bernoulli (p : unitInterval) :
    mgfSeries (id : ℝ → ℝ) (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) =
      1 + PowerSeries.C (p : ℝ) * (PowerSeries.exp ℝ - 1) := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    rw [coeff_mgfSeries, ProbabilityTheory.integral_bernoulliMeasure]
    simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_exp, div_eq_mul_inv]

/-- Formal degenerate MGF series of a Bernoulli($p$) random variable is
$1 + p(e_\lambda(X) - 1)$. -/
theorem degMgfSeries_bernoulli (p : unitInterval) (lam : ℝ) :
    degMgfSeries (id : ℝ → ℝ) (ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 p) lam =
      1 + PowerSeries.C (p : ℝ) * (degExpSeries 1 lam - 1) := by
  have hsub := hasSubst_degLogSeries lam
  rw [degMgfSeries_eq_subst_degLogSeries (zero_mem_interior_integrableExpSet_bernoulli p),
    mgfSeries_bernoulli, PowerSeries.subst_add hsub, PowerSeries.subst_mul hsub,
    PowerSeries.subst_C, PowerSeries.subst_sub hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
    PowerSeries.coe_substAlgHom]
  have hexp1 :
      (PowerSeries.exp ℝ).subst (degLogSeries lam) = degExpSeries 1 lam := by
    simpa using subst_rescale_exp_degLogSeries (1 : ℝ) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩
  rw [hexp1]
  rfl

/-- A binomial random variable with parameters $m \in \mathbb{N}$ and $p \in [0, 1]$ has MGF
integrable everywhere. -/
theorem zero_mem_interior_integrableExpSet_binomial (m : ℕ) (p : unitInterval) :
    (0 : ℝ) ∈ interior
      (ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
        ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ))) := by
  have huniv :
      ProbabilityTheory.integrableExpSet (id : ℝ → ℝ)
          ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)) =
        Set.univ := by
    ext t
    simp [ProbabilityTheory.integrableExpSet, ProbabilityTheory.integrable_map_cast_binomial]
  rw [huniv, interior_univ]
  trivial

/-- Formal MGF series of a Binomial($m, p$) random variable is $(1 + p(\exp(X) - 1))^m$. -/
theorem mgfSeries_binomial (m : ℕ) (p : unitInterval) :
    mgfSeries (id : ℝ → ℝ) ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)) =
      (1 + PowerSeries.C (p : ℝ) * (PowerSeries.exp ℝ - 1)) ^ m := by
  have hbin :
      (1 + PowerSeries.C (p : ℝ) * (PowerSeries.exp ℝ - 1)) ^ m =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) •
            PowerSeries.rescale (k : ℝ) (PowerSeries.exp ℝ) := by
    have hrew :
        (1 + PowerSeries.C (p : ℝ) * (PowerSeries.exp ℝ - 1)) =
          PowerSeries.C (p : ℝ) * PowerSeries.exp ℝ + PowerSeries.C (1 - (p : ℝ)) := by
      rw [map_sub, map_one]
      ring
    rw [hrew, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp,
      PowerSeries.smul_eq_C_mul, map_mul, map_mul, map_natCast]
    ring
  rw [hbin]
  ext n
  rw [coeff_mgfSeries, ProbabilityTheory.integral_map_cast_binomial, ← Nat.range_succ_eq_Iic,
    map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [id_eq, smul_eq_mul, PowerSeries.coeff_smul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp [div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Formal degenerate MGF series of a Binomial($m, p$) random variable is
$(1 + p(e_\lambda(X) - 1))^m$. -/
theorem degMgfSeries_binomial (m : ℕ) (p : unitInterval) (lam : ℝ) :
    degMgfSeries (id : ℝ → ℝ) ((ProbabilityTheory.binomial m p).map (Nat.cast : ℕ → ℝ)) lam =
      (1 + PowerSeries.C (p : ℝ) * (degExpSeries 1 lam - 1)) ^ m := by
  have hsub := hasSubst_degLogSeries lam
  rw [degMgfSeries_eq_subst_degLogSeries (zero_mem_interior_integrableExpSet_binomial m p),
    mgfSeries_binomial, PowerSeries.subst_pow hsub, PowerSeries.subst_add hsub,
    PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_sub hsub,
    ← PowerSeries.coe_substAlgHom hsub, map_one, PowerSeries.coe_substAlgHom]
  have hexp1 :
      (PowerSeries.exp ℝ).subst (degLogSeries lam) = degExpSeries 1 lam := by
    simpa using subst_rescale_exp_degLogSeries (1 : ℝ) lam fun a hlam ↦ ⟨lam⁻¹ * a, by field_simp⟩
  rw [hexp1]
  rfl

end Distributions

end Papers.arxiv_2410_04464
