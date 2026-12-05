module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Variance

/-!
# Causal Long-Memory Linear Processes and Renewal-Sampled Conditional Moments

This module formalizes the causal $L^2$ linear process model, Surgailis's autocovariance
asymptotics, and the renewal-sampled conditional expectation, conditional variance, and Fejér
variance identities from Section 3 of Ould-Haye and Philippe, *Asymptotics for irregularly
observed long memory processes* (`arXiv:2409.09498`):

1. General causal $L^2$ linear processes $X_t = \sum_{i=0}^\infty a_i \varepsilon_{t-i}$ driven
   by two-sided i.i.d. centered square-integrable innovations $(\varepsilon_j)_{j \in \mathbb{Z}}$,
   with almost-sure and $L^2$ convergence and exact autocovariance $\sigma_X(h)$.
2. Regularly varying long-memory filter coefficients $a_i \sim C_d i^{d-1}$ ($0 < d < 1/2$,
   $C_d > 0$) and Surgailis's autocovariance asymptotics
   $\sigma_X(h) \sim \sigma_\varepsilon^2 C_d^2 B(d, 1 - 2d)\, h^{2d - 1}$ proved directly under
   standard Lean axioms via dominated convergence against Euler's second beta integral.
3. Positive integer renewal subsampling $Y_k = X_{T_k}$ independent of $(\varepsilon_j)$,
   representation of $\sum_{k=1}^n Y_k$ via weights $d_{n,j} = \sum_{k=1}^n a_{T_k - j}$, and
   exact conditional variance $\mathrm{Var}(\sum_{k=1}^n Y_k \mid T) = \sigma_\varepsilon^2 d_n^2$.

## Main declarations

* `Papers.«arxiv-2409.09498».linearPartialSum`, `Papers.«arxiv-2409.09498».linearProcess`,
  `Papers.«arxiv-2409.09498».linearAutocov`, `Papers.«arxiv-2409.09498».IsLongMemoryFilter`,
  `Papers.«arxiv-2409.09498».surgailisCoeff`,
  `Papers.«arxiv-2409.09498».tendsto_linearAutocov_div_rpow`,
  `Papers.«arxiv-2409.09498».exists_bound_abs_linearAutocov`,
  `Papers.«arxiv-2409.09498».eventually_linearAutocov_pos`
* `Papers.«arxiv-2409.09498».linearRenewalTime`, `Papers.«arxiv-2409.09498».renewalSigma`,
  `Papers.«arxiv-2409.09498».sampledLinearProcess`,
  `Papers.«arxiv-2409.09498».sampledLinearSum`, `Papers.«arxiv-2409.09498».sampledLinearWeight`,
  `Papers.«arxiv-2409.09498».sampledLinearWeightSqSum`,
  `Papers.«arxiv-2409.09498».sampledLinearAutocov`,
  `Papers.«arxiv-2409.09498».sampledLinearNormalizedSum`
* `Papers.«arxiv-2409.09498».condExp_sampledLinearSum_ae_eq_zero`,
  `Papers.«arxiv-2409.09498».condVariance_sampledLinearSum_ae_eq_sum_autocov`,
  `Papers.«arxiv-2409.09498».condVariance_sampledLinearSum_ae_eq_mul_weightSqSum`,
  `Papers.«arxiv-2409.09498».variance_sampledLinearSum_eq_sum_sampledLinearAutocov`,
  `Papers.«arxiv-2409.09498».sum_sum_eq_fejer`

## Source correspondence

Corresponds to `subsampling.tex` (up to `\end{document}`):

* Equation `\label{lin11}`: `linearPartialSum`, `linearProcess`,
  `ae_tendsto_linearPartialSum`, `tendsto_eLpNorm_linearPartialSum`,
  `memLp_two_linearProcess`, `integral_linearProcess_eq_zero`, `covariance_linearProcess_eq`.
* Equations `\label{eq:a}`, `\label{new C}`: `IsLongMemoryFilter`, `surgailisCoeff`,
  `tendsto_linearAutocov_div_rpow`, `exists_bound_abs_linearAutocov`,
  `eventually_linearAutocov_pos`.
* Equations `\label{sampled1}`, `\label{dn}`: `linearRenewalTime`, `renewalSigma`,
  `sampledLinearProcess`, `sampledLinearSum`, `sampledLinearWeight`, `sampledLinearWeightSqSum`,
  `condVariance_sampledLinearSum_ae_eq_sum_autocov`,
  `condVariance_sampledLinearSum_ae_eq_mul_weightSqSum`,
  `variance_sampledLinearSum_eq_sum_sampledLinearAutocov`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Function NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2409_09498

section CausalLinearProcess

/-- Finite causal linear partial sum $\sum_{i = 0}^{N - 1} a_i \varepsilon_{t - i}(\omega)$. -/
def linearPartialSum {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, a i * ε (t - (i : ℤ)) ω
/-- Definitional equality for `linearPartialSum`. -/
lemma linearPartialSum_def {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (N : ℕ) :
    linearPartialSum a ε t N = fun ω ↦ ∑ i ∈ Finset.range N, a i * ε (t - (i : ℤ)) ω := rfl
/-- Evaluation lemma for `linearPartialSum`. -/
@[simp, grind =]
lemma linearPartialSum_apply {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (N : ℕ) (ω : Ω) :
    linearPartialSum a ε t N ω = ∑ i ∈ Finset.range N, a i * ε (t - (i : ℤ)) ω := rfl
/-- Causal $L^2$ linear process $X_t(\omega) = \lim_{N \to \infty}
\sum_{i = 0}^{N - 1} a_i \varepsilon_{t - i}(\omega)$. -/
noncomputable def linearProcess {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  limUnder atTop fun N ↦ linearPartialSum a ε t N ω
/-- Definitional equality for `linearProcess`. -/
lemma linearProcess_def {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) :
    linearProcess a ε t = fun ω ↦ limUnder atTop fun N ↦ linearPartialSum a ε t N ω := rfl
/-- Evaluation lemma for `linearProcess`. -/
@[simp, grind =]
lemma linearProcess_apply {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    linearProcess a ε t ω = limUnder atTop fun N ↦ linearPartialSum a ε t N ω := rfl
/-- Theoretical lag-$h$ autocovariance $\sigma_X(h) = \sigma_\varepsilon^2
\sum_{i = 0}^\infty a_i a_{i + |h|}$ of a causal linear process with innovation variance
$\sigma_\varepsilon^2$. -/
noncomputable def linearAutocov (a : ℕ → ℝ) (σSq : ℝ) (h : ℤ) : ℝ :=
  σSq * ∑' i : ℕ, a i * a (i + h.natAbs)
/-- Definitional equality for `linearAutocov`. -/
lemma linearAutocov_def (a : ℕ → ℝ) (σSq : ℝ) :
    linearAutocov a σSq = fun h : ℤ ↦ σSq * ∑' i : ℕ, a i * a (i + h.natAbs) := rfl
/-- Evaluation lemma for `linearAutocov`. -/
@[simp, grind =]
lemma linearAutocov_apply (a : ℕ → ℝ) (σSq : ℝ) (h : ℤ) :
    linearAutocov a σSq h = σSq * ∑' i : ℕ, a i * a (i + h.natAbs) := rfl
/-- Symmetry of `linearAutocov`: $\sigma_X(-h) = \sigma_X(h)$. -/
@[grind =]
lemma linearAutocov_neg (a : ℕ → ℝ) (σSq : ℝ) (h : ℤ) :
    linearAutocov a σSq (-h) = linearAutocov a σSq h := by
  simp only [linearAutocov_apply, Int.natAbs_neg]
/-- Lag-zero autocovariance equals $\sigma_\varepsilon^2 \sum_{i=0}^\infty a_i^2$. -/
lemma linearAutocov_zero (a : ℕ → ℝ) (σSq : ℝ) :
    linearAutocov a σSq 0 = σSq * ∑' i : ℕ, (a i) ^ 2 := by simp [linearAutocov_apply, sq]
lemma summable_mul_shift {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) (d : ℕ) :
    Summable (fun i : ℕ ↦ a i * a (i + d)) :=
  Summable.of_norm_bounded (g := fun i : ℕ ↦ (a i) ^ 2 + (a (i + d)) ^ 2)
    (ha.add ((summable_nat_add_iff d).mpr ha)) fun i ↦ by
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|a i| - |a (i + d)|), sq_abs (a i), sq_abs (a (i + d)),
      abs_mul (a i) (a (i + d))]

/-- Cauchy–Schwarz bound $|\sigma_X(h)| \le \sigma_X(0)$ for all $h \in \mathbb{Z}$. -/
lemma abs_linearAutocov_le {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {σSq : ℝ} (hσ : 0 ≤ σSq) (h : ℤ) :
    |linearAutocov a σSq h| ≤ linearAutocov a σSq 0 := by
  rw [linearAutocov_apply, linearAutocov_zero, abs_mul, abs_of_nonneg hσ]
  refine mul_le_mul_of_nonneg_left ?_ hσ
  have hs1 : Summable (fun i : ℕ ↦ |a i * a (i + h.natAbs)|) :=
    (summable_mul_shift ha h.natAbs).abs
  have hs2 : Summable (fun i : ℕ ↦ ((a i) ^ 2 + (a (i + h.natAbs)) ^ 2) / 2) :=
    (ha.add ((summable_nat_add_iff h.natAbs).mpr ha)).div_const 2
  have hle : ∑' i : ℕ, |a i * a (i + h.natAbs)| ≤
      ∑' i : ℕ, ((a i) ^ 2 + (a (i + h.natAbs)) ^ 2) / 2 :=
    hs1.tsum_le_tsum (fun i ↦ by
      rw [abs_mul]
      nlinarith [sq_nonneg (|a i| - |a (i + h.natAbs)|), sq_abs (a i),
        sq_abs (a (i + h.natAbs))]) hs2
  have hsplit : ∑' i : ℕ, ((a i) ^ 2 + (a (i + h.natAbs)) ^ 2) / 2 ≤ ∑' i : ℕ, (a i) ^ 2 := by
    rw [tsum_div_const, ha.tsum_add ((summable_nat_add_iff h.natAbs).mpr ha)]
    have htail : ∑' i : ℕ, (a (i + h.natAbs)) ^ 2 ≤ ∑' i : ℕ, (a i) ^ 2 := by
      rw [← ha.sum_add_tsum_nat_add h.natAbs]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hnorm : |∑' i : ℕ, a i * a (i + h.natAbs)| ≤ ∑' i : ℕ, |a i * a (i + h.natAbs)| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun i : ℕ ↦ a i * a (i + h.natAbs))
        (by simpa only [Real.norm_eq_abs] using hs1))
  exact hnorm.trans (hle.trans hsplit)

section ProcessConvergence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma memLp_two_eval_innov {ε : ℤ → Ω → ℝ}
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P) (j : ℤ) :
    MemLp (ε j) 2 P := (hε_ident j).memLp_iff.mpr hε_mem

omit [IsProbabilityMeasure P] in
private lemma integral_eval_innov {ε : ℤ → Ω → ℝ}
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (j : ℤ) :
    ∫ ω, ε j ω ∂P = 0 := (hε_ident j).integral_eq.trans hε_mean

omit [IsProbabilityMeasure P] in
private lemma integral_sq_eval_innov {ε : ℤ → Ω → ℝ}
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (j : ℤ) :
    ∫ ω, (ε j ω) ^ 2 ∂P = Var[ε 0; P] := by
  have hid : IdentDistrib (fun ω ↦ (ε j ω) ^ 2) (fun ω ↦ (ε 0 ω) ^ 2) P P :=
    (hε_ident j).comp (u := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [hid.integral_eq, variance_eq_integral hε_mem.aemeasurable, hε_mean]
  simp

omit [IsProbabilityMeasure P] in
private lemma integral_mul_eval_innov {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {j k : ℤ} (hjk : j ≠ k) :
    ∫ ω, ε j ω * ε k ω ∂P = 0 := by
  rw [(hε_indep.indepFun hjk).integral_fun_mul_eq_mul_integral
    (memLp_two_eval_innov hε_ident hε_mem j).aestronglyMeasurable
    (memLp_two_eval_innov hε_ident hε_mem k).aestronglyMeasurable,
    integral_eval_innov hε_ident hε_mean j, zero_mul]

omit [IsProbabilityMeasure P] in
private lemma memLp_two_linearPartialSum (a : ℕ → ℝ) {ε : ℤ → Ω → ℝ}
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (t : ℤ) (N : ℕ) : MemLp (linearPartialSum a ε t N) 2 P := by
  rw [show linearPartialSum a ε t N = ∑ i ∈ Finset.range N, fun ω ↦ a i * ε (t - (i : ℤ)) ω by
    ext ω; simp]
  exact memLp_finsetSum' (Finset.range N) fun i _ ↦
    (memLp_two_eval_innov hε_ident hε_mem (t - (i : ℤ))).const_mul (a i)

private lemma integral_linearPartialSum (a : ℕ → ℝ) {ε : ℤ → Ω → ℝ}
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) (N : ℕ) :
    ∫ ω, linearPartialSum a ε t N ω ∂P = 0 := by
  simp only [linearPartialSum_apply]
  rw [integral_finsetSum (Finset.range N) fun i _ ↦
    ((memLp_two_eval_innov hε_ident hε_mem (t - (i : ℤ))).const_mul (a i)).integrable one_le_two]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [integral_const_mul, integral_eval_innov hε_ident hε_mean, mul_zero]

omit [IsProbabilityMeasure P] in
private lemma integral_finset_weighted_prod {ι : Type*} (s₁ s₂ : Finset ι) (f₁ f₂ : ι → ℤ)
    (w₁ w₂ : ι → ℝ) {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) :
    ∫ ω, (∑ j ∈ s₁, w₁ j * ε (f₁ j) ω) * (∑ k ∈ s₂, w₂ k * ε (f₂ k) ω) ∂P =
      Var[ε 0; P] * ∑ j ∈ s₁, ∑ k ∈ s₂, if f₁ j = f₂ k then w₁ j * w₂ k else 0 := by
  have hint : ∀ j ∈ s₁, ∀ k ∈ s₂,
      Integrable (fun ω ↦ (w₁ j * ε (f₁ j) ω) * (w₂ k * ε (f₂ k) ω)) P := fun _ _ _ _ ↦
    ((memLp_two_eval_innov hε_ident hε_mem _).const_mul _).integrable_mul
      ((memLp_two_eval_innov hε_ident hε_mem _).const_mul _)
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun j hj ↦ integrable_finsetSum _ fun k hk ↦ hint j hj k hk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hint j hj k hk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (fun ω ↦ (w₁ j * ε (f₁ j) ω) * (w₂ k * ε (f₂ k) ω)) =
      fun ω ↦ (w₁ j * w₂ k) * (ε (f₁ j) ω * ε (f₂ k) ω) by ext ω; ring, integral_const_mul]
  split_ifs with heq
  · rw [heq, show (fun ω ↦ ε (f₂ k) ω * ε (f₂ k) ω) = fun ω ↦ (ε (f₂ k) ω) ^ 2 by ext ω; ring,
      integral_sq_eval_innov hε_ident hε_mem hε_mean]; ring
  · rw [integral_mul_eval_innov hε_indep hε_ident hε_mem hε_mean heq, mul_zero, mul_zero]

omit [IsProbabilityMeasure P] in
private lemma integral_sq_eq_eLpNorm_toReal_sq {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, (f ω) ^ 2 ∂P = (eLpNorm f 2 P).toReal ^ 2 := by
  have h1 := Lp.integral_norm_sq_eq_norm_sq (hf.toLp f)
  rw [Lp.norm_toLp] at h1
  refine (integral_congr_ae ?_).trans h1
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp [hω]

omit [IsProbabilityMeasure P] in
private lemma l2_inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ ω, f ω * g ω ∂P := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]

omit [IsProbabilityMeasure P] in
private lemma tendsto_toLp_of_eLpNorm {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N, MemLp (f N) 2 P) (hg : MemLp g 2 P)
    (h : Tendsto (fun N ↦ eLpNorm (f N - g) 2 P) atTop (𝓝 0)) :
    Tendsto (fun N ↦ (hf N).toLp (f N)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [Lp.edist_toLp_toLp] using h

/-- Almost-sure convergence of `linearPartialSum a ε t N` to `linearProcess a ε t` via the
Khinchin–Kolmogorov one-series theorem. -/
theorem ae_tendsto_linearPartialSum {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ linearPartialSum a ε t N ω) atTop (𝓝 (linearProcess a ε t ω)) := by
  let v₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  have he_norm : ∀ x : ℝ, ‖e x‖ = |x| := fun x ↦ by
    have hv : ‖v₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [v₀]
    simp [e, norm_smul, hv]
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun i ω ↦ e (a i * ε (t - (i : ℤ)) ω)
  have hX_indep : iIndepFun X P := by
    have hinj : Function.Injective (fun i : ℕ ↦ t - (i : ℤ)) := fun _ _ h ↦
      Int.ofNat.inj (sub_right_injective h)
    exact (hε_indep.precomp hinj).comp (fun i x ↦ e (a i * x))
      fun _ ↦ e.continuous.measurable.comp (measurable_const.mul measurable_id)
  have hX_mem : ∀ i, MemLp (X i) 2 P := fun i ↦
    e.comp_memLp' ((memLp_two_eval_innov hε_ident hε_mem (t - (i : ℤ))).const_mul (a i))
  have hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    have hint := ((memLp_two_eval_innov hε_ident hε_mem (t - (i : ℤ))).const_mul (a i)).integrable
      one_le_two
    rw [show X i = fun ω ↦ e (a i * ε (t - (i : ℤ)) ω) from rfl, e.integral_comp_comm hint,
      integral_const_mul, integral_eval_innov hε_ident hε_mean, mul_zero, map_zero]
  have hX_sum : Summable (fun i : ℕ ↦ ∫ ω, ‖X i ω‖ ^ 2 ∂P) := by
    have h_eq : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = (a i) ^ 2 * Var[ε 0; P] := fun i ↦ by
      simp_rw [X, he_norm, sq_abs, mul_pow, integral_const_mul,
        integral_sq_eval_innov hε_ident hε_mem hε_mean]
    simp_rw [h_eq]; exact ha.mul_right Var[ε 0; P]
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hX_indep hX_mem hX_mean hX_sum]
    with ω ⟨S, hS⟩
  have hS0 : Tendsto (fun N ↦ linearPartialSum a ε t N ω) atTop (𝓝 (S 0)) :=
    (((EuclideanSpace.proj (0 : Fin 1)).continuous.tendsto S).comp hS).congr fun N ↦ by
      simp [X, e, v₀]
  rw [linearProcess_apply, hS0.limUnder_eq]; exact hS0

/-- `AEMeasurable` regularity of `linearProcess a ε t` from `a.e.` convergence of partial sums. -/
theorem aemeasurable_linearProcess {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) :
    AEMeasurable (linearProcess a ε t) P :=
  aemeasurable_of_tendsto_metrizable_ae'
    (fun N ↦ (memLp_two_linearPartialSum a hε_ident hε_mem t N).aemeasurable)
    (ae_tendsto_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean t)

/-- Exact measurability of `linearProcess a ε t` when every innovation coordinate is measurable. -/
theorem measurable_linearProcess_of_measurable (a : ℕ → ℝ) {ε : ℤ → Ω → ℝ}
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (t : ℤ) :
    Measurable (linearProcess a ε t) :=
  (StronglyMeasurable.limUnder fun N ↦
    (Finset.measurable_sum (Finset.range N) fun _ _ ↦
      measurable_const.mul (hε_meas _)).stronglyMeasurable).measurable

/-- **$L^2$ convergence of `linearPartialSum`.** -/
theorem tendsto_eLpNorm_linearPartialSum {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) :
    Tendsto (fun N ↦ eLpNorm (linearPartialSum a ε t N - linearProcess a ε t) 2 P) atTop (𝓝 0) := by
  let v := Var[ε 0; P]
  have hv_nn : 0 ≤ v := variance_nonneg _ _
  have hcauchy : CauchySeq (fun N ↦ (memLp_two_linearPartialSum a hε_ident hε_mem t N).toLp
      (linearPartialSum a ε t N)) := by
    rw [Metric.cauchySeq_iff]
    intro ε₀ hε₀
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp
      ((ha.hasSum.tendsto_sum_nat).const_mul v).cauchySeq (ε₀ ^ 2) (sq_pos_of_pos hε₀)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_edist, Lp.edist_toLp_toLp]
    have hnorm_sq : (eLpNorm (linearPartialSum a ε t m - linearPartialSum a ε t n) 2 P).toReal ^ 2 =
        v * ∑ j ∈ Finset.Ico m n, (a j) ^ 2 := by
      rw [show linearPartialSum a ε t m - linearPartialSum a ε t n =
          -(linearPartialSum a ε t n - linearPartialSum a ε t m) by ext ω; simp,
        eLpNorm_neg, ← integral_sq_eq_eLpNorm_toReal_sq
          ((memLp_two_linearPartialSum a hε_ident hε_mem t n).sub
            (memLp_two_linearPartialSum a hε_ident hε_mem t m))]
      have hdiff : ∀ ω, (linearPartialSum a ε t n - linearPartialSum a ε t m) ω ^ 2 =
          (∑ j ∈ Finset.Ico m n, a j * ε (t - (j : ℤ)) ω) *
            (∑ j ∈ Finset.Ico m n, a j * ε (t - (j : ℤ)) ω) := fun ω ↦ by
        simp only [Pi.sub_apply, linearPartialSum_apply, ← Finset.sum_range_add_sum_Ico _ hmn]
        ring
      simp_rw [hdiff]
      rw [integral_finset_weighted_prod _ _ _ _ _ _ hε_indep hε_ident hε_mem hε_mean]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro k _ hjk; simp [show t - (j : ℤ) ≠ t - (k : ℤ) by omega]
      · intro h; exact (h hj).elim
    have hdist := hN₀ n hn m hm
    rw [Real.dist_eq, ← mul_sub, ← Finset.sum_range_add_sum_Ico _ hmn, add_sub_cancel_left,
      abs_of_nonneg (mul_nonneg hv_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hdist
    nlinarith [ENNReal.toReal_nonneg
      (a := eLpNorm (linearPartialSum a ε t m - linearPartialSum a ε t n) 2 P)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hL_eLp : Tendsto (fun N ↦ eLpNorm (linearPartialSum a ε t N - (L : Ω → ℝ)) 2 P)
      atTop (𝓝 0) := by
    rw [tendsto_iff_edist_tendsto_0] at hL
    exact hL.congr fun N ↦ (Lp.edist_def _ _).trans <| eLpNorm_congr_ae
      (((memLp_two_linearPartialSum a hε_ident hε_mem t N).coeFn_toLp).sub EventuallyEq.rfl)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hL_eLp).exists_seq_tendsto_ae
  have hL_eq : (L : Ω → ℝ) =ᵐ[P] linearProcess a ε t := by
    filter_upwards [hφ_ae,
      ae_tendsto_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean t] with ω h1 h2
    exact tendsto_nhds_unique h1 (h2.comp hφ_mono.tendsto_atTop)
  exact hL_eLp.congr fun N ↦ eLpNorm_congr_ae (EventuallyEq.rfl.sub hL_eq)

/-- Every square-summable causal linear process lies in $L^2(P)$. -/
theorem memLp_two_linearProcess {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) :
    MemLp (linearProcess a ε t) 2 P := by
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_eLpNorm_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean t) 1 zero_lt_one
  rw [show linearProcess a ε t =
      linearPartialSum a ε t N - (linearPartialSum a ε t N - linearProcess a ε t) by ext ω; simp]
  exact (memLp_two_linearPartialSum a hε_ident hε_mem t N).sub
    (lt_of_le_of_lt (hN N le_rfl) ENNReal.one_lt_top)

/-- Zero mean of the stationary causal $L^2$ linear process. -/
theorem integral_linearProcess_eq_zero {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℤ) :
    ∫ ω, linearProcess a ε t ω ∂P = 0 := by
  have hnorm_lim : Tendsto (fun N ↦
      (eLpNorm (linearPartialSum a ε t N - linearProcess a ε t) 2 P).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (tendsto_eLpNorm_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean t)
  have hle : ∀ N, |∫ ω, linearProcess a ε t ω ∂P| ≤
      (eLpNorm (linearPartialSum a ε t N - linearProcess a ε t) 2 P).toReal := fun N ↦ by
    have hsub := (memLp_two_linearPartialSum a hε_ident hε_mem t N).sub
      (memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean t)
    rw [← abs_neg, ← zero_sub (∫ ω, linearProcess a ε t ω ∂P),
      ← integral_linearPartialSum a hε_ident hε_mem hε_mean t N,
      ← integral_sub ((memLp_two_linearPartialSum a hε_ident hε_mem t N).integrable one_le_two)
        ((memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean t).integrable one_le_two),
      ← Real.norm_eq_abs]
    calc ‖∫ ω, (linearPartialSum a ε t N - linearProcess a ε t) ω ∂P‖
        ≤ ∫ ω, ‖(linearPartialSum a ε t N - linearProcess a ε t) ω‖ ∂P :=
          norm_integral_le_integral_norm _
      _ = (eLpNorm (linearPartialSum a ε t N - linearProcess a ε t) 1 P).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hsub.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hsub.aestronglyMeasurable]
      _ ≤ (eLpNorm (linearPartialSum a ε t N - linearProcess a ε t) 2 P).toReal :=
          ENNReal.toReal_mono (hsub.eLpNorm_lt_top).ne
            (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
  exact abs_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hnorm_lim hle) (abs_nonneg _))

private lemma covariance_linearProcess_eq_of_le {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_mem : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0) {s t : ℤ} (hst : s ≤ t) :
    cov[linearProcess a ε s, linearProcess a ε t; P] =
      Var[ε 0; P] * ∑' j : ℕ, a j * a (j + (t - s).toNat) := by
  let d : ℕ := (t - s).toNat
  have hLp_s := tendsto_toLp_of_eLpNorm (memLp_two_linearPartialSum a hε_ident hε_mem s)
    (memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean s)
    (tendsto_eLpNorm_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean s)
  have hLp_t := tendsto_toLp_of_eLpNorm
    (fun N ↦ memLp_two_linearPartialSum a hε_ident hε_mem t (N + d))
    (memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean t)
    ((tendsto_eLpNorm_linearPartialSum ha hε_indep hε_ident hε_mem hε_mean t).comp
      (tendsto_add_atTop_nat d))
  have hinner_lim := Filter.Tendsto.inner (𝕜 := ℝ) hLp_s hLp_t
  simp_rw [l2_inner_toLp] at hinner_lim
  have hsum_eq : ∀ N, ∫ ω, linearPartialSum a ε s N ω * linearPartialSum a ε t (N + d) ω ∂P =
      Var[ε 0; P] * ∑ j ∈ Finset.range N, a j * a (j + d) := fun N ↦ by
    rw [show (fun ω ↦ linearPartialSum a ε s N ω * linearPartialSum a ε t (N + d) ω) =
        fun ω ↦ (∑ j ∈ Finset.range N, a j * ε (s - (j : ℤ)) ω) *
          (∑ k ∈ Finset.range (N + d), a k * ε (t - (k : ℤ)) ω) from rfl,
      integral_finset_weighted_prod _ _ _ _ _ _ hε_indep hε_ident hε_mem hε_mean]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    rw [Finset.sum_eq_single (j + d)]
    · simp [show s - (j : ℤ) = t - ((j + d : ℕ) : ℤ) by omega]
    · intro k _ hkd; simp [show s - (j : ℤ) ≠ t - (k : ℤ) by omega]
    · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
  have hcov_eq : cov[linearProcess a ε s, linearProcess a ε t; P] =
      ∫ ω, linearProcess a ε s ω * linearProcess a ε t ω ∂P := by
    rw [covariance_eq_sub
        (memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean s)
        (memLp_two_linearProcess ha hε_indep hε_ident hε_mem hε_mean t),
      integral_linearProcess_eq_zero ha hε_indep hε_ident hε_mem hε_mean s, zero_mul, sub_zero]; rfl
  rw [hcov_eq]
  exact tendsto_nhds_unique (by simpa only [hsum_eq] using hinner_lim)
    ((summable_mul_shift ha d).hasSum.tendsto_sum_nat.const_mul Var[ε 0; P])

/-- Exact covariance formula for the causal $L^2$ linear process:
$\mathrm{Cov}(X_s, X_t) = \sigma_\varepsilon^2 \sum_{i = 0}^\infty a_i a_{i + |t - s|}$. -/
theorem covariance_linearProcess_eq {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (s t : ℤ) :
    cov[linearProcess a ε s, linearProcess a ε t; P] =
      linearAutocov a Var[ε 0; P] (t - s) := by
  rcases le_total s t with hst | hts
  · have hnat : (t - s).natAbs = (t - s).toNat := by omega
    rw [linearAutocov_apply, hnat]
    exact covariance_linearProcess_eq_of_le ha hε_indep hε_ident hε_mem hε_mean hst
  · rw [covariance_comm, linearAutocov_apply]
    have hnat : (t - s).natAbs = (s - t).toNat := by omega
    rw [hnat]
    exact covariance_linearProcess_eq_of_le ha hε_indep hε_ident hε_mem hε_mean hts

end ProcessConvergence

end CausalLinearProcess

section LongMemoryAsymptotics

/-- Long-memory causal filter hypothesis: $0 < d < 1 / 2$, $C_d > 0$, and
$a_i \sim C_d i^{d - 1}$ as $i \to \infty$. -/
def IsLongMemoryFilter (a : ℕ → ℝ) (d C_d : ℝ) : Prop :=
  0 < d ∧ d < 1 / 2 ∧ 0 < C_d ∧
    Tendsto (fun i : ℕ ↦ a i / (C_d * (i : ℝ) ^ (d - 1))) atTop (𝓝 1)

/-- Definitional equality for `IsLongMemoryFilter`. -/
lemma isLongMemoryFilter_def (a : ℕ → ℝ) (d C_d : ℝ) :
    IsLongMemoryFilter a d C_d ↔
      0 < d ∧ d < 1 / 2 ∧ 0 < C_d ∧
        Tendsto (fun i : ℕ ↦ a i / (C_d * (i : ℝ) ^ (d - 1))) atTop (𝓝 1) := Iff.rfl

/-- Surgailis autocovariance asymptotic constant
$\tilde{C}_d := \sigma_\varepsilon^2 C_d^2 B(d, 1 - 2d)$. -/
noncomputable def surgailisCoeff (σSq d C_d : ℝ) : ℝ :=
  σSq * C_d ^ 2 * ProbabilityTheory.beta d (1 - 2 * d)

/-- Definitional equality for `surgailisCoeff`. -/
lemma surgailisCoeff_def (σSq d C_d : ℝ) :
    surgailisCoeff σSq d C_d = σSq * C_d ^ 2 * ProbabilityTheory.beta d (1 - 2 * d) := rfl

/-- Positivity of `surgailisCoeff` for $0 < \sigma_\varepsilon^2$, $0 < d < 1/2$, and $C_d > 0$. -/
lemma surgailisCoeff_pos {σSq d C_d : ℝ} (hσ : 0 < σSq) (hd0 : 0 < d) (hd1 : d < 1 / 2)
    (hC : 0 < C_d) :
    0 < surgailisCoeff σSq d C_d :=
  mul_pos (mul_pos hσ (sq_pos_of_pos hC)) (ProbabilityTheory.beta_pos hd0 (by linarith))

private lemma tendsto_div_add_one_rpow (p : ℝ) :
    Tendsto (fun i : ℕ ↦ ((i : ℝ) / ((i : ℝ) + 1)) ^ p) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp [one_div]
  have hbase : Tendsto (fun i : ℕ ↦ (i : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 1) := by
    have hs : Tendsto (fun i : ℕ ↦ 1 - ((i : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    refine hs.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with i hi
    have hip : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    field_simp [hip.ne']; ring
  simpa only [Function.comp_def, Real.one_rpow] using
    (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hbase

private lemma tendsto_shift_add_one_rpow {f : ℕ → ℝ} {L p : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f k / (k : ℝ) ^ p) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ f k / ((k : ℝ) + 1) ^ p) atTop (𝓝 L) := by
  have hmul : Tendsto (fun k : ℕ ↦ (f k / (k : ℝ) ^ p) * ((k : ℝ) / ((k : ℝ) + 1)) ^ p)
      atTop (𝓝 L) := by
    simpa only [mul_one] using hf.mul (tendsto_div_add_one_rpow p)
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.div_rpow hk0.le hk1.le]
  field_simp [(Real.rpow_pos_of_pos hk0 _).ne', (Real.rpow_pos_of_pos hk1 _).ne']

private lemma exists_bound_mul_add_one_rpow {f : ℕ → ℝ} {L p : ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f k / ((k : ℝ) + 1) ^ p) atTop (𝓝 L)) :
    ∃ M > 0, ∀ k : ℕ, |f k| ≤ M * ((k : ℝ) + 1) ^ p := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually (Metric.ball_mem_nhds L zero_lt_one))
  let fK : ℕ → ℝ := fun k ↦ |f k| / ((k : ℝ) + 1) ^ p
  let K₀ : ℝ := (Finset.range (max N 1)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fK
  refine ⟨max (|L| + 1) (max K₀ 1), by positivity, fun k ↦ ?_⟩
  have hrp : 0 < ((k : ℝ) + 1) ^ p := Real.rpow_pos_of_pos (by positivity) p
  by_cases hk : k < max N 1
  · have hle : fK k ≤ K₀ := Finset.le_sup' fK (Finset.mem_range.mpr hk)
    dsimp only [fK] at hle; rw [div_le_iff₀ hrp] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right
      ((le_max_left K₀ 1).trans (le_max_right (|L| + 1) _)) hrp.le)
  · have hball := Real.dist_eq (f k / ((k : ℝ) + 1) ^ p) L ▸
      hN k ((le_max_left N 1).trans (Nat.le_of_not_lt hk))
    have hlt : |f k / ((k : ℝ) + 1) ^ p| ≤ |L| + 1 := by
      linarith [abs_sub_abs_le_abs_sub (f k / ((k : ℝ) + 1) ^ p) L]
    rw [abs_div, abs_of_pos hrp, div_le_iff₀ hrp] at hlt
    exact hlt.trans (mul_le_mul_of_nonneg_right (le_max_left (|L| + 1) _) hrp.le)

lemma IsLongMemoryFilter.exists_bound {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) :
    ∃ M > 0, ∀ i : ℕ, |a i| ≤ M * ((i : ℝ) + 1) ^ (d - 1) := by
  have h1 : Tendsto (fun i : ℕ ↦ (a i / C_d) / ((i : ℝ) + 1) ^ (d - 1)) atTop (𝓝 1) :=
    tendsto_shift_add_one_rpow (ha.2.2.2.congr fun i ↦ by rw [div_div, mul_comm C_d])
  obtain ⟨M, hM, hbd⟩ := exists_bound_mul_add_one_rpow h1
  refine ⟨C_d * M, mul_pos ha.2.2.1 hM, fun i ↦ ?_⟩
  calc |a i| = |C_d| * |a i / C_d| := by rw [← abs_mul, mul_div_cancel₀ _ ha.2.2.1.ne']
    _ ≤ C_d * (M * ((i : ℝ) + 1) ^ (d - 1)) := by
      rw [abs_of_pos ha.2.2.1]; exact mul_le_mul_of_nonneg_left (hbd i) ha.2.2.1.le
    _ = (C_d * M) * ((i : ℝ) + 1) ^ (d - 1) := by ring

lemma IsLongMemoryFilter.eventually_pos {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) :
    ∃ I₀ : ℕ, 1 ≤ I₀ ∧ ∀ i : ℕ, I₀ ≤ i → 0 < a i := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha.2.2.2.eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨max N 1, le_max_right _ _, fun i hi ↦ ?_⟩
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans hi)
  have hden : 0 < C_d * (i : ℝ) ^ (d - 1) := mul_pos ha.2.2.1 (Real.rpow_pos_of_pos hi0 _)
  have hmul := mul_lt_mul_of_pos_right (hN i ((le_max_left N 1).trans hi)) hden
  rw [div_mul_cancel₀ _ hden.ne'] at hmul
  linarith [mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hden]

lemma IsLongMemoryFilter.summable_sq {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) :
    Summable (fun i : ℕ ↦ (a i) ^ 2) := by
  obtain ⟨M, _, hbd⟩ := ha.exists_bound
  have hsum : Summable (fun i : ℕ ↦ M ^ 2 * ((i : ℝ) + 1) ^ (2 * d - 2)) := by
    have hnat := ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by linarith [ha.2.1] : 1 < 2 - 2 * d))).congr fun i ↦ by
        push_cast; rfl
    refine (hnat.mul_left (M ^ 2)).congr fun i ↦ ?_
    rw [← Real.rpow_neg (by positivity), show -(2 - 2 * d) = 2 * d - 2 by ring]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_) hsum
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hbd i) 2
  have hexp : (d - 1) * ((2 : ℕ) : ℝ) = 2 * d - 2 := by push_cast; ring
  rw [sq_abs, mul_pow, ← Real.rpow_natCast (((i : ℝ) + 1) ^ (d - 1)) 2,
    ← Real.rpow_mul (by positivity), hexp] at h1
  exact h1

private lemma stepIntegral_eq_tsum (g : ℕ → ℝ) (h : ℕ) (hh : 1 ≤ h) (hg : Summable g) :
    ∫ x in Ioi (0 : ℝ), g (⌊(h : ℝ) * x⌋₊) = (h : ℝ)⁻¹ * ∑' k : ℕ, g k := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let S : ℕ → Set ℝ := fun k ↦ Ioo ((k : ℝ) / (h : ℝ)) (((k : ℝ) + 1) / (h : ℝ))
  have hS_meas : ∀ k, MeasurableSet (S k) := fun _ ↦ measurableSet_Ioo
  have hfl : ∀ k (x : ℝ), x ∈ S k → ⌊(h : ℝ) * x⌋₊ = k := fun k x hx ↦
    (Nat.floor_eq_iff (mul_nonneg hh_pos.le
      ((div_nonneg (Nat.cast_nonneg k) hh_pos.le).trans hx.1.le))).mpr
      ⟨by linarith [(div_lt_iff₀ hh_pos).mp hx.1], by linarith [(lt_div_iff₀ hh_pos).mp hx.2]⟩
  have hS_disj : Pairwise (Disjoint on S) := fun i j hij ↦ by
    wlog hij' : i < j generalizing i j
    · exact (this j i hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hij') hij.symm)).symm
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij'
    linarith [div_le_div_of_nonneg_right h1 hh_pos.le, hxi.2, hxj.1]
  have hdiff_null : volume (Ioi (0 : ℝ) \ ⋃ k : ℕ, S k) = 0 := by
    have hsub : Ioi (0 : ℝ) \ (⋃ k : ℕ, S k) ⊆ ⋃ k : ℕ, {((k : ℝ) + 1) / (h : ℝ)} := by
      intro x ⟨hx0, hxU⟩
      simp only [mem_iUnion, mem_singleton_iff]
      let k := ⌊(h : ℝ) * x⌋₊
      have hk1 : (k : ℝ) ≤ (h : ℝ) * x := Nat.floor_le (mul_nonneg hh_pos.le hx0.le)
      have hk2 : (h : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      by_cases heq : (k : ℝ) = (h : ℝ) * x
      · have hk_pos : 1 ≤ k := by
          by_contra hk0; have : k = 0 := by omega
          rw [this, Nat.cast_zero] at heq; nlinarith [show (0 : ℝ) < x from hx0]
        refine ⟨k - 1, ?_⟩
        rw [Nat.cast_sub hk_pos, Nat.cast_one, sub_add_cancel]
        exact (eq_div_iff hh_pos.ne').mpr (by linarith)
      · exfalso; refine hxU (mem_iUnion.mpr ⟨k, (div_lt_iff₀ hh_pos).mpr
          (by linarith [lt_of_le_of_ne hk1 heq]), (lt_div_iff₀ hh_pos).mpr (by linarith)⟩)
    exact measure_mono_null hsub (measure_iUnion_null fun _ ↦ measure_singleton _)
  have hS_sub : (⋃ k : ℕ, S k) ⊆ Ioi (0 : ℝ) :=
    iUnion_subset fun k _ hx ↦ (div_nonneg (Nat.cast_nonneg k) hh_pos.le).trans_lt hx.1
  have hset_eq : volume.restrict (Ioi (0 : ℝ)) = volume.restrict (⋃ k : ℕ, S k) :=
    (Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr hS_sub, measure_empty], hdiff_null⟩)).symm
  have hset_int : ∀ (f : ℕ → ℝ) (k : ℕ),
      ∫ x in S k, f (⌊(h : ℝ) * x⌋₊) = (h : ℝ)⁻¹ * f k := fun f k ↦ by
    rw [setIntegral_congr_fun (hS_meas k) (fun x hx ↦ congrArg f (hfl k x hx)),
      setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioo_of_le (div_le_div_of_nonneg_right (by linarith) hh_pos.le)]
    congr 1; field_simp [hh_pos.ne']; ring
  have hint_S : ∀ k : ℕ, IntegrableOn (fun x ↦ g (⌊(h : ℝ) * x⌋₊)) (S k) := fun k ↦
    (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).congr_fun
      (fun x hx ↦ (congrArg g (hfl k x hx)).symm) (hS_meas k)
  have hnorm_sum : Summable (fun k : ℕ ↦ ∫ x in S k, ‖g (⌊(h : ℝ) * x⌋₊)‖) := by
    simp_rw [fun k ↦ hset_int (fun m ↦ ‖g m‖) k]; exact hg.norm.mul_left _
  rw [hset_eq, integral_iUnion hS_meas hS_disj
    (integrableOn_iUnion_of_summable_integral_norm hint_S hnorm_sum)]
  simp_rw [hset_int g, tsum_mul_left]

/-- **Surgailis autocovariance asymptotics** (Giraitis–Koul–Surgailis, Prop. 3.2.1): if
$a_i \sim C_d i^{d - 1}$ with $0 < d < 1 / 2$ and $C_d > 0$, then
$\sigma_X(h) / h^{2d - 1} \to \sigma_\varepsilon^2 C_d^2 B(d, 1 - 2d)$ as $h \to \infty$. -/
theorem tendsto_linearAutocov_div_rpow {a : ℕ → ℝ} {d C_d : ℝ} (ha : IsLongMemoryFilter a d C_d)
    (σSq : ℝ) :
    Tendsto (fun h : ℕ ↦ linearAutocov a σSq (h : ℤ) / (h : ℝ) ^ (2 * d - 1))
      atTop (𝓝 (surgailisCoeff σSq d C_d)) := by
  have hd0 := ha.1; have hd1 := ha.2.1; have hC := ha.2.2.1; have ha_sq := ha.summable_sq
  obtain ⟨M, hM, hbd⟩ := ha.exists_bound
  let F : ℕ → ℝ → ℝ := fun h x ↦
    (h : ℝ) ^ (2 - 2 * d) * (a (⌊(h : ℝ) * x⌋₊ + 1) * a (⌊(h : ℝ) * x⌋₊ + 1 + h))
  have hF_meas : ∀ h : ℕ, AEStronglyMeasurable (F h) (volume.restrict (Ioi (0 : ℝ))) := fun h ↦ by
    have hm : Measurable (fun x : ℝ ↦ ⌊(h : ℝ) * x⌋₊) :=
      Nat.measurable_floor.comp (measurable_const.mul measurable_id)
    exact (Measurable.mul measurable_const ((Measurable.of_discrete.comp (hm.add_const 1)).mul
      (Measurable.of_discrete.comp ((hm.add_const 1).add_const h)))).aestronglyMeasurable
  have hF_dom0 : IntegrableOn (fun x : ℝ ↦ M ^ 2 * (x ^ (d - 1) * (1 + x) ^ (-(d + (1 - 2 * d)))))
      (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow hd0 (by linarith : 0 < 1 - 2 * d)).const_mul (M ^ 2)
  have hF_dom : IntegrableOn (fun x : ℝ ↦ M ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1))) (Ioi 0) :=
    hF_dom0.congr_fun (fun x _ ↦ by rw [show -(d + (1 - 2 * d)) = d - 1 by ring]) measurableSet_Ioi
  have hF_bound : ∀ᶠ h : ℕ in atTop, ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ‖F h x‖ ≤ M ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1)) := by
    refine eventually_atTop.mpr ⟨1, fun h hh ↦ (ae_restrict_iff' measurableSet_Ioi).mpr <|
      Eventually.of_forall fun x (hx : 0 < x) ↦ ?_⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hk1 : (h : ℝ) * x < ((⌊(h : ℝ) * x⌋₊ : ℝ) + 1) := Nat.lt_floor_add_one _
    have h_a1 : |a (⌊(h : ℝ) * x⌋₊ + 1)| ≤ M * ((h : ℝ) * x) ^ (d - 1) := (hbd _).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hh_pos hx)
        (by push_cast; linarith) (by linarith)) hM.le
    have h_a2 : |a (⌊(h : ℝ) * x⌋₊ + 1 + h)| ≤ M * ((h : ℝ) * (1 + x)) ^ (d - 1) := (hbd _).trans <|
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hh_pos (by linarith))
        (by push_cast; linarith) (by linarith)) hM.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hh_pos.le _)]
    calc (h : ℝ) ^ (2 - 2 * d) * (|a (⌊(h : ℝ) * x⌋₊ + 1)| * |a (⌊(h : ℝ) * x⌋₊ + 1 + h)|)
        ≤ (h : ℝ) ^ (2 - 2 * d) *
            ((M * ((h : ℝ) * x) ^ (d - 1)) * (M * ((h : ℝ) * (1 + x)) ^ (d - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h_a1 h_a2 (abs_nonneg _) (by positivity))
            (Real.rpow_nonneg hh_pos.le _)
      _ = M ^ 2 * (((h : ℝ) ^ (2 - 2 * d) * (h : ℝ) ^ (d - 1) * (h : ℝ) ^ (d - 1)) *
            (x ^ (d - 1) * (1 + x) ^ (d - 1))) := by
          rw [Real.mul_rpow hh_pos.le hx.le, Real.mul_rpow hh_pos.le (by linarith)]; ring
      _ = M ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1)) := by
          rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos,
            show (2 - 2 * d) + (d - 1) + (d - 1) = 0 by ring, Real.rpow_zero, one_mul]
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      Tendsto (fun h : ℕ ↦ F h x) atTop (𝓝 (C_d ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1)))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x (hx : 0 < x) ↦ ?_)
    have hq1 := ha.2.2.2.comp ((tendsto_add_atTop_nat 1).comp
      (tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx)))
    have hq2 := ha.2.2.2.comp (tendsto_atTop_mono (f := fun h : ℕ ↦ h)
      (g := fun h : ℕ ↦ ⌊(h : ℝ) * x⌋₊ + 1 + h) (fun h ↦ Nat.le_add_left h _) tendsto_id)
    have hratio1 : Tendsto (fun h : ℕ ↦ ((⌊(h : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) / (h : ℝ))
        atTop (𝓝 x) := by
      have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).congr fun n ↦ one_div (n : ℝ)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [add_zero] using tendsto_const_nhds.add hinv)
        (eventually_atTop.mpr ⟨1, fun h hh ↦ by
          have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
          rw [le_div_iff₀ hh_pos]; push_cast; linarith [Nat.lt_floor_add_one ((h : ℝ) * x)]⟩)
        (eventually_atTop.mpr ⟨1, fun h hh ↦ by
          have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
          rw [div_le_iff₀ hh_pos, add_mul, inv_mul_cancel₀ hh_pos.ne']
          push_cast; linarith [Nat.floor_le (mul_nonneg hh_pos.le hx.le)]⟩)
    have hratio2 : Tendsto (fun h : ℕ ↦ ((⌊(h : ℝ) * x⌋₊ + 1 + h : ℕ) : ℝ) / (h : ℝ))
        atTop (𝓝 (1 + x)) :=
      (add_comm x 1 ▸ hratio1.add (tendsto_const_nhds (x := (1 : ℝ)))).congr'
        (eventually_ge_atTop 1 |>.mono fun h hh ↦ by
          have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
          push_cast; field_simp [hh_pos.ne'])
    have hrp1 := (Real.continuousAt_rpow_const x (d - 1) (Or.inl hx.ne')).tendsto.comp hratio1
    have hrp2 :=
      (Real.continuousAt_rpow_const (1 + x) (d - 1) (Or.inl (by linarith))).tendsto.comp hratio2
    have hprod := (((hq1.mul hq2).const_mul (C_d ^ 2)).mul hrp1).mul hrp2
    simp only [mul_one, mul_assoc (C_d ^ 2)] at hprod
    refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun h hh ↦ ?_)
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hn1 : (0 : ℝ) < ((⌊(h : ℝ) * x⌋₊ + 1 : ℕ) : ℝ) := by positivity
    have hn2 : (0 : ℝ) < ((⌊(h : ℝ) * x⌋₊ + 1 + h : ℕ) : ℝ) := by positivity
    dsimp only [Function.comp_def, F]
    rw [Real.div_rpow hn1.le hh_pos.le, Real.div_rpow hn2.le hh_pos.le,
      Real.rpow_sub_one hn1.ne' d, Real.rpow_sub_one hn2.ne' d, Real.rpow_sub_one hh_pos.ne' d,
      Real.rpow_sub hh_pos, show (2 : ℝ) * d = d + d by ring, Real.rpow_add hh_pos, Real.rpow_two]
    field_simp [hC.ne', (Real.rpow_pos_of_pos hh_pos d).ne',
      (Real.rpow_pos_of_pos hn1 d).ne', (Real.rpow_pos_of_pos hn2 d).ne', hh_pos.ne']
  have hint_lim : Tendsto (fun h : ℕ ↦ ∫ x in Ioi (0 : ℝ), F h x) atTop
      (𝓝 (C_d ^ 2 * ProbabilityTheory.beta d (1 - 2 * d))) := by
    have hI := tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ M ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1)))
      (Eventually.of_forall hF_meas) hF_bound hF_dom hF_lim
    rwa [show ∫ x in Ioi (0 : ℝ), C_d ^ 2 * (x ^ (d - 1) * (1 + x) ^ (d - 1)) =
        C_d ^ 2 * ProbabilityTheory.beta d (1 - 2 * d) by
      rw [integral_const_mul]; congr 1
      convert TauCeti.integral_rpow_mul_one_add_rpow hd0 (by linarith : 0 < 1 - 2 * d) using 2
      ring_nf] at hI
  have hzero_lim : Tendsto (fun h : ℕ ↦ (h : ℝ) ^ (1 - 2 * d) * (a 0 * a h)) atTop (𝓝 0) := by
    have hprod := (ha.2.2.2.const_mul (a 0 * C_d)).mul
      ((tendsto_rpow_neg_atTop hd0).comp tendsto_natCast_atTop_atTop)
    rw [mul_one, mul_zero] at hprod
    refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun h hh ↦ ?_)
    dsimp only [Function.comp_def]
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    rw [Real.rpow_sub_one hh_pos.ne' d, Real.rpow_neg hh_pos.le,
      Real.rpow_sub hh_pos, Real.rpow_one, show (2 : ℝ) * d = d + d by ring, Real.rpow_add hh_pos]
    field_simp [hC.ne', (Real.rpow_pos_of_pos hh_pos d).ne', hh_pos.ne']
  have hcomb := (hzero_lim.add hint_lim).const_mul σSq
  rw [zero_add, ← mul_assoc, ← surgailisCoeff_def] at hcomb
  refine hcomb.congr' (eventually_ge_atTop 1 |>.mono fun h hh ↦ ?_)
  dsimp only
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have h_eq_int : ∫ x in Ioi (0 : ℝ), F h x =
      (h : ℝ) ^ (1 - 2 * d) * ∑' k : ℕ, a (k + 1) * a (k + 1 + h) := by
    have hstep := stepIntegral_eq_tsum
      (fun k ↦ (h : ℝ) ^ (2 - 2 * d) * (a (k + 1) * a (k + 1 + h))) h hh
      ((((summable_nat_add_iff 1).mpr (summable_mul_shift ha_sq h)).congr fun k ↦ by
        simp [add_assoc, add_comm 1 h]).mul_left _)
    change ∫ x in Ioi (0 : ℝ), F h x = _ at hstep
    rw [hstep, tsum_mul_left, ← mul_assoc, ← Real.rpow_neg_one (h : ℝ), ← Real.rpow_add hh_pos,
      show (-1 : ℝ) + (2 - 2 * d) = 1 - 2 * d by ring]
  rw [h_eq_int, ← mul_add, linearAutocov_apply, Int.natAbs_natCast,
    (summable_mul_shift ha_sq h).tsum_eq_zero_add, zero_add, div_eq_inv_mul,
    ← Real.rpow_neg hh_pos.le, show -(2 * d - 1) = 1 - 2 * d by ring]; ring

/-- Shifted Surgailis asymptotic $\sigma_X(h) / (h + 1)^{2d - 1} \to \tilde{C}_d$. -/
theorem tendsto_linearAutocov_div_add_one_rpow {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (σSq : ℝ) :
    Tendsto (fun h : ℕ ↦ linearAutocov a σSq (h : ℤ) / ((h : ℝ) + 1) ^ (2 * d - 1))
      atTop (𝓝 (surgailisCoeff σSq d C_d)) :=
  tendsto_shift_add_one_rpow
    (by simpa only [Int.natCast_inj] using tendsto_linearAutocov_div_rpow ha σSq)

/-- Global regularly varying bound $|\sigma_X(h)| \le K (|h| + 1)^{2d - 1}$ for all
$h \in \mathbb{Z}$. -/
theorem exists_bound_abs_linearAutocov {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) (σSq : ℝ) :
    ∃ K > 0, ∀ h : ℤ, |linearAutocov a σSq h| ≤ K * ((h.natAbs : ℝ) + 1) ^ (2 * d - 1) := by
  obtain ⟨K, hK, hbd⟩ :=
    exists_bound_mul_add_one_rpow (tendsto_linearAutocov_div_add_one_rpow ha σSq)
  exact ⟨K, hK, fun h ↦ by
    rw [show linearAutocov a σSq h = linearAutocov a σSq (h.natAbs : ℤ) by
      simp only [linearAutocov_apply, Int.natAbs_natCast]]
    exact hbd h.natAbs⟩

/-- Ultimate positivity of $\sigma_X(h)$: there exists $m \ge 1$ such that $\sigma_X(h) > 0$
for all $h \in \mathbb{Z}$ with $|h| \ge m - 1$. -/
theorem eventually_linearAutocov_pos {a : ℕ → ℝ} {d C_d : ℝ}
    (ha : IsLongMemoryFilter a d C_d) {σSq : ℝ} (hσ : 0 < σSq) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ h : ℤ, (m : ℤ) - 1 ≤ h.natAbs → 0 < linearAutocov a σSq h := by
  have hc := surgailisCoeff_pos hσ ha.1 ha.2.1 ha.2.2.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_linearAutocov_div_rpow ha σSq).eventually (Ioi_mem_nhds (half_lt_self hc)))
  refine ⟨max (N + 1) 2, le_trans (by omega) (le_max_right (N + 1) 2), fun h hh ↦ ?_⟩
  have hh_nat : max (N + 1) 2 - 1 ≤ h.natAbs := by
    have : ((max (N + 1) 2 : ℕ) : ℤ) - 1 ≤ (h.natAbs : ℤ) := hh; omega
  have hrp : 0 < (h.natAbs : ℝ) ^ (2 * d - 1) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
  rw [show linearAutocov a σSq h = linearAutocov a σSq (h.natAbs : ℤ) by
    simp only [linearAutocov_apply, Int.natAbs_natCast]]
  have hmul := mul_lt_mul_of_pos_right (hN h.natAbs (by omega)) hrp
  rw [div_mul_cancel₀ _ hrp.ne'] at hmul
  exact lt_trans (mul_pos (half_pos hc) hrp) hmul

end LongMemoryAsymptotics

section RenewalSampling

/-- Two-sided extension of causal filter coefficients: $a_u$ for $u \ge 0$, $0$ for $u < 0$. -/
def coeffAt (a : ℕ → ℝ) (u : ℤ) : ℝ := if 0 ≤ u then a u.toNat else 0

/-- Definitional equality for `coeffAt`. -/
lemma coeffAt_def (a : ℕ → ℝ) (u : ℤ) : coeffAt a u = if 0 ≤ u then a u.toNat else 0 := rfl

/-- Evaluation of `coeffAt` at nonnegative integers. -/
@[simp, grind =]
lemma coeffAt_natCast (a : ℕ → ℝ) (n : ℕ) : coeffAt a (n : ℤ) = a n := by simp [coeffAt]

/-- Evaluation of `coeffAt` at negative integers. -/
@[simp, grind =]
lemma coeffAt_of_neg (a : ℕ → ℝ) {u : ℤ} (hu : u < 0) : coeffAt a u = 0 := by
  simp [coeffAt, not_le.mpr hu]

/-- Renewal epoch $T_k(\omega) = \sum_{i = 0}^{k - 1} \tau_i(\omega)$. -/
def linearRenewalTime {Ω : Type*} (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range k, τ i ω

/-- Definitional equality for `linearRenewalTime`. -/
lemma linearRenewalTime_def {Ω : Type*} (τ : ℕ → Ω → ℕ) (k : ℕ) :
    linearRenewalTime τ k = fun ω ↦ ∑ i ∈ Finset.range k, τ i ω := rfl

/-- Evaluation lemma for `linearRenewalTime`. -/
@[simp, grind =]
lemma linearRenewalTime_apply {Ω : Type*} (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    linearRenewalTime τ k ω = ∑ i ∈ Finset.range k, τ i ω := rfl

@[simp]
lemma linearRenewalTime_zero {Ω : Type*} (τ : ℕ → Ω → ℕ) (ω : Ω) :
    linearRenewalTime τ 0 ω = 0 := by simp

lemma linearRenewalTime_succ {Ω : Type*} (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    linearRenewalTime τ (k + 1) ω = linearRenewalTime τ k ω + τ k ω := Finset.sum_range_succ _ _

lemma le_linearRenewalTime_of_pos {Ω : Type*} {τ : ℕ → Ω → ℕ} (hτ : ∀ i ω, 1 ≤ τ i ω)
    (k : ℕ) (ω : Ω) : k ≤ linearRenewalTime τ k ω := by
  simpa using Finset.sum_le_sum (s := Finset.range k) (f := fun _ ↦ 1) (g := fun i ↦ τ i ω)
    fun i _ ↦ hτ i ω

lemma linearRenewalTime_mono {Ω : Type*} (τ : ℕ → Ω → ℕ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    linearRenewalTime τ j ω ≤ linearRenewalTime τ k ω :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hjk)

lemma linearRenewalTime_strictMono_of_pos {Ω : Type*} {τ : ℕ → Ω → ℕ}
    (hτ : ∀ i ω, 1 ≤ τ i ω) {j k : ℕ} (hjk : j < k) (ω : Ω) :
    linearRenewalTime τ j ω < linearRenewalTime τ k ω := by
  have hsum : k - j ≤ ∑ i ∈ Finset.Ico j k, τ i ω := by
    simpa [Nat.card_Ico] using Finset.sum_le_sum (s := Finset.Ico j k) (f := fun _ ↦ 1)
      (g := fun i ↦ τ i ω) fun i _ ↦ hτ i ω
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ τ i ω) hjk.le
  rw [linearRenewalTime_apply, linearRenewalTime_apply]; omega

lemma linearRenewalTime_sub_eq_sum {Ω : Type*} (τ : ℕ → Ω → ℕ) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    linearRenewalTime τ k ω - linearRenewalTime τ j ω = ∑ i ∈ Finset.Ico j k, τ i ω := by
  rw [linearRenewalTime_apply, linearRenewalTime_apply, ← Finset.sum_range_add_sum_Ico _ hjk]
  exact Nat.add_sub_cancel_left _ _
/-- $\sigma$-algebra generated by $(\tau_i)_{i \in \mathbb{N}}$. -/
@[instance_reducible]
def renewalSigma {Ω : Type*} (τ : ℕ → Ω → ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω i ↦ τ i ω) MeasurableSpace.pi
lemma renewalSigma_le {Ω : Type*} [MeasurableSpace Ω] {τ : ℕ → Ω → ℕ}
    (hτ : ∀ i, Measurable (τ i)) : renewalSigma τ ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_iff.mpr hτ).comap_le
private lemma measurable_renewalSigma_comp {Ω α : Type*} [MeasurableSpace α]
    {τ : ℕ → Ω → ℕ} {g : (ℕ → ℕ) → α} (hg : Measurable g) :
    Measurable[renewalSigma τ] (fun ω ↦ g (fun i ↦ τ i ω)) :=
  hg.comp (Measurable.of_comap_le le_rfl)
/-- Sampled linear process $Y_{k+1}(\omega) = X_{T_{k+1}(\omega)}(\omega)$ for
$k \in \mathbb{N}$. -/
noncomputable def sampledLinearProcess {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ)
    (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  linearProcess a ε (linearRenewalTime τ (k + 1) ω : ℤ) ω
/-- Definitional equality for `sampledLinearProcess`. -/
lemma sampledLinearProcess_apply {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ)
    (τ : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    sampledLinearProcess a ε τ k ω = linearProcess a ε (linearRenewalTime τ (k + 1) ω : ℤ) ω := rfl
/-- Partial sum $\sum_{k = 0}^{n - 1} Y_{k + 1} = \sum_{k = 1}^n X_{T_k}$. -/
noncomputable def sampledLinearSum {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ)
    (τ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, sampledLinearProcess a ε τ k ω
/-- Definitional equality for `sampledLinearSum`. -/
lemma sampledLinearSum_apply {Ω : Type*} (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ)
    (τ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    sampledLinearSum a ε τ n ω = ∑ k ∈ Finset.range n, sampledLinearProcess a ε τ k ω := rfl
/-- Conditional filter weight $d_{n, j}(\omega) = \sum_{k = 1}^n a_{T_k(\omega) - j}$. -/
def sampledLinearWeight {Ω : Type*} (a : ℕ → ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ) (j : ℤ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j)
/-- Definitional equality for `sampledLinearWeight`. -/
lemma sampledLinearWeight_apply {Ω : Type*} (a : ℕ → ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ) (j : ℤ) (ω : Ω) :
    sampledLinearWeight a τ n j ω =
      ∑ k ∈ Finset.range n, coeffAt a ((linearRenewalTime τ (k + 1) ω : ℤ) - j) := rfl
/-- Sum of squared conditional weights
$d_n^2(\omega) = \sum_{j \in \mathbb{Z}} d_{n, j}(\omega)^2$. -/
noncomputable def sampledLinearWeightSqSum {Ω : Type*} (a : ℕ → ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∑' j : ℤ, (sampledLinearWeight a τ n j ω) ^ 2
/-- Definitional equality for `sampledLinearWeightSqSum`. -/
lemma sampledLinearWeightSqSum_apply {Ω : Type*} (a : ℕ → ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    sampledLinearWeightSqSum a τ n ω = ∑' j : ℤ, (sampledLinearWeight a τ n j ω) ^ 2 := rfl
/-- Autocovariance function of the renewal-sampled process:
$\sigma_Y(h) = \mathbb{E}[\sigma_X(T_{|h|})]$. -/
noncomputable def sampledLinearAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ) (h : ℤ) : ℝ :=
  ∫ ω, linearAutocov a σSq (linearRenewalTime τ h.natAbs ω : ℤ) ∂P
/-- Definitional equality for `sampledLinearAutocov`. -/
lemma sampledLinearAutocov_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a : ℕ → ℝ) (σSq : ℝ) (τ : ℕ → Ω → ℕ) (h : ℤ) :
    sampledLinearAutocov P a σSq τ h =
      ∫ ω, linearAutocov a σSq (linearRenewalTime τ h.natAbs ω : ℤ) ∂P := rfl
/-- Symmetry $\sigma_Y(-h) = \sigma_Y(h)$. -/
@[simp, grind =]
lemma sampledLinearAutocov_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → ℝ)
    (σSq : ℝ) (τ : ℕ → Ω → ℕ) (h : ℤ) :
    sampledLinearAutocov P a σSq τ (-h) = sampledLinearAutocov P a σSq τ h := by
  simp [sampledLinearAutocov]
/-- Conditional-variance normalized sampled partial sum $S'_n(X, T)$. -/
noncomputable def sampledLinearNormalizedSum {Ω : Type*} {m₀ : MeasurableSpace Ω} (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) : ℝ :=
  (√((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω))⁻¹ *
    sampledLinearSum a ε τ n ω
/-- Definitional equality for `sampledLinearNormalizedSum`. -/
lemma sampledLinearNormalizedSum_apply {Ω : Type*} {m₀ : MeasurableSpace Ω} (a : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (P : Measure Ω) (n : ℕ) (ω : Ω) :
    sampledLinearNormalizedSum a ε τ P n ω =
      (√((Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω))⁻¹ *
        sampledLinearSum a ε τ n ω := rfl

private lemma measurable_eval_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] {m : α → β}
    (hm : Measurable m) : Measurable (fun p : α × (β → γ) ↦ p.2 (m p.1)) := by
  intro s hs
  rw [show (fun p : α × (β → γ) ↦ p.2 (m p.1)) ⁻¹' s =
      ⋃ b : β, (m ⁻¹' {b}) ×ˢ ((fun f : β → γ ↦ f b) ⁻¹' s) by ext ⟨a, f⟩; simp]
  exact MeasurableSet.iUnion fun b ↦
    (hm (measurableSet_singleton b)).prod ((measurable_pi_apply b) hs)

/-- Deterministic renewal partial sum map
$(\tau, \varepsilon) \mapsto \sum_{k=0}^{n-1} X_{T_{k+1}}$. -/
noncomputable def detRenewalSum (a : ℕ → ℝ) (n : ℕ) (p : (ℕ → ℕ) × (ℤ → ℝ)) : ℝ :=
  ∑ k ∈ Finset.range n, linearProcess a (fun j (e : ℤ → ℝ) ↦ e j)
    ((∑ r ∈ Finset.range (k + 1), p.1 r : ℕ) : ℤ) p.2

lemma measurable_detRenewalSum (a : ℕ → ℝ) (n : ℕ) :
    Measurable (detRenewalSum a n) := by
  refine Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_
  have hterm : ∀ N, Measurable (fun p : (ℕ → ℕ) × (ℤ → ℝ) ↦
      ∑ i ∈ Finset.range N, a i * p.2 (((∑ r ∈ Finset.range (k + 1), p.1 r : ℕ) : ℤ) - i)) :=
    fun N ↦ Finset.measurable_sum (Finset.range N) fun i _ ↦ measurable_const.mul
      (measurable_eval_prod (α := ℕ → ℕ) (β := ℤ) (γ := ℝ)
        ((Measurable.of_discrete (α := ℕ) (β := ℤ) (f := fun m ↦ (m : ℤ) - (i : ℤ))).comp
          (Finset.measurable_sum (Finset.range (k + 1)) fun r _ ↦ measurable_pi_apply r)))
  exact (StronglyMeasurable.limUnder fun N ↦ (hterm N).stronglyMeasurable).measurable

lemma measurable_sampledLinearWeight {Ω : Type*} (a : ℕ → ℝ)
    (τ : ℕ → Ω → ℕ) (n : ℕ) (j : ℤ) :
    Measurable[renewalSigma τ] (sampledLinearWeight a τ n j) := by
  refine measurable_renewalSigma_comp (Finset.measurable_sum (M := ℝ) (Finset.range n) fun k _ ↦
    (Measurable.of_discrete (α := ℕ) (β := ℝ) (f := fun m ↦ coeffAt a ((m : ℤ) - j))).comp
      (Finset.measurable_sum (Finset.range (k + 1)) fun r _ ↦ measurable_pi_apply r))

lemma summable_coeffAt_mul {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    (s t : ℤ) : Summable (fun j : ℤ ↦ coeffAt a (s - j) * coeffAt a (t - j)) := by
  wlog hts : t ≤ s generalizing s t
  · simpa only [mul_comm] using this t s (le_of_not_ge hts)
  let e : ℕ → ℤ := fun i ↦ t - (i : ℤ)
  have he : Function.Injective e := fun _ _ h ↦ Int.ofNat.inj (sub_right_injective h)
  have hsupp : Function.support (fun j : ℤ ↦ coeffAt a (s - j) * coeffAt a (t - j)) ⊆
      Set.range e := fun j hj ↦ by
    by_contra hnot
    have hlt : t < j := by by_contra hle; exact hnot ⟨(t - j).toNat, by dsimp only [e]; omega⟩
    exact hj (by simp [coeffAt_of_neg a (by omega : t - j < 0)])
  have hs_nat : Summable ((fun j : ℤ ↦ coeffAt a (s - j) * coeffAt a (t - j)) ∘ e) := by
    rw [show ((fun j : ℤ ↦ coeffAt a (s - j) * coeffAt a (t - j)) ∘ e) =
        fun i : ℕ ↦ a (i + (s - t).toNat) * a i by
      ext i; simp only [Function.comp_def, e]
      rw [show s - (t - (i : ℤ)) = ((i + (s - t).toNat : ℕ) : ℤ) by omega,
        show t - (t - (i : ℤ)) = (i : ℤ) by ring, coeffAt_natCast, coeffAt_natCast]]
    exact (summable_mul_shift ha (s - t).toNat).congr fun i ↦ mul_comm _ _
  exact (he.summable_iff fun b hb ↦ by by_contra hne; exact hb (hsupp hne)).mp hs_nat

lemma tsum_coeffAt_mul (a : ℕ → ℝ) (s t : ℤ) :
    ∑' j : ℤ, coeffAt a (s - j) * coeffAt a (t - j) =
      ∑' i : ℕ, a i * a (i + (s - t).natAbs) := by
  wlog hts : t ≤ s generalizing s t
  · have h := this t s (le_of_not_ge hts)
    rw [show (t - s).natAbs = (s - t).natAbs by omega] at h
    simpa only [mul_comm] using h
  let e : ℕ → ℤ := fun i ↦ t - (i : ℤ)
  have he : Function.Injective e := fun _ _ h ↦ Int.ofNat.inj (sub_right_injective h)
  have hsupp : Function.support (fun j : ℤ ↦ coeffAt a (s - j) * coeffAt a (t - j)) ⊆
      Set.range e := fun j hj ↦ by
    by_contra hnot
    have hlt : t < j := by by_contra hle; exact hnot ⟨(t - j).toNat, by dsimp only [e]; omega⟩
    exact hj (by simp [coeffAt_of_neg a (by omega : t - j < 0)])
  rw [← he.tsum_eq hsupp, show (s - t).natAbs = (s - t).toNat by omega]
  refine tsum_congr fun i ↦ ?_; dsimp only [e]
  rw [show s - (t - (i : ℤ)) = ((i + (s - t).toNat : ℕ) : ℤ) by omega,
    show t - (t - (i : ℤ)) = (i : ℤ) by ring, coeffAt_natCast, coeffAt_natCast, mul_comm]

lemma summable_detWeight_sq {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    (t : ℕ → ℤ) (n : ℕ) :
    Summable (fun j : ℤ ↦ (∑ k ∈ Finset.range n, coeffAt a (t k - j)) ^ 2) := by
  rw [show (fun j : ℤ ↦ (∑ k ∈ Finset.range n, coeffAt a (t k - j)) ^ 2) = fun j : ℤ ↦
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, coeffAt a (t k - j) * coeffAt a (t k' - j) by
      ext j; simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]]
  exact summable_sum fun k _ ↦ summable_sum fun k' _ ↦ summable_coeffAt_mul ha (t k) (t k')

lemma tsum_detWeight_sq_eq {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    (σSq : ℝ) (t : ℕ → ℤ) (n : ℕ) :
    σSq * ∑' j : ℤ, (∑ k ∈ Finset.range n, coeffAt a (t k - j)) ^ 2 =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a σSq (t k - t k') := by
  have hswap : ∀ k ∈ Finset.range n, ∀ k' ∈ Finset.range n,
      Summable (fun j : ℤ ↦ coeffAt a (t k - j) * coeffAt a (t k' - j)) := fun k _ k' _ ↦
    summable_coeffAt_mul ha (t k) (t k')
  rw [show (fun j : ℤ ↦ (∑ k ∈ Finset.range n, coeffAt a (t k - j)) ^ 2) = fun j : ℤ ↦
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, coeffAt a (t k - j) * coeffAt a (t k' - j) by
      ext j; simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm],
    Summable.tsum_finsetSum fun k hk ↦ summable_sum fun k' hk' ↦ hswap k hk k' hk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Summable.tsum_finsetSum fun k' hk' ↦ hswap k hk k' hk', Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [tsum_coeffAt_mul, linearAutocov_apply]

lemma sampledLinearWeightSqSum_eq_sum_autocov {Ω : Type*} {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) (σSq : ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    σSq * sampledLinearWeightSqSum a τ n ω =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        linearAutocov a σSq ((linearRenewalTime τ (k + 1) ω : ℤ) -
          (linearRenewalTime τ (k' + 1) ω : ℤ)) :=
  tsum_detWeight_sq_eq ha σSq (fun k ↦ (linearRenewalTime τ (k + 1) ω : ℤ)) n

private lemma measurable_grid_of_discrete {Ω : Type*} (f : ℕ → ℕ → ℝ)
    (τ : ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[renewalSigma τ] (fun ω ↦ ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
      f (linearRenewalTime τ (k + 1) ω) (linearRenewalTime τ (k' + 1) ω)) := by
  have hm : ∀ i, Measurable[renewalSigma τ] (fun ω ↦ τ i ω) := fun i ↦
    (measurable_pi_apply i).comp (Measurable.of_comap_le (f := fun ω j ↦ τ j ω) le_rfl)
  have hS : ∀ m, Measurable[renewalSigma τ] (linearRenewalTime τ m) := fun m ↦
    Finset.measurable_sum (Finset.range m) fun r _ ↦ hm r
  have hφ : Measurable (Function.uncurry f) := Measurable.of_discrete
  exact Finset.measurable_sum (M := ℝ) (Finset.range n) fun k _ ↦
    Finset.measurable_sum (M := ℝ) (Finset.range n) fun k' _ ↦
      hφ.comp ((hS (k + 1)).prodMk (hS (k' + 1)))

lemma measurable_sampledLinearWeightSqSum {Ω : Type*} {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) (τ : ℕ → Ω → ℕ) (n : ℕ) :
    Measurable[renewalSigma τ] (sampledLinearWeightSqSum a τ n) := by
  have heq : sampledLinearWeightSqSum a τ n = fun ω ↦ ∑ k ∈ Finset.range n,
      ∑ k' ∈ Finset.range n, linearAutocov a 1 ((linearRenewalTime τ (k + 1) ω : ℤ) -
        (linearRenewalTime τ (k' + 1) ω : ℤ)) := by
    ext ω; rw [← one_mul (sampledLinearWeightSqSum a τ n ω)]
    exact sampledLinearWeightSqSum_eq_sum_autocov ha 1 τ n ω
  rw [heq]; exact measurable_grid_of_discrete (fun u v ↦ linearAutocov a 1 ((u : ℤ) - (v : ℤ))) τ n

section CondMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma isProb_map_pi {β : Type*} [MeasurableSpace β] {f : Ω → β} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance

lemma pi_innov_iIndepFun {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) :
    iIndepFun (fun j (e : ℤ → ℝ) ↦ e j) (P.map fun ω j ↦ ε j ω) := by
  have : ∀ j : ℤ, IsProbabilityMeasure (P.map (ε j)) := fun j ↦ isProb_map_pi (hε_meas j)
  rw [hε_indep.map_fun_eq_infinitePi_map hε_meas]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

lemma pi_innov_identDistrib {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P) (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (j : ℤ) :
    IdentDistrib (fun e : ℤ → ℝ ↦ e j) (fun e : ℤ → ℝ ↦ e 0)
      (P.map fun ω i ↦ ε i ω) (P.map fun ω i ↦ ε i ω) := by
  have : IsProbabilityMeasure (P.map (ε 0)) := isProb_map_pi (hε_meas 0)
  rw [hε_indep.map_fun_eq_infinitePi_map hε_meas,
    show (fun i : ℤ ↦ P.map (ε i)) = fun _ ↦ P.map (ε 0) from funext fun i ↦ (hε_ident i).map_eq]
  exact Measure.identDistrib_eval_infinitePi (P.map (ε 0)) j 0

omit [IsProbabilityMeasure P] in
lemma pi_innov_memLp_zero {ε : ℤ → Ω → ℝ} (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mem : MemLp (ε 0) 2 P) :
    MemLp (fun e : ℤ → ℝ ↦ e 0) 2 (P.map fun ω i ↦ ε i ω) := by
  rw [memLp_map_measure_iff (measurable_pi_apply 0).aestronglyMeasurable
    (measurable_pi_iff.mpr hε_meas).aemeasurable]
  exact hε_mem

omit [IsProbabilityMeasure P] in
lemma pi_innov_integral_zero {ε : ℤ → Ω → ℝ} (hε_meas : ∀ j : ℤ, Measurable (ε j))
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) :
    ∫ e : ℤ → ℝ, e 0 ∂(P.map fun ω i ↦ ε i ω) = 0 := by
  rw [integral_map (measurable_pi_iff.mpr hε_meas).aemeasurable
    (measurable_pi_apply 0).aestronglyMeasurable]
  exact hε_mean

omit [IsProbabilityMeasure P] in
lemma pi_innov_variance_zero {ε : ℤ → Ω → ℝ} (hε_meas : ∀ j : ℤ, Measurable (ε j)) :
    Var[fun e : ℤ → ℝ ↦ e 0; P.map fun ω i ↦ ε i ω] = Var[ε 0; P] := by
  have hm : Measurable (fun ω (i : ℤ) ↦ ε i ω) := measurable_pi_iff.mpr hε_meas
  exact (IdentDistrib.mk (measurable_pi_apply 0).aemeasurable (hε_meas 0).aemeasurable
    (Measure.map_map (measurable_pi_apply 0) hm)).variance_eq

lemma memLp_two_detLinearSum {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℕ → ℕ) (n : ℕ) :
    MemLp (fun e : ℤ → ℝ ↦ detRenewalSum a n (t, e)) 2 (P.map fun ω i ↦ ε i ω) := by
  have : IsProbabilityMeasure (P.map fun ω i ↦ ε i ω) :=
    isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  rw [show (fun e : ℤ → ℝ ↦ detRenewalSum a n (t, e)) =
      ∑ k ∈ Finset.range n, linearProcess a (fun j e ↦ e j)
        ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ) from by
    ext e; simp only [Finset.sum_apply, detRenewalSum]]
  exact memLp_finsetSum' (Finset.range n) fun k _ ↦
    memLp_two_linearProcess ha (pi_innov_iIndepFun hε_indep hε_meas)
      (pi_innov_identDistrib hε_indep hε_ident hε_meas) (pi_innov_memLp_zero hε_meas hε_mem)
      (pi_innov_integral_zero hε_meas hε_mean) _

private lemma integral_detLinearSum_eq_zero {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℕ → ℕ) (n : ℕ) :
    ∫ e : ℤ → ℝ, detRenewalSum a n (t, e) ∂(P.map fun ω i ↦ ε i ω) = 0 := by
  have : IsProbabilityMeasure (P.map fun ω i ↦ ε i ω) :=
    isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  have hrew : (fun e : ℤ → ℝ ↦ detRenewalSum a n (t, e)) =
      fun e ↦ ∑ k ∈ Finset.range n, linearProcess a (fun j e ↦ e j)
        ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ) e := rfl
  rw [hrew, integral_finsetSum (Finset.range n) fun k _ ↦
    (memLp_two_linearProcess ha (pi_innov_iIndepFun hε_indep hε_meas)
      (pi_innov_identDistrib hε_indep hε_ident hε_meas) (pi_innov_memLp_zero hε_meas hε_mem)
      (pi_innov_integral_zero hε_meas hε_mean) _).integrable one_le_two]
  exact Finset.sum_eq_zero fun k _ ↦ integral_linearProcess_eq_zero ha
    (pi_innov_iIndepFun hε_indep hε_meas) (pi_innov_identDistrib hε_indep hε_ident hε_meas)
    (pi_innov_memLp_zero hε_meas hε_mem) (pi_innov_integral_zero hε_meas hε_mean) _

private lemma integral_detLinearSum_sq_eq {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} (hε_indep : iIndepFun ε P)
    (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (t : ℕ → ℕ) (n : ℕ) :
    ∫ e : ℤ → ℝ, (detRenewalSum a n (t, e)) ^ 2 ∂(P.map fun ω i ↦ ε i ω) =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a Var[ε 0; P]
        (((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ) -
          ((∑ r ∈ Finset.range (k' + 1), t r : ℕ) : ℤ)) := by
  let μY := P.map fun ω (i : ℤ) ↦ ε i ω
  have : IsProbabilityMeasure μY := isProb_map_pi (measurable_pi_iff.mpr hε_meas)
  let X_k : ℕ → (ℤ → ℝ) → ℝ := fun k ↦
    linearProcess a (fun j e ↦ e j) ((∑ r ∈ Finset.range (k + 1), t r : ℕ) : ℤ)
  have hmem : ∀ k, MemLp (X_k k) 2 μY := fun k ↦
    memLp_two_linearProcess ha (pi_innov_iIndepFun hε_indep hε_meas)
      (pi_innov_identDistrib hε_indep hε_ident hε_meas) (pi_innov_memLp_zero hε_meas hε_mem)
      (pi_innov_integral_zero hε_meas hε_mean) _
  have hint : ∀ k ∈ Finset.range n, ∀ k' ∈ Finset.range n,
      Integrable (fun e ↦ X_k k e * X_k k' e) μY := fun k _ k' _ ↦
    (hmem k).integrable_mul (hmem k')
  change ∫ e : ℤ → ℝ, (∑ k ∈ Finset.range n, X_k k e) ^ 2 ∂μY = _
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun k' hk' ↦ hint k hk k' hk']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun k' hk' ↦ hint k hk k' hk']
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  have hcov : ∫ e, X_k k e * X_k k' e ∂μY = cov[X_k k, X_k k'; μY] := by
    rw [covariance_eq_sub (hmem k) (hmem k')]
    change ∫ e, X_k k e * X_k k' e ∂μY =
      ∫ e, X_k k e * X_k k' e ∂μY - (∫ e, X_k k e ∂μY) * (∫ e, X_k k' e ∂μY)
    rw [show ∫ e, X_k k e ∂μY = 0 from integral_linearProcess_eq_zero ha
      (pi_innov_iIndepFun hε_indep hε_meas) (pi_innov_identDistrib hε_indep hε_ident hε_meas)
      (pi_innov_memLp_zero hε_meas hε_mem) (pi_innov_integral_zero hε_meas hε_mean) _,
      zero_mul, sub_zero]
  rw [hcov]
  refine (covariance_linearProcess_eq ha (pi_innov_iIndepFun hε_indep hε_meas)
    (pi_innov_identDistrib hε_indep hε_ident hε_meas) (pi_innov_memLp_zero hε_meas hε_mem)
    (pi_innov_integral_zero hε_meas hε_mean) _ _).trans ?_
  rw [pi_innov_variance_zero hε_meas, ← linearAutocov_neg, neg_sub]

omit [MeasurableSpace Ω] in
lemma detRenewalSum_comp_eq (a : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (τ : ℕ → Ω → ℕ) (n : ℕ) :
    sampledLinearSum a ε τ n =
      fun ω ↦ detRenewalSum a n ((fun ω i ↦ τ i ω) ω, (fun ω j ↦ ε j ω) ω) := by
  ext ω; simp only [detRenewalSum, sampledLinearSum, sampledLinearProcess, linearRenewalTime_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [linearProcess, linearPartialSum]

lemma memLp_two_sampledLinearSum {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (n : ℕ) :
    MemLp (sampledLinearSum a ε τ n) 2 P := by
  let X : Ω → ℕ → ℕ := fun ω i ↦ τ i ω
  let Y : Ω → ℤ → ℝ := fun ω j ↦ ε j ω
  have hX_meas : Measurable X := measurable_pi_iff.mpr hτ_meas
  have hY_meas : Measurable Y := measurable_pi_iff.mpr hε_meas
  have hG_meas := measurable_detRenewalSum a n
  rw [show sampledLinearSum a ε τ n = detRenewalSum a n ∘ fun ω ↦ (X ω, Y ω) from
    detRenewalSum_comp_eq a ε τ n]
  have hXY_prod : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    hτε.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable
  have : IsProbabilityMeasure (P.map X) := isProb_map_pi hX_meas
  have : IsProbabilityMeasure (P.map Y) := isProb_map_pi hY_meas
  rw [← memLp_map_measure_iff hG_meas.aestronglyMeasurable (hX_meas.prodMk hY_meas).aemeasurable,
    hXY_prod, memLp_two_iff_integrable_sq hG_meas.aestronglyMeasurable]
  refine ⟨(hG_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (fun x ↦ ‖detRenewalSum a n x ^ 2‖ₑ) =
      fun x ↦ ‖detRenewalSum a n x‖ₑ ^ 2 by ext x; simp [eNorm_pow],
    lintegral_prod _ (hG_meas.eNorm.pow_const 2).aemeasurable]
  have hbound : ∀ t : ℕ → ℕ, ∫⁻ e : ℤ → ℝ, ‖detRenewalSum a n (t, e)‖ₑ ^ 2 ∂(P.map Y) ≤
      ENNReal.ofReal ((n : ℝ) ^ 2 * (Var[ε 0; P] * ∑' i : ℕ, (a i) ^ 2)) := fun t ↦ by
    have hm_t := memLp_two_detLinearSum ha hε_indep hε_ident hε_meas hε_mem hε_mean t n
    rw [show (fun e : ℤ → ℝ ↦ ‖detRenewalSum a n (t, e)‖ₑ ^ 2) = fun e : ℤ → ℝ ↦
        ENNReal.ofReal ((detRenewalSum a n (t, e)) ^ 2) by
        ext e; rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs],
      ← ofReal_integral_eq_lintegral_ofReal hm_t.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_detLinearSum_sq_eq ha hε_indep hε_ident hε_meas hε_mem hε_mean t n]
    calc ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, _
        ≤ ∑ _ ∈ Finset.range n, ∑ _ ∈ Finset.range n, (Var[ε 0; P] * ∑' i : ℕ, (a i) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun k' _ ↦ (le_abs_self _).trans <|
            (abs_linearAutocov_le ha (variance_nonneg _ _) _).trans_eq (linearAutocov_zero _ _)
      _ = (n : ℝ) ^ 2 * (Var[ε 0; P] * ∑' i : ℕ, (a i) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  exact lt_of_le_of_lt (lintegral_mono hbound)
    (by simp only [lintegral_const, measure_univ, mul_one, ENNReal.ofReal_lt_top])

omit [IsProbabilityMeasure P] in
lemma indep_comap_innov_renewal {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) :
    Indep (MeasurableSpace.comap (fun ω j ↦ ε j ω) MeasurableSpace.pi) (renewalSigma τ) P :=
  hτε.symm

theorem condExp_sampledLinearSum_ae_eq_zero {a : ℕ → ℝ} (ha : Summable (fun i : ℕ ↦ (a i) ^ 2))
    {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (n : ℕ) :
    P[sampledLinearSum a ε τ n | renewalSigma τ] =ᵐ[P] 0 := by
  have hint := (memLp_two_sampledLinearSum ha hε_indep hε_ident hε_meas hε_mem hε_mean
    hτ_meas hτε n).integrable one_le_two
  rw [detRenewalSum_comp_eq a ε τ n] at hint ⊢
  refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (renewalSigma_le hτ_meas) (Measurable.of_comap_le le_rfl) (measurable_pi_iff.mpr hε_meas)
    (indep_comap_innov_renewal hτε) (measurable_detRenewalSum a n).stronglyMeasurable hint).trans ?_
  filter_upwards with ω
  exact integral_detLinearSum_eq_zero ha hε_indep hε_ident hε_meas hε_mem hε_mean _ n

theorem condVariance_sampledLinearSum_ae_eq_sum_autocov {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (n : ℕ) :
    Var[sampledLinearSum a ε τ n; P | renewalSigma τ] =ᵐ[P] fun ω ↦
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, linearAutocov a Var[ε 0; P]
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)) := by
  have hmem := memLp_two_sampledLinearSum ha hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n
  have hce0 := condExp_sampledLinearSum_ae_eq_zero ha hε_indep hε_ident hε_meas hε_mem hε_mean
    hτ_meas hτε n
  have hG_eq := detRenewalSum_comp_eq a ε τ n
  have hcongr : (fun ω' ↦ (sampledLinearSum a ε τ n ω' -
      P[sampledLinearSum a ε τ n | renewalSigma τ] ω') ^ 2) =ᵐ[P]
      fun ω' ↦ (detRenewalSum a n ((fun ω i ↦ τ i ω) ω', (fun ω j ↦ ε j ω) ω')) ^ 2 := by
    filter_upwards [hce0] with ω' h0; rw [h0, Pi.zero_apply, sub_zero, hG_eq]
  refine (condExp_congr_ae hcongr).trans ?_
  have hint_sq : Integrable (fun ω ↦
      detRenewalSum a n ((fun ω i ↦ τ i ω) ω, (fun ω j ↦ ε j ω) ω) ^ 2) P := by
    have hsq := hmem.integrable_sq; rwa [hG_eq] at hsq
  refine (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (renewalSigma_le hτ_meas) (Measurable.of_comap_le le_rfl) (measurable_pi_iff.mpr hε_meas)
    (indep_comap_innov_renewal hτε)
    ((measurable_detRenewalSum a n).pow_const 2).stronglyMeasurable hint_sq).trans ?_
  filter_upwards with ω
  exact integral_detLinearSum_sq_eq ha hε_indep hε_ident hε_meas hε_mem hε_mean _ n

theorem condVariance_sampledLinearSum_ae_eq_mul_weightSqSum {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (n : ℕ) :
    Var[sampledLinearSum a ε τ n; P | renewalSigma τ] =ᵐ[P] fun ω ↦
      Var[ε 0; P] * sampledLinearWeightSqSum a τ n ω := by
  filter_upwards [condVariance_sampledLinearSum_ae_eq_sum_autocov ha hε_indep hε_ident hε_meas
    hε_mem hε_mean hτ_meas hτε n] with ω hω
  exact hω.trans (sampledLinearWeightSqSum_eq_sum_autocov ha Var[ε 0; P] τ n ω).symm

private lemma identDistrib_add_of_indepFun {α : Type*} [Add α] [MeasurableSpace α]
    [MeasurableAdd₂ α] {X₁ X₂ Y₁ Y₂ : Ω → α} (hX : IdentDistrib X₁ X₂ P P)
    (hY : IdentDistrib Y₁ Y₂ P P) (hi₁ : IndepFun X₁ Y₁ P) (hi₂ : IndepFun X₂ Y₂ P) :
    IdentDistrib (fun ω ↦ X₁ ω + Y₁ ω) (fun ω ↦ X₂ ω + Y₂ ω) P P := by
  refine ⟨hX.aemeasurable_fst.add hY.aemeasurable_fst,
    hX.aemeasurable_snd.add hY.aemeasurable_snd, ?_⟩
  have h1 : P.map (fun ω ↦ X₁ ω + Y₁ ω) =
      (P.map fun ω ↦ (X₁ ω, Y₁ ω)).map (fun p : α × α ↦ p.1 + p.2) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
      (hX.aemeasurable_fst.prodMk hY.aemeasurable_fst)).symm
  have h2 : P.map (fun ω ↦ X₂ ω + Y₂ ω) =
      (P.map fun ω ↦ (X₂ ω, Y₂ ω)).map (fun p : α × α ↦ p.1 + p.2) :=
    (AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable
      (hX.aemeasurable_snd.prodMk hY.aemeasurable_snd)).symm
  rw [h1, h2, hi₁.map_prod_eq_prod_map_map hX.aemeasurable_fst hY.aemeasurable_fst,
    hi₂.map_prod_eq_prod_map_map hX.aemeasurable_snd hY.aemeasurable_snd, hX.map_eq, hY.map_eq]

lemma identDistrib_sum_Ico_range {α : Type*} [AddCommMonoid α] [MeasurableSpace α]
    [MeasurableAdd₂ α] {τ : ℕ → Ω → α} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i : ℕ, Measurable (τ i))
    (l d : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ Finset.Ico l (l + d), τ i ω)
      (fun ω ↦ ∑ i ∈ Finset.range d, τ i ω) P P := by
  induction d with
  | zero => simp [IdentDistrib.refl measurable_const.aemeasurable]
  | succ d ih =>
    have h1 : (fun ω ↦ ∑ i ∈ Finset.Ico l (l + (d + 1)), τ i ω) =
        (fun ω ↦ (∑ i ∈ Finset.Ico l (l + d), τ i ω) + τ (l + d) ω) := by
      ext ω; rw [show l + (d + 1) = (l + d) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have h2 : (fun ω ↦ ∑ i ∈ Finset.range (d + 1), τ i ω) =
        (fun ω ↦ (∑ i ∈ Finset.range d, τ i ω) + τ d ω) := by
      ext ω; exact Finset.sum_range_succ _ _
    rw [h1, h2]
    have hi1 : IndepFun (fun ω ↦ ∑ i ∈ Finset.Ico l (l + d), τ i ω) (τ (l + d)) P := by
      have hm := (hτ_indep.indepFun_finset (Finset.Ico l (l + d)) {l + d} (by simp) hτ_meas).comp
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply ⟨l + d, Finset.mem_singleton_self _⟩)
      exact hm.congr (ae_of_all _ fun ω ↦ by
        simp only [Function.comp_def, Finset.sum_coe_sort (Finset.Ico l (l + d)) (fun x ↦ τ x ω)])
        (ae_of_all _ fun _ ↦ rfl)
    have hi2 : IndepFun (fun ω ↦ ∑ i ∈ Finset.range d, τ i ω) (τ d) P := by
      have hm := (hτ_indep.indepFun_finset (Finset.range d) {d} (by simp) hτ_meas).comp
        (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
        (measurable_pi_apply ⟨d, Finset.mem_singleton_self _⟩)
      exact hm.congr (ae_of_all _ fun ω ↦ by
        simp only [Function.comp_def, Finset.sum_coe_sort (Finset.range d) (fun x ↦ τ x ω)])
        (ae_of_all _ fun _ ↦ rfl)
    exact identDistrib_add_of_indepFun ih ((hτ_ident (l + d)).trans (hτ_ident d).symm) hi1 hi2

theorem variance_sampledLinearSum_eq_sum_sampledLinearAutocov {a : ℕ → ℝ}
    (ha : Summable (fun i : ℕ ↦ (a i) ^ 2)) {ε : ℤ → Ω → ℝ} {τ : ℕ → Ω → ℕ}
    (hε_indep : iIndepFun ε P) (hε_ident : ∀ j : ℤ, IdentDistrib (ε j) (ε 0) P P)
    (hε_meas : ∀ j : ℤ, Measurable (ε j)) (hε_mem : MemLp (ε 0) 2 P)
    (hε_mean : ∫ ω, ε 0 ω ∂P = 0) (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i : ℕ, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (hτε : IndepFun (fun ω i ↦ τ i ω) (fun ω j ↦ ε j ω) P) (n : ℕ) :
    Var[sampledLinearSum a ε τ n; P] =
      ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        sampledLinearAutocov P a Var[ε 0; P] τ ((k : ℤ) - (k' : ℤ)) := by
  have hmem := memLp_two_sampledLinearSum ha hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n
  have hce0 := condExp_sampledLinearSum_ae_eq_zero ha hε_indep hε_ident hε_meas hε_mem hε_mean
    hτ_meas hτε n
  have hmean : ∫ ω, sampledLinearSum a ε τ n ω ∂P = 0 := by
    rw [← integral_condExp (renewalSigma_le hτ_meas), integral_congr_ae hce0]; simp
  have hsq_eq : (fun ω ↦ sampledLinearSum a ε τ n ω ^ 2) =ᵐ[P] fun ω ↦
      (sampledLinearSum a ε τ n ω - P[sampledLinearSum a ε τ n | renewalSigma τ] ω) ^ 2 := by
    filter_upwards [hce0] with ω h0; rw [h0, Pi.zero_apply, sub_zero]
  rw [variance_eq_integral hmem.aemeasurable, hmean]
  simp_rw [sub_zero]
  rw [integral_congr_ae hsq_eq, ← integral_condExp (renewalSigma_le hτ_meas)]
  change ∫ ω, (Var[sampledLinearSum a ε τ n; P | renewalSigma τ]) ω ∂P = _
  rw [integral_congr_ae (condVariance_sampledLinearSum_ae_eq_sum_autocov
    ha hε_indep hε_ident hε_meas hε_mem hε_mean hτ_meas hτε n)]
  have hφ : Measurable (fun p : ℕ × ℕ ↦ linearAutocov a Var[ε 0; P] ((p.1 : ℤ) - (p.2 : ℤ))) :=
    Measurable.of_discrete
  have hint_kk : ∀ k ∈ Finset.range n, ∀ k' ∈ Finset.range n,
      Integrable (fun ω ↦ linearAutocov a Var[ε 0; P]
        ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))) P :=
    fun k _ k' _ ↦ Integrable.of_bound
      (hφ.comp ((Finset.measurable_sum (Finset.range (k + 1)) fun i _ ↦ hτ_meas i).prodMk
        (Finset.measurable_sum (Finset.range (k' + 1)) fun i _ ↦ hτ_meas i))).aestronglyMeasurable
      (linearAutocov a Var[ε 0; P] 0) (ae_of_all _ fun ω ↦ by
        simpa only [Real.norm_eq_abs] using abs_linearAutocov_le ha (variance_nonneg _ _) _)
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun k' hk' ↦ hint_kk k hk k' hk']
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum _ fun k' hk' ↦ hint_kk k hk k' hk']
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  have hpair : ∀ {u v : ℕ}, u ≤ v → ∫ ω, linearAutocov a Var[ε 0; P]
      ((linearRenewalTime τ (v + 1) ω : ℤ) - (linearRenewalTime τ (u + 1) ω : ℤ)) ∂P =
      sampledLinearAutocov P a Var[ε 0; P] τ ((v : ℤ) - (u : ℤ)) := fun {u v} huv ↦ by
    have hid := identDistrib_sum_Ico_range hτ_indep hτ_ident hτ_meas (u + 1) (v - u)
    have hdiff : (fun ω ↦ linearAutocov a Var[ε 0; P]
        ((linearRenewalTime τ (v + 1) ω : ℤ) - (linearRenewalTime τ (u + 1) ω : ℤ))) =
        (fun l : ℕ ↦ linearAutocov a Var[ε 0; P] (l : ℤ)) ∘
          fun ω ↦ ∑ i ∈ Finset.Ico (u + 1) ((u + 1) + (v - u)), τ i ω := by
      ext ω; simp only [Function.comp_def]; congr 1
      have hsub := linearRenewalTime_sub_eq_sum τ (by omega : u + 1 ≤ v + 1) ω
      have hle := linearRenewalTime_mono τ (by omega : u + 1 ≤ v + 1) ω
      rw [show (u + 1) + (v - u) = v + 1 by omega]; omega
    rw [hdiff, (hid.comp (u := fun l : ℕ ↦ linearAutocov a Var[ε 0; P] (l : ℤ))
      Measurable.of_discrete).integral_eq]
    simp only [sampledLinearAutocov, linearAutocov_apply, linearRenewalTime_apply,
      Function.comp_def, show ((v : ℤ) - u).natAbs = v - u by omega, Int.natAbs_natCast]
  rcases le_total k' k with hkk | hkk
  · exact hpair hkk
  · rw [← sampledLinearAutocov_neg, neg_sub, ← hpair hkk]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [← linearAutocov_neg, neg_sub])

lemma sum_sum_eq_fejer (g : ℤ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, g ((k : ℤ) - k') =
      ∑ j ∈ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1), ((n : ℝ) - |j|) * g j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    have hbij : ∀ (f : ℕ → ℤ) (a b : ℤ), (∀ k ∈ Finset.range (m + 1), f k ∈ Finset.Icc a b) →
        (∀ x ∈ Finset.range (m + 1), ∀ y ∈ Finset.range (m + 1), f x = f y → x = y) →
        (∀ j ∈ Finset.Icc a b, ∃ k, ∃ (_ : k ∈ Finset.range (m + 1)), f k = j) →
        ∑ k ∈ Finset.range (m + 1), g (f k) = ∑ j ∈ Finset.Icc a b, g j := fun f a b h1 h2 h3 ↦
      Finset.sum_bij (fun k _ ↦ f k) h1 h2 h3 (fun _ _ ↦ rfl)
    have hpos := hbij (fun k ↦ ((m + 1 : ℕ) : ℤ) - k) 1 (m + 1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨m + 1 - j.natAbs, Finset.mem_range.mpr (by omega), by omega⟩)
    have hneg := hbij (fun k ↦ (k : ℤ) - ((m + 1 : ℕ) : ℤ)) (-((m + 1 : ℕ) : ℤ)) (-1)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact ⟨m + 1 - j.natAbs, Finset.mem_range.mpr (by omega), by omega⟩)
    have hsplit : ∑ k ∈ Finset.range (m + 2), ∑ k' ∈ Finset.range (m + 2), g ((k : ℤ) - k') =
        (∑ k ∈ Finset.range (m + 1), ∑ k' ∈ Finset.range (m + 1), g ((k : ℤ) - k')) +
          ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1), g j := by
      rw [show Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1) = Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1) ∪
          insert 0 (Finset.Icc (1 : ℤ) (m + 1)) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy ↦ by
          simp only [Finset.mem_Icc, Finset.mem_insert] at hx hy; omega),
        Finset.sum_insert (by simp), ← hpos, ← hneg]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self]; ring
    have hpad : ∑ j ∈ Finset.Icc (-(m : ℤ)) m, (((m + 1 : ℕ) : ℝ) - |j|) * g j =
        ∑ j ∈ Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1), (((m + 1 : ℕ) : ℝ) - |j|) * g j := by
      rw [show Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1) = insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show (((m + 1 : ℕ) : ℝ) - ((|(-((m + 1 : ℕ) : ℤ))| : ℤ) : ℝ)) = 0 by
          rw [abs_neg, abs_of_nonneg (by positivity)]; push_cast; ring,
        show (((m + 1 : ℕ) : ℝ) - ((|((m + 1 : ℕ) : ℤ)| : ℤ) : ℝ)) = 0 by
          rw [abs_of_nonneg (by positivity)]; push_cast; ring]; simp
    change ∑ k ∈ Finset.range (m + 2), ∑ k' ∈ Finset.range (m + 2), g ((k : ℤ) - k') =
      ∑ j ∈ Finset.Icc (-(((m + 2 : ℕ) : ℤ) - 1)) (((m + 2 : ℕ) : ℤ) - 1),
        (((m + 2 : ℕ) : ℝ) - |j|) * g j
    rw [hsplit, ih, show Finset.Icc (-(((m + 1 : ℕ) : ℤ) - 1)) (((m + 1 : ℕ) : ℤ) - 1) =
        Finset.Icc (-(m : ℤ)) m by congr 1 <;> omega,
      show Finset.Icc (-(((m + 2 : ℕ) : ℤ) - 1)) (((m + 2 : ℕ) : ℤ) - 1) =
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) (m + 1) by congr 1 <;> omega,
      hpad, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring

end CondMoments
end RenewalSampling
end Papers.arxiv_2409_09498
