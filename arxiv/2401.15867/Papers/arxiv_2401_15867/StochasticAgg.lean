module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Heyang Gong, "An Information Aggregation Operator", arXiv:2401.15867 (v2),
https://arxiv.org/abs/2401.15867. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15867.InfoAggGroup
public import PaperLib.Probability.Copula.Multivariate.Sklar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Density

import PaperLib.Probability.Copula.Wasserstein

/-!
# Stochastic Aggregation for Distributions, Sklar's Theorem, and Random Variables

This module formalizes Section 1.1 and Section 2.1 of `arXiv:2401.15867v2`:
1. Bayesian posterior aggregation, multivariate Sklar existence, uniqueness under continuous
   marginal CDFs, and mixed-partial density factorization, together with the copula-based Bayesian
   posterior representation and its conditional-independence simplification.
2. Stochastic Aggregation $\cupplus$ (`stochAggDensity`, `stochAggMeasure`, `stochAggDiscrete`)
   for continuous probability densities and discrete probability distributions.
3. The $K$-fold Gaussian aggregation identity $N(0, 1)^{\cupplus K} = N(0, 1/K)$ via Mathlib's
   `gaussianPDFReal` and `gaussianReal`.
4. Stochastic Aggregation for random variables via `HasLaw` and `HasPDF`.

## Main declarations

* `Papers.arxiv_2401_15867.bayesPosterior`,
  `Papers.arxiv_2401_15867.copula_bayes_posterior_proportional`,
  `Papers.arxiv_2401_15867.copula_bayes_posterior_of_copula`,
  `Papers.arxiv_2401_15867.copula_bayes_posterior_indep_copula`,
  `Papers.arxiv_2401_15867.condIndep_bayes_posterior_eq_prod`: Bayesian posterior aggregation,
  copula-density posterior representation, and conditional-independence reduction.
* `Papers.arxiv_2401_15867.sklar_representation`,
  `Papers.arxiv_2401_15867.sklar_unique_of_continuous_cdfs`,
  `Papers.arxiv_2401_15867.sklar_density_factorization`,
  `Papers.arxiv_2401_15867.sklar_rv_representation`,
  `Papers.arxiv_2401_15867.sklar_rv_unique_of_continuous_cdfs`: multivariate Sklar existence,
  uniqueness for continuous marginal CDFs, and mixed-partial density factorization.
* `Papers.arxiv_2401_15867.stochAggDensity`, `Papers.arxiv_2401_15867.stochAggMeasure`,
  `Papers.arxiv_2401_15867.integral_stochAggDensity_eq_one`,
  `Papers.arxiv_2401_15867.isProbabilityMeasure_stochAggMeasure`,
  `Papers.arxiv_2401_15867.stochAggDiscrete`: continuous and discrete Stochastic Aggregation
  $\cupplus$.
* `Papers.arxiv_2401_15867.stochAggDensity_gaussianPDFReal_zero`,
  `Papers.arxiv_2401_15867.iterStochAggDensity_standardNormal`,
  `Papers.arxiv_2401_15867.kFoldNormalAgg_law`: $K$-fold standard normal aggregation yielding
  $N(0, 1/K)$.
* `Papers.arxiv_2401_15867.hasLaw_id_stochAggMeasure`,
  `Papers.arxiv_2401_15867.exists_stochAggRV`,
  `Papers.arxiv_2401_15867.exists_stochAggRV_same_space`:
  random-variable Stochastic Aggregation with `HasLaw` and `HasPDF`.

## Source correspondence

* Section 1.1 (`arXiv:2401.15867v2`, `main.tex`, lines 148–178):
  - Eq. `(1)`: `Papers.arxiv_2401_15867.bayesPosterior`.
  - Theorem 1.1 (Sklar's Theorem):
    `Papers.arxiv_2401_15867.sklar_representation`,
    `Papers.arxiv_2401_15867.sklar_unique_of_continuous_cdfs`,
    `Papers.arxiv_2401_15867.sklar_density_factorization`,
    `Papers.arxiv_2401_15867.sklar_rv_representation`,
    `Papers.arxiv_2401_15867.sklar_rv_unique_of_continuous_cdfs`.
  - Eqs. `(2)`–`(5)`:
    `Papers.arxiv_2401_15867.copula_bayes_posterior_proportional`,
    `Papers.arxiv_2401_15867.copula_bayes_posterior_of_copula`,
    `Papers.arxiv_2401_15867.copula_bayes_posterior_indep_copula`,
    `Papers.arxiv_2401_15867.condIndep_bayes_posterior_eq_prod`.
* Section 2.1 (`arXiv:2401.15867v2`, `main.tex`, lines 187–225):
  - Definition 2.1 (Stochastic Aggregation for Distributions):
    `Papers.arxiv_2401_15867.stochAggDensity`, `Papers.arxiv_2401_15867.stochAggMeasure`,
    `Papers.arxiv_2401_15867.integral_stochAggDensity_eq_one`,
    `Papers.arxiv_2401_15867.isProbabilityMeasure_stochAggMeasure`,
    `Papers.arxiv_2401_15867.stochAggDiscrete`.
  - Example 2.2 ($K$-fold Normal Aggregation):
    `Papers.arxiv_2401_15867.stochAggDensity_gaussianPDFReal_zero`,
    `Papers.arxiv_2401_15867.iterStochAggDensity_standardNormal`,
    `Papers.arxiv_2401_15867.kFoldNormalAgg_law`.
  - Definition 2.3 (Stochastic Aggregation for Random Variables):
    `Papers.arxiv_2401_15867.hasLaw_id_stochAggMeasure`,
    `Papers.arxiv_2401_15867.exists_stochAggRV`,
    `Papers.arxiv_2401_15867.exists_stochAggRV_same_space`.

## Formalization Notes

* `sklar_density_factorization` makes explicit the neighborhood mixed-partial differentiability
  of `C.cdf` (alongside marginal CDF derivatives), and `copula_bayes_posterior_of_copula` /
  `copula_bayes_posterior_indep_copula` also assume the interior unit-interval condition
  `F i u ∈ (0, 1)` required for `iterPartial` to represent a genuine copula density without
  boundary `deriv` degeneracy.
* `copula_bayes_posterior_proportional` and `copula_bayes_posterior_of_copula` retain the exact
  `1 / prior u ^ (n - 1)` factor for general full-support priors, recovering Eq. `(4)` when
  `prior = uniformPosProbDist U`.
* `IsStochAggRV` requires `AEMeasurable p₁ μ ∧ AEMeasurable p₂ μ` so that `μ.withDensity`
  genuinely characterizes `p₁` and `p₂` as Radon–Nikodym densities.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2401_15867

/-! ### 1. Bayesian Aggregation, Sklar's Theorem, and Copula Reduction -/

section BayesAndSklar

/-- Bayesian posterior distribution $p^*(u) = p(u) L(u) / \sum_{v \in U} p(v) L(v)$ given a
finite prior `prior : ProbDist U` and nonnegative likelihood `L : U → ℝ` with positive marginal
likelihood. -/
@[expose]
noncomputable def bayesPosterior {U : Type*} [Fintype U] (prior : ProbDist U) (L : U → ℝ)
    (hL : ∀ u, 0 ≤ L u) (hpos : 0 < ∑ u, prior.1 u * L u) : ProbDist U :=
  ⟨fun u ↦ (prior.1 u * L u) / ∑ v, prior.1 v * L v,
    ProbabilityTheory.isProbDist_iff.mpr
      ⟨fun u ↦ div_nonneg (mul_nonneg (prior.nonneg u) (hL u)) hpos.le,
        by rw [← Finset.sum_div, div_self hpos.ne']⟩⟩

/-- Pointwise formula for `bayesPosterior`. -/
@[simp]
theorem bayesPosterior_apply {U : Type*} [Fintype U] (prior : ProbDist U) (L : U → ℝ)
    (hL : ∀ u, 0 ≤ L u) (hpos : 0 < ∑ u, prior.1 u * L u) (u : U) :
    (bayesPosterior prior L hL hpos).1 u = (prior.1 u * L u) / ∑ v, prior.1 v * L v :=
  rfl

/-- **Sklar's existence theorem** on `Fin n → ℝ`: every Borel probability measure `μ` admits an
`n`-copula `C` representing `multivariateJointCdf μ` via its univariate marginal CDFs. -/
theorem sklar_representation {n : ℕ} (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    ∃ C : MultivariateCopula n, ∀ u : Fin n → ℝ,
      multivariateJointCdf μ u = C (fun i ↦ cdfUnit (marginal μ i) (u i)) :=
  exists_multivariateCopula_jointCdf μ

/-- **Sklar's representation and uniqueness theorem** under continuous marginal CDFs: if every
marginal CDF `cdf (marginal μ i)` is continuous on `ℝ`, then there exists a unique `n`-copula `C`
representing `multivariateJointCdf μ` via `cdfUnit (marginal μ i)`. -/
theorem sklar_unique_of_continuous_cdfs {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hcont : ∀ i : Fin n, Continuous (cdf (marginal μ i))) :
    ∃! C : MultivariateCopula n, ∀ u : Fin n → ℝ,
      multivariateJointCdf μ u = C (fun i ↦ cdfUnit (marginal μ i) (u i)) := by
  have hnull : ∀ i : Fin n, NullSingletonClass (marginal μ i) :=
    fun i ↦ nullSingletonClass_of_continuous_cdf (hcont i)
  exact existsUnique_multivariateCopula_jointCdf μ

/-- **Mixed-partial copula density factorization**: when `multivariateJointCdf μ` is represented by
an `n`-copula `C`, each marginal CDF has derivative `f i (u i)` at `u i`, and `C.cdf` admits
iterated mixed partial derivatives near `fun i ↦ cdf (marginal μ i) (u i)`, the mixed partial
density of `μ` equals `iterPartial n C.cdf (fun i ↦ cdf (marginal μ i) (u i)) * ∏ i, f i (u i)`. -/
theorem sklar_density_factorization {n : ℕ} (μ : Measure (Fin n → ℝ))
    (C : MultivariateCopula n) (f : Fin n → ℝ → ℝ) (u : Fin n → ℝ)
    (hrep : ∀ z : Fin n → ℝ, multivariateJointCdf μ z = C.cdf (fun i ↦ cdf (marginal μ i) (z i)))
    (hf : ∀ i : Fin n, HasDerivAt (cdf (marginal μ i)) (f i (u i)) (u i))
    (hC : ∀ (k : ℕ) (hk : k < n),
      ∀ᶠ w in 𝓝 (fun i ↦ cdf (marginal μ i) (u i)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k C.cdf (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) C.cdf w) (w ⟨k, hk⟩)) :
    iterPartial n (multivariateJointCdf μ) u =
      iterPartial n C.cdf (fun i ↦ cdf (marginal μ i) (u i)) * ∏ i : Fin n, f i (u i) :=
  iterPartial_multivariateJointCdf_of_copula μ C f u hrep hf hC

/-- **Sklar's existence theorem for random variables** on `(Ω, P)`. -/
theorem sklar_rv_representation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i)) :
    ∃ C : MultivariateCopula n, ∀ u : Fin n → ℝ,
      rvJointCdf P X u = C (fun i ↦ cdfUnit (P.map (X i)) (u i)) :=
  ⟨rvSklarCopula P X hX, rvJointCdf_eq_rvSklarCopula P X hX⟩

/-- **Sklar's representation and uniqueness theorem for random variables** under continuous
marginal CDFs on `(Ω, P)`. -/
theorem sklar_rv_unique_of_continuous_cdfs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hcont : ∀ i : Fin n, Continuous (cdf (P.map (X i)))) :
    ∃! C : MultivariateCopula n, ∀ u : Fin n → ℝ,
      rvJointCdf P X u = C (fun i ↦ cdfUnit (P.map (X i)) (u i)) := by
  have hnull : ∀ i : Fin n, NullSingletonClass (P.map (X i)) :=
    fun i ↦ nullSingletonClass_of_continuous_cdf (hcont i)
  exact existsUnique_rvSklarCopula P X hX

/-- **Copula-based Bayesian posterior proportionality**: when each individual posterior
$f_i(u) = p(u \mid e_i) = p(u) L_i(u) / Z_i$ comes from prior $p(u) > 0$ and the joint likelihood
factors via copula density $c_{\mathrm{surv}}(u)$ as
$L_{\mathrm{joint}}(u) = c_{\mathrm{surv}}(u) \prod_{i=1}^n L_i(u)$, the joint posterior
$p^*(u) = p(u \mid e_1, \dots, e_n)$ is proportional to
$c_{\mathrm{surv}}(u) \bigl(\prod_{i=1}^n f_i(u)\bigr) / p(u)^{n - 1}$, and when $p$ is uniform on
$U$, directly proportional to $c_{\mathrm{surv}}(u) \prod_{i=1}^n f_i(u)$. -/
theorem copula_bayes_posterior_proportional {U : Type*} [Fintype U] [Nonempty U] {n : ℕ}
    (hn : 0 < n) (prior : PosProbDist U) (L : Fin n → U → ℝ) (hL : ∀ i u, 0 ≤ L i u)
    (Z : Fin n → ℝ) (hZ : ∀ i, 0 < Z i) (f : Fin n → U → ℝ)
    (hf : ∀ i u, f i u = prior.1 u * L i u / Z i)
    (cSurv : U → ℝ) (hc : ∀ u, 0 ≤ cSurv u)
    (hjoint_pos : 0 < ∑ u, prior.1 u * (cSurv u * ∏ i : Fin n, L i u)) :
    let Ljoint : U → ℝ := fun u ↦ cSurv u * ∏ i : Fin n, L i u
    let pStar := bayesPosterior (prior : ProbDist U) Ljoint
      (fun u ↦ mul_nonneg (hc u) (Finset.prod_nonneg fun i _ ↦ hL i u)) hjoint_pos
    (∀ u, pStar.1 u =
      ((∏ i : Fin n, Z i) / ∑ v, prior.1 v * Ljoint v) *
        (cSurv u * (∏ i : Fin n, f i u) / prior.1 u ^ (n - 1))) ∧
    (prior = uniformPosProbDist U →
      ∀ u, pStar.1 u =
        (((∏ i : Fin n, Z i) * (Fintype.card U : ℝ) ^ (n - 1)) /
          ∑ v, prior.1 v * Ljoint v) *
          (cSurv u * ∏ i : Fin n, f i u)) := by
  intro Ljoint pStar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hprod_f : ∀ u, ∏ i : Fin (m + 1), f i u =
      (prior.1 u ^ (m + 1) * ∏ i : Fin (m + 1), L i u) / ∏ i : Fin (m + 1), Z i := fun u ↦ by
    simp_rw [hf, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hmain : ∀ u, pStar.1 u =
      ((∏ i : Fin (m + 1), Z i) / ∑ v, prior.1 v * Ljoint v) *
        (cSurv u * (∏ i : Fin (m + 1), f i u) / prior.1 u ^ ((m + 1) - 1)) := by
    intro u
    dsimp [pStar, bayesPosterior]
    rw [hprod_f u]
    have hp_pos : 0 < prior.1 u := prior.pos u
    have hZ_pos : 0 < ∏ i : Fin (m + 1), Z i := Finset.prod_pos fun i _ ↦ hZ i
    have hdenom_ne : (∑ v, prior.1 v * Ljoint v) ≠ 0 := hjoint_pos.ne'
    have hZ_ne : (∏ i : Fin (m + 1), Z i) ≠ 0 := hZ_pos.ne'
    have hp_ne : prior.1 u ≠ 0 := hp_pos.ne'
    simp only [pow_succ', Ljoint]
    field_simp
  refine ⟨hmain, fun hunif u ↦ ?_⟩
  rw [hmain u, hunif]
  simp only [uniformPosProbDist_apply, one_div, inv_pow, div_inv_eq_mul]
  ring

/-- **Copula-density Bayesian posterior representation**: for an `n`-copula
`C : MultivariateCopula n` (`0 < n`) and unit-interval marginal evaluations
`F : Fin n → U → unitInterval` with nonnegative mixed-partial copula density
`cSurv u = iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ))` and individual posteriors
`f i u = prior u * L i u / Z i`, the joint posterior under
`Ljoint u = cSurv u * ∏ i, L i u` is proportional to
`cSurv u * (∏ i, f i u) / prior u ^ (n - 1)`, and when `prior` is uniform on `U`, directly
proportional to `iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ)) * ∏ i, f i u`. -/
theorem copula_bayes_posterior_of_copula {U : Type*} [Fintype U] [Nonempty U] {n : ℕ}
    (hn : 0 < n) (prior : PosProbDist U) (C : MultivariateCopula n)
    (F : Fin n → U → unitInterval)
    (_hF : ∀ i u, (F i u : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (_hC : ∀ u (k : ℕ) (hk : k < n),
      ∀ᶠ w in 𝓝 (fun i ↦ 1 - (F i u : ℝ)),
        HasDerivAt (fun t : ℝ ↦ iterPartial k C.cdf (Function.update w ⟨k, hk⟩ t))
          (iterPartial (k + 1) C.cdf w) (w ⟨k, hk⟩))
    (hc : ∀ u, 0 ≤ iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ)))
    (L : Fin n → U → ℝ) (hL : ∀ i u, 0 ≤ L i u)
    (Z : Fin n → ℝ) (hZ : ∀ i, 0 < Z i) (f : Fin n → U → ℝ)
    (hf : ∀ i u, f i u = prior.1 u * L i u / Z i)
    (hjoint_pos : 0 < ∑ u,
      prior.1 u * (iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ)) * ∏ i : Fin n, L i u)) :
    let cSurv : U → ℝ := fun u ↦ iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ))
    let Ljoint : U → ℝ := fun u ↦ cSurv u * ∏ i : Fin n, L i u
    let pStar := bayesPosterior (prior : ProbDist U) Ljoint
      (fun u ↦ mul_nonneg (hc u) (Finset.prod_nonneg fun i _ ↦ hL i u)) hjoint_pos
    (∀ u, pStar.1 u =
      ((∏ i : Fin n, Z i) / ∑ v, prior.1 v * Ljoint v) *
        (cSurv u * (∏ i : Fin n, f i u) / prior.1 u ^ (n - 1))) ∧
    (prior = uniformPosProbDist U →
      ∀ u, pStar.1 u =
        (((∏ i : Fin n, Z i) * (Fintype.card U : ℝ) ^ (n - 1)) /
          ∑ v, prior.1 v * Ljoint v) *
          (cSurv u * ∏ i : Fin n, f i u)) :=
  copula_bayes_posterior_proportional hn prior L hL Z hZ f hf
    (fun u ↦ iterPartial n C.cdf (fun i ↦ 1 - (F i u : ℝ))) hc hjoint_pos

private lemma iterPartial_indep_cdf_prefix {d : ℕ} (k : ℕ) (hkd : k ≤ d)
    (w : Fin d → ℝ) (hw : ∀ i : Fin d, w i ∈ Set.Ioo (0 : ℝ) 1) :
    iterPartial k (MultivariateCopula.indep d).cdf w =
      ∏ j : Fin d, if j.val < k then 1 else w j := by
  induction k generalizing w with
  | zero =>
    rw [iterPartial_zero, MultivariateCopula.cdf_def, MultivariateCopula.indep_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self (hw j)))
  | succ k ih =>
    have hk : k < d := hkd
    let idx : Fin d := ⟨k, hk⟩
    have hev : (fun t : ℝ ↦
        iterPartial k (MultivariateCopula.indep d).cdf (Function.update w idx t)) =ᶠ[
        𝓝 (w idx)]
        fun t : ℝ ↦ t * ∏ j ∈ Finset.univ.erase idx, if j.val < k then 1 else w j := by
      filter_upwards [isOpen_Ioo.mem_nhds (hw idx)] with t ht
      have hwt : ∀ i : Fin d, Function.update w idx t i ∈ Set.Ioo (0 : ℝ) 1 := by
        intro i
        rcases eq_or_ne i idx with rfl | hi
        · simpa using ht
        · simpa [Function.update_of_ne hi] using hw i
      rw [ih (Nat.le_of_succ_le hkd) (Function.update w idx t) hwt,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have hidx_not : ¬ idx.val < k := Nat.lt_irrefl k
      simp only [idx, hidx_not, ↓reduceIte, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hderiv : HasDerivAt
        (fun t : ℝ ↦ t * ∏ j ∈ Finset.univ.erase idx, if j.val < k then 1 else w j)
        (1 * ∏ j ∈ Finset.univ.erase idx, if j.val < k then 1 else w j) (w idx) :=
      (hasDerivAt_id (w idx)).mul_const _
    rw [iterPartial_succ_of_lt k hk, (hderiv.congr_of_eventuallyEq hev).deriv, one_mul,
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin d ↦ if j.val < k + 1 then 1 else w j)
        (Finset.mem_univ idx)]
    have hidx_lt : idx.val < k + 1 := Nat.lt_succ_self k
    simp only [idx, hidx_lt, ↓reduceIte, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j.val ≠ k := fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)
    have hiff : j.val < k + 1 ↔ j.val < k := by omega
    simp [hiff]

/-- **Conditional-independence reduction**: when the dependence copula is the independence copula
($c_{\mathrm{surv}} \equiv 1$, i.e., $L_{\mathrm{joint}}(u) = \prod_{i=1}^n L_i(u)$) and the prior
is uniform on $U$, the joint Bayesian posterior reduces to the normalized product of the individual
posteriors $f_i(u) = p(u \mid e_i)$:
$$p^*(u) = \frac{\prod_{i=1}^n f_i(u)}{\sum_{v \in U} \prod_{i=1}^n f_i(v)}.$$ -/
theorem condIndep_bayes_posterior_eq_prod {U : Type*} [Fintype U] [Nonempty U] {n : ℕ}
    (hn : 0 < n) (L : Fin n → U → ℝ) (hL : ∀ i u, 0 ≤ L i u)
    (Z : Fin n → ℝ) (hZ : ∀ i, 0 < Z i) (f : Fin n → U → ℝ)
    (hf : ∀ i u, f i u = (uniformProbDist U).1 u * L i u / Z i)
    (hjoint_pos : 0 < ∑ u, (uniformProbDist U).1 u * ∏ i : Fin n, L i u) (u : U) :
    let Ljoint : U → ℝ := fun v ↦ ∏ i : Fin n, L i v
    let pStar := bayesPosterior (uniformProbDist U) Ljoint
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hL i v) hjoint_pos
    pStar.1 u = (∏ i : Fin n, f i u) / ∑ v, ∏ i : Fin n, f i v := by
  intro Ljoint pStar
  have hcb := copula_bayes_posterior_proportional hn (uniformPosProbDist U) L hL Z hZ f hf
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (by simpa [Ljoint] using hjoint_pos)
  have hunif_eq : ((uniformPosProbDist U : PosProbDist U) : ProbDist U) = uniformProbDist U :=
    rfl
  have hformula : ∀ v, pStar.1 v =
      (((∏ i : Fin n, Z i) * (Fintype.card U : ℝ) ^ (n - 1)) /
        ∑ w, (uniformProbDist U).1 w * (1 * Ljoint w)) *
        (1 * ∏ i : Fin n, f i v) := by
    intro v
    simpa [pStar, Ljoint, hunif_eq] using hcb.2 rfl v
  set C : ℝ := ((∏ i : Fin n, Z i) * (Fintype.card U : ℝ) ^ (n - 1)) /
    ∑ w, (uniformProbDist U).1 w * (1 * Ljoint w)
  have hC_pos : 0 < C := by
    have hcard_pos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
    have hZ_pos : 0 < ∏ i : Fin n, Z i := Finset.prod_pos fun i _ ↦ hZ i
    have hsum_pos : 0 < ∑ w, (uniformProbDist U).1 w * (1 * Ljoint w) := by
      simpa [Ljoint] using hjoint_pos
    dsimp [C]
    positivity
  have hsum_eq : ∑ v, ∏ i : Fin n, f i v = C⁻¹ := by
    have h1 : (1 : ℝ) = ∑ v, pStar.1 v := pStar.sum_eq_one.symm
    have h2 : ∑ v, pStar.1 v = C * ∑ v, ∏ i : Fin n, f i v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hformula v, one_mul]
    rw [h2] at h1
    field_simp [hC_pos.ne']
    linarith
  rw [hformula u, one_mul, hsum_eq, div_inv_eq_mul, mul_comm]

/-- **Independence-copula specialization of copula-density Bayesian updating**: when the
dependence structure is `MultivariateCopula.indep n` at interior coordinates
`F i u ∈ (0, 1)` and the prior is uniform on `U`, `copula_bayes_posterior_of_copula` reduces
identically to the normalized product `(∏ i, f i u) / ∑ v, ∏ i, f i v`. -/
theorem copula_bayes_posterior_indep_copula {U : Type*} [Fintype U] [Nonempty U] {n : ℕ}
    (hn : 0 < n) (F : Fin n → U → unitInterval)
    (hF : ∀ i u, (F i u : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (L : Fin n → U → ℝ) (hL : ∀ i u, 0 ≤ L i u)
    (Z : Fin n → ℝ) (hZ : ∀ i, 0 < Z i) (f : Fin n → U → ℝ)
    (hf : ∀ i u, f i u = (uniformProbDist U).1 u * L i u / Z i)
    (hjoint_pos : 0 < ∑ u, (uniformProbDist U).1 u *
      (iterPartial n (MultivariateCopula.indep n).cdf (fun i ↦ 1 - (F i u : ℝ)) *
        ∏ i : Fin n, L i u)) (u : U) :
    let cSurv : U → ℝ := fun v ↦
      iterPartial n (MultivariateCopula.indep n).cdf (fun i ↦ 1 - (F i v : ℝ))
    let Ljoint : U → ℝ := fun v ↦ cSurv v * ∏ i : Fin n, L i v
    let pStar := bayesPosterior (uniformProbDist U) Ljoint
      (fun v ↦ by
        have hc1 : cSurv v = 1 := by
          rw [show cSurv v = iterPartial n (MultivariateCopula.indep n).cdf
            (fun i ↦ 1 - (F i v : ℝ)) from rfl,
            iterPartial_indep_cdf_prefix n le_rfl _ fun i ↦
              ⟨sub_pos.mpr (hF i v).2, sub_lt_self 1 (hF i v).1⟩]
          simp
        dsimp [Ljoint]
        rw [hc1, one_mul]
        exact Finset.prod_nonneg fun i _ ↦ hL i v) hjoint_pos
    pStar.1 u = (∏ i : Fin n, f i u) / ∑ v, ∏ i : Fin n, f i v := by
  intro cSurv Ljoint pStar
  have hc1 : ∀ v, cSurv v = 1 := fun v ↦ by
    rw [show cSurv v = iterPartial n (MultivariateCopula.indep n).cdf
      (fun i ↦ 1 - (F i v : ℝ)) from rfl,
      iterPartial_indep_cdf_prefix n le_rfl _ fun i ↦
        ⟨sub_pos.mpr (hF i v).2, sub_lt_self 1 (hF i v).1⟩]
    simp
  have hLjoint_eq : Ljoint = fun v ↦ ∏ i : Fin n, L i v := by
    ext v
    simp [Ljoint, hc1 v]
  have hjoint_pos' : 0 < ∑ v, (uniformProbDist U).1 v * ∏ i : Fin n, L i v := by
    simpa [cSurv, hc1] using hjoint_pos
  have hpStar_eq : pStar = bayesPosterior (uniformProbDist U) (fun v ↦ ∏ i : Fin n, L i v)
      (fun v ↦ Finset.prod_nonneg fun i _ ↦ hL i v) hjoint_pos' := by
    ext v
    simp only [pStar, bayesPosterior_apply, hLjoint_eq]
  rw [hpStar_eq]
  exact condIndep_bayes_posterior_eq_prod hn L hL Z hZ f hf hjoint_pos' u

end BayesAndSklar

/-! ### 2. Continuous and Discrete Stochastic Aggregation (`∪plus`) -/

section StochasticAggregationDefs

/-- **Stochastic Aggregation of probability densities** $p_1, p_2 : X \to \mathbb{R}$ with
respect to a reference measure $\mu$:
$$(p_1 \cupplus p_2)(x) = \frac{p_1(x) p_2(x)}{\int_X p_1(y) p_2(y) \, d\mu(y)}.$$ -/
@[expose]
noncomputable def stochAggDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p₁ p₂ : X → ℝ) (x : X) : ℝ :=
  (p₁ x * p₂ x) / ∫ y, p₁ y * p₂ y ∂μ

/-- Definitional unfolding of `stochAggDensity`. -/
theorem stochAggDensity_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p₁ p₂ : X → ℝ) (x : X) :
    stochAggDensity μ p₁ p₂ x = (p₁ x * p₂ x) / ∫ y, p₁ y * p₂ y ∂μ :=
  rfl

/-- Pointwise nonnegativity of `stochAggDensity` when `p₁` and `p₂` are nonnegative. -/
theorem stochAggDensity_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₁ p₂ : X → ℝ} (h₁ : ∀ x, 0 ≤ p₁ x) (h₂ : ∀ x, 0 ≤ p₂ x) (x : X) :
    0 ≤ stochAggDensity μ p₁ p₂ x := by
  rw [stochAggDensity_def]
  exact div_nonneg (mul_nonneg (h₁ x) (h₂ x))
    (integral_nonneg fun y ↦ mul_nonneg (h₁ y) (h₂ y))

/-- Normalization identity: when `p₁ * p₂` has strictly positive `μ`-integral,
`stochAggDensity μ p₁ p₂` integrates to `1` against `μ`. -/
theorem integral_stochAggDensity_eq_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₁ p₂ : X → ℝ} (hpos : 0 < ∫ y, p₁ y * p₂ y ∂μ) :
    ∫ x, stochAggDensity μ p₁ p₂ x ∂μ = 1 := by
  simp_rw [stochAggDensity_def, div_eq_mul_inv, integral_mul_const]
  exact mul_inv_cancel₀ hpos.ne'

/-- **Stochastic Aggregation of continuous probability measures**: the measure
$\mu \cdot \mathrm{ofReal}(p_1 \cupplus p_2)$ on `X`. -/
@[expose]
noncomputable def stochAggMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p₁ p₂ : X → ℝ) : Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x))

/-- Definitional unfolding of `stochAggMeasure`. -/
theorem stochAggMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p₁ p₂ : X → ℝ) :
    stochAggMeasure μ p₁ p₂ =
      μ.withDensity (fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x)) :=
  rfl

/-- `stochAggMeasure μ p₁ p₂` is a genuine probability measure whenever `p₁` and `p₂` are
`μ`-a.e. nonnegative, `p₁ * p₂` is `μ`-integrable, and `0 < ∫ y, p₁ y * p₂ y ∂μ`. -/
theorem isProbabilityMeasure_stochAggMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {p₁ p₂ : X → ℝ} (h₁ : 0 ≤ᵐ[μ] p₁) (h₂ : 0 ≤ᵐ[μ] p₂)
    (hint : Integrable (fun y ↦ p₁ y * p₂ y) μ) (hpos : 0 < ∫ y, p₁ y * p₂ y ∂μ) :
    IsProbabilityMeasure (stochAggMeasure μ p₁ p₂) := by
  refine ⟨?_⟩
  rw [stochAggMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hae_nn : 0 ≤ᵐ[μ] stochAggDensity μ p₁ p₂ := by
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    exact div_nonneg (mul_nonneg hx₁ hx₂) hpos.le
  have hint_dens : Integrable (stochAggDensity μ p₁ p₂) μ :=
    hint.div_const (∫ y, p₁ y * p₂ y ∂μ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_dens hae_nn,
    integral_stochAggDensity_eq_one μ hpos, ENNReal.ofReal_one]

/-- **Discrete Stochastic Aggregation**: for finite probability distributions `p₁, p₂ : ProbDist U`
with strictly positive overlap `0 < ∑ x, p₁ x * p₂ x`, returns their normalized product
distribution in `ProbDist U`. -/
@[expose]
noncomputable def stochAggDiscrete {U : Type*} [Fintype U] (p₁ p₂ : ProbDist U)
    (hpos : 0 < ∑ x, p₁.1 x * p₂.1 x) : ProbDist U :=
  ⟨fun x ↦ (p₁.1 x * p₂.1 x) / ∑ y, p₁.1 y * p₂.1 y,
    isProbDist_mul_div_overlap hpos⟩

/-- Pointwise evaluation of `stochAggDiscrete`. -/
@[simp]
theorem stochAggDiscrete_apply {U : Type*} [Fintype U] (p₁ p₂ : ProbDist U)
    (hpos : 0 < ∑ x, p₁.1 x * p₂.1 x) (x : U) :
    (stochAggDiscrete p₁ p₂ hpos).1 x = (p₁.1 x * p₂.1 x) / ∑ y, p₁.1 y * p₂.1 y :=
  rfl

/-- Agreement between `stochAggDiscrete` and `infoAgg`. -/
theorem stochAggDiscrete_eq_infoAgg {U : Type*} [Fintype U] [Nonempty U] (p₁ p₂ : ProbDist U)
    (hpos : 0 < ∑ x, p₁.1 x * p₂.1 x) :
    stochAggDiscrete p₁ p₂ hpos = infoAgg p₁ p₂ := by
  ext x
  rw [stochAggDiscrete_apply, infoAgg_apply_of_overlap_pos hpos x, overlapMass_def]

end StochasticAggregationDefs

/-! ### 3. Example 2.2: K-Fold Standard Normal Aggregation -/

section NormalAggregationExample

/-- Algebraic product identity for centered Gaussian PDFs:
$$\phi_{0, v_1}(x) \phi_{0, v_2}(x) =
  \frac{1}{\sqrt{2\pi(v_1 + v_2)}} \, \phi_{0, \frac{v_1 v_2}{v_1 + v_2}}(x).$$ -/
theorem gaussianPDFReal_zero_mul (v₁ v₂ : ℝ≥0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v₁ x * gaussianPDFReal 0 v₂ x =
      (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ *
        gaussianPDFReal 0 ⟨((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂), by positivity⟩ x := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  simp only [gaussianPDFReal, sub_zero]
  have hsqrt :
      (√(2 * π * (v₁ : ℝ)))⁻¹ * (√(2 * π * (v₂ : ℝ)))⁻¹ =
        (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ *
          (√(2 * π * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    field_simp
  have hexp :
      rexp (-x ^ 2 / (2 * (v₁ : ℝ))) * rexp (-x ^ 2 / (2 * (v₂ : ℝ))) =
        rexp (-x ^ 2 / (2 * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (√(2 * π * (v₁ : ℝ)))⁻¹ * rexp (-x ^ 2 / (2 * (v₁ : ℝ))) *
        ((√(2 * π * (v₂ : ℝ)))⁻¹ * rexp (-x ^ 2 / (2 * (v₂ : ℝ))))
      = ((√(2 * π * (v₁ : ℝ)))⁻¹ * (√(2 * π * (v₂ : ℝ)))⁻¹) *
          (rexp (-x ^ 2 / (2 * (v₁ : ℝ))) * rexp (-x ^ 2 / (2 * (v₂ : ℝ)))) := by ring
    _ = ((√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ *
          (√(2 * π * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂))))⁻¹) *
          rexp (-x ^ 2 / (2 * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂)))) := by rw [hsqrt, hexp]
    _ = (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ *
          ((√(2 * π * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂))))⁻¹ *
            rexp (-x ^ 2 / (2 * (((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂))))) := by ring

/-- Exact overlap integral of two centered Gaussian PDFs with nonzero variances `v₁, v₂`. -/
theorem integral_gaussianPDFReal_zero_mul (v₁ v₂ : ℝ≥0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∫ x, gaussianPDFReal 0 v₁ x * gaussianPDFReal 0 v₂ x =
      (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  let v' : ℝ≥0 := ⟨((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂), by positivity⟩
  have hv'_pos : (0 : ℝ) < v' := div_pos (mul_pos hv₁' hv₂') (by positivity)
  have hv' : v' ≠ 0 := NNReal.coe_ne_zero.mp hv'_pos.ne'
  have hfun : (fun x ↦ gaussianPDFReal 0 v₁ x * gaussianPDFReal 0 v₂ x) =
      fun x ↦ (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ * gaussianPDFReal 0 v' x :=
    funext (gaussianPDFReal_zero_mul v₁ v₂ hv₁ hv₂)
  rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv', mul_one]

/-- Aggregating two centered Gaussian densities `N(0, v₁)` and `N(0, v₂)` produces the centered
Gaussian density `N(0, (v₁ * v₂) / (v₁ + v₂))`. -/
theorem stochAggDensity_gaussianPDFReal_zero (v₁ v₂ : ℝ≥0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    stochAggDensity volume (gaussianPDFReal 0 v₁) (gaussianPDFReal 0 v₂) =
      gaussianPDFReal 0 ⟨((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂), by positivity⟩ := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hsqrt_ne : (√(2 * π * ((v₁ : ℝ) + v₂)))⁻¹ ≠ 0 := by positivity
  ext x
  rw [stochAggDensity_def, gaussianPDFReal_zero_mul v₁ v₂ hv₁ hv₂ x,
    integral_gaussianPDFReal_zero_mul v₁ v₂ hv₁ hv₂, mul_div_cancel_left₀ _ hsqrt_ne]

/-- Aggregating two centered Gaussian distributions `N(0, v₁)` and `N(0, v₂)` as probability
measures yields `gaussianReal 0 ((v₁ * v₂) / (v₁ + v₂))`. -/
theorem stochAggMeasure_gaussianReal_zero (v₁ v₂ : ℝ≥0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    stochAggMeasure volume (gaussianPDFReal 0 v₁) (gaussianPDFReal 0 v₂) =
      gaussianReal 0 ⟨((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂), by positivity⟩ := by
  have hv₁' : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂' : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  let v' : ℝ≥0 := ⟨((v₁ : ℝ) * v₂) / ((v₁ : ℝ) + v₂), by positivity⟩
  have hv'_pos : (0 : ℝ) < v' := div_pos (mul_pos hv₁' hv₂') (by positivity)
  have hv' : v' ≠ 0 := NNReal.coe_ne_zero.mp hv'_pos.ne'
  rw [stochAggMeasure_def, stochAggDensity_gaussianPDFReal_zero v₁ v₂ hv₁ hv₂,
    gaussianReal_of_var_ne_zero 0 hv', gaussianPDF_def]

/-- Iterated `k + 1`-fold Stochastic Aggregation of a density `p` with respect to `μ`:
`iterStochAggDensity μ p 0 = p`,
`iterStochAggDensity μ p (k + 1) = p ∪plus iterStochAggDensity μ p k`. -/
@[expose]
noncomputable def iterStochAggDensity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) : ℕ → X → ℝ
  | 0 => p
  | k + 1 => stochAggDensity μ p (iterStochAggDensity μ p k)

/-- Zero-step unfolding of `iterStochAggDensity`. -/
@[simp]
theorem iterStochAggDensity_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : X → ℝ) :
    iterStochAggDensity μ p 0 = p :=
  rfl

/-- Successor unfolding of `iterStochAggDensity`. -/
@[simp]
theorem iterStochAggDensity_succ {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → ℝ) (k : ℕ) :
    iterStochAggDensity μ p (k + 1) = stochAggDensity μ p (iterStochAggDensity μ p k) :=
  rfl

/-- `(k + 1)`-fold Stochastic Aggregation of the standard normal density `N(0, 1)` equals the
centered normal density `N(0, 1 / (k + 1))`. -/
theorem iterStochAggDensity_standardNormal (k : ℕ) :
    iterStochAggDensity volume (gaussianPDFReal 0 1) k =
      gaussianPDFReal 0 ⟨1 / ((k : ℝ) + 1), by positivity⟩ := by
  induction k with
  | zero =>
    rw [iterStochAggDensity_zero,
      show (⟨1 / (((0 : ℕ) : ℝ) + 1), by positivity⟩ : ℝ≥0) = 1 from Subtype.ext (by simp)]
    rfl
  | succ k ih =>
    rw [iterStochAggDensity_succ, ih]
    let vk : ℝ≥0 := ⟨1 / ((k : ℝ) + 1), by positivity⟩
    have hvk_pos : (0 : ℝ) < vk := one_div_pos.mpr (by positivity)
    have hvk_ne : (vk : ℝ) ≠ 0 := hvk_pos.ne'
    have hvk : vk ≠ 0 := NNReal.coe_ne_zero.mp hvk_ne
    rw [stochAggDensity_gaussianPDFReal_zero 1 vk one_ne_zero hvk]
    have hvar : (⟨((1 : ℝ≥0) * vk : ℝ) / ((1 : ℝ≥0) + vk), by positivity⟩ : ℝ≥0) =
        ⟨1 / (((k + 1 : ℕ) : ℝ) + 1), by positivity⟩ := by
      ext
      have hvk_val : (vk : ℝ) = 1 / ((k : ℝ) + 1) := rfl
      change ((1 : ℝ) * (vk : ℝ)) / ((1 : ℝ) + (vk : ℝ)) = 1 / (((k + 1 : ℕ) : ℝ) + 1)
      rw [hvk_val]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hvar]

/-- **$K$-fold Standard Normal Aggregation**: for every `K ≥ 1`, aggregating `K` copies of the
standard normal distribution `N(0, 1)` yields the normal measure `N(0, 1 / K)`. -/
theorem kFoldNormalAgg_law {K : ℕ} (hK : 0 < K) :
    volume.withDensity
        (fun x ↦ ENNReal.ofReal (iterStochAggDensity volume (gaussianPDFReal 0 1) (K - 1) x)) =
      gaussianReal 0 ⟨1 / (K : ℝ), by positivity⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  simp only [Nat.succ_sub_one, iterStochAggDensity_standardNormal]
  let vm : ℝ≥0 := ⟨1 / ((m : ℝ) + 1), by positivity⟩
  have hvm_pos : (0 : ℝ) < vm := one_div_pos.mpr (by positivity)
  have hvm_ne : (vm : ℝ) ≠ 0 := hvm_pos.ne'
  have hvm : vm ≠ 0 := NNReal.coe_ne_zero.mp hvm_ne
  have hcoe : (⟨1 / ((Nat.succ m : ℕ) : ℝ), by positivity⟩ : ℝ≥0) = vm :=
    Subtype.ext (by simp [vm])
  rw [hcoe, gaussianReal_of_var_ne_zero 0 hvm, gaussianPDF_def]

end NormalAggregationExample

/-! ### 4. Stochastic Aggregation for Random Variables -/

section RandomVariables

/-- A random variable `Xrv : Ω → X` on `(Ω, P)` is a **Stochastic Aggregation** of two random
variables `X₁ : Ω₁ → X` (on `P₁`) and `X₂ : Ω₂ → X` (on `P₂`) with respect to reference measure
`μ` when `X₁`, `X₂`, and `Xrv` admit densities `p₁`, `p₂`, and `stochAggDensity μ p₁ p₂` with
respect to `μ`. -/
@[expose]
def IsStochAggRV {Ω Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace X] (μ : Measure X)
    (P : Measure Ω) (Xrv : Ω → X)
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) : Prop :=
  ∃ p₁ p₂ : X → ℝ,
    AEMeasurable p₁ μ ∧ AEMeasurable p₂ μ ∧
    (∀ x, 0 ≤ p₁ x) ∧ (∀ x, 0 ≤ p₂ x) ∧
    Integrable (fun y ↦ p₁ y * p₂ y) μ ∧
    0 < ∫ y, p₁ y * p₂ y ∂μ ∧
    HasLaw X₁ (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) P₁ ∧
    HasLaw X₂ (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) P₂ ∧
    HasLaw Xrv (stochAggMeasure μ p₁ p₂) P

/-- Unfolding equivalence for `IsStochAggRV`. -/
theorem isStochAggRV_iff {Ω Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace X] (μ : Measure X)
    (P : Measure Ω) (Xrv : Ω → X)
    (P₁ : Measure Ω₁) (X₁ : Ω₁ → X) (P₂ : Measure Ω₂) (X₂ : Ω₂ → X) :
    IsStochAggRV μ P Xrv P₁ X₁ P₂ X₂ ↔
      ∃ p₁ p₂ : X → ℝ,
        AEMeasurable p₁ μ ∧ AEMeasurable p₂ μ ∧
        (∀ x, 0 ≤ p₁ x) ∧ (∀ x, 0 ≤ p₂ x) ∧
        Integrable (fun y ↦ p₁ y * p₂ y) μ ∧
        0 < ∫ y, p₁ y * p₂ y ∂μ ∧
        HasLaw X₁ (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) P₁ ∧
        HasLaw X₂ (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) P₂ ∧
        HasLaw Xrv (stochAggMeasure μ p₁ p₂) P :=
  Iff.rfl

/-- On the canonical probability space `(X, stochAggMeasure μ p₁ p₂)`, the identity random variable
`id` has law `stochAggMeasure μ p₁ p₂` and `μ`-PDF equal almost everywhere to
`ENNReal.ofReal ∘ stochAggDensity μ p₁ p₂`. -/
theorem hasLaw_id_stochAggMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {p₁ p₂ : X → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (h₁ : ∀ x, 0 ≤ p₁ x) (h₂ : ∀ x, 0 ≤ p₂ x)
    (hint : Integrable (fun y ↦ p₁ y * p₂ y) μ) (hpos : 0 < ∫ y, p₁ y * p₂ y ∂μ) :
    HasLaw (id : X → X) (stochAggMeasure μ p₁ p₂) (stochAggMeasure μ p₁ p₂) ∧
      HasPDF (id : X → X) (stochAggMeasure μ p₁ p₂) μ ∧
      pdf (id : X → X) (stochAggMeasure μ p₁ p₂) μ =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x) := by
  have hprob : IsProbabilityMeasure (stochAggMeasure μ p₁ p₂) :=
    isProbabilityMeasure_stochAggMeasure μ (ae_of_all μ h₁) (ae_of_all μ h₂) hint hpos
  have hid : HasLaw (id : X → X) (stochAggMeasure μ p₁ p₂) (stochAggMeasure μ p₁ p₂) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hdens_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x)) μ :=
    ((hp₁.mul hp₂).div_const _).ennreal_ofReal.aemeasurable
  refine ⟨hid, TauCeti.Probability.hasPDF_of_hasLaw_withDensity hdens_meas hid,
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hdens_meas hid⟩

/-- **Existence of Stochastic Aggregation for random variables**: for any two random variables
`X₁, X₂` with overlapping measurable densities `p₁, p₂` against a `σ`-finite measure `μ`, there
exist a probability space `(X, P)` and a random variable `Xrv : X → X` whose law is the Stochastic
Aggregation of the laws of `X₁` and `X₂`. -/
theorem exists_stochAggRV {Ω₁ Ω₂ X : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X₁ : Ω₁ → X} {X₂ : Ω₂ → X}
    {p₁ p₂ : X → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (h₁ : ∀ x, 0 ≤ p₁ x) (h₂ : ∀ x, 0 ≤ p₂ x)
    (hint : Integrable (fun y ↦ p₁ y * p₂ y) μ) (hpos : 0 < ∫ y, p₁ y * p₂ y ∂μ)
    (hX₁ : HasLaw X₁ (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) P₁)
    (hX₂ : HasLaw X₂ (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) P₂) :
    ∃ (P : Measure X) (Xrv : X → X),
      IsProbabilityMeasure P ∧ IsStochAggRV μ P Xrv P₁ X₁ P₂ X₂ := by
  refine ⟨stochAggMeasure μ p₁ p₂, id,
    isProbabilityMeasure_stochAggMeasure μ (ae_of_all μ h₁) (ae_of_all μ h₂) hint hpos,
    p₁, p₂, hp₁.aemeasurable, hp₂.aemeasurable, h₁, h₂, hint, hpos, hX₁, hX₂,
    (hasLaw_id_stochAggMeasure μ hp₁ hp₂ h₁ h₂ hint hpos).1⟩

/-- **Common-space existence of Stochastic Aggregation for random variables**: for any two random
variables `X₁, X₂ : Ω → X` on a common probability space `(Ω, P)` admitting overlapping measurable
densities `p₁, p₂` against a `σ`-finite measure `μ`, on the extended probability space
`(Ω × X, P.prod (stochAggMeasure μ p₁ p₂))` the lifted copies `X₁ ∘ Prod.fst` and `X₂ ∘ Prod.fst`
preserve the exact laws of `X₁` and `X₂` while `Prod.snd` has law `stochAggMeasure μ p₁ p₂`,
`μ`-PDF equal `μ`-a.e. to `ENNReal.ofReal ∘ stochAggDensity μ p₁ p₂`, and realizes
`IsStochAggRV`. -/
theorem exists_stochAggRV_same_space {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure X) [SigmaFinite μ]
    {X₁ X₂ : Ω → X} {p₁ p₂ : X → ℝ} (hp₁ : Measurable p₁) (hp₂ : Measurable p₂)
    (h₁ : ∀ x, 0 ≤ p₁ x) (h₂ : ∀ x, 0 ≤ p₂ x)
    (hint : Integrable (fun y ↦ p₁ y * p₂ y) μ) (hpos : 0 < ∫ y, p₁ y * p₂ y ∂μ)
    (hX₁ : HasLaw X₁ (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) P)
    (hX₂ : HasLaw X₂ (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) P) :
    let Q : Measure (Ω × X) := P.prod (stochAggMeasure μ p₁ p₂)
    IsProbabilityMeasure Q ∧
      HasLaw (X₁ ∘ Prod.fst) (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) Q ∧
      HasLaw (X₂ ∘ Prod.fst) (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) Q ∧
      HasLaw (Prod.snd : Ω × X → X) (stochAggMeasure μ p₁ p₂) Q ∧
      HasPDF (Prod.snd : Ω × X → X) Q μ ∧
      pdf (Prod.snd : Ω × X → X) Q μ =ᵐ[μ]
        (fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x)) ∧
      IsStochAggRV μ Q Prod.snd Q (X₁ ∘ Prod.fst) Q (X₂ ∘ Prod.fst) := by
  intro Q
  have hprobAgg : IsProbabilityMeasure (stochAggMeasure μ p₁ p₂) :=
    isProbabilityMeasure_stochAggMeasure μ (ae_of_all μ h₁) (ae_of_all μ h₂) hint hpos
  have hprobQ : IsProbabilityMeasure Q :=
    Measure.prod.instIsProbabilityMeasure P (stochAggMeasure μ p₁ p₂)
  have hLaw1 : HasLaw (X₁ ∘ Prod.fst) (μ.withDensity fun x ↦ ENNReal.ofReal (p₁ x)) Q :=
    hX₁.comp measurePreserving_fst.hasLaw
  have hLaw2 : HasLaw (X₂ ∘ Prod.fst) (μ.withDensity fun x ↦ ENNReal.ofReal (p₂ x)) Q :=
    hX₂.comp measurePreserving_fst.hasLaw
  have hLawSnd : HasLaw (Prod.snd : Ω × X → X) (stochAggMeasure μ p₁ p₂) Q :=
    measurePreserving_snd.hasLaw
  have hdens_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (stochAggDensity μ p₁ p₂ x)) μ :=
    ((hp₁.mul hp₂).div_const _).ennreal_ofReal.aemeasurable
  refine ⟨hprobQ, hLaw1, hLaw2, hLawSnd,
    TauCeti.Probability.hasPDF_of_hasLaw_withDensity hdens_meas hLawSnd,
    TauCeti.Probability.pdf_eq_of_hasLaw_withDensity hdens_meas hLawSnd,
    p₁, p₂, hp₁.aemeasurable, hp₂.aemeasurable, h₁, h₂, hint, hpos, hLaw1, hLaw2, hLawSnd⟩

end RandomVariables

end Papers.arxiv_2401_15867
