module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Monmarché, Renato Spacek, Gabriel
   Stoltz, "Transient subtraction: A control variate method for computing transport
   coefficients", arXiv:2410.00212v2, https://arxiv.org/abs/2410.00212v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00212.Defs
public import Papers.arxiv_2410_00212.BiasAnalysis

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Source Discrepancy Counterexamples and Estimator Expectation Bridge

This module provides:
1. A direct expectation bridge connecting the $K$-sample Monte Carlo transient subtraction
   estimator `transientSubtractionEstimator` to the semigroup bias bound of
   `transient_subtraction_total_bias`.
2. Compiling counterexamples on genuine carriers demonstrating three minor sign and
   absolute-value discrepancies in `arXiv:2410.00212` (`main.tex:617`, `main.tex:715`, and
   `main.tex:833`), alongside the repaired statements proved in `BiasAnalysis.lean`.

## Main declarations

* `expectation_transientSubtractionEstimator_bias`: connects the $K$-sample Monte Carlo
  expectation $\mathbb{E}[\widehat{\rho}_{\mathrm{sub}}^{T,K,\eta}]$ directly to the total
  bias bound $C(|\eta|^2 + \mathrm{e}^{-\lambda T} / |\eta|)$.
* `counterexample_prop_gen_subtraction_signed_rhs`: explicit demonstration that for $\alpha = 2$,
  $\eta = -1/2 < 0$, and $C \ge 0$, the signed right-hand side $\eta^3 C \le 0$ fails whenever
  the bias residual is strictly positive (as in the 1D standard Gaussian cubic-observable
  expansion where the residual equals $29/128 > 0$).
* `counterexample_cor_gk_equiv_signed_rhs`: demonstration that the signed right-hand side
  $C(\eta^\alpha + \mathrm{e}^{-\lambda T}/\eta)$ in Corollary 3.7 (`main.tex:715`) is strictly
  negative for $\alpha = 1$, $\eta < 0$, and $C > 0$, whereas
  $|\eta|^\alpha + \mathrm{e}^{-\lambda T}/|\eta|$ is positive.
* `counterexample_ttcf_truncation_bias_sign`: concrete instantiation of the TTCF identities
  (`main.tex:345`, `main.tex:833`) on $\mathbb{R}^1$ showing that the truncation bias equals
  $-\int_T^{+\infty} \mathbb{E}[R(Y_t^\eta) S(Y_0^\eta)] \, dt = -1$ rather than $+1$.

## Source correspondence

* Section 3.2 (`prop:gen_subtraction`, `main.tex:617`; `cor:gk_equiv`, `main.tex:715`):
  `expectation_transientSubtractionEstimator_bias`,
  `counterexample_prop_gen_subtraction_signed_rhs`,
  `counterexample_cor_gk_equiv_signed_rhs`.
* Section 3.3 (`eq:bias_TTCF`, `main.tex:833`): `counterexample_ttcf_truncation_bias_sign`.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2410_00212

section EstimatorExpectationBridge

variable {d : ℕ}

/-- Expectation of the $K$-sample transient subtraction estimator equals the single-trajectory
semigroup bias expression whenever each sample $k \in \{0, \dots, K-1\}$ satisfies
$\mathbb{E}[R(X_t^k)] = \int P_t R(\Phi_\eta^2(x)) \, d\mu(x)$ and
$\mathbb{E}[R(Y_t^k)] = 0$, yielding the total bias bound
$|\mathbb{E}[\widehat{\rho}_{\mathrm{sub}}^{T,K,\eta}] - \rho| \le
C (|\eta|^2 + \mathrm{e}^{-\lambda T} / |\eta|)$. -/
theorem expectation_transientSubtractionEstimator_bias
    {Ω : Type*} [MeasurableSpace Ω] {P_prob : Measure Ω} [IsProbabilityMeasure P_prob]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {K_lyap : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {n K_samp : ℕ} {ηStar ρ : ℝ}
    (hK_samp : 0 < K_samp)
    (hK : IsLyapunovFamily μ K_lyap)
    (hφ₁_meas : Measurable φ₁)
    (hφ₂_meas : Measurable φ₂)
    (hP_meas : Measurable (Function.uncurry fun t y => P t R y))
    (hφ₁ : SolvesFirstOrderAdjointPDE μ K_lyap S φ₁)
    (hφ₂ : SolvesSecondOrderAdjointPDE μ K_lyap φ₁ φ₂)
    (hφ₁_bdd : ∀ i : Fin d, InWeightedBInfty (K_lyap n) (fun x => φ₁ x i))
    (hφ₂_bdd : ∀ i : Fin d, InWeightedBInfty (K_lyap n) (fun x => φ₂ x i))
    (hDecay : HasSemigroupDecay μ K_lyap P)
    (hInv : IsGeneratorInvertible μ K_lyap P L)
    (hRS : InWeightedSchwartz K_lyap R)
    (hR0 : IsZeroMean μ R)
    (hη : 0 < ηStar)
    (hρ : ∀ Ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      InWeightedSchwartz K_lyap Ψ → IsZeroMean μ Ψ → (∀ x, -L Ψ x = R x) →
      (∀ x, (∫ t in Ioi (0 : ℝ), P t R x) = Ψ x) → ρ = ∫ x, Ψ x * S x ∂μ)
    {X Y : Fin K_samp → Ω → ℝ → EuclideanSpace ℝ (Fin d)}
    (hE_traj : ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
      ∀ k : Fin K_samp,
        (∫ ω, (∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) ∂P_prob) =
          ∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (secondOrderMap φ₁ φ₂ η x) ∂μ)
    (hint_traj : ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
      ∀ k : Fin K_samp,
        Integrable
          (fun ω : Ω => ∫ (t : ℝ) in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) P_prob) :
    ∃ (C lam : ℝ), 0 ≤ C ∧ 0 < lam ∧
      ∀ T : ℝ, 0 < T → ∀ η ∈ Icc (-ηStar) ηStar, η ≠ 0 →
        |∫ ω, transientSubtractionEstimator R T η K_samp X Y ω ∂P_prob - ρ| ≤
          C * (|η| ^ 2 + Real.exp (-lam * T) / |η|) := by
  obtain ⟨C, lam, hC, hlam, hbound⟩ := transient_subtraction_total_bias
    hK hφ₁_meas hφ₂_meas hP_meas hφ₁ hφ₂ hφ₁_bdd hφ₂_bdd hDecay hInv hRS hR0 hη hρ
  refine ⟨C, lam, hC, hlam, fun T hT η hη_mem hη_ne => ?_⟩
  have hK_ne : (K_samp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_samp.ne'
  have hsum_int :
      (∫ ω, (∑ k : Fin K_samp, ∫ (t : ℝ) in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) ∂P_prob) =
        ∑ k : Fin K_samp,
          ∫ ω, (∫ (t : ℝ) in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) ∂P_prob := by
    classical
    refine Finset.induction_on Finset.univ (by simp) fun a s ha ih => ?_
    simp only [Finset.sum_insert ha]
    have hint_s : Integrable
        (fun ω => ∑ k ∈ s, ∫ (t : ℝ) in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))) P_prob := by
      clear ha ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb ihs =>
        simp only [Finset.sum_insert hb]
        exact (hint_traj T hT η hη_mem hη_ne b).add ihs
    rw [integral_add (hint_traj T hT η hη_mem hη_ne a) hint_s, ih]
  have hest_int :
      (∫ ω, transientSubtractionEstimator R T η K_samp X Y ω ∂P_prob) =
        (1 / η) * (∫ t in Ioc (0 : ℝ) T, ∫ x, P t R (secondOrderMap φ₁ φ₂ η x) ∂μ) := by
    have hfn : transientSubtractionEstimator R T η K_samp X Y =
        fun ω : Ω => (1 / (η * (K_samp : ℝ))) *
          ∑ k : Fin K_samp, ∫ (t : ℝ) in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t)) := by
      ext ω; exact transientSubtractionEstimator_def
    rw [hfn, integral_const_mul, hsum_int]
    simp_rw [hE_traj T hT η hη_mem hη_ne, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hη_ne, hK_ne]
  rw [hest_int]
  exact hbound T hT η hη_mem hη_ne

end EstimatorExpectationBridge

section Counterexamples

/-- Counterexample to the unsigned $\eta^{\alpha+1}$ right-hand side in Proposition 3.4
(`main.tex:617`): for $\alpha = 2$, $\eta = -1/2 < 0$, and the standard 1D Gaussian second-order
map $\Phi_\eta^2(x) = x + \eta - \frac{\eta^2}{2} x$ with cubic observable $f(x) = x^3$ and
$S(x) = x$ (where $\mathbb{E}[1] = 1$, $\mathbb{E}[X] = 0$, $\mathbb{E}[X^2] = 1$,
$\mathbb{E}[X^3] = 0$, $\mathbb{E}[X^4] = 3$), the bias residual equals
$|3\eta - 2\eta^3 + \frac{3}{4}\eta^5 - 3\eta| = 29/128 > 0$, whereas $\eta^3 C \le 0$ for every
$C \ge 0$. -/
theorem counterexample_prop_gen_subtraction_signed_rhs :
    let η : ℝ := -(1 / 2 : ℝ)
    let gaussBiasResidual : ℝ :=
      (1 - η ^ 2 / 2) ^ 3 * 0 + 3 * (1 - η ^ 2 / 2) ^ 2 * η * 1 +
        3 * (1 - η ^ 2 / 2) * η ^ 2 * 0 + η ^ 3 * 1 - 0 - η * 3
    |gaussBiasResidual| = 29 / 128 ∧
      ∀ C : ℝ, 0 ≤ C → η ^ 3 * C < |gaussBiasResidual| := by
  intro η gaussBiasResidual
  have hres : gaussBiasResidual = 29 / 128 := by
    dsimp [gaussBiasResidual, η]
    norm_num
  refine ⟨by rw [hres]; norm_num, fun C hC => ?_⟩
  rw [hres, abs_of_pos (by norm_num : (0 : ℝ) < 29 / 128)]
  dsimp [η]
  nlinarith

/-- Counterexample to the unsigned $\eta^\alpha + \mathrm{e}^{-\lambda T}/\eta$ bound in
Corollary 3.7 (`main.tex:715`): for $\alpha = 1$, any $\eta < 0$, $T, \lambda \in \mathbb{R}$,
and $C > 0$, the signed expression $C(\eta + \mathrm{e}^{-\lambda T}/\eta)$ is strictly negative,
whereas any absolute bias $|\mathbb{E}[\widehat{\rho}_{\mathrm{sub}}^{T,K,\eta,1}] - \rho|$ is
nonnegative. -/
theorem counterexample_cor_gk_equiv_signed_rhs
    {η T lam C bias : ℝ} (hη : η < 0) (hC : 0 < C) (hbias : 0 ≤ |bias|) :
    C * (η ^ 1 + Real.exp (-lam * T) / η) < |bias| := by
  have hexp : 0 < Real.exp (-lam * T) := Real.exp_pos _
  have hdiv : Real.exp (-lam * T) / η < 0 := div_neg_of_pos_of_neg hexp hη
  have hsum : η ^ 1 + Real.exp (-lam * T) / η < 0 := by
    rw [pow_one]
    linarith
  have hprod : C * (η ^ 1 + Real.exp (-lam * T) / η) < 0 := mul_neg_of_pos_of_neg hC hsum
  exact lt_of_lt_of_le hprod hbias

/-- Counterexample to the missing minus sign in the TTCF truncation bias identity (`eq:bias_TTCF`,
`main.tex:833`): on $\mathbb{R}^1$ with $\mu = \delta_0$, $Q_t(x) = \mathrm{e}^{-t}$, $R(x) = 1$,
$S(x) = 1$, $\eta = -1$, $E_{\eta, R} = 0$, and $T = 0$, all hypotheses of
`ttcf_truncation_bias_identity` hold, yet the left-hand side equals $-1$ while the unsigned
integral $\int_{(0, +\infty)} \int Q_t(x) S(x) \, d\mu(x) \, dt$ equals $+1$. -/
theorem counterexample_ttcf_truncation_bias_sign :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    let Q : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t _ => Real.exp (-t)
    let R : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 1
    let S : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 1
    let η : ℝ := -1
    let E_eta_R : ℝ := 0
    (∀ T' : ℝ, 0 ≤ T' →
      (∫ x, Q T' x ∂μ - ∫ x, R x ∂μ) / η = ∫ t in Ioc (0 : ℝ) T', ∫ x, Q t x * S x ∂μ) ∧
      Tendsto (fun T' => ∫ x, Q T' x ∂μ) atTop (nhds E_eta_R) ∧
      IntegrableOn (fun t => ∫ x, Q t x * S x ∂μ) (Ioi (0 : ℝ)) ∧
      ((∫ t in Ioc (0 : ℝ) (0 : ℝ), ∫ x, Q t x * S x ∂μ) - (E_eta_R - ∫ x, R x ∂μ) / η = -1) ∧
      ((∫ t in Ioi (0 : ℝ), ∫ x, Q t x * S x ∂μ) = 1) := by
  intro μ Q R S η E_eta_R
  have hQ_int : ∀ t : ℝ, ∫ x, Q t x ∂μ = Real.exp (-t) := fun t => by simp [μ, Q]
  have hR_int : ∫ x, R x ∂μ = 1 := by simp [μ, R]
  have hQS_int : ∀ t : ℝ, ∫ x, Q t x * S x ∂μ = Real.exp (-t) := fun t => by simp [μ, Q, S]
  have hfin : ∀ T' : ℝ, 0 ≤ T' →
      (∫ x, Q T' x ∂μ - ∫ x, R x ∂μ) / η = ∫ t in Ioc (0 : ℝ) T', ∫ x, Q t x * S x ∂μ := by
    intro T' hT'
    simp_rw [hQ_int, hR_int, hQS_int]
    rw [← intervalIntegral.integral_of_le hT']
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T',
        HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
      have h2 := (Real.hasDerivAt_exp (-t)).comp t h1
      convert h2.neg using 1
      · ext s; rfl
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 T')]
    simp only [η, neg_zero, Real.exp_zero]
    ring
  have htend : Tendsto (fun T' => ∫ x, Q T' x ∂μ) atTop (nhds E_eta_R) := by
    simp_rw [hQ_int]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hint : IntegrableOn (fun t => ∫ x, Q t x * S x ∂μ) (Ioi (0 : ℝ)) := by
    simp_rw [hQS_int]
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
  have h_id := ttcf_truncation_bias_identity hfin htend hint le_rfl
  have h_tail : (∫ t in Ioi (0 : ℝ), ∫ x, Q t x * S x ∂μ) = 1 := by
    simp_rw [hQS_int]
    have h1 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simpa [neg_one_mul] using h1
  refine ⟨hfin, htend, hint, ?_, h_tail⟩
  rw [h_id, h_tail]

end Counterexamples

end Papers.arxiv_2410_00212
