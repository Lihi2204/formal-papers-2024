module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmei Xu, Shengheng Liu, Yongming Huang,
   Bjorn Ottersten, Dusit Niyato, "Random Aggregate Beamforming for Over-the-Air Federated
   Learning in Large-Scale Networks", arXiv:2403.18946 (v1), https://arxiv.org/abs/2403.18946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Central
public import Papers.arxiv_2403_18946.ChannelDistribution
public import Papers.arxiv_2403_18946.SystemModel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.OrderStatistic.Basic

/-!
# Exact Distribution, Asymptotic Normality, and Optimality of Random-Beamforming MSE

Formalization of Section IV.C (`Random_TCOM.tex`, lines 483–596) of Chunmei Xu, Shengheng Liu,
Yongming Huang, Björn Ottersten, and Dusit Niyato, *"Random Aggregate Beamforming for Over-the-Air
Federated Learning in Large-Scale Networks"* (`arXiv:2403.18946v1`), proved under standard Lean
axioms.

## Main declarations

- **Exact MSE distribution (`eq:CDF2`)**: `beamformingMseCdf`, `aemeasurable_beamformingMseReal`,
  `beamformingMseENNReal_ae_eq_ofReal`, `hasLaw_beamformingMseReal`,
  `hasLaw_beamformingMseReal_betaQuantile`, `measureReal_beamformingMseReal_le`,
  `measureReal_beamformingMseReal_lt`, `cdf_beamformingMseReal_eq`, and fixed-beamformer
  specializations.
- **Asymptotic mean & variance (`eq:appro_mu`, `eq:appro_var`)**: `mseAsymptoticMean`,
  `mseAsymptoticVar`, `mseAsymptoticVar_eq_quantile_ratio`, `tendsto_mseAsymptoticMean_zero`,
  `tendsto_mseAsymptoticMean_of_const_div`, `tendsto_mseAsymptoticVar_of_const_div`.
- **Central order-statistic CLT (`thm:infinity_K`)**: `tendstoInDistribution_beamformingMseReal`,
  `tendstoInDistribution_beamformingMseReal_explicit`,
  `tendstoInDistribution_beamformingMseReal_fixed`.
- **Optimal MSE and asymptotic optimality (`thm:optimal`)**: `optimalMaxMinGain`,
  `optimalMseENNReal`, `optimalMseReal`, `exists_beamformingMaxMinGain_eq_optimal`,
  `beamformingMaxMinGain_le_optimal`, `exists_isMseMinOptimal`,
  `exists_unit_sphere_inner_ne_zero`, `optimalMaxMinGain_pos_of_card_ne_zero`,
  `continuous_optimalMaxMinGain`, `measurable_optimalMseReal`,
  `optimalMseReal_le_beamformingMseReal`, `integrable_beamformingMseReal`,
  `integrable_optimalMseReal`, `integral_optimalMseReal_pos_and_le`,
  `tendsto_integral_beamformingMseReal`, `tendsto_integral_optimalMseReal`,
  `tendsto_integral_beamformingMseReal_sub_optimalMseReal`.

## Source correspondence

- **Section IV.C (Eq. `eq:CDF2`, L507–522)**: exact CDF of $X = Y_{S:K}$ derived by
  complementing the binomial tail sum for order statistics of i.i.d. `invChannelLaw Ptx`
  random variables.
- **Section IV.C (Lemma 2 `thm:infinity_K`, L529–549)**: asymptotic normality of
  $\sqrt{K}\, f(F^{-1}(q)) (X - F^{-1}(q)) / \sqrt{q(1-q)}$ via David–Nagaraja Theorem 8.5.1
  (`ProbabilityTheory.tendstoInDistribution_central_orderStatistic_oneBased`).
- **Section IV.C (Eqs. `eq:appro_mu`, `eq:appro_var`, L551–568)**: asymptotic mean
  $F^{-1}(q) = -(P \ln q)^{-1}$ and variance
  $\frac{q(1-q)}{K [f(F^{-1}(q))]^2} = \frac{1-q}{K P^2 q (\ln q)^4}$.
- **Section IV.C (Theorem 1 `thm:optimal`, L569–595)**: existence, positivity, and
  measurability of $X^*$, finite expectation for $K \ge S + 1$, and rigorous layer-cake proof
  that $\mathbb{E}(X) \to 0$ and $\mathbb{E}(X^*) \to 0$ as $K \to \infty$ for fixed $S \ge 1$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators InnerProductSpace

noncomputable section

namespace Papers.arxiv_2403_18946

/-! ### 1. Exact CDF of the Random-Beamforming MSE $X = Y_{S:K}$ -/

/-- Exact cumulative distribution function of the `S`-th order statistic $X = Y_{S:K}$ among
`K` i.i.d. inverse-gain variables with parameter `Ptx > 0`:
$1 - \sum_{s=0}^{S-1} \binom{K}{s} e^{-s(Px)^{-1}} (1 - e^{-(Px)^{-1}})^{K-s}$ for $x > 0$,
and $0$ for $x \le 0$. -/
@[expose]
def beamformingMseCdf (K S : ℕ) (Ptx x : ℝ) : ℝ :=
  if 0 < x then
    1 - ∑ s ∈ Finset.range S,
      (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * x)⁻¹)) *
        (1 - Real.exp (-(Ptx * x)⁻¹)) ^ (K - s)
  else 0

theorem beamformingMseCdf_def (K S : ℕ) (Ptx x : ℝ) :
    beamformingMseCdf K S Ptx x =
      if 0 < x then
        1 - ∑ s ∈ Finset.range S,
          (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * x)⁻¹)) *
            (1 - Real.exp (-(Ptx * x)⁻¹)) ^ (K - s)
      else 0 := rfl

@[simp]
theorem beamformingMseCdf_of_pos (K S : ℕ) {Ptx x : ℝ} (hx : 0 < x) :
    beamformingMseCdf K S Ptx x =
      1 - ∑ s ∈ Finset.range S,
        (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * x)⁻¹)) *
          (1 - Real.exp (-(Ptx * x)⁻¹)) ^ (K - s) :=
  ite_eq_left hx

@[simp]
theorem beamformingMseCdf_of_nonpos (K S : ℕ) {Ptx x : ℝ} (hx : x ≤ 0) :
    beamformingMseCdf K S Ptx x = 0 :=
  ite_eq_right (not_lt_of_ge hx)

/-- Measurability of `beamformingMseReal` with respect to the underlying probability measure. -/
theorem aemeasurable_beamformingMseReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (Ptx : ℝ)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hh_meas : ∀ k, AEMeasurable (h k) P) :
    AEMeasurable (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) P := by
  by_cases hS : 1 ≤ S ∧ S ≤ K
  · have heq : (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) =
        fun ω ↦ TauCeti.orderStatistic ⟨S - 1, by omega⟩
          (fun k ↦ invChannelPower Ptx (m ω) (h k ω)) := by
      ext ω; exact beamformingMseReal_eq_orderStatistic (fun k ↦ h k ω) Ptx (m ω) hS.1 hS.2
    rw [heq]
    have hcoord : ∀ k : Fin K, AEMeasurable (fun ω ↦ invChannelPower Ptx (m ω) (h k ω)) P :=
      fun k ↦ (by fun_prop : Measurable fun z : ℂ ↦ (Ptx * ‖z‖ ^ 2)⁻¹).comp_aemeasurable
        (continuous_inner.measurable.comp_aemeasurable (hm_meas.prodMk (hh_meas k)))
    exact (TauCeti.measurable_orderStatistic ⟨S - 1, by omega⟩).comp_aemeasurable
      (aemeasurable_pi_iff.mpr hcoord)
  · have heq : (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) = fun _ ↦ 0 := by
      ext ω; exact dite_eq_right hS
    rw [heq]
    exact aemeasurable_const

/-- Pointwise nonnegativity of `beamformingMseReal` whenever `0 ≤ Ptx`. -/
theorem beamformingMseReal_nonneg {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (m : EuclideanSpace ℂ (Fin N)) (S : ℕ) :
    0 ≤ beamformingMseReal h Ptx m S := by
  by_cases hS : 1 ≤ S ∧ S ≤ K
  · rw [beamformingMseReal_eq_orderStatistic h Ptx m hS.1 hS.2, TauCeti.orderStatistic_def]
    change 0 ≤ (Ptx * channelPower m (h _))⁻¹
    exact inv_nonneg.mpr (mul_nonneg hPtx (channelPower_nonneg m _))
  · have hzero : beamformingMseReal h Ptx m S = 0 := dite_eq_right hS
    exact hzero.ge

/-- Almost-sure agreement between `beamformingMseENNReal` and `ENNReal.ofReal` of
`beamformingMseReal` for an independent random unit-norm beamformer and i.i.d. complex Gaussian
channels. -/
theorem beamformingMseENNReal_ae_eq_ofReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    ∀ᵐ ω ∂P, beamformingMseENNReal (fun k ↦ h k ω) Ptx (m ω) S =
      ENNReal.ofReal (beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) := by
  have hae := (iIndepFun_and_hasLaw_invChannelPower Ptx hm_norm hm_meas hindep_h hlaw_h
    hindep_mh).2.2
  filter_upwards [hae] with ω hω
  exact beamformingMseENNReal_eq_ofReal (fun k ↦ h k ω) hPtx (m ω) hS1 hSK hω

/-- Fixed-beamformer specialization of `beamformingMseENNReal_ae_eq_ofReal`. -/
theorem beamformingMseENNReal_ae_eq_ofReal_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    ∀ᵐ ω ∂P, beamformingMseENNReal (fun k ↦ h k ω) Ptx m S =
      ENNReal.ofReal (beamformingMseReal (fun k ↦ h k ω) Ptx m S) :=
  beamformingMseENNReal_ae_eq_ofReal hPtx hS1 hSK (Eventually.of_forall fun _ ↦ hm)
    aemeasurable_const hindep_h hlaw_h (indepFun_const_left _ _)

/-- Exact distribution of `beamformingMseReal` as the `S`-th order statistic law of `K` i.i.d.
`invChannelLaw Ptx` samples, for independent unit-norm random `m` and i.i.d. complex Gaussian
channels. -/
theorem hasLaw_beamformingMseReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Ptx : ℝ) (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    HasLaw (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S)
      ((Measure.pi fun _ : Fin K ↦ invChannelLaw Ptx).map
        (TauCeti.orderStatistic ⟨S - 1, by omega⟩)) P := by
  obtain ⟨hind_y, hlaw_y, _⟩ :=
    iIndepFun_and_hasLaw_invChannelPower Ptx hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have heq : (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) =
      (TauCeti.orderStatistic ⟨S - 1, by omega⟩) ∘
        fun ω k ↦ invChannelPower Ptx (m ω) (h k ω) := by
    ext ω; exact beamformingMseReal_eq_orderStatistic (fun k ↦ h k ω) Ptx (m ω) hS1 hSK
  rw [heq]
  exact (HasLaw.mk (TauCeti.measurable_orderStatistic ⟨S - 1, by omega⟩).aemeasurable rfl).comp
    (hind_y.hasLaw_pi hlaw_y)

/-- Beta-quantile pushforward law of `beamformingMseReal`. -/
theorem hasLaw_beamformingMseReal_betaQuantile {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Ptx : ℝ) (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    HasLaw (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S)
      ((betaMeasure (S : ℝ) ((K - S + 1 : ℕ) : ℝ)).map (invChannelLaw Ptx).quantile) P := by
  have hlaw := hasLaw_beamformingMseReal Ptx hS1 hSK hm_norm hm_meas hindep_h hlaw_h hindep_mh
  rw [TauCeti.Probability.map_orderStatistic_pi_eq_map_betaMeasure_quantile] at hlaw
  have ha : ((⟨S - 1, by omega⟩ : Fin K) : ℝ) + 1 = (S : ℝ) := by
    dsimp; rw [Nat.cast_sub hS1, Nat.cast_one]; ring
  have hb : (K : ℝ) - ((⟨S - 1, by omega⟩ : Fin K) : ℝ) = ((K - S + 1 : ℕ) : ℝ) := by
    dsimp; rw [Nat.cast_add, Nat.cast_sub hSK, Nat.cast_sub hS1, Nat.cast_one]; ring
  rwa [ha, hb] at hlaw

/-- Fixed-beamformer specialization of `hasLaw_beamformingMseReal`. -/
theorem hasLaw_beamformingMseReal_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Ptx : ℝ) (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    HasLaw (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx m S)
      ((Measure.pi fun _ : Fin K ↦ invChannelLaw Ptx).map
        (TauCeti.orderStatistic ⟨S - 1, by omega⟩)) P :=
  hasLaw_beamformingMseReal Ptx hS1 hSK (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

private lemma sum_Icc_choose_eq_one_sub_range {K S : ℕ} (hSK : S ≤ K) (p : ℝ) :
    (∑ j ∈ Finset.Icc S K, (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)) =
      1 - ∑ s ∈ Finset.range S, (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s) := by
  have hpow := add_pow p (1 - p) K
  rw [add_sub_cancel, one_pow] at hpow
  have hsplit : ∑ m ∈ Finset.range (K + 1), p ^ m * (1 - p) ^ (K - m) * (K.choose m : ℝ) =
      (∑ s ∈ Finset.range S, (K.choose s : ℝ) * p ^ s * (1 - p) ^ (K - s)) +
      (∑ j ∈ Finset.Icc S K, (K.choose j : ℝ) * p ^ j * (1 - p) ^ (K - j)) := by
    have hrng : Finset.range (K + 1) = Finset.Ico 0 (K + 1) := (Nat.Ico_zero_eq_range _).symm
    have hS_rng : Finset.range S = Finset.Ico 0 S := (Nat.Ico_zero_eq_range _).symm
    have hIcc : Finset.Icc S K = Finset.Ico S (K + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hrng, hS_rng, hIcc, ← Finset.sum_Ico_consecutive _ (Nat.zero_le S) (by omega)]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ by ring
  linarith [hpow, hsplit]

private lemma cdf_orderStatistic_invChannelLaw_eq {K S : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (x : ℝ) :
    ∑ j ∈ Finset.Icc S K,
        (K.choose j : ℝ) * (cdf (invChannelLaw Ptx) x) ^ j *
          (1 - cdf (invChannelLaw Ptx) x) ^ (K - j) =
      beamformingMseCdf K S Ptx x := by
  rw [cdf_invChannelLaw_eq hPtx x]
  by_cases hx : 0 < x
  · rw [invChannelCdf_of_pos hx, beamformingMseCdf_of_pos K S hx,
      sum_Icc_choose_eq_one_sub_range hSK]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Real.exp_nat_mul]
    ring_nf
  · have hx_le : x ≤ 0 := not_lt.mp hx
    rw [invChannelCdf_of_nonpos hx_le, beamformingMseCdf_of_nonpos K S hx_le]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_pos : j ≠ 0 := by
      have hmem := Finset.mem_Icc.mp hj
      omega
    rw [zero_pow hj_pos, mul_zero, zero_mul]

/-- Exact non-strict lower-tail probability $\mathbb{P}(X \le x) = G(x)$ for $X = Y_{S:K}$. -/
theorem measureReal_beamformingMseReal_le {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) (x : ℝ) :
    P.real {ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ≤ x} =
      beamformingMseCdf K S Ptx x := by
  obtain ⟨hind_y, hlaw_y, _⟩ :=
    iIndepFun_and_hasLaw_invChannelPower Ptx hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have heq : {ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ≤ x} =
      {ω | TauCeti.orderStatistic ⟨S - 1, by omega⟩
        (fun k ↦ invChannelPower Ptx (m ω) (h k ω)) ≤ x} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      beamformingMseReal_eq_orderStatistic (fun k ↦ h k ω) Ptx (m ω) hS1 hSK]
  rw [heq, TauCeti.Probability.measureReal_setOf_orderStatistic_le_iid hind_y hlaw_y
    ⟨S - 1, by omega⟩ x]
  have hidx : ((⟨S - 1, by omega⟩ : Fin K) : ℕ) + 1 = S := by dsimp; omega
  rw [hidx]
  exact cdf_orderStatistic_invChannelLaw_eq hPtx hS1 hSK x

/-- Exact strict lower-tail probability $\mathbb{P}(X < x) = G(x)$ for $X = Y_{S:K}$,
equal to `beamformingMseCdf K S Ptx x` since `invChannelLaw Ptx` is atomless. -/
theorem measureReal_beamformingMseReal_lt {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) (x : ℝ) :
    P.real {ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S < x} =
      beamformingMseCdf K S Ptx x := by
  obtain ⟨_, hlaw_y, _⟩ :=
    iIndepFun_and_hasLaw_invChannelPower Ptx hm_norm hm_meas hindep_h hlaw_h hindep_mh
  have : NullSingletonClass (invChannelLaw Ptx) := nullSingletonClass_invChannelLaw hPtx
  have hzero_k : ∀ k : Fin K, P {ω | invChannelPower Ptx (m ω) (h k ω) = x} = 0 := by
    intro k
    have hpre : {ω | invChannelPower Ptx (m ω) (h k ω) = x} =
        (fun ω ↦ invChannelPower Ptx (m ω) (h k ω)) ⁻¹' {x} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hlaw_y k).aemeasurable
      (measurableSet_singleton x), (hlaw_y k).map_eq, measure_singleton]
  have hzero_X : P {ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S = x} = 0 := by
    refine measure_mono_null ?_ (measure_iUnion_null hzero_k)
    intro ω hω
    rw [Set.mem_ofPred_eq, beamformingMseReal_eq_orderStatistic (fun k ↦ h k ω) Ptx (m ω) hS1 hSK,
      TauCeti.orderStatistic_def] at hω
    exact Set.mem_iUnion.mpr ⟨_, hω⟩
  have hae : ({ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S < x} : Set Ω) =ᵐ[P]
      {ω | beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ≤ x} := by
    have hnot : ∀ᵐ ω ∂P, beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ≠ x :=
      ae_iff.mpr (by simpa using hzero_X)
    filter_upwards [hnot] with ω hω
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle hω⟩
  rw [measureReal_congr hae]
  exact measureReal_beamformingMseReal_le hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h hindep_mh x

/-- Exact CDF identity for the pushforward law of `beamformingMseReal`. -/
theorem cdf_beamformingMseReal_eq {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) (x : ℝ) :
    cdf (P.map fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) x =
      beamformingMseCdf K S Ptx x := by
  have hae := aemeasurable_beamformingMseReal (S := S) Ptx hm_meas fun k ↦ (hlaw_h k).aemeasurable
  rw [Measure.cdf_map P _ hae x]
  exact measureReal_beamformingMseReal_le hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h hindep_mh x

/-- Fixed-beamformer specialization of `measureReal_beamformingMseReal_le`. -/
theorem measureReal_beamformingMseReal_le_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) (x : ℝ) :
    P.real {ω | beamformingMseReal (fun k ↦ h k ω) Ptx m S ≤ x} =
      beamformingMseCdf K S Ptx x :=
  measureReal_beamformingMseReal_le hPtx hS1 hSK (Eventually.of_forall fun _ ↦ hm)
    aemeasurable_const hindep_h hlaw_h (indepFun_const_left _ _) x

/-- Fixed-beamformer specialization of `measureReal_beamformingMseReal_lt`. -/
theorem measureReal_beamformingMseReal_lt_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) (x : ℝ) :
    P.real {ω | beamformingMseReal (fun k ↦ h k ω) Ptx m S < x} =
      beamformingMseCdf K S Ptx x :=
  measureReal_beamformingMseReal_lt hPtx hS1 hSK (Eventually.of_forall fun _ ↦ hm)
    aemeasurable_const hindep_h hlaw_h (indepFun_const_left _ _) x

/-- Fixed-beamformer specialization of `cdf_beamformingMseReal_eq`. -/
theorem cdf_beamformingMseReal_eq_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) (x : ℝ) :
    cdf (P.map fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx m S) x =
      beamformingMseCdf K S Ptx x :=
  cdf_beamformingMseReal_eq hPtx hS1 hSK (Eventually.of_forall fun _ ↦ hm)
    aemeasurable_const hindep_h hlaw_h (indepFun_const_left _ _) x

/-! ### 2. Asymptotic Mean and Variance Formulas -/

/-- Asymptotic mean approximation $F^{-1}(q) = -(P \ln q)^{-1}$ of the random-beamforming MSE
at quantile level `q = S / K`. -/
@[expose]
def mseAsymptoticMean (Ptx q : ℝ) : ℝ := invChannelQuantile Ptx q

theorem mseAsymptoticMean_def (Ptx q : ℝ) :
    mseAsymptoticMean Ptx q = invChannelQuantile Ptx q := rfl

theorem mseAsymptoticMean_eq (Ptx q : ℝ) :
    mseAsymptoticMean Ptx q = -(Ptx * Real.log q)⁻¹ := rfl

/-- Asymptotic variance approximation $\frac{1 - q}{K P^2 q (\ln q)^4}$ of the
random-beamforming MSE at quantile level `q = S / K`. -/
@[expose]
def mseAsymptoticVar (K : ℕ) (Ptx q : ℝ) : ℝ :=
  (1 - q) / ((K : ℝ) * Ptx ^ 2 * q * (Real.log q) ^ 4)

theorem mseAsymptoticVar_def (K : ℕ) (Ptx q : ℝ) :
    mseAsymptoticVar K Ptx q = (1 - q) / ((K : ℝ) * Ptx ^ 2 * q * (Real.log q) ^ 4) := rfl

/-- Equivalence between the central order-statistic asymptotic variance ratio
$\frac{q (1 - q)}{K [f(F^{-1}(q))]^2}$ and `mseAsymptoticVar K Ptx q` for `K ≥ 1`, `Ptx > 0`,
and `0 < q < 1`. -/
theorem mseAsymptoticVar_eq_quantile_ratio {K : ℕ} (hK : 1 ≤ K) {Ptx q : ℝ} (hPtx : 0 < Ptx)
    (hq0 : 0 < q) (hq1 : q < 1) :
    q * (1 - q) / ((K : ℝ) * (invChannelPdf Ptx (invChannelQuantile Ptx q)) ^ 2) =
      mseAsymptoticVar K Ptx q := by
  rw [invChannelPdf_quantile hPtx hq0 hq1, mseAsymptoticVar_def]
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  have hlog_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  field_simp [hK_ne, hPtx.ne', hq0.ne', hlog_ne]

/-- Vanishing of the asymptotic mean `mseAsymptoticMean Ptx q = -(Ptx * ln q)⁻¹` as `q → 0⁺`. -/
theorem tendsto_mseAsymptoticMean_zero {Ptx : ℝ} (hPtx : 0 < Ptx) :
    Tendsto (mseAsymptoticMean Ptx) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun q : ℝ ↦ Ptx * Real.log q) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot hPtx
  have hinv : Tendsto (fun q : ℝ ↦ (Ptx * Real.log q)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp hmul
  have hfun : mseAsymptoticMean Ptx = fun q ↦ -(Ptx * Real.log q)⁻¹ :=
    funext (mseAsymptoticMean_eq Ptx)
  rw [hfun]
  simpa only [neg_zero] using hinv.neg

/-- Vanishing of `mseAsymptoticMean Ptx (S / K)` as `K → ∞` for fixed `S ≥ 1` and `Ptx > 0`. -/
theorem tendsto_mseAsymptoticMean_of_const_div {Ptx : ℝ} (hPtx : 0 < Ptx) {S : ℕ} (hS : 1 ≤ S) :
    Tendsto (fun K : ℕ ↦ mseAsymptoticMean Ptx ((S : ℝ) / (K : ℝ))) atTop (𝓝 0) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdiv : Tendsto (fun K : ℕ ↦ (S : ℝ) / (K : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds (x := (S : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    exact div_pos hS_pos hK_pos
  exact (tendsto_mseAsymptoticMean_zero hPtx).comp hdiv

/-- Vanishing of `mseAsymptoticVar K Ptx (S / K)` as `K → ∞` for fixed `S ≥ 1` and `Ptx > 0`. -/
theorem tendsto_mseAsymptoticVar_of_const_div {Ptx : ℝ} (hPtx : 0 < Ptx) {S : ℕ} (hS : 1 ≤ S) :
    Tendsto (fun K : ℕ ↦ mseAsymptoticVar K Ptx ((S : ℝ) / (K : ℝ))) atTop (𝓝 0) := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hdiv : Tendsto (fun K : ℕ ↦ (S : ℝ) / (K : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_const_nhds (x := (S : ℝ))).div_atTop tendsto_natCast_atTop_atTop) ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    exact div_pos hS_pos hK_pos
  have hlog : Tendsto (fun K : ℕ ↦ Real.log ((S : ℝ) / (K : ℝ))) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hdiv
  have hneg : Tendsto (fun K : ℕ ↦ -Real.log ((S : ℝ) / (K : ℝ))) atTop atTop :=
    tendsto_neg_atBot_atTop.comp hlog
  have hlog4 : Tendsto (fun K : ℕ ↦ (Real.log ((S : ℝ) / (K : ℝ))) ^ 4) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hneg).congr fun K ↦ by dsimp; ring
  have hden : Tendsto (fun K : ℕ ↦ Ptx ^ 2 * (S : ℝ) * (Real.log ((S : ℝ) / (K : ℝ))) ^ 4)
      atTop atTop :=
    hlog4.const_mul_atTop (mul_pos (sq_pos_of_pos hPtx) hS_pos)
  have hnum : Tendsto (fun K : ℕ ↦ 1 - (S : ℝ) / (K : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (S : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun K : ℕ ↦
      (1 - (S : ℝ) / (K : ℝ)) / (Ptx ^ 2 * (S : ℝ) * (Real.log ((S : ℝ) / (K : ℝ))) ^ 4))
      atTop (𝓝 0) :=
    hnum.div_atTop hden
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hK
  rw [mseAsymptoticVar_def]
  field_simp [hK_ne]

/-! ### 3. Asymptotic Normality of $X = Y_{S:K}$ (Central Order-Statistic CLT) -/

/-- Central order-statistic asymptotic normality of `beamformingMseReal`: when $K_m \to \infty$
with $\sqrt{K_m}(S_m / K_m - q) \to 0$ for $q \in (0, 1)$,
$\sqrt{K_m} f(F^{-1}(q)) (X_m - F^{-1}(q)) / \sqrt{q(1-q)} \xrightarrow{d} \mathcal{N}(0, 1)$. -/
theorem tendstoInDistribution_beamformingMseReal
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : ℕ} {Ptx q : ℝ} (hPtx : 0 < Ptx) (hq0 : 0 < q) (hq1 : q < 1)
    {K S : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hSK : ∀ᶠ m in atTop, 1 ≤ S m ∧ S m ≤ K m)
    (hdiff : Tendsto (fun m ↦ √(K m : ℝ) * ((S m : ℝ) / (K m : ℝ) - q)) atTop (𝓝 0))
    {h : (m : ℕ) → Fin (K m) → Ω m → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ m, iIndepFun (h m) (P m))
    (hlaw_h : ∀ m k, HasLaw (h m k) (complexGaussianEuclideanMeasure N 1) (P m))
    {m_rand : (m : ℕ) → Ω m → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ m, ∀ᵐ ω ∂(P m), ‖m_rand m ω‖ = 1)
    (hm_meas : ∀ m, AEMeasurable (m_rand m) (P m))
    (hindep_mh : ∀ m, IndepFun (m_rand m) (fun ω k ↦ h m k ω) (P m))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ √(K m : ℝ) * invChannelPdf Ptx (invChannelQuantile Ptx q) *
        ((beamformingMseReal (fun k ↦ h m k ω) Ptx (m_rand m ω) (S m) -
          invChannelQuantile Ptx q) / √(q * (1 - q))))
      atTop Z P P' := by
  let μ := invChannelLaw Ptx
  let xq := invChannelQuantile Ptx q
  let fq := invChannelPdf Ptx xq
  have hxq_pos : 0 < xq := invChannelQuantile_pos hPtx hq0 hq1
  have hcdf_eq : cdf μ xq = q := cdf_invChannelLaw_quantile hPtx hq0 hq1
  have hcdf0 : 0 < cdf μ xq := by rwa [hcdf_eq]
  have hcdf1 : cdf μ xq < 1 := by rwa [hcdf_eq]
  have hderiv : HasDerivAt (cdf μ) fq xq := hasDerivAt_invChannelCdf hPtx hxq_pos
  have hfq_pos : 0 < fq := invChannelPdf_pos hPtx hxq_pos
  have hdiff' : Tendsto (fun m ↦ √(K m : ℝ) * ((S m : ℝ) / (K m : ℝ) - cdf μ xq))
      atTop (𝓝 0) := by simpa only [hcdf_eq] using hdiff
  let X : (m : ℕ) → Fin (K m) → Ω m → ℝ :=
    fun m k ω ↦ invChannelPower Ptx (m_rand m ω) (h m k ω)
  have hindep_X : ∀ m, iIndepFun (X m) (P m) := fun m ↦
    (iIndepFun_and_hasLaw_invChannelPower Ptx (hm_norm m) (hm_meas m)
      (hindep_h m) (hlaw_h m) (hindep_mh m)).1
  have hlaw_X : ∀ m k, HasLaw (X m k) μ (P m) := fun m k ↦
    (iIndepFun_and_hasLaw_invChannelPower Ptx (hm_norm m) (hm_meas m)
      (hindep_h m) (hlaw_h m) (hindep_mh m)).2.1 k
  have hclt := ProbabilityTheory.tendstoInDistribution_central_orderStatistic_oneBased
    hcdf0 hcdf1 hderiv hfq_pos hK_top hSK hdiff' hindep_X hlaw_X hZ
  simp_rw [hcdf_eq] at hclt
  have hY_aem : ∀ m, AEMeasurable
      (fun ω ↦ √(K m : ℝ) * fq *
        ((beamformingMseReal (fun k ↦ h m k ω) Ptx (m_rand m ω) (S m) - xq) /
          √(q * (1 - q)))) (P m) := fun m ↦ by
    have hm_mse := aemeasurable_beamformingMseReal (S := S m) Ptx (hm_meas m)
      fun k ↦ (hlaw_h m k).aemeasurable
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).div_const _))).measurable
      |>.comp_aemeasurable hm_mse
  refine hclt.congr' hY_aem ?_ EventuallyEq.rfl
  filter_upwards [hSK] with m ⟨hS1, hSK_m⟩
  refine Eventually.of_forall fun ω ↦ ?_
  have hlt : S m - 1 < K m := by omega
  have hord : indexedOrderStat (extendSample (X m)) (K m) (S m - 1) ω =
      beamformingMseReal (fun k ↦ h m k ω) Ptx (m_rand m ω) (S m) := by
    rw [indexedOrderStat_of_lt _ hlt,
      beamformingMseReal_eq_orderStatistic (fun k ↦ h m k ω) Ptx (m_rand m ω) hS1 hSK_m]
    congr 1
    ext k
    exact extendSample_self (X m) k ω
  dsimp only [fq, xq]
  rw [hord]

/-- Explicit-parameter form of `tendstoInDistribution_beamformingMseReal` substituting
$f(F^{-1}(q)) = P q (\ln q)^2$ and $F^{-1}(q) = -(P \ln q)^{-1}$. -/
theorem tendstoInDistribution_beamformingMseReal_explicit
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : ℕ} {Ptx q : ℝ} (hPtx : 0 < Ptx) (hq0 : 0 < q) (hq1 : q < 1)
    {K S : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hSK : ∀ᶠ m in atTop, 1 ≤ S m ∧ S m ≤ K m)
    (hdiff : Tendsto (fun m ↦ √(K m : ℝ) * ((S m : ℝ) / (K m : ℝ) - q)) atTop (𝓝 0))
    {h : (m : ℕ) → Fin (K m) → Ω m → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ m, iIndepFun (h m) (P m))
    (hlaw_h : ∀ m k, HasLaw (h m k) (complexGaussianEuclideanMeasure N 1) (P m))
    {m_rand : (m : ℕ) → Ω m → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ m, ∀ᵐ ω ∂(P m), ‖m_rand m ω‖ = 1)
    (hm_meas : ∀ m, AEMeasurable (m_rand m) (P m))
    (hindep_mh : ∀ m, IndepFun (m_rand m) (fun ω k ↦ h m k ω) (P m))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ √(K m : ℝ) * (Ptx * q * (Real.log q) ^ 2) *
        ((beamformingMseReal (fun k ↦ h m k ω) Ptx (m_rand m ω) (S m) -
          (-(Ptx * Real.log q)⁻¹)) / √(q * (1 - q))))
      atTop Z P P' := by
  have hclt := tendstoInDistribution_beamformingMseReal hPtx hq0 hq1 hK_top hSK hdiff hindep_h
    hlaw_h hm_norm hm_meas hindep_mh hZ
  rwa [invChannelPdf_quantile hPtx hq0 hq1, invChannelQuantile_def] at hclt

/-- Fixed-beamformer specialization of `tendstoInDistribution_beamformingMseReal`. -/
theorem tendstoInDistribution_beamformingMseReal_fixed
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {P : (m : ℕ) → Measure (Ω m)} [∀ m, IsProbabilityMeasure (P m)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {N : ℕ} {Ptx q : ℝ} (hPtx : 0 < Ptx) (hq0 : 0 < q) (hq1 : q < 1)
    {K S : ℕ → ℕ} (hK_top : Tendsto K atTop atTop)
    (hSK : ∀ᶠ m in atTop, 1 ≤ S m ∧ S m ≤ K m)
    (hdiff : Tendsto (fun m ↦ √(K m : ℝ) * ((S m : ℝ) / (K m : ℝ) - q)) atTop (𝓝 0))
    {h : (m : ℕ) → Fin (K m) → Ω m → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ m, iIndepFun (h m) (P m))
    (hlaw_h : ∀ m k, HasLaw (h m k) (complexGaussianEuclideanMeasure N 1) (P m))
    {m_vec : EuclideanSpace ℂ (Fin N)} (hm : ‖m_vec‖ = 1)
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ √(K m : ℝ) * invChannelPdf Ptx (invChannelQuantile Ptx q) *
        ((beamformingMseReal (fun k ↦ h m k ω) Ptx m_vec (S m) -
          invChannelQuantile Ptx q) / √(q * (1 - q))))
      atTop Z P P' :=
  tendstoInDistribution_beamformingMseReal hPtx hq0 hq1 hK_top hSK hdiff hindep_h hlaw_h
    (fun _ ↦ Eventually.of_forall fun _ ↦ hm) (fun _ ↦ aemeasurable_const)
    (fun _ ↦ indepFun_const_left _ _) hZ

/-! ### 4. Optimal Beamforming Objective $X^*$ and Asymptotic Optimality -/

/-- Optimal unit-sphere max-min weighted channel gain
$\sup_{\|\mathbf{m}\| = 1} \max_{|\mathcal{S}| = S} \min_{k \in \mathcal{S}}
P \|\mathbf{m}^{\mathrm{H}} \mathbf{h}_k\|^2$. -/
@[expose]
def optimalMaxMinGain {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) : ℝ :=
  sSup ((fun m : EuclideanSpace ℂ (Fin N) ↦ beamformingMaxMinGain h Ptx m S) ''
    Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)

theorem optimalMaxMinGain_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) :
    optimalMaxMinGain h Ptx S =
      sSup ((fun m : EuclideanSpace ℂ (Fin N) ↦ beamformingMaxMinGain h Ptx m S) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) := rfl

/-- Extended-nonnegative optimal normalized MSE $X^* = (\mathrm{optimalMaxMinGain})^{-1}$. -/
@[expose]
def optimalMseENNReal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal (optimalMaxMinGain h Ptx S))⁻¹

theorem optimalMseENNReal_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) :
    optimalMseENNReal h Ptx S = (ENNReal.ofReal (optimalMaxMinGain h Ptx S))⁻¹ := rfl

/-- Real-valued optimal normalized MSE $X^* = (\mathrm{optimalMaxMinGain})^{-1}$. -/
@[expose]
def optimalMseReal {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) : ℝ :=
  (optimalMaxMinGain h Ptx S)⁻¹

theorem optimalMseReal_def {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    (Ptx : ℝ) (S : ℕ) :
    optimalMseReal h Ptx S = (optimalMaxMinGain h Ptx S)⁻¹ := rfl

private lemma sphere_nontrivial_nonempty (N : ℕ) [NeZero N] :
    Nontrivial (EuclideanSpace ℂ (Fin N)) ∧
      (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty := by
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin N)) := inferInstance
  exact ⟨hnt, NormedSpace.sphere_nonempty.mpr zero_le_one⟩

/-- Attainment of `optimalMaxMinGain` on the complex unit sphere when `N ≥ 1`. -/
theorem exists_beamformingMaxMinGain_eq_optimal {K N : ℕ} [NeZero N]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (S : ℕ) :
    ∃ mStar : EuclideanSpace ℂ (Fin N),
      ‖mStar‖ = 1 ∧ beamformingMaxMinGain h Ptx mStar S = optimalMaxMinGain h Ptx S := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1).Nonempty :=
    (sphere_nontrivial_nonempty N).2
  have hcmp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
    isCompact_sphere 0 1
  have hcont : ContinuousOn (fun m ↦ beamformingMaxMinGain h Ptx m S) (Metric.sphere 0 1) :=
    (continuous_beamformingMaxMinGain h Ptx S).continuousOn
  obtain ⟨mStar, hmStar, hmax⟩ := hcmp.exists_isMaxOn hne hcont
  refine ⟨mStar, by simpa [Metric.mem_sphere, dist_zero_right] using hmStar, ?_⟩
  rw [optimalMaxMinGain_def]
  refine le_antisymm ?_ ?_
  · refine le_csSup ?_ (Set.mem_image_of_mem _ hmStar)
    exact ⟨beamformingMaxMinGain h Ptx mStar S, by rintro _ ⟨m, hm, rfl⟩; exact hmax hm⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨m, hm, rfl⟩
    exact hmax hm

/-- Every unit-norm beamformer satisfies `beamformingMaxMinGain ≤ optimalMaxMinGain`. -/
theorem beamformingMaxMinGain_le_optimal {K N : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (S : ℕ)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1) :
    beamformingMaxMinGain h Ptx m S ≤ optimalMaxMinGain h Ptx S := by
  by_cases hN : N = 0
  · subst hN
    have hm0 : m = 0 := Subsingleton.elim m 0
    rw [hm0, norm_zero] at hm
    exact False.elim (zero_ne_one hm)
  · have : NeZero N := ⟨hN⟩
    have hcmp : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
      isCompact_sphere 0 1
    have hbdd : BddAbove ((fun v ↦ beamformingMaxMinGain h Ptx v S) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1) :=
      (hcmp.image (continuous_beamformingMaxMinGain h Ptx S)).bddAbove
    rw [optimalMaxMinGain_def]
    exact le_csSup hbdd (Set.mem_image_of_mem _ (by simpa [Metric.mem_sphere, dist_zero_right]))

/-- Existence of a globally optimal solution `(mStar, selStar)` satisfying `IsMseMinOptimal`
whenever `N ≥ 1` and `1 ≤ S ≤ K`. -/
theorem exists_isMseMinOptimal {K N S : ℕ} [NeZero N]
    (h : Fin K → EuclideanSpace ℂ (Fin N)) (Ptx : ℝ) (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    ∃ (mStar : EuclideanSpace ℂ (Fin N)) (selStar : Finset (Fin K)),
      IsMseMinOptimal h S Ptx mStar selStar ∧ ‖mStar‖ = 1 ∧ selStar.card = S ∧
        beamformingMaxMinGain h Ptx mStar S = optimalMaxMinGain h Ptx S := by
  obtain ⟨mStar, hmStar, hopt_eq⟩ := exists_beamformingMaxMinGain_eq_optimal h Ptx S
  let selStar := topGainSubset h Ptx mStar S
  have hcard : selStar.card = S := topGainSubset_card h Ptx mStar hSK
  refine ⟨mStar, selStar, ⟨⟨hmStar, hcard⟩, fun m' sel' hm' hcard' hne hne' ↦ ?_⟩,
    hmStar, hcard, hopt_eq⟩
  change sel'.inf' hne' (fun k ↦ Ptx * channelPower m' (h k)) ≤
    selStar.inf' hne (fun k ↦ Ptx * channelPower mStar (h k))
  rw [topGainSubset_inf_eq h Ptx mStar hS1 hSK, hopt_eq]
  exact (inf_le_beamformingMaxMinGain h Ptx m' hS1 hSK sel' hne' hcard').trans
    (beamformingMaxMinGain_le_optimal h Ptx S hm')

/-- Given any nonempty finset `T` of nonzero channel vectors, there exists a unit-norm
beamforming vector `m` having nonzero inner product with every channel in `T`. -/
theorem exists_unit_sphere_inner_ne_zero {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {T : Finset (Fin K)} (hT_ne : T.Nonempty) (hT : ∀ k ∈ T, h k ≠ 0) :
    ∃ m : EuclideanSpace ℂ (Fin N), ‖m‖ = 1 ∧ ∀ k ∈ T, inner ℂ m (h k) ≠ 0 := by
  classical
  let w : ℝ → EuclideanSpace ℂ (Fin N) := fun t ↦ ∑ j : Fin K, ((t ^ (j : ℕ) : ℝ) : ℂ) • h j
  let Ppoly : Fin K → Polynomial ℂ := fun k ↦
    ∑ j : Fin K, Polynomial.C (inner ℂ (h j) (h k)) * Polynomial.X ^ (j : ℕ)
  have heval : ∀ (k : Fin K) (t : ℝ), (Ppoly k).eval (t : ℂ) = inner ℂ (w t) (h k) := by
    intro k t
    dsimp only [Ppoly, w]
    rw [Polynomial.eval_finsetSum, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      inner_smul_left, Complex.conj_ofReal, Complex.ofReal_pow, mul_comm]
  have hP_ne : ∀ k ∈ T, Ppoly k ≠ 0 := by
    intro k hk hzero
    have hcoeff0 : (Ppoly k).coeff (k : ℕ) = 0 := by rw [hzero, Polynomial.coeff_zero]
    have hcoeff_val : (Ppoly k).coeff (k : ℕ) = inner ℂ (h k) (h k) := by
      dsimp only [Ppoly]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin K)),
          (Polynomial.C (inner ℂ (h j) (h k)) * Polynomial.X ^ (j : ℕ)).coeff (k : ℕ) =
            if j = k then inner ℂ (h k) (h k) else 0 := by
        intro j _
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hjk (Fin.ext h.symm)
          simp [hjk, hne]
      rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq' Finset.univ k,
        ite_eq_left (Finset.mem_univ k)]
    rw [hcoeff_val, inner_self_eq_norm_sq_to_K] at hcoeff0
    exact hT k hk
      (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hcoeff0)))
  let badC : Finset ℂ := T.biUnion fun k ↦ (Ppoly k).roots.toFinset
  let badR : Finset ℝ := badC.preimage Complex.ofReal fun _ _ _ _ heq ↦ Complex.ofReal_inj.mp heq
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badR
  have ht_ne : ∀ k ∈ T, inner ℂ (w t) (h k) ≠ 0 := by
    intro k hk hzero
    have hroot : (t : ℂ) ∈ (Ppoly k).roots :=
      (Polynomial.mem_roots (hP_ne k hk)).mpr (by rw [Polynomial.IsRoot, heval k t, hzero])
    have hmemC : (t : ℂ) ∈ badC :=
      Finset.mem_biUnion.mpr ⟨k, hk, Multiset.mem_toFinset.mpr hroot⟩
    exact ht (Finset.mem_preimage.mpr hmemC)
  obtain ⟨k₀, hk₀⟩ := hT_ne
  have hw_ne : w t ≠ 0 := by
    intro hw0
    apply ht_ne k₀ hk₀
    rw [hw0, inner_zero_left]
  refine ⟨((‖w t‖⁻¹ : ℝ) : ℂ) • w t, ?_, fun k hk ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_left, Complex.conj_ofReal]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne)))
      (ht_ne k hk)

/-- Strict positivity of `optimalMaxMinGain` whenever `Ptx > 0`, `1 ≤ S ≤ K`, and at least `S`
channel vectors are nonzero. -/
theorem optimalMaxMinGain_pos_of_card_ne_zero {K N S : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (hcard : S ≤ (Finset.univ.filter fun k ↦ h k ≠ 0).card) :
    0 < optimalMaxMinGain h Ptx S := by
  obtain ⟨sel, hsub, hsel_card⟩ := Finset.exists_subset_card_eq hcard
  have hsel_ne : sel.Nonempty := Finset.card_pos.mp (by omega)
  have hsel_nz : ∀ k ∈ sel, h k ≠ 0 := fun k hk ↦ (Finset.mem_filter.mp (hsub hk)).2
  obtain ⟨m, hm_norm, hm_inner⟩ := exists_unit_sphere_inner_ne_zero h hsel_ne hsel_nz
  have hinf_pos : 0 < sel.inf' hsel_ne (fun k ↦ Ptx * channelPower m (h k)) :=
    (Finset.lt_inf'_iff hsel_ne).mpr fun k hk ↦
      mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hm_inner k hk))
  exact lt_of_lt_of_le
    (hinf_pos.trans_le (inf_le_beamformingMaxMinGain h Ptx m hS1 hSK sel hsel_ne hsel_card))
    (beamformingMaxMinGain_le_optimal h Ptx S hm_norm)

/-- Strict positivity of `optimalMaxMinGain` whenever `Ptx > 0`, `1 ≤ S ≤ K`, and all channels
are nonzero. -/
theorem optimalMaxMinGain_pos_of_ne_zero {K N S : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (hnz : ∀ k : Fin K, h k ≠ 0) :
    0 < optimalMaxMinGain h Ptx S := by
  refine optimalMaxMinGain_pos_of_card_ne_zero h hPtx hS1 hSK ?_
  have huniv : (Finset.univ.filter fun k : Fin K ↦ h k ≠ 0) = Finset.univ :=
    Finset.filter_true_of_mem fun k _ ↦ hnz k
  rw [huniv, Finset.card_univ, Fintype.card_fin]
  exact hSK

/-- Unconditional nonnegativity of `optimalMaxMinGain` when `0 ≤ Ptx`. -/
theorem optimalMaxMinGain_nonneg {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (S : ℕ) :
    0 ≤ optimalMaxMinGain h Ptx S := by
  by_cases hN : N = 0
  · subst hN
    have hemp : Metric.sphere (0 : EuclideanSpace ℂ (Fin 0)) 1 = ∅ := by
      ext m; simp [Subsingleton.elim m 0]
    rw [optimalMaxMinGain_def, hemp, Set.image_empty, Real.sSup_empty]
  · have : NeZero N := ⟨hN⟩
    obtain ⟨mStar, _, hmStar⟩ := exists_beamformingMaxMinGain_eq_optimal h Ptx S
    rw [← hmStar]
    by_cases hS : 1 ≤ S ∧ S ≤ K
    · rw [beamformingMaxMinGain_eq_orderStatistic h Ptx mStar hS.1 hS.2,
        TauCeti.orderStatistic_def]
      exact mul_nonneg hPtx (channelPower_nonneg mStar _)
    · have hzero : beamformingMaxMinGain h Ptx mStar S = 0 := dite_eq_right hS
      exact hzero.ge

private lemma continuous_orderStatistic_comp_prod {X : Type*} [TopologicalSpace X] {n : ℕ}
    (idx : Fin n) (f : Fin n → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ TauCeti.orderStatistic idx (fun i ↦ f i x)) := by
  let p : Finset (Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).powersetCard ((idx : ℕ) + 1)
  have hcard_le : (idx : ℕ) + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; exact idx.2
  have hp : p.Nonempty := Finset.powersetCard_nonempty.mpr hcard_le
  have hpa : p.attach.Nonempty := Finset.attach_nonempty_iff.mpr hp
  have hs : ∀ s : p, s.1.Nonempty := fun s ↦ Finset.card_pos.mp (by
    rw [(Finset.mem_powersetCard.mp s.2).2]; omega)
  have hrepr : (fun x ↦ TauCeti.orderStatistic idx (fun i ↦ f i x)) =
      p.attach.inf' hpa fun s ↦ s.1.sup' (hs s) f := by
    ext x
    simp only [Finset.inf'_apply, Finset.sup'_apply]
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [TauCeti.orderStatistic_le_iff, Nat.lt_iff_add_one_le]
    simp only [Finset.inf'_le_iff, Finset.sup'_le_iff]
    constructor
    · intro hlt
      obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq hlt
      have hsp : s ∈ p := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
      exact ⟨⟨s, hsp⟩, Finset.mem_attach p ⟨s, hsp⟩,
        fun i hi ↦ (Finset.mem_filter.mp (hsub hi)).2⟩
    · rintro ⟨s, -, hsle⟩
      rw [← (Finset.mem_powersetCard.mp s.2).2]
      exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsle i hi⟩
  rw [hrepr]
  refine Finset.inf'_induction hpa (fun s ↦ s.1.sup' (hs s) f) (p := Continuous)
    (fun _ hf₁ _ hf₂ ↦ hf₁.inf hf₂) ?_
  intro s _
  exact Finset.sup'_induction (hs s) f (p := Continuous)
    (fun _ hf₁ _ hf₂ ↦ hf₁.sup hf₂) fun i _ ↦ hf i

/-- Continuity of `h ↦ optimalMaxMinGain h Ptx S`. -/
theorem continuous_optimalMaxMinGain (K N : ℕ) (Ptx : ℝ) (S : ℕ) :
    Continuous (fun h : Fin K → EuclideanSpace ℂ (Fin N) ↦ optimalMaxMinGain h Ptx S) := by
  have hjoint : Continuous fun p : (Fin K → EuclideanSpace ℂ (Fin N)) ×
      EuclideanSpace ℂ (Fin N) ↦ beamformingMaxMinGain p.1 Ptx p.2 S := by
    by_cases hS : 1 ≤ S ∧ S ≤ K
    · simp_rw [beamformingMaxMinGain_eq_orderStatistic _ Ptx _ hS.1 hS.2]
      refine continuous_orderStatistic_comp_prod ⟨K - S, by omega⟩ _ fun k ↦ ?_
      change Continuous fun p : (Fin K → EuclideanSpace ℂ (Fin N)) × EuclideanSpace ℂ (Fin N) ↦
        Ptx * ‖inner ℂ p.2 (p.1 k)‖ ^ 2
      exact continuous_const.mul
        ((continuous_snd.inner ((continuous_apply k).comp continuous_fst)).norm.pow 2)
    · have hzero : (fun p : (Fin K → EuclideanSpace ℂ (Fin N)) × EuclideanSpace ℂ (Fin N) ↦
          beamformingMaxMinGain p.1 Ptx p.2 S) = fun _ ↦ 0 := by
        ext p; exact dite_eq_right hS
      rw [hzero]; exact continuous_const
  simpa only [optimalMaxMinGain_def] using
    (isCompact_sphere (0 : EuclideanSpace ℂ (Fin N)) 1).continuous_sSup hjoint

/-- Continuity of `h ↦ optimalMseReal h Ptx S` (hence Borel measurability). -/
theorem measurable_optimalMseReal (K N : ℕ) (Ptx : ℝ) (S : ℕ) :
    Measurable (fun h : Fin K → EuclideanSpace ℂ (Fin N) ↦ optimalMseReal h Ptx S) :=
  (continuous_optimalMaxMinGain K N Ptx S).measurable.inv

/-- Unconditional nonnegativity of `optimalMseReal` when `0 ≤ Ptx`. -/
theorem optimalMseReal_nonneg {K N : ℕ} (h : Fin K → EuclideanSpace ℂ (Fin N))
    {Ptx : ℝ} (hPtx : 0 ≤ Ptx) (S : ℕ) :
    0 ≤ optimalMseReal h Ptx S :=
  inv_nonneg.mpr (optimalMaxMinGain_nonneg h hPtx S)

/-- Strict positivity of `optimalMseReal` whenever `Ptx > 0`, `1 ≤ S ≤ K`, and all channels
are nonzero. -/
theorem optimalMseReal_pos_of_ne_zero {K N S : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K) (hnz : ∀ k : Fin K, h k ≠ 0) :
    0 < optimalMseReal h Ptx S :=
  inv_pos.mpr (optimalMaxMinGain_pos_of_ne_zero h hPtx hS1 hSK hnz)

/-- Lower bound $0 < X^* \le X$ for any unit-norm beamformer with all channel inner products
nonzero. -/
theorem optimalMseReal_le_beamformingMseReal {K N S : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 < Ptx)
    (m : EuclideanSpace ℂ (Fin N)) (hm : ‖m‖ = 1) (hS1 : 1 ≤ S) (hSK : S ≤ K)
    (hm_inner : ∀ k : Fin K, inner ℂ m (h k) ≠ 0) :
    0 < optimalMseReal h Ptx S ∧ optimalMseReal h Ptx S ≤ beamformingMseReal h Ptx m S := by
  have hgain_pos : 0 < beamformingMaxMinGain h Ptx m S := by
    rw [← topGainSubset_inf_eq h Ptx m hS1 hSK, Finset.lt_inf'_iff]
    intro k _
    exact mul_pos hPtx ((channelPower_pos_iff m (h k)).mpr (hm_inner k))
  have hopt_ge : beamformingMaxMinGain h Ptx m S ≤ optimalMaxMinGain h Ptx S :=
    beamformingMaxMinGain_le_optimal h Ptx S hm
  have hopt_pos : 0 < optimalMaxMinGain h Ptx S := lt_of_lt_of_le hgain_pos hopt_ge
  rw [optimalMseReal_def, beamformingMseReal_eq_inv_gain h hPtx m hS1 hSK hm_inner]
  exact ⟨inv_pos.mpr hopt_pos, inv_anti₀ hgain_pos hopt_ge⟩

/-- Unconditional extended-nonnegative lower bound `optimalMseENNReal ≤ beamformingMseENNReal`
for all `0 ≤ Ptx`, `1 ≤ S ≤ K`, and `‖m‖ = 1`. -/
theorem optimalMseENNReal_le_beamformingMseENNReal {K N S : ℕ}
    (h : Fin K → EuclideanSpace ℂ (Fin N)) {Ptx : ℝ} (hPtx : 0 ≤ Ptx)
    (m : EuclideanSpace ℂ (Fin N)) (hm : ‖m‖ = 1) (hS1 : 1 ≤ S) (hSK : S ≤ K) :
    optimalMseENNReal h Ptx S ≤ beamformingMseENNReal h Ptx m S := by
  rw [optimalMseENNReal_def, beamformingMseENNReal_eq_inv_gain h hPtx m hS1 hSK]
  exact ENNReal.inv_le_inv.mpr
    (ENNReal.ofReal_le_ofReal (beamformingMaxMinGain_le_optimal h Ptx S hm))

private lemma nat_choose_le_pow (K s : ℕ) : K.choose s ≤ K ^ s := by
  have h1 : K.choose s ≤ s.factorial * K.choose s :=
    Nat.le_mul_of_pos_left _ (Nat.factorial_pos s)
  rw [← Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact h1.trans (Nat.descFactorial_le_pow K s)

private lemma tail_eq_sum_beamformingMseReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) {y : ℝ} (hy : 0 < y) :
    P.real {ω | y < beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S} =
      ∑ s ∈ Finset.range S,
        (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * y)⁻¹)) *
          (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s) := by
  let X : Ω → ℝ := fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S
  have hX_aem : AEMeasurable X P :=
    aemeasurable_beamformingMseReal Ptx hm_meas fun k ↦ (hlaw_h k).aemeasurable
  have hcompl_set : {ω | y < X ω} = ({ω | X ω ≤ y})ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hnull : NullMeasurableSet {ω | X ω ≤ y} P := hX_aem.nullMeasurable measurableSet_Iic
  have hmeas_eq : P {ω | y < X ω} = 1 - P {ω | X ω ≤ y} := by
    rw [hcompl_set, measure_compl₀ hnull (measure_ne_top P _), measure_univ]
  have hreal_eq : P.real {ω | y < X ω} = 1 - P.real {ω | X ω ≤ y} := by
    rw [measureReal_def, hmeas_eq,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one, measureReal_def]
  rw [hreal_eq, measureReal_beamformingMseReal_le hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h
    hindep_mh y, beamformingMseCdf_of_pos K S hy]
  ring

private lemma tail_bound_beamformingMseReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) {ε y : ℝ} (hε : 0 < ε) (hy : ε ≤ y) :
    P.real {ω | y < beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S} ≤
      (S : ℝ) * (K : ℝ) ^ (S - 1) * (1 - Real.exp (-(Ptx * ε)⁻¹)) ^ (K - S - 1) *
        Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by
  have hy_pos : 0 < y := hε.trans_le hy
  rw [tail_eq_sum_beamformingMseReal hPtx hS1 (by omega) hm_norm hm_meas hindep_h hlaw_h
    hindep_mh hy_pos]
  let r : ℝ := 1 - Real.exp (-(Ptx * ε)⁻¹)
  have hPε_pos : 0 < (Ptx * ε)⁻¹ := inv_pos.mpr (mul_pos hPtx hε)
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPε_pos.le))
  have hr_le_one : r ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
  have hPy_pos : 0 < (Ptx * y)⁻¹ := inv_pos.mpr (mul_pos hPtx hy_pos)
  have h1p_nonneg : 0 ≤ 1 - Real.exp (-(Ptx * y)⁻¹) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hPy_pos.le))
  have h1p_le_r : 1 - Real.exp (-(Ptx * y)⁻¹) ≤ r := by
    dsimp [r]
    have hle : -(Ptx * ε)⁻¹ ≤ -(Ptx * y)⁻¹ :=
      neg_le_neg (inv_anti₀ (mul_pos hPtx hε) (mul_le_mul_of_nonneg_left hy hPtx.le))
    exact sub_le_sub_left (Real.exp_le_exp.mpr hle) 1
  have h1p_le_inv : 1 - Real.exp (-(Ptx * y)⁻¹) ≤ (Ptx * y)⁻¹ := by
    linarith [Real.add_one_le_exp (-(Ptx * y)⁻¹)]
  have hy_rpow : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
    rw [Real.rpow_neg hy_pos.le]
    norm_cast
  have hterm : ∀ s ∈ Finset.range S,
      (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * y)⁻¹)) *
          (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s) ≤
        (K : ℝ) ^ (S - 1) * r ^ (K - S - 1) * Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by
    intro s hs
    have hs_lt : s < S := Finset.mem_range.mp hs
    have hK_ge1 : 1 ≤ K := by omega
    have hch : (K.choose s : ℝ) ≤ (K : ℝ) ^ (S - 1) := by
      exact_mod_cast (nat_choose_le_pow K s).trans (Nat.pow_le_pow_right hK_ge1 (by omega))
    have hexp_le : Real.exp (-((s : ℝ) * (Ptx * y)⁻¹)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg s) hPy_pos.le))
    have hKs : K - s = (K - s - 2) + 2 := by omega
    have hKs_ge : K - S - 1 ≤ K - s - 2 := by omega
    have hpow_tail : (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s - 2) ≤ r ^ (K - S - 1) :=
      (pow_le_pow_left₀ h1p_nonneg h1p_le_r _).trans
        (pow_le_pow_of_le_one hr_nonneg hr_le_one hKs_ge)
    have hpow_sq : (1 - Real.exp (-(Ptx * y)⁻¹)) ^ 2 ≤ Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by
      calc (1 - Real.exp (-(Ptx * y)⁻¹)) ^ 2
          ≤ ((Ptx * y)⁻¹) ^ 2 := pow_le_pow_left₀ h1p_nonneg h1p_le_inv 2
        _ = Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by simp only [hy_rpow, mul_inv, mul_pow, inv_pow]
    have hpow_full : (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s) ≤
        r ^ (K - S - 1) * (Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ)) := by
      rw [hKs, pow_add]
      exact mul_le_mul hpow_tail hpow_sq (sq_nonneg _) (pow_nonneg hr_nonneg _)
    calc
      (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * y)⁻¹)) *
          (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s)
          ≤ (K : ℝ) ^ (S - 1) * 1 * (r ^ (K - S - 1) * (Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ))) := by
        refine mul_le_mul (mul_le_mul hch hexp_le (Real.exp_pos _).le (by positivity)) hpow_full
          (pow_nonneg h1p_nonneg _) (by positivity)
      _ = (K : ℝ) ^ (S - 1) * r ^ (K - S - 1) * Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by ring
  calc
    ∑ s ∈ Finset.range S,
        (K.choose s : ℝ) * Real.exp (-((s : ℝ) * (Ptx * y)⁻¹)) *
          (1 - Real.exp (-(Ptx * y)⁻¹)) ^ (K - s)
        ≤ ∑ _s ∈ Finset.range S,
          (K : ℝ) ^ (S - 1) * r ^ (K - S - 1) * Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) :=
      Finset.sum_le_sum hterm
    _ = (S : ℝ) * (K : ℝ) ^ (S - 1) * r ^ (K - S - 1) * Ptx⁻¹ ^ 2 * y ^ (-2 : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Finite expectation (`Integrable`) of `beamformingMseReal` whenever `K ≥ S + 1`, `S ≥ 1`,
`Ptx > 0`, channels are i.i.d. complex Gaussian, and `m` is an independent unit-norm vector. -/
theorem integrable_beamformingMseReal {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    Integrable (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S) P := by
  let X : Ω → ℝ := fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S
  have hX_aem : AEMeasurable X P :=
    aemeasurable_beamformingMseReal Ptx hm_meas fun k ↦ (hlaw_h k).aemeasurable
  have hX_nn : 0 ≤ᵐ[P] X :=
    Eventually.of_forall fun ω ↦ beamformingMseReal_nonneg _ hPtx.le (m ω) S
  have hlin_eq := lintegral_eq_lintegral_meas_lt P hX_nn hX_aem
  have hsplit : (∫⁻ y in Ioi (0 : ℝ), P {ω | y < X ω}) =
      (∫⁻ y in Ioc (0 : ℝ) 1, P {ω | y < X ω}) +
        (∫⁻ y in Ioi (1 : ℝ), P {ω | y < X ω}) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
      lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have hpart1 : ∫⁻ y in Ioc (0 : ℝ) 1, P {ω | y < X ω} < ∞ := by
    calc ∫⁻ y in Ioc (0 : ℝ) 1, P {ω | y < X ω}
        ≤ ∫⁻ _y in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
          setLIntegral_mono' measurableSet_Ioc fun y _ ↦ prob_le_one
      _ = volume (Ioc (0 : ℝ) 1) := by rw [setLIntegral_const, one_mul]
      _ < ∞ := by rw [Real.volume_Ioc]; simp
  let C : ℝ := (S : ℝ) * (K : ℝ) ^ (S - 1) * (1 - Real.exp (-(Ptx * 1)⁻¹)) ^ (K - S - 1) *
    Ptx⁻¹ ^ 2
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ 1 - Real.exp (-(Ptx * 1)⁻¹) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr (mul_nonneg hPtx.le
        zero_le_one))))
    dsimp [C]; positivity
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hlin_rpow : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (y ^ (-2 : ℝ)) < ∞ := by
    have hcongr : ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (y ^ (-2 : ℝ)) =
        ∫⁻ y in Ioi (1 : ℝ), ‖y ^ (-2 : ℝ)‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg ((zero_lt_one.trans hy).le) _)]
    rw [hcongr]
    exact hint_rpow.2
  have hpart2 : ∫⁻ y in Ioi (1 : ℝ), P {ω | y < X ω} < ∞ := by
    have hmono : ∫⁻ y in Ioi (1 : ℝ), P {ω | y < X ω} ≤
        ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal C * ENNReal.ofReal (y ^ (-2 : ℝ)) := by
      refine setLIntegral_mono' measurableSet_Ioi fun y hy ↦ ?_
      have hbd := tail_bound_beamformingMseReal hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h
        hindep_mh zero_lt_one (le_of_lt hy)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
        ← ENNReal.ofReal_mul hC_nn]
      exact ENNReal.ofReal_le_ofReal hbd
    rw [lintegral_const_mul _
        (by fun_prop : Measurable fun y : ℝ ↦ ENNReal.ofReal (y ^ (-2 : ℝ)))]
      at hmono
    exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlin_rpow)
  have hfin : ∫⁻ ω, ‖X ω‖ₑ ∂P < ∞ := by
    have hcongr : ∫⁻ ω, ‖X ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hX_nn] with ω hω
      exact Real.eNorm_of_nonneg hω
    rw [hcongr, hlin_eq, hsplit]
    exact ENNReal.add_lt_top.mpr ⟨hpart1, hpart2⟩
  exact ⟨hX_aem.aestronglyMeasurable, hfin⟩

/-- Fixed-beamformer specialization of `integrable_beamformingMseReal`. -/
theorem integrable_beamformingMseReal_fixed {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {m : EuclideanSpace ℂ (Fin N)} (hm : ‖m‖ = 1)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    Integrable (fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx m S) P :=
  integrable_beamformingMseReal hPtx hS1 hSK (Eventually.of_forall fun _ ↦ hm) aemeasurable_const
    hindep_h hlaw_h (indepFun_const_left _ _)

private lemma exists_unit_vector_fin (N : ℕ) [NeZero N] :
    ∃ m₀ : EuclideanSpace ℂ (Fin N), ‖m₀‖ = 1 := by
  let i₀ : Fin N := ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩
  refine ⟨EuclideanSpace.single i₀ (1 : ℂ), ?_⟩
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin N)).1 i₀

/-- Finite expectation (`Integrable`) of `optimalMseReal` whenever `N ≥ 1`, `K ≥ S + 1`,
`S ≥ 1`, `Ptx > 0`, and channels are i.i.d. complex Gaussian. -/
theorem integrable_optimalMseReal {K N S : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P) :
    Integrable (fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S) P := by
  obtain ⟨m₀, hm₀⟩ := exists_unit_vector_fin N
  have hint_dom := integrable_beamformingMseReal_fixed hPtx hS1 hSK hm₀ hindep_h hlaw_h
  have hae_ne := (iIndepFun_and_hasLaw_invChannelPower_fixed Ptx hm₀ hindep_h hlaw_h).2.2
  have hopt_aem : AEMeasurable (fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S) P :=
    (measurable_optimalMseReal K N Ptx S).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun k ↦ (hlaw_h k).aemeasurable)
  refine hint_dom.mono' hopt_aem.aestronglyMeasurable ?_
  filter_upwards [hae_ne] with ω hω
  have hle := optimalMseReal_le_beamformingMseReal (fun k ↦ h k ω) hPtx m₀ hm₀ hS1
    (by omega) hω
  rw [Real.norm_of_nonneg hle.1.le]
  exact hle.2

/-- Strict positivity and domination $0 < \mathbb{E}(X^*) \le \mathbb{E}(X)$ when
`N ≥ 1`, `K ≥ S + 1`, `S ≥ 1`, and `Ptx > 0`. -/
theorem integral_optimalMseReal_pos_and_le {K N S : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) :
    0 < ∫ ω, optimalMseReal (fun k ↦ h k ω) Ptx S ∂P ∧
      ∫ ω, optimalMseReal (fun k ↦ h k ω) Ptx S ∂P ≤
        ∫ ω, beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ∂P := by
  have hint_opt := integrable_optimalMseReal hPtx hS1 hSK hindep_h hlaw_h
  have hint_rand := integrable_beamformingMseReal hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h
    hindep_mh
  have hae_ne := (iIndepFun_and_hasLaw_invChannelPower Ptx hm_norm hm_meas hindep_h hlaw_h
    hindep_mh).2.2
  have hae_pos_le : ∀ᵐ ω ∂P,
      0 < optimalMseReal (fun k ↦ h k ω) Ptx S ∧
        optimalMseReal (fun k ↦ h k ω) Ptx S ≤
          beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S := by
    filter_upwards [hm_norm, hae_ne] with ω hω_norm hω_ne
    exact optimalMseReal_le_beamformingMseReal (fun k ↦ h k ω) hPtx (m ω) hω_norm hS1
      (by omega) hω_ne
  have hpos : 0 < ∫ ω, optimalMseReal (fun k ↦ h k ω) Ptx S ∂P := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ optimalMseReal_nonneg _ hPtx.le S) hint_opt]
    have hsupp_ae : ∀ᵐ ω ∂P, ω ∈ Function.support fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S :=
      hae_pos_le.mono fun _ hω ↦ ne_of_gt hω.1
    have hcomp0 : P (Function.support fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S)ᶜ = 0 :=
      ae_iff.mp hsupp_ae
    have huniv : P Set.univ ≤
        P (Function.support fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S) +
          P (Function.support fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S)ᶜ := by
      rw [← Set.union_compl_self (Function.support fun ω ↦ optimalMseReal (fun k ↦ h k ω) Ptx S)]
      exact measure_union_le _ _
    rw [measure_univ, hcomp0, add_zero] at huniv
    exact zero_lt_one.trans_le huniv
  exact ⟨hpos, integral_mono_ae hint_opt hint_rand (hae_pos_le.mono fun _ hω ↦ hω.2)⟩

private lemma integral_beamformingMseReal_le_eps_add {K N S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S) (hSK : S + 1 ≤ K)
    {m : Ω → EuclideanSpace ℂ (Fin N)} (hm_norm : ∀ᵐ ω ∂P, ‖m ω‖ = 1)
    (hm_meas : AEMeasurable m P)
    {h : Fin K → Ω → EuclideanSpace ℂ (Fin N)} (hindep_h : iIndepFun h P)
    (hlaw_h : ∀ k : Fin K, HasLaw (h k) (complexGaussianEuclideanMeasure N 1) P)
    (hindep_mh : IndepFun m (fun ω k ↦ h k ω) P) {ε : ℝ} (hε : 0 < ε) :
    ∫ ω, beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S ∂P ≤
      ε + (S : ℝ) * (K : ℝ) ^ (S - 1) * (1 - Real.exp (-(Ptx * ε)⁻¹)) ^ (K - S - 1) *
        Ptx⁻¹ ^ 2 * ε⁻¹ := by
  let X : Ω → ℝ := fun ω ↦ beamformingMseReal (fun k ↦ h k ω) Ptx (m ω) S
  have hint_X := integrable_beamformingMseReal hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h
    hindep_mh
  have hX_nn : 0 ≤ᵐ[P] X :=
    Eventually.of_forall fun ω ↦ beamformingMseReal_nonneg _ hPtx.le (m ω) S
  rw [hint_X.integral_eq_integral_meas_lt hX_nn]
  let g : ℝ → ℝ := fun y ↦ P.real {ω | y < X ω}
  have hg_meas : Measurable g :=
    Measurable.ennreal_toReal (Antitone.measurable fun _ _ hxy ↦
      measure_mono fun _ hω ↦ lt_of_le_of_lt hxy hω)
  have hg_int_Ioi0 : IntegrableOn g (Ioi 0) volume := by
    have hlin_fin : ∫⁻ y in Ioi (0 : ℝ), ‖g y‖ₑ < ∞ := by
      have hcongr : ∫⁻ y in Ioi (0 : ℝ), ‖g y‖ₑ = ∫⁻ y in Ioi (0 : ℝ), P {ω | y < X ω} := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [Real.eNorm_of_nonneg measureReal_nonneg, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
      rw [hcongr, ← lintegral_eq_lintegral_meas_lt P hX_nn hint_X.aemeasurable]
      have hcongrX : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P = ∫⁻ ω, ‖X ω‖ₑ ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hX_nn] with ω hω
        exact (Real.eNorm_of_nonneg hω).symm
      rw [hcongrX]
      exact hint_X.2
    exact ⟨hg_meas.aestronglyMeasurable, hlin_fin⟩
  have hg_int_Ioc : IntegrableOn g (Ioc 0 ε) volume :=
    hg_int_Ioi0.mono_set Ioc_subset_Ioi_self
  have hg_int_Ioi : IntegrableOn g (Ioi ε) volume :=
    hg_int_Ioi0.mono_set (Ioi_subset_Ioi hε.le)
  have hsplit : ∫ y in Ioi (0 : ℝ), g y = (∫ y in Ioc (0 : ℝ) ε, g y) + ∫ y in Ioi ε, g y := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hg_int_Ioc hg_int_Ioi]
  have hpart1 : ∫ y in Ioc (0 : ℝ) ε, g y ≤ ε := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 ε) volume := by simp
    calc ∫ y in Ioc (0 : ℝ) ε, g y
        ≤ ∫ _y in Ioc (0 : ℝ) ε, (1 : ℝ) :=
          setIntegral_mono_on hg_int_Ioc hconst measurableSet_Ioc fun y _ ↦
            measureReal_le_one
      _ = ε := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hε.le, sub_zero]
  let C : ℝ := (S : ℝ) * (K : ℝ) ^ (S - 1) * (1 - Real.exp (-(Ptx * ε)⁻¹)) ^ (K - S - 1) *
    Ptx⁻¹ ^ 2
  have hC_nn : 0 ≤ C := by
    have h1 : 0 ≤ 1 - Real.exp (-(Ptx * ε)⁻¹) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (inv_nonneg.mpr (mul_nonneg hPtx.le hε.le))))
    dsimp [C]; positivity
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Ioi ε) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hε
  have hint_Crpow : IntegrableOn (fun y : ℝ ↦ C * y ^ (-2 : ℝ)) (Ioi ε) volume :=
    hint_rpow.const_mul C
  have hval_rpow : ∫ y in Ioi ε, y ^ (-2 : ℝ) = ε⁻¹ := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hε]
    norm_num [Real.rpow_neg_one]
  have hpart2 : ∫ y in Ioi ε, g y ≤ C * ε⁻¹ := by
    calc ∫ y in Ioi ε, g y
        ≤ ∫ y in Ioi ε, C * y ^ (-2 : ℝ) :=
          setIntegral_mono_on hg_int_Ioi hint_Crpow measurableSet_Ioi fun y hy ↦
            tail_bound_beamformingMseReal hPtx hS1 hSK hm_norm hm_meas hindep_h hlaw_h
              hindep_mh hε (le_of_lt hy)
      _ = C * ∫ y in Ioi ε, y ^ (-2 : ℝ) := integral_const_mul C _
      _ = C * ε⁻¹ := by rw [hval_rpow]
  rw [hsplit]
  exact add_le_add hpart1 hpart2

/-- Asymptotic optimality of random aggregate beamforming (expected random-beamforming MSE
vanishes as $K \to \infty$ for fixed $S \ge 1$ and $P > 0$). -/
theorem tendsto_integral_beamformingMseReal {N S : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx) (hS1 : 1 ≤ S)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {m : (K : ℕ) → Ω K → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ K, ∀ᵐ ω ∂(P K), ‖m K ω‖ = 1)
    (hm_meas : ∀ K, AEMeasurable (m K) (P K))
    {h : (K : ℕ) → Fin K → Ω K → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ K, iIndepFun (h K) (P K))
    (hlaw_h : ∀ K k, HasLaw (h K k) (complexGaussianEuclideanMeasure N 1) (P K))
    (hindep_mh : ∀ K, IndepFun (m K) (fun ω k ↦ h K k ω) (P K)) :
    Tendsto (fun K ↦ ∫ ω, beamformingMseReal (fun k ↦ h K k ω) Ptx (m K ω) S ∂(P K))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  let r : ℝ := 1 - Real.exp (-(Ptx * ε)⁻¹)
  have hPε_pos : 0 < (Ptx * ε)⁻¹ := inv_pos.mpr (mul_pos hPtx hε)
  have hr_pos : 0 < r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hPε_pos))
  have hr_lt_one : r < 1 := sub_lt_self 1 (Real.exp_pos _)
  have hpow_lim : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ (S - 1) * r ^ K) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one (S - 1) hr_pos.le hr_lt_one
  have hcoeff_lim : Tendsto
      (fun K : ℕ ↦ ((S : ℝ) * Ptx⁻¹ ^ 2 * ε⁻¹ / r ^ (S + 1)) * ((K : ℝ) ^ (S - 1) * r ^ K))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow_lim.const_mul _
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hcoeff_lim) (δ / 2) (half_pos hδ)
  refine ⟨max K₀ (S + 1), fun K hK ↦ ?_⟩
  have hK_ge_K₀ : K₀ ≤ K := (le_max_left _ _).trans hK
  have hSK : S + 1 ≤ K := (le_max_right _ _).trans hK
  have hint_nonneg : 0 ≤ ∫ ω, beamformingMseReal (fun k ↦ h K k ω) Ptx (m K ω) S ∂(P K) :=
    integral_nonneg fun ω ↦ beamformingMseReal_nonneg _ hPtx.le (m K ω) S
  have hbd := integral_beamformingMseReal_le_eps_add hPtx hS1 hSK (hm_norm K) (hm_meas K)
    (hindep_h K) (hlaw_h K) (hindep_mh K) hε
  have hr_pow_eq : r ^ (K - S - 1) = r ^ K / r ^ (S + 1) := by
    have hr_ne : r ^ (S + 1) ≠ 0 := pow_ne_zero _ hr_pos.ne'
    rw [eq_div_iff hr_ne, ← pow_add, show K - S - 1 + (S + 1) = K by omega]
  have hcoeff_eq : (S : ℝ) * (K : ℝ) ^ (S - 1) * r ^ (K - S - 1) * Ptx⁻¹ ^ 2 * ε⁻¹ =
      ((S : ℝ) * Ptx⁻¹ ^ 2 * ε⁻¹ / r ^ (S + 1)) * ((K : ℝ) ^ (S - 1) * r ^ K) := by
    rw [hr_pow_eq]; ring
  have hsmall := hK₀ K hK_ge_K₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nonneg]
  rw [hcoeff_eq] at hbd
  dsimp only [ε] at hbd
  linarith

/-- Fixed-beamformer specialization of `tendsto_integral_beamformingMseReal`. -/
theorem tendsto_integral_beamformingMseReal_fixed {N S : ℕ} {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {m_vec : EuclideanSpace ℂ (Fin N)} (hm : ‖m_vec‖ = 1)
    {h : (K : ℕ) → Fin K → Ω K → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ K, iIndepFun (h K) (P K))
    (hlaw_h : ∀ K k, HasLaw (h K k) (complexGaussianEuclideanMeasure N 1) (P K)) :
    Tendsto (fun K ↦ ∫ ω, beamformingMseReal (fun k ↦ h K k ω) Ptx m_vec S ∂(P K))
      atTop (𝓝 0) :=
  tendsto_integral_beamformingMseReal hPtx hS1 (fun _ ↦ Eventually.of_forall fun _ ↦ hm)
    (fun _ ↦ aemeasurable_const) hindep_h hlaw_h (fun _ ↦ indepFun_const_left _ _)

/-- Asymptotic vanishing of the optimal expected MSE $\mathbb{E}(X^*) \to 0$ as $K \to \infty$
for fixed $S \ge 1$, $N \ge 1$, and $P > 0$. -/
theorem tendsto_integral_optimalMseReal {N S : ℕ} [NeZero N] {Ptx : ℝ} (hPtx : 0 < Ptx)
    (hS1 : 1 ≤ S)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {h : (K : ℕ) → Fin K → Ω K → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ K, iIndepFun (h K) (P K))
    (hlaw_h : ∀ K k, HasLaw (h K k) (complexGaussianEuclideanMeasure N 1) (P K)) :
    Tendsto (fun K ↦ ∫ ω, optimalMseReal (fun k ↦ h K k ω) Ptx S ∂(P K)) atTop (𝓝 0) := by
  obtain ⟨m₀, hm₀⟩ := exists_unit_vector_fin N
  have hupper := tendsto_integral_beamformingMseReal_fixed hPtx hS1 hm₀ hindep_h hlaw_h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Eventually.of_forall fun K ↦ integral_nonneg fun ω ↦ optimalMseReal_nonneg _ hPtx.le S
  · filter_upwards [eventually_ge_atTop (S + 1)] with K hK
    exact (integral_optimalMseReal_pos_and_le hPtx hS1 hK (Eventually.of_forall fun _ ↦ hm₀)
      aemeasurable_const (hindep_h K) (hlaw_h K) (indepFun_const_left _ _)).2

/-- Asymptotic optimality gap $\mathbb{E}(X_K) - \mathbb{E}(X_K^*) \to 0$ as $K \to \infty$
for fixed $S \ge 1$, $N \ge 1$, and $P > 0$. -/
theorem tendsto_integral_beamformingMseReal_sub_optimalMseReal {N S : ℕ} [NeZero N] {Ptx : ℝ}
    (hPtx : 0 < Ptx) (hS1 : 1 ≤ S)
    {Ω : ℕ → Type*} [∀ K, MeasurableSpace (Ω K)]
    {P : (K : ℕ) → Measure (Ω K)} [∀ K, IsProbabilityMeasure (P K)]
    {m : (K : ℕ) → Ω K → EuclideanSpace ℂ (Fin N)}
    (hm_norm : ∀ K, ∀ᵐ ω ∂(P K), ‖m K ω‖ = 1)
    (hm_meas : ∀ K, AEMeasurable (m K) (P K))
    {h : (K : ℕ) → Fin K → Ω K → EuclideanSpace ℂ (Fin N)}
    (hindep_h : ∀ K, iIndepFun (h K) (P K))
    (hlaw_h : ∀ K k, HasLaw (h K k) (complexGaussianEuclideanMeasure N 1) (P K))
    (hindep_mh : ∀ K, IndepFun (m K) (fun ω k ↦ h K k ω) (P K)) :
    Tendsto (fun K ↦
        (∫ ω, beamformingMseReal (fun k ↦ h K k ω) Ptx (m K ω) S ∂(P K)) -
        (∫ ω, optimalMseReal (fun k ↦ h K k ω) Ptx S ∂(P K)))
      atTop (𝓝 0) := by
  simpa only [sub_zero] using
    (tendsto_integral_beamformingMseReal hPtx hS1 hm_norm hm_meas hindep_h hlaw_h
      hindep_mh).sub (tendsto_integral_optimalMseReal hPtx hS1 hindep_h hlaw_h)

end Papers.arxiv_2403_18946

end
