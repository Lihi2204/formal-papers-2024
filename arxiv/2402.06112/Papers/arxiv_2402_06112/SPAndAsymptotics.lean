module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Clare, "A universal robust bound
   for the intrinsic Bayes factor", arXiv:2402.06112, https://arxiv.org/abs/2402.06112. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_06112.Defs

import PaperLib.Statistics.Asymptotic.MEstimator
import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# SP Priors, SP Bayes Factors, Asymptotic Superiority, and Ghosh--Samanta Equivalence

Formalization of Chapter 3 (Theorem 3.3.1; prose: Theorem 3.1), Chapter 4 (Definitions 4--7 and
Theorems 4.3.1--4.3.2), and Chapter 9 (Ghosh--Samanta equivalence) of `arXiv:2402.06112`.

## Main declarations

- **Chapter 3 (Theorem 3.3.1, prose: Theorem 3.1, lines 369--386)**: `marginal_laplace_lower_bound`,
  `marginal_laplace_upper_bound`, `ibfLowerBound_laplace_ge`,
  `tendsto_ibfLowerBound_atTop_of_laplace`,
  `tendsto_sellkeLowerBound_div_ibfLowerBound_of_laplace`,
  `theorem3_1_ibfLowerBound_of_wilksLRStat`.
- **Chapter 4 (Definitions 4--7 & Theorem 4.3.1, lines 508--546)**: `theoreticalSPPrior`,
  `integral_theoreticalSPPrior_eq_one`, `empiricalSPPrior`, `integral_empiricalSPPrior_eq_one`,
  `theoreticalSPBayesFactor10`, `theoreticalSPBayesFactor10_eq_mul_of_factor`,
  `empiricalSPBayesFactor10`, `empiricalSPBayesFactor01`,
  `empiricalSPBayesFactor10_eq_empIbfUpperBound`, `empiricalSPBayesFactor01_eq_empIbfLowerBound`.
- **Chapter 4 (Theorem 4.3.2, lines 566--589)**: `ae_eventually_exists_mem_of_iid_pos`,
  `ae_eventually_sup_eq_of_discrete_atom`, `ae_eventually_empiricalSPPrior_eq_theoreticalSPPrior`,
  `ae_eventually_empIbfUpperBound_eq_ibfUpperBound`, `ae_tendsto_min_dist`,
  `ae_tendsto_sup_of_continuousAt`, `ae_tendsto_empiricalMaximizer_of_wellSeparated`,
  `ae_tendsto_empiricalSPPrior_of_wellSeparated`, `ae_tendsto_empIbfUpperBound_of_continuousAt`,
  `ae_tendsto_empIbfUpperBound_div_ibfUpperBound`.
- **Chapter 9 (lines 2044--2088)**: `gsBayesFactor10`, `sSup_bayesFactor_eq_of_const_m1`,
  `gsBayesFactor10_eq_ibfUpperBound_of_const_m1`.
- **Non-vacuity witnesses**: `nonvacuity_empiricalSPBayesFactor10_eq_empIbfUpperBound`,
  `nonvacuity_theorem3_1_normalMean`.

## Source discrepancies

Theorem 4.3.2 (lines 566--589) is formalized in its repaired almost-sure form for i.i.d. samples:
empirical SP priors converge to the theoretical SP prior (eventually almost surely at a unique
discrete atom, and almost surely for empirical maximizers under a well-separated unique maximum
in metric spaces), while $\overline{B}^{I^*}_{10} = B^{SP*}_{10}$ converges almost surely in
ratio to $\overline{B}^I_{10}$ along growing samples rather than to $B^{SP}_{10}$ (which appends
the imaginary sample $y_T^*$). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Finset RealInnerProductSpace Topology

namespace Papers.arxiv_2402_06112

/-! ### Chapter 3, Theorem 3.3.1 (Theorem 3.1): Laplace Bounds and Asymptotic Superiority under
$H_0$ -/

section Theorem31

private lemma tendsto_const_mul_nat_rpow_atTop {c : ℝ} (hc : 0 < c) {k₀ k₁ : ℕ} (hk : k₀ < k₁) :
    Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2)) atTop atTop := by
  have hexp : 0 < (((k₁ - k₀ : ℕ) : ℝ) / 2) := by
    have hdiff : 0 < k₁ - k₀ := Nat.sub_pos_of_lt hk; positivity
  exact ((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

private lemma inv_sqrt_pow_eq_rpow_neg_half {k n : ℕ} (hn : 0 < n) :
    ((√(n : ℝ))⁻¹) ^ k = (n : ℝ) ^ (-(k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [show -(k : ℝ) / 2 = -((1 / 2 : ℝ) * (k : ℝ)) by ring, Real.rpow_neg hn_pos.le,
    Real.rpow_mul hn_pos.le, ← Real.sqrt_eq_rpow, Real.rpow_natCast, inv_pow]

/-- Laplace lower bound on a Euclidean marginal density: if `f d θ = exp (ℓ θ)`, the prior is
nonnegative and bounded below by `c₀ > 0` on `Metric.ball θ_hat δ`, and `ℓ` satisfies the local
quadratic lower envelope `ℓ θ_hat - (n * M₀ / 2) * ‖θ - θ_hat‖ ^ 2 ≤ ℓ θ` on `ball θ_hat δ`, then
`marginal volume f prior d` is bounded below by an explicit $O(n^{-k/2}) \exp(\ell(\hat{\theta}))$
term. -/
theorem marginal_laplace_lower_bound {Data : Type*} {k n : ℕ}
    {f : Data → EuclideanSpace ℝ (Fin k) → ℝ}
    {ℓ prior : EuclideanSpace ℝ (Fin k) → ℝ} {d : Data} {θ_hat : EuclideanSpace ℝ (Fin k)}
    {δ c₀ M₀ : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀)
    (hf : ∀ θ, f d θ = Real.exp (ℓ θ)) (hprior_nn : ∀ θ, 0 ≤ prior θ)
    (hprior_lo : ∀ θ ∈ Metric.ball θ_hat δ, c₀ ≤ prior θ)
    (hℓ_lo : ∀ θ ∈ Metric.ball θ_hat δ, ℓ θ_hat - ((n : ℝ) * M₀ / 2) * ‖θ - θ_hat‖ ^ 2 ≤ ℓ θ)
    (hint : Integrable (fun θ ↦ f d θ * prior θ) volume) :
    c₀ * (2 * (δ / (√(k : ℝ) + 1)) * Real.exp (-(M₀ * (δ / (√(k : ℝ) + 1)) ^ 2 / 2))) ^ k *
        Real.exp (ℓ θ_hat) * (n : ℝ) ^ (-(k : ℝ) / 2) ≤
      marginal volume f prior d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set τ : ℝ := δ / (√(k : ℝ) + 1)
  have hτ : 0 < τ := div_pos hδ (by positivity)
  set r : ℝ := τ / √(n : ℝ)
  have hr : 0 < r := div_pos hτ (Real.sqrt_pos.mpr hn_pos)
  set Q : Set (Fin k → ℝ) := Set.univ.pi fun i ↦ Set.Ioo (θ_hat.ofLp i - r) (θ_hat.ofLp i + r)
  have hQ_meas : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hQ_vol : (volume Q).toReal = (2 * r) ^ k := by
    change ((Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) Q).toReal = (2 * r) ^ k
    rw [Measure.pi_pi]
    have h1 : ∀ i : Fin k, volume (Set.Ioo (θ_hat.ofLp i - r) (θ_hat.ofLp i + r)) =
        ENNReal.ofReal (2 * r) := fun i ↦ by rw [Real.volume_Ioo]; ring_nf
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
  have hQ_fin : volume Q ≠ ⊤ := by
    change (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)) Q ≠ ⊤
    rw [Measure.pi_pi]
    refine ENNReal.prod_ne_top fun i _ ↦ ?_
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hQ_ball : ∀ x ∈ Q, WithLp.toLp 2 x ∈ Metric.ball θ_hat δ ∧
      ((n : ℝ) * M₀ / 2) * ‖WithLp.toLp 2 x - θ_hat‖ ^ 2 ≤ (k : ℝ) * (M₀ * τ ^ 2 / 2) := by
    intro x hx
    have hcoord : ∀ i : Fin k, (x i - θ_hat.ofLp i) ^ 2 ≤ r ^ 2 := fun i ↦ by
      have hi := hx i (Set.mem_univ i)
      have habs : |x i - θ_hat.ofLp i| ≤ r := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      exact sq_le_sq.mpr (by rw [abs_of_pos hr]; exact habs)
    have hnorm_sq : ‖WithLp.toLp 2 x - θ_hat‖ ^ 2 ≤ (k : ℝ) * r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ i : Fin k, ‖(WithLp.toLp 2 x - θ_hat).ofLp i‖ ^ 2
          = ∑ i : Fin k, (x i - θ_hat.ofLp i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _i : Fin k, r ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (k : ℝ) * r ^ 2 := by simp
    have hr_sq : (n : ℝ) * r ^ 2 = τ ^ 2 := by
      dsimp only [r]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    have hball : ‖WithLp.toLp 2 x - θ_hat‖ < δ := by
      have hkr : (k : ℝ) * r ^ 2 ≤ (k : ℝ) * τ ^ 2 := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
        exact mul_le_mul_of_nonneg_left
          (by rw [← hr_sq]; exact le_mul_of_one_le_left (sq_nonneg r) h1n) (Nat.cast_nonneg k)
      have hkt : (k : ℝ) * τ ^ 2 < δ ^ 2 := by
        dsimp only [τ]
        rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        have hk_lt : (k : ℝ) < (√(k : ℝ) + 1) ^ 2 := by
          nlinarith [Real.sq_sqrt (Nat.cast_nonneg k), Real.sqrt_nonneg (k : ℝ)]
        nlinarith [sq_pos_of_pos hδ]
      nlinarith [norm_nonneg (WithLp.toLp 2 x - θ_hat), lt_of_le_of_lt hkr hkt]
    refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hball, ?_⟩
    calc ((n : ℝ) * M₀ / 2) * ‖WithLp.toLp 2 x - θ_hat‖ ^ 2
        ≤ ((n : ℝ) * M₀ / 2) * ((k : ℝ) * r ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      _ = (k : ℝ) * (M₀ * ((n : ℝ) * r ^ 2) / 2) := by ring
      _ = (k : ℝ) * (M₀ * τ ^ 2 / 2) := by rw [hr_sq]
  set C : ℝ := c₀ * Real.exp (ℓ θ_hat) * Real.exp (-((k : ℝ) * (M₀ * τ ^ 2 / 2)))
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin k → ℝ))) volume volume :=
    PiLp.volume_preserving_toLp (Fin k)
  rw [marginal_def, ← hmp.integral_comp']
  have hint_pi : Integrable (fun x : Fin k → ℝ ↦
      f d (WithLp.toLp 2 x) * prior (WithLp.toLp 2 x)) volume :=
    (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding).mpr hint
  have hset_le : ∫ x in Q, C ∂volume ≤
      ∫ x in Q, f d (WithLp.toLp 2 x) * prior (WithLp.toLp 2 x) ∂volume := by
    refine setIntegral_mono_on (integrableOn_const hQ_fin) hint_pi.integrableOn hQ_meas
      fun x hx ↦ ?_
    obtain ⟨hmem, hquad⟩ := hQ_ball x hx
    rw [hf]
    calc C = Real.exp (ℓ θ_hat - (k : ℝ) * (M₀ * τ ^ 2 / 2)) * c₀ := by
            dsimp only [C]; rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (ℓ (WithLp.toLp 2 x)) * prior (WithLp.toLp 2 x) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith [hℓ_lo _ hmem]))
            (hprior_lo _ hmem) hc₀.le (Real.exp_pos _).le
  have hfull_le : ∫ x in Q, f d (WithLp.toLp 2 x) * prior (WithLp.toLp 2 x) ∂volume ≤
      ∫ x : Fin k → ℝ, f d (WithLp.toLp 2 x) * prior (WithLp.toLp 2 x) ∂volume :=
    setIntegral_le_integral hint_pi (.of_forall fun x ↦ by
      dsimp only; rw [hf]; exact mul_nonneg (Real.exp_pos _).le (hprior_nn _))
  refine le_trans ?_ (hset_le.trans hfull_le)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hQ_vol]
  apply le_of_eq
  dsimp only [C, r]
  rw [show 2 * (τ / √(n : ℝ)) = (2 * τ) * (√(n : ℝ))⁻¹ by ring, mul_pow, mul_pow, mul_pow,
    show Real.exp (-((k : ℝ) * (M₀ * τ ^ 2 / 2))) = (Real.exp (-(M₀ * τ ^ 2 / 2))) ^ k by
      rw [← Real.exp_nat_mul]; congr 1; ring,
    inv_sqrt_pow_eq_rpow_neg_half hn]
  ring

/-- Laplace upper bound on a Euclidean marginal density: if `f d θ = exp (ℓ θ)`, the prior
satisfies `0 ≤ prior θ ≤ C₁`, and `ℓ` satisfies the quadratic upper envelope
`ℓ θ ≤ ℓ θ_hat - (n * m₁ / 2) * ‖θ - θ_hat‖ ^ 2` with `m₁ > 0`, then `marginal volume f prior d`
is bounded above by `C₁ * (√(2 * π / m₁)) ^ k * exp (ℓ θ_hat) * n ^ (-k / 2)`. -/
theorem marginal_laplace_upper_bound {Data : Type*} {k n : ℕ}
    {f : Data → EuclideanSpace ℝ (Fin k) → ℝ}
    {ℓ prior : EuclideanSpace ℝ (Fin k) → ℝ} {d : Data} {θ_hat : EuclideanSpace ℝ (Fin k)}
    {C₁ m₁ : ℝ} (hn : 0 < n) (hm₁ : 0 < m₁)
    (hf : ∀ θ, f d θ = Real.exp (ℓ θ)) (hprior_nn : ∀ θ, 0 ≤ prior θ)
    (hprior_hi : ∀ θ, prior θ ≤ C₁)
    (hℓ_hi : ∀ θ, ℓ θ ≤ ℓ θ_hat - ((n : ℝ) * m₁ / 2) * ‖θ - θ_hat‖ ^ 2) :
    marginal volume f prior d ≤
      C₁ * (√(2 * π / m₁)) ^ k * Real.exp (ℓ θ_hat) * (n : ℝ) ^ (-(k : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set a : ℝ := (n : ℝ) * m₁ / 2
  have ha : 0 < a := by positivity
  let G : EuclideanSpace ℝ (Fin k) → ℝ :=
    fun θ ↦ C₁ * Real.exp (ℓ θ_hat) * Real.exp (-a * ‖θ - θ_hat‖ ^ 2)
  have hG_toLp : ∀ x : Fin k → ℝ,
      G (WithLp.toLp 2 x) = C₁ * Real.exp (ℓ θ_hat) *
        ∏ i : Fin k, Real.exp (-a * (x i - θ_hat.ofLp i) ^ 2) := fun x ↦ by
    dsimp only [G]
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    congr 2; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  have hG_int_pi : Integrable (fun x : Fin k → ℝ ↦
      ∏ i : Fin k, Real.exp (-a * (x i - θ_hat.ofLp i) ^ 2)) volume :=
    Integrable.fintype_prod fun i ↦ (integrable_exp_neg_mul_sq ha).comp_sub_right (θ_hat.ofLp i)
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin k → ℝ))) volume volume :=
    PiLp.volume_preserving_toLp (Fin k)
  have hG_int : Integrable G volume := by
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
    have heq : G ∘ ⇑(MeasurableEquiv.toLp 2 (Fin k → ℝ)) = fun x : Fin k → ℝ ↦
        C₁ * Real.exp (ℓ θ_hat) * ∏ i : Fin k, Real.exp (-a * (x i - θ_hat.ofLp i) ^ 2) := by
      ext x; exact hG_toLp x
    rw [heq]; exact hG_int_pi.const_mul (C₁ * Real.exp (ℓ θ_hat))
  have hle : marginal volume f prior d ≤ ∫ θ, G θ ∂volume := by
    rw [marginal_def]
    refine integral_mono_of_nonneg (.of_forall fun θ ↦ by
      dsimp only; rw [hf]; exact mul_nonneg (Real.exp_pos _).le (hprior_nn θ))
      hG_int (.of_forall fun θ ↦ ?_)
    dsimp only; rw [hf]
    calc Real.exp (ℓ θ) * prior θ
        ≤ Real.exp (ℓ θ_hat - a * ‖θ - θ_hat‖ ^ 2) * C₁ :=
          mul_le_mul (Real.exp_le_exp.mpr (hℓ_hi θ)) (hprior_hi θ) (hprior_nn θ) (Real.exp_pos _).le
      _ = G θ := by
          dsimp only [G]
          rw [show ℓ θ_hat - a * ‖θ - θ_hat‖ ^ 2 = ℓ θ_hat + -a * ‖θ - θ_hat‖ ^ 2 by ring,
            Real.exp_add]; ring
  refine hle.trans_eq ?_
  rw [← hmp.integral_comp']
  have heq : (fun x : Fin k → ℝ ↦ G (MeasurableEquiv.toLp 2 (Fin k → ℝ) x)) = fun x : Fin k → ℝ ↦
      C₁ * Real.exp (ℓ θ_hat) * ∏ i : Fin k, Real.exp (-a * (x i - θ_hat.ofLp i) ^ 2) := by
    ext x; exact hG_toLp x
  rw [heq, integral_const_mul]
  change C₁ * Real.exp (ℓ θ_hat) *
      (∫ x : Fin k → ℝ, ∏ i : Fin k, Real.exp (-a * (x i - θ_hat.ofLp i) ^ 2) ∂Measure.pi _) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin k) (t : ℝ) ↦ Real.exp (-a * (t - θ_hat.ofLp i) ^ 2))]
  have h1d : ∀ i : Fin k, ∫ t : ℝ, Real.exp (-a * (t - θ_hat.ofLp i) ^ 2) =
      √(2 * π / m₁) * (√(n : ℝ))⁻¹ := fun i ↦ by
    rw [integral_sub_right_eq_self (fun t ↦ Real.exp (-a * t ^ 2)) (θ_hat.ofLp i),
      integral_gaussian,
      show π / a = (2 * π / m₁) * (n : ℝ)⁻¹ by dsimp only [a]; field_simp [hm₁.ne', hn_pos.ne'],
      Real.sqrt_mul (by positivity), Real.sqrt_inv]
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    inv_sqrt_pow_eq_rpow_neg_half hn]
  ring

/-- Laplace/BIC lower bound directly on the theoretical IBF lower bound $\underline{B}^I_{01}(y)$:
combining the null-model Laplace lower bound, the alternative-model Laplace upper bound, and a
uniform lower bound `0 < b ≤ B^N_{10}(d)` over the training domain `D` yields an explicit
$O(n^{(k_1 - k_0)/2}) \exp(\ell_0(\hat{\theta}_0) - \ell_1(\hat{\theta}_1))$ lower bound on
`ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D y`. -/
theorem ibfLowerBound_laplace_ge {Data : Type*} {k₀ k₁ n : ℕ}
    {f₀ : Data → EuclideanSpace ℝ (Fin k₀) → ℝ} {f₁ : Data → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {prior₀ : EuclideanSpace ℝ (Fin k₀) → ℝ} {prior₁ : EuclideanSpace ℝ (Fin k₁) → ℝ}
    {ℓ₀ : EuclideanSpace ℝ (Fin k₀) → ℝ} {ℓ₁ : EuclideanSpace ℝ (Fin k₁) → ℝ}
    {D : Set Data} {y : Data}
    {θ₀_hat : EuclideanSpace ℝ (Fin k₀)} {θ₁_hat : EuclideanSpace ℝ (Fin k₁)}
    {b δ c₀ M₀ C₁ m₁ : ℝ} (hk : k₀ ≤ k₁) (hn : 0 < n) (hD : D.Nonempty) (hb : 0 < b)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) (hC₁ : 0 < C₁) (hm₁ : 0 < m₁)
    (htrain : ∀ d ∈ D,
      b ≤ bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) d)
    (hf₀ : ∀ θ, f₀ y θ = Real.exp (ℓ₀ θ)) (hprior₀_nn : ∀ θ, 0 ≤ prior₀ θ)
    (hprior₀_lo : ∀ θ ∈ Metric.ball θ₀_hat δ, c₀ ≤ prior₀ θ)
    (hℓ₀_lo : ∀ θ ∈ Metric.ball θ₀_hat δ,
      ℓ₀ θ₀_hat - ((n : ℝ) * M₀ / 2) * ‖θ - θ₀_hat‖ ^ 2 ≤ ℓ₀ θ)
    (hint₀ : Integrable (fun θ ↦ f₀ y θ * prior₀ θ) volume)
    (hf₁ : ∀ θ, f₁ y θ = Real.exp (ℓ₁ θ)) (hprior₁_nn : ∀ θ, 0 ≤ prior₁ θ)
    (hprior₁_hi : ∀ θ, prior₁ θ ≤ C₁)
    (hℓ₁_hi : ∀ θ, ℓ₁ θ ≤ ℓ₁ θ₁_hat - ((n : ℝ) * m₁ / 2) * ‖θ - θ₁_hat‖ ^ 2)
    (hm₁_pos : 0 < marginal volume f₁ prior₁ y) :
    b * (c₀ * (2 * (δ / (√(k₀ : ℝ) + 1)) *
          Real.exp (-(M₀ * (δ / (√(k₀ : ℝ) + 1)) ^ 2 / 2))) ^ k₀ /
          (C₁ * (√(2 * π / m₁)) ^ k₁)) *
        Real.exp (ℓ₀ θ₀_hat - ℓ₁ θ₁_hat) * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2) ≤
      ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set τ : ℝ := δ / (√(k₀ : ℝ) + 1)
  have hτ : 0 < τ := div_pos hδ (by positivity)
  set A₀ : ℝ := c₀ * (2 * τ * Real.exp (-(M₀ * τ ^ 2 / 2))) ^ k₀
  set A₁ : ℝ := C₁ * (√(2 * π / m₁)) ^ k₁
  have hA₀ : 0 < A₀ := mul_pos hc₀ (pow_pos (by positivity) k₀)
  have hA₁ : 0 < A₁ := mul_pos hC₁ (pow_pos (Real.sqrt_pos.mpr (by positivity)) k₁)
  have hlo := marginal_laplace_lower_bound hn hδ hc₀ hM₀ hf₀ hprior₀_nn hprior₀_lo hℓ₀_lo hint₀
  have hhi := marginal_laplace_upper_bound hn hm₁ hf₁ hprior₁_nn hprior₁_hi hℓ₁_hi
  have hbf_ge : (A₀ / A₁) * Real.exp (ℓ₀ θ₀_hat - ℓ₁ θ₁_hat) * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2) ≤
      bayesFactor (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) y := by
    rw [bayesFactor_def]
    have hnum_nn : 0 ≤ A₀ * Real.exp (ℓ₀ θ₀_hat) * (n : ℝ) ^ (-(k₀ : ℝ) / 2) :=
      mul_nonneg (mul_nonneg hA₀.le (Real.exp_pos _).le) (Real.rpow_nonneg hn_pos.le _)
    have hdiv : (A₀ * Real.exp (ℓ₀ θ₀_hat) * (n : ℝ) ^ (-(k₀ : ℝ) / 2)) /
        (A₁ * Real.exp (ℓ₁ θ₁_hat) * (n : ℝ) ^ (-(k₁ : ℝ) / 2)) ≤
        marginal volume f₀ prior₀ y / marginal volume f₁ prior₁ y :=
      div_le_div₀ (hnum_nn.trans hlo) hlo hm₁_pos hhi
    refine le_trans (le_of_eq ?_) hdiv
    have hpow : (n : ℝ) ^ (-(k₀ : ℝ) / 2) / (n : ℝ) ^ (-(k₁ : ℝ) / 2) =
        (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_sub hn_pos, Nat.cast_sub hk]; congr 1; ring
    rw [Real.exp_sub, ← hpow]; ring
  have hsInf_ge : b ≤
      sInf (bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) '' D) :=
    le_csInf (hD.image _) fun _ ⟨d, hd, heq⟩ ↦ heq ▸ htrain d hd
  rw [ibfLowerBound_def]
  calc b * (A₀ / A₁) * Real.exp (ℓ₀ θ₀_hat - ℓ₁ θ₁_hat) * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2)
      = ((A₀ / A₁) * Real.exp (ℓ₀ θ₀_hat - ℓ₁ θ₁_hat) * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2)) *
          b := by ring
    _ ≤ bayesFactor (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) y *
          sInf (bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) '' D) :=
        mul_le_mul hbf_ge hsInf_ge hb.le (le_trans (by positivity) hbf_ge)

/-- Deterministic sample-path divergence of $\underline{B}^I_{01}$: under Laplace regularity
conditions on nested models with $k_0 < k_1$ and a bounded log-likelihood ratio
$2 (\ell_1(\hat{\theta}_1) - \ell_0(\hat{\theta}_0)) \le C$,
$\underline{B}^I_{01}(y_n) \to \infty$. -/
theorem tendsto_ibfLowerBound_atTop_of_laplace {Data : Type*} {k₀ k₁ : ℕ}
    {f₀ : Data → EuclideanSpace ℝ (Fin k₀) → ℝ} {f₁ : Data → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {prior₀ : EuclideanSpace ℝ (Fin k₀) → ℝ} {prior₁ : EuclideanSpace ℝ (Fin k₁) → ℝ}
    {ℓ₀ : ℕ → EuclideanSpace ℝ (Fin k₀) → ℝ} {ℓ₁ : ℕ → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {D : Set Data} {yFull : ℕ → Data}
    {θ₀_hat : ℕ → EuclideanSpace ℝ (Fin k₀)} {θ₁_hat : ℕ → EuclideanSpace ℝ (Fin k₁)}
    {b δ c₀ M₀ C₁ m₁ : ℝ} (hk : k₀ < k₁) (hD : D.Nonempty) (hb : 0 < b)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) (hC₁ : 0 < C₁) (hm₁ : 0 < m₁)
    (htrain : ∀ d ∈ D,
      b ≤ bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) d)
    (hf₀ : ∀ᶠ n in atTop, ∀ θ, f₀ (yFull n) θ = Real.exp (ℓ₀ n θ))
    (hprior₀_nn : ∀ θ, 0 ≤ prior₀ θ)
    (hprior₀_lo : ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball (θ₀_hat n) δ, c₀ ≤ prior₀ θ)
    (hℓ₀_lo : ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball (θ₀_hat n) δ,
      ℓ₀ n (θ₀_hat n) - ((n : ℝ) * M₀ / 2) * ‖θ - θ₀_hat n‖ ^ 2 ≤ ℓ₀ n θ)
    (hint₀ : ∀ᶠ n in atTop, Integrable (fun θ ↦ f₀ (yFull n) θ * prior₀ θ) volume)
    (hf₁ : ∀ᶠ n in atTop, ∀ θ, f₁ (yFull n) θ = Real.exp (ℓ₁ n θ))
    (hprior₁_nn : ∀ θ, 0 ≤ prior₁ θ) (hprior₁_hi : ∀ θ, prior₁ θ ≤ C₁)
    (hℓ₁_hi : ∀ᶠ n in atTop, ∀ θ,
      ℓ₁ n θ ≤ ℓ₁ n (θ₁_hat n) - ((n : ℝ) * m₁ / 2) * ‖θ - θ₁_hat n‖ ^ 2)
    (hm₁_pos : ∀ᶠ n in atTop, 0 < marginal volume f₁ prior₁ (yFull n))
    (hlr_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, 2 * (ℓ₁ n (θ₁_hat n) - ℓ₀ n (θ₀_hat n)) ≤ C) :
    Tendsto (fun n ↦ ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D
      (yFull n)) atTop atTop := by
  obtain ⟨C, hC⟩ := hlr_bdd
  set τ : ℝ := δ / (√(k₀ : ℝ) + 1)
  have hτ : 0 < τ := div_pos hδ (by positivity)
  set c_lap : ℝ := b * (c₀ * (2 * τ * Real.exp (-(M₀ * τ ^ 2 / 2))) ^ k₀ /
    (C₁ * (√(2 * π / m₁)) ^ k₁))
  have hc_lap : 0 < c_lap := by positivity
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_const_mul_nat_rpow_atTop (mul_pos hc_lap (Real.exp_pos (-C / 2))) hk)
  filter_upwards [Filter.eventually_gt_atTop 0, hf₀, hprior₀_lo, hℓ₀_lo, hint₀, hf₁, hℓ₁_hi,
    hm₁_pos, hC] with n hn hfn₀ hp₀ hq₀ hi₀ hfn₁ hq₁ hm₁p hCn
  have hge := ibfLowerBound_laplace_ge hk.le hn hD hb hδ hc₀ hM₀ hC₁ hm₁ htrain hfn₀ hprior₀_nn
    hp₀ hq₀ hi₀ hfn₁ hprior₁_nn hprior₁_hi hq₁ hm₁p
  have hexp : Real.exp (-C / 2) ≤ Real.exp (ℓ₀ n (θ₀_hat n) - ℓ₁ n (θ₁_hat n)) :=
    Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hc_lap.le)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hge

/-- Deterministic sample-path superiority over the Sellke bound: under Laplace regularity on nested
models ($k_0 < k_1$) and a bounded log-likelihood ratio, $B^L_{01}(p_n) / \underline{B}^I_{01}(y_n)
\to 0$. -/
theorem tendsto_sellkeLowerBound_div_ibfLowerBound_of_laplace {Data : Type*} {k₀ k₁ : ℕ}
    {f₀ : Data → EuclideanSpace ℝ (Fin k₀) → ℝ} {f₁ : Data → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {prior₀ : EuclideanSpace ℝ (Fin k₀) → ℝ} {prior₁ : EuclideanSpace ℝ (Fin k₁) → ℝ}
    {ℓ₀ : ℕ → EuclideanSpace ℝ (Fin k₀) → ℝ} {ℓ₁ : ℕ → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {D : Set Data} {yFull : ℕ → Data} {p : ℕ → ℝ}
    {θ₀_hat : ℕ → EuclideanSpace ℝ (Fin k₀)} {θ₁_hat : ℕ → EuclideanSpace ℝ (Fin k₁)}
    {b δ c₀ M₀ C₁ m₁ : ℝ} (hk : k₀ < k₁) (hD : D.Nonempty) (hb : 0 < b)
    (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀) (hC₁ : 0 < C₁) (hm₁ : 0 < m₁)
    (hp : ∀ n, 0 ≤ p n)
    (htrain : ∀ d ∈ D,
      b ≤ bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) d)
    (hf₀ : ∀ᶠ n in atTop, ∀ θ, f₀ (yFull n) θ = Real.exp (ℓ₀ n θ))
    (hprior₀_nn : ∀ θ, 0 ≤ prior₀ θ)
    (hprior₀_lo : ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball (θ₀_hat n) δ, c₀ ≤ prior₀ θ)
    (hℓ₀_lo : ∀ᶠ n in atTop, ∀ θ ∈ Metric.ball (θ₀_hat n) δ,
      ℓ₀ n (θ₀_hat n) - ((n : ℝ) * M₀ / 2) * ‖θ - θ₀_hat n‖ ^ 2 ≤ ℓ₀ n θ)
    (hint₀ : ∀ᶠ n in atTop, Integrable (fun θ ↦ f₀ (yFull n) θ * prior₀ θ) volume)
    (hf₁ : ∀ᶠ n in atTop, ∀ θ, f₁ (yFull n) θ = Real.exp (ℓ₁ n θ))
    (hprior₁_nn : ∀ θ, 0 ≤ prior₁ θ) (hprior₁_hi : ∀ θ, prior₁ θ ≤ C₁)
    (hℓ₁_hi : ∀ᶠ n in atTop, ∀ θ,
      ℓ₁ n θ ≤ ℓ₁ n (θ₁_hat n) - ((n : ℝ) * m₁ / 2) * ‖θ - θ₁_hat n‖ ^ 2)
    (hm₁_pos : ∀ᶠ n in atTop, 0 < marginal volume f₁ prior₁ (yFull n))
    (hlr_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, 2 * (ℓ₁ n (θ₁_hat n) - ℓ₀ n (θ₀_hat n)) ≤ C) :
    Tendsto (fun n ↦ sellkeLowerBound (p n) /
      ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D (yFull n))
      atTop (𝓝 0) := by
  have hB_top := tendsto_ibfLowerBound_atTop_of_laplace hk hD hb hδ hc₀ hM₀ hC₁ hm₁ htrain hf₀
    hprior₀_nn hprior₀_lo hℓ₀_lo hint₀ hf₁ hprior₁_nn hprior₁_hi hℓ₁_hi hm₁_pos hlr_bdd
  have hinv : Tendsto (fun n ↦ 1 / ibfLowerBound (marginal volume f₀ prior₀)
      (marginal volume f₁ prior₁) D (yFull n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hB_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [hB_top.eventually_gt_atTop 0] with n hn
    exact div_nonneg (sellkeLowerBound_nonneg (hp n)) hn.le
  · filter_upwards [hB_top.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (sellkeLowerBound_le_one (hp n)) hn.le

private lemma tendsto_prob_sellkeLowerBound_div_of_wilks
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k₀ k₁ : ℕ} {c ε : ℝ} {p B W : (n : ℕ) → Ω n → ℝ} {W_lim : Ω' → ℝ}
    (hk : k₀ < k₁) (hc : 0 < c) (hp : ∀ n ω, 0 ≤ p n ω)
    (hW : TendstoInDistribution W atTop W_lim P P')
    (hB : ∀ᶠ n in atTop, ∀ ω,
      c * Real.exp (-W n ω / 2) * (n : ℝ) ^ (((k₁ - k₀ : ℕ) : ℝ) / 2) ≤ B n ω)
    (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ sellkeLowerBound (p n ω) / B n ω}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, _, hM_ev⟩ := hW.exists_eventually_measureReal_norm_ge_lt hη
  have hgrow := tendsto_const_mul_nat_rpow_atTop (mul_pos hc (Real.exp_pos (-M / 2))) hk
  filter_upwards [hM_ev, hB, hgrow.eventually_gt_atTop (1 / ε)] with n hnM hnB hngrow
  have hsub : {ω : Ω n | ε ≤ sellkeLowerBound (p n ω) / B n ω} ⊆ {ω : Ω n | M ≤ ‖W n ω‖} := by
    intro ω hω
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hWle : W n ω ≤ M := le_trans (le_abs_self (W n ω)) hlt.le
    have hexp_le : Real.exp (-M / 2) ≤ Real.exp (-W n ω / 2) := Real.exp_le_exp.mpr (by linarith)
    have hinv_lt_B : 1 / ε < B n ω := lt_of_lt_of_le hngrow <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hc.le)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (hnB ω)
    have hB_pos : 0 < B n ω := lt_trans (one_div_pos.mpr hε) hinv_lt_B
    have hratio_lt : sellkeLowerBound (p n ω) / B n ω < ε := by
      calc sellkeLowerBound (p n ω) / B n ω
          ≤ 1 / B n ω := div_le_div_of_nonneg_right (sellkeLowerBound_le_one (hp n ω)) hB_pos.le
        _ < 1 / (1 / ε) := one_div_lt_one_div_of_lt (one_div_pos.mpr hε) hinv_lt_B
        _ = ε := one_div_one_div ε
    exact not_le_of_gt hratio_lt hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hnM

/-- Asymptotic superiority of the IBF lower bound over the Sellke lower bound under $H_0$:
for nested smooth Euclidean families ($k_0 < k_1$) satisfying Laplace quadratic envelopes,
positive training-sample lower bound `b ≤ B^N_{10}(d)`, and Wilks's chi-squared conditions
(`tendstoInDistribution_wilksLRStat_chiSquared`), the ratio
$B^L_{01}(p_n) / \underline{B}^I_{01}(y_n)$ converges to $0$ in probability. -/
theorem theorem3_1_ibfLowerBound_of_wilksLRStat
    {Data : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {k₀ k₁ : ℕ}
    {f₀ : Data → EuclideanSpace ℝ (Fin k₀) → ℝ} {f₁ : Data → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {prior₀ : EuclideanSpace ℝ (Fin k₀) → ℝ} {prior₁ : EuclideanSpace ℝ (Fin k₁) → ℝ}
    {ℓ₀ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin k₀) → ℝ}
    {ℓ₁ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin k₁) → ℝ}
    {D : Set Data} {yFull : (n : ℕ) → Ω n → Data}
    {θ₀_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin k₀)}
    {θ₁_hat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin k₁)}
    {θ₁_star : EuclideanSpace ℝ (Fin k₁)} {I₀_mat : Matrix (Fin k₁) (Fin k₁) ℝ}
    {r : ℕ → ℝ} {Δ : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin k₁)}
    {ρ p : (n : ℕ) → Ω n → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin k₁)}
    {b δ c₀ M₀ C₁ m₁ ε : ℝ}
    (hk : k₀ < k₁) (hD : D.Nonempty) (hb : 0 < b) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hM₀ : 0 ≤ M₀)
    (hC₁ : 0 < C₁) (hm₁ : 0 < m₁) (hp : ∀ n ω, 0 ≤ p n ω)
    (htrain : ∀ d ∈ D,
      b ≤ bayesFactor (marginal volume f₁ prior₁) (marginal volume f₀ prior₀) d)
    (hf₀ : ∀ᶠ n in atTop, ∀ ω θ, f₀ (yFull n ω) θ = Real.exp (ℓ₀ n ω θ))
    (hprior₀_nn : ∀ θ, 0 ≤ prior₀ θ)
    (hprior₀_lo : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Metric.ball (θ₀_hat n ω) δ, c₀ ≤ prior₀ θ)
    (hℓ₀_lo : ∀ᶠ n in atTop, ∀ ω, ∀ θ ∈ Metric.ball (θ₀_hat n ω) δ,
      ℓ₀ n ω (θ₀_hat n ω) - ((n : ℝ) * M₀ / 2) * ‖θ - θ₀_hat n ω‖ ^ 2 ≤ ℓ₀ n ω θ)
    (hint₀ : ∀ᶠ n in atTop, ∀ ω, Integrable (fun θ ↦ f₀ (yFull n ω) θ * prior₀ θ) volume)
    (hf₁ : ∀ᶠ n in atTop, ∀ ω θ, f₁ (yFull n ω) θ = Real.exp (ℓ₁ n ω θ))
    (hprior₁_nn : ∀ θ, 0 ≤ prior₁ θ) (hprior₁_hi : ∀ θ, prior₁ θ ≤ C₁)
    (hℓ₁_hi : ∀ᶠ n in atTop, ∀ ω θ,
      ℓ₁ n ω θ ≤ ℓ₁ n ω (θ₁_hat n ω) - ((n : ℝ) * m₁ / 2) * ‖θ - θ₁_hat n ω‖ ^ 2)
    (hm₁_pos : ∀ᶠ n in atTop, ∀ ω, 0 < marginal volume f₁ prior₁ (yFull n ω))
    (hnest : ∀ᶠ n in atTop, ∀ ω, ℓ₁ n ω θ₁_star ≤ ℓ₀ n ω (θ₀_hat n ω))
    (hI₀ : I₀_mat.PosDef) (hΔ : TendstoInDistribution Δ atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 I₀_mat) P')
    (hLR_meas : ∀ n, AEMeasurable (fun ω ↦ ℓ₁ n ω (θ₁_hat n ω) - ℓ₁ n ω θ₁_star) (P n))
    (hbahadur : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (P n).real
      {ω | η ≤ ‖r n • (θ₁_hat n ω - θ₁_star) - I₀_mat⁻¹.toEuclideanLin (Δ n ω)‖}) atTop (𝓝 0))
    (hℓ_exp : ∀ n ω, ℓ₁ n ω (θ₁_hat n ω) - ℓ₁ n ω θ₁_star =
      ⟪r n • (θ₁_hat n ω - θ₁_star), Δ n ω⟫ -
        (1 / 2) * ⟪r n • (θ₁_hat n ω - θ₁_star),
          I₀_mat.toEuclideanLin (r n • (θ₁_hat n ω - θ₁_star))⟫ + ρ n ω)
    (hρ : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ (P n).real {ω | η ≤ |ρ n ω|}) atTop (𝓝 0))
    (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ sellkeLowerBound (p n ω) /
      ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D (yFull n ω)})
      atTop (𝓝 0) := by
  let μχ : Measure ℝ := chiSquaredMeasure (Fintype.card (Fin k₁))
  let _ : IsProbabilityMeasure μχ := isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg _)
  have hwilks := tendstoInDistribution_wilksLRStat_chiSquared hI₀ hΔ hZ hLR_meas hbahadur hℓ_exp hρ
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw (id : ℝ → ℝ) _ μχ)
  set τ : ℝ := δ / (√(k₀ : ℝ) + 1)
  have hτ : 0 < τ := div_pos hδ (by positivity)
  set c_lap : ℝ := b * (c₀ * (2 * τ * Real.exp (-(M₀ * τ ^ 2 / 2))) ^ k₀ /
    (C₁ * (√(2 * π / m₁)) ^ k₁))
  have hc_lap : 0 < c_lap := by positivity
  refine tendsto_prob_sellkeLowerBound_div_of_wilks hk hc_lap hp hwilks ?_ hε
  filter_upwards [Filter.eventually_gt_atTop 0, hf₀, hprior₀_lo, hℓ₀_lo, hint₀, hf₁, hℓ₁_hi,
    hm₁_pos, hnest] with n hn hfn₀ hp₀ hq₀ hi₀ hfn₁ hq₁ hm₁p hne ω
  have hge := ibfLowerBound_laplace_ge hk.le hn hD hb hδ hc₀ hM₀ hC₁ hm₁ htrain (hfn₀ ω)
    hprior₀_nn (hp₀ ω) (hq₀ ω) (hi₀ ω) (hfn₁ ω) hprior₁_nn hprior₁_hi (hq₁ ω) (hm₁p ω)
  have hexp : Real.exp (-wilksLRStat (ℓ₁ n) θ₁_star (θ₁_hat n) ω / 2) ≤
      Real.exp (ℓ₀ n ω (θ₀_hat n ω) - ℓ₁ n ω (θ₁_hat n ω)) := by
    rw [wilksLRStat_apply]
    exact Real.exp_le_exp.mpr (by linarith [hne ω])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hc_lap.le)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans hge

end Theorem31

/-! ### Chapter 4 (§4.1--§4.3): SP Priors, SP Bayes Factors, and Theorem 4.3.1 -/

section SPDefinitionsAndTheorem41

variable {Data Θ Θ₀ Θ₁ ι : Type*}
  [MeasurableSpace Θ] [MeasurableSpace Θ₀] [MeasurableSpace Θ₁]

/-- Theoretical Superior Posterior (SP) prior: the proper posterior density
$\pi^{SP}(\theta) = \pi(\theta \mid y_T^*)$ conditioned on a theoretical maximizer `yT`. -/
def theoreticalSPPrior (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (yT : Data) (θ : Θ) : ℝ := posteriorDensity ν f prior yT θ

lemma theoreticalSPPrior_def (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (yT : Data) (θ : Θ) : theoreticalSPPrior ν f prior yT θ = posteriorDensity ν f prior yT θ := rfl

/-- The theoretical SP prior integrates to `1` whenever `marginal ν f prior yT ≠ 0`. -/
theorem integral_theoreticalSPPrior_eq_one {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ}
    {yT : Data} (hm : marginal ν f prior yT ≠ 0) :
    ∫ θ, theoreticalSPPrior ν f prior yT θ ∂ν = 1 := integral_posteriorDensity_eq_one hm

/-- Empirical Superior Posterior (SP) prior: the proper posterior density
$\pi^{SP*}(\theta) = \pi(\theta \mid y_E^*)$ conditioned on an empirical maximizer `yE`. -/
def empiricalSPPrior (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (yE : Data) (θ : Θ) : ℝ := posteriorDensity ν f prior yE θ

lemma empiricalSPPrior_def (ν : Measure Θ) (f : Data → Θ → ℝ) (prior : Θ → ℝ)
    (yE : Data) (θ : Θ) : empiricalSPPrior ν f prior yE θ = posteriorDensity ν f prior yE θ := rfl

/-- The empirical SP prior integrates to `1` whenever `marginal ν f prior yE ≠ 0`. -/
theorem integral_empiricalSPPrior_eq_one {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ}
    {yE : Data} (hm : marginal ν f prior yE ≠ 0) :
    ∫ θ, empiricalSPPrior ν f prior yE θ ∂ν = 1 := integral_posteriorDensity_eq_one hm

/-- Theoretical Superior Posterior Bayes factor:
$B^{SP}_{10}(y) = m_1^{SP}(y) / m_0^{SP}(y)$ under the theoretical SP priors trained on `yT`. -/
def theoreticalSPBayesFactor10 (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yT y : Data) : ℝ :=
  bayesFactor (marginal ν₁ f₁ (theoreticalSPPrior ν₁ f₁ prior₁ yT))
    (marginal ν₀ f₀ (theoreticalSPPrior ν₀ f₀ prior₀ yT)) y

lemma theoreticalSPBayesFactor10_def (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yT y : Data) :
    theoreticalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yT y =
      bayesFactor (marginal ν₁ f₁ (theoreticalSPPrior ν₁ f₁ prior₁ yT))
        (marginal ν₀ f₀ (theoreticalSPPrior ν₀ f₀ prior₀ yT)) y := rfl

/-- Exact factorization of $B^{SP}_{10}(y)$: if $f_k(y \cup y_T^* \mid \theta_k) =
f_k(y \mid \theta_k) f_k(y_T^* \mid \theta_k)$ and $m_k(y_T^*) \ne 0$, then
$B^{SP}_{10}(y) = B^N_{10}(y \cup y_T^*) \cdot B^N_{01}(y_T^*)$. -/
theorem theoreticalSPBayesFactor10_eq_mul_of_factor {ν₀ : Measure Θ₀} {ν₁ : Measure Θ₁}
    {f₀ : Data → Θ₀ → ℝ} {f₁ : Data → Θ₁ → ℝ} {prior₀ : Θ₀ → ℝ} {prior₁ : Θ₁ → ℝ}
    {yConcat y yT : Data} (hf₀ : ∀ θ₀, f₀ yConcat θ₀ = f₀ y θ₀ * f₀ yT θ₀)
    (hf₁ : ∀ θ₁, f₁ yConcat θ₁ = f₁ y θ₁ * f₁ yT θ₁)
    (hm₀ : marginal ν₀ f₀ prior₀ yT ≠ 0) (hm₁ : marginal ν₁ f₁ prior₁ yT ≠ 0) :
    theoreticalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yT y =
      bayesFactor (marginal ν₁ f₁ prior₁) (marginal ν₀ f₀ prior₀) yConcat *
        bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) yT :=
  trainedBayesFactor_eq_mul hf₁ hf₀ hm₁ hm₀

/-- Empirical Superior Posterior Bayes factor $B^{SP*}_{10}(y) =
m_1^{SP*}(y(-\ell)) / m_0^{SP*}(y(-\ell))$. -/
def empiricalSPBayesFactor10 (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yE : Data) : ℝ := trainedBayesFactor ν₁ ν₀ f₁ f₀ prior₁ prior₀ yRest yE

lemma empiricalSPBayesFactor10_def (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yE : Data) :
    empiricalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE =
      trainedBayesFactor ν₁ ν₀ f₁ f₀ prior₁ prior₀ yRest yE := rfl

/-- Reciprocal Empirical Superior Posterior Bayes factor $B^{SP*}_{01}(y) =
m_0^{SP*}(y(-\ell)) / m_1^{SP*}(y(-\ell))$. -/
def empiricalSPBayesFactor01 (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yE : Data) : ℝ := trainedBayesFactor ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE

lemma empiricalSPBayesFactor01_def (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁)
    (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ) (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ)
    (yRest yE : Data) :
    empiricalSPBayesFactor01 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE =
      trainedBayesFactor ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE := rfl

/-- Reciprocal identity $B^{SP*}_{01} = (B^{SP*}_{10})^{-1}$. -/
theorem empiricalSPBayesFactor01_eq_inv_empiricalSPBayesFactor10
    (ν₀ : Measure Θ₀) (ν₁ : Measure Θ₁) (f₀ : Data → Θ₀ → ℝ) (f₁ : Data → Θ₁ → ℝ)
    (prior₀ : Θ₀ → ℝ) (prior₁ : Θ₁ → ℝ) (yRest yE : Data) :
    empiricalSPBayesFactor01 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE =
      (empiricalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE)⁻¹ := by
  rw [empiricalSPBayesFactor01_def, empiricalSPBayesFactor10_def,
    trainedBayesFactor_def, trainedBayesFactor_def, inv_div]

section Theorem41

variable {ν₀ : Measure Θ₀} {ν₁ : Measure Θ₁} {f₀ : Data → Θ₀ → ℝ} {f₁ : Data → Θ₁ → ℝ}
  {prior₀ : Θ₀ → ℝ} {prior₁ : Θ₁ → ℝ} {T : Finset ι} {yTrain : ι → Data} {ℓ₀ : ι}
  {yFull yRest yE : Data}

/-- Equivalence between the empirical SP Bayes factor and the empirical IBF upper bound: when
`yE = yTrain ℓ₀` maximizes $B^N_{01}(y(\ell))$ over $\ell \in T$, likelihoods factor over
`(yRest, yE) ↦ yFull`, and the marginals at `yE` are nonzero,
$B^{SP*}_{10} = \overline{B}^{I^*}_{10}(y)$. -/
theorem empiricalSPBayesFactor10_eq_empIbfUpperBound (hT : T.Nonempty)
    (hℓ₀ : ℓ₀ ∈ T) (hyE : yE = yTrain ℓ₀)
    (hmax : ∀ ℓ ∈ T, bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain ℓ) ≤
      bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) yE)
    (hf₀ : ∀ θ₀, f₀ yFull θ₀ = f₀ yRest θ₀ * f₀ yE θ₀)
    (hf₁ : ∀ θ₁, f₁ yFull θ₁ = f₁ yRest θ₁ * f₁ yE θ₁)
    (hm₀ : marginal ν₀ f₀ prior₀ yE ≠ 0) (hm₁ : marginal ν₁ f₁ prior₁ yE ≠ 0) :
    empiricalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE =
      empIbfUpperBound (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) T hT yTrain yFull := by
  rw [empiricalSPBayesFactor10_def, trainedBayesFactor_eq_mul hf₁ hf₀ hm₁ hm₀, empIbfUpperBound_def]
  congr 1
  refine le_antisymm ?_ (Finset.sup'_le _ _ hmax)
  rw [hyE]
  exact Finset.le_sup' (f := fun ℓ ↦ bayesFactor (marginal ν₀ f₀ prior₀)
    (marginal ν₁ f₁ prior₁) (yTrain ℓ)) hℓ₀

/-- Equivalence between the reciprocal empirical SP Bayes factor and the empirical IBF lower
bound: when `yE = yTrain ℓ₀` minimizes $B^N_{10}(y(\ell))$ over $\ell \in T$, likelihoods factor
over `(yRest, yE) ↦ yFull`, and the marginals at `yE` are nonzero,
$B^{SP*}_{01} = \underline{B}^{I^*}_{01}(y)$. -/
theorem empiricalSPBayesFactor01_eq_empIbfLowerBound (hT : T.Nonempty)
    (hℓ₀ : ℓ₀ ∈ T) (hyE : yE = yTrain ℓ₀)
    (hmin : ∀ ℓ ∈ T, bayesFactor (marginal ν₁ f₁ prior₁) (marginal ν₀ f₀ prior₀) yE ≤
      bayesFactor (marginal ν₁ f₁ prior₁) (marginal ν₀ f₀ prior₀) (yTrain ℓ))
    (hf₀ : ∀ θ₀, f₀ yFull θ₀ = f₀ yRest θ₀ * f₀ yE θ₀)
    (hf₁ : ∀ θ₁, f₁ yFull θ₁ = f₁ yRest θ₁ * f₁ yE θ₁)
    (hm₀ : marginal ν₀ f₀ prior₀ yE ≠ 0) (hm₁ : marginal ν₁ f₁ prior₁ yE ≠ 0) :
    empiricalSPBayesFactor01 ν₀ ν₁ f₀ f₁ prior₀ prior₁ yRest yE =
      empIbfLowerBound (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) T hT yTrain yFull := by
  rw [empiricalSPBayesFactor01_def, trainedBayesFactor_eq_mul hf₀ hf₁ hm₀ hm₁, empIbfLowerBound_def]
  congr 1
  refine le_antisymm (Finset.le_inf' _ _ hmin) ?_
  rw [hyE]
  exact Finset.inf'_le (f := fun ℓ ↦ bayesFactor (marginal ν₁ f₁ prior₁)
    (marginal ν₀ f₀ prior₀) (yTrain ℓ)) hℓ₀

end Theorem41

end SPDefinitionsAndTheorem41

/-! ### Chapter 4, Theorem 4.3.2: Almost-Sure Convergence of Empirical SP Priors and IBF Bounds -/

section Theorem42

private lemma sSup_image_eq_of_max {α : Type*} {D : Set α} {g : α → ℝ} {y₀ : α}
    (hy₀ : y₀ ∈ D) (hmax : ∀ d ∈ D, g d ≤ g y₀) : sSup (g '' D) = g y₀ := by
  have hbdd : BddAbove (g '' D) := ⟨g y₀, by rintro _ ⟨d, hd, rfl⟩; exact hmax d hd⟩
  refine le_antisymm (csSup_le ⟨g y₀, y₀, hy₀, rfl⟩ ?_) (le_csSup hbdd ⟨y₀, hy₀, rfl⟩)
  rintro _ ⟨d, hd, rfl⟩; exact hmax d hd

private lemma ae_mem_of_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Y : ℕ → Ω → α} (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    {D : Set α} (hD : MeasurableSet D) (h0 : ∀ᵐ ω ∂P, Y 0 ω ∈ D) (k : ℕ) :
    ∀ᵐ ω ∂P, Y k ω ∈ D := by
  rw [ae_iff] at h0 ⊢
  change P (Y k ⁻¹' Dᶜ) = 0
  rw [(hident k).measure_mem_eq hD.compl]
  exact h0

private lemma ae_exists_mem_of_iid_pos {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    {A : Set α} (hA : MeasurableSet A) (hpos : 0 < P (Y 0 ⁻¹' A)) :
    ∀ᵐ ω ∂P, ∃ k : ℕ, Y k ω ∈ A := by
  let E : ℕ → Set Ω := fun n ↦ ⋂ k ∈ Finset.range n, Y k ⁻¹' Aᶜ
  have hE_anti : Antitone E := fun m n hmn ω hω ↦ by
    simp only [E, Set.mem_iInter, Finset.mem_range] at hω ⊢
    exact fun k hk ↦ hω k (lt_of_lt_of_le hk hmn)
  have hE_null : ∀ n, NullMeasurableSet (E n) P := fun n ↦
    NullMeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      (hident k).aemeasurable_fst.nullMeasurableSet_preimage hA.compl
  have hE_meas : ∀ n, P (E n) = (P (Y 0 ⁻¹' Aᶜ)) ^ n := fun n ↦ by
    rw [hindep.meas_biInter (fun _ _ ↦ ⟨Aᶜ, hA.compl, rfl⟩)]
    calc ∏ k ∈ Finset.range n, P (Y k ⁻¹' Aᶜ)
        = ∏ _k ∈ Finset.range n, P (Y 0 ⁻¹' Aᶜ) :=
          Finset.prod_congr rfl fun k _ ↦ (hident k).measure_mem_eq hA.compl
      _ = (P (Y 0 ⁻¹' Aᶜ)) ^ n := by rw [Finset.prod_const, Finset.card_range]
  have hcompl_lt : P (Y 0 ⁻¹' Aᶜ) < 1 := by
    have hnull0 := (hident 0).aemeasurable_fst.nullMeasurableSet_preimage hA
    change P (Y 0 ⁻¹' A)ᶜ < 1
    rw [measure_compl₀ hnull0 (measure_ne_top P _), measure_univ]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have hlim_zero : Tendsto (P ∘ E) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hE_meas] using
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hcompl_lt
  have hzero : P (⋂ n, E n) = 0 := tendsto_nhds_unique
    (tendsto_measure_iInter_atTop hE_null hE_anti ⟨0, measure_ne_top P _⟩) hlim_zero
  rw [ae_iff]
  have hset : {ω | ¬ ∃ k : ℕ, Y k ω ∈ A} = ⋂ n, E n := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, not_exists, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_compl_iff]
    exact ⟨fun h _ k _ ↦ h k, fun h k ↦ h (k + 1) k (Nat.lt_succ_self k)⟩
  rw [hset]; exact hzero

/-- I.i.d. hitting lemma: for an i.i.d. sequence `Y : ℕ → Ω → α` and any measurable set `A`
with `0 < P (Y 0 ⁻¹' A)`, almost surely the sample `{Y 0 ω, ..., Y n ω}` eventually hits `A`. -/
theorem ae_eventually_exists_mem_of_iid_pos {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    {A : Set α} (hA : MeasurableSet A) (hpos : 0 < P (Y 0 ⁻¹' A)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ i ∈ Finset.range (n + 1), Y i ω ∈ A := by
  filter_upwards [ae_exists_mem_of_iid_pos hindep hident hA hpos] with ω ⟨k, hk⟩
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), hk⟩

/-- Discrete-atom empirical supremum stabilization: if `yStar` is a measurable atom with
`0 < P {ω | Y 0 ω = yStar}` and `g (Y k ω) ≤ g yStar` a.s. for every `k`, then almost surely
$\max_{i \le n} g(Y_i(\omega)) = g(y^*)$ eventually. -/
theorem ae_eventually_sup_eq_of_discrete_atom {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    {yStar : α} (hmeas : MeasurableSet ({yStar} : Set α)) (hpos : 0 < P {ω | Y 0 ω = yStar})
    {g : α → ℝ} (hmax : ∀ k, ∀ᵐ ω ∂P, g (Y k ω) ≤ g yStar) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ g (Y i ω)) = g yStar := by
  filter_upwards [ae_eventually_exists_mem_of_iid_pos hindep hident hmeas hpos,
    ae_all_iff.mpr hmax] with ω hω_hit hω_max
  filter_upwards [hω_hit] with n ⟨i, hi_mem, hi_eq⟩
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ hω_max j) ?_
  have hmem : Y i ω = yStar := hi_eq
  rw [← hmem]; exact Finset.le_sup' (f := fun j ↦ g (Y j ω)) hi_mem

/-- Discrete-atom SP prior stabilization: when `yStar` is a positive-mass atom uniquely
maximizing `g` on the sample support, any empirical maximizer `yE n ω` eventually equals `yStar`,
so the empirical SP prior eventually equals the theoretical SP prior almost surely. -/
theorem ae_eventually_empiricalSPPrior_eq_theoreticalSPPrior
    {Ω Data Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Data] [MeasurableSpace Θ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ}
    {Y yE : ℕ → Ω → Data} {yStar : Data} {g : Data → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hmeas : MeasurableSet ({yStar} : Set Data)) (hpos : 0 < P {ω | Y 0 ω = yStar})
    (hmax : ∀ k, ∀ᵐ ω ∂P, g (Y k ω) ≤ g yStar)
    (huniq : ∀ k, ∀ᵐ ω ∂P, g (Y k ω) = g yStar → Y k ω = yStar)
    (hyE_mem : ∀ n ω, ∃ i ∈ Finset.range (n + 1), yE n ω = Y i ω)
    (hyE_max : ∀ n ω, g (yE n ω) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ g (Y i ω))) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ θ,
      empiricalSPPrior ν f prior (yE n ω) θ = theoreticalSPPrior ν f prior yStar θ := by
  filter_upwards [ae_eventually_sup_eq_of_discrete_atom hindep hident hmeas hpos hmax,
    ae_all_iff.mpr huniq] with ω hω_sup hω_uniq
  filter_upwards [hω_sup] with n hn θ
  obtain ⟨i, _, hi⟩ := hyE_mem n ω
  have hy_eq : yE n ω = yStar := hi.trans (hω_uniq i (by rw [← hi, hyE_max n ω, hn]))
  rw [empiricalSPPrior_def, theoreticalSPPrior_def, hy_eq]

/-- Discrete-atom empirical IBF upper bound stabilization along a growing sample sequence: when
`yStar ∈ D` is a positive-mass atom maximizing `d ↦ B^N_{01}(emb d)` on `D`, almost surely
$\overline{B}^{I^*}_{10}(y_n) = \overline{B}^I_{10}(y_n)$ eventually for any sequence `ySeq`. -/
theorem ae_eventually_empIbfUpperBound_eq_ibfUpperBound
    {Ω α Data : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {m₀ m₁ : Data → ℝ}
    {emb : α → Data} {Y : ℕ → Ω → α} {ySeq : ℕ → Ω → Data} {D : Set α} {yStar : α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hD_meas : MeasurableSet D) (hD_ae : ∀ᵐ ω ∂P, Y 0 ω ∈ D)
    (hyStar_mem : yStar ∈ D) (hyStar_meas : MeasurableSet ({yStar} : Set α))
    (hyStar_pos : 0 < P {ω | Y 0 ω = yStar})
    (hyStar_max : ∀ d ∈ D, bayesFactor m₀ m₁ (emb d) ≤ bayesFactor m₀ m₁ (emb yStar)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      empIbfUpperBound m₀ m₁ (Finset.range (n + 1)) Finset.nonempty_range_add_one
        (fun i ↦ emb (Y i ω)) (ySeq n ω) = ibfUpperBound m₀ m₁ (emb '' D) (ySeq n ω) := by
  have hmax_ae : ∀ k, ∀ᵐ ω ∂P,
      bayesFactor m₀ m₁ (emb (Y k ω)) ≤ bayesFactor m₀ m₁ (emb yStar) := fun k ↦
    (ae_mem_of_identDistrib hident hD_meas hD_ae k).mono fun ω hω ↦ hyStar_max (Y k ω) hω
  have hsSup : sSup (bayesFactor m₀ m₁ '' (emb '' D)) = bayesFactor m₀ m₁ (emb yStar) := by
    rw [← Set.image_comp]
    exact sSup_image_eq_of_max hyStar_mem hyStar_max
  filter_upwards [ae_eventually_sup_eq_of_discrete_atom (g := fun d ↦ bayesFactor m₀ m₁ (emb d))
    hindep hident hyStar_meas hyStar_pos hmax_ae] with ω hω
  filter_upwards [hω] with n hn
  rw [empIbfUpperBound_def, ibfUpperBound_def, hn, hsSup]

section MetricSupport

variable {Ω α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → α} {yStar : α}

/-- Minimum distance to a support point: if every open ball around `yStar` has positive
`Y 0`-probability, then almost surely $\min_{i \le n} \mathrm{dist}(Y_i(\omega), y^*) \to 0$. -/
theorem ae_tendsto_min_dist (hindep : iIndepFun Y P)
    (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε}) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ dist (Y i ω) yStar)) atTop (𝓝 0) := by
  have hball : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ k : ℕ, dist (Y k ω) yStar < 1 / ((m : ℝ) + 1) := fun m ↦ by
    simpa only [Metric.mem_ball] using ae_exists_mem_of_iid_pos hindep hident
      Metric.isOpen_ball.measurableSet (hsupp _ (by positivity))
  filter_upwards [ae_all_iff.mpr hball] with ω hω
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hω m
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  have hnonneg : 0 ≤ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ dist (Y i ω) yStar) := Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg
  have hle : (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
      (fun i ↦ dist (Y i ω) yStar) ≤ dist (Y k ω) yStar :=
    Finset.inf'_le (f := fun i ↦ dist (Y i ω) yStar) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact lt_trans (lt_of_le_of_lt hle hk) hm

/-- Almost-sure convergence of the empirical supremum on continuous support: if `yStar` lies in
the support of `Y 0`, `g` is continuous at `yStar`, and `g (Y k ω) ≤ g yStar` a.s. for every `k`,
then almost surely $\max_{i \le n} g(Y_i(\omega)) \to g(y^*)$. -/
theorem ae_tendsto_sup_of_continuousAt {g : α → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε}) (hcont : ContinuousAt g yStar)
    (hmax : ∀ k, ∀ᵐ ω ∂P, g (Y k ω) ≤ g yStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ g (Y i ω))) atTop (𝓝 (g yStar)) := by
  filter_upwards [ae_tendsto_min_dist hindep hident hsupp, ae_all_iff.mpr hmax] with ω hdist hle
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ, hcont_δ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  have hlt_δ : ∀ᶠ n in atTop,
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun i ↦ dist (Y i ω) yStar) < δ :=
    (Metric.tendsto_nhds.mp hdist δ hδ).mono fun n hn ↦ by
      have hnn : 0 ≤ (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one
          (fun i ↦ dist (Y i ω) yStar) := Finset.le_inf' _ _ fun _ _ ↦ dist_nonneg
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hn
  filter_upwards [hlt_δ] with n hn
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun j ↦ dist (Y j ω) yStar)
  have hgi_near : dist (g (Y i ω)) (g yStar) < ε := hcont_δ (hi_eq ▸ hn)
  have hsup_le : (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ g (Y j ω)) ≤ g yStar := Finset.sup'_le _ _ fun j _ ↦ hle j
  have hgi_le : g (Y i ω) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j ↦ g (Y j ω)) := Finset.le_sup' (f := fun j ↦ g (Y j ω)) hi_mem
  rw [Real.dist_eq] at hgi_near ⊢
  rw [abs_of_nonpos (sub_nonpos.mpr hsup_le)]; linarith [(abs_lt.mp hgi_near).1]

/-- Almost-sure convergence of empirical maximizers under a well-separated unique maximum: if
`yStar` is a well-separated maximizer of `g` on `D`, `g` is continuous at `yStar`, and `yE n ω`
attains $\max_{i \le n} g(Y_i(\omega))$, then almost surely $y_E^*(\omega) \to y^*$. -/
theorem ae_tendsto_empiricalMaximizer_of_wellSeparated {D : Set α} {g : α → ℝ} {yE : ℕ → Ω → α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hD_meas : MeasurableSet D) (hD_ae : ∀ᵐ ω ∂P, Y 0 ω ∈ D)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε}) (hcont : ContinuousAt g yStar)
    (hmax : ∀ d ∈ D, g d ≤ g yStar)
    (hsep : ∀ ε > 0, ∃ η > 0, ∀ d ∈ D, ε ≤ dist d yStar → g d ≤ g yStar - η)
    (hyE_mem : ∀ n ω, ∃ i ∈ Finset.range (n + 1), yE n ω = Y i ω)
    (hyE_max : ∀ n ω, g (yE n ω) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ g (Y i ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ yE n ω) atTop (𝓝 yStar) := by
  have hD_all : ∀ k, ∀ᵐ ω ∂P, Y k ω ∈ D := fun k ↦ ae_mem_of_identDistrib hident hD_meas hD_ae k
  have hmax_ae : ∀ k, ∀ᵐ ω ∂P, g (Y k ω) ≤ g yStar := fun k ↦
    (hD_all k).mono fun ω hω ↦ hmax (Y k ω) hω
  filter_upwards [ae_all_iff.mpr hD_all,
    ae_tendsto_sup_of_continuousAt hindep hident hsupp hcont hmax_ae] with ω hωD hωsup
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη, hη_sep⟩ := hsep ε hε
  filter_upwards [Metric.tendsto_nhds.mp hωsup η hη] with n hn
  obtain ⟨i, _, hi⟩ := hyE_mem n ω
  have hyE_in : yE n ω ∈ D := hi.symm ▸ hωD i
  have hlt : g yStar - η < g (yE n ω) := by
    rw [hyE_max n ω]; rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1]
  by_contra hge
  exact not_le_of_gt hlt (hη_sep (yE n ω) hyE_in (le_of_not_gt hge))

/-- Almost-sure convergence of empirical SP priors on continuous support: when `yStar` is a
well-separated unique maximizer of $d \mapsto B^N_{01}(\mathrm{emb}(d))$ on `D` and
$d \mapsto \pi(\theta \mid \mathrm{emb}(d))$ is continuous at `yStar`, for any empirical maximizer
`yE n ω` attaining $\max_{i \le n} B^N_{01}(\mathrm{emb}(Y_i(\omega)))$, the empirical SP prior
converges almost surely to the theoretical SP prior at $\theta$. -/
theorem ae_tendsto_empiricalSPPrior_of_wellSeparated {Data Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {f : Data → Θ → ℝ} {prior : Θ → ℝ} {m₀ m₁ : Data → ℝ}
    {emb : α → Data} {D : Set α} {yE : ℕ → Ω → α} {θ : Θ}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hD_meas : MeasurableSet D) (hD_ae : ∀ᵐ ω ∂P, Y 0 ω ∈ D)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε})
    (hcont_bf : ContinuousAt (fun d ↦ bayesFactor m₀ m₁ (emb d)) yStar)
    (hmax : ∀ d ∈ D, bayesFactor m₀ m₁ (emb d) ≤ bayesFactor m₀ m₁ (emb yStar))
    (hsep : ∀ ε > 0, ∃ η > 0, ∀ d ∈ D, ε ≤ dist d yStar →
      bayesFactor m₀ m₁ (emb d) ≤ bayesFactor m₀ m₁ (emb yStar) - η)
    (hyE_mem : ∀ n ω, ∃ i ∈ Finset.range (n + 1), yE n ω = Y i ω)
    (hyE_max : ∀ n ω, bayesFactor m₀ m₁ (emb (yE n ω)) =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ bayesFactor m₀ m₁ (emb (Y i ω))))
    (hcont_post : ContinuousAt (fun d ↦ posteriorDensity ν f prior (emb d) θ) yStar) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalSPPrior ν f prior (emb (yE n ω)) θ) atTop
      (𝓝 (theoreticalSPPrior ν f prior (emb yStar) θ)) :=
  (ae_tendsto_empiricalMaximizer_of_wellSeparated hindep hident hD_meas hD_ae hsupp hcont_bf hmax
    hsep hyE_mem hyE_max).mono fun _ hω ↦ hcont_post.tendsto.comp hω

/-- Almost-sure convergence of the empirical IBF upper bound on continuous support for a fixed
sample `y`: at a maximizer `yStar ∈ D` where $d \mapsto B^N_{01}(\mathrm{emb}(d))$ is continuous,
almost surely $\overline{B}^{I^*}_{10}(y) \to \overline{B}^I_{10}(y)$. -/
theorem ae_tendsto_empIbfUpperBound_of_continuousAt {Data : Type*} {m₀ m₁ : Data → ℝ}
    {emb : α → Data} {D : Set α} (y : Data)
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hD_meas : MeasurableSet D) (hD_ae : ∀ᵐ ω ∂P, Y 0 ω ∈ D) (hyStar_mem : yStar ∈ D)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε})
    (hcont : ContinuousAt (fun d ↦ bayesFactor m₀ m₁ (emb d)) yStar)
    (hyStar_max : ∀ d ∈ D, bayesFactor m₀ m₁ (emb d) ≤ bayesFactor m₀ m₁ (emb yStar)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empIbfUpperBound m₀ m₁ (Finset.range (n + 1))
      Finset.nonempty_range_add_one (fun i ↦ emb (Y i ω)) y) atTop
      (𝓝 (ibfUpperBound m₀ m₁ (emb '' D) y)) := by
  have hmax_ae : ∀ k, ∀ᵐ ω ∂P,
      bayesFactor m₀ m₁ (emb (Y k ω)) ≤ bayesFactor m₀ m₁ (emb yStar) := fun k ↦
    (ae_mem_of_identDistrib hident hD_meas hD_ae k).mono fun ω hω ↦ hyStar_max (Y k ω) hω
  have hsSup : sSup (bayesFactor m₀ m₁ '' (emb '' D)) = bayesFactor m₀ m₁ (emb yStar) := by
    rw [← Set.image_comp]; exact sSup_image_eq_of_max hyStar_mem hyStar_max
  filter_upwards [ae_tendsto_sup_of_continuousAt hindep hident hsupp hcont hmax_ae] with ω hω
  simpa only [empIbfUpperBound_def, ibfUpperBound_def, hsSup] using tendsto_const_nhds.mul hω

/-- Almost-sure ratio convergence along a growing sample sequence: when
$0 < B^N_{01}(\mathrm{emb}(y^*))$ and $0 < B^N_{10}(y_n(\omega))$ for every `n`, almost surely
$\overline{B}^{I^*}_{10}(y_n(\omega)) / \overline{B}^I_{10}(y_n(\omega)) \to 1$. -/
theorem ae_tendsto_empIbfUpperBound_div_ibfUpperBound {Data : Type*} {m₀ m₁ : Data → ℝ}
    {emb : α → Data} {ySeq : ℕ → Ω → Data} {D : Set α}
    (hindep : iIndepFun Y P) (hident : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hD_meas : MeasurableSet D) (hD_ae : ∀ᵐ ω ∂P, Y 0 ω ∈ D) (hyStar_mem : yStar ∈ D)
    (hsupp : ∀ ε > 0, 0 < P {ω | dist (Y 0 ω) yStar < ε})
    (hcont : ContinuousAt (fun d ↦ bayesFactor m₀ m₁ (emb d)) yStar)
    (hyStar_max : ∀ d ∈ D, bayesFactor m₀ m₁ (emb d) ≤ bayesFactor m₀ m₁ (emb yStar))
    (hpos_sup : 0 < bayesFactor m₀ m₁ (emb yStar))
    (hpos_bf : ∀ n ω, 0 < bayesFactor m₁ m₀ (ySeq n ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ empIbfUpperBound m₀ m₁ (Finset.range (n + 1))
      Finset.nonempty_range_add_one (fun i ↦ emb (Y i ω)) (ySeq n ω) /
        ibfUpperBound m₀ m₁ (emb '' D) (ySeq n ω)) atTop (𝓝 1) := by
  have hmax_ae : ∀ k, ∀ᵐ ω ∂P,
      bayesFactor m₀ m₁ (emb (Y k ω)) ≤ bayesFactor m₀ m₁ (emb yStar) := fun k ↦
    (ae_mem_of_identDistrib hident hD_meas hD_ae k).mono fun ω hω ↦ hyStar_max (Y k ω) hω
  have hsSup : sSup (bayesFactor m₀ m₁ '' (emb '' D)) = bayesFactor m₀ m₁ (emb yStar) := by
    rw [← Set.image_comp]; exact sSup_image_eq_of_max hyStar_mem hyStar_max
  filter_upwards [ae_tendsto_sup_of_continuousAt hindep hident hsupp hcont hmax_ae] with ω hω
  have hratio : (fun n ↦ empIbfUpperBound m₀ m₁ (Finset.range (n + 1))
      Finset.nonempty_range_add_one (fun i ↦ emb (Y i ω)) (ySeq n ω) /
        ibfUpperBound m₀ m₁ (emb '' D) (ySeq n ω)) =
      fun n ↦ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ bayesFactor m₀ m₁ (emb (Y i ω))) / bayesFactor m₀ m₁ (emb yStar) := by
    ext n
    rw [empIbfUpperBound_def, ibfUpperBound_def, hsSup, mul_div_mul_left _ _ (hpos_bf n ω).ne']
  rw [hratio]
  simpa only [div_self hpos_sup.ne'] using hω.div_const (bayesFactor m₀ m₁ (emb yStar))

end MetricSupport

end Theorem42

/-! ### Chapter 9: Ghosh--Samanta Alternative Approach -/

section GhoshSamanta

variable {Data : Type*}

/-- Ghosh--Samanta Bayes factor $B^{GS}_{10}(y) = B^N_{01}(y_0) \cdot B^N_{10}(y)$, calibrated
by $c B^N_{10}(y_0) = 1$. -/
def gsBayesFactor10 (m₀ m₁ : Data → ℝ) (y₀ y : Data) : ℝ :=
  bayesFactor m₀ m₁ y₀ * bayesFactor m₁ m₀ y

lemma gsBayesFactor10_def (m₀ m₁ : Data → ℝ) (y₀ y : Data) :
    gsBayesFactor10 m₀ m₁ y₀ y = bayesFactor m₀ m₁ y₀ * bayesFactor m₁ m₀ y := rfl

/-- When $m_1$ is a strictly positive constant $c$ on $D$ and $y_0 \in D$ maximizes $m_0$ on $D$,
the supremum of $B^N_{01}$ over $D$ is attained at $y_0$. -/
theorem sSup_bayesFactor_eq_of_const_m1 {m₀ m₁ : Data → ℝ} {D : Set Data} {c : ℝ} {y₀ : Data}
    (hm₁ : ∀ d ∈ D, m₁ d = c) (hc : 0 < c) (hy₀ : y₀ ∈ D) (hmax : ∀ d ∈ D, m₀ d ≤ m₀ y₀) :
    sSup (bayesFactor m₀ m₁ '' D) = bayesFactor m₀ m₁ y₀ := by
  refine sSup_image_eq_of_max hy₀ fun d hd ↦ ?_
  rw [bayesFactor_def, bayesFactor_def, hm₁ d hd, hm₁ y₀ hy₀]
  exact div_le_div_of_nonneg_right (hmax d hd) hc.le

/-- Equivalence between the Ghosh--Samanta Bayes factor and the theoretical IBF upper bound: if
$m_1(d) = c > 0$ is constant over $d \in D$ and $y_0 \in D$ maximizes $m_0$ over $D$, then
$B^{GS}_{10}(y) = \overline{B}^I_{10}(y)$. -/
theorem gsBayesFactor10_eq_ibfUpperBound_of_const_m1 {m₀ m₁ : Data → ℝ} {D : Set Data}
    {c : ℝ} {y₀ : Data} (y : Data)
    (hm₁ : ∀ d ∈ D, m₁ d = c) (hc : 0 < c) (hy₀ : y₀ ∈ D) (hmax : ∀ d ∈ D, m₀ d ≤ m₀ y₀) :
    gsBayesFactor10 m₀ m₁ y₀ y = ibfUpperBound m₀ m₁ D y := by
  rw [gsBayesFactor10_def, ibfUpperBound_def, sSup_bayesFactor_eq_of_const_m1 hm₁ hc hy₀ hmax,
    mul_comm]

end GhoshSamanta

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for the empirical SP equivalence on a 2-point binary model
(`List Bool`) comparing a fair-coin null (`Θ₀ = Unit`) against a two-point biased-coin
alternative (`Θ₁ = Bool`) with strict separation between training-sample Bayes factors
($4/5 < 4/3$). -/
theorem nonvacuity_empiricalSPBayesFactor10_eq_empIbfUpperBound :
    let ν₀ : Measure Unit := Measure.dirac ()
    let ν₁ : Measure Bool := Measure.dirac false + Measure.dirac true
    let f₀ : List Bool → Unit → ℝ := fun d _ ↦ (1 / 2 : ℝ) ^ d.length
    let f₁ : List Bool → Bool → ℝ := fun d θ ↦
      d.foldr (fun x acc ↦ (if x = θ then (3 / 4 : ℝ) else 1 / 4) * acc) 1
    let prior₀ : Unit → ℝ := fun _ ↦ 1
    let prior₁ : Bool → ℝ := fun θ ↦ if θ then 3 / 4 else 1 / 4
    let T : Finset (Fin 2) := Finset.univ
    let hT : T.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let yTrain : Fin 2 → List Bool := ![([true]), ([false])]
    bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 0) <
      bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 1) ∧
    empiricalSPBayesFactor10 ν₀ ν₁ f₀ f₁ prior₀ prior₁ [true] [false] =
      empIbfUpperBound (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) T hT yTrain
        [true, false] := by
  intro ν₀ ν₁ f₀ f₁ prior₀ prior₁ T hT yTrain
  have hm₀ : ∀ d : List Bool, marginal ν₀ f₀ prior₀ d = (1 / 2 : ℝ) ^ d.length := fun d ↦ by
    simp [marginal_def, ν₀, f₀, prior₀]
  have hm₁ : ∀ d : List Bool,
      marginal ν₁ f₁ prior₁ d = f₁ d false * (1 / 4) + f₁ d true * (3 / 4) := fun d ↦ by
    rw [marginal_def]; simp only [ν₁]
    rw [integral_add_measure (integrable_dirac (by simp [ENNReal.mul_lt_top]))
      (integrable_dirac (by simp [ENNReal.mul_lt_top])), integral_dirac, integral_dirac]
    simp [prior₁]
  have hbf0 : bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 0) = 4 / 5 := by
    rw [bayesFactor_def, hm₀, hm₁]; norm_num [yTrain, f₁]
  have hbf1 : bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 1) = 4 / 3 := by
    rw [bayesFactor_def, hm₀, hm₁]; norm_num [yTrain, f₁]
  refine ⟨by rw [hbf0, hbf1]; norm_num, ?_⟩
  refine empiricalSPBayesFactor10_eq_empIbfUpperBound (ℓ₀ := 1) hT (Finset.mem_univ 1) rfl
    (fun ℓ _ ↦ ?_) (fun _ ↦ by norm_num [f₀]) (fun θ ↦ by cases θ <;> norm_num [f₁])
    (by rw [hm₀]; norm_num) (by rw [hm₁]; norm_num [f₁])
  fin_cases ℓ
  · change bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 0) ≤
      bayesFactor (marginal ν₀ f₀ prior₀) (marginal ν₁ f₁ prior₁) (yTrain 1)
    rw [hbf0, hbf1]; norm_num
  · exact le_rfl

private lemma isProbMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma map_toLp_gaussianReal_eq_multivariateGaussian (v : NNReal) :
    (gaussianReal 0 v).map (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) =
      multivariateGaussian 0 (Matrix.of ![![(v : ℝ)]]) := by
  have hS : (Matrix.of ![![(v : ℝ)]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      star_trivial]
    nlinarith [sq_nonneg (x 0), v.coe_nonneg]
  have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have _ : IsProbabilityMeasure
      ((gaussianReal 0 v).map (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t))) :=
    isProbMeasure_map_of_aemeasurable hcont.measurable.aemeasurable
  refine Measure.ext_of_charFun (funext fun y ↦ ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply,
    integral_map hcont.measurable.aemeasurable (by fun_prop)]
  have hinner : ∀ t : ℝ, ⟪WithLp.toLp 2 (fun _ : Fin 1 ↦ t), y⟫ = t * y 0 := fun t ↦ by
    simp [PiLp.inner_apply, mul_comm]
  simp_rw [hinner]
  have hcf := charFun_gaussianReal (μ := 0) (v := v) (y 0)
  rw [charFun_apply_real] at hcf
  simp only [PiLp.inner_apply, WithLp.ofLp_zero, Pi.zero_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, zero_sub, dotProduct, Matrix.mulVec,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
  convert hcf using 2
  · simp [mul_comm]
  · push_cast; ring

private lemma integral_fin0_const (c : ℝ) :
    ∫ _ : EuclideanSpace ℝ (Fin 0), c ∂volume = c := by
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin 0 → ℝ))) volume volume :=
    PiLp.volume_preserving_toLp (Fin 0)
  rw [← hmp.integral_comp', integral_const, smul_eq_mul, Measure.real_def]
  have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 ↦ Set.univ := by
    ext x; simp
  change ((Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal * c = c
  rw [huniv, Measure.pi_pi]; simp

private lemma integral_fin1_eq (g : ℝ → ℝ) :
    ∫ θ : EuclideanSpace ℝ (Fin 1), g (θ.ofLp 0) ∂volume = ∫ x : ℝ, g x ∂volume := by
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin 1 → ℝ))) volume volume :=
    PiLp.volume_preserving_toLp (Fin 1)
  rw [← hmp.integral_comp']
  have heq : (fun x : Fin 1 → ℝ ↦ g ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ) x).ofLp 0)) =
      fun x : Fin 1 → ℝ ↦ ∏ i : Fin 1, g (x i) := by ext x; simp
  rw [heq]
  change ∫ x : Fin 1 → ℝ, ∏ i : Fin 1, g (x i) ∂Measure.pi _ = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin 1) (t : ℝ) ↦ g t)]; simp

private lemma normalMean_score_hasLaw (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (n : ℕ) :
    let v : NNReal := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    let P : Measure (Fin (n + 1) → ℝ) := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal μ₀ v
    HasLaw (fun ω : Fin (n + 1) → ℝ ↦
        WithLp.toLp 2 fun _ : Fin 1 ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean ω - μ₀) / σ₀ ^ 2)
      (multivariateGaussian 0 (Matrix.of ![![σ₀⁻¹ ^ 2]])) P := by
  intro v P
  have hind : iIndepFun (fun (i : Fin (n + 1)) (ω : Fin (n + 1) → ℝ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have hcoord : ∀ i : Fin (n + 1), HasLaw (fun ω : Fin (n + 1) → ℝ ↦ ω i) (gaussianReal μ₀ v) P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hmean := hasLaw_sampleMean_of_iIndepFun hσ hind hcoord
  have hm_mean : Measurable (sampleMean (ι := Fin (n + 1))) := by
    rw [sampleMean_def]
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const _
  set vₙ : NNReal := ⟨σ₀ ^ 2 / ((n + 1 : ℕ) : ℝ), by positivity⟩
  set v₀ : NNReal := ⟨σ₀⁻¹ ^ 2, sq_nonneg _⟩
  set c : ℝ := √((n + 1 : ℕ) : ℝ) / σ₀ ^ 2
  have hmean_v : P.map sampleMean = gaussianReal μ₀ vₙ := by
    rw [show sampleMean = (fun ω : Fin (n + 1) → ℝ ↦ sampleMean fun i ↦ ω i) from rfl,
      hmean.map_eq]
    congr 1; apply Subtype.ext
    change σ₀ ^ 2 / ↑(Fintype.card (Fin (n + 1))) = σ₀ ^ 2 / ((n + 1 : ℕ) : ℝ)
    simp [Fintype.card_fin]
  have h1 : P.map (fun ω ↦ sampleMean ω + -μ₀) = gaussianReal 0 vₙ := by
    change P.map ((fun x ↦ x + -μ₀) ∘ sampleMean) = _
    rw [← Measure.map_map (measurable_add_const (-μ₀)) hm_mean, hmean_v,
      gaussianReal_map_add_const, add_neg_cancel]
  have h2 : P.map (fun ω ↦ c * (sampleMean ω + -μ₀)) = gaussianReal 0 v₀ := by
    change P.map ((fun x ↦ c * x) ∘ fun ω ↦ sampleMean ω + -μ₀) = _
    rw [← Measure.map_map (measurable_const_mul c) (hm_mean.add_const (-μ₀)), h1,
      gaussianReal_map_const_mul, mul_zero]
    congr 1; apply Subtype.ext
    change c ^ 2 * (σ₀ ^ 2 / ((n + 1 : ℕ) : ℝ)) = σ₀⁻¹ ^ 2
    have hr2 : (√((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [c]; rw [div_pow, hr2]; field_simp [hσ.ne', hn1]
  have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  have hΔ_eq : (fun ω : Fin (n + 1) → ℝ ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean ω - μ₀) / σ₀ ^ 2) =
      (fun t : ℝ ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ t) ∘
        (fun ω : Fin (n + 1) → ℝ ↦ c * (sampleMean ω + -μ₀)) := by
    ext ω i; simp only [Function.comp_apply, c]; ring
  rw [hΔ_eq]
  refine ⟨(hcont.measurable.comp ((hm_mean.add_const (-μ₀)).const_mul c)).aemeasurable, ?_⟩
  rw [← Measure.map_map hcont.measurable ((hm_mean.add_const (-μ₀)).const_mul c), h2,
    map_toLp_gaussianReal_eq_multivariateGaussian v₀]; rfl

private lemma prod_gaussianPDFReal_eq_exp_log {σ₀ : ℝ} (hσ : 0 < σ₀) (m : ℕ)
    (y : Fin m → ℝ) (μ : ℝ) :
    ∏ i : Fin m, gaussianPDFReal μ (⟨σ₀ ^ 2, sq_nonneg σ₀⟩ : NNReal) (y i) =
      Real.exp (-((m : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
        (∑ i : Fin m, (y i - μ) ^ 2) / (2 * σ₀ ^ 2)) := by
  have h2piσ : 0 < 2 * π * σ₀ ^ 2 := by positivity
  set v : NNReal := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
  have h1 : ∀ x : ℝ, gaussianPDFReal μ v x =
      Real.exp (-(1 / 2) * Real.log (2 * π * σ₀ ^ 2) - (x - μ) ^ 2 / (2 * σ₀ ^ 2)) := fun x ↦ by
    rw [gaussianPDFReal_def]
    change (√(2 * π * σ₀ ^ 2))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ₀ ^ 2)) = _
    rw [show -(1 / 2) * Real.log (2 * π * σ₀ ^ 2) - (x - μ) ^ 2 / (2 * σ₀ ^ 2) =
        -(1 / 2) * Real.log (2 * π * σ₀ ^ 2) + -(x - μ) ^ 2 / (2 * σ₀ ^ 2) by ring, Real.exp_add]
    congr 1
    rw [show -(1 / 2) * Real.log (2 * π * σ₀ ^ 2) = -(Real.log (2 * π * σ₀ ^ 2) * (1 / 2)) by ring,
      Real.exp_neg, ← Real.rpow_def_of_pos h2piσ, ← Real.sqrt_eq_rpow]
  simp_rw [h1, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  congr 1; ring

private lemma normalMean_logLik_quad {σ₀ : ℝ} (hσ : 0 < σ₀) {n : ℕ} (ω : Fin (n + 1) → ℝ)
    (θ : EuclideanSpace ℝ (Fin 1)) :
    -(((n + 1 : ℕ) : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
        (∑ i : Fin (n + 1), (ω i - θ.ofLp 0) ^ 2) / (2 * σ₀ ^ 2) =
      (-(((n + 1 : ℕ) : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
        (∑ i : Fin (n + 1), (ω i - sampleMean ω) ^ 2) / (2 * σ₀ ^ 2)) -
      (((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) *
        ‖θ - WithLp.toLp 2 (fun _ ↦ sampleMean ω)‖ ^ 2 := by
  have hnorm : ‖θ - WithLp.toLp 2 (fun _ ↦ sampleMean ω)‖ ^ 2 =
      (sampleMean ω - θ.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs, sub_eq_neg_add]; ring
  have hss := sum_sq_sub_const_eq_sampleSumSqDev_add ω (θ.ofLp 0)
  have hss0 := sum_sq_sub_const_eq_sampleSumSqDev_add ω (sampleMean ω)
  simp only [Fintype.card_fin, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hss hss0
  rw [hnorm, hss, ← hss0]
  field_simp [hσ.ne']; ring

private lemma integrable_fin0_const (c : ℝ) :
    Integrable (fun _ : EuclideanSpace ℝ (Fin 0) ↦ c) volume := by
  have hmp : MeasurePreserving (⇑(MeasurableEquiv.toLp 2 (Fin 0 → ℝ))) volume volume :=
    PiLp.volume_preserving_toLp (Fin 0)
  rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 0 → ℝ)).measurableEmbedding]
  have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
    refine ⟨?_⟩
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi fun _ : Fin 0 ↦ Set.univ := by
      ext x; simp
    change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ < ⊤
    rw [huniv, Measure.pi_pi]; simp
  exact integrable_const c

private lemma normalMean_train_ge (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (x : ℝ) :
    let v : NNReal := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    let f₀ : (Σ m : ℕ, Fin m → ℝ) → EuclideanSpace ℝ (Fin 0) → ℝ :=
      fun ⟨_, y⟩ _ ↦ ∏ i, gaussianPDFReal μ₀ v (y i)
    let f₁ : (Σ m : ℕ, Fin m → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ⟨_, y⟩ θ ↦ ∏ i, gaussianPDFReal (θ.ofLp 0) v (y i)
    √(2 * π * σ₀ ^ 2) ≤
      bayesFactor (marginal volume f₁ fun _ ↦ 1) (marginal volume f₀ fun _ ↦ 1) ⟨1, fun _ ↦ x⟩ := by
  intro v f₀ f₁
  have hv_ne : v ≠ 0 := by intro h; have : σ₀ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
  have h2piσ : 0 < 2 * π * σ₀ ^ 2 := by positivity
  have hm₀ : marginal volume f₀ (fun _ ↦ 1) ⟨1, fun _ ↦ x⟩ = gaussianPDFReal μ₀ v x := by
    rw [marginal_def]
    simpa [f₀, Fin.prod_univ_one] using integral_fin0_const (gaussianPDFReal μ₀ v x)
  have hm₁ : marginal volume f₁ (fun _ ↦ 1) ⟨1, fun _ ↦ x⟩ = 1 := by
    rw [marginal_def]
    have heq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ f₁ ⟨1, fun _ ↦ x⟩ θ * 1) =
        fun θ ↦ gaussianPDFReal x v (θ.ofLp 0) := by
      ext θ; simp only [f₁, Fin.prod_univ_one, mul_one, gaussianPDFReal_def]; congr 2; ring
    rw [heq, integral_fin1_eq, integral_gaussianPDFReal_eq_one x hv_ne]
  rw [bayesFactor_def, hm₁, hm₀]
  have hpos_pdf : 0 < gaussianPDFReal μ₀ v x := by
    rw [gaussianPDFReal_def]; change 0 < (√(2 * π * σ₀ ^ 2))⁻¹ * _; positivity
  have hle_pdf : gaussianPDFReal μ₀ v x ≤ (√(2 * π * σ₀ ^ 2))⁻¹ := by
    rw [gaussianPDFReal_def]
    change (√(2 * π * σ₀ ^ 2))⁻¹ * Real.exp (-(x - μ₀) ^ 2 / (2 * σ₀ ^ 2)) ≤ _
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)))
  rw [le_div_iff₀ hpos_pdf]
  exact (mul_le_mul_of_nonneg_left hle_pdf (Real.sqrt_nonneg _)).trans_eq
    (mul_inv_cancel₀ (Real.sqrt_pos.mpr h2piσ).ne')

private lemma normalMean_marginal1_pos {σ₀ : ℝ} (hσ : 0 < σ₀) (n : ℕ) (ω : Fin (n + 1) → ℝ) :
    let v : NNReal := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    let f₁ : (Σ m : ℕ, Fin m → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ⟨_, y⟩ θ ↦ ∏ i, gaussianPDFReal (θ.ofLp 0) v (y i)
    0 < marginal volume f₁ (fun _ ↦ 1) ⟨n + 1, ω⟩ := by
  intro v f₁
  rw [marginal_def]
  set ℓm : ℝ := -(((n + 1 : ℕ) : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
      (∑ i : Fin (n + 1), (ω i - sampleMean ω) ^ 2) / (2 * σ₀ ^ 2)
  have heq : (fun θ : EuclideanSpace ℝ (Fin 1) ↦ f₁ ⟨n + 1, ω⟩ θ * 1) =
      fun θ ↦ Real.exp ℓm *
        Real.exp (-(((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) * (θ.ofLp 0 - sampleMean ω) ^ 2) := by
    ext θ
    rw [mul_one,
      show f₁ ⟨n + 1, ω⟩ θ = _ from prod_gaussianPDFReal_eq_exp_log hσ (n + 1) ω (θ.ofLp 0),
      normalMean_logLik_quad hσ ω θ,
      show ℓm - (((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) *
          ‖θ - WithLp.toLp 2 (fun _ ↦ sampleMean ω)‖ ^ 2 =
        ℓm + -(((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) *
          ‖θ - WithLp.toLp 2 (fun _ ↦ sampleMean ω)‖ ^ 2 by ring, Real.exp_add]
    congr 2; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_const_mul,
    integral_fin1_eq (fun t ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) *
      (t - sampleMean ω) ^ 2)),
    integral_sub_right_eq_self (fun t ↦ Real.exp (-(((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) * t ^ 2))
      (sampleMean ω),
    integral_gaussian]
  positivity

private lemma normalMean_fisherInfo_posDef {σ₀ : ℝ} (hσ : 0 < σ₀) :
    (Matrix.of ![![σ₀⁻¹ ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, star_trivial]
  nlinarith [sq_pos_of_ne_zero hx0, show (0 : ℝ) < σ₀⁻¹ ^ 2 by positivity]

private lemma normalMean_bahadur_zero (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (n : ℕ)
    (ω : Fin (n + 1) → ℝ) :
    √((n + 1 : ℕ) : ℝ) •
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ sampleMean ω) - WithLp.toLp 2 (fun _ : Fin 1 ↦ μ₀)) -
      (Matrix.of ![![σ₀⁻¹ ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹.toEuclideanLin
        (WithLp.toLp 2 fun _ : Fin 1 ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean ω - μ₀) / σ₀ ^ 2) = 0 := by
  ext i; fin_cases i
  simp [Matrix.toEuclideanLin]
  field_simp [hσ.ne']; ring

private lemma normalMean_quad_expansion (μ₀ : ℝ) {σ₀ : ℝ} (hσ : 0 < σ₀) (n : ℕ)
    (ω : Fin (n + 1) → ℝ) :
    (((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) * (sampleMean ω - μ₀) ^ 2 =
      ⟪√((n + 1 : ℕ) : ℝ) •
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ sampleMean ω) - WithLp.toLp 2 (fun _ : Fin 1 ↦ μ₀)),
        WithLp.toLp 2 fun _ : Fin 1 ↦ √((n + 1 : ℕ) : ℝ) * (sampleMean ω - μ₀) / σ₀ ^ 2⟫ -
      (1 / 2) * ⟪√((n + 1 : ℕ) : ℝ) •
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ sampleMean ω) - WithLp.toLp 2 (fun _ : Fin 1 ↦ μ₀)),
        (Matrix.of ![![σ₀⁻¹ ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin
          (√((n + 1 : ℕ) : ℝ) •
            (WithLp.toLp 2 (fun _ : Fin 1 ↦ sampleMean ω) -
              WithLp.toLp 2 (fun _ : Fin 1 ↦ μ₀)))⟫ + 0 := by
  rw [add_zero]
  simp only [PiLp.inner_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_one, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Matrix.cons_val_zero]
  have hr2 : (√((n + 1 : ℕ) : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  field_simp [hσ.ne']; nlinarith [hr2]

/-- Concrete statistical instantiation of `theorem3_1_ibfLowerBound_of_wilksLRStat` on the Normal
mean model $H_0 : N(\mu_0, \sigma_0^2)$ vs. $H_1 : N(\mu, \sigma_0^2)$ ($k_0 = 0, k_1 = 1$, flat
prior $\pi_1^N(\mu) = 1$, minimal training samples of size $1$) under i.i.d. $N(\mu_0, \sigma_0^2)$
sampling. -/
theorem nonvacuity_theorem3_1_normalMean (μ₀ : ℝ) {σ₀ ε : ℝ} (hσ : 0 < σ₀) (hε : 0 < ε)
    {p : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ} (hp : ∀ n ω, 0 ≤ p n ω) :
    let v : NNReal := ⟨σ₀ ^ 2, sq_nonneg σ₀⟩
    let f₀ : (Σ m : ℕ, Fin m → ℝ) → EuclideanSpace ℝ (Fin 0) → ℝ :=
      fun ⟨_, y⟩ _ ↦ ∏ i, gaussianPDFReal μ₀ v (y i)
    let f₁ : (Σ m : ℕ, Fin m → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun ⟨_, y⟩ θ ↦ ∏ i, gaussianPDFReal (θ.ofLp 0) v (y i)
    let prior₀ : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 1
    let prior₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let D : Set (Σ m : ℕ, Fin m → ℝ) := Set.range fun x : ℝ ↦ ⟨1, fun _ ↦ x⟩
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal μ₀ v).real
      {ω : Fin (n + 1) → ℝ | ε ≤ sellkeLowerBound (p n ω) /
        ibfLowerBound (marginal volume f₀ prior₀) (marginal volume f₁ prior₁) D ⟨n + 1, ω⟩})
      atTop (𝓝 0) := by
  intro v f₀ f₁ prior₀ prior₁ D
  have h2piσ : 0 < 2 * π * σ₀ ^ 2 := by positivity
  let P : (n : ℕ) → Measure (Fin (n + 1) → ℝ) :=
    fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal μ₀ v
  let ℓ₀ : (n : ℕ) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 0) → ℝ :=
    fun n ω _ ↦ -(((n + 1 : ℕ) : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
      (∑ i : Fin (n + 1), (ω i - μ₀) ^ 2) / (2 * σ₀ ^ 2)
  let ℓ₁ : (n : ℕ) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun n ω θ ↦ -(((n + 1 : ℕ) : ℝ) / 2) * Real.log (2 * π * σ₀ ^ 2) -
      (∑ i : Fin (n + 1), (ω i - θ.ofLp 0) ^ 2) / (2 * σ₀ ^ 2)
  let r : ℕ → ℝ := fun n ↦ √((n + 1 : ℕ) : ℝ)
  let θ₁_star : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ μ₀
  let θ₁_hat : (n : ℕ) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ω ↦ WithLp.toLp 2 fun _ ↦ sampleMean ω
  let Δ : (n : ℕ) → (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin 1) :=
    fun n ω ↦ WithLp.toLp 2 fun _ ↦ r n * (sampleMean ω - μ₀) / σ₀ ^ 2
  let I₀_mat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![σ₀⁻¹ ^ 2]]
  have hΔ_law : ∀ n, HasLaw (Δ n) (multivariateGaussian 0 I₀_mat) (P n) :=
    normalMean_score_hasLaw μ₀ hσ
  have hΔ_tendsto : TendstoInDistribution Δ atTop (id : EuclideanSpace ℝ (Fin 1) → _)
      P (multivariateGaussian 0 I₀_mat) := by
    refine TendstoInDistribution.mk (fun n ↦ (hΔ_law n).aemeasurable) aemeasurable_id ?_
    have hmap : ∀ n, (⟨(P n).map (Δ n),
        isProbMeasure_map_of_aemeasurable (hΔ_law n).aemeasurable⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
        ⟨(multivariateGaussian 0 I₀_mat).map id,
          isProbMeasure_map_of_aemeasurable aemeasurable_id⟩ := fun n ↦ by
      ext1; simp only [Measure.map_id, (hΔ_law n).map_eq]
    simp_rw [hmap]; exact tendsto_const_nhds
  have hℓ₁_hi : ∀ n ω (θ : EuclideanSpace ℝ (Fin 1)),
      ℓ₁ n ω θ ≤ ℓ₁ n ω (θ₁_hat n ω) - ((n : ℝ) * σ₀⁻¹ ^ 2 / 2) * ‖θ - θ₁_hat n ω‖ ^ 2 := by
    intro n ω θ
    have hq := normalMean_logLik_quad hσ ω θ
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hmul : ((n : ℝ) * σ₀⁻¹ ^ 2 / 2) * ‖θ - θ₁_hat n ω‖ ^ 2 ≤
        (((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) * ‖θ - θ₁_hat n ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
    dsimp only [ℓ₁, θ₁_hat]; linarith
  have hlr_eq : ∀ n ω, ℓ₁ n ω (θ₁_hat n ω) - ℓ₁ n ω θ₁_star =
      (((n + 1 : ℕ) : ℝ) * σ₀⁻¹ ^ 2 / 2) * (sampleMean ω - μ₀) ^ 2 := fun n ω ↦ by
    have hq := normalMean_logLik_quad hσ ω θ₁_star
    have hnorm : ‖(WithLp.toLp 2 fun _ : Fin 1 ↦ μ₀) -
        WithLp.toLp 2 (fun _ : Fin 1 ↦ sampleMean ω)‖ ^ 2 = (sampleMean ω - μ₀) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, sq_abs]; ring
    dsimp only [ℓ₁, θ₁_hat, θ₁_star] at hq ⊢; rw [hnorm] at hq; linarith
  have hLR_meas : ∀ n, AEMeasurable (fun ω ↦ ℓ₁ n ω (θ₁_hat n ω) - ℓ₁ n ω θ₁_star) (P n) := by
    intro n; simp_rw [hlr_eq]
    have hm_mean : Measurable (sampleMean (ι := Fin (n + 1))) := by
      rw [sampleMean_def]
      exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).div_const _
    exact (((hm_mean.sub_const μ₀).pow_const 2).const_mul _).aemeasurable
  have hzero_prob : ∀ {η : ℝ}, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω : Fin (n + 1) → ℝ | η ≤ (0 : ℝ)}) atTop (𝓝 0) := by
    intro η hη
    have hempty : ∀ n, {ω : Fin (n + 1) → ℝ | η ≤ (0 : ℝ)} = ∅ := fun n ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hη h
    simp_rw [hempty, measureReal_empty]; exact tendsto_const_nhds
  exact theorem3_1_ibfLowerBound_of_wilksLRStat (P := P) (P' := multivariateGaussian 0 I₀_mat)
    (k₀ := 0) (k₁ := 1) (f₀ := f₀) (f₁ := f₁) (prior₀ := prior₀) (prior₁ := prior₁)
    (ℓ₀ := ℓ₀) (ℓ₁ := ℓ₁) (D := D) (yFull := fun n ω ↦ ⟨n + 1, ω⟩)
    (θ₀_hat := fun _ _ ↦ 0) (θ₁_hat := θ₁_hat) (θ₁_star := θ₁_star) (I₀_mat := I₀_mat)
    (r := r) (Δ := Δ) (ρ := fun _ _ ↦ 0) (p := p) (Z := id)
    (b := √(2 * π * σ₀ ^ 2)) (δ := 1) (c₀ := 1) (M₀ := 0) (C₁ := 1) (m₁ := σ₀⁻¹ ^ 2)
    Nat.zero_lt_one ⟨⟨1, fun _ ↦ 0⟩, 0, rfl⟩ (Real.sqrt_pos.mpr h2piσ) zero_lt_one zero_lt_one
    le_rfl zero_lt_one (by positivity) hp (by rintro _ ⟨x, rfl⟩; exact normalMean_train_ge μ₀ hσ x)
    (.of_forall fun n ω _ ↦ prod_gaussianPDFReal_eq_exp_log hσ (n + 1) ω μ₀)
    (fun _ ↦ zero_le_one) (.of_forall fun _ _ _ _ ↦ le_rfl)
    (.of_forall fun _ _ θ _ ↦ by rw [Subsingleton.elim θ 0]; simp)
    (.of_forall fun n ω ↦
      integrable_fin0_const ((∏ i : Fin (n + 1), gaussianPDFReal μ₀ v (ω i)) * 1))
    (.of_forall fun n ω θ ↦ prod_gaussianPDFReal_eq_exp_log hσ (n + 1) ω (θ.ofLp 0))
    (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) (.of_forall hℓ₁_hi)
    (.of_forall fun n ω ↦ normalMean_marginal1_pos hσ n ω)
    (.of_forall fun _ _ ↦ le_rfl) (normalMean_fisherInfo_posDef hσ) hΔ_tendsto
    ⟨aemeasurable_id, Measure.map_id⟩ hLR_meas
    (fun η hη ↦ by
      dsimp only [r, θ₁_hat, θ₁_star, I₀_mat, Δ]
      simp_rw [normalMean_bahadur_zero μ₀ hσ, norm_zero]
      exact hzero_prob hη)
    (fun n ω ↦ (hlr_eq n ω).trans (normalMean_quad_expansion μ₀ hσ n ω))
    (fun η hη ↦ by simp_rw [abs_zero]; exact hzero_prob hη) hε

end NonVacuity

end Papers.arxiv_2402_06112
