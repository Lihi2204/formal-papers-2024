module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yijie Wang, Grani A. Hanasusanto, and Chin Pang Ho, "Generalization Bounds for Contextual Stochastic
Optimization using Kernel Regression", arXiv:2407.10764 (snapshot dated 2024-07-15),
https://arxiv.org/abs/2407.10764. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2407_10764/README.md. -/

public import Papers.arxiv_2407_10764.GeneralizationBound

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Suboptimality Bounds and Sample Complexity for Nadaraya--Watson CSO

Formalization of Theorem 1 and Corollary 1 of arXiv:2407.10764 (snapshot dated 2024-07-15),
establishing the
uniform finite-sample generalization bound over a bounded feasible set $\mathcal{X}$, the
suboptimality bound for empirical minimizers under optimal bandwidth scaling $h(n)$, the
corresponding sample complexity guarantee, and concrete non-vacuity witnesses on a non-degenerate
contextual stochastic optimization model.

## Main declarations

- `Papers.arxiv_2407_10764.generalization_bound_uniform`: uniform finite-sample
  generalization bound over $\mathcal{X}$ via $\tau$-net covering and union bound.
- `Papers.arxiv_2407_10764.suboptimality_bound`: Theorem 1,
  high-probability suboptimality bound relative to any $\bm x^\star \in \mathcal{X}$.
- `Papers.arxiv_2407_10764.suboptimality_bound_sInf`: Theorem 1 relative to the true
  conditional infimum
  $\inf_{\bm x \in \mathcal{X}} \mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$.
- `sample_complexity_suboptimality_bound`: Corollary 1, $\epsilon$-suboptimality with
  probability at least $1 - \delta$
  once $n \ge N_{\mathrm{sample}}$.
- `Papers.arxiv_2407_10764.sample_complexity_suboptimality_bound_sInf`: Corollary 1
  relative to the true conditional infimum over $\mathcal{X}$.
- `Papers.arxiv_2407_10764.exists_nondegenerate_suboptimality_model`,
  `Papers.arxiv_2407_10764.exists_nondegenerate_sample_complexity_model`: joint
  intended-domain non-vacuity witnesses with continuous uniform covariates and covariate-dependent
  stochastic conditional responses.

## Source correspondence

From `Manuscript.tex` (snapshot dated 2024-07-15):

- Proof of Theorem 1 (covering-net uniform bound, lines 400--421): `generalization_bound_uniform`.
- Theorem 1 (`\label{thm:suboptimality}`, lines 237--248, 423--441): `suboptimality_bound`,
  `suboptimality_bound_sInf`.
- Corollary 1 (`\label{coro:sample_complex}`, lines 252--263):
  `sample_complexity_suboptimality_bound`, `sample_complexity_suboptimality_bound_sInf`.

## Formalization Notes

Theorem 1 and Corollary 1 require the closed Euclidean ball $\overline{B}(\bm\gamma, h(n))$ to lie
almost everywhere in the support of the covariate marginal density $f$ (`hf_ball`) so that
$c \underline{f} h(n)^p \le p_{h(n)}$ holds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Metric Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_10764

section Helpers

private lemma measurable_nwExpectedLoss_eval {Ω : Type*} [MeasurableSpace Ω] {n d p q : ℕ}
    (h : ℝ) {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (γ : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d))
    (hℓ_meas : Measurable (ℓ x)) :
    Measurable fun ω ↦
      nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x := by
  simp_rw [nwExpectedLoss_apply, ProbabilityTheory.nadarayaWatsonEstimator_eq_ite]
  have hK : ∀ i : Fin n, Measurable fun ω ↦ sphericalKernel (dist γ (γSamp i ω) / h) :=
    fun i ↦ measurable_sphericalKernel.comp
      (((continuous_const.dist continuous_id).measurable.comp (hγ_meas i)).div_const h)
  have hdenom : Measurable fun ω ↦
      ProbabilityTheory.nadarayaWatsonDenom sphericalKernel h (fun i ↦ γSamp i ω) γ := by
    simp_rw [ProbabilityTheory.nadarayaWatsonDenom_apply]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ hK i
  have hnum : Measurable fun ω ↦
      ∑ i : Fin n, sphericalKernel (dist γ (γSamp i ω) / h) * ℓ x (ξSamp i ω) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (hK i).mul (hℓ_meas.comp (hξ_meas i))
  exact Measurable.ite (hdenom (measurableSet_singleton 0)) measurable_const (hnum.div hdenom)

private lemma rpow_div_nat_pow {z : ℝ} (hz : 0 ≤ z) (a : ℝ) {m : ℕ} (hm : m ≠ 0) :
    (z ^ (a / (m : ℝ))) ^ m = z ^ a := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← Real.rpow_natCast (z ^ (a / (m : ℝ))) m, ← Real.rpow_mul hz, div_mul_cancel₀ a hm_ne]

private lemma two_mul_bias_add_mad_eq_optimalSuboptimalityError
    {n d p : ℕ} (hn : 0 < n) [NeZero p] {D τ δ Lx Lγ fLower : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ D) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hLγ : 0 < Lγ) (hfLower : 0 < fLower) :
    let h := optimalBandwidth n d p D τ δ Lγ fLower
    2 * Lγ * h +
        2 * Real.sqrt ((2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)) /
          ((n : ℝ) * unitBallVolumeConst p * fLower * h ^ p)) +
        4 * Lx * τ =
      optimalSuboptimalityError n d p D τ δ Lx Lγ fLower := by
  intro h
  rw [optimalSuboptimalityError_def]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < unitBallVolumeConst p := unitBallVolumeConst_pos p
  have hratio : 1 ≤ D / τ := (one_le_div hτ_pos).mpr hτ_le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hDt : (1 : ℝ) ≤ (D / τ) ^ d := one_le_pow₀ hratio
  have hcov_ge : 1 ≤ (3 : ℝ) ^ d * (D / τ) ^ d :=
    one_mul (1 : ℝ) ▸ mul_le_mul h3d hDt zero_le_one (by positivity)
  have hlog_arg : 1 < 2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ := by
    rw [lt_div_iff₀ hδ₀, one_mul]; linarith
  let K : ℝ := Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)
  have hK_pos : 0 < K := Real.log_pos hlog_arg
  let A : ℝ := 2 * K / ((n : ℝ) * unitBallVolumeConst p * fLower)
  have hA_pos : 0 < A := by positivity
  let B : ℝ := 2 * Lγ ^ 2 * (n : ℝ) * unitBallVolumeConst p * fLower / ((p : ℝ) ^ 2 * K)
  have hB_pos : 0 < B := by positivity
  have hh_def : h = B ^ (-1 / ((p : ℝ) + 2)) := by
    dsimp only [h]
    rw [optimalBandwidth_def]
  have hh_pos : 0 < h := hh_def ▸ Real.rpow_pos_of_pos hB_pos _
  have hr_ne : p + 2 ≠ 0 := by omega
  have hr_cast : ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 := by push_cast; rfl
  have hh_pow : h ^ (p + 2) = B⁻¹ := by
    rw [hh_def, ← Real.rpow_natCast (B ^ (-1 / ((p : ℝ) + 2))) (p + 2),
      ← Real.rpow_mul hB_pos.le, hr_cast]
    have hexp : -1 / ((p : ℝ) + 2) * ((p : ℝ) + 2) = -1 := by
      have hr_pos : (0 : ℝ) < (p : ℝ) + 2 := by positivity
      field_simp [hr_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  have hB_inv : B⁻¹ = (p : ℝ) ^ 2 * A / (4 * Lγ ^ 2) := by
    dsimp only [B, A]
    field_simp
    ring
  have hterm1 : 2 * Lγ * h =
      2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
        ((p : ℝ) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
        A ^ (1 / ((p : ℝ) + 2)) := by
    have h1_pos : 0 ≤ 2 * Lγ * h := by positivity
    have h2_pos : 0 ≤ 2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
        ((p : ℝ) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
        A ^ (1 / ((p : ℝ) + 2)) := by positivity
    refine (pow_left_inj₀ h1_pos h2_pos hr_ne).mp ?_
    rw [mul_pow, mul_pow, hh_pow, hB_inv, mul_pow, mul_pow, mul_pow, div_pow, ← hr_cast]
    rw [rpow_div_nat_pow hLγ.le (p : ℝ) hr_ne, rpow_div_nat_pow hA_pos.le 1 hr_ne,
      rpow_div_nat_pow (by positivity) 1 hr_ne, Real.rpow_natCast, Real.rpow_one,
      Real.rpow_one]
    have h2p : (2 : ℝ) ^ (p + 2) = 4 * (2 : ℝ) ^ p := by
      rw [pow_add]
      ring
    field_simp
    ring
  have hterm2 : 2 * Real.sqrt ((2 * K) / ((n : ℝ) * unitBallVolumeConst p * fLower * h ^ p)) =
      2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
        ((2 : ℝ) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
        A ^ (1 / ((p : ℝ) + 2)) := by
    have harg_eq : (2 * K) / ((n : ℝ) * unitBallVolumeConst p * fLower * h ^ p) =
        A / h ^ p := by
      dsimp only [A]
      rw [div_div]
    rw [harg_eq]
    have h1_nn : 0 ≤ 2 * Real.sqrt (A / h ^ p) := by positivity
    have h2_nn : 0 ≤ 2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
        ((2 : ℝ) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
        A ^ (1 / ((p : ℝ) + 2)) := by positivity
    have hr2_ne : 2 * (p + 2) ≠ 0 := by omega
    refine (pow_left_inj₀ h1_nn h2_nn hr2_ne).mp ?_
    rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity), mul_pow, div_pow,
      pow_right_comm h p (p + 2), hh_pow, hB_inv]
    have hrhs_pow :
        (2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
            ((2 : ℝ) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
            A ^ (1 / ((p : ℝ) + 2))) ^ (p + 2) =
          (2 : ℝ) ^ (p + 2) * Lγ ^ p * ((2 : ℝ) ^ (p + 2) / (4 * (p : ℝ) ^ p)) * A := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, ← hr_cast,
        rpow_div_nat_pow hLγ.le (p : ℝ) hr_ne,
        rpow_div_nat_pow hA_pos.le 1 hr_ne,
        rpow_div_nat_pow (by positivity) 1 hr_ne,
        Real.rpow_natCast, Real.rpow_one, Real.rpow_one]
    rw [mul_comm 2 (p + 2), pow_mul, hrhs_pow]
    have h2sq : ((2 : ℝ) ^ (p + 2)) ^ 2 = (4 : ℝ) ^ p * 16 := by
      rw [← pow_mul, mul_comm (p + 2) 2, pow_mul]
      norm_num
      rw [pow_add]
      norm_num
    have h4p2 : ((2 : ℝ) ^ 2) ^ (p + 2) = (4 : ℝ) ^ p * 16 := by
      norm_num
      rw [pow_add]
      norm_num
    have hAp2 : A ^ (p + 2) = A ^ p * A ^ 2 := by rw [pow_add]
    have hden : ((p : ℝ) ^ 2 * A / (4 * Lγ ^ 2)) ^ p =
        ((p : ℝ) ^ p) ^ 2 * A ^ p / ((4 : ℝ) ^ p * (Lγ ^ p) ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, pow_right_comm (p : ℝ) 2 p, pow_right_comm Lγ 2 p]
    have hlhs_simp : ((2 : ℝ) ^ 2) ^ (p + 2) *
          (A ^ (p + 2) / ((p : ℝ) ^ 2 * A / (4 * Lγ ^ 2)) ^ p) =
        ((4 : ℝ) ^ p * 16) * (A ^ p * A ^ 2 /
          (((p : ℝ) ^ p) ^ 2 * A ^ p / ((4 : ℝ) ^ p * (Lγ ^ p) ^ 2))) := by
      rw [h4p2, hAp2, hden]
    have hrhs_simp : ((2 : ℝ) ^ (p + 2) * Lγ ^ p *
          ((2 : ℝ) ^ (p + 2) / (4 * (p : ℝ) ^ p)) * A) ^ 2 =
        ((4 : ℝ) ^ p * 16) * (Lγ ^ p) ^ 2 * ((4 : ℝ) ^ p * 16 / (16 * ((p : ℝ) ^ p) ^ 2)) *
          A ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, h2sq]
      ring
    rw [hlhs_simp, hrhs_simp]
    field_simp
  rw [hterm1, hterm2]
  ring

private lemma optimalSuboptimalityError_le_of_sampleComplexityThreshold_le
    {n d p : ℕ} (hn : 0 < n) [NeZero p] {D δ Lx Lγ fLower ε : ℝ}
    (hLx : 0 < Lx) (hLγ : 0 < Lγ) (hε₀ : 0 < ε) (hε_le : ε ≤ 8 * D * Lx)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hfLower : 0 < fLower)
    (hsc : sampleComplexityThreshold d p D δ Lx Lγ fLower ε ≤ (n : ℝ)) :
    optimalSuboptimalityError n d p D (ε / (8 * Lx)) δ Lx Lγ fLower ≤ ε := by
  rw [optimalSuboptimalityError_def]
  rw [sampleComplexityThreshold_def] at hsc
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < unitBallVolumeConst p := unitBallVolumeConst_pos p
  have hratio : D / (ε / (8 * Lx)) = 8 * D * Lx / ε := by field_simp
  have h4tau : 4 * Lx * (ε / (8 * Lx)) = ε / 2 := by field_simp; ring
  rw [hratio, h4tau]
  have h1_le : 1 ≤ 8 * D * Lx / ε := (one_le_div hε₀).mpr hε_le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hDt : (1 : ℝ) ≤ (8 * D * Lx / ε) ^ d := one_le_pow₀ h1_le
  have hcov_ge : 1 ≤ (3 : ℝ) ^ d * (8 * D * Lx / ε) ^ d :=
    one_mul (1 : ℝ) ▸ mul_le_mul h3d hDt zero_le_one (by positivity)
  let K : ℝ := Real.log (2 * (3 : ℝ) ^ d * (8 * D * Lx / ε) ^ d / δ)
  have hK_pos : 0 < K := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ₀, one_mul]
    linarith
  have hhalf :
      2 * Lγ ^ ((p : ℝ) / ((p : ℝ) + 2)) *
          (((p : ℝ) + 2) / (4 * (p : ℝ) ^ p) ^ (1 / ((p : ℝ) + 2))) *
          ((2 * K) / ((n : ℝ) * unitBallVolumeConst p * fLower)) ^ (1 / ((p : ℝ) + 2)) ≤
        ε / 2 := by
    have hr_ne : p + 2 ≠ 0 := by omega
    have hr_cast : ((p + 2 : ℕ) : ℝ) = (p : ℝ) + 2 := by push_cast; rfl
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) hr_ne).mp ?_
    rw [mul_pow, mul_pow, mul_pow, div_pow, ← hr_cast,
      rpow_div_nat_pow hLγ.le (p : ℝ) hr_ne,
      rpow_div_nat_pow (by positivity) 1 hr_ne,
      rpow_div_nat_pow (by positivity) 1 hr_ne,
      Real.rpow_natCast, Real.rpow_one, Real.rpow_one, div_pow]
    have hden_pos : 0 < (p : ℝ) ^ p * ε ^ (p + 2) * unitBallVolumeConst p * fLower := by
      positivity
    rw [div_le_iff₀ hden_pos] at hsc
    have hlhs_eq :
        (2 : ℝ) ^ (p + 2) * Lγ ^ p * (((p : ℝ) + 2) ^ (p + 2) / (4 * (p : ℝ) ^ p)) *
            (2 * K / ((n : ℝ) * unitBallVolumeConst p * fLower)) =
          (2 ^ (2 * p + 3) * Lγ ^ p * ((p : ℝ) + 2) ^ (p + 2) * K) /
            ((2 : ℝ) ^ (p + 2) * ((p : ℝ) ^ p * (n : ℝ) * unitBallVolumeConst p * fLower)) := by
      have h2p : (2 : ℝ) ^ (2 * p + 3) = (2 : ℝ) ^ (p + 2) * 2 * (2 : ℝ) ^ (p + 2) / 4 := by
        have hp_eq : (2 : ℝ) ^ (2 * p + 3) * 4 = (2 : ℝ) ^ (p + 2) * 2 * (2 : ℝ) ^ (p + 2) := by
          calc (2 : ℝ) ^ (2 * p + 3) * 4
              = (2 : ℝ) ^ (2 * p + 3) * 2 ^ 2 := by norm_num
            _ = (2 : ℝ) ^ (2 * p + 5) := by rw [← pow_add]
            _ = (2 : ℝ) ^ (p + 2 + 1 + (p + 2)) := by ring_nf
            _ = (2 : ℝ) ^ (p + 2) * 2 * (2 : ℝ) ^ (p + 2) := by
                rw [pow_add, pow_add, pow_one]
        linarith
      rw [h2p]
      field_simp
    rw [hr_cast, hlhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsc' : 2 ^ (2 * p + 3) * Lγ ^ p * ((p : ℝ) + 2) ^ (p + 2) * K ≤
        ε ^ (p + 2) * ((p : ℝ) ^ p * (n : ℝ) * unitBallVolumeConst p * fLower) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsc' (by positivity : 0 ≤ (2 : ℝ) ^ (p + 2))
    linarith
  linarith

end Helpers

section SuboptimalityTheorems

/-- **Uniform finite-sample generalization bound** over a nonempty bounded feasible set
$\mathcal{X} \subset \mathbb{R}^d$, proved via a $\tau$-net covering of size at most
$3^d (D/\tau)^d$ and a union bound of `generalization_bound_fixed`. -/
theorem generalization_bound_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} (hn : 0 < n) [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {h : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    (hf_ball : ∀ᵐ θ ∂volume.restrict (Metric.closedBall γ h), f θ ≠ 0)
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hℓ_meas : ∀ x, Measurable (ℓ x)) (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lx Lγ : ℝ} (hLx : 0 ≤ Lx) (hLγ : 0 ≤ Lγ)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (hm_lip : ∀ x γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    {τ δ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ Metric.diam 𝒳)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω | ∀ x ∈ 𝒳,
      |conditionalLoss κ ℓ x γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤
        Lγ * h + Real.sqrt ((2 * Real.log (2 * (3 : ℝ) ^ d * (Metric.diam 𝒳 / τ) ^ d / δ)) /
          ((n : ℝ) * unitBallVolumeConst p * fLower * h ^ p)) + 2 * Lx * τ} := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ :=
    exists_finset_isCover_diam h𝒳_ne h𝒳_bdd hτ_pos hτ_le
  let D : ℝ := Metric.diam 𝒳
  let denom : ℝ := (n : ℝ) * unitBallVolumeConst p * fLower * h ^ p
  let ε_net : ℝ := Real.sqrt ((2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)) / denom)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc_pos : 0 < unitBallVolumeConst p := unitBallVolumeConst_pos p
  have hdenom_pos : 0 < denom := by positivity
  have hratio : 1 ≤ D / τ := (one_le_div hτ_pos).mpr hτ_le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hDt : (1 : ℝ) ≤ (D / τ) ^ d := one_le_pow₀ hratio
  have hcov_ge : 1 ≤ (3 : ℝ) ^ d * (D / τ) ^ d :=
    one_mul (1 : ℝ) ▸ mul_le_mul h3d hDt zero_le_one (by positivity)
  have hlog_arg : 1 < 2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ := by
    rw [lt_div_iff₀ hδ₀, one_mul]; linarith
  have hlog_pos : 0 < Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ) := Real.log_pos hlog_arg
  have hε_nn : 0 ≤ ε_net := Real.sqrt_nonneg _
  let G_net : Set Ω := {ω | ∀ x' ∈ N,
    |conditionalLoss κ ℓ x' γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x'| ≤
      Lγ * h + ε_net}
  have hG_sub : G_net ⊆ {ω | ∀ x ∈ 𝒳,
      |conditionalLoss κ ℓ x γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤
        Lγ * h + ε_net + 2 * Lx * τ} := by
    intro ω hω x hx
    simp only [G_net, Set.mem_ofPred_eq] at hω ⊢
    have hx_cov : x ∈ ⋃ y ∈ (N : Set (EuclideanSpace ℝ (Fin d))),
        Metric.closedBall y (τ.toNNReal : ℝ) :=
      Metric.isCover_iff_subset_iUnion_closedBall.mp hN_cov hx
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall, exists_prop] at hx_cov
    obtain ⟨x', hx'N, hx'_dist⟩ := hx_cov
    have hdist : dist x x' ≤ τ := by
      simpa [Real.coe_toNNReal _ hτ_pos.le] using hx'_dist
    have htri1 : |conditionalLoss κ ℓ x γ - conditionalLoss κ ℓ x' γ| ≤ Lx * τ :=
      (conditionalLoss_abs_sub_le hℓ_meas hℓ_range hℓ_lip x x' γ).trans
        (mul_le_mul_of_nonneg_left hdist hLx)
    have htri2 : |conditionalLoss κ ℓ x' γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x'| ≤
        Lγ * h + ε_net := hω x' hx'N
    have htri3 : |nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x' -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤ Lx * τ := by
      have hd' : dist x' x ≤ τ := dist_comm x x' ▸ hdist
      exact (nwExpectedLoss_abs_sub_le hh _ _ hLx hℓ_lip γ x' x).trans
        (mul_le_mul_of_nonneg_left hd' hLx)
    have habs : |conditionalLoss κ ℓ x γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤
        |conditionalLoss κ ℓ x γ - conditionalLoss κ ℓ x' γ| +
          |conditionalLoss κ ℓ x' γ -
            nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x'| +
          |nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x' -
            nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| := by
      have h1 := abs_sub_le (conditionalLoss κ ℓ x γ) (conditionalLoss κ ℓ x' γ)
        (nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x)
      have h2 := abs_sub_le (conditionalLoss κ ℓ x' γ)
        (nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x')
        (nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x)
      linarith
    linarith
  have hG_prob : 1 - δ ≤ P.real G_net := by
    by_cases hε₁ : ε_net ≤ 1
    · let B : EuclideanSpace ℝ (Fin d) → Set Ω := fun x' ↦
        {ω | Lγ * h + ε_net < |conditionalLoss κ ℓ x' γ -
          nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x'|}
      have hB_meas : ∀ x', MeasurableSet (B x') := fun x' ↦
        measurableSet_lt measurable_const
          (continuous_abs.measurable.comp (measurable_const.sub
            (measurable_nwExpectedLoss_eval h hγ_meas hξ_meas γ x' (hℓ_meas x'))))
      have hG_compl : G_netᶜ = ⋃ x' ∈ N, B x' := by
        ext ω
        simp only [Set.mem_compl_iff, G_net, Set.mem_ofPred_eq, not_forall, not_le,
          Set.mem_iUnion, exists_prop, B]
      have hG_meas : MeasurableSet G_net := by
        rw [← MeasurableSet.compl_iff, hG_compl]
        exact Finset.measurableSet_biUnion N fun x' _ ↦ hB_meas x'
      have hε_sq : ε_net ^ 2 = (2 * Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ)) / denom :=
        Real.sq_sqrt (div_nonneg (by positivity) hdenom_pos.le)
      have hexp_val : 2 * Real.exp (-(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p *
            ε_net ^ 2 / 2) =
          δ / ((3 : ℝ) ^ d * (D / τ) ^ d) := by
        have harg_eq : -(n : ℝ) * unitBallVolumeConst p * fLower * h ^ p * ε_net ^ 2 / 2 =
            -Real.log (2 * (3 : ℝ) ^ d * (D / τ) ^ d / δ) := by
          rw [hε_sq]
          dsimp only [denom]
          field_simp
        rw [harg_eq, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        ring
      have hunion : P.real G_netᶜ ≤ ∑ x' ∈ N, P.real (B x') := by
        rw [hG_compl]
        exact measureReal_biUnion_finset_le N B
      have hsum_le : ∑ x' ∈ N, P.real (B x') ≤ δ := by
        calc ∑ x' ∈ N, P.real (B x')
            ≤ ∑ _ ∈ N, (δ / ((3 : ℝ) ^ d * (D / τ) ^ d)) := by
              refine Finset.sum_le_sum fun x' _ ↦ ?_
              have htail := generalization_bound_fixed hκ hγ_meas hξ_meas hindep hlaw hh
                hf_dens hfLower_pos hf_lower hf_ball x' (hℓ_meas x') (hℓ_range x') hLγ
                (hm_lip x') hε_nn hε₁
              exact htail.trans_eq hexp_val
          _ = (N.card : ℝ) * (δ / ((3 : ℝ) ^ d * (D / τ) ^ d)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((3 : ℝ) ^ d * (D / τ) ^ d) * (δ / ((3 : ℝ) ^ d * (D / τ) ^ d)) :=
              mul_le_mul_of_nonneg_right hN_card (by positivity)
          _ = δ := by field_simp
      have hcompl_le : P.real G_netᶜ ≤ δ := hunion.trans hsum_le
      rw [measureReal_compl hG_meas, probReal_univ] at hcompl_le
      linarith
    · have hε_gt : 1 < ε_net := lt_of_not_ge hε₁
      have hG_univ : G_net = Set.univ := by
        ext ω
        simp only [G_net, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro x' _
        have h1 := conditionalLoss_mem_Icc (κ := κ) (hℓ_meas x') (hℓ_range x') γ
        have h2 := nwExpectedLoss_mem_Icc hh (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) γ
          (hℓ_range x')
        have habs_le : |conditionalLoss κ ℓ x' γ -
            nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x'| ≤ 1 :=
          abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        linarith [mul_nonneg hLγ hh.le]
      rw [hG_univ, probReal_univ]
      linarith
  exact hG_prob.trans (measureReal_mono hG_sub (measure_ne_top P _))

/-- High-probability suboptimality bound (infimum form): under optimal bandwidth scaling
$h(n) = \mathrm{optimalBandwidth}(n, d, p, D, \tau, \delta, L_\gamma, \underline{f})$, $n \ge 1$,
$p \ge 1$, $L_\gamma > 0$, $L_x \ge 0$, $0 < \tau \le D$, $0 < \delta < 1$, and
$\overline{B}(\bm\gamma, h(n)) \subseteq \{f \ne 0\}$ a.e., any empirical minimizer $\hat{\bm x}$
of `nwExpectedLoss` over $\mathcal{X}$ achieves suboptimality gap at most
`optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower` relative to
$\inf_{\bm x \in \mathcal{X}} \mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ with
probability at least $1 - \delta$. -/
theorem suboptimality_bound_sInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} (hn : 0 < n) [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hℓ_meas : ∀ x, Measurable (ℓ x)) (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lx Lγ : ℝ} (hLx : 0 ≤ Lx) (hLγ : 0 < Lγ)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (hm_lip : ∀ x γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    {τ δ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ Metric.diam 𝒳)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall γ (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)), f θ ≠ 0)
    {xHat : Ω → EuclideanSpace ℝ (Fin d)} (hxHat_mem : ∀ ω, xHat ω ∈ 𝒳)
    (hxHat_min : ∀ ω x, x ∈ 𝒳 →
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ (xHat ω) ≤
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x) :
    1 - δ ≤ P.real {ω |
      conditionalLoss κ ℓ (xHat ω) γ -
          sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤
        optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
  let h := optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower
  have hh : 0 < h :=
    optimalBandwidth_pos hn (NeZero.pos p) hτ_pos hτ_le hδ₀ hδ₁ hLγ hfLower_pos
  have hunif := generalization_bound_uniform hn hκ hγ_meas hξ_meas hindep hlaw hh hf_dens
    hfLower_pos hf_lower hf_ball h𝒳_ne h𝒳_bdd hℓ_meas hℓ_range hLx hLγ.le hℓ_lip hm_lip
    hτ_pos hτ_le hδ₀ hδ₁
  have halg := two_mul_bias_add_mad_eq_optimalSuboptimalityError (d := d) (p := p) hn hτ_pos hτ_le
    hδ₀ hδ₁ hLγ hfLower_pos (D := Metric.diam 𝒳) (Lx := Lx)
  let G_unif : Set Ω := {ω | ∀ x ∈ 𝒳,
    |conditionalLoss κ ℓ x γ -
        nwExpectedLoss h (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x| ≤
      Lγ * h + Real.sqrt ((2 * Real.log (2 * (3 : ℝ) ^ d * (Metric.diam 𝒳 / τ) ^ d / δ)) /
        ((n : ℝ) * unitBallVolumeConst p * fLower * h ^ p)) + 2 * Lx * τ}
  have hsub : G_unif ⊆ {ω |
      conditionalLoss κ ℓ (xHat ω) γ -
          sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤
        optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
    intro ω hω
    simp only [G_unif, Set.mem_ofPred_eq] at hω ⊢
    have hbd_ne : ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳).Nonempty := h𝒳_ne.image _
    have hinf_le : conditionalLoss κ ℓ (xHat ω) γ -
        optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower ≤
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) := by
      refine le_csInf hbd_ne ?_
      rintro y ⟨x, hx, rfl⟩
      have h1 := (abs_le.mp (hω (xHat ω) (hxHat_mem ω))).2
      have h2 := (abs_le.mp (hω x hx)).1
      have h3 := hxHat_min ω x hx
      linarith [halg]
    linarith
  exact hunif.trans (measureReal_mono hsub (measure_ne_top P _))

/-- High-probability suboptimality bound for Nadaraya--Watson empirical minimizers: under optimal
bandwidth scaling $h(n)$ and $\overline{B}(\bm\gamma, h(n)) \subseteq \{f \ne 0\}$ a.e., the
suboptimality gap of an empirical minimizer $\hat{\bm x}$ of `nwExpectedLoss` relative to any
feasible decision $\bm x^\star \in \mathcal{X}$ (in particular, any true minimizer of
`conditionalLoss`) is at most `optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower`
with probability at least $1 - \delta$. -/
theorem suboptimality_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} (hn : 0 < n) [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hℓ_meas : ∀ x, Measurable (ℓ x)) (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lx Lγ : ℝ} (hLx : 0 ≤ Lx) (hLγ : 0 < Lγ)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (hm_lip : ∀ x γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    {τ δ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ Metric.diam 𝒳)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall γ (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)), f θ ≠ 0)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ 𝒳)
    {xHat : Ω → EuclideanSpace ℝ (Fin d)} (hxHat_mem : ∀ ω, xHat ω ∈ 𝒳)
    (hxHat_min : ∀ ω x, x ∈ 𝒳 →
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ (xHat ω) ≤
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) τ δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x) :
    1 - δ ≤ P.real {ω |
      conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤
        optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
  have hinf := suboptimality_bound_sInf hn hκ hγ_meas hξ_meas hindep hlaw hf_dens
    hfLower_pos hf_lower h𝒳_ne h𝒳_bdd hℓ_meas hℓ_range hLx hLγ hℓ_lip hm_lip
    hτ_pos hτ_le hδ₀ hδ₁ hf_ball hxHat_mem hxHat_min
  have hsub : {ω | conditionalLoss κ ℓ (xHat ω) γ -
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤
      optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower} ⊆
      {ω | conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤
        optimalSuboptimalityError n d p (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hbdd_below : BddBelow ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, _, rfl⟩
      exact conditionalLoss_nonneg (hℓ_range x) γ
    have hcs := csInf_le hbdd_below (Set.mem_image_of_mem _ hxStar)
    linarith
  exact hinf.trans (measureReal_mono hsub (measure_ne_top P _))

/-- Finite-sample complexity guarantee (infimum form): when $p \ge 1$, $L_x > 0$, $L_\gamma > 0$,
$0 < \delta < 1$, $0 < \epsilon \le 8 D L_x$,
$n \ge \mathrm{sampleComplexityThreshold}(d, p, D, \delta, L_x, L_\gamma, \underline{f}, \epsilon)$,
and $\overline{B}(\bm\gamma, h(n)) \subseteq \{f \ne 0\}$ a.e., minimizing `nwExpectedLoss` at
bandwidth $h(n)$ with $\tau = \epsilon / (8 L_x)$ yields an $\epsilon$-optimal decision relative
to $\inf_{\bm x \in \mathcal{X}} \mathbb{E}_{\bm\gamma}[\ell(\bm x, \tilde{\bm\xi})]$ with
probability at least $1 - \delta$. -/
theorem sample_complexity_suboptimality_bound_sInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hℓ_meas : ∀ x, Measurable (ℓ x)) (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lx Lγ ε δ : ℝ} (hLx : 0 < Lx) (hLγ : 0 < Lγ)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (hm_lip : ∀ x γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    (hε₀ : 0 < ε) (hε_le : ε ≤ 8 * Metric.diam 𝒳 * Lx)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hsc : sampleComplexityThreshold d p (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ))
    (hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall γ (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)),
      f θ ≠ 0)
    {xHat : Ω → EuclideanSpace ℝ (Fin d)} (hxHat_mem : ∀ ω, xHat ω ∈ 𝒳)
    (hxHat_min : ∀ ω x, x ∈ 𝒳 →
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ (xHat ω) ≤
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x) :
    1 - δ ≤ P.real {ω |
      conditionalLoss κ ℓ (xHat ω) γ -
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤ ε} := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hc_pos : 0 < unitBallVolumeConst p := unitBallVolumeConst_pos p
  have hratio : 1 ≤ 8 * Metric.diam 𝒳 * Lx / ε := (one_le_div hε₀).mpr hε_le
  have h3d : (1 : ℝ) ≤ (3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hDt : (1 : ℝ) ≤ (8 * Metric.diam 𝒳 * Lx / ε) ^ d := one_le_pow₀ hratio
  have hcov_ge : 1 ≤ (3 : ℝ) ^ d * (8 * Metric.diam 𝒳 * Lx / ε) ^ d :=
    one_mul (1 : ℝ) ▸ mul_le_mul h3d hDt zero_le_one (by positivity)
  have hlog_pos : 0 < Real.log (2 * (3 : ℝ) ^ d * (8 * Metric.diam 𝒳 * Lx / ε) ^ d / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ₀, one_mul]
    linarith
  have hsc_pos : 0 < sampleComplexityThreshold d p (Metric.diam 𝒳) δ Lx Lγ fLower ε := by
    rw [sampleComplexityThreshold_def]
    positivity
  have hn : 0 < n := Nat.cast_pos.mp (hsc_pos.trans_le hsc)
  have hτ_pos : 0 < ε / (8 * Lx) := by positivity
  have hτ_le : ε / (8 * Lx) ≤ Metric.diam 𝒳 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hthm := suboptimality_bound_sInf hn hκ hγ_meas hξ_meas hindep hlaw hf_dens
    hfLower_pos hf_lower h𝒳_ne h𝒳_bdd hℓ_meas hℓ_range hLx.le hLγ hℓ_lip hm_lip
    hτ_pos hτ_le hδ₀ hδ₁ hf_ball hxHat_mem hxHat_min
  have herr_le := optimalSuboptimalityError_le_of_sampleComplexityThreshold_le hn hLx hLγ hε₀
    hε_le hδ₀ hδ₁ hfLower_pos hsc
  have hsub : {ω | conditionalLoss κ ℓ (xHat ω) γ -
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤
      optimalSuboptimalityError n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lx Lγ fLower} ⊆
      {ω | conditionalLoss κ ℓ (xHat ω) γ -
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤ ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  exact hthm.trans (measureReal_mono hsub (measure_ne_top P _))

/-- Finite-sample complexity guarantee for Nadaraya--Watson empirical minimizers: when $p \ge 1$,
$L_x > 0$, $L_\gamma > 0$, $0 < \delta < 1$, $0 < \epsilon \le 8 D L_x$,
$n \ge 2^{2p+3} L_\gamma^p (p+2)^{p+2} \log(2 \cdot 3^d (8DL_x/\epsilon)^d / \delta) /
(p^p \epsilon^{p+2} c \underline{f})$, and $\overline{B}(\bm\gamma, h(n)) \subseteq \{f \ne 0\}$
a.e., an empirical minimizer $\hat{\bm x}$ of `nwExpectedLoss` with bandwidth $h(n)$ at
$\tau = \epsilon / (8 L_x)$ has suboptimality gap at most $\epsilon$ relative to any
$\bm x^\star \in \mathcal{X}$ with probability at least $1 - \delta$. -/
theorem sample_complexity_suboptimality_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n d p q : ℕ} [NeZero p]
    {μ₀ : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))} [IsProbabilityMeasure μ₀]
    {κ : Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin q))} [IsMarkovKernel κ]
    (hκ : μ₀.fst ⊗ₘ κ = μ₀)
    {γSamp : Fin n → Ω → EuclideanSpace ℝ (Fin p)}
    {ξSamp : Fin n → Ω → EuclideanSpace ℝ (Fin q)}
    (hγ_meas : ∀ i, Measurable (γSamp i)) (hξ_meas : ∀ i, Measurable (ξSamp i))
    (hindep : iIndepFun (fun i ω ↦ (γSamp i ω, ξSamp i ω)) P)
    (hlaw : ∀ i, HasLaw (fun ω ↦ (γSamp i ω, ξSamp i ω)) μ₀ P)
    {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)))
    {fLower : ℝ} (hfLower_pos : 0 < fLower) (hf_lower : ∀ θ, f θ ≠ 0 → fLower ≤ f θ)
    {γ : EuclideanSpace ℝ (Fin p)}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳_ne : 𝒳.Nonempty) (h𝒳_bdd : Bornology.IsBounded 𝒳)
    {ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q) → ℝ}
    (hℓ_meas : ∀ x, Measurable (ℓ x)) (hℓ_range : ∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1)
    {Lx Lγ ε δ : ℝ} (hLx : 0 < Lx) (hLγ : 0 < Lγ)
    (hℓ_lip : ∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂)
    (hm_lip : ∀ x γ₁ γ₂,
      |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂)
    (hε₀ : 0 < ε) (hε_le : ε ≤ 8 * Metric.diam 𝒳 * Lx)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hsc : sampleComplexityThreshold d p (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ))
    (hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall γ (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)),
      f θ ≠ 0)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : xStar ∈ 𝒳)
    {xHat : Ω → EuclideanSpace ℝ (Fin d)} (hxHat_mem : ∀ ω, xHat ω ∈ 𝒳)
    (hxHat_min : ∀ ω x, x ∈ 𝒳 →
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ (xHat ω) ≤
      nwExpectedLoss (optimalBandwidth n d p (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
        (fun i ↦ γSamp i ω) (fun i ↦ ξSamp i ω) ℓ γ x) :
    1 - δ ≤ P.real {ω |
      conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤ ε} := by
  have hinf := sample_complexity_suboptimality_bound_sInf hκ hγ_meas hξ_meas hindep hlaw
    hf_dens hfLower_pos hf_lower h𝒳_ne h𝒳_bdd hℓ_meas hℓ_range hLx hLγ hℓ_lip hm_lip
    hε₀ hε_le hδ₀ hδ₁ hsc hf_ball hxHat_mem hxHat_min
  have hsub : {ω | conditionalLoss κ ℓ (xHat ω) γ -
        sInf ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) ≤ ε} ⊆
      {ω | conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤ ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hbdd_below : BddBelow ((fun x ↦ conditionalLoss κ ℓ x γ) '' 𝒳) := by
      refine ⟨0, ?_⟩
      rintro y ⟨x, _, rfl⟩
      exact conditionalLoss_nonneg (hℓ_range x) γ
    have hcs := csInf_le hbdd_below (Set.mem_image_of_mem _ hxStar)
    linarith
  exact hinf.trans (measureReal_mono hsub (measure_ne_top P _))

end SuboptimalityTheorems

section NonVacuityWitness

private noncomputable def euclidOneEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun θ := θ 0
  left_inv _ := rfl
  right_inv θ := by
    ext i
    fin_cases i
    rfl
  measurable_toFun :=
    (PiLp.volume_preserving_toLp (Fin 1)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  measurable_invFun := (PiLp.continuous_apply 2 _ 0).measurable

private lemma euclidOneEquiv_apply (t : ℝ) :
    euclidOneEquiv t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := rfl

private lemma euclidOneEquiv_symm_apply (θ : EuclideanSpace ℝ (Fin 1)) :
    euclidOneEquiv.symm θ = θ 0 := rfl

private lemma measurePreserving_euclidOneEquiv :
    MeasurePreserving euclidOneEquiv (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin 1))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm _
  have h2 : MeasurePreserving (WithLp.equiv 2 (Fin 1 → ℝ)).symm
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    PiLp.volume_preserving_toLp (Fin 1)
  exact h2.comp h1

private noncomputable def witnessCovDensity (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  TauCeti.Probability.uniformPDFReal (-2) 2 (θ 0)

private noncomputable def witnessCovMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  (TauCeti.Probability.uniformMeasure (-2) 2).map euclidOneEquiv

private lemma witnessCovMeasure_eq_withDensity :
    witnessCovMeasure = volume.withDensity (fun θ ↦ ENNReal.ofReal (witnessCovDensity θ)) := by
  rw [witnessCovMeasure, TauCeti.Probability.uniformMeasure_eq_withDensity]
  have hpdf : (fun x : ℝ ↦ pdf.uniformPDF (Set.Ioc (-2) 2) x volume) =
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-2) 2 x) := by
    ext x
    exact TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal x
  rw [hpdf]
  have hmeas : Measurable fun θ : EuclideanSpace ℝ (Fin 1) ↦
      ENNReal.ofReal (witnessCovDensity θ) :=
    (TauCeti.Probability.measurable_uniformPDFReal.comp
      (PiLp.continuous_apply 2 _ 0).measurable).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply euclidOneEquiv.measurable hs,
    withDensity_apply _ (euclidOneEquiv.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (euclidOneEquiv.measurable hs), ← lintegral_indicator hs]
  have hind : (euclidOneEquiv ⁻¹' s).indicator
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.uniformPDFReal (-2) 2 x)) =
      fun x ↦ s.indicator (fun θ ↦ ENNReal.ofReal (witnessCovDensity θ)) (euclidOneEquiv x) := by
    ext x
    by_cases hx : euclidOneEquiv x ∈ s
    · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hx), Set.indicator_of_mem hx]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ euclidOneEquiv ⁻¹' s from hx),
        Set.indicator_of_notMem hx]
  rw [hind, ← lintegral_map (hmeas.indicator hs) euclidOneEquiv.measurable,
    measurePreserving_euclidOneEquiv.map_eq]

private lemma isProbabilityMeasure_witnessCovMeasure :
    IsProbabilityMeasure witnessCovMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-2) 2) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  dsimp only [witnessCovMeasure]
  exact inferInstance

private noncomputable def witnessCondLoc (γ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (min (1 / 2) (γ 0 / 4 + 1 / 4))

private lemma witnessCondLoc_lip (γ₁ γ₂ : EuclideanSpace ℝ (Fin 1)) :
    |witnessCondLoc γ₁ - witnessCondLoc γ₂| ≤ 1 * dist γ₁ γ₂ := by
  dsimp only [witnessCondLoc]
  have hcoord : |γ₁ 0 - γ₂ 0| ≤ dist γ₁ γ₂ := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ₁ - γ₂) 0
  have hlin : |(γ₁ 0 / 4 + 1 / 4) - (γ₂ 0 / 4 + 1 / 4)| ≤ dist γ₁ γ₂ := by
    rw [show (γ₁ 0 / 4 + 1 / 4) - (γ₂ 0 / 4 + 1 / 4) = (γ₁ 0 - γ₂ 0) / 4 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_nonneg (γ₁ 0 - γ₂ 0)]
  have hmin : |min (1 / 2) (γ₁ 0 / 4 + 1 / 4) - min (1 / 2) (γ₂ 0 / 4 + 1 / 4)| ≤
      |(γ₁ 0 / 4 + 1 / 4) - (γ₂ 0 / 4 + 1 / 4)| := by
    have h := abs_min_sub_min_le_max (1 / 2 : ℝ) (γ₁ 0 / 4 + 1 / 4) (1 / 2) (γ₂ 0 / 4 + 1 / 4)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
    exact h
  have hmax : |max 0 (min (1 / 2) (γ₁ 0 / 4 + 1 / 4)) -
        max 0 (min (1 / 2) (γ₂ 0 / 4 + 1 / 4))| ≤
      |min (1 / 2) (γ₁ 0 / 4 + 1 / 4) - min (1 / 2) (γ₂ 0 / 4 + 1 / 4)| := by
    rw [max_comm 0 (min _ _), max_comm 0 (min _ _)]
    exact abs_max_sub_max_le_abs _ _ _
  linarith

private noncomputable def witnessKernel :
    Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)) where
  toFun γ := (TauCeti.Probability.uniformMeasure (witnessCondLoc γ) (witnessCondLoc γ + 1 / 2)).map
    euclidOneEquiv
  measurable' := by
    have hloc : Measurable witnessCondLoc := by
      refine measurable_const.max (measurable_const.min ?_)
      exact ((PiLp.continuous_apply 2 _ 0).measurable.div_const 4).add_const _
    have hu : Measurable fun γ ↦ TauCeti.Probability.uniformMeasure
        (witnessCondLoc γ) (witnessCondLoc γ + 1 / 2) :=
      TauCeti.Probability.measurable_uniformMeasure.comp (hloc.prodMk (hloc.add_const _))
    exact (Measure.measurable_map _ euclidOneEquiv.measurable).comp hu

private instance isMarkovKernel_witnessKernel : IsMarkovKernel witnessKernel := by
  refine ⟨fun γ ↦ ?_⟩
  change IsProbabilityMeasure ((TauCeti.Probability.uniformMeasure
    (witnessCondLoc γ) (witnessCondLoc γ + 1 / 2)).map euclidOneEquiv)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure
      (witnessCondLoc γ) (witnessCondLoc γ + 1 / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)
  exact inferInstance

private noncomputable def witnessLoss (x ξ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (min 1 |x 0 - ξ 0|)

private lemma measurable_witnessLoss (x : EuclideanSpace ℝ (Fin 1)) : Measurable (witnessLoss x) :=
  measurable_const.max (measurable_const.min
    (continuous_abs.measurable.comp
      (measurable_const.sub (PiLp.continuous_apply 2 _ 0).measurable)))

private lemma witnessLoss_mem_Icc (x ξ : EuclideanSpace ℝ (Fin 1)) :
    witnessLoss x ξ ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [witnessLoss]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma witnessLoss_lip_x (x₁ x₂ ξ : EuclideanSpace ℝ (Fin 1)) :
    |witnessLoss x₁ ξ - witnessLoss x₂ ξ| ≤ 1 * dist x₁ x₂ := by
  dsimp only [witnessLoss]
  have hcoord : |x₁ 0 - x₂ 0| ≤ dist x₁ x₂ := by
    rw [dist_eq_norm]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
  have habs : abs (|x₁ 0 - ξ 0| - |x₂ 0 - ξ 0|) ≤ |x₁ 0 - x₂ 0| := by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x₁ 0 - ξ 0) (x₂ 0 - ξ 0)
  have hmin : abs (min 1 |x₁ 0 - ξ 0| - min 1 |x₂ 0 - ξ 0|) ≤
      abs (|x₁ 0 - ξ 0| - |x₂ 0 - ξ 0|) := by
    have h := abs_min_sub_min_le_max (1 : ℝ) |x₁ 0 - ξ 0| 1 |x₂ 0 - ξ 0|
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
    exact h
  have hmax : |max 0 (min 1 |x₁ 0 - ξ 0|) - max 0 (min 1 |x₂ 0 - ξ 0|)| ≤
      abs (min 1 |x₁ 0 - ξ 0| - min 1 |x₂ 0 - ξ 0|) := by
    rw [max_comm 0 (min _ _), max_comm 0 (min _ _)]
    exact abs_max_sub_max_le_abs _ _ _
  linarith

private lemma witnessLoss_lip_ξ (x ξ₁ ξ₂ : EuclideanSpace ℝ (Fin 1)) :
    |witnessLoss x ξ₁ - witnessLoss x ξ₂| ≤ |ξ₁ 0 - ξ₂ 0| := by
  dsimp only [witnessLoss]
  have habs : abs (|x 0 - ξ₁ 0| - |x 0 - ξ₂ 0|) ≤ |ξ₁ 0 - ξ₂ 0| := by
    have h := abs_abs_sub_abs_le_abs_sub (x 0 - ξ₁ 0) (x 0 - ξ₂ 0)
    rw [sub_sub_sub_cancel_left] at h
    exact h.trans_eq (abs_sub_comm (ξ₂ 0) (ξ₁ 0))
  have hmin : abs (min 1 |x 0 - ξ₁ 0| - min 1 |x 0 - ξ₂ 0|) ≤
      abs (|x 0 - ξ₁ 0| - |x 0 - ξ₂ 0|) := by
    have h := abs_min_sub_min_le_max (1 : ℝ) |x 0 - ξ₁ 0| 1 |x 0 - ξ₂ 0|
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h
    exact h
  have hmax : |max 0 (min 1 |x 0 - ξ₁ 0|) - max 0 (min 1 |x 0 - ξ₂ 0|)| ≤
      abs (min 1 |x 0 - ξ₁ 0| - min 1 |x 0 - ξ₂ 0|) := by
    rw [max_comm 0 (min _ _), max_comm 0 (min _ _)]
    exact abs_max_sub_max_le_abs _ _ _
  linarith

private lemma conditionalLoss_witness_lip (x γ₁ γ₂ : EuclideanSpace ℝ (Fin 1)) :
    |conditionalLoss witnessKernel witnessLoss x γ₁ -
        conditionalLoss witnessKernel witnessLoss x γ₂| ≤ 1 * dist γ₁ γ₂ := by
  rw [conditionalLoss_apply, conditionalLoss_apply]
  let g : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun γ t ↦
    euclidOneEquiv (witnessCondLoc γ + (1 / 2) * t)
  have hg_meas : ∀ γ, Measurable (g γ) := fun γ ↦
    euclidOneEquiv.measurable.comp (measurable_const.add (measurable_const.mul measurable_id))
  have hlaw : ∀ γ, witnessKernel γ = (TauCeti.Probability.uniformMeasure 0 1).map (g γ) := by
    intro γ
    change (TauCeti.Probability.uniformMeasure (witnessCondLoc γ)
        (witnessCondLoc γ + 1 / 2)).map euclidOneEquiv = _
    rw [← TauCeti.Probability.map_uniformMeasure_affine
      (a := witnessCondLoc γ) (b := witnessCondLoc γ + 1 / 2) (by linarith),
      Measure.map_map euclidOneEquiv.measurable (by fun_prop)]
    congr 1
    ext t
    simp [g, add_sub_cancel_left]
  have hint : ∀ γ, ∫ ξ, witnessLoss x ξ ∂(witnessKernel γ) =
      ∫ t, witnessLoss x (g γ t) ∂TauCeti.Probability.uniformMeasure 0 1 := fun γ ↦ by
    rw [hlaw γ, integral_map (hg_meas γ).aemeasurable
      (measurable_witnessLoss x).aestronglyMeasurable]
  rw [hint γ₁, hint γ₂]
  have hi1 : Integrable (fun t ↦ witnessLoss x (g γ₁ t))
      (TauCeti.Probability.uniformMeasure 0 1) :=
    Integrable.of_mem_Icc 0 1 ((measurable_witnessLoss x).comp (hg_meas γ₁)).aemeasurable
      (ae_of_all _ fun t ↦ witnessLoss_mem_Icc x (g γ₁ t))
  have hi2 : Integrable (fun t ↦ witnessLoss x (g γ₂ t))
      (TauCeti.Probability.uniformMeasure 0 1) :=
    Integrable.of_mem_Icc 0 1 ((measurable_witnessLoss x).comp (hg_meas γ₂)).aemeasurable
      (ae_of_all _ fun t ↦ witnessLoss_mem_Icc x (g γ₂ t))
  rw [← integral_sub hi1 hi2]
  have hnorm : ‖∫ t, (witnessLoss x (g γ₁ t) - witnessLoss x (g γ₂ t))
        ∂TauCeti.Probability.uniformMeasure 0 1‖ ≤
      ∫ t, ‖witnessLoss x (g γ₁ t) - witnessLoss x (g γ₂ t)‖
        ∂TauCeti.Probability.uniformMeasure 0 1 := norm_integral_le_integral_norm _
  have hmono : ∫ t, ‖witnessLoss x (g γ₁ t) - witnessLoss x (g γ₂ t)‖
        ∂TauCeti.Probability.uniformMeasure 0 1 ≤
      ∫ _, (1 * dist γ₁ γ₂ : ℝ) ∂TauCeti.Probability.uniformMeasure 0 1 := by
    refine integral_mono (hi1.sub hi2).norm (integrable_const _) fun t ↦ ?_
    rw [Real.norm_eq_abs]
    have h0 : (g γ₁ t) 0 = witnessCondLoc γ₁ + (1 / 2) * t := by
      dsimp only [g]
      rw [euclidOneEquiv_apply]
    have h0' : (g γ₂ t) 0 = witnessCondLoc γ₂ + (1 / 2) * t := by
      dsimp only [g]
      rw [euclidOneEquiv_apply]
    calc |witnessLoss x (g γ₁ t) - witnessLoss x (g γ₂ t)|
        ≤ |(g γ₁ t) 0 - (g γ₂ t) 0| := witnessLoss_lip_ξ x (g γ₁ t) (g γ₂ t)
      _ = |witnessCondLoc γ₁ - witnessCondLoc γ₂| := by rw [h0, h0']; ring_nf
      _ ≤ 1 * dist γ₁ γ₂ := witnessCondLoc_lip γ₁ γ₂
  have hconst : ∫ _, (1 * dist γ₁ γ₂ : ℝ) ∂TauCeti.Probability.uniformMeasure 0 1 =
      1 * dist γ₁ γ₂ := by simp
  simpa only [Real.norm_eq_abs] using hnorm.trans (hmono.trans_eq hconst)

private noncomputable def witnessFeasible : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc 0 1}

private lemma witnessFeasible_compact : IsCompact witnessFeasible := by
  have hclosed : IsClosed witnessFeasible :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have hbdd : Bornology.IsBounded witnessFeasible := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, fun x hx ↦ ?_⟩
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hnorm, abs_of_nonneg hx.1]
    exact hx.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma witnessFeasible_diam : Metric.diam witnessFeasible = 1 := by
  have hbdd := witnessFeasible_compact.isBounded
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_
    have hxy : dist x y = |x 0 - y 0| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rw [hxy, abs_le]
    exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  · have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ witnessFeasible := ⟨le_rfl, zero_le_one⟩
    have h1 : euclidOneEquiv 1 ∈ witnessFeasible := by
      simp [witnessFeasible, euclidOneEquiv_apply]
    have hd := Metric.dist_le_diam_of_mem hbdd h1 h0
    have hdist : dist (euclidOneEquiv 1) 0 = 1 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp [euclidOneEquiv_apply]
    linarith

private lemma unitBallVolumeConst_one : unitBallVolumeConst 1 = 2 := by
  rw [unitBallVolumeConst_def]
  have h1 : ((1 : ℕ) : ℝ) / 2 + 1 = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have h2 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
  rw [h2, ← Real.sqrt_eq_rpow]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hpi]

private lemma witnessCovDensity_lower (θ : EuclideanSpace ℝ (Fin 1))
    (hθ : witnessCovDensity θ ≠ 0) : (1 / 4 : ℝ) ≤ witnessCovDensity θ := by
  by_cases hmem : θ 0 ∈ Set.Ioc (-2 : ℝ) 2
  · simp only [witnessCovDensity, TauCeti.Probability.uniformPDFReal_of_mem hmem]
    norm_num
  · simp only [witnessCovDensity, TauCeti.Probability.uniformPDFReal_of_notMem hmem] at hθ
    exact absurd rfl hθ

private lemma witnessCovDensity_ball {h : ℝ} (hh : h < 2) :
    ∀ᵐ θ ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) h),
      witnessCovDensity θ ≠ 0 := by
  refine ae_restrict_of_forall_mem measurableSet_closedBall fun θ hθ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hθ
  have hcoord : |θ 0| ≤ h := by
    have h0 : ‖θ 0‖ ≤ ‖θ‖ := PiLp.norm_apply_le θ 0
    simpa [Real.norm_eq_abs] using h0.trans hθ
  have hmem : θ 0 ∈ Set.Ioc (-2 : ℝ) 2 := by
    rw [abs_le] at hcoord
    exact ⟨by linarith, by linarith⟩
  simp [witnessCovDensity, hmem]

private lemma witness_minimizers_at (n : ℕ) (hn : 0 < n) {τ : ℝ} (hτ_pos : 0 < τ)
    (hτ_le : τ ≤ 1) :
    let h := optimalBandwidth n 1 1 (Metric.diam witnessFeasible) τ (1 / 2) 1 (1 / 4)
    ∃ (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      xStar ∈ witnessFeasible ∧
      (∀ x ∈ witnessFeasible, conditionalLoss witnessKernel witnessLoss xStar 0 ≤
        conditionalLoss witnessKernel witnessLoss x 0) ∧
      (∀ ω, xHat ω ∈ witnessFeasible) ∧
      (∀ ω x, x ∈ witnessFeasible →
        nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) witnessLoss 0 (xHat ω) ≤
        nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) witnessLoss 0 x) := by
  intro h
  have h𝒳_ne : witnessFeasible.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have htrue_cont : Continuous fun x ↦ conditionalLoss witnessKernel witnessLoss x 0 :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
      rw [Real.dist_eq]
      exact (conditionalLoss_abs_sub_le measurable_witnessLoss witnessLoss_mem_Icc
        witnessLoss_lip_x y x 0).trans_lt (by simpa [one_mul] using hy)⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    witnessFeasible_compact.exists_isMinOn h𝒳_ne htrue_cont.continuousOn
  have hh_pos : 0 < h :=
    optimalBandwidth_pos hn (by norm_num) hτ_pos (by rw [witnessFeasible_diam]; exact hτ_le)
      (by norm_num) (by norm_num) one_pos (by norm_num)
  have hex_xHat : ∀ ω : Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ∃ x₀ ∈ witnessFeasible, ∀ x ∈ witnessFeasible,
        nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) witnessLoss 0 x₀ ≤
        nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) witnessLoss 0 x := by
    intro ω
    have hnw_cont : Continuous fun x ↦
        nwExpectedLoss h (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) witnessLoss 0 x :=
      Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
        rw [Real.dist_eq]
        exact (nwExpectedLoss_abs_sub_le hh_pos (fun i ↦ (ω i).1) (fun i ↦ (ω i).2)
          zero_le_one witnessLoss_lip_x 0 y x).trans_lt (by simpa [one_mul] using hy)⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      witnessFeasible_compact.exists_isMinOn h𝒳_ne hnw_cont.continuousOn
    exact ⟨x₀, hx₀_mem, fun x hx ↦ hx₀_min hx⟩
  classical
  let xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) := fun ω ↦ (hex_xHat ω).choose
  exact ⟨xStar, xHat, hxStar_mem, fun x hx ↦ hxStar_min hx,
    fun ω ↦ (hex_xHat ω).choose_spec.1, fun ω x hx ↦ (hex_xHat ω).choose_spec.2 x hx⟩

private lemma witness_suboptimality_at (n : ℕ) (hn : 0 < n)
    (hb : optimalBandwidth n 1 1 1 (1 / 2) (1 / 2) 1 (1 / 4) < 2) :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel κ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ τ δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      μ₀.fst ⊗ₘ κ = μ₀ ∧
      0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < τ ∧ τ ≤ Metric.diam 𝒳 ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂) ∧
      (∀ᵐ θ ∂volume.restrict
        (Metric.closedBall γ (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)),
        f θ ≠ 0) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss κ ℓ xStar γ ≤ conditionalLoss κ ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ₀).real {ω |
        conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤
          optimalSuboptimalityError n 1 1 (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
  have : IsProbabilityMeasure witnessCovMeasure := isProbabilityMeasure_witnessCovMeasure
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    witnessCovMeasure ⊗ₘ witnessKernel
  obtain ⟨xStar, xHat, hxStar_mem, hxStar_min, hxHat_mem, hxHat_min⟩ :=
    witness_minimizers_at n hn (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hκ : μ₀.fst ⊗ₘ witnessKernel = μ₀ := by rw [Measure.fst_compProd]
  have hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (witnessCovDensity θ)) := by
    rw [Measure.fst_compProd, witnessCovMeasure_eq_withDensity]
  have hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall 0 (optimalBandwidth n 1 1 (Metric.diam witnessFeasible) (1 / 2)
        (1 / 2) 1 (1 / 4))), witnessCovDensity θ ≠ 0 :=
    witnessCovDensity_ball (by rw [witnessFeasible_diam]; exact hb)
  have h𝒳_ne : witnessFeasible.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hbound := suboptimality_bound hn hκ
    (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).hasLaw)
    hf_dens (by norm_num : (0 : ℝ) < 1 / 4) witnessCovDensity_lower h𝒳_ne
    witnessFeasible_compact.isBounded measurable_witnessLoss witnessLoss_mem_Icc zero_le_one
    one_pos witnessLoss_lip_x conditionalLoss_witness_lip (by norm_num)
    (by rw [witnessFeasible_diam]; norm_num) (by norm_num) (by norm_num) hf_ball hxStar_mem
    hxHat_mem hxHat_min
  exact ⟨μ₀, inferInstance, witnessKernel, inferInstance, witnessCovDensity, 1 / 4, 0,
    witnessFeasible, witnessLoss, 1, 1, 1 / 2, 1 / 2, xStar, xHat, hκ, by norm_num, one_pos,
    one_pos, by norm_num, by rw [witnessFeasible_diam]; norm_num, by norm_num, by norm_num,
    h𝒳_ne, witnessFeasible_compact.isBounded, hf_dens, witnessCovDensity_lower,
    measurable_witnessLoss, witnessLoss_mem_Icc, witnessLoss_lip_x, conditionalLoss_witness_lip,
    hf_ball, hxStar_mem, hxStar_min, hxHat_mem, hxHat_min, hbound⟩

/-- Joint intended-domain non-vacuity witness for the optimal-bandwidth suboptimality bound:
for $n = 10$, $d = p = q = 1$, $\mathcal{X} = [0, 1]$, $\tau = \delta = 1/2$, continuous uniform
covariate law $\mathrm{Unif}(-2, 2)$ ($\underline{f} = 1/4$), and covariate-dependent stochastic
conditional response
$\tilde{\xi} \mid \tilde{\gamma} \sim \mathrm{Unif}(g(\tilde{\gamma}), g(\tilde{\gamma}) + 1/2)$,
every hypothesis of `suboptimality_bound` is simultaneously satisfied and yields the
suboptimality confidence bound. -/
theorem exists_nondegenerate_suboptimality_model :
    ∃ (n : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel κ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ τ δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ μ₀.fst ⊗ₘ κ = μ₀ ∧
      0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < τ ∧ τ ≤ Metric.diam 𝒳 ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂) ∧
      (∀ᵐ θ ∂volume.restrict
        (Metric.closedBall γ (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)),
        f θ ≠ 0) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss κ ℓ xStar γ ≤ conditionalLoss κ ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) τ δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ₀).real {ω |
        conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤
          optimalSuboptimalityError n 1 1 (Metric.diam 𝒳) τ δ Lx Lγ fLower} := by
  have h24 : (2 : ℝ) * 3 ^ 1 * (1 / (1 / 2)) ^ 1 / (1 / 2) = 24 := by norm_num
  have hlog : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 24 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hq := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (24 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
    exact hpow.trans_le (he4 ▸ pow_le_pow_left₀ (by norm_num) he1 4)
  have hb : optimalBandwidth 10 1 1 1 (1 / 2) (1 / 2) 1 (1 / 4) < 2 := by
    rw [optimalBandwidth_def, unitBallVolumeConst_one, h24]
    push_cast
    have hbase : (10 : ℝ) / Real.log 24 =
        (2 * 1 ^ 2 * (10 : ℝ) * 2 * (1 / 4)) / ((1 : ℝ) ^ 2 * Real.log 24) := by norm_num
    rw [← hbase]
    have hgt1 : 1 < (10 : ℝ) / Real.log 24 := by
      rw [one_lt_div hlog]
      linarith
    have hrpow : ((10 : ℝ) / Real.log 24) ^ (-1 / ((1 : ℝ) + 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
    linarith
  obtain ⟨μ₀, hP, κ, hκ, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, τ, δ, xStar, xHat, rest⟩ :=
    witness_suboptimality_at 10 (by norm_num) hb
  exact ⟨10, μ₀, hP, κ, hκ, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, τ, δ, xStar, xHat, by norm_num, rest⟩

private lemma witness_sample_complexity_aux (n : ℕ) (hn : 0 < n)
    (hsc : sampleComplexityThreshold 1 1 1 (1 / 2) 1 1 (1 / 4) (1 / 2) ≤ (n : ℝ))
    (hb : optimalBandwidth n 1 1 1 ((1 / 2) / (8 * 1)) (1 / 2) 1 (1 / 4) < 2) :
    ∃ (μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel κ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ ε δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      μ₀.fst ⊗ₘ κ = μ₀ ∧
      0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < ε ∧ ε ≤ 8 * Metric.diam 𝒳 * Lx ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      sampleComplexityThreshold 1 1 (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ) ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂) ∧
      (∀ᵐ θ ∂volume.restrict
        (Metric.closedBall γ
          (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)), f θ ≠ 0) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss κ ℓ xStar γ ≤ conditionalLoss κ ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ₀).real {ω |
        conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤ ε} := by
  have : IsProbabilityMeasure witnessCovMeasure := isProbabilityMeasure_witnessCovMeasure
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    witnessCovMeasure ⊗ₘ witnessKernel
  obtain ⟨xStar, xHat, hxStar_mem, hxStar_min, hxHat_mem, hxHat_min⟩ :=
    witness_minimizers_at n hn (by norm_num : (0 : ℝ) < (1 / 2) / (8 * 1)) (by norm_num)
  have hκ : μ₀.fst ⊗ₘ witnessKernel = μ₀ := by rw [Measure.fst_compProd]
  have hf_dens : μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (witnessCovDensity θ)) := by
    rw [Measure.fst_compProd, witnessCovMeasure_eq_withDensity]
  have hD : Metric.diam witnessFeasible = 1 := witnessFeasible_diam
  have hsc' : sampleComplexityThreshold 1 1 (Metric.diam witnessFeasible) (1 / 2) 1 1 (1 / 4)
      (1 / 2) ≤ (n : ℝ) := by
    rw [hD]; exact hsc
  have hf_ball : ∀ᵐ θ ∂volume.restrict
      (Metric.closedBall 0 (optimalBandwidth n 1 1 (Metric.diam witnessFeasible)
        ((1 / 2) / (8 * 1)) (1 / 2) 1 (1 / 4))), witnessCovDensity θ ≠ 0 :=
    witnessCovDensity_ball (by rw [hD]; exact hb)
  have h𝒳_ne : witnessFeasible.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hbound := sample_complexity_suboptimality_bound hκ
    (fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ₀) i).hasLaw)
    hf_dens (by norm_num : (0 : ℝ) < 1 / 4) witnessCovDensity_lower h𝒳_ne
    witnessFeasible_compact.isBounded measurable_witnessLoss witnessLoss_mem_Icc one_pos
    one_pos witnessLoss_lip_x conditionalLoss_witness_lip (by norm_num)
    (by rw [hD]; norm_num) (by norm_num) (by norm_num) hsc' hf_ball hxStar_mem hxHat_mem hxHat_min
  exact ⟨μ₀, inferInstance, witnessKernel, inferInstance, witnessCovDensity, 1 / 4, 0,
    witnessFeasible, witnessLoss, 1, 1, 1 / 2, 1 / 2, xStar, xHat, hκ, by norm_num, one_pos,
    one_pos, by norm_num, by rw [hD]; norm_num, by norm_num, by norm_num, h𝒳_ne,
    witnessFeasible_compact.isBounded, hsc', hf_dens, witnessCovDensity_lower,
    measurable_witnessLoss, witnessLoss_mem_Icc, witnessLoss_lip_x, conditionalLoss_witness_lip,
    hf_ball, hxStar_mem, hxStar_min, hxHat_mem, hxHat_min, hbound⟩

/-- Joint intended-domain non-vacuity witness for the sample complexity guarantee: on the same
continuous uniform-covariate, covariate-dependent uniform-noise contextual model with $n = 10^5$,
$\epsilon = 1/2$, and $\delta = 1/2$, every hypothesis of `sample_complexity_suboptimality_bound`
holds and yields
$\mathbb{P}(\mathbb{E}_{\bm\gamma}[\ell(\hat{\bm x}, \tilde{\bm\xi})] -
\mathbb{E}_{\bm\gamma}[\ell(\bm x^\star, \tilde{\bm\xi})] \le \epsilon) \ge 1 - \delta$. -/
theorem exists_nondegenerate_sample_complexity_model :
    ∃ (n : ℕ) (μ₀ : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (_ : IsProbabilityMeasure μ₀)
      (κ : Kernel (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
      (_ : IsMarkovKernel κ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ) (fLower : ℝ)
      (γ : EuclideanSpace ℝ (Fin 1))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1)))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Lx Lγ ε δ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (xHat : (Fin n → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1)),
      0 < n ∧ μ₀.fst ⊗ₘ κ = μ₀ ∧
      0 < fLower ∧ 0 < Lx ∧ 0 < Lγ ∧ 0 < ε ∧ ε ≤ 8 * Metric.diam 𝒳 * Lx ∧
      0 < δ ∧ δ < 1 ∧ 𝒳.Nonempty ∧ Bornology.IsBounded 𝒳 ∧
      sampleComplexityThreshold 1 1 (Metric.diam 𝒳) δ Lx Lγ fLower ε ≤ (n : ℝ) ∧
      μ₀.fst = volume.withDensity (fun θ ↦ ENNReal.ofReal (f θ)) ∧
      (∀ θ, f θ ≠ 0 → fLower ≤ f θ) ∧
      (∀ x, Measurable (ℓ x)) ∧ (∀ x ξ, ℓ x ξ ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x₁ x₂ ξ, |ℓ x₁ ξ - ℓ x₂ ξ| ≤ Lx * dist x₁ x₂) ∧
      (∀ x γ₁ γ₂,
        |conditionalLoss κ ℓ x γ₁ - conditionalLoss κ ℓ x γ₂| ≤ Lγ * dist γ₁ γ₂) ∧
      (∀ᵐ θ ∂volume.restrict
        (Metric.closedBall γ
          (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)), f θ ≠ 0) ∧
      xStar ∈ 𝒳 ∧ (∀ x ∈ 𝒳, conditionalLoss κ ℓ xStar γ ≤ conditionalLoss κ ℓ x γ) ∧
      (∀ ω, xHat ω ∈ 𝒳) ∧
      (∀ ω x, x ∈ 𝒳 →
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ (xHat ω) ≤
        nwExpectedLoss (optimalBandwidth n 1 1 (Metric.diam 𝒳) (ε / (8 * Lx)) δ Lγ fLower)
          (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ℓ γ x) ∧
      1 - δ ≤ (Measure.pi fun _ : Fin n ↦ μ₀).real {ω |
        conditionalLoss κ ℓ (xHat ω) γ - conditionalLoss κ ℓ xStar γ ≤ ε} := by
  have h192_a : (2 : ℝ) * 3 ^ 1 * (8 * 1 * 1 / (1 / 2)) ^ 1 / (1 / 2) = 192 := by norm_num
  have h192_b : (2 : ℝ) * 3 ^ 1 * (1 / ((1 / 2) / (8 * 1))) ^ 1 / (1 / 2) = 192 := by norm_num
  have hlog : 0 < Real.log 192 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log 192 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hq := Real.quadratic_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
      linarith
    have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (192 : ℝ) < (5 / 2 : ℝ) ^ 6 := by norm_num
    exact hpow.trans_le (he6 ▸ pow_le_pow_left₀ (by norm_num) he1 6)
  have hsc : sampleComplexityThreshold 1 1 1 (1 / 2) 1 1 (1 / 4) (1 / 2) ≤ (100000 : ℝ) := by
    rw [sampleComplexityThreshold_def, unitBallVolumeConst_one, h192_a]
    push_cast
    have hval : (2 : ℝ) ^ (2 * 1 + 3) * 1 ^ 1 * ((1 : ℝ) + 2) ^ (1 + 2) * Real.log 192 /
        ((1 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (1 + 2) * 2 * (1 / 4)) = 13824 * Real.log 192 := by
      norm_num
      ring
    rw [hval]
    linarith
  have hb : optimalBandwidth 100000 1 1 1 ((1 / 2) / (8 * 1)) (1 / 2) 1 (1 / 4) < 2 := by
    rw [optimalBandwidth_def, unitBallVolumeConst_one, h192_b]
    push_cast
    have hbase : (100000 : ℝ) / Real.log 192 =
        (2 * 1 ^ 2 * (100000 : ℝ) * 2 * (1 / 4)) / ((1 : ℝ) ^ 2 * Real.log 192) := by norm_num
    rw [← hbase]
    have hgt1 : 1 < (100000 : ℝ) / Real.log 192 := by
      rw [one_lt_div hlog]
      linarith
    have hrpow : ((100000 : ℝ) / Real.log 192) ^ (-1 / ((1 : ℝ) + 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
    linarith
  obtain ⟨μ₀, hP, κ, hκ, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, ε, δ, xStar, xHat, rest⟩ :=
    witness_sample_complexity_aux 100000 (by norm_num) hsc hb
  exact ⟨100000, μ₀, hP, κ, hκ, f, fLower, γ, 𝒳, ℓ, Lx, Lγ, ε, δ, xStar, xHat, by norm_num, rest⟩

end NonVacuityWitness

end Papers.arxiv_2407_10764
