module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.CantorBallMeasure
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cantor Measures: Local Dimension, Non-Regular Variation, and Biased Bernoulli Laws

Formalizes the remainder of Section 3.1 (`Cantor Shift`, `MAIN.tex` lines 244–252) of Ignacio
del Amo, George Datseris, and Mark Holland, *"Limitations of the Generalized Pareto
Distribution-based estimators for the local dimension"* (`arXiv:2411.14297v1`).

## Main declarations
- `hasLocalDimensionAt_cantorBernoulliMeasure`: for every $\zeta \in \mathcal{C}$, the
  $(1/2, 1/2)$ Cantor--Bernoulli measure $\mu_C$ has exact local dimension
  $\dim_H \mathcal{C} = \log 2 / \log 3$.
- `cantorBernoulliMeasureReal_ball_zero_half_seq`: explicit $b = 1/2$ counterexample sequence at
  $\zeta = 0$ with constant ball-mass ratio $1$.
- `not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasure`: for every $\zeta \in \mathcal{C}$ and
  every $\gamma \in \mathbb{R}$, $\mu_C$ is not regularly varying at $\zeta$ with index $\gamma$.
- `not_tendsto_ballMeasure_half_ratio_cantorBernoulliMeasure`: for every $\zeta \in \mathcal{C}$,
  the dyadic ball-mass ratio $\mu_C(B_{r/2}(\zeta)) / \mu_C(B_r(\zeta))$ fails to converge as
  $r \to 0^+$.
- `cantorBernoulliMeasureP`, `cantorBernoulliMeasureP_half`,
  `cantorBernoulliMeasureP_compl_cantorSet`, `cantorBernoulliMeasureP_cantorCylinder`,
  `cantorBernoulliMeasureP_singleton`, `not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasureP`:
  general $(p, 1 - p)$ Bernoulli pushforward measures on $\mathcal{C}$ and failure of regular
  variation at every $\zeta \in \mathcal{C}$ for $0 < p < 1$.
- `selfSimilarCantorEmbedding`, `selfSimilarCantorSet`, `volume_selfSimilarCantorSet_eq_zero`,
  `selfSimilarCantorMeasure`, `not_isRegularlyVaryingMeasureAt_selfSimilarCantorMeasure`:
  general symmetric self-similar 1D zero-measure Cantor sets $K_\alpha \subseteq [0, 1]$
  ($0 < \alpha < 1/2$) with $(p, 1 - p)$-Bernoulli measures ($0 < p < 1$) and failure of regular
  variation at every $\zeta \in K_\alpha$.

## Source correspondence
- `MAIN.tex` Section 3.1 (`Cantor Shift`, lines 244–252).

## Formalization Notes
None.
-/

namespace Papers.arxiv_2411_14297

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal Topology

public section

/-! ### Exact Local Dimension and Non-Regular Variation of $\mu_C$ -/

section FairCantorNonRV

private lemma tendsto_inv_three_pow_nhdsGT :
    Tendsto (fun N : ℕ ↦ ((3 : ℝ) ^ N)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun N ↦ mem_Ioi.mpr (by positivity)⟩
  simpa [inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)

/-- For every $\zeta \in \mathcal{C}$, `cantorBernoulliMeasure` has local dimension
`cantorDim` ($= \log 2 / \log 3$) at $\zeta$. -/
theorem hasLocalDimensionAt_cantorBernoulliMeasure {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    HasLocalDimensionAt cantorBernoulliMeasure ζ cantorDim := by
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact cantorBernoulliMeasureReal_ball_pos hζ hr
  have hlo : Tendsto (fun r : ℝ ↦ cantorDim + Real.log 2 / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 (cantorDim + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
  have hhi : Tendsto (fun r : ℝ ↦ cantorDim + Real.log (1 / 2 : ℝ) / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 (cantorDim + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero)
  rw [add_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hpos_m : 0 < cantorBernoulliMeasure.real (Metric.ball ζ r) :=
      cantorBernoulliMeasureReal_ball_pos hζ hr0
    have hup : cantorBernoulliMeasure.real (Metric.ball ζ r) ≤ 2 * r ^ cantorDim := by
      rw [cantorBernoulliMeasure_def]
      exact cantorMeasureReal_ball_upper_bound hζ hr0
    have hlog_le : Real.log (cantorBernoulliMeasure.real (Metric.ball ζ r)) ≤
        Real.log 2 + cantorDim * Real.log r := by
      calc Real.log (cantorBernoulliMeasure.real (Metric.ball ζ r))
          ≤ Real.log (2 * r ^ cantorDim) := Real.log_le_log hpos_m hup
        _ = Real.log 2 + Real.log (r ^ cantorDim) :=
            Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hr0 cantorDim).ne'
        _ = Real.log 2 + cantorDim * Real.log r := by rw [Real.log_rpow hr0]
    have hdiv := div_le_div_of_nonpos_of_le hlogr_neg.le hlog_le
    rwa [add_div, mul_div_cancel_right₀ _ hlogr_neg.ne, add_comm] at hdiv
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have hlogr_neg : Real.log r < 0 := Real.log_neg hr0 hr1
    have hlow : (1 / 2 : ℝ) * r ^ cantorDim ≤ cantorBernoulliMeasure.real (Metric.ball ζ r) := by
      rw [cantorBernoulliMeasure_def]
      exact cantorMeasureReal_ball_lower_bound hζ hr0 (by linarith)
    have hlog_le : Real.log (1 / 2 : ℝ) + cantorDim * Real.log r ≤
        Real.log (cantorBernoulliMeasure.real (Metric.ball ζ r)) := by
      calc Real.log (1 / 2 : ℝ) + cantorDim * Real.log r
          = Real.log (1 / 2 : ℝ) + Real.log (r ^ cantorDim) := by rw [Real.log_rpow hr0]
        _ = Real.log ((1 / 2 : ℝ) * r ^ cantorDim) :=
            (Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hr0 cantorDim).ne').symm
        _ ≤ Real.log (cantorBernoulliMeasure.real (Metric.ball ζ r)) :=
            Real.log_le_log (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr0 cantorDim)) hlow
    have hdiv := div_le_div_of_nonpos_of_le hlogr_neg.le hlog_le
    rwa [add_div, mul_div_cancel_right₀ _ hlogr_neg.ne, add_comm] at hdiv

/-- Explicit witness at $\zeta = 0$ and $b = 1/2$: along $r_N = 2 \cdot 3^{-(N + 1)}$,
$\mu_C(B_{r_N / 2}(0)) / \mu_C(B_{r_N}(0)) = 1$ for every $N \in \mathbb{N}$. -/
theorem cantorBernoulliMeasureReal_ball_zero_half_seq (N : ℕ) :
    cantorBernoulliMeasure.real
        (Metric.ball (0 : ℝ) ((1 / 2 : ℝ) * (2 * ((3 : ℝ) ^ (N + 1))⁻¹))) /
      cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (2 * ((3 : ℝ) ^ (N + 1))⁻¹)) = 1 := by
  let sN : ℝ := ((3 : ℝ) ^ (N + 1))⁻¹
  have hsN_pos : 0 < sN := by positivity
  have hr_half : (1 / 2 : ℝ) * (2 * sN) = sN := by ring
  have hcode : cantorSetEquivNatToBool ⟨0, zero_mem_cantorSet⟩ = fun _ ↦ false := by
    have h0 : cantorEmbedding (fun _ : ℕ ↦ false) = 0 := by
      rw [cantorEmbedding_apply]; exact Real.ofDigits_const_zero
    have hsub : cantorSetEquivNatToBool.symm (fun _ ↦ false) = ⟨0, zero_mem_cantorSet⟩ :=
      Subtype.ext h0
    rw [← hsub, cantorSetEquivNatToBool.apply_symm_apply]
  have hd_N : cantorSetEquivNatToBool ⟨0, zero_mem_cantorSet⟩ N = false := congrFun hcode N
  have hpref : cantorPrefix (n := N) zero_mem_cantorSet = fun _ ↦ false := by
    ext i; exact congrFun hcode i.1
  have hxe : cantorSiblingEndpoint N zero_mem_cantorSet = sN := by
    rw [cantorSiblingEndpoint_of_false zero_mem_cantorSet hd_N, hpref,
      show cantorWordVal (fun _ : Fin N ↦ false) = 0 by simp [cantorWordVal_def], zero_add]
  have hr_hi : 2 * sN < ((3 : ℝ) ^ N)⁻¹ := by
    have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
    linarith
  have hm1 : cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) ((1 / 2 : ℝ) * (2 * sN))) =
      ((2 : ℝ) ^ (N + 1))⁻¹ := by
    rw [hr_half]; exact cantorBernoulliMeasureReal_ball_inv_three_pow zero_mem_cantorSet N
  have hm2 : cantorBernoulliMeasure.real (Metric.ball (0 : ℝ) (2 * sN)) =
      ((2 : ℝ) ^ (N + 1))⁻¹ := by
    rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction zero_mem_cantorSet (by linarith) hr_hi,
      hxe, zero_sub, abs_neg, abs_of_pos hsN_pos]
    have harg : (3 : ℝ) ^ (N + 1) * (2 * sN - sN - sN) = 0 := by ring
    rw [harg, TauCeti.cantorFunction_zero, add_zero, mul_one]
  rw [hm1, hm2, div_self (by positivity)]

private noncomputable def nonRVSeq {ζ : ℝ} (hζ : ζ ∈ cantorSet) (N : ℕ) : ℝ :=
  if (1 / 3 : ℝ) * ((3 : ℝ) ^ (N + 1))⁻¹ ≤ |ζ - cantorSiblingEndpoint N hζ| then
    (4 / 3 : ℝ) * ((3 : ℝ) ^ (N + 1))⁻¹
  else
    (59 / 20 : ℝ) * ((3 : ℝ) ^ (N + 1))⁻¹

private lemma nonRVSeq_bounds {ζ : ℝ} (hζ : ζ ∈ cantorSet) (N : ℕ) :
    ((3 : ℝ) ^ (N + 1))⁻¹ < nonRVSeq hζ N ∧ nonRVSeq hζ N < ((3 : ℝ) ^ N)⁻¹ := by
  let sN : ℝ := ((3 : ℝ) ^ (N + 1))⁻¹
  have hsN_pos : 0 < sN := by positivity
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
  rw [hpow]
  dsimp only [nonRVSeq]
  split_ifs <;> exact ⟨by linarith, by linarith⟩

private lemma tendsto_nonRVSeq {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    Tendsto (nonRVSeq hζ) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun N ↦
    (by positivity : (0 : ℝ) < ((3 : ℝ) ^ (N + 1))⁻¹).trans (nonRVSeq_bounds hζ N).1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_three_pow_nhdsGT.mono_right nhdsWithin_le_nhds)
    (Eventually.of_forall fun N ↦
      ((by positivity : (0 : ℝ) < ((3 : ℝ) ^ (N + 1))⁻¹).trans (nonRVSeq_bounds hζ N).1).le)
    (Eventually.of_forall fun N ↦ (nonRVSeq_bounds hζ N).2.le)

private lemma cantorSet_inter_ball_eq_nonRVSeq {ζ : ℝ} (hζ : ζ ∈ cantorSet) (N : ℕ) :
    cantorSet ∩ Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N) =
      cantorSet ∩ Metric.ball ζ (nonRVSeq hζ N) := by
  let sN : ℝ := ((3 : ℝ) ^ (N + 1))⁻¹
  have hsN_pos : 0 < sN := by positivity
  have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
  dsimp only [nonRVSeq]
  split_ifs with hcase
  · exact cantorSet_inter_ball_eq_of_excess_le (N := N) hζ (by linarith) (by linarith [hpow])
      (by linarith) (by linarith [hpow]) (by linarith) (by linarith)
  · push Not at hcase
    exact cantorSet_inter_ball_eq_of_excess_gt (N := N) hζ (by linarith [hpow])
      (by linarith [hpow]) (by linarith) (by linarith)

/-- For every $\zeta \in \mathcal{C}$ and every index $\gamma \in \mathbb{R}$,
`cantorBernoulliMeasure` is **not** regularly varying at $\zeta$ with index $\gamma$. -/
theorem not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasure {ζ : ℝ} (hζ : ζ ∈ cantorSet)
    (γ : ℝ) : ¬ IsRegularlyVaryingMeasureAt cantorBernoulliMeasure ζ γ := by
  intro hrv
  have hγ : γ = cantorDim :=
    localDim_eq_regularVariationIndex (hasLocalDimensionAt_cantorBernoulliMeasure hζ) hrv
  have hlim := (hrv.2 (4 / 5 : ℝ) (by norm_num) (by norm_num)).comp (tendsto_nonRVSeq hζ)
  have hconst : (fun N : ℕ ↦
      cantorBernoulliMeasure.real (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) /
        cantorBernoulliMeasure.real (Metric.ball ζ (nonRVSeq hζ N))) = fun _ ↦ 1 := by
    ext N
    have heq : cantorBernoulliMeasure (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) =
        cantorBernoulliMeasure (Metric.ball ζ (nonRVSeq hζ N)) := by
      rw [cantorBernoulliMeasure_def, ← cantorMeasure_inter_cantorSet,
        cantorSet_inter_ball_eq_nonRVSeq hζ N, cantorMeasure_inter_cantorSet]
    have hpos : 0 < cantorBernoulliMeasure.real (Metric.ball ζ (nonRVSeq hζ N)) :=
      cantorBernoulliMeasureReal_ball_pos hζ
        ((by positivity : (0 : ℝ) < ((3 : ℝ) ^ (N + 1))⁻¹).trans (nonRVSeq_bounds hζ N).1)
    rw [Measure.real, Measure.real, heq]
    exact div_self hpos.ne'
  change Tendsto (fun N : ℕ ↦
      cantorBernoulliMeasure.real (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) /
        cantorBernoulliMeasure.real (Metric.ball ζ (nonRVSeq hζ N)))
      atTop (𝓝 ((4 / 5 : ℝ) ^ γ)) at hlim
  rw [hconst] at hlim
  have hpow1 : (4 / 5 : ℝ) ^ γ = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hlt1 : (4 / 5 : ℝ) ^ cantorDim < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) cantorDim_pos
  linarith [hγ ▸ hpow1]

end FairCantorNonRV

/-! ### Non-Convergence of the Dyadic Ball-Measure Ratio `b = 1/2` -/

section DyadicRatioNonConvergence

private lemma cantorDim_gt_five_eighths : (5 / 8 : ℝ) < cantorDim := by
  have hlt : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog : (5 : ℝ) * Real.log 3 < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [cantorDim_def, lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

private lemma cantorDim_lt_two_thirds : cantorDim < (2 / 3 : ℝ) := by
  have hlt : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog : (3 : ℝ) * Real.log 2 < 2 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) hlt
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [cantorDim_def, div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith

private lemma half_rpow_cantorDim_bounds :
    (5 / 8 : ℝ) < (1 / 2 : ℝ) ^ cantorDim ∧ (1 / 2 : ℝ) ^ cantorDim < (2 / 3 : ℝ) := by
  have h2eq : (1 / 2 : ℝ) ^ cantorDim = (2 : ℝ) ^ (-cantorDim) := by
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  rw [h2eq]
  refine ⟨?_, ?_⟩
  · have hpow : (2 : ℝ) ^ (-(2 / 3 : ℝ)) < (2 : ℝ) ^ (-cantorDim) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg cantorDim_lt_two_thirds)
    have h3 : ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) = 1 / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have h3lt : (5 / 8 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (-cantorDim)) ^ (3 : ℕ) := by
      calc (5 / 8 : ℝ) ^ (3 : ℕ) < 1 / 4 := by norm_num
        _ = ((2 : ℝ) ^ (-(2 / 3 : ℝ))) ^ (3 : ℕ) := h3.symm
        _ < ((2 : ℝ) ^ (-cantorDim)) ^ (3 : ℕ) :=
            pow_lt_pow_left₀ hpow (by positivity) (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg zero_le_two _) h3lt
  · have hpow : (2 : ℝ) ^ (-cantorDim) < (2 : ℝ) ^ (-(5 / 8 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg cantorDim_gt_five_eighths)
    have h8 : ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ (8 : ℕ) = 1 / 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have h8lt : ((2 : ℝ) ^ (-cantorDim)) ^ (8 : ℕ) < (2 / 3 : ℝ) ^ (8 : ℕ) := by
      calc ((2 : ℝ) ^ (-cantorDim)) ^ (8 : ℕ)
          < ((2 : ℝ) ^ (-(5 / 8 : ℝ))) ^ (8 : ℕ) :=
            pow_lt_pow_left₀ hpow (by positivity) (by norm_num)
        _ = 1 / 32 := h8
        _ < (2 / 3 : ℝ) ^ (8 : ℕ) := by norm_num
    exact lt_of_pow_lt_pow_left₀ 8 (by positivity) h8lt

private lemma cantorFunction_one_third_sub {u : ℝ} (hu0 : 0 ≤ u) (hu13 : u ≤ 1 / 3) :
    TauCeti.cantorFunction (1 / 3 - u) = TauCeti.cantorFunction (1 - u) - 1 / 2 := by
  let wf : Fin 1 → Bool := fun _ ↦ false
  let wt : Fin 1 → Bool := fun _ ↦ true
  have hwf : cantorWordVal wf = 0 := by simp [cantorWordVal_def, wf]
  have hdwf : dyadicWordVal wf = 0 := by simp [dyadicWordVal_def, wf]
  have hwt : cantorWordVal wt = 2 / 3 := by simp [cantorWordVal_def, wt]
  have hdwt : dyadicWordVal wt = 1 / 2 := by simp [dyadicWordVal_def, wt]
  have hsc_f := cantorFunction_cylinder_scale wf (show 0 ≤ 1 - 3 * u by linarith)
    (show 1 - 3 * u ≤ 1 by linarith)
  have hsc_t := cantorFunction_cylinder_scale wt (show 0 ≤ 1 - 3 * u by linarith)
    (show 1 - 3 * u ≤ 1 by linarith)
  rw [hwf, hdwf, pow_one, zero_add, zero_add] at hsc_f
  rw [hwt, hdwt, pow_one] at hsc_t
  rw [show (1 / 3 - u : ℝ) = (3 : ℝ)⁻¹ * (1 - 3 * u) by ring, hsc_f,
    show (1 - u : ℝ) = 2 / 3 + (3 : ℝ)⁻¹ * (1 - 3 * u) by ring, hsc_t]
  ring

/-- For every $\zeta \in \mathcal{C}$, the dyadic ball-measure ratio
$\mu_C(B_{r/2}(\zeta)) / \mu_C(B_r(\zeta))$ fails to converge as $r \to 0^+$. -/
theorem not_tendsto_ballMeasure_half_ratio_cantorBernoulliMeasure {ζ : ℝ} (hζ : ζ ∈ cantorSet) :
    ¬ ∃ L : ℝ, Tendsto
      (fun r : ℝ ↦ cantorBernoulliMeasure.real (Metric.ball ζ (r / 2)) /
        cantorBernoulliMeasure.real (Metric.ball ζ r))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rintro ⟨L, hL⟩
  let R : ℝ → ℝ := fun r ↦
    cantorBernoulliMeasure.real (Metric.ball ζ (r / 2)) /
      cantorBernoulliMeasure.real (Metric.ball ζ r)
  have hdyad_gt : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
       Eventually.of_forall fun k ↦ mem_Ioi.mpr (by positivity)⟩
  have hR_dyad : Tendsto (fun k : ℕ ↦ R ((1 / 2 : ℝ) ^ k)) atTop (𝓝 L) := hL.comp hdyad_gt
  have hR_lb : ∀ k : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ cantorDim ≤ R ((1 / 2 : ℝ) ^ k) := by
    intro k
    have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hk1_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
    have hlow : (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ cantorDim ≤
        cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ k / 2)) := by
      rw [show (1 / 2 : ℝ) ^ k / 2 = (1 / 2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring,
        cantorBernoulliMeasure_def]
      exact cantorMeasureReal_ball_lower_bound hζ hk1_pos
        ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num))
    have hup : cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ k)) ≤
        2 * ((1 / 2 : ℝ) ^ k) ^ cantorDim := by
      rw [cantorBernoulliMeasure_def]
      exact cantorMeasureReal_ball_upper_bound hζ hk_pos
    have hm_pos : 0 < cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ k)) :=
      cantorBernoulliMeasureReal_ball_pos hζ hk_pos
    calc (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ cantorDim
        = ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1)) ^ cantorDim) /
            (2 * ((1 / 2 : ℝ) ^ k) ^ cantorDim) := by
          rw [pow_succ', Real.mul_rpow (by norm_num) hk_pos.le]
          field_simp [((Real.rpow_pos_of_pos hk_pos cantorDim).ne')]
          ring
      _ ≤ R ((1 / 2 : ℝ) ^ k) := div_le_div₀ (by positivity) hlow hm_pos hup
  have hL_pos : 0 < L :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) cantorDim))
      (ge_of_tendsto hR_dyad (Eventually.of_forall hR_lb))
  have hlog_half : Real.log (1 / 2 : ℝ) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  have hstep : Tendsto (fun j : ℕ ↦ Real.log (R ((1 / 2 : ℝ) ^ j)) / Real.log (1 / 2 : ℝ))
      atTop (𝓝 (Real.log L / Real.log (1 / 2 : ℝ))) :=
    ((Real.continuousAt_log hL_pos.ne').tendsto.comp hR_dyad).div_const _
  have hces := Filter.Tendsto.cesaro hstep
  have hdim_dyad : Tendsto (fun m : ℕ ↦
      Real.log (cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ m))) /
        Real.log ((1 / 2 : ℝ) ^ m)) atTop (𝓝 cantorDim) :=
    (hasLocalDimensionAt_cantorBernoulliMeasure hζ).2.comp hdyad_gt
  have hces_eq : ∀ m : ℕ, 1 ≤ m →
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          Real.log (R ((1 / 2 : ℝ) ^ j)) / Real.log (1 / 2 : ℝ) =
        Real.log (cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ m))) /
          Real.log ((1 / 2 : ℝ) ^ m) := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_eq : ∀ j ∈ Finset.range m,
        Real.log (R ((1 / 2 : ℝ) ^ j)) =
          Real.log (cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (j + 1)))) -
            Real.log (cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ j))) := by
      intro j _
      have hp1 : 0 < cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ (j + 1))) :=
        cantorBernoulliMeasureReal_ball_pos hζ (by positivity)
      have hp0 : 0 < cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ j)) :=
        cantorBernoulliMeasureReal_ball_pos hζ (by positivity)
      dsimp only [R]
      rw [show (1 / 2 : ℝ) ^ j / 2 = (1 / 2 : ℝ) ^ (j + 1) by rw [pow_succ]; ring,
        Real.log_div hp1.ne' hp0.ne']
    rw [← Finset.sum_div, Finset.sum_congr rfl hlog_eq,
      Finset.sum_range_sub (fun j ↦
        Real.log (cantorBernoulliMeasure.real (Metric.ball ζ ((1 / 2 : ℝ) ^ j)))),
      pow_zero, cantorBernoulliMeasureReal_ball_one hζ, Real.log_one, sub_zero, Real.log_pow]
    field_simp [hm_ne, hlog_half]
  have hlogL : Real.log L / Real.log (1 / 2 : ℝ) = cantorDim :=
    tendsto_nhds_unique hces
      (hdim_dyad.congr' (eventually_ge_atTop 1 |>.mono fun m hm ↦ (hces_eq m hm).symm))
  have hL_eq : L = (1 / 2 : ℝ) ^ cantorDim := by
    have hlog_eq : Real.log L = Real.log ((1 / 2 : ℝ) ^ cantorDim) := by
      rw [Real.log_rpow (by norm_num), ← hlogL, div_mul_cancel₀ _ hlog_half]
    exact Real.log_injOn_pos hL_pos (Real.rpow_pos_of_pos (by norm_num) cantorDim) hlog_eq
  obtain ⟨hL_lo, hL_hi⟩ := hL_eq ▸ half_rpow_cantorDim_bounds
  let sN : ℕ → ℝ := fun N ↦ ((3 : ℝ) ^ (N + 1))⁻¹
  let uN : ℕ → ℝ := fun N ↦ (3 : ℝ) ^ (N + 1) * |ζ - cantorSiblingEndpoint N hζ|
  have huN_mem : ∀ N : ℕ, 0 ≤ uN N ∧ uN N ≤ 1 := fun N ↦
    ⟨mul_nonneg (by positivity) (abs_nonneg _),
      (mul_le_mul_of_nonneg_left (abs_sub_cantorSiblingEndpoint_le N hζ) (by positivity)).trans_eq
        (mul_inv_cancel₀ (by positivity))⟩
  have hrN_gt : Tendsto (fun N : ℕ ↦ 2 * sN N) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ mem_Ioi.mpr (by positivity)⟩
    simpa only [mul_zero, sN, Function.comp_apply] using
      tendsto_const_nhds.mul ((tendsto_inv_three_pow_nhdsGT.mono_right nhdsWithin_le_nhds).comp
        (tendsto_add_atTop_nat 1))
  have hR_2sN : ∀ N : ℕ, R (2 * sN N) = 1 / (1 + TauCeti.cantorFunction (1 - uN N)) := by
    intro N
    have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN N := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
    have hsN_pos : 0 < sN N := by positivity
    have hm_half : cantorBernoulliMeasure.real (Metric.ball ζ (2 * sN N / 2)) =
        ((2 : ℝ) ^ (N + 1))⁻¹ := by
      rw [show 2 * sN N / 2 = sN N by ring]
      exact cantorBernoulliMeasureReal_ball_inv_three_pow hζ N
    have hm_full : cantorBernoulliMeasure.real (Metric.ball ζ (2 * sN N)) =
        ((2 : ℝ) ^ (N + 1))⁻¹ * (1 + TauCeti.cantorFunction (1 - uN N)) := by
      rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction (N := N)
        hζ (by linarith) (by linarith)]
      congr 2
      dsimp only [uN, sN]
      field_simp [(by positivity : (3 : ℝ) ^ (N + 1) ≠ 0)]
      ring_nf
    dsimp only [R]
    rw [hm_half, hm_full]
    have h2pos : ((2 : ℝ) ^ (N + 1))⁻¹ ≠ 0 := by positivity
    have h1pos : 1 + TauCeti.cantorFunction (1 - uN N) ≠ 0 := by
      linarith [TauCeti.cantorFunction_nonneg (1 - uN N)]
    field_simp [h2pos, h1pos]
  have hc_lim : Tendsto (fun N : ℕ ↦ TauCeti.cantorFunction (1 - uN N)) atTop (𝓝 (1 / L - 1)) := by
    have hinv := ((hL.comp hrN_gt).inv₀ hL_pos.ne').sub_const (1 : ℝ)
    rw [← one_div] at hinv
    refine hinv.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    change (R (2 * sN N))⁻¹ - 1 = _
    rw [hR_2sN N, one_div, inv_inv, add_sub_cancel_left]
  have hhalf_lt : 1 / 2 < 1 / L - 1 := by
    have h32 : 3 / 2 < 1 / L := (lt_div_iff₀ hL_pos).mpr (by linarith)
    linarith
  have hc23 : TauCeti.cantorFunction (2 / 3 : ℝ) = 1 / 2 := by
    let wt : Fin 1 → Bool := fun _ ↦ true
    have hwt : cantorWordVal wt = 2 / 3 := by simp [cantorWordVal_def, wt]
    have hdwt : dyadicWordVal wt = 1 / 2 := by simp [dyadicWordVal_def, wt]
    simpa [hwt, hdwt] using cantorFunction_cantorWordVal wt
  have hev_u : ∀ᶠ N : ℕ in atTop, uN N < 1 / 3 := by
    filter_upwards [hc_lim.eventually (lt_mem_nhds hhalf_lt)] with N hN
    by_contra! hu_ge
    have hle : TauCeti.cantorFunction (1 - uN N) ≤ TauCeti.cantorFunction (2 / 3 : ℝ) :=
      TauCeti.monotone_cantorFunction (by linarith)
    linarith [hc23]
  have hr'_gt : Tendsto (fun N : ℕ ↦ (8 / 3 : ℝ) * sN N) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ mem_Ioi.mpr (by positivity)⟩
    simpa only [mul_zero, sN, Function.comp_apply] using
      tendsto_const_nhds.mul ((tendsto_inv_three_pow_nhdsGT.mono_right nhdsWithin_le_nhds).comp
        (tendsto_add_atTop_nat 1))
  have hR_r'_eq : ∀ᶠ N : ℕ in atTop,
      R ((8 / 3 : ℝ) * sN N) = 1 / 4 + TauCeti.cantorFunction (1 - uN N) / 2 := by
    filter_upwards [hev_u] with N huN
    have hpow : ((3 : ℝ) ^ N)⁻¹ = 3 * sN N := by dsimp only [sN]; rw [pow_succ, mul_inv]; ring
    have hsN_pos : 0 < sN N := by positivity
    have hfull : cantorBernoulliMeasure.real (Metric.ball ζ ((8 / 3 : ℝ) * sN N)) =
        ((2 : ℝ) ^ (N + 1))⁻¹ * 2 := by
      rw [cantorBernoulliMeasureReal_ball_eq_cantorFunction (N := N)
        hζ (by linarith) (by linarith)]
      have harg_ge : 1 ≤ (3 : ℝ) ^ (N + 1) *
          ((8 / 3 : ℝ) * sN N - sN N - |ζ - cantorSiblingEndpoint N hζ|) := by
        have hrew : (3 : ℝ) ^ (N + 1) *
            ((8 / 3 : ℝ) * sN N - sN N - |ζ - cantorSiblingEndpoint N hζ|) = 5 / 3 - uN N := by
          dsimp only [uN, sN]
          field_simp [(by positivity : (3 : ℝ) ^ (N + 1) ≠ 0)]
          ring
        linarith
      rw [TauCeti.cantorFunction_of_one_le harg_ge]
      norm_num
    have hhalf : cantorBernoulliMeasure.real (Metric.ball ζ ((8 / 3 : ℝ) * sN N / 2)) =
        ((2 : ℝ) ^ (N + 1))⁻¹ * (1 + TauCeti.cantorFunction (1 / 3 - uN N)) := by
      rw [show (8 / 3 : ℝ) * sN N / 2 = (4 / 3 : ℝ) * sN N by ring,
        cantorBernoulliMeasureReal_ball_eq_cantorFunction (N := N)
          hζ (by linarith) (by linarith)]
      congr 2
      dsimp only [uN, sN]
      field_simp [(by positivity : (3 : ℝ) ^ (N + 1) ≠ 0)]
      ring_nf
    dsimp only [R]
    rw [hhalf, hfull, cantorFunction_one_third_sub (huN_mem N).1 huN.le]
    have h2pos : ((2 : ℝ) ^ (N + 1))⁻¹ ≠ 0 := by positivity
    field_simp [h2pos]
    ring
  have hlim1 : Tendsto (fun N : ℕ ↦ R ((8 / 3 : ℝ) * sN N)) atTop (𝓝 L) := hL.comp hr'_gt
  have hlim2 : Tendsto (fun N : ℕ ↦ 1 / 4 + TauCeti.cantorFunction (1 - uN N) / 2) atTop
      (𝓝 (1 / 4 + (1 / L - 1) / 2)) :=
    tendsto_const_nhds.add (hc_lim.div_const 2)
  have heqL : L = 1 / 4 + (1 / L - 1) / 2 :=
    tendsto_nhds_unique hlim1 (hlim2.congr' (hR_r'_eq.mono fun _ h ↦ h.symm))
  have hquad : 4 * L ^ 2 + L - 2 = 0 := by
    have h := congrArg (fun x : ℝ ↦ 4 * L * x) heqL
    field_simp [hL_pos.ne'] at h
    linarith
  nlinarith [hL_lo]

end DyadicRatioNonConvergence

/-! ### General $(p, 1 - p)$ Bernoulli Pushforward Measures -/

section BiasedBernoulliMeasure

/-- The $(p, 1 - p)$ Bernoulli pushforward measure $\mu_p$ on $\mathbb{R}$, supported on
`cantorSet`, obtained by pushing `MeasureTheory.cantorBernoulliMeasure p` forward along
`cantorEmbedding`. -/
@[expose]
noncomputable def cantorBernoulliMeasureP (p : ℝ≥0) : Measure ℝ :=
  (MeasureTheory.cantorBernoulliMeasure p).map cantorEmbedding

/-- Definitional unfolding of `cantorBernoulliMeasureP`. -/
lemma cantorBernoulliMeasureP_def (p : ℝ≥0) :
    cantorBernoulliMeasureP p = (MeasureTheory.cantorBernoulliMeasure p).map cantorEmbedding := rfl

/-- At $p = 1/2$, `cantorBernoulliMeasureP` coincides with `cantorBernoulliMeasure`. -/
theorem cantorBernoulliMeasureP_half :
    cantorBernoulliMeasureP (2⁻¹ : ℝ≥0) = cantorBernoulliMeasure := by
  rw [cantorBernoulliMeasureP_def, MeasureTheory.cantorBernoulliMeasure_half,
    map_cantorEmbedding_cantorUniformMeasure]

/-- `cantorBernoulliMeasureP p` is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureCantorBernoulliMeasureP (p : ℝ≥0) :
    IsProbabilityMeasure (cantorBernoulliMeasureP p) := by
  rw [cantorBernoulliMeasureP_def]
  infer_instance

/-- `cantorBernoulliMeasureP p` assigns mass $0$ to `cantorSetᶜ`. -/
theorem cantorBernoulliMeasureP_compl_cantorSet (p : ℝ≥0) :
    cantorBernoulliMeasureP p cantorSetᶜ = 0 := by
  rw [cantorBernoulliMeasureP_def,
    Measure.map_apply measurable_cantorEmbedding isClosed_cantorSet.measurableSet.compl]
  have hemp : cantorEmbedding ⁻¹' cantorSetᶜ = ∅ :=
    Set.eq_empty_of_forall_notMem fun s hs ↦ hs (cantorEmbedding_mem_cantorSet s)
  rw [hemp, measure_empty]

/-- Intersecting any set with `cantorSet` preserves its `cantorBernoulliMeasureP p` mass. -/
theorem cantorBernoulliMeasureP_inter_cantorSet (p : ℝ≥0) (S : Set ℝ) :
    cantorBernoulliMeasureP p (cantorSet ∩ S) = cantorBernoulliMeasureP p S := by
  refine le_antisymm (measure_mono Set.inter_subset_right) ?_
  have hsub : S ⊆ cantorSet ∩ S ∪ cantorSetᶜ := fun x hx ↦ by
    by_cases h : x ∈ cantorSet <;> simp [h, hx]
  calc cantorBernoulliMeasureP p S
      ≤ cantorBernoulliMeasureP p (cantorSet ∩ S) + cantorBernoulliMeasureP p cantorSetᶜ :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ = cantorBernoulliMeasureP p (cantorSet ∩ S) := by
        rw [cantorBernoulliMeasureP_compl_cantorSet, add_zero]

/-- For $p \le 1$, `cantorBernoulliMeasureP p` assigns mass
$\prod_{i < n} (w_i ? 1 - p : p)$ to the ternary cylinder `cantorCylinder w`. -/
theorem cantorBernoulliMeasureP_cantorCylinder {p : ℝ≥0} (hp : p ≤ 1) {n : ℕ}
    (w : Fin n → Bool) :
    cantorBernoulliMeasureP p (cantorCylinder w) =
      ∏ i : Fin n, if w i then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) := by
  let wl : List Bool := List.ofFn w
  have hpre : cantorEmbedding ⁻¹' cantorCylinder w = PiNat.wordCylinder wl := by
    ext s
    rw [mem_preimage,
      mem_cantorCylinder_iff_cantorSetEquivNatToBool (cantorEmbedding_mem_cantorSet s),
      PiNat.mem_wordCylinder_iff]
    have hsub : (⟨cantorEmbedding s, cantorEmbedding_mem_cantorSet s⟩ : cantorSet) =
        cantorSetEquivNatToBool.symm s := Subtype.ext (cantorEmbedding_apply s)
    have hs : cantorSetEquivNatToBool ⟨cantorEmbedding s, cantorEmbedding_mem_cantorSet s⟩ =
        s := by
      rw [hsub, cantorSetEquivNatToBool.apply_symm_apply]
    simp only [hs, wl, List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i.1 i.2⟩
  rw [cantorBernoulliMeasureP_def,
    Measure.map_apply measurable_cantorEmbedding (measurableSet_cantorCylinder w),
    hpre, MeasureTheory.cantorBernoulliMeasure_wordCylinder hp wl]
  exact Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i ↦ by
    simp only [wl, List.getElem_ofFn, finCongr_apply]
    rfl

/-- For $0 < p < 1$, `cantorBernoulliMeasureP p` has no atoms. -/
theorem cantorBernoulliMeasureP_singleton {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    cantorBernoulliMeasureP p {x} = 0 := by
  by_cases hx : x ∈ cantorSet
  · let q : ℝ≥0∞ := max (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)
    have hq_lt : q < 1 := by
      rw [max_lt_iff, ENNReal.coe_lt_one_iff, ENNReal.coe_lt_one_iff]
      exact ⟨hp1, tsub_lt_self zero_lt_one hp0⟩
    have hle : ∀ n : ℕ, cantorBernoulliMeasureP p {x} ≤ q ^ n := fun n ↦ by
      calc cantorBernoulliMeasureP p {x}
          ≤ cantorBernoulliMeasureP p (cantorCylinder (cantorPrefix (n := n) hx)) :=
            measure_mono (singleton_subset_iff.mpr (mem_cantorCylinder_cantorPrefix hx n))
        _ = ∏ i : Fin n, if cantorPrefix (n := n) hx i
              then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) :=
            cantorBernoulliMeasureP_cantorCylinder hp1.le _
        _ ≤ ∏ _ : Fin n, q := Finset.prod_le_prod fun i _ ↦ by
            cases cantorPrefix (n := n) hx i <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = q ^ n := by simp
    exact nonpos_iff_eq_zero.mp <|
      ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt)
        (Eventually.of_forall hle)
  · exact measure_mono_null (singleton_subset_iff.mpr hx)
      (cantorBernoulliMeasureP_compl_cantorSet p)

/-- For $0 < p < 1$, every open ball centered at $\zeta \in \mathcal{C}$ has strictly positive
`cantorBernoulliMeasureP p` measure. -/
theorem cantorBernoulliMeasureP_ball_pos {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    {ζ r : ℝ} (hζ : ζ ∈ cantorSet) (hr : 0 < r) :
    0 < (cantorBernoulliMeasureP p).real (Metric.ball ζ r) := by
  obtain ⟨n, hn⟩ := ((tendsto_order.mp
    (tendsto_inv_three_pow_nhdsGT.mono_right nhdsWithin_le_nhds)).2 r hr).exists
  let qmin : ℝ≥0∞ := min (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)
  have hqmin_pos : 0 < qmin := by
    rw [lt_min_iff, ENNReal.coe_pos, ENNReal.coe_pos]
    exact ⟨hp0, tsub_pos_of_lt hp1⟩
  have hmeas_pos : 0 < cantorBernoulliMeasureP p (Metric.ball ζ r) := by
    calc 0 < qmin ^ n := pos_iff_ne_zero.mpr (pow_ne_zero n hqmin_pos.ne')
      _ = ∏ _ : Fin n, qmin := by simp
      _ ≤ ∏ i : Fin n, if cantorPrefix (n := n) hζ i
            then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) :=
          Finset.prod_le_prod fun i _ ↦ by
            cases cantorPrefix (n := n) hζ i <;> [exact min_le_left _ _; exact min_le_right _ _]
      _ = cantorBernoulliMeasureP p (cantorCylinder (cantorPrefix (n := n) hζ)) :=
          (cantorBernoulliMeasureP_cantorCylinder hp1.le _).symm
      _ ≤ cantorBernoulliMeasureP p (Metric.ball ζ r) :=
          measure_mono (cantorCylinder_cantorPrefix_subset_ball hζ hn)
  exact ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top _ _)

/-- For $0 < p < 1$, balls around $\zeta \in \mathcal{C}$ satisfy the power-law upper bound
$\mu_p(B_r(\zeta)) \le q^{-1} r^s$ with $q = \max(p, 1 - p) < 1$ and
$s = -\log q / \log 3 > 0$. -/
theorem cantorBernoulliMeasureP_ball_le_rpow {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    {ζ : ℝ} (hζ : ζ ∈ cantorSet) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    cantorBernoulliMeasureP p (Metric.ball ζ r) ≤
      ENNReal.ofReal ((max (p : ℝ) (1 - (p : ℝ)))⁻¹ *
        r ^ (-Real.log (max (p : ℝ) (1 - (p : ℝ))) / Real.log 3)) := by
  classical
  have hex : ∃ k : ℕ, ((3 : ℝ) ^ k)⁻¹ ≤ r :=
    let ⟨k, hk⟩ := ((tendsto_order.mp
      (tendsto_inv_three_pow_nhdsGT.mono_right nhdsWithin_le_nhds)).2 r hr0).exists
    ⟨k, hk.le⟩
  set m := Nat.find hex with hm_eq
  have hm : ((3 : ℝ) ^ m)⁻¹ ≤ r := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ by
    rw [h0, pow_zero, inv_one] at hm; linarith
  have hle : ((3 : ℝ) ^ (n + 1))⁻¹ ≤ r := by rwa [hn] at hm
  have hlt : r < ((3 : ℝ) ^ n)⁻¹ := not_le.mp (Nat.find_min hex (by rw [← hm_eq, hn]; omega))
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  have hp_pos : (0 : ℝ) < p := NNReal.coe_pos.mpr hp0
  have hp_lt : (p : ℝ) < 1 := NNReal.coe_lt_one.mpr hp1
  have hq_pos : 0 < q := lt_max_of_lt_left hp_pos
  have hq_lt : q < 1 := max_lt hp_lt (by linarith)
  let s : ℝ := -Real.log q / Real.log 3
  have hs_pos : 0 < s :=
    div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt)) (Real.log_pos (by norm_num))
  have h3s : (3 : ℝ) ^ (-s) = q := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    have harg : Real.log 3 * (-s) = Real.log q := by
      dsimp only [s]; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
    rw [harg, Real.exp_log hq_pos]
  have hsub : cantorSet ∩ Metric.ball ζ r ⊆ cantorCylinder (cantorPrefix (n := n) hζ) :=
    cantorSet_inter_ball_subset_cantorCylinder hζ hlt.le
  have hfac : ∀ b : Bool,
      (if b then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞)) ≤ ENNReal.ofReal q := fun b ↦ by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · simp only [↓reduceIte, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hp1.le, NNReal.coe_one]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hq_pow : q ^ n ≤ q⁻¹ * r ^ s := by
    have hr_pow : q ^ (n + 1) ≤ r ^ s := by
      calc q ^ (n + 1) = ((3 : ℝ) ^ (-s)) ^ (n + 1) := by rw [h3s]
        _ = ((3 : ℝ) ^ (-s)) ^ ((n + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        _ = (3 : ℝ) ^ ((-s) * ((n + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (-s) ((n + 1 : ℕ) : ℝ)).symm
        _ = (3 : ℝ) ^ ((-((n + 1 : ℕ) : ℝ)) * s) := by ring_nf
        _ = ((3 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) ^ s :=
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3) (-((n + 1 : ℕ) : ℝ)) s
        _ = (((3 : ℝ) ^ (n + 1))⁻¹) ^ s := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ ≤ r ^ s := Real.rpow_le_rpow (by positivity) hle hs_pos.le
    calc q ^ n = q⁻¹ * q ^ (n + 1) := by rw [pow_succ']; field_simp [hq_pos.ne']
      _ ≤ q⁻¹ * r ^ s := mul_le_mul_of_nonneg_left hr_pow (inv_nonneg.mpr hq_pos.le)
  calc cantorBernoulliMeasureP p (Metric.ball ζ r)
      = cantorBernoulliMeasureP p (cantorSet ∩ Metric.ball ζ r) :=
        (cantorBernoulliMeasureP_inter_cantorSet p _).symm
    _ ≤ cantorBernoulliMeasureP p (cantorCylinder (cantorPrefix (n := n) hζ)) := measure_mono hsub
    _ = ∏ i : Fin n, if cantorPrefix (n := n) hζ i
          then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) :=
        cantorBernoulliMeasureP_cantorCylinder hp1.le _
    _ ≤ ∏ _ : Fin n, ENNReal.ofReal q := Finset.prod_le_prod fun i _ ↦ hfac _
    _ = ENNReal.ofReal (q ^ n) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hq_pos.le]
    _ ≤ ENNReal.ofReal (q⁻¹ * r ^ s) := ENNReal.ofReal_le_ofReal hq_pow

/-- For every $0 < p < 1$, every $\zeta \in \mathcal{C}$, and every $\gamma \in \mathbb{R}$, the
$(p, 1 - p)$ Bernoulli measure `cantorBernoulliMeasureP p` is **not** regularly varying at
$\zeta$ with index $\gamma$. -/
theorem not_isRegularlyVaryingMeasureAt_cantorBernoulliMeasureP {p : ℝ≥0} (hp0 : 0 < p)
    (hp1 : p < 1) {ζ : ℝ} (hζ : ζ ∈ cantorSet) (γ : ℝ) :
    ¬ IsRegularlyVaryingMeasureAt (cantorBernoulliMeasureP p) ζ γ := by
  intro hrv
  have hlim := (hrv.2 (4 / 5 : ℝ) (by norm_num) (by norm_num)).comp (tendsto_nonRVSeq hζ)
  have hconst : (fun N : ℕ ↦
      (cantorBernoulliMeasureP p).real (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) /
        (cantorBernoulliMeasureP p).real (Metric.ball ζ (nonRVSeq hζ N))) = fun _ ↦ 1 := by
    ext N
    have heq : cantorBernoulliMeasureP p (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) =
        cantorBernoulliMeasureP p (Metric.ball ζ (nonRVSeq hζ N)) := by
      rw [← cantorBernoulliMeasureP_inter_cantorSet p, cantorSet_inter_ball_eq_nonRVSeq hζ N,
        cantorBernoulliMeasureP_inter_cantorSet]
    have hpos : 0 < (cantorBernoulliMeasureP p).real (Metric.ball ζ (nonRVSeq hζ N)) :=
      cantorBernoulliMeasureP_ball_pos hp0 hp1 hζ
        ((by positivity : (0 : ℝ) < ((3 : ℝ) ^ (N + 1))⁻¹).trans (nonRVSeq_bounds hζ N).1)
    rw [Measure.real, Measure.real, heq]
    exact div_self hpos.ne'
  change Tendsto (fun N : ℕ ↦
      (cantorBernoulliMeasureP p).real (Metric.ball ζ ((4 / 5 : ℝ) * nonRVSeq hζ N)) /
        (cantorBernoulliMeasureP p).real (Metric.ball ζ (nonRVSeq hζ N)))
      atTop (𝓝 ((4 / 5 : ℝ) ^ γ)) at hlim
  rw [hconst] at hlim
  have hpow1 : (4 / 5 : ℝ) ^ γ = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hγ0 : γ = 0 := by
    have hlog := congrArg Real.log hpow1
    rw [Real.log_rpow (by norm_num), Real.log_one] at hlog
    exact mul_eq_zero.mp hlog |>.resolve_right (Real.log_neg (by norm_num) (by norm_num)).ne
  have hlowdim0 : lowerLocalDim (cantorBernoulliMeasureP p) ζ = (0 : EReal) := by
    rw [← EReal.coe_zero, ← hγ0]
    exact lowerLocalDim_eq_of_hasLocalDimensionAt
      (hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt hrv)
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  have hq_pos : 0 < q := lt_max_of_lt_left (NNReal.coe_pos.mpr hp0)
  have hq_lt : q < 1 :=
    max_lt (NNReal.coe_lt_one.mpr hp1) (by linarith [NNReal.coe_pos.mpr hp0])
  let s : ℝ := -Real.log q / Real.log 3
  have hs_pos : 0 < s :=
    div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt)) (Real.log_pos (by norm_num))
  have hs_le : (s : EReal) ≤ lowerLocalDim (cantorBernoulliMeasureP p) ζ :=
    le_lowerLocalDim_of_eventually_measure_ball_le_mul (inv_pos.mpr hq_pos) <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
      exact cantorBernoulliMeasureP_ball_le_rpow hp0 hp1 hζ hr0 hr1
  rw [hlowdim0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hs_le
  linarith

end BiasedBernoulliMeasure

/-! ### General Self-Similar 1D Zero-Measure Cantor Sets ($0 < \alpha < 1/2$) -/

section SelfSimilarCantorNonRV

/-- Symbolic coding map $P_\alpha : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{R}$ for the
symmetric self-similar Cantor set on $[0, 1]$ with contraction ratio $\alpha$:
$P_\alpha(s) = \sum_{i=0}^\infty \mathbf{1}_{s_i}\,(1 - \alpha)\,\alpha^i$. -/
@[expose]
noncomputable def selfSimilarCantorEmbedding (α : ℝ) (s : ℕ → Bool) : ℝ :=
  ∑' i : ℕ, if s i then (1 - α) * α ^ i else 0

/-- Definitional unfolding of `selfSimilarCantorEmbedding`. -/
lemma selfSimilarCantorEmbedding_def (α : ℝ) (s : ℕ → Bool) :
    selfSimilarCantorEmbedding α s = ∑' i : ℕ, if s i then (1 - α) * α ^ i else 0 := rfl

/-- The symmetric self-similar Cantor set $K_\alpha = P_\alpha(\{0, 1\}^{\mathbb{N}}) \subseteq
\mathbb{R}$ associated with contraction ratio $\alpha$. -/
@[expose]
noncomputable def selfSimilarCantorSet (α : ℝ) : Set ℝ :=
  range (selfSimilarCantorEmbedding α)

/-- Definitional unfolding of `selfSimilarCantorSet`. -/
lemma selfSimilarCantorSet_def (α : ℝ) :
    selfSimilarCantorSet α = range (selfSimilarCantorEmbedding α) := rfl

/-- Pushforward $(p, 1 - p)$-Bernoulli measure on `selfSimilarCantorSet α`. -/
@[expose]
noncomputable def selfSimilarCantorMeasure (α : ℝ) (p : ℝ≥0) : Measure ℝ :=
  (MeasureTheory.cantorBernoulliMeasure p).map (selfSimilarCantorEmbedding α)

/-- Definitional unfolding of `selfSimilarCantorMeasure`. -/
lemma selfSimilarCantorMeasure_def (α : ℝ) (p : ℝ≥0) :
    selfSimilarCantorMeasure α p =
      (MeasureTheory.cantorBernoulliMeasure p).map (selfSimilarCantorEmbedding α) := rfl

/-- At $\alpha = 1/3$, `selfSimilarCantorEmbedding` coincides with `cantorEmbedding`. -/
theorem selfSimilarCantorEmbedding_one_third :
    selfSimilarCantorEmbedding (1 / 3 : ℝ) = cantorEmbedding := by
  ext s
  rw [selfSimilarCantorEmbedding_def, cantorEmbedding_eq_tsum]
  congr 1; ext i
  cases s i
  · simp
  · rw [one_div, pow_succ, inv_pow]
    simp only [↓reduceIte, div_eq_mul_inv]
    ring

/-- At $\alpha = 1/3$, `selfSimilarCantorSet` coincides with the middle-thirds `cantorSet`. -/
theorem selfSimilarCantorSet_one_third :
    selfSimilarCantorSet (1 / 3 : ℝ) = cantorSet := by
  rw [selfSimilarCantorSet_def, selfSimilarCantorEmbedding_one_third, range_cantorEmbedding]

/-- At $\alpha = 1/3$, `selfSimilarCantorMeasure` coincides with `cantorBernoulliMeasureP`. -/
theorem selfSimilarCantorMeasure_one_third (p : ℝ≥0) :
    selfSimilarCantorMeasure (1 / 3 : ℝ) p = cantorBernoulliMeasureP p := by
  rw [selfSimilarCantorMeasure_def, selfSimilarCantorEmbedding_one_third,
    cantorBernoulliMeasureP_def]

private lemma summable_selfSimilarTerm {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (s : ℕ → Bool) :
    Summable (fun i : ℕ ↦ if s i then (1 - α) * α ^ i else 0) :=
  Summable.of_nonneg_of_le
    (fun i ↦ by
      split_ifs
      · exact mul_nonneg (by linarith) (pow_nonneg hα0 i)
      · exact le_rfl)
    (fun i ↦ by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith) (pow_nonneg hα0 i))
    ((summable_geometric_of_lt_one hα0 hα1).mul_left (1 - α))

/-- For $0 \le \alpha < 1$, `selfSimilarCantorEmbedding α` is continuous. -/
theorem continuous_selfSimilarCantorEmbedding {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Continuous (selfSimilarCantorEmbedding α) := by
  refine continuous_tsum
    (fun i ↦ (continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b then (1 - α) * α ^ i else 0)).comp (continuous_apply i))
    ((summable_geometric_of_lt_one hα0 hα1).mul_left (1 - α)) fun i s ↦ ?_
  have hnn : 0 ≤ (1 - α) * α ^ i := mul_nonneg (by linarith) (pow_nonneg hα0 i)
  split_ifs
  · rw [Real.norm_of_nonneg hnn]
  · simpa using hnn

/-- For $0 \le \alpha < 1$, `selfSimilarCantorEmbedding α` is Borel measurable. -/
theorem measurable_selfSimilarCantorEmbedding {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Measurable (selfSimilarCantorEmbedding α) :=
  (continuous_selfSimilarCantorEmbedding hα0 hα1).measurable

/-- For $0 \le \alpha < 1$, `selfSimilarCantorSet α` is compact. -/
theorem isCompact_selfSimilarCantorSet {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsCompact (selfSimilarCantorSet α) :=
  isCompact_range (continuous_selfSimilarCantorEmbedding hα0 hα1)

/-- For $0 \le \alpha < 1$, `selfSimilarCantorMeasure α p` is a probability measure. -/
theorem isProbabilityMeasure_selfSimilarCantorMeasure {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (p : ℝ≥0) : IsProbabilityMeasure (selfSimilarCantorMeasure α p) := by
  rw [selfSimilarCantorMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_selfSimilarCantorEmbedding hα0 hα1).aemeasurable).mpr inferInstance

private lemma selfSimilarCantorEmbedding_false (α : ℝ) :
    selfSimilarCantorEmbedding α (fun _ ↦ false) = 0 := by
  simp [selfSimilarCantorEmbedding_def]

private lemma selfSimilarCantorEmbedding_true {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    selfSimilarCantorEmbedding α (fun _ ↦ true) = 1 := by
  simp only [selfSimilarCantorEmbedding_def, ↓reduceIte]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1, mul_inv_cancel₀ (by linarith)]

private lemma selfSimilarCantorEmbedding_mem_Icc {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (s : ℕ → Bool) : selfSimilarCantorEmbedding α s ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun i ↦ ?_, ?_⟩
  · split_ifs
    · exact mul_nonneg (by linarith) (pow_nonneg hα0 i)
    · exact le_rfl
  · calc selfSimilarCantorEmbedding α s
        ≤ selfSimilarCantorEmbedding α (fun _ ↦ true) :=
          Summable.tsum_le_tsum
            (fun i ↦ by
              cases s i
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact mul_nonneg (by linarith) (pow_nonneg hα0 i)
              · simp)
            (summable_selfSimilarTerm hα0 hα1 s)
            (summable_selfSimilarTerm hα0 hα1 (fun _ ↦ true))
      _ = 1 := selfSimilarCantorEmbedding_true hα0 hα1

private def selfSimilarWordVal (α : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if w i then (1 - α) * α ^ (i : ℕ) else 0

private lemma selfSimilarCantorEmbedding_split {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (s : ℕ → Bool) (n : ℕ) :
    selfSimilarCantorEmbedding α s =
      selfSimilarWordVal α (fun i : Fin n ↦ s i) +
        α ^ n * selfSimilarCantorEmbedding α (fun k ↦ s (k + n)) := by
  rw [selfSimilarCantorEmbedding_def,
    ← (summable_selfSimilarTerm hα0 hα1 s).sum_add_tsum_nat_add n]
  congr 1
  · exact (Fin.sum_univ_eq_sum_range (fun i ↦ if s i then (1 - α) * α ^ i else 0) n).symm
  · have hterm : (fun k : ℕ ↦ if s (k + n) then (1 - α) * α ^ (k + n) else 0) =
        fun k : ℕ ↦ α ^ n * (if s (k + n) then (1 - α) * α ^ k else 0) := by
      ext k; split_ifs
      · rw [pow_add]; ring
      · ring
    rw [hterm, tsum_mul_left, selfSimilarCantorEmbedding_def]

private lemma selfSimilarCantorEmbedding_prefix_bounds {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (s : ℕ → Bool) (n : ℕ) :
    selfSimilarWordVal α (fun i : Fin n ↦ s i) ≤ selfSimilarCantorEmbedding α s ∧
      selfSimilarCantorEmbedding α s ≤ selfSimilarWordVal α (fun i : Fin n ↦ s i) + α ^ n := by
  obtain ⟨h0, h1⟩ := selfSimilarCantorEmbedding_mem_Icc hα0 hα1 (fun k ↦ s (k + n))
  have hpow : 0 ≤ α ^ n := pow_nonneg hα0 n
  rw [selfSimilarCantorEmbedding_split hα0 hα1 s n]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma selfSimilarCantorEmbedding_step_false {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {s : ℕ → Bool} {n : ℕ} (hsn : s n = false) :
    selfSimilarCantorEmbedding α s ≤
      selfSimilarWordVal α (fun i : Fin n ↦ s i) + α ^ (n + 1) := by
  have hb := (selfSimilarCantorEmbedding_prefix_bounds hα0 hα1 s (n + 1)).2
  have hw : selfSimilarWordVal α (fun i : Fin (n + 1) ↦ s i) =
      selfSimilarWordVal α (fun i : Fin n ↦ s i) := by
    simp [selfSimilarWordVal, Fin.sum_univ_castSucc, hsn]
  rwa [hw] at hb

private lemma selfSimilarCantorEmbedding_step_true {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {s : ℕ → Bool} {n : ℕ} (hsn : s n = true) :
    selfSimilarWordVal α (fun i : Fin n ↦ s i) + (1 - α) * α ^ n ≤
      selfSimilarCantorEmbedding α s := by
  have hb := (selfSimilarCantorEmbedding_prefix_bounds hα0 hα1 s (n + 1)).1
  have hw : selfSimilarWordVal α (fun i : Fin (n + 1) ↦ s i) =
      selfSimilarWordVal α (fun i : Fin n ↦ s i) + (1 - α) * α ^ n := by
    simp [selfSimilarWordVal, Fin.sum_univ_castSucc, hsn]
  rwa [hw] at hb

/-- For $0 < \alpha < 1/2$, `selfSimilarCantorSet α` has Lebesgue measure zero. -/
theorem volume_selfSimilarCantorSet_eq_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2) :
    volume (selfSimilarCantorSet α) = 0 := by
  have hα1 : α < 1 := by linarith
  have hle : ∀ n : ℕ, volume (selfSimilarCantorSet α) ≤ ENNReal.ofReal ((2 * α) ^ n) := fun n ↦ by
    have hcov : selfSimilarCantorSet α ⊆ ⋃ w : Fin n → Bool,
        Icc (selfSimilarWordVal α w) (selfSimilarWordVal α w + α ^ n) := by
      rintro _ ⟨s, rfl⟩
      exact mem_iUnion.mpr ⟨fun i ↦ s i, selfSimilarCantorEmbedding_prefix_bounds hα0.le hα1 s n⟩
    calc volume (selfSimilarCantorSet α)
        ≤ ∑ w : Fin n → Bool,
            volume (Icc (selfSimilarWordVal α w) (selfSimilarWordVal α w + α ^ n)) :=
          (measure_mono hcov).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ _ : Fin n → Bool, ENNReal.ofReal (α ^ n) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Real.volume_Icc, add_sub_cancel_left]
      _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (α ^ n) := by simp
      _ = ENNReal.ofReal ((2 * α) ^ n) := by
          rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
            ENNReal.ofReal_ofNat]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 * α) ^ n)) atTop (𝓝 0) := by
    have h0 : Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (2 * α) ^ n) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by linarith))
    simpa [Function.comp_def] using h0
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall hle))

private lemma selfSimilarCantorEmbedding_sep_of_ne_lt {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {s t : ℕ → Bool} {n : ℕ} (hex : ∃ k < n, s k ≠ t k) :
    (1 - 2 * α) * α ^ (n - 1) ≤
      |selfSimilarCantorEmbedding α s - selfSimilarCantorEmbedding α t| := by
  classical
  have hα1 : α < 1 := by linarith
  have hex' : ∃ k : ℕ, s k ≠ t k := let ⟨k, _, hk⟩ := hex; ⟨k, hk⟩
  set m := Nat.find hex' with hm_eq
  have hm_ne : s m ≠ t m := Nat.find_spec hex'
  have hm_lt : m < n := by
    rcases hex with ⟨k, hkn, hsk⟩
    exact lt_of_le_of_lt (Nat.find_min' hex' hsk) hkn
  have hpref : (fun i : Fin m ↦ s i) = fun i : Fin m ↦ t i := by
    ext i
    exact Classical.not_not.mp (Nat.find_min hex' i.2)
  have hpow : α ^ (n - 1) ≤ α ^ m :=
    pow_le_pow_of_le_one hα0.le hα1.le (by omega)
  have hgap : (1 - 2 * α) * α ^ (n - 1) ≤ (1 - 2 * α) * α ^ m :=
    mul_le_mul_of_nonneg_left hpow (by linarith)
  cases hsm : s m <;> cases htm : t m
  · exact absurd (hsm.trans htm.symm) hm_ne
  · have hs_le := selfSimilarCantorEmbedding_step_false hα0.le hα1 hsm
    have ht_ge := selfSimilarCantorEmbedding_step_true hα0.le hα1 htm
    rw [← hpref] at ht_ge
    have hdiff : (1 - 2 * α) * α ^ m ≤
        selfSimilarCantorEmbedding α t - selfSimilarCantorEmbedding α s := by
      have h1 : (1 - α) * α ^ m - α ^ (m + 1) = (1 - 2 * α) * α ^ m := by rw [pow_succ]; ring
      linarith
    exact hgap.trans (hdiff.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have hs_ge := selfSimilarCantorEmbedding_step_true hα0.le hα1 hsm
    have ht_le := selfSimilarCantorEmbedding_step_false hα0.le hα1 htm
    rw [← hpref] at ht_le
    have hdiff : (1 - 2 * α) * α ^ m ≤
        selfSimilarCantorEmbedding α s - selfSimilarCantorEmbedding α t := by
      have h1 : (1 - α) * α ^ m - α ^ (m + 1) = (1 - 2 * α) * α ^ m := by rw [pow_succ]; ring
      linarith
    exact hgap.trans (hdiff.trans (le_abs_self _))
  · exact absurd (hsm.trans htm.symm) hm_ne

private lemma disjoint_centralGap_selfSimilarCantorSet {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {M : ℕ} (w : Fin M → Bool) :
    Disjoint (Ioo (selfSimilarWordVal α w + α ^ (M + 1))
      (selfSimilarWordVal α w + (1 - α) * α ^ M)) (selfSimilarCantorSet α) := by
  have hα1 : α < 1 := by linarith
  rw [disjoint_left]
  rintro _ ⟨hlo, hhi⟩ ⟨t, rfl⟩
  by_cases hpref : ∀ i : Fin M, t i = w i
  · have hweq : (fun i : Fin M ↦ t i) = w := funext hpref
    cases htM : t M
    · have hle := selfSimilarCantorEmbedding_step_false hα0.le hα1 htM
      linarith [hweq ▸ hle]
    · have hge := selfSimilarCantorEmbedding_step_true hα0.le hα1 htM
      linarith [hweq ▸ hge]
  · push Not at hpref
    rcases hpref with ⟨i₀, hi₀⟩
    let sw0 : ℕ → Bool := fun j ↦ if h : j < M then w ⟨j, h⟩ else false
    let sw1 : ℕ → Bool := fun j ↦ if h : j < M then w ⟨j, h⟩ else true
    have hsw0_val : selfSimilarCantorEmbedding α sw0 = selfSimilarWordVal α w := by
      rw [selfSimilarCantorEmbedding_split hα0.le hα1 sw0 M]
      have h1 : (fun i : Fin M ↦ sw0 i) = w := by ext i; simp [sw0]
      have h2 : (fun k : ℕ ↦ sw0 (k + M)) = fun _ ↦ false := by
        ext k; simp [sw0, show ¬(k + M < M) by omega]
      rw [h1, h2, selfSimilarCantorEmbedding_false, mul_zero, add_zero]
    have hsw1_val : selfSimilarCantorEmbedding α sw1 = selfSimilarWordVal α w + α ^ M := by
      rw [selfSimilarCantorEmbedding_split hα0.le hα1 sw1 M]
      have h1 : (fun i : Fin M ↦ sw1 i) = w := by ext i; simp [sw1]
      have h2 : (fun k : ℕ ↦ sw1 (k + M)) = fun _ ↦ true := by
        ext k; simp [sw1, show ¬(k + M < M) by omega]
      rw [h1, h2, selfSimilarCantorEmbedding_true hα0.le hα1, mul_one]
    have hgt0 : selfSimilarWordVal α w < selfSimilarCantorEmbedding α t :=
      lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hlo
    have hlt1 : selfSimilarCantorEmbedding α t < selfSimilarWordVal α w + α ^ M :=
      hhi.trans_le (by nlinarith [pow_pos hα0 M])
    classical
    have hex0 : ∃ k : ℕ, sw0 k ≠ t k := ⟨i₀.1, by simp [sw0, Ne.symm hi₀]⟩
    set m := Nat.find hex0
    have hm_lt : m < M := lt_of_le_of_lt (Nat.find_min' hex0 (by simp [sw0, Ne.symm hi₀])) i₀.2
    have hupref : (fun i : Fin m ↦ sw0 i) = fun i : Fin m ↦ t i :=
      funext fun i ↦ Classical.not_not.mp (Nat.find_min hex0 i.2)
    have hupref1 : (fun i : Fin m ↦ sw1 i) = fun i : Fin m ↦ t i := by
      rw [← hupref]; ext i; simp [sw0, sw1, i.2.trans hm_lt]
    have hm_ne : sw0 m ≠ t m := Nat.find_spec hex0
    have hsw01 : sw1 m = sw0 m := by simp [sw0, sw1, hm_lt]
    cases hsm : sw0 m <;> cases htm : t m
    · exact absurd (hsm.trans htm.symm) hm_ne
    · have hle1 := selfSimilarCantorEmbedding_step_false hα0.le hα1 (hsw01.trans hsm)
      have hget := selfSimilarCantorEmbedding_step_true hα0.le hα1 htm
      rw [← hupref1] at hget
      have hlt_m : α ^ (m + 1) < (1 - α) * α ^ m := by
        rw [pow_succ]; nlinarith [pow_pos hα0 m]
      linarith
    · have hge0 := selfSimilarCantorEmbedding_step_true hα0.le hα1 hsm
      have hlet := selfSimilarCantorEmbedding_step_false hα0.le hα1 htm
      rw [← hupref] at hlet
      have hlt_m : α ^ (m + 1) < (1 - α) * α ^ m := by
        rw [pow_succ]; nlinarith [pow_pos hα0 m]
      linarith
    · exact absurd (hsm.trans htm.symm) hm_ne

private lemma exists_gap_in_Ioo_selfSimilarCantorSet {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    (c : ℝ) {L : ℝ} (hL0 : 0 < L) (hL3 : L < 3) :
    ∃ u : ℝ, c ≤ u ∧ u + ((1 - 2 * α) * α / 3) * L ≤ c + L ∧
      Disjoint (Ioo u (u + ((1 - 2 * α) * α / 3) * L)) (selfSimilarCantorSet α) := by
  classical
  have hα1 : α < 1 := by linarith
  let η : ℝ := (1 - 2 * α) * α / 3
  have hη_pos : 0 < η := div_pos (mul_pos (by linarith) hα0) (by norm_num)
  have hη_lt : η < 1 / 3 := by
    dsimp only [η]
    have : (1 - 2 * α) * α < 1 := by nlinarith
    linarith
  have hηL_lt_third : ((1 - 2 * α) * α / 3) * L < L / 3 := by
    change η * L < L / 3
    nlinarith [hη_lt]
  by_cases hmid : Disjoint (Ioo (c + L / 3) (c + 2 * L / 3)) (selfSimilarCantorSet α)
  · refine ⟨c + L / 3, by linarith, by linarith, ?_⟩
    have hsub : Ioo (c + L / 3) (c + L / 3 + ((1 - 2 * α) * α / 3) * L) ⊆
        Ioo (c + L / 3) (c + 2 * L / 3) := fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩
    exact hmid.mono_left hsub
  · rw [Set.not_disjoint_iff] at hmid
    rcases hmid with ⟨x, ⟨hx_lo, hx_hi⟩, ⟨s, rfl⟩⟩
    have hex : ∃ k : ℕ, 3 * α ^ k ≤ L := by
      obtain ⟨k, hk⟩ := ((tendsto_order.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1)).2 (L / 3) (by positivity)).exists
      exact ⟨k, by linarith⟩
    set m := Nat.find hex with hm_eq
    have hm_spec : 3 * α ^ m ≤ L := Nat.find_spec hex
    obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ by
      rw [h0, pow_zero, mul_one] at hm_spec; linarith
    have hle_L : 3 * α ^ (M + 1) ≤ L := by rwa [hM] at hm_spec
    have hlt_L : L < 3 * α ^ M :=
      not_le.mp (Nat.find_min hex (by rw [← hm_eq, hM]; omega))
    let w : Fin (M + 1) → Bool := fun i ↦ s i
    obtain ⟨hw_lo, hw_hi⟩ := selfSimilarCantorEmbedding_prefix_bounds hα0.le hα1 s (M + 1)
    change selfSimilarWordVal α w ≤ _ at hw_lo
    change _ ≤ selfSimilarWordVal α w + α ^ (M + 1) at hw_hi
    let u : ℝ := selfSimilarWordVal α w + α ^ (M + 2)
    have hηL_lt : η * L < (1 - 2 * α) * α ^ (M + 1) := by
      dsimp only [η]
      calc ((1 - 2 * α) * α / 3) * L
          < ((1 - 2 * α) * α / 3) * (3 * α ^ M) :=
            mul_lt_mul_of_pos_left hlt_L hη_pos
        _ = (1 - 2 * α) * α ^ (M + 1) := by rw [pow_succ']; ring
    have hu_hi : u + ((1 - 2 * α) * α / 3) * L <
        selfSimilarWordVal α w + (1 - α) * α ^ (M + 1) := by
      change u + η * L < _
      dsimp only [u]
      have h1 : α ^ (M + 2) + (1 - 2 * α) * α ^ (M + 1) = (1 - α) * α ^ (M + 1) := by
        rw [pow_succ]; ring
      linarith
    have hsub_gap : Ioo u (u + ((1 - 2 * α) * α / 3) * L) ⊆
        Ioo (selfSimilarWordVal α w + α ^ (M + 2))
          (selfSimilarWordVal α w + (1 - α) * α ^ (M + 1)) :=
      fun y hy ↦ ⟨hy.1, hy.2.trans hu_hi⟩
    refine ⟨u, ?_, ?_, (disjoint_centralGap_selfSimilarCantorSet hα0 hα2 w).mono_left hsub_gap⟩
    · dsimp only [u]
      have : α ^ (M + 2) > 0 := by positivity
      linarith
    · have : (1 - α) * α ^ (M + 1) ≤ α ^ (M + 1) := by nlinarith [pow_pos hα0 (M + 1)]
      linarith

private lemma exists_twoSided_gap_radii_selfSimilarCantorSet {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 1 / 2) {ζ : ℝ} (hζ : ζ ∈ selfSimilarCantorSet α) (N : ℕ) :
    let b := 1 - (1 - 2 * α) ^ 2 * α / (8 * (1 - α))
    ∃ r : ℝ, (1 / 4 : ℝ) * (1 - 2 * α) * α ^ N ≤ r ∧ r ≤ (1 - α) * α ^ N ∧
      selfSimilarCantorSet α ∩ Metric.ball ζ (b * r) =
        selfSimilarCantorSet α ∩ Metric.ball ζ r := by
  intro b
  have hα1 : α < 1 := by linarith
  rcases hζ with ⟨s, rfl⟩
  set ζ := selfSimilarCantorEmbedding α s
  let w : Fin N → Bool := fun i ↦ s i
  let L : ℝ := (1 - 2 * α) * α ^ N
  have hL_pos : 0 < L := mul_pos (by linarith) (by positivity)
  let L₀ : ℝ := (3 / 4 : ℝ) * L
  have hL₀_pos : 0 < L₀ := by positivity
  have hL₀_lt3 : L₀ < 3 := by
    have hpow1 : α ^ N ≤ 1 := pow_le_one₀ hα0.le hα1.le
    dsimp only [L₀, L]; nlinarith
  let η : ℝ := (1 - 2 * α) * α / 3
  have hη_pos : 0 < η := div_pos (mul_pos (by linarith) hα0) (by norm_num)
  have hηL₀_pos : 0 < η * L₀ := mul_pos hη_pos hL₀_pos
  have hb_sub : (1 - b) * ((1 - α) * α ^ N) = (1 / 2 : ℝ) * (η * L₀) := by
    dsimp only [b, η, L₀, L]
    field_simp [(by linarith : 1 - α ≠ 0)]
    ring
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    have : 0 < (1 - 2 * α) ^ 2 * α / (8 * (1 - α)) :=
      div_pos (mul_pos (sq_pos_of_pos (by linarith)) hα0) (by linarith)
    linarith
  have hgap_w := disjoint_centralGap_selfSimilarCantorSet hα0 hα2 w
  obtain ⟨hw_lo, hw_hi⟩ := selfSimilarCantorEmbedding_prefix_bounds hα0.le hα1 s N
  change selfSimilarWordVal α w ≤ ζ at hw_lo
  change ζ ≤ selfSimilarWordVal α w + α ^ N at hw_hi
  cases hsN : s N
  · have hζ_hi : ζ ≤ selfSimilarWordVal α w + α ^ (N + 1) :=
      selfSimilarCantorEmbedding_step_false hα0.le hα1 hsN
    let d₁ : ℝ := selfSimilarWordVal α w + α ^ (N + 1) - ζ
    let d₂ : ℝ := selfSimilarWordVal α w + (1 - α) * α ^ N - ζ
    have hd₁_nn : 0 ≤ d₁ := by dsimp only [d₁]; linarith
    have hd₂_sub : d₂ - d₁ = L := by dsimp only [d₂, d₁, L]; rw [pow_succ]; ring
    have hd₂_le : d₂ ≤ (1 - α) * α ^ N := by dsimp only [d₂]; linarith
    let a₀ : ℝ := d₁ + L / 4
    obtain ⟨u, hu_lo, hu_hi, hu_disj⟩ :=
      exists_gap_in_Ioo_selfSimilarCantorSet hα0 hα2 (ζ - d₂) hL₀_pos hL₀_lt3
    have htop : ζ - d₂ + L₀ = ζ - a₀ := by dsimp only [a₀, L₀]; linarith
    rw [htop] at hu_hi
    change u + η * L₀ ≤ ζ - a₀ at hu_hi
    change Disjoint (Ioo u (u + η * L₀)) (selfSimilarCantorSet α) at hu_disj
    let r : ℝ := ζ - u
    let r' : ℝ := r - (1 / 2 : ℝ) * (η * L₀)
    have hr_le : r ≤ d₂ := by dsimp only [r]; linarith
    have hr_le_top : r ≤ (1 - α) * α ^ N := hr_le.trans hd₂_le
    have hr'_ge : a₀ ≤ r' := by dsimp only [r', r]; linarith
    have ha₀_ge : (1 / 4 : ℝ) * (1 - 2 * α) * α ^ N ≤ a₀ := by
      dsimp only [a₀, L]; linarith
    have hr_ge : (1 / 4 : ℝ) * (1 - 2 * α) * α ^ N ≤ r := by
      dsimp only [r'] at hr'_ge; linarith
    have hbr_ge : r' ≤ b * r := by
      have h1 : (1 - b) * r ≤ (1 - b) * ((1 - α) * α ^ N) :=
        mul_le_mul_of_nonneg_left hr_le_top (by linarith)
      dsimp only [r']
      linarith [hb_sub]
    have hbr_lt : b * r < r := by
      have hr_pos : 0 < r :=
        lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hα0 N)) hr_ge
      nlinarith
    refine ⟨r, hr_ge, hr_le_top, Subset.antisymm
      (inter_subset_inter_right _ (Metric.ball_subset_ball hbr_lt.le)) ?_⟩
    rintro x ⟨hxK, hx_ball⟩
    refine ⟨hxK, ?_⟩
    by_contra hx_not
    rw [Real.ball_eq_Ioo] at hx_ball hx_not
    by_cases hside : x ≤ ζ
    · refine Set.disjoint_left.mp hu_disj ?_ hxK
      have hx_le : x ≤ ζ - b * r := by
        by_contra! hgt
        exact hx_not ⟨hgt, by linarith [lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
          (by linarith)) (pow_pos hα0 N)) ha₀_ge]⟩
      refine ⟨by dsimp only [r] at hx_ball; linarith [hx_ball.1], ?_⟩
      dsimp only [r', r] at hbr_ge
      linarith
    · push Not at hside
      refine Set.disjoint_left.mp hgap_w ?_ hxK
      have hx_ge : ζ + b * r ≤ x := by
        by_contra! hlt
        exact hx_not ⟨by linarith [lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
          (by linarith)) (pow_pos hα0 N)) ha₀_ge], hlt⟩
      have hd₁_lt : d₁ < a₀ := by dsimp only [a₀]; linarith
      refine ⟨by dsimp only [d₁] at hd₁_lt; linarith, ?_⟩
      dsimp only [d₂] at hr_le
      linarith [hx_ball.2]
  · have hζ_lo : selfSimilarWordVal α w + (1 - α) * α ^ N ≤ ζ :=
      selfSimilarCantorEmbedding_step_true hα0.le hα1 hsN
    let d₁ : ℝ := ζ - (selfSimilarWordVal α w + (1 - α) * α ^ N)
    let d₂ : ℝ := ζ - (selfSimilarWordVal α w + α ^ (N + 1))
    have hd₁_nn : 0 ≤ d₁ := by dsimp only [d₁]; linarith
    have hd₂_sub : d₂ - d₁ = L := by dsimp only [d₂, d₁, L]; rw [pow_succ]; ring
    have hd₂_le : d₂ ≤ (1 - α) * α ^ N := by
      dsimp only [d₂]; rw [pow_succ]; nlinarith
    let a₀ : ℝ := d₁ + L / 4
    obtain ⟨u, hu_lo, hu_hi, hu_disj⟩ :=
      exists_gap_in_Ioo_selfSimilarCantorSet hα0 hα2 (ζ + a₀) hL₀_pos hL₀_lt3
    have htop : ζ + a₀ + L₀ = ζ + d₂ := by dsimp only [a₀, L₀]; linarith
    rw [htop] at hu_hi
    change u + η * L₀ ≤ ζ + d₂ at hu_hi
    change Disjoint (Ioo u (u + η * L₀)) (selfSimilarCantorSet α) at hu_disj
    let r : ℝ := u + η * L₀ - ζ
    let r' : ℝ := u + (1 / 2 : ℝ) * (η * L₀) - ζ
    have hr_le : r ≤ d₂ := by dsimp only [r]; linarith
    have hr_le_top : r ≤ (1 - α) * α ^ N := hr_le.trans hd₂_le
    have hr'_ge : a₀ ≤ r' := by dsimp only [r']; linarith
    have ha₀_ge : (1 / 4 : ℝ) * (1 - 2 * α) * α ^ N ≤ a₀ := by
      dsimp only [a₀, L]; linarith
    have hr_ge : (1 / 4 : ℝ) * (1 - 2 * α) * α ^ N ≤ r := by
      dsimp only [r, r'] at hr'_ge ⊢
      linarith
    have hbr_ge : r' ≤ b * r := by
      have h1 : (1 - b) * r ≤ (1 - b) * ((1 - α) * α ^ N) :=
        mul_le_mul_of_nonneg_left hr_le_top (by linarith)
      dsimp only [r, r']
      linarith [hb_sub]
    have hbr_lt : b * r < r := by
      have hr_pos : 0 < r :=
        lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (by linarith)) (pow_pos hα0 N)) hr_ge
      nlinarith
    refine ⟨r, hr_ge, hr_le_top, Subset.antisymm
      (inter_subset_inter_right _ (Metric.ball_subset_ball hbr_lt.le)) ?_⟩
    rintro x ⟨hxK, hx_ball⟩
    refine ⟨hxK, ?_⟩
    by_contra hx_not
    rw [Real.ball_eq_Ioo] at hx_ball hx_not
    by_cases hside : ζ ≤ x
    · refine Set.disjoint_left.mp hu_disj ?_ hxK
      have hx_ge : ζ + b * r ≤ x := by
        by_contra! hlt
        exact hx_not ⟨by linarith [lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
          (by linarith)) (pow_pos hα0 N)) ha₀_ge], hlt⟩
      refine ⟨by dsimp only [r'] at hbr_ge; linarith, ?_⟩
      dsimp only [r] at hx_ball
      linarith [hx_ball.2]
    · push Not at hside
      refine Set.disjoint_left.mp hgap_w ?_ hxK
      have hx_le : x ≤ ζ - b * r := by
        by_contra! hgt
        exact hx_not ⟨hgt, by linarith [lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
          (by linarith)) (pow_pos hα0 N)) ha₀_ge]⟩
      have hd₁_lt : d₁ < a₀ := by dsimp only [a₀]; linarith
      refine ⟨by dsimp only [d₂] at hr_le; linarith [hx_ball.1], ?_⟩
      dsimp only [d₁] at hd₁_lt
      linarith

private lemma selfSimilarCantorMeasure_ball_pos {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) {ζ r : ℝ} (hζ : ζ ∈ selfSimilarCantorSet α)
    (hr : 0 < r) : 0 < (selfSimilarCantorMeasure α p).real (Metric.ball ζ r) := by
  have hα1 : α < 1 := by linarith
  rcases hζ with ⟨s, rfl⟩
  obtain ⟨n, hn⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1)).2 r hr).exists
  let wl : List Bool := List.ofFn (fun i : Fin n ↦ s i)
  have hsub : PiNat.wordCylinder wl ⊆
      selfSimilarCantorEmbedding α ⁻¹' Metric.ball (selfSimilarCantorEmbedding α s) r := by
    intro t ht
    rw [PiNat.mem_wordCylinder_iff] at ht
    have hweq : (fun i : Fin n ↦ t i) = fun i : Fin n ↦ s i := by
      ext i
      have hi : i.1 < wl.length := by simp [wl]
      have hti := ht i.1 hi
      simpa only [wl, List.getElem_ofFn] using hti
    obtain ⟨ht0, ht1⟩ := selfSimilarCantorEmbedding_prefix_bounds hα0.le hα1 t n
    obtain ⟨hs0, hs1⟩ := selfSimilarCantorEmbedding_prefix_bounds hα0.le hα1 s n
    rw [hweq] at ht0 ht1
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  let qmin : ℝ≥0∞ := min (p : ℝ≥0∞) ((1 - p : ℝ≥0) : ℝ≥0∞)
  have hqmin_pos : 0 < qmin := by
    rw [lt_min_iff, ENNReal.coe_pos, ENNReal.coe_pos]
    exact ⟨hp0, tsub_pos_of_lt hp1⟩
  have hmeas : 0 < selfSimilarCantorMeasure α p
      (Metric.ball (selfSimilarCantorEmbedding α s) r) := by
    rw [selfSimilarCantorMeasure_def,
      Measure.map_apply (measurable_selfSimilarCantorEmbedding hα0.le hα1) measurableSet_ball]
    calc 0 < qmin ^ wl.length := pos_iff_ne_zero.mpr (pow_ne_zero _ hqmin_pos.ne')
      _ = ∏ _ : Fin wl.length, qmin := by simp
      _ ≤ ∏ i : Fin wl.length, if wl[i.1] then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) :=
          Finset.prod_le_prod fun i _ ↦ by
            cases wl[i.1] <;> [exact min_le_left _ _; exact min_le_right _ _]
      _ = MeasureTheory.cantorBernoulliMeasure p (PiNat.wordCylinder wl) :=
          (MeasureTheory.cantorBernoulliMeasure_wordCylinder hp1.le wl).symm
      _ ≤ MeasureTheory.cantorBernoulliMeasure p _ := measure_mono hsub
  have := isProbabilityMeasure_selfSimilarCantorMeasure hα0.le hα1 p
  exact ENNReal.toReal_pos hmeas.ne' (measure_ne_top _ _)

private lemma selfSimilarCantorMeasure_ball_le_rpow {α : ℝ} (hα0 : 0 < α) (hα2 : α < 1 / 2)
    {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1) {ζ : ℝ} (hζ : ζ ∈ selfSimilarCantorSet α)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 - 2 * α) :
    selfSimilarCantorMeasure α p (Metric.ball ζ r) ≤
      ENNReal.ofReal ((1 - 2 * α) ^ (-(Real.log (max (p : ℝ) (1 - (p : ℝ))) / Real.log α)) *
        r ^ (Real.log (max (p : ℝ) (1 - (p : ℝ))) / Real.log α)) := by
  classical
  have hα1 : α < 1 := by linarith
  rcases hζ with ⟨s, rfl⟩
  have hex : ∃ k : ℕ, (1 - 2 * α) * α ^ k ≤ r := by
    obtain ⟨k, hk⟩ := ((tendsto_order.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul (1 - 2 * α))).2 r
        (by simpa using hr0)).exists
    exact ⟨k, hk.le⟩
  set m := Nat.find hex with hm_eq
  have hm_spec : (1 - 2 * α) * α ^ m ≤ r := Nat.find_spec hex
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun h0 ↦ by
    rw [h0, pow_zero, mul_one] at hm_spec; linarith
  have hle : (1 - 2 * α) * α ^ (n + 1) ≤ r := by rwa [hn] at hm_spec
  have hlt : r < (1 - 2 * α) * α ^ n :=
    not_le.mp (Nat.find_min hex (by rw [← hm_eq, hn]; omega))
  let wl : List Bool := List.ofFn (fun i : Fin (n + 1) ↦ s i)
  have hsub : selfSimilarCantorEmbedding α ⁻¹'
      Metric.ball (selfSimilarCantorEmbedding α s) r ⊆ PiNat.wordCylinder wl := by
    intro t ht
    rw [mem_preimage, Metric.mem_ball, Real.dist_eq] at ht
    by_contra hnot
    rw [PiNat.mem_wordCylinder_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨k, hkl, htk⟩
    have hkn : k < n + 1 := by simpa [wl] using hkl
    have hwl_k : wl[k] = s k := by simp only [wl, List.getElem_ofFn]
    have hsk : s k ≠ t k := fun heq ↦ htk (heq.symm.trans hwl_k.symm)
    have hsep := selfSimilarCantorEmbedding_sep_of_ne_lt hα0 hα2 (s := s) (t := t) (n := n + 1)
      ⟨k, hkn, hsk⟩
    rw [Nat.add_sub_cancel, abs_sub_comm] at hsep
    linarith
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  have hp_pos : (0 : ℝ) < p := NNReal.coe_pos.mpr hp0
  have hp_lt : (p : ℝ) < 1 := NNReal.coe_lt_one.mpr hp1
  have hq_pos : 0 < q := lt_max_of_lt_left hp_pos
  have hq_lt : q < 1 := max_lt hp_lt (by linarith)
  let d : ℝ := Real.log q / Real.log α
  have hlogα_neg : Real.log α < 0 := Real.log_neg hα0 hα1
  have hd_pos : 0 < d := div_pos_of_neg_of_neg (Real.log_neg hq_pos hq_lt) hlogα_neg
  have hαd : α ^ d = q := by
    rw [Real.rpow_def_of_pos hα0]
    have harg : Real.log α * d = Real.log q := by
      dsimp only [d]; field_simp [hlogα_neg.ne]
    rw [harg, Real.exp_log hq_pos]
  have hq_pow : q ^ (n + 1) ≤ (1 - 2 * α) ^ (-d) * r ^ d := by
    have hpow_le : α ^ (n + 1) ≤ (1 - 2 * α)⁻¹ * r := by
      rwa [inv_mul_eq_div, le_div_iff₀' (by linarith)]
    calc q ^ (n + 1) = (α ^ d) ^ ((n + 1 : ℕ) : ℝ) := by rw [hαd, Real.rpow_natCast]
      _ = α ^ (d * ((n + 1 : ℕ) : ℝ)) := (Real.rpow_mul hα0.le d _).symm
      _ = α ^ (((n + 1 : ℕ) : ℝ) * d) := by rw [mul_comm]
      _ = (α ^ (n + 1)) ^ d := by rw [Real.rpow_mul hα0.le, Real.rpow_natCast]
      _ ≤ ((1 - 2 * α)⁻¹ * r) ^ d := Real.rpow_le_rpow (by positivity) hpow_le hd_pos.le
      _ = (1 - 2 * α) ^ (-d) * r ^ d := by
          rw [Real.mul_rpow (inv_nonneg.mpr (by linarith)) hr0.le, Real.inv_rpow (by linarith),
            Real.rpow_neg (by linarith)]
  rw [selfSimilarCantorMeasure_def,
    Measure.map_apply (measurable_selfSimilarCantorEmbedding hα0.le hα1) measurableSet_ball]
  calc MeasureTheory.cantorBernoulliMeasure p _
      ≤ MeasureTheory.cantorBernoulliMeasure p (PiNat.wordCylinder wl) := measure_mono hsub
    _ = ∏ i : Fin wl.length, if wl[i.1] then ((1 - p : ℝ≥0) : ℝ≥0∞) else (p : ℝ≥0∞) :=
        MeasureTheory.cantorBernoulliMeasure_wordCylinder hp1.le wl
    _ ≤ ∏ _ : Fin wl.length, ENNReal.ofReal q := Finset.prod_le_prod fun i _ ↦ by
        cases wl[i.1]
        · simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
        · simp only [↓reduceIte, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub hp1.le,
            NNReal.coe_one]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    _ = ENNReal.ofReal (q ^ (n + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, List.length_ofFn,
          ← ENNReal.ofReal_pow hq_pos.le]
    _ ≤ ENNReal.ofReal ((1 - 2 * α) ^ (-d) * r ^ d) := ENNReal.ofReal_le_ofReal hq_pow

/-- For every self-similar 1D zero-measure Cantor set `selfSimilarCantorSet α`
($0 < \alpha < 1/2$), every $(p, 1 - p)$-Bernoulli parameter $0 < p < 1$, every
$\zeta \in K_\alpha$, and every index $\gamma \in \mathbb{R}$, `selfSimilarCantorMeasure α p` is
**not** regularly varying at $\zeta$ with index $\gamma$. -/
theorem not_isRegularlyVaryingMeasureAt_selfSimilarCantorMeasure {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 1 / 2) {p : ℝ≥0} (hp0 : 0 < p) (hp1 : p < 1)
    {ζ : ℝ} (hζ : ζ ∈ selfSimilarCantorSet α) (γ : ℝ) :
    ¬ IsRegularlyVaryingMeasureAt (selfSimilarCantorMeasure α p) ζ γ := by
  classical
  intro hrv
  have hα1 : α < 1 := by linarith
  let b : ℝ := 1 - (1 - 2 * α) ^ 2 * α / (8 * (1 - α))
  have hb_lt1 : b < 1 := by
    dsimp only [b]
    have : 0 < (1 - 2 * α) ^ 2 * α / (8 * (1 - α)) :=
      div_pos (mul_pos (sq_pos_of_pos (by linarith)) hα0) (by linarith)
    linarith
  have hb_pos : 0 < b := by
    dsimp only [b]
    have hnum : (1 - 2 * α) ^ 2 * α < 8 * (1 - α) := by nlinarith
    have hdiv : (1 - 2 * α) ^ 2 * α / (8 * (1 - α)) < 1 :=
      (div_lt_one (by linarith)).mpr hnum
    linarith
  choose rSeq hr_lo hr_hi hr_inter using
    fun N : ℕ ↦ exists_twoSided_gap_radii_selfSimilarCantorSet hα0 hα2 hζ N
  have hr_pos : ∀ N : ℕ, 0 < rSeq N := fun N ↦
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)) (hr_lo N)
  have hr_tendsto : Tendsto rSeq atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ mem_Ioi.mpr (hr_pos N)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul (1 - α))
      (Eventually.of_forall fun N ↦ (hr_pos N).le) (Eventually.of_forall hr_hi)
  have hlim := (hrv.2 b hb_pos hb_lt1.le).comp hr_tendsto
  have hconst : (fun N : ℕ ↦
      (selfSimilarCantorMeasure α p).real (Metric.ball ζ (b * rSeq N)) /
        (selfSimilarCantorMeasure α p).real (Metric.ball ζ (rSeq N))) = fun _ ↦ 1 := by
    ext N
    have hpre : selfSimilarCantorEmbedding α ⁻¹' Metric.ball ζ (b * rSeq N) =
        selfSimilarCantorEmbedding α ⁻¹' Metric.ball ζ (rSeq N) := by
      ext t
      have htK : selfSimilarCantorEmbedding α t ∈ selfSimilarCantorSet α := ⟨t, rfl⟩
      exact ⟨fun ht ↦ ((Set.ext_iff.mp (hr_inter N) _).mp ⟨htK, ht⟩).2,
        fun ht ↦ ((Set.ext_iff.mp (hr_inter N) _).mpr ⟨htK, ht⟩).2⟩
    have heq : selfSimilarCantorMeasure α p (Metric.ball ζ (b * rSeq N)) =
        selfSimilarCantorMeasure α p (Metric.ball ζ (rSeq N)) := by
      rw [selfSimilarCantorMeasure_def,
        Measure.map_apply (measurable_selfSimilarCantorEmbedding hα0.le hα1) measurableSet_ball,
        Measure.map_apply (measurable_selfSimilarCantorEmbedding hα0.le hα1) measurableSet_ball,
        hpre]
    have hm_pos := selfSimilarCantorMeasure_ball_pos hα0 hα2 hp0 hp1 hζ (hr_pos N)
    rw [Measure.real, Measure.real, heq]
    exact div_self hm_pos.ne'
  change Tendsto (fun N : ℕ ↦
      (selfSimilarCantorMeasure α p).real (Metric.ball ζ (b * rSeq N)) /
        (selfSimilarCantorMeasure α p).real (Metric.ball ζ (rSeq N)))
      atTop (𝓝 (b ^ γ)) at hlim
  rw [hconst] at hlim
  have hpow1 : b ^ γ = 1 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hγ0 : γ = 0 := by
    have hlog := congrArg Real.log hpow1
    rw [Real.log_rpow hb_pos, Real.log_one] at hlog
    exact mul_eq_zero.mp hlog |>.resolve_right (Real.log_neg hb_pos hb_lt1).ne
  have hlowdim0 : lowerLocalDim (selfSimilarCantorMeasure α p) ζ = (0 : EReal) := by
    rw [← EReal.coe_zero, ← hγ0]
    exact lowerLocalDim_eq_of_hasLocalDimensionAt
      (hasLocalDimensionAt_of_isRegularlyVaryingMeasureAt hrv)
  let q : ℝ := max (p : ℝ) (1 - (p : ℝ))
  have hq_pos : 0 < q := lt_max_of_lt_left (NNReal.coe_pos.mpr hp0)
  have hq_lt : q < 1 :=
    max_lt (NNReal.coe_lt_one.mpr hp1) (by linarith [NNReal.coe_pos.mpr hp0])
  let d : ℝ := Real.log q / Real.log α
  have hd_pos : 0 < d :=
    div_pos_of_neg_of_neg (Real.log_neg hq_pos hq_lt) (Real.log_neg hα0 hα1)
  have hd_le : (d : EReal) ≤ lowerLocalDim (selfSimilarCantorMeasure α p) ζ :=
    le_lowerLocalDim_of_eventually_measure_ball_le_mul
      (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < 1 - 2 * α) (-d)) <| by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 - 2 * α)] with r ⟨hr0, hr1⟩
        exact selfSimilarCantorMeasure_ball_le_rpow hα0 hα2 hp0 hp1 hζ hr0 hr1
  rw [hlowdim0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hd_le
  linarith

end SelfSimilarCantorNonRV

end

end Papers.arxiv_2411_14297
