module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.StructureTheorem
public import Papers.arxiv_2405_13914.TriangleMatchingCLT

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Central Limit Theorem for `χ(G(n, p))` and Joint Non-Vacuity on `witnessDenseProb`

This module combines the optimal coloring structure theorem (`StructureTheorem`) with the
maximum triangle-matching central limit theorem (`TriangleMatchingCLT`) to establish asymptotic
normality and exact variance order (`arXiv:2405.13914v1`) for the chromatic number of
`G(Fin n, p n)` throughout `n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, together with a joint intended-domain
non-vacuity witness on `witnessDenseProb` (`p(n) = 1 - n^{-4/5}`):

1. **Second-moment control of the chromatic approximation error**:
   vanishing second moment `𝔼[(cliqueNum 4 G)²] → 0` (`tendsto_integral_sq_cliqueNum_four_zero`)
   and uniform `L²` error bound `𝔼[(χ(G) - (n - s(Gᶜ)) / 2)²] ≤ 1` eventually
   (`eventually_integral_sq_chromaticNum_sub_half_le_one`).
2. **Variance asymptotics of `χ(G(Fin n, p n))`**:
   asymptotic variance ratio `Var(χ(G(n, p))) / Var(s(G(n, 1 - p))) → 1 / 4`
   (`tendsto_variance_chromaticNum_div_maxTriangleMatchingSize`) and exact order
   `Var(χ(G(n, p))) = Θ(n³ (1 - p)³)` (`isTheta_variance_chromaticNum`).
3. **Central limit theorem for `χ(G(Fin n, p n))` and joint witness**:
   convergence in distribution of standardized `chromaticNum G` under `G(Fin n, p n)` to
   `gaussianReal 0 1` (`tendstoInDistribution_chromaticNum`,
   `tendstoInDistribution_chromaticNum_and_isTheta_variance`) and simultaneous unconditional
   instantiation of all main structural, concentration, anti-concentration, and central limit
   theorems on `witnessDenseProb` (`joint_main_results_witnessDenseProb`).

## Main declarations

- `Papers.«arxiv-2405.13914».tendsto_integral_sq_cliqueNum_four_zero`,
  `Papers.«arxiv-2405.13914».eventually_integral_sq_chromaticNum_sub_half_le_one`
- `Papers.«arxiv-2405.13914».tendsto_variance_chromaticNum_div_maxTriangleMatchingSize`,
  `Papers.«arxiv-2405.13914».isTheta_variance_chromaticNum`
- `Papers.«arxiv-2405.13914».tendstoInDistribution_chromaticNum`,
  `Papers.«arxiv-2405.13914».tendstoInDistribution_chromaticNum_and_isTheta_variance`
- `Papers.«arxiv-2405.13914».joint_main_results_witnessDenseProb`

## Source correspondence

- Section 1 (`\label{chi:CLT}`, `\label{main1}`, `\label{main2}`, `\label{structure}`):
  `tendstoInDistribution_chromaticNum`, `isTheta_variance_chromaticNum`,
  `tendstoInDistribution_chromaticNum_and_isTheta_variance`,
  `joint_main_results_witnessDenseProb`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Second-moment control of the chromatic approximation error -/

/-- If `f =o[atTop] n^{-7/9}`, then `f =o[atTop] n^{-2/3}`. -/
theorem isLittleO_rpow_neg_two_thirds_of_seven_ninths {f : ℕ → ℝ}
    (hf : f =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    f =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
  refine hf.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact Real.rpow_le_rpow_of_exponent_le hn_one (by norm_num)

private lemma clt_symm_regime {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    ((fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (σ (p n) : ℝ))) ∧
      ((fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (σ (p n) : ℝ))) ∧
      ((fun n : ℕ ↦ (σ (p n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) ∧
      ((fun n : ℕ ↦ (σ (p n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) := by
  have hlo_q : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (σ (p n) : ℝ)) := by
    simpa using hlo
  have hhi_q : (fun n : ℕ ↦ (σ (p n) : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))) := by
    simpa using hhi
  exact ⟨inv_isLittleO_of_inv_mul_log_isLittleO hlo_q, hlo_q, hhi_q,
    isLittleO_rpow_neg_two_thirds_of_seven_ninths hhi_q⟩

/-- Vanishing second moment `𝔼[(cliqueNum 4 G)²] → 0` in `G(Fin n, q n)` when `q ≪ n^{-2/3}`. -/
theorem tendsto_integral_sq_cliqueNum_four_zero {q : ℕ → unitInterval}
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    Tendsto (fun n : ℕ ↦ ∫ G : SimpleGraph (Fin n), ((cliqueNum 4 G : ℝ) ^ 2) ∂G(Fin n, q n))
      atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (2 / 3 : ℝ) * (q n : ℝ)
  have hu_lim : Tendsto u atTop (𝓝 0) := by
    refine hhi.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n), neg_neg, mul_comm]
  have hpoly_lim : Tendsto (fun n : ℕ ↦ 5 * u n ^ 12 + 10 * u n ^ 9 + u n ^ 6) atTop (𝓝 0) := by
    have h12 : Tendsto (fun n : ℕ ↦ 5 * u n ^ 12) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (5 : ℝ))).mul (hu_lim.pow 12)
    have h9 : Tendsto (fun n : ℕ ↦ 10 * u n ^ 9) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (10 : ℝ))).mul (hu_lim.pow 9)
    have h6 : Tendsto (fun n : ℕ ↦ u n ^ 6) atTop (𝓝 0) := by simpa using hu_lim.pow 6
    simpa using (h12.add h9).add h6
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_ hpoly_lim
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  have hu6 : u n ^ 6 = (n : ℝ) ^ 4 * (q n : ℝ) ^ 6 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (2 / 3 : ℝ) * ((6 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hu9 : u n ^ 9 = (n : ℝ) ^ 6 * (q n : ℝ) ^ 9 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (2 / 3 : ℝ) * ((9 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hu12 : u n ^ 12 = (n : ℝ) ^ 8 * (q n : ℝ) ^ 12 := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (2 / 3 : ℝ) * ((12 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have ht2 : (n : ℝ) ^ 7 * (q n : ℝ) ^ 12 ≤ (n : ℝ) ^ 8 * (q n : ℝ) ^ 12 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn_one (by decide)) (by positivity)
  have ht3 : (n : ℝ) ^ 6 * (q n : ℝ) ^ 11 ≤ (n : ℝ) ^ 6 * (q n : ℝ) ^ 9 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq_nn (q n).2.2 (by decide)) (by positivity)
  have ht4 : (n : ℝ) ^ 5 * (q n : ℝ) ^ 9 ≤ (n : ℝ) ^ 6 * (q n : ℝ) ^ 9 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn_one (by decide)) (by positivity)
  have hmom := integral_sq_card_cliqueFinset_four_binomialRandom_le n (q n)
  rw [hu12, hu9, hu6]
  linarith

private lemma integral_compl_binomialRandom_clt {n : ℕ} (p : unitInterval)
    (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G : SimpleGraph (Fin n), f Gᶜ ∂G(Fin n, p) =
      ∫ H : SimpleGraph (Fin n), f H ∂G(Fin n, σ p) := by
  rw [← map_compl_binomialRandom (Fin n) p,
    integral_map SimpleGraph.measurable_compl.aemeasurable
      (measurable_of_fintype_simpleGraph f).aestronglyMeasurable]

/-- **`L²` approximation bound for `χ(G(n, p))`**: throughout `n⁻¹ log n ≪ 1 - p ≪ n^{-2/3}`,
eventually `𝔼[(χ(G(n, p)) - (n - s(G(n, p)ᶜ)) / 2)²] ≤ 1`. -/
theorem eventually_integral_sq_chromaticNum_sub_half_le_one {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∀ᶠ n : ℕ in atTop,
      ∫ G : SimpleGraph (Fin n),
        (((chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) ^ 2)
          ∂G(Fin n, p n) ≤ 1 := by
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  have hlo' : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)) := by
    simpa [q] using hlo
  have hhi' : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
    simpa [q] using hhi
  have hk4 := (tendsto_integral_sq_cliqueNum_four_zero hhi').eventually
    (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have hrem_decay : IsSuperpolyDecay (fun n : ℕ ↦ (n : ℝ) ^ 2 * (G(Fin n, q n)).real
      {H : SimpleGraph (Fin n) | ¬ HasNearPerfectMatching (remainderGraph H)}) := by
    simpa only [sq, mul_assoc] using
      ((isSuperpolyDecay_not_hasNearPerfectMatching_remainderGraph hlo'
        hhi').mul_natCast).mul_natCast
  have hrem := hrem_decay.tendsto_zero.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  filter_upwards [hk4, hrem] with n hk4_le hrem_le
  have hmap : ∫ G : SimpleGraph (Fin n),
        (((chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) ^ 2)
          ∂G(Fin n, p n) =
      ∫ H : SimpleGraph (Fin n),
        (((chromaticNum Hᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) ^ 2)
          ∂G(Fin n, q n) := by
    simpa [q, compl_compl] using integral_compl_binomialRandom_clt (p n)
      (fun H ↦ ((chromaticNum Hᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) ^ 2)
  rw [hmap]
  let B : Set (SimpleGraph (Fin n)) := {H | ¬ HasNearPerfectMatching (remainderGraph H)}
  have hpt : ∀ H : SimpleGraph (Fin n),
      ((chromaticNum Hᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) ^ 2 ≤
        (1 : ℝ) / 4 + 3 * (cliqueNum 4 H : ℝ) ^ 2 +
          B.indicator (fun _ ↦ 3 * (n : ℝ) ^ 2) H := fun H ↦ by
    have habs := abs_chromaticNum_compl_sub_le H
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have hk_le_sq : (cliqueNum 4 H : ℝ) ≤ (cliqueNum 4 H : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by decide) (cliqueNum 4 H)
    by_cases hH : H ∈ B
    · rw [Set.indicator_of_mem hH] at hsq ⊢
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
      nlinarith [sq_nonneg ((cliqueNum 4 H : ℝ) - (n : ℝ))]
    · rw [Set.indicator_of_notMem hH] at hsq ⊢
      nlinarith [sq_nonneg (cliqueNum 4 H : ℝ)]
  have hind_sq : ∫ H : SimpleGraph (Fin n), B.indicator (fun _ ↦ 3 * (n : ℝ) ^ 2) H ∂G(Fin n, q n) =
      3 * ((n : ℝ) ^ 2 * (G(Fin n, q n)).real B) := by
    rw [integral_indicator_const _ (Set.toFinite B).measurableSet, smul_eq_mul]
    ring
  calc
    ∫ H : SimpleGraph (Fin n),
        (((chromaticNum Hᶜ : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize H : ℝ)) / 2) ^ 2)
          ∂G(Fin n, q n)
      ≤ ∫ H : SimpleGraph (Fin n),
          ((1 : ℝ) / 4 + 3 * (cliqueNum 4 H : ℝ) ^ 2 +
            B.indicator (fun _ ↦ 3 * (n : ℝ) ^ 2) H) ∂G(Fin n, q n) :=
        integral_mono (integrable_binomialRandom_of_finite _ (q n))
          (integrable_binomialRandom_of_finite _ (q n)) hpt
    _ = (1 : ℝ) / 4 +
          3 * (∫ H : SimpleGraph (Fin n), ((cliqueNum 4 H : ℝ) ^ 2) ∂G(Fin n, q n)) +
          3 * ((n : ℝ) ^ 2 * (G(Fin n, q n)).real B) := by
        rw [integral_add (integrable_binomialRandom_of_finite _ (q n))
            (integrable_binomialRandom_of_finite _ (q n)),
          integral_add (integrable_const _)
            ((integrable_binomialRandom_of_finite _ (q n)).const_mul 3),
          integral_const, probReal_univ, one_smul, integral_const_mul, hind_sq]
    _ ≤ 1 := by linarith

/-! ### 2. Variance asymptotics of `χ(G(n, p))` -/

private lemma variance_half_sub_compl_binomialRandom (n : ℕ) (p : unitInterval) :
    Var[fun G : SimpleGraph (Fin n) ↦
      ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2; G(Fin n, p)] =
      (1 / 4 : ℝ) *
        Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, σ p)] := by
  let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2
  let s : SimpleGraph (Fin n) → ℝ := fun H ↦ (maxTriangleMatchingSize H : ℝ)
  rw [variance_eq_sub (memLp_binomialRandom_of_finite Y 2 p),
    variance_eq_sub (memLp_binomialRandom_of_finite s 2 (σ p))]
  have hY2 : ∫ G, (Y ^ 2) G ∂G(Fin n, p) =
      ∫ H, (((n : ℝ) - s H) / 2) ^ 2 ∂G(Fin n, σ p) :=
    integral_compl_binomialRandom_clt p (fun H ↦ (((n : ℝ) - s H) / 2) ^ 2)
  have hY1 : ∫ G, Y G ∂G(Fin n, p) = ∫ H, ((n : ℝ) - s H) / 2 ∂G(Fin n, σ p) :=
    integral_compl_binomialRandom_clt p (fun H ↦ ((n : ℝ) - s H) / 2)
  have hexp2 : (fun H : SimpleGraph (Fin n) ↦ (((n : ℝ) - s H) / 2) ^ 2) =
      fun H ↦ ((n : ℝ) ^ 2 / 4 - ((n : ℝ) / 2) * s H) + (1 / 4 : ℝ) * (s ^ 2) H := by
    ext H; simp only [Pi.pow_apply]; ring
  have hexp1 : (fun H : SimpleGraph (Fin n) ↦ ((n : ℝ) - s H) / 2) =
      fun H ↦ (n : ℝ) / 2 - (1 / 2 : ℝ) * s H := by ext H; ring
  rw [hY2, hY1, hexp2, hexp1,
    integral_add (integrable_binomialRandom_of_finite _ (σ p))
      (integrable_binomialRandom_of_finite _ (σ p)),
    integral_sub (integrable_const _) ((integrable_binomialRandom_of_finite s (σ p)).const_mul _),
    integral_sub (integrable_const _) ((integrable_binomialRandom_of_finite s (σ p)).const_mul _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma abs_cov_le_sqrt_var_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ] * Var[Y; μ]) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Var[X; μ] + 2 * t * cov[X, Y; μ] + Var[Y; μ] := fun t ↦ by
    have hnn : 0 ≤ Var[fun ω ↦ t * X ω + Y ω; μ] := variance_nonneg _ μ
    rw [variance_fun_add (hX.const_mul t) hY, variance_const_mul, covariance_const_mul_left] at hnn
    linarith
  have hvX : 0 ≤ Var[X; μ] := variance_nonneg X μ
  have hsq : cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
    rcases eq_or_lt_of_le hvX with hv0 | hv_pos
    · by_contra! hgt
      rw [← hv0, zero_mul] at hgt
      have hne : cov[X, Y; μ] ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hgt; linarith
      let t : ℝ := -(Var[Y; μ] + 1) / (2 * cov[X, Y; μ])
      have hq := hquad t
      rw [← hv0, mul_zero, zero_add] at hq
      have hmul : 2 * t * cov[X, Y; μ] = -(Var[Y; μ] + 1) := by dsimp [t]; field_simp [hne]
      linarith
    · have hq := hquad (-cov[X, Y; μ] / Var[X; μ])
      have hmul := mul_le_mul_of_nonneg_left hq hv_pos.le
      rw [mul_zero] at hmul
      have hident : Var[X; μ] * ((-cov[X, Y; μ] / Var[X; μ]) ^ 2 * Var[X; μ] +
          2 * (-cov[X, Y; μ] / Var[X; μ]) * cov[X, Y; μ] + Var[Y; μ]) =
          Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by field_simp [hv_pos.ne']; ring
      linarith
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma tendsto_atTop_of_isTheta_cube {f : ℕ → ℝ} {q : ℕ → unitInterval}
    (hf_nn : ∀ n, 0 ≤ f n)
    (hinv : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hth : f =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3)) :
    Tendsto f atTop atTop := by
  have hn3q3 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) atTop atTop := by
    simpa only [Function.comp_def, mul_pow] using
      (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (tendsto_mul_atTop_of_inv_isLittleO hinv)
  obtain ⟨c, hc, hbd⟩ := hth.isBigO_symm.exists_pos
  refine tendsto_atTop_mono' atTop ?_ (hn3q3.const_mul_atTop (inv_pos.mpr hc))
  filter_upwards [hbd.bound] with n hn
  have hq_nn : 0 ≤ (q n : ℝ) := (q n).2.1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hf_nn n)] at hn
  exact (inv_mul_le_iff₀ hc).mpr (by linarith)

/-- **Asymptotic variance ratio `Var(χ(G(n, p))) / Var(s(G(n, 1 - p))) → 1 / 4`**: when
`n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, the variance of `chromaticNum G` in `G(Fin n, p n)` is
asymptotically `(1 / 4 + o(1))` times the variance of `maxTriangleMatchingSize` in
`G(Fin n, σ (p n))`. -/
theorem tendsto_variance_chromaticNum_div_maxTriangleMatchingSize {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    Tendsto (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)] /
        Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, σ (p n))])
      atTop (𝓝 (1 / 4)) := by
  obtain ⟨hinv_q, _, hhi79_q, _⟩ := clt_symm_regime hlo hhi
  have hhi23 : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) :=
    isLittleO_rpow_neg_two_thirds_of_seven_ninths hhi
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  let vs : ℕ → ℝ := fun n ↦
    Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, q n)]
  let vy : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦
      ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2; G(Fin n, p n)]
  let ve : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦
      (chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2; G(Fin n, p n)]
  let vχ : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)]
  have hvs_top : Tendsto vs atTop atTop :=
    tendsto_atTop_of_isTheta_cube (fun _ ↦ variance_nonneg _ _) hinv_q
      (isTheta_variance_maxTriangleMatchingSize hinv_q hhi79_q)
  have hvy_top : Tendsto vy atTop atTop := by
    have heq : vy = fun n ↦ (1 / 4 : ℝ) * vs n := funext fun n ↦
      variance_half_sub_compl_binomialRandom n (p n)
    rw [heq]
    exact hvs_top.const_mul_atTop (by positivity)
  have hve_le_one : ∀ᶠ n : ℕ in atTop, ve n ≤ 1 := by
    filter_upwards [eventually_integral_sq_chromaticNum_sub_half_le_one hlo hhi23] with n hsq
    let E : SimpleGraph (Fin n) → ℝ := fun G ↦
      (chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2
    have hsub := variance_eq_sub (memLp_binomialRandom_of_finite E 2 (p n))
    have hle1 : ve n ≤ ∫ G, (E G) ^ 2 ∂G(Fin n, p n) := by
      change Var[E; G(Fin n, p n)] ≤ _
      rw [hsub]
      simpa [Pi.pow_apply] using sub_le_self (∫ G, (E ^ 2) G ∂G(Fin n, p n)) (sq_nonneg _)
    exact hle1.trans hsq
  have hratio_ve : Tendsto (fun n : ℕ ↦ ve n / vy n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hvy_top)
    · filter_upwards [hvy_top.eventually_gt_atTop 0] with n hvy_pos
      exact div_nonneg (variance_nonneg _ _) hvy_pos.le
    · filter_upwards [hve_le_one, hvy_top.eventually_gt_atTop 0] with n hve1 hvy_pos
      simpa only [Function.comp_apply, one_div] using div_le_div_of_nonneg_right hve1 hvy_pos.le
  have hsqrt_ve : Tendsto (fun n : ℕ ↦ √(ve n / vy n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hratio_ve.sqrt
  have hv_ratio : Tendsto (fun n : ℕ ↦ vχ n / vy n) atTop (𝓝 1) := by
    have hdiff : Tendsto (fun n : ℕ ↦ vχ n / vy n - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hratio_ve.add (hsqrt_ve.const_mul 2))
      filter_upwards [hvy_top.eventually_gt_atTop 0] with n hvy_pos
      let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2
      let E : SimpleGraph (Fin n) → ℝ := fun G ↦ (chromaticNum G : ℝ) - Y G
      have hYLp : MemLp Y 2 G(Fin n, p n) := memLp_binomialRandom_of_finite Y 2 (p n)
      have hELp : MemLp E 2 G(Fin n, p n) := memLp_binomialRandom_of_finite E 2 (p n)
      have hvχ_eq : vχ n = vy n + 2 * cov[Y, E; G(Fin n, p n)] + ve n := by
        have hsum : (fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ)) = fun G ↦ Y G + E G := by
          ext G; dsimp [Y, E]; ring
        change Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)] = _
        rw [hsum]
        exact variance_fun_add hYLp hELp
      have hcs : |cov[Y, E; G(Fin n, p n)]| ≤ √(vy n * ve n) := abs_cov_le_sqrt_var_mul hYLp hELp
      have hdiv_eq : vχ n / vy n - 1 = (ve n + 2 * cov[Y, E; G(Fin n, p n)]) / vy n := by
        rw [hvχ_eq]; field_simp [hvy_pos.ne']; ring
      rw [Real.norm_eq_abs, hdiv_eq, abs_div, abs_of_pos hvy_pos]
      have hnum_le : |ve n + 2 * cov[Y, E; G(Fin n, p n)]| ≤ ve n + 2 * √(vy n * ve n) := by
        calc
          |ve n + 2 * cov[Y, E; G(Fin n, p n)]|
            ≤ |ve n| + |2 * cov[Y, E; G(Fin n, p n)]| := abs_add_le _ _
          _ = ve n + 2 * |cov[Y, E; G(Fin n, p n)]| := by
              rw [abs_of_nonneg (variance_nonneg _ _), abs_mul, abs_of_pos zero_lt_two]
          _ ≤ ve n + 2 * √(vy n * ve n) := by linarith
      have hsqrt_pos : 0 < √(vy n) := Real.sqrt_pos.mpr hvy_pos
      have hsqrt_ratio : √(vy n * ve n) / vy n = √(ve n / vy n) := by
        calc
          √(vy n * ve n) / vy n
            = (√(vy n) * √(ve n)) / (√(vy n) * √(vy n)) := by
                rw [Real.sqrt_mul hvy_pos.le, Real.mul_self_sqrt hvy_pos.le]
          _ = √(ve n) / √(vy n) := mul_div_mul_left _ _ hsqrt_pos.ne'
          _ = √(ve n / vy n) := (Real.sqrt_div (variance_nonneg _ _) (vy n)).symm
      calc
        |ve n + 2 * cov[Y, E; G(Fin n, p n)]| / vy n
          ≤ (ve n + 2 * √(vy n * ve n)) / vy n := div_le_div_of_nonneg_right hnum_le hvy_pos.le
        _ = ve n / vy n + 2 * √(ve n / vy n) := by rw [add_div, mul_div_assoc, hsqrt_ratio]
    simpa using hdiff.add_const (1 : ℝ)
  have hm := hv_ratio.const_mul (1 / 4 : ℝ)
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [hvs_top.eventually_gt_atTop 0] with n hvs_pos
  have hvy_eq : vy n = (1 / 4 : ℝ) * vs n := variance_half_sub_compl_binomialRandom n (p n)
  dsimp only [vχ, vs, q] at hvy_eq hvs_pos ⊢
  rw [hvy_eq]
  field_simp [hvs_pos.ne']

/-- **Exact variance order `Var(χ(G(n, p))) = Θ(n³ (1 - p)³)`**: throughout
`n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, the variance of `chromaticNum G` in `G(Fin n, p n)` has exact
asymptotic order `Θ(n ^ 3 * (1 - p) ^ 3)`. -/
theorem isTheta_variance_chromaticNum {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)])
      =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 - (p n : ℝ)) ^ 3) := by
  obtain ⟨hinv_q, _, hhi79_q, _⟩ := clt_symm_regime hlo hhi
  have hvs_theta : (fun n : ℕ ↦
      Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, σ (p n))])
        =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 - (p n : ℝ)) ^ 3) := by
    simpa using isTheta_variance_maxTriangleMatchingSize hinv_q hhi79_q
  have hvs_pos : ∀ᶠ n : ℕ in atTop,
      0 < Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, σ (p n))] :=
    (tendsto_atTop_of_isTheta_cube (fun _ ↦ variance_nonneg _ _) hinv_q
      (isTheta_variance_maxTriangleMatchingSize hinv_q hhi79_q)).eventually_gt_atTop 0
  have hrat := tendsto_variance_chromaticNum_div_maxTriangleMatchingSize hlo hhi
  have hrat_theta : (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)])
        =Θ[atTop] (fun n : ℕ ↦ Var[fun H : SimpleGraph (Fin n) ↦
          (maxTriangleMatchingSize H : ℝ); G(Fin n, σ (p n))]) := by
    refine ⟨Asymptotics.IsBigO.of_bound (1 / 2) ?_, Asymptotics.IsBigO.of_bound 8 ?_⟩
    · filter_upwards [hrat.eventually (gt_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)),
        hvs_pos] with n hn hv2_pos
      rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg hv2_pos.le]
      exact le_of_lt ((div_lt_iff₀ hv2_pos).mp hn)
    · filter_upwards [hrat.eventually (lt_mem_nhds (by norm_num : (1 / 8 : ℝ) < 1 / 4)),
        hvs_pos] with n hn hv2_pos
      rw [Real.norm_of_nonneg hv2_pos.le, Real.norm_of_nonneg (variance_nonneg _ _)]
      have hlt := (lt_div_iff₀ hv2_pos).mp hn
      linarith
  exact hrat_theta.trans hvs_theta

/-! ### 3. Central limit theorem for `χ(G(n, p))` and joint witness on `witnessDenseProb` -/

/-- **Central Limit Theorem for the Chromatic Number of Very Dense Random Graphs**: for any
`p : ℕ → unitInterval` satisfying `n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, the standardized chromatic
number `(χ(G) - 𝔼[χ(G)]) / √Var(χ(G))` under `G(Fin n, p n)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_chromaticNum {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (chromaticNum G' : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  obtain ⟨hinv_q, _, hhi79_q, _⟩ := clt_symm_regime hlo hhi
  have hhi23 : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) :=
    isLittleO_rpow_neg_two_thirds_of_seven_ninths hhi
  let q : ℕ → unitInterval := fun n ↦ σ (p n)
  let sStar : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n H ↦
    ((maxTriangleMatchingSize H : ℝ) -
      ∫ H', (maxTriangleMatchingSize H' : ℝ) ∂G(Fin n, q n)) /
        √(Var[fun H' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H' : ℝ); G(Fin n, q n)])
  let yStar : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦ -(sStar n Gᶜ)
  let χStar : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦
    ((chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)) /
      √(Var[fun G' : SimpleGraph (Fin n) ↦ (chromaticNum G' : ℝ); G(Fin n, p n)])
  have hZ_neg : HasLaw (-Z) (gaussianReal 0 1) P' := by
    simpa using ProbabilityTheory.gaussianReal_neg hZ
  have hs_clt := tendstoInDistribution_maxTriangleMatchingSize hinv_q hhi79_q hZ_neg
  have hneg_s_clt : TendstoInDistribution (fun n H ↦ -(sStar n H)) atTop Z
      (fun n ↦ G(Fin n, q n)) P' := by
    have hc := hs_clt.continuous_comp continuous_neg
    have hZ_eq : (Neg.neg ∘ (-Z)) = Z := by ext ω; simp
    simpa only [Function.comp_def, neg_neg] using (hZ_eq ▸ hc)
  have hy_clt : TendstoInDistribution yStar atTop Z (fun n ↦ G(Fin n, p n)) P' :=
    { forall_aemeasurable := fun n ↦ (measurable_of_fintype_simpleGraph (yStar n)).aemeasurable
      aemeasurable_limit := hZ.aemeasurable
      tendsto := hneg_s_clt.tendsto.congr fun n ↦ by
        ext1
        dsimp only [ProbabilityMeasure.coe_mk, yStar]
        have hcomp : (fun G : SimpleGraph (Fin n) ↦ -(sStar n Gᶜ)) =
            (fun H : SimpleGraph (Fin n) ↦ -(sStar n H)) ∘
              (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) := rfl
        rw [hcomp, ← Measure.map_map (measurable_of_fintype_simpleGraph _)
          SimpleGraph.measurable_compl, map_compl_binomialRandom, show σ (p n) = q n from rfl] }
  let a : ℕ → ℝ := fun n ↦
    √(Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, q n)] /
      (4 * Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)]))
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hrat := tendsto_variance_chromaticNum_div_maxTriangleMatchingSize hlo hhi
    have hinv := hrat.inv₀ (by norm_num : (1 / 4 : ℝ) ≠ 0)
    have hdiv4 := hinv.div_const (4 : ℝ)
    have hval : (1 / 4 : ℝ)⁻¹ / 4 = 1 := by norm_num
    rw [hval] at hdiv4
    have hsqrt := hdiv4.sqrt
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun n ↦ by
      dsimp only [a, q]
      congr 1
      rw [inv_div, div_div, mul_comm _ (4 : ℝ)]
  have ha_y_clt : TendstoInDistribution (fun n G ↦ a n * yStar n G) atTop Z
      (fun n ↦ G(Fin n, p n)) P' := by
    simpa only [one_mul] using
      hy_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
        (W := fun n (_ : SimpleGraph (Fin n)) ↦ a n) (c := (1 : ℝ))
        (g := fun r : ℝ × ℝ ↦ r.2 * r.1) (continuous_snd.mul continuous_fst)
        (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ha_lim.eventually (Metric.ball_mem_nhds 1 hε)] with n hn
          rw [Set.eq_empty_of_forall_notMem (s := {G : SimpleGraph (Fin n) | ε ≤ dist (a n) 1})
            fun _ hge ↦ not_lt_of_ge hge hn, measureReal_empty]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge ha_y_clt
    (fun n ↦ (measurable_of_fintype_simpleGraph (χStar n)).aemeasurable) fun ε hε ↦ ?_
  have hvχ_top : Tendsto (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)]) atTop atTop :=
    tendsto_atTop_of_isTheta_cube (q := q) (fun _ ↦ variance_nonneg _ _) hinv_q
      (by simpa [q] using isTheta_variance_chromaticNum hlo hhi)
  have hvs_pos : ∀ᶠ n : ℕ in atTop,
      0 < Var[fun H : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H : ℝ); G(Fin n, q n)] :=
    (tendsto_atTop_of_isTheta_cube (fun _ ↦ variance_nonneg _ _) hinv_q
      (isTheta_variance_maxTriangleMatchingSize hinv_q hhi79_q)).eventually_gt_atTop 0
  have hgood_whp := whp_cliqueFree_four_and_hasNearPerfectMatching_compl hlo hhi23
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hgood_whp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hgood_whp
  filter_upwards [hvχ_top.eventually_gt_atTop ((4 / ε) ^ 2), hvs_pos,
    eventually_abs_integral_chromaticNum_sub_half_le_one hlo hhi23] with n hvχ_gt hvs_gt hmean
  refine measureReal_mono (fun G hG hgood ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq, Real.dist_eq] at hG
  set vχ := Var[fun G' : SimpleGraph (Fin n) ↦ (chromaticNum G' : ℝ); G(Fin n, p n)]
  set vs := Var[fun H' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize H' : ℝ); G(Fin n, q n)]
  set μχ := ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)
  set μs := ∫ H', (maxTriangleMatchingSize H' : ℝ) ∂G(Fin n, q n)
  have hvχ_pos : 0 < vχ := (sq_pos_of_pos (by positivity : 0 < 4 / ε)).trans hvχ_gt
  have hsqrt_vχ : 4 / ε < √vχ :=
    (Real.sqrt_sq (by positivity : 0 ≤ 4 / ε)).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) hvχ_gt)
  have hsqrt_vs_pos : 0 < √vs := Real.sqrt_pos.mpr hvs_gt
  have hsqrt_vχ_pos : 0 < √vχ := Real.sqrt_pos.mpr hvχ_pos
  have hay_eq : a n * yStar n G =
      ((((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) - (((n : ℝ) - μs) / 2)) / √vχ := by
    have ha_rw : a n = √vs / (2 * √vχ) := by
      dsimp only [a]
      have hsqrt4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.sqrt_div hvs_gt.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
    dsimp only [yStar, sStar]
    change a n * -(((maxTriangleMatchingSize Gᶜ : ℝ) - μs) / √vs) = _
    rw [ha_rw]
    field_simp [hsqrt_vs_pos.ne', hsqrt_vχ_pos.ne']
    ring
  have hdiff_eq : χStar n G - a n * yStar n G =
      (((chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) -
        (μχ - ((n : ℝ) - μs) / 2)) / √vχ := by
    rw [hay_eq]
    dsimp only [χStar]
    change ((chromaticNum G : ℝ) - μχ) / √vχ - _ = _
    field_simp [hsqrt_vχ_pos.ne']
    ring
  have herr := chromaticNum_sub_half_mem_Icc_of_good hgood.1 hgood.2
  rw [Set.mem_Icc] at herr
  have hmean' : |μχ - ((n : ℝ) - μs) / 2| ≤ 1 := hmean
  rw [abs_le] at hmean'
  have hnum_le :
      |((chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) -
        (μχ - ((n : ℝ) - μs) / 2)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hquot_lt : |χStar n G - a n * yStar n G| < ε := by
    rw [hdiff_eq, abs_div, abs_of_pos hsqrt_vχ_pos]
    calc
      |((chromaticNum G : ℝ) - ((n : ℝ) - (maxTriangleMatchingSize Gᶜ : ℝ)) / 2) -
          (μχ - ((n : ℝ) - μs) / 2)| / √vχ
        ≤ 2 / √vχ := div_le_div_of_nonneg_right hnum_le hsqrt_vχ_pos.le
      _ < 2 / (4 / ε) := div_lt_div_of_pos_left zero_lt_two (by positivity) hsqrt_vχ
      _ = ε / 2 := by field_simp [hε.ne']; ring
      _ < ε := half_lt_self hε
  linarith

/-- **Central Limit Theorem and Variance Order for `χ(G(n, p))`**: when
`n⁻¹ log n ≪ 1 - p ≪ n^{-7/9}`, standardized `chromaticNum G` under `G(Fin n, p n)` converges in
distribution to `gaussianReal 0 1` and `Var(χ(G(n, p))) = Θ(n ^ 3 * (1 - p) ^ 3)`. -/
theorem tendstoInDistribution_chromaticNum_and_isTheta_variance {p : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ 1 - (p n : ℝ)))
    (hhi : (fun n : ℕ ↦ 1 - (p n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (chromaticNum G' : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P' ∧
    (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, p n)])
      =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 - (p n : ℝ)) ^ 3) :=
  ⟨tendstoInDistribution_chromaticNum hlo hhi hZ, isTheta_variance_chromaticNum hlo hhi⟩

/-- **Joint intended-domain non-vacuity witness on `witnessDenseProb` (`p(n) = 1 - n^{-4/5}`)**:
the explicit smooth dense probability sequence `witnessDenseProb` simultaneously satisfies
smoothness and the asymptotic density bounds `n⁻¹ log n ≪ 1 - p ≪ n^{-7/9} ≪ n^{-2/3}`, and
instantiates:
1. the remainder near-perfect matching structure theorem and exact `whp` chromatic formula;
2. `O(n^{3/2} (1 - p)^{3/2})` concentration around `𝔼[χ(G(n, p))]`;
3. anti-concentration on intervals of length `c n^{3/2} (1 - p)^{3/2}` for infinitely many `n`;
4. asymptotic normality of standardized `χ(G(n, p))` to `gaussianReal 0 1` and exact variance
   order `Θ(n³ (1 - p)³)`. -/
theorem joint_main_results_witnessDenseProb :
    IsSmoothProb (fun n ↦ σ (witnessDenseProb n)) ∧
    ((fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop]
      (fun n ↦ 1 - (witnessDenseProb n : ℝ))) ∧
    ((fun n : ℕ ↦ 1 - (witnessDenseProb n : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) ∧
    ((fun n : ℕ ↦ 1 - (witnessDenseProb n : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) ∧
    WhpBinomialRandom witnessProb (fun _ G ↦ HasNearPerfectMatching (remainderGraph G)) ∧
    WhpBinomialRandom witnessDenseProb (fun n G ↦ G.chromaticNumber =
      (⌈(3 * (n : ℝ) - (#(maxTriangleMatchingVerts Gᶜ) : ℝ)) / 6⌉₊ : ℕ∞)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (G(Fin n, witnessDenseProb n)).real {G : SimpleGraph (Fin n) |
        C * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (witnessDenseProb n : ℝ)) ^ ((3 : ℝ) / 2) ≤
          |(chromaticNum G : ℝ) -
            ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, witnessDenseProb n)|} ≤ ε) ∧
    (∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      ∀ a b : ℝ,
        b - a ≤ c * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 - (witnessDenseProb n : ℝ)) ^ ((3 : ℝ) / 2) →
          (G(Fin n, witnessDenseProb n)).real
            {G : SimpleGraph (Fin n) | (chromaticNum G : ℝ) ∈ Set.Icc a b} ≤ 1 - ε) ∧
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((chromaticNum G : ℝ) - ∫ G', (chromaticNum G' : ℝ) ∂G(Fin n, witnessDenseProb n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦
            (chromaticNum G' : ℝ); G(Fin n, witnessDenseProb n)]))
      atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, witnessDenseProb n)) (gaussianReal 0 1) ∧
    ((fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (chromaticNum G : ℝ); G(Fin n, witnessDenseProb n)])
        =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (1 - (witnessDenseProb n : ℝ)) ^ 3)) := by
  have hsymm : (fun n ↦ σ (witnessDenseProb n)) = witnessProb := by
    ext n; simp [witnessDenseProb]
  have hcoe : (fun n : ℕ ↦ 1 - (witnessDenseProb n : ℝ)) = fun n ↦ (witnessProb n : ℝ) := by
    ext n; simp [witnessDenseProb]
  have hsmooth : IsSmoothProb (fun n ↦ σ (witnessDenseProb n)) := by
    rw [hsymm]; exact isSmoothProb_witnessProb
  have hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop]
      (fun n ↦ 1 - (witnessDenseProb n : ℝ)) := by
    rw [hcoe]; exact inv_mul_log_isLittleO_witnessProb
  have hhi79 : (fun n : ℕ ↦ 1 - (witnessDenseProb n : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))) := by
    rw [hcoe]; exact witnessProb_isLittleO_rpow_neg_seven_ninths
  have hhi23 : (fun n : ℕ ↦ 1 - (witnessDenseProb n : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) := by
    rw [hcoe]; exact witnessProb_isLittleO_rpow_neg_two_thirds
  refine ⟨hsmooth, hlo, hhi79, hhi23,
    whp_hasNearPerfectMatching_remainderGraph inv_mul_log_isLittleO_witnessProb
      witnessProb_isLittleO_rpow_neg_two_thirds,
    whp_chromaticNumber_eq_ceil_six hlo hhi23,
    fun _ hε ↦ chromaticNum_concentration hlo hhi23 hε,
    frequently_chromaticNum_not_concentrated hsmooth hlo hhi23,
    tendstoInDistribution_chromaticNum_and_isTheta_variance hlo hhi79 HasLaw.id⟩

end Papers.arxiv_2405_13914
