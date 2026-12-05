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

public import Papers.arxiv_2405_13914.InterTriangleMoments

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Moments.Covariance

/-!
# Central Limit Theorem for Maximum Triangle Matchings in Sparse Random Graphs

This module completes Section 5 (`\label{section*}`) and proves the central limit theorem for
maximum triangle matchings (`\label{thm:main*}`) of Zhifei Yan, *The chromatic number of very
dense random graphs* (`arXiv:2405.13914v1`), under standard Lean axioms:

1. **Proximity between triangle counts and maximum triangle matchings (`\label{lem:x(G)sims(G)}`,
   `\label{eq:xminuss}`, `\label{eq:Varx:Vars}`)**:
   for `n⁻¹ ≪ q ≪ n^{-7/9}`, high-probability proximity `|x(G) - s(G)| = o(n^{3/2} q^{3/2})` in
   both fixed-`δ` (`whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le`) and vanishing-sequence
   (`exists_whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le`) forms, asymptotic variance
   equivalence `Var(s(G)) / Var(x(G)) → 1`
   (`tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three`), and variance order
   `Var(s(G)) = Θ(n³ q³)` (`isTheta_variance_maxTriangleMatchingSize`).
2. **Standardized coupling and triangle-matching central limit theorem (`\label{thm:main*}`)**:
   high-probability coupling `s*(G) = (1 + o(1)) x*(G) + o(1)`
   (`whp_standardized_maxTriangleMatchingSize_sub_scale_mul_le`,
   `exists_whp_standardized_maxTriangleMatchingSize`), asymptotic normality of standardized
   `maxTriangleMatchingSize G` (`tendstoInDistribution_maxTriangleMatchingSize`,
   `tendstoInDistribution_maxTriangleMatchingSize_and_isTheta_variance`), and concrete
   intended-domain non-vacuity instantiation on `witnessProb` (`q(n) = n^{-4/5}`,
   `tendstoInDistribution_maxTriangleMatchingSize_witnessProb`).

## Main declarations

- `Papers.«arxiv-2405.13914».whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le`,
  `Papers.«arxiv-2405.13914».exists_whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le`
- `Papers.«arxiv-2405.13914».tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three`,
  `Papers.«arxiv-2405.13914».isTheta_variance_maxTriangleMatchingSize`
- `Papers.«arxiv-2405.13914».whp_standardized_maxTriangleMatchingSize_sub_scale_mul_le`,
  `Papers.«arxiv-2405.13914».exists_whp_standardized_maxTriangleMatchingSize`
- `Papers.«arxiv-2405.13914».tendstoInDistribution_maxTriangleMatchingSize`,
  `Papers.«arxiv-2405.13914».tendstoInDistribution_maxTriangleMatchingSize_and_isTheta_variance`,
  `Papers.«arxiv-2405.13914».tendstoInDistribution_maxTriangleMatchingSize_witnessProb`

## Source correspondence

Corresponds to Section 2 (`\label{thm:main*}`) and Section 5 (`\label{section*}`,
`\label{lem:x(G)sims(G)}`, `\label{eq:xminuss}`, `\label{eq:Varx:Vars}`) of `arXiv:2405.13914v1`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset NNReal ProbabilityTheory Topology

/-! ### 1. Proximity of `x(G)` and `s(G)` and variance equivalence (`\label{lem:x(G)sims(G)}`) -/

private lemma measureReal_ge_le_integral_div {V : Type*} [Finite V] (p : unitInterval)
    {f : SimpleGraph V → ℝ} (hf : ∀ G, 0 ≤ f G) {t : ℝ} (ht : 0 < t) :
    (G(V, p)).real {G : SimpleGraph V | t ≤ f G} ≤
      (∫ G : SimpleGraph V, f G ∂G(V, p)) / t := by
  let S : Set (SimpleGraph V) := {G | t ≤ f G}
  have hS_meas : MeasurableSet S := (Set.toFinite S).measurableSet
  have hle : t * (G(V, p)).real S ≤ ∫ G, f G ∂G(V, p) := by
    calc
      t * (G(V, p)).real S
        = ∫ _ in S, t ∂G(V, p) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ G in S, f G ∂G(V, p) :=
          setIntegral_mono_on integrableOn_const
            (integrable_binomialRandom_of_finite f p).integrableOn hS_meas fun _ hG ↦ hG
      _ ≤ ∫ G, f G ∂G(V, p) :=
          setIntegral_le_integral (integrable_binomialRandom_of_finite f p)
            (Filter.Eventually.of_forall hf)
  exact (le_div_iff₀ ht).mpr (by linarith)

private lemma eventually_pos_of_tendsto_mul_atTop {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ∧ 0 < (q n : ℝ) := by
  have hnq := tendsto_mul_atTop_of_inv_isLittleO hq_lo
  filter_upwards [(tendsto_atTop_atTop.mp hnq 1) |> eventually_atTop.mpr,
    eventually_ge_atTop 1] with n hnq1 hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  refine ⟨hn_pos, ?_⟩
  by_contra hle
  have hz : (q n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (q n).2.1
  rw [hz, mul_zero] at hnq1
  linarith

/-- **High-probability proximity between triangle count and maximum triangle-matching size**:
for `n⁻¹ ≪ q ≪ n^{-7/9}` and every `δ > 0`, with high probability in `G(Fin n, q n)`,
`|cliqueNum 3 G - maxTriangleMatchingSize G| ≤ δ * n^{3/2} * q^{3/2}`. -/
theorem whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    WhpBinomialRandom q (fun n G ↦
      |(cliqueNum 3 G : ℝ) - (maxTriangleMatchingSize G : ℝ)| ≤
        δ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
  rw [whpBinomialRandom_iff_tendsto_compl_zero]
  have hev_pos : ∀ᶠ n : ℕ in atTop,
      0 < δ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
    filter_upwards [eventually_pos_of_tendsto_mul_atTop hq_lo] with n ⟨hn_pos, hq_pos⟩
    positivity
  have hratio : Tendsto (fun n : ℕ ↦
      (∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ∂G(Fin n, q n)) /
        (δ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))) atTop (𝓝 0) := by
    have h2 := (interTriangleCount_first_moment_isLittleO hq_hi).tendsto_div_nhds_zero.const_mul δ⁻¹
    rw [mul_zero] at h2
    exact h2.congr fun n ↦ by ring
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hratio
  filter_upwards [hev_pos] with n ht_pos
  set t := δ * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)
  have hsub : {G : SimpleGraph (Fin n) |
      ¬ |(cliqueNum 3 G : ℝ) - (maxTriangleMatchingSize G : ℝ)| ≤ t} ⊆
      {G : SimpleGraph (Fin n) | t ≤ (interTriangleCount G : ℝ)} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hG ⊢
    exact hG.le.trans (abs_cliqueNum_three_sub_maxTriangleMatchingSize_le G)
  exact (measureReal_mono hsub).trans
    (measureReal_ge_le_integral_div (q n) (fun _ ↦ Nat.cast_nonneg _) ht_pos)

/-- **Vanishing-sequence high-probability proximity `|x(G) - s(G)| = o(n^{3/2} q^{3/2})`**:
for `n⁻¹ ≪ q ≪ n^{-7/9}`, there exists a nonnegative sequence `δ : ℕ → ℝ` tending to `0` such
that `|cliqueNum 3 G - maxTriangleMatchingSize G| ≤ δ n * n^{3/2} * q^{3/2}` holds with high
probability in `G(Fin n, q n)`. -/
theorem exists_whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ (∀ n, 0 ≤ δ n) ∧
      WhpBinomialRandom q (fun n G ↦
        |(cliqueNum 3 G : ℝ) - (maxTriangleMatchingSize G : ℝ)| ≤
          δ n * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let sc : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)
  let ey : ℕ → ℝ := fun n ↦ ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ∂G(Fin n, q n)
  let δ : ℕ → ℝ := fun n ↦ √(ey n / sc n) + ((n : ℝ) + 1)⁻¹
  have hey_lim : Tendsto (fun n ↦ ey n / sc n) atTop (𝓝 0) :=
    (interTriangleCount_first_moment_isLittleO hq_hi).tendsto_div_nhds_zero
  have hsqrt_lim : Tendsto (fun n ↦ √(ey n / sc n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hey_lim.sqrt
  have hinv_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by simpa using hsqrt_lim.add hinv_lim
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (by positivity)
  refine ⟨δ, hδ_lim, fun n ↦ (hδ_pos n).le, ?_⟩
  rw [whpBinomialRandom_iff_tendsto_compl_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsqrt_lim
  filter_upwards [eventually_pos_of_tendsto_mul_atTop hq_lo] with n ⟨hn_pos, hq_pos⟩
  have hsc_pos : 0 < sc n := by dsimp [sc]; positivity
  have ht_pos : 0 < δ n * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
    have hmul : 0 < δ n * sc n := mul_pos (hδ_pos n) hsc_pos
    simpa [sc, mul_assoc] using hmul
  set t := δ n * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)
  have hsub : {G : SimpleGraph (Fin n) |
      ¬ |(cliqueNum 3 G : ℝ) - (maxTriangleMatchingSize G : ℝ)| ≤ t} ⊆
      {G : SimpleGraph (Fin n) | t ≤ (interTriangleCount G : ℝ)} := fun G hG ↦ by
    simp only [Set.mem_ofPred_eq, not_le] at hG ⊢
    exact hG.le.trans (abs_cliqueNum_three_sub_maxTriangleMatchingSize_le G)
  have hmarkov : (G(Fin n, q n)).real {G | ¬ |(cliqueNum 3 G : ℝ) -
      (maxTriangleMatchingSize G : ℝ)| ≤ t} ≤ ey n / t :=
    (measureReal_mono hsub).trans
      (measureReal_ge_le_integral_div (q n) (fun _ ↦ Nat.cast_nonneg _) ht_pos)
  refine hmarkov.trans ?_
  have hey_nn : 0 ≤ ey n := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  rcases eq_or_lt_of_le hey_nn with hey0 | hey_pos
  · rw [← hey0, zero_div]; exact Real.sqrt_nonneg _
  · have hr_pos : 0 < ey n / sc n := div_pos hey_pos hsc_pos
    have hsr_pos : 0 < √(ey n / sc n) := Real.sqrt_pos.mpr hr_pos
    have hsr_le : √(ey n / sc n) * sc n ≤ t := by
      dsimp [t, sc, δ]
      have hle : √(ey n / sc n) ≤ √(ey n / sc n) + ((n : ℝ) + 1)⁻¹ :=
        le_add_of_nonneg_right (by positivity)
      calc √(ey n / sc n) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))
          ≤ (√(ey n / sc n) + ((n : ℝ) + 1)⁻¹) *
              ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right hle hsc_pos.le
        _ = _ := by ring
    calc ey n / t
        ≤ ey n / (√(ey n / sc n) * sc n) :=
          div_le_div_of_nonneg_left hey_pos.le (mul_pos hsr_pos hsc_pos) hsr_le
      _ = (ey n / sc n) / √(ey n / sc n) := by rw [div_mul_eq_div_div_swap]
      _ = √(ey n / sc n) := div_sqrt

private lemma abs_covariance_le_sqrt_variance_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |cov[X, Y; μ]| ≤ √(Var[X; μ] * Var[Y; μ]) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Var[X; μ] + 2 * t * cov[X, Y; μ] + Var[Y; μ] := fun t ↦ by
    have hnn : 0 ≤ Var[fun ω ↦ t * X ω + Y ω; μ] := variance_nonneg _ μ
    rw [variance_fun_add (hX.const_mul t) hY, variance_const_mul, covariance_const_mul_left] at hnn
    linarith
  have hvX : 0 ≤ Var[X; μ] := variance_nonneg X μ
  have hvY : 0 ≤ Var[Y; μ] := variance_nonneg Y μ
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
          Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by
        field_simp [hv_pos.ne']
        ring
      linarith
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Exact asymptotic variance order `Var(cliqueNum 3 G) = Θ(n³ q³)` in `G(Fin n, q n)` when
`n⁻¹ ≪ q ≪ n^{-7/9}`. -/
theorem isTheta_variance_cliqueNum_three {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)]) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
  classical
  have htheta := isTheta_variance_triangleCount q
    (tendsto_mul_atTop_of_inv_isLittleO hq_lo)
    (tendsto_mul_sq_zero_of_isLittleO_rpow_neg_seven_ninths hq_hi)
  have hvar_eq :
      (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)]) =
      (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (G.triangleCount : ℝ); G(Fin n, q n)]) := by
    funext n; congr 1; funext G; exact_mod_cast cliqueNum_three_eq_triangleCount G
  rwa [hvar_eq]

/-- **Asymptotic variance equivalence `Var(s(G)) / Var(x(G)) → 1`**: when
`n⁻¹ ≪ q ≪ n^{-7/9}`, the variance of `maxTriangleMatchingSize G` in `G(Fin n, q n)` is
asymptotically `(1 + o(1))` times the variance of `cliqueNum 3 G`. -/
theorem tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    Tendsto (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)] /
        Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)])
      atTop (𝓝 1) := by
  let vx : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)]
  let vs : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)]
  let vd : ℕ → ℝ := fun n ↦
    Var[fun G : SimpleGraph (Fin n) ↦
      (maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ); G(Fin n, q n)]
  have hvx_theta : vx =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) :=
    isTheta_variance_cliqueNum_three hq_lo hq_hi
  have hvd_le_y2 : ∀ n : ℕ,
      vd n ≤ ∫ G : SimpleGraph (Fin n), (interTriangleCount G : ℝ) ^ 2 ∂G(Fin n, q n) := fun n ↦ by
    let D : SimpleGraph (Fin n) → ℝ := fun G ↦
      (maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ)
    have hsub := variance_eq_sub (memLp_binomialRandom_of_finite D 2 (q n))
    have hle1 : vd n ≤ ∫ G, (D G) ^ 2 ∂G(Fin n, q n) := by
      change Var[D; G(Fin n, q n)] ≤ _
      rw [hsub]
      simpa [Pi.pow_apply] using sub_le_self (∫ G, (D ^ 2) G ∂G(Fin n, q n)) (sq_nonneg _)
    refine hle1.trans (integral_mono (integrable_binomialRandom_of_finite _ (q n))
      (integrable_binomialRandom_of_finite _ (q n)) fun G ↦ ?_)
    have habs : |D G| ≤ (interTriangleCount G : ℝ) := by
      dsimp [D]; rw [abs_sub_comm]; exact abs_cliqueNum_three_sub_maxTriangleMatchingSize_le G
    exact (sq_abs (D G)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
  have hvd_littleO_vx : vd =o[atTop] vx := by
    have hvd_n3q3 : vd =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
      refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_)
        (interTriangleCount_second_moment_isLittleO hq_hi)
      refine Filter.Eventually.of_forall fun n ↦ ?_
      rw [one_mul, Real.norm_of_nonneg (variance_nonneg _ _),
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact hvd_le_y2 n
    exact hvd_n3q3.trans_isBigO hvx_theta.isBigO_symm
  have hvx_pos : ∀ᶠ n : ℕ in atTop, 0 < vx n := by
    obtain ⟨c, _, hbound⟩ := hvx_theta.isBigO_symm.exists_pos
    filter_upwards [hbound.bound, eventually_pos_of_tendsto_mul_atTop hq_lo] with
      n hbn ⟨hn_pos, hq_pos⟩
    have hscale_pos : 0 < (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by positivity
    rw [Real.norm_of_nonneg hscale_pos.le, Real.norm_of_nonneg (variance_nonneg _ _)] at hbn
    by_contra hvle
    have hv0 : vx n = 0 := le_antisymm (not_lt.mp hvle) (variance_nonneg _ _)
    dsimp [vx] at hv0
    rw [hv0, mul_zero] at hbn
    linarith
  have hratio_vd : Tendsto (fun n : ℕ ↦ vd n / vx n) atTop (𝓝 0) :=
    hvd_littleO_vx.tendsto_div_nhds_zero
  have hsqrt_vd : Tendsto (fun n : ℕ ↦ √(vd n / vx n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_zero] using hratio_vd.sqrt
  have hdiff_zero : Tendsto (fun n : ℕ ↦ vs n / vx n - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (hratio_vd.add (hsqrt_vd.const_mul 2)))
    filter_upwards [hvx_pos] with n hv_pos
    let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (cliqueNum 3 G : ℝ)
    let D : SimpleGraph (Fin n) → ℝ := fun G ↦
      (maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ)
    have hX_Lp : MemLp X 2 G(Fin n, q n) := memLp_cliqueNum_binomialRandom 3 2 (q n)
    have hD_Lp : MemLp D 2 G(Fin n, q n) := memLp_binomialRandom_of_finite D 2 (q n)
    have hvs_eq : vs n = vx n + 2 * cov[X, D; G(Fin n, q n)] + vd n := by
      have hsum : (fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ)) =
          fun G ↦ X G + D G := by ext G; dsimp [X, D]; ring
      change Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)] = _
      rw [hsum]
      exact variance_fun_add hX_Lp hD_Lp
    have hcs : |cov[X, D; G(Fin n, q n)]| ≤ √(vx n * vd n) :=
      abs_covariance_le_sqrt_variance_mul hX_Lp hD_Lp
    have hdiv_eq : vs n / vx n - 1 =
        (vd n + 2 * cov[X, D; G(Fin n, q n)]) / vx n := by
      rw [hvs_eq]; field_simp [hv_pos.ne']; ring
    rw [Real.norm_eq_abs, hdiv_eq, abs_div, abs_of_pos hv_pos]
    have hnum_le : |vd n + 2 * cov[X, D; G(Fin n, q n)]| ≤ vd n + 2 * √(vx n * vd n) := by
      calc
        |vd n + 2 * cov[X, D; G(Fin n, q n)]|
          ≤ |vd n| + |2 * cov[X, D; G(Fin n, q n)]| := abs_add_le _ _
        _ = vd n + 2 * |cov[X, D; G(Fin n, q n)]| := by
          rw [abs_of_nonneg (variance_nonneg _ _), abs_mul, abs_of_pos zero_lt_two]
        _ ≤ vd n + 2 * √(vx n * vd n) := by linarith
    have hsqrt_pos : 0 < √(vx n) := Real.sqrt_pos.mpr hv_pos
    have hsqrt_ratio : √(vx n * vd n) / vx n = √(vd n / vx n) := by
      calc
        √(vx n * vd n) / vx n
          = (√(vx n) * √(vd n)) / (√(vx n) * √(vx n)) := by
            rw [Real.sqrt_mul hv_pos.le, Real.mul_self_sqrt hv_pos.le]
        _ = √(vd n) / √(vx n) := mul_div_mul_left _ _ hsqrt_pos.ne'
        _ = √(vd n / vx n) := (Real.sqrt_div (variance_nonneg _ _) (vx n)).symm
    calc
      |vd n + 2 * cov[X, D; G(Fin n, q n)]| / vx n
        ≤ (vd n + 2 * √(vx n * vd n)) / vx n := div_le_div_of_nonneg_right hnum_le hv_pos.le
      _ = vd n / vx n + 2 * √(vd n / vx n) := by rw [add_div, mul_div_assoc, hsqrt_ratio]
  simpa using hdiff_zero.add_const (1 : ℝ)

/-- **Variance order `Var(s(G)) = Θ(n³ q³)`**: for `n⁻¹ ≪ q ≪ n^{-7/9}`, the variance of
`maxTriangleMatchingSize G` in `G(Fin n, q n)` has exact asymptotic order `Θ(n ^ 3 * q ^ 3)`. -/
theorem isTheta_variance_maxTriangleMatchingSize {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)])
        =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) := by
  have hlim := tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three hq_lo hq_hi
  have hvx := isTheta_variance_cliqueNum_three hq_lo hq_hi
  have hbounds := tendsto_order.mp hlim
  have hlo := hbounds.1 (1 / 2) (by norm_num)
  have hhi := hbounds.2 (3 / 2) (by norm_num)
  have hvs_vx : (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)])
        =Θ[atTop]
      (fun n : ℕ ↦ Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)]) := by
    refine ⟨Asymptotics.IsBigO.of_bound (3 / 2) ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
    · filter_upwards [hlo, hhi] with n hn_lo hn_hi
      have hvx_nn : 0 ≤ Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)] :=
        variance_nonneg _ _
      have hvs_nn : 0 ≤
          Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)] :=
        variance_nonneg _ _
      rw [Real.norm_of_nonneg hvs_nn, Real.norm_of_nonneg hvx_nn]
      rcases eq_or_lt_of_le hvx_nn with hv0 | hv_pos
      · rw [← hv0, div_zero] at hn_lo; linarith
      · exact ((div_lt_iff₀ hv_pos).mp hn_hi).le
    · filter_upwards [hlo] with n hn_lo
      have hvx_nn : 0 ≤ Var[fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ); G(Fin n, q n)] :=
        variance_nonneg _ _
      have hvs_nn : 0 ≤
          Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)] :=
        variance_nonneg _ _
      rw [Real.norm_of_nonneg hvx_nn, Real.norm_of_nonneg hvs_nn]
      rcases eq_or_lt_of_le hvx_nn with hv0 | hv_pos
      · rw [← hv0, div_zero] at hn_lo; linarith
      · linarith [(lt_div_iff₀ hv_pos).mp hn_lo]
  exact hvs_vx.trans hvx

/-! ### 2. Standardized coupling and central limit theorem for `s(G)` (`\label{thm:main*}`) -/

private lemma exists_whp_standardized_sub_scale_mul_le {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 0) ∧
      WhpBinomialRandom q (fun n G ↦
        |((maxTriangleMatchingSize G : ℝ) -
            ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
              √(Var[fun G' : SimpleGraph (Fin n) ↦
                (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) -
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)] /
              Var[fun G' : SimpleGraph (Fin n) ↦
                (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) *
            (((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
              √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)]))| ≤
          b n) := by
  let vx : ℕ → ℝ := fun n ↦
    Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)]
  let vs : ℕ → ℝ := fun n ↦
    Var[fun G' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]
  let sc : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)
  let ey : ℕ → ℝ := fun n ↦ ∫ G' : SimpleGraph (Fin n), (interTriangleCount G' : ℝ) ∂G(Fin n, q n)
  obtain ⟨δ, hδ_lim, hδ_nn, hwhp⟩ :=
    exists_whp_abs_cliqueNum_three_sub_maxTriangleMatchingSize_le hq_lo hq_hi
  obtain ⟨C, hC_pos, hC_bound⟩ :=
    (isTheta_variance_maxTriangleMatchingSize hq_lo hq_hi).isBigO_symm.exists_pos
  obtain ⟨_, _, hCx_bound⟩ :=
    (isTheta_variance_cliqueNum_three hq_lo hq_hi).isBigO_symm.exists_pos
  let c : ℝ := 1 / √C
  have hc_pos : 0 < c := by positivity
  let b : ℕ → ℝ := fun n ↦ (δ n + ey n / sc n) / c
  have hb_lim : Tendsto b atTop (𝓝 0) := by
    have hey_lim := (interTriangleCount_first_moment_isLittleO hq_hi).tendsto_div_nhds_zero
    simpa [b, zero_add, zero_div] using (hδ_lim.add hey_lim).div_const c
  refine ⟨b, hb_lim, hwhp.mono ?_⟩
  filter_upwards [hC_bound.bound, hCx_bound.bound,
    eventually_pos_of_tendsto_mul_atTop hq_lo] with n hCn hCxn ⟨hn_pos, hq_pos⟩ G hG
  have hsc_pos : 0 < sc n := by dsimp [sc]; positivity
  have hsc_sq : sc n ^ 2 = (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 := by
    dsimp [sc]
    rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← rpow_natCast ((q n : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← rpow_mul hn_pos.le, ← rpow_mul hq_pos.le]
    norm_num
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (variance_nonneg _ _)] at hCn hCxn
  have hvs_pos : 0 < vs n := by
    by_contra hle
    have hz : vs n = 0 := le_antisymm (not_lt.mp hle) (variance_nonneg _ _)
    dsimp [vs] at hz; rw [hz, mul_zero, ← hsc_sq] at hCn; linarith [sq_pos_of_pos hsc_pos]
  have hvx_pos : 0 < vx n := by
    by_contra hle
    have hz : vx n = 0 := le_antisymm (not_lt.mp hle) (variance_nonneg _ _)
    dsimp [vx] at hz; rw [hz, mul_zero, ← hsc_sq] at hCxn; linarith [sq_pos_of_pos hsc_pos]
  have hsqrt_vs_ge : c * sc n ≤ √(vs n) := by
    rw [← hsc_sq] at hCn
    have h1 := Real.sqrt_le_sqrt hCn
    rw [Real.sqrt_sq hsc_pos.le, Real.sqrt_mul hC_pos.le, mul_comm] at h1
    dsimp [c]; rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hC_pos)).mpr h1
  have hmean_diff : |(∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) -
      ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)| ≤ ey n := by
    rw [← integral_sub (integrable_maxTriangleMatchingSize_binomialRandom (q n))
      (integrable_cliqueNum_binomialRandom 3 (q n))]
    have hnorm := norm_integral_le_integral_norm (μ := G(Fin n, q n))
      (fun G' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G' : ℝ) - (cliqueNum 3 G' : ℝ))
    simp only [Real.norm_eq_abs] at hnorm
    exact hnorm.trans (integral_mono (integrable_binomialRandom_of_finite _ (q n))
      (integrable_binomialRandom_of_finite _ (q n)) fun G' ↦ by
        rw [abs_sub_comm]; exact abs_cliqueNum_three_sub_maxTriangleMatchingSize_le G')
  have halg : ((maxTriangleMatchingSize G : ℝ) -
      ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) / √(vs n) -
      √(vx n / vs n) * (((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
        √(vx n)) =
      (((maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ)) -
        ((∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) -
          ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n))) / √(vs n) := by
    rw [Real.sqrt_div hvx_pos.le]
    field_simp [(Real.sqrt_pos.mpr hvx_pos).ne', (Real.sqrt_pos.mpr hvs_pos).ne']
    ring
  change |((maxTriangleMatchingSize G : ℝ) -
      ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) / √(vs n) -
      √(vx n / vs n) * (((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
        √(vx n))| ≤ b n
  rw [halg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hvs_pos)]
  have hG' : |(maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ)| ≤ δ n * sc n := by
    rw [abs_sub_comm]; exact le_trans hG (le_of_eq (mul_assoc _ _ _))
  have hnum := (abs_sub _ _).trans (add_le_add hG' hmean_diff)
  have h_nn : 0 ≤ δ n * sc n + ey n :=
    add_nonneg (mul_nonneg (hδ_nn n) hsc_pos.le) (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
  calc
    |((maxTriangleMatchingSize G : ℝ) - (cliqueNum 3 G : ℝ)) -
        ((∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) -
          ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n))| / √(vs n)
      ≤ (δ n * sc n + ey n) / (c * sc n) :=
        div_le_div₀ h_nn hnum (mul_pos hc_pos hsc_pos) hsqrt_vs_ge
    _ = b n := by dsimp [b]; field_simp [hc_pos.ne', hsc_pos.ne']

/-- **High-probability coupling of standardized `maxTriangleMatchingSize` and `cliqueNum 3`**:
for `n⁻¹ ≪ q ≪ n^{-7/9}` and every `ε > 0`, with high probability in `G(Fin n, q n)`,
`|s*(G) - √(Var(x) / Var(s)) · x*(G)| ≤ ε`, where `√(Var(x) / Var(s)) → 1`. -/
theorem whp_standardized_maxTriangleMatchingSize_sub_scale_mul_le {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    WhpBinomialRandom q (fun n G ↦
      |((maxTriangleMatchingSize G : ℝ) -
          ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
            √(Var[fun G' : SimpleGraph (Fin n) ↦
              (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) -
        √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)] /
            Var[fun G' : SimpleGraph (Fin n) ↦
              (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) *
          (((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
            √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)]))| ≤ ε) := by
  obtain ⟨b, hb_lim, hwhp⟩ := exists_whp_standardized_sub_scale_mul_le hq_lo hq_hi
  refine hwhp.mono ?_
  filter_upwards [hb_lim.eventually (ge_mem_nhds hε)] with n hn _ hG
  exact hG.trans hn

/-- **Vanishing-sequence coupling `s*(G) = (1 + o(1)) x*(G) + o(1)` with high probability**:
for `n⁻¹ ≪ q ≪ n^{-7/9}`, there exist deterministic sequences `a b : ℕ → ℝ` tending to `0` such
that `|s*(G) - (1 + a n) · x*(G)| ≤ b n` holds with high probability in `G(Fin n, q n)`. -/
theorem exists_whp_standardized_maxTriangleMatchingSize {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) :
    ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      WhpBinomialRandom q (fun n G ↦
        |((maxTriangleMatchingSize G : ℝ) -
            ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
              √(Var[fun G' : SimpleGraph (Fin n) ↦
                (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) -
          (1 + a n) *
            (((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
              √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)]))| ≤
          b n) := by
  obtain ⟨b, hb_lim, hwhp⟩ := exists_whp_standardized_sub_scale_mul_le hq_lo hq_hi
  let a : ℕ → ℝ := fun n ↦
    √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)] /
      Var[fun G' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]) - 1
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have hinv := (tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three hq_lo hq_hi).inv₀
      one_ne_zero
    rw [inv_one] at hinv
    have hsqrt := hinv.sqrt
    rw [Real.sqrt_one] at hsqrt
    have hsqrt' : Tendsto (fun n ↦ a n + 1) atTop (𝓝 1) :=
      hsqrt.congr fun n ↦ by dsimp [a]; rw [sub_add_cancel, inv_div]
    simpa using hsqrt'.sub_const (1 : ℝ)
  refine ⟨a, b, ha_lim, hb_lim, hwhp.mono (Filter.Eventually.of_forall fun n G hG ↦ ?_)⟩
  simpa only [a, add_sub_cancel] using hG

/-- **Central Limit Theorem for Maximum Triangle-Matching Size**: for any edge-probability
sequence `q : ℕ → unitInterval` satisfying `n⁻¹ ≪ q ≪ n^{-7/9}`, the standardized maximum
triangle-matching size `(maxTriangleMatchingSize G - 𝔼[s]) / √Var(s)` under `G(Fin n, q n)`
converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_maxTriangleMatchingSize {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((maxTriangleMatchingSize G : ℝ) -
          ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
            √(Var[fun G' : SimpleGraph (Fin n) ↦
              (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]))
      atTop Z (fun n ↦ G(Fin n, q n)) P' := by
  let xStar : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦
    ((cliqueNum 3 G : ℝ) - ∫ G', (cliqueNum 3 G' : ℝ) ∂G(Fin n, q n)) /
      √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)])
  let sStar : (n : ℕ) → SimpleGraph (Fin n) → ℝ := fun n G ↦
    ((maxTriangleMatchingSize G : ℝ) -
      ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
        √(Var[fun G' : SimpleGraph (Fin n) ↦
          (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)])
  let a : ℕ → ℝ := fun n ↦
    √(Var[fun G' : SimpleGraph (Fin n) ↦ (cliqueNum 3 G' : ℝ); G(Fin n, q n)] /
      Var[fun G' : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)])
  have hx_clt : TendstoInDistribution xStar atTop Z (fun n ↦ G(Fin n, q n)) P' :=
    tendstoInDistribution_triangleCount_of_inv_isLittleO hq_lo
      (isLittleO_one_of_isLittleO_rpow_neg_seven_ninths hq_hi) hZ
  have ha_lim : Tendsto a atTop (𝓝 1) := by
    have hinv := (tendsto_variance_maxTriangleMatchingSize_div_cliqueNum_three hq_lo hq_hi).inv₀
      one_ne_zero
    rw [inv_one] at hinv
    have hsqrt := hinv.sqrt
    rw [Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun n ↦ by dsimp [a]; rw [inv_div]
  have ha_x_clt : TendstoInDistribution (fun n G ↦ a n * xStar n G) atTop Z
      (fun n ↦ G(Fin n, q n)) P' := by
    simpa only [one_mul] using
      hx_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
        (W := fun n (_ : SimpleGraph (Fin n)) ↦ a n) (c := (1 : ℝ))
        (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst)
        (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ha_lim.eventually (Metric.ball_mem_nhds 1 hε)] with n hn
          rw [Set.eq_empty_of_forall_notMem (s := {G : SimpleGraph (Fin n) | ε ≤ dist (a n) 1})
            fun _ hge ↦ not_lt_of_ge hge hn, measureReal_empty]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge ha_x_clt
    (fun n ↦ (measurable_of_fintype_simpleGraph (sStar n)).aemeasurable) fun ε hε ↦ ?_
  have hwhp := whp_standardized_maxTriangleMatchingSize_sub_scale_mul_le hq_lo hq_hi (half_pos hε)
  rw [whpBinomialRandom_iff_tendsto_compl_zero] at hwhp
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun G hG ↦ ?_) hwhp
  simp only [Set.mem_ofPred_eq, Real.dist_eq, not_le] at hG ⊢
  linarith

/-- **Central Limit Theorem and Variance Order for Maximum Triangle Matchings**:
when `n⁻¹ ≪ q ≪ n^{-7/9}`, standardized `maxTriangleMatchingSize G` under `G(Fin n, q n)`
converges in distribution to `gaussianReal 0 1` and `Var(s(G)) = Θ(n ^ 3 * q ^ 3)`. -/
theorem tendstoInDistribution_maxTriangleMatchingSize_and_isTheta_variance {q : ℕ → unitInterval}
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ))))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((maxTriangleMatchingSize G : ℝ) -
          ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, q n)) /
            √(Var[fun G' : SimpleGraph (Fin n) ↦
              (maxTriangleMatchingSize G' : ℝ); G(Fin n, q n)]))
      atTop Z (fun n ↦ G(Fin n, q n)) P' ∧
    (fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, q n)])
        =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (q n : ℝ) ^ 3) :=
  ⟨tendstoInDistribution_maxTriangleMatchingSize hq_lo hq_hi hZ,
    isTheta_variance_maxTriangleMatchingSize hq_lo hq_hi⟩

/-! ### 3. Concrete Non-Vacuity Instantiation on `witnessProb` (`q(n) = n^{-4/5}`) -/

/-- If `n⁻¹ log n = o(f n)` as `n → ∞`, then `n⁻¹ = o(f n)`. -/
theorem inv_isLittleO_of_inv_mul_log_isLittleO {f : ℕ → ℝ}
    (hf : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] f) :
    (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] f := by
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound 1 ?_) hf
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hlog
  have hn_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hmul_nn : (0 : ℝ) ≤ (n : ℝ)⁻¹ * log (n : ℝ) := mul_nonneg hn_nn (zero_le_one.trans hlog)
  rw [one_mul, Real.norm_of_nonneg hn_nn]
  change (n : ℝ)⁻¹ ≤ ‖(n : ℝ)⁻¹ * log (n : ℝ)‖
  rw [Real.norm_of_nonneg hmul_nn]
  exact le_mul_of_one_le_right hn_nn hlog

/-- `n⁻¹ = o(witnessProb n)` for the smooth power-law witness
`witnessProb = powerLawProb (4 / 5)`. -/
theorem inv_isLittleO_witnessProb :
    (fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (witnessProb n : ℝ)) :=
  inv_isLittleO_of_inv_mul_log_isLittleO inv_mul_log_isLittleO_witnessProb

/-- **Unconditional non-vacuity instantiation on `witnessProb` (`q(n) = n^{-4/5}`)**:
`witnessProb` simultaneously satisfies `n⁻¹ ≪ q` and `q ≪ n^{-7/9}`, standardized
`maxTriangleMatchingSize G` under `G(Fin n, witnessProb n)` converges in distribution to the
standard normal law `gaussianReal 0 1`, and its variance has exact order
`Θ(n ^ 3 * (witnessProb n) ^ 3)`. -/
theorem tendstoInDistribution_maxTriangleMatchingSize_witnessProb :
    ((fun n : ℕ ↦ (n : ℝ)⁻¹) =o[atTop] (fun n ↦ (witnessProb n : ℝ))) ∧
    ((fun n : ℕ ↦ (witnessProb n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(7 / 9 : ℝ)))) ∧
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((maxTriangleMatchingSize G : ℝ) -
          ∫ G', (maxTriangleMatchingSize G' : ℝ) ∂G(Fin n, witnessProb n)) /
            √(Var[fun G' : SimpleGraph (Fin n) ↦
              (maxTriangleMatchingSize G' : ℝ); G(Fin n, witnessProb n)]))
      atTop (id : ℝ → ℝ) (fun n ↦ G(Fin n, witnessProb n)) (gaussianReal 0 1) ∧
    ((fun n : ℕ ↦
      Var[fun G : SimpleGraph (Fin n) ↦ (maxTriangleMatchingSize G : ℝ); G(Fin n, witnessProb n)])
        =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3 * (witnessProb n : ℝ) ^ 3)) :=
  ⟨inv_isLittleO_witnessProb, witnessProb_isLittleO_rpow_neg_seven_ninths,
    tendstoInDistribution_maxTriangleMatchingSize_and_isTheta_variance
      inv_isLittleO_witnessProb witnessProb_isLittleO_rpow_neg_seven_ninths HasLaw.id⟩

end Papers.arxiv_2405_13914
