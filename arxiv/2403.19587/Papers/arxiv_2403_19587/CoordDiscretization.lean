module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Johnston, Nikolaos Makras, Sotirios
   Sabanis, "Taming the Interacting Particle Langevin Algorithm: The Superlinear case",
   arXiv:2403.19587, https://arxiv.org/abs/2403.19587. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19587.ContinuousIPS
public import Papers.arxiv_2403_19587.CoordIncrements
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretization Error Estimate for Coordinate-Wise Tamed `tIPLAc`

Pathwise noise cancellation, pairwise drift-error splitting (`k₁ + k₂ + k₃`), piecewise `C¹`
Duhamel contraction, Tonelli integration, and `L²` / `2`-Wasserstein discretization error bounds
for Algorithm 2 (`tIPLAc`) under both decoupled coordinate dissipativity (`A3-i` /
`HasCoordDissipativity`) and coupled coordinate dissipativity (`A3-ii` /
`HasCoupledCoordDissipativity`) in Tim Johnston, Nikolaos Makras, and Sotirios Sabanis,
*Taming the Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.tIplaCDiscretizationConst`,
  `Papers.arxiv_2403_19587.tIplaCDiscretizationConst_def`,
  `Papers.arxiv_2403_19587.tIplaCDiscretizationConst_pos`.
* `Papers.arxiv_2403_19587.integrable_tIplaCRescaleInterp_sub_cCont_sq_coordDissip`,
  `Papers.arxiv_2403_19587.integral_tIplaCRescaleInterp_sub_cCont_sq_le_coordDissip`,
  `Papers.arxiv_2403_19587.integrable_tIplaCRescaleInterp_sub_cCont_sq_coupledCoordDissip`,
  `Papers.arxiv_2403_19587.integral_tIplaCRescaleInterp_sub_cCont_sq_le_coupledCoordDissip`.
* `Papers.arxiv_2403_19587.prop6_tIPLAc_coordDissip_discretization_explicit`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coordDissip_discretization_iter_explicit`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coupledCoordDissip_discretization_explicit`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coupledCoordDissip_discretization_iter_explicit`.
* `Papers.arxiv_2403_19587.prop6_tIPLAc_coordDissip_discretization`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coupledCoordDissip_discretization`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coordDissip_discretization_wasserstein`,
  `Papers.arxiv_2403_19587.prop6_tIPLAc_coupledCoordDissip_discretization_wasserstein`.

## Source correspondence & errata

* Section 3.3 (`\label{Proposition6}`, ll. 292–297), Section 3.4 (`\eqref{eq:31}`, ll. 308–320),
  and Appendix A.3 (`\label{Proof6}`, `\eqref{f1}`–`\eqref{f4}`, ll. 1380–1424).
* Uses `HasUniformParticleInitialMoment ℓ M₀ P z₀` per Erratum 5 and real-exponent `4 * (ℓ + 1)`
  moment bounds per Erratum 4 (documented in `CoordMoments` and `CoordIncrements`).
-/

public section
noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))
local notation3 "tFin(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin (dθ + N * dx))

/-! ### Part 1: Explicit `(N, n, lam, dθ, dx, ρ)`-independent discretization constant -/

section DiscretizationConst

/-- Explicit `(N, n, lam, dθ, dx, ρ)`-independent discretization error constant
`C_{|z₀|, μ, b, ℓ, L}` for `tIPLAc`, depending solely on `(M₀, μ, b, ℓ, L)`. -/
def tIplaCDiscretizationConst (M₀ μ b ℓ L : ℝ) : ℝ :=
  Real.sqrt
    (4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
        (1 + tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀) +
      2 * L ^ 2 * Real.sqrt (27 * (1 + tIplaCFourellConst ℓ μ b M₀ +
        tIplaCInterpFourEllConst ℓ μ b M₀)) * Real.sqrt (tIplaCIncrConst μ b M₀)) / μ

/-- Definitional formula for `tIplaCDiscretizationConst`. -/
theorem tIplaCDiscretizationConst_def (M₀ μ b ℓ L : ℝ) :
    tIplaCDiscretizationConst M₀ μ b ℓ L =
      Real.sqrt
        (4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
            max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
          (1 + tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀) +
        2 * L ^ 2 * Real.sqrt (27 * (1 + tIplaCFourellConst ℓ μ b M₀ +
          tIplaCInterpFourEllConst ℓ μ b M₀)) * Real.sqrt (tIplaCIncrConst μ b M₀)) / μ := by
  dsimp only [tIplaCDiscretizationConst]

/-- Strict positivity of `tIplaCDiscretizationConst` under `0 < μ`, `0 ≤ b`, and `0 ≤ M₀`. -/
theorem tIplaCDiscretizationConst_pos {M₀ μ b ℓ L : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b) (hM₀ : 0 ≤ M₀) :
    0 < tIplaCDiscretizationConst M₀ μ b ℓ L := by
  rw [tIplaCDiscretizationConst_def]
  have hm := tIplaCMomentConst_nonneg (q := 2 * (ℓ + 1)) hμ hb hM₀
  have hcTame : 0 < (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_of_lt_of_le (sq_pos_of_pos hμ) (le_max_right _ _))
  have hcK2 : 0 < 4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
      (1 + tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hcTame)) (by linarith)
  exact div_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hcK2 (by positivity))) hμ

/-- Monotonicity of `tIplaCDiscretizationConst` in `b` under `0 < μ`, `0 ≤ b₁ ≤ b₂`, `0 ≤ ℓ`,
`0 ≤ L`, and `0 ≤ M₀`. -/
theorem tIplaCDiscretizationConst_mono_b {M₀ μ b₁ b₂ ℓ L : ℝ} (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) :
    tIplaCDiscretizationConst M₀ μ b₁ ℓ L ≤ tIplaCDiscretizationConst M₀ μ b₂ ℓ L := by
  rw [tIplaCDiscretizationConst_def, tIplaCDiscretizationConst_def]
  have h1 := tIplaCMomentConst_mono_b (by linarith : 0 ≤ 2 * (ℓ + 1)) hμ hb1 hb (M₀ := M₀)
  have h2 := tIplaCFourellConst_mono_b hℓ hμ hb1 hb (M₀ := M₀)
  have h3 := tIplaCInterpFourEllConst_mono_b hℓ hμ hb1 hb (M₀ := M₀)
  have h4 := tIplaCIncrConst_mono_b hμ hb1 hb (M₀ := M₀)
  have hn1 := tIplaCMomentConst_nonneg (q := 2 * (ℓ + 1)) hμ hb1 hM₀
  have hn2 := tIplaCFourellConst_nonneg (ℓ := ℓ) hμ hb1 hM₀
  have hn3 := tIplaCInterpFourEllConst_nonneg (ℓ := ℓ) hμ hb1 hM₀
  have hn4 := tIplaCIncrConst_nonneg hμ hb1 hM₀
  gcongr

private lemma tameApproxConst_eq_c {dθ dx : ℕ} {L ℓ μ : ℝ} (hμ : 0 < μ)
    (U : tPair(dθ, dx) → ℝ) :
    tameApproxConst L ℓ μ U = (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * tIplaDissipConst μ U)) ^ 2) (μ ^ 2) := by
  rw [tameApproxConst_def, tIplaGrowthConst_def, tIplaDissipConst_def,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hμ.ne'), Real.sqrt_sq (norm_nonneg _)]

end DiscretizationConst

/-! ### Part 2: Pointwise drift-error decomposition (`k₁ + k₂ + k₃`) -/

section PointwiseDriftError
variable {dθ dx : ℕ}

private lemma sum_norm_sq_pair_unrescale_c {N : ℕ} (hN : 0 < N) (z : tState(dθ, dx, N)) :
    ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N z) i‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by
  have h := norm_sq_tIplaRescale_eq_mean_pair hN (tIplaUnrescale N z)
  rw [tIplaRescale_tIplaUnrescale hN] at h; field_simp [Nat.cast_ne_zero.mpr hN.ne'] at h; linarith

private lemma rpow_sq_eq_two_mul_c {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm]

private lemma inner_cField_eq {N : ℕ} (hN : 0 < N) (F : tPair(dθ, dx) → tPair(dθ, dx))
    (z w : tState(dθ, dx, N)) :
    ⟪tIplaState (-(N : ℝ)⁻¹ • ∑ i : Fin N,
        tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)))
      (fun i ↦ -(Real.sqrt N)⁻¹ •
        tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i))), w⟫_ℝ =
      -(N : ℝ)⁻¹ * ∑ i : Fin N,
        ⟪F (tIplaStatePair (tIplaUnrescale N z) i), tIplaStatePair (tIplaUnrescale N w) i⟫_ℝ := by
  have hNp : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [inner_tIplaState_eq, tIplaStateTheta_tIplaState]
  have hθ : ⟪-(N : ℝ)⁻¹ • ∑ i : Fin N,
        tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)), tIplaStateTheta w⟫_ℝ =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, ⟪tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)),
        tIplaStateTheta (tIplaUnrescale N w)⟫_ℝ := by
    rw [tIplaStateTheta_tIplaUnrescale, real_inner_smul_left, sum_inner]
  have hx (i : Fin N) :
      ⟪tIplaStateParticle (tIplaState (-(N : ℝ)⁻¹ • ∑ j : Fin N,
          tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) j)))
        (fun j ↦ -(Real.sqrt N)⁻¹ • tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) j)))) i,
        tIplaStateParticle w i⟫_ℝ =
      -(N : ℝ)⁻¹ * ⟪tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i)),
        tIplaStateParticle (tIplaUnrescale N w) i⟫_ℝ := by
    have hw_i : tIplaStateParticle w i =
        (Real.sqrt N)⁻¹ • tIplaStateParticle (tIplaUnrescale N w) i := by
      rw [← tIplaStateParticle_tIplaRescale, tIplaRescale_tIplaUnrescale hN]
    have hpow : -(Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = -(N : ℝ)⁻¹ := by
      rw [neg_mul, ← mul_inv, Real.mul_self_sqrt hNp]
    rw [tIplaStateParticle_tIplaState, hw_i, real_inner_smul_left, real_inner_smul_right]
    linear_combination ⟪tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i)),
      tIplaStateParticle (tIplaUnrescale N w) i⟫_ℝ * hpow
  rw [hθ]; simp_rw [hx]; rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaStatePair,
    tIplaPairX_tIplaStatePair]

private lemma inner_cDrift_diff_eq (μ lam : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (z_fl z_cont w : tState(dθ, dx, N)) :
    ⟪lam • tIplaCRescaleDrift μ lam N U z_fl - lam • tIplaCContRescaleDrift N U z_cont, w⟫_ℝ =
      -(lam / (N : ℝ)) * ∑ i : Fin N,
        ⟪tameCoordGrad μ lam U (tIplaStatePair (tIplaUnrescale N z_fl) i) -
            gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i),
          tIplaStatePair (tIplaUnrescale N w) i⟫_ℝ := by
  have hd : tIplaCRescaleDrift μ lam N U z_fl =
      tIplaState (-(N : ℝ)⁻¹ • ∑ i : Fin N,
          tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair (tIplaUnrescale N z_fl) i)))
        (fun i ↦ -(Real.sqrt N)⁻¹ •
          tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair (tIplaUnrescale N z_fl) i))) := by
    conv_lhs => rw [← tIplaState_tIplaStateTheta_tIplaStateParticle
      (tIplaCRescaleDrift μ lam N U z_fl)]
    rw [tIplaStateTheta_tIplaCRescaleDrift]; congr 1; funext i
    exact tIplaStateParticle_tIplaCRescaleDrift μ lam N U z_fl i
  have hc : tIplaCContRescaleDrift N U z_cont =
      tIplaState (-(N : ℝ)⁻¹ • ∑ i : Fin N,
          tIplaPairTheta (gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i)))
        (fun i ↦ -(Real.sqrt N)⁻¹ •
          tIplaPairX (gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i))) := by
    rw [tIplaCContRescaleDrift_def, tIplaCContDrift_def]
    conv_lhs => rw [← tIplaState_tIplaStateTheta_tIplaStateParticle
      (tIplaRescale N (tIplaState _ _))]
    rw [tIplaStateTheta_tIplaRescale, tIplaStateTheta_tIplaState, neg_smul]; congr 1; funext i
    rw [tIplaStateParticle_tIplaRescale, tIplaStateParticle_tIplaState, smul_neg, neg_smul]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hd, hc,
    inner_cField_eq hN _ z_fl w, inner_cField_eq hN _ z_cont w]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib, div_eq_mul_inv]; ring

private def cDiscrRem (μ lam L ℓ : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z_fl z_bar : tState(dθ, dx, N)) : ℝ :=
  (4 * (tameApproxConst L ℓ μ U) ^ 2 * lam ^ 2 / μ) *
      (1 + (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖tIplaStatePair (tIplaUnrescale N z_fl) i‖ ^ (4 * (ℓ + 1))) +
    (2 * L ^ 2 * lam / (μ * (N : ℝ))) * ∑ i : Fin N,
      (1 + ‖tIplaStatePair (tIplaUnrescale N z_fl) i‖ ^ ℓ +
        ‖tIplaStatePair (tIplaUnrescale N z_bar) i‖ ^ ℓ) ^ 2 *
      ‖tIplaStatePair (tIplaUnrescale N z_bar) i - tIplaStatePair (tIplaUnrescale N z_fl) i‖ ^ 2

private lemma cDiscrRem_nonneg {μ lam L ℓ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z_fl z_bar : tState(dθ, dx, N)) :
    0 ≤ cDiscrRem μ lam L ℓ N U z_fl z_bar := by
  dsimp [cDiscrRem]
  exact add_nonneg
    (mul_nonneg (by positivity) (add_nonneg zero_le_one (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity))

private lemma cDiscr_pointwise_bound {μ lam L ℓ : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 ≤ lam) (z_fl z_bar z_cont : tState(dθ, dx, N)) :
    (lam * μ) * ‖z_bar - z_cont‖ ^ 2 + 2 * ⟪z_bar - z_cont,
        lam • tIplaCRescaleDrift μ lam N U z_fl - lam • tIplaCContRescaleDrift N U z_cont⟫_ℝ ≤
      cDiscrRem μ lam L ℓ N U z_fl z_bar := by
  obtain ⟨_, _, _, hlip⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  obtain ⟨_, hμ, hmono⟩ := (hasStrongConvexGrad_iff μ U).mp hU_sc
  have hNp_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let V_fl (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_fl) i
  let V_bar (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_bar) i
  let V_cont (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_cont) i
  let e_z := z_bar - z_cont
  let e_V (i : Fin N) := tIplaStatePair (tIplaUnrescale N e_z) i
  have heV_eq (i : Fin N) : e_V i = V_bar i - V_cont i := by simp [e_V, e_z, V_bar, V_cont]
  have hsum_eV : ∑ i : Fin N, ‖e_V i‖ ^ 2 = (N : ℝ) * ‖e_z‖ ^ 2 :=
    sum_norm_sq_pair_unrescale_c hN e_z
  have hyoung {a b : tPair(dθ, dx)} : -⟪a, b⟫_ℝ ≤ (μ / 4) * ‖b‖ ^ 2 + (1 / μ) * ‖a‖ ^ 2 := by
    have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := (neg_le_abs _).trans (abs_real_inner_le_norm a b)
    have hsq : 0 ≤ (μ / 4) * (‖b‖ - (2 / μ) * ‖a‖) ^ 2 := by positivity
    rw [show (μ / 4) * (‖b‖ - (2 / μ) * ‖a‖) ^ 2 =
      (μ / 4) * ‖b‖ ^ 2 - ‖a‖ * ‖b‖ + (1 / μ) * ‖a‖ ^ 2 by field_simp [hμ.ne']; ring] at hsq
    linarith
  have hsplit (i : Fin N) :
      -⟪tameCoordGrad μ lam U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ ≤
        -(μ / 2) * ‖e_V i‖ ^ 2 +
          (1 / μ) * ‖tameCoordGrad μ lam U (V_fl i) - gradient U (V_fl i)‖ ^ 2 +
          (1 / μ) * ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2 := by
    have hid : tameCoordGrad μ lam U (V_fl i) - gradient U (V_cont i) =
        (gradient U (V_bar i) - gradient U (V_cont i)) +
          (tameCoordGrad μ lam U (V_fl i) - gradient U (V_fl i)) +
          (gradient U (V_fl i) - gradient U (V_bar i)) := by abel
    have hk1 : μ * ‖e_V i‖ ^ 2 ≤ ⟪gradient U (V_bar i) - gradient U (V_cont i), e_V i⟫_ℝ := by
      rw [heV_eq i, real_inner_comm]; exact hmono (V_bar i) (V_cont i)
    rw [hid, inner_add_left, inner_add_left]
    linarith [hyoung (a := tameCoordGrad μ lam U (V_fl i) - gradient U (V_fl i)) (b := e_V i),
      hyoung (a := gradient U (V_fl i) - gradient U (V_bar i)) (b := e_V i)]
  have hsum_k2 : ∑ i : Fin N, ‖tameCoordGrad μ lam U (V_fl i) - gradient U (V_fl i)‖ ^ 2 ≤
      2 * (tameApproxConst L ℓ μ U) ^ 2 * lam *
        ((N : ℝ) + ∑ i : Fin N, ‖V_fl i‖ ^ (4 * (ℓ + 1))) := by
    refine (Finset.sum_le_sum fun i _ ↦
      norm_sq_tameCoordGrad_sub_gradient_le μ hU_lip hlam (V_fl i)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, mul_one]
  have hsum_k3 : ∑ i : Fin N, ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2 ≤
      L ^ 2 * ∑ i : Fin N, (1 + ‖V_fl i‖ ^ ℓ + ‖V_bar i‖ ^ ℓ) ^ 2 * ‖V_bar i - V_fl i‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip (V_fl i) (V_bar i)) 2
    rw [norm_sub_rev (V_fl i) (V_bar i)] at hsq; exact hsq.trans_eq (by ring)
  rw [real_inner_comm _ (z_bar - z_cont), inner_cDrift_diff_eq μ lam hN U z_fl z_cont e_z,
    show 2 * (-(lam / (N : ℝ)) * ∑ i : Fin N,
        ⟪tameCoordGrad μ lam U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) =
      (2 * lam / (N : ℝ)) * ∑ i : Fin N,
        (-⟪tameCoordGrad μ lam U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) by
      rw [Finset.sum_neg_distrib]; ring]
  have hsum_tot : ∑ i : Fin N,
      (-⟪tameCoordGrad μ lam U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) ≤
      -(μ / 2) * ((N : ℝ) * ‖e_z‖ ^ 2) +
        (1 / μ) * (2 * (tameApproxConst L ℓ μ U) ^ 2 * lam *
          ((N : ℝ) + ∑ i : Fin N, ‖V_fl i‖ ^ (4 * (ℓ + 1)))) +
        (1 / μ) * (L ^ 2 * ∑ i : Fin N,
          (1 + ‖V_fl i‖ ^ ℓ + ‖V_bar i‖ ^ ℓ) ^ 2 * ‖V_bar i - V_fl i‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ hsplit i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_eV]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_k2 (by positivity)))
      (mul_le_mul_of_nonneg_left hsum_k3 (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hsum_tot (by positivity : 0 ≤ 2 * lam / (N : ℝ))
  have hrhs_eq : (2 * lam / (N : ℝ)) * (-(μ / 2) * ((N : ℝ) * ‖e_z‖ ^ 2) +
        (1 / μ) * (2 * (tameApproxConst L ℓ μ U) ^ 2 * lam *
          ((N : ℝ) + ∑ i : Fin N, ‖V_fl i‖ ^ (4 * (ℓ + 1)))) +
        (1 / μ) * (L ^ 2 * ∑ i : Fin N,
          (1 + ‖V_fl i‖ ^ ℓ + ‖V_bar i‖ ^ ℓ) ^ 2 * ‖V_bar i - V_fl i‖ ^ 2)) =
      -(lam * μ) * ‖e_z‖ ^ 2 + cDiscrRem μ lam L ℓ N U z_fl z_bar := by
    dsimp only [cDiscrRem, V_fl, V_bar]; field_simp [hNp_pos.ne', hμ.ne']; ring
  dsimp only [e_z] at hmul hrhs_eq; linarith

end PointwiseDriftError

/-! ### Part 3: Pathwise noise cancellation and piecewise `C¹` Duhamel inequality -/

section PathwiseDuhamel
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma bm_init_and_cont_c {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) :=
  ⟨fun ω ↦ by simpa [tIplaVecToFinBM_apply] using
      congrArg (tIplaStateEquivFin dθ dx N).symm (hB.init_zero ω),
   fun ω ↦ (funext fun t ↦ (tIplaFinToVecBM_tIplaVecToFinBM B t ω).symm) ▸
      (tIplaStateEquivFin dθ dx N).symm.continuous.comp (hB.continuous_path ω)⟩

omit [MeasurableSpace Ω] in
private lemma intervalIntegrable_floor_cDrift_of_le (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (z₀ : tState(dθ, dx, N)) (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ lam • tIplaCRescaleDrift μ lam N U
      (tIplaCRescaleIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) z₀ ⌊s⌋₊)) volume a b := by
  let g (k : ℕ) := lam • tIplaCRescaleDrift μ lam N U
    (tIplaCRescaleIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) z₀ k)
  have hg_meas : Measurable (fun s : ℝ ↦ g ⌊s⌋₊) :=
    (measurable_of_countable g).comp measurable_id.nat_floor
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.range (⌊max b 0⌋₊ + 1), ‖g k‖)
      measure_Ioc_lt_top.ne hg_meas.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Finset.single_le_sum (f := fun k ↦ ‖g k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hs.2.trans (le_max_left b 0)))))

omit [MeasurableSpace Ω] in
private lemma continuous_cContRescaleDrift (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaCContRescaleDrift N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hf := continuous_tIplaCContRescaleDriftFin hN hU
  refine ((tIplaStateEquivFin dθ dx N).symm.continuous.comp
    (hf.comp (tIplaStateEquivFin dθ dx N).continuous)).congr fun z ↦ ?_
  change (tIplaStateEquivFin dθ dx N).symm (tIplaStateEquivFin dθ dx N
    (tIplaCContRescaleDrift N U
      ((tIplaStateEquivFin dθ dx N).symm (tIplaStateEquivFin dθ dx N z)))) = _
  simp only [LinearIsometryEquiv.symm_apply_apply]

private lemma ae_restrict_uIoc_eq_of_Ioo_c {α : Type*} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → α}
    (h : ∀ s ∈ Ioo a b, f s = g s) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with s hs hsb
  exact h s ⟨hs.1, lt_of_le_of_ne hs.2 (mem_compl_singleton_iff.mp hsb)⟩

private lemma ae_cDiscr_integral_eq (μ : ℝ) {lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) {z₀ : Ω → tState(dθ, dx, N)}
    {B Z : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hZ : SolvesCContIPS z₀ U B P Z) :
    ∀ᵐ ω ∂P,
      ContinuousOn (fun t ↦ Z (lam * t) ω) (Ici 0) ∧
      (∀ T ≥ 0, ContinuousOn (fun t ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) (Icc 0 T)) ∧
      ∀ t ≥ 0, tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω =
        ∫ s in (0 : ℝ)..t, (lam • tIplaCRescaleDrift μ lam N U
          (tIplaCRescaleIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊) -
          lam • tIplaCContRescaleDrift N U (Z (lam * s) ω)) := by
  obtain ⟨hB0, hB_cont⟩ := bm_init_and_cont_c hB
  have htc := solvesAdditiveSDE_timeChange_cContRescale hZ hlam
  have hint_symm (f : ℝ → tFin(dθ, dx, N)) (a b : ℝ) :
      (tIplaStateEquivFin dθ dx N).symm (∫ s in a..b, f s) =
        ∫ s in a..b, (tIplaStateEquivFin dθ dx N).symm (f s) := by
    rw [intervalIntegral, intervalIntegral, map_sub]
    exact congrArg₂ (· - ·)
      ((tIplaStateEquivFin dθ dx N).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
      ((tIplaStateEquivFin dθ dx N).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  have hdiff_eq : Real.sqrt (2 * lam / (N : ℝ)) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) =
      Real.sqrt lam • tIplaCContRescaleDiff dθ dx N := by
    change Real.sqrt (2 * lam / (N : ℝ)) • 1 = Real.sqrt lam • (Real.sqrt (2 / (N : ℝ)) • 1)
    rw [smul_smul, ← Real.sqrt_mul hlam.le, mul_div_assoc', mul_comm lam 2]
  filter_upwards [(solvesAdditiveSDE_iff.mp htc).2] with ω ⟨hc_fin, heq_fin⟩
  have hc_Z : ContinuousOn (fun t ↦ Z (lam * t) ω) (Ici 0) :=
    ((tIplaStateEquivFin dθ dx N).symm.continuous.comp_continuousOn hc_fin).congr fun _ _ ↦ by simp
  have hc_bar : ∀ T ≥ 0,
      ContinuousOn (fun t ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω) (Icc 0 T) := fun T _ ↦
    ((tIplaStateEquivFin dθ dx N).symm.continuous.comp_continuousOn
      ((isAdditiveNoiseProcess_tIplaCRescaleInterp T μ lam N U hB0 hB_cont
        (z₀ ω)).continuousOn_path ω)).congr fun _ _ ↦ by simp
  refine ⟨hc_Z, hc_bar, fun t ht ↦ ?_⟩
  have heq_bar := congrArg (tIplaStateEquivFin dθ dx N).symm
    ((isAdditiveNoiseProcess_tIplaCRescaleInterp t μ lam N U hB0 hB_cont
      (z₀ ω)).eq_add_integral ⟨ht, le_rfl⟩ ω)
  have heq_cont := congrArg (tIplaStateEquivFin dθ dx N).symm (heq_fin t ht)
  simp only [tIplaVecToFinBM_apply, LinearIsometryEquiv.symm_apply_apply, map_add, hint_symm,
    Function.comp_apply, Pi.smul_apply, map_smul, hdiff_eq] at heq_bar heq_cont
  have hbar_congr : (∫ s in (0 : ℝ)..t, lam • tIplaCRescaleDrift μ lam N U
        (tIplaCRescaleInterp μ lam N U B (z₀ ω) (eulerGridFloor 1 s) ω)) =
      ∫ s in (0 : ℝ)..t, lam • tIplaCRescaleDrift μ lam N U
        (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [eulerGridFloor_of_pos one_pos s, div_one, one_mul,
        tIplaCRescaleInterp_nat μ lam hN U B (z₀ ω) ⌊s⌋₊ ω]
  rw [hbar_congr] at heq_bar
  have hi_bar := intervalIntegrable_floor_cDrift_of_le μ lam N U B (z₀ ω) ω ht
  have hi_cont : IntervalIntegrable
      (fun s ↦ lam • tIplaCContRescaleDrift N U (Z (lam * s) ω)) volume 0 t :=
    (((continuous_cContRescaleDrift hN hU).comp_continuousOn
      (hc_Z.mono Icc_subset_Ici_self)).const_smul lam).intervalIntegrable_of_Icc ht
  rw [heq_bar, heq_cont]; symm; rw [intervalIntegral.integral_sub hi_bar hi_cont]; abel

private lemma ae_cDiscr_duhamel {μ lam L ℓ : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 < lam) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hZ : SolvesCContIPS z₀ U B P Z) :
    let α := lam * μ
    ∀ᵐ ω ∂P, ∀ t ≥ 0,
      IntervalIntegrable (fun s ↦ Real.exp (α * s) * cDiscrRem μ lam L ℓ N U
        (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω)) volume 0 t ∧
      Real.exp (α * t) * ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t, Real.exp (α * s) * cDiscrRem μ lam L ℓ N U
          (tIplaCRescaleIter μ lam N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
          (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω) := by
  intro α
  obtain ⟨hUc, _, hℓ, _⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  have hc_contDrift := continuous_cContRescaleDrift hN hUc
  have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (α * u)) :=
    Real.continuous_exp.comp ((continuous_const (y := α)).mul continuous_id)
  filter_upwards [ae_cDiscr_integral_eq μ hN hlam hUc hB hZ] with ω ⟨hc_Z, hc_bar, heq_int⟩
  let Z_it (k : ℕ) := tIplaCRescaleIter μ lam N U
    (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
  let Z_bar (s : ℝ) := tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω
  let e (s : ℝ) := Z_bar s - Z (lam * s) ω
  let δ (s : ℝ) := lam • tIplaCRescaleDrift μ lam N U (Z_it ⌊s⌋₊) -
    lam • tIplaCContRescaleDrift N U (Z (lam * s) ω)
  let R_fn (s : ℝ) := Real.exp (α * s) * cDiscrRem μ lam L ℓ N U (Z_it ⌊s⌋₊) (Z_bar s)
  have hi_δ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable δ volume a b :=
    (intervalIntegrable_floor_cDrift_of_le μ lam N U B (z₀ ω) ω hab).sub
      (((hc_contDrift.comp_continuousOn (hc_Z.mono Icc_subset_Ici_self)).mono
        (Icc_subset_Icc_left ha) |>.const_smul lam).intervalIntegrable_of_Icc hab)
  have hstep (k : ℕ) {b : ℝ} (hkb : (k : ℝ) ≤ b) (hb1 : b ≤ (k : ℝ) + 1) :
      IntervalIntegrable R_fn volume (k : ℝ) b ∧
      Real.exp (α * b) * ‖e b‖ ^ 2 - Real.exp (α * (k : ℝ)) * ‖e (k : ℝ)‖ ^ 2 ≤
        ∫ s in (k : ℝ)..b, R_fn s := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    let δ_k (s : ℝ) := lam • tIplaCRescaleDrift μ lam N U (Z_it k) -
      lam • tIplaCContRescaleDrift N U (Z (lam * max s 0) ω)
    have hδ_k_cont : Continuous δ_k := continuous_const.sub ((hc_contDrift.comp
      (hc_Z.comp_continuous (continuous_id.max continuous_const) fun s ↦
        le_max_right s 0)).const_smul lam)
    let g_k (u : ℝ) := e (k : ℝ) + ∫ s in (k : ℝ)..u, δ_k s
    have hg_deriv (u : ℝ) : HasDerivAt g_k (δ_k u) u :=
      (intervalIntegral.integral_hasDerivAt_right (hδ_k_cont.intervalIntegrable (k : ℝ) u)
        (hδ_k_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hδ_k_cont.continuousAt).const_add _
    have hg_eq {u : ℝ} (hu1 : (k : ℝ) ≤ u) (hu2 : u ≤ (k : ℝ) + 1) : g_k u = e u := by
      have hae_eq : δ =ᵐ[volume.restrict (uIoc (k : ℝ) u)] δ_k :=
        ae_restrict_uIoc_eq_of_Ioo_c hu1 fun s hs ↦ by
          dsimp [δ, δ_k]
          rw [Nat.floor_eq_on_Ico k s ⟨hs.1.le, hs.2.trans_le hu2⟩, max_eq_left (hk0.trans hs.1.le)]
      dsimp [g_k, e]
      rw [← intervalIntegral.integral_congr_ae_restrict hae_eq, heq_int (k : ℝ) hk0,
        heq_int u (hk0.trans hu1), ← intervalIntegral.integral_add_adjacent_intervals
          (hi_δ le_rfl hk0) (hi_δ hk0 hu1)]
    let F_k (u : ℝ) := Real.exp (α * u) * ‖g_k u‖ ^ 2
    let F'_k (u : ℝ) := Real.exp (α * u) * (α * ‖g_k u‖ ^ 2 + 2 * ⟪g_k u, δ_k u⟫_ℝ)
    have hF_deriv (u : ℝ) : HasDerivAt F_k (F'_k u) u := by
      have hexp : HasDerivAt (fun x ↦ Real.exp (α * x)) (α * Real.exp (α * u)) u :=
        ((Real.hasDerivAt_exp (α * u)).comp u ((hasDerivAt_id u).const_mul α)).congr_deriv (by ring)
      exact (hexp.mul (hg_deriv u).norm_sq).congr_deriv (by dsimp [F'_k]; ring)
    have hg_cont : Continuous g_k :=
      continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt
    have hF'_cont : Continuous F'_k := hexp_cont.mul ((continuous_const.mul (hg_cont.norm.pow 2)
      ).add (continuous_const.mul (hg_cont.inner hδ_k_cont)))
    let R_k (u : ℝ) := Real.exp (α * u) * cDiscrRem μ lam L ℓ N U (Z_it k)
      (Z_bar (min (max u 0) ((k : ℝ) + 1)))
    have hRk_cont : Continuous R_k := by
      have hZb : Continuous (fun u ↦ Z_bar (min (max u 0) ((k : ℝ) + 1))) :=
        (hc_bar ((k : ℝ) + 1) (by positivity)).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const) fun u ↦
            ⟨le_min (le_max_right u 0) (by positivity), min_le_right _ _⟩
      have hp_bar (i : Fin N) : Continuous (fun u ↦ tIplaStatePair
          (tIplaUnrescale N (Z_bar (min (max u 0) ((k : ℝ) + 1)))) i) :=
        (tIplaStatePairCLM dθ dx N i).continuous.comp ((tIplaUnrescale N).continuous.comp hZb)
      dsimp [R_k, cDiscrRem]
      exact hexp_cont.mul (continuous_const.add (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦
          (((continuous_const.add ((hp_bar i).norm.rpow_const fun _ ↦ Or.inr hℓ.le)).pow 2).mul
            (((hp_bar i).sub continuous_const).norm.pow 2)))))
    have hae_R : R_k =ᵐ[volume.restrict (uIoc (k : ℝ) b)] R_fn :=
      ae_restrict_uIoc_eq_of_Ioo_c hkb fun s hs ↦ by
        dsimp [R_k, R_fn]; rw [Nat.floor_eq_on_Ico k s ⟨hs.1.le, hs.2.trans_le hb1⟩,
          max_eq_left (hk0.trans hs.1.le), min_eq_left (hs.2.le.trans hb1)]
    have hi_Rk : IntervalIntegrable R_k volume (k : ℝ) b := hRk_cont.intervalIntegrable (k : ℝ) b
    refine ⟨hi_Rk.congr_ae hae_R, ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hF'_cont.intervalIntegrable (k : ℝ) b)
    have hmono_int : ∫ u in (k : ℝ)..b, F'_k u ≤ ∫ u in (k : ℝ)..b, R_k u := by
      refine intervalIntegral.integral_mono_on hkb (hF'_cont.intervalIntegrable (k : ℝ) b) hi_Rk
        fun u hu ↦ ?_
      have hu0 : max u 0 = u := max_eq_left (hk0.trans hu.1)
      dsimp only [F'_k, R_k]; rw [hg_eq hu.1 (hu.2.trans hb1), hu0, min_eq_left (hu.2.trans hb1)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [δ_k, e, α]; rw [hu0]
      exact cDiscr_pointwise_bound hU_lip hU_sc hN hlam.le (Z_it k) (Z_bar u) (Z (lam * u) ω)
    rw [intervalIntegral.integral_congr_ae_restrict hae_R] at hmono_int
    have hFb : F_k b = Real.exp (α * b) * ‖e b‖ ^ 2 := by dsimp [F_k]; rw [hg_eq hkb hb1]
    have hFk : F_k (k : ℝ) = Real.exp (α * (k : ℝ)) * ‖e (k : ℝ)‖ ^ 2 := by
      dsimp [F_k]; rw [hg_eq le_rfl (by linarith)]
    linarith
  have hgrid : ∀ n : ℕ, IntervalIntegrable R_fn volume 0 (n : ℝ) ∧
      Real.exp (α * (n : ℝ)) * ‖e (n : ℝ)‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(n : ℝ), R_fn s := by
    intro n; induction n with
    | zero => have he0 : e 0 = 0 := by simpa [e] using heq_int 0 le_rfl
              simp [he0]
    | succ n ih =>
      obtain ⟨hi_n, hle_n⟩ := ih
      obtain ⟨hi_s, hle_s⟩ := hstep n (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) le_rfl
      rw [Nat.cast_succ]
      exact ⟨hi_n.trans hi_s, (by linarith : Real.exp (α * ((n : ℝ) + 1)) * ‖e ((n : ℝ) + 1)‖ ^ 2 ≤
        (∫ s in (0 : ℝ)..(n : ℝ), R_fn s) + ∫ s in (n : ℝ)..((n : ℝ) + 1), R_fn s).trans_eq
        (intervalIntegral.integral_add_adjacent_intervals hi_n hi_s)⟩
  intro t ht
  obtain ⟨hi_n, hle_n⟩ := hgrid ⌊t⌋₊
  obtain ⟨hi_rem, hle_rem⟩ := hstep ⌊t⌋₊ (Nat.floor_le ht) (Nat.lt_floor_add_one t).le
  exact ⟨hi_n.trans hi_rem, (by linarith : Real.exp (α * t) * ‖e t‖ ^ 2 ≤
    (∫ s in (0 : ℝ)..(⌊t⌋₊ : ℝ), R_fn s) + ∫ s in (⌊t⌋₊ : ℝ)..t, R_fn s).trans_eq
    (intervalIntegral.integral_add_adjacent_intervals hi_n hi_rem)⟩

end PathwiseDuhamel

/-! ### Part 4: Unified remainder moments, Tonelli integration, and Proposition 6 -/

section PropositionSix
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_and_integral_mul_le_sqrt_c {f g : Ω → ℝ}
    (hf_meas : AEStronglyMeasurable f P) (hg_meas : AEStronglyMeasurable g P)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) P) (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) P) :
    Integrable (fun ω ↦ f ω * g ω) P ∧
      ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂P) := by
  have hyoung {r : ℝ} (hr : 0 < r) (ω : Ω) :
      |f ω * g ω| ≤ (r / 2) * (f ω) ^ 2 + (r⁻¹ / 2) * (g ω) ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt r * |f ω| - (Real.sqrt r)⁻¹ * |g ω|) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt r * |f ω| - (Real.sqrt r)⁻¹ * |g ω|) ^ 2 =
        r * (f ω) ^ 2 - 2 * |f ω * g ω| + r⁻¹ * (g ω) ^ 2 := by
      rw [abs_mul, show r * (f ω) ^ 2 = (Real.sqrt r) ^ 2 * |f ω| ^ 2 by
          rw [Real.sq_sqrt hr.le, sq_abs],
        show r⁻¹ * (g ω) ^ 2 = ((Real.sqrt r)⁻¹) ^ 2 * |g ω| ^ 2 by
          rw [inv_pow, Real.sq_sqrt hr.le, sq_abs]]
      have hsr : Real.sqrt r * (Real.sqrt r)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne'
      linear_combination -2 * |f ω| * |g ω| * hsr
    linarith
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P :=
    ((hf2.const_mul (1 / 2)).add (hg2.const_mul (1⁻¹ / 2))).mono' (hf_meas.mul hg_meas)
      (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hyoung one_pos ω)
  refine ⟨hfg_int, ?_⟩
  let If := ∫ ω, (f ω) ^ 2 ∂P; let Ig := ∫ ω, (g ω) ^ 2 ∂P
  have hIf_nn : 0 ≤ If := integral_nonneg fun _ ↦ sq_nonneg _
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ ↦ sq_nonneg _
  have hstep {ε : ℝ} (hε : 0 < ε) :
      ∫ ω, f ω * g ω ∂P ≤ Real.sqrt (If + ε) * Real.sqrt (Ig + ε) := by
    let r := Real.sqrt (Ig + ε) / Real.sqrt (If + ε)
    have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_pos.mpr (by positivity))
    have hm := integral_mono hfg_int ((hf2.const_mul (r / 2)).add (hg2.const_mul (r⁻¹ / 2)))
      fun ω ↦ (le_abs_self _).trans (hyoung hr ω)
    simp only [Pi.add_apply] at hm
    rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
      integral_const_mul] at hm
    have hle : (r / 2) * If + (r⁻¹ / 2) * Ig ≤ (r / 2) * (If + ε) + (r⁻¹ / 2) * (Ig + ε) := by
      gcongr <;> linarith
    refine hm.trans (hle.trans_eq ?_)
    dsimp [r]
    have hsf : Real.sqrt (If + ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsg : Real.sqrt (Ig + ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsf, hsg]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hlim : Tendsto (fun k : ℕ ↦
      Real.sqrt (If + 1 / ((k : ℝ) + 1)) * Real.sqrt (Ig + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (Real.sqrt If * Real.sqrt Ig)) := by
    simpa only [add_zero] using
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).sqrt).mul
        ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).sqrt)
  exact ge_of_tendsto' hlim fun k ↦ hstep (one_div_pos.mpr (Nat.cast_add_one_pos k))

private lemma measurable_of_eq_c {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hg : Measurable g) (h : ∀ x, f x = g x) : Measurable f := by rwa [funext h]

private def clampNonnegC (s : ℝ) : ℝ := if 0 ≤ s then s else 0

private lemma clampNonnegC_nonneg (s : ℝ) : 0 ≤ clampNonnegC s := by
  dsimp [clampNonnegC]; split_ifs with h <;> linarith

private lemma clampNonnegC_of_nonneg {s : ℝ} (hs : 0 ≤ s) : clampNonnegC s = s := by
  dsimp [clampNonnegC]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma measurable_clampNonnegC : Measurable clampNonnegC :=
  Measurable.ite measurableSet_Ici measurable_id measurable_const

omit [MeasurableSpace Ω] in
private lemma meas_add_c {α : Type*} [MeasurableSpace α] {f g : α → tState(dθ, dx, N)}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x + g x) :=
  (continuous_fst.add continuous_snd).measurable.comp (hf.prodMk hg)

omit [MeasurableSpace Ω] in
private lemma meas_sub_c {α : Type*} [MeasurableSpace α] {f g : α → tState(dθ, dx, N)}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x ↦ f x - g x) :=
  (continuous_fst.sub continuous_snd).measurable.comp (hf.prodMk hg)

omit [MeasurableSpace Ω] in
private lemma meas_smul_c {α : Type*} [MeasurableSpace α] {c : α → ℝ} {f : α → tState(dθ, dx, N)}
    (hc : Measurable c) (hf : Measurable f) : Measurable (fun x ↦ c x • f x) :=
  (continuous_fst.smul continuous_snd).measurable.comp (hc.prodMk hf)

omit [MeasurableSpace Ω] in
private lemma measurable_nat_floor_snd {α : Type*} [MeasurableSpace α]
    {F : ℕ → α → tState(dθ, dx, N)} (hF : ∀ k, Measurable (F k)) :
    Measurable (fun q : ℝ × α ↦ F ⌊clampNonnegC q.1⌋₊ q.2) := by
  have hcnt : Measurable (fun p : ℕ × α ↦ F p.1 p.2) := measurable_from_prod_countable_right hF
  exact measurable_of_eq_c (hcnt.comp
    ((measurable_clampNonnegC.comp measurable_fst).nat_floor.prodMk measurable_snd)) fun _ ↦ rfl

omit [MeasurableSpace Ω] in
private lemma measurable_comp_time_snd {α : Type*} [MeasurableSpace α]
    {G : ℝ → α → tState(dθ, dx, N)} (hG : Measurable (Function.uncurry G))
    {τ : ℝ → ℝ} (hτ : Measurable τ) : Measurable (fun q : ℝ × α ↦ G (τ q.1) q.2) :=
  measurable_of_eq_c (hG.comp ((hτ.comp measurable_fst).prodMk measurable_snd)) fun _ ↦ rfl

private lemma measurable_prod_tIplaCRescaleInterp_max {μ lam : ℝ} (hN : 0 < N)
    (hlam : 0 < lam) (U : tPair(dθ, dx) → ℝ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    Measurable (fun q : ℝ × Ω ↦ tIplaCRescaleIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k q.2) (z₀ q.2) ⌊clampNonnegC q.1⌋₊) ∧
      Measurable (fun q : ℝ × Ω ↦
        tIplaCRescaleInterp μ lam N U B (z₀ q.2) (clampNonnegC q.1) q.2) := by
  obtain ⟨hB0, hB_cont⟩ := bm_init_and_cont_c hB
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hZ_fl := measurable_nat_floor_snd fun k ↦
    measurable_tIplaCRescaleIter μ lam N U (measurable_tIplaBMIncrement hW) hz₀ k
  have ht_pos : Measurable (fun q : ℝ × Ω ↦ clampNonnegC q.1) :=
    measurable_clampNonnegC.comp measurable_fst
  have hτ_fl : Measurable (fun s : ℝ ↦ (⌊clampNonnegC s⌋₊ : ℝ)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp measurable_clampNonnegC.nat_floor
  have hfl_real : Measurable (fun q : ℝ × Ω ↦ (⌊clampNonnegC q.1⌋₊ : ℝ)) :=
    hτ_fl.comp measurable_fst
  have hW_unc : Measurable (Function.uncurry (tIplaScaledBM lam B)) :=
    measurable_of_eq_c ((tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp
      hW.measurable_uncurry) fun q ↦
      (tIplaFinToVecBM_tIplaVecToFinBM (tIplaScaledBM lam B) q.1 q.2).symm
  have hW_t := measurable_comp_time_snd hW_unc measurable_clampNonnegC
  have hW_fl := measurable_comp_time_snd hW_unc hτ_fl
  have hDr0 : Measurable (fun q : ℝ × Ω ↦ tIplaCRescaleDrift μ lam N U
      (tIplaCRescaleIter μ lam N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k q.2) (z₀ q.2) ⌊clampNonnegC q.1⌋₊)) :=
    (measurable_tIplaCRescaleDrift μ lam N U).comp hZ_fl
  have hDr_meas := meas_smul_c (ht_pos.sub hfl_real)
    (meas_smul_c (measurable_const (a := lam)) hDr0)
  have hG_meas := meas_smul_c (measurable_const (a := Real.sqrt (2 * lam / (N : ℝ))))
    (meas_sub_c hW_t hW_fl)
  refine ⟨hZ_fl, measurable_of_eq_c (meas_add_c (meas_add_c hZ_fl hDr_meas) hG_meas) fun q ↦
    (sub_eq_iff_eq_add'.mp (tIplaCRescaleInterp_sub_floor_eq μ lam hN U hB0 hB_cont z₀
      (clampNonnegC_nonneg q.1) q.2)).trans (add_assoc _ _ _).symm⟩

private lemma measurable_eval_tIplaCRescaleInterp {μ lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω) := by
  obtain ⟨_, hm_bar_unc⟩ := measurable_prod_tIplaCRescaleInterp_max (μ := μ) hN hlam U hz₀ hB
  refine measurable_of_eq_c (hm_bar_unc.comp ((measurable_const (a := s)).prodMk measurable_id))
    fun ω ↦ ?_
  change tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω =
    tIplaCRescaleInterp μ lam N U B (z₀ ω) (clampNonnegC s) ω
  rw [clampNonnegC_of_nonneg hs]

omit [MeasurableSpace Ω] in
private lemma pair_unrescale_cRescaleIter_eq (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (z₀ : Ω → tState(dθ, dx, N)) (k : ℕ) (i : Fin N) (ω : Ω) :
    tIplaStatePair (tIplaUnrescale N (tIplaCRescaleIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k)) i =
      tIplaCPair μ lam N U B z₀ k i ω := by
  have h1 : tIplaUnrescale N (tIplaCRescaleIter μ lam N U
      (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k) =
      tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
        (tIplaUnrescale N (z₀ ω)) k := by
    conv_lhs => rw [← tIplaRescale_tIplaUnrescale hN (z₀ ω), ← tIplaRescale_tIplaCIter μ lam hN]
    exact tIplaUnrescale_tIplaRescale hN _
  rw [h1]

omit [MeasurableSpace Ω] in
private lemma pair_unrescale_cRescaleInterp_eq (μ lam : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (z₀ : Ω → tState(dθ, dx, N)) (s : ℝ) (i : Fin N) (ω : Ω) :
    tIplaStatePair (tIplaUnrescale N (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω)) i =
      tIplaCInterpPair μ lam N U B z₀ s i ω := by
  have h1 : tIplaUnrescale N (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω) =
      tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀ ω)) s ω := by
    conv_lhs => rw [← tIplaRescale_tIplaUnrescale hN (z₀ ω)]
    rw [tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN, tIplaUnrescale_tIplaRescale hN]
  rw [h1]

private lemma one_add_add_pow_four_le {a b : ℝ} :
    ((1 + a + b) ^ 2) ^ 2 ≤ 27 * (1 + a ^ 4 + b ^ 4) := by
  have h1 : (1 + a + b) ^ 2 ≤ 3 * (1 + a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (1 - a), sq_nonneg (1 - b), sq_nonneg (a - b)]
  have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (1 - a ^ 2), sq_nonneg (1 - b ^ 2), sq_nonneg (a ^ 2 - b ^ 2)]

private lemma integrable_and_integral_cDiscrRem_le_core {μ lam L ℓ M₀ : ℝ}
    {U : tPair(dθ, dx) → ℝ} {z₀ : Ω → tState(dθ, dx, N)} {B : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 < lam) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hfl_4add : ∀ (k : ℕ) (i : Fin N),
      Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ k i ω‖ ^ (4 * (ℓ + 1))) P ∧
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ k i ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
          tIplaCMomentConst (2 * (ℓ + 1)) μ (tIplaDissipConst μ U) M₀ *
            (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)))
    (hfl_4ℓ : ∀ (k : ℕ) (i : Fin N),
      Integrable (fun ω ↦ ‖tIplaCPair μ lam N U B z₀ k i ω‖ ^ (4 * ℓ)) P ∧
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ k i ω‖ ^ (4 * ℓ) ∂P ≤
          tIplaCFourellConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ))
    (hbar_4ℓ : ∀ {s : ℝ}, 0 ≤ s → ∀ i : Fin N,
      Integrable (fun ω ↦ ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ (4 * ℓ)) P ∧
        ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ (4 * ℓ) ∂P ≤
          tIplaCInterpFourEllConst ℓ μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ (2 * ℓ))
    (hinc_4 : ∀ {s : ℝ}, 0 ≤ s → ∀ i : Fin N,
      Integrable (fun ω ↦
          ‖tIplaCInterpPair μ lam N U B z₀ s i ω - tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ 4) P ∧
        ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ s i ω -
            tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ 4 ∂P ≤
          lam ^ 2 * tIplaCIncrConst μ (tIplaDissipConst μ U) M₀ * (1 + (dθ : ℝ) + dx) ^ 2)
    {s : ℝ} (hs : 0 ≤ s) :
    let Z_fl := fun ω ↦ tIplaCRescaleIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊
    let Z_bar := fun ω ↦ tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω
    Integrable (fun ω ↦ cDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω)) P ∧
      ∫ ω, cDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω) ∂P ≤
        (lam ^ 2 * μ) * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) := by
  intro Z_fl Z_bar
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨_, _hL, hℓ, _⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  obtain ⟨hz₀_asm, hM₀, _⟩ := (hasUniformParticleInitialMoment_iff ℓ M₀ P z₀).mp hz₀
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hNp_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let b := tIplaDissipConst μ U; let D := 1 + (dθ : ℝ) + dx
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [show 0 ≤ (dθ : ℝ) + dx by positivity]
  set z₀' := hz₀_asm.aemeasurable.mk z₀
  have hz₀'_meas : Measurable z₀' := hz₀_asm.aemeasurable.measurable_mk
  have hz₀_ae : z₀ =ᵐ[P] z₀' := hz₀_asm.aemeasurable.ae_eq_mk
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hVfl_asm (i : Fin N) : AEStronglyMeasurable (tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i) P := by
    have hm : Measurable (tIplaCPair μ lam N U B z₀' ⌊s⌋₊ i) :=
      (tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
        (measurable_tIplaCIter μ lam N U (measurable_tIplaBMIncrement hW)
          ((tIplaUnrescale N).continuous.measurable.comp hz₀'_meas) ⌊s⌋₊)
    refine hm.aestronglyMeasurable.congr (hz₀_ae.symm.mono fun ω hω ↦ ?_)
    change tIplaStatePair (tIplaCIter μ lam N U _ (tIplaUnrescale N (z₀' ω)) ⌊s⌋₊) i =
      tIplaStatePair (tIplaCIter μ lam N U _ (tIplaUnrescale N (z₀ ω)) ⌊s⌋₊) i
    rw [hω]
  have hVbar_asm (i : Fin N) : AEStronglyMeasurable (tIplaCInterpPair μ lam N U B z₀ s i) P := by
    have hm_res := measurable_eval_tIplaCRescaleInterp (μ := μ) hN hlam U hz₀'_meas hB hs
    have hm : Measurable (tIplaCInterpPair μ lam N U B z₀' s i) :=
      measurable_of_eq_c ((tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
        ((tIplaUnrescale N).continuous.measurable.comp hm_res))
        fun ω ↦ (pair_unrescale_cRescaleInterp_eq μ lam hN U B z₀' s i ω).symm
    refine hm.aestronglyMeasurable.congr (hz₀_ae.symm.mono fun ω hω ↦ ?_)
    change tIplaStatePair (tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀' ω)) s ω) i =
      tIplaStatePair (tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀ ω)) s ω) i
    rw [hω]
  let A (i : Fin N) (ω : Ω) : ℝ :=
    (1 + ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ ℓ + ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ ℓ) ^ 2
  let B_inc (i : Fin N) (ω : Ω) : ℝ :=
    ‖tIplaCInterpPair μ lam N U B z₀ s i ω - tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ 2
  let cFourEll := 27 * (1 + tIplaCFourellConst ℓ μ b M₀ + tIplaCInterpFourEllConst ℓ μ b M₀)
  let cIncr := tIplaCIncrConst μ b M₀
  have hc4_nn : 0 ≤ cFourEll := by
    have := tIplaCFourellConst_nonneg (ℓ := ℓ) hμ hb_nn hM₀
    have := tIplaCInterpFourEllConst_nonneg (ℓ := ℓ) hμ hb_nn hM₀
    dsimp [cFourEll]; positivity
  have hci_nn : 0 ≤ cIncr := tIplaCIncrConst_nonneg hμ hb_nn hM₀
  have hpair_k3 (i : Fin N) : Integrable (fun ω ↦ A i ω * B_inc i ω) P ∧
      ∫ ω, A i ω * B_inc i ω ∂P ≤
        lam * (Real.sqrt cFourEll * Real.sqrt cIncr) * D ^ (2 * (ℓ + 1)) := by
    have hA_asm : AEStronglyMeasurable (A i) P :=
      (((aestronglyMeasurable_const.add
          ((hVfl_asm i).norm.aemeasurable.pow_const ℓ).aestronglyMeasurable).add
        ((hVbar_asm i).norm.aemeasurable.pow_const ℓ).aestronglyMeasurable).aemeasurable.pow_const
        2).aestronglyMeasurable
    have hB_asm : AEStronglyMeasurable (B_inc i) P :=
      (((hVbar_asm i).sub (hVfl_asm i)).norm.aemeasurable.pow_const 2).aestronglyMeasurable
    have hA2_pt ω : (A i ω) ^ 2 ≤ 27 * (1 + ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * ℓ) +
        ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ (4 * ℓ)) := by
      have hp1 : (‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ ℓ) ^ 4 =
          ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * ℓ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; push_cast; ring_nf
      have hp2 : (‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ ℓ) ^ 4 =
          ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ (4 * ℓ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (norm_nonneg _)]; push_cast; ring_nf
      dsimp only [A]; rw [← hp1, ← hp2]; exact one_add_add_pow_four_le
    obtain ⟨hfl_i_int, hfl_i_le⟩ := hfl_4ℓ ⌊s⌋₊ i
    obtain ⟨hbar_i_int, hbar_i_le⟩ := hbar_4ℓ hs i
    obtain ⟨hinc_i_int, hinc_i_le⟩ := hinc_4 hs i
    have h1_fl : Integrable (fun ω ↦ 1 + ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * ℓ)) P :=
      (integrable_const (1 : ℝ)).add hfl_i_int
    have hA2_dom : Integrable (fun ω ↦ 27 * (1 + ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * ℓ) +
        ‖tIplaCInterpPair μ lam N U B z₀ s i ω‖ ^ (4 * ℓ))) P :=
      (h1_fl.add hbar_i_int).const_mul 27
    have hA2_int : Integrable (fun ω ↦ (A i ω) ^ 2) P :=
      hA2_dom.mono' (hA_asm.aemeasurable.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hA2_pt ω)
    have hB2_int : Integrable (fun ω ↦ (B_inc i ω) ^ 2) P := by
      simpa only [B_inc, ← pow_mul] using hinc_i_int
    obtain ⟨hAB_int, hAB_cs⟩ := integrable_and_integral_mul_le_sqrt_c hA_asm hB_asm hA2_int hB2_int
    refine ⟨hAB_int, ?_⟩
    have hIA_le : ∫ ω, (A i ω) ^ 2 ∂P ≤ cFourEll * D ^ (2 * ℓ) := by
      have hm := integral_mono hA2_int hA2_dom hA2_pt
      rw [integral_const_mul, integral_add h1_fl hbar_i_int,
        integral_add (integrable_const _) hfl_i_int, integral_const, smul_eq_mul, probReal_univ,
        one_mul] at hm
      have hD2ℓ : 1 ≤ D ^ (2 * ℓ) := Real.one_le_rpow hD1 (by positivity)
      exact hm.trans (by
        dsimp [cFourEll, b, D] at hfl_i_le hbar_i_le ⊢
        nlinarith [mul_le_mul_of_nonneg_left hD2ℓ (by norm_num : (0 : ℝ) ≤ 27)])
    have hIB_le : ∫ ω, (B_inc i ω) ^ 2 ∂P ≤ lam ^ 2 * cIncr * D ^ 2 := by
      rw [show ∫ ω, (B_inc i ω) ^ 2 ∂P = ∫ ω, ‖tIplaCInterpPair μ lam N U B z₀ s i ω -
          tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ 4 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by dsimp [B_inc]; ring)]
      exact hinc_i_le
    have hsqrtA : Real.sqrt (∫ ω, (A i ω) ^ 2 ∂P) ≤ Real.sqrt cFourEll * D ^ ℓ :=
      (Real.sqrt_le_sqrt hIA_le).trans_eq (by
        rw [← rpow_sq_eq_two_mul_c (by positivity : 0 ≤ D), Real.sqrt_mul hc4_nn,
          Real.sqrt_sq (by positivity)])
    have hsqrtB : Real.sqrt (∫ ω, (B_inc i ω) ^ 2 ∂P) ≤ lam * Real.sqrt cIncr * D :=
      (Real.sqrt_le_sqrt hIB_le).trans_eq (by
        rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hci_nn), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hlam.le, Real.sqrt_sq (by positivity)])
    have hD_prod : D ^ ℓ * D ≤ D ^ (2 * (ℓ + 1)) := by
      rw [← Real.rpow_add_one (by positivity : D ≠ 0)]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
    calc ∫ ω, A i ω * B_inc i ω ∂P
        ≤ (Real.sqrt cFourEll * D ^ ℓ) * (lam * Real.sqrt cIncr * D) :=
          hAB_cs.trans (mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity))
      _ = lam * (Real.sqrt cFourEll * Real.sqrt cIncr) * (D ^ ℓ * D) := by ring
      _ ≤ lam * (Real.sqrt cFourEll * Real.sqrt cIncr) * D ^ (2 * (ℓ + 1)) := by gcongr
  let c1 := 4 * (tameApproxConst L ℓ μ U) ^ 2 * lam ^ 2 / μ
  let c3 := 2 * L ^ 2 * lam / (μ * (N : ℝ))
  have hrem_pt ω : cDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω) =
      c1 * (1 + (N : ℝ)⁻¹ * ∑ i : Fin N, ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1))) +
        c3 * ∑ i : Fin N, A i ω * B_inc i ω := by
    dsimp only [cDiscrRem, c1, c3, A, B_inc, Z_fl, Z_bar]
    simp_rw [pair_unrescale_cRescaleIter_eq μ lam hN U B z₀ ⌊s⌋₊ _ ω,
      pair_unrescale_cRescaleInterp_eq μ lam hN U B z₀ s _ ω]
  have hsum_4add_int : Integrable (fun ω ↦ ∑ i : Fin N,
      ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1))) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hfl_4add ⌊s⌋₊ i).1
  have hk2_term_int : Integrable (fun ω ↦ 1 + (N : ℝ)⁻¹ * ∑ i : Fin N,
      ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1))) P :=
    (integrable_const (1 : ℝ)).add (hsum_4add_int.const_mul (N : ℝ)⁻¹)
  have hsum_AB_int : Integrable (fun ω ↦ ∑ i : Fin N, A i ω * B_inc i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hpair_k3 i).1
  refine ⟨(funext hrem_pt) ▸ (hk2_term_int.const_mul c1).add (hsum_AB_int.const_mul c3), ?_⟩
  let cTame := (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)
  let cK2 := 4 * cTame ^ 2 * (1 + tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀)
  have hk2_int : c1 * ∫ ω, (1 + (N : ℝ)⁻¹ * ∑ i : Fin N,
        ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1))) ∂P ≤
      (lam ^ 2 / μ) * cK2 * D ^ (2 * (ℓ + 1)) := by
    rw [integral_add (integrable_const _) (hsum_4add_int.const_mul _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ ↦ (hfl_4add ⌊s⌋₊ i).1]
    have hmean_le : (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
        tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀ * D ^ (2 * (ℓ + 1)) := by
      have hs_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hfl_4add ⌊s⌋₊ i).2
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs_le
      exact (mul_le_mul_of_nonneg_left hs_le (by positivity)).trans_eq
        (by dsimp [b, D]; field_simp [hNp_pos.ne'])
    have hD22 : 1 ≤ D ^ (2 * (ℓ + 1)) := Real.one_le_rpow hD1 (by positivity)
    have h1_sum : 1 + (N : ℝ)⁻¹ * ∑ i : Fin N,
        ∫ ω, ‖tIplaCPair μ lam N U B z₀ ⌊s⌋₊ i ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
        (1 + tIplaCMomentConst (2 * (ℓ + 1)) μ b M₀) * D ^ (2 * (ℓ + 1)) :=
      (add_le_add le_rfl hmean_le).trans (by linear_combination hD22)
    exact (mul_le_mul_of_nonneg_left h1_sum (by dsimp [c1]; positivity)).trans_eq
      (by dsimp [c1, cK2, cTame, b]; rw [tameApproxConst_eq_c hμ U]; ring)
  have hk3_int : c3 * ∫ ω, (∑ i : Fin N, A i ω * B_inc i ω) ∂P ≤
      (lam ^ 2 / μ) * (2 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) * D ^ (2 * (ℓ + 1)) := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hpair_k3 i).1]
    have hs_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hpair_k3 i).2
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hs_le
    exact (mul_le_mul_of_nonneg_left hs_le (by dsimp [c3]; positivity)).trans_eq
      (by dsimp [c3]; field_simp [hμ.ne', hNp_pos.ne'])
  have hsq_const : (tIplaCDiscretizationConst M₀ μ b ℓ L) ^ 2 =
      (cK2 + 2 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) / μ ^ 2 := by
    rw [tIplaCDiscretizationConst_def, div_pow, Real.sq_sqrt]
    have := tIplaCMomentConst_nonneg (q := 2 * (ℓ + 1)) hμ hb_nn hM₀
    positivity
  simp_rw [hrem_pt]
  rw [integral_add (hk2_term_int.const_mul c1) (hsum_AB_int.const_mul c3),
    integral_const_mul, integral_const_mul]
  refine (add_le_add hk2_int hk3_int).trans_eq ?_
  dsimp [b, D] at hsq_const ⊢; rw [hsq_const]; field_simp [hμ.ne']

private lemma cCont_discretization_sq_core {μ lam L ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 < lam) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (hZ : SolvesCContIPS z₀ U B P Z)
    (hrem_le : ∀ {s : ℝ}, 0 ≤ s →
      Integrable (fun ω ↦ cDiscrRem μ lam L ℓ N U
        (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω)) P ∧
      ∫ ω, cDiscrRem μ lam L ℓ N U
        (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω) ∂P ≤
        (lam ^ 2 * μ) * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)))
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦
        ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P ∧
      ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ∂P ≤
        lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  obtain ⟨hz₀_asm, _, _⟩ := (hasUniformParticleInitialMoment_iff ℓ M₀ P z₀).mp hz₀
  let α := lam * μ; have hα_pos : 0 < α := mul_pos hlam hμ
  set z₀' := hz₀_asm.aemeasurable.mk z₀
  have hz₀'_meas : Measurable z₀' := hz₀_asm.aemeasurable.measurable_mk
  have hz₀_ae : z₀ =ᵐ[P] z₀' := hz₀_asm.aemeasurable.ae_eq_mk
  obtain ⟨hm_fl_unc, hm_bar_unc⟩ :=
    measurable_prod_tIplaCRescaleInterp_max (μ := μ) hN hlam U hz₀'_meas hB
  let e_t ω := tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω
  have he_asm : AEStronglyMeasurable e_t P :=
    ((measurable_eval_tIplaCRescaleInterp (μ := μ) hN hlam U hz₀'_meas hB ht).sub
      (hZ.measurable_eval (lam * t))).aestronglyMeasurable.congr
      (hz₀_ae.symm.mono fun ω hω ↦ by dsimp [e_t]; rw [hω])
  let F_max (s : ℝ) (ω : Ω) := Real.exp (α * s) * cDiscrRem μ lam L ℓ N U
    (tIplaCRescaleIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀' ω) ⌊clampNonnegC s⌋₊)
    (tIplaCRescaleInterp μ lam N U B (z₀' ω) (clampNonnegC s) ω)
  have hF_meas : Measurable (Function.uncurry F_max) := by
    change Measurable fun q : ℝ × Ω ↦ F_max q.1 q.2
    dsimp only [F_max, cDiscrRem]
    have hp_fl (i : Fin N) := (tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
      ((tIplaUnrescale N).continuous.measurable.comp hm_fl_unc)
    have hp_bar (i : Fin N) := (tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
      ((tIplaUnrescale N).continuous.measurable.comp hm_bar_unc)
    exact (Real.continuous_exp.measurable.comp (measurable_fst.const_mul α)).mul
      ((measurable_const.mul (measurable_const.add (measurable_const.mul
          (Finset.measurable_sum Finset.univ fun i _ ↦ (hp_fl i).norm.pow_const _)))).add
        (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (((measurable_const.add ((hp_fl i).norm.pow_const _)).add
            ((hp_bar i).norm.pow_const _)).pow_const 2).mul
              (((hp_bar i).sub (hp_fl i)).norm.pow_const 2))))
  let C_disc := tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L
  let D_pow := (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1))
  let K_rem := (lam ^ 2 * μ) * C_disc ^ 2 * D_pow
  have hK_nn : 0 ≤ K_rem := by dsimp [K_rem, D_pow]; positivity
  have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal (‖e_t ω‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (α * t))⁻¹ * ∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω) := by
    filter_upwards [ae_cDiscr_duhamel hU_lip hU_sc hN hlam hB hZ, hz₀_ae] with ω hω hzω
    obtain ⟨hi_ω, hle_ω⟩ := hω t ht
    have hmul_inv : ‖e_t ω‖ ^ 2 ≤ (Real.exp (α * t))⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (α * s) *
        cDiscrRem μ lam L ℓ N U (tIplaCRescaleIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaCRescaleInterp μ lam N U B (z₀ ω) s ω) := by
      have hm := mul_le_mul_of_nonneg_left hle_ω (inv_nonneg.mpr (Real.exp_pos (α * t)).le)
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul] at hm
    refine (ENNReal.ofReal_le_ofReal hmul_inv).trans_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
      intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi_ω)
        (.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le (cDiscrRem_nonneg hμ hlam.le N U _ _))]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp [F_max]; rw [clampNonnegC_of_nonneg hs.1.le, hzω]
  have hc_expK : Continuous (fun s : ℝ ↦ Real.exp (α * s) * K_rem) :=
    (Real.continuous_exp.comp ((continuous_const (y := α)).mul continuous_id)).mul continuous_const
  have hl_int : ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (α * t)) * ENNReal.ofReal (K_rem / α) := by
    calc ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P
        = ∫⁻ s in Ioc 0 t, (∫⁻ ω, ENNReal.ofReal (F_max s ω) ∂P) :=
          lintegral_lintegral_swap (hF_meas.comp measurable_swap).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (α * s) * K_rem) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
          obtain ⟨hint_s, hle_s⟩ := hrem_le (clampNonnegC_nonneg s)
          let F_orig ω := Real.exp (α * s) * cDiscrRem μ lam L ℓ N U
            (tIplaCRescaleIter μ lam N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
              (z₀ ω) ⌊clampNonnegC s⌋₊)
            (tIplaCRescaleInterp μ lam N U B (z₀ ω) (clampNonnegC s) ω)
          have hl_eq : (∫⁻ ω, ENNReal.ofReal (F_max s ω) ∂P) =
              ∫⁻ ω, ENNReal.ofReal (F_orig ω) ∂P :=
            lintegral_congr_ae (hz₀_ae.symm.mono fun ω hω ↦ by dsimp [F_max, F_orig]; rw [hω])
          have hnn : ∀ ω, 0 ≤ F_orig ω := fun ω ↦
            mul_nonneg (Real.exp_pos _).le (cDiscrRem_nonneg hμ hlam.le N U _ _)
          rw [hl_eq, ← ofReal_integral_eq_lintegral_ofReal (hint_s.const_mul _) (.of_forall hnn),
            show ∫ ω, F_orig ω ∂P = Real.exp (α * s) * ∫ ω, cDiscrRem μ lam L ℓ N U
              (tIplaCRescaleIter μ lam N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
                (z₀ ω) ⌊clampNonnegC s⌋₊)
              (tIplaCRescaleInterp μ lam N U B (z₀ ω) (clampNonnegC s) ω) ∂P from
              integral_const_mul _ _]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle_s (Real.exp_pos _).le)
      _ = ENNReal.ofReal (∫ s in (0 : ℝ)..t, Real.exp (α * s) * K_rem) := by
          rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hc_expK.intervalIntegrable 0 t))
            (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le hK_nn)]
      _ ≤ ENNReal.ofReal (Real.exp (α * t) * (K_rem / α)) := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s ↦ (Real.exp (α * s) / α) * K_rem)
            (f' := fun s ↦ Real.exp (α * s) * K_rem)
            (fun s _ ↦ (((Real.hasDerivAt_exp (α * s)).comp s
              ((hasDerivAt_id s).const_mul α)).div_const α |>.mul_const K_rem).congr_deriv
                (by field_simp [hα_pos.ne']))
            (hc_expK.intervalIntegrable 0 t)
          rw [hftc, mul_zero, Real.exp_zero]
          exact ENNReal.ofReal_le_ofReal (by
            have : 0 ≤ (1 / α) * K_rem := by positivity
            linarith [show (Real.exp (α * t) / α) * K_rem - (1 / α) * K_rem =
              Real.exp (α * t) * (K_rem / α) - (1 / α) * K_rem by ring])
      _ = ENNReal.ofReal (Real.exp (α * t)) * ENNReal.ofReal (K_rem / α) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
  have hl_bound : ∫⁻ ω, ENNReal.ofReal (‖e_t ω‖ ^ 2) ∂P ≤ ENNReal.ofReal (K_rem / α) := by
    calc ∫⁻ ω, ENNReal.ofReal (‖e_t ω‖ ^ 2) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (α * t))⁻¹ *
            (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P := lintegral_mono_ae hae_le
      _ = ENNReal.ofReal (Real.exp (α * t))⁻¹ *
            ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (α * t))⁻¹ *
            (ENNReal.ofReal (Real.exp (α * t)) * ENNReal.ofReal (K_rem / α)) :=
          mul_le_mul_right hl_int _
      _ = ENNReal.ofReal (K_rem / α) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
            inv_mul_cancel₀ (Real.exp_pos _).ne', ENNReal.ofReal_one, one_mul]
  have he2_int : Integrable (fun ω ↦ ‖e_t ω‖ ^ 2) P :=
    ⟨(he_asm.norm.aemeasurable.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hl_bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hK_div : K_rem / α = lam * C_disc ^ 2 * D_pow := by
    dsimp [K_rem, α]; field_simp [hlam.ne', hμ.ne']
  refine ⟨he2_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    he2_int.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_bound).trans_eq
    (by rw [ENNReal.toReal_ofReal (div_nonneg hK_nn hα_pos.le), hK_div])

private lemma theta_cInterp_and_wasserstein_core {μ lam L ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}
    (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 < lam) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ)
    (he_pack : Integrable (fun ω ↦
        ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) (n : ℝ) ω - Z (lam * (n : ℝ)) ω‖ ^ 2) P ∧
      ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) (n : ℝ) ω - Z (lam * (n : ℝ)) ω‖ ^ 2 ∂P ≤
        lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1))) :
    (Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
          (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1)) ∧
    (Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1)) ∧
    (TauCeti.wassersteinEDist 2
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.sqrt lam *
        tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1))) := by
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  obtain ⟨hz₀_asm, hM₀, _⟩ := (hasUniformParticleInitialMoment_iff ℓ M₀ P z₀).mp hz₀
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  obtain ⟨he_int, he_le⟩ := he_pack
  let f : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
    (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)
  let g : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦
    tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))
  have hf_interp ω : tIplaStateTheta (tIplaCInterp μ lam N U B
      (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) = f ω := by dsimp only [f]; rw [tIplaCInterp_nat]
  have hθ_eq ω : f ω - g ω =
      tIplaStateTheta (tIplaCRescaleInterp μ lam N U B (z₀ ω) (n : ℝ) ω -
        Z (lam * (n : ℝ)) ω) := by
    dsimp only [g]
    rw [← hf_interp ω, ← tIplaStateTheta_tIplaRescale (tIplaCInterp μ lam N U B
        (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω),
      ← tIplaCRescaleInterp_eq_tIplaRescale_tIplaCInterp μ lam hN,
      tIplaRescale_tIplaUnrescale hN, tIplaStateTheta_tIplaUnrescale, tIplaStateTheta_sub]
  set z₀' := hz₀_asm.aemeasurable.mk z₀
  have hz₀'_meas : Measurable z₀' := hz₀_asm.aemeasurable.measurable_mk
  have hz₀_ae : z₀ =ᵐ[P] z₀' := hz₀_asm.aemeasurable.ae_eq_mk
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hf_aem : AEMeasurable f P :=
    (measurable_tIplaStateTheta.comp (measurable_tIplaCIter μ lam N U
      (measurable_tIplaBMIncrement hW) ((tIplaUnrescale N).continuous.measurable.comp hz₀'_meas)
      n)).aemeasurable.congr (hz₀_ae.symm.mono fun ω hω ↦ by dsimp [f]; rw [hω])
  have hg_meas : Measurable g := measurable_tIplaStateTheta.comp
    ((tIplaUnrescale N).continuous.measurable.comp (hZ.measurable_eval (lam * (n : ℝ))))
  have hpt ω : ‖f ω - g ω‖ ^ 2 ≤
      ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) (n : ℝ) ω - Z (lam * (n : ℝ)) ω‖ ^ 2 := by
    rw [hθ_eq ω]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_tIplaStateTheta_le _) 2
  have hfg_int : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P :=
    he_int.mono' (((hf_aem.aestronglyMeasurable.sub
      hg_meas.aestronglyMeasurable).norm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  have hC_pos := tIplaCDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn hM₀
  let D := 1 + (dθ : ℝ) + dx
  have hfg_le : Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L * D ^ (ℓ + 1) := by
    refine (Real.sqrt_le_sqrt ((integral_mono hfg_int he_int hpt).trans he_le)).trans_eq ?_
    change Real.sqrt (lam * _ ^ 2 * D ^ (2 * (ℓ + 1))) = _
    rw [← rpow_sq_eq_two_mul_c (by dsimp [D]; positivity : 0 ≤ D),
      Real.sqrt_mul (mul_nonneg hlam.le (sq_nonneg _)), Real.sqrt_mul hlam.le,
      Real.sqrt_sq hC_pos.le, Real.sqrt_sq (by dsimp [D]; positivity)]
  have hinterp_le : Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
        (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) - g ω‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L * D ^ (ℓ + 1) :=
    le_of_eq_of_le (congrArg Real.sqrt (integral_congr_ae (.of_forall fun ω ↦ by
      dsimp only; rw [hf_interp ω]))) hfg_le
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (f ω, g ω)) (P.map f) (P.map g) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf_aem hg_meas.aemeasurable rfl rfl
  have hw := (TauCeti.wassersteinEDist_le hcoup 2).trans_eq
    (eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (hf_aem.prodMk hg_meas.aemeasurable))
  have heLp : eLpNorm ((fun z : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dθ) ↦
        edist z.1 z.2) ∘ fun ω ↦ (f ω, g ω)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_edist.comp_aemeasurable
        (hf_aem.prodMk hg_meas.aemeasurable)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Function.comp_apply, eDist_eq_eNorm_sub, eNorm_eq_self]
    have hl : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (‖f ω - g ω‖ ^ 2) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hfg_int (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
      ← Real.sqrt_eq_rpow]
  exact ⟨hinterp_le, hfg_le, (hw.trans_eq heLp).trans (ENNReal.ofReal_le_ofReal hfg_le)⟩

/-! #### Case 1 (`A3-i` / `HasCoordDissipativity`, `0 < lam < 1 / (4 * μ)`) -/

section CoordDissip
variable {μ lam L ℓ M₀ : ℝ} {U : tPair(dθ, dx) → ℝ}
  {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}

private lemma cCont_sq_coordDissip_pack (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦
        ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P ∧
      ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ∂P ≤
        lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) := by
  have hℓ : 0 < ℓ := ((hasPolyLipGrad_iff L ℓ U).mp hU_lip).2.2.1
  exact cCont_discretization_sq_core hU_lip hU_sc hN hlam.1 hz₀ hB hZ
    (fun hs ↦ integrable_and_integral_cDiscrRem_le_core hU_lip hU_sc hN hlam.1 hz₀ hB
      (fun k i ↦ lemma6_tIPLAc_coordDissip_four_add_moment hU_cd hN hlam.1.le hlam.2 hℓ.le
        hz₀ hB hzB k i)
      (fun k i ↦ lemma6_tIPLAc_coordDissip_four_ell_moment hU_cd hN hlam.1.le hlam.2 hℓ
        hz₀ hB hzB k i)
      (fun hs' i ↦ ⟨integrable_tIplaCInterpPair_rpow_four_ell_coordDissip hU_cd hN hlam.1.le
          hlam.2 hℓ hz₀ hB hzB hs' i,
        integral_tIplaCInterpPair_rpow_four_ell_le_coordDissip hU_cd hN hlam.1.le hlam.2 hℓ
          hz₀ hB hzB hs' i⟩)
      (fun hs' i ↦ ⟨integrable_tIplaCInterpPair_sub_floor_pow_four_coordDissip hU_cd hN hlam.1.le
          hlam.2 hℓ.le hz₀ hB hzB hs' i,
        integral_tIplaCInterpPair_sub_floor_pow_four_le_coordDissip hU_cd hN hlam.1.le hlam.2
          hℓ.le hz₀ hB hzB hs' i⟩) hs) ht

/-- `L²(P)` integrability of the rescaled discretization error under decoupled coordinate
dissipativity (`HasCoordDissipativity`, `0 < lam < 1 / (4 * μ)`). -/
theorem integrable_tIplaCRescaleInterp_sub_cCont_sq_coordDissip (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P :=
  (cCont_sq_coordDissip_pack hU_lip hU_sc hU_cd hN hlam hz₀ hB hzB hZ ht).1

/-- Continuous-time rescaled `L²` discretization error bound between `tIplaCRescaleInterp` and
`Z (lam * t)` under decoupled coordinate dissipativity (`HasCoordDissipativity`) for `t ≥ 0` and
`lam ∈ Ioo 0 (1 / (4 * μ))`. -/
theorem integral_tIplaCRescaleInterp_sub_cCont_sq_le_coordDissip (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ∂P ≤
      lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
        (1 + (dθ : ℝ) + dx) ^ (2 * (ℓ + 1)) :=
  (cCont_sq_coordDissip_pack hU_lip hU_sc hU_cd hN hlam hz₀ hB hzB hZ ht).2

/-- Explicit-constant grid-point `L²` parameter discretization bound for `tIplaCInterp` under
decoupled coordinate dissipativity (`HasCoordDissipativity`, `0 < lam < 1 / (4 * μ)`). -/
theorem prop6_tIPLAc_coordDissip_discretization_explicit (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
          (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coordDissip_pack hU_lip hU_sc hU_cd hN hlam hz₀ hB hzB hZ (Nat.cast_nonneg n))).1

/-- Explicit-constant grid-point `L²` parameter discretization bound for discrete `tIPLAc`
iterates `tIplaCIter` under decoupled coordinate dissipativity (`HasCoordDissipativity`). -/
theorem prop6_tIPLAc_coordDissip_discretization_iter_explicit (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coordDissip_pack hU_lip hU_sc hU_cd hN hlam hz₀ hB hzB hZ (Nat.cast_nonneg n))).2.1

/-- Grid-point `L²` parameter discretization bound for `tIplaCInterp` under decoupled coordinate
dissipativity across all step sizes `lam ∈ Ioo 0 lam₀` and all `n : ℕ` when `lam₀ < 1 / (4 * μ)`. -/
theorem prop6_tIPLAc_coordDissip_discretization (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {lam₀ : ℝ} (hlam₀ : lam₀ < 1 / (4 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
            (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
          tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
        Real.sqrt lam * C * (1 + (dθ : ℝ) + dx) ^ (ℓ + 1) := by
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM₀ : 0 ≤ M₀ := ((hasUniformParticleInitialMoment_iff ℓ M₀ P z₀).mp hz₀).2.1
  exact ⟨tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L,
    tIplaCDiscretizationConst_pos hμ hb_nn hM₀, fun lam hlam n ↦
      prop6_tIPLAc_coordDissip_discretization_explicit hU_lip hU_sc hU_cd hN
        ⟨hlam.1, hlam.2.trans hlam₀⟩ hz₀ hB hzB hZ n⟩

/-- `2`-Wasserstein discretization error bound between the parameter law of `tIplaCIter` and the
parameter law of the unrescaled continuous IPS at time `lam * n` under decoupled coordinate
dissipativity. -/
theorem prop6_tIPLAc_coordDissip_discretization_wasserstein (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_cd : HasCoordDissipativity μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (4 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    TauCeti.wassersteinEDist 2
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) + dx) ^ (ℓ + 1)) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coordDissip_pack hU_lip hU_sc hU_cd hN hlam hz₀ hB hzB hZ (Nat.cast_nonneg n))).2.2

end CoordDissip

/-! #### Case 2 (`A3-ii` / `HasCoupledCoordDissipativity`, `0 < lam < 1 / (8 * μ)`) -/

section CoupledCoordDissip
variable {d : ℕ} {μ ρ lam L ℓ M₀ : ℝ} {U : tPair(d, d) → ℝ}
  {z₀ : Ω → tState(d, d, N)} {B Z : ℝ → Ω → tState(d, d, N)}

private lemma cCont_sq_coupledCoordDissip_pack (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦
        ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P ∧
      ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ∂P ≤
        lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (d : ℝ) + d) ^ (2 * (ℓ + 1)) := by
  have hℓ : 0 < ℓ := ((hasPolyLipGrad_iff L ℓ U).mp hU_lip).2.2.1
  exact cCont_discretization_sq_core hU_lip hU_sc hN hlam.1 hz₀ hB hZ
    (fun hs ↦ integrable_and_integral_cDiscrRem_le_core hU_lip hU_sc hN hlam.1 hz₀ hB
      (fun k i ↦ lemma6_tIPLAc_coupledCoordDissip_four_add_moment hU_ccd hN hlam.1.le hlam.2 hℓ.le
        hz₀ hB hzB k i)
      (fun k i ↦ lemma6_tIPLAc_coupledCoordDissip_four_ell_moment hU_ccd hN hlam.1.le hlam.2 hℓ
        hz₀ hB hzB k i)
      (fun hs' i ↦ ⟨integrable_tIplaCInterpPair_rpow_four_ell_coupledCoordDissip hU_ccd hN
          hlam.1.le hlam.2 hℓ hz₀ hB hzB hs' i,
        integral_tIplaCInterpPair_rpow_four_ell_le_coupledCoordDissip hU_ccd hN hlam.1.le hlam.2
          hℓ hz₀ hB hzB hs' i⟩)
      (fun hs' i ↦ ⟨integrable_tIplaCInterpPair_sub_floor_pow_four_coupledCoordDissip hU_ccd hN
          hlam.1.le hlam.2 hℓ.le hz₀ hB hzB hs' i,
        integral_tIplaCInterpPair_sub_floor_pow_four_le_coupledCoordDissip hU_ccd hN hlam.1.le
          hlam.2 hℓ.le hz₀ hB hzB hs' i⟩) hs) ht

/-- `L²(P)` integrability of the rescaled discretization error under coupled coordinate
dissipativity (`HasCoupledCoordDissipativity`, `0 < lam < 1 / (8 * μ)`). -/
theorem integrable_tIplaCRescaleInterp_sub_cCont_sq_coupledCoordDissip
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P :=
  (cCont_sq_coupledCoordDissip_pack hU_lip hU_sc hU_ccd hN hlam hz₀ hB hzB hZ ht).1

/-- Continuous-time rescaled `L²` discretization error bound between `tIplaCRescaleInterp` and
`Z (lam * t)` under coupled coordinate dissipativity (`HasCoupledCoordDissipativity`,
`0 < lam < 1 / (8 * μ)`). -/
theorem integral_tIplaCRescaleInterp_sub_cCont_sq_le_coupledCoordDissip
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖tIplaCRescaleInterp μ lam N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ∂P ≤
      lam * (tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L) ^ 2 *
        (1 + (d : ℝ) + d) ^ (2 * (ℓ + 1)) :=
  (cCont_sq_coupledCoordDissip_pack hU_lip hU_sc hU_ccd hN hlam hz₀ hB hzB hZ ht).2

/-- Explicit-constant grid-point `L²` parameter discretization bound for `tIplaCInterp` under
coupled coordinate dissipativity (`HasCoupledCoordDissipativity`, `0 < lam < 1 / (8 * μ)`). -/
theorem prop6_tIPLAc_coupledCoordDissip_discretization_explicit (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
          (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (d : ℝ) + d) ^ (ℓ + 1) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coupledCoordDissip_pack hU_lip hU_sc hU_ccd hN hlam hz₀ hB hzB hZ
      (Nat.cast_nonneg n))).1

/-- Explicit-constant grid-point `L²` parameter discretization bound for discrete `tIPLAc`
iterates `tIplaCIter` under coupled coordinate dissipativity (`HasCoupledCoordDissipativity`). -/
theorem prop6_tIPLAc_coupledCoordDissip_discretization_iter_explicit
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U)
    (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (d : ℝ) + d) ^ (ℓ + 1) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coupledCoordDissip_pack hU_lip hU_sc hU_ccd hN hlam hz₀ hB hzB hZ
      (Nat.cast_nonneg n))).2.1

/-- Grid-point `L²` parameter discretization bound for `tIplaCInterp` under coupled coordinate
dissipativity across all step sizes `lam ∈ Ioo 0 lam₀` and all `n : ℕ` when `lam₀ < 1 / (8 * μ)`. -/
theorem prop6_tIPLAc_coupledCoordDissip_discretization (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {lam₀ : ℝ} (hlam₀ : lam₀ < 1 / (8 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaCInterp μ lam N U B
            (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
          tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
        Real.sqrt lam * C * (1 + (d : ℝ) + d) ^ (ℓ + 1) := by
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hM₀ : 0 ≤ M₀ := ((hasUniformParticleInitialMoment_iff ℓ M₀ P z₀).mp hz₀).2.1
  exact ⟨tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L,
    tIplaCDiscretizationConst_pos hμ hb_nn hM₀, fun lam hlam n ↦
      prop6_tIPLAc_coupledCoordDissip_discretization_explicit hU_lip hU_sc hU_ccd hN
        ⟨hlam.1, hlam.2.trans hlam₀⟩ hz₀ hB hzB hZ n⟩

/-- `2`-Wasserstein discretization error bound between the parameter law of `tIplaCIter` and the
parameter law of the unrescaled continuous IPS at time `lam * n` under coupled coordinate
dissipativity. -/
theorem prop6_tIPLAc_coupledCoordDissip_discretization_wasserstein (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hU_ccd : HasCoupledCoordDissipativity μ ρ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 (1 / (8 * μ))) (hz₀ : HasUniformParticleInitialMoment ℓ M₀ P z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hZ : SolvesCContIPS z₀ U B P Z) (n : ℕ) :
    TauCeti.wassersteinEDist 2
        (P.map fun ω ↦ tIplaStateTheta (tIplaCIter μ lam N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.sqrt lam * tIplaCDiscretizationConst M₀ μ (tIplaDissipConst μ U) ℓ L *
        (1 + (d : ℝ) + d) ^ (ℓ + 1)) :=
  (theta_cInterp_and_wasserstein_core hU_sc hN hlam.1 hz₀ hB hZ n
    (cCont_sq_coupledCoordDissip_pack hU_lip hU_sc hU_ccd hN hlam hz₀ hB hzB hZ
      (Nat.cast_nonneg n))).2.2

end CoupledCoordDissip
end PropositionSix

end Papers.arxiv_2403_19587

end
end
