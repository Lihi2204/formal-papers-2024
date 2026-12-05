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
public import Papers.arxiv_2403_19587.UniformMoments
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Discretization Error Estimate for Uniformly Tamed Interacting Particle Langevin (`tIPLAu`)

Pathwise noise cancellation, drift-error splitting (`k₁ + k₂ + k₃`), piecewise `C¹` Duhamel
contraction, Tonelli integration, and `L²` / `2`-Wasserstein discretization error bounds for
Algorithm 1 (`tIPLAu`) of Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the
Interacting Particle Langevin Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`).

## Main declarations

* `Papers.arxiv_2403_19587.tIplaUDiscretizationConst`,
  `Papers.arxiv_2403_19587.tIplaUDiscretizationConst_def`,
  `Papers.arxiv_2403_19587.tIplaUDiscretizationConst_pos`.
* `Papers.arxiv_2403_19587.integrable_tIplaURescaleInterp_sub_uCont_sq`,
  `Papers.arxiv_2403_19587.integral_tIplaURescaleInterp_sub_uCont_sq_le`.
* `Papers.arxiv_2403_19587.prop5_tIPLAu_discretization_explicit`,
  `Papers.arxiv_2403_19587.prop5_tIPLAu_discretization_iter_explicit`,
  `Papers.arxiv_2403_19587.prop5_tIPLAu_discretization`,
  `Papers.arxiv_2403_19587.prop5_tIPLAu_discretization_wasserstein`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Section 3.3 (`\hypertarget{Prop5}{}\label{Proposition5}`, lines 276–281):
    `prop5_tIPLAu_discretization_explicit`, `prop5_tIPLAu_discretization_iter_explicit`,
    `prop5_tIPLAu_discretization`, `prop5_tIPLAu_discretization_wasserstein`.
  * Section 3.4 (`\eqref{eq:31}`, line 308): `prop5_tIPLAu_discretization_wasserstein`.
  * Appendix A (`\label{Proof5}`, `\eqref{c1}`–`\eqref{c4}`, lines 1159–1215):
    `tIplaUDiscretizationConst`, `integral_tIplaURescaleInterp_sub_uCont_sq_le`.

## Formalization Notes

None (uses the real-exponent `4 * (ℓ + 1)` moment bound `lemma3_tIPLAu_four_add_moment` from
`UniformMoments`).
-/

public section
noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))
local notation3 "tFin(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin (dθ + N * dx))

/-! ### Part 1: Explicit `(N, n, lam, dθ, dx)`-independent discretization constant -/

section DiscretizationConst

/-- Explicit `(N, n, lam, dθ, dx)`-independent discretization error constant
`C_{|z₀|, μ, b, ℓ, L}` for `tIPLAu`, depending solely on `(M_z0, μ, b, ℓ, L)`. -/
def tIplaUDiscretizationConst (M_z0 μ b ℓ L : ℝ) : ℝ :=
  Real.sqrt
    (4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
        (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) +
      6 * L ^ 2 *
        Real.sqrt (3 * (2 + (1 + (6 : ℝ) ^ (4 * ℓ)) * M_z0 +
          tIplaUFourellConst ℓ μ b + tIplaUInterpFourEllConst ℓ μ b)) *
        Real.sqrt (4 * μ ^ 2 * (1 + M_z0) + tIplaUIncrConst μ b)) / μ

/-- Definitional formula for `tIplaUDiscretizationConst`. -/
theorem tIplaUDiscretizationConst_def (M_z0 μ b ℓ L : ℝ) :
    tIplaUDiscretizationConst M_z0 μ b ℓ L =
      Real.sqrt
        (4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
            max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
            (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) +
          6 * L ^ 2 *
            Real.sqrt (3 * (2 + (1 + (6 : ℝ) ^ (4 * ℓ)) * M_z0 +
              tIplaUFourellConst ℓ μ b + tIplaUInterpFourEllConst ℓ μ b)) *
            Real.sqrt (4 * μ ^ 2 * (1 + M_z0) + tIplaUIncrConst μ b)) / μ := by
  dsimp only [tIplaUDiscretizationConst]

/-- Strict positivity of `tIplaUDiscretizationConst` under `0 < μ`, `0 ≤ b`, and `0 ≤ M_z0`. -/
theorem tIplaUDiscretizationConst_pos {M_z0 μ b ℓ L : ℝ} (hμ : 0 < μ) (hb : 0 ≤ b)
    (hM : 0 ≤ M_z0) :
    0 < tIplaUDiscretizationConst M_z0 μ b ℓ L := by
  rw [tIplaUDiscretizationConst_def]
  have hrpow := tIplaURpowConst_nonneg (q := 2 * (ℓ + 1)) hμ hb
  have hcTame : 0 < (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2) :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_of_lt_of_le (sq_pos_of_pos hμ) (le_max_right _ _))
  have hcK2 : 0 < 4 * ((2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)) ^ 2 *
      (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hcTame)) (by linarith)
  exact div_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hcK2 (by positivity))) hμ

/-- Monotonicity of `tIplaUDiscretizationConst` in `b` under `0 < μ`, `0 ≤ b₁ ≤ b₂`, `0 ≤ ℓ`,
`0 ≤ L`, and `0 ≤ M_z0`. -/
theorem tIplaUDiscretizationConst_mono_b {M_z0 μ b₁ b₂ ℓ L : ℝ} (hμ : 0 < μ) (hb1 : 0 ≤ b₁)
    (hb : b₁ ≤ b₂) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L) (hM : 0 ≤ M_z0) :
    tIplaUDiscretizationConst M_z0 μ b₁ ℓ L ≤ tIplaUDiscretizationConst M_z0 μ b₂ ℓ L := by
  rw [tIplaUDiscretizationConst_def, tIplaUDiscretizationConst_def]
  have h1 := tIplaURpowConst_mono_b (by linarith : 0 ≤ 2 * (ℓ + 1)) hμ hb1 hb
  have h2 := tIplaUFourellConst_mono_b hℓ hμ hb1 hb
  have h3 := tIplaUInterpFourEllConst_mono_b hℓ hμ hb1 hb
  have h4 := tIplaUIncrConst_mono_b hμ hb1 hb
  have hn1 := tIplaURpowConst_nonneg (q := 2 * (ℓ + 1)) hμ hb1
  have hn2 := tIplaUFourellConst_nonneg (ℓ := ℓ) hμ hb1
  have hn3 := tIplaUInterpFourEllConst_nonneg (ℓ := ℓ) hμ hb1
  have hn4 := tIplaUIncrConst_nonneg hμ hb1
  gcongr

private lemma tameApproxConst_eq_of_pos {dθ dx : ℕ} {L ℓ μ : ℝ} (hμ : 0 < μ)
    (U : tPair(dθ, dx) → ℝ) :
    tameApproxConst L ℓ μ U = (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) *
      max ((2 * L + Real.sqrt (2 * μ * tIplaDissipConst μ U)) ^ 2) (μ ^ 2) := by
  rw [tameApproxConst_def, tIplaGrowthConst_def, tIplaDissipConst_def,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hμ.ne'), Real.sqrt_sq (norm_nonneg _)]

end DiscretizationConst

/-! ### Part 2: Pointwise drift-error decomposition (`k₁ + k₂ + k₃`) -/

section PointwiseDriftError
variable {dθ dx : ℕ}

private lemma sum_rpow_le_rpow_sum_of_one_le {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  have hadd {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : u ^ q + v ^ q ≤ (u + v) ^ q := by
    rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
    · simp [(by linarith : u = 0), (by linarith : v = 0), Real.zero_rpow (by linarith : q ≠ 0)]
    · have h1 : (u / (u + v)) ^ q ≤ u / (u + v) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg hu hpos.le) ((div_le_one hpos).mpr (le_add_of_nonneg_right hv)) zero_le_one hq
      have h2 : (v / (u + v)) ^ q ≤ v / (u + v) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg hv hpos.le) ((div_le_one hpos).mpr (le_add_of_nonneg_left hu)) zero_le_one hq
      refine (div_le_one (Real.rpow_pos_of_pos hpos q)).mp ?_
      rw [add_div, ← Real.div_rpow hu hpos.le, ← Real.div_rpow hv hpos.le]
      exact (add_le_add h1 h2).trans_eq (by rw [← add_div, div_self hpos.ne'])
  classical
  induction s using Finset.induction with
  | empty => simp [Real.zero_rpow (by linarith : q ≠ 0)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl (ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))).trans
      (hadd (ha i (Finset.mem_insert_self i s))
        (Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)))

private lemma sum_norm_sq_pair_unrescale {N : ℕ} (hN : 0 < N) (z : tState(dθ, dx, N)) :
    ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N z) i‖ ^ 2 = (N : ℝ) * ‖z‖ ^ 2 := by
  have h := norm_sq_tIplaRescale_eq_mean_pair hN (tIplaUnrescale N z)
  rw [tIplaRescale_tIplaUnrescale hN] at h; field_simp [Nat.cast_ne_zero.mpr hN.ne'] at h; linarith

private lemma sq_rpow_eq_two_mul {x r : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx]

private lemma rpow_sq_eq_two_mul {x r : ℝ} (hx : 0 ≤ x) : (x ^ r) ^ 2 = x ^ (2 * r) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm]

private lemma norm_pair_unrescale_rpow_two_mul_le {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r)
    (z : tState(dθ, dx, N)) (i : Fin N) :
    ‖tIplaStatePair (tIplaUnrescale N z) i‖ ^ (2 * r) ≤ (N : ℝ) ^ r * ‖z‖ ^ (2 * r) := by
  have hsq : ‖tIplaStatePair (tIplaUnrescale N z) i‖ ^ 2 ≤ (N : ℝ) * ‖z‖ ^ 2 := by
    rw [← sum_norm_sq_pair_unrescale hN z]
    exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖tIplaStatePair (tIplaUnrescale N z) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hsq hr
  rwa [sq_rpow_eq_two_mul (norm_nonneg _), Real.mul_rpow (Nat.cast_nonneg N) (sq_nonneg _),
    sq_rpow_eq_two_mul (norm_nonneg _)] at hrpow

private lemma inner_uField_eq (p : ℝ) {N : ℕ} (hN : 0 < N)
    (F : tPair(dθ, dx) → tPair(dθ, dx)) (z w : tState(dθ, dx, N)) :
    ⟪tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N,
        tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)))
      (fun i ↦ (Real.sqrt N)⁻¹ • (-(N : ℝ) ^ (-p) •
        tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i)))), w⟫_ℝ =
      -(N : ℝ) ^ (-(p + 1)) * ∑ i : Fin N,
        ⟪F (tIplaStatePair (tIplaUnrescale N z) i),
          tIplaStatePair (tIplaUnrescale N w) i⟫_ℝ := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [inner_tIplaState_eq, tIplaStateTheta_tIplaState]
  have hθ : ⟪-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N,
        tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)), tIplaStateTheta w⟫_ℝ =
      -(N : ℝ) ^ (-(p + 1)) * ∑ i : Fin N,
        ⟪tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) i)),
          tIplaStateTheta (tIplaUnrescale N w)⟫_ℝ := by
    rw [tIplaStateTheta_tIplaUnrescale, real_inner_smul_left, sum_inner]
  have hx (i : Fin N) :
      ⟪tIplaStateParticle (tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ j : Fin N,
          tIplaPairTheta (F (tIplaStatePair (tIplaUnrescale N z) j)))
        (fun j ↦ (Real.sqrt N)⁻¹ • (-(N : ℝ) ^ (-p) •
          tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) j))))) i,
        tIplaStateParticle w i⟫_ℝ =
      -(N : ℝ) ^ (-(p + 1)) * ⟪tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i)),
        tIplaStateParticle (tIplaUnrescale N w) i⟫_ℝ := by
    have hw_i : tIplaStateParticle w i =
        (Real.sqrt N)⁻¹ • tIplaStateParticle (tIplaUnrescale N w) i := by
      rw [← tIplaStateParticle_tIplaRescale, tIplaRescale_tIplaUnrescale hN]
    have hpow : (Real.sqrt N)⁻¹ * -(N : ℝ) ^ (-p) * (Real.sqrt N)⁻¹ = -(N : ℝ) ^ (-(p + 1)) := by
      rw [show (Real.sqrt N)⁻¹ * -(N : ℝ) ^ (-p) * (Real.sqrt N)⁻¹ =
          -((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ * (N : ℝ) ^ (-p)) by ring,
        ← mul_inv, Real.mul_self_sqrt hNp.le, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNp]
      congr 2; ring
    rw [tIplaStateParticle_tIplaState, hw_i, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right]
    linear_combination ⟪tIplaPairX (F (tIplaStatePair (tIplaUnrescale N z) i)),
      tIplaStateParticle (tIplaUnrescale N w) i⟫_ℝ * hpow
  rw [hθ]; simp_rw [hx]; rw [← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_eq_tIplaPairTheta_add_tIplaPairX, tIplaPairTheta_tIplaStatePair,
    tIplaPairX_tIplaStatePair]

private lemma inner_drift_diff_eq (μ lam p : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (z_fl z_cont w : tState(dθ, dx, N)) :
    ⟪lam • tIplaURescaleDrift μ lam p N U z_fl - lam • tIplaUContRescaleDrift p N U z_cont,
        w⟫_ℝ =
      -(lam / (N : ℝ) ^ (p + 1)) * ∑ i : Fin N,
        ⟪tameUniformGrad μ lam p N U (tIplaStatePair (tIplaUnrescale N z_fl) i) -
            gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i),
          tIplaStatePair (tIplaUnrescale N w) i⟫_ℝ := by
  have hu : tIplaURescaleDrift μ lam p N U z_fl =
      tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N, tIplaPairTheta
          (tameUniformGrad μ lam p N U (tIplaStatePair (tIplaUnrescale N z_fl) i)))
        (fun i ↦ (Real.sqrt N)⁻¹ • (-(N : ℝ) ^ (-p) • tIplaPairX
          (tameUniformGrad μ lam p N U (tIplaStatePair (tIplaUnrescale N z_fl) i)))) := by
    ext q; rcases q with k | ⟨i, j⟩
    · simpa only [tIplaState_apply_inl, ← tIplaStateTheta_apply, tIplaStateTheta_tIplaState] using
        congrArg (fun v ↦ v k) (tIplaStateTheta_tIplaURescaleDrift μ lam p N U z_fl)
    · simpa only [tIplaState_apply_inr, ← tIplaStateParticle_apply,
        tIplaStateParticle_tIplaState] using
        congrArg (fun v ↦ v j) (tIplaStateParticle_tIplaURescaleDrift μ lam p N U z_fl i)
  have hc : tIplaUContRescaleDrift p N U z_cont =
      tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N, tIplaPairTheta
          (gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i)))
        (fun i ↦ (Real.sqrt N)⁻¹ • (-(N : ℝ) ^ (-p) • tIplaPairX
          (gradient U (tIplaStatePair (tIplaUnrescale N z_cont) i)))) := by
    rw [tIplaUContRescaleDrift_def, tIplaUContDrift_def]
    ext q; rcases q with k | ⟨i, j⟩ <;> simp
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hu, hc,
    inner_uField_eq p hN _ z_fl w, inner_uField_eq p hN _ z_cont w,
    Real.rpow_neg (Nat.cast_nonneg N)]
  simp_rw [inner_sub_left, Finset.sum_sub_distrib, div_eq_mul_inv]; ring

private def uDiscrRem (μ lam L ℓ : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z_fl z_bar : tState(dθ, dx, N)) : ℝ :=
  (4 * (tameApproxConst L ℓ μ U) ^ 2 * lam ^ 2 / (μ * (N : ℝ) ^ (tIplaExponent ℓ))) *
      (1 + ‖z_fl‖ ^ (4 * (ℓ + 1))) +
    (6 * L ^ 2 * lam / μ) * ((1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) * ‖z_bar - z_fl‖ ^ 2)

private lemma uDiscrRem_nonneg {μ lam L ℓ : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (z_fl z_bar : tState(dθ, dx, N)) :
    0 ≤ uDiscrRem μ lam L ℓ N U z_fl z_bar := by dsimp [uDiscrRem]; positivity

private lemma uDiscr_pointwise_bound {μ lam L ℓ : ℝ} {N : ℕ} {U : tPair(dθ, dx) → ℝ}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 ≤ lam) (z_fl z_bar z_cont : tState(dθ, dx, N)) :
    let p := tIplaExponent ℓ
    (lam * μ / (N : ℝ) ^ p) * ‖z_bar - z_cont‖ ^ 2 + 2 * ⟪z_bar - z_cont,
        lam • tIplaURescaleDrift μ lam p N U z_fl -
          lam • tIplaUContRescaleDrift p N U z_cont⟫_ℝ ≤
      uDiscrRem μ lam L ℓ N U z_fl z_bar := by
  intro p
  obtain ⟨_, hL, hℓ, hlip⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  obtain ⟨_, hμ, hmono⟩ := (hasStrongConvexGrad_iff μ U).mp hU_sc
  have hNp_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hp_eq : p = 2 * ℓ + 1 := tIplaExponent_def ℓ
  let V_fl (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_fl) i
  let V_bar (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_bar) i
  let V_cont (i : Fin N) := tIplaStatePair (tIplaUnrescale N z_cont) i
  let e_z := z_bar - z_cont
  let e_V (i : Fin N) := tIplaStatePair (tIplaUnrescale N e_z) i
  have heV_eq (i : Fin N) : e_V i = V_bar i - V_cont i := by simp [e_V, e_z, V_bar, V_cont]
  have hsum_eV : ∑ i : Fin N, ‖e_V i‖ ^ 2 = (N : ℝ) * ‖e_z‖ ^ 2 :=
    sum_norm_sq_pair_unrescale hN e_z
  have hyoung {a b : tPair(dθ, dx)} : -⟪a, b⟫_ℝ ≤ (μ / 4) * ‖b‖ ^ 2 + (1 / μ) * ‖a‖ ^ 2 := by
    have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := (neg_le_abs _).trans (abs_real_inner_le_norm a b)
    have hsq : 0 ≤ (μ / 4) * (‖b‖ - (2 / μ) * ‖a‖) ^ 2 := by positivity
    rw [show (μ / 4) * (‖b‖ - (2 / μ) * ‖a‖) ^ 2 =
      (μ / 4) * ‖b‖ ^ 2 - ‖a‖ * ‖b‖ + (1 / μ) * ‖a‖ ^ 2 by field_simp [hμ.ne']; ring] at hsq
    linarith
  have hsplit (i : Fin N) :
      -⟪tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ ≤
        -(μ / 2) * ‖e_V i‖ ^ 2 +
          (1 / μ) * ‖tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_fl i)‖ ^ 2 +
          (1 / μ) * ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2 := by
    have hid : tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_cont i) =
        (gradient U (V_bar i) - gradient U (V_cont i)) +
          (tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_fl i)) +
          (gradient U (V_fl i) - gradient U (V_bar i)) := by abel
    have hk1 : μ * ‖e_V i‖ ^ 2 ≤ ⟪gradient U (V_bar i) - gradient U (V_cont i), e_V i⟫_ℝ := by
      rw [heV_eq i, real_inner_comm]; exact hmono (V_bar i) (V_cont i)
    rw [hid, inner_add_left, inner_add_left]
    linarith [hyoung (a := tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_fl i))
      (b := e_V i), hyoung (a := gradient U (V_fl i) - gradient U (V_bar i)) (b := e_V i)]
  have hsum_k2 : ∑ i : Fin N,
      ‖tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_fl i)‖ ^ 2 ≤
      2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) * (1 + ‖z_fl‖ ^ (4 * (ℓ + 1))) := by
    have hsum_V : ∑ i : Fin N, ‖V_fl i‖ ^ (4 * (ℓ + 1)) ≤
        (N : ℝ) ^ (2 * (ℓ + 1)) * ‖z_fl‖ ^ (4 * (ℓ + 1)) := by
      simp_rw [show ∀ i, ‖V_fl i‖ ^ (4 * (ℓ + 1)) = (‖V_fl i‖ ^ 2) ^ (2 * (ℓ + 1)) from fun i ↦ by
        rw [sq_rpow_eq_two_mul (norm_nonneg _)]; ring_nf]
      refine (sum_rpow_le_rpow_sum_of_one_le Finset.univ (by linarith) _ fun _ _ ↦
        sq_nonneg _).trans_eq ?_
      rw [sum_norm_sq_pair_unrescale hN z_fl, Real.mul_rpow hNp_pos.le (sq_nonneg _),
        sq_rpow_eq_two_mul (norm_nonneg _)]; ring_nf
    have hpow1 : (N : ℝ) ^ (-p) * (N : ℝ) ≤ (N : ℝ) :=
      mul_le_of_le_one_left hNp_pos.le (by
        rw [Real.rpow_neg hNp_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hN1 (by linarith)))
    have hpow2 : (N : ℝ) ^ (-p) * (N : ℝ) ^ (2 * (ℓ + 1)) = (N : ℝ) := by
      rw [← Real.rpow_add hNp_pos, hp_eq, show -(2 * ℓ + 1) + 2 * (ℓ + 1) = 1 by ring,
        Real.rpow_one]
    calc ∑ i : Fin N, ‖tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_fl i)‖ ^ 2
        ≤ ∑ i : Fin N, 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) ^ (-p) *
            (1 + ‖V_fl i‖ ^ (4 * (ℓ + 1))) :=
          Finset.sum_le_sum fun i _ ↦
            norm_sq_tameUniformGrad_sub_gradient_le μ p N hU_lip hlam (V_fl i)
      _ = 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam *
            ((N : ℝ) ^ (-p) * ((N : ℝ) + ∑ i : Fin N, ‖V_fl i‖ ^ (4 * (ℓ + 1)))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]; ring
      _ ≤ 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam *
            ((N : ℝ) ^ (-p) * ((N : ℝ) + (N : ℝ) ^ (2 * (ℓ + 1)) * ‖z_fl‖ ^ (4 * (ℓ + 1)))) := by
          gcongr
      _ ≤ 2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) *
            (1 + ‖z_fl‖ ^ (4 * (ℓ + 1))) := by
          rw [mul_add ((N : ℝ) ^ (-p)), ← mul_assoc ((N : ℝ) ^ (-p)), hpow2,
            mul_assoc (2 * _ * lam)]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum_k3 : ∑ i : Fin N, ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2 ≤
      3 * L ^ 2 * (N : ℝ) ^ (p + 1) * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
        ‖z_bar - z_fl‖ ^ 2 := by
    have hpt (i : Fin N) : ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2 ≤
        3 * L ^ 2 * (N : ℝ) ^ ℓ * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
          ‖V_fl i - V_bar i‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip (V_fl i) (V_bar i)) 2
      have h3 : (1 + ‖V_fl i‖ ^ ℓ + ‖V_bar i‖ ^ ℓ) ^ 2 ≤
          3 * (1 + ‖V_fl i‖ ^ (2 * ℓ) + ‖V_bar i‖ ^ (2 * ℓ)) := by
        rw [← rpow_sq_eq_two_mul (norm_nonneg (V_fl i)),
          ← rpow_sq_eq_two_mul (norm_nonneg (V_bar i))]
        nlinarith [sq_nonneg (1 - ‖V_fl i‖ ^ ℓ), sq_nonneg (1 - ‖V_bar i‖ ^ ℓ),
          sq_nonneg (‖V_fl i‖ ^ ℓ - ‖V_bar i‖ ^ ℓ)]
      have hfac : 1 + ‖V_fl i‖ ^ (2 * ℓ) + ‖V_bar i‖ ^ (2 * ℓ) ≤
          (N : ℝ) ^ ℓ * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) := by
        linarith [Real.one_le_rpow hN1 hℓ.le,
          norm_pair_unrescale_rpow_two_mul_le hN hℓ.le z_fl i,
          norm_pair_unrescale_rpow_two_mul_le hN hℓ.le z_bar i]
      calc ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2
          ≤ L ^ 2 * (1 + ‖V_fl i‖ ^ ℓ + ‖V_bar i‖ ^ ℓ) ^ 2 * ‖V_fl i - V_bar i‖ ^ 2 := by
            simpa [mul_pow] using hsq
        _ ≤ L ^ 2 * (3 * ((N : ℝ) ^ ℓ * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)))) *
              ‖V_fl i - V_bar i‖ ^ 2 := by
            gcongr; exact h3.trans (mul_le_mul_of_nonneg_left hfac (by norm_num))
        _ = 3 * L ^ 2 * (N : ℝ) ^ ℓ * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
              ‖V_fl i - V_bar i‖ ^ 2 := by ring
    have hsum_diff : ∑ i : Fin N, ‖V_fl i - V_bar i‖ ^ 2 = (N : ℝ) * ‖z_bar - z_fl‖ ^ 2 := by
      simp_rw [show ∀ i, V_fl i - V_bar i = tIplaStatePair (tIplaUnrescale N (z_fl - z_bar)) i
        from fun i ↦ by simp [V_fl, V_bar]]
      rw [sum_norm_sq_pair_unrescale hN, norm_sub_rev]
    have hN_pow : (N : ℝ) ^ ℓ * (N : ℝ) ≤ (N : ℝ) ^ (p + 1) := by
      rw [← Real.rpow_add_one hNp_pos.ne']
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hp_eq])
    calc ∑ i : Fin N, ‖gradient U (V_fl i) - gradient U (V_bar i)‖ ^ 2
        ≤ 3 * L ^ 2 * (N : ℝ) ^ ℓ * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
            ∑ i : Fin N, ‖V_fl i - V_bar i‖ ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 3 * L ^ 2 * ((N : ℝ) ^ ℓ * (N : ℝ)) * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
            ‖z_bar - z_fl‖ ^ 2 := by rw [hsum_diff]; ring
      _ ≤ 3 * L ^ 2 * (N : ℝ) ^ (p + 1) * (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) *
            ‖z_bar - z_fl‖ ^ 2 := by gcongr
  rw [real_inner_comm _ (z_bar - z_cont), inner_drift_diff_eq μ lam p hN U z_fl z_cont e_z,
    show 2 * (-(lam / (N : ℝ) ^ (p + 1)) * ∑ i : Fin N,
        ⟪tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) =
      (2 * lam / (N : ℝ) ^ (p + 1)) * ∑ i : Fin N,
        (-⟪tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) by
      rw [Finset.sum_neg_distrib]; ring]
  have hsum_tot : ∑ i : Fin N,
      (-⟪tameUniformGrad μ lam p N U (V_fl i) - gradient U (V_cont i), e_V i⟫_ℝ) ≤
      -(μ / 2) * ((N : ℝ) * ‖e_z‖ ^ 2) +
        (1 / μ) * (2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) *
          (1 + ‖z_fl‖ ^ (4 * (ℓ + 1)))) +
        (1 / μ) * (3 * L ^ 2 * (N : ℝ) ^ (p + 1) *
          (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) * ‖z_bar - z_fl‖ ^ 2) := by
    refine (Finset.sum_le_sum fun i _ ↦ hsplit i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum_eV]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_k2 (by positivity)))
      (mul_le_mul_of_nonneg_left hsum_k3 (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hsum_tot (by positivity : 0 ≤ 2 * lam / (N : ℝ) ^ (p + 1))
  have hNp1 : (N : ℝ) ^ (p + 1) = (N : ℝ) ^ p * (N : ℝ) := by
    rw [Real.rpow_add hNp_pos, Real.rpow_one]
  have hNp_ne : (N : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hNp_pos p).ne'
  have hrhs_eq : (2 * lam / (N : ℝ) ^ (p + 1)) * (-(μ / 2) * ((N : ℝ) * ‖e_z‖ ^ 2) +
        (1 / μ) * (2 * (tameApproxConst L ℓ μ U) ^ 2 * lam * (N : ℝ) *
          (1 + ‖z_fl‖ ^ (4 * (ℓ + 1)))) +
        (1 / μ) * (3 * L ^ 2 * (N : ℝ) ^ (p + 1) *
          (1 + ‖z_fl‖ ^ (2 * ℓ) + ‖z_bar‖ ^ (2 * ℓ)) * ‖z_bar - z_fl‖ ^ 2)) =
      -(lam * μ / (N : ℝ) ^ p) * ‖e_z‖ ^ 2 + uDiscrRem μ lam L ℓ N U z_fl z_bar := by
    dsimp only [uDiscrRem]
    rw [show tIplaExponent ℓ = p from rfl, hNp1]
    field_simp [hNp_ne, hNp_pos.ne', hμ.ne']; ring
  dsimp only [e_z] at hmul hrhs_eq; linarith

end PointwiseDriftError

/-! ### Part 3: Pathwise noise cancellation and piecewise `C¹` Duhamel inequality -/

section PathwiseDuhamel
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma bm_init_and_cont {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    (∀ ω, B 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) :=
  ⟨fun ω ↦ by simpa [tIplaVecToFinBM_apply] using
      congrArg (tIplaStateEquivFin dθ dx N).symm (hB.init_zero ω),
   fun ω ↦ (funext fun t ↦ (tIplaFinToVecBM_tIplaVecToFinBM B t ω).symm) ▸
      (tIplaStateEquivFin dθ dx N).symm.continuous.comp (hB.continuous_path ω)⟩

omit [MeasurableSpace Ω] in
private lemma intervalIntegrable_floor_drift_of_le (μ lam p : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (B : ℝ → Ω → tState(dθ, dx, N))
    (z₀ : tState(dθ, dx, N)) (ω : Ω) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun s ↦ lam • tIplaURescaleDrift μ lam p N U
      (tIplaURescaleIter μ lam p N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) z₀ ⌊s⌋₊)) volume a b := by
  let g (k : ℕ) := lam • tIplaURescaleDrift μ lam p N U
    (tIplaURescaleIter μ lam p N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) z₀ k)
  have hg_meas : Measurable (fun s : ℝ ↦ g ⌊s⌋₊) :=
    (measurable_of_countable g).comp measurable_id.nat_floor
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.range (⌊max b 0⌋₊ + 1), ‖g k‖)
      measure_Ioc_lt_top.ne hg_meas.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact Finset.single_le_sum (f := fun k ↦ ‖g k‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hs.2.trans (le_max_left b 0)))))

omit [MeasurableSpace Ω] in
private lemma continuous_uContRescaleDrift (p : ℝ) (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaUContRescaleDrift p N U : tState(dθ, dx, N) → tState(dθ, dx, N)) := by
  have hf := continuous_tIplaUContRescaleDriftFin p hN hU
  refine ((tIplaStateEquivFin dθ dx N).symm.continuous.comp
    (hf.comp (tIplaStateEquivFin dθ dx N).continuous)).congr fun z ↦ ?_
  change (tIplaStateEquivFin dθ dx N).symm
    (tIplaStateEquivFin dθ dx N (tIplaUContRescaleDrift p N U
      ((tIplaStateEquivFin dθ dx N).symm (tIplaStateEquivFin dθ dx N z)))) = _
  simp only [LinearIsometryEquiv.symm_apply_apply]

private lemma ae_restrict_uIoc_eq_of_Ioo {α : Type*} {a b : ℝ} (hab : a ≤ b) {f g : ℝ → α}
    (h : ∀ s ∈ Ioo a b, f s = g s) : f =ᵐ[volume.restrict (uIoc a b)] g := by
  rw [uIoc_of_le hab]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton b))] with s hs hsb
  exact h s ⟨hs.1, lt_of_le_of_ne hs.2 (mem_compl_singleton_iff.mp hsb)⟩

private lemma ae_uDiscr_integral_eq (μ : ℝ) {lam p : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) {z₀ : Ω → tState(dθ, dx, N)}
    {B Z : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hZ : SolvesUContIPS p z₀ U B P Z) :
    ∀ᵐ ω ∂P,
      ContinuousOn (fun t ↦ Z (lam * t) ω) (Ici 0) ∧
      (∀ T ≥ 0, ContinuousOn (fun t ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω) (Icc 0 T)) ∧
      ∀ t ≥ 0, tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z (lam * t) ω =
        ∫ s in (0 : ℝ)..t, (lam • tIplaURescaleDrift μ lam p N U
          (tIplaURescaleIter μ lam p N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊) -
          lam • tIplaUContRescaleDrift p N U (Z (lam * s) ω)) := by
  obtain ⟨hB0, hB_cont⟩ := bm_init_and_cont hB
  have htc := solvesAdditiveSDE_timeChange_uContRescale hZ hlam
  have hint_symm (f : ℝ → tFin(dθ, dx, N)) (a b : ℝ) :
      (tIplaStateEquivFin dθ dx N).symm (∫ s in a..b, f s) =
        ∫ s in a..b, (tIplaStateEquivFin dθ dx N).symm (f s) := by
    rw [intervalIntegral, intervalIntegral, map_sub]
    exact congrArg₂ (· - ·)
      ((tIplaStateEquivFin dθ dx N).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
      ((tIplaStateEquivFin dθ dx N).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  have hdiff_eq : Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) •
      (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ) =
      Real.sqrt lam • tIplaUContRescaleDiff dθ dx N p := by
    change Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1)) • 1 =
      Real.sqrt lam • (Real.sqrt (2 / (N : ℝ) ^ (p + 1)) • 1)
    rw [smul_smul, ← Real.sqrt_mul hlam.le, mul_div_assoc', mul_comm lam 2]
  filter_upwards [(solvesAdditiveSDE_iff.mp htc).2] with ω ⟨hc_fin, heq_fin⟩
  have hc_Z : ContinuousOn (fun t ↦ Z (lam * t) ω) (Ici 0) :=
    ((tIplaStateEquivFin dθ dx N).symm.continuous.comp_continuousOn hc_fin).congr fun _ _ ↦ by simp
  have hc_bar : ∀ T ≥ 0,
      ContinuousOn (fun t ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω) (Icc 0 T) := fun T _ ↦
    ((tIplaStateEquivFin dθ dx N).symm.continuous.comp_continuousOn
      ((isAdditiveNoiseProcess_tIplaURescaleInterp T μ lam p N U hB0 hB_cont
        (z₀ ω)).continuousOn_path ω)).congr fun _ _ ↦ by simp
  refine ⟨hc_Z, hc_bar, fun t ht ↦ ?_⟩
  have heq_bar := congrArg (tIplaStateEquivFin dθ dx N).symm
    ((isAdditiveNoiseProcess_tIplaURescaleInterp t μ lam p N U hB0 hB_cont
      (z₀ ω)).eq_add_integral ⟨ht, le_rfl⟩ ω)
  have heq_cont := congrArg (tIplaStateEquivFin dθ dx N).symm (heq_fin t ht)
  simp only [tIplaVecToFinBM_apply, LinearIsometryEquiv.symm_apply_apply, map_add, hint_symm,
    Function.comp_apply, Pi.smul_apply, map_smul, hdiff_eq] at heq_bar heq_cont
  have hbar_congr : (∫ s in (0 : ℝ)..t, lam • tIplaURescaleDrift μ lam p N U
        (tIplaURescaleInterp μ lam p N U B (z₀ ω) (eulerGridFloor 1 s) ω)) =
      ∫ s in (0 : ℝ)..t, lam • tIplaURescaleDrift μ lam p N U
        (tIplaURescaleIter μ lam p N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊) :=
    intervalIntegral.integral_congr fun s _ ↦ by
      rw [eulerGridFloor_of_pos one_pos s, div_one, one_mul,
        tIplaURescaleInterp_nat μ lam p hN U B (z₀ ω) ⌊s⌋₊ ω]
  rw [hbar_congr] at heq_bar
  have hi_bar := intervalIntegrable_floor_drift_of_le μ lam p N U B (z₀ ω) ω ht
  have hi_cont : IntervalIntegrable
      (fun s ↦ lam • tIplaUContRescaleDrift p N U (Z (lam * s) ω)) volume 0 t :=
    (((continuous_uContRescaleDrift p hN hU).comp_continuousOn
      (hc_Z.mono Icc_subset_Ici_self)).const_smul lam).intervalIntegrable_of_Icc ht
  rw [heq_bar, heq_cont]; symm; rw [intervalIntegral.integral_sub hi_bar hi_cont]; abel

private lemma ae_uDiscr_duhamel {μ lam L ℓ : ℝ} {U : tPair(dθ, dx) → ℝ}
    {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : 0 < lam) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) :
    let p := tIplaExponent ℓ
    let α := lam * μ / (N : ℝ) ^ p
    ∀ᵐ ω ∂P, ∀ t ≥ 0,
      IntervalIntegrable (fun s ↦ Real.exp (α * s) * uDiscrRem μ lam L ℓ N U
        (tIplaURescaleIter μ lam p N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω)) volume 0 t ∧
      Real.exp (α * t) *
          ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2 ≤
        ∫ s in (0 : ℝ)..t, Real.exp (α * s) * uDiscrRem μ lam L ℓ N U
          (tIplaURescaleIter μ lam p N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
          (tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω) := by
  intro p α
  obtain ⟨hUc, _, hℓ, _⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  have hc_contDrift := continuous_uContRescaleDrift p hN hUc
  have hexp_cont : Continuous (fun u : ℝ ↦ Real.exp (α * u)) :=
    Real.continuous_exp.comp ((continuous_const (y := α)).mul continuous_id)
  filter_upwards [ae_uDiscr_integral_eq μ hN hlam hUc hB hZ] with ω ⟨hc_Z, hc_bar, heq_int⟩
  let Z_it (k : ℕ) := tIplaURescaleIter μ lam p N U
    (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k
  let Z_bar (s : ℝ) := tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω
  let e (s : ℝ) := Z_bar s - Z (lam * s) ω
  let δ (s : ℝ) := lam • tIplaURescaleDrift μ lam p N U (Z_it ⌊s⌋₊) -
    lam • tIplaUContRescaleDrift p N U (Z (lam * s) ω)
  let R_fn (s : ℝ) := Real.exp (α * s) * uDiscrRem μ lam L ℓ N U (Z_it ⌊s⌋₊) (Z_bar s)
  have hi_δ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable δ volume a b :=
    (intervalIntegrable_floor_drift_of_le μ lam p N U B (z₀ ω) ω hab).sub
      (((hc_contDrift.comp_continuousOn (hc_Z.mono Icc_subset_Ici_self)).mono
        (Icc_subset_Icc_left ha) |>.const_smul lam).intervalIntegrable_of_Icc hab)
  have hstep (k : ℕ) {b : ℝ} (hkb : (k : ℝ) ≤ b) (hb1 : b ≤ (k : ℝ) + 1) :
      IntervalIntegrable R_fn volume (k : ℝ) b ∧
      Real.exp (α * b) * ‖e b‖ ^ 2 - Real.exp (α * (k : ℝ)) * ‖e (k : ℝ)‖ ^ 2 ≤
        ∫ s in (k : ℝ)..b, R_fn s := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    let δ_k (s : ℝ) := lam • tIplaURescaleDrift μ lam p N U (Z_it k) -
      lam • tIplaUContRescaleDrift p N U (Z (lam * max s 0) ω)
    have hδ_k_cont : Continuous δ_k := continuous_const.sub ((hc_contDrift.comp
      (hc_Z.comp_continuous (continuous_id.max continuous_const) fun s ↦
        le_max_right s 0)).const_smul lam)
    let g_k (u : ℝ) := e (k : ℝ) + ∫ s in (k : ℝ)..u, δ_k s
    have hg_deriv (u : ℝ) : HasDerivAt g_k (δ_k u) u :=
      (intervalIntegral.integral_hasDerivAt_right (hδ_k_cont.intervalIntegrable (k : ℝ) u)
        (hδ_k_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hδ_k_cont.continuousAt).const_add _
    have hg_eq {u : ℝ} (hu1 : (k : ℝ) ≤ u) (hu2 : u ≤ (k : ℝ) + 1) : g_k u = e u := by
      have hae_eq : δ =ᵐ[volume.restrict (uIoc (k : ℝ) u)] δ_k :=
        ae_restrict_uIoc_eq_of_Ioo hu1 fun s hs ↦ by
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
    have hF'_cont : Continuous F'_k := hexp_cont.mul
      ((continuous_const.mul (hg_cont.norm.pow 2)).add
        (continuous_const.mul (hg_cont.inner hδ_k_cont)))
    let R_k (u : ℝ) := Real.exp (α * u) * uDiscrRem μ lam L ℓ N U (Z_it k)
      (Z_bar (min (max u 0) ((k : ℝ) + 1)))
    have hRk_cont : Continuous R_k := by
      have hZb : Continuous (fun u ↦ Z_bar (min (max u 0) ((k : ℝ) + 1))) :=
        (hc_bar ((k : ℝ) + 1) (by positivity)).comp_continuous
          ((continuous_id.max continuous_const).min continuous_const) fun u ↦
            ⟨le_min (le_max_right u 0) (by positivity), min_le_right _ _⟩
      dsimp [R_k, uDiscrRem]
      exact hexp_cont.mul (continuous_const.add (continuous_const.mul
        ((continuous_const.add (hZb.norm.rpow_const fun _ ↦ Or.inr (by positivity))).mul
          ((hZb.sub continuous_const).norm.pow 2))))
    have hae_R : R_k =ᵐ[volume.restrict (uIoc (k : ℝ) b)] R_fn :=
      ae_restrict_uIoc_eq_of_Ioo hkb fun s hs ↦ by
        dsimp [R_k, R_fn]
        rw [Nat.floor_eq_on_Ico k s ⟨hs.1.le, hs.2.trans_le hb1⟩,
          max_eq_left (hk0.trans hs.1.le), min_eq_left (hs.2.le.trans hb1)]
    have hi_Rk : IntervalIntegrable R_k volume (k : ℝ) b := hRk_cont.intervalIntegrable (k : ℝ) b
    refine ⟨hi_Rk.congr_ae hae_R, ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hF'_cont.intervalIntegrable (k : ℝ) b)
    have hmono_int : ∫ u in (k : ℝ)..b, F'_k u ≤ ∫ u in (k : ℝ)..b, R_k u := by
      refine intervalIntegral.integral_mono_on hkb (hF'_cont.intervalIntegrable (k : ℝ) b) hi_Rk
        fun u hu ↦ ?_
      have hu0 : max u 0 = u := max_eq_left (hk0.trans hu.1)
      dsimp only [F'_k, R_k]
      rw [hg_eq hu.1 (hu.2.trans hb1), hu0, min_eq_left (hu.2.trans hb1)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      dsimp only [δ_k, e]; rw [hu0]
      exact uDiscr_pointwise_bound hU_lip hU_sc hN hlam.le (Z_it k) (Z_bar u) (Z (lam * u) ω)
    rw [intervalIntegral.integral_congr_ae_restrict hae_R] at hmono_int
    have hFb : F_k b = Real.exp (α * b) * ‖e b‖ ^ 2 := by dsimp [F_k]; rw [hg_eq hkb hb1]
    have hFk : F_k (k : ℝ) = Real.exp (α * (k : ℝ)) * ‖e (k : ℝ)‖ ^ 2 := by
      dsimp [F_k]; rw [hg_eq le_rfl (by linarith)]
    linarith
  have hgrid : ∀ n : ℕ, IntervalIntegrable R_fn volume 0 (n : ℝ) ∧
      Real.exp (α * (n : ℝ)) * ‖e (n : ℝ)‖ ^ 2 ≤ ∫ s in (0 : ℝ)..(n : ℝ), R_fn s := by
    intro n; induction n with
    | zero =>
      have he0 : e 0 = 0 := by simpa [e] using heq_int 0 le_rfl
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

/-! ### Part 4: Remainder moments, Tonelli integration, and Proposition 5 -/

section PropositionFive
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_and_integral_mul_le_sqrt {f g : Ω → ℝ}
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

private lemma measurable_of_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hg : Measurable g) (h : ∀ x, f x = g x) : Measurable f := by
  rwa [funext h]

private def clampNonneg (s : ℝ) : ℝ := if 0 ≤ s then s else 0

private lemma clampNonneg_nonneg (s : ℝ) : 0 ≤ clampNonneg s := by
  dsimp [clampNonneg]; split_ifs with h <;> linarith

private lemma clampNonneg_of_nonneg {s : ℝ} (hs : 0 ≤ s) : clampNonneg s = s := by
  dsimp [clampNonneg]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

private lemma measurable_clampNonneg : Measurable clampNonneg :=
  Measurable.ite measurableSet_Ici measurable_id measurable_const

private lemma measurable_comp_nat {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {F : ℕ → β → γ} (hF : ∀ k, Measurable (F k))
    {n : α → ℕ} (hn : Measurable n) {g : α → β} (hg : Measurable g) :
    Measurable (fun a ↦ F (n a) (g a)) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × β ↦ F p.1 p.2) hF).comp (hn.prodMk hg)

private lemma measurable_prod_uFin_iter {μ lam p : ℝ} (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    Measurable (fun q : ℝ × Ω ↦ tIplaStateEquivFin dθ dx N
      (tIplaURescaleIter μ lam p N U
        (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k q.2) (z₀ q.2) ⌊clampNonneg q.1⌋₊)) := by
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  exact measurable_comp_nat
    (F := fun k ω ↦ tIplaStateEquivFin dθ dx N
      (tIplaURescaleIter μ lam p N U
        (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω) (z₀ ω) k))
    (fun k ↦ (tIplaStateEquivFin dθ dx N).continuous.measurable.comp
      (measurable_tIplaURescaleIter μ lam p N U (measurable_tIplaBMIncrement hW) hz₀ k))
    (measurable_clampNonneg.comp measurable_fst).nat_floor measurable_snd

private lemma measurable_fin_euler_comb {α : Type*} [MeasurableSpace α] {D : ℕ}
    {z dr w₁ w₂ : α → EuclideanSpace ℝ (Fin D)} {t₁ t₂ : α → ℝ} (lam c : ℝ)
    (hz : Measurable z) (hdr : Measurable dr) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (ht₁ : Measurable t₁) (ht₂ : Measurable t₂) :
    Measurable (fun a ↦ z a + (t₁ a - t₂ a) • lam • dr a + c • (w₁ a - w₂ a)) :=
  (hz.add ((ht₁.sub ht₂).smul (hdr.const_smul lam))).add ((hw₁.sub hw₂).const_smul c)

private lemma measurable_fin_sub_norm_sq {α : Type*} [MeasurableSpace α] {D : ℕ}
    {u v : α → EuclideanSpace ℝ (Fin D)} (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a ↦ ‖u a - v a‖ ^ 2) :=
  ((hu.sub hv).norm).pow_const 2

private lemma measurable_prod_uFin_interp {μ lam p : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) :
    Measurable (fun q : ℝ × Ω ↦ tIplaStateEquivFin dθ dx N
      (tIplaURescaleInterp μ lam p N U B (z₀ q.2) (clampNonneg q.1) q.2)) := by
  obtain ⟨hB0, hB_cont⟩ := bm_init_and_cont hB
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have hZ_fl := measurable_prod_uFin_iter (μ := μ) (p := p) hlam U hz₀ hB
  have ht_pos : Measurable (fun q : ℝ × Ω ↦ clampNonneg q.1) :=
    measurable_clampNonneg.comp measurable_fst
  have hfl_real : Measurable (fun q : ℝ × Ω ↦ (⌊clampNonneg q.1⌋₊ : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp ht_pos.nat_floor
  have hdr_fin : Measurable (fun v : tFin(dθ, dx, N) ↦
      tIplaStateEquivFin dθ dx N
        (tIplaURescaleDrift μ lam p N U ((tIplaStateEquivFin dθ dx N).symm v))) :=
    (tIplaStateEquivFin dθ dx N).continuous.measurable.comp
      ((measurable_tIplaURescaleDrift μ lam p N U).comp
        (tIplaStateEquivFin dθ dx N).symm.continuous.measurable)
  have hrhs := measurable_fin_euler_comb lam (Real.sqrt (2 * lam / (N : ℝ) ^ (p + 1))) hZ_fl
    (hdr_fin.comp hZ_fl) (hW.measurable_uncurry.comp (ht_pos.prodMk measurable_snd))
    (hW.measurable_uncurry.comp (hfl_real.prodMk measurable_snd)) ht_pos hfl_real
  refine measurable_of_eq hrhs fun q ↦ ?_
  have hsub := congrArg (tIplaStateEquivFin dθ dx N)
    (sub_eq_iff_eq_add'.mp (tIplaURescaleInterp_sub_floor_eq μ lam p hN U hB0 hB_cont z₀
      (clampNonneg_nonneg q.1) q.2))
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_sub] at hsub
  dsimp only [Function.comp_apply, Function.uncurry_apply_pair, tIplaVecToFinBM_apply]
  rw [LinearIsometryEquiv.symm_apply_apply, hsub, ← add_assoc]

private lemma measurable_eval_tIplaURescaleInterp {μ lam p : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : Measurable z₀)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω) := by
  have hm_bar_fin := measurable_prod_uFin_interp (μ := μ) (p := p) hN hlam U hz₀ hB
  refine measurable_of_eq ((tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp
    (hm_bar_fin.comp ((measurable_const (a := s)).prodMk measurable_id))) fun ω ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rw [clampNonneg_of_nonneg hs, LinearIsometryEquiv.symm_apply_apply]

section FixedSystem
variable {μ lam L ℓ : ℝ} {U : tPair(dθ, dx) → ℝ}
  {z₀ : Ω → tState(dθ, dx, N)} {B Z : ℝ → Ω → tState(dθ, dx, N)}

private lemma integrable_and_integral_uDiscrRem_le
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) {s : ℝ} (hs : 0 ≤ s) :
    let p := tIplaExponent ℓ
    let Z_fl := fun ω ↦ tIplaURescaleIter μ lam p N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊
    let Z_bar := fun ω ↦ tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω
    Integrable (fun ω ↦ uDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω)) P ∧
      ∫ ω, uDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω) ∂P ≤
        (lam ^ 2 * μ / (N : ℝ) ^ p) *
          (tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
            (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * (ℓ + 1)) := by
  intro p Z_fl Z_bar
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  obtain ⟨_, hL, hℓ, _⟩ := (hasPolyLipGrad_iff L ℓ U).mp hU_lip
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hlam_pos : 0 < lam := hlam.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  have hNp_pos : 0 < (N : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p
  let M_z0 := ∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P
  have hM_nn : 0 ≤ M_z0 := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  let b := tIplaDissipConst μ U
  let D := 1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [show 0 ≤ (dθ : ℝ) / N + dx by positivity]
  have hZfl_meas : Measurable Z_fl := measurable_tIplaURescaleIter μ lam p N U
    (measurable_tIplaBMIncrement (isStandardBrownianVec_tIplaScaledBM hlam_pos hB)) hz₀_meas ⌊s⌋₊
  have hZbar_meas : Measurable Z_bar :=
    measurable_eval_tIplaURescaleInterp hN hlam_pos U hz₀_meas hB hs
  obtain ⟨hfl_4add_int, hfl_4add_le⟩ :=
    lemma3_tIPLAu_four_add_moment hU_sc hN hlam_pos.le hlam.2 hℓ.le hz₀_fin hz₀_meas hB hzB ⌊s⌋₊
  obtain ⟨hfl_4ℓ_int, hfl_4ℓ_le⟩ :=
    lemma3_tIPLAu_four_ell_moment hU_sc hN hlam_pos.le hlam.2 hℓ hz₀_fin hz₀_meas hB hzB ⌊s⌋₊
  have hbar_4ℓ_int := integrable_tIplaURescaleInterp_rpow_four_ell hU_sc hN hlam_pos.le hlam.2 hℓ
    hz₀_fin hz₀_meas hB hzB hs
  have hbar_4ℓ_le := integral_tIplaURescaleInterp_rpow_four_ell_le hU_sc hN hlam_pos.le hlam.2 hℓ
    hz₀_fin hz₀_meas hB hzB hs
  have hinc4_int := integrable_tIplaURescaleInterp_sub_floor_pow_four
    hU_sc hN hlam_pos.le hlam.2 hℓ.le hz₀_fin hz₀_meas hB hzB hs
  have hinc4_le := integral_tIplaURescaleInterp_sub_floor_pow_four_le
    hU_sc hN hlam_pos.le hlam.2 hℓ.le hz₀_fin hz₀_meas hB hzB hs
  let A ω := 1 + ‖Z_fl ω‖ ^ (2 * ℓ) + ‖Z_bar ω‖ ^ (2 * ℓ)
  let B_inc ω := ‖Z_bar ω - Z_fl ω‖ ^ 2
  have hA_meas : Measurable A := (measurable_const.add (hZfl_meas.norm.pow_const (2 * ℓ))).add
    (hZbar_meas.norm.pow_const (2 * ℓ))
  have hB_meas : Measurable B_inc := (hZbar_meas.sub hZfl_meas).norm.pow_const 2
  have hA2_pt ω : (A ω) ^ 2 ≤ 3 * (1 + ‖Z_fl ω‖ ^ (4 * ℓ) + ‖Z_bar ω‖ ^ (4 * ℓ)) := by
    have hr1 : (‖Z_fl ω‖ ^ (2 * ℓ)) ^ 2 = ‖Z_fl ω‖ ^ (4 * ℓ) := by
      rw [rpow_sq_eq_two_mul (norm_nonneg _)]; ring_nf
    have hr2 : (‖Z_bar ω‖ ^ (2 * ℓ)) ^ 2 = ‖Z_bar ω‖ ^ (4 * ℓ) := by
      rw [rpow_sq_eq_two_mul (norm_nonneg _)]; ring_nf
    dsimp [A]
    nlinarith [sq_nonneg (1 - ‖Z_fl ω‖ ^ (2 * ℓ)), sq_nonneg (1 - ‖Z_bar ω‖ ^ (2 * ℓ)),
      sq_nonneg (‖Z_fl ω‖ ^ (2 * ℓ) - ‖Z_bar ω‖ ^ (2 * ℓ))]
  have h1_fl_int : Integrable (fun ω ↦ 1 + ‖Z_fl ω‖ ^ (4 * ℓ)) P :=
    (integrable_const (1 : ℝ)).add hfl_4ℓ_int
  have h1_fl_bar_int : Integrable (fun ω ↦ 1 + ‖Z_fl ω‖ ^ (4 * ℓ) + ‖Z_bar ω‖ ^ (4 * ℓ)) P :=
    h1_fl_int.add hbar_4ℓ_int
  have hA2_dom : Integrable (fun ω ↦ 3 * (1 + ‖Z_fl ω‖ ^ (4 * ℓ) + ‖Z_bar ω‖ ^ (4 * ℓ))) P :=
    h1_fl_bar_int.const_mul 3
  have hA2_int : Integrable (fun ω ↦ (A ω) ^ 2) P :=
    hA2_dom.mono' (hA_meas.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hA2_pt ω)
  have hB2_int : Integrable (fun ω ↦ (B_inc ω) ^ 2) P := by
    simpa only [B_inc, ← pow_mul] using hinc4_int
  obtain ⟨hAB_int, hAB_cs⟩ := integrable_and_integral_mul_le_sqrt
    hA_meas.aestronglyMeasurable hB_meas.aestronglyMeasurable hA2_int hB2_int
  let c1 := 4 * (tameApproxConst L ℓ μ U) ^ 2 * lam ^ 2 / (μ * (N : ℝ) ^ p)
  let c3 := 6 * L ^ 2 * lam / μ
  have h1_4add_int : Integrable (fun ω ↦ 1 + ‖Z_fl ω‖ ^ (4 * (ℓ + 1))) P :=
    (integrable_const (1 : ℝ)).add hfl_4add_int
  have hrem_int : Integrable (fun ω ↦ uDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω)) P :=
    (h1_4add_int.const_mul c1).add (hAB_int.const_mul c3)
  refine ⟨hrem_int, ?_⟩
  let cFourEll := 3 * (2 + (1 + (6 : ℝ) ^ (4 * ℓ)) * M_z0 +
    tIplaUFourellConst ℓ μ b + tIplaUInterpFourEllConst ℓ μ b)
  have hIA_le : ∫ ω, (A ω) ^ 2 ∂P ≤ cFourEll * D ^ (2 * ℓ) := by
    have hm := integral_mono hA2_int hA2_dom hA2_pt
    rw [integral_const_mul, integral_add h1_fl_int hbar_4ℓ_int,
      integral_add (integrable_const _) hfl_4ℓ_int, integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hm
    have hD2ℓ : 1 ≤ D ^ (2 * ℓ) := Real.one_le_rpow hD1 (by positivity)
    exact hm.trans (by
      dsimp [cFourEll, M_z0, b, D] at hfl_4ℓ_le hbar_4ℓ_le ⊢
      nlinarith [mul_le_mul_of_nonneg_left hD2ℓ (by norm_num : (0 : ℝ) ≤ 3)])
  have hz0_4_le : ∫ ω, ‖z₀ ω‖ ^ 4 ∂P ≤ 1 + M_z0 := by
    have hz4_int : Integrable (fun ω ↦ ‖z₀ ω‖ ^ 4) P := by
      simpa only [show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        hz₀_fin.integrable_rpow_two_mul (q := 2) (by norm_num) (by linarith)
    have hpt ω : ‖z₀ ω‖ ^ 4 ≤ 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1)) := by
      rw [← Real.rpow_natCast ‖z₀ ω‖ 4]
      rcases le_or_gt ‖z₀ ω‖ 1 with h1 | h1
      · exact (Real.rpow_le_one (norm_nonneg _) h1 (by norm_num)).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
      · exact (Real.rpow_le_rpow_of_exponent_le h1.le (by push_cast; linarith)).trans
          (le_add_of_nonneg_left zero_le_one)
    have h1_z0_int : Integrable (fun ω ↦ 1 + ‖z₀ ω‖ ^ (4 * (ℓ + 1))) P :=
      (integrable_const (1 : ℝ)).add hz₀_fin.2
    have hm := integral_mono hz4_int h1_z0_int hpt
    rwa [integral_add (integrable_const _) hz₀_fin.2, integral_const, smul_eq_mul,
      probReal_univ, one_mul] at hm
  let cIncr := 4 * μ ^ 2 * (1 + M_z0) + tIplaUIncrConst μ b
  have hIB_le : ∫ ω, (B_inc ω) ^ 2 ∂P ≤ (lam / (N : ℝ) ^ p) ^ 2 * cIncr * D ^ 2 := by
    rw [show ∫ ω, (B_inc ω) ^ 2 ∂P = ∫ ω, ‖Z_bar ω - Z_fl ω‖ ^ 4 ∂P from
      integral_congr_ae (.of_forall fun ω ↦ by dsimp [B_inc]; ring)]
    exact hinc4_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by dsimp [cIncr, b]; nlinarith [hz0_4_le]) (sq_nonneg _))
      (sq_nonneg _))
  have hsqrtA : Real.sqrt (∫ ω, (A ω) ^ 2 ∂P) ≤ Real.sqrt cFourEll * D ^ ℓ := by
    have hc4_nn : 0 ≤ cFourEll := by
      have := tIplaUFourellConst_nonneg (ℓ := ℓ) hμ hb_nn
      have := tIplaUInterpFourEllConst_nonneg (ℓ := ℓ) hμ hb_nn
      dsimp [cFourEll]; positivity
    exact (Real.sqrt_le_sqrt hIA_le).trans_eq (by
      rw [← rpow_sq_eq_two_mul (by positivity : 0 ≤ D), Real.sqrt_mul hc4_nn,
        Real.sqrt_sq (by positivity)])
  have hsqrtB : Real.sqrt (∫ ω, (B_inc ω) ^ 2 ∂P) ≤
      (lam / (N : ℝ) ^ p) * Real.sqrt cIncr * D := by
    have hci_nn : 0 ≤ cIncr := by
      have := tIplaUIncrConst_nonneg hμ hb_nn; dsimp [cIncr]; positivity
    exact (Real.sqrt_le_sqrt hIB_le).trans_eq (by
      rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hci_nn), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)])
  have hD_prod : D ^ ℓ * D ≤ D ^ (2 * (ℓ + 1)) := by
    rw [← Real.rpow_add_one (by positivity : D ≠ 0)]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
  have hk3_int : c3 * ∫ ω, A ω * B_inc ω ∂P ≤
      (lam ^ 2 / (μ * (N : ℝ) ^ p)) *
        (6 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) * D ^ (2 * (ℓ + 1)) := by
    have hcs2 := hAB_cs.trans (mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity))
    calc c3 * ∫ ω, A ω * B_inc ω ∂P
        ≤ c3 * ((Real.sqrt cFourEll * D ^ ℓ) * ((lam / (N : ℝ) ^ p) * Real.sqrt cIncr * D)) :=
          mul_le_mul_of_nonneg_left hcs2 (by dsimp [c3]; positivity)
      _ = (lam ^ 2 / (μ * (N : ℝ) ^ p)) *
            (6 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) * (D ^ ℓ * D) := by
          dsimp [c3]; field_simp [hμ.ne', hNp_pos.ne']
      _ ≤ (lam ^ 2 / (μ * (N : ℝ) ^ p)) *
            (6 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) * D ^ (2 * (ℓ + 1)) := by gcongr
  let cTame := (2 : ℝ) ^ (2 * (ℓ + 3 / 2)) * max ((2 * L + Real.sqrt (2 * μ * b)) ^ 2) (μ ^ 2)
  let cK2 := 4 * cTame ^ 2 * (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b)
  have hk2_int : c1 * ∫ ω, (1 + ‖Z_fl ω‖ ^ (4 * (ℓ + 1))) ∂P ≤
      (lam ^ 2 / (μ * (N : ℝ) ^ p)) * cK2 * D ^ (2 * (ℓ + 1)) := by
    rw [integral_add (integrable_const _) hfl_4add_int, integral_const, smul_eq_mul,
      probReal_univ, one_mul]
    have hD22 : 1 ≤ D ^ (2 * (ℓ + 1)) := Real.one_le_rpow hD1 (by positivity)
    have hsum : 1 + ∫ ω, ‖Z_fl ω‖ ^ (4 * (ℓ + 1)) ∂P ≤
        (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) * D ^ (2 * (ℓ + 1)) := by
      have h1 : 1 + (M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) * D ^ (2 * (ℓ + 1)) ≤
          (1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) * D ^ (2 * (ℓ + 1)) := by
        linear_combination hD22
      exact (add_le_add le_rfl hfl_4add_le).trans h1
    calc c1 * (1 + ∫ ω, ‖Z_fl ω‖ ^ (4 * (ℓ + 1)) ∂P)
        ≤ c1 * ((1 + M_z0 + tIplaURpowConst (2 * (ℓ + 1)) μ b) * D ^ (2 * (ℓ + 1))) :=
          mul_le_mul_of_nonneg_left hsum (by dsimp [c1]; positivity)
      _ = (lam ^ 2 / (μ * (N : ℝ) ^ p)) * cK2 * D ^ (2 * (ℓ + 1)) := by
          dsimp [c1, cK2, cTame, b]; rw [tameApproxConst_eq_of_pos hμ U]; ring
  have hrem_eq : ∫ ω, uDiscrRem μ lam L ℓ N U (Z_fl ω) (Z_bar ω) ∂P =
      c1 * ∫ ω, (1 + ‖Z_fl ω‖ ^ (4 * (ℓ + 1))) ∂P + c3 * ∫ ω, A ω * B_inc ω ∂P := by
    change ∫ ω, (c1 * (1 + ‖Z_fl ω‖ ^ (4 * (ℓ + 1))) + c3 * (A ω * B_inc ω)) ∂P = _
    rw [integral_add (h1_4add_int.const_mul c1) (hAB_int.const_mul c3),
      integral_const_mul, integral_const_mul]
  have hsq_const : (tIplaUDiscretizationConst M_z0 μ b ℓ L) ^ 2 =
      (cK2 + 6 * L ^ 2 * Real.sqrt cFourEll * Real.sqrt cIncr) / μ ^ 2 := by
    rw [tIplaUDiscretizationConst_def, div_pow, Real.sq_sqrt]
    have := tIplaURpowConst_nonneg (q := 2 * (ℓ + 1)) hμ hb_nn
    positivity
  rw [hrem_eq]
  refine (add_le_add hk2_int hk3_int).trans_eq ?_
  dsimp [M_z0, b, D] at hsq_const ⊢
  rw [hsq_const]; field_simp [hμ.ne', hNp_pos.ne']

private lemma uCont_discretization_sq_pack
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦
        ‖tIplaURescaleInterp μ lam (tIplaExponent ℓ) N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P ∧
      ∫ ω, ‖tIplaURescaleInterp μ lam (tIplaExponent ℓ) N U B (z₀ ω) t ω -
          Z (lam * t) ω‖ ^ 2 ∂P ≤
        lam * (tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
          (tIplaDissipConst μ U) ℓ L) ^ 2 *
          (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * (ℓ + 1)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let p := tIplaExponent ℓ
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hNp_pos : 0 < (N : ℝ) ^ p := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p
  let α := lam * μ / (N : ℝ) ^ p
  have hα_pos : 0 < α := div_pos (mul_pos hlam.1 hμ) hNp_pos
  have hm_fl_fin := measurable_prod_uFin_iter (μ := μ) (p := p) hlam.1 U hz₀_meas hB
  have hm_bar_fin := measurable_prod_uFin_interp (μ := μ) (p := p) hN hlam.1 U hz₀_meas hB
  let e_t ω := tIplaURescaleInterp μ lam p N U B (z₀ ω) t ω - Z (lam * t) ω
  have he_norm_meas : Measurable (fun ω ↦ ‖e_t ω‖ ^ 2) := by
    have h1 := (tIplaStateEquivFin dθ dx N).continuous.measurable.comp
      (measurable_eval_tIplaURescaleInterp (μ := μ) (p := p) hN hlam.1 U hz₀_meas hB ht)
    have h2 := (tIplaStateEquivFin dθ dx N).continuous.measurable.comp
      (hZ.measurable_eval (lam * t))
    refine measurable_of_eq (measurable_fin_sub_norm_sq h1 h2) fun ω ↦ ?_
    dsimp only [Function.comp_apply, e_t]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  let F_max (s : ℝ) (ω : Ω) := Real.exp (α * s) * uDiscrRem μ lam L ℓ N U
    (tIplaURescaleIter μ lam p N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊clampNonneg s⌋₊)
    (tIplaURescaleInterp μ lam p N U B (z₀ ω) (clampNonneg s) ω)
  have hF_meas : Measurable (Function.uncurry F_max) := by
    have hm_fl_n : Measurable (fun q : ℝ × Ω ↦
        ‖tIplaURescaleIter μ lam p N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k q.2) (z₀ q.2)
          ⌊clampNonneg q.1⌋₊‖) :=
      measurable_of_eq hm_fl_fin.norm fun q ↦ (LinearIsometryEquiv.norm_map _ _).symm
    have hm_bar_n : Measurable (fun q : ℝ × Ω ↦
        ‖tIplaURescaleInterp μ lam p N U B (z₀ q.2) (clampNonneg q.1) q.2‖) :=
      measurable_of_eq hm_bar_fin.norm fun q ↦ (LinearIsometryEquiv.norm_map _ _).symm
    have hdiff_norm : Measurable (fun q : ℝ × Ω ↦
        ‖tIplaURescaleInterp μ lam p N U B (z₀ q.2) (clampNonneg q.1) q.2 -
          tIplaURescaleIter μ lam p N U
            (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k q.2) (z₀ q.2)
            ⌊clampNonneg q.1⌋₊‖ ^ 2) :=
      measurable_of_eq (measurable_fin_sub_norm_sq hm_bar_fin hm_fl_fin) fun q ↦ by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
    change Measurable fun q : ℝ × Ω ↦ F_max q.1 q.2
    dsimp only [F_max, uDiscrRem]
    exact (Real.continuous_exp.measurable.comp (measurable_fst.const_mul α)).mul
      ((measurable_const.mul (measurable_const.add (hm_fl_n.pow_const _))).add
        (measurable_const.mul (((measurable_const.add (hm_fl_n.pow_const _)).add
          (hm_bar_n.pow_const _)).mul hdiff_norm)))
  let C_disc := tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
    (tIplaDissipConst μ U) ℓ L
  let D_pow := (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * (ℓ + 1))
  let K_rem := (lam ^ 2 * μ / (N : ℝ) ^ p) * C_disc ^ 2 * D_pow
  have hK_nn : 0 ≤ K_rem := by dsimp [K_rem, D_pow]; positivity
  have hae_le : ∀ᵐ ω ∂P, ENNReal.ofReal (‖e_t ω‖ ^ 2) ≤
      ENNReal.ofReal (Real.exp (α * t))⁻¹ * ∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω) := by
    filter_upwards [ae_uDiscr_duhamel hU_lip hU_sc hN hlam.1 hB hZ] with ω hω
    obtain ⟨hi_ω, hle_ω⟩ := hω t ht
    have hmul_inv : ‖e_t ω‖ ^ 2 ≤ (Real.exp (α * t))⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (α * s) *
        uDiscrRem μ lam L ℓ N U (tIplaURescaleIter μ lam p N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (z₀ ω) ⌊s⌋₊)
        (tIplaURescaleInterp μ lam p N U B (z₀ ω) s ω) := by
      have hm := mul_le_mul_of_nonneg_left hle_ω (inv_nonneg.mpr (Real.exp_pos (α * t)).le)
      rwa [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul] at hm
    refine (ENNReal.ofReal_le_ofReal hmul_inv).trans_eq ?_
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.exp_pos _).le),
      intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hi_ω)
        (.of_forall fun s ↦ mul_nonneg (Real.exp_pos _).le
          (uDiscrRem_nonneg hμ hlam.1.le N U _ _))]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      dsimp [F_max]; rw [clampNonneg_of_nonneg hs.1.le]
  have hc_expK : Continuous (fun s : ℝ ↦ Real.exp (α * s) * K_rem) :=
    (Real.continuous_exp.comp ((continuous_const (y := α)).mul continuous_id)).mul continuous_const
  have hl_int : ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (α * t)) * ENNReal.ofReal (K_rem / α) := by
    calc ∫⁻ ω, (∫⁻ s in Ioc 0 t, ENNReal.ofReal (F_max s ω)) ∂P
        = ∫⁻ s in Ioc 0 t, (∫⁻ ω, ENNReal.ofReal (F_max s ω) ∂P) :=
          lintegral_lintegral_swap (hF_meas.comp measurable_swap).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (Real.exp (α * s) * K_rem) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
          obtain ⟨hint_s, hle_s⟩ := integrable_and_integral_uDiscrRem_le
            hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB (clampNonneg_nonneg s)
          have hnn : ∀ ω, 0 ≤ F_max s ω := fun ω ↦
            mul_nonneg (Real.exp_pos _).le (uDiscrRem_nonneg hμ hlam.1.le N U _ _)
          rw [← ofReal_integral_eq_lintegral_ofReal (hint_s.const_mul _) (.of_forall hnn),
            show ∫ ω, F_max s ω ∂P = Real.exp (α * s) * ∫ ω, uDiscrRem μ lam L ℓ N U
              (tIplaURescaleIter μ lam p N U (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
                (z₀ ω) ⌊clampNonneg s⌋₊)
              (tIplaURescaleInterp μ lam p N U B (z₀ ω) (clampNonneg s) ω) ∂P from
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
    ⟨he_norm_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr
        (hl_bound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hK_div : K_rem / α = lam * C_disc ^ 2 * D_pow := by
    dsimp [K_rem, α]; field_simp [hlam.1.ne', hμ.ne', hNp_pos.ne']
  refine ⟨he2_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    he2_int.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl_bound).trans_eq
    (by rw [ENNReal.toReal_ofReal (div_nonneg hK_nn hα_pos.le), hK_div])

/-- `L²(P)` integrability of the rescaled discretization error
`‖tIplaURescaleInterp ... t ω - Z (lam * t) ω‖ ^ 2` for every `t ≥ 0` and
`lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ))`. -/
theorem integrable_tIplaURescaleInterp_sub_uCont_sq
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦
      ‖tIplaURescaleInterp μ lam (tIplaExponent ℓ) N U B (z₀ ω) t ω - Z (lam * t) ω‖ ^ 2) P :=
  (uCont_discretization_sq_pack hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ ht).1

/-- Continuous-time rescaled `L²` discretization error bound between `tIplaURescaleInterp` and
the time-changed continuous IPS `Z (lam * t)` for all `t ≥ 0` and
`lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ))`. -/
theorem integral_tIplaURescaleInterp_sub_uCont_sq_le
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖tIplaURescaleInterp μ lam (tIplaExponent ℓ) N U B (z₀ ω) t ω -
        Z (lam * t) ω‖ ^ 2 ∂P ≤
      lam * (tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L) ^ 2 *
        (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (2 * (ℓ + 1)) :=
  (uCont_discretization_sq_pack hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ ht).2

private lemma theta_uInterp_sub_pack
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) (n : ℕ) :
    Integrable (fun ω ↦ ‖tIplaStateTheta (tIplaUInterp μ lam (tIplaExponent ℓ) N U B
        (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
      tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2) P ∧
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaUInterp μ lam (tIplaExponent ℓ) N U B
          (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
  let p := tIplaExponent ℓ
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  obtain ⟨he_int, he_le⟩ := uCont_discretization_sq_pack
    hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ (Nat.cast_nonneg n)
  have hθ_eq ω : tIplaStateTheta (tIplaUInterp μ lam p N U B (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
      tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω)) =
      tIplaStateTheta (tIplaURescaleInterp μ lam p N U B (z₀ ω) (n : ℝ) ω -
        Z (lam * (n : ℝ)) ω) := by
    rw [← tIplaStateTheta_tIplaRescale (tIplaUInterp μ lam p N U B
        (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω),
      ← tIplaURescaleInterp_eq_tIplaRescale_tIplaUInterp μ lam p hN,
      tIplaRescale_tIplaUnrescale hN, tIplaStateTheta_tIplaUnrescale, tIplaStateTheta_sub]
  have hbar_n := measurable_eval_tIplaURescaleInterp (μ := μ) (p := p) hN hlam.1 U hz₀_meas hB
    (Nat.cast_nonneg n)
  have hθ_meas : Measurable (fun ω ↦
      tIplaStateTheta (tIplaUInterp μ lam p N U B (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) :=
    measurable_of_eq (measurable_tIplaStateTheta.comp
      (hbar_n.sub (hZ.measurable_eval (lam * (n : ℝ))))) hθ_eq
  have hpt ω : ‖tIplaStateTheta (tIplaUInterp μ lam p N U B (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
      tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ≤
      ‖tIplaURescaleInterp μ lam p N U B (z₀ ω) (n : ℝ) ω - Z (lam * (n : ℝ)) ω‖ ^ 2 := by
    rw [hθ_eq ω]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_tIplaStateTheta_le _) 2
  have hθ_int := he_int.mono' (hθ_meas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  refine ⟨hθ_int, ?_⟩
  have hC_pos := tIplaUDiscretizationConst_pos (ℓ := ℓ) (L := L) hμ hb_nn
    (integral_nonneg (μ := P) fun ω ↦ Real.rpow_nonneg (norm_nonneg (z₀ ω)) (4 * (ℓ + 1)))
  let D := 1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)
  refine (Real.sqrt_le_sqrt ((integral_mono hθ_int he_int hpt).trans he_le)).trans_eq ?_
  change Real.sqrt (lam * _ ^ 2 * D ^ (2 * (ℓ + 1))) = _
  rw [← rpow_sq_eq_two_mul (by dsimp [D]; positivity : 0 ≤ D),
    Real.sqrt_mul (mul_nonneg hlam.1.le (sq_nonneg _)), Real.sqrt_mul hlam.1.le,
    Real.sqrt_sq hC_pos.le, Real.sqrt_sq (by dsimp [D]; positivity)]

/-- Explicit-constant grid-point `L²` parameter discretization bound for the continuous
interpolation `tIplaUInterp` against the unrescaled continuous IPS parameter component. -/
theorem prop5_tIPLAu_discretization_explicit
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaUInterp μ lam (tIplaExponent ℓ) N U B
          (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) :=
  (theta_uInterp_sub_pack hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ n).2

/-- Explicit-constant grid-point `L²` parameter discretization bound for the discrete `tIPLAu`
iterates `tIplaUIter` against the unrescaled continuous IPS parameter component. -/
theorem prop5_tIPLAu_discretization_iter_explicit
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) (n : ℕ) :
    Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n) -
        tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
  refine le_of_eq_of_le (congrArg Real.sqrt (integral_congr_ae (.of_forall fun ω ↦ ?_)))
    (prop5_tIPLAu_discretization_explicit hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ n)
  dsimp only; rw [tIplaUInterp_nat]

/-- Grid-point `L²` parameter discretization bound for `tIplaUInterp` across all step sizes
`lam ∈ Ioo 0 lam₀` and all `n : ℕ` whenever `lam₀ < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)`. -/
theorem prop5_tIPLAu_discretization
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z)
    {lam₀ : ℝ} (hlam₀ : lam₀ < (N : ℝ) ^ (2 * ℓ + 1) / (4 * μ)) :
    ∃ C > 0, ∀ lam ∈ Ioo 0 lam₀, ∀ n : ℕ,
      Real.sqrt (∫ ω, ‖tIplaStateTheta (tIplaUInterp μ lam (tIplaExponent ℓ) N U B
            (tIplaUnrescale N (z₀ ω)) (n : ℝ) ω) -
          tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))‖ ^ 2 ∂P) ≤
        Real.sqrt lam * C * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
  have hμ : 0 < μ := ((hasStrongConvexGrad_iff μ U).mp hU_sc).2.1
  have hb_nn : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  refine ⟨tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ (tIplaDissipConst μ U) ℓ L,
    tIplaUDiscretizationConst_pos hμ hb_nn
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), fun lam hlam n ↦ ?_⟩
  rw [← tIplaExponent_def ℓ] at hlam₀
  exact prop5_tIPLAu_discretization_explicit hU_lip hU_sc hN ⟨hlam.1, hlam.2.trans hlam₀⟩
    hz₀_fin hz₀_meas hB hzB hZ n

/-- `2`-Wasserstein discretization error bound between the parameter law of the discrete `tIPLAu`
iterates `tIplaUIter` and the parameter law of the unrescaled continuous IPS at time `lam * n`. -/
theorem prop5_tIPLAu_discretization_wasserstein
    (hU_lip : HasPolyLipGrad L ℓ U) (hU_sc : HasStrongConvexGrad μ U) (hN : 0 < N)
    (hlam : lam ∈ Ioo 0 ((N : ℝ) ^ (tIplaExponent ℓ) / (4 * μ)))
    (hz₀_fin : HasFiniteInitialMoment ℓ P z₀) (hz₀_meas : Measurable z₀)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hZ : SolvesUContIPS (tIplaExponent ℓ) z₀ U B P Z) (n : ℕ) :
    TauCeti.wassersteinEDist 2
        (P.map fun ω ↦ tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
          (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω)
          (tIplaUnrescale N (z₀ ω)) n))
        (P.map fun ω ↦ tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))) ≤
      ENNReal.ofReal (Real.sqrt lam *
        tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
          (tIplaDissipConst μ U) ℓ L *
        (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1)) := by
  let f : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦
    tIplaStateTheta (tIplaUIter μ lam (tIplaExponent ℓ) N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)
  let g : Ω → EuclideanSpace ℝ (Fin dθ) := fun ω ↦
    tIplaStateTheta (tIplaUnrescale N (Z (lam * (n : ℝ)) ω))
  have hW := isStandardBrownianVec_tIplaScaledBM hlam.1 hB
  have hf_meas : Measurable f := measurable_tIplaStateTheta.comp
    (measurable_tIplaUIter μ lam (tIplaExponent ℓ) N U (measurable_tIplaBMIncrement hW)
      ((tIplaUnrescale N).continuous.measurable.comp hz₀_meas) n)
  have hg_meas : Measurable g := measurable_tIplaStateTheta.comp
    ((tIplaUnrescale N).continuous.measurable.comp (hZ.measurable_eval (lam * (n : ℝ))))
  obtain ⟨hdiff_int, hsqrt_le⟩ :=
    theta_uInterp_sub_pack hU_lip hU_sc hN hlam hz₀_fin hz₀_meas hB hzB hZ n
  have hfg_int : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P := by
    convert hdiff_int using 2 with ω; rw [tIplaUInterp_nat]
  have hfg_le : Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P) ≤
      Real.sqrt lam * tIplaUDiscretizationConst (∫ ω, ‖z₀ ω‖ ^ (4 * (ℓ + 1)) ∂P) μ
        (tIplaDissipConst μ U) ℓ L * (1 + (dθ : ℝ) / (N : ℝ) + (dx : ℝ)) ^ (ℓ + 1) := by
    refine le_of_eq_of_le (congrArg Real.sqrt (integral_congr_ae (.of_forall fun ω ↦ ?_))) hsqrt_le
    dsimp only [f, g]; rw [tIplaUInterp_nat]
  have hcoup : TauCeti.IsCoupling (P.map fun ω ↦ (f ω, g ω)) (P.map f) (P.map g) :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hf_meas.aemeasurable hg_meas.aemeasurable rfl rfl
  have hw := (TauCeti.wassersteinEDist_le hcoup 2).trans_eq
    (eLpNorm_map_measure measurable_edist.aestronglyMeasurable
      (hf_meas.prodMk hg_meas).aemeasurable)
  have heLp : eLpNorm ((fun z : EuclideanSpace ℝ (Fin dθ) × EuclideanSpace ℝ (Fin dθ) ↦
        edist z.1 z.2) ∘ fun ω ↦ (f ω, g ω)) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖f ω - g ω‖ ^ 2 ∂P)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (measurable_edist.comp (hf_meas.prodMk hg_meas)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Function.comp_apply, eDist_eq_eNorm_sub, eNorm_eq_self]
    have hl : ∫⁻ ω, ‖f ω - g ω‖ₑ ^ (2 : ℝ) ∂P = ∫⁻ ω, ENNReal.ofReal (‖f ω - g ω‖ ^ 2) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
          Real.rpow_two]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hfg_int (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity), ← Real.sqrt_eq_rpow]
  exact (hw.trans_eq heLp).trans (ENNReal.ofReal_le_ofReal hfg_le)

end FixedSystem
end PropositionFive

end Papers.arxiv_2403_19587

end
end
