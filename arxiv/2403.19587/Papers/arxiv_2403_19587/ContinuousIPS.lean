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

public import Papers.arxiv_2403_19587.Algorithms
public import Papers.arxiv_2403_19587.MonotoneSDEExistence

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous Interacting Particle Langevin SDEs: Well-Posedness, Time-Change, and `L²` Bounds
Continuous IPS SDEs (`\eqref{eq:00}–\eqref{eq:03}`), gradient/monotonicity/dissipativity lemmas,
well-posedness, time-rescaling (`\eqref{eq:004}–\eqref{eq:005}`, `\eqref{eq:008}–\eqref{eq:009}`),
contractions, and `L²` bounds (`Lemma 1` / `\label{lemma0}`) for
`arXiv:2403.19587` (`tIPLA_arxiv.tex`, Secs. 2.1, 3.2–3.3, App. A).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Matrix Metric ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))
local notation3 "tFin(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin (dθ + N * dx))

/-! ### Part 1: Continuous IPS drifts, Fin-transport, and diffusion matrices -/

section ContinuousDriftsAndDiff
variable {dθ dx : ℕ}

/-- Continuous drift of the unscaled coordinate-rate IPS `\eqref{eq:00}–\eqref{eq:01}`. -/
def tIplaCContDrift (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tState(dθ, dx, N) :=
  tIplaState (-(N : ℝ)⁻¹ • ∑ i : Fin N, tIplaPairTheta (gradient U (tIplaStatePair s i)))
    (fun i ↦ -tIplaPairX (gradient U (tIplaStatePair s i)))
theorem tIplaCContDrift_def (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaCContDrift N U s = tIplaState (-(N : ℝ)⁻¹ • ∑ i : Fin N, tIplaPairTheta
      (gradient U (tIplaStatePair s i))) (fun i ↦ -tIplaPairX (gradient U (tIplaStatePair s i))) :=
  rfl
/-- Rescaled continuous drift `tIplaRescale N ∘ tIplaCContDrift N U ∘ tIplaUnrescale N`. -/
def tIplaCContRescaleDrift (N : ℕ) (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tState(dθ, dx, N) := tIplaRescale N (tIplaCContDrift N U (tIplaUnrescale N z))
theorem tIplaCContRescaleDrift_def (N : ℕ) (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tIplaCContRescaleDrift N U z = tIplaRescale N (tIplaCContDrift N U (tIplaUnrescale N z)) := rfl
/-- Rescaling commutation for `tIplaCContRescaleDrift` (`0 < N`). -/
theorem tIplaCContRescaleDrift_tIplaRescale {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) : tIplaCContRescaleDrift N U (tIplaRescale N s) =
      tIplaRescale N (tIplaCContDrift N U s) := by
  rw [tIplaCContRescaleDrift_def, tIplaUnrescale_tIplaRescale hN]

/-- Continuous drift of the time-scaled IPS `\eqref{eq:02}–\eqref{eq:03}`. -/
def tIplaUContDrift (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tState(dθ, dx, N) :=
  tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N, tIplaPairTheta (gradient U (tIplaStatePair s i)))
    (fun i ↦ -(N : ℝ) ^ (-p) • tIplaPairX (gradient U (tIplaStatePair s i)))
theorem tIplaUContDrift_def (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) :
    tIplaUContDrift p N U s = tIplaState (-(N : ℝ) ^ (-(p + 1)) • ∑ i : Fin N, tIplaPairTheta
      (gradient U (tIplaStatePair s i)))
      (fun i ↦ -(N : ℝ) ^ (-p) • tIplaPairX (gradient U (tIplaStatePair s i))) := rfl
/-- Rescaled continuous drift `tIplaRescale N ∘ tIplaUContDrift p N U ∘ tIplaUnrescale N`. -/
def tIplaUContRescaleDrift (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tState(dθ, dx, N) := tIplaRescale N (tIplaUContDrift p N U (tIplaUnrescale N z))
theorem tIplaUContRescaleDrift_def (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (z : tState(dθ, dx, N)) : tIplaUContRescaleDrift p N U z =
    tIplaRescale N (tIplaUContDrift p N U (tIplaUnrescale N z)) := rfl
/-- Rescaling commutation for `tIplaUContRescaleDrift` (`0 < N`). -/
theorem tIplaUContRescaleDrift_tIplaRescale (p : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) : tIplaUContRescaleDrift p N U (tIplaRescale N s) =
      tIplaRescale N (tIplaUContDrift p N U s) := by
  rw [tIplaUContRescaleDrift_def, tIplaUnrescale_tIplaRescale hN]

/-- Finite-index Euclidean transport of `tIplaCContDrift N U`. -/
abbrev tIplaCContDriftFin (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tFin(dθ, dx, N)) :=
  tIplaStateEquivFin dθ dx N (tIplaCContDrift N U ((tIplaStateEquivFin dθ dx N).symm s))
/-- Finite-index Euclidean transport of `tIplaCContRescaleDrift N U`. -/
abbrev tIplaCContRescaleDriftFin (N : ℕ) (U : tPair(dθ, dx) → ℝ) (z : tFin(dθ, dx, N)) :=
  tIplaStateEquivFin dθ dx N (tIplaCContRescaleDrift N U ((tIplaStateEquivFin dθ dx N).symm z))
/-- Finite-index Euclidean transport of `tIplaUContDrift p N U`. -/
abbrev tIplaUContDriftFin (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tFin(dθ, dx, N)) :=
  tIplaStateEquivFin dθ dx N (tIplaUContDrift p N U ((tIplaStateEquivFin dθ dx N).symm s))
/-- Finite-index Euclidean transport of `tIplaUContRescaleDrift p N U`. -/
abbrev tIplaUContRescaleDriftFin (p : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (z : tFin(dθ, dx, N)) :=
  tIplaStateEquivFin dθ dx N (tIplaUContRescaleDrift p N U ((tIplaStateEquivFin dθ dx N).symm z))

/-- Unrescaled diffusion matrix of `\eqref{eq:00}–\eqref{eq:01}` on `Fin (dθ + N * dx)`. -/
abbrev tIplaCContDiff (dθ dx N : ℕ) : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ :=
  tIplaBlockDiagMatrix dθ dx N (Real.sqrt (2 / (N : ℝ))) (Real.sqrt 2)
/-- Rescaled isotropic diffusion matrix of `\eqref{eq:00}–\eqref{eq:01}`. -/
abbrev tIplaCContRescaleDiff (dθ dx N : ℕ) : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ :=
  Real.sqrt (2 / (N : ℝ)) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)
/-- Unrescaled diffusion matrix of `\eqref{eq:02}–\eqref{eq:03}` on `Fin (dθ + N * dx)`. -/
abbrev tIplaUContDiff (dθ dx N : ℕ) (p : ℝ) : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ :=
  tIplaBlockDiagMatrix dθ dx N (Real.sqrt (2 / (N : ℝ) ^ (p + 1))) (Real.sqrt (2 / (N : ℝ) ^ p))
/-- Rescaled isotropic diffusion matrix of `\eqref{eq:02}–\eqref{eq:03}`. -/
abbrev tIplaUContRescaleDiff (dθ dx N : ℕ) (p : ℝ) :
    Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ :=
  Real.sqrt (2 / (N : ℝ) ^ (p + 1)) • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)

private lemma trace_sqrt_smul_one {D : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    Matrix.trace ((Real.sqrt a • (1 : Matrix (Fin D) (Fin D) ℝ))ᵀ *
      (Real.sqrt a • (1 : Matrix (Fin D) (Fin D) ℝ))) = a * (D : ℝ) := by
  simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc, mul_smul_comm,
    Matrix.one_mul, smul_smul, Real.mul_self_sqrt ha, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
/-- Exact trace of `Bᵀ * B` for `tIplaCContRescaleDiff dθ dx N` (`0 < N`). -/
theorem trace_transpose_mul_tIplaCContRescaleDiff {N : ℕ} (hN : 0 < N) :
    Matrix.trace ((tIplaCContRescaleDiff dθ dx N)ᵀ * tIplaCContRescaleDiff dθ dx N) =
      2 * ((dθ : ℝ) / N + dx) := by
  rw [trace_sqrt_smul_one (by positivity), Nat.cast_add, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']
/-- Exact trace of `Bᵀ * B` for `tIplaUContRescaleDiff dθ dx N p` (`0 < N`). -/
theorem trace_transpose_mul_tIplaUContRescaleDiff {N : ℕ} (hN : 0 < N) (p : ℝ) :
    Matrix.trace ((tIplaUContRescaleDiff dθ dx N p)ᵀ * tIplaUContRescaleDiff dθ dx N p) =
      2 * ((dθ : ℝ) / N + dx) / (N : ℝ) ^ p := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [trace_sqrt_smul_one (by positivity), Nat.cast_add, Nat.cast_mul, Real.rpow_add hN_pos,
    Real.rpow_one]; field_simp [(Real.rpow_pos_of_pos hN_pos p).ne', hN_pos.ne']

end ContinuousDriftsAndDiff

/-! ### Part 2: Gradient identities, local Lipschitzness, monotonicity, and dissipativity -/

section DriftProperties
variable {dθ dx : ℕ}

private lemma sum_norm_sq_pair (N : ℕ) (w : tState(dθ, dx, N)) :
    ∑ i : Fin N, ‖tIplaStatePair (tIplaUnrescale N w) i‖ ^ 2 = (N : ℝ) * ‖w‖ ^ 2 := by
  simp_rw [tIplaStatePair_def, norm_sq_tIplaPair, tIplaStateTheta_tIplaUnrescale,
    tIplaStateParticle_tIplaUnrescale, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, norm_sq_tIplaState_eq]; ring
private lemma norm_pair_le (N : ℕ) (w : tState(dθ, dx, N)) (i : Fin N) :
    ‖tIplaStatePair (tIplaUnrescale N w) i‖ ≤ Real.sqrt N * ‖w‖ :=
  (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← sum_norm_sq_pair]
    exact Finset.single_le_sum (f := fun j : Fin N ↦ ‖tIplaStatePair (tIplaUnrescale N w) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Exact collective-potential gradient identity for `tIplaCContRescaleDrift` (`0 < N`). -/
theorem tIplaCContRescaleDrift_eq_neg_inv_smul_gradient {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : Differentiable ℝ U) (z : tState(dθ, dx, N)) :
    tIplaCContRescaleDrift N U z = -(N : ℝ)⁻¹ • gradient (tIplaPhi N U) z := by
  have hsqrt : (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ * Real.sqrt N := by
    field_simp [(Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne']; rw [Real.sq_sqrt (by positivity)]
  rw [gradient_tIplaPhi hU z]; ext q; rcases q with k | ⟨i, j⟩
  · simp [tIplaCContRescaleDrift_def, tIplaCContDrift_def]
  · simp [tIplaCContRescaleDrift_def, tIplaCContDrift_def, hsqrt]; ring
/-- Scaling identity relating `tIplaUContRescaleDrift` and `tIplaCContRescaleDrift` (`0 < N`). -/
theorem tIplaUContRescaleDrift_eq_rpow_smul_cCont (p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (z : tState(dθ, dx, N)) :
    tIplaUContRescaleDrift p N U z = (N : ℝ) ^ (-p) • tIplaCContRescaleDrift N U z := by
  ext q; rcases q with k | ⟨i, j⟩
  · simp only [tIplaUContRescaleDrift_def, tIplaUContDrift_def, tIplaCContRescaleDrift_def,
      tIplaCContDrift_def, tIplaRescale_apply_inl, tIplaState_apply_inl, PiLp.smul_apply,
      smul_eq_mul]
    rw [show -(p + 1) = -p + -1 by ring, Real.rpow_add (Nat.cast_pos.mpr hN),
      Real.rpow_neg_one]; ring
  · simp [tIplaUContRescaleDrift_def, tIplaUContDrift_def, tIplaCContRescaleDrift_def,
      tIplaCContDrift_def]; ring
/-- Exact collective-potential gradient identity for `tIplaUContRescaleDrift` (`0 < N`). -/
theorem tIplaUContRescaleDrift_eq_neg_rpow_smul_gradient (p : ℝ) {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : Differentiable ℝ U) (z : tState(dθ, dx, N)) :
    tIplaUContRescaleDrift p N U z = -(N : ℝ) ^ (-(p + 1)) • gradient (tIplaPhi N U) z := by
  rw [tIplaUContRescaleDrift_eq_rpow_smul_cCont p hN U z,
    tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN hU z, smul_smul, mul_neg,
    show -(p + 1) = -p + (-1 : ℝ) by ring, Real.rpow_add (Nat.cast_pos.mpr hN),
    Real.rpow_neg_one, neg_smul]
/-- Scaling identity relating `tIplaUContRescaleDriftFin` and `tIplaCContRescaleDriftFin`. -/
theorem tIplaUContRescaleDriftFin_eq_rpow_smul_cCont (p : ℝ) {N : ℕ} (hN : 0 < N)
    (U : tPair(dθ, dx) → ℝ) (z : tFin(dθ, dx, N)) :
    tIplaUContRescaleDriftFin p N U z = (N : ℝ) ^ (-p) • tIplaCContRescaleDriftFin N U z := by
  rw [tIplaUContRescaleDriftFin, tIplaUContRescaleDrift_eq_rpow_smul_cCont p hN, map_smul]
/-- Continuity of `tIplaCContRescaleDriftFin N U` when `U` is `C¹` and `0 < N`. -/
theorem continuous_tIplaCContRescaleDriftFin {N : ℕ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaCContRescaleDriftFin N U : tFin(dθ, dx, N) → tFin(dθ, dx, N)) := by
  have hg := (contDiff_tIplaPhi hU : ContDiff ℝ 1 (tIplaPhi N U)).continuous_gradient one_ne_zero
  refine ((tIplaStateEquivFin dθ dx N).continuous.comp ((hg.comp
    (tIplaStateEquivFin dθ dx N).symm.continuous).const_smul (-(N : ℝ)⁻¹))).congr fun z ↦ ?_
  dsimp only [Function.comp_def, Pi.smul_apply, tIplaCContRescaleDriftFin]
  rw [tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN (hU.differentiable one_ne_zero)]
/-- Continuity of `tIplaUContRescaleDriftFin p N U` when `U` is `C¹` and `0 < N`. -/
theorem continuous_tIplaUContRescaleDriftFin (p : ℝ) {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : ContDiff ℝ 1 U) :
    Continuous (tIplaUContRescaleDriftFin p N U : tFin(dθ, dx, N) → tFin(dθ, dx, N)) :=
  ((continuous_tIplaCContRescaleDriftFin hN hU).const_smul ((N : ℝ) ^ (-p))).congr fun z ↦
    (tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN U z).symm

/-- Polynomial local Lipschitz bound for `tIplaCContRescaleDrift N U` (`0 < N`). -/
theorem norm_tIplaCContRescaleDrift_sub_le {L ℓ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasPolyLipGrad L ℓ U) (z₁ z₂ : tState(dθ, dx, N)) :
    ‖tIplaCContRescaleDrift N U z₁ - tIplaCContRescaleDrift N U z₂‖ ≤
      L * (1 + (Real.sqrt N * ‖z₁‖) ^ ℓ + (Real.sqrt N * ‖z₂‖) ^ ℓ) * ‖z₁ - z₂‖ := by
  rcases hU with ⟨hUc, hL, hℓ, hlip⟩; have hd := hUc.differentiable one_ne_zero
  let g (i : Fin N) := gradient U (tIplaStatePair (tIplaUnrescale N z₁) i) -
    gradient U (tIplaStatePair (tIplaUnrescale N z₂) i)
  let M : ℝ := L * (1 + (Real.sqrt N * ‖z₁‖) ^ ℓ + (Real.sqrt N * ‖z₂‖) ^ ℓ)
  have hsum_sq : ‖gradient (tIplaPhi N U) z₁ - gradient (tIplaPhi N U) z₂‖ ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, ‖g i‖ ^ 2 := by
    rw [show gradient (tIplaPhi N U) z₁ - gradient (tIplaPhi N U) z₂ = tIplaState
        (∑ i : Fin N, tIplaPairTheta (g i)) (fun i ↦ Real.sqrt N • tIplaPairX (g i)) from by
      rw [gradient_tIplaPhi hd z₁, gradient_tIplaPhi hd z₂]; ext q; rcases q with k | ⟨i, j⟩ <;>
        simp [g, Finset.sum_sub_distrib, smul_sub],
      norm_sq_tIplaState_eq, tIplaStateTheta_tIplaState]
    simp_rw [tIplaStateParticle_tIplaState, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), ← Finset.mul_sum]
    have hcs := (pow_le_pow_left₀ (norm_nonneg _)
      (norm_sum_le Finset.univ fun i ↦ tIplaPairTheta (g i)) 2).trans
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i ↦ ‖tIplaPairTheta (g i)‖))
    have hp : ∑ i, ‖tIplaPairTheta (g i)‖ ^ 2 + ∑ i, ‖tIplaPairX (g i)‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 :=
      by simp_rw [← Finset.sum_add_distrib, ← norm_sq_eq_tIplaPairTheta_add_tIplaPairX]
    simp only [Finset.card_fin] at hcs; nlinarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN hd,
    tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN hd, ← smul_sub, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le), mul_pow, mul_pow]
  have hsum_g : ∑ i : Fin N, ‖g i‖ ^ 2 ≤ M ^ 2 * ((N : ℝ) * ‖z₁ - z₂‖ ^ 2) := by
    rw [← sum_norm_sq_pair N (z₁ - z₂), Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := Real.rpow_le_rpow (norm_nonneg _) (norm_pair_le N z₁ i) hℓ.le
    have h2 := Real.rpow_le_rpow (norm_nonneg _) (norm_pair_le N z₂ i) hℓ.le
    have hi : ‖g i‖ ≤ M * ‖tIplaStatePair (tIplaUnrescale N (z₁ - z₂)) i‖ := (hlip _ _).trans (by
      rw [show tIplaStatePair (tIplaUnrescale N z₁) i - tIplaStatePair (tIplaUnrescale N z₂) i =
        tIplaStatePair (tIplaUnrescale N (z₁ - z₂)) i by simp]; dsimp only [M]; gcongr)
    exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (hsum_sq.trans (mul_le_mul_of_nonneg_left hsum_g hN_pos.le))
    (sq_nonneg _)).trans_eq (by dsimp only [M]; field_simp [hN_pos.ne'])

/-- Local Lipschitzness of `tIplaCContRescaleDriftFin N U` under `HasPolyLipGrad L ℓ U`. -/
theorem locallyLipschitz_tIplaCContRescaleDriftFin {L ℓ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasPolyLipGrad L ℓ U) :
    LocallyLipschitz (tIplaCContRescaleDriftFin N U : tFin(dθ, dx, N) → tFin(dθ, dx, N)) := by
  intro u; let R : ℝ := ‖u‖ + 1
  refine ⟨Real.toNNReal (L * (1 + 2 * (Real.sqrt N * R) ^ ℓ)), Metric.ball u 1,
    Metric.ball_mem_nhds u zero_lt_one, LipschitzOnWith.of_dist_le' fun x hx y hy ↦ ?_⟩
  have hball {w : tFin(dθ, dx, N)} (hw : w ∈ Metric.ball u 1) :
      (Real.sqrt N * ‖w‖) ^ ℓ ≤ (Real.sqrt N * R) ^ ℓ :=
    Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left ((norm_add_le (w - u) u).trans_eq'
      (by abel_nf) |>.trans (by linarith [Metric.mem_ball.mp hw, dist_eq_norm w u]))
      (Real.sqrt_nonneg N)) hU.2.2.1.le
  have hsub := norm_tIplaCContRescaleDrift_sub_le hN hU
    ((tIplaStateEquivFin dθ dx N).symm x) ((tIplaStateEquivFin dθ dx N).symm y)
  rw [← map_sub] at hsub; simp only [LinearIsometryEquiv.norm_map] at hsub
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  exact hsub.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [hball hx, hball hy]) hU.2.1.le) (norm_nonneg _))
/-- Local Lipschitzness of `tIplaUContRescaleDriftFin p N U` under `HasPolyLipGrad L ℓ U`. -/
theorem locallyLipschitz_tIplaUContRescaleDriftFin (p : ℝ) {L ℓ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasPolyLipGrad L ℓ U) :
    LocallyLipschitz (tIplaUContRescaleDriftFin p N U : tFin(dθ, dx, N) → tFin(dθ, dx, N)) := by
  intro u; obtain ⟨K, s, hs, hlip⟩ := locallyLipschitz_tIplaCContRescaleDriftFin hN hU u
  refine ⟨Real.toNNReal ((N : ℝ) ^ (-p)) * K, s, hs, LipschitzOnWith.of_dist_le_mul fun x hx y hy
      ↦ ?_⟩
  simp only [tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _), NNReal.coe_mul,
    Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg N) _), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hlip.dist_le_mul x hx y hy)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)
private lemma inner_cContFin_eq {N : ℕ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU : Differentiable ℝ U) (u v : tFin(dθ, dx, N)) :
    ⟪tIplaCContRescaleDriftFin N U u, v⟫_ℝ = -(N : ℝ)⁻¹ * ∑ i : Fin N,
      ⟪gradient U (tIplaStatePair (tIplaUnrescale N ((tIplaStateEquivFin dθ dx N).symm u)) i),
        tIplaStatePair (tIplaUnrescale N ((tIplaStateEquivFin dθ dx N).symm v)) i⟫_ℝ := by
  dsimp only [tIplaCContRescaleDriftFin]; rw [tIplaCContRescaleDrift_eq_neg_inv_smul_gradient hN hU]
  nth_rw 1 [← (tIplaStateEquivFin dθ dx N).apply_symm_apply v]
  rw [LinearIsometryEquiv.inner_map_map, real_inner_smul_left, gradient_tIplaPhi hU,
    inner_tIplaState_eq, tIplaStateTheta_tIplaState]
  simp_rw [tIplaStateParticle_tIplaState, sum_inner, real_inner_smul_left, ← real_inner_smul_right,
    inner_eq_tIplaPairTheta_add_tIplaPairX]; simp [Finset.sum_add_distrib]

/-- Strong anti-monotonicity (`-μ`) of `tIplaCContRescaleDriftFin N U` (`0 < N`). -/
theorem mono_tIplaCContRescaleDriftFin {μ : ℝ} {N : ℕ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU : HasStrongConvexGrad μ U) (u v : tFin(dθ, dx, N)) :
    ⟪tIplaCContRescaleDriftFin N U u - tIplaCContRescaleDriftFin N U v, u - v⟫_ℝ ≤
      -μ * ‖u - v‖ ^ 2 := by
  have hd := hU.1.differentiable one_ne_zero
  let zu := (tIplaStateEquivFin dθ dx N).symm u; let zv := (tIplaStateEquivFin dθ dx N).symm v
  have hsum_ge : μ * ((N : ℝ) * ‖zu - zv‖ ^ 2) ≤ ∑ i : Fin N,
      ⟪gradient U (tIplaStatePair (tIplaUnrescale N zu) i) -
        gradient U (tIplaStatePair (tIplaUnrescale N zv) i),
        tIplaStatePair (tIplaUnrescale N (zu - zv)) i⟫_ℝ := by
    rw [← sum_norm_sq_pair N (zu - zv), Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi :=
      hU.2.2 (tIplaStatePair (tIplaUnrescale N zu) i) (tIplaStatePair (tIplaUnrescale N zv) i)
    rw [real_inner_comm, show tIplaStatePair (tIplaUnrescale N zu) i -
      tIplaStatePair (tIplaUnrescale N zv) i =
      tIplaStatePair (tIplaUnrescale N (zu - zv)) i by simp] at hi; exact hi
  rw [inner_sub_left, inner_cContFin_eq hN hd, inner_cContFin_eq hN hd, ← mul_sub,
    ← Finset.sum_sub_distrib, congrArg (-(N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ by
      rw [show (tIplaStateEquivFin dθ dx N).symm (u - v) = zu - zv from map_sub _ u v,
        ← inner_sub_left])]
  refine (mul_le_mul_of_nonpos_left hsum_ge (neg_nonpos.mpr (by positivity))).trans_eq ?_
  rw [← map_sub (tIplaStateEquivFin dθ dx N).symm, LinearIsometryEquiv.norm_map]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']
/-- Strong anti-monotonicity (`-(μ / N ^ p)`) of `tIplaUContRescaleDriftFin p N U` (`0 < N`). -/
theorem mono_tIplaUContRescaleDriftFin (p : ℝ) {μ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (u v : tFin(dθ, dx, N)) :
    ⟪tIplaUContRescaleDriftFin p N U u - tIplaUContRescaleDriftFin p N U v, u - v⟫_ℝ ≤
      -(μ / (N : ℝ) ^ p) * ‖u - v‖ ^ 2 := by
  simp only [tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN, ← smul_sub, real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_left (mono_tIplaCContRescaleDriftFin hN hU u v)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq ?_
  rw [Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]; ring
/-- `tIplaCContRescaleDriftFin N U` vanishes at the transported `rescaledJointMinimizer N U`. -/
theorem tIplaCContRescaleDriftFin_rescaledJointMinimizer {μ : ℝ} {N : ℕ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) : tIplaCContRescaleDriftFin N U
    (tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)) = 0 := by
  dsimp only [tIplaCContRescaleDriftFin]; rw [LinearIsometryEquiv.symm_apply_apply]
  suffices tIplaCContRescaleDrift N U (rescaledJointMinimizer N U) = 0 by rw [this, map_zero]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext q; rcases q with k | ⟨i, _⟩
    exacts [by simp [tIplaCContRescaleDrift_def, tIplaCContDrift_def], Fin.elim0 i]
  · have hg0 := gradient_jointMinimizer_eq_zero hU.strongConvexOn hU.2.1
      (hU.1.differentiable one_ne_zero)
    ext q; rcases q with k | ⟨i, j⟩ <;> simp [tIplaCContRescaleDrift_def, tIplaCContDrift_def,
      tIplaStatePair_tIplaUnrescale_rescaledJointMinimizer hN U, hg0]
/-- `tIplaUContRescaleDriftFin p N U` vanishes at the transported `rescaledJointMinimizer N U`. -/
theorem tIplaUContRescaleDriftFin_rescaledJointMinimizer (p : ℝ) {μ : ℝ} {N : ℕ}
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) : tIplaUContRescaleDriftFin p N U
    (tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)) = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · dsimp only [tIplaUContRescaleDriftFin]; rw [LinearIsometryEquiv.symm_apply_apply]
    suffices tIplaUContRescaleDrift p 0 U (rescaledJointMinimizer 0 U) = 0 by rw [this, map_zero]
    ext q; rcases q with k | ⟨i, _⟩
    exacts [by simp [tIplaUContRescaleDrift_def, tIplaUContDrift_def], Fin.elim0 i]
  · rw [tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN,
      tIplaCContRescaleDriftFin_rescaledJointMinimizer hU, smul_zero]

/-- Zero-centered dissipativity of `tIplaCContRescaleDriftFin N U` (`0 < N`, `α = μ`). -/
theorem dissip_tIplaCContRescaleDriftFin {μ : ℝ} {N : ℕ} (hN : 0 < N) {U : tPair(dθ, dx) → ℝ}
    (hU : HasStrongConvexGrad μ U) (z : tFin(dθ, dx, N)) :
    ⟪tIplaCContRescaleDriftFin N U z, z⟫_ℝ ≤ -(μ / 2) * ‖z‖ ^ 2 + tIplaDissipConst μ U := by
  let z' := (tIplaStateEquivFin dθ dx N).symm z
  have hsum : (μ / 2) * ((N : ℝ) * ‖z'‖ ^ 2) - (N : ℝ) * tIplaDissipConst μ U ≤
      ∑ i : Fin N, ⟪gradient U (tIplaStatePair (tIplaUnrescale N z') i),
        tIplaStatePair (tIplaUnrescale N z') i⟫_ℝ := by
    rw [← sum_norm_sq_pair N z', Finset.mul_sum, ← show ∑ _i : Fin N, tIplaDissipConst μ U =
      (N : ℝ) * tIplaDissipConst μ U by simp, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [real_inner_comm]; exact inner_gradient_ge_of_hasStrongConvexGrad hU _
  rw [inner_cContFin_eq hN (hU.1.differentiable one_ne_zero)]
  refine (mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr (by positivity))).trans_eq ?_
  rw [show ‖z'‖ = ‖z‖ from LinearIsometryEquiv.norm_map _ z]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']; ring
/-- Zero-centered dissipativity of `tIplaUContRescaleDriftFin p N U` (`0 < N`, `α = μ / N ^ p`). -/
theorem dissip_tIplaUContRescaleDriftFin (p : ℝ) {μ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (z : tFin(dθ, dx, N)) :
    ⟪tIplaUContRescaleDriftFin p N U z, z⟫_ℝ ≤
      -((μ / (N : ℝ) ^ p) / 2) * ‖z‖ ^ 2 + (N : ℝ) ^ (-p) * tIplaDissipConst μ U := by
  rw [tIplaUContRescaleDriftFin_eq_rpow_smul_cCont p hN, real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_left (dissip_tIplaCContRescaleDriftFin hN hU z)
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)).trans_eq ?_
  rw [Real.rpow_neg (Nat.cast_nonneg N), div_eq_mul_inv]; ring
/-- `z*`-centered dissipativity of `tIplaCContRescaleDriftFin N U` (`0 < N`, `α = 2 * μ`). -/
theorem dissip_sub_rescaledJointMinimizer_tIplaCContRescaleDriftFin {μ : ℝ} {N : ℕ} (hN : 0 < N)
    {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (u : tFin(dθ, dx, N)) :
    ⟪tIplaCContRescaleDriftFin N U u, u - tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)⟫_ℝ
      ≤ -μ * ‖u - tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)‖ ^ 2 := by
  simpa [tIplaCContRescaleDriftFin_rescaledJointMinimizer hU] using mono_tIplaCContRescaleDriftFin
    hN hU u (tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U))
/-- `z*`-centered dissipativity of `tIplaUContRescaleDriftFin p N U` (`0 < N`, rate `μ / N ^ p`). -/
theorem dissip_sub_rescaledJointMinimizer_tIplaUContRescaleDriftFin (p : ℝ) {μ : ℝ} {N : ℕ}
    (hN : 0 < N) {U : tPair(dθ, dx) → ℝ} (hU : HasStrongConvexGrad μ U) (u : tFin(dθ, dx, N)) :
    ⟪tIplaUContRescaleDriftFin p N U u,
        u - tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)⟫_ℝ ≤
      -(μ / (N : ℝ) ^ p) * ‖u - tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U)‖ ^ 2 := by
  simpa [tIplaUContRescaleDriftFin_rescaledJointMinimizer p hU] using
    mono_tIplaUContRescaleDriftFin p hN hU u
      (tIplaStateEquivFin dθ dx N (rescaledJointMinimizer N U))

end DriftProperties

/-! ### Part 3: Strong SDE well-posedness, rescaling, time-change, contractions, and Lemma 1 -/

section ContinuousIPSWellPosedness
variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Strong solution predicate for the rescaled coordinate-rate IPS `\eqref{eq:00}–\eqref{eq:01}`. -/
abbrev SolvesCContIPS (z₀ : Ω → tState(dθ, dx, N)) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (P : Measure Ω) (Z : ℝ → Ω → tState(dθ, dx, N)) : Prop :=
  SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω)) (tIplaCContRescaleDriftFin N U)
    (tIplaCContRescaleDiff dθ dx N) (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)
/-- Strong solution predicate for the rescaled `N^{-p}` IPS `\eqref{eq:02}–\eqref{eq:03}`. -/
abbrev SolvesUContIPS (p : ℝ) (z₀ : Ω → tState(dθ, dx, N)) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (P : Measure Ω) (Z : ℝ → Ω → tState(dθ, dx, N)) : Prop :=
  SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω)) (tIplaUContRescaleDriftFin p N U)
    (tIplaUContRescaleDiff dθ dx N p) (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)
/-- Strong solution predicate for the unrescaled coordinate IPS `\eqref{eq:00}–\eqref{eq:01}`. -/
abbrev SolvesUnrescaledCContIPS (s₀ : Ω → tState(dθ, dx, N)) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (P : Measure Ω) (S : ℝ → Ω → tState(dθ, dx, N)) : Prop :=
  SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (s₀ ω)) (tIplaCContDriftFin N U)
    (tIplaCContDiff dθ dx N) (tIplaVecToFinBM B) P (tIplaVecToFinBM S)
/-- Strong solution predicate for the unrescaled `N^{-p}` IPS `\eqref{eq:02}–\eqref{eq:03}`. -/
abbrev SolvesUnrescaledUContIPS (p : ℝ) (s₀ : Ω → tState(dθ, dx, N)) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (P : Measure Ω) (S : ℝ → Ω → tState(dθ, dx, N)) : Prop :=
  SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (s₀ ω)) (tIplaUContDriftFin p N U)
    (tIplaUContDiff dθ dx N p) (tIplaVecToFinBM B) P (tIplaVecToFinBM S)

section IPSTheorems
variable {P : Measure Ω} {U : tPair(dθ, dx) → ℝ} {z₀ z₁ z₂ s₀ : Ω → tState(dθ, dx, N)}
  {B Z Z₁ Z₂ S : ℝ → Ω → tState(dθ, dx, N)}

private lemma sde_meas {z₀' : Ω → tFin(dθ, dx, N)} {φ diff} (t : ℝ) (hZ : SolvesAdditiveSDE z₀'
    φ diff (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)) : Measurable (Z t) :=
  (show Z t = fun ω ↦ (tIplaStateEquivFin dθ dx N).symm (tIplaVecToFinBM Z t ω) by ext; simp) ▸
    (tIplaStateEquivFin dθ dx N).symm.continuous.measurable.comp (hZ.measurable_eval t)
private lemma sde_zero {φ diff} (hZ : SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N
    (z₀ ω)) φ diff (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)) (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    ∀ᵐ ω ∂P, Z 0 ω = z₀ ω := (SolvesAdditiveSDE.apply_zero_ae hZ (hB0.mono fun _ h ↦ by
      simp [h])).mono fun _ h ↦ (tIplaStateEquivFin dθ dx N).injective (by simpa using h)

/-- Every time evaluation `Z t` of a `SolvesCContIPS` solution is measurable. -/
theorem SolvesCContIPS.measurable_eval (hZ : SolvesCContIPS z₀ U B P Z) (t : ℝ) :
    Measurable (Z t) := sde_meas t hZ
/-- Initial condition `Z 0 ω = z₀ ω` almost surely for `SolvesCContIPS`. -/
theorem SolvesCContIPS.apply_zero_ae (hZ : SolvesCContIPS z₀ U B P Z)
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) : ∀ᵐ ω ∂P, Z 0 ω = z₀ ω := sde_zero hZ hB0
/-- Every time evaluation `Z t` of a `SolvesUContIPS` solution is measurable. -/
theorem SolvesUContIPS.measurable_eval {p : ℝ} (hZ : SolvesUContIPS p z₀ U B P Z) (t : ℝ) :
    Measurable (Z t) := sde_meas t hZ
/-- Initial condition `Z 0 ω = z₀ ω` almost surely for `SolvesUContIPS`. -/
theorem SolvesUContIPS.apply_zero_ae {p : ℝ} (hZ : SolvesUContIPS p z₀ U B P Z)
    (hB0 : ∀ᵐ ω ∂P, B 0 ω = 0) : ∀ᵐ ω ∂P, Z 0 ω = z₀ ω := sde_zero hZ hB0

private lemma solvesIPS_tIplaRescale_aux (hN : 0 < N) {φ₁ φ₂ : tFin(dθ, dx, N) → tFin(dθ, dx, N)}
    (cθ cx c : ℝ) (hcθ : cθ = c) (hcx : (Real.sqrt N)⁻¹ * cx = c)
    (hφ : ∀ x : tState(dθ, dx, N), φ₂ (tIplaStateEquivFin dθ dx N (tIplaRescale N x)) =
      tIplaStateEquivFin dθ dx N (tIplaRescale N ((tIplaStateEquivFin dθ dx N).symm
        (φ₁ (tIplaStateEquivFin dθ dx N x))))) :
    SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (tIplaRescale N (s₀ ω))) φ₂
        (c • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ))
        (tIplaVecToFinBM B) P (tIplaVecToFinBM (fun t ω ↦ tIplaRescale N (S t ω))) ↔
      SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (s₀ ω)) φ₁
        (tIplaBlockDiagMatrix dθ dx N cθ cx) (tIplaVecToFinBM B) P (tIplaVecToFinBM S) := by
  let T : tFin(dθ, dx, N) ≃L[ℝ] tFin(dθ, dx, N) :=
    { toFun := fun z ↦
        tIplaStateEquivFin dθ dx N (tIplaRescale N ((tIplaStateEquivFin dθ dx N).symm z))
      invFun := fun z ↦
        tIplaStateEquivFin dθ dx N (tIplaUnrescale N ((tIplaStateEquivFin dθ dx N).symm z))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
      left_inv := fun z ↦ by simp [hN], right_inv := fun z ↦ by simp [hN],
      continuous_toFun := (tIplaStateEquivFin dθ dx N).continuous.comp
        ((tIplaRescale N).continuous.comp (tIplaStateEquivFin dθ dx N).symm.continuous),
      continuous_invFun := (tIplaStateEquivFin dθ dx N).continuous.comp
        ((tIplaUnrescale N).continuous.comp (tIplaStateEquivFin dθ dx N).symm.continuous) }
  have hT (x : tState(dθ, dx, N)) : T (tIplaStateEquivFin dθ dx N x) =
      tIplaStateEquivFin dθ dx N (tIplaRescale N x) := by simp [T]
  have hφ' (x : tFin(dθ, dx, N)) : φ₂ (T x) = T (φ₁ x) := by
    simpa [T] using hφ ((tIplaStateEquivFin dθ dx N).symm x)
  have hB (v : tFin(dθ, dx, N)) :
      Matrix.toEuclideanLin (c • (1 : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ)) v =
        T (Matrix.toEuclideanLin (tIplaBlockDiagMatrix dθ dx N cθ cx) v) := by
    apply (tIplaStateEquivFin dθ dx N).symm.injective
    have hv : v = tIplaStateEquivFin dθ dx N ((tIplaStateEquivFin dθ dx N).symm v) := by simp
    conv_lhs => rw [hv, ← tIplaBlockDiagMatrix_same dθ dx N c,
      tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix]
    rw [show T _ = tIplaStateEquivFin dθ dx N (tIplaRescale N
      ((tIplaStateEquivFin dθ dx N).symm _)) from rfl, LinearIsometryEquiv.symm_apply_apply]
    conv_rhs => rw [hv, tIplaStateEquivFin_symm_toEuclideanLin_tIplaBlockDiagMatrix]
    ext p; rcases p with k | ⟨i, j⟩ <;> simp [hcθ, hcx, ← mul_assoc]
  have hint (f : ℝ → tFin(dθ, dx, N)) (a b : ℝ) : T (∫ s in a..b, f s) = ∫ s in a..b, T (f s) :=
    by simp only [intervalIntegral, map_sub, T.integral_comp_comm]
  rw [show (fun ω ↦ tIplaStateEquivFin dθ dx N (tIplaRescale N (s₀ ω))) =
        fun ω ↦ T (tIplaStateEquivFin dθ dx N (s₀ ω)) from funext fun ω ↦ (hT (s₀ ω)).symm,
    show tIplaVecToFinBM (fun t ω ↦ tIplaRescale N (S t ω)) = fun t ω ↦ T (tIplaVecToFinBM S t ω)
      from funext fun t ↦ funext fun ω ↦ (hT (S t ω)).symm]
  refine ⟨fun ⟨hm, hae⟩ ↦ ⟨fun t ↦ by simpa only [Function.comp_def, T.symm_apply_apply] using
      T.symm.continuous.measurable.comp (hm t), hae.mono fun ω ⟨hc, heq⟩ ↦
      ⟨by simpa only [Function.comp_def, T.symm_apply_apply] using
        T.symm.continuous.comp_continuousOn hc, fun t ht ↦ T.injective (by
        have h := heq t ht; dsimp only at h
        rw [h, map_add, map_add, hint, hB]; simp_rw [hφ'])⟩⟩,
    fun ⟨hm, hae⟩ ↦ ⟨fun t ↦ T.continuous.measurable.comp (hm t), hae.mono fun ω ⟨hc, heq⟩ ↦
      ⟨T.continuous.comp_continuousOn hc, fun t ht ↦ by
        dsimp only; rw [heq t ht, map_add, map_add, hint, hB]; simp_rw [hφ']⟩⟩⟩

/-- Unrescaled-to-rescaled equivalence for the coordinate-rate IPS (`0 < N`). -/
theorem solvesCContIPS_tIplaRescale_iff (hN : 0 < N) :
    SolvesCContIPS (fun ω ↦ tIplaRescale N (s₀ ω)) U B P (fun t ω ↦ tIplaRescale N (S t ω)) ↔
      SolvesUnrescaledCContIPS s₀ U B P S := solvesIPS_tIplaRescale_aux hN _ _ _ rfl
  (by rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]; congr 1; ring) fun x ↦ by
    simp only [tIplaCContRescaleDriftFin, tIplaCContDriftFin,
      LinearIsometryEquiv.symm_apply_apply, tIplaCContRescaleDrift_tIplaRescale hN]
/-- Rescaled-to-unrescaled equivalence for the coordinate-rate IPS (`0 < N`). -/
theorem solvesUnrescaledCContIPS_tIplaUnrescale_iff (hN : 0 < N) :
    SolvesUnrescaledCContIPS (fun ω ↦ tIplaUnrescale N (z₀ ω)) U B P
        (fun t ω ↦ tIplaUnrescale N (Z t ω)) ↔ SolvesCContIPS z₀ U B P Z := by
  rw [← solvesCContIPS_tIplaRescale_iff hN]; simp only [tIplaRescale_tIplaUnrescale hN]
/-- Unrescaled-to-rescaled equivalence for the `N^{-p}` time-scaled IPS (`0 < N`). -/
theorem solvesUContIPS_tIplaRescale_iff (p : ℝ) (hN : 0 < N) :
    SolvesUContIPS p (fun ω ↦ tIplaRescale N (s₀ ω)) U B P (fun t ω ↦ tIplaRescale N (S t ω)) ↔
      SolvesUnrescaledUContIPS p s₀ U B P S := solvesIPS_tIplaRescale_aux hN _ _ _ rfl (by
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
    Real.rpow_add (Nat.cast_pos.mpr hN), Real.rpow_one]; congr 1; ring) fun x ↦ by
    simp only [tIplaUContRescaleDriftFin, tIplaUContDriftFin,
      LinearIsometryEquiv.symm_apply_apply, tIplaUContRescaleDrift_tIplaRescale p hN]
/-- Rescaled-to-unrescaled equivalence for the `N^{-p}` time-scaled IPS (`0 < N`). -/
theorem solvesUnrescaledUContIPS_tIplaUnrescale_iff (p : ℝ) (hN : 0 < N) :
    SolvesUnrescaledUContIPS p (fun ω ↦ tIplaUnrescale N (z₀ ω)) U B P
        (fun t ω ↦ tIplaUnrescale N (Z t ω)) ↔ SolvesUContIPS p z₀ U B P Z := by
  rw [← solvesUContIPS_tIplaRescale_iff p hN]; simp only [tIplaRescale_tIplaUnrescale hN]

private lemma indepFun_fin (hz₀B : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) :
    IndepFun (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω))
      (fun ω (t : ℝ) ↦ tIplaVecToFinBM B t ω) P :=
  hz₀B.comp (tIplaStateEquivFin dθ dx N).continuous.measurable (.of_eval fun t ↦
    (tIplaStateEquivFin dθ dx N).continuous.measurable.comp (measurable_pi_apply t))
private lemma memLp_fin {f : Ω → tState(dθ, dx, N)} (hf : MemLp f 2 P) :
    MemLp (fun ω ↦ tIplaStateEquivFin dθ dx N (f ω)) 2 P := hf.continuousLinearMap_comp
  (tIplaStateEquivFin dθ dx N).toContinuousLinearEquiv.toContinuousLinearMap
private lemma memLp_state {f : Ω → tState(dθ, dx, N)}
    (hf : MemLp (fun ω ↦ tIplaStateEquivFin dθ dx N (f ω)) 2 P) : MemLp f 2 P :=
  (show f = fun ω ↦ (tIplaStateEquivFin dθ dx N).symm (tIplaStateEquivFin dθ dx N (f ω)) from
    funext fun _ ↦ (LinearIsometryEquiv.symm_apply_apply _ _).symm) ▸ hf.continuousLinearMap_comp
      (tIplaStateEquivFin dθ dx N).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- Pathwise uniqueness for `SolvesCContIPS` under `HasPolyLipGrad L ℓ U` (`0 < N`). -/
theorem ae_eq_of_solvesCContIPS {L ℓ : ℝ} (hN : 0 < N) (hU : HasPolyLipGrad L ℓ U)
    (hz : z₁ =ᵐ[P] z₂) (hZ₁ : SolvesCContIPS z₁ U B P Z₁) (hZ₂ : SolvesCContIPS z₂ U B P Z₂) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, Z₁ t ω = Z₂ t ω :=
  (ae_eq_of_solvesAdditiveSDE (locallyLipschitz_tIplaCContRescaleDriftFin hN hU)
    (hz.mono fun _ h ↦ by simp [h]) hZ₁ hZ₂).mono fun _ h t ht ↦
      (tIplaStateEquivFin dθ dx N).injective (h t ht)
/-- Pathwise uniqueness for `SolvesUContIPS` under `HasPolyLipGrad L ℓ U` (`0 < N`). -/
theorem ae_eq_of_solvesUContIPS {p L ℓ : ℝ} (hN : 0 < N) (hU : HasPolyLipGrad L ℓ U)
    (hz : z₁ =ᵐ[P] z₂) (hZ₁ : SolvesUContIPS p z₁ U B P Z₁)
    (hZ₂ : SolvesUContIPS p z₂ U B P Z₂) : ∀ᵐ ω ∂P, ∀ t ≥ 0, Z₁ t ω = Z₂ t ω :=
  (ae_eq_of_solvesAdditiveSDE (locallyLipschitz_tIplaUContRescaleDriftFin p hN hU)
    (hz.mono fun _ h ↦ by simp [h]) hZ₁ hZ₂).mono fun _ h t ht ↦
      (tIplaStateEquivFin dθ dx N).injective (h t ht)

/-- `L²` integrability `MemLp (Z t) 2 P` for `SolvesCContIPS` (`0 < N`). -/
theorem memLp_two_of_solvesCContIPS {L ℓ μ : ℝ} (hN : 0 < N) (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hz₀ : MemLp z₀ 2 P)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (Z t) 2 P :=
  memLp_state (memLp_two_of_solvesAdditiveSDE_of_monotone (memLp_fin hz₀)
    (locallyLipschitz_tIplaCContRescaleDriftFin hN hU_lip) hU_sc.2.1
    (mono_tIplaCContRescaleDriftFin hN hU_sc) hB hZ ht)
/-- `L²` integrability `MemLp (Z t) 2 P` for `SolvesUContIPS` (`0 < N`). -/
theorem memLp_two_of_solvesUContIPS {p L ℓ μ : ℝ} (hN : 0 < N) (hU_lip : HasPolyLipGrad L ℓ U)
    (hU_sc : HasStrongConvexGrad μ U) (hz₀ : MemLp z₀ 2 P)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (hZ : SolvesUContIPS p z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) : MemLp (Z t) 2 P := memLp_state
  (memLp_two_of_solvesAdditiveSDE_of_monotone (memLp_fin hz₀)
    (locallyLipschitz_tIplaUContRescaleDriftFin p hN hU_lip)
    (div_pos hU_sc.2.1 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p))
    (mono_tIplaUContRescaleDriftFin p hN hU_sc) hB hZ ht)

/-- Pathwise exponential contraction at rate `μ` for `SolvesCContIPS`. -/
theorem norm_sub_le_exp_of_solvesCContIPS {μ : ℝ} (hN : 0 < N) (hU : HasStrongConvexGrad μ U)
    (hZ₁ : SolvesCContIPS z₁ U B P Z₁) (hZ₂ : SolvesCContIPS z₂ U B P Z₂) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, ‖Z₁ t ω - Z₂ t ω‖ ≤ Real.exp (-μ * t) * ‖z₁ ω - z₂ ω‖ :=
  (norm_sub_le_exp_of_solvesAdditiveSDE (continuous_tIplaCContRescaleDriftFin hN hU.1)
    (mono_tIplaCContRescaleDriftFin hN hU) hZ₁ hZ₂).mono fun _ h t ht ↦ by
    simpa only [tIplaVecToFinBM_apply, ← map_sub, LinearIsometryEquiv.norm_map] using h t ht
/-- Pathwise exponential contraction at rate `μ / N ^ p` for `SolvesUContIPS`. -/
theorem norm_sub_le_exp_of_solvesUContIPS {p μ : ℝ} (hN : 0 < N) (hU : HasStrongConvexGrad μ U)
    (hZ₁ : SolvesUContIPS p z₁ U B P Z₁) (hZ₂ : SolvesUContIPS p z₂ U B P Z₂) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0, ‖Z₁ t ω - Z₂ t ω‖ ≤ Real.exp (-(μ / (N : ℝ) ^ p) * t) * ‖z₁ ω - z₂ ω‖ :=
  (norm_sub_le_exp_of_solvesAdditiveSDE (continuous_tIplaUContRescaleDriftFin p hN hU.1)
    (mono_tIplaUContRescaleDriftFin p hN hU) hZ₁ hZ₂).mono fun _ h t ht ↦ by
    simpa only [tIplaVecToFinBM_apply, ← map_sub, LinearIsometryEquiv.norm_map] using h t ht

/-- `L²` exponential contraction at rate `2 * μ` for `SolvesCContIPS`. -/
theorem integral_norm_sub_sq_le_exp_of_solvesCContIPS {μ : ℝ} (hN : 0 < N)
    (hU : HasStrongConvexGrad μ U) (hZ₁ : SolvesCContIPS z₁ U B P Z₁)
    (hZ₂ : SolvesCContIPS z₂ U B P Z₂) (hz : MemLp (fun ω ↦ z₁ ω - z₂ ω) 2 P) {t : ℝ}
    (ht : 0 ≤ t) : ∫ ω, ‖Z₁ t ω - Z₂ t ω‖ ^ 2 ∂P ≤
      Real.exp (-2 * μ * t) * ∫ ω, ‖z₁ ω - z₂ ω‖ ^ 2 ∂P := by
  simpa only [tIplaVecToFinBM_apply, ← map_sub, LinearIsometryEquiv.norm_map] using
    integral_norm_sub_sq_le_exp_of_solvesAdditiveSDE (continuous_tIplaCContRescaleDriftFin hN hU.1)
      (mono_tIplaCContRescaleDriftFin hN hU) hZ₁ hZ₂
      (by simpa only [← map_sub] using memLp_fin hz) ht
/-- `L²` exponential contraction at rate `2 * (μ / N ^ p)` for `SolvesUContIPS`. -/
theorem integral_norm_sub_sq_le_exp_of_solvesUContIPS {p μ : ℝ} (hN : 0 < N)
    (hU : HasStrongConvexGrad μ U) (hZ₁ : SolvesUContIPS p z₁ U B P Z₁)
    (hZ₂ : SolvesUContIPS p z₂ U B P Z₂) (hz : MemLp (fun ω ↦ z₁ ω - z₂ ω) 2 P) {t : ℝ}
    (ht : 0 ≤ t) : ∫ ω, ‖Z₁ t ω - Z₂ t ω‖ ^ 2 ∂P ≤
      Real.exp (-2 * (μ / (N : ℝ) ^ p) * t) * ∫ ω, ‖z₁ ω - z₂ ω‖ ^ 2 ∂P := by
  simpa only [tIplaVecToFinBM_apply, ← map_sub, LinearIsometryEquiv.norm_map] using
    integral_norm_sub_sq_le_exp_of_solvesAdditiveSDE
      (continuous_tIplaUContRescaleDriftFin p hN hU.1) (mono_tIplaUContRescaleDriftFin p hN hU)
      hZ₁ hZ₂ (by simpa only [← map_sub] using memLp_fin hz) ht

private lemma timeChange_ips {φ : tFin(dθ, dx, N) → tFin(dθ, dx, N)}
    {diff : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hX : SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω)) φ diff
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)) :
    SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω)) (lam • φ) (Real.sqrt lam • diff)
      (tIplaVecToFinBM (tIplaScaledBM lam B)) P (tIplaVecToFinBM (fun t ω ↦ Z (lam * t) ω)) := by
  refine ⟨fun t ↦ hX.measurable_eval (lam * t), hX.2.mono fun ω ⟨hc, heq⟩ ↦ ⟨hc.comp
    (continuous_const.mul continuous_id).continuousOn (fun _ ht ↦ mul_nonneg hlam.le ht),
    fun t ht ↦ ?_⟩⟩
  have hint : ∫ s in (0 : ℝ)..t, (lam • φ) (tIplaVecToFinBM (fun t ω ↦ Z (lam * t) ω) s ω) =
      ∫ r in (0 : ℝ)..(lam * t), φ (tIplaVecToFinBM Z r ω) := by
    change ∫ s in (0 : ℝ)..t, lam • φ (tIplaVecToFinBM Z (lam * s) ω) = _
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left
      (fun r ↦ φ (tIplaVecToFinBM Z r ω)) hlam.ne', mul_zero, smul_inv_smul₀ hlam.ne']
  rw [hint, tIplaVecToFinBM_tIplaScaledBM, LinearEquiv.map_smul, LinearMap.smul_apply, map_smul,
    smul_inv_smul₀ (Real.sqrt_pos.mpr hlam).ne']; exact heq (lam * t) (mul_nonneg hlam.le ht)

/-- **Time-change theorem** (`\eqref{eq:008}–\eqref{eq:009}`) for `SolvesCContIPS`. -/
theorem solvesAdditiveSDE_timeChange_cContRescale (hZ : SolvesCContIPS z₀ U B P Z)
    {lam : ℝ} (hlam : 0 < lam) : SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω))
      (lam • tIplaCContRescaleDriftFin N U) (Real.sqrt lam • tIplaCContRescaleDiff dθ dx N)
      (tIplaVecToFinBM (tIplaScaledBM lam B)) P (tIplaVecToFinBM (fun t ω ↦ Z (lam * t) ω)) :=
  timeChange_ips hlam hZ
/-- **Time-change theorem** (`\eqref{eq:004}–\eqref{eq:005}`) for `SolvesUContIPS`. -/
theorem solvesAdditiveSDE_timeChange_uContRescale {p : ℝ} (hZ : SolvesUContIPS p z₀ U B P Z)
    {lam : ℝ} (hlam : 0 < lam) : SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω))
      (lam • tIplaUContRescaleDriftFin p N U) (Real.sqrt lam • tIplaUContRescaleDiff dθ dx N p)
      (tIplaVecToFinBM (tIplaScaledBM lam B)) P (tIplaVecToFinBM (fun t ω ↦ Z (lam * t) ω)) :=
  timeChange_ips hlam hZ

private lemma l2_bound_ips (hz₀_meas : Measurable z₀) (hz₀ : MemLp z₀ 2 P)
    (hz₀B : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P)
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {φ₁ : tFin(dθ, dx, N) → tFin(dθ, dx, N)} (hφ₁ : LocallyLipschitz φ₁)
    (c₀ : tState(dθ, dx, N)) (α b : ℝ) (hα : 0 < α)
    (hdissip : ∀ u, ⟪φ₁ u, u - tIplaStateEquivFin dθ dx N c₀⟫_ℝ ≤
      -(α / 2) * ‖u - tIplaStateEquivFin dθ dx N c₀‖ ^ 2 + b)
    {diff : Matrix (Fin (dθ + N * dx)) (Fin (dθ + N * dx)) ℝ}
    (hZ : SolvesAdditiveSDE (fun ω ↦ tIplaStateEquivFin dθ dx N (z₀ ω)) φ₁ diff
      (tIplaVecToFinBM B) P (tIplaVecToFinBM Z)) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖Z t ω - c₀‖ ^ 2 ∂P ≤ Real.exp (-α * t) * ∫ ω, ‖z₀ ω - c₀‖ ^ 2 ∂P +
      (2 * b + Matrix.trace (diffᵀ * diff)) * ((1 - Real.exp (-α * t)) / α) := by
  simpa only [Function.comp_apply, tIplaVecToFinBM_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] using integral_norm_sub_sq_le_of_solvesAdditiveSDE
    ((tIplaStateEquivFin dθ dx N).continuous.measurable.comp hz₀_meas) (memLp_fin hz₀)
    (indepFun_fin hz₀B) hφ₁ hα hdissip hB hZ ht

private lemma l2_stat {v i0 c α μ t : ℝ}
    (hv : v ≤ Real.exp (-α * t) * i0 + c * ((1 - Real.exp (-α * t)) / μ))
    (hα : 0 ≤ α) (hμ : 0 < μ) (hi0 : 0 ≤ i0) (hc : 0 ≤ c) (ht : 0 ≤ t) : v ≤ i0 + c / μ :=
  hv.trans (add_le_add (mul_le_of_le_one_left hi0 (Real.exp_le_one_iff.mpr (by nlinarith))) (by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hc (by linarith [Real.exp_pos (-α * t)])) hμ.le))

section WellPosednessAndMoments
variable {L ℓ μ : ℝ} (hN : 0 < N) (hU_lip : HasPolyLipGrad L ℓ U)
  (hU_sc : HasStrongConvexGrad μ U) (hz₀_meas : Measurable z₀) (hz₀ : MemLp z₀ 2 P)
  (hz₀B : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
include hN hU_lip hU_sc hz₀_meas hz₀ hz₀B hB

/-- Global strong existence for `SolvesCContIPS` under A1–A2 (`0 < N`). -/
theorem exists_solvesCContIPS : ∃ Z : ℝ → Ω → tState(dθ, dx, N), SolvesCContIPS z₀ U B P Z :=
  let ⟨X, hX⟩ := exists_solvesAdditiveSDE_of_monotone (z₀ := 0)
    ((tIplaStateEquivFin dθ dx N).continuous.measurable.comp hz₀_meas) (memLp_fin hz₀)
    (indepFun_fin hz₀B) (locallyLipschitz_tIplaCContRescaleDriftFin hN hU_lip) hU_sc.2.1
    (fun u ↦ mono_tIplaCContRescaleDriftFin hN hU_sc u 0) (tIplaCContRescaleDiff dθ dx N) hB
  ⟨tIplaFinToVecBM X, (congrArg (SolvesAdditiveSDE _ _ _ _ _)
    (funext fun _ ↦ funext (tIplaVecToFinBM_tIplaFinToVecBM X _))).mpr hX⟩
/-- Global strong existence for `SolvesUContIPS` under A1–A2 (`0 < N`). -/
theorem exists_solvesUContIPS (p : ℝ) :
    ∃ Z : ℝ → Ω → tState(dθ, dx, N), SolvesUContIPS p z₀ U B P Z :=
  let ⟨X, hX⟩ := exists_solvesAdditiveSDE_of_monotone (z₀ := 0)
    ((tIplaStateEquivFin dθ dx N).continuous.measurable.comp hz₀_meas) (memLp_fin hz₀)
    (indepFun_fin hz₀B) (locallyLipschitz_tIplaUContRescaleDriftFin p hN hU_lip)
    (div_pos hU_sc.2.1 (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) p))
    (fun u ↦ mono_tIplaUContRescaleDriftFin p hN hU_sc u 0) (tIplaUContRescaleDiff dθ dx N p) hB
  ⟨tIplaFinToVecBM X, (congrArg (SolvesAdditiveSDE _ _ _ _ _)
    (funext fun _ ↦ funext (tIplaVecToFinBM_tIplaFinToVecBM X _))).mpr hX⟩

/-- Time-dependent zero-centered `L²` moment bound for `SolvesCContIPS`. -/
theorem integral_norm_sq_le_cCont (hZ : SolvesCContIPS z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ Real.exp (-μ * t) * ∫ ω, ‖z₀ ω‖ ^ 2 ∂P +
      2 * (tIplaDissipConst μ U + (dθ : ℝ) / N + dx) * ((1 - Real.exp (-μ * t)) / μ) := by
  have h := l2_bound_ips hz₀_meas hz₀ hz₀B hB (locallyLipschitz_tIplaCContRescaleDriftFin hN
    hU_lip) 0 μ (tIplaDissipConst μ U) hU_sc.2.1
    (fun u ↦ by simpa using dissip_tIplaCContRescaleDriftFin hN hU_sc u) hZ ht
  simp only [sub_zero, trace_transpose_mul_tIplaCContRescaleDiff hN] at h
  exact h.trans_eq (by ring)
/-- Time-dependent zero-centered `L²` moment bound for `SolvesUContIPS`. -/
theorem integral_norm_sq_le_uCont {p : ℝ} (hZ : SolvesUContIPS p z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤ Real.exp (-(μ / (N : ℝ) ^ p) * t) * ∫ ω, ‖z₀ ω‖ ^ 2 ∂P +
      2 * (tIplaDissipConst μ U + (dθ : ℝ) / N + dx) *
        ((1 - Real.exp (-(μ / (N : ℝ) ^ p) * t)) / μ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h := l2_bound_ips hz₀_meas hz₀ hz₀B hB (locallyLipschitz_tIplaUContRescaleDriftFin p hN
    hU_lip) 0 (μ / (N : ℝ) ^ p) ((N : ℝ) ^ (-p) * tIplaDissipConst μ U)
    (div_pos hU_sc.2.1 (Real.rpow_pos_of_pos hN_pos p))
    (fun u ↦ by simpa using dissip_tIplaUContRescaleDriftFin p hN hU_sc u) hZ ht
  simp only [sub_zero, trace_transpose_mul_tIplaUContRescaleDiff hN p] at h
  refine h.trans_eq ?_; rw [Real.rpow_neg hN_pos.le]
  field_simp [(Real.rpow_pos_of_pos hN_pos p).ne', hU_sc.2.1.ne']; ring

/-- **Lemma 1 (`\label{lemma0}`, coordinate-rate system)**: uniform-in-time `L²` bound (`0 < N`). -/
theorem lemma1_cContRescale_l2_bound (hZ : SolvesCContIPS z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖z₀ ω‖ ^ 2 ∂P + 2 * (tIplaDissipConst μ U + (dθ : ℝ) / N + dx) / μ := by
  have hμ := hU_sc.2.1; have : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  exact l2_stat (integral_norm_sq_le_cCont hN hU_lip hU_sc hz₀_meas hz₀ hz₀B hB hZ ht)
    hμ.le hμ (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity) ht
/-- **Lemma 1 (`\label{lemma0}`, `N^{-p}` IPS)**: uniform-in-time `L²` bound (`0 < N`). -/
theorem lemma1_uContRescale_l2_bound {p : ℝ} (hZ : SolvesUContIPS p z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) : ∫ ω, ‖Z t ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖z₀ ω‖ ^ 2 ∂P + 2 * (tIplaDissipConst μ U + (dθ : ℝ) / N + dx) / μ := by
  have hμ := hU_sc.2.1; have : 0 ≤ tIplaDissipConst μ U := by rw [tIplaDissipConst_def]; positivity
  exact l2_stat (integral_norm_sq_le_uCont hN hU_lip hU_sc hz₀_meas hz₀ hz₀B hB hZ ht)
    (div_nonneg hμ.le (Real.rpow_nonneg (Nat.cast_nonneg N) p)) hμ
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity) ht

/-- Sharp `z*`-centered `L²` bound for `SolvesCContIPS` (`0 < N`). -/
theorem integral_norm_sub_rescaledJointMinimizer_sq_le_cCont (hZ : SolvesCContIPS z₀ U B P Z)
    {t : ℝ} (ht : 0 ≤ t) : ∫ ω, ‖Z t ω - rescaledJointMinimizer N U‖ ^ 2 ∂P ≤
      Real.exp (-2 * μ * t) * ∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P +
        (((dθ : ℝ) + N * dx) / (μ * N)) * (1 - Real.exp (-2 * μ * t)) := by
  refine (l2_bound_ips hz₀_meas hz₀ hz₀B hB (locallyLipschitz_tIplaCContRescaleDriftFin hN
    hU_lip) (rescaledJointMinimizer N U) (2 * μ) 0 (by linarith [hU_sc.2.1]) (fun u ↦ by
      linarith [dissip_sub_rescaledJointMinimizer_tIplaCContRescaleDriftFin hN hU_sc u])
    hZ ht).trans_eq ?_
  rw [trace_transpose_mul_tIplaCContRescaleDiff hN]
  field_simp [Nat.cast_ne_zero.mpr hN.ne', hU_sc.2.1.ne']; ring
/-- Sharp `z*`-centered `L²` bound for `SolvesUContIPS` (`0 < N`), rate `μ / N ^ p`. -/
theorem integral_norm_sub_rescaledJointMinimizer_sq_le_uCont {p : ℝ}
    (hZ : SolvesUContIPS p z₀ U B P Z) {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, ‖Z t ω - rescaledJointMinimizer N U‖ ^ 2 ∂P ≤ Real.exp (-2 * (μ / (N : ℝ) ^ p) * t) *
      ∫ ω, ‖z₀ ω - rescaledJointMinimizer N U‖ ^ 2 ∂P +
        (((dθ : ℝ) + N * dx) / (μ * N)) * (1 - Real.exp (-2 * (μ / (N : ℝ) ^ p) * t)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine (l2_bound_ips hz₀_meas hz₀ hz₀B hB (locallyLipschitz_tIplaUContRescaleDriftFin p hN
    hU_lip) (rescaledJointMinimizer N U) (2 * (μ / (N : ℝ) ^ p)) 0
    (mul_pos two_pos (div_pos hU_sc.2.1 (Real.rpow_pos_of_pos hN_pos p))) (fun u ↦ by
      linarith [dissip_sub_rescaledJointMinimizer_tIplaUContRescaleDriftFin p hN hU_sc u])
    hZ ht).trans_eq ?_
  rw [trace_transpose_mul_tIplaUContRescaleDiff hN p]
  field_simp [(Real.rpow_pos_of_pos hN_pos p).ne', hN_pos.ne', hU_sc.2.1.ne']; ring

end WellPosednessAndMoments
end IPSTheorems
end ContinuousIPSWellPosedness
end Papers.arxiv_2403_19587
end
end
