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

/-!
# One-Step Drift and Noise Estimates for Coordinate-Wise Tamed `tIPLAc`

Noise matrix representation, Gaussian `L^{2q}` increment bounds, measurability/independence of
discrete `tIPLAc` iterates, and deterministic one-step drift bounds under `A3-i` and `A3-ii` for
Tim Johnston, Nikolaos Makras, and Sotirios Sabanis, *Taming the Interacting Particle Langevin
Algorithm: The Superlinear case* (`arXiv:2403.19587`,
`tIPLA_arxiv.tex`):

1. Pair notation, deterministic drift update `tIplaCDetPair`, noise pair `tIplaCNoisePair` and its
   Frobenius matrix representation `tIplaCNoiseMatrix`, and `L^{2q}` noise bounds
   (`integral_norm_rpow_tIplaCNoisePair_sub_le`, `integral_norm_sq_tIplaCNoisePair_le`).
2. One-step deterministic drift bounds under `A3-i`
   (`norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity`) and `A3-ii`
   (`norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity`), plus the scaled drift estimate
   `norm_sq_tIplaCDrift_smul_pair_le`.

## Main declarations

* `Papers.arxiv_2403_19587.tIplaCPair`, `Papers.arxiv_2403_19587.tIplaCInterpPair`,
  `Papers.arxiv_2403_19587.tIplaCDetPair`, `Papers.arxiv_2403_19587.tIplaCNoisePair`,
  `Papers.arxiv_2403_19587.tIplaCNoisePairCLM`,
  `Papers.arxiv_2403_19587.tIplaCNoiseMatrix`.
* `Papers.arxiv_2403_19587.trace_tIplaCNoiseMatrix`,
  `Papers.arxiv_2403_19587.integral_tIplaCNoisePair_eq_zero`,
  `Papers.arxiv_2403_19587.integral_norm_rpow_tIplaCNoisePair_sub_le`,
  `Papers.arxiv_2403_19587.integral_norm_rpow_tIplaCNoisePair_le`,
  `Papers.arxiv_2403_19587.integral_norm_sq_tIplaCNoisePair_le`.
* `Papers.arxiv_2403_19587.norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity`,
  `Papers.arxiv_2403_19587.norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity`,
  `Papers.arxiv_2403_19587.norm_sq_tIplaCDrift_smul_pair_le`.

## Source correspondence

* `tIPLA_arxiv.tex`:
  * Appendix A.3 (`\label{lemma4}`, lines 1222–1271): one-step decomposition and deterministic
    coordinate-wise drift bounds for `tIPLAc`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2403_19587

local notation3 "tPair(" dθ ", " dx ")" => EuclideanSpace ℝ (Fin dθ ⊕ Fin dx)
local notation3 "tState(" dθ ", " dx ", " N ")" => EuclideanSpace ℝ (Fin dθ ⊕ (Fin N × Fin dx))

/-! ### Part 1: Noise representation and measurability of `tIPLAc` pairs -/

section NoiseAndMeasurability

variable {dθ dx N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Joint parameter-particle pair `(θ_n, X_n^i)` of discrete `tIPLAc` iterates. -/
abbrev tIplaCPair (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : Ω → tState(dθ, dx, N)) (n : ℕ) (i : Fin N)
    (ω : Ω) : tPair(dθ, dx) :=
  tIplaStatePair (tIplaCIter μ lam N U (fun j ↦ tIplaBMIncrement (tIplaScaledBM lam B) j ω)
    (tIplaUnrescale N (z₀ ω)) n) i

/-- Joint parameter-particle pair `(θ̄_t, X̄_t^i)` of interpolated `tIPLAc` trajectories. -/
abbrev tIplaCInterpPair (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (B : ℝ → Ω → tState(dθ, dx, N)) (z₀ : Ω → tState(dθ, dx, N)) (t : ℝ) (i : Fin N)
    (ω : Ω) : tPair(dθ, dx) :=
  tIplaStatePair (tIplaCInterp μ lam N U B (tIplaUnrescale N (z₀ ω)) t ω) i

/-- Deterministic one-step drift update pair `(Δθ, Δx^i)` of `tIPLAc` at state `s`. -/
def tIplaCDetPair (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N))
    (i : Fin N) : tPair(dθ, dx) :=
  tIplaStatePair (s + lam • tIplaCDrift μ lam N U s) i

/-- Definitional formula for `tIplaCDetPair`. -/
theorem tIplaCDetPair_def (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N))
    (i : Fin N) :
    tIplaCDetPair μ lam N U s i = tIplaStatePair (s + lam • tIplaCDrift μ lam N U s) i := rfl

/-- Parameter-block projection of `tIplaCDetPair`. -/
@[simp, grind =] theorem tIplaPairTheta_tIplaCDetPair (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N) :
    tIplaPairTheta (tIplaCDetPair μ lam N U s i) = tIplaStateTheta s - (lam / (N : ℝ)) •
      ∑ j : Fin N, tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair s j)) := by
  simp [tIplaCDetPair_def, div_eq_mul_inv, smul_smul, sub_eq_add_neg]

/-- Particle-block projection of `tIplaCDetPair`. -/
@[simp, grind =] theorem tIplaPairX_tIplaCDetPair (μ lam : ℝ) (N : ℕ)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N) :
    tIplaPairX (tIplaCDetPair μ lam N U s i) =
      tIplaStateParticle s i - lam • tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair s i)) := by
  simp [tIplaCDetPair_def, sub_eq_add_neg]

/-- Borel measurability of `s ↦ tIplaCDetPair μ lam N U s i`. -/
theorem measurable_tIplaCDetPair (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ) (i : Fin N) :
    Measurable (fun s : tState(dθ, dx, N) ↦ tIplaCDetPair μ lam N U s i) :=
  (tIplaStatePairCLM dθ dx N i).continuous.measurable.comp
    (measurable_id.add ((measurable_tIplaCDrift μ lam N U).const_smul lam))

/-- Pair-`i` Gaussian noise vector `G_n^i = (√(2λ/N) w^θ, √(2λ) w^i)` of `tIPLAc`. -/
def tIplaCNoisePair (lam : ℝ) (N : ℕ) (i : Fin N) (w : tState(dθ, dx, N)) : tPair(dθ, dx) :=
  tIplaPair (√(2 * lam / (N : ℝ)) • tIplaStateTheta w) (√(2 * lam) • tIplaStateParticle w i)

/-- Definitional formula for `tIplaCNoisePair`. -/
theorem tIplaCNoisePair_def (lam : ℝ) (N : ℕ) (i : Fin N) (w : tState(dθ, dx, N)) :
    tIplaCNoisePair lam N i w = tIplaPair
      (√(2 * lam / (N : ℝ)) • tIplaStateTheta w) (√(2 * lam) • tIplaStateParticle w i) := rfl

/-- Bundled continuous linear map version of `tIplaCNoisePair`. -/
def tIplaCNoisePairCLM (dθ dx N : ℕ) (lam : ℝ) (i : Fin N) :
    tState(dθ, dx, N) →L[ℝ] tPair(dθ, dx) :=
  (tIplaPairCLM dθ dx).comp (((√(2 * lam / (N : ℝ))) • tIplaStateThetaCLM dθ dx N).prod
    ((√(2 * lam)) • tIplaStateParticleCLM dθ dx N i))

/-- Evaluation of `tIplaCNoisePairCLM`. -/
@[simp, grind =] theorem tIplaCNoisePairCLM_apply (lam : ℝ) (N : ℕ) (i : Fin N)
    (w : tState(dθ, dx, N)) : tIplaCNoisePairCLM dθ dx N lam i w = tIplaCNoisePair lam N i w := rfl

/-- Explicit `(dθ + dx) × (dθ + N * dx)` diffusion matrix representing `tIplaCNoisePair`. -/
def tIplaCNoiseMatrix (dθ dx N : ℕ) (lam : ℝ) (i : Fin N) :
    Matrix (Fin (dθ + dx)) (Fin (dθ + N * dx)) ℝ :=
  fun a b ↦ match finSumFinEquiv.symm a, (tIplaStateFinEquiv dθ dx N).symm b with
    | Sum.inl k, Sum.inl k' => if k = k' then √(2 * lam / (N : ℝ)) else 0
    | Sum.inr j, Sum.inr (i', j') => if i = i' ∧ j = j' then √(2 * lam) else 0
    | _, _ => 0

/-- Matrix representation of `tIplaCNoisePair` in canonical Euclidean coordinates. -/
theorem tIplaPairEquivFin_tIplaCNoisePair (lam : ℝ) (N : ℕ) (i : Fin N) (w : tState(dθ, dx, N)) :
    tIplaPairEquivFin dθ dx (tIplaCNoisePair lam N i w) =
      Matrix.toEuclideanLin (tIplaCNoiseMatrix dθ dx N lam i) (tIplaStateEquivFin dθ dx N w) := by
  ext a
  change tIplaCNoisePair lam N i w (finSumFinEquiv.symm a) = ∑ b : Fin (dθ + N * dx),
    tIplaCNoiseMatrix dθ dx N lam i a b * w ((tIplaStateFinEquiv dθ dx N).symm b)
  rw [← (tIplaStateFinEquiv dθ dx N).sum_comp]
  simp_rw [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases hpa : finSumFinEquiv.symm a with k | j
  · simp [tIplaCNoiseMatrix, tIplaCNoisePair_def, hpa]
  · simp only [tIplaCNoiseMatrix, tIplaCNoisePair_def, hpa, tIplaPair_apply_inr, PiLp.smul_apply,
      smul_eq_mul, tIplaStateParticle_apply]
    rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [hx.symm]) (by simp),
      Finset.sum_eq_single j (fun _ _ hy ↦ by simp [hy.symm]) (by simp)]; simp

/-- Frobenius trace of `tIplaCNoiseMatrix`: `trace (Mᵀ * M) = 2 * lam * (dθ / N + dx)`. -/
theorem trace_tIplaCNoiseMatrix {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin N) :
    Matrix.trace ((tIplaCNoiseMatrix dθ dx N lam i)ᵀ * tIplaCNoiseMatrix dθ dx N lam i) =
      2 * lam * ((dθ : ℝ) / (N : ℝ) + dx) := by
  rw [trace_transpose_mul_self_eq_sum_sq, ← finSumFinEquiv.sum_comp]
  simp_rw [← (tIplaStateFinEquiv dθ dx N).sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [tIplaCNoiseMatrix, Equiv.symm_apply_apply, zero_pow two_ne_zero,
    Finset.sum_const_zero, add_zero, zero_add]
  have hL (k : Fin dθ) :
      ∑ k' : Fin dθ, (if k = k' then √(2 * lam / N) else 0) ^ 2 = 2 * lam / N := by
    rw [Finset.sum_eq_single k (fun _ _ hk ↦ by simp [hk.symm]) (by simp)]
    simp only [↓reduceIte]; exact Real.sq_sqrt (by positivity)
  have hR (j : Fin dx) :
      ∑ i' : Fin N, ∑ j' : Fin dx, (if i = i' ∧ j = j' then √(2 * lam) else 0) ^ 2 = 2 * lam := by
    rw [Finset.sum_eq_single i (fun _ _ hi ↦ by simp [hi.symm]) (by simp),
      Finset.sum_eq_single j (fun _ _ hj ↦ by simp [hj.symm]) (by simp)]
    simp only [and_self, ↓reduceIte]; exact Real.sq_sqrt (by positivity)
  simp_rw [hL, hR]; simp [div_eq_mul_inv]; ring

/-- Uniform Frobenius trace bound `trace (Mᵀ * M) ≤ 2 * lam * (dθ + dx)` for `0 < N`. -/
theorem trace_tIplaCNoiseMatrix_le {lam : ℝ} (hlam : 0 ≤ lam) (hN : 0 < N) (i : Fin N) :
    Matrix.trace ((tIplaCNoiseMatrix dθ dx N lam i)ᵀ * tIplaCNoiseMatrix dθ dx N lam i) ≤
      2 * lam * ((dθ : ℝ) + dx) := by
  rw [trace_tIplaCNoiseMatrix hlam i]
  have : (dθ : ℝ) / (N : ℝ) ≤ dθ := div_le_self (Nat.cast_nonneg dθ) (by exact_mod_cast hN)
  gcongr

/-- Decomposition of `tIplaCIter` at step `n + 1` into deterministic drift and Gaussian noise. -/
theorem tIplaCIter_succ_pair (μ lam : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) (i : Fin N) :
    tIplaStatePair (tIplaCIter μ lam N U w s₀ (n + 1)) i =
      tIplaCDetPair μ lam N U (tIplaCIter μ lam N U w s₀ n) i + tIplaCNoisePair lam N i (w n) := by
  rw [tIplaCIter_succ, tIplaStatePair_add, tIplaStatePair_tIplaState]; rfl

/-- At `lam = 0`, `tIplaCIter` stays fixed at `s₀`. -/
theorem tIplaCIter_lam_zero (μ : ℝ) (N : ℕ) (U : tPair(dθ, dx) → ℝ)
    (w : ℕ → tState(dθ, dx, N)) (s₀ : tState(dθ, dx, N)) (n : ℕ) :
    tIplaCIter μ 0 N U w s₀ n = s₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tIplaCIter_succ, ih]; ext q; rcases q with k | ⟨i, j⟩ <;> simp

/-- Every step-`n` noise pair `G_n^i` has mean zero when `0 < lam`. -/
theorem integral_tIplaCNoisePair_eq_zero {lam : ℝ} (hlam : 0 < lam)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (n : ℕ) (i : Fin N) :
    ∫ ω, tIplaCNoisePair lam N i (tIplaBMIncrement (tIplaScaledBM lam B) n ω) ∂P = 0 := by
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hint := (memLp_tIplaBMIncrement hW n 1 (by simp)).integrable le_rfl
  change ∫ ω, (tIplaCNoisePairCLM dθ dx N lam i)
    (tIplaBMIncrement (tIplaScaledBM lam B) n ω) ∂P = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hint,
    integral_tIplaBMIncrement_eq_zero hW n, map_zero]

/-- Sharp `L^{2q}` bound on `tIplaCNoisePair lam N i (W s - W r)` (`0 < N, lam, q`, `0 ≤ r ≤ s`). -/
theorem integral_norm_rpow_tIplaCNoisePair_sub_le {lam q : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hq : 0 < q) {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCNoisePair lam N i
        (tIplaScaledBM lam B s ω - tIplaScaledBM lam B r ω)‖ ^ (2 * q)) P ∧
      ∫ ω, ‖tIplaCNoisePair lam N i
        (tIplaScaledBM lam B s ω - tIplaScaledBM lam B r ω)‖ ^ (2 * q) ∂P ≤
        (max 1 (2 * q - 1)) ^ q * (2 * lam * ((dθ : ℝ) + dx)) ^ q * (s - r) ^ q := by
  have hW := isStandardBrownianVec_tIplaScaledBM hlam hB; let M := tIplaCNoiseMatrix dθ dx N lam i
  have hnorm (ω : Ω) : ‖tIplaCNoisePair lam N i (tIplaScaledBM lam B s ω -
      tIplaScaledBM lam B r ω)‖ = ‖Matrix.toEuclideanLin M (tIplaVecToFinBM (tIplaScaledBM lam B)
      s ω - tIplaVecToFinBM (tIplaScaledBM lam B) r ω)‖ := by
    rw [← (tIplaPairEquivFin dθ dx).norm_map, tIplaPairEquivFin_tIplaCNoisePair,
      tIplaVecToFinBM_apply, tIplaVecToFinBM_apply, ← map_sub]
  simp_rw [hnorm]
  have h1 := (hW.memLp_toEuclideanLin_sub M hr hrs (by positivity : 0 < 2 * q)).norm_rpow
    (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (by positivity)] at h1; refine ⟨memLp_one_iff_integrable.mp h1, ?_⟩
  have hbd := hW.rpow_integral_norm_toEuclideanLin_sub_le M hr hrs (by positivity : 0 < 2 * q)
  have hint_nn : 0 ≤ ∫ ω, ‖Matrix.toEuclideanLin M (tIplaVecToFinBM (tIplaScaledBM lam B) s ω -
      tIplaVecToFinBM (tIplaScaledBM lam B) r ω)‖ ^ (2 * q) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hbd (by positivity : 0 ≤ 2 * q)
  rw [← Real.rpow_mul hint_nn,
    one_div_mul_cancel (by positivity : 2 * q ≠ 0), Real.rpow_one] at hpow
  have hMtr : 0 ≤ Matrix.trace (Mᵀ * M) := by
    dsimp [M]; rw [trace_tIplaCNoiseMatrix hlam.le i]; positivity
  have htr := trace_tIplaCNoiseMatrix_le (dθ := dθ) (dx := dx) hlam.le hN i
  have hrhs : (√(max 1 (2 * q - 1)) * √(Matrix.trace (Mᵀ * M)) * √(s - r)) ^ (2 * q) =
      (max 1 (2 * q - 1)) ^ q * (Matrix.trace (Mᵀ * M)) ^ q * (s - r) ^ q := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity : 0 ≤ max 1 (2 * q - 1)), ← Real.rpow_mul hMtr,
      ← Real.rpow_mul (sub_nonneg.mpr hrs), show (1 / 2 : ℝ) * (2 * q) = q by ring]
  exact hpow.trans (hrhs ▸ by gcongr)

/-- Specialization to unit increment `G_n^i`. -/
theorem integral_norm_rpow_tIplaCNoisePair_le {lam q : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (hq : 0 < q) {B : ℝ → Ω → tState(dθ, dx, N)}
    (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P) (n : ℕ) (i : Fin N) :
    Integrable (fun ω ↦ ‖tIplaCNoisePair lam N i
        (tIplaBMIncrement (tIplaScaledBM lam B) n ω)‖ ^ (2 * q)) P ∧
      ∫ ω, ‖tIplaCNoisePair lam N i
        (tIplaBMIncrement (tIplaScaledBM lam B) n ω)‖ ^ (2 * q) ∂P ≤
        (max 1 (2 * q - 1)) ^ q * (2 * lam * ((dθ : ℝ) + dx)) ^ q := by
  simpa [tIplaBMIncrement_apply] using integral_norm_rpow_tIplaCNoisePair_sub_le hN hlam hq hB
    (r := (n : ℝ)) (s := (n : ℝ) + 1) (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one) i

/-- Exact `L²` bound on unit increment `G_n^i`. -/
theorem integral_norm_sq_tIplaCNoisePair_le {lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    (n : ℕ) (i : Fin N) :
    ∫ ω, ‖tIplaCNoisePair lam N i (tIplaBMIncrement (tIplaScaledBM lam B) n ω)‖ ^ 2 ∂P ≤
      2 * lam * ((dθ : ℝ) + dx) := by
  have h := (integral_norm_rpow_tIplaCNoisePair_le hN hlam one_pos hB n i).2
  norm_num at h; simpa using h

/-- Almost-everywhere strong measurability of discrete `tIplaCIter` iterates (`0 < lam`). -/
theorem aestronglyMeasurable_tIplaCIter {μ lam : ℝ} (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : AEStronglyMeasurable z₀ P) (hlam : 0 < lam) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦ tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n) P :=
  (measurable_tIplaCIter μ lam N U (measurable_tIplaBMIncrement
      (isStandardBrownianVec_tIplaScaledBM hlam hB)) ((tIplaUnrescale N).continuous.measurable.comp
      hz₀.aemeasurable.measurable_mk) n).aestronglyMeasurable.congr
    (hz₀.aemeasurable.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω])

/-- Independence of step-`n` `tIplaCIter` from the step-`n` Brownian increment. -/
theorem indepFun_tIplaCIter_tIplaBMIncrement {μ lam : ℝ} (U : tPair(dθ, dx) → ℝ)
    {B : ℝ → Ω → tState(dθ, dx, N)} (hB : IsStandardBrownianVec (tIplaVecToFinBM B) P)
    {z₀ : Ω → tState(dθ, dx, N)} (hz₀ : AEStronglyMeasurable z₀ P)
    (hzB : IndepFun z₀ (fun ω (t : ℝ) ↦ B t ω) P) (hlam : 0 < lam) (hN : 0 < N) (n : ℕ) :
    IndepFun (fun ω ↦ tIplaCIter μ lam N U
      (fun k ↦ tIplaBMIncrement (tIplaScaledBM lam B) k ω) (tIplaUnrescale N (z₀ ω)) n)
      (tIplaBMIncrement (tIplaScaledBM lam B) n) P := by
  set z₀' := hz₀.aemeasurable.mk z₀; have hz_ae : z₀ =ᵐ[P] z₀' := hz₀.aemeasurable.ae_eq_mk
  refine ((indepFun_tIplaCRescaleIter_tIplaBMIncrement μ lam N U
    (isStandardBrownianVec_tIplaScaledBM hlam hB) hz₀.aemeasurable.measurable_mk
    (indepFun_tIplaScaledBM lam (hzB.congr hz_ae .rfl)) n).comp
    (tIplaUnrescale N).continuous.measurable measurable_id).congr (hz_ae.symm.mono fun ω hω ↦ ?_)
    .rfl
  change tIplaUnrescale N (tIplaCRescaleIter μ lam N U _ (z₀' ω) n) = _
  rw [show z₀' ω = z₀ ω from hω]; exact tIplaUnrescale_tIplaRescale hN _

end NoiseAndMeasurability

/-! ### Part 2: Exact one-step deterministic drift bounds (`A3-i` and `A3-ii`) -/

section DeterministicDriftBounds

variable {dθ dx d N : ℕ}

private lemma sq_mean_le_mean_sq (N : ℕ) (hN : 0 < N) (f : Fin N → ℝ) :
    ((N : ℝ)⁻¹ * ∑ j : Fin N, f j) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (f j) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set m : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, f j
  have h0 : 0 ≤ ∑ j : Fin N, (f j - m) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ j : Fin N, (f j - m) ^ 2 = (∑ j : Fin N, (f j) ^ 2) - (N : ℝ) * m ^ 2 := by
    simp_rw [sub_sq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have hm : ∑ j : Fin N, f j = (N : ℝ) * m := by dsimp [m]; field_simp [hN0]
    rw [hm]; ring
  rw [hexp] at h0
  have h1 : m ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (f j) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (sub_nonneg.mp h0) (inv_nonneg.mpr (Nat.cast_nonneg N))
    rwa [inv_mul_cancel_left₀ hN0] at this
  exact h1

private lemma coord_drift_scalar_step {lam μ v g B : ℝ} (hlam : 0 < lam)
    (hd : (μ / 2) * v ^ 2 - B ≤ g * v) (hg : g ^ 2 ≤ 2 * μ ^ 2 * v ^ 2 + 2 * lam⁻¹) :
    v ^ 2 - 2 * lam * (g * v) + lam ^ 2 * g ^ 2 ≤
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) * v ^ 2 + 2 * lam * (B + 1) := by
  have h1 : -2 * lam * (g * v) ≤ -lam * μ * v ^ 2 + 2 * lam * B := by nlinarith
  have h2 : lam ^ 2 * g ^ 2 ≤ 2 * lam ^ 2 * μ ^ 2 * v ^ 2 + 2 * lam :=
    (mul_le_mul_of_nonneg_left hg (sq_nonneg lam)).trans_eq (by field_simp [hlam.ne'])
  linarith

private lemma coord_drift_theta_avg_sq (μ lam : ℝ) {N : ℕ} (hN : 0 < N) (U : tPair(dθ, dx) → ℝ)
    (s : tState(dθ, dx, N)) (k : Fin dθ) :
    (tIplaPairTheta (tIplaCDetPair μ lam N U s ⟨0, hN⟩) k) ^ 2 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
      ((tIplaStateTheta s k) ^ 2 - 2 * lam * (tameCoordGrad μ lam U (tIplaStatePair s j)
        (Sum.inl k) * tIplaStateTheta s k) + lam ^ 2 * (tameCoordGrad μ lam U
        (tIplaStatePair s j) (Sum.inl k)) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_k : (∑ j : Fin N, tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair s j))) k =
      ∑ j : Fin N, tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k) := by simp
  rw [tIplaPairTheta_tIplaCDetPair, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hsum_k, sub_sq]
  have htail := mul_le_mul_of_nonneg_left (sq_mean_le_mean_sq N hN fun j ↦
    tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k)) (sq_nonneg lam)
  rw [← mul_pow, show lam * ((N : ℝ)⁻¹ * ∑ j, _) = lam / (N : ℝ) * ∑ j, _ by ring] at htail
  have hcr : (N : ℝ)⁻¹ * (2 * lam * ∑ j : Fin N, tameCoordGrad μ lam U (tIplaStatePair s j)
      (Sum.inl k) * tIplaStateTheta s k) = 2 * (tIplaStateTheta s k) * (lam / (N : ℝ) * ∑ j : Fin N,
      tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k)) := by rw [← Finset.sum_mul]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_add, mul_sub]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hcr,
    show (N : ℝ)⁻¹ * ((N : ℝ) * (tIplaStateTheta s k) ^ 2) = (tIplaStateTheta s k) ^ 2 by
      field_simp [hN0]]; linarith

private lemma norm_sq_tIplaCDetPair_le_core (μ lam : ℝ) (hN : 0 < N) (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N)
    (Bθ : Fin N → Fin dθ → ℝ) (Bx : Fin dx → ℝ)
    (hBθ : ∀ j k, (μ / 2) * (tIplaStateTheta s k) ^ 2 - Bθ j k ≤
      tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k) * tIplaStateTheta s k)
    (hBx : ∀ r, (μ / 2) * (tIplaStateParticle s i r) ^ 2 - Bx r ≤
      tameCoordGrad μ lam U (tIplaStatePair s i) (Sum.inr r) * tIplaStateParticle s i r) :
    ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) * ‖tIplaStatePair s i‖ ^ 2 + 2 * lam *
        ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin dθ, Bθ j k + ∑ r : Fin dx, Bx r + (dθ : ℝ) + dx) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hθ_k (k : Fin dθ) : (tIplaPairTheta (tIplaCDetPair μ lam N U s i) k) ^ 2 ≤
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) * (tIplaStateTheta s k) ^ 2 +
        2 * lam * ((N : ℝ)⁻¹ * ∑ j : Fin N, Bθ j k + 1) := by
    rw [show tIplaPairTheta (tIplaCDetPair μ lam N U s i) =
      tIplaPairTheta (tIplaCDetPair μ lam N U s ⟨0, hN⟩) by simp]
    have hj (j : Fin N) := coord_drift_scalar_step hlam (hBθ j k) (by
      simpa [tIplaStatePair_def] using
        sq_tameCoordGrad_apply_le μ hlam U (tIplaStatePair s j) (Sum.inl k))
    refine (coord_drift_theta_avg_sq μ lam hN U s k).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ hj j) (by positivity)).trans_eq ?_)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hN0]
  have hx_r (r : Fin dx) : (tIplaPairX (tIplaCDetPair μ lam N U s i) r) ^ 2 ≤
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) * (tIplaStateParticle s i r) ^ 2 +
        2 * lam * (Bx r + 1) := by
    have hstep := coord_drift_scalar_step hlam (hBx r) (by
      simpa [tIplaStatePair_def] using
        sq_tameCoordGrad_apply_le μ hlam U (tIplaStatePair s i) (Sum.inr r))
    rw [tIplaPairX_tIplaCDetPair, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_sq]
    simp only [tIplaPairX_apply] at hstep ⊢; linarith
  have hθ_sum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hθ_k k
  have hx_sum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hx_r r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hθ_sum hx_sum; rw [Finset.sum_comm] at hθ_sum
  rw [norm_sq_eq_tIplaPairTheta_add_tIplaPairX, norm_sq_eq_tIplaPairTheta_add_tIplaPairX
    (tIplaStatePair s i), tIplaPairTheta_tIplaStatePair, tIplaPairX_tIplaStatePair,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]; linarith

/-- One-step deterministic drift bound under `HasCoordDissipativity μ U` (`0 < N`,
`0 ≤ lam < 1 / (4 * μ)`). -/
theorem norm_sq_tIplaCDetPair_le_of_hasCoordDissipativity {μ lam : ℝ} (hN : 0 < N)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam < 1 / (4 * μ)) {U : tPair(dθ, dx) → ℝ}
    (hU : HasCoordDissipativity μ U) (s : tState(dθ, dx, N)) (i : Fin N) :
    ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤ (1 - lam * μ / 2) * ‖tIplaStatePair s i‖ ^ 2 +
      2 * lam * (tIplaDissipConst μ U + (dθ : ℝ) + dx) := by
  have hμ : 0 < μ := hU.1; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rcases eq_or_lt_of_le hlam0 with rfl | hlam; · simp [tIplaCDetPair_def]
  have hcore := norm_sq_tIplaCDetPair_le_core μ lam hN hlam U s i
    (fun _ k ↦ (1 / (2 * μ)) * (gradient U 0 (Sum.inl k)) ^ 2)
    (fun r ↦ (1 / (2 * μ)) * (gradient U 0 (Sum.inr r)) ^ 2)
    (fun j k ↦ by
      simpa [tIplaStatePair_def] using
        coord_mul_tameCoordGrad_ge lam hU (tIplaStatePair s j) (Sum.inl k))
    (fun r ↦ by
      simpa [tIplaStatePair_def] using
        coord_mul_tameCoordGrad_ge lam hU (tIplaStatePair s i) (Sum.inr r))
  have hb : (N : ℝ)⁻¹ * ∑ _j : Fin N, ∑ k : Fin dθ, (1 / (2 * μ)) * (gradient U 0 (Sum.inl k)) ^ 2 +
      ∑ r : Fin dx, (1 / (2 * μ)) * (gradient U 0 (Sum.inr r)) ^ 2 = tIplaDissipConst μ U := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      tIplaDissipConst_def, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; field_simp [hN0]
  have hrate : 1 - lam * μ + 2 * lam ^ 2 * μ ^ 2 ≤ 1 - lam * μ / 2 := by
    have : lam * μ < 1 / 4 := by linarith [(lt_div_iff₀ (by positivity : 0 < 4 * μ)).mp hlam_ub]
    nlinarith [mul_pos hlam hμ]
  rw [hb] at hcore; exact hcore.trans (by gcongr)

/-- One-step deterministic drift bound under `HasCoupledCoordDissipativity μ ρ U` (`0 < N`,
`0 ≤ lam`). -/
theorem norm_sq_tIplaCDetPair_le_of_hasCoupledCoordDissipativity {μ ρ lam : ℝ} (hN : 0 < N)
    (hlam0 : 0 ≤ lam) {U : tPair(d, d) → ℝ} (hU : HasCoupledCoordDissipativity μ ρ U)
    (s : tState(d, d, N)) (i : Fin N) :
    ‖tIplaCDetPair μ lam N U s i‖ ^ 2 ≤
      (1 - lam * μ + 2 * lam ^ 2 * μ ^ 2) * ‖tIplaStatePair s i‖ ^ 2 +
        ((2 * lam * ρ) / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 +
        2 * lam * (tIplaDissipConst μ U + (d : ℝ) + d) := by
  have hμ : 0 < μ := hU.1; have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rcases eq_or_lt_of_le hlam0 with rfl | hlam; · simp [tIplaCDetPair_def]
  have hcore := norm_sq_tIplaCDetPair_le_core μ lam hN hlam U s i
    (fun j k ↦ ρ * (tIplaStateParticle s j k) ^ 2 + (1 / (2 * μ)) * (gradient U 0 (Sum.inl k)) ^ 2)
    (fun r ↦ ρ * (tIplaStateTheta s r) ^ 2 + (1 / (2 * μ)) * (gradient U 0 (Sum.inr r)) ^ 2)
    (fun j k ↦ by
      have hc := (coupled_coord_mul_tameCoordGrad_ge lam hU
        (tIplaStateTheta s) (tIplaStateParticle s j) k).1
      rw [← tIplaStatePair_def] at hc; simp only [tIplaPairTheta_apply] at hc; linarith)
    (fun r ↦ by
      have hc := (coupled_coord_mul_tameCoordGrad_ge lam hU
        (tIplaStateTheta s) (tIplaStateParticle s i) r).2
      rw [← tIplaStatePair_def] at hc; simp only [tIplaPairX_apply] at hc; linarith)
  have hb : (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin d, (ρ * (tIplaStateParticle s j k) ^ 2 +
        (1 / (2 * μ)) * (gradient U 0 (Sum.inl k)) ^ 2) +
      ∑ r : Fin d, (ρ * (tIplaStateTheta s r) ^ 2 + (1 / (2 * μ)) * (gradient U 0 (Sum.inr r)) ^ 2)
      = (ρ / (N : ℝ)) * ∑ j : Fin N, ‖tIplaStatePair s j‖ ^ 2 + tIplaDissipConst μ U := by
    simp only [fun j ↦ show ‖tIplaStatePair s j‖ ^ 2 = ‖tIplaStateTheta s‖ ^ 2 +
        ‖tIplaStateParticle s j‖ ^ 2 by rw [tIplaStatePair_def, norm_sq_tIplaPair],
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, tIplaDissipConst_def]
    simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Fintype.sum_sum_type]; field_simp [hN0]; ring
  rw [hb] at hcore; exact hcore.trans_eq (by ring)

/-- One-step scaled-drift norm-squared bound for `tIPLAc`. -/
theorem norm_sq_tIplaCDrift_smul_pair_le (μ : ℝ) {lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    (U : tPair(dθ, dx) → ℝ) (s : tState(dθ, dx, N)) (i : Fin N) :
    ‖lam • tIplaStatePair (tIplaCDrift μ lam N U s) i‖ ^ 2 ≤
      2 * lam ^ 2 * μ ^ 2 * ‖tIplaStatePair s i‖ ^ 2 + 2 * lam * ((dθ : ℝ) + dx) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow, norm_sq_eq_tIplaPairTheta_add_tIplaPairX,
    tIplaPairTheta_tIplaStatePair, tIplaPairX_tIplaStatePair, tIplaStateTheta_tIplaCDrift,
    tIplaStateParticle_tIplaCDrift, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_pow, norm_neg, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hθ_k (k : Fin dθ) : (N : ℝ)⁻¹ ^ 2 * ((∑ j : Fin N, tIplaPairTheta (tameCoordGrad μ lam U
      (tIplaStatePair s j))) k) ^ 2 ≤ 2 * μ ^ 2 * (tIplaStateTheta s k) ^ 2 + 2 * lam⁻¹ := by
    rw [show (∑ j : Fin N, tIplaPairTheta (tameCoordGrad μ lam U (tIplaStatePair s j))) k =
      ∑ j : Fin N, tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k) by simp]
    have h2 : ∑ j : Fin N, (tameCoordGrad μ lam U (tIplaStatePair s j) (Sum.inl k)) ^ 2 ≤
        ∑ _j : Fin N, (2 * μ ^ 2 * (tIplaStateTheta s k) ^ 2 + 2 * lam⁻¹) :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa [tIplaStatePair_def] using
          sq_tameCoordGrad_apply_le μ hlam U (tIplaStatePair s j) (Sum.inl k)
    rw [← mul_pow]
    refine (sq_mean_le_mean_sq N hN _).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hN0]
  have hx_r (r : Fin dx) : (tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair s i)) r) ^ 2 ≤
      2 * μ ^ 2 * (tIplaStateParticle s i r) ^ 2 + 2 * lam⁻¹ := by
    simpa [tIplaStatePair_def] using
      sq_tameCoordGrad_apply_le μ hlam U (tIplaStatePair s i) (Sum.inr r)
  have hθ_sum : (N : ℝ)⁻¹ ^ 2 * ∑ k : Fin dθ, ((∑ j : Fin N, tIplaPairTheta (tameCoordGrad μ lam U
      (tIplaStatePair s j))) k) ^ 2 ≤
      2 * μ ^ 2 * ‖tIplaStateTheta s‖ ^ 2 + 2 * (dθ : ℝ) * lam⁻¹ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ hθ_k k).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq]; ring
  have hx_sum : ∑ r : Fin dx, (tIplaPairX (tameCoordGrad μ lam U (tIplaStatePair s i)) r) ^ 2 ≤
      2 * μ ^ 2 * ‖tIplaStateParticle s i‖ ^ 2 + 2 * (dx : ℝ) * lam⁻¹ := by
    refine (Finset.sum_le_sum fun r _ ↦ hx_r r).trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← EuclideanSpace.real_norm_sq_eq]; ring
  have hnp : ‖tIplaStatePair s i‖ ^ 2 = ‖tIplaStateTheta s‖ ^ 2 + ‖tIplaStateParticle s i‖ ^ 2 := by
    rw [tIplaStatePair_def, norm_sq_tIplaPair]
  refine (mul_le_mul_of_nonneg_left (add_le_add hθ_sum hx_sum) (sq_nonneg lam)).trans_eq ?_
  rw [hnp]; field_simp [hlam.ne']; ring

end DeterministicDriftBounds

end Papers.arxiv_2403_19587

end
end
