module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Tingnan Gong, Yao Xie,
   "Point processes with event time uncertainty", arXiv:2411.02694 (v1),
   https://arxiv.org/abs/2411.02694v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02694.TimeOnlyVI
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Time-Invariant and Low-Rank Influence Kernels Under Event Time Uncertainty

Formalization of time-invariant (stationary) and low-rank influence kernel structures, stationary
variational inequality (VI) estimation, strong monotonicity, $O(1)$ second-moment bounds, sublinear
$O(1/k)$ convergence, improved $O(h^{-1})$ continuity-limit sample-complexity scaling, and
infinite-horizon i.i.d. trajectory witness (Section 4.4 and Appendix B.3 of Cheng, Gong, and Xie,
`arXiv:2411.02694v1`):

1. **Stationary kernel embedding and rank-1 lag matrix**: embedding `stationaryEmbed` of a lag
   vector `ψ : EuclideanSpace ℝ (Fin N')` into `EuclideanSpace ℝ (Fin N × Fin N')`, full rank-1
   rearranged matrix `fullStationaryPsi = 1 ψᵀ` (`rank_fullStationaryPsi_le_one`,
   `rank_fullStationaryPsi_eq_one_iff`), causal parallelogram agreement, and low-rank preservation
   on middle-chunk row submatrices (`rank_middleChunk_psiMatrix_stationaryEmbed_le_one`).
2. **Stationary lag features, intensities, and VI fields**: lag feature vector `stationaryXi`,
   inner-product duality `inner_stationaryXi_eq_inner_timeOnlyEta`, stationary conditional
   intensity `stationaryParamIntensity`, empirical and population VI fields `stationaryVIField`,
   `stationaryAvgVIField`, `stationaryPopVIField`, stationary domain assumption
   `StationaryPhysicalAssumption`, and exact root identity `stationaryPopVIField_psiStar_eq_zero`.
3. **Stationary covariance positivity and strong monotonicity**: covariance positivity constant
   `stationaryRho`, quadratic lower bound `stationaryRho_mul_norm_sq_le_integral`, strong
   monotonicity modulus `stationaryKappa`, and strong monotonicity
   `isStronglyMonotoneOperatorOn_stationaryPopVIField` on `Θ_ψ`.
4. **$O(1)$ second-moment bounds and $O(1/k)$ VI convergence**: horizon-dependent $O(1)$ bound
   constant `stationaryBoundC`, positive-part norm bound `norm_stationaryG1_le`, per-sample
   second-moment bound `integral_norm_sq_stationaryVIField_le`, population norm bound
   `norm_stationaryPopVIField_le_two_mul`, and $O(1/k)$ recovery `stationaryVIConvergence`.
5. **Improved $O(h^{-1})$ continuity-limit scaling and i.i.d. witness**: $O(h)$ monotonicity
   scaling `tendsto_stationaryKappa_div_h`, improved $O(h^{-1})$ error-ratio scaling
   `tendsto_stationaryScalingRatio`, and infinite-horizon i.i.d. trajectory witness
   `exists_stationaryVIConvergence_witness`.

## Main declarations

- **Stationary & low-rank lag matrices**: `stationaryEmbed`, `fullStationaryPsi`,
  `rank_fullStationaryPsi_le_one`, `rank_fullStationaryPsi_eq_one_iff`,
  `psiMatrixOfParam_stationaryEmbed_causal`, `psiMatrixOfParam_stationaryEmbed_middleChunk`,
  `rank_middleChunk_psiMatrix_stationaryEmbed_le_one`.
- **Stationary features & VI fields**: `stationaryXi`, `inner_stationaryXi_eq_inner_timeOnlyEta`,
  `norm_sq_stationaryXi`, `stationaryParamIntensity`, `stationaryVIField`, `stationaryAvgVIField`,
  `stationaryPopVIField`, `StationaryPhysicalAssumption`,
  `StationaryPhysicalAssumption.paramIntensity_mem_Icc`, `stationaryPopVIField_psiStar_eq_zero`.
- **Covariance positivity & strong monotonicity**: `stationaryRho`,
  `stationaryRho_mul_norm_sq_le_integral`, `stationaryKappa`, `stationaryKappa_pos`,
  `isStronglyMonotoneOperatorOn_stationaryPopVIField`.
- **Moment bounds & VI convergence**: `stationaryBoundC`, `stationaryG1`, `norm_stationaryG1_le`,
  `integral_norm_sq_stationaryVIField_le`, `norm_stationaryPopVIField_le_two_mul`,
  `stationaryVIIterates`, `stationaryVIConvergence`.
- **Continuity-limit scaling & witness**: `stationaryKappaCont`, `tendsto_stationaryKappa_div_h`,
  `tendsto_stationaryScalingRatio`, `exists_stationaryVIConvergence_witness`.

## Source correspondence

Anchored to `arxiv_2026.tex`:
- Section 4.4: `stationaryEmbed`, `fullStationaryPsi`,
  `rank_fullStationaryPsi_le_one`, `rank_fullStationaryPsi_eq_one_iff`,
  `psiMatrixOfParam_stationaryEmbed_middleChunk`,
  `rank_middleChunk_psiMatrix_stationaryEmbed_le_one`.
- Section 4.4, `\label{eq:def-Gz-VI-stationary}`:
  `stationaryXi`, `inner_stationaryXi_eq_inner_timeOnlyEta`, `stationaryParamIntensity`,
  `stationaryVIField`, `stationaryAvgVIField`, `stationaryPopVIField`,
  `StationaryPhysicalAssumption`, `stationaryPopVIField_psiStar_eq_zero`.
- Section 4.4 & Appendix B.3,
  `\label{eq:claim-xi-xi-positivity-stationray}`: `stationaryRho`,
  `stationaryRho_mul_norm_sq_le_integral`, `stationaryKappa`,
  `isStronglyMonotoneOperatorOn_stationaryPopVIField`.
- Section 4.4 (stationary recovery & continuity-limit comparison): `stationaryBoundC`,
  `norm_stationaryG1_le`, `integral_norm_sq_stationaryVIField_le`, `stationaryVIConvergence`,
  `tendsto_stationaryKappa_div_h`, `tendsto_stationaryScalingRatio`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_02694

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### 1. Stationary Kernel Embedding and Rank-1 / Low-Rank Lag Matrices -/

section StationaryAndLowRankMatrices

/-- Embeds a time-invariant lag vector `ψ : EuclideanSpace ℝ (Fin N')` into the full `N * N'`
time-varying kernel space `EuclideanSpace ℝ (Fin N × Fin N')` via `(t, l) ↦ ψ l`. -/
noncomputable def stationaryEmbed {N N' : ℕ}
    (ψ : EuclideanSpace ℝ (Fin N')) : EuclideanSpace ℝ (Fin N × Fin N') :=
  WithLp.toLp 2 fun p ↦ ψ p.2

/-- Definitional unfolding of `stationaryEmbed`. -/
lemma stationaryEmbed_def {N N' : ℕ} (ψ : EuclideanSpace ℝ (Fin N')) :
    stationaryEmbed (N := N) ψ = WithLp.toLp 2 fun p ↦ ψ p.2 := by
  unfold stationaryEmbed; rfl

@[simp]
lemma stationaryEmbed_apply {N N' : ℕ} (ψ : EuclideanSpace ℝ (Fin N')) (p : Fin N × Fin N') :
    stationaryEmbed ψ p = ψ p.2 := by
  unfold stationaryEmbed; rfl

/-- Full `(N + N') × N'` rank-1 lag-rearranged matrix `Ψ = 1 ψᵀ` associated with a time-invariant
kernel vector `ψ : Fin N' → ℝ` after filling entries outside the causal parallelogram. -/
def fullStationaryPsi (N : ℕ) {N' : ℕ} (ψ : Fin N' → ℝ) : Matrix (Fin (N + N')) (Fin N') ℝ :=
  Matrix.vecMulVec (fun _ ↦ 1) ψ

/-- Definitional unfolding of `fullStationaryPsi`. -/
lemma fullStationaryPsi_def (N : ℕ) {N' : ℕ} (ψ : Fin N' → ℝ) :
    fullStationaryPsi N ψ = Matrix.vecMulVec (fun _ ↦ 1) ψ := by
  unfold fullStationaryPsi; rfl

@[simp]
lemma fullStationaryPsi_apply (N : ℕ) {N' : ℕ} (ψ : Fin N' → ℝ)
    (r : Fin (N + N')) (l : Fin N') :
    fullStationaryPsi N ψ r l = ψ l := by
  unfold fullStationaryPsi
  simp [Matrix.vecMulVec_apply]

/-- Every full stationary lag matrix `fullStationaryPsi N ψ` has rank at most `1`. -/
theorem rank_fullStationaryPsi_le_one (N : ℕ) {N' : ℕ} (ψ : Fin N' → ℝ) :
    (fullStationaryPsi N ψ).rank ≤ 1 := by
  rw [fullStationaryPsi_def]
  exact Matrix.rank_vecMulVec_le (fun _ : Fin (N + N') ↦ (1 : ℝ)) ψ

/-- When `0 < N + N'`, `fullStationaryPsi N ψ` has rank `1` if and only if `ψ ≠ 0`. -/
theorem rank_fullStationaryPsi_eq_one_iff {N N' : ℕ} (hNN' : 0 < N + N') (ψ : Fin N' → ℝ) :
    (fullStationaryPsi N ψ).rank = 1 ↔ ψ ≠ 0 := by
  constructor
  · intro hrank h0
    subst h0
    have hz : fullStationaryPsi N (0 : Fin N' → ℝ) = 0 := by ext r l; simp
    rw [hz, Matrix.rank_zero] at hrank
    exact zero_ne_one hrank
  · intro hne
    have hex : ∃ l₀ : Fin N', ψ l₀ ≠ 0 := Function.ne_iff.mp hne
    obtain ⟨l₀, hl₀⟩ := hex
    let r₀ : Fin (N + N') := ⟨0, hNN'⟩
    let sub1 : Matrix (Fin 1) (Fin 1) ℝ :=
      (fullStationaryPsi N ψ).submatrix (fun _ ↦ r₀) (fun _ ↦ l₀)
    have hdet : sub1.det ≠ 0 := by
      rw [Matrix.det_fin_one]
      simpa [sub1] using hl₀
    have hsub_rank : sub1.rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    have hge : 1 ≤ (fullStationaryPsi N ψ).rank := by
      rw [← hsub_rank]
      exact Matrix.rank_submatrix_le (fullStationaryPsi N ψ) (fun _ ↦ r₀) (fun _ ↦ l₀)
    exact le_antisymm (rank_fullStationaryPsi_le_one N ψ) hge

/-- On all `N * N'` causal entries `(t, l)`, `psiMatrixOfParam (stationaryEmbed ψ)` agrees with the
full rank-1 matrix `fullStationaryPsi N (fun l' ↦ ψ l')`. -/
theorem psiMatrixOfParam_stationaryEmbed_causal {N N' : ℕ} (ψ : EuclideanSpace ℝ (Fin N'))
    (t : Fin N) (l : Fin N') :
    psiMatrixOfParam (stationaryEmbed (N := N) ψ) ⟨(N' + t.1) - (l.1 + 1), by omega⟩ l =
      fullStationaryPsi N (fun l' ↦ ψ l') ⟨(N' + t.1) - (l.1 + 1), by omega⟩ l := by
  rw [psiMatrixOfParam_causal_entry, stationaryEmbed_apply, fullStationaryPsi_apply]

/-- On every middle-chunk row `r` (`N' ≤ r.1 + 1` and `r.1 < N`), all `N'` columns of
`psiMatrixOfParam (stationaryEmbed ψ)` coincide with `fullStationaryPsi N (fun l' ↦ ψ l')`. -/
theorem psiMatrixOfParam_stationaryEmbed_middleChunk {N N' : ℕ} (ψ : EuclideanSpace ℝ (Fin N'))
    (r : Fin (N + N')) (hr_lo : N' ≤ r.1 + 1) (hr_hi : r.1 < N) (l : Fin N') :
    psiMatrixOfParam (stationaryEmbed (N := N) ψ) r l =
      fullStationaryPsi N (fun l' ↦ ψ l') r l := by
  rw [psiMatrixOfParam_middleChunk _ r hr_lo hr_hi l]
  simp

private theorem rank_lagRowSubmatrix_le {N N' m : ℕ} (Ψ : Matrix (Fin (N + N')) (Fin N') ℝ)
    (rows : Fin m → Fin (N + N')) :
    (Ψ.submatrix rows id).rank ≤ Ψ.rank :=
  Matrix.rank_submatrix_le Ψ rows id

/-- Retrieving any collection of middle-chunk rows from `psiMatrixOfParam (stationaryEmbed ψ)`
recovers the exact submatrix of `fullStationaryPsi` and hence has rank at most `1`. -/
theorem rank_middleChunk_psiMatrix_stationaryEmbed_le_one {N N' m : ℕ}
    (ψ : EuclideanSpace ℝ (Fin N')) (rows : Fin m → Fin (N + N'))
    (hrows : ∀ i : Fin m, N' ≤ (rows i).1 + 1 ∧ (rows i).1 < N) :
    ((psiMatrixOfParam (stationaryEmbed (N := N) ψ)).submatrix rows id).rank ≤ 1 := by
  have hsub_eq : (psiMatrixOfParam (stationaryEmbed (N := N) ψ)).submatrix rows id =
      (fullStationaryPsi N (fun l' ↦ ψ l')).submatrix rows id := by
    ext i l
    exact psiMatrixOfParam_stationaryEmbed_middleChunk ψ (rows i) (hrows i).1 (hrows i).2 l
  rw [hsub_eq]
  exact (rank_lagRowSubmatrix_le _ rows).trans (rank_fullStationaryPsi_le_one N _)

end StationaryAndLowRankMatrices

/-! ### 2. Stationary History Features, Parametric Intensity, and VI Operator -/

section StationaryFeaturesAndVI

/-- Stationary `N'`-dimensional binary lag feature vector `ξ_t ∈ ℝ^{N'}` at horizon step `t : Fin N`
with entry `y_{t - (l + 1)}` at lag `l : Fin N'`. -/
noncomputable def stationaryXi {N N' : ℕ} (t : Fin N)
    (y : Fin (N' + N) → Bool) : EuclideanSpace ℝ (Fin N') :=
  WithLp.toLp 2 fun l ↦ boolToReal (y (lagSourceIdx t l))

/-- Definitional unfolding of `stationaryXi`. -/
lemma stationaryXi_def {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool) :
    stationaryXi t y = WithLp.toLp 2 fun l ↦ boolToReal (y (lagSourceIdx t l)) := by
  unfold stationaryXi; rfl

@[simp]
lemma stationaryXi_apply {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool) (l : Fin N') :
    stationaryXi t y l = boolToReal (y (lagSourceIdx t l)) := by
  unfold stationaryXi; rfl

/-- Inner product `⟪stationaryXi t y, ψ⟫ = ∑_{l < N'} y_{t - (l + 1)} * ψ l`. -/
theorem inner_stationaryXi_eq {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) :
    inner ℝ (stationaryXi t y) ψ = ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * ψ l := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]

/-- Duality `⟪stationaryXi t y, ψ⟫ = ⟪timeOnlyEta t y, stationaryEmbed ψ⟫`. -/
theorem inner_stationaryXi_eq_inner_timeOnlyEta {N N' : ℕ} (t : Fin N)
    (y : Fin (N' + N) → Bool) (ψ : EuclideanSpace ℝ (Fin N')) :
    inner ℝ (stationaryXi t y) ψ = inner ℝ (timeOnlyEta t y) (stationaryEmbed ψ) := by
  rw [inner_stationaryXi_eq, inner_timeOnlyEta_eq]
  simp

/-- Squared norm `‖stationaryXi t y‖ ^ 2 = ∑_{l < N'} y_{t - (l + 1)}`. -/
theorem norm_sq_stationaryXi {N N' : ℕ} (t : Fin N) (y : Fin (N' + N) → Bool) :
    ‖stationaryXi t y‖ ^ 2 = ∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) := by
  rw [← real_inner_self_eq_norm_sq, inner_stationaryXi_eq]
  exact Finset.sum_congr rfl fun l _ ↦ by simp

/-- `stationaryXi t y` depends only on coordinates strictly prior to `horizonIdx t`. -/
lemma stationaryXi_causal {N N' : ℕ} (t : Fin N) {y y' : Fin (N' + N) → Bool}
    (hy : ∀ i < horizonIdx t, y i = y' i) :
    stationaryXi t y = stationaryXi t y' := by
  ext l; simp [hy (lagSourceIdx t l) (lagSourceIdx_lt_horizonIdx t l)]

/-- Stationary parametric conditional intensity `Λ_t(ψ) = μ + ⟪ξ_t, ψ⟫`. -/
noncomputable def stationaryParamIntensity {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) (t : Fin N) : ℝ :=
  μ + inner ℝ (stationaryXi t y) ψ

/-- Definitional unfolding of `stationaryParamIntensity`. -/
lemma stationaryParamIntensity_def {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) (t : Fin N) :
    stationaryParamIntensity μ y ψ t = μ + inner ℝ (stationaryXi t y) ψ := by
  unfold stationaryParamIntensity; rfl

/-- Compatibility between `stationaryParamIntensity` and `timeOnlyParamIntensity` under
`stationaryEmbed`. -/
theorem stationaryParamIntensity_eq_timeOnly {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) (t : Fin N) :
    stationaryParamIntensity μ y ψ t =
      timeOnlyParamIntensity μ y (stationaryEmbed ψ) t := by
  rw [stationaryParamIntensity_def, timeOnlyParamIntensity_def,
    inner_stationaryXi_eq_inner_timeOnlyEta]

/-- Linearity of `stationaryParamIntensity` in differences of `ψ`. -/
lemma stationaryParamIntensity_sub {N N' : ℕ} (μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ ψ' : EuclideanSpace ℝ (Fin N')) (t : Fin N) :
    stationaryParamIntensity μ y ψ t - stationaryParamIntensity μ y ψ' t =
      inner ℝ (stationaryXi t y) (ψ - ψ') := by
  simp only [stationaryParamIntensity_def, inner_sub_right]; ring

/-- Single-trajectory stationary VI vector field
`Ĝ_s(ψ) = ∑_{t < N} (φ(h Λ_t(ψ)) - y_t) • ξ_t`. -/
noncomputable def stationaryVIField {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) : EuclideanSpace ℝ (Fin N') :=
  ∑ t : Fin N,
    (glmLink (h * stationaryParamIntensity μ y ψ t) - boolToReal (y (horizonIdx t))) •
      stationaryXi t y

/-- Definitional unfolding of `stationaryVIField`. -/
lemma stationaryVIField_def {N N' : ℕ} (h μ : ℝ) (y : Fin (N' + N) → Bool)
    (ψ : EuclideanSpace ℝ (Fin N')) :
    stationaryVIField h μ y ψ = ∑ t : Fin N,
      (glmLink (h * stationaryParamIntensity μ y ψ t) - boolToReal (y (horizonIdx t))) •
        stationaryXi t y := by
  unfold stationaryVIField; rfl

/-- Empirical averaged stationary VI vector field `Ĝ_s(ψ) = (1 / M) • ∑_{m < M} Ĝ_s^{(m)}(ψ)`. -/
noncomputable def stationaryAvgVIField {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (ψ : EuclideanSpace ℝ (Fin N')) :
    EuclideanSpace ℝ (Fin N') :=
  (1 / (M : ℝ)) • ∑ m : Fin M, stationaryVIField h μ (ys m) ψ

/-- Definitional unfolding of `stationaryAvgVIField`. -/
lemma stationaryAvgVIField_def {N N' M : ℕ} (h μ : ℝ)
    (ys : Fin M → Fin (N' + N) → Bool) (ψ : EuclideanSpace ℝ (Fin N')) :
    stationaryAvgVIField h μ ys ψ =
      (1 / (M : ℝ)) • ∑ m : Fin M, stationaryVIField h μ (ys m) ψ := by
  unfold stationaryAvgVIField; rfl

/-- Population stationary VI vector field `G_s(ψ) = 𝔼[Ĝ_s(ψ)]`. -/
noncomputable def stationaryPopVIField {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (ψ : EuclideanSpace ℝ (Fin N')) : EuclideanSpace ℝ (Fin N') :=
  ∫ y, stationaryVIField h μ y ψ ∂H.measure

/-- Definitional unfolding of `stationaryPopVIField`. -/
lemma stationaryPopVIField_def {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (ψ : EuclideanSpace ℝ (Fin N')) :
    stationaryPopVIField H ψ = ∫ y, stationaryVIField h μ y ψ ∂H.measure := by
  unfold stationaryPopVIField; rfl

/-- Physical-intensity assumption for a time-invariant kernel parameter `ψStar ∈ Θ_ψ ⊆ ℝ^{N'}`. -/
structure StationaryPhysicalAssumption (N N' : ℕ) (h μ b B : ℝ)
    (ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ)
    (Θ_ψ : Set (EuclideanSpace ℝ (Fin N')))
    (ψStar : EuclideanSpace ℝ (Fin N')) : Prop
    extends PhysicalTrueIntensity N N' h μ b B ΛStar where
  /-- Nonemptiness of the stationary parameter domain `Θ_ψ`. -/
  domain_nonempty : Θ_ψ.Nonempty
  /-- Compactness of the stationary parameter domain `Θ_ψ`. -/
  domain_compact : IsCompact Θ_ψ
  /-- Convexity of the stationary parameter domain `Θ_ψ`. -/
  domain_convex : Convex ℝ Θ_ψ
  /-- Membership of the true stationary kernel `ψStar ∈ Θ_ψ`. -/
  psiStar_mem : ψStar ∈ Θ_ψ
  /-- Consistency of `ΛStar` on horizon steps `t : Fin N` with `stationaryParamIntensity μ y ψStar`.
  -/
  horizon_eq_psiStar : ∀ (t : Fin N) (y : Fin (N' + N) → Bool),
    ΛStar (horizonIdx t) y = stationaryParamIntensity μ y ψStar t
  /-- Almost-sure physical bounds `b ≤ Λ_t(ψ) ≤ B` for every `ψ ∈ Θ_ψ` and `t : Fin N`. -/
  ae_param_mem_Icc : ∀ ψ ∈ Θ_ψ, ∀ t : Fin N,
    ∀ᵐ y ∂(toPhysicalTrueIntensity.measure),
      b ≤ stationaryParamIntensity μ y ψ t ∧ stationaryParamIntensity μ y ψ t ≤ B

/-- Everywhere pointwise bounds `b ≤ stationaryParamIntensity μ y ψ t ∧ ... ≤ B` on `Θ_ψ`. -/
theorem StationaryPhysicalAssumption.paramIntensity_mem_Icc {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    {ψ : EuclideanSpace ℝ (Fin N')} (hψ : ψ ∈ Θ_ψ)
    (t : Fin N) (y : Fin (N' + N) → Bool) :
    b ≤ stationaryParamIntensity μ y ψ t ∧ stationaryParamIntensity μ y ψ t ≤ B :=
  H.toPhysicalTrueIntensity.of_ae (H.ae_param_mem_Icc ψ hψ t) y

/-- At the true stationary kernel `ψStar`, `stationaryPopVIField` vanishes: `G_s(ψStar) = 0`. -/
theorem stationaryPopVIField_psiStar_eq_zero {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar) :
    stationaryPopVIField H.toPhysicalTrueIntensity ψStar = 0 := by
  rw [stationaryPopVIField_def]
  simp_rw [stationaryVIField_def]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hsub : (fun y ↦
      (glmLink (h * stationaryParamIntensity μ y ψStar t) - boolToReal (y (horizonIdx t))) •
        stationaryXi t y) =
      fun y ↦ glmLink (h * ΛStar (horizonIdx t) y) • stationaryXi t y -
        boolToReal (y (horizonIdx t)) • stationaryXi t y := by
    ext y l; simp [sub_smul, H.horizon_eq_psiStar t y]
  rw [hsub, integral_sub Integrable.of_finite Integrable.of_finite,
    H.toPhysicalTrueIntensity.measure_def,
    integral_boolToReal_smul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg (horizonIdx t)
      (fun y ↦ stationaryXi t y) (fun _ _ hy ↦ stationaryXi_causal t hy), sub_self]

end StationaryFeaturesAndVI

/-! ### 3. Stationary Covariance Positivity and Strong Monotonicity -/

section StationaryStrongMonotonicity

/-- Stationary covariance positivity constant
`ρ_s = b * (h * N) * exp(-h * b) * exp(-h * B * (N' - 1))`. -/
noncomputable def stationaryRho (h b B : ℝ) (N N' : ℕ) : ℝ :=
  b * (h * (N : ℝ)) * Real.exp (-h * b) * Real.exp (-h * B * ((N' : ℝ) - 1))

/-- Definitional unfolding of `stationaryRho`. -/
lemma stationaryRho_def (h b B : ℝ) (N N' : ℕ) :
    stationaryRho h b B N N' =
      b * (h * (N : ℝ)) * Real.exp (-h * b) * Real.exp (-h * B * ((N' : ℝ) - 1)) := by
  unfold stationaryRho; rfl

/-- Stationary feature covariance lower bound
`stationaryRho h b B N N' * ‖v‖ ^ 2 ≤ ∫ y, (∑_{t < N} ⟪stationaryXi t y, v⟫ ^ 2) ∂H.measure`. -/
theorem stationaryRho_mul_norm_sq_le_integral {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (v : EuclideanSpace ℝ (Fin N')) :
    stationaryRho h b B N N' * ‖v‖ ^ 2 ≤
      ∫ y, (∑ t : Fin N, (inner ℝ (stationaryXi t y) v) ^ 2) ∂H.measure := by
  have hnorm : ‖v‖ ^ 2 = ∑ l : Fin N', (v l) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun l _ ↦ by simp
  have hrho_le : stationaryRho h b B N N' ≤ (N : ℝ) * etaPositivityRho h b B N' := by
    rw [stationaryRho_def, etaPositivityRho_def]
    have hlink_ge : h * b * Real.exp (-h * b) ≤ 1 - Real.exp (-h * b) := by
      have hm := mul_exp_neg_le_glmLink (h * b)
      rwa [glmLink_apply, show -(h * b) = -h * b by ring] at hm
    calc b * (h * (N : ℝ)) * Real.exp (-h * b) * Real.exp (-h * B * ((N' : ℝ) - 1))
        = (N : ℝ) * ((h * b * Real.exp (-h * b)) * Real.exp (-h * B * ((N' : ℝ) - 1))) := by ring
      _ ≤ (N : ℝ) * ((1 - Real.exp (-h * b)) * Real.exp (-h * B * ((N' : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hlink_ge (Real.exp_pos _).le) (Nat.cast_nonneg N)
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hsum_ge : (N : ℝ) * (etaPositivityRho h b B N' * ‖v‖ ^ 2) ≤
      ∑ t : Fin N, ∫ y, (inner ℝ (stationaryXi t y) v) ^ 2 ∂H.measure := by
    have hconst : (N : ℝ) * (etaPositivityRho h b B N' * ‖v‖ ^ 2) =
        ∑ _t : Fin N, etaPositivityRho h b B N' * ‖v‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hrew : (fun y ↦ (inner ℝ (stationaryXi t y) v) ^ 2) =
        fun y ↦ (∑ l : Fin N', boolToReal (y (lagSourceIdx t l)) * v l) ^ 2 :=
      funext fun y ↦ by rw [inner_stationaryXi_eq]
    rw [hrew, hnorm]
    exact etaPositivityRho_mul_sum_sq_le_integral_lag H t (fun l ↦ v l)
  calc stationaryRho h b B N N' * ‖v‖ ^ 2
      ≤ ((N : ℝ) * etaPositivityRho h b B N') * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hrho_le (sq_nonneg _)
    _ = (N : ℝ) * (etaPositivityRho h b B N' * ‖v‖ ^ 2) := by ring
    _ ≤ _ := hsum_ge

/-- Stationary strong-monotonicity modulus
`κ_s = exp(-h * b) * b * (h * N) * h * exp(-B * (h * N'))`. -/
noncomputable def stationaryKappa (h b B : ℝ) (N N' : ℕ) : ℝ :=
  Real.exp (-h * b) * b * (h * (N : ℝ)) * h * Real.exp (-B * (h * (N' : ℝ)))

/-- Definitional unfolding of `stationaryKappa`. -/
lemma stationaryKappa_def (h b B : ℝ) (N N' : ℕ) :
    stationaryKappa h b B N N' =
      Real.exp (-h * b) * b * (h * (N : ℝ)) * h * Real.exp (-B * (h * (N' : ℝ))) := by
  unfold stationaryKappa; rfl

/-- Exact algebraic factorization
`stationaryKappa h b B N N' = exp(-h * B) * h * stationaryRho h b B N N'`. -/
lemma stationaryKappa_eq_exp_mul_rho (h b B : ℝ) (N N' : ℕ) :
    stationaryKappa h b B N N' = Real.exp (-h * B) * h * stationaryRho h b B N N' := by
  rw [stationaryKappa_def, stationaryRho_def]
  have hexp : Real.exp (-h * B) * Real.exp (-h * B * ((N' : ℝ) - 1)) =
      Real.exp (-B * (h * (N' : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-h * b) * b * (h * (N : ℝ)) * h * Real.exp (-B * (h * (N' : ℝ)))
      = Real.exp (-h * b) * b * (h * (N : ℝ)) * h *
          (Real.exp (-h * B) * Real.exp (-h * B * ((N' : ℝ) - 1))) := by rw [hexp]
    _ = Real.exp (-h * B) * h *
          (b * (h * (N : ℝ)) * Real.exp (-h * b) * Real.exp (-h * B * ((N' : ℝ) - 1))) := by ring

/-- Strict positivity of `stationaryKappa` whenever `0 < h`, `0 < b`, and `0 < N`. -/
lemma stationaryKappa_pos {h b : ℝ} (hh : 0 < h) (hb : 0 < b) (B : ℝ) {N : ℕ} (hN : 0 < N)
    (N' : ℕ) : 0 < stationaryKappa h b B N N' := by
  rw [stationaryKappa_def]
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-- Inner-product representation of `(G_s ψ - G_s ψ')` against `w`. -/
lemma inner_sub_stationaryPopVIField_eq {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (ψ ψ' w : EuclideanSpace ℝ (Fin N')) :
    inner ℝ (stationaryPopVIField H ψ - stationaryPopVIField H ψ') w =
      ∫ y, (∑ t : Fin N,
        (glmLink (h * stationaryParamIntensity μ y ψ t) -
          glmLink (h * stationaryParamIntensity μ y ψ' t)) *
          inner ℝ (stationaryXi t y) w) ∂H.measure := by
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N')) w
  have hL_apply : ∀ u : EuclideanSpace ℝ (Fin N'), inner ℝ u w = L u :=
    fun u ↦ real_inner_comm w u
  rw [hL_apply, map_sub, stationaryPopVIField_def, stationaryPopVIField_def,
    ← L.integral_comp_comm Integrable.of_finite, ← L.integral_comp_comm Integrable.of_finite,
    ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  rw [← map_sub, ← hL_apply, stationaryVIField_def, stationaryVIField_def, ← Finset.sum_sub_distrib,
    sum_inner]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sub_smul, real_inner_smul_left]; ring

/-- Under `StationaryPhysicalAssumption`, `stationaryPopVIField` is
`stationaryKappa h b B N N'`-strongly monotone on `Θ_ψ`. -/
theorem isStronglyMonotoneOperatorOn_stationaryPopVIField {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar) :
    GameTheory.IsStronglyMonotoneOperatorOn Θ_ψ (stationaryKappa h b B N N')
      (stationaryPopVIField H.toPhysicalTrueIntensity) := by
  intro ψ hψ ψ' hψ'
  rw [inner_sub_stationaryPopVIField_eq]
  have hpt : ∀ y : Fin (N' + N) → Bool,
      Real.exp (-h * B) * h * (∑ t : Fin N, (inner ℝ (stationaryXi t y) (ψ - ψ')) ^ 2) ≤
        ∑ t : Fin N, (glmLink (h * stationaryParamIntensity μ y ψ t) -
          glmLink (h * stationaryParamIntensity μ y ψ' t)) *
          inner ℝ (stationaryXi t y) (ψ - ψ') := by
    intro y
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hψ_le : h * stationaryParamIntensity μ y ψ t ≤ h * B :=
      mul_le_mul_of_nonneg_left (H.paramIntensity_mem_Icc hψ t y).2 H.h_pos.le
    have hψ'_le : h * stationaryParamIntensity μ y ψ' t ≤ h * B :=
      mul_le_mul_of_nonneg_left (H.paramIntensity_mem_Icc hψ' t y).2 H.h_pos.le
    have hmvt := exp_neg_mul_sq_le_glmLink_sub_mul (β := h * B) hψ_le hψ'_le
    have hdiff : h * stationaryParamIntensity μ y ψ t - h * stationaryParamIntensity μ y ψ' t =
        h * inner ℝ (stationaryXi t y) (ψ - ψ') := by
      rw [← mul_sub, stationaryParamIntensity_sub]
    rw [hdiff] at hmvt
    have hmul := mul_le_mul_of_nonneg_right hmvt (inv_nonneg.mpr H.h_pos.le)
    have hid1 : Real.exp (-(h * B)) * (h * inner ℝ (stationaryXi t y) (ψ - ψ')) ^ 2 * h⁻¹ =
        Real.exp (-h * B) * h * (inner ℝ (stationaryXi t y) (ψ - ψ')) ^ 2 := by
      rw [show -(h * B) = -h * B by ring]; field_simp [H.h_pos.ne']
    have hid2 : (glmLink (h * stationaryParamIntensity μ y ψ t) -
          glmLink (h * stationaryParamIntensity μ y ψ' t)) *
        (h * inner ℝ (stationaryXi t y) (ψ - ψ')) * h⁻¹ =
        (glmLink (h * stationaryParamIntensity μ y ψ t) -
          glmLink (h * stationaryParamIntensity μ y ψ' t)) *
          inner ℝ (stationaryXi t y) (ψ - ψ') := by field_simp [H.h_pos.ne']
    linarith
  have hint := integral_mono (μ := H.toPhysicalTrueIntensity.measure)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul] at hint
  have hxi := stationaryRho_mul_norm_sq_le_integral H.toPhysicalTrueIntensity (ψ - ψ')
  rw [stationaryKappa_eq_exp_mul_rho, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hxi (mul_nonneg (Real.exp_pos _).le H.h_pos.le)).trans hint

end StationaryStrongMonotonicity

/-! ### 4. $O(1)$ Second-Moment Bounds and Stationary $O(1/k)$ VI Convergence -/

section StationaryBoundsAndConvergence

/-- Horizon-invariant $O(1)$ stationary VI bound constant
`C_s = sqrt(B ^ 2 * T * τ_max + B ^ 3 * T ^ 2 * τ_max)`. -/
noncomputable def stationaryBoundC (B T τ_max : ℝ) : ℝ :=
  Real.sqrt (B ^ 2 * T * τ_max + B ^ 3 * T ^ 2 * τ_max)

/-- Definitional unfolding of `stationaryBoundC`. -/
lemma stationaryBoundC_def (B T τ_max : ℝ) :
    stationaryBoundC B T τ_max = Real.sqrt (B ^ 2 * T * τ_max + B ^ 3 * T ^ 2 * τ_max) := by
  unfold stationaryBoundC; rfl

/-- Nonnegativity of `stationaryBoundC`. -/
lemma stationaryBoundC_nonneg (B T τ_max : ℝ) : 0 ≤ stationaryBoundC B T τ_max := by
  rw [stationaryBoundC_def]; exact Real.sqrt_nonneg _

/-- Exact square of `stationaryBoundC` for nonnegative `B, T, τ_max`. -/
lemma stationaryBoundC_sq {B T τ_max : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) (hτ : 0 ≤ τ_max) :
    (stationaryBoundC B T τ_max) ^ 2 = B ^ 2 * T * τ_max + B ^ 3 * T ^ 2 * τ_max := by
  rw [stationaryBoundC_def, Real.sq_sqrt (by positivity)]

/-- Positive link part `G_{s,1}(ψ) = 𝔼[∑_{t < N} φ(h Λ_t(ψ)) • ξ_t]` of `stationaryPopVIField`. -/
noncomputable def stationaryG1 {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (ψ : EuclideanSpace ℝ (Fin N')) : EuclideanSpace ℝ (Fin N') :=
  ∫ y, (∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y) ∂H.measure

/-- Definitional unfolding of `stationaryG1`. -/
lemma stationaryG1_def {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar)
    (ψ : EuclideanSpace ℝ (Fin N')) :
    stationaryG1 H ψ = ∫ y,
      (∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y)
        ∂H.measure := by
  unfold stationaryG1; rfl

private lemma norm_sum_sq_le_card_mul_sum_norm_sq {E ι : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, v i‖ ^ 2 ≤ (∑ i ∈ s, ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s v) 2
  have hdiff_nn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2) =
      2 * ((s.card : ℝ) * (∑ i ∈ s, ‖v i‖ ^ 2) - (∑ i ∈ s, ‖v i‖) ^ 2) := by
    have hexp : ∀ i, (∑ j ∈ s, (‖v i‖ - ‖v j‖) ^ 2) =
        (s.card : ℝ) * ‖v i‖ ^ 2 - 2 * (‖v i‖ * (∑ j ∈ s, ‖v j‖)) + ∑ j ∈ s, ‖v j‖ ^ 2 := by
      intro i
      have h1 : ∀ j, (‖v i‖ - ‖v j‖) ^ 2 = ‖v i‖ ^ 2 - 2 * (‖v i‖ * ‖v j‖) + ‖v j‖ ^ 2 :=
        fun _ ↦ by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma integral_norm_sq_stationaryXi_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (t : Fin N) :
    (∫ y, ‖stationaryXi t y‖ ^ 2 ∂H.measure) ≤ (N' : ℝ) * (h * B) := by
  simp_rw [norm_sq_stationaryXi]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  have hstep : (∑ l : Fin N', ∫ y, boolToReal (y (lagSourceIdx t l)) ∂H.measure) ≤
      ∑ _l : Fin N', (h * B) :=
    Finset.sum_le_sum fun l _ ↦
      (integral_boolToReal_le_min H (lagSourceIdx t l)).trans (min_le_left _ _)
  simpa [Finset.sum_const, nsmul_eq_mul] using hstep

private lemma integral_yt_mul_norm_sq_stationaryXi_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) (t : Fin N) :
    (∫ y, boolToReal (y (horizonIdx t)) * ‖stationaryXi t y‖ ^ 2 ∂H.measure) ≤
      (h * B) ^ 2 * (N' : ℝ) := by
  have hdep : ∀ (y y' : Fin (N' + N) → Bool),
      (∀ i < horizonIdx (N' := N') t, y i = y' i) →
      ‖stationaryXi t y‖ ^ 2 = ‖stationaryXi t y'‖ ^ 2 :=
    fun y y' hy ↦ by rw [stationaryXi_causal t hy]
  rw [H.measure_def,
    integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg (horizonIdx t) _ hdep,
    ← H.measure_def]
  have hpt : ∀ y, glmLink (h * ΛStar (horizonIdx t) y) * ‖stationaryXi t y‖ ^ 2 ≤
      (h * B) * ‖stationaryXi t y‖ ^ 2 := fun y ↦
    mul_le_mul_of_nonneg_right
      ((monotone_glmLink (mul_le_mul_of_nonneg_left (H.mem_Icc_everywhere (horizonIdx t) y).2
        H.h_pos.le)).trans (glmLink_le_self (h * B))) (sq_nonneg _)
  have hint := integral_mono (μ := H.measure) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul] at hint
  have hxi := integral_norm_sq_stationaryXi_le H t
  have hB_nn : 0 ≤ h * B := mul_nonneg H.h_pos.le H.B_pos.le
  calc (∫ y, glmLink (h * ΛStar (horizonIdx t) y) * ‖stationaryXi t y‖ ^ 2 ∂H.measure)
      ≤ (h * B) * ∫ y, ‖stationaryXi t y‖ ^ 2 ∂H.measure := hint
    _ ≤ (h * B) * ((N' : ℝ) * (h * B)) := mul_le_mul_of_nonneg_left hxi hB_nn
    _ = (h * B) ^ 2 * (N' : ℝ) := by ring

private lemma integral_ordered_xi_inner_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    (H : PhysicalTrueIntensity N N' h μ b B ΛStar) {t₁ t₂ : Fin N} (ht : t₁ < t₂) :
    (∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
        inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ∂H.measure) ≤
      (h * B) ^ 3 * (N' : ℝ) := by
  have hpt_inner : ∀ y : Fin (N' + N) → Bool,
      boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
          inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ≤
        boolToReal (y (horizonIdx t₂)) *
          (boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2) := by
    intro y
    have hin_le : inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ≤ ‖stationaryXi t₁ y‖ ^ 2 := by
      rw [inner_stationaryXi_eq, norm_sq_stationaryXi]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      simp only [stationaryXi_apply]
      calc boolToReal (y (lagSourceIdx t₁ l)) * boolToReal (y (lagSourceIdx t₂ l))
          ≤ boolToReal (y (lagSourceIdx t₁ l)) * 1 :=
            mul_le_mul_of_nonneg_left (boolToReal_le_one _) (boolToReal_nonneg _)
        _ = boolToReal (y (lagSourceIdx t₁ l)) := mul_one _
    have hy12_nn : 0 ≤ boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) :=
      mul_nonneg (boolToReal_nonneg _) (boolToReal_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hin_le hy12_nn
    linarith [show boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
        ‖stationaryXi t₁ y‖ ^ 2 =
        boolToReal (y (horizonIdx t₂)) *
          (boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2) by ring]
  have hint1 := integral_mono (μ := H.measure) Integrable.of_finite Integrable.of_finite hpt_inner
  have ht12_idx : horizonIdx (N' := N') t₁ < horizonIdx (N' := N') t₂ := by
    rw [Fin.lt_def, horizonIdx_val, horizonIdx_val]
    exact Nat.add_lt_add_left ht N'
  have hdep : ∀ (y y' : Fin (N' + N) → Bool),
      (∀ i < horizonIdx (N' := N') t₂, y i = y' i) →
      boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2 =
        boolToReal (y' (horizonIdx t₁)) * ‖stationaryXi t₁ y'‖ ^ 2 := by
    intro y y' hy
    rw [hy (horizonIdx t₁) ht12_idx,
      stationaryXi_causal t₁ fun i hi ↦ hy i (lt_trans hi ht12_idx)]
  rw [H.measure_def,
    integral_boolToReal_mul_of_causal h H.h_pos.le ΛStar H.causal H.nonneg (horizonIdx t₂) _ hdep,
    ← H.measure_def] at hint1
  have hpt2 : ∀ y, glmLink (h * ΛStar (horizonIdx t₂) y) *
      (boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2) ≤
      (h * B) * (boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2) := fun y ↦
    mul_le_mul_of_nonneg_right
      ((monotone_glmLink (mul_le_mul_of_nonneg_left (H.mem_Icc_everywhere (horizonIdx t₂) y).2
        H.h_pos.le)).trans (glmLink_le_self (h * B)))
      (mul_nonneg (boolToReal_nonneg _) (sq_nonneg _))
  have hint2 := integral_mono (μ := H.measure) Integrable.of_finite Integrable.of_finite hpt2
  rw [integral_const_mul] at hint2
  have hdiag := integral_yt_mul_norm_sq_stationaryXi_le H t₁
  have hB_nn : 0 ≤ h * B := mul_nonneg H.h_pos.le H.B_pos.le
  calc (∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
          inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ∂H.measure)
      ≤ (h * B) * ∫ y, boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2 ∂H.measure :=
        hint1.trans hint2
    _ ≤ (h * B) * ((h * B) ^ 2 * (N' : ℝ)) := mul_le_mul_of_nonneg_left hdiag hB_nn
    _ = (h * B) ^ 3 * (N' : ℝ) := by ring

private lemma integral_norm_sq_stationaryG1_integrand_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    {ψ : EuclideanSpace ℝ (Fin N')} (hψ : ψ ∈ Θ_ψ) :
    (∫ y, ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2
        ∂H.toPhysicalTrueIntensity.measure) ≤
      (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 := by
  set P_star := H.toPhysicalTrueIntensity.measure
  have hB_nn : 0 ≤ B := H.toPhysicalTrueIntensity.B_pos.le
  have hT_nn : 0 ≤ h * (N : ℝ) := mul_nonneg H.h_pos.le (Nat.cast_nonneg N)
  have hτ_nn : 0 ≤ h * (N' : ℝ) := mul_nonneg H.h_pos.le (Nat.cast_nonneg N')
  have hpt : ∀ y : Fin (N' + N) → Bool,
      ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2 ≤
        (N : ℝ) * (h * B) ^ 2 * ∑ t : Fin N, ‖stationaryXi t y‖ ^ 2 := by
    intro y
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ
      (fun t : Fin N ↦ glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y)
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hsum_le : (∑ t : Fin N,
        ‖glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2) ≤
        (h * B) ^ 2 * ∑ t : Fin N, ‖stationaryXi t y‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hbB := H.paramIntensity_mem_Icc hψ t y
      have hφ_nn := glmLink_nonneg_of_nonneg (mul_nonneg H.h_pos.le (H.b_pos.le.trans hbB.1))
      have hφ_le := (monotone_glmLink (mul_le_mul_of_nonneg_left hbB.2 H.h_pos.le)).trans
        (glmLink_le_self (h * B))
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ_nn hφ_le 2) (sq_nonneg _)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg N)).trans_eq (by ring))
  have hint := integral_mono (μ := P_star) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)] at hint
  have hsum_xi : (∑ t : Fin N, ∫ y, ‖stationaryXi t y‖ ^ 2 ∂P_star) ≤
      (N : ℝ) * ((N' : ℝ) * (h * B)) := by
    have h1 : (∑ t : Fin N, ∫ y, ‖stationaryXi t y‖ ^ 2 ∂P_star) ≤
        ∑ _t : Fin N, (N' : ℝ) * (h * B) :=
      Finset.sum_le_sum fun t _ ↦ integral_norm_sq_stationaryXi_le H.toPhysicalTrueIntensity t
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  rw [stationaryBoundC_sq hB_nn hT_nn hτ_nn]
  have hnonneg_t1 : 0 ≤ B ^ 2 * (h * (N : ℝ)) * (h * (N' : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_xi (show 0 ≤ (N : ℝ) * (h * B) ^ 2 by positivity)
  have hid : (N : ℝ) * (h * B) ^ 2 * ((N : ℝ) * ((N' : ℝ) * (h * B))) =
      B ^ 3 * (h * (N : ℝ)) ^ 2 * (h * (N' : ℝ)) := by ring
  linarith

/-- Norm bound `‖stationaryG1 H ψ‖ ≤ stationaryBoundC B (h * N) (h * N')` for all `ψ ∈ Θ_ψ`. -/
theorem norm_stationaryG1_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    {ψ : EuclideanSpace ℝ (Fin N')} (hψ : ψ ∈ Θ_ψ) :
    ‖stationaryG1 H.toPhysicalTrueIntensity ψ‖ ≤
      stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ)) := by
  have hC_nn := stationaryBoundC_nonneg B (h * (N : ℝ)) (h * (N' : ℝ))
  suffices hsq : ‖stationaryG1 H.toPhysicalTrueIntensity ψ‖ ^ 2 ≤
      (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 by
    nlinarith [norm_nonneg (stationaryG1 H.toPhysicalTrueIntensity ψ)]
  rw [stationaryG1_def]
  set M_avg := ∫ y,
    ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖
    ∂H.toPhysicalTrueIntensity.measure
  have hnorm := norm_integral_le_integral_norm (μ := H.toPhysicalTrueIntensity.measure)
    (fun y ↦ ∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y)
  have h0 : 0 ≤ ∫ y,
      (‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ -
        M_avg) ^ 2 ∂H.toPhysicalTrueIntensity.measure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun y ↦
      (‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ -
        M_avg) ^ 2) = fun y ↦
      ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2 -
        2 * M_avg *
          ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ +
        M_avg ^ 2 := by ext y; ring
  rw [hexp, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at h0
  have hjensen : ‖∫ y,
      (∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y)
      ∂H.toPhysicalTrueIntensity.measure‖ ^ 2 ≤
      ∫ y, ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2
        ∂H.toPhysicalTrueIntensity.measure :=
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by linarith)
  exact hjensen.trans (integral_norm_sq_stationaryG1_integrand_le H hψ)

/-- Per-trajectory second-moment bound
`∫ y, ‖stationaryVIField h μ y ψ‖ ^ 2 ∂P_star ≤ 4 * (stationaryBoundC B (h * N) (h * N')) ^ 2`
for all `ψ ∈ Θ_ψ`. -/
theorem integral_norm_sq_stationaryVIField_le {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    {ψ : EuclideanSpace ℝ (Fin N')} (hψ : ψ ∈ Θ_ψ) :
    (∫ y, ‖stationaryVIField h μ y ψ‖ ^ 2 ∂H.toPhysicalTrueIntensity.measure) ≤
      4 * (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 := by
  set P_star := H.toPhysicalTrueIntensity.measure
  have hB_nn : 0 ≤ B := H.toPhysicalTrueIntensity.B_pos.le
  have hT_nn : 0 ≤ h * (N : ℝ) := mul_nonneg H.h_pos.le (Nat.cast_nonneg N)
  have hτ_nn : 0 ≤ h * (N' : ℝ) := mul_nonneg H.h_pos.le (Nat.cast_nonneg N')
  have hpt_split : ∀ y : Fin (N' + N) → Bool,
      ‖stationaryVIField h μ y ψ‖ ^ 2 ≤
        2 * ‖∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y‖ ^ 2 +
        2 * ‖∑ t : Fin N, boolToReal (y (horizonIdx t)) • stationaryXi t y‖ ^ 2 := by
    intro y
    set u := ∑ t : Fin N, glmLink (h * stationaryParamIntensity μ y ψ t) • stationaryXi t y
    set v := ∑ t : Fin N, boolToReal (y (horizonIdx t)) • stationaryXi t y
    have hrew : stationaryVIField h μ y ψ = u - v := by
      simp only [stationaryVIField_def, u, v, ← Finset.sum_sub_distrib, sub_smul]
    rw [hrew, norm_sub_sq_real]
    have hsum_sq := norm_add_sq_real u v
    linarith [sq_nonneg ‖u + v‖]
  have hint_split := integral_mono (μ := P_star)
    Integrable.of_finite Integrable.of_finite hpt_split
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul] at hint_split
  have hpart1 := integral_norm_sq_stationaryG1_integrand_le H hψ
  have hpart2 : (∫ y, ‖∑ t : Fin N, boolToReal (y (horizonIdx t)) • stationaryXi t y‖ ^ 2
      ∂P_star) ≤ (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 := by
    have hexp_norm : ∀ y : Fin (N' + N) → Bool,
        ‖∑ t : Fin N, boolToReal (y (horizonIdx t)) • stationaryXi t y‖ ^ 2 =
          ∑ t₁ : Fin N, ∑ t₂ : Fin N,
            boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
              inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) := by
      intro y
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun t₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hexp_norm]
    rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hrow_le : ∀ t₁ : Fin N,
        (∫ y, (∑ t₂ : Fin N, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
            inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y)) ∂P_star) ≤
          (h * B) ^ 2 * (N' : ℝ) + (N : ℝ) * ((h * B) ^ 3 * (N' : ℝ)) := by
      intro t₁
      rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ t₁)]
      have hdiag : (∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₁)) *
          inner ℝ (stationaryXi t₁ y) (stationaryXi t₁ y) ∂P_star) ≤
          (h * B) ^ 2 * (N' : ℝ) := by
        have hrew : (fun y : Fin (N' + N) → Bool ↦
              boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₁)) *
                inner ℝ (stationaryXi t₁ y) (stationaryXi t₁ y)) =
            fun y : Fin (N' + N) → Bool ↦
              boolToReal (y (horizonIdx t₁)) * ‖stationaryXi t₁ y‖ ^ 2 :=
          funext fun y ↦ by rw [boolToReal_mul_self, real_inner_self_eq_norm_sq]
        rw [hrew]
        exact integral_yt_mul_norm_sq_stationaryXi_le H.toPhysicalTrueIntensity t₁
      have hoff : (∑ t₂ ∈ Finset.univ.erase t₁,
          ∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
            inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ∂P_star) ≤
          (N : ℝ) * ((h * B) ^ 3 * (N' : ℝ)) := by
        have hterm : ∀ t₂ ∈ Finset.univ.erase t₁,
            (∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
              inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ∂P_star) ≤
            (h * B) ^ 3 * (N' : ℝ) := by
          intro t₂ ht₂
          have hne : t₂ ≠ t₁ := (Finset.mem_erase.mp ht₂).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsymm : (fun y : Fin (N' + N) → Bool ↦
                boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
                  inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y)) =
                fun y : Fin (N' + N) → Bool ↦
                  boolToReal (y (horizonIdx t₂)) * boolToReal (y (horizonIdx t₁)) *
                    inner ℝ (stationaryXi t₂ y) (stationaryXi t₁ y) :=
              funext fun y ↦ by rw [real_inner_comm]; ring
            rw [hsymm]
            exact integral_ordered_xi_inner_le H.toPhysicalTrueIntensity hlt
          · exact integral_ordered_xi_inner_le H.toPhysicalTrueIntensity hgt
        have hcard : ((Finset.univ.erase t₁).card : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast (Finset.card_erase_le (s := Finset.univ) (a := t₁)).trans_eq
            (Fintype.card_fin N)
        have hHB_nn : 0 ≤ (h * B) ^ 3 * (N' : ℝ) :=
          mul_nonneg (pow_nonneg (mul_nonneg H.h_pos.le hB_nn) 3) (Nat.cast_nonneg N')
        calc (∑ t₂ ∈ Finset.univ.erase t₁,
              ∫ y, boolToReal (y (horizonIdx t₁)) * boolToReal (y (horizonIdx t₂)) *
                inner ℝ (stationaryXi t₁ y) (stationaryXi t₂ y) ∂P_star)
            ≤ ∑ _t₂ ∈ Finset.univ.erase t₁, (h * B) ^ 3 * (N' : ℝ) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.univ.erase t₁).card : ℝ) * ((h * B) ^ 3 * (N' : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((h * B) ^ 3 * (N' : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard hHB_nn
      linarith
    have htot := Finset.sum_le_sum (s := Finset.univ) fun t₁ _ ↦ hrow_le t₁
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at htot
    rw [stationaryBoundC_sq hB_nn hT_nn hτ_nn]
    linarith [show (N : ℝ) * ((h * B) ^ 2 * (N' : ℝ) + (N : ℝ) * ((h * B) ^ 3 * (N' : ℝ))) =
      B ^ 2 * (h * (N : ℝ)) * (h * (N' : ℝ)) +
        B ^ 3 * (h * (N : ℝ)) ^ 2 * (h * (N' : ℝ)) by ring]
  linarith

/-- Population stationary VI norm bound
`‖stationaryPopVIField H ψ‖ ≤ 2 * stationaryBoundC B (h * N) (h * N')` for all `ψ ∈ Θ_ψ`. -/
theorem norm_stationaryPopVIField_le_two_mul {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    {ψ : EuclideanSpace ℝ (Fin N')} (hψ : ψ ∈ Θ_ψ) :
    ‖stationaryPopVIField H.toPhysicalTrueIntensity ψ‖ ≤
      2 * stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ)) := by
  have hsub : stationaryPopVIField H.toPhysicalTrueIntensity ψ =
      stationaryG1 H.toPhysicalTrueIntensity ψ -
        stationaryG1 H.toPhysicalTrueIntensity ψStar := by
    have h0 := stationaryPopVIField_psiStar_eq_zero H
    have hdiff : stationaryPopVIField H.toPhysicalTrueIntensity ψ -
        stationaryPopVIField H.toPhysicalTrueIntensity ψStar =
        stationaryG1 H.toPhysicalTrueIntensity ψ -
          stationaryG1 H.toPhysicalTrueIntensity ψStar := by
      rw [stationaryPopVIField_def, stationaryPopVIField_def, stationaryG1_def, stationaryG1_def,
        ← integral_sub Integrable.of_finite Integrable.of_finite,
        ← integral_sub Integrable.of_finite Integrable.of_finite]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [Pi.sub_apply]
      simp only [stationaryVIField_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sub_smul, ← sub_smul]; congr 1; ring
    rwa [h0, sub_zero] at hdiff
  rw [hsub]
  linarith [norm_sub_le (stationaryG1 H.toPhysicalTrueIntensity ψ)
    (stationaryG1 H.toPhysicalTrueIntensity ψStar),
    norm_stationaryG1_le H hψ, norm_stationaryG1_le H H.psiStar_mem]

/-- Concrete stochastic projected VI sequence `ψ_k` for stationary kernel estimation. -/
noncomputable def stationaryVIIterates {Ω : Type*} {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (ψ₀ : EuclideanSpace ℝ (Fin N')) :
    ℕ → Ω → EuclideanSpace ℝ (Fin N') :=
  stochasticVIIterates Θ_ψ H.domain_nonempty H.domain_compact.isComplete H.domain_convex
    (stationaryKappa h b B N N') (stationaryVIField h μ) traj ψ₀

/-- Definitional unfolding of `stationaryVIIterates`. -/
lemma stationaryVIIterates_def {Ω : Type*} {N N' : ℕ} {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (ψ₀ : EuclideanSpace ℝ (Fin N')) :
    stationaryVIIterates H traj ψ₀ =
      stochasticVIIterates Θ_ψ H.domain_nonempty H.domain_compact.isComplete H.domain_convex
        (stationaryKappa h b B N N') (stationaryVIField h μ) traj ψ₀ := by
  unfold stationaryVIIterates; rfl

/-- Stationary kernel recovery guarantee by stochastic projected VI: when `0 < N`, on any
probability space `(Ω, P)` with i.i.d. trajectories `traj k` distributed according to
`H.toPhysicalTrueIntensity.measure` and initial iterate `ψ₀ ∈ Θ_ψ`,
`𝔼[‖ψ_iter k - ψStar‖ ^ 2] ≤ (4 * C_s ^ 2 / κ_s ^ 2) * (1 / (k + 1))` for all `k : ℕ`. -/
theorem stationaryVIConvergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N N' : ℕ} (hN : 0 < N) {h μ b B : ℝ}
    {ΛStar : (s : Fin (N' + N)) → (Fin (N' + N) → Bool) → ℝ}
    {Θ_ψ : Set (EuclideanSpace ℝ (Fin N'))}
    {ψStar : EuclideanSpace ℝ (Fin N')}
    (H : StationaryPhysicalAssumption N N' h μ b B ΛStar Θ_ψ ψStar)
    (traj : ℕ → Ω → (Fin (N' + N) → Bool))
    (htraj_meas : ∀ k, Measurable (traj k))
    (htraj_indep : iIndepFun traj P)
    (htraj_ident : ∀ k, Measure.map (traj k) P = H.toPhysicalTrueIntensity.measure)
    {ψ₀ : EuclideanSpace ℝ (Fin N')} (hψ₀ : ψ₀ ∈ Θ_ψ)
    (ψ_iter : ℕ → Ω → EuclideanSpace ℝ (Fin N'))
    (hψ_zero : ∀ ω, ψ_iter 0 ω = ψ₀)
    (hψ_step : ∀ k ω, ψ_iter (k + 1) ω =
      Optimization.stochasticVIStep Θ_ψ H.domain_nonempty H.domain_compact.isComplete
        H.domain_convex (1 / (stationaryKappa h b B N N' * ((k : ℝ) + 2)))
        (ψ_iter k ω) (stationaryVIField h μ (traj k ω) (ψ_iter k ω))) :
    ∀ k : ℕ, ∫ ω, ‖ψ_iter k ω - ψStar‖ ^ 2 ∂P ≤
      (4 * (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 /
        (stationaryKappa h b B N N') ^ 2) * (1 / ((k : ℝ) + 1)) := by
  intro k
  have hmse := stochasticProjectedVI_iid_fintype_mse_le P H.toPhysicalTrueIntensity.measure
    H.domain_nonempty H.domain_compact.isComplete H.domain_convex
    (fun ψ' _ ↦ stationaryPopVIField_def H.toPhysicalTrueIntensity ψ')
    (isStronglyMonotoneOperatorOn_stationaryPopVIField H)
    (stationaryKappa_pos H.h_pos H.b_pos B hN N') H.psiStar_mem
    (stationaryPopVIField_psiStar_eq_zero H)
    (stationaryBoundC_nonneg B (h * (N : ℝ)) (h * (N' : ℝ)))
    (fun _ hψ ↦ norm_stationaryPopVIField_le_two_mul H hψ)
    (fun _ hψ ↦ integral_norm_sq_stationaryVIField_le H hψ)
    traj htraj_meas htraj_indep htraj_ident hψ₀ ψ_iter hψ_zero hψ_step k
  have hrew : 4 * (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 /
      ((stationaryKappa h b B N N') ^ 2 * ((k : ℝ) + 1)) =
      (4 * (stationaryBoundC B (h * (N : ℝ)) (h * (N' : ℝ))) ^ 2 /
        (stationaryKappa h b B N N') ^ 2) * (1 / ((k : ℝ) + 1)) := by
    rw [div_mul_eq_div_div, div_eq_mul_one_div]
  rwa [← hrew]

end StationaryBoundsAndConvergence

/-! ### 5. Improved $O(h^{-1})$ Continuity-Limit Scaling and Non-Vacuity Witness -/

section StationaryScalingAndWitness

/-- Continuous-horizon parametrization of the stationary strong-monotonicity modulus with fixed
`T = h * N` and `τ_max = h * N'`. -/
noncomputable def stationaryKappaCont (b B T τ_max h : ℝ) : ℝ :=
  Real.exp (-h * b) * b * T * h * Real.exp (-B * τ_max)

/-- Definitional unfolding of `stationaryKappaCont`. -/
lemma stationaryKappaCont_def (b B T τ_max h : ℝ) :
    stationaryKappaCont b B T τ_max h =
      Real.exp (-h * b) * b * T * h * Real.exp (-B * τ_max) := by
  unfold stationaryKappaCont; rfl

/-- Exact agreement `stationaryKappaCont b B (h * N) (h * N') h = stationaryKappa h b B N N'`. -/
@[simp]
lemma stationaryKappaCont_eq (h b B : ℝ) (N N' : ℕ) :
    stationaryKappaCont b B (h * (N : ℝ)) (h * (N' : ℝ)) h = stationaryKappa h b B N N' := by
  rw [stationaryKappaCont_def, stationaryKappa_def]

/-- Continuity-limit $O(h)$ scaling of the stationary monotonicity modulus:
`stationaryKappaCont b B T τ_max h / h → b * T * exp(-B * τ_max)` as `h → 0^+`. -/
theorem tendsto_stationaryKappa_div_h (b B T τ_max : ℝ) :
    Tendsto (fun h ↦ stationaryKappaCont b B T τ_max h / h)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (b * T * Real.exp (-B * τ_max))) := by
  have hev : (fun h ↦ stationaryKappaCont b B T τ_max h / h) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ Real.exp (-h * b) * (b * T * Real.exp (-B * τ_max)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [stationaryKappaCont_def]; field_simp [hh.ne']
  have hcont : Continuous fun h : ℝ ↦ Real.exp (-h * b) * (b * T * Real.exp (-B * τ_max)) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  simpa using hlim.congr' hev.symm

/-- Improved continuity-limit $O(h^{-1})$ scaling of the stationary error ratio `C_s / κ_s`: for
`0 < b` and `0 < T`,
`(stationaryBoundC B T τ_max / stationaryKappaCont b B T τ_max h) * h` converges to
`(stationaryBoundC B T τ_max / (b * T)) * exp(B * τ_max)` as `h → 0^+`. -/
theorem tendsto_stationaryScalingRatio {b T : ℝ} (hb : 0 < b) (hT : 0 < T) (B τ_max : ℝ) :
    Tendsto
      (fun h ↦ (stationaryBoundC B T τ_max / stationaryKappaCont b B T τ_max h) * h)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((stationaryBoundC B T τ_max / (b * T)) * Real.exp (B * τ_max))) := by
  set C_s := stationaryBoundC B T τ_max
  have hev : (fun h ↦ (C_s / stationaryKappaCont b B T τ_max h) * h)
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun h ↦ Real.exp (h * b) * ((C_s / (b * T)) * Real.exp (B * τ_max)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [stationaryKappaCont_def]
    have he1 : Real.exp (-h * b) = (Real.exp (h * b))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have he2 : Real.exp (-B * τ_max) = (Real.exp (B * τ_max))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [he1, he2]
    field_simp [hh.ne', hb.ne', hT.ne', (Real.exp_pos (h * b)).ne', (Real.exp_pos (B * τ_max)).ne']
  have hcont : Continuous
      fun h : ℝ ↦ Real.exp (h * b) * ((C_s / (b * T)) * Real.exp (B * τ_max)) := by
    fun_prop
  have hlim := hcont.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)
  simpa using hlim.congr' hev.symm

/-- Genuine infinite-horizon i.i.d. Bernoulli trajectory witness (`N = 2`, `N' = 1`, `h = 1`,
`μ = 1 / 2`, `b = 1 / 4`, `B = 1`, `Θ_ψ = Metric.closedBall 0 (1 / 8)`, nonzero `ψStar ∈ Θ_ψ`, and
`P = Measure.infinitePi (fun _ : ℕ ↦ P_star)`) jointly verifying rank-`1` lag matrix structure,
stationary strong monotonicity, and $O(1/k)$ stationary VI convergence. -/
theorem exists_stationaryVIConvergence_witness :
    ∃ (ΛStar : (s : Fin (1 + 2)) → (Fin (1 + 2) → Bool) → ℝ)
      (Θ_ψ : Set (EuclideanSpace ℝ (Fin 1)))
      (ψStar ψ₀ : EuclideanSpace ℝ (Fin 1))
      (H : StationaryPhysicalAssumption 2 1 1 (1 / 2) (1 / 4) 1 ΛStar Θ_ψ ψStar)
      (P : Measure (ℕ → (Fin (1 + 2) → Bool)))
      (_ : IsProbabilityMeasure P)
      (traj : ℕ → (ℕ → (Fin (1 + 2) → Bool)) → (Fin (1 + 2) → Bool)),
      ψStar ≠ 0 ∧ ψ₀ ∈ Θ_ψ ∧ ψ₀ ≠ ψStar ∧
      (fullStationaryPsi 2 (fun l ↦ ψStar l)).rank = 1 ∧
      iIndepFun traj P ∧
      (∀ k, Measure.map (traj k) P = H.toPhysicalTrueIntensity.measure) ∧
      GameTheory.IsStronglyMonotoneOperatorOn Θ_ψ (stationaryKappa 1 (1 / 4) 1 2 1)
        (stationaryPopVIField H.toPhysicalTrueIntensity) ∧
      (∀ k : ℕ, ∫ ω, ‖stationaryVIIterates H traj ψ₀ k ω - ψStar‖ ^ 2 ∂P ≤
        (4 * (stationaryBoundC 1 (1 * (2 : ℝ)) (1 * (1 : ℝ))) ^ 2 /
          (stationaryKappa 1 (1 / 4) 1 2 1) ^ 2) * (1 / ((k : ℝ) + 1))) := by
  let ψStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 / 16 : ℝ)
  let Θ_ψ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 8)
  let ΛStar : (s : Fin (1 + 2)) → (Fin (1 + 2) → Bool) → ℝ := fun s y ↦
    if hs : s.1 = 0 then (1 / 2 : ℝ)
    else stationaryParamIntensity (1 / 2) y ψStar ⟨s.1 - 1, by omega⟩
  have hψStar_ne : ψStar ≠ 0 := by
    intro h0
    have hev : ψStar 0 = 0 := by rw [h0]; rfl
    change (1 / 16 : ℝ) = 0 at hev
    norm_num at hev
  have hrank : (fullStationaryPsi 2 (fun l ↦ ψStar l)).rank = 1 := by
    rw [rank_fullStationaryPsi_eq_one_iff (by omega)]
    intro h0
    have hev := congrFun h0 0
    change (1 / 16 : ℝ) = 0 at hev
    norm_num at hev
  have hψStar_mem : ψStar ∈ Θ_ψ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖ψStar‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      norm_num [ψStar]
    nlinarith [norm_nonneg ψStar]
  have hparam_bB : ∀ {ψ : EuclideanSpace ℝ (Fin 1)}, ψ ∈ Θ_ψ →
      ∀ (t : Fin 2) (y : Fin (1 + 2) → Bool),
        (1 / 4 : ℝ) ≤ stationaryParamIntensity (1 / 2) y ψ t ∧
          stationaryParamIntensity (1 / 2) y ψ t ≤ 1 := by
    intro ψ hψ t y
    rw [Metric.mem_closedBall, dist_zero_right] at hψ
    have hxi_norm : ‖stationaryXi t y‖ ≤ 1 := by
      have hsq : ‖stationaryXi t y‖ ^ 2 ≤ 1 ^ 2 := by
        rw [norm_sq_stationaryXi, Fin.sum_univ_one]
        linarith [boolToReal_le_one (y (lagSourceIdx t 0))]
      nlinarith [norm_nonneg (stationaryXi t y)]
    have habs : |inner ℝ (stationaryXi t y) ψ| ≤ 1 / 8 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hxi_norm hψ (norm_nonneg _) zero_le_one).trans (by norm_num))
    rw [abs_le] at habs
    rw [stationaryParamIntensity_def]
    constructor <;> linarith
  have hΛ_bB : ∀ s y, (1 / 4 : ℝ) ≤ ΛStar s y ∧ ΛStar s y ≤ 1 := by
    intro s y
    dsimp only [ΛStar]
    split_ifs with hs
    · constructor <;> norm_num
    · exact hparam_bB hψStar_mem ⟨s.1 - 1, by omega⟩ y
  have hcausal : ∀ s y y', (∀ i < s, y i = y' i) → ΛStar s y = ΛStar s y' := by
    intro s y y' hy
    dsimp only [ΛStar]
    split_ifs with hs
    · rfl
    · simp only [stationaryParamIntensity_def]
      congr 1
      refine congrArg (fun u ↦ inner ℝ u ψStar) (stationaryXi_causal ⟨s.1 - 1, by omega⟩
        fun i hi ↦ hy i ?_)
      rw [Fin.lt_def] at hi ⊢
      rw [horizonIdx_val] at hi
      dsimp only at hi; omega
  have H : StationaryPhysicalAssumption 2 1 1 (1 / 2) (1 / 4) 1 ΛStar Θ_ψ ψStar :=
    { h_pos := one_pos
      b_pos := by norm_num
      b_le_B := by norm_num
      causal := hcausal
      nonneg := fun s y ↦ by linarith [(hΛ_bB s y).1]
      init_eq_mu := fun _ _ ↦ by simp [ΛStar]
      ae_mem_Icc := fun s ↦ Eventually.of_forall (hΛ_bB s)
      domain_nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      domain_compact := isCompact_closedBall 0 (1 / 8)
      domain_convex := convex_closedBall 0 (1 / 8)
      psiStar_mem := hψStar_mem
      horizon_eq_psiStar := fun t y ↦ by
        dsimp only [ΛStar]
        have hne : (horizonIdx (N' := 1) t).1 ≠ 0 := by simp [horizonIdx_val]
        have hidx : (⟨(horizonIdx (N' := 1) t).1 - 1, by omega⟩ : Fin 2) = t :=
          Fin.ext (by simp [horizonIdx_val])
        simp only [hne, ↓reduceDIte, hidx]
      ae_param_mem_Icc := fun _ hψ t ↦ Eventually.of_forall (hparam_bB hψ t) }
  let P_star := H.toPhysicalTrueIntensity.measure
  let P : Measure (ℕ → (Fin (1 + 2) → Bool)) := Measure.infinitePi fun _ : ℕ ↦ P_star
  let traj : ℕ → (ℕ → (Fin (1 + 2) → Bool)) → (Fin (1 + 2) → Bool) := fun k ω ↦ ω k
  have htraj_meas : ∀ k, Measurable (traj k) := fun k ↦ measurable_pi_apply k
  have htraj_indep : iIndepFun traj P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ P_star) (X := fun _ y ↦ y) (fun _ ↦ measurable_id)
  have htraj_ident : ∀ k, Measure.map (traj k) P = P_star :=
    fun k ↦ Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ P_star) k
  let ψ₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hψ₀_mem : ψ₀ ∈ Θ_ψ := Metric.mem_closedBall_self (by norm_num)
  have hconv := stationaryVIConvergence P (by decide) H traj htraj_meas htraj_indep htraj_ident
    hψ₀_mem (stationaryVIIterates H traj ψ₀)
    (fun ω ↦ by rw [stationaryVIIterates_def, stochasticVIIterates_zero])
    (fun k ω ↦ by simp only [stationaryVIIterates_def, stochasticVIIterates_succ])
  exact ⟨ΛStar, Θ_ψ, ψStar, ψ₀, H, P, inferInstance, traj, hψStar_ne, hψ₀_mem, hψStar_ne.symm,
    hrank, htraj_indep, htraj_ident, isStronglyMonotoneOperatorOn_stationaryPopVIField H,
    by simpa using hconv⟩

end StationaryScalingAndWitness

end Papers.arxiv_2411_02694
