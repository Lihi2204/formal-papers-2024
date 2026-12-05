module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Subspace MUSIC, Range Characterization, and Zero-Diagonal Scattering Matrices

This module develops the Hilbert-space, singular-value-decomposition, range-characterization, and
zero-diagonal matrix theory underlying the MUltiple SIgnal Classification (MUSIC) imaging algorithm
on `EuclideanSpace ℂ (Fin N)` and `Matrix (Fin N) (Fin N) ℂ`.

In traditional MUSIC, an `N × N` multistatic response (scattering) matrix `K` with `M` positive
singular values determines an `M`-dimensional signal subspace spanned by its first `M` orthonormal
left-singular vectors `U₁, …, U_M`, together with the complementary orthogonal noise-subspace
projection `P_noise = I_N - ∑_{m=1}^M U_m U_m^*`. Under the linearized 2D Born approximation for
`S` small anomalies with nonzero contrasts `η_s` and linearly independent incident steering vectors
`W(r_s)`, the matrix `K = ∑_{s=1}^S η_s W(r_s) W(r_s)^T` (with complex transpose rather than
conjugate transpose) has range equal to `span {W(r_1), …, W(r_S)}` and rank `S`. Consequently, the
normalized test vector `f(r) = W(r) / ‖W(r)‖` lies in `Range(K)` (equivalently, lies in the kernel
of `P_noise`) if and only if `r` is one of the anomaly locations `r_s`.

When monostatic diagonal entries `S_scat(n, n)` are unavailable and replaced by zeros to form the
hollow matrix `D = zeroDiagMat K`, the algebraic picture changes fundamentally: in the single-target
constant-modulus far-field regime `D_{m,n} = α w_m w_n` (`m ≠ n`, `|w_n| = 1`, `α ≠ 0`), `D` is
invertible (`Range(D) = ℂ^N`) for `N ≥ 2`, with top singular value `|α| (N - 1)` of multiplicity `1`
and remaining `N - 1` singular values equal to `|α|`. For `N ≥ 3`, the strict singular-value gap
uniquely identifies the dominant one-dimensional left-singular subspace with the normalized steering
line `ℂ · unitPhaseSteeringVec w`, yields a Lipschitz perturbation bound for matrices close to `D`,
and relates the traceless hollow surrogate matrix of Appendix A to the genuine rank-one
noise-subspace projection via an exact `N / (N - 1)` scaling factor.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `normalizeVec`: Euclidean unit normalization `‖w‖⁻¹ • w` on `ℂ^N`, together with nonzero complex
  scalar invariance `norm_clm_normalizeVec_smul`.
* `noiseProj` and `noiseProjMatrix`: noise-subspace projection operator `I - ∑_m U_m U_m^*` and its
  matrix representation, identified with `Submodule.starProjection` onto `(span (range U))ᗮ` in
  `noiseProj_eq_starProjection`.
* `musicFunctional` and `unnormalizedMusicFunctional`: the normalized and unnormalized MUSIC
  imaging functionals `‖P_noise (normalizeVec w)‖⁻¹` and `‖P_noise w‖⁻¹`, with universal lower
  bound `one_le_musicFunctional`.
* `exists_svd_signalSubspace`: singular-value decomposition of `K` whose first `M` left-singular
  columns form an orthonormal basis of `Range(K)`.
* `bornScatteringMatrix`: multi-anomaly complex-symmetric Born scattering matrix
  `∑_s η_s W_s W_s^T`, with range theorem `range_toEuclideanLin_bornScatteringMatrix`,
  rank/singular-value count `finrank_range_bornScatteringMatrix`, and anomaly-location
  characterization `normalizeVec_mem_range_bornScatteringMatrix_iff`.
* `zeroDiagMat`, `unitPhaseZeroDiagMat`, and `unitPhaseSteeringVec`: zero-diagonal truncation and
  single-anomaly far-field model, with full-rank theorem
  `range_toEuclideanLin_unitPhaseZeroDiagMat`, exact singular values
  `singularValues_unitPhaseZeroDiagMat_zero` and `singularValues_unitPhaseZeroDiagMat_of_pos`,
  dominant projector uniqueness `noiseProj_eq_of_unitPhaseZeroDiagMat_top_eigenvector`,
  rank-one perturbation stability
  `exists_unitPhaseZeroDiagMat_singularProjector_perturbation_bound`, hollow surrogate identity
  `one_sub_hollowSurrogateMatrix_eq_smul_noiseProjMatrix`, and Weyl perturbation
  `abs_singularValues_sub_le_opNorm`.

## Source correspondence

* Section 2.2 (`\label{MSR}`, and the nonzero singular-value
  count remark) of `arXiv:2411.07460v1`: `normalizeVec`, `noiseProj`, `noiseProjMatrix`,
  `musicFunctional`, `exists_svd_signalSubspace`, `bornScatteringMatrix`,
  `finrank_range_bornScatteringMatrix`, and `normalizeVec_mem_range_bornScatteringMatrix_iff`.
* Section 2.3 and Appendix A of
  `arXiv:2411.07460v1`: `zeroDiagMat`, `unitPhaseZeroDiagMat`, `unitPhaseSteeringVec`,
  `range_toEuclideanLin_unitPhaseZeroDiagMat`, `singularValues_unitPhaseZeroDiagMat_zero`,
  `singularValues_unitPhaseZeroDiagMat_of_pos`,
  `noiseProj_eq_of_unitPhaseZeroDiagMat_top_eigenvector`,
  `exists_unitPhaseZeroDiagMat_singularProjector_perturbation_bound`, and `hollowSurrogateMatrix`.

## Formalization Notes

* For any orthonormal tuple `U`, `‖noiseProj U (normalizeVec w)‖ ≤ 1` holds unconditionally
  (`norm_noiseProj_normalizeVec_le_one`), so `1 ≤ musicFunctional U w` whenever
  `0 < ‖noiseProj U (normalizeVec w)‖` (`one_le_musicFunctional`). Consequently, for normalized test
  vectors `f(r) = W(r) / ‖W(r)‖`, `‖P_noise(f(r))‖` cannot diverge to `+∞` and `F_DM(r)` cannot
  converge to `0` as `r` approaches an antenna, contrary to the boundary-limit claim in Section 3
  and the opening paragraph of Appendix A (which holds only for the unnormalized functional
  `unnormalizedMusicFunctional`).
* In Appendix A, the rank-one outer product `U₁ U₁^*` of a unit left-singular vector has trace `1`
  (`trace_rankOneProjMatrix`), whereas the displayed off-diagonal hollow matrix
  (`hollowSurrogateMatrix`) has trace `0` (`trace_hollowSurrogateMatrix`); nevertheless, for
  constant-modulus unit vectors (`‖u_p‖² = N⁻¹`), `1 - hollowSurrogateMatrix u` equals
  `(N / (N - 1)) • noiseProjMatrix` (`one_sub_hollowSurrogateMatrix_eq_smul_noiseProjMatrix`),
  accounting for the `(N - 1) / N` prefactor in the asymptotic imaging formula.
-/

public section

namespace Papers.arxiv_2411_07460

open scoped InnerProductSpace Matrix

/-! ### 1. Test-vector normalization and noise-subspace orthogonal projection -/

section NormalizationAndProjection

/-- Euclidean unit normalization `w ↦ ‖w‖⁻¹ • w` on `ℂ^N`, mapping `0` to `0`. -/
noncomputable def normalizeVec {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  ‖w‖⁻¹ • w

/-- Definitional unfolding of `normalizeVec`. -/
theorem normalizeVec_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    normalizeVec w = ‖w‖⁻¹ • w := by
  rfl

@[simp, grind =]
theorem normalizeVec_zero {N : ℕ} :
    normalizeVec (0 : EuclideanSpace ℂ (Fin N)) = 0 := by
  simp [normalizeVec_def]

@[simp, grind =]
theorem norm_normalizeVec {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : w ≠ 0) :
    ‖normalizeVec w‖ = 1 := by
  rw [normalizeVec_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- Normalization preserves nonzeroness on `EuclideanSpace ℂ (Fin N)`. -/
theorem normalizeVec_ne_zero {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : w ≠ 0) :
    normalizeVec w ≠ 0 := by
  intro h
  have h1 : ‖normalizeVec w‖ = 1 := norm_normalizeVec hw
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

@[simp]
theorem normalizeVec_eq_zero {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} :
    normalizeVec w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, normalizeVec_zero]⟩
  by_contra hw
  exact normalizeVec_ne_zero hw h

/-- Rescaling `w` by a complex scalar `c` multiplies `normalizeVec w` by the unit phase
`(‖c‖ : ℂ)⁻¹ * c`. -/
theorem normalizeVec_smul {N : ℕ} (c : ℂ) (w : EuclideanSpace ℂ (Fin N)) :
    normalizeVec (c • w) = ((‖c‖ : ℂ)⁻¹ * c) • normalizeVec w := by
  ext i
  simp only [normalizeVec_def, PiLp.smul_apply, norm_smul, mul_inv, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
  ring

/-- For any continuous `ℂ`-linear endomorphism `L` on `ℂ^N`, `‖L (normalizeVec w)‖` is invariant
under rescaling `w` by any nonzero complex scalar `c`. -/
theorem norm_clm_normalizeVec_smul {N : ℕ}
    (L : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) {c : ℂ} (hc : c ≠ 0)
    (w : EuclideanSpace ℂ (Fin N)) :
    ‖L (normalizeVec (c • w))‖ = ‖L (normalizeVec w)‖ := by
  rw [normalizeVec_smul, L.map_smul, norm_smul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- The continuous `ℂ`-linear noise-subspace operator `v ↦ v - ∑_m ⟪U_m, v⟫_ℂ • U_m` associated
with a tuple `U : Fin M → EuclideanSpace ℂ (Fin N)` of signal vectors. -/
noncomputable def noiseProj {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
    ∑ m : Fin M, InnerProductSpace.rankOne ℂ (U m) (U m)

/-- Definitional unfolding of `noiseProj`. -/
theorem noiseProj_def {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    noiseProj U =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin N)) -
        ∑ m : Fin M, InnerProductSpace.rankOne ℂ (U m) (U m) := by
  rfl

/-- Evaluation formula `noiseProj U v = v - ∑_m ⟪U_m, v⟫_ℂ • U_m`. -/
theorem noiseProj_apply {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (v : EuclideanSpace ℂ (Fin N)) :
    noiseProj U v = v - ∑ m : Fin M, ⟪U m, v⟫_ℂ • U m := by
  simp [noiseProj_def]

/-- The `N × N` matrix `I_N - ∑_{m=1}^M U_m U_m^*` representing `noiseProj U` in standard
coordinates. -/
def noiseProjMatrix {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  1 - ∑ m : Fin M,
    Matrix.replicateCol (Fin 1) (fun i ↦ U m i) *
      (Matrix.replicateCol (Fin 1) (fun i ↦ U m i))ᴴ

/-- Definitional unfolding of `noiseProjMatrix`. -/
theorem noiseProjMatrix_def {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    noiseProjMatrix U =
      1 - ∑ m : Fin M,
        Matrix.replicateCol (Fin 1) (fun i ↦ U m i) *
          (Matrix.replicateCol (Fin 1) (fun i ↦ U m i))ᴴ := by
  rfl

@[simp, grind =]
theorem noiseProjMatrix_apply {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (i j : Fin N) :
    noiseProjMatrix U i j = (if i = j then 1 else 0) - ∑ m : Fin M, U m i * star (U m j) := by
  simp [noiseProjMatrix_def, Matrix.one_apply, Matrix.sum_apply, Matrix.mul_apply]

/-- The continuous linear endomorphism induced by `noiseProjMatrix U` is `noiseProj U`. -/
theorem toEuclideanCLM_noiseProjMatrix {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (noiseProjMatrix U) = noiseProj U := by
  ext v i
  rw [Matrix.toEuclideanCLM_apply_apply, noiseProj_apply]
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.inner_apply,
    RCLike.inner_apply', RCLike.star_def, smul_eq_mul, noiseProjMatrix_apply, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The linear endomorphism induced by `noiseProjMatrix U` agrees with `noiseProj U`. -/
theorem toEuclideanLin_noiseProjMatrix {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (noiseProjMatrix U) =
      (noiseProj U : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanCLM_noiseProjMatrix]

/-- When `U` is an orthonormal tuple in `ℂ^N`, `noiseProj U` coincides with the orthogonal
projection `Submodule.starProjection` onto `(span ℂ (range U))ᗮ`. -/
theorem noiseProj_eq_starProjection {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) :
    noiseProj U = (Submodule.span ℂ (Set.range U))ᗮ.starProjection := by
  ext v
  rw [Submodule.starProjection_orthogonal, sub_apply, ContinuousLinearMap.id_apply,
    hU.starProjection_apply_eq_sum rfl v, noiseProj_apply]

/-- When `U` is orthonormal, `noiseProj U` is idempotent. -/
theorem noiseProj_comp_self {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) :
    (noiseProj U).comp (noiseProj U) = noiseProj U := by
  rw [noiseProj_eq_starProjection hU]
  exact Submodule.starProjection_comp_starProjection_of_le le_rfl

@[simp]
theorem noiseProj_apply_self {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) (m : Fin M) :
    noiseProj U (U m) = 0 := by
  rw [noiseProj_eq_starProjection hU]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.subset_span ⟨m, rfl⟩)

/-- Pythagorean identity for the noise-subspace projection of an orthonormal tuple `U`:
`‖noiseProj U v‖² = ‖v‖² - ∑_m ‖⟪U_m, v⟫_ℂ‖²`. -/
theorem norm_sq_noiseProj {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) (v : EuclideanSpace ℂ (Fin N)) :
    ‖noiseProj U v‖ ^ 2 = ‖v‖ ^ 2 - ∑ m : Fin M, ‖⟪U m, v⟫_ℂ‖ ^ 2 := by
  set S : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ (Set.range U)
  have hpyth : ‖v‖ ^ 2 = ‖S.starProjection v‖ ^ 2 + ‖Sᗮ.starProjection v‖ ^ 2 := by
    simpa only [sq] using S.norm_sq_eq_add_norm_sq_starProjection v
  rw [noiseProj_eq_starProjection hU, ← hU.norm_starProjection_sq_eq_sum (U := S) rfl v]
  linarith

/-- For an orthonormal tuple `U`, `noiseProj U` is a contraction (`‖noiseProj U v‖ ≤ ‖v‖`). -/
theorem norm_noiseProj_le {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) (v : EuclideanSpace ℂ (Fin N)) :
    ‖noiseProj U v‖ ≤ ‖v‖ := by
  rw [noiseProj_eq_starProjection hU]
  exact Submodule.norm_starProjection_apply_le _ v

/-- For any orthonormal tuple `U` and any vector `w`, `‖noiseProj U (normalizeVec w)‖ ≤ 1`. -/
theorem norm_noiseProj_normalizeVec_le_one {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) (w : EuclideanSpace ℂ (Fin N)) :
    ‖noiseProj U (normalizeVec w)‖ ≤ 1 := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact (norm_noiseProj_le hU (normalizeVec w)).trans_eq (norm_normalizeVec hw)

/-- For an orthonormal tuple `U`, `noiseProj U v = 0` holds if and only if `v` lies in the complex
span of `U`. -/
theorem noiseProj_eq_zero_iff_mem_span {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) {v : EuclideanSpace ℂ (Fin N)} :
    noiseProj U v = 0 ↔ v ∈ Submodule.span ℂ (Set.range U) := by
  rw [noiseProj_eq_starProjection hU, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.orthogonal_orthogonal]

/-- The MUSIC imaging functional `w ↦ (‖noiseProj U (normalizeVec w)‖)⁻¹` associated with a signal
basis `U` and a normalized steering vector `normalizeVec w`. -/
noncomputable def musicFunctional {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (‖noiseProj U (normalizeVec w)‖)⁻¹

/-- Definitional unfolding of `musicFunctional`. -/
theorem musicFunctional_def {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    musicFunctional U w = (‖noiseProj U (normalizeVec w)‖)⁻¹ := by
  rfl

/-- Invariance of `musicFunctional` under nonzero complex rescaling of the steering vector `w`. -/
theorem musicFunctional_smul {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N)) {c : ℂ}
    (hc : c ≠ 0) (w : EuclideanSpace ℂ (Fin N)) :
    musicFunctional U (c • w) = musicFunctional U w := by
  rw [musicFunctional_def, musicFunctional_def, norm_clm_normalizeVec_smul (noiseProj U) hc w]

/-- The unnormalized MUSIC functional `w ↦ (‖noiseProj U w‖)⁻¹` acting directly on `w` without unit
normalization. -/
noncomputable def unnormalizedMusicFunctional {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  (‖noiseProj U w‖)⁻¹

/-- Definitional unfolding of `unnormalizedMusicFunctional`. -/
theorem unnormalizedMusicFunctional_def {N M : ℕ} (U : Fin M → EuclideanSpace ℂ (Fin N))
    (w : EuclideanSpace ℂ (Fin N)) :
    unnormalizedMusicFunctional U w = (‖noiseProj U w‖)⁻¹ := by
  rfl

/-- Whenever `U` is orthonormal and `0 < ‖noiseProj U (normalizeVec w)‖`, the normalized MUSIC
functional satisfies `1 ≤ musicFunctional U w`; in particular it cannot approach `0` along any
filter on which `noiseProj U (normalizeVec w)` stays nonzero. -/
theorem one_le_musicFunctional {N M : ℕ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U) {w : EuclideanSpace ℂ (Fin N)}
    (hpos : 0 < ‖noiseProj U (normalizeVec w)‖) :
    1 ≤ musicFunctional U w := by
  rw [musicFunctional_def, one_le_inv₀ hpos]
  exact norm_noiseProj_normalizeVec_le_one hU w

end NormalizationAndProjection

/-! ### 2. SVD signal subspace and Kirsch–Ammari–Kang range characterization -/

section SVDSignalSubspaceAndBornRange

/-- In any unitary singular-value factorization `K = U_mat * diag(σ(K)) * V_mat` whose positive
singular values occupy precisely indices `< M` (`M ≤ N`), the first `M` columns of `U_mat` form an
orthonormal tuple spanning `Range(K)`. -/
theorem orthonormal_and_span_cols_of_unitary_svd {N M : ℕ} (K : Matrix (Fin N) (Fin N) ℂ)
    (hM : M ≤ N) (hσ : ∀ i : Fin N, i.val < M ↔ 0 < (Matrix.toEuclideanLin K).singularValues i)
    (U_mat V_mat : Matrix.unitaryGroup (Fin N) ℂ)
    (hK : K = (U_mat : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i : Fin N ↦ ((Matrix.toEuclideanLin K).singularValues i : ℂ)) *
      V_mat) :
    let U : Fin M → EuclideanSpace ℂ (Fin N) :=
      fun m ↦ WithLp.toLp 2 ((U_mat : Matrix (Fin N) (Fin N) ℂ).col (Fin.castLE hM m))
    Orthonormal ℂ U ∧
      Submodule.span ℂ (Set.range U) = LinearMap.range (Matrix.toEuclideanLin K) := by
  intro U
  have hU_eq : ∀ m : Fin M,
      U m = Matrix.UnitaryGroup.toLinearIsometryEquiv U_mat
        (EuclideanSpace.single (Fin.castLE hM m) 1) := by
    intro m
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_single]
  have hU_orth : Orthonormal ℂ U := by
    have hfun : U = (Matrix.UnitaryGroup.toLinearIsometryEquiv U_mat) ∘
        (EuclideanSpace.basisFun (Fin N) ℂ) ∘ Fin.castLE hM := by
      ext m i
      rw [hU_eq m]
      simp [EuclideanSpace.basisFun_apply]
    rw [hfun]
    exact ((EuclideanSpace.basisFun (Fin N) ℂ).orthonormal.comp _
      (Fin.castLE_injective hM)).comp_linearIsometryEquiv _
  refine ⟨hU_orth, ?_⟩
  set σ : Fin N → ℝ := fun i ↦ (Matrix.toEuclideanLin K).singularValues i
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun i ↦ (σ i : ℂ)
  have hU_apply : ∀ x : EuclideanSpace ℂ (Fin N),
      Matrix.toEuclideanLin (U_mat : Matrix (Fin N) (Fin N) ℂ) x =
        Matrix.UnitaryGroup.toLinearIsometryEquiv U_mat x := by
    intro x
    simp [Matrix.toLpLin_apply]
  have hV_surj :
      Function.Surjective (Matrix.toEuclideanLin (V_mat : Matrix (Fin N) (Fin N) ℂ)) := by
    have hV_eq : (Matrix.toEuclideanLin (V_mat : Matrix (Fin N) (Fin N) ℂ) :
        EuclideanSpace ℂ (Fin N) → EuclideanSpace ℂ (Fin N)) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv V_mat := by
      ext x i
      simp [Matrix.toLpLin_apply]
    rw [hV_eq]
    exact (Matrix.UnitaryGroup.toLinearIsometryEquiv V_mat).surjective
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    let j : Fin N := Fin.castLE hM m
    have hj_pos : 0 < σ j := (hσ j).mp m.isLt
    have hj_ne : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj_pos.ne'
    obtain ⟨x, hx⟩ := hV_surj (EuclideanSpace.single j (σ j : ℂ)⁻¹)
    refine ⟨x, ?_⟩
    have hDx : Matrix.toEuclideanLin D (EuclideanSpace.single j (σ j : ℂ)⁻¹) =
        EuclideanSpace.single j 1 := by
      ext i
      simp only [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, EuclideanSpace.single,
        PiLp.single_apply]
      split_ifs with hij
      · subst hij
        exact mul_inv_cancel₀ hj_ne
      · simp
    rw [hK, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, LinearMap.comp_apply]
    change Matrix.toEuclideanLin (U_mat : Matrix (Fin N) (Fin N) ℂ)
      (Matrix.toEuclideanLin D (Matrix.toEuclideanLin (V_mat : Matrix (Fin N) (Fin N) ℂ) x)) = U m
    rw [hx, hDx, hU_apply, hU_eq m]
  · rintro _ ⟨x, rfl⟩
    set y := Matrix.toEuclideanLin (V_mat : Matrix (Fin N) (Fin N) ℂ) x
    have hDy : Matrix.toEuclideanLin D y =
        ∑ m : Fin M, ((σ (Fin.castLE hM m) : ℂ) * y (Fin.castLE hM m)) •
          EuclideanSpace.single (Fin.castLE hM m) (1 : ℂ) := by
      ext i
      simp only [D, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, WithLp.ofLp_sum,
        Finset.sum_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      by_cases hi : i.val < M
      · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
        · simp
        · intro m _ hm
          have hne : i ≠ Fin.castLE hM m := fun h ↦ by
            have hv : m.val = i.val := congrArg Fin.val h.symm
            exact hm (Fin.ext hv)
          simp [hne]
        · simp
      · have hσ0 : σ i = 0 := by
          have hnotpos : ¬ 0 < σ i := mt (hσ i).mpr hi
          exact le_antisymm (not_lt.mp hnotpos) ((Matrix.toEuclideanLin K).singularValues_nonneg i)
        rw [hσ0, Complex.ofReal_zero, zero_mul, eq_comm]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : i ≠ Fin.castLE hM m := fun h ↦ hi (by simp [h])
        simp [hne]
    have hK_apply : Matrix.toEuclideanLin K x =
        Matrix.toEuclideanLin (U_mat : Matrix (Fin N) (Fin N) ℂ) (Matrix.toEuclideanLin D y) := by
      rw [hK, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
      rfl
    rw [hK_apply, hDy, map_sum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [map_smul, hU_apply, ← hU_eq m]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- **SVD signal-subspace decomposition.** For any `K : Matrix (Fin N) (Fin N) ℂ` and `M ≤ N` whose
positive singular values occur at indices `< M`, there exist unitary matrices `U_mat, V_mat` giving
`K = U_mat * diag(σ(K)) * V_mat` such that the first `M` columns of `U_mat` form an orthonormal
basis of `Range(K)`. -/
theorem exists_svd_signalSubspace {N M : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) (hM : M ≤ N)
    (hσ : ∀ i : Fin N, i.val < M ↔ 0 < (Matrix.toEuclideanLin K).singularValues i) :
    ∃ U_mat V_mat : Matrix.unitaryGroup (Fin N) ℂ,
      K = (U_mat : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun i : Fin N ↦ ((Matrix.toEuclideanLin K).singularValues i : ℂ)) *
        V_mat ∧
      let U : Fin M → EuclideanSpace ℂ (Fin N) :=
        fun m ↦ WithLp.toLp 2 ((U_mat : Matrix (Fin N) (Fin N) ℂ).col (Fin.castLE hM m))
      Orthonormal ℂ U ∧
      Submodule.span ℂ (Set.range U) = LinearMap.range (Matrix.toEuclideanLin K) := by
  obtain ⟨U_mat, V_mat, hK⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary K
  exact ⟨U_mat, V_mat, hK, orthonormal_and_span_cols_of_unitary_svd K hM hσ U_mat V_mat hK⟩

/-- When `U` is an orthonormal tuple spanning `Range(K)`, `noiseProj U (normalizeVec w) = 0` holds
if and only if `normalizeVec w ∈ Range(K)`. -/
theorem noiseProj_normalizeVec_eq_zero_iff_normalizeVec_mem_range {N M : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U)
    (hspan : Submodule.span ℂ (Set.range U) = LinearMap.range (Matrix.toEuclideanLin K))
    (w : EuclideanSpace ℂ (Fin N)) :
    noiseProj U (normalizeVec w) = 0 ↔
      normalizeVec w ∈ LinearMap.range (Matrix.toEuclideanLin K) := by
  rw [noiseProj_eq_zero_iff_mem_span hU, hspan]

/-- When `U` is an orthonormal tuple spanning `Range(K)` and `w ≠ 0`,
`noiseProj U (normalizeVec w) = 0` holds if and only if `w ∈ Range(K)`. -/
theorem noiseProj_normalizeVec_eq_zero_iff_mem_range {N M : ℕ}
    {K : Matrix (Fin N) (Fin N) ℂ} {U : Fin M → EuclideanSpace ℂ (Fin N)}
    (hU : Orthonormal ℂ U)
    (hspan : Submodule.span ℂ (Set.range U) = LinearMap.range (Matrix.toEuclideanLin K))
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ≠ 0) :
    noiseProj U (normalizeVec w) = 0 ↔ w ∈ LinearMap.range (Matrix.toEuclideanLin K) := by
  rw [noiseProj_normalizeVec_eq_zero_iff_normalizeVec_mem_range hU hspan, normalizeVec_def,
    ← algebraMap_smul ℂ (‖w‖⁻¹ : ℝ) w]
  have hc : algebraMap ℝ ℂ ‖w‖⁻¹ ≠ 0 :=
    (map_ne_zero (algebraMap ℝ ℂ)).mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw))
  exact (LinearMap.range (Matrix.toEuclideanLin K)).smul_mem_iff hc

/-- The multi-anomaly complex-symmetric Born scattering matrix `∑_s η_s W_s W_s^T` (using the
unconjugated transpose `W_s^T` dictated by electromagnetic reciprocity). -/
def bornScatteringMatrix {N S : ℕ} (η : Fin S → ℂ)
    (W : Fin S → EuclideanSpace ℂ (Fin N)) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ s : Fin S, η s •
    (Matrix.replicateCol (Fin 1) (fun i ↦ W s i) *
      (Matrix.replicateCol (Fin 1) (fun i ↦ W s i))ᵀ)

/-- Definitional unfolding of `bornScatteringMatrix`. -/
theorem bornScatteringMatrix_def {N S : ℕ} (η : Fin S → ℂ)
    (W : Fin S → EuclideanSpace ℂ (Fin N)) :
    bornScatteringMatrix η W =
      ∑ s : Fin S, η s •
        (Matrix.replicateCol (Fin 1) (fun i ↦ W s i) *
          (Matrix.replicateCol (Fin 1) (fun i ↦ W s i))ᵀ) := by
  rfl

@[simp, grind =]
theorem bornScatteringMatrix_apply {N S : ℕ} (η : Fin S → ℂ)
    (W : Fin S → EuclideanSpace ℂ (Fin N)) (m n : Fin N) :
    bornScatteringMatrix η W m n = ∑ s : Fin S, η s * (W s m * W s n) := by
  simp [bornScatteringMatrix_def, Matrix.sum_apply, Matrix.mul_apply]

@[simp]
theorem transpose_bornScatteringMatrix {N S : ℕ} (η : Fin S → ℂ)
    (W : Fin S → EuclideanSpace ℂ (Fin N)) :
    (bornScatteringMatrix η W)ᵀ = bornScatteringMatrix η W := by
  ext m n
  simp [mul_comm (W _ n)]

/-- Action of `bornScatteringMatrix η W` on a Euclidean vector `v`:
`K v = ∑_s (η_s * ∑_n W_s(n) v_n) • W_s`. -/
theorem toEuclideanLin_bornScatteringMatrix_apply {N S : ℕ} (η : Fin S → ℂ)
    (W : Fin S → EuclideanSpace ℂ (Fin N)) (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (bornScatteringMatrix η W) v =
      ∑ s : Fin S, (η s * ∑ n : Fin N, W s n * v n) • W s := by
  ext m
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, bornScatteringMatrix_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Entrywise complex conjugation preserves `ℂ`-linear independence of finite vector families in
`EuclideanSpace ℂ (Fin N)`. -/
private theorem linearIndependent_conjVec {N S : ℕ} {W : Fin S → EuclideanSpace ℂ (Fin N)}
    (hW : LinearIndependent ℂ W) :
    LinearIndependent ℂ (fun s : Fin S ↦ WithLp.toLp 2 (fun n ↦ star (W s n))) := by
  rw [Fintype.linearIndependent_iff] at hW ⊢
  intro c hc s
  have hW_zero : ∑ s' : Fin S, star (c s') • W s' = 0 := by
    ext n
    have hn : (∑ s' : Fin S, c s' • WithLp.toLp 2 (fun k ↦ star (W s' k))) n = 0 := by
      rw [hc]; rfl
    have hn' := congrArg star hn
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, star_sum, star_mul,
      star_star, star_zero, PiLp.zero_apply, mul_comm] using hn'
  exact star_eq_zero.mp (hW (fun s' ↦ star (c s')) hW_zero s)

/-- **Born range theorem.** When all anomaly contrasts `η_s` are nonzero and the steering vectors
`W` are linearly independent over `ℂ`, the range of `bornScatteringMatrix η W` equals
`span ℂ (range W)`. -/
theorem range_toEuclideanLin_bornScatteringMatrix {N S : ℕ} {η : Fin S → ℂ}
    {W : Fin S → EuclideanSpace ℂ (Fin N)} (hη : ∀ s : Fin S, η s ≠ 0)
    (hW : LinearIndependent ℂ W) :
    LinearMap.range (Matrix.toEuclideanLin (bornScatteringMatrix η W)) =
      Submodule.span ℂ (Set.range W) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [toEuclideanLin_bornScatteringMatrix_apply]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨s₀, rfl⟩
    let Wc : Fin S → EuclideanSpace ℂ (Fin N) :=
      fun s ↦ WithLp.toLp 2 (fun n ↦ star (W s n))
    have hWc : LinearIndependent ℂ Wc := linearIndependent_conjVec hW
    let T : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) :=
      { toFun := fun a ↦ ∑ s : Fin S, a s • Wc s
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by simp [Finset.smul_sum, smul_smul] }
    have hT_inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro a ha
      ext s
      exact Fintype.linearIndependent_iff.mp hWc a ha s
    have hT_adj_surj : Function.Surjective (LinearMap.adjoint T) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_adjoint, LinearMap.finrank_range_of_inj hT_inj]
    obtain ⟨v, hv⟩ := hT_adj_surj (EuclideanSpace.single s₀ (η s₀)⁻¹)
    have hdot : ∀ s : Fin S, ∑ n : Fin N, W s n * v n =
        if s = s₀ then (η s₀)⁻¹ else 0 := by
      intro s
      have hinner : ⟪EuclideanSpace.single s (1 : ℂ), LinearMap.adjoint T v⟫_ℂ =
          ⟪T (EuclideanSpace.single s (1 : ℂ)), v⟫_ℂ := by
        rw [LinearMap.adjoint_inner_right]
      have hTs : T (EuclideanSpace.single s (1 : ℂ)) = Wc s := by
        change ∑ s' : Fin S, (EuclideanSpace.single s (1 : ℂ)) s' • Wc s' = Wc s
        rw [Finset.sum_eq_single s]
        · simp [EuclideanSpace.single]
        · intro s' _ hs'
          simp [EuclideanSpace.single, hs'.symm]
        · simp
      rw [hv, hTs, EuclideanSpace.inner_single_left, map_one, one_mul,
        EuclideanSpace.single, PiLp.single_apply] at hinner
      calc ∑ n : Fin N, W s n * v n
          = ⟪Wc s, v⟫_ℂ := by
            simp [Wc, PiLp.inner_apply, mul_comm]
        _ = if s = s₀ then (η s₀)⁻¹ else 0 := by
            simpa [eq_comm] using hinner.symm
    refine ⟨v, ?_⟩
    rw [toEuclideanLin_bornScatteringMatrix_apply]
    simp only [hdot, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_inv_cancel₀ (hη s₀), one_smul]

/-- When all contrasts `η_s` are nonzero and `W` is linearly independent, the range of
`bornScatteringMatrix η W` has complex dimension `S`. -/
theorem finrank_range_bornScatteringMatrix {N S : ℕ} {η : Fin S → ℂ}
    {W : Fin S → EuclideanSpace ℂ (Fin N)} (hη : ∀ s : Fin S, η s ≠ 0)
    (hW : LinearIndependent ℂ W) :
    Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin (bornScatteringMatrix η W))) = S := by
  rw [range_toEuclideanLin_bornScatteringMatrix hη hW, finrank_span_eq_card hW, Fintype.card_fin]

/-- When all contrasts `η_s` are nonzero and `W` is linearly independent, the number of nonzero
singular values of `bornScatteringMatrix η W` equals the number of anomalies `S`. -/
theorem card_support_singularValues_bornScatteringMatrix {N S : ℕ} {η : Fin S → ℂ}
    {W : Fin S → EuclideanSpace ℂ (Fin N)} (hη : ∀ s : Fin S, η s ≠ 0)
    (hW : LinearIndependent ℂ W) :
    (Matrix.toEuclideanLin (bornScatteringMatrix η W)).singularValues.support.card = S := by
  rw [LinearMap.card_support_singularValues, finrank_range_bornScatteringMatrix hη hW]

/-- Under linear independence of `wOf ∘ rStar` and of every extended tuple
`Fin.snoc (wOf ∘ rStar) (wOf r)` for `r ∉ Set.range rStar`, every steering vector `wOf r` is
nonzero. -/
theorem steering_ne_zero_of_linearIndependent_snoc {α : Type*} {N S : ℕ}
    {wOf : α → EuclideanSpace ℂ (Fin N)} {rStar : Fin S → α}
    (hLI : LinearIndependent ℂ (wOf ∘ rStar))
    (hExt : ∀ r : α, r ∉ Set.range rStar →
      LinearIndependent ℂ (Fin.snoc (wOf ∘ rStar) (wOf r)))
    (r : α) : wOf r ≠ 0 := by
  by_cases hr : r ∈ Set.range rStar
  · rcases hr with ⟨s, rfl⟩
    exact hLI.ne_zero s
  · simpa using (hExt r hr).ne_zero (Fin.last S)

/-- **Kirsch–Ammari–Kang location characterization for traditional MUSIC.** Suppose all contrasts
`η_s` are nonzero, `wOf ∘ rStar` is linearly independent, and for every `r ∉ Set.range rStar` the
extended tuple `Fin.snoc (wOf ∘ rStar) (wOf r)` is linearly independent. Then for every test point
`r : α`, `wOf r ≠ 0` and `normalizeVec (wOf r)` belongs to the range of
`bornScatteringMatrix η (wOf ∘ rStar)` if and only if `r ∈ Set.range rStar`. -/
theorem normalizeVec_mem_range_bornScatteringMatrix_iff {α : Type*} {N S : ℕ}
    {η : Fin S → ℂ} (hη : ∀ s : Fin S, η s ≠ 0)
    {wOf : α → EuclideanSpace ℂ (Fin N)} {rStar : Fin S → α}
    (hLI : LinearIndependent ℂ (wOf ∘ rStar))
    (hExt : ∀ r : α, r ∉ Set.range rStar →
      LinearIndependent ℂ (Fin.snoc (wOf ∘ rStar) (wOf r)))
    (r : α) :
    wOf r ≠ 0 ∧
      (normalizeVec (wOf r) ∈
        LinearMap.range (Matrix.toEuclideanLin (bornScatteringMatrix η (wOf ∘ rStar))) ↔
        r ∈ Set.range rStar) := by
  have hw_ne : wOf r ≠ 0 := steering_ne_zero_of_linearIndependent_snoc hLI hExt r
  refine ⟨hw_ne, ?_⟩
  rw [range_toEuclideanLin_bornScatteringMatrix hη hLI, normalizeVec_def,
    ← algebraMap_smul ℂ (‖wOf r‖⁻¹ : ℝ) (wOf r)]
  have hc : algebraMap ℝ ℂ ‖wOf r‖⁻¹ ≠ 0 :=
    (map_ne_zero (algebraMap ℝ ℂ)).mpr (inv_ne_zero (norm_ne_zero_iff.mpr hw_ne))
  rw [(Submodule.span ℂ (Set.range (wOf ∘ rStar))).smul_mem_iff hc]
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · by_contra hr
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨c, hc_sum⟩
    have hrel : ∑ i : Fin (S + 1),
        (@Fin.snoc S (fun _ ↦ ℂ) c (-1) i) •
          (@Fin.snoc S (fun _ ↦ EuclideanSpace ℂ (Fin N)) (wOf ∘ rStar) (wOf r) i) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
      simpa only [Function.comp_apply, add_neg_eq_zero] using hc_sum
    have hlast : @Fin.snoc S (fun _ ↦ ℂ) c (-1) (Fin.last S) = 0 :=
      Fintype.linearIndependent_iff.mp (hExt r hr) _ hrel (Fin.last S)
    simp at hlast
  · rintro ⟨s, rfl⟩
    exact Submodule.subset_span ⟨s, rfl⟩

/-- Noise-projection form of the Kirsch–Ammari–Kang location characterization: for any orthonormal
basis `U` of `Range(bornScatteringMatrix η (wOf ∘ rStar))`, `noiseProj U (normalizeVec (wOf r)) = 0`
if and only if `r ∈ Set.range rStar`. -/
theorem noiseProj_normalizeVec_bornScatteringMatrix_eq_zero_iff {α : Type*} {N S M : ℕ}
    {η : Fin S → ℂ} (hη : ∀ s : Fin S, η s ≠ 0)
    {wOf : α → EuclideanSpace ℂ (Fin N)} {rStar : Fin S → α}
    (hLI : LinearIndependent ℂ (wOf ∘ rStar))
    (hExt : ∀ r : α, r ∉ Set.range rStar →
      LinearIndependent ℂ (Fin.snoc (wOf ∘ rStar) (wOf r)))
    {U : Fin M → EuclideanSpace ℂ (Fin N)} (hU : Orthonormal ℂ U)
    (hspan : Submodule.span ℂ (Set.range U) =
      LinearMap.range (Matrix.toEuclideanLin (bornScatteringMatrix η (wOf ∘ rStar))))
    (r : α) :
    noiseProj U (normalizeVec (wOf r)) = 0 ↔ r ∈ Set.range rStar := by
  rw [noiseProj_normalizeVec_eq_zero_iff_normalizeVec_mem_range hU hspan]
  exact (normalizeVec_mem_range_bornScatteringMatrix_iff hη hLI hExt r).2

end SVDSignalSubspaceAndBornRange

/-! ### 3. Zero-diagonal scattering matrices and the single-anomaly far-field SVD -/

section ZeroDiagScatteringMatrix

/-- Zero-diagonal truncation `D_{i,j} = 0` for `i = j` and `D_{i,j} = K_{i,j}` for `i ≠ j` of an
`N × N` complex scattering matrix `K`. -/
def zeroDiagMat {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else K i j

/-- Definitional unfolding of `zeroDiagMat`. -/
theorem zeroDiagMat_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) :
    zeroDiagMat K = Matrix.of fun i j ↦ if i = j then 0 else K i j := by
  rfl

@[simp, grind =]
theorem zeroDiagMat_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    zeroDiagMat K i j = if i = j then 0 else K i j := by
  rfl

@[simp]
theorem zeroDiagMat_diag {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) :
    (zeroDiagMat K).diag = 0 := by
  ext i
  simp

/-- Off-diagonal entries of `zeroDiagMat K` coincide with those of `K`. -/
theorem zeroDiagMat_of_ne {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) {i j : Fin N} (h : i ≠ j) :
    zeroDiagMat K i j = K i j := by
  simp [h]

/-- Single-anomaly far-field zero-diagonal scattering matrix with off-diagonal entries
`α * w_m * w_n` (`m ≠ n`) and zero diagonal. -/
def unitPhaseZeroDiagMat {N : ℕ} (α : ℂ) (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  zeroDiagMat (Matrix.of fun m n ↦ α * w m * w n)

/-- Definitional unfolding of `unitPhaseZeroDiagMat`. -/
theorem unitPhaseZeroDiagMat_def {N : ℕ} (α : ℂ) (w : Fin N → ℂ) :
    unitPhaseZeroDiagMat α w = zeroDiagMat (Matrix.of fun m n ↦ α * w m * w n) := by
  rfl

@[simp, grind =]
theorem unitPhaseZeroDiagMat_apply {N : ℕ} (α : ℂ) (w : Fin N → ℂ) (m n : Fin N) :
    unitPhaseZeroDiagMat α w m n = if m = n then 0 else α * w m * w n := by
  simp [unitPhaseZeroDiagMat_def]

/-- Normalized far-field steering vector `n ↦ (√N)⁻¹ * w_n` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def unitPhaseSteeringVec {N : ℕ} (w : Fin N → ℂ) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * w n)

/-- Definitional unfolding of `unitPhaseSteeringVec`. -/
theorem unitPhaseSteeringVec_def {N : ℕ} (w : Fin N → ℂ) :
    unitPhaseSteeringVec w = WithLp.toLp 2 (fun n ↦ ((Real.sqrt N : ℝ) : ℂ)⁻¹ * w n) := by
  rfl

@[simp, grind =]
theorem unitPhaseSteeringVec_apply {N : ℕ} (w : Fin N → ℂ) (n : Fin N) :
    unitPhaseSteeringVec w n = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * w n := by
  rfl

@[simp]
theorem norm_unitPhaseSteeringVec {N : ℕ} {w : Fin N → ℂ} (hN : 1 ≤ N)
    (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    ‖unitPhaseSteeringVec w‖ = 1 := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsq : ‖unitPhaseSteeringVec w‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ n : Fin N, ‖unitPhaseSteeringVec w n‖ ^ 2 = (N : ℝ)⁻¹ := by
      intro n
      rw [unitPhaseSteeringVec_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hw n, mul_one, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hN_pos.ne', one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- A single unit vector indexed by `Fin 1` forms an orthonormal tuple. -/
private theorem orthonormal_fin_one_of_norm_eq_one {N : ℕ} {u : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) :
    Orthonormal ℂ (fun _ : Fin 1 ↦ u) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hij : i = j := Subsingleton.elim i j
  simp [hij, inner_self_eq_norm_sq_to_K, hu]

/-- **Target Gram decomposition of `unitPhaseZeroDiagMat`.** For `1 ≤ N` and unit-modulus phases
`‖w n‖ = 1`, the target Gram operator `D * Dᴴ` decomposes orthogonally along `u =
unitPhaseSteeringVec w` and `noiseProj (fun _ ↦ u)` with eigenvalues `(‖α‖ (N - 1))²` and `‖α‖²`. -/
theorem toEuclideanLin_unitPhaseZeroDiagMat_mul_conjTranspose {N : ℕ} (hN : 1 ≤ N)
    (α : ℂ) {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1)
    (v : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin
        (unitPhaseZeroDiagMat α w * (unitPhaseZeroDiagMat α w)ᴴ) v =
      ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) •
          (⟪unitPhaseSteeringVec w, v⟫_ℂ • unitPhaseSteeringVec w) +
        (‖α‖ ^ 2 : ℂ) • noiseProj (fun _ : Fin 1 ↦ unitPhaseSteeringVec w) v := by
  set D := unitPhaseZeroDiagMat α w
  set u := unitPhaseSteeringVec w
  set S : ℂ := ∑ k : Fin N, star (w k) * v k
  have hw_mul : ∀ n : Fin N, w n * star (w n) = 1 := by
    intro n
    rw [RCLike.star_def, Complex.mul_conj', hw n, Complex.ofReal_one, one_pow]
  have hα_mul : α * star α = (‖α‖ ^ 2 : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj']
  have hDh : ∀ n : Fin N, (Dᴴ *ᵥ v.ofLp) n = star α * star (w n) * (S - star (w n) * v n) := by
    intro n
    simp only [D, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      unitPhaseZeroDiagMat_apply]
    have hsum : ∑ k : Fin N, star (if k = n then (0 : ℂ) else α * w k * w n) * v k =
        ∑ k : Fin N, (if k = n then (0 : ℂ) else star α * star (w n) * (star (w k) * v k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hkn
      · simp
      · simp only [star_mul]
        ring
    rw [hsum]
    have hsub : S - star (w n) * v n =
        ∑ k : Fin N, if k = n then (0 : ℂ) else star (w k) * v k := by
      have hsplit : S = (∑ k : Fin N, if k = n then star (w k) * v k else 0) +
          ∑ k : Fin N, if k = n then 0 else star (w k) * v k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp
      rw [hsplit]
      simp
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have hinner_u : ⟪u, v⟫_ℂ = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * S := by
    simp only [u, S, PiLp.inner_apply, RCLike.inner_apply', unitPhaseSteeringVec_apply, map_mul,
      map_inv₀, Complex.conj_ofReal, RCLike.star_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hN_ne : (N : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hsqrt_sq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = (N : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  ext m
  have hlhs : (Matrix.toEuclideanLin (D * Dᴴ) v) m =
      (‖α‖ ^ 2 : ℂ) * (((N : ℂ) - 2) * (S * w m) + v m) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    change ∑ n : Fin N, D m n * (Dᴴ *ᵥ v.ofLp) n = _
    have hstep1 : ∑ n : Fin N, D m n * (Dᴴ *ᵥ v.ofLp) n =
        ∑ n : Fin N, if m = n then (0 : ℂ)
          else (‖α‖ ^ 2 : ℂ) * w m * (S - star (w n) * v n) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hDh n]
      simp only [D, unitPhaseZeroDiagMat_apply]
      split_ifs with hmn
      · simp
      · calc α * w m * w n * (star α * star (w n) * (S - star (w n) * v n))
            = (α * star α) * (w n * star (w n)) * w m * (S - star (w n) * v n) := by ring
          _ = (‖α‖ ^ 2 : ℂ) * w m * (S - star (w n) * v n) := by
            rw [hα_mul, hw_mul n, mul_one]
    rw [hstep1]
    have hstep2 : (∑ n : Fin N, if m = n then (0 : ℂ)
        else (‖α‖ ^ 2 : ℂ) * w m * (S - star (w n) * v n)) =
        (‖α‖ ^ 2 : ℂ) * w m * ∑ n : Fin N, if m = n then (0 : ℂ) else (S - star (w n) * v n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      split_ifs <;> simp
    rw [hstep2]
    have hstep3 : (∑ n : Fin N, if m = n then (0 : ℂ) else (S - star (w n) * v n)) =
        ((N : ℂ) - 2) * S + star (w m) * v m := by
      have htot : (∑ n : Fin N, (S - star (w n) * v n)) =
          (∑ n : Fin N, if m = n then S - star (w n) * v n else 0) +
            ∑ n : Fin N, if m = n then 0 else S - star (w n) * v n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        split_ifs <;> simp
      have htot_eval : (∑ n : Fin N, (S - star (w n) * v n)) = (N : ℂ) * S - S := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hdiag : (∑ n : Fin N, if m = n then S - star (w n) * v n else 0) =
          S - star (w m) * v m := by
        simp
      rw [htot_eval, hdiag] at htot
      linear_combination -htot
    rw [hstep3]
    calc (‖α‖ ^ 2 : ℂ) * w m * (((N : ℂ) - 2) * S + star (w m) * v m)
        = (‖α‖ ^ 2 : ℂ) * (((N : ℂ) - 2) * (S * w m) + (w m * star (w m)) * v m) := by ring
      _ = (‖α‖ ^ 2 : ℂ) * (((N : ℂ) - 2) * (S * w m) + v m) := by rw [hw_mul m, one_mul]
  rw [hlhs]
  have hu_prod : ⟪u, v⟫_ℂ * u m = (N : ℂ)⁻¹ * (S * w m) := by
    rw [hinner_u, unitPhaseSteeringVec_apply]
    calc ((Real.sqrt N : ℝ) : ℂ)⁻¹ * S * (((Real.sqrt N : ℝ) : ℂ)⁻¹ * w m)
        = (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹) * (S * w m) := by ring
      _ = (N : ℂ)⁻¹ * (S * w m) := by rw [hsqrt_sq]
  have hSw : S * w m = (N : ℂ) * (⟪u, v⟫_ℂ * u m) := by
    rw [hu_prod, mul_inv_cancel_left₀ hN_ne]
  simp only [noiseProj_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hSw]
  push_cast
  ring

/-- One-sided Weyl bound `(toEuclideanLin A).singularValues i - (toEuclideanLin B).singularValues i
≤ ‖toEuclideanCLM (A - B)‖`. -/
private theorem singularValues_sub_le_opNorm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (i : Fin N) :
    (Matrix.toEuclideanLin A).singularValues i - (Matrix.toEuclideanLin B).singularValues i ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
  let LA := Matrix.toEuclideanLin A
  let LB := Matrix.toEuclideanLin B
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  let k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) := Fin.cast hfin.symm i
  set V := LA.rightSingularBasis.spanIndices ↑(Finset.Iic k)
  set W := LB.rightSingularBasis.spanIndices ↑(Finset.Ici k)
  have hVdim : Module.finrank ℂ V = (i : ℕ) + 1 := by
    rw [LA.rightSingularBasis.finrank_spanIndices, Fin.card_Iic]
    rfl
  have hWdim : Module.finrank ℂ W = N - (i : ℕ) := by
    rw [LB.rightSingularBasis.finrank_spanIndices, Fin.card_Ici]
    change Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) - (i : ℕ) = N - (i : ℕ)
    rw [hfin]
  have hinf : V ⊓ W ≠ ⊥ := by
    apply Submodule.inf_ne_bot_of_finrank_lt
    have hi : (i : ℕ) < N := i.isLt
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hxV, hxW⟩ := Submodule.mem_inf.mp hx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hA_low : LA.singularValues i * ‖x‖ ≤ ‖LA x‖ := by
    refine LA.singularValues_mul_norm_le_norm_apply ?_
    have hset : (↑(Finset.Iic k) : Set (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))))) =
        {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) | (j : ℕ) ≤ i} := by
      ext j
      simp [k, Fin.le_def]
    rwa [← hset]
  have hB_up : ‖LB x‖ ≤ LB.singularValues i * ‖x‖ := by
    refine LB.norm_apply_le_singularValues_mul_norm ?_
    have hset : (↑(Finset.Ici k) : Set (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))))) =
        {j : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin N))) | (i : ℕ) ≤ j} := by
      ext j
      simp [k, Fin.le_def]
    rwa [← hset]
  have hdiff : ‖LA x‖ - ‖LB x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ * ‖x‖ := by
    calc ‖LA x‖ - ‖LB x‖
        ≤ ‖LA x - LB x‖ := norm_sub_norm_le _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B) x‖ := by
        rw [map_sub, sub_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ * ‖x‖ :=
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)).le_opNorm x
  have hmul : (LA.singularValues i - LB.singularValues i) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ * ‖x‖ := by
    nlinarith
  exact le_of_mul_le_mul_right hmul hx_pos

/-- **Weyl singular-value perturbation inequality.** Every singular value of `A` and `B` differs by
at most the Euclidean operator norm `‖Matrix.toEuclideanCLM (A - B)‖`. -/
theorem abs_singularValues_sub_le_opNorm {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    |(Matrix.toEuclideanLin A).singularValues i - (Matrix.toEuclideanLin B).singularValues i| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
  rw [abs_le]
  refine ⟨?_, singularValues_sub_le_opNorm A B i⟩
  have hBA := singularValues_sub_le_opNorm B A i
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (B - A)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A - B)‖ := by
    rw [← neg_sub A B, map_neg, norm_neg]
  linarith

/-- Squared singular values of `unitPhaseZeroDiagMat α w` for `2 ≤ N` and unit-modulus `w`. -/
private theorem sq_singularValues_unitPhaseZeroDiagMat {N : ℕ} (hN : 2 ≤ N) (α : ℂ)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) (k : Fin N) :
    (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues k ^ 2 =
      if k.val = 0 then (‖α‖ * ((N : ℝ) - 1)) ^ 2 else ‖α‖ ^ 2 := by
  have hN1 : 1 ≤ N := by omega
  set D := unitPhaseZeroDiagMat α w
  set u := unitPhaseSteeringVec w
  have hu : ‖u‖ = 1 := norm_unitPhaseSteeringVec hN1 hw
  let i0 : Fin N := ⟨0, by omega⟩
  let u0 : Fin N → EuclideanSpace ℂ (Fin N) := fun _ ↦ u
  let s : Set (Fin N) := {i0}
  have hs_orth : Orthonormal ℂ (s.domRestrict u0) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (by rw [i.2, j.2])
    simp [u0, hij, inner_self_eq_norm_sq_to_K, hu]
  obtain ⟨e, he0⟩ := hs_orth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have he_i0 : e i0 = u := he0 i0 rfl
  let μ : Fin N → ℝ := fun j ↦ if j.val = 0 then (‖α‖ * ((N : ℝ) - 1)) ^ 2 else ‖α‖ ^ 2
  have hμ_anti : Antitone μ := by
    intro j₁ j₂ hj
    simp only [μ]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      have : j₁.val ≤ j₂.val := hj
      omega
    · have hN_ge : (1 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hle : ‖α‖ ≤ ‖α‖ * ((N : ℝ) - 1) := le_mul_of_one_le_right (norm_nonneg α) hN_ge
      exact pow_le_pow_left₀ (norm_nonneg α) hle 2
    · exact le_rfl
  let A := Matrix.toEuclideanLin Dᴴ
  have hA_gram : ∀ j : Fin N, (LinearMap.adjoint A ∘ₗ A) (e j) = (μ j : ℂ) • e j := by
    intro j
    have hcomp : LinearMap.adjoint A ∘ₗ A = Matrix.toEuclideanLin (D * Dᴴ) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_conjTranspose,
        Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [hcomp, toEuclideanLin_unitPhaseZeroDiagMat_mul_conjTranspose hN1 α hw (e j)]
    by_cases hj0 : j = i0
    · subst hj0
      have h_orth1 : Orthonormal ℂ (fun _ : Fin 1 ↦ u) := orthonormal_fin_one_of_norm_eq_one hu
      have hproj0 : noiseProj (fun _ : Fin 1 ↦ u) u = 0 :=
        noiseProj_apply_self h_orth1 0
      change ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • (⟪u, e i0⟫_ℂ • u) +
        (‖α‖ ^ 2 : ℂ) • noiseProj (fun _ : Fin 1 ↦ u) (e i0) = (μ i0 : ℂ) • e i0
      rw [he_i0, inner_self_eq_norm_sq_to_K, hu, hproj0]
      simp [μ, i0]
    · have hj_val : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hinner0 : ⟪u, e j⟫_ℂ = 0 := by
        rw [← he_i0]
        exact e.orthonormal.2 (Ne.symm hj0)
      have hproj_ej : noiseProj (fun _ : Fin 1 ↦ u) (e j) = e j := by
        rw [noiseProj_apply]
        simp [hinner0]
      change ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • (⟪u, e j⟫_ℂ • u) +
        (‖α‖ ^ 2 : ℂ) • noiseProj (fun _ : Fin 1 ↦ u) (e j) = (μ j : ℂ) • e j
      rw [hinner0, zero_smul, smul_zero, zero_add, hproj_ej]
      simp [μ, hj_val]
  have hσ_eq : (Matrix.toEuclideanLin D).singularValues = A.singularValues := by
    rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hσ_eq]
  exact A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti hA_gram k

/-- **Top singular value of `unitPhaseZeroDiagMat`.** For `2 ≤ N` and unit-modulus phases `w`,
`(toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues 0 = ‖α‖ * (N - 1)`. -/
theorem singularValues_unitPhaseZeroDiagMat_zero {N : ℕ} (hN : 2 ≤ N) (α : ℂ)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues 0 =
      ‖α‖ * ((N : ℝ) - 1) := by
  set L := Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)
  let k0 : Fin N := ⟨0, by omega⟩
  have hsq : L.singularValues 0 ^ 2 = (‖α‖ * ((N : ℝ) - 1)) ^ 2 := by
    simpa only [L, k0, ↓reduceIte] using sq_singularValues_unitPhaseZeroDiagMat hN α hw k0
  have hnonneg_rhs : 0 ≤ ‖α‖ * ((N : ℝ) - 1) := by
    refine mul_nonneg (norm_nonneg α) ?_
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact (sq_eq_sq₀ (L.singularValues_nonneg 0) hnonneg_rhs).mp hsq

/-- **Remaining singular values of `unitPhaseZeroDiagMat`.** For `2 ≤ N`, unit-modulus phases `w`,
and every index `i : Fin N` with `0 < i.val`,
`(toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues i = ‖α‖`. -/
theorem singularValues_unitPhaseZeroDiagMat_of_pos {N : ℕ} (hN : 2 ≤ N) (α : ℂ)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) (i : Fin N) (hi : 0 < i.val) :
    (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues i = ‖α‖ := by
  set L := Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)
  have hsq : L.singularValues i ^ 2 = ‖α‖ ^ 2 := by
    simpa only [L, hi.ne', ↓reduceIte] using sq_singularValues_unitPhaseZeroDiagMat hN α hw i
  exact (sq_eq_sq₀ (L.singularValues_nonneg i) (norm_nonneg α)).mp hsq

/-- **Strict singular-value gap for `3 ≤ N`.** When `3 ≤ N`, `α ≠ 0`, and `‖w n‖ = 1`, the top
singular value `‖α‖ * (N - 1)` strictly exceeds the second singular value `‖α‖`. -/
theorem singularValues_unitPhaseZeroDiagMat_one_lt_zero {N : ℕ} (hN : 3 ≤ N)
    {α : ℂ} (hα : α ≠ 0) {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues 1 <
      (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues 0 := by
  have hN2 : 2 ≤ N := by omega
  let i1 : Fin N := ⟨1, by omega⟩
  have h0 := singularValues_unitPhaseZeroDiagMat_zero hN2 α hw
  have h1 : (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)).singularValues 1 = ‖α‖ :=
    singularValues_unitPhaseZeroDiagMat_of_pos hN2 α hw i1 Nat.one_pos
  rw [h0, h1]
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hN_gt : (1 : ℝ) < (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact lt_mul_of_one_lt_right hα_pos hN_gt

private theorem injective_toEuclideanLin_unitPhaseZeroDiagMat {N : ℕ} (hN : 2 ≤ N)
    {α : ℂ} (hα : α ≠ 0) {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    Function.Injective (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)) := by
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin
  rw [LinearMap.injective_iff_forall_lt_finrank_singularValues_pos, hfin]
  intro i hi
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · rw [singularValues_unitPhaseZeroDiagMat_zero hN α hw]
    refine mul_pos hα_pos ?_
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  · exact (singularValues_unitPhaseZeroDiagMat_of_pos hN α hw ⟨i, hi⟩ hi_pos).symm ▸ hα_pos

/-- **Full-rank / invertibility of `unitPhaseZeroDiagMat`.** For `2 ≤ N`, `α ≠ 0`, and unit-modulus
phases `w`, `(unitPhaseZeroDiagMat α w).det` is a unit in `ℂ`. -/
theorem isUnit_det_unitPhaseZeroDiagMat {N : ℕ} (hN : 2 ≤ N) {α : ℂ} (hα : α ≠ 0)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    IsUnit (unitPhaseZeroDiagMat α w).det := by
  have hinj := injective_toEuclideanLin_unitPhaseZeroDiagMat hN hα hw
  have hsurj := LinearMap.surjective_of_injective hinj
  rw [← LinearMap.det_toLpLin 2 (unitPhaseZeroDiagMat α w)]
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).isUnit_det'

/-- **Full range of `unitPhaseZeroDiagMat`.** For `2 ≤ N`, `α ≠ 0`, and unit-modulus phases `w`,
`Range(unitPhaseZeroDiagMat α w) = ⊤` (all of `ℂ^N`). -/
theorem range_toEuclideanLin_unitPhaseZeroDiagMat {N : ℕ} (hN : 2 ≤ N) {α : ℂ} (hα : α ≠ 0)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    LinearMap.range (Matrix.toEuclideanLin (unitPhaseZeroDiagMat α w)) = ⊤ :=
  LinearMap.range_eq_top.mpr
    (LinearMap.surjective_of_injective (injective_toEuclideanLin_unitPhaseZeroDiagMat hN hα hw))

/-- **Uniqueness of the dominant 1D left-singular noise projector.** For `3 ≤ N`, `α ≠ 0`, and
unit-modulus phases `w`, any unit eigenvector `u₁` of `D * Dᴴ` for the top squared singular value
`(‖α‖ * (N - 1))²` defines the exact same noise-subspace projection as `unitPhaseSteeringVec w`. -/
theorem noiseProj_eq_of_unitPhaseZeroDiagMat_top_eigenvector {N : ℕ} (hN : 3 ≤ N)
    {α : ℂ} (hα : α ≠ 0) {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1)
    {u₁ : EuclideanSpace ℂ (Fin N)} (hu₁ : ‖u₁‖ = 1)
    (heig : Matrix.toEuclideanLin
      (unitPhaseZeroDiagMat α w * (unitPhaseZeroDiagMat α w)ᴴ) u₁ =
      ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • u₁) :
    noiseProj (fun _ : Fin 1 ↦ u₁) = noiseProj (fun _ : Fin 1 ↦ unitPhaseSteeringVec w) := by
  have hN1 : 1 ≤ N := by omega
  set u := unitPhaseSteeringVec w
  have hu : ‖u‖ = 1 := norm_unitPhaseSteeringVec hN1 hw
  set Q₀ := noiseProj (fun _ : Fin 1 ↦ u)
  have hdecomp : u₁ = ⟪u, u₁⟫_ℂ • u + Q₀ u₁ := by
    rw [noiseProj_apply]
    simp
  have hgram := toEuclideanLin_unitPhaseZeroDiagMat_mul_conjTranspose hN1 α hw u₁
  rw [heig] at hgram
  have hdiff_zero : (((‖α‖ * ((N : ℝ) - 1)) ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ) • Q₀ u₁ = 0 := by
    have h1 : ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • u₁ =
        ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • (⟪u, u₁⟫_ℂ • u) +
          ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • Q₀ u₁ := by
      conv_lhs => rw [hdecomp]
      rw [smul_add]
    rw [h1] at hgram
    have h2 : ((‖α‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • Q₀ u₁ = (‖α‖ ^ 2 : ℂ) • Q₀ u₁ :=
      add_left_cancel hgram
    rw [Complex.ofReal_sub, sub_smul]
    push_cast
    exact sub_eq_zero.mpr h2
  have hgap_pos : 0 < (‖α‖ * ((N : ℝ) - 1)) ^ 2 - ‖α‖ ^ 2 := by
    have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have hN_gt : (1 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hlt : ‖α‖ < ‖α‖ * ((N : ℝ) - 1) := lt_mul_of_one_lt_right hα_pos hN_gt
    nlinarith
  have hQ₀_zero : Q₀ u₁ = 0 :=
    (smul_eq_zero.mp hdiff_zero).resolve_left (Complex.ofReal_ne_zero.mpr hgap_pos.ne')
  have hu₁_col : u₁ = ⟪u, u₁⟫_ℂ • u := by
    conv_lhs => rw [hdecomp]
    rw [hQ₀_zero, add_zero]
  set c := ⟪u, u₁⟫_ℂ
  have hc_norm : ‖c‖ = 1 := by
    have hnorm := congrArg norm hu₁_col
    rw [hu₁, norm_smul, hu, mul_one] at hnorm
    exact hnorm.symm
  have hc_conj : star c * c = 1 := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj', hc_norm, Complex.ofReal_one, one_pow]
  ext v i
  rw [noiseProj_apply, noiseProj_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hrank : ⟪u₁, v⟫_ℂ • u₁ = ⟪u, v⟫_ℂ • u := by
    rw [hu₁_col, inner_smul_left, smul_smul]
    have hscalar : (starRingEnd ℂ) c * ⟪u, v⟫_ℂ * c = ⟪u, v⟫_ℂ := by
      calc (starRingEnd ℂ) c * ⟪u, v⟫_ℂ * c
          = (star c * c) * ⟪u, v⟫_ℂ := by rw [RCLike.star_def]; ring
        _ = ⟪u, v⟫_ℂ := by rw [hc_conj, one_mul]
    rw [hscalar]
  rw [hrank]

/-- Operator-norm bound comparing two rank-one noise-subspace projections associated with unit
vectors `u₁'` and `u`: `‖noiseProj (fun _ ↦ u₁') - noiseProj (fun _ ↦ u)‖ ≤ 4 * ‖Q₀ u₁'‖`. -/
private theorem norm_noiseProj_sub_le_four_mul_norm_noiseProj {N : ℕ}
    {u u₁' : EuclideanSpace ℂ (Fin N)} (hu : ‖u‖ = 1) (hu₁' : ‖u₁'‖ = 1) :
    ‖noiseProj (fun _ : Fin 1 ↦ u₁') - noiseProj (fun _ : Fin 1 ↦ u)‖ ≤
      4 * ‖noiseProj (fun _ : Fin 1 ↦ u) u₁'‖ := by
  set Q₀ := noiseProj (fun _ : Fin 1 ↦ u)
  set q := Q₀ u₁'
  set c := ⟪u, u₁'⟫_ℂ
  have hU_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ u) := orthonormal_fin_one_of_norm_eq_one hu
  have hq_le_one : ‖q‖ ≤ 1 := (norm_noiseProj_le hU_orth u₁').trans_eq hu₁'
  have hc_le_one : ‖c‖ ≤ 1 := by
    calc ‖c‖ ≤ ‖u‖ * ‖u₁'‖ := norm_inner_le_norm u u₁'
      _ = 1 := by rw [hu, hu₁', mul_one]
  have hpyth : ‖q‖ ^ 2 = 1 - ‖c‖ ^ 2 := by
    have h := norm_sq_noiseProj hU_orth u₁'
    simpa only [Q₀, q, c, hu₁', one_pow, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] using h
  have hdecomp : u₁' = c • u + q := by
    simp [q, Q₀, c, noiseProj_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have happly : (noiseProj (fun _ : Fin 1 ↦ u₁') - Q₀) v =
      ⟪u, v⟫_ℂ • u - ⟪u₁', v⟫_ℂ • u₁' := by
    simp [Q₀, noiseProj_apply]
  have hexp : ⟪u, v⟫_ℂ • u - ⟪u₁', v⟫_ℂ • u₁' =
      (((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u -
        (c * ⟪q, v⟫_ℂ) • u - (star c * ⟪u, v⟫_ℂ) • q - ⟪q, v⟫_ℂ • q := by
    have hcc : star c * c = (‖c‖ ^ 2 : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj']
    rw [hdecomp, inner_add_left, inner_smul_left, ← RCLike.star_def]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    linear_combination -⟪u, v⟫_ℂ * (u i) * hcc
  rw [happly, hexp]
  have h1 : ‖(((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u‖ ≤ ‖q‖ * ‖v‖ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hpyth,
      abs_of_nonneg (sq_nonneg ‖q‖), hu, mul_one]
    have hq_sq : ‖q‖ ^ 2 ≤ ‖q‖ := by nlinarith [norm_nonneg q]
    calc ‖q‖ ^ 2 * ‖⟪u, v⟫_ℂ‖
        ≤ ‖q‖ * (‖u‖ * ‖v‖) :=
          mul_le_mul hq_sq (norm_inner_le_norm u v) (norm_nonneg _) (norm_nonneg q)
      _ = ‖q‖ * ‖v‖ := by rw [hu, one_mul]
  have h2 : ‖(c * ⟪q, v⟫_ℂ) • u‖ ≤ ‖q‖ * ‖v‖ := by
    rw [norm_smul, norm_mul, hu, mul_one]
    calc ‖c‖ * ‖⟪q, v⟫_ℂ‖
        ≤ 1 * (‖q‖ * ‖v‖) :=
          mul_le_mul hc_le_one (norm_inner_le_norm q v) (norm_nonneg _) zero_le_one
      _ = ‖q‖ * ‖v‖ := one_mul _
  have h3 : ‖(star c * ⟪u, v⟫_ℂ) • q‖ ≤ ‖q‖ * ‖v‖ := by
    rw [norm_smul, norm_mul, norm_star]
    have huv : ‖c‖ * ‖⟪u, v⟫_ℂ‖ ≤ ‖v‖ := by
      calc ‖c‖ * ‖⟪u, v⟫_ℂ‖
          ≤ 1 * (‖u‖ * ‖v‖) :=
            mul_le_mul hc_le_one (norm_inner_le_norm u v) (norm_nonneg _) zero_le_one
        _ = ‖v‖ := by rw [hu, one_mul, one_mul]
    calc ‖c‖ * ‖⟪u, v⟫_ℂ‖ * ‖q‖
        ≤ ‖v‖ * ‖q‖ := mul_le_mul_of_nonneg_right huv (norm_nonneg q)
      _ = ‖q‖ * ‖v‖ := mul_comm _ _
  have h4 : ‖⟪q, v⟫_ℂ • q‖ ≤ ‖q‖ * ‖v‖ := by
    rw [norm_smul]
    calc ‖⟪q, v⟫_ℂ‖ * ‖q‖
        ≤ (‖q‖ * ‖v‖) * 1 :=
          mul_le_mul (norm_inner_le_norm q v) hq_le_one (norm_nonneg q)
            (mul_nonneg (norm_nonneg q) (norm_nonneg v))
      _ = ‖q‖ * ‖v‖ := mul_one _
  calc ‖(((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u -
          (c * ⟪q, v⟫_ℂ) • u - (star c * ⟪u, v⟫_ℂ) • q - ⟪q, v⟫_ℂ • q‖
      ≤ ‖(((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u -
          (c * ⟪q, v⟫_ℂ) • u - (star c * ⟪u, v⟫_ℂ) • q‖ + ‖⟪q, v⟫_ℂ • q‖ := norm_sub_le _ _
    _ ≤ ‖(((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u - (c * ⟪q, v⟫_ℂ) • u‖ +
          ‖(star c * ⟪u, v⟫_ℂ) • q‖ + ‖⟪q, v⟫_ℂ • q‖ := by
        linarith [norm_sub_le ((((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u - (c * ⟪q, v⟫_ℂ) • u)
          ((star c * ⟪u, v⟫_ℂ) • q)]
    _ ≤ ‖(((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u‖ + ‖(c * ⟪q, v⟫_ℂ) • u‖ +
          ‖(star c * ⟪u, v⟫_ℂ) • q‖ + ‖⟪q, v⟫_ℂ • q‖ := by
        linarith [norm_sub_le ((((1 - ‖c‖ ^ 2 : ℝ) : ℂ) * ⟪u, v⟫_ℂ) • u) ((c * ⟪q, v⟫_ℂ) • u)]
    _ ≤ 4 * ‖q‖ * ‖v‖ := by linarith

/-- Euclidean operator norm of `unitPhaseZeroDiagMat 1 w` is bounded by `N - 1` for `2 ≤ N` and
unit-modulus `w`. -/
private theorem norm_toEuclideanCLM_unitPhaseZeroDiagMat_le {N : ℕ} (hN : 2 ≤ N)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (unitPhaseZeroDiagMat 1 w)‖ ≤ (N : ℝ) - 1 := by
  have hN1 : 1 ≤ N := by omega
  set D₀ := unitPhaseZeroDiagMat 1 w
  set u := unitPhaseSteeringVec w
  have hu : ‖u‖ = 1 := norm_unitPhaseSteeringVec hN1 hw
  have hU_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ u) := orthonormal_fin_one_of_norm_eq_one hu
  have hN_sub_nonneg : 0 ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [← ContinuousLinearMap.adjoint.norm_map, Matrix.adjoint_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hN_sub_nonneg fun v ↦ ?_
  have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ᴴ v‖ ^ 2 ≤ (((N : ℝ) - 1) * ‖v‖) ^ 2 := by
    have hinner : ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ᴴ v,
        Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ᴴ v⟫_ℂ =
        ⟪v, Matrix.toEuclideanLin (D₀ * D₀ᴴ) v⟫_ℂ := by
      simpa using (Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose D₀ 1 v v).symm
    rw [toEuclideanLin_unitPhaseZeroDiagMat_mul_conjTranspose hN1 1 hw v] at hinner
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ᴴ v,
        Matrix.toEuclideanCLM (𝕜 := ℂ) D₀ᴴ v⟫_ℂ =
      ⟪v, ((‖(1 : ℂ)‖ * ((N : ℝ) - 1)) ^ 2 : ℂ) • (⟪u, v⟫_ℂ • u) +
        (‖(1 : ℂ)‖ ^ 2 : ℂ) • noiseProj (fun _ : Fin 1 ↦ u) v⟫_ℂ at hinner
    have horth_inner : ⟪v, noiseProj (fun _ : Fin 1 ↦ u) v⟫_ℂ =
        ⟪noiseProj (fun _ : Fin 1 ↦ u) v, noiseProj (fun _ : Fin 1 ↦ u) v⟫_ℂ := by
      have hidemp : noiseProj (fun _ : Fin 1 ↦ u) (noiseProj (fun _ : Fin 1 ↦ u) v) =
          noiseProj (fun _ : Fin 1 ↦ u) v :=
        DFunLike.congr_fun (noiseProj_comp_self hU_orth) v
      conv_lhs => rw [← hidemp]
      rw [noiseProj_eq_starProjection hU_orth, Submodule.inner_starProjection_left_eq_right]
    have hu_inner : ⟪v, ⟪u, v⟫_ℂ • u⟫_ℂ = (‖⟪u, v⟫_ℂ‖ : ℂ) ^ 2 := by
      rw [inner_smul_right, ← inner_conj_symm v u, Complex.mul_conj']
    rw [inner_add_right, inner_smul_right (x := v) (y := ⟪u, v⟫_ℂ • u),
      inner_smul_right (x := v) (y := noiseProj (fun _ : Fin 1 ↦ u) v),
      hu_inner, horth_inner] at hinner
    have hre := congrArg RCLike.re hinner
    simp only [inner_self_eq_norm_sq, norm_one, one_mul, one_pow, Complex.ofReal_one, map_add,
      RCLike.re_eq_complex_re, ← Complex.ofReal_pow] at hre
    have hre_term : ((((N : ℝ) : ℂ) - 1) ^ 2 * ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).re =
        ((N : ℝ) - 1) ^ 2 * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
      norm_cast
    rw [hre_term] at hre
    have hpyth := norm_sq_noiseProj hU_orth v
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hpyth
    have hge1 : 1 ≤ ((N : ℝ) - 1) ^ 2 := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    nlinarith [sq_nonneg ‖noiseProj (fun _ : Fin 1 ↦ u) v‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hN_sub_nonneg (norm_nonneg v)) two_ne_zero).mp hnorm_sq

/-- **Rank-1 singular-projector perturbation bound.** For `3 ≤ N` and unit-modulus phases `w`, let
`D₀ = unitPhaseZeroDiagMat 1 w`. There exist constants `C > 0` and `δ > 0` such that for any matrix
`D'` with `‖Matrix.toEuclideanCLM (D' - D₀)‖ ≤ ε` and `0 ≤ ε ≤ δ`:
1. `D'` retains a strict top singular-value gap `σ₁(D') < σ₀(D')`;
2. every unit eigenvector `u₁'` of `D' * D'ᴴ` for `σ₀(D')²` satisfies
   `‖noiseProj (fun _ ↦ u₁') - noiseProj (fun _ ↦ unitPhaseSteeringVec w)‖ ≤ C * ε`. -/
theorem exists_unitPhaseZeroDiagMat_singularProjector_perturbation_bound {N : ℕ} (hN : 3 ≤ N)
    {w : Fin N → ℂ} (hw : ∀ n : Fin N, ‖w n‖ = 1) :
    let D₀ := unitPhaseZeroDiagMat 1 w
    ∃ C > 0, ∃ δ > 0, ∀ (D' : Matrix (Fin N) (Fin N) ℂ) (ε : ℝ),
      0 ≤ ε → ε ≤ δ → ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' - D₀)‖ ≤ ε →
      (Matrix.toEuclideanLin D').singularValues 1 <
          (Matrix.toEuclideanLin D').singularValues 0 ∧
        ∀ u₁' : EuclideanSpace ℂ (Fin N), ‖u₁'‖ = 1 →
          Matrix.toEuclideanLin (D' * D'ᴴ) u₁' =
            ((Matrix.toEuclideanLin D').singularValues 0 ^ 2 : ℂ) • u₁' →
          ‖noiseProj (fun _ : Fin 1 ↦ u₁') -
              noiseProj (fun _ : Fin 1 ↦ unitPhaseSteeringVec w)‖ ≤ C * ε := by
  intro D₀
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨4 * (N : ℝ), by positivity, 1 / 4, by norm_num, ?_⟩
  intro D' ε hε0 hεδ hdist
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hσ0_D0 : (Matrix.toEuclideanLin D₀).singularValues 0 = (N : ℝ) - 1 := by
    simpa [D₀] using singularValues_unitPhaseZeroDiagMat_zero hN2 1 hw
  have hσ1_D0 : (Matrix.toEuclideanLin D₀).singularValues 1 = 1 := by
    simpa [D₀] using singularValues_unitPhaseZeroDiagMat_of_pos hN2 1 hw i1 Nat.one_pos
  have hw0 := (abs_singularValues_sub_le_opNorm D' D₀ i0).trans hdist
  have hw1 := (abs_singularValues_sub_le_opNorm D' D₀ i1).trans hdist
  change |(Matrix.toEuclideanLin D').singularValues 0 -
      (Matrix.toEuclideanLin D₀).singularValues 0| ≤ ε at hw0
  change |(Matrix.toEuclideanLin D').singularValues 1 -
      (Matrix.toEuclideanLin D₀).singularValues 1| ≤ ε at hw1
  rw [hσ0_D0] at hw0
  rw [hσ1_D0] at hw1
  have hσ0_low : (7 : ℝ) / 4 ≤ (Matrix.toEuclideanLin D').singularValues 0 := by
    rw [abs_le] at hw0
    linarith
  have hσ1_up : (Matrix.toEuclideanLin D').singularValues 1 ≤ (5 : ℝ) / 4 := by
    rw [abs_le] at hw1
    linarith
  refine ⟨by linarith, ?_⟩
  intro u₁' hu₁' heig'
  set u := unitPhaseSteeringVec w
  have hu : ‖u‖ = 1 := norm_unitPhaseSteeringVec hN1 hw
  have hU_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ u) := orthonormal_fin_one_of_norm_eq_one hu
  set Q₀ := noiseProj (fun _ : Fin 1 ↦ u)
  set T₀ := Matrix.toEuclideanCLM (𝕜 := ℂ) D₀
  set T' := Matrix.toEuclideanCLM (𝕜 := ℂ) D'
  have hT₀_norm : ‖T₀‖ ≤ (N : ℝ) - 1 := norm_toEuclideanCLM_unitPhaseZeroDiagMat_le hN2 hw
  have hsub_norm : ‖T' - T₀‖ ≤ ε := by
    simpa only [T', T₀, ← map_sub] using hdist
  have hT'_norm : ‖T'‖ ≤ N := by
    have htri : ‖T'‖ ≤ ‖T₀‖ + ‖T' - T₀‖ := by
      simpa only [add_sub_cancel] using norm_add_le T₀ (T' - T₀)
    linarith
  have hgram_diff : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ)‖ ≤
      (2 * (N : ℝ)) * ε := by
    have hsplit : Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) =
        (T' - T₀) * ContinuousLinearMap.adjoint T' +
          T₀ * ContinuousLinearMap.adjoint (T' - T₀) := by
      rw [map_sub, map_mul, map_mul, ← Matrix.adjoint_toEuclideanCLM,
        ← Matrix.adjoint_toEuclideanCLM]
      change T' * ContinuousLinearMap.adjoint T' - T₀ * ContinuousLinearMap.adjoint T₀ =
        (T' - T₀) * ContinuousLinearMap.adjoint T' +
          T₀ * ContinuousLinearMap.adjoint (T' - T₀)
      rw [map_sub, sub_mul, mul_sub, sub_add_sub_cancel]
    rw [hsplit]
    have h1 : ‖(T' - T₀) * ContinuousLinearMap.adjoint T'‖ ≤ ‖T' - T₀‖ * ‖T'‖ :=
      (norm_mul_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
    have h2 : ‖T₀ * ContinuousLinearMap.adjoint (T' - T₀)‖ ≤ ‖T₀‖ * ‖T' - T₀‖ :=
      (norm_mul_le _ _).trans_eq (by rw [ContinuousLinearMap.adjoint.norm_map])
    calc ‖(T' - T₀) * ContinuousLinearMap.adjoint T' +
            T₀ * ContinuousLinearMap.adjoint (T' - T₀)‖
        ≤ ‖(T' - T₀) * ContinuousLinearMap.adjoint T'‖ +
            ‖T₀ * ContinuousLinearMap.adjoint (T' - T₀)‖ := norm_add_le _ _
      _ ≤ (‖T'‖ + ‖T₀‖) * ‖T' - T₀‖ := by linarith
      _ ≤ ((N : ℝ) + (N : ℝ)) * ε := by
        refine mul_le_mul (by linarith) hsub_norm (norm_nonneg _) (by positivity)
      _ = (2 * (N : ℝ)) * ε := by ring
  set lam' : ℝ := (Matrix.toEuclideanLin D').singularValues 0 ^ 2
  have hlam'_ge : 2 ≤ lam' - 1 := by
    have hsq : ((7 : ℝ) / 4) ^ 2 ≤ lam' :=
      pow_le_pow_left₀ (by norm_num) hσ0_low 2
    linarith
  have hQ₀_gram : Q₀ (Matrix.toEuclideanLin (D₀ * D₀ᴴ) u₁') = Q₀ u₁' := by
    rw [toEuclideanLin_unitPhaseZeroDiagMat_mul_conjTranspose hN1 1 hw u₁', map_add, map_smul,
      map_smul, noiseProj_apply_self hU_orth 0, smul_zero, smul_zero, zero_add]
    simp only [norm_one, one_pow, Complex.ofReal_one, one_smul]
    exact DFunLike.congr_fun (noiseProj_comp_self hU_orth) u₁'
  have hQ₀_diff : Q₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) u₁') =
      ((lam' - 1 : ℝ) : ℂ) • Q₀ u₁' := by
    rw [map_sub, sub_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, heig',
      map_sub, map_smul, hQ₀_gram, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    simp [lam']
  have hQ₀_bound : ‖Q₀ u₁'‖ ≤ (N : ℝ) * ε := by
    have hlhs : (lam' - 1) * ‖Q₀ u₁'‖ =
        ‖Q₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) u₁')‖ := by
      rw [hQ₀_diff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith)]
    have hrhs : ‖Q₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) u₁')‖ ≤
        (2 * (N : ℝ)) * ε := by
      calc ‖Q₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) u₁')‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ) u₁'‖ :=
            norm_noiseProj_le hU_orth _
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ)‖ * ‖u₁'‖ :=
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ)).le_opNorm u₁'
        _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (D' * D'ᴴ - D₀ * D₀ᴴ)‖ := by rw [hu₁', mul_one]
        _ ≤ (2 * (N : ℝ)) * ε := hgram_diff
    have h2 : 2 * ‖Q₀ u₁'‖ ≤ (2 * (N : ℝ)) * ε := by
      calc 2 * ‖Q₀ u₁'‖
          ≤ (lam' - 1) * ‖Q₀ u₁'‖ :=
            mul_le_mul_of_nonneg_right hlam'_ge (norm_nonneg _)
        _ ≤ (2 * (N : ℝ)) * ε := by linarith
    linarith
  calc ‖noiseProj (fun _ : Fin 1 ↦ u₁') - Q₀‖
      ≤ 4 * ‖Q₀ u₁'‖ := norm_noiseProj_sub_le_four_mul_norm_noiseProj hu hu₁'
    _ ≤ (4 * (N : ℝ)) * ε := by linarith

/-- The `N × N` hollow off-diagonal surrogate matrix `(N / (N - 1)) * u_p * conj(u_q)` (`p ≠ q`,
zero on the diagonal) used for comparing zero-diagonal surrogates against rank-one projections. -/
noncomputable def hollowSurrogateMatrix {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun p q ↦
    if p = q then 0 else (((N : ℝ) / ((N : ℝ) - 1) : ℝ) : ℂ) * u p * star (u q)

/-- Definitional unfolding of `hollowSurrogateMatrix`. -/
theorem hollowSurrogateMatrix_def {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    hollowSurrogateMatrix u =
      Matrix.of fun p q ↦
        if p = q then 0 else (((N : ℝ) / ((N : ℝ) - 1) : ℝ) : ℂ) * u p * star (u q) := by
  rfl

@[simp, grind =]
theorem hollowSurrogateMatrix_apply {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) (p q : Fin N) :
    hollowSurrogateMatrix u p q =
      if p = q then 0 else (((N : ℝ) / ((N : ℝ) - 1) : ℝ) : ℂ) * u p * star (u q) := by
  rfl

/-- The hollow surrogate matrix is traceless (`trace = 0`). -/
@[simp]
theorem trace_hollowSurrogateMatrix {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    (hollowSurrogateMatrix u).trace = 0 := by
  simp [Matrix.trace]

/-- By contrast, the rank-one outer-product matrix `u u^*` has trace equal to `‖u‖²` (`= 1` for
unit vectors `u`). -/
theorem trace_rankOneProjMatrix {N : ℕ} (u : EuclideanSpace ℂ (Fin N)) :
    (Matrix.replicateCol (Fin 1) (fun i ↦ u i) *
      (Matrix.replicateCol (Fin 1) (fun i ↦ u i))ᴴ).trace = (‖u‖ ^ 2 : ℂ) := by
  rw [Matrix.trace, ← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Matrix.mul_apply, RCLike.star_def, Complex.mul_conj']

/-- **Exact identity relating `1 - hollowSurrogateMatrix u` to `noiseProjMatrix`.** When `2 ≤ N`
and every coordinate of `u` has constant squared modulus `‖u p‖² = N⁻¹`, subtracting
`hollowSurrogateMatrix u` from `1` rescales the genuine rank-one noise-subspace projection matrix
by `N / (N - 1)`. -/
theorem one_sub_hollowSurrogateMatrix_eq_smul_noiseProjMatrix {N : ℕ} (hN : 2 ≤ N)
    {u : EuclideanSpace ℂ (Fin N)} (hu : ∀ p : Fin N, ‖u p‖ ^ 2 = (N : ℝ)⁻¹) :
    1 - hollowSurrogateMatrix u =
      (((N : ℝ) / ((N : ℝ) - 1) : ℝ) : ℂ) • noiseProjMatrix (fun _ : Fin 1 ↦ u) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  ext p q
  simp only [Matrix.sub_apply, Matrix.one_apply, hollowSurrogateMatrix_apply, Matrix.smul_apply,
    noiseProjMatrix_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    smul_eq_mul]
  split_ifs with hpq
  · subst hpq
    have hdiag : u p * star (u p) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hu p]
    rw [hdiag, sub_zero]
    have hreal : (1 : ℝ) = ((N : ℝ) / ((N : ℝ) - 1)) * (1 - (N : ℝ)⁻¹) := by
      field_simp
    exact_mod_cast hreal
  · ring

end ZeroDiagScatteringMatrix

end Papers.arxiv_2411_07460

