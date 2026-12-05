module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark K. Transtrum, Gus L. W. Hart, Tyler J.
   Jarvis, Jared P. Whitehead, "eGAD! double descent is explained by Generalized Aliasing
   Decomposition", arXiv:2408.08294, https://arxiv.org/abs/2408.08294. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2408_08294.DimensionMonotonicity
public import Papers.arxiv_2408_08294.InterlacingAndMain

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Random Feature Trade-off and Orthonormal Basis Design

Formalizes the random-feature model–data insufficiency trade-off (`arXiv:2408.08294`,
Section `\ref{sec:overmodeling}`) and the orthonormal-columns regime (`arXiv:2408.08294`,
Section `\ref{sec:discussion}`, "Choosing the Basis"), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2408.08294».randomFeatureInsufficiencyError`,
  `Papers.«arxiv-2408.08294».integral_randomFeatureInsufficiencyError_eq`: expected total
  insufficiency error `σ² * (dim ker M_TM(m) + (N - m))` for uncorrelated mean-zero random
  parameters with common variance `σ²`, computed directly from `ProbabilityTheory.variance` and
  `ProbabilityTheory.covariance`.
- `Papers.«arxiv-2408.08294».expectedInsufficiency_step_le`,
  `Papers.«arxiv-2408.08294».expectedInsufficiency_antitone`,
  `Papers.«arxiv-2408.08294».expectedInsufficiency_const_above_threshold`: nonincreasingness (`≤`)
  of expected insufficiency on `{0, ..., N}` and constancy `N - n` across the overparameterized
  regime `n ≤ m ≤ N` when `rank(M_TM(n)) = n`.
- `Papers.«arxiv-2408.08294».exists_expectedInsufficiency_constant_step_witness`: non-degenerate
  (`n = 2`, `N = 3`, nonzero columns) witness showing equality at `m = 2 ↦ 3`.
- `Papers.«arxiv-2408.08294».exists_uncorrelated_mean_zero_params`: concrete i.i.d. Rademacher
  witness on `Fin N → Bool` satisfying `MemLp`, zero mean, unit variance, and zero off-diagonal
  covariance.
- `Papers.«arxiv-2408.08294».l2_opNorm_pinv_eq_one_of_orthonormal_cols`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_eq_one_of_le`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_antitone_of_orthonormal`,
  `Papers.«arxiv-2408.08294».l2_opNorm_bound_prefixMatrix_antitone_of_orthonormal`: when the
  first `n` columns are orthonormal, `‖M_TM(m)⁺‖ = 1` for `1 ≤ m ≤ n`, `‖M_TM(m)⁺‖` is
  nonincreasing for all `m ≥ 1`, and `‖M_TM(m)⁺‖ * ‖M_TU(m)‖` is nonincreasing for `m ≥ 1`.

## Source correspondence

- Section `\ref{sec:overmodeling}` (`main.tex:697–717`):
  `Papers.«arxiv-2408.08294».randomFeatureInsufficiencyError`,
  `Papers.«arxiv-2408.08294».integral_randomFeatureInsufficiencyError_eq`,
  `Papers.«arxiv-2408.08294».expectedInsufficiency_step_le`,
  `Papers.«arxiv-2408.08294».expectedInsufficiency_antitone`,
  `Papers.«arxiv-2408.08294».expectedInsufficiency_const_above_threshold`,
  `Papers.«arxiv-2408.08294».exists_expectedInsufficiency_constant_step_witness`,
  `Papers.«arxiv-2408.08294».exists_uncorrelated_mean_zero_params`.
- Section `\ref{sec:discussion}`, subsection "Choosing the Basis" (`main.tex:999–1012`):
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_eq_one_of_orthonormal_cols`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_eq_one_of_le`,
  `Papers.«arxiv-2408.08294».l2_opNorm_pinv_prefixMatrix_antitone_of_orthonormal`,
  `Papers.«arxiv-2408.08294».l2_opNorm_bound_prefixMatrix_antitone_of_orthonormal`.

## Formalization notes

- Section `\ref{sec:overmodeling}` (`main.tex:716`) describes `σ² (dim N + dim U)` as "strictly
  nonincreasing". Whenever `M_TM(n)` has full row rank `n`, `dim ker M_TM(m) + (N - m) = N - n`
  remains constant across the entire overparameterized regime `n ≤ m ≤ N`
  (`expectedInsufficiency_const_above_threshold`,
  `exists_expectedInsufficiency_constant_step_witness`), so expected insufficiency is
  nonincreasing (`≤`) rather than strictly decreasing (`<`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator
  ProbabilityTheory

namespace Papers.arxiv_2408_08294

/-! ### 1. Random Feature Model Trade-off -/

section RandomFeatureTradeoff

/-- Combined squared model and data insufficiency error
`‖P_{N(m)} θ_{M(m)}‖² + ‖I_{U(m)} θ_{U(m)}‖²` for parameter vector `θ : Fin N → ℝ`
evaluated on prefix design matrix `M_TM(m)`. -/
@[expose] noncomputable def randomFeatureInsufficiencyError {n N : ℕ} (φ : ℕ → Fin n → ℝ)
    (m : ℕ) (θ : Fin N → ℝ) : ℝ :=
  ‖(LinearMap.ker (prefixMatrix n φ m).toEuclideanLin).starProjection
      (WithLp.toLp 2 fun j : Fin m ↦ if h : j.1 < N then θ ⟨j.1, h⟩ else 0)‖ ^ 2 +
    ‖(WithLp.toLp 2 fun j : Fin (N - m) ↦ θ ⟨m + j.1, by omega⟩ :
        EuclideanSpace ℝ (Fin (N - m)))‖ ^ 2

/-- Defining equation for `randomFeatureInsufficiencyError`. -/
theorem randomFeatureInsufficiencyError_def {n N : ℕ} (φ : ℕ → Fin n → ℝ) (m : ℕ)
    (θ : Fin N → ℝ) :
    randomFeatureInsufficiencyError φ m θ =
      ‖(LinearMap.ker (prefixMatrix n φ m).toEuclideanLin).starProjection
          (WithLp.toLp 2 fun j : Fin m ↦ if h : j.1 < N then θ ⟨j.1, h⟩ else 0)‖ ^ 2 +
        ‖(WithLp.toLp 2 fun j : Fin (N - m) ↦ θ ⟨m + j.1, by omega⟩ :
            EuclideanSpace ℝ (Fin (N - m)))‖ ^ 2 := rfl

private lemma norm_sq_starProjection_eq_sum_diag {m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (v : EuclideanSpace ℝ (Fin m)) :
    ‖S.starProjection v‖ ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m,
        ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)),
          S.starProjection (WithLp.toLp 2 (Pi.single j (1 : ℝ)))⟫_ℝ * (v i * v j) := by
  let P := S.starProjection
  let e : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have hv : v = ∑ i : Fin m, v i • e i := by
    apply WithLp.ofLp_injective 2
    ext k
    simp [e, Pi.single_apply]
  have hnorm_sq : ‖P v‖ ^ 2 = ⟪v, P v⟫_ℝ := by
    have horth : ⟪v - P v, P v⟫_ℝ = 0 :=
      Submodule.starProjection_inner_eq_zero v (P v) (Submodule.starProjection_apply_mem S v)
    rw [← real_inner_self_eq_norm_sq, ← sub_eq_zero]
    calc ⟪P v, P v⟫_ℝ - ⟪v, P v⟫_ℝ = -⟪v - P v, P v⟫_ℝ := by rw [inner_sub_left]; ring
      _ = 0 := by rw [horth, neg_zero]
  rw [hnorm_sq]
  conv_lhs => rw [hv, map_sum]
  simp_rw [map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  change (v i) * ((v j) * ⟪e i, S.starProjection (e j)⟫_ℝ) = _
  ring

private lemma trace_starProjection_eq_finrank {m : ℕ}
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin m))) :
    ∑ i : Fin m,
        ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)),
          S.starProjection (WithLp.toLp 2 (Pi.single i (1 : ℝ)))⟫_ℝ =
      (Module.finrank ℝ S : ℝ) := by
  let e : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    EuclideanSpace.basisFun (Fin m) ℝ
  let P : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := S.starProjection.toLinearMap
  have htrace_onb : LinearMap.trace ℝ _ P =
      ∑ i : Fin m, ⟪e i, S.starProjection (e i)⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis P]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  have he_eq : ∀ i : Fin m,
      (e i : EuclideanSpace ℝ (Fin m)) = WithLp.toLp 2 (Pi.single i (1 : ℝ)) := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply, eq_comm]
  have hbasis_eq : ∑ i : Fin m,
      ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)),
        S.starProjection (WithLp.toLp 2 (Pi.single i (1 : ℝ)))⟫_ℝ =
      LinearMap.trace ℝ _ P := by
    rw [htrace_onb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_eq i]
  rw [hbasis_eq]
  have hproj_elem : IsIdempotentElem P := by
    refine LinearMap.ext fun x ↦ ?_
    change S.starProjection (S.starProjection x) = S.starProjection x
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S x)
  have hrange : LinearMap.range P = S := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact Submodule.starProjection_apply_mem S x
    · intro x hx
      exact ⟨x, Submodule.starProjection_eq_self_iff.mpr hx⟩
  have hproj : LinearMap.IsProj S P := by
    have hp := (LinearMap.isProj_range_iff_isIdempotentElem P).mpr hproj_elem
    rwa [hrange] at hp
  exact hproj.trace

/-- Express the second moment `∫ ω, X ω ^ 2 ∂μ` in terms of `Var[X; μ]` and the mean
`∫ ω, X ω ∂μ`. -/
theorem integral_sq_eq_variance_add_sq_integral {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    ∫ ω, X ω ^ 2 ∂μ = Var[X; μ] + (∫ ω, X ω ∂μ) ^ 2 := by
  have hvar := ProbabilityTheory.variance_eq_sub hX
  change Var[X; μ] = (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 at hvar
  linarith

/-- Express `∫ ω, X ω * Y ω ∂μ` in terms of `cov[X, Y; μ]` and the means of `X` and `Y`. -/
theorem integral_mul_eq_cov_add_mul_integral {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, X ω * Y ω ∂μ = cov[X, Y; μ] + (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  have hcov := ProbabilityTheory.covariance_eq_sub hX hY
  change cov[X, Y; μ] = (∫ ω, X ω * Y ω ∂μ) - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ at hcov
  linarith

/-- **Random feature expected insufficiency error**: if `θ : Fin N → Ω → ℝ` is square-integrable
with mean zero (`∫ ω, θ j ω ∂μ = 0`), variance `Var[θ j; μ] = σsq`, and zero off-diagonal
covariance `cov[θ i, θ j; μ] = 0` (`i ≠ j`), then for any `m ≤ N`,
`𝔼[‖E_I(m) θ‖²] = σsq * (dim ker M_TM(m) + (N - m))`. -/
theorem integral_randomFeatureInsufficiencyError_eq {Ω : Type*} {_mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n N m : ℕ} (hm : m ≤ N)
    (φ : ℕ → Fin n → ℝ) (θ : Fin N → Ω → ℝ) (σsq : ℝ)
    (hmem : ∀ j : Fin N, MemLp (θ j) 2 μ)
    (hmean : ∀ j : Fin N, ∫ ω, θ j ω ∂μ = 0)
    (hvar : ∀ j : Fin N, Var[θ j; μ] = σsq)
    (hcov : ∀ i j : Fin N, i ≠ j → cov[θ i, θ j; μ] = 0) :
    ∫ ω, randomFeatureInsufficiencyError φ m (fun j ↦ θ j ω) ∂μ =
      σsq * ((Module.finrank ℝ (LinearMap.ker (prefixMatrix n φ m).toEuclideanLin) : ℝ) +
        ((N - m : ℕ) : ℝ)) := by
  let S := LinearMap.ker (prefixMatrix n φ m).toEuclideanLin
  let coeff (i j : Fin m) : ℝ :=
    ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)), S.starProjection (WithLp.toLp 2 (Pi.single j (1 : ℝ)))⟫_ℝ
  have hsecond_mom : ∀ j : Fin N, ∫ ω, θ j ω ^ 2 ∂μ = σsq := fun j ↦ by
    rw [integral_sq_eq_variance_add_sq_integral (hmem j), hvar j, hmean j]
    ring
  have hcross_mom : ∀ i j : Fin N, i ≠ j → ∫ ω, θ i ω * θ j ω ∂μ = 0 := fun i j hij ↦ by
    rw [integral_mul_eq_cov_add_mul_integral (hmem i) (hmem j), hcov i j hij, hmean i, hmean j]
    ring
  have hpt : ∀ ω : Ω,
      randomFeatureInsufficiencyError φ m (fun k ↦ θ k ω) =
        (∑ i : Fin m, ∑ j : Fin m, coeff i j * (θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω)) +
          ∑ j : Fin (N - m), θ ⟨m + j.1, by omega⟩ ω ^ 2 := by
    intro ω
    rw [randomFeatureInsufficiencyError_def]
    congr 1
    · rw [norm_sq_starProjection_eq_sum_diag S]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : i.1 < N := by omega
      have hj : j.1 < N := by omega
      simp [coeff, hi, hj]
    · rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hpt]
  have hint_prod : ∀ i j : Fin N, Integrable (fun ω ↦ θ i ω * θ j ω) μ :=
    fun i j ↦ (hmem i).integrable_mul (hmem j)
  have hint_sq : ∀ j : Fin N, Integrable (fun ω ↦ θ j ω ^ 2) μ := fun j ↦ by
    simpa only [sq] using hint_prod j j
  have hint1 : Integrable (fun ω ↦
      ∑ i : Fin m, ∑ j : Fin m, coeff i j * (θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_prod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).const_mul _
  have hint2 : Integrable (fun ω ↦ ∑ j : Fin (N - m), θ ⟨m + j.1, by omega⟩ ω ^ 2) μ :=
    integrable_finsetSum _ fun j _ ↦ hint_sq ⟨m + j.1, by omega⟩
  rw [integral_add hint1 hint2]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_prod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).const_mul _]
  rw [integral_finsetSum _ fun j _ ↦ hint_sq ⟨m + j.1, by omega⟩]
  have hfirst :
      ∑ i : Fin m,
        (∫ ω, ∑ j : Fin m, coeff i j * (θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω) ∂μ) =
      σsq * (Module.finrank ℝ S : ℝ) := by
    have hswap : ∀ i : Fin m,
        ∫ ω, ∑ j : Fin m, coeff i j * (θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω) ∂μ =
          ∑ j : Fin m, coeff i j * ∫ ω, θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω ∂μ :=
      fun i ↦ by
        rw [integral_finsetSum _ fun j _ ↦
          (hint_prod ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).const_mul _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact integral_const_mul _ _
    simp_rw [hswap]
    have hdiag : ∀ i : Fin m,
        ∑ j : Fin m, coeff i j * ∫ ω, θ ⟨i.1, by omega⟩ ω * θ ⟨j.1, by omega⟩ ω ∂μ =
          coeff i i * σsq := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp_rw [← pow_two]
        rw [hsecond_mom]
      · intro j _ hne
        have hij : (⟨i.1, by omega⟩ : Fin N) ≠ ⟨j.1, by omega⟩ := by
          intro heq
          exact hne (Fin.ext (by simpa using congrArg Fin.val heq)).symm
        rw [hcross_mom _ _ hij, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    simp_rw [hdiag]
    rw [← Finset.sum_mul, trace_starProjection_eq_finrank S, mul_comm]
  have hsecond :
      ∑ j : Fin (N - m), ∫ ω, θ ⟨m + j.1, by omega⟩ ω ^ 2 ∂μ = σsq * ((N - m : ℕ) : ℝ) := by
    simp_rw [hsecond_mom, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm]
  rw [hfirst, hsecond, mul_add]

/-- **Monotonicity of random feature expected insufficiency**: moving one parameter from `U` to
`M` reduces `dim U` by `1` and increases `dim ker M_TM(m)` by at most `1`, so
`dim ker M_TM(m) + (N - m)` is nonincreasing on `{0, ..., N}`. -/
theorem expectedInsufficiency_step_le {𝕜 : Type*} [RCLike 𝕜] {n N m : ℕ}
    (φ : ℕ → Fin n → 𝕜) (hm : m < N) :
    Module.finrank 𝕜 (LinearMap.ker (prefixMatrix n φ (m + 1)).toEuclideanLin) + (N - (m + 1)) ≤
      Module.finrank 𝕜 (LinearMap.ker (prefixMatrix n φ m).toEuclideanLin) + (N - m) := by
  have hnull_m := LinearMap.finrank_range_add_finrank_ker (prefixMatrix n φ m).toEuclideanLin
  have hnull_m1 := LinearMap.finrank_range_add_finrank_ker (prefixMatrix n φ (m + 1)).toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hnull_m hnull_m1
  have hrank_le :
      Module.finrank 𝕜 (LinearMap.range (prefixMatrix n φ m).toEuclideanLin) ≤
        Module.finrank 𝕜 (LinearMap.range (prefixMatrix n φ (m + 1)).toEuclideanLin) := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin, prefixMatrix_succ_eq_appendCol]
    exact (rank_le_rank_appendCol _ _).1
  omega

/-- Dimension-level monotonicity: `dim ker M_TM(m) + (N - m)` is antitone on `m ≤ N`, hence for
any `σ² ≥ 0` the expected insufficiency `σ² * (dim ker M_TM(m) + (N - m))` is nonincreasing on
`{0, ..., N}`. -/
theorem expectedInsufficiency_antitone {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : ℕ → Fin n → 𝕜) {σsq : ℝ} (hσ : 0 ≤ σsq) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (hm₂ : m₂ ≤ N) :
    σsq * ((Module.finrank 𝕜 (LinearMap.ker (prefixMatrix n φ m₂).toEuclideanLin) : ℝ) +
        ((N - m₂ : ℕ) : ℝ)) ≤
      σsq * ((Module.finrank 𝕜 (LinearMap.ker (prefixMatrix n φ m₁).toEuclideanLin) : ℝ) +
        ((N - m₁ : ℕ) : ℝ)) := by
  refine mul_le_mul_of_nonneg_left ?_ hσ
  norm_cast
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m₁ ≤ m₁ + k := Nat.le_add_right m₁ k
    have h2 : m₁ + k < N := by omega
    exact (expectedInsufficiency_step_le φ h2).trans (ih h1 (by omega))

/-- Whenever `M_TM(n)` has full row rank `n`, every `m` in the overparameterized regime
`n ≤ m ≤ N` satisfies `dim ker M_TM(m) = m - n` and hence `dim ker M_TM(m) + (N - m) = N - n`. -/
theorem expectedInsufficiency_const_above_threshold {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : ℕ → Fin n → 𝕜) (hrank : (prefixMatrix n φ n).rank = n) {m : ℕ} (hnm : n ≤ m)
    (hmN : m ≤ N) :
    Module.finrank 𝕜 (LinearMap.ker (prefixMatrix n φ m).toEuclideanLin) + (N - m) = N - n := by
  have hfull : (prefixMatrix n φ m).rank = n := by
    have hle1 : (prefixMatrix n φ n).rank ≤ (prefixMatrix n φ m).rank := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      induction d with
      | zero => simp
      | succ d ih =>
        refine (ih (Nat.le_add_right n d) (by omega)).trans ?_
        rw [← Nat.add_assoc, prefixMatrix_succ_eq_appendCol]
        exact (rank_le_rank_appendCol _ _).1
    have hle2 : (prefixMatrix n φ m).rank ≤ n := by
      simpa only [Fintype.card_fin] using (prefixMatrix n φ m).rank_le_card_height
    omega
  have hnull := LinearMap.finrank_range_add_finrank_ker (prefixMatrix n φ m).toEuclideanLin
  rw [finrank_euclideanSpace_fin, ← Matrix.rank_eq_finrank_range_toEuclideanLin, hfull] at hnull
  omega

/-- Non-degenerate witness (`n = 2`, `N = 3`, all columns nonzero: `φ₀ = (1, 0)ᵀ`,
`φ₁ = (0, 1)ᵀ`, `φ₂ = (1, 1)ᵀ`) showing that expected insufficiency is nonincreasing (`≤`)
rather than strictly decreasing (`<`): stepping `m = 2 ↦ 3` increases `dim ker M_TM(m)` from `0`
to `1` while `N - m` decreases from `1` to `0`, keeping `dim ker M_TM(m) + (N - m) = 1` constant.
-/
theorem exists_expectedInsufficiency_constant_step_witness :
    ∃ (φ : ℕ → Fin 2 → ℝ),
      (∀ k, φ k ≠ 0) ∧
      (prefixMatrix 2 φ 2).rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker (prefixMatrix 2 φ 2).toEuclideanLin) = 0 ∧
      Module.finrank ℝ (LinearMap.ker (prefixMatrix 2 φ 3).toEuclideanLin) = 1 ∧
      Module.finrank ℝ (LinearMap.ker (prefixMatrix 2 φ 3).toEuclideanLin) + (3 - 3) =
        Module.finrank ℝ (LinearMap.ker (prefixMatrix 2 φ 2).toEuclideanLin) + (3 - 2) ∧
      Module.finrank ℝ (LinearMap.ker (prefixMatrix 2 φ 2).toEuclideanLin) + (3 - 2) = 1 := by
  let φ : ℕ → Fin 2 → ℝ := fun k i ↦
    if k = 0 then (if i = 0 then 1 else 0)
    else if k = 1 then (if i = 0 then 0 else 1)
    else 1
  have hnz : ∀ k, φ k ≠ 0 := fun k h0 ↦ by
    by_cases hk0 : k = 0
    · subst hk0; have := congrFun h0 0; simp [φ] at this
    · have := congrFun h0 1; simp [φ, hk0] at this
  have hM2_one : prefixMatrix 2 φ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [prefixMatrix_apply, φ]
  have hr2 : (prefixMatrix 2 φ 2).rank = 2 := by
    rw [hM2_one, Matrix.rank_one, Fintype.card_fin]
  have hc2 := expectedInsufficiency_const_above_threshold (N := 3) φ hr2 le_rfl (by decide)
  have hc3 := expectedInsufficiency_const_above_threshold (N := 3) φ hr2 (by decide) le_rfl
  refine ⟨φ, hnz, hr2, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Non-vacuity witness for the random feature expectation assumptions: i.i.d. Rademacher parameters
`θ_j ∈ {-1, 1}` on `Fin N → Bool` have `MemLp 2`, mean `0`, variance `1`, and zero off-diagonal
covariance. -/
theorem exists_uncorrelated_mean_zero_params (N : ℕ) :
    ∃ (Ω : Type) (_mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (θ : Fin N → Ω → ℝ),
      (∀ j, MemLp (θ j) 2 μ) ∧
      (∀ j, ∫ ω, θ j ω ∂μ = 0) ∧
      (∀ j, Var[θ j; μ] = 1) ∧
      (∀ i j, i ≠ j → cov[θ i, θ j; μ] = 0) := by
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [one_add_one_eq_two, one_div]
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  let Ω := Fin N → Bool
  let μ : Measure Ω := Measure.pi (fun _ : Fin N ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let enc : Bool → ℝ := fun b ↦ if b then 1 else -1
  let θ : Fin N → Ω → ℝ := fun j ω ↦ enc (ω j)
  have henc_meas : Measurable enc := measurable_of_finite enc
  have hmem : ∀ j, MemLp (θ j) 2 μ := fun j ↦
    MemLp.of_bound ((henc_meas.comp (measurable_pi_apply j)).aestronglyMeasurable) 1
      (ae_of_all μ fun ω ↦ by simp only [θ, enc]; split_ifs <;> norm_num)
  have hmap_eval : ∀ j : Fin N, μ.map (Function.eval j) = ν :=
    fun j ↦ (MeasureTheory.measurePreserving_eval (fun _ ↦ ν) j).map_eq
  have hmean : ∀ j, ∫ ω, θ j ω ∂μ = 0 := fun j ↦ by
    have hm : AEStronglyMeasurable enc (μ.map (Function.eval j)) := by
      rw [hmap_eval j]
      exact AEStronglyMeasurable.of_discrete
    have hpush : ∫ ω, θ j ω ∂μ = ∫ b : Bool, enc b ∂ν := by
      have h1 := integral_map (μ := μ) (φ := Function.eval j) (f := enc)
        (measurable_pi_apply j).aemeasurable hm
      simpa only [hmap_eval j] using h1.symm
    rw [hpush, integral_fintype Integrable.of_finite]
    have htrue : ν.real {true} = 1 / 2 := by
      simp [ν, Measure.real]
    have hfalse : ν.real {false} = 1 / 2 := by
      simp [ν, Measure.real]
    simp [htrue, hfalse, enc]
  have hsq_int : ∀ j, ∫ ω, θ j ω ^ 2 ∂μ = 1 := fun j ↦ by
    have hsq1 : ∀ ω : Ω, θ j ω ^ 2 = 1 := fun ω ↦ by
      simp only [θ, enc]
      split_ifs <;> norm_num
    simp_rw [hsq1]
    simp
  have hvar : ∀ j, Var[θ j; μ] = 1 := fun j ↦ by
    rw [ProbabilityTheory.variance_eq_sub (hmem j)]
    change (∫ ω, θ j ω ^ 2 ∂μ) - (∫ ω, θ j ω ∂μ) ^ 2 = 1
    rw [hsq_int j, hmean j]
    norm_num
  have hindep : iIndepFun (fun j ω ↦ ω j) μ :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcov : ∀ i j, i ≠ j → cov[θ i, θ j; μ] = 0 := fun i j hij ↦ by
    have hij_ind : θ i ⟂ᵢ[μ] θ j := (hindep.indepFun hij).comp henc_meas henc_meas
    rw [ProbabilityTheory.covariance_eq_sub (hmem i) (hmem j)]
    change (∫ ω, θ i ω * θ j ω ∂μ) - (∫ ω, θ i ω ∂μ) * ∫ ω, θ j ω ∂μ = 0
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hij_ind
      ((hmem i).aestronglyMeasurable) ((hmem j).aestronglyMeasurable)]
    change (∫ ω, θ i ω ∂μ) * (∫ ω, θ j ω ∂μ) - (∫ ω, θ i ω ∂μ) * ∫ ω, θ j ω ∂μ = 0
    ring
  exact ⟨Ω, inferInstance, μ, hμ_prob, θ, hmem, hmean, hvar, hcov⟩

end RandomFeatureTradeoff

/-! ### 2. Orthonormal Basis Choice -/

section OrthonormalBasisChoice

/-- **Orthonormal-column pseudoinverse norm**: if `M_TM : Matrix (Fin n) (Fin m) 𝕜` has `1 ≤ m`
orthonormal columns (`M_TMᴴ * M_TM = 1`), then `‖M_TM⁺‖ = 1`. -/
theorem l2_opNorm_pinv_eq_one_of_orthonormal_cols {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}
    (hm : 0 < m) (M : Matrix (Fin n) (Fin m) 𝕜) (horth : Mᴴ * M = 1) :
    ‖M.pinv‖ = 1 := by
  have hpinv : M.pinv = Mᴴ := by
    refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, horth, Matrix.mul_one]
    · rw [horth, Matrix.one_mul]
    · exact Matrix.isHermitian_mul_conjTranspose_self M
    · rw [horth]
      exact Matrix.isHermitian_one
  rw [hpinv, Matrix.l2_opNorm_conjTranspose]
  have hsq : ‖M‖ * ‖M‖ = ‖(1 : Matrix (Fin m) (Fin m) 𝕜)‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, horth]
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hone : ‖(1 : Matrix (Fin m) (Fin m) 𝕜)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
    have h0 : ‖(1 : Fin m → 𝕜) ⟨0, hm⟩‖ ≤ ‖(1 : Fin m → 𝕜)‖ :=
      norm_le_pi_norm (1 : Fin m → 𝕜) ⟨0, hm⟩
    rw [Pi.one_apply, norm_one] at h0
    exact h0
  rw [hone] at hsq
  have hsq' : ‖M‖ ^ 2 = 1 := by linarith [sq ‖M‖]
  exact (sq_eq_one_iff.mp hsq').resolve_right fun h ↦ by linarith [norm_nonneg M]

private lemma prefixMatrix_conjTranspose_mul_eq_one {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : ℕ → Fin n → 𝕜)
    (horth : Orthonormal 𝕜 fun k : Fin N ↦ (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    {m : ℕ} (hm : m ≤ N) :
    (prefixMatrix n φ m)ᴴ * prefixMatrix n φ m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, prefixMatrix_apply, Matrix.one_apply]
  have hi : i.1 < N := by omega
  have hj : j.1 < N := by omega
  have hinner := orthonormal_iff_ite.mp horth ⟨i.1, hi⟩ ⟨j.1, hj⟩
  have hinner_eq :
      ⟪(WithLp.toLp 2 (φ i.1) : EuclideanSpace 𝕜 (Fin n)),
        WithLp.toLp 2 (φ j.1)⟫_𝕜 =
      ∑ x : Fin n, star (φ i.1 x) * φ j.1 x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply, RCLike.star_def, mul_comm]
  rw [← hinner_eq, hinner]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Fin.ext (by simpa using congrArg Fin.val h1))
  · exfalso; exact h1 (Fin.ext (by simpa using congrArg Fin.val h2))
  · rfl

/-- When the first `n` columns `φ 0, ..., φ (n - 1)` are orthonormal,
`‖M_TM(m)⁺‖ = 1` for every `1 ≤ m ≤ n`. -/
theorem l2_opNorm_pinv_prefixMatrix_eq_one_of_le {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : ℕ → Fin n → 𝕜)
    (horth : Orthonormal 𝕜 fun k : Fin n ↦ (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    {m : ℕ} (hm0 : 0 < m) (hm : m ≤ n) :
    ‖(prefixMatrix n φ m).pinv‖ = 1 :=
  l2_opNorm_pinv_eq_one_of_orthonormal_cols hm0 (prefixMatrix n φ m)
    (prefixMatrix_conjTranspose_mul_eq_one φ horth hm)

/-- When the first `n` columns are orthonormal, every column at index `k ≥ n` lies in the
column space of `M_TM(n)` (and hence of `M_TM(k)`), so `‖M_TM(m)⁺‖` is constant `1` on
`1 ≤ m ≤ n` and nonincreasing for all `m ≥ 1`. -/
theorem l2_opNorm_pinv_prefixMatrix_antitone_of_orthonormal {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (φ : ℕ → Fin n → 𝕜)
    (horth : Orthonormal 𝕜 fun k : Fin n ↦ (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ‖(prefixMatrix n φ m₂).pinv‖ ≤ ‖(prefixMatrix n φ m₁).pinv‖ := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      ‖(prefixMatrix n φ (m + 1)).pinv‖ ≤ ‖(prefixMatrix n φ m).pinv‖ := by
    intro m hm1
    by_cases hlt : m < n
    · rw [l2_opNorm_pinv_prefixMatrix_eq_one_of_le φ horth hm1 (by omega),
        l2_opNorm_pinv_prefixMatrix_eq_one_of_le φ horth (by omega) (by omega)]
    · have hge : n ≤ m := Nat.le_of_not_lt hlt
      have hfull_rank : (prefixMatrix n φ m).rank = n := by
        have h1 : n ≤ (prefixMatrix n φ m).rank := by
          have hsub : (prefixMatrix n φ n).rank ≤ (prefixMatrix n φ m).rank := by
            have hrn : LinearMap.range (prefixMatrix n φ n).toEuclideanLin ≤
                LinearMap.range (prefixMatrix n φ m).toEuclideanLin := by
              rintro _ ⟨x, rfl⟩
              refine ⟨WithLp.toLp 2 fun j : Fin m ↦
                  if h : j.1 < n then x ⟨j.1, h⟩ else 0, ?_⟩
              apply WithLp.ofLp_injective 2
              ext i
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
                WithLp.ofLp_toLp, prefixMatrix_apply]
              let emb : Fin n ↪ Fin m := ⟨fun k ↦ ⟨k.1, by omega⟩,
                fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
              have heq_img :
                  ∑ k ∈ Finset.image emb Finset.univ,
                    (φ k.1 i * if h : k.1 < n then x.ofLp ⟨k.1, h⟩ else 0) =
                  ∑ k : Fin n, φ k.1 i * x.ofLp k := by
                rw [Finset.sum_image (fun a _ b _ h ↦ emb.injective h)]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                have hlt_k : (emb k).1 < n := k.2
                rw [dite_eq_left hlt_k]
                rfl
              rw [← heq_img]
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
              have hk_ge : ¬ k.1 < n := fun hkn ↦
                hk (Finset.mem_image.mpr ⟨⟨k.1, hkn⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp [hk_ge]
            rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
              Matrix.rank_eq_finrank_range_toEuclideanLin]
            exact Submodule.finrank_mono hrn
          have hn_rank : (prefixMatrix n φ n).rank = n := by
            have hgram : (prefixMatrix n φ n)ᴴ * prefixMatrix n φ n = 1 :=
              prefixMatrix_conjTranspose_mul_eq_one φ horth le_rfl
            have hinj : Function.Injective (prefixMatrix n φ n).mulVec := fun x y hxy ↦ by
              have h1 := congrArg ((prefixMatrix n φ n)ᴴ *ᵥ ·) hxy
              simpa only [Matrix.mulVec_mulVec, hgram, Matrix.one_mulVec] using h1
            rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
            have hinj_lin : Function.Injective (prefixMatrix n φ n).toEuclideanLin := by
              intro x y hxy
              apply WithLp.ofLp_injective 2
              exact hinj (congrArg WithLp.ofLp hxy)
            rw [LinearMap.finrank_range_of_inj hinj_lin, finrank_euclideanSpace_fin]
          linarith
        have h2 : (prefixMatrix n φ m).rank ≤ n := by
          simpa only [Fintype.card_fin] using (prefixMatrix n φ m).rank_le_card_height
        omega
      have hrange_top : LinearMap.range (prefixMatrix n φ m).toEuclideanLin = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hfull_rank, finrank_euclideanSpace_fin]
      exact l2_opNorm_pinv_prefixMatrix_le_of_mem n φ m (hrange_top ▸ Submodule.mem_top)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : m₁ ≤ m₁ + k := Nat.le_add_right m₁ k
    exact (hstep (m₁ + k) (by omega)).trans (ih h1)

/-- Consequently, when the first `n` columns are orthonormal, the upper bound
`‖M_TM(m)⁺‖ * ‖M_TU(m)‖` on `‖A(m)‖` is nonincreasing for all `m ≥ 1`. -/
theorem l2_opNorm_bound_prefixMatrix_antitone_of_orthonormal {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ}
    (φ : ℕ → Fin n → 𝕜)
    (horth : Orthonormal 𝕜 fun k : Fin n ↦ (WithLp.toLp 2 (φ k.1) : EuclideanSpace 𝕜 (Fin n)))
    {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm : m₁ ≤ m₂) :
    ‖(prefixMatrix n φ m₂).pinv‖ * ‖tailMatrix n φ N m₂‖ ≤
      ‖(prefixMatrix n φ m₁).pinv‖ * ‖tailMatrix n φ N m₁‖ :=
  mul_le_mul (l2_opNorm_pinv_prefixMatrix_antitone_of_orthonormal φ horth hm₁ hm)
    (l2_opNorm_tailMatrix_antitone n φ N hm) (norm_nonneg _) (norm_nonneg _)

end OrthonormalBasisChoice

end Papers.arxiv_2408_08294
