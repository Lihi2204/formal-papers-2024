module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chi-Kwong Li, Ming-Cheng Tsai, Ya-Shu Wang, and Ngai-Ching Wong, "Linear maps preserving
ℓ_p-norm parallel vectors", arXiv:2407.19276 (v1), https://arxiv.org/abs/2407.19276.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2407_19276.Defs

/-!
# Finite-Dimensional `ℓ₁`-Norm Parallel and TEA Pair Preservers

This module characterizes triangle equality attaining (TEA) pairs and norm-parallel pairs in the
finite-dimensional spaces `PiLp 1 (fun _ : Fin n ↦ 𝕜)` and `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` over
`ℝ` or `ℂ` (`RCLike 𝕜`), establishes monomial and generalized-permutation matrix invariance of the
preserver properties, proves the complete classification of linear maps on
`PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserving TEA pairs and norm-parallel pairs, and derives the
semigroup structure and monomial-matrix characterization of bijective preservers.

## Main declarations

- Row-sparse matrix algebra and preserver submonoids (`Matrix`, `NormedSpace`):
  `Matrix.AtMostOneNonzeroPerRow.zero`, `Matrix.AtMostOneNonzeroPerRow.one`,
  `Matrix.AtMostOneNonzeroPerRow.mul`, `Matrix.atMostOneNonzeroPerRowSubmonoid`,
  `Matrix.atMostOneNonzeroPerRow_or_vecMulVec_mul`,
  `NormedSpace.preservesTEAPairs_id`, `NormedSpace.preservesNormParallel_id`,
  `NormedSpace.preservesTEAPairsSubmonoid`, `NormedSpace.preservesNormParallelSubmonoid`,
  `NormedSpace.preservesTEAPairs_comp_iff`, `NormedSpace.preservesNormParallel_comp_iff`.
- Coordinate characterizations of TEA and norm-parallel pairs (`PiLp`):
  `PiLp.isTEAPair_one_iff`, `PiLp.isNormParallel_one_iff`,
  `PiLp.isTEAPair_top_iff`, `PiLp.isNormParallel_top_iff`.
- Monomial and generalized-permutation matrix equivalence (`PiLp`):
  `PiLp.preservesTEAPairsBothWays_matrixToLin_one_of_isMonomial`,
  `PiLp.preservesNormParallelBothWays_matrixToLin_one_of_isMonomial`,
  `PiLp.preservesTEAPairs_matrixToLin_one_mul_iff`,
  `PiLp.preservesNormParallel_matrixToLin_one_mul_iff`,
  `PiLp.preservesTEAPairs_one_comp_monomial_iff`,
  `PiLp.preservesNormParallel_one_comp_monomial_iff`,
  `PiLp.preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation`,
  `PiLp.preservesTEAPairs_comp_generalizedPermutation_iff`,
  `PiLp.preservesNormParallel_comp_generalizedPermutation_iff`,
  `PiLp.preservesTEAPairs_matrixToLin_mul_of_isGeneralizedPermutation_iff`,
  `PiLp.preservesNormParallel_matrixToLin_mul_of_isGeneralizedPermutation_iff`.
- Rank-at-most-one equivalences (`PiLp`):
  `PiLp.exists_eq_vecMulVec_linToMatrix_iff_exists_dual_smul`,
  `PiLp.exists_dual_smul_iff_finrank_range_le_one`,
  `PiLp.exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one`.
- Finite-dimensional `ℓ₁` preserver classification, semigroup characterizations, and bijective
  preservers (`PiLp`):
  `PiLp.preservesTEAPairs_one_iff`, `PiLp.preservesTEAPairs_matrixToLin_one_iff`,
  `PiLp.preservesNormParallel_one_iff`, `PiLp.preservesNormParallel_matrixToLin_one_iff`,
  `PiLp.preservesNormParallel_one_iff_exists_dual_smul`,
  `PiLp.preservesNormParallel_one_iff_finrank_range_le_one`,
  `PiLp.preservesNormParallel_one_iff_preservesTEAPairs_of_one_lt_finrank`,
  `PiLp.mem_preservesTEAPairsSubmonoid_one_iff`,
  `PiLp.mem_preservesNormParallelSubmonoid_one_iff`,
  `PiLp.bijective_and_preservesTEAPairs_one_iff_isMonomial`,
  `PiLp.bijective_and_preservesNormParallel_one_iff_isMonomial`,
  `PiLp.preservesNormParallel_one_iff_preservesTEAPairs_of_bijective`,
  `PiLp.forall_preservesNormParallel_imp_preservesTEAPairs_one_iff`.

## Source correspondence

- Section 1 (`\label{s:Intro}`, `arXiv:2407.19276v1`):
  - `\label{prop:1-preservers}`:
    - Part (a): `PiLp.preservesTEAPairs_one_iff`, `PiLp.preservesTEAPairs_matrixToLin_one_iff`.
    - Part (b): `PiLp.preservesNormParallel_one_iff`,
      `PiLp.preservesNormParallel_matrixToLin_one_iff`,
      `PiLp.preservesNormParallel_one_iff_exists_dual_smul`,
      `PiLp.preservesNormParallel_one_iff_finrank_range_le_one`.
  - Semigroup remarks following `\label{prop:1-preservers}`:
    `Matrix.AtMostOneNonzeroPerRow.mul`, `Matrix.atMostOneNonzeroPerRowSubmonoid`,
    `Matrix.atMostOneNonzeroPerRow_or_vecMulVec_mul`, `NormedSpace.preservesTEAPairsSubmonoid`,
    `NormedSpace.preservesNormParallelSubmonoid`, `PiLp.mem_preservesTEAPairsSubmonoid_one_iff`,
    `PiLp.mem_preservesNormParallelSubmonoid_one_iff`.
  - Invertible `ℓ₁` preservers (Section 1 remarks):
    `PiLp.bijective_and_preservesTEAPairs_one_iff_isMonomial`,
    `PiLp.bijective_and_preservesNormParallel_one_iff_isMonomial`,
    `PiLp.preservesNormParallel_one_iff_preservesTEAPairs_of_bijective`.
- Section 2 (`\label{s:finite-dim}`, `arXiv:2407.19276v1`):
  - `\label{lem:seqn-para}`:
    - Part (a): `PiLp.isTEAPair_one_iff`, `PiLp.isNormParallel_one_iff`.
    - Part (b): `PiLp.isTEAPair_top_iff`, `PiLp.isNormParallel_top_iff`.
    - Monomial / generalized-permutation invariance following `\label{lem:seqn-para}`:
      `PiLp.preservesTEAPairs_matrixToLin_one_mul_iff`,
      `PiLp.preservesNormParallel_matrixToLin_one_mul_iff`,
      `PiLp.preservesTEAPairs_one_comp_monomial_iff`,
      `PiLp.preservesNormParallel_one_comp_monomial_iff`,
      `PiLp.preservesTEAPairs_comp_generalizedPermutation_iff`,
      `PiLp.preservesNormParallel_comp_generalizedPermutation_iff`,
      `PiLp.preservesTEAPairs_matrixToLin_mul_of_isGeneralizedPermutation_iff`,
      `PiLp.preservesNormParallel_matrixToLin_mul_of_isGeneralizedPermutation_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2407_19276

/-! ### Row-Sparse Matrix Semigroup and Preserver Submonoids -/

namespace Matrix

section RowSparseSemigroup

/-- The zero matrix has at most one nonzero entry per row. -/
theorem AtMostOneNonzeroPerRow.zero {d R : Type*} [Zero R] :
    AtMostOneNonzeroPerRow (0 : Matrix d d R) := by
  rw [atMostOneNonzeroPerRow_iff]
  exact fun _ _ _ h₁ _ ↦ (h₁ rfl).elim

/-- The identity matrix has at most one nonzero entry per row. -/
theorem AtMostOneNonzeroPerRow.one {d R : Type*} [DecidableEq d] [Zero R] [One R] :
    AtMostOneNonzeroPerRow (1 : Matrix d d R) := by
  rw [atMostOneNonzeroPerRow_iff]
  intro i j₁ j₂ h₁ h₂
  have hij₁ : i = j₁ := by by_contra h; exact h₁ (Matrix.one_apply_ne h)
  have hij₂ : i = j₂ := by by_contra h; exact h₂ (Matrix.one_apply_ne h)
  exact hij₁.symm.trans hij₂

/-- Matrices with at most one nonzero entry per row are closed under multiplication. -/
theorem AtMostOneNonzeroPerRow.mul {d R : Type*} [Fintype d] [NonUnitalNonAssocSemiring R]
    {A B : Matrix d d R} (hA : AtMostOneNonzeroPerRow A) (hB : AtMostOneNonzeroPerRow B) :
    AtMostOneNonzeroPerRow (A * B) := by
  rw [atMostOneNonzeroPerRow_iff] at hA hB ⊢
  intro i j₁ j₂ h₁ h₂
  rw [Matrix.mul_apply] at h₁ h₂
  obtain ⟨k₁, -, hk₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨k₂, -, hk₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
  have hkk : k₁ = k₂ := hA i k₁ k₂ (left_ne_zero_of_mul hk₁) (left_ne_zero_of_mul hk₂)
  subst hkk
  exact hB k₁ j₁ j₂ (right_ne_zero_of_mul hk₁) (right_ne_zero_of_mul hk₂)

/-- The submonoid of square matrices having at most one nonzero entry in each row. -/
def atMostOneNonzeroPerRowSubmonoid (d R : Type*) [Fintype d] [DecidableEq d] [Semiring R] :
    Submonoid (Matrix d d R) where
  carrier := {A | AtMostOneNonzeroPerRow A}
  one_mem' := AtMostOneNonzeroPerRow.one
  mul_mem' hA hB := hA.mul hB

/-- Definitional equality for `Matrix.atMostOneNonzeroPerRowSubmonoid`. -/
theorem atMostOneNonzeroPerRowSubmonoid_def (d R : Type*) [Fintype d] [DecidableEq d]
    [Semiring R] :
    atMostOneNonzeroPerRowSubmonoid d R =
      ⟨⟨{A | AtMostOneNonzeroPerRow A}, fun hA hB ↦ hA.mul hB⟩,
        AtMostOneNonzeroPerRow.one⟩ := rfl

@[simp, grind =]
theorem mem_atMostOneNonzeroPerRowSubmonoid {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    {A : Matrix d d R} :
    A ∈ atMostOneNonzeroPerRowSubmonoid d R ↔ AtMostOneNonzeroPerRow A := Iff.rfl

/-- Matrices that either have at most one nonzero entry per row or are outer products
`Matrix.vecMulVec v u` are closed under matrix multiplication. -/
theorem atMostOneNonzeroPerRow_or_vecMulVec_mul {d R : Type*} [Fintype d] [CommSemiring R]
    {A B : Matrix d d R}
    (hA : AtMostOneNonzeroPerRow A ∨ ∃ u v : d → R, A = Matrix.vecMulVec v u)
    (hB : AtMostOneNonzeroPerRow B ∨ ∃ u v : d → R, B = Matrix.vecMulVec v u) :
    AtMostOneNonzeroPerRow (A * B) ∨ ∃ u v : d → R, A * B = Matrix.vecMulVec v u := by
  rcases hA with hA_row | ⟨u, v, rfl⟩
  · rcases hB with hB_row | ⟨u, v, rfl⟩
    · exact Or.inl (hA_row.mul hB_row)
    · refine Or.inr ⟨u, A *ᵥ v, Matrix.ext fun i j ↦ ?_⟩
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Or.inr ⟨u ᵥ* B, v, Matrix.ext fun i j ↦ ?_⟩
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

end RowSparseSemigroup

end Matrix

namespace NormedSpace

section PreserverId

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The identity linear map preserves TEA pairs. -/
theorem preservesTEAPairs_id : PreservesTEAPairs (LinearMap.id : V →ₗ[𝕜] V) := by
  rw [preservesTEAPairs_iff]
  exact fun _ _ h ↦ h

/-- The identity linear map preserves norm-parallel pairs. -/
theorem preservesNormParallel_id : PreservesNormParallel (LinearMap.id : V →ₗ[𝕜] V) :=
  preservesTEAPairs_id.preservesNormParallel

end PreserverId

section PreserverSubmonoidDefs

/-- The submonoid of `𝕜`-linear endomorphisms of `V` preserving TEA pairs under composition. -/
def preservesTEAPairsSubmonoid (𝕜 V : Type*) [RCLike 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] : Submonoid (V →ₗ[𝕜] V) where
  carrier := {T | PreservesTEAPairs T}
  one_mem' := preservesTEAPairs_id
  mul_mem' hS hT := hS.comp hT

/-- Definitional equality for `NormedSpace.preservesTEAPairsSubmonoid`. -/
theorem preservesTEAPairsSubmonoid_def (𝕜 V : Type*) [RCLike 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] :
    preservesTEAPairsSubmonoid 𝕜 V =
      ⟨⟨{T | PreservesTEAPairs T}, fun hS hT ↦ hS.comp hT⟩, preservesTEAPairs_id⟩ := rfl

/-- The submonoid of `𝕜`-linear endomorphisms of `V` preserving norm-parallel pairs under
composition. -/
def preservesNormParallelSubmonoid (𝕜 V : Type*) [RCLike 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] : Submonoid (V →ₗ[𝕜] V) where
  carrier := {T | PreservesNormParallel T}
  one_mem' := preservesNormParallel_id
  mul_mem' hS hT := hS.comp hT

/-- Definitional equality for `NormedSpace.preservesNormParallelSubmonoid`. -/
theorem preservesNormParallelSubmonoid_def (𝕜 V : Type*) [RCLike 𝕜] [SeminormedAddCommGroup V]
    [NormedSpace 𝕜 V] :
    preservesNormParallelSubmonoid 𝕜 V =
      ⟨⟨{T | PreservesNormParallel T}, fun hS hT ↦ hS.comp hT⟩, preservesNormParallel_id⟩ := rfl

end PreserverSubmonoidDefs

section PreserverSemigroup

variable {𝕜 U₁ V W U₂ : Type*} [RCLike 𝕜]
  [SeminormedAddCommGroup U₁] [NormedSpace 𝕜 U₁]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup W] [NormedSpace 𝕜 W]
  [SeminormedAddCommGroup U₂] [NormedSpace 𝕜 U₂]

@[simp, grind =]
theorem mem_preservesTEAPairsSubmonoid {T : V →ₗ[𝕜] V} :
    T ∈ preservesTEAPairsSubmonoid 𝕜 V ↔ PreservesTEAPairs T := Iff.rfl

@[simp, grind =]
theorem mem_preservesNormParallelSubmonoid {T : V →ₗ[𝕜] V} :
    T ∈ preservesNormParallelSubmonoid 𝕜 V ↔ PreservesNormParallel T := Iff.rfl

/-- Composing a linear map `T` on the left by a two-way TEA preserver `P` and on the right by a
surjective two-way TEA preserver `Q` preserves the TEA-preserver property in both directions. -/
theorem preservesTEAPairs_comp_iff {P : W →ₗ[𝕜] U₂} {Q : U₁ →ₗ[𝕜] V} {T : V →ₗ[𝕜] W}
    (hP : PreservesTEAPairsBothWays P) (hQ : PreservesTEAPairsBothWays Q)
    (hQ_surj : Function.Surjective Q) :
    PreservesTEAPairs (P.comp (T.comp Q)) ↔ PreservesTEAPairs T := by
  rw [preservesTEAPairsBothWays_iff] at hP hQ
  rw [preservesTEAPairs_iff, preservesTEAPairs_iff]
  constructor
  · intro h x y hxy
    obtain ⟨x', rfl⟩ := hQ_surj x
    obtain ⟨y', rfl⟩ := hQ_surj y
    exact (hP _ _).mp (h x' y' ((hQ x' y').mp hxy))
  · intro h x y hxy
    exact (hP _ _).mpr (h (Q x) (Q y) ((hQ x y).mpr hxy))

/-- Composing a linear map `T` on the left by a two-way norm-parallel preserver `P` and on the
right by a surjective two-way norm-parallel preserver `Q` preserves the norm-parallel-preserver
property in both directions. -/
theorem preservesNormParallel_comp_iff {P : W →ₗ[𝕜] U₂} {Q : U₁ →ₗ[𝕜] V} {T : V →ₗ[𝕜] W}
    (hP : PreservesNormParallelBothWays P) (hQ : PreservesNormParallelBothWays Q)
    (hQ_surj : Function.Surjective Q) :
    PreservesNormParallel (P.comp (T.comp Q)) ↔ PreservesNormParallel T := by
  rw [preservesNormParallelBothWays_iff] at hP hQ
  rw [preservesNormParallel_iff, preservesNormParallel_iff]
  constructor
  · intro h x y hxy
    obtain ⟨x', rfl⟩ := hQ_surj x
    obtain ⟨y', rfl⟩ := hQ_surj y
    exact (hP _ _).mp (h x' y' ((hQ x' y').mp hxy))
  · intro h x y hxy
    exact (hP _ _).mpr (h (Q x) (Q y) ((hQ x y).mpr hxy))

end PreserverSemigroup

end NormedSpace

/-! ### Private Scalar Helpers -/

private lemma isNonnegReal_ofReal_pos_mul_iff {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 0 < r)
    {z : 𝕜} :
    RCLike.IsNonnegReal ((r : 𝕜) * z) ↔ RCLike.IsNonnegReal z := by
  refine ⟨fun h ↦ ?_, fun h ↦ (RCLike.isNonnegReal_ofReal_iff.mpr hr.le).mul h⟩
  have hprod := (RCLike.isNonnegReal_ofReal_iff.mpr (inv_nonneg.mpr hr.le)).mul h
  rwa [← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hr.ne', RCLike.ofReal_one,
    one_mul] at hprod

private lemma eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos {𝕜 : Type*} [RCLike 𝕜] {μ : 𝕜}
    (hμ : ‖μ‖ = 1) {r : ℝ} (hr : 0 < r) (h : RCLike.IsNonnegReal (μ * (r : 𝕜))) :
    μ = 1 := by
  obtain ⟨s, hs, hsr⟩ := RCLike.isNonnegReal_iff.mp h
  have hnorm : ‖μ * (r : 𝕜)‖ = ‖(s : 𝕜)‖ := congrArg norm hsr
  rw [norm_mul, hμ, one_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg hr.le,
    abs_of_nonneg hs] at hnorm
  subst hnorm
  exact mul_right_cancel₀ (RCLike.ofReal_ne_zero.mpr hr.ne') (by rw [one_mul, hsr])

private lemma eq_zero_of_isNonnegReal_and_neg {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (h₁ : RCLike.IsNonnegReal z) (h₂ : RCLike.IsNonnegReal (-z)) : z = 0 := by
  obtain ⟨hre₁, him₁⟩ := RCLike.isNonnegReal_iff_re_im.mp h₁
  obtain ⟨hre₂, -⟩ := RCLike.isNonnegReal_iff_re_im.mp h₂
  rw [map_neg] at hre₂
  have hre : RCLike.re z = 0 := by linarith
  exact RCLike.ext (by simp [hre]) (by simp [him₁])

/-! ### Coordinate Characterizations in `PiLp 1` and `PiLp ∞` and Matrix Equivalences -/

namespace PiLp

section CoordinateCharacterizations

private lemma norm_top_apply_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) (k : Fin n) : ‖x k‖ ≤ ‖x‖ := by
  rw [← PiLp.norm_ofLp]
  exact norm_le_pi_norm (WithLp.ofLp x) k

private lemma exists_norm_top_eq {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (x : PiLp ∞ (fun _ : Fin n ↦ 𝕜)) : ∃ k : Fin n, ‖x‖ = ‖x k‖ := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n ↦ ‖x i‖)
    Finset.univ_nonempty
  refine ⟨k, le_antisymm ?_ (norm_top_apply_le x k)⟩
  rw [← PiLp.norm_ofLp]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x k))).mpr fun i ↦ hk i (Finset.mem_univ i)

/-- Two vectors `x, y` in `PiLp 1 (fun _ : Fin n ↦ 𝕜)` form a TEA pair if and only if
`star (x k) * y k` is a nonnegative real scalar for every coordinate `k`. -/
theorem isTEAPair_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x y : PiLp 1 (fun _ : Fin n ↦ 𝕜)} :
    NormedSpace.IsTEAPair x y ↔
      ∀ k : Fin n, RCLike.IsNonnegReal (star (x k) * y k) := by
  rw [NormedSpace.isTEAPair_iff, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    ← Finset.sum_add_distrib]
  have hle : ∀ k ∈ (Finset.univ : Finset (Fin n)), ‖(x + y) k‖ ≤ ‖x k‖ + ‖y k‖ :=
    fun k _ ↦ norm_add_le (x k) (y k)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  simp only [Finset.mem_univ, PiLp.add_apply, RCLike.norm_add_eq_iff_isNonnegReal_conj_mul,
    forall_true_left]

/-- Two vectors `x, y` in `PiLp 1 (fun _ : Fin n ↦ 𝕜)` are norm-parallel if and only if there
exists a unimodular scalar `μ : 𝕜` (`‖μ‖ = 1`) such that `μ * star (x k) * y k` is a nonnegative
real scalar for every coordinate `k`. -/
theorem isNormParallel_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x y : PiLp 1 (fun _ : Fin n ↦ 𝕜)} :
    NormedSpace.IsNormParallel 𝕜 x y ↔
      ∃ μ : 𝕜, ‖μ‖ = 1 ∧
        ∀ k : Fin n, RCLike.IsNonnegReal (μ * star (x k) * y k) := by
  rw [NormedSpace.isNormParallel_iff_exists_isTEAPair]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [isTEAPair_one_iff]
  exact forall_congr' fun k ↦ by rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc]

/-- For nonempty `Fin n` (`[NeZero n]`), two vectors `x, y` in `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` form
a TEA pair if and only if there is an index `k : Fin n` at which both `x` and `y` attain their
`ℓ_∞` norms and `star (x k) * y k` is a nonnegative real scalar. -/
theorem isTEAPair_top_iff {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {x y : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} :
    NormedSpace.IsTEAPair x y ↔
      ∃ k : Fin n, ‖x‖ = ‖x k‖ ∧ ‖y‖ = ‖y k‖ ∧
        RCLike.IsNonnegReal (star (x k) * y k) := by
  rw [NormedSpace.isTEAPair_iff]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := exists_norm_top_eq (x + y)
    rw [PiLp.add_apply] at hk
    have htri : ‖x k + y k‖ ≤ ‖x k‖ + ‖y k‖ := norm_add_le (x k) (y k)
    have hxk : ‖x k‖ ≤ ‖x‖ := norm_top_apply_le x k
    have hyk : ‖y k‖ ≤ ‖y‖ := norm_top_apply_le y k
    have hadd_eq : ‖x k + y k‖ = ‖x k‖ + ‖y k‖ := by linarith
    exact ⟨k, by linarith, by linarith,
      RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mp hadd_eq⟩
  · rintro ⟨k, hxk, hyk, hnn⟩
    have hadd_eq : ‖x k + y k‖ = ‖x k‖ + ‖y k‖ :=
      RCLike.norm_add_eq_iff_isNonnegReal_conj_mul.mpr hnn
    have hle₁ : ‖x k + y k‖ ≤ ‖x + y‖ := by
      simpa only [PiLp.add_apply] using norm_top_apply_le (x + y) k
    have hle₂ : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
    linarith

/-- For nonempty `Fin n` (`[NeZero n]`), two vectors `x, y` in `PiLp ∞ (fun _ : Fin n ↦ 𝕜)` are
norm-parallel if and only if there is an index `k : Fin n` at which both `x` and `y` attain their
`ℓ_∞` norms. -/
theorem isNormParallel_top_iff {n : ℕ} [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    {x y : PiLp ∞ (fun _ : Fin n ↦ 𝕜)} :
    NormedSpace.IsNormParallel 𝕜 x y ↔
      ∃ k : Fin n, ‖x‖ = ‖x k‖ ∧ ‖y‖ = ‖y k‖ := by
  rw [NormedSpace.isNormParallel_iff_exists_isTEAPair]
  constructor
  · rintro ⟨μ, hμ, htea⟩
    obtain ⟨k, hxk, hyk, -⟩ := isTEAPair_top_iff.mp htea
    rw [norm_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, hμ, one_mul, one_mul] at hyk
    exact ⟨k, hxk, hyk⟩
  · rintro ⟨k, hxk, hyk⟩
    obtain ⟨μ, hμ, hμz⟩ := RCLike.exists_unimodular_mul_eq_norm (star (x k) * y k)
    refine ⟨μ, hμ, isTEAPair_top_iff.mpr ⟨k, hxk, ?_, ?_⟩⟩
    · rw [norm_smul, PiLp.smul_apply, smul_eq_mul, norm_mul, hμ, one_mul, one_mul, hyk]
    · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm, hμz]
      exact RCLike.isNonnegReal_ofReal_iff.mpr (norm_nonneg _)

end CoordinateCharacterizations

section MonomialInvariance

/-- Every monomial matrix induces a two-way TEA-pair preserver on `PiLp 1 (fun _ : Fin n ↦ 𝕜)`. -/
theorem preservesTEAPairsBothWays_matrixToLin_one_of_isMonomial {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : Matrix.IsMonomial M) :
    NormedSpace.PreservesTEAPairsBothWays (PiLp.matrixToLin 1 M) := by
  obtain ⟨hrow, hcol⟩ := Matrix.isMonomial_iff.mp hM
  choose f hf_ne hf_uniq using hrow
  choose g hg_ne _ using hcol
  have hfg : ∀ j : Fin n, f (g j) = j := fun j ↦ (hf_uniq (g j) j (hg_ne j)).symm
  have hmulVec (z : Fin n → 𝕜) (i : Fin n) : (M *ᵥ z) i = M i (f i) * z (f i) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (f i)]
    · intro j _ hj
      have hzero : M i j = 0 := by by_contra hne; exact hj (hf_uniq i j hne)
      rw [hzero, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ (f i))).elim
  rw [NormedSpace.preservesTEAPairsBothWays_iff]
  intro x y
  rw [isTEAPair_one_iff, isTEAPair_one_iff]
  have hrow_iff (i : Fin n) :
      RCLike.IsNonnegReal
          (star (PiLp.matrixToLin 1 M x i) * PiLp.matrixToLin 1 M y i) ↔
        RCLike.IsNonnegReal (star (x (f i)) * y (f i)) := by
    rw [PiLp.matrixToLin_apply, PiLp.matrixToLin_apply, hmulVec, hmulVec]
    have halg : star (M i (f i) * x (f i)) * (M i (f i) * y (f i)) =
        ((‖M i (f i)‖ ^ 2 : ℝ) : 𝕜) * (star (x (f i)) * y (f i)) := by
      calc star (M i (f i) * x (f i)) * (M i (f i) * y (f i))
          = (star (M i (f i)) * M i (f i)) * (star (x (f i)) * y (f i)) := by
            rw [star_mul]; ring
        _ = ((‖M i (f i)‖ ^ 2 : ℝ) : 𝕜) * (star (x (f i)) * y (f i)) := by
            rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
    rw [halg]
    exact isNonnegReal_ofReal_pos_mul_iff (sq_pos_of_pos (norm_pos_iff.mpr (hf_ne i)))
  exact ⟨fun h j ↦ by simpa only [hfg j] using (hrow_iff (g j)).mp (h (g j)),
    fun h i ↦ (hrow_iff i).mpr (h (f i))⟩

/-- Every monomial matrix induces a two-way norm-parallel preserver on
`PiLp 1 (fun _ : Fin n ↦ 𝕜)`. -/
theorem preservesNormParallelBothWays_matrixToLin_one_of_isMonomial {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : Matrix.IsMonomial M) :
    NormedSpace.PreservesNormParallelBothWays (PiLp.matrixToLin 1 M) :=
  (preservesTEAPairsBothWays_matrixToLin_one_of_isMonomial hM).preservesNormParallelBothWays

/-- For monomial matrices `P` and `Q`, a linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserves
TEA pairs if and only if `(matrixToLin 1 P) ∘ₗ T ∘ₗ (matrixToLin 1 Q)` preserves TEA pairs. -/
theorem preservesTEAPairs_one_comp_monomial_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsMonomial P) (hQ : Matrix.IsMonomial Q)
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesTEAPairs
        ((PiLp.matrixToLin 1 P).comp (T.comp (PiLp.matrixToLin 1 Q))) ↔
      NormedSpace.PreservesTEAPairs T :=
  NormedSpace.preservesTEAPairs_comp_iff
    (preservesTEAPairsBothWays_matrixToLin_one_of_isMonomial hP)
    (preservesTEAPairsBothWays_matrixToLin_one_of_isMonomial hQ)
    ((PiLp.bijective_matrixToLin_iff_isUnit 1 Q).mpr hQ.isUnit).surjective

/-- For monomial matrices `P` and `Q`, a linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserves
norm-parallel pairs if and only if `(matrixToLin 1 P) ∘ₗ T ∘ₗ (matrixToLin 1 Q)` preserves
norm-parallel pairs. -/
theorem preservesNormParallel_one_comp_monomial_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsMonomial P) (hQ : Matrix.IsMonomial Q)
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel
        ((PiLp.matrixToLin 1 P).comp (T.comp (PiLp.matrixToLin 1 Q))) ↔
      NormedSpace.PreservesNormParallel T :=
  NormedSpace.preservesNormParallel_comp_iff
    (preservesNormParallelBothWays_matrixToLin_one_of_isMonomial hP)
    (preservesNormParallelBothWays_matrixToLin_one_of_isMonomial hQ)
    ((PiLp.bijective_matrixToLin_iff_isUnit 1 Q).mpr hQ.isUnit).surjective

/-- For monomial matrices `P` and `Q`, `P * A * Q` preserves `ℓ₁` TEA pairs if and only if `A`
does. -/
theorem preservesTEAPairs_matrixToLin_one_mul_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsMonomial P) (hQ : Matrix.IsMonomial Q)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesTEAPairs (PiLp.matrixToLin 1 (P * A * Q)) ↔
      NormedSpace.PreservesTEAPairs (PiLp.matrixToLin 1 A) := by
  rw [Matrix.mul_assoc, PiLp.matrixToLin_mul, PiLp.matrixToLin_mul]
  exact preservesTEAPairs_one_comp_monomial_iff hP hQ (PiLp.matrixToLin 1 A)

/-- For monomial matrices `P` and `Q`, `P * A * Q` preserves `ℓ₁` norm-parallel pairs if and only
if `A` does. -/
theorem preservesNormParallel_matrixToLin_one_mul_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsMonomial P) (hQ : Matrix.IsMonomial Q)
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesNormParallel (PiLp.matrixToLin 1 (P * A * Q)) ↔
      NormedSpace.PreservesNormParallel (PiLp.matrixToLin 1 A) := by
  rw [Matrix.mul_assoc, PiLp.matrixToLin_mul, PiLp.matrixToLin_mul]
  exact preservesNormParallel_one_comp_monomial_iff hP hQ (PiLp.matrixToLin 1 A)

/-- Every generalized permutation matrix induces a two-way TEA-pair preserver on
`PiLp p (fun _ : Fin n ↦ 𝕜)` for `1 ≤ p` (including `p = ∞`). -/
theorem preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {U : Matrix (Fin n) (Fin n) 𝕜} (hU : Matrix.IsGeneralizedPermutation U) :
    NormedSpace.PreservesTEAPairsBothWays (PiLp.matrixToLin p U) := by
  refine NormedSpace.preservesTEAPairsBothWays_of_smul_isometry zero_lt_one fun x ↦ ?_
  rw [one_mul]
  exact hU.norm_toLp_mulVec_eq p (WithLp.ofLp x)

/-- For generalized permutation matrices `P` and `Q` and `1 ≤ p` (including `p = ∞`), a linear
map `T` on `PiLp p (fun _ : Fin n ↦ 𝕜)` preserves TEA pairs if and only if
`(matrixToLin p P) ∘ₗ T ∘ₗ (matrixToLin p Q)` preserves TEA pairs. -/
theorem preservesTEAPairs_comp_generalizedPermutation_iff
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsGeneralizedPermutation P)
    (hQ : Matrix.IsGeneralizedPermutation Q)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesTEAPairs
        ((PiLp.matrixToLin p P).comp (T.comp (PiLp.matrixToLin p Q))) ↔
      NormedSpace.PreservesTEAPairs T :=
  NormedSpace.preservesTEAPairs_comp_iff
    (preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation p hP)
    (preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation p hQ)
    ((PiLp.bijective_matrixToLin_iff_isUnit p Q).mpr
      (Matrix.IsGeneralizedPermutation.isMonomial hQ).isUnit).surjective

/-- For generalized permutation matrices `P` and `Q` and `1 ≤ p` (including `p = ∞`), a linear
map `T` on `PiLp p (fun _ : Fin n ↦ 𝕜)` preserves norm-parallel pairs if and only if
`(matrixToLin p P) ∘ₗ T ∘ₗ (matrixToLin p Q)` preserves norm-parallel pairs. -/
theorem preservesNormParallel_comp_generalizedPermutation_iff
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsGeneralizedPermutation P)
    (hQ : Matrix.IsGeneralizedPermutation Q)
    (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel
        ((PiLp.matrixToLin p P).comp (T.comp (PiLp.matrixToLin p Q))) ↔
      NormedSpace.PreservesNormParallel T :=
  NormedSpace.preservesNormParallel_comp_iff
    (preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation p
      hP).preservesNormParallelBothWays
    (preservesTEAPairsBothWays_matrixToLin_of_isGeneralizedPermutation p
      hQ).preservesNormParallelBothWays
    ((PiLp.bijective_matrixToLin_iff_isUnit p Q).mpr
      (Matrix.IsGeneralizedPermutation.isMonomial hQ).isUnit).surjective

/-- For generalized permutation matrices `P` and `Q` and `1 ≤ p` (including `p = ∞`), `P * A * Q`
preserves `ℓ_p` TEA pairs if and only if `A` does. -/
theorem preservesTEAPairs_matrixToLin_mul_of_isGeneralizedPermutation_iff
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsGeneralizedPermutation P)
    (hQ : Matrix.IsGeneralizedPermutation Q) (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesTEAPairs (PiLp.matrixToLin p (P * A * Q)) ↔
      NormedSpace.PreservesTEAPairs (PiLp.matrixToLin p A) := by
  rw [Matrix.mul_assoc, PiLp.matrixToLin_mul, PiLp.matrixToLin_mul]
  exact preservesTEAPairs_comp_generalizedPermutation_iff p hP hQ (PiLp.matrixToLin p A)

/-- For generalized permutation matrices `P` and `Q` and `1 ≤ p` (including `p = ∞`), `P * A * Q`
preserves `ℓ_p` norm-parallel pairs if and only if `A` does. -/
theorem preservesNormParallel_matrixToLin_mul_of_isGeneralizedPermutation_iff
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {P Q : Matrix (Fin n) (Fin n) 𝕜} (hP : Matrix.IsGeneralizedPermutation P)
    (hQ : Matrix.IsGeneralizedPermutation Q) (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesNormParallel (PiLp.matrixToLin p (P * A * Q)) ↔
      NormedSpace.PreservesNormParallel (PiLp.matrixToLin p A) := by
  rw [Matrix.mul_assoc, PiLp.matrixToLin_mul, PiLp.matrixToLin_mul]
  exact preservesNormParallel_comp_generalizedPermutation_iff p hP hQ (PiLp.matrixToLin p A)

end MonomialInvariance

/-! ### Rank-At-Most-One Characterizations -/

section RankAtMostOne

/-- The matrix of `T` on `PiLp p (fun _ : Fin n ↦ 𝕜)` is an outer product `Matrix.vecMulVec v u`
if and only if `T` has the form `x ↦ f x • v` for some linear functional `f` and vector `v`. -/
theorem exists_eq_vecMulVec_linToMatrix_iff_exists_dual_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    (∃ u v : Fin n → 𝕜, PiLp.linToMatrix p T = Matrix.vecMulVec v u) ↔
      ∃ (f : Module.Dual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)))
        (v : PiLp p (fun _ : Fin n ↦ 𝕜)), ∀ x, T x = f x • v := by
  constructor
  · rintro ⟨u, v, hmat⟩
    let f : Module.Dual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)) :=
      ∑ j : Fin n, u j • PiLp.projₗ p (fun _ : Fin n ↦ 𝕜) j
    refine ⟨f, WithLp.toLp p v, fun x ↦ ?_⟩
    ext i
    have hT : T x i = PiLp.matrixToLin p (PiLp.linToMatrix p T) x i := by
      rw [PiLp.matrixToLin_linToMatrix]
    rw [hT, hmat, PiLp.matrixToLin_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
    have hf_apply : f x = ∑ j : Fin n, u j * x j := by
      simp only [f, LinearMap.sum_apply, LinearMap.smul_apply, PiLp.projₗ_apply, smul_eq_mul]
    rw [hf_apply, Finset.sum_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨f, v, hT⟩
    refine ⟨fun j ↦ f (PiLp.single p j 1), WithLp.ofLp v, Matrix.ext fun i j ↦ ?_⟩
    rw [PiLp.linToMatrix_apply, hT, PiLp.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_comm]

/-- The matrix of `T` on `PiLp p (fun _ : Fin n ↦ 𝕜)` is an outer product `Matrix.vecMulVec v u`
if and only if `Module.finrank 𝕜 (LinearMap.range T) ≤ 1`. -/
theorem exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    (∃ u v : Fin n → 𝕜, PiLp.linToMatrix p T = Matrix.vecMulVec v u) ↔
      Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  constructor
  · intro h
    obtain ⟨f, v, hT⟩ := (exists_eq_vecMulVec_linToMatrix_iff_exists_dual_smul p T).mp h
    have hsub : LinearMap.range T ≤ Submodule.span 𝕜 {v} := by
      rintro _ ⟨x, rfl⟩
      rw [hT x]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
    refine (Submodule.finrank_mono hsub).trans ?_
    by_cases hv : v = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · exact (finrank_span_singleton hv).le
  · intro h
    obtain ⟨v₀, hv₀⟩ := (finrank_le_one_iff (K := 𝕜) (V := LinearMap.range T)).mp h
    let v : PiLp p (fun _ : Fin n ↦ 𝕜) := v₀.1
    by_cases hv : v = 0
    · refine ⟨0, 0, Matrix.ext fun i j ↦ ?_⟩
      obtain ⟨c, hc⟩ := hv₀ ⟨T (PiLp.single p j 1), LinearMap.mem_range_self T _⟩
      have hTj : T (PiLp.single p j 1) = 0 := by
        have hval : c • v = T (PiLp.single p j 1) := congrArg Subtype.val hc
        rwa [hv, smul_zero, eq_comm] at hval
      rw [PiLp.linToMatrix_apply, hTj, PiLp.zero_apply, Matrix.vecMulVec_apply, Pi.zero_apply,
        zero_mul]
    · have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (PiLp.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨fun j ↦ T (PiLp.single p j 1) i₀ * (v i₀)⁻¹, WithLp.ofLp v,
        Matrix.ext fun i j ↦ ?_⟩
      obtain ⟨c, hc⟩ := hv₀ ⟨T (PiLp.single p j 1), LinearMap.mem_range_self T _⟩
      have hval : c • v = T (PiLp.single p j 1) := congrArg Subtype.val hc
      have hi₀_eq : c * v i₀ = T (PiLp.single p j 1) i₀ := by
        simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg (fun w ↦ w i₀) hval
      have hc_eq : c = T (PiLp.single p j 1) i₀ * (v i₀)⁻¹ := by
        rw [← hi₀_eq, mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
      have hi_eq : c * v i = T (PiLp.single p j 1) i := by
        simpa only [PiLp.smul_apply, smul_eq_mul] using congrArg (fun w ↦ w i) hval
      rw [PiLp.linToMatrix_apply, ← hi_eq, hc_eq, Matrix.vecMulVec_apply, mul_comm]

/-- A linear map `T` on `PiLp p (fun _ : Fin n ↦ 𝕜)` has the form `x ↦ f x • v` for some linear
functional `f` and vector `v` if and only if `Module.finrank 𝕜 (LinearMap.range T) ≤ 1`. -/
theorem exists_dual_smul_iff_finrank_range_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) (T : PiLp p (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp p (fun _ : Fin n ↦ 𝕜)) :
    (∃ (f : Module.Dual 𝕜 (PiLp p (fun _ : Fin n ↦ 𝕜)))
      (v : PiLp p (fun _ : Fin n ↦ 𝕜)), ∀ x, T x = f x • v) ↔
      Module.finrank 𝕜 (LinearMap.range T) ≤ 1 :=
  (exists_eq_vecMulVec_linToMatrix_iff_exists_dual_smul p T).symm.trans
    (exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one p T)

end RankAtMostOne

/-! ### Private Helpers for `ℓ₁` Preserver Classification -/

section ClassificationHelpers

private lemma single_one_tea {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (j : Fin n) {c b : 𝕜}
    (hcb : RCLike.IsNonnegReal (star c * b)) :
    NormedSpace.IsTEAPair
      (PiLp.single 1 j c : PiLp 1 (fun _ : Fin n ↦ 𝕜))
      (PiLp.single 1 j b : PiLp 1 (fun _ : Fin n ↦ 𝕜)) := by
  rw [isTEAPair_one_iff]
  intro k
  by_cases hkj : k = j
  · subst hkj; simpa only [PiLp.single_eq_same] using hcb
  · rw [PiLp.single_eq_of_ne 1 hkj, star_zero, zero_mul]
    exact RCLike.isNonnegReal_zero

private lemma disjoint_tea_add {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {x₁ y₁ x₂ y₂ : PiLp 1 (fun _ : Fin n ↦ 𝕜)}
    (h₁ : NormedSpace.IsTEAPair x₁ y₁) (h₂ : NormedSpace.IsTEAPair x₂ y₂)
    (hdisj : ∀ k : Fin n, (x₁ k = 0 ∧ y₁ k = 0) ∨ (x₂ k = 0 ∧ y₂ k = 0)) :
    NormedSpace.IsTEAPair (x₁ + x₂) (y₁ + y₂) := by
  rw [isTEAPair_one_iff] at h₁ h₂ ⊢
  intro k
  simp only [PiLp.add_apply]
  rcases hdisj k with ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
  · rw [hx₁, hy₁, zero_add, zero_add]; exact h₂ k
  · rw [hx₂, hy₂, add_zero, add_zero]; exact h₁ k

private lemma two_scaled_single_tea {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {j₁ j₂ : Fin n}
    (hjj : j₁ ≠ j₂) (u₁ u₂ c₁ c₂ b₁ b₂ : 𝕜)
    (h₁ : RCLike.IsNonnegReal (star c₁ * b₁)) (h₂ : RCLike.IsNonnegReal (star c₂ * b₂)) :
    NormedSpace.IsTEAPair
      ((c₁ * u₁) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
        (c₂ * u₂) • PiLp.single 1 j₂ 1)
      ((b₁ * u₁) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
        (b₂ * u₂) • PiLp.single 1 j₂ 1) := by
  have hsmul (j : Fin n) (s : 𝕜) :
      s • (PiLp.single 1 j 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) = PiLp.single 1 j s := by
    ext k
    simp only [PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hsmul, hsmul, hsmul, hsmul]
  have hmul_nn (c b u : 𝕜) (h : RCLike.IsNonnegReal (star c * b)) :
      RCLike.IsNonnegReal (star (c * u) * (b * u)) := by
    have heq : star (c * u) * (b * u) = (star u * u) * (star c * b) := by rw [star_mul']; ring
    exact heq ▸ (RCLike.isNonnegReal_conj_mul_self u).mul h
  refine disjoint_tea_add (single_one_tea j₁ (hmul_nn c₁ b₁ u₁ h₁))
    (single_one_tea j₂ (hmul_nn c₂ b₂ u₂ h₂)) fun k ↦ ?_
  by_cases hkj : k = j₁
  · subst hkj; exact Or.inr ⟨PiLp.single_eq_of_ne 1 hjj _, PiLp.single_eq_of_ne 1 hjj _⟩
  · exact Or.inl ⟨PiLp.single_eq_of_ne 1 hkj _, PiLp.single_eq_of_ne 1 hkj _⟩

private lemma lin_two_scaled_single_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜))
    (j₁ j₂ i : Fin n) (s₁ s₂ : 𝕜) :
    T (s₁ • PiLp.single 1 j₁ 1 + s₂ • PiLp.single 1 j₂ 1) i =
      s₁ * PiLp.linToMatrix 1 T i j₁ + s₂ * PiLp.linToMatrix 1 T i j₂ := by
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.linToMatrix_apply]

/-- First part of the `2 × 2` Case-1 analysis: if `((m : 𝕜) + a) * (1 + (m : 𝕜) * star a)` is
nonnegative real for every `m > 0`, then `a` is itself a nonnegative real scalar. -/
private lemma isNonnegReal_of_forall_pos_quadratic {𝕜 : Type*} [RCLike 𝕜] {a : 𝕜}
    (hpair : ∀ m : ℝ, 0 < m → RCLike.IsNonnegReal (((m : 𝕜) + a) * (1 + (m : 𝕜) * star a))) :
    RCLike.IsNonnegReal a := by
  have him_a : RCLike.im a = 0 := by
    have h2 := (RCLike.isNonnegReal_iff_re_im.mp (hpair 2 (by norm_num))).2
    have hexp : (((2 : ℝ) : 𝕜) + a) * (1 + ((2 : ℝ) : 𝕜) * star a) =
        (((2 + 2 * ‖a‖ ^ 2 : ℝ) : 𝕜)) + a + ((4 : ℝ) : 𝕜) * star a := by
      have haa : a * star a = ((‖a‖ ^ 2 : ℝ) : 𝕜) := by
        rw [mul_comm, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_pow]
      calc
        (((2 : ℝ) : 𝕜) + a) * (1 + ((2 : ℝ) : 𝕜) * star a) =
            ((2 : ℝ) : 𝕜) + ((2 : ℝ) : 𝕜) * (a * star a) + a +
              (((2 : ℝ) * (2 : ℝ) : ℝ) : 𝕜) * star a := by push_cast; ring
        _ = (((2 + 2 * ‖a‖ ^ 2 : ℝ) : 𝕜)) + a + ((4 : ℝ) : 𝕜) * star a := by
          rw [haa]; push_cast; ring
    rw [hexp] at h2
    simp only [map_add, RCLike.ofReal_im, RCLike.mul_im, RCLike.ofReal_re, RCLike.star_def,
      RCLike.conj_im, zero_mul, add_zero, zero_add] at h2
    linarith
  let r : ℝ := RCLike.re a
  have ha_real : a = (r : 𝕜) := RCLike.ext (by simp [r]) (by simp [him_a])
  have hr_nonneg : 0 ≤ r := by
    by_contra hlt
    push Not at hlt
    let p : ℝ := -r
    have hp : 0 < p := neg_pos.mpr hlt
    let m : ℝ := min (p / 2) (1 / (2 * p))
    have hm_pos : 0 < m := lt_min (half_pos hp) (one_div_pos.mpr (by positivity))
    have hmr_neg : m + r < 0 := by linarith [min_le_left (p / 2) (1 / (2 * p))]
    have h1mr_pos : 0 < 1 + m * r := by
      have hmp : m * p ≤ 1 / 2 := by
        calc
          m * p ≤ (1 / (2 * p)) * p :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
          _ = 1 / 2 := by field_simp [hp.ne']
      linarith
    have hnn := hpair m hm_pos
    rw [ha_real, RCLike.star_def, RCLike.conj_ofReal] at hnn
    have hcast : ((m : 𝕜) + (r : 𝕜)) * (1 + (m : 𝕜) * (r : 𝕜)) =
        (((m + r) * (1 + m * r) : ℝ) : 𝕜) := by push_cast; ring
    rw [hcast, RCLike.isNonnegReal_ofReal_iff] at hnn
    linarith [mul_neg_of_neg_of_pos hmr_neg h1mr_pos]
  exact ⟨r, hr_nonneg, ha_real⟩

/-- Key `2 × 2` obstruction (Case 1): in a norm-parallel preserver `T` on `PiLp 1`, two rows
`i₁, i₂` cannot have columns `j₁ ≠ j₂` where `A i₁ j₁ ≠ 0`, `A i₁ j₂ ≠ 0`, `A i₂ j₁ ≠ 0`, and
the column ratios `A i₂ j₁ * (A i₁ j₁)⁻¹ ≠ A i₂ j₂ * (A i₁ j₂)⁻¹` differ. -/
private lemma not_unequal_ratios_of_preservesNormParallel {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) {i₁ i₂ j₁ j₂ : Fin n} (hjj : j₁ ≠ j₂)
    (h₁₁ : PiLp.linToMatrix 1 T i₁ j₁ ≠ 0) (h₁₂ : PiLp.linToMatrix 1 T i₁ j₂ ≠ 0)
    (h₂₁ : PiLp.linToMatrix 1 T i₂ j₁ ≠ 0) :
    PiLp.linToMatrix 1 T i₂ j₁ * (PiLp.linToMatrix 1 T i₁ j₁)⁻¹ =
      PiLp.linToMatrix 1 T i₂ j₂ * (PiLp.linToMatrix 1 T i₁ j₂)⁻¹ := by
  set A := PiLp.linToMatrix 1 T
  by_contra hne
  let d : 𝕜 := A i₂ j₁ * (A i₁ j₁)⁻¹
  have hd_ne : d ≠ 0 := mul_ne_zero h₂₁ (inv_ne_zero h₁₁)
  let a : 𝕜 := (A i₂ j₂ * (A i₁ j₂)⁻¹) * d⁻¹
  have ha_ne_one : a ≠ 1 := fun ha1 ↦ hne <| by
    have hmul := congrArg (· * d) ha1
    dsimp only [a] at hmul
    rwa [inv_mul_cancel_right₀ hd_ne, one_mul, eq_comm] at hmul
  have hd_eq : A i₂ j₂ * (A i₁ j₂)⁻¹ = d * a := by
    dsimp only [a]; rw [mul_comm d, inv_mul_cancel_right₀ hd_ne]
  have ha_nn : RCLike.IsNonnegReal a := isNonnegReal_of_forall_pos_quadratic fun m hm ↦ by
    let x := ((m : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
      (star a * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
    let y := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
      (((m : 𝕜) * star a) * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
    have hnn₁ : RCLike.IsNonnegReal (star (m : 𝕜) * (1 : 𝕜)) := by
      rw [RCLike.star_def, RCLike.conj_ofReal, mul_one]
      exact RCLike.isNonnegReal_ofReal_iff.mpr hm.le
    have hnn₂ : RCLike.IsNonnegReal (star (star a) * ((m : 𝕜) * star a)) := by
      have heq : star (star a) * ((m : 𝕜) * star a) = (m : 𝕜) * (star a * a) := by
        rw [star_star]; ring
      exact heq ▸ (RCLike.isNonnegReal_ofReal_iff.mpr hm.le).mul
        (RCLike.isNonnegReal_conj_mul_self a)
    have htea := two_scaled_single_tea hjj (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ (m : 𝕜) (star a) 1
      ((m : 𝕜) * star a) hnn₁ hnn₂
    obtain ⟨μ, hμ, hcoord⟩ := isNormParallel_one_iff.mp
      ((NormedSpace.preservesNormParallel_iff.mp hT) x y htea.isNormParallel)
    have hTx₁ : T x i₁ = (m : 𝕜) + star a := by
      rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₁₂, mul_one]
    have hTy₁ : T y i₁ = 1 + (m : 𝕜) * star a := by
      rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₁₂, mul_one]
    have hTx₂ : T x i₂ = d * (((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
      rw [lin_two_scaled_single_apply]
      calc (m : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + star a * (A i₁ j₂)⁻¹ * A i₂ j₂
          = (m : 𝕜) * d + star a * (d * a) := by rw [← hd_eq]; ring
        _ = d * ((m : 𝕜) + star a * a) := by ring
        _ = d * (((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_add, RCLike.ofReal_pow]
    have hTy₂ : T y i₂ = d * (((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
      rw [lin_two_scaled_single_apply]
      calc (1 : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + (m : 𝕜) * star a * (A i₁ j₂)⁻¹ * A i₂ j₂
          = d + (m : 𝕜) * star a * (d * a) := by rw [← hd_eq]; ring
        _ = d * (1 + (m : 𝕜) * (star a * a)) := by ring
        _ = d * (((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)) := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_add, RCLike.ofReal_one,
            RCLike.ofReal_mul, RCLike.ofReal_pow]
    let q : ℝ := ‖d‖ ^ 2 * (m + ‖a‖ ^ 2) * (1 + m * ‖a‖ ^ 2)
    have hq_pos : 0 < q := mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
      (add_pos_of_pos_of_nonneg hm (sq_nonneg _)))
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hm.le (sq_nonneg _)))
    have hi₂ := hcoord i₂
    rw [hTx₂, hTy₂] at hi₂
    have hi₂_alg : μ * star (d * ((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) *
        (d * ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜)) = μ * (q : 𝕜) := by
      calc μ * star (d * ((m + ‖a‖ ^ 2 : ℝ) : 𝕜)) * (d * ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜))
          = μ * ((star d * d) * (star ((m + ‖a‖ ^ 2 : ℝ) : 𝕜) *
              ((1 + m * ‖a‖ ^ 2 : ℝ) : 𝕜))) := by rw [star_mul]; ring
        _ = μ * (q : 𝕜) := by
          simp only [q, RCLike.star_def, RCLike.conj_mul, RCLike.conj_ofReal]; push_cast; ring
    rw [hi₂_alg] at hi₂
    have hμ1 : μ = 1 := eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos hμ hq_pos hi₂
    have hi₁ := hcoord i₁
    rwa [hμ1, one_mul, hTx₁, hTy₁, star_add, RCLike.star_def, RCLike.conj_ofReal,
      ← RCLike.star_def, star_star] at hi₁
  obtain ⟨r, hr_nonneg, ha_real⟩ := RCLike.isNonnegReal_iff.mp ha_nn
  have hr_ne_one : r ≠ 1 := fun hr1 ↦ ha_ne_one (by rw [ha_real, hr1, RCLike.ofReal_one])
  let m : ℝ := (1 + r) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith
  have hm_ne_one : m - 1 ≠ 0 := fun hm1 ↦ hr_ne_one (by dsimp only [m] at hm1; linarith)
  let x₂ := ((m : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
    ((-1 : 𝕜) * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
  let y₂ := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
    ((-(m : 𝕜)) * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
  have hnn_m : RCLike.IsNonnegReal (m : 𝕜) := RCLike.isNonnegReal_ofReal_iff.mpr hm_pos.le
  have htea₂ : NormedSpace.IsTEAPair x₂ y₂ :=
    two_scaled_single_tea hjj (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ (m : 𝕜) (-1) 1 (-(m : 𝕜))
      (by simpa [RCLike.star_def] using hnn_m) (by simpa using hnn_m)
  obtain ⟨μ, hμ, hcoord₂⟩ := isNormParallel_one_iff.mp
    ((NormedSpace.preservesNormParallel_iff.mp hT) x₂ y₂ htea₂.isNormParallel)
  have hTx₂_₁ : T x₂ i₁ = ((m - 1 : ℝ) : 𝕜) := by
    rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
      inv_mul_cancel₀ h₁₂, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one]; ring
  have hTy₂_₁ : T y₂ i₁ = ((1 - m : ℝ) : 𝕜) := by
    rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁₁, mul_one, mul_assoc,
      inv_mul_cancel₀ h₁₂, mul_one, RCLike.ofReal_sub, RCLike.ofReal_one]; ring
  have hTx₂_₂ : T x₂ i₂ = d * (((m - r : ℝ) : 𝕜)) := by
    rw [lin_two_scaled_single_apply]
    calc (m : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + (-1 : 𝕜) * (A i₁ j₂)⁻¹ * A i₂ j₂
        = (m : 𝕜) * d - (A i₂ j₂ * (A i₁ j₂)⁻¹) := by ring
      _ = d * (((m - r : ℝ) : 𝕜)) := by rw [hd_eq, ha_real, RCLike.ofReal_sub]; ring
  have hTy₂_₂ : T y₂ i₂ = d * (((1 - r * m : ℝ) : 𝕜)) := by
    rw [lin_two_scaled_single_apply]
    calc (1 : 𝕜) * (A i₁ j₁)⁻¹ * A i₂ j₁ + -(m : 𝕜) * (A i₁ j₂)⁻¹ * A i₂ j₂
        = d - (m : 𝕜) * (A i₂ j₂ * (A i₁ j₂)⁻¹) := by ring
      _ = d * (((1 - r * m : ℝ) : 𝕜)) := by rw [hd_eq, ha_real]; push_cast; ring
  have hi₁_₂ := hcoord₂ i₁
  rw [hTx₂_₁, hTy₂_₁] at hi₁_₂
  have hi₁_alg : μ * star ((m - 1 : ℝ) : 𝕜) * ((1 - m : ℝ) : 𝕜) =
      (-μ) * (((m - 1) ^ 2 : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal]; push_cast; ring
  rw [hi₁_alg] at hi₁_₂
  have hnegμ : -μ = 1 :=
    eq_one_of_norm_eq_one_of_isNonnegReal_mul_pos (by rw [norm_neg, hμ])
      (sq_pos_of_ne_zero hm_ne_one) hi₁_₂
  have hμ_neg_one : μ = -1 := by simpa using congrArg Neg.neg hnegμ
  have hi₂_₂ := hcoord₂ i₂
  rw [hμ_neg_one, hTx₂_₂, hTy₂_₂] at hi₂_₂
  have hi₂_alg : (-1 : 𝕜) * star (d * ((m - r : ℝ) : 𝕜)) * (d * ((1 - r * m : ℝ) : 𝕜)) =
      (((-‖d‖ ^ 2 * (m - r) * (1 - r * m) : ℝ) : 𝕜)) := by
    calc (-1 : 𝕜) * star (d * ((m - r : ℝ) : 𝕜)) * (d * ((1 - r * m : ℝ) : 𝕜))
        = (-1 : 𝕜) * (star d * d) *
            (star ((m - r : ℝ) : 𝕜) * ((1 - r * m : ℝ) : 𝕜)) := by rw [star_mul]; ring
      _ = (((-‖d‖ ^ 2 * (m - r) * (1 - r * m) : ℝ) : 𝕜)) := by
        simp only [RCLike.star_def, RCLike.conj_mul, RCLike.conj_ofReal]; push_cast; ring
  rw [hi₂_alg, RCLike.isNonnegReal_ofReal_iff] at hi₂_₂
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hpoly_pos : 0 < (m - r) * (1 - r * m) := by
    have hfactor : (m - r) * (1 - r * m) = (1 - r) ^ 2 * (2 + r) / 4 := by dsimp only [m]; ring
    have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr_ne_one.symm)
    rw [hfactor]; positivity
  nlinarith

/-- Key `2 × 3` obstruction (Case 2b): in a norm-parallel preserver `T` on `PiLp 1`, we cannot
have columns `j₁, j₂, j₃` pairwise distinct with `A i₁ j₁ ≠ 0`, `A i₁ j₂ ≠ 0`, `A i₁ j₃ = 0`,
`A i₂ j₁ = 0`, `A i₂ j₂ = 0`, and `A i₂ j₃ ≠ 0`. -/
private lemma not_disjoint_two_one_of_preservesNormParallel {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)}
    (hT : NormedSpace.PreservesNormParallel T) {i₁ i₂ j₁ j₂ j₃ : Fin n}
    (hj₁₂ : j₁ ≠ j₂) (hj₁₃ : j₁ ≠ j₃) (hj₂₃ : j₂ ≠ j₃)
    (h₁₁ : PiLp.linToMatrix 1 T i₁ j₁ ≠ 0) (h₁₂ : PiLp.linToMatrix 1 T i₁ j₂ ≠ 0)
    (h₁₃ : PiLp.linToMatrix 1 T i₁ j₃ = 0)
    (h₂₁ : PiLp.linToMatrix 1 T i₂ j₁ = 0) (h₂₂ : PiLp.linToMatrix 1 T i₂ j₂ = 0)
    (h₂₃ : PiLp.linToMatrix 1 T i₂ j₃ ≠ 0) : False := by
  let A := PiLp.linToMatrix 1 T
  let x₁₂ := ((2 : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
    ((-1 : 𝕜) * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
  let y₁₂ := ((1 : 𝕜) * (A i₁ j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
    ((-2 : 𝕜) * (A i₁ j₂)⁻¹) • PiLp.single 1 j₂ 1
  let z₃ := (A i₂ j₃)⁻¹ • (PiLp.single 1 j₃ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜))
  have h2nn : RCLike.IsNonnegReal (2 : 𝕜) := ⟨2, by norm_num, (RCLike.ofReal_ofNat 2).symm⟩
  have htea₁₂ : NormedSpace.IsTEAPair x₁₂ y₁₂ := by
    refine two_scaled_single_tea hj₁₂ (A i₁ j₁)⁻¹ (A i₁ j₂)⁻¹ 2 (-1) 1 (-2) ?_ ?_
    · simpa using h2nn
    · have h : star (-1 : 𝕜) * (-2 : 𝕜) = (2 : 𝕜) := by norm_num
      rwa [h]
  have hz₃_single : z₃ = PiLp.single 1 j₃ (A i₂ j₃)⁻¹ := by
    ext k
    simp only [z₃, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have htea₃ : NormedSpace.IsTEAPair z₃ z₃ := by
    rw [hz₃_single]; exact single_one_tea j₃ (RCLike.isNonnegReal_conj_mul_self _)
  have htea : NormedSpace.IsTEAPair (x₁₂ + z₃) (y₁₂ + z₃) := by
    refine disjoint_tea_add htea₁₂ htea₃ fun k ↦ ?_
    by_cases hkj₃ : k = j₃
    · subst hkj₃; left
      simp only [x₁₂, y₁₂, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_of_ne 1 hj₁₃.symm,
        PiLp.single_eq_of_ne 1 hj₂₃.symm, smul_zero, add_zero, and_self]
    · right
      rw [hz₃_single, PiLp.single_eq_of_ne 1 hkj₃]
      exact ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, hcoord⟩ := isNormParallel_one_iff.mp
    ((NormedSpace.preservesNormParallel_iff.mp hT) (x₁₂ + z₃) (y₁₂ + z₃) htea.isNormParallel)
  have hTz₃_₁ : T z₃ i₁ = 0 := by
    simp only [z₃, map_smul, PiLp.smul_apply, smul_eq_mul, ← PiLp.linToMatrix_apply, h₁₃, mul_zero]
  have hTz₃_₂ : T z₃ i₂ = 1 := by
    simp only [z₃, map_smul, PiLp.smul_apply, smul_eq_mul, ← PiLp.linToMatrix_apply]
    exact inv_mul_cancel₀ h₂₃
  have hTx_₁ : T (x₁₂ + z₃) i₁ = 1 := by
    rw [map_add, PiLp.add_apply, hTz₃_₁, add_zero, lin_two_scaled_single_apply, mul_assoc,
      inv_mul_cancel₀ h₁₁, mul_one, mul_assoc, inv_mul_cancel₀ h₁₂, mul_one]; norm_num
  have hTy_₁ : T (y₁₂ + z₃) i₁ = -1 := by
    rw [map_add, PiLp.add_apply, hTz₃_₁, add_zero, lin_two_scaled_single_apply, mul_assoc,
      inv_mul_cancel₀ h₁₁, mul_one, mul_assoc, inv_mul_cancel₀ h₁₂, mul_one]; norm_num
  have hTx_₂ : T (x₁₂ + z₃) i₂ = 1 := by
    rw [map_add, PiLp.add_apply, hTz₃_₂, lin_two_scaled_single_apply, h₂₁, h₂₂]; norm_num
  have hTy_₂ : T (y₁₂ + z₃) i₂ = 1 := by
    rw [map_add, PiLp.add_apply, hTz₃_₂, lin_two_scaled_single_apply, h₂₁, h₂₂]; norm_num
  have hi₁ := hcoord i₁
  have hi₂ := hcoord i₂
  rw [hTx_₁, hTy_₁, star_one, mul_one, mul_neg, mul_one] at hi₁
  rw [hTx_₂, hTy_₂, star_one, mul_one, mul_one] at hi₂
  have hμ0 : μ = 0 := eq_zero_of_isNonnegReal_and_neg hi₂ hi₁
  rw [hμ0, norm_zero] at hμ
  exact zero_ne_one hμ

end ClassificationHelpers

/-! ### Classification of `ℓ₁` TEA and Norm-Parallel Pair Preservers -/

section Classification

/-- A linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserves TEA pairs if and only if each row
of `PiLp.linToMatrix 1 T` contains at most one nonzero entry. -/
theorem preservesTEAPairs_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesTEAPairs T ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) := by
  let A := PiLp.linToMatrix 1 T
  constructor
  · intro hT
    rw [Matrix.atMostOneNonzeroPerRow_iff]
    intro i j₁ j₂ h₁ h₂
    by_contra hjj
    let x := ((2 : 𝕜) * (A i j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
      ((-1 : 𝕜) * (A i j₂)⁻¹) • PiLp.single 1 j₂ 1
    let y := ((1 : 𝕜) * (A i j₁)⁻¹) • (PiLp.single 1 j₁ 1 : PiLp 1 (fun _ : Fin n ↦ 𝕜)) +
      ((-2 : 𝕜) * (A i j₂)⁻¹) • PiLp.single 1 j₂ 1
    have h2nn : RCLike.IsNonnegReal (2 : 𝕜) := ⟨2, by norm_num, (RCLike.ofReal_ofNat 2).symm⟩
    have htea : NormedSpace.IsTEAPair x y := by
      refine two_scaled_single_tea hjj (A i j₁)⁻¹ (A i j₂)⁻¹ 2 (-1) 1 (-2) ?_ ?_
      · simpa using h2nn
      · have h : star (-1 : 𝕜) * (-2 : 𝕜) = (2 : 𝕜) := by norm_num
        rwa [h]
    have hi := isTEAPair_one_iff.mp ((NormedSpace.preservesTEAPairs_iff.mp hT) x y htea) i
    have hTx : T x i = 1 := by
      rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₂, mul_one]; norm_num
    have hTy : T y i = -1 := by
      rw [lin_two_scaled_single_apply, mul_assoc, inv_mul_cancel₀ h₁, mul_one, mul_assoc,
        inv_mul_cancel₀ h₂, mul_one]; norm_num
    rw [hTx, hTy, star_one, one_mul] at hi
    have hre := (RCLike.isNonnegReal_iff_re_im.mp hi).1
    simp at hre
    linarith
  · intro hA
    rw [Matrix.atMostOneNonzeroPerRow_iff] at hA
    rw [NormedSpace.preservesTEAPairs_iff]
    intro x y hxy
    rw [isTEAPair_one_iff] at hxy ⊢
    intro i
    have hTx_eq (z : PiLp 1 (fun _ : Fin n ↦ 𝕜)) : T z i = (A *ᵥ WithLp.ofLp z) i := by
      have h := PiLp.matrixToLin_apply 1 A z i
      rwa [PiLp.matrixToLin_linToMatrix] at h
    rw [hTx_eq x, hTx_eq y]
    by_cases hex : ∃ j₀ : Fin n, A i j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hsingle (z : Fin n → 𝕜) : (A *ᵥ z) i = A i j₀ * z j₀ := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀]
        · intro j _ hjj₀
          have hzero : A i j = 0 := by by_contra hne; exact hjj₀ (hA i j j₀ hne hj₀)
          rw [hzero, zero_mul]
        · exact fun h ↦ (h (Finset.mem_univ j₀)).elim
      rw [hsingle, hsingle]
      have halg : star (A i j₀ * x j₀) * (A i j₀ * y j₀) =
          (star (A i j₀) * A i j₀) * (star (x j₀) * y j₀) := by rw [star_mul']; ring
      exact halg ▸ (RCLike.isNonnegReal_conj_mul_self (A i j₀)).mul (hxy j₀)
    · push Not at hex
      have hzero : (A *ᵥ WithLp.ofLp x) i = 0 := by simp [Matrix.mulVec, dotProduct, hex]
      rw [hzero, star_zero, zero_mul]
      exact RCLike.isNonnegReal_zero

/-- A matrix `A` induces an `ℓ₁` TEA-pair preserver on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` if and only if
each row of `A` contains at most one nonzero entry. -/
theorem preservesTEAPairs_matrixToLin_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesTEAPairs (PiLp.matrixToLin 1 A) ↔
      Matrix.AtMostOneNonzeroPerRow A := by
  rw [preservesTEAPairs_one_iff, PiLp.linToMatrix_matrixToLin]

/-- A linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserves norm-parallel pairs if and only if
either each row of `PiLp.linToMatrix 1 T` has at most one nonzero entry, or `PiLp.linToMatrix 1 T`
is an outer product `Matrix.vecMulVec v u`. -/
theorem preservesNormParallel_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel T ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) ∨
        ∃ u v : Fin n → 𝕜, PiLp.linToMatrix 1 T = Matrix.vecMulVec v u := by
  classical
  set A := PiLp.linToMatrix 1 T
  constructor
  · intro hT
    by_cases hrow : Matrix.AtMostOneNonzeroPerRow A
    · exact Or.inl hrow
    · right
      rw [Matrix.atMostOneNonzeroPerRow_iff] at hrow
      push Not at hrow
      obtain ⟨i₀, k₁, k₂, hk₁, hk₂, hk₁₂⟩ := hrow
      let rowSupp (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ A i j ≠ 0
      obtain ⟨i₁, -, hi₁_max⟩ := Finset.exists_max_image Finset.univ
        (fun i ↦ (rowSupp i).card) ⟨i₀, Finset.mem_univ i₀⟩
      have hcard_i₀ : 2 ≤ (rowSupp i₀).card := by
        refine Finset.one_lt_card.mpr ⟨k₁, ?_, k₂, ?_, hk₁₂⟩ <;> simp [rowSupp, hk₁, hk₂]
      have hcard_i₁ : 1 < (rowSupp i₁).card :=
        lt_of_lt_of_le (by norm_num : 1 < 2) (hcard_i₀.trans (hi₁_max i₀ (Finset.mem_univ i₀)))
      obtain ⟨j₁, hj₁_mem, j₂, hj₂_mem, hj₁₂⟩ := Finset.one_lt_card.mp hcard_i₁
      have h₁₁ : A i₁ j₁ ≠ 0 := (Finset.mem_filter.mp hj₁_mem).2
      have h₁₂ : A i₁ j₂ ≠ 0 := (Finset.mem_filter.mp hj₂_mem).2
      have hall_rows : ∀ i₂ : Fin n, ∃ c : 𝕜, ∀ j : Fin n, A i₂ j = c * A i₁ j := by
        intro i₂
        have hratios_eq : ∀ j ∈ rowSupp i₁,
            A i₂ j * (A i₁ j)⁻¹ = A i₂ j₁ * (A i₁ j₁)⁻¹ := by
          intro j hj_mem
          have h₁j : A i₁ j ≠ 0 := (Finset.mem_filter.mp hj_mem).2
          by_cases hjj₁ : j = j₁
          · rw [hjj₁]
          · by_contra hdiff
            by_cases h₂j₁ : A i₂ j₁ ≠ 0
            · exact hdiff (not_unequal_ratios_of_preservesNormParallel hT (Ne.symm hjj₁)
                h₁₁ h₁j h₂j₁).symm
            · push Not at h₂j₁
              have h₂j : A i₂ j ≠ 0 := fun h0 ↦ hdiff (by rw [h0, h₂j₁, zero_mul, zero_mul])
              exact hdiff (not_unequal_ratios_of_preservesNormParallel hT hjj₁ h₁j h₁₁ h₂j)
        let γ : 𝕜 := A i₂ j₁ * (A i₁ j₁)⁻¹
        have hon_supp : ∀ j : Fin n, A i₁ j ≠ 0 → A i₂ j = γ * A i₁ j := fun j hj_ne ↦ by
          have hr := hratios_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)
          calc A i₂ j = (A i₂ j * (A i₁ j)⁻¹) * A i₁ j := by
                rw [mul_assoc, inv_mul_cancel₀ hj_ne, mul_one]
            _ = γ * A i₁ j := by rw [hr]
        by_cases hγ : γ ≠ 0
        · refine ⟨γ, fun j ↦ ?_⟩
          by_cases hj : A i₁ j ≠ 0
          · exact hon_supp j hj
          · push Not at hj
            have hsub : rowSupp i₁ ⊆ rowSupp i₂ := fun l hl ↦ by
              have h₁l : A i₁ l ≠ 0 := (Finset.mem_filter.mp hl).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
                (hon_supp l h₁l) ▸ mul_ne_zero hγ h₁l⟩
            have heq_supp : rowSupp i₁ = rowSupp i₂ :=
              Finset.eq_of_subset_of_card_le hsub (hi₁_max i₂ (Finset.mem_univ i₂))
            have h₂j : A i₂ j = 0 := by
              by_contra hne
              have hj_mem : j ∈ rowSupp i₁ :=
                heq_supp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
              exact (Finset.mem_filter.mp hj_mem).2 hj
            rw [h₂j, hj, mul_zero]
        · push Not at hγ
          refine ⟨0, fun j ↦ ?_⟩
          rw [zero_mul]
          by_cases hj : A i₁ j ≠ 0
          · rw [hon_supp j hj, hγ, zero_mul]
          · push Not at hj
            by_contra h₂j
            have h₂₁ : A i₂ j₁ = 0 := by rw [hon_supp j₁ h₁₁, hγ, zero_mul]
            have h₂₂ : A i₂ j₂ = 0 := by rw [hon_supp j₂ h₁₂, hγ, zero_mul]
            exact not_disjoint_two_one_of_preservesNormParallel hT hj₁₂
              (fun h ↦ h₁₁ (h ▸ hj)) (fun h ↦ h₁₂ (h ▸ hj)) h₁₁ h₁₂ hj h₂₁ h₂₂ h₂j
      choose v hv using hall_rows
      exact ⟨A i₁, v, Matrix.ext hv⟩
  · rintro (hrow | hrank)
    · exact ((preservesTEAPairs_one_iff T).mpr hrow).preservesNormParallel
    · exact NormedSpace.preservesNormParallel_of_finrank_range_le_one
        ((exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one 1 T).mp hrank)

/-- A matrix `A` induces an `ℓ₁` norm-parallel preserver on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` if and
only if either each row of `A` has at most one nonzero entry or `A = Matrix.vecMulVec v u` for
some `u, v : Fin n → 𝕜`. -/
theorem preservesNormParallel_matrixToLin_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    NormedSpace.PreservesNormParallel (PiLp.matrixToLin 1 A) ↔
      Matrix.AtMostOneNonzeroPerRow A ∨ ∃ u v : Fin n → 𝕜, A = Matrix.vecMulVec v u := by
  rw [preservesNormParallel_one_iff, PiLp.linToMatrix_matrixToLin]

/-- Linear-functional form of the `ℓ₁` norm-parallel preserver classification: `T` preserves
norm-parallel pairs iff `PiLp.linToMatrix 1 T` has at most one nonzero entry per row or
`∀ x, T x = f x • v` for some linear functional `f` and vector `v`. -/
theorem preservesNormParallel_one_iff_exists_dual_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel T ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) ∨
        ∃ (f : Module.Dual 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)))
          (v : PiLp 1 (fun _ : Fin n ↦ 𝕜)), ∀ x, T x = f x • v := by
  rw [preservesNormParallel_one_iff, exists_eq_vecMulVec_linToMatrix_iff_exists_dual_smul]

/-- Rank form of the `ℓ₁` norm-parallel preserver classification: `T` preserves norm-parallel
pairs iff `PiLp.linToMatrix 1 T` has at most one nonzero entry per row or
`Module.finrank 𝕜 (LinearMap.range T) ≤ 1`. -/
theorem preservesNormParallel_one_iff_finrank_range_le_one {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    NormedSpace.PreservesNormParallel T ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) ∨
        Module.finrank 𝕜 (LinearMap.range T) ≤ 1 := by
  rw [preservesNormParallel_one_iff, exists_eq_vecMulVec_linToMatrix_iff_finrank_range_le_one]

/-- Any `ℓ₁` linear map `T` of rank strictly greater than `1` preserves norm-parallel pairs if
and only if it preserves TEA pairs. -/
theorem preservesNormParallel_one_iff_preservesTEAPairs_of_one_lt_finrank
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)}
    (hrank : 1 < Module.finrank 𝕜 (LinearMap.range T)) :
    NormedSpace.PreservesNormParallel T ↔ NormedSpace.PreservesTEAPairs T := by
  rw [preservesNormParallel_one_iff_finrank_range_le_one, preservesTEAPairs_one_iff]
  exact ⟨fun h ↦ h.resolve_right (not_le_of_gt hrank), Or.inl⟩

end Classification

/-! ### Semigroup Characterizations and Bijective Preservers -/

section SemigroupAndBijective

/-- Membership in the submonoid of `ℓ₁` TEA preservers is equivalent to having at most one
nonzero entry per row. -/
theorem mem_preservesTEAPairsSubmonoid_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)} :
    T ∈ NormedSpace.preservesTEAPairsSubmonoid 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) :=
  preservesTEAPairs_one_iff T

/-- Membership in the submonoid of `ℓ₁` norm-parallel preservers is equivalent to either having
at most one nonzero entry per row or being an outer product `Matrix.vecMulVec v u`. -/
theorem mem_preservesNormParallelSubmonoid_one_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)} :
    T ∈ NormedSpace.preservesNormParallelSubmonoid 𝕜 (PiLp 1 (fun _ : Fin n ↦ 𝕜)) ↔
      Matrix.AtMostOneNonzeroPerRow (PiLp.linToMatrix 1 T) ∨
        ∃ u v : Fin n → 𝕜, PiLp.linToMatrix 1 T = Matrix.vecMulVec v u :=
  preservesNormParallel_one_iff T

/-- A linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` is bijective and preserves TEA pairs if and
only if `PiLp.linToMatrix 1 T` is a monomial matrix. -/
theorem bijective_and_preservesTEAPairs_one_iff_isMonomial {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    Function.Bijective T ∧ NormedSpace.PreservesTEAPairs T ↔
      Matrix.IsMonomial (PiLp.linToMatrix 1 T) := by
  have hbij : Function.Bijective T ↔ IsUnit (PiLp.linToMatrix 1 T) := by
    conv_lhs => rw [← PiLp.matrixToLin_linToMatrix 1 T]
    exact PiLp.bijective_matrixToLin_iff_isUnit 1 (PiLp.linToMatrix 1 T)
  rw [hbij, preservesTEAPairs_one_iff, Matrix.isMonomial_iff_atMostOneNonzeroPerRow_and_isUnit,
    and_comm]

/-- A linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` is bijective and preserves norm-parallel
pairs if and only if `PiLp.linToMatrix 1 T` is a monomial matrix (valid for every `n : ℕ`,
including `n = 0, 1` as well as `2 ≤ n`). -/
theorem bijective_and_preservesNormParallel_one_iff_isMonomial {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)) :
    Function.Bijective T ∧ NormedSpace.PreservesNormParallel T ↔
      Matrix.IsMonomial (PiLp.linToMatrix 1 T) := by
  constructor
  · rintro ⟨hbij, hpar⟩
    rw [← bijective_and_preservesTEAPairs_one_iff_isMonomial]
    refine ⟨hbij, ?_⟩
    rcases le_or_gt n 1 with hn | hn
    · rw [preservesTEAPairs_one_iff, Matrix.atMostOneNonzeroPerRow_iff]
      intro _ j₁ j₂ _ _; ext; omega
    · have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hbij.surjective
      have hfin : Module.finrank 𝕜 (LinearMap.range T) = n := by
        rw [hrange, finrank_top, Module.finrank_eq_card_basis (PiLp.basisFun 1 𝕜 (Fin n)),
          Fintype.card_fin]
      exact (preservesNormParallel_one_iff_preservesTEAPairs_of_one_lt_finrank
        (hfin.symm ▸ hn)).mp hpar
  · intro hmon
    obtain ⟨hbij, htea⟩ := (bijective_and_preservesTEAPairs_one_iff_isMonomial T).mpr hmon
    exact ⟨hbij, htea.preservesNormParallel⟩

/-- A bijective linear map `T` on `PiLp 1 (fun _ : Fin n ↦ 𝕜)` preserves norm-parallel pairs if
and only if it preserves TEA pairs. -/
theorem preservesNormParallel_one_iff_preservesTEAPairs_of_bijective
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜)}
    (hT : Function.Bijective T) :
    NormedSpace.PreservesNormParallel T ↔ NormedSpace.PreservesTEAPairs T := by
  refine ⟨fun hpar ↦ ?_, NormedSpace.PreservesTEAPairs.preservesNormParallel⟩
  exact ((bijective_and_preservesTEAPairs_one_iff_isMonomial T).mpr
    ((bijective_and_preservesNormParallel_one_iff_isMonomial T).mp ⟨hT, hpar⟩)).2

/-- Sharpness of the `2 ≤ n` rank-one separation: every norm-parallel preserver on
`PiLp 1 (fun _ : Fin n ↦ 𝕜)` also preserves TEA pairs if and only if `n ≤ 1`. -/
theorem forall_preservesNormParallel_imp_preservesTEAPairs_one_iff
    {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    (∀ T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] PiLp 1 (fun _ : Fin n ↦ 𝕜),
      NormedSpace.PreservesNormParallel T → NormedSpace.PreservesTEAPairs T) ↔ n ≤ 1 := by
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    let ones : Fin n → 𝕜 := fun _ ↦ 1
    let A : Matrix (Fin n) (Fin n) 𝕜 := Matrix.vecMulVec ones ones
    have hpar : NormedSpace.PreservesNormParallel (PiLp.matrixToLin 1 A) :=
      (preservesNormParallel_matrixToLin_one_iff A).mpr (Or.inr ⟨ones, ones, rfl⟩)
    have htea : Matrix.AtMostOneNonzeroPerRow A :=
      (preservesTEAPairs_matrixToLin_one_iff A).mp (hall (PiLp.matrixToLin 1 A) hpar)
    let i₀ : Fin n := ⟨0, by omega⟩
    let j₁ : Fin n := ⟨0, by omega⟩
    let j₂ : Fin n := ⟨1, by omega⟩
    have h₁ : A i₀ j₁ ≠ 0 := by simp [A, ones, Matrix.vecMulVec_apply]
    have h₂ : A i₀ j₂ ≠ 0 := by simp [A, ones, Matrix.vecMulVec_apply]
    have hval : (0 : ℕ) = 1 :=
      congrArg Fin.val ((Matrix.atMostOneNonzeroPerRow_iff.mp htea) i₀ j₁ j₂ h₁ h₂)
    omega
  · intro hn T _
    rw [preservesTEAPairs_one_iff, Matrix.atMostOneNonzeroPerRow_iff]
    intro _ j₁ j₂ _ _; ext; omega

end SemigroupAndBijective

end PiLp

end Papers.arxiv_2407_19276
