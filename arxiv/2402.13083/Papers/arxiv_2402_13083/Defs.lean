module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregor Dolinar, Dijana Ilišević, Bojan
   Kuzma, Janko Marovt, "Bi-monotone maps on the set of all variance-covariance matrices with
   respect to minus partial order", arXiv:2402.13083 (v1), https://arxiv.org/abs/2402.13083,
   DOI: https://doi.org/10.1016/j.laa.2024.10.025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MinusOrder
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Minus Partial Order Models, Hilbert Rank-One Dominance, and Orthogonal Projectors

This module formalizes the foundational definitions and operator/matrix characterizations from
Sections 1 and 2 of Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, and Janko Marovt, *"Bi-monotone
maps on the set of all variance-covariance matrices with respect to minus partial order"*
(`arXiv:2402.13083v1`, `MPO-PSD1.tex`), proved under standard Lean
axioms:

1. **Constrained Gauss–Markov linear models and the minus partial order** (Section 1,
   Proposition 1.1, citing Mitra–Bhimasankaram–Malik, Theorem 15.3.6): inner-inverse nullspace
   parameterization `ker_mulVecLin_eq_range_one_sub_of_isInnerInverse`, `GaussMarkovModel`,
   `GaussMarkovModel.IsConstrainedBy`, and the equivalence between `L₁.X.MinusLE L₂.X` and
   realizing `L₁` from `L₂` via a homogeneous linear constraint `A *ᵥ β = 0` with
   `range Aᵀ ≤ range L₂.Xᵀ` (`GaussMarkovModel.minusLE_iff_exists_isConstrainedBy`,
   `GaussMarkovModel.minusLE_iff_exists_fintype_isConstrainedBy`).
2. **Šemrl's bounded-operator minus partial order and rank-one dominance** (Section 2, Lemma 2.1):
   `clmMinusLE` and bounded rank-one operators `ketBra` on arbitrary Hilbert spaces, Šemrl's
   characterization `ketBra_clmMinusLE_iff` without finite-dimensionality restrictions, matrix
   counterparts `vecMulVec_star_minusLE_iff` and `vecMulVec_star_self_minusLE_iff`, and the
   non-Hermitian counterexamples `fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq` and
   `exists_vecMulVec_star_not_minusLE_of_mulVec_eq`.
3. **Orthogonal projection matrices and subspace lattice isomorphism** (Section 2): `IsOrthProj`,
   canonical subspace projector `orthProjMatrix` with range, uniqueness, unitary equivariance, and
   minus-order lattice isomorphism `orthProjMatrix_minusLE_orthProjMatrix_iff`.

## Main declarations

* `Papers.arxiv_2402_13083.ker_mulVecLin_eq_range_one_sub_of_isInnerInverse`,
  `Papers.arxiv_2402_13083.GaussMarkovModel`,
  `Papers.arxiv_2402_13083.GaussMarkovModel.IsConstrainedBy`,
  `Papers.arxiv_2402_13083.GaussMarkovModel.IsConstrainedBy.minusLE`,
  `Papers.arxiv_2402_13083.GaussMarkovModel.minusLE_iff_exists_isConstrainedBy`,
  `Papers.arxiv_2402_13083.GaussMarkovModel.minusLE_iff_exists_fintype_isConstrainedBy`.
* `Papers.arxiv_2402_13083.clmMinusLE`, `Papers.arxiv_2402_13083.ketBra`,
  `Papers.arxiv_2402_13083.ketBra_clmMinusLE_iff`.
* `Papers.arxiv_2402_13083.vecMulVec_star_minusLE_iff`,
  `Papers.arxiv_2402_13083.vecMulVec_star_self_minusLE_iff`,
  `Papers.arxiv_2402_13083.fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq`,
  `Papers.arxiv_2402_13083.exists_vecMulVec_star_not_minusLE_of_mulVec_eq`.
* `Papers.arxiv_2402_13083.IsOrthProj`, `Papers.arxiv_2402_13083.orthProjMatrix`,
  `Papers.arxiv_2402_13083.range_mulVecLin_orthProjMatrix`,
  `Papers.arxiv_2402_13083.eq_orthProjMatrix_of_isOrthProj`,
  `Papers.arxiv_2402_13083.unitary_mul_orthProjMatrix_mul_conjTranspose`,
  `Papers.arxiv_2402_13083.orthProjMatrix_minusLE_orthProjMatrix_iff`.

## Source correspondence

* `MPO-PSD1.tex` (`arXiv:2402.13083v1`):
  - Section 1, Proposition 1.1 (lines 121–145): `ker_mulVecLin_eq_range_one_sub_of_isInnerInverse`,
    `GaussMarkovModel`, `GaussMarkovModel.IsConstrainedBy`,
    `GaussMarkovModel.minusLE_iff_exists_isConstrainedBy`,
    `GaussMarkovModel.minusLE_iff_exists_fintype_isConstrainedBy`.
  - Section 2, orthogonal projectors (lines 221–232): `IsOrthProj`, `orthProjMatrix`,
    `range_mulVecLin_orthProjMatrix`, `eq_orthProjMatrix_of_isOrthProj`,
    `unitary_mul_orthProjMatrix_mul_conjTranspose`, `orthProjMatrix_minusLE_orthProjMatrix_iff`.
  - `\label{Lemma_Semrl}` (Lemma 2.1, lines 249–258): `clmMinusLE`, `ketBra`,
    `ketBra_clmMinusLE_iff`, `vecMulVec_star_minusLE_iff`, `vecMulVec_star_self_minusLE_iff`,
    `fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq`,
    `exists_vecMulVec_star_not_minusLE_of_mulVec_eq`.

## Source notes

* **Section 2, Lemma 2.1 (`\label{Lemma_Semrl}`, lines 254–257)**: The second sentence specializes
  `x ⊗ y* ≤⁻ A` (`y = A* z`) to `x ⊗ x* ∈ H_n⁺(𝔽)` and writes `x = A z` without stating that `A` is
  Hermitian (`A ∈ H_n(𝔽)`). Without `A.IsHermitian`, replacing `x = Aᴴ z` by `x = A z` does not
  hold: for the oblique projection `A = ![![1, 1], ![0, 0]]` over `ℝ` and `x = z = ![1, 0]`, one
  has `x ∈ range A`, `⟨x, z⟩ = 1`, and `x = A z`, yet `¬ (x ⊗ x* ≤⁻ A)`. We prove this concrete
  counterexample in `fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq` and
  `exists_vecMulVec_star_not_minusLE_of_mulVec_eq`, the general matrix criterion with `y = Aᴴ *ᵥ z`
  in `vecMulVec_star_minusLE_iff`, and the Hermitian specialization with `x = A *ᵥ z` in
  `vecMulVec_star_self_minusLE_iff`.
-/

public section

namespace Matrix

/-- Compatibility alias for `PaperLib.Matrix.MinusLE` preserving `Matrix` dot notation. -/
abbrev MinusLE {m n R : Type*} [Ring R] [Fintype m] [Fintype n]
    (A B : Matrix m n R) : Prop :=
  PaperLib.Matrix.MinusLE A B

/-- Compatibility alias for `PaperLib.Matrix.MinusLT` preserving `Matrix` dot notation. -/
abbrev MinusLT {m n R : Type*} [Ring R] [Fintype m] [Fintype n]
    (A B : Matrix m n R) : Prop :=
  PaperLib.Matrix.MinusLT A B

end Matrix

namespace Papers.arxiv_2402_13083

open Matrix PaperLib.Matrix
open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Gauss–Markov linear models and constrained minus dominance -/

/-- If `G : Matrix n k R` is an inner `{1}`-inverse of `A : Matrix k n R` (`A * G * A = A`), then
the solution set `{β | A *ᵥ β = 0}` equals the range `Set.range (1 - G * A).mulVec`. -/
theorem ker_mulVecLin_eq_range_one_sub_of_isInnerInverse
    {k n R : Type*} [Ring R] [Fintype k] [Fintype n] [DecidableEq n]
    {A : Matrix k n R} {G : Matrix n k R} (hG : A.IsInnerInverse G) :
    {β : n → R | A *ᵥ β = 0} = Set.range (1 - G * A).mulVec := by
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun hβ ↦ ⟨β, ?_⟩, ?_⟩
  · rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hβ, mulVec_zero, sub_zero]
  · rintro ⟨u, rfl⟩
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG.mul_mul_eq_self,
      sub_self, zero_mulVec]

/-- A Gauss–Markov linear statistical model `(y, X β, σ² D)` with observation vector `y : m → R`,
design (model) matrix `X : Matrix m n R`, scalar variance factor `σSq : R`, and dispersion matrix
`D : Matrix m m R`. -/
@[ext]
structure GaussMarkovModel (m n R : Type*) where
  /-- Observation (response) vector `y`. -/
  y : m → R
  /-- Design (regressor) matrix `X`. -/
  X : Matrix m n R
  /-- Nonnegative scalar dispersion factor `σ²`. -/
  σSq : R
  /-- Known dispersion (variance-covariance structure) matrix `D`. -/
  D : Matrix m m R

namespace GaussMarkovModel

section Ring

variable {m n k R : Type*} [Ring R] [Fintype k] [Fintype n] [DecidableEq n]

/-- `L₁.IsConstrainedBy L₂ A` states that the Gauss–Markov model `L₁` is obtained from `L₂` by
imposing the homogeneous linear parameter constraint `A *ᵥ β = 0`: the models share `(y, σSq, D)`
and `L₁.X = L₂.X * (1 - G * A)` for some inner `{1}`-inverse `G` of `A` parameterizing `ker A` as
`range (1 - G * A)`. -/
def IsConstrainedBy (L₁ L₂ : GaussMarkovModel m n R) (A : Matrix k n R) : Prop :=
  L₁.y = L₂.y ∧ L₁.σSq = L₂.σSq ∧ L₁.D = L₂.D ∧
    ∃ G : Matrix n k R, A.IsInnerInverse G ∧ L₁.X = L₂.X * (1 - G * A)

/-- Definitional unfolding of `GaussMarkovModel.IsConstrainedBy`. -/
theorem isConstrainedBy_def (L₁ L₂ : GaussMarkovModel m n R) (A : Matrix k n R) :
    L₁.IsConstrainedBy L₂ A ↔
      L₁.y = L₂.y ∧ L₁.σSq = L₂.σSq ∧ L₁.D = L₂.D ∧
        ∃ G : Matrix n k R, A.IsInnerInverse G ∧ L₁.X = L₂.X * (1 - G * A) :=
  Iff.rfl

/-- Characterization of `GaussMarkovModel.IsConstrainedBy`. -/
@[simp, grind =]
theorem isConstrainedBy_iff {L₁ L₂ : GaussMarkovModel m n R} {A : Matrix k n R} :
    L₁.IsConstrainedBy L₂ A ↔
      L₁.y = L₂.y ∧ L₁.σSq = L₂.σSq ∧ L₁.D = L₂.D ∧
        ∃ G : Matrix n k R, A.IsInnerInverse G ∧ L₁.X = L₂.X * (1 - G * A) :=
  Iff.rfl

end Ring

section Field

universe u
variable {m : Type u} {n K : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq n]

/-- Over a field `K`, if `L₁` is obtained from `L₂` by constraining parameters via `A *ᵥ β = 0` for
any matrix `A : Matrix k n K` whose row space lies in the row space of `L₂.X`, then
`L₁.X.MinusLE L₂.X`. -/
theorem IsConstrainedBy.minusLE {k : Type*} [Fintype k]
    {L₁ L₂ : GaussMarkovModel m n K} {A : Matrix k n K}
    (hA : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.range L₂.Xᵀ.mulVecLin)
    (hc : L₁.IsConstrainedBy L₂ A) :
    L₁.X.MinusLE L₂.X := by
  obtain ⟨-, -, -, G, hG, hX₁⟩ := isConstrainedBy_iff.mp hc
  have hcol : ∀ j : k, Aᵀ.col j ∈ LinearMap.range L₂.Xᵀ.mulVecLin :=
    fun j ↦ hA (Matrix.col_mem_range_mulVecLin Aᵀ j)
  obtain ⟨M, hM⟩ := Matrix.exists_mul_eq_of_range_le hcol
  let C : Matrix k m K := Mᵀ
  have hCX₂ : C * L₂.X = A := by
    simpa only [C, transpose_mul, transpose_transpose] using congrArg transpose hM
  have hDiff : L₂.X - L₁.X = L₂.X * (G * A) := by
    rw [hX₁, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  refine minusLE_iff_range_eq_sup_and_disjoint.mpr ⟨le_antisymm ?_ (sup_le ?_ ?_), ?_⟩
  · rintro _ ⟨u, rfl⟩
    have hsplit : L₂.X *ᵥ u = L₁.X *ᵥ u + (L₂.X - L₁.X) *ᵥ u := by
      rw [← add_mulVec, add_sub_cancel]
    rw [mulVecLin_apply, hsplit]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨(1 - G * A) *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hX₁]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(G * A) *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hDiff]
  · rw [Submodule.disjoint_def]
    rintro v ⟨u, rfl⟩ ⟨w, hw⟩
    simp only [mulVecLin_apply] at hw ⊢
    have hCv₁ : C *ᵥ (L₁.X *ᵥ u) = 0 := by
      rw [hX₁, mulVec_mulVec, ← Matrix.mul_assoc, hCX₂, Matrix.mul_sub, Matrix.mul_one,
        ← Matrix.mul_assoc, hG.mul_mul_eq_self, sub_self, zero_mulVec]
    have hCv₂ : C *ᵥ (L₁.X *ᵥ u) = A *ᵥ w := by
      rw [← hw, hDiff, mulVec_mulVec, ← Matrix.mul_assoc, hCX₂, ← Matrix.mul_assoc,
        hG.mul_mul_eq_self]
    have hAw : A *ᵥ w = 0 := hCv₂.symm.trans hCv₁
    rw [← hw, hDiff, ← Matrix.mul_assoc, ← mulVec_mulVec, hAw, mulVec_zero]

/-- **Mitra–Bhimasankaram–Malik constrained Gauss–Markov characterization.** For two Gauss–Markov
models `L₁, L₂` over a field `K` sharing `(y, σSq, D)`, one has `L₁.X.MinusLE L₂.X` if and only if
there exists a matrix `A : Matrix m n K` with `range Aᵀ.mulVecLin ≤ range L₂.Xᵀ.mulVecLin` such
that `L₁` is `L₂` constrained by `A *ᵥ β = 0`. -/
theorem minusLE_iff_exists_isConstrainedBy {L₁ L₂ : GaussMarkovModel m n K}
    (hy : L₁.y = L₂.y) (hσ : L₁.σSq = L₂.σSq) (hD : L₁.D = L₂.D) :
    L₁.X.MinusLE L₂.X ↔
      ∃ A : Matrix m n K,
        LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.range L₂.Xᵀ.mulVecLin ∧
          L₁.IsConstrainedBy L₂ A := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA, hc⟩ ↦ hc.minusLE hA⟩
  let A : Matrix m n K := L₂.X - L₁.X
  have hAT : LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.range L₂.Xᵀ.mulVecLin := by
    have hT := (minusLE_iff_range_eq_sup_and_disjoint.mp h.transpose).1
    have hsubT : Aᵀ = L₂.Xᵀ - L₁.Xᵀ := transpose_sub L₂.X L₁.X
    rw [hsubT, hT]
    exact le_sup_right
  obtain ⟨G, hG, -, hAG⟩ := minusLE_iff.mp h.symm_sub
  refine ⟨A, hAT, isConstrainedBy_iff.mpr ⟨hy, hσ, hD, G, hG, ?_⟩⟩
  calc L₁.X = L₂.X - A := (sub_sub_self L₂.X L₁.X).symm
    _ = L₂.X - A * G * A := by rw [hG.mul_mul_eq_self]
    _ = L₂.X - L₂.X * G * A := by rw [hAG]
    _ = L₂.X * (1 - G * A) := by
        rw [Matrix.mul_sub L₂.X 1 (G * A), Matrix.mul_one, Matrix.mul_assoc]

/-- Row-dimension-polymorphic form of `GaussMarkovModel.minusLE_iff_exists_isConstrainedBy`,
quantifying over an arbitrary finite constraint index type `k`. -/
theorem minusLE_iff_exists_fintype_isConstrainedBy {L₁ L₂ : GaussMarkovModel m n K}
    (hy : L₁.y = L₂.y) (hσ : L₁.σSq = L₂.σSq) (hD : L₁.D = L₂.D) :
    L₁.X.MinusLE L₂.X ↔
      ∃ (k : Type u) (_ : Fintype k) (A : Matrix k n K),
        LinearMap.range Aᵀ.mulVecLin ≤ LinearMap.range L₂.Xᵀ.mulVecLin ∧
          L₁.IsConstrainedBy L₂ A := by
  refine ⟨fun h ↦ ?_, fun ⟨k, hk, A, hA, hc⟩ ↦ hc.minusLE hA⟩
  obtain ⟨A, hA, hc⟩ := (minusLE_iff_exists_isConstrainedBy hy hσ hD).mp h
  exact ⟨m, inferInstance, A, hA, hc⟩

end Field

end GaussMarkovModel

/-! ### 2. Bounded-operator minus partial order and Šemrl's rank-one dominance -/

section InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Šemrl's bounded-operator minus relation** on `H →L[𝕜] H`: `clmMinusLE S A` holds if there
exists a bounded linear operator `G : H →L[𝕜] H` satisfying `S * G * S = S`, `G * S = G * A`, and
`S * G = A * G`. -/
def clmMinusLE (S A : H →L[𝕜] H) : Prop :=
  ∃ G : H →L[𝕜] H, S * G * S = S ∧ G * S = G * A ∧ S * G = A * G

/-- Definitional unfolding of `clmMinusLE`. -/
theorem clmMinusLE_def (S A : H →L[𝕜] H) :
    clmMinusLE S A ↔ ∃ G : H →L[𝕜] H, S * G * S = S ∧ G * S = G * A ∧ S * G = A * G :=
  Iff.rfl

/-- Characterization of `clmMinusLE`. -/
@[grind =]
theorem clmMinusLE_iff {S A : H →L[𝕜] H} :
    clmMinusLE S A ↔ ∃ G : H →L[𝕜] H, S * G * S = S ∧ G * S = G * A ∧ S * G = A * G :=
  Iff.rfl

/-- The zero operator lies below every bounded linear operator in `clmMinusLE`. -/
theorem zero_clmMinusLE (A : H →L[𝕜] H) : clmMinusLE (0 : H →L[𝕜] H) A :=
  ⟨0, by simp, by simp, by simp⟩

/-- `clmMinusLE S 0` holds if and only if `S = 0`. -/
@[simp]
theorem clmMinusLE_zero_iff {S : H →L[𝕜] H} : clmMinusLE S 0 ↔ S = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hSGS, -, hSG⟩
    rw [zero_mul] at hSG
    rw [← hSGS, hSG, zero_mul]
  · rintro rfl
    exact zero_clmMinusLE 0

/-- The bounded rank-one operator `x ⊗ y* : H →L[𝕜] H` sending `z` to `⟪y, z⟫_𝕜 • x`. -/
noncomputable def ketBra (x y : H) : H →L[𝕜] H :=
  ContinuousLinearMap.smulRight (innerSL 𝕜 y) x

/-- Definitional unfolding of `ketBra`. -/
theorem ketBra_def (x y : H) :
    (ketBra x y : H →L[𝕜] H) = ContinuousLinearMap.smulRight (innerSL 𝕜 y) x := by
  rfl

/-- Evaluation of `ketBra x y` at `z : H`. -/
@[simp, grind =]
theorem ketBra_apply (x y z : H) : (ketBra x y : H →L[𝕜] H) z = ⟪y, z⟫_𝕜 • x := by
  rfl

/-- Left-annihilation of `ketBra` at `0`. -/
@[simp]
theorem ketBra_zero_left (y : H) : (ketBra (0 : H) y : H →L[𝕜] H) = 0 := by
  ext z; simp

/-- Right-annihilation of `ketBra` at `0`. -/
@[simp]
theorem ketBra_zero_right (x : H) : (ketBra x (0 : H) : H →L[𝕜] H) = 0 := by
  ext z; simp

/-- Left composition of a bounded operator with `ketBra x y` maps the output vector `x` to `B x`. -/
theorem mul_ketBra (B : H →L[𝕜] H) (x y : H) : B * ketBra x y = ketBra (B x) y := by
  ext z
  exact map_smul B ⟪y, z⟫_𝕜 x

/-- Composition of two rank-one `ketBra` operators. -/
theorem ketBra_mul_ketBra (x₁ y₁ x₂ y₂ : H) :
    (ketBra x₁ y₁ : H →L[𝕜] H) * ketBra x₂ y₂ = ⟪y₁, x₂⟫_𝕜 • ketBra x₁ y₂ := by
  ext z
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ketBra_apply, ketBra_apply,
    inner_smul_right, smul_apply, ketBra_apply, smul_smul, mul_comm]

end InnerProductSpace

section HilbertSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The Hilbert-space adjoint of `ketBra x y` is `ketBra y x`. -/
theorem adjoint_ketBra (x y : H) : (ketBra x y : H →L[𝕜] H).adjoint = ketBra y x := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff
    (ketBra y x : H →L[𝕜] H) (ketBra x y : H →L[𝕜] H)).mpr (fun u v ↦ ?_)
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm]
  exact mul_comm _ _

/-- Right composition of `ketBra x y` with `B` acts on `y` via `B.adjoint`. -/
theorem ketBra_mul (x y : H) (B : H →L[𝕜] H) :
    (ketBra x y : H →L[𝕜] H) * B = ketBra x (B.adjoint y) := by
  ext z
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ketBra_apply, ketBra_apply,
    ContinuousLinearMap.adjoint_inner_left]

/-- **Šemrl's rank-one minus-order characterization on Hilbert spaces.** On an arbitrary Hilbert
space `H`, for nonzero vectors `x, y : H` and any bounded operator `A : H →L[𝕜] H`, one has
`clmMinusLE (ketBra x y) A` if and only if `x ∈ LinearMap.range (A : H →ₗ[𝕜] H)` and there exists
`z : H` with `⟪z, x⟫_𝕜 = 1` and `y = A.adjoint z`. -/
theorem ketBra_clmMinusLE_iff {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) {A : H →L[𝕜] H} :
    clmMinusLE (ketBra x y) A ↔
      x ∈ LinearMap.range (A : H →ₗ[𝕜] H) ∧ ∃ z : H, ⟪z, x⟫_𝕜 = 1 ∧ y = A.adjoint z := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hSGS, hGS, hSG⟩
    have hExpand : ketBra x y * G * ketBra x y = ⟪y, G x⟫_𝕜 • (ketBra x y : H →L[𝕜] H) := by
      rw [ketBra_mul, ketBra_mul_ketBra, ContinuousLinearMap.adjoint_inner_left]
    have hScalar : ⟪y, G x⟫_𝕜 = 1 := by
      have hEval := DFunLike.congr_fun (hExpand.symm.trans hSGS) y
      simp only [smul_apply, ketBra_apply] at hEval
      have hyy : ⟪y, y⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr hy
      have hSy : ⟪y, y⟫_𝕜 • x ≠ 0 := smul_ne_zero hyy hx
      exact smul_left_injective 𝕜 hSy (by simpa only [one_smul] using hEval)
    have hxRange : x ∈ LinearMap.range (A : H →ₗ[𝕜] H) := by
      refine ⟨G x, ?_⟩
      have hEval := DFunLike.congr_fun hSG.symm x
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ketBra_apply,
        hScalar, one_smul] at hEval
      exact hEval
    refine ⟨hxRange, G.adjoint y, ?_, ?_⟩
    · rw [ContinuousLinearMap.adjoint_inner_left, hScalar]
    · refine ext_inner_right 𝕜 fun v ↦ ?_
      have hGSv := DFunLike.congr_fun hGS v
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ketBra_apply,
        map_smul] at hGSv
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
        ← hGSv, inner_smul_right, hScalar, mul_one]
  · rintro ⟨⟨w, hw⟩, z, hzx, hyz⟩
    have hw' : A w = x := hw
    have hyw : ⟪y, w⟫_𝕜 = 1 := by
      rw [hyz, ContinuousLinearMap.adjoint_inner_left, hw', hzx]
    refine ⟨ketBra w z, ?_, ?_, ?_⟩
    · rw [ketBra_mul_ketBra, hyw, one_smul, ketBra_mul_ketBra, hzx, one_smul]
    · rw [ketBra_mul_ketBra, hzx, one_smul, ketBra_mul, ← hyz]
    · rw [ketBra_mul_ketBra, hyw, one_smul, mul_ketBra, hw']

end HilbertSpace

/-! ### 3. Matrix forms of Šemrl's rank-one dominance and non-Hermitian counterexample -/

private lemma vecMulVec_mulVec_comm {m n R : Type*} [CommSemiring R] [Fintype n]
    (x : m → R) (y z : n → R) :
    Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  rw [vecMulVec_mulVec, op_smul_eq_smul]

private lemma vecMulVec_mul_vecMulVec_comm {l m n R : Type*} [CommSemiring R] [Fintype m]
    (x₁ : l → R) (y₁ x₂ : m → R) (y₂ : n → R) :
    Matrix.vecMulVec x₁ y₁ * Matrix.vecMulVec x₂ y₂ = (y₁ ⬝ᵥ x₂) • Matrix.vecMulVec x₁ y₂ := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

section MatrixSemrl

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Matrix form of Šemrl's rank-one minus-order characterization.** For nonzero vectors
`x, y : n → 𝕜` and any square matrix `A : Matrix n n 𝕜`, `(vecMulVec x (star y)).MinusLE A` holds
if and only if `x ∈ LinearMap.range A.mulVecLin` and there exists `z : n → 𝕜` such that
`star z ⬝ᵥ x = 1` and `y = Aᴴ *ᵥ z`. -/
theorem vecMulVec_star_minusLE_iff {x y : n → 𝕜} (hx : x ≠ 0) (hy : y ≠ 0) {A : Matrix n n 𝕜} :
    (Matrix.vecMulVec x (star y)).MinusLE A ↔
      x ∈ LinearMap.range A.mulVecLin ∧ ∃ z : n → 𝕜, star z ⬝ᵥ x = 1 ∧ y = Aᴴ *ᵥ z := by
  let S : Matrix n n 𝕜 := Matrix.vecMulVec x (star y)
  rw [Matrix.MinusLE, minusLE_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hGS, hSG⟩
    have hSG_eq : S * G = Matrix.vecMulVec x (star (Gᴴ *ᵥ y)) := by
      rw [Matrix.vecMulVec_mul, star_mulVec, conjTranspose_conjTranspose]
    have hSGS_eq : S * G * S = (star y ⬝ᵥ (G *ᵥ x)) • S := by
      rw [hSG_eq, vecMulVec_mul_vecMulVec_comm, star_mulVec, ← dotProduct_mulVec,
        conjTranspose_conjTranspose]
    have hScalar : star y ⬝ᵥ (G *ᵥ x) = 1 := by
      have hEq : (star y ⬝ᵥ (G *ᵥ x)) • S = S := hSGS_eq.symm.trans hG.mul_mul_eq_self
      have hEval := congrArg (· *ᵥ y) hEq
      simp only [S, smul_mulVec, vecMulVec_mulVec_comm] at hEval
      have hyy : star y ⬝ᵥ y ≠ 0 := dotProduct_star_self_eq_zero.not.mpr hy
      have hSy : (star y ⬝ᵥ y) • x ≠ 0 := smul_ne_zero hyy hx
      exact smul_left_injective 𝕜 hSy (by simpa only [one_smul] using hEval)
    have hxRange : x ∈ LinearMap.range A.mulVecLin := by
      refine ⟨G *ᵥ x, ?_⟩
      have hEval := congrArg (· *ᵥ x) hSG.symm
      simpa only [S, mulVecLin_apply, ← mulVec_mulVec, vecMulVec_mulVec_comm, hScalar,
        one_smul] using hEval
    refine ⟨hxRange, Gᴴ *ᵥ y, ?_, ?_⟩
    · rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hScalar]
    · have hConj : Aᴴ * Gᴴ = Sᴴ * Gᴴ := by
        simpa only [conjTranspose_mul] using congrArg conjTranspose hGS.symm
      have hEval := congrArg (· *ᵥ y) hConj
      have hSH : Sᴴ = Matrix.vecMulVec y (star x) := by
        rw [conjTranspose_vecMulVec, star_star]
      have hInner : star x ⬝ᵥ (Gᴴ *ᵥ y) = 1 := by
        rw [star_dotProduct x (Gᴴ *ᵥ y), star_mulVec, conjTranspose_conjTranspose,
          ← dotProduct_mulVec, hScalar, star_one]
      rw [← mulVec_mulVec, ← mulVec_mulVec, hSH, vecMulVec_mulVec_comm, hInner, one_smul] at hEval
      exact hEval.symm
  · rintro ⟨⟨w, hw⟩, z, hzx, hyz⟩
    rw [mulVecLin_apply] at hw
    have hyw : star y ⬝ᵥ w = 1 := by
      rw [hyz, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, hw, hzx]
    refine ⟨Matrix.vecMulVec w (star z), isInnerInverse_iff.mpr ?_, ?_, ?_⟩
    · rw [vecMulVec_mul_vecMulVec_comm, hyw, one_smul, vecMulVec_mul_vecMulVec_comm, hzx,
        one_smul]
    · rw [vecMulVec_mul_vecMulVec_comm, hzx, one_smul, Matrix.vecMulVec_mul, hyz, star_mulVec,
        conjTranspose_conjTranspose]
    · rw [vecMulVec_mul_vecMulVec_comm, hyw, one_smul, Matrix.mul_vecMulVec, hw]

/-- **Hermitian matrix specialization of Šemrl's rank-one minus-order characterization.** When
`A : Matrix n n 𝕜` is Hermitian and `x : n → 𝕜` is nonzero, `(vecMulVec x (star x)).MinusLE A` holds
if and only if `x ∈ LinearMap.range A.mulVecLin` and there exists `z : n → 𝕜` with
`star z ⬝ᵥ x = 1` and `x = A *ᵥ z`. -/
theorem vecMulVec_star_self_minusLE_iff {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {x : n → 𝕜} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).MinusLE A ↔
      x ∈ LinearMap.range A.mulVecLin ∧ ∃ z : n → 𝕜, star z ⬝ᵥ x = 1 ∧ x = A *ᵥ z := by
  rw [vecMulVec_star_minusLE_iff hx hx, hA.eq]

end MatrixSemrl

section NonHermitianCounterexample

/-- **Concrete `2 × 2` real counterexample for the non-Hermitian rank-one minus-order condition.**
For the oblique projection `A = ![![1, 1], ![0, 0]]` over `ℝ` and `x = z = ![1, 0]`, `x` is
nonzero, `vecMulVec x (star x)` is positive semidefinite of rank `1`,
`x ∈ LinearMap.range A.mulVecLin`, `star z ⬝ᵥ x = 1`, and `x = A *ᵥ z`, yet
`¬ (vecMulVec x (star x)).MinusLE A`. -/
theorem fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let x : Fin 2 → ℝ := ![1, 0]
    let z : Fin 2 → ℝ := ![1, 0]
    x ≠ 0 ∧
      (Matrix.vecMulVec x (star x)).PosSemidef ∧
      (Matrix.vecMulVec x (star x)).rank = 1 ∧
      x ∈ LinearMap.range A.mulVecLin ∧
      star z ⬝ᵥ x = 1 ∧
      x = A *ᵥ z ∧
      ¬ (Matrix.vecMulVec x (star x)).MinusLE A := by
  intro A x z
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [x] at h0
  have hAz : x = A *ᵥ z := by
    ext i
    fin_cases i <;> simp [A, x, z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hzx : star z ⬝ᵥ x = 1 := by
    simp [x, z, dotProduct, Fin.sum_univ_two]
  have hrange : LinearMap.range (Matrix.vecMulVec x (star x)).mulVecLin =
      Submodule.span ℝ {x} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply, vecMulVec_mulVec_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨z, ?_⟩
      rw [mulVecLin_apply, vecMulVec_mulVec_comm, hzx, one_smul]
  have hrank : (Matrix.vecMulVec x (star x)).rank = 1 := by
    rw [Matrix.rank, hrange, finrank_span_singleton hx]
  have hpos : (Matrix.vecMulVec x (star x)).PosSemidef := by
    simpa only [star_star] using posSemidef_vecMulVec_star_self (star x)
  refine ⟨hx, hpos, hrank, ⟨z, hAz.symm⟩, hzx, hAz, ?_⟩
  rw [vecMulVec_star_minusLE_iff hx hx]
  rintro ⟨-, w, -, hxw⟩
  have h0 : (1 : ℝ) = w 0 := by
    simpa [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxw 0
  have h1 : (0 : ℝ) = w 0 := by
    simpa [A, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxw 1
  linarith

/-- Without `A.IsHermitian`, the conditions `x ≠ 0`, `x ∈ LinearMap.range A.mulVecLin`,
`star z ⬝ᵥ x = 1`, and `x = A *ᵥ z` do not imply `(vecMulVec x (star x)).MinusLE A`, even for a
rank-one positive semidefinite matrix `vecMulVec x (star x)` over `ℝ`. -/
theorem exists_vecMulVec_star_not_minusLE_of_mulVec_eq :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x z : Fin 2 → ℝ),
      x ≠ 0 ∧
        (Matrix.vecMulVec x (star x)).PosSemidef ∧
        (Matrix.vecMulVec x (star x)).rank = 1 ∧
        x ∈ LinearMap.range A.mulVecLin ∧
        star z ⬝ᵥ x = 1 ∧
        x = A *ᵥ z ∧
        ¬ (Matrix.vecMulVec x (star x)).MinusLE A :=
  ⟨_, _, _, fin_two_vecMulVec_star_not_minusLE_of_mulVec_eq⟩

end NonHermitianCounterexample

/-! ### 4. Orthogonal projection matrices and canonical subspace projectors -/

section IsOrthProj

variable {n R : Type*} [Ring R] [StarRing R] [Fintype n]

/-- A square matrix `P : Matrix n n R` is an *orthogonal projection matrix* if it is Hermitian
(`Pᴴ = P`) and idempotent (`P * P = P`). -/
def IsOrthProj (P : Matrix n n R) : Prop :=
  P.IsHermitian ∧ IsIdempotentElem P

/-- Definitional unfolding of `IsOrthProj`. -/
theorem isOrthProj_def (P : Matrix n n R) :
    IsOrthProj P ↔ P.IsHermitian ∧ IsIdempotentElem P :=
  Iff.rfl

/-- Characterization of `IsOrthProj`. -/
@[simp, grind =]
theorem isOrthProj_iff {P : Matrix n n R} :
    IsOrthProj P ↔ P.IsHermitian ∧ IsIdempotentElem P :=
  Iff.rfl

/-- Projects `IsOrthProj P` to `P.IsHermitian`. -/
theorem IsOrthProj.isHermitian {P : Matrix n n R} (hP : IsOrthProj P) : P.IsHermitian :=
  hP.1

/-- Projects `IsOrthProj P` to `IsIdempotentElem P`. -/
theorem IsOrthProj.isIdempotentElem {P : Matrix n n R} (hP : IsOrthProj P) :
    IsIdempotentElem P :=
  hP.2

/-- Over a star-ordered ring, every orthogonal projection matrix is positive semidefinite. -/
theorem IsOrthProj.posSemidef [PartialOrder R] [StarOrderedRing R] {P : Matrix n n R}
    (hP : IsOrthProj P) : P.PosSemidef := by
  have hEq : Pᴴ * P = P := by rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  exact hEq ▸ posSemidef_conjTranspose_mul_self P

end IsOrthProj

section OrthProjUnique

variable {n K : Type*} [Field K] [StarRing K] [Fintype n]

/-- Over a field with involution, an orthogonal projection matrix is uniquely determined by its
column space `LinearMap.range P.mulVecLin`. -/
theorem IsOrthProj.eq_of_range_mulVecLin_eq {P Q : Matrix n n K}
    (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (hrange : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) :
    P = Q := by
  have hPQ : P * Q = Q := by
    classical
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
    have hx : Q *ᵥ x ∈ LinearMap.range P.mulVecLin := hrange.symm ▸ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := hx
    rw [← hu, mulVecLin_apply, mulVec_mulVec, hP.isIdempotentElem.eq]
  have hQP : Q * P = P := by
    classical
    refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
    have hx : P *ᵥ x ∈ LinearMap.range Q.mulVecLin := hrange ▸ ⟨x, rfl⟩
    obtain ⟨u, hu⟩ := hx
    rw [← hu, mulVecLin_apply, mulVec_mulVec, hQ.isIdempotentElem.eq]
  calc P = Pᴴ := hP.isHermitian.eq.symm
    _ = (Q * P)ᴴ := by rw [hQP]
    _ = Pᴴ * Qᴴ := conjTranspose_mul Q P
    _ = P * Q := by rw [hP.isHermitian.eq, hQ.isHermitian.eq]
    _ = Q := hPQ

end OrthProjUnique

section OrthProjMatrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The canonical orthogonal projection matrix `P_V : Matrix n n 𝕜` onto a subspace
`V : Submodule 𝕜 (n → 𝕜)` with respect to the standard Hermitian inner product on `n → 𝕜`. -/
noncomputable def orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) : Matrix n n 𝕜 :=
  (V.map (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap).starProjectionMatrix

/-- Definitional unfolding of `orthProjMatrix`. -/
theorem orthProjMatrix_def (V : Submodule 𝕜 (n → 𝕜)) :
    orthProjMatrix V =
      (V.map (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.toLinearMap).starProjectionMatrix := by
  rfl

/-- `orthProjMatrix V` is Hermitian. -/
@[simp]
theorem isHermitian_orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) :
    (orthProjMatrix V).IsHermitian :=
  Submodule.isHermitian_starProjectionMatrix _

/-- `orthProjMatrix V` is idempotent. -/
@[simp]
theorem isIdempotentElem_orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) :
    IsIdempotentElem (orthProjMatrix V) :=
  Submodule.isIdempotentElem_starProjectionMatrix _

/-- `orthProjMatrix V` is an orthogonal projection matrix. -/
theorem isOrthProj_orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) :
    IsOrthProj (orthProjMatrix V) :=
  ⟨isHermitian_orthProjMatrix V, isIdempotentElem_orthProjMatrix V⟩

/-- `orthProjMatrix V` is positive semidefinite. -/
theorem posSemidef_orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) :
    (orthProjMatrix V).PosSemidef :=
  (isOrthProj_orthProjMatrix V).posSemidef

/-- The column space of `orthProjMatrix V` is `V`. -/
@[simp]
theorem range_mulVecLin_orthProjMatrix (V : Submodule 𝕜 (n → 𝕜)) :
    LinearMap.range (orthProjMatrix V).mulVecLin = V := by
  ext v
  rw [orthProjMatrix_def, Submodule.mem_range_mulVecLin_starProjectionMatrix_iff,
    Submodule.mem_map]
  refine ⟨?_, fun hv ↦ ⟨v, hv, rfl⟩⟩
  rintro ⟨w, hw, hwv⟩
  have heq : w = v := (WithLp.linearEquiv 2 𝕜 (n → 𝕜)).symm.injective hwv
  exact heq ▸ hw

/-- Every output `orthProjMatrix V *ᵥ v` lies in `V`. -/
theorem orthProjMatrix_mulVec_mem (V : Submodule 𝕜 (n → 𝕜)) (v : n → 𝕜) :
    orthProjMatrix V *ᵥ v ∈ V := by
  have hmem : orthProjMatrix V *ᵥ v ∈ LinearMap.range (orthProjMatrix V).mulVecLin := ⟨v, rfl⟩
  rwa [range_mulVecLin_orthProjMatrix V] at hmem

/-- `orthProjMatrix V *ᵥ v = v` holds if and only if `v ∈ V`. -/
@[simp]
theorem orthProjMatrix_mulVec_eq_self_iff {V : Submodule 𝕜 (n → 𝕜)} {v : n → 𝕜} :
    orthProjMatrix V *ᵥ v = v ↔ v ∈ V := by
  refine ⟨fun h ↦ h ▸ orthProjMatrix_mulVec_mem V v, fun hv ↦ ?_⟩
  rw [← range_mulVecLin_orthProjMatrix V] at hv
  obtain ⟨u, rfl⟩ := hv
  rw [mulVecLin_apply, mulVec_mulVec, (isIdempotentElem_orthProjMatrix V).eq]

/-- **Uniqueness of the subspace projector.** Any orthogonal projection matrix `P` with column
space `V` equals `orthProjMatrix V`. -/
theorem eq_orthProjMatrix_of_isOrthProj {P : Matrix n n 𝕜} {V : Submodule 𝕜 (n → 𝕜)}
    (hP : IsOrthProj P) (hrange : LinearMap.range P.mulVecLin = V) :
    P = orthProjMatrix V :=
  hP.eq_of_range_mulVecLin_eq (isOrthProj_orthProjMatrix V)
    (hrange.trans (range_mulVecLin_orthProjMatrix V).symm)

/-- Every orthogonal projection matrix `P` is the canonical projector onto its own column space. -/
theorem IsOrthProj.orthProjMatrix_range_mulVecLin {P : Matrix n n 𝕜} (hP : IsOrthProj P) :
    orthProjMatrix (LinearMap.range P.mulVecLin) = P :=
  (eq_orthProjMatrix_of_isOrthProj hP rfl).symm

/-- `orthProjMatrix` is injective on subspaces of `n → 𝕜`. -/
theorem orthProjMatrix_injective :
    Function.Injective (orthProjMatrix : Submodule 𝕜 (n → 𝕜) → Matrix n n 𝕜) := by
  intro M N h
  rw [← range_mulVecLin_orthProjMatrix M, ← range_mulVecLin_orthProjMatrix N, h]

/-- Equality of canonical projection matrices is equivalent to equality of subspaces. -/
@[simp]
theorem orthProjMatrix_inj {M N : Submodule 𝕜 (n → 𝕜)} :
    orthProjMatrix M = orthProjMatrix N ↔ M = N :=
  orthProjMatrix_injective.eq_iff

/-- The orthogonal projection matrix onto the zero subspace `⊥` is `0`. -/
@[simp]
theorem orthProjMatrix_bot : orthProjMatrix (⊥ : Submodule 𝕜 (n → 𝕜)) = 0 := by
  symm
  refine eq_orthProjMatrix_of_isOrthProj ⟨isHermitian_zero, IsIdempotentElem.zero⟩ ?_
  rw [mulVecLin_zero, LinearMap.range_zero]

/-- The orthogonal projection matrix onto the full space `⊤` is `1`. -/
@[simp]
theorem orthProjMatrix_top : orthProjMatrix (⊤ : Submodule 𝕜 (n → 𝕜)) = 1 := by
  symm
  refine eq_orthProjMatrix_of_isOrthProj ⟨isHermitian_one, IsIdempotentElem.one⟩ ?_
  rw [mulVecLin_one, LinearMap.range_id]

/-- **Unitary equivariance of `orthProjMatrix`.** Conjugating `orthProjMatrix V` by a unitary
matrix `U ∈ Matrix.unitaryGroup n 𝕜` yields `orthProjMatrix (V.map U.mulVecLin)`. -/
theorem unitary_mul_orthProjMatrix_mul_conjTranspose {U : Matrix n n 𝕜}
    (hU : U ∈ Matrix.unitaryGroup n 𝕜) (V : Submodule 𝕜 (n → 𝕜)) :
    U * orthProjMatrix V * Uᴴ = orthProjMatrix (V.map U.mulVecLin) := by
  have hU_left : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hHerm : (U * orthProjMatrix V * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_orthProjMatrix V).eq, Matrix.mul_assoc]
  have hIdem : IsIdempotentElem (U * orthProjMatrix V * Uᴴ) := by
    change (U * orthProjMatrix V * Uᴴ) * (U * orthProjMatrix V * Uᴴ) = U * orthProjMatrix V * Uᴴ
    have hassoc : (U * orthProjMatrix V * Uᴴ) * (U * orthProjMatrix V * Uᴴ) =
        U * orthProjMatrix V * (Uᴴ * U) * orthProjMatrix V * Uᴴ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hU_left, Matrix.mul_one, Matrix.mul_assoc U (orthProjMatrix V) (orthProjMatrix V),
      (isIdempotentElem_orthProjMatrix V).eq]
  refine eq_orthProjMatrix_of_isOrthProj ⟨hHerm, hIdem⟩ ?_
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, mulVecLin_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨orthProjMatrix V *ᵥ (Uᴴ *ᵥ x), orthProjMatrix_mulVec_mem V (Uᴴ *ᵥ x), ?_⟩
    rw [mulVec_mulVec, mulVec_mulVec]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨U *ᵥ v, ?_⟩
    have hmul : (U * orthProjMatrix V * Uᴴ) *ᵥ (U *ᵥ v) =
        ((U * orthProjMatrix V * Uᴴ) * U) *ᵥ v := mulVec_mulVec v _ U
    rw [hmul, Matrix.mul_assoc (U * orthProjMatrix V) Uᴴ U, hU_left, Matrix.mul_one,
      ← mulVec_mulVec, orthProjMatrix_mulVec_eq_self_iff.mpr hv]

/-- **Minus-order lattice isomorphism for orthogonal projection matrices.** For subspaces
`M, N : Submodule 𝕜 (n → 𝕜)`, `(orthProjMatrix M).MinusLE (orthProjMatrix N)` holds if and only if
`M ≤ N`. -/
@[simp]
theorem orthProjMatrix_minusLE_orthProjMatrix_iff {M N : Submodule 𝕜 (n → 𝕜)} :
    (orthProjMatrix M).MinusLE (orthProjMatrix N) ↔ M ≤ N := by
  rw [Matrix.MinusLE, minusLE_iff_left_mul_eq_of_isHermitian
    (isHermitian_orthProjMatrix M) (isIdempotentElem_orthProjMatrix M)
    (isHermitian_orthProjMatrix N) (isIdempotentElem_orthProjMatrix N)]
  refine ⟨fun h v hv ↦ ?_, fun hMN ↦ ?_⟩
  · rw [← orthProjMatrix_mulVec_eq_self_iff] at hv
    rw [← hv, ← h, ← mulVec_mulVec]
    exact orthProjMatrix_mulVec_mem N _
  · refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
    exact orthProjMatrix_mulVec_eq_self_iff.mpr (hMN (orthProjMatrix_mulVec_mem M x))

end OrthProjMatrix

end Papers.arxiv_2402_13083
