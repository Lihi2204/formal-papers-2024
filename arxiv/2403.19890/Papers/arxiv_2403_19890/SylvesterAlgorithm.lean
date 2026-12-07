module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin D. Stubbs, Simon Becker, Lin Lin, "On
   the Hartree-Fock Ground State Manifold in Magic Angle Twisted Graphene Systems",
   arXiv:2403.19890 (v1), https://arxiv.org/abs/2403.19890. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2403_19890.HartreeFockEnergy

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Sylvester Equation, Translation Symmetry Breaking, and Vectorization Algorithm

This module formalizes Section 5 of `arXiv:2403.19890v1` on the Sylvester commutator equation at
zero momentum transfer `q = 0`:
1. Complex matrix eigenvalues as characteristic-polynomial roots, coprimality of characteristic
   polynomials under disjoint spectra, and Lemma 5.1 (`lem:sylvester`, `eq:sylvester`) establishing
   unique zero solvability of `X A - B X = 0` when the eigenvalues of `A` and `B` are disjoint.
2. Proposition 2 (`prop:no-translation-breaking`): if `P` is a Hartree-Fock ground state 1-RDM of
   the frustration-free flat-band interacting Hamiltonian and there exists `G ∈ Γ*` for which
   `Λ_k(G)` and `Λ_{k'}(G)` have disjoint eigenvalues, then `P(k, k') = 0`.
3. The Section 5.3 vectorization algorithm (`sec:alg-for-translation-breaking`,
   `eq:vec-commutator-q0`, `eq:mkk_g`, `eq:vec-matrix`), Proposition 3
   (`prop:translation-breaking-alg`) showing that the infinite Gram series `M_{k, k'}` converges,
   is positive semidefinite, and has kernel equal to the intersection of the kernels of all
   `M_{k, k'}(G)`, together with box truncation convergence and tail-norm decay as `L → ∞`.

## Main declarations

- `Papers.arxiv_2403_19890.HasMatrixEigenvalue`,
  `Papers.arxiv_2403_19890.hasMatrixEigenvalue_iff_isRoot_charpoly`,
  `Papers.arxiv_2403_19890.isCoprime_charpoly_of_disjoint_eigenvalues`: complex matrix
  eigenvalues, characteristic-polynomial roots, and coprimality under disjoint spectra.
- `Papers.arxiv_2403_19890.sylvester_zero_solution`,
  `Papers.arxiv_2403_19890.sylvester_unique_zero`,
  `Papers.arxiv_2403_19890.sylvester_eq_zero_iff`: Lemma 5.1 (`lem:sylvester`, `eq:sylvester`).
- `Papers.arxiv_2403_19890.no_translation_breaking`,
  `Papers.arxiv_2403_19890.isTranslationInvariant_of_disjoint_formFactor_eigenvalues`:
  Proposition 2 (`prop:no-translation-breaking`) and global translation invariance.
- `Papers.arxiv_2403_19890.sylvMat`, `Papers.arxiv_2403_19890.sylvMat_mulVec_vec`,
  `Papers.arxiv_2403_19890.sylvMat_mulVec_vec_eq_zero_iff`: vectorized Sylvester matrix
  `M_{k, k'}(G)` (`eq:mkk_g`, `eq:vec-commutator-q0`).
- `Papers.arxiv_2403_19890.sylvGram`, `Papers.arxiv_2403_19890.summable_sylvGram_term`,
  `Papers.arxiv_2403_19890.sylvGram_isHermitian`, `Papers.arxiv_2403_19890.sylvGram_posSemidef`,
  `Papers.arxiv_2403_19890.sylvGram_mulVec_eq_zero_iff`,
  `Papers.arxiv_2403_19890.sylvGram_mulVec_vec_eq_zero_iff`,
  `Papers.arxiv_2403_19890.sylvGram_mulVec_vec_block_eq_zero_of_isHFGroundState`: summed Gram
  matrix `M_{k, k'}` (`eq:vec-matrix`) and Proposition 3 (`prop:translation-breaking-alg`).
- `Papers.arxiv_2403_19890.sylvBox`, `Papers.arxiv_2403_19890.sylvGramTrunc`,
  `Papers.arxiv_2403_19890.sylvGramTrunc_posSemidef`,
  `Papers.arxiv_2403_19890.tendsto_sylvGramTrunc`,
  `Papers.arxiv_2403_19890.summable_tail_formFactor_normSq`,
  `Papers.arxiv_2403_19890.tendsto_tail_formFactor_normSq`,
  `Papers.arxiv_2403_19890.norm_sylvGram_sub_sylvGramTrunc_le`: finite-box truncation convergence
  and reciprocal-lattice tail decay.

## Source correspondence

Formalizes Section 5 (`sec:sylv-equat-transl`, `lem:sylvester`, `eq:sylvester`,
`prop:no-translation-breaking`) and Section 5.3 (`sec:alg-for-translation-breaking`,
`eq:vec-commutator-q0`, `eq:mkk_g`, `eq:vec-matrix`, `prop:translation-breaking-alg`, and lines
877–879) of `arXiv:2403.19890v1`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2403_19890

/-! ### 1. Disjoint eigenvalues, coprime characteristic polynomials, and Lemma 5.1 -/

section SylvesterLemma

/-- `μ ∈ ℂ` is an eigenvalue of `A : Matrix (Fin n) (Fin n) ℂ` if `A *ᵥ v = μ • v` for some
nonzero vector `v : Fin n → ℂ`. -/
def HasMatrixEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) : Prop :=
  ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v

lemma hasMatrixEigenvalue_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    HasMatrixEigenvalue A μ ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by rfl

/-- Over `ℂ`, `μ` is an eigenvalue of `A : Matrix (Fin n) (Fin n) ℂ` if and only if `μ` is a root
of the characteristic polynomial `A.charpoly`. -/
theorem hasMatrixEigenvalue_iff_isRoot_charpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (μ : ℂ) :
    HasMatrixEigenvalue A μ ↔ A.charpoly.IsRoot μ := by
  rw [hasMatrixEigenvalue_iff, Polynomial.IsRoot.def, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hscalar : (Matrix.scalar (Fin n) μ - A) *ᵥ v = μ • v - A *ᵥ v := by
    ext i; simp [Matrix.sub_mulVec, Matrix.scalar_apply]
  rw [hscalar, sub_eq_zero, eq_comm]

/-- Over the algebraically closed field `ℂ`, if `A` and `B` have no common eigenvalues, then their
characteristic polynomials `A.charpoly` and `B.charpoly` are coprime in `Polynomial ℂ`. -/
theorem isCoprime_charpoly_of_disjoint_eigenvalues {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hdisj : ∀ μ : ℂ, HasMatrixEigenvalue A μ → ¬HasMatrixEigenvalue B μ) :
    IsCoprime A.charpoly B.charpoly := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A.charpoly B.charpoly]
  intro μ
  simp only [Polynomial.coe_aeval_eq_eval, ne_eq, ← Polynomial.IsRoot.def,
    ← hasMatrixEigenvalue_iff_isRoot_charpoly]
  by_cases hA : HasMatrixEigenvalue A μ
  · exact Or.inr (hdisj μ hA)
  · exact Or.inl hA

/-- Existence of the trivial solution to the homogeneous Sylvester equation: `X = 0` always
satisfies `X * A - B * X = 0`. -/
theorem sylvester_zero_solution {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (0 : Matrix (Fin n) (Fin n) ℂ) * A - B * 0 = 0 := by simp

/-- Uniqueness for the homogeneous Sylvester equation: if the eigenvalues of `A` and `B` are
disjoint, then `X = 0` is the unique solution to `X * A - B * X = 0`. -/
theorem sylvester_unique_zero {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hdisj : ∀ μ : ℂ, HasMatrixEigenvalue A μ → ¬HasMatrixEigenvalue B μ)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X * A - B * X = 0) : X = 0 := by
  have hcop : IsCoprime B.charpoly A.charpoly :=
    (isCoprime_charpoly_of_disjoint_eigenvalues hdisj).symm
  have hBX : B * X - X * A = 0 := by rw [← neg_eq_zero, neg_sub, hX]
  exact (Matrix.existsUnique_sylvester_of_isCoprime_charpoly B A hcop 0).unique hBX (by simp)

/-- Equivalence characterization for the homogeneous Sylvester equation: when `A` and `B` have
disjoint eigenvalues, `X * A - B * X = 0` holds if and only if `X = 0`. -/
theorem sylvester_eq_zero_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hdisj : ∀ μ : ℂ, HasMatrixEigenvalue A μ → ¬HasMatrixEigenvalue B μ)
    (X : Matrix (Fin n) (Fin n) ℂ) : X * A - B * X = 0 ↔ X = 0 :=
  ⟨sylvester_unique_zero hdisj, fun h ↦ h ▸ sylvester_zero_solution A B⟩

end SylvesterLemma

/-! ### 2. Proposition 2: ruling out translation symmetry breaking -/

section NoTranslationBreaking

universe u

variable {M nkx nky : ℕ} [NeZero nkx] [NeZero nky]
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- Spectral obstruction to translation symmetry breaking: if `P` is the 1-RDM of a Hartree-Fock
ground state of a frustration-free FBI Hamiltonian and there exists `G ∈ Γ*` such that the
eigenvalues of `Λ_k(G)` and `Λ_{k'}(G)` are disjoint, then `P(k, k') = 0`. -/
theorem no_translation_breaking (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ} (hP : IsHFGroundState S V P)
    {k k' : KGrid nkx nky}
    (hG : ∃ G : ℤ × ℤ, ∀ μ : ℂ,
      HasMatrixEigenvalue (S.formFactorGrid k (recipLift nkx nky G)) μ →
        ¬HasMatrixEigenvalue (S.formFactorGrid k' (recipLift nkx nky G)) μ) :
    block P k k' = 0 := by
  rcases hG with ⟨G, hdisj⟩
  exact sylvester_unique_zero (fun μ hk' hk ↦ hdisj μ hk hk')
    (comm_formFactor_recip_of_isHFGroundState S V hP k k' G)

/-- Global translation invariance from disjoint form-factor spectra: if every distinct pair
`k ≠ k'` admits `G ∈ Γ*` at which `Λ_k(G)` and `Λ_{k'}(G)` have disjoint eigenvalues, then every
Hartree-Fock ground state 1-RDM `P` is translation invariant. -/
theorem isTranslationInvariant_of_disjoint_formFactor_eigenvalues
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ} (hP : IsHFGroundState S V P)
    (hdisj : ∀ k k' : KGrid nkx nky, k ≠ k' → ∃ G : ℤ × ℤ, ∀ μ : ℂ,
      HasMatrixEigenvalue (S.formFactorGrid k (recipLift nkx nky G)) μ →
        ¬HasMatrixEigenvalue (S.formFactorGrid k' (recipLift nkx nky G)) μ) :
    IsTranslationInvariant P :=
  (isTranslationInvariant_iff P).mpr fun k k' hne ↦
    no_translation_breaking S V hP (hdisj k k' hne)

end NoTranslationBreaking

/-! ### 3. Section 5.3 vectorization, Gram series, Proposition 3, and box truncation -/

section VectorizationAlgorithm

universe u

variable {M nkx nky : ℕ}
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

/-- The `(2M)² × (2M)²` vectorized Sylvester matrix:
`M_{k, k'}(G) = Λ_{k'}(G)ᵀ ⊗ I_{(2M) × (2M)} - I_{(2M) × (2M)} ⊗ Λ_k(G)`. -/
noncomputable def sylvMat (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) (G : ℤ × ℤ) :
    Matrix (Fin (2 * M) × Fin (2 * M)) (Fin (2 * M) × Fin (2 * M)) ℂ :=
  (S.formFactorGrid k' (recipLift nkx nky G))ᵀ ⊗ₖ 1 -
    1 ⊗ₖ S.formFactorGrid k (recipLift nkx nky G)

lemma sylvMat_def (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) (G : ℤ × ℤ) :
    sylvMat S k k' G =
      (S.formFactorGrid k' (recipLift nkx nky G))ᵀ ⊗ₖ 1 -
        1 ⊗ₖ S.formFactorGrid k (recipLift nkx nky G) := by rfl

/-- Column-stacking vectorization identity:
`M_{k, k'}(G) *ᵥ vec(X) = vec(X Λ_{k'}(G) - Λ_k(G) X)`. -/
theorem sylvMat_mulVec_vec (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) (G : ℤ × ℤ)
    (X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) :
    sylvMat S k k' G *ᵥ X.vec =
      (X * S.formFactorGrid k' (recipLift nkx nky G) -
        S.formFactorGrid k (recipLift nkx nky G) * X).vec := by
  set A := S.formFactorGrid k (recipLift nkx nky G)
  set B := S.formFactorGrid k' (recipLift nkx nky G)
  have hvec := Matrix.vec_sylvesterMap A B X
  rw [Matrix.sylvesterMap_apply] at hvec
  have hmat : sylvMat S k k' G =
      -((1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) ⊗ₖ A -
        Bᵀ ⊗ₖ (1 : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)) := by rw [sylvMat_def, neg_sub]
  have hrhs : (X * B - A * X).vec = -(A * X - X * B).vec := by
    have hmap := map_neg (Matrix.vecLinearEquiv ℂ (Fin (2 * M)) (Fin (2 * M))) (A * X - X * B)
    rwa [neg_sub, Matrix.coe_vecLinearEquiv] at hmap
  rw [hmat, Matrix.neg_mulVec, hrhs, hvec]

/-- Kernel characterization of `sylvMat` on vectorized matrices:
`M_{k, k'}(G) *ᵥ vec(X) = 0` if and only if `X Λ_{k'}(G) - Λ_k(G) X = 0`. -/
theorem sylvMat_mulVec_vec_eq_zero_iff (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky)
    (G : ℤ × ℤ) (X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) :
    sylvMat S k k' G *ᵥ X.vec = 0 ↔
      X * S.formFactorGrid k' (recipLift nkx nky G) -
        S.formFactorGrid k (recipLift nkx nky G) * X = 0 := by
  rw [sylvMat_mulVec_vec S k k' G X, Matrix.vec_eq_zero_iff]

/-- The infinite Sylvester Gram matrix `M_{k, k'} = ∑'_{G ∈ Γ*} M_{k, k'}(G)† M_{k, k'}(G)`. -/
noncomputable def sylvGram (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) :
    Matrix (Fin (2 * M) × Fin (2 * M)) (Fin (2 * M) × Fin (2 * M)) ℂ :=
  ∑' G : ℤ × ℤ, (sylvMat S k k' G)ᴴ * sylvMat S k k' G

lemma sylvGram_def (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) :
    sylvGram S k k' = ∑' G : ℤ × ℤ, (sylvMat S k k' G)ᴴ * sylvMat S k k' G := by rfl

private lemma frobenius_norm_sq_kronecker {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ‖A ⊗ₖ B‖ ^ 2 = ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp_rw [Fintype.sum_prod_type, Matrix.kronecker_apply, map_mul, Finset.sum_mul_sum]

private lemma frobenius_norm_sq_one (n : ℕ) :
    ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2 = (n : ℝ) := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  have hrow : ∀ i : Fin n,
      ∑ j : Fin n, Complex.normSq ((1 : Matrix (Fin n) (Fin n) ℂ) i j) = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · simp
  simp [hrow]

private lemma norm_sylvMat_conjTranspose_mul_self_le (S : FlatBandSystem M nkx nky ℋ)
    (k k' : KGrid nkx nky) (G : ℤ × ℤ) :
    ‖(sylvMat S k k' G)ᴴ * sylvMat S k k' G‖ ≤
      2 * ((2 * M : ℕ) : ℝ) *
        (‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2 +
          ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2) := by
  set A := S.formFactorGrid k' (recipLift nkx nky G)
  set B := S.formFactorGrid k (recipLift nkx nky G)
  set I₂M : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ := 1
  have hmul : ‖(sylvMat S k k' G)ᴴ * sylvMat S k k' G‖ ≤ ‖sylvMat S k k' G‖ ^ 2 := by
    calc ‖(sylvMat S k k' G)ᴴ * sylvMat S k k' G‖
        ≤ ‖(sylvMat S k k' G)ᴴ‖ * ‖sylvMat S k k' G‖ := Matrix.frobenius_norm_mul _ _
      _ = ‖sylvMat S k k' G‖ ^ 2 := by rw [Matrix.frobenius_norm_conjTranspose, sq]
  have hsub : ‖sylvMat S k k' G‖ ^ 2 ≤ 2 * (‖Aᵀ ⊗ₖ I₂M‖ ^ 2 + ‖I₂M ⊗ₖ B‖ ^ 2) := by
    rw [sylvMat_def]
    nlinarith [norm_sub_le (Aᵀ ⊗ₖ I₂M) (I₂M ⊗ₖ B), norm_nonneg (Aᵀ ⊗ₖ I₂M - I₂M ⊗ₖ B),
      sq_nonneg (‖Aᵀ ⊗ₖ I₂M‖ - ‖I₂M ⊗ₖ B‖)]
  have h1 : ‖Aᵀ ⊗ₖ I₂M‖ ^ 2 = ‖A‖ ^ 2 * ((2 * M : ℕ) : ℝ) := by
    rw [frobenius_norm_sq_kronecker, Matrix.frobenius_norm_transpose, frobenius_norm_sq_one]
  have h2 : ‖I₂M ⊗ₖ B‖ ^ 2 = ((2 * M : ℕ) : ℝ) * ‖B‖ ^ 2 := by
    rw [frobenius_norm_sq_kronecker, frobenius_norm_sq_one]
  linarith

/-- Absolute summability (in Frobenius norm) of the Gram summands
`M_{k, k'}(G)† M_{k, k'}(G)` on `ℤ × ℤ` whenever `‖Λ_k(G)‖_F^2` and `‖Λ_{k'}(G)‖_F^2` are
summable. -/
theorem summable_sylvGram_term (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    Summable fun G : ℤ × ℤ ↦ (sylvMat S k k' G)ᴴ * sylvMat S k k' G :=
  Summable.of_norm_bounded ((hk'.add hk).mul_left (2 * ((2 * M : ℕ) : ℝ)))
    (norm_sylvMat_conjTranspose_mul_self_le S k k')

private lemma matrix_hasSum_apply {ι : Type*}
    {F : (ℤ × ℤ) → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} (hF : HasSum F A) (i j : ι) :
    HasSum (fun G : ℤ × ℤ ↦ F G i j) (A i j) := by
  let evalHom : Matrix ι ι ℂ →+ ℂ :=
    { toFun := fun X ↦ X i j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact hF.map evalHom ((continuous_apply j).comp (continuous_apply i))

private lemma matrix_tsum_apply {ι : Type*}
    {F : (ℤ × ℤ) → Matrix ι ι ℂ} (hF : Summable F) (i j : ι) :
    (∑' G : ℤ × ℤ, F G) i j = ∑' G : ℤ × ℤ, F G i j :=
  (matrix_hasSum_apply hF.hasSum i j).tsum_eq.symm

private lemma star_dotProduct_conjTranspose_mul_self {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = ((∑ i : ι, Complex.normSq ((A *ᵥ x) i) : ℝ) : ℂ) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul', Complex.ofReal_sum,
    ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

private lemma hasSum_sylvGram_quadForm (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2)
    (x : Fin (2 * M) × Fin (2 * M) → ℂ) :
    HasSum (fun G : ℤ × ℤ ↦ ((∑ i : Fin (2 * M) × Fin (2 * M),
      Complex.normSq ((sylvMat S k k' G *ᵥ x) i) : ℝ) : ℂ))
      (star x ⬝ᵥ (sylvGram S k k' *ᵥ x)) := by
  have hterm := summable_sylvGram_term S hk hk'
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦ hasSum_sum (s := Finset.univ) fun j _ ↦
    ((matrix_hasSum_apply hterm.hasSum i j).mul_right (x j)).mul_left (star (x i))
  have hrhs : (∑ i : Fin (2 * M) × Fin (2 * M), ∑ j : Fin (2 * M) × Fin (2 * M),
      star (x i) * (sylvGram S k k' i j * x j)) = star x ⬝ᵥ (sylvGram S k k' *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [← sylvGram_def, hrhs] at hsum
  refine hsum.congr_fun fun G ↦ ?_
  rw [← star_dotProduct_conjTranspose_mul_self (sylvMat S k k' G) x]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]

/-- Hermitian symmetry of the infinite Sylvester Gram matrix `M_{k, k'}`. -/
theorem sylvGram_isHermitian (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    (sylvGram S k k').IsHermitian := by
  have hterm := summable_sylvGram_term S hk hk'
  ext i j
  rw [Matrix.conjTranspose_apply]
  refine ((matrix_hasSum_apply hterm.hasSum j i).star.congr_fun fun G ↦ ?_).unique
    (matrix_hasSum_apply hterm.hasSum i j)
  have hH := Matrix.isHermitian_conjTranspose_mul_self (sylvMat S k k' G)
  simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq i) j).symm

/-- The infinite Sylvester Gram matrix `M_{k, k'}` is positive semidefinite under square-summable
reciprocal-lattice form factors. -/
theorem sylvGram_posSemidef (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    (sylvGram S k k').PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨sylvGram_isHermitian S hk hk', fun x ↦ ?_⟩
  rw [← (hasSum_sylvGram_quadForm S hk hk' x).tsum_eq, ← Complex.ofReal_tsum, Complex.zero_le_real]
  exact tsum_nonneg fun G ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _

/-- The kernel of the Sylvester Gram matrix `M_{k, k'}` is precisely the intersection of the
kernels of `M_{k, k'}(G)` over all `G ∈ Γ*`. -/
theorem sylvGram_mulVec_eq_zero_iff (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2)
    (x : Fin (2 * M) × Fin (2 * M) → ℂ) :
    sylvGram S k k' *ᵥ x = 0 ↔ ∀ G : ℤ × ℤ, sylvMat S k k' G *ᵥ x = 0 := by
  constructor
  · intro hx G
    have hqf := hasSum_sylvGram_quadForm S hk hk' x
    rw [hx, dotProduct_zero] at hqf
    have hm := hqf.map Complex.reCLM Complex.reCLM.continuous
    rw [map_zero] at hm
    have hre : HasSum (fun G' : ℤ × ℤ ↦
        ∑ i : Fin (2 * M) × Fin (2 * M), Complex.normSq ((sylvMat S k k' G' *ᵥ x) i)) 0 :=
      hm.congr_fun fun G' ↦ by simp
    have hnonneg : ∀ G' : ℤ × ℤ,
        0 ≤ ∑ i : Fin (2 * M) × Fin (2 * M), Complex.normSq ((sylvMat S k k' G' *ᵥ x) i) :=
      fun G' ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
    have hG : (∑ i : Fin (2 * M) × Fin (2 * M), Complex.normSq ((sylvMat S k k' G *ᵥ x) i)) = 0 :=
      le_antisymm ((hre.summable.le_tsum G fun j _ ↦ hnonneg j).trans hre.tsum_eq.le) (hnonneg G)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _] at hG
    ext i; exact Complex.normSq_eq_zero.mp (hG i (Finset.mem_univ i))
  · intro hker
    have hterm := summable_sylvGram_term S hk hk'
    ext i; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, sylvGram_def]
    have hrow : ∑ j : Fin (2 * M) × Fin (2 * M),
        (∑' G : ℤ × ℤ, (sylvMat S k k' G)ᴴ * sylvMat S k k' G) i j * x j =
        ∑' G : ℤ × ℤ, (((sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x) i := by
      calc ∑ j, (∑' G, (sylvMat S k k' G)ᴴ * sylvMat S k k' G) i j * x j
          = ∑ j, ∑' G, ((sylvMat S k k' G)ᴴ * sylvMat S k k' G) i j * x j :=
            Finset.sum_congr rfl fun j _ ↦ by rw [matrix_tsum_apply hterm i j, tsum_mul_right]
        _ = ∑' G, ∑ j, ((sylvMat S k k' G)ᴴ * sylvMat S k k' G) i j * x j :=
            (Summable.tsum_finsetSum fun j _ ↦
              (matrix_hasSum_apply hterm.hasSum i j).summable.mul_right (x j)).symm
        _ = ∑' G, (((sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x) i := rfl
    rw [hrow]
    have hzero : ∀ G : ℤ × ℤ, (((sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x) i = 0 := fun G ↦ by
      rw [← Matrix.mulVec_mulVec, hker G, Matrix.mulVec_zero, Pi.zero_apply]
    simp [hzero]

/-- Matrix-commutator characterization of the kernel of `M_{k, k'}`: `vec(X)` lies in the kernel
of `M_{k, k'}` if and only if `X Λ_{k'}(G) - Λ_k(G) X = 0` for all `G ∈ Γ*`. -/
theorem sylvGram_mulVec_vec_eq_zero_iff (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2)
    (X : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ) :
    sylvGram S k k' *ᵥ X.vec = 0 ↔
      ∀ G : ℤ × ℤ,
        X * S.formFactorGrid k' (recipLift nkx nky G) -
          S.formFactorGrid k (recipLift nkx nky G) * X = 0 := by
  rw [sylvGram_mulVec_eq_zero_iff S hk hk' X.vec]
  exact forall_congr' fun G ↦ sylvMat_mulVec_vec_eq_zero_iff S k k' G X

/-- Every momentum block `P(k, k')` of a Hartree-Fock ground state 1-RDM `P` has vectorization
lying in the kernel of `M_{k, k'}` whenever `‖Λ_k(G)‖_F^2` and `‖Λ_{k'}(G)‖_F^2` are summable. -/
theorem sylvGram_mulVec_vec_block_eq_zero_of_isHFGroundState [NeZero nkx] [NeZero nky]
    (S : FlatBandSystem M nkx nky ℋ) (V : CoulombPotential S)
    {P : Matrix (ModeIndex M nkx nky) (ModeIndex M nkx nky) ℂ}
    (hP : IsHFGroundState S V P) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    sylvGram S k k' *ᵥ (block P k k').vec = 0 :=
  (sylvGram_mulVec_vec_eq_zero_iff S hk hk' (block P k k')).mpr
    (comm_formFactor_recip_of_isHFGroundState S V hP k k')

/-- Symmetric reciprocal-lattice truncation box `[-L, L] × [-L, L] ⊆ ℤ × ℤ`. -/
def sylvBox (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)

lemma sylvBox_def (L : ℕ) :
    sylvBox L = Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ) := by rfl

@[simp]
lemma mem_sylvBox {L : ℕ} {G : ℤ × ℤ} :
    G ∈ sylvBox L ↔
      (-(L : ℤ) ≤ G.1 ∧ G.1 ≤ (L : ℤ)) ∧ (-(L : ℤ) ≤ G.2 ∧ G.2 ≤ (L : ℤ)) := by
  simp [sylvBox_def]

private lemma tendsto_sylvBox_atTop : Filter.Tendsto sylvBox Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun s ↦ ⟨s.sup fun G ↦ max G.1.natAbs G.2.natAbs, fun L hL G hG ↦ ?_⟩
  have hmax : max G.1.natAbs G.2.natAbs ≤ L :=
    (Finset.le_sup (f := fun p : ℤ × ℤ ↦ max p.1.natAbs p.2.natAbs) hG).trans hL
  have h1 : G.1.natAbs ≤ L := (le_max_left _ _).trans hmax
  have h2 : G.2.natAbs ≤ L := (le_max_right _ _).trans hmax
  rw [mem_sylvBox]
  omega

/-- Finite-box truncation `M_{k, k'}^{(L)} = ∑_{G ∈ [-L, L]^2} M_{k, k'}(G)† M_{k, k'}(G)` of the
Sylvester Gram matrix `sylvGram`. -/
noncomputable def sylvGramTrunc (S : FlatBandSystem M nkx nky ℋ)
    (k k' : KGrid nkx nky) (L : ℕ) :
    Matrix (Fin (2 * M) × Fin (2 * M)) (Fin (2 * M) × Fin (2 * M)) ℂ :=
  ∑ G ∈ sylvBox L, (sylvMat S k k' G)ᴴ * sylvMat S k k' G

lemma sylvGramTrunc_def (S : FlatBandSystem M nkx nky ℋ) (k k' : KGrid nkx nky) (L : ℕ) :
    sylvGramTrunc S k k' L = ∑ G ∈ sylvBox L, (sylvMat S k k' G)ᴴ * sylvMat S k k' G := by rfl

/-- Every finite-box truncation `sylvGramTrunc S k k' L` is positive semidefinite. -/
theorem sylvGramTrunc_posSemidef (S : FlatBandSystem M nkx nky ℋ)
    (k k' : KGrid nkx nky) (L : ℕ) : (sylvGramTrunc S k k' L).PosSemidef := by
  rw [sylvGramTrunc_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun G _ ↦
      (Matrix.isHermitian_conjTranspose_mul_self (sylvMat S k k' G)).eq
  · have hmv : (∑ G ∈ sylvBox L, (sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x =
        ∑ G ∈ sylvBox L, ((sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      exact Finset.sum_comm
    have hsum : star x ⬝ᵥ ((∑ G ∈ sylvBox L, (sylvMat S k k' G)ᴴ * sylvMat S k k' G) *ᵥ x) =
        ((∑ G ∈ sylvBox L, ∑ i : Fin (2 * M) × Fin (2 * M),
          Complex.normSq ((sylvMat S k k' G *ᵥ x) i) : ℝ) : ℂ) := by
      rw [hmv, dotProduct_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun G _ ↦
        star_dotProduct_conjTranspose_mul_self (sylvMat S k k' G) x
    rw [hsum, Complex.zero_le_real]
    exact Finset.sum_nonneg fun G _ ↦ Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _

/-- Convergence of the truncated Sylvester Gram matrices `sylvGramTrunc S k k' L` to
`sylvGram S k k'` as `L → ∞` under square-summable reciprocal-lattice form factors. -/
theorem tendsto_sylvGramTrunc (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    Filter.Tendsto (sylvGramTrunc S k k') Filter.atTop (nhds (sylvGram S k k')) :=
  (summable_sylvGram_term S hk hk').hasSum.comp tendsto_sylvBox_atTop

/-- Summability of the exterior reciprocal-lattice tail of `‖Λ_{k'}(G)‖_F^2` outside `sylvBox L`. -/
theorem summable_tail_formFactor_normSq (S : FlatBandSystem M nkx nky ℋ) {k' : KGrid nkx nky}
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) (L : ℕ) :
    Summable fun G : {G : ℤ × ℤ // G ∉ sylvBox L} ↦
      ‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2 :=
  (hk'.subtype _ :
    Summable fun G : {G : ℤ × ℤ // G ∉ sylvBox L} ↦
      ‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2)

/-- Tail decay of reciprocal-lattice form factor norms: under square-summability `hk'`,
`∑'_{G ∉ sylvBox L} ‖Λ_{k'}(G)‖_F^2 → 0` as `L → ∞`. -/
theorem tendsto_tail_formFactor_normSq (S : FlatBandSystem M nkx nky ℋ) {k' : KGrid nkx nky}
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) :
    Filter.Tendsto
      (fun L : ℕ ↦ ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L},
        ‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  let f : (ℤ × ℤ) → ℝ := fun G ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2
  have htail : (fun L : ℕ ↦ ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L}, f G.1) =
      fun L : ℕ ↦ (∑' G : ℤ × ℤ, f G) - ∑ G ∈ sylvBox L, f G :=
    funext fun L ↦ eq_sub_of_add_eq' (hk'.sum_add_tsum_subtype_compl (sylvBox L))
  rw [htail, ← sub_self (∑' G : ℤ × ℤ, f G)]
  exact tendsto_const_nhds.sub (hk'.hasSum.comp tendsto_sylvBox_atTop)

/-- Quantitative Frobenius truncation bound controlling `‖M_{k, k'} - M_{k, k'}^{(L)}‖_F` by the
exterior tail sums of `‖Λ_{k'}(G)‖_F^2` and `‖Λ_k(G)‖_F^2` outside `sylvBox L`. -/
theorem norm_sylvGram_sub_sylvGramTrunc_le (S : FlatBandSystem M nkx nky ℋ) {k k' : KGrid nkx nky}
    (hk : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k (recipLift nkx nky G)‖ ^ 2)
    (hk' : Summable fun G : ℤ × ℤ ↦ ‖S.formFactorGrid k' (recipLift nkx nky G)‖ ^ 2) (L : ℕ) :
    ‖sylvGram S k k' - sylvGramTrunc S k k' L‖ ≤
      2 * ((2 * M : ℕ) : ℝ) *
        ((∑' G : {G : ℤ × ℤ // G ∉ sylvBox L},
            ‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2) +
          ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L},
            ‖S.formFactorGrid k (recipLift nkx nky G.1)‖ ^ 2) := by
  have hnorm_summ : Summable fun G : {G : ℤ × ℤ // G ∉ sylvBox L} ↦
      ‖(sylvMat S k k' G.1)ᴴ * sylvMat S k k' G.1‖ :=
    ((summable_sylvGram_term S hk hk').subtype _).norm
  have htk := summable_tail_formFactor_normSq S hk L
  have htk' := summable_tail_formFactor_normSq S hk' L
  have hmaj := (htk'.add htk).mul_left (2 * ((2 * M : ℕ) : ℝ))
  have hsub : sylvGram S k k' - sylvGramTrunc S k k' L =
      ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L}, (sylvMat S k k' G.1)ᴴ * sylvMat S k k' G.1 :=
    sub_eq_of_eq_add'
      ((summable_sylvGram_term S hk hk').sum_add_tsum_subtype_compl (sylvBox L)).symm
  rw [hsub]
  calc ‖∑' G : {G : ℤ × ℤ // G ∉ sylvBox L}, (sylvMat S k k' G.1)ᴴ * sylvMat S k k' G.1‖
      ≤ ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L}, ‖(sylvMat S k k' G.1)ᴴ * sylvMat S k k' G.1‖ :=
        norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L}, 2 * ((2 * M : ℕ) : ℝ) *
          (‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2 +
            ‖S.formFactorGrid k (recipLift nkx nky G.1)‖ ^ 2) :=
        hnorm_summ.tsum_mono hmaj fun G ↦ norm_sylvMat_conjTranspose_mul_self_le S k k' G.1
    _ = 2 * ((2 * M : ℕ) : ℝ) *
          ((∑' G : {G : ℤ × ℤ // G ∉ sylvBox L},
              ‖S.formFactorGrid k' (recipLift nkx nky G.1)‖ ^ 2) +
            ∑' G : {G : ℤ × ℤ // G ∉ sylvBox L},
              ‖S.formFactorGrid k (recipLift nkx nky G.1)‖ ^ 2) := by
        rw [tsum_mul_left, htk'.tsum_add htk]

end VectorizationAlgorithm

end Papers.arxiv_2403_19890
