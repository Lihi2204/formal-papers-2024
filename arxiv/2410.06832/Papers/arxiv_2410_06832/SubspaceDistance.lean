module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Shubin Fu, Yingjie Zhou,
   Changqing Ye, Eric T. Chung, "Learning a generalized multiscale prolongation operator",
   arXiv:2410.06832, https://arxiv.org/abs/2410.06832. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Weighted Subspace Distance and Block-Diagonal Prolongation Structure

Formalizes the $\tilde{\kappa}$-weighted Grassmannian chordal subspace distance used as the neural
network training loss in Section 3.2 (`\label{defdist}`) and proves all five metric and
basis-invariance properties of Theorem 3.1, together with the block-diagonal subdomain assembly
used in Theorem 3.3 (`\label{thm2}`):

1. **Weighted inner product and $\tilde{\kappa}$-orthonormal bases**:
   $\tilde{\kappa}$-inner product $(u, v)_{\tilde{\kappa}} = \sum_i \tilde{\kappa}_i u_i v_i$,
   weighted orthonormal column predicate `HasWeightedOrthonormalCols`, canonical construction of a
   $\tilde{\kappa}$-orthonormal basis matrix `orthonormalBasisMatrix` for any full-column-rank
   prolongation block $P$, and Euclidean orthogonal projector $M = \sqrt{\tilde{\kappa}} T
   T^\intercal \sqrt{\tilde{\kappa}}$.
2. **Subspace distance (`subspaceDistOfBasis`, `subspaceDist`) and Theorem 3.1**:
   $\mathrm{dist}_{\tilde{\kappa}}(P^{(1)}, P^{(2)}) =
   (n^c - \|(T^{(1)})^\intercal \tilde{\kappa} T^{(2)}\|_F^2)^{1/2}$, proved:
   - invariant under change of $\tilde{\kappa}$-orthonormal basis (`subspaceDistOfBasis_congr`),
   - well-defined with nonnegative radicand $0 \le n^c - \|(T^{(1)})^\intercal \tilde{\kappa}
     T^{(2)}\|_F^2$ (`subspaceDist_radicand_nonneg`),
   - positive definite: $\mathrm{dist}_{\tilde{\kappa}}(P^{(1)}, P^{(2)}) = 0 \iff X^{(1)} =
     X^{(2)}$ (`subspaceDistOfBasis_eq_zero_iff`),
   - symmetric (`subspaceDistOfBasis_symm`), and
   - satisfying the triangle inequality via the projector Frobenius identity
     $\|M^{(1)} - M^{(2)}\|_F^2 = 2\,\mathrm{dist}_{\tilde{\kappa}}(P^{(1)}, P^{(2)})^2$
     (`subspaceDistOfBasis_triangle`).
3. **Subdomain block-diagonal assembly (`blockDiagMatrix`)**:
   block-diagonal assembly of local subdomain prolongation operators $P_1, \dots, P_n$ and local
   $\tilde{\kappa}_j$-orthonormal bases $T_1, \dots, T_n$ into global operators on $\bigoplus_j
   \mathbb{R}^{N_j}$.

## Main declarations

- `Papers.arxiv_2410_06832.weightedInner`, `Papers.arxiv_2410_06832.weightedNormSq`,
  `Papers.arxiv_2410_06832.HasWeightedOrthonormalCols`,
  `Papers.arxiv_2410_06832.orthonormalBasisMatrix`,
  `Papers.arxiv_2410_06832.weightedProjector`.
- `Papers.arxiv_2410_06832.subspaceDistOfBasis`, `Papers.arxiv_2410_06832.subspaceDist`,
  `Papers.arxiv_2410_06832.subspaceDistOfBasis_congr`,
  `Papers.arxiv_2410_06832.subspaceDist_radicand_nonneg`,
  `Papers.arxiv_2410_06832.subspaceDistOfBasis_eq_zero_iff`,
  `Papers.arxiv_2410_06832.subspaceDistOfBasis_symm`,
  `Papers.arxiv_2410_06832.subspaceDistOfBasis_triangle`.
- `Papers.arxiv_2410_06832.blockDiagMatrix`,
  `Papers.arxiv_2410_06832.blockWeights`,
  `Papers.arxiv_2410_06832.hasWeightedOrthonormalCols_blockDiagMatrix`.

## Source correspondence

- `main.tex` (`arXiv:2410.06832v2`):
  - Definition 1 (`\label{defdist}`): `weightedInner`, `HasWeightedOrthonormalCols`,
    `orthonormalBasisMatrix`, `subspaceDistOfBasis`, `subspaceDist`.
  - Theorem 3.1 (lines 455–539): `subspaceDistOfBasis_congr`, `subspaceDist_radicand_nonneg`,
    `subspaceDistOfBasis_eq_zero_iff`, `subspaceDistOfBasis_symm`,
    `weightedProjector_frobenius_norm_sub_sq`, `subspaceDistOfBasis_triangle`.
  - Theorem 3.3 (`\label{thm2}`, block-diagonal setup, line 572): `blockDiagMatrix`,
    `blockWeights`, `hasWeightedOrthonormalCols_blockDiagMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2410_06832

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Weighted Inner Product and $\tilde{\kappa}$-Orthonormal Bases -/

section WeightedInner

/-- The $\tilde{\kappa}$-weighted inner product $(u, v)_{\tilde{\kappa}} =
\sum_i \tilde{\kappa}_i u_i v_i$ on `I → ℝ`. -/
def weightedInner {I : Type*} [Fintype I] (κ : I → ℝ) (u v : I → ℝ) : ℝ :=
  ∑ i : I, κ i * u i * v i

/-- The $\tilde{\kappa}$-weighted squared norm $\|u\|_{\tilde{\kappa}}^2 =
(u, u)_{\tilde{\kappa}} = \sum_i \tilde{\kappa}_i u_i^2$. -/
def weightedNormSq {I : Type*} [Fintype I] (κ : I → ℝ) (u : I → ℝ) : ℝ :=
  weightedInner κ u u

/-- Definitional expansion of `weightedInner`. -/
theorem weightedInner_def {I : Type*} [Fintype I] (κ : I → ℝ) (u v : I → ℝ) :
    weightedInner κ u v = ∑ i : I, κ i * u i * v i := rfl

/-- Dot-product representation `weightedInner κ u v = dotProduct u (diagonal κ *ᵥ v)`. -/
theorem weightedInner_eq_dotProduct {I : Type*} [Fintype I] [DecidableEq I]
    (κ : I → ℝ) (u v : I → ℝ) :
    weightedInner κ u v = dotProduct u (diagonal κ *ᵥ v) := by
  simp only [weightedInner_def, dotProduct, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Symmetry of `weightedInner`: `weightedInner κ u v = weightedInner κ v u`. -/
theorem weightedInner_comm {I : Type*} [Fintype I] (κ : I → ℝ) (u v : I → ℝ) :
    weightedInner κ u v = weightedInner κ v u := by
  simp only [weightedInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nonnegativity of `weightedNormSq κ u` when `κ ≥ 0`. -/
theorem weightedNormSq_nonneg {I : Type*} [Fintype I] {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (u : I → ℝ) : 0 ≤ weightedNormSq κ u := by
  simp only [weightedNormSq, weightedInner_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hk := hκ i
  have hsq : 0 ≤ u i * u i := mul_self_nonneg _
  nlinarith

/-- Definiteness of `weightedNormSq κ u = 0 ↔ u = 0` when `κ > 0`. -/
theorem weightedNormSq_eq_zero_iff {I : Type*} [Fintype I] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i)
    (u : I → ℝ) : weightedNormSq κ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [weightedNormSq, weightedInner_def, h]⟩
  have hsum : ∑ j : I, κ j * u j * u j = 0 := h
  have hterm : κ i * u i * u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
      have hk := (hκ j).le
      have hsq : 0 ≤ u j * u j := mul_self_nonneg _
      nlinarith).mp hsum i (Finset.mem_univ i)
  have hki : κ i ≠ 0 := (hκ i).ne'
  have hu2 : u i * u i = 0 := by
    have : κ i * (u i * u i) = 0 := by
      linarith [show κ i * (u i * u i) = κ i * u i * u i by ring]
    exact (mul_eq_zero.mp this).resolve_left hki
  exact mul_self_eq_zero.mp hu2

/-- Predicate asserting that the columns of `T : Matrix I J ℝ` form a
$\tilde{\kappa}$-orthonormal set: `Tᵀ * diagonal κ * T = 1`. -/
def HasWeightedOrthonormalCols {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (κ : I → ℝ) (T : Matrix I J ℝ) : Prop :=
  Tᵀ * diagonal κ * T = 1

/-- Definitional characterization of `HasWeightedOrthonormalCols`. -/
theorem hasWeightedOrthonormalCols_iff {I J : Type*} [Fintype I] [DecidableEq I] [DecidableEq J]
    (κ : I → ℝ) (T : Matrix I J ℝ) :
    HasWeightedOrthonormalCols κ T ↔ Tᵀ * diagonal κ * T = 1 := Iff.rfl

/-- Column-wise inner product characterization of `HasWeightedOrthonormalCols`. -/
theorem hasWeightedOrthonormalCols_iff_weightedInner {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] (κ : I → ℝ) (T : Matrix I J ℝ) :
    HasWeightedOrthonormalCols κ T ↔
      ∀ k l : J, weightedInner κ (T.col k) (T.col l) = if k = l then 1 else 0 := by
  rw [hasWeightedOrthonormalCols_iff, ← Matrix.ext_iff]
  refine ⟨fun h k l ↦ ?_, fun h k l ↦ ?_⟩
  · have hkl := h k l
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hkl
    have hrhs : (1 : Matrix J J ℝ) k l = if k = l then 1 else 0 := by
      by_cases heq : k = l
      · subst heq; simp
      · simp [heq]
    rw [weightedInner_def, ← hrhs, ← hkl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [col_apply]
    ring
  · have hkl := h k l
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hrhs : (1 : Matrix J J ℝ) k l = if k = l then 1 else 0 := by
      by_cases heq : k = l
      · subst heq; simp
      · simp [heq]
    rw [hrhs, ← hkl, weightedInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [col_apply]
    ring

/-- Any matrix with $\tilde{\kappa}$-orthonormal columns has injective left multiplication
`T.mulVec`. -/
theorem HasWeightedOrthonormalCols.mulVec_injective {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {κ : I → ℝ} {T : Matrix I J ℝ}
    (hT : HasWeightedOrthonormalCols κ T) : Function.Injective T.mulVec := by
  intro x y hxy
  have hmul : (Tᵀ * diagonal κ * T) *ᵥ x = (Tᵀ * diagonal κ * T) *ᵥ y := by
    simp only [← mulVec_mulVec, hxy]
  rwa [hT, one_mulVec, one_mulVec] at hmul

/-- Square-root scaling map $\xi = \sqrt{\tilde{\kappa}} \psi$ converting the
$\tilde{\kappa}$-weighted inner product into the standard Euclidean inner product. -/
noncomputable def sqrtWeightScale {I J : Type*} [Fintype I] [DecidableEq I]
    (κ : I → ℝ) (T : Matrix I J ℝ) : Matrix I J ℝ :=
  diagonal (fun i ↦ Real.sqrt (κ i)) * T

/-- If `κ ≥ 0`, then `sqrtWeightScale κ T` has Euclidean-orthonormal columns
`Ξᵀ * Ξ = 1` if and only if `T` has `κ`-orthonormal columns. -/
theorem hasWeightedOrthonormalCols_iff_sqrtWeightScale {I J : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i) (T : Matrix I J ℝ) :
    HasWeightedOrthonormalCols κ T ↔
      (sqrtWeightScale κ T)ᵀ * sqrtWeightScale κ T = 1 := by
  rw [hasWeightedOrthonormalCols_iff, sqrtWeightScale, transpose_mul, diagonal_transpose]
  have hdiag : diagonal (fun i ↦ Real.sqrt (κ i)) * diagonal (fun i ↦ Real.sqrt (κ i)) =
      diagonal κ := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply]
    split_ifs with hij
    · exact Real.mul_self_sqrt (hκ i)
    · rfl
  have hassoc : (Tᵀ * diagonal (fun i ↦ Real.sqrt (κ i))) *
      (diagonal (fun i ↦ Real.sqrt (κ i)) * T) =
      Tᵀ * (diagonal (fun i ↦ Real.sqrt (κ i)) * diagonal (fun i ↦ Real.sqrt (κ i))) * T := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hdiag]

private lemma diagInv_mul_diagSqrt {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) :
    diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) * diagonal (fun i ↦ Real.sqrt (κ i)) = 1 := by
  ext i j
  simp only [diagonal_mul_diagonal, diagonal_apply]
  split_ifs with hij
  · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hκ i))]
  · simp [hij]

private lemma diagSqrt_mul_diagInv {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) :
    diagonal (fun i ↦ Real.sqrt (κ i)) * diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) = 1 := by
  ext i j
  simp only [diagonal_mul_diagonal, diagonal_apply]
  split_ifs with hij
  · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hκ i))]
  · simp [hij]

/-- Dimension equality between `J` and the range of `√κ * P` for full-column-rank `P`. -/
theorem card_eq_finrank_scaledRange {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) :
    Fintype.card J = Module.finrank ℝ
      (LinearMap.range (diagonal (fun i ↦ Real.sqrt (κ i)) * P).toEuclideanLin) := by
  have hQ_inj : Function.Injective (diagonal (fun i ↦ Real.sqrt (κ i)) * P).mulVecLin := by
    intro x y hxy
    have h1 := congrArg (fun v ↦ diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) *ᵥ v) hxy
    change (diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) *ᵥ
        ((diagonal (fun i ↦ Real.sqrt (κ i)) * P) *ᵥ x)) =
      (diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) *ᵥ
        ((diagonal (fun i ↦ Real.sqrt (κ i)) * P) *ᵥ y)) at h1
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, diagInv_mul_diagSqrt hκ,
      Matrix.one_mul] at h1
    exact hP h1
  have hlin_inj : Function.Injective
      (diagonal (fun i ↦ Real.sqrt (κ i)) * P).toEuclideanLin := by
    intro x y hxy
    have hxy' : (diagonal (fun i ↦ Real.sqrt (κ i)) * P).mulVecLin x.ofLp =
        (diagonal (fun i ↦ Real.sqrt (κ i)) * P).mulVecLin y.ofLp :=
      congrArg WithLp.ofLp hxy
    exact WithLp.ofLp_injective 2 (hQ_inj hxy')
  have hfr := LinearMap.finrank_range_of_inj hlin_inj
  rw [finrank_euclideanSpace] at hfr
  exact hfr.symm

/-- Index equivalence between `J` and `Fin (finrank ℝ (range (√κ * P)))` for full-column-rank
`P : Matrix I J ℝ`. -/
noncomputable def scaledRangeEquiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) :
    J ≃ Fin (Module.finrank ℝ
      (LinearMap.range (diagonal (fun i ↦ Real.sqrt (κ i)) * P).toEuclideanLin)) :=
  Fintype.equivOfCardEq ((card_eq_finrank_scaledRange hκ hP).trans (Fintype.card_fin _).symm)

/-- Canonical $\tilde{\kappa}$-orthonormal basis matrix for the column space of any full-column-rank
prolongation matrix `P : Matrix I J ℝ` when `κ > 0`. -/
noncomputable def orthonormalBasisMatrix {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) : Matrix I J ℝ :=
  let Q : Matrix I J ℝ := diagonal (fun i ↦ Real.sqrt (κ i)) * P
  let b := stdOrthonormalBasis ℝ (LinearMap.range Q.toEuclideanLin)
  let e := scaledRangeEquiv hκ hP
  diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹) * Matrix.of fun i j ↦ (b (e j)).1.ofLp i

/-- The canonical matrix `orthonormalBasisMatrix hκ hP` has $\tilde{\kappa}$-orthonormal columns. -/
theorem hasWeightedOrthonormalCols_orthonormalBasisMatrix {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) :
    HasWeightedOrthonormalCols κ (orthonormalBasisMatrix hκ hP) := by
  rw [hasWeightedOrthonormalCols_iff_sqrtWeightScale (fun i ↦ (hκ i).le)]
  let Q : Matrix I J ℝ := diagonal (fun i ↦ Real.sqrt (κ i)) * P
  let b := stdOrthonormalBasis ℝ (LinearMap.range Q.toEuclideanLin)
  let e := scaledRangeEquiv hκ hP
  have hsqrt_eq : sqrtWeightScale κ (orthonormalBasisMatrix hκ hP) =
      Matrix.of fun i j ↦ (b (e j)).1.ofLp i := by
    simp only [sqrtWeightScale, orthonormalBasisMatrix, ← Matrix.mul_assoc,
      diagSqrt_mul_diagInv hκ, Matrix.one_mul]
    rfl
  rw [hsqrt_eq]
  ext k l
  simp only [Matrix.mul_apply, transpose_apply, of_apply]
  have horth := orthonormal_iff_ite.mp b.orthonormal (e k) (e l)
  simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    e.injective.eq_iff] at horth
  have hrhs : (1 : Matrix J J ℝ) k l = if k = l then 1 else 0 := by
    by_cases heq : k = l
    · subst heq; simp
    · simp [heq]
  rw [hrhs, ← horth]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The column space of `orthonormalBasisMatrix hκ hP` coincides with
`LinearMap.range P.mulVecLin`. -/
theorem range_orthonormalBasisMatrix {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {κ : I → ℝ} (hκ : ∀ i, 0 < κ i) {P : Matrix I J ℝ}
    (hP : Function.Injective P.mulVec) :
    LinearMap.range (orthonormalBasisMatrix hκ hP).mulVecLin = LinearMap.range P.mulVecLin := by
  let Dsqrt : Matrix I I ℝ := diagonal (fun i ↦ Real.sqrt (κ i))
  let Dinv : Matrix I I ℝ := diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹)
  let Q : Matrix I J ℝ := Dsqrt * P
  let b := stdOrthonormalBasis ℝ (LinearMap.range Q.toEuclideanLin)
  let e := scaledRangeEquiv hκ hP
  let U : Matrix I J ℝ := Matrix.of fun i j ↦ (b (e j)).1.ofLp i
  have hU_mulVec : ∀ c : J → ℝ, U *ᵥ c = (∑ j : J, c j • b (e j)).1.ofLp := by
    intro c
    have hsum : ∀ s : Finset J,
        (∑ j ∈ s, c j • b (e j)).1.ofLp =
          fun i ↦ ∑ j ∈ s, (b (e j)).1.ofLp i * c j := by
      intro s
      induction s using Finset.induction_on with
      | empty => ext i; simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Submodule.coe_add, Submodule.coe_smul, WithLp.ofLp_add,
          WithLp.ofLp_smul, ih]
        ext i
        rw [Finset.sum_insert ha]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    have hfin := hsum Finset.univ
    ext i
    have hi := congrFun hfin i
    rw [hi]
    simp [mulVec, dotProduct, U, of_apply, mul_comm]
  have hU_range : LinearMap.range U.mulVecLin = LinearMap.range Q.mulVecLin := by
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    constructor
    · rintro ⟨c, rfl⟩
      rw [hU_mulVec]
      obtain ⟨y, hy⟩ := (∑ j : J, c j • b (e j)).2
      exact ⟨y.ofLp, congrArg WithLp.ofLp hy⟩
    · rintro ⟨y, rfl⟩
      let w : LinearMap.range Q.toEuclideanLin :=
        ⟨Q.toEuclideanLin (WithLp.toLp 2 y), LinearMap.mem_range_self _ _⟩
      refine ⟨fun j ↦ b.repr w (e j), ?_⟩
      rw [hU_mulVec, Equiv.sum_comp e fun k ↦ b.repr w k • b k, b.sum_repr w]
      rfl
  have hcancel : ∀ y : J → ℝ, Dinv *ᵥ (Q *ᵥ y) = P *ᵥ y := by
    intro y
    rw [mulVec_mulVec]
    change (Dinv * (Dsqrt * P)) *ᵥ y = P *ᵥ y
    rw [← Matrix.mul_assoc, diagInv_mul_diagSqrt hκ, Matrix.one_mul]
  have hdecomp : orthonormalBasisMatrix hκ hP = Dinv * U := rfl
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, hdecomp]
  constructor
  · rintro ⟨c, rfl⟩
    have hc : U *ᵥ c ∈ LinearMap.range U.mulVecLin := ⟨c, rfl⟩
    rw [hU_range] at hc
    obtain ⟨y, hy⟩ := hc
    refine ⟨y, ?_⟩
    change Q *ᵥ y = U *ᵥ c at hy
    rw [← mulVec_mulVec, ← hy, hcancel]
  · rintro ⟨y, rfl⟩
    have hy : Q *ᵥ y ∈ LinearMap.range Q.mulVecLin := ⟨y, rfl⟩
    rw [← hU_range] at hy
    obtain ⟨c, hc⟩ := hy
    change U *ᵥ c = Q *ᵥ y at hc
    refine ⟨c, ?_⟩
    rw [← mulVec_mulVec, hc, hcancel]

end WeightedInner

/-! ### 2. Subspace Distance (`\label{defdist}`) and Theorem 3.1 -/

section SubspaceDist

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Subspace distance $\mathrm{dist}_{\tilde{\kappa}}(P^{(1)}, P^{(2)}) =
\sqrt{n^c - \|(T^{(1)})^\intercal \tilde{\kappa} T^{(2)}\|_F^2}$ evaluated on
$\tilde{\kappa}$-orthonormal basis matrices `T₁, T₂ : Matrix I J ℝ`. -/
noncomputable def subspaceDistOfBasis (κ : I → ℝ) (T₁ T₂ : Matrix I J ℝ) : ℝ :=
  Real.sqrt ((Fintype.card J : ℝ) - ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2)

/-- Definitional expansion of `subspaceDistOfBasis`. -/
@[simp]
theorem subspaceDistOfBasis_def (κ : I → ℝ) (T₁ T₂ : Matrix I J ℝ) :
    subspaceDistOfBasis κ T₁ T₂ =
      Real.sqrt ((Fintype.card J : ℝ) - ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2) := rfl

/-- Subspace distance $\mathrm{dist}_{\tilde{\kappa}}(P^{(1)}, P^{(2)})$ directly on
full-column-rank prolongation blocks `P₁, P₂ : Matrix I J ℝ` (`\label{defdist}`). -/
noncomputable def subspaceDist (κ : I → ℝ) (hκ : ∀ i, 0 < κ i)
    {P₁ P₂ : Matrix I J ℝ} (hP₁ : Function.Injective P₁.mulVec)
    (hP₂ : Function.Injective P₂.mulVec) : ℝ :=
  subspaceDistOfBasis κ (orthonormalBasisMatrix hκ hP₁) (orthonormalBasisMatrix hκ hP₂)

/-- Definitional expansion of `subspaceDist`. -/
@[simp]
theorem subspaceDist_def (κ : I → ℝ) (hκ : ∀ i, 0 < κ i)
    {P₁ P₂ : Matrix I J ℝ} (hP₁ : Function.Injective P₁.mulVec)
    (hP₂ : Function.Injective P₂.mulVec) :
    subspaceDist κ hκ hP₁ hP₂ =
      subspaceDistOfBasis κ (orthonormalBasisMatrix hκ hP₁) (orthonormalBasisMatrix hκ hP₂) := rfl

/-- Euclidean orthogonal projector $M = \Xi \Xi^\intercal = \sqrt{\tilde{\kappa}} T T^\intercal
\sqrt{\tilde{\kappa}}$ onto $\sqrt{\tilde{\kappa}} X$, used in Theorem 3.1 (line 519). -/
noncomputable def weightedProjector (κ : I → ℝ) (T : Matrix I J ℝ) : Matrix I I ℝ :=
  sqrtWeightScale κ T * (sqrtWeightScale κ T)ᵀ

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : ‖B‖ ^ 2 = (Bᵀ * B).trace := by
  have h := Matrix.frobenius_inner_eq_trace_conjTranspose_mul B B
  rw [real_inner_self_eq_norm_sq] at h
  simpa using h

private lemma frobenius_norm_sq_mul_orth {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) {M : Matrix n n ℝ} (hM : M * Mᵀ = 1) :
    ‖B * M‖ ^ 2 = ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, transpose_mul]
  calc (Mᵀ * Bᵀ * (B * M)).trace
      = ((Mᵀ * (Bᵀ * B)) * M).trace := by simp only [Matrix.mul_assoc]
    _ = (M * (Mᵀ * (Bᵀ * B))).trace := trace_mul_comm _ M
    _ = ((M * Mᵀ) * (Bᵀ * B)).trace := by simp only [Matrix.mul_assoc]
    _ = (Bᵀ * B).trace := by rw [hM, Matrix.one_mul]

private lemma frobenius_norm_sq_transpose_mul_orth {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {M : Matrix m m ℝ} (hM : M * Mᵀ = 1) (B : Matrix m n ℝ) :
    ‖Mᵀ * B‖ ^ 2 = ‖B‖ ^ 2 := by
  have ht : ‖(Mᵀ * B)ᵀ‖ ^ 2 = ‖Bᵀ‖ ^ 2 := by
    rw [transpose_mul, transpose_transpose]
    exact frobenius_norm_sq_mul_orth Bᵀ hM
  simpa only [frobenius_norm_transpose] using ht

/-- **Theorem 3.1 (1) — Basis independence**: if `T₁, T₁'` are $\tilde{\kappa}$-orthonormal bases
spanning the same subspace `X₁`, and `T₂, T₂'` are $\tilde{\kappa}$-orthonormal bases spanning the
same subspace `X₂`, then `subspaceDistOfBasis κ T₁ T₂ = subspaceDistOfBasis κ T₁' T₂'`. -/
theorem subspaceDistOfBasis_congr {κ : I → ℝ} {T₁ T₁' T₂ T₂' : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁) (hT₁' : HasWeightedOrthonormalCols κ T₁')
    (hT₂ : HasWeightedOrthonormalCols κ T₂) (hT₂' : HasWeightedOrthonormalCols κ T₂')
    (hr₁ : LinearMap.range T₁.mulVecLin = LinearMap.range T₁'.mulVecLin)
    (hr₂ : LinearMap.range T₂.mulVecLin = LinearMap.range T₂'.mulVecLin) :
    subspaceDistOfBasis κ T₁ T₂ = subspaceDistOfBasis κ T₁' T₂' := by
  have hchange : ∀ {A A' : Matrix I J ℝ},
      HasWeightedOrthonormalCols κ A → HasWeightedOrthonormalCols κ A' →
      LinearMap.range A.mulVecLin = LinearMap.range A'.mulVecLin →
      ∃ M : Matrix J J ℝ, A' = A * M ∧ M * Mᵀ = 1 := by
    intro A A' hA hA' hr
    let M : Matrix J J ℝ := Aᵀ * diagonal κ * A'
    have hAM : A * M = A' := by
      ext i l
      have hcol : A'.col l ∈ LinearMap.range A'.mulVecLin :=
        ⟨Pi.single l 1, by simp [mulVec_single]⟩
      rw [← hr] at hcol
      obtain ⟨c, hc⟩ := hcol
      have hc' : A *ᵥ c = A'.col l := hc
      have hMc : M.col l = c := by
        ext k
        have h1 : (Aᵀ * diagonal κ * A') *ᵥ Pi.single l (1 : ℝ) = c := by
          have hs : A' *ᵥ Pi.single l (1 : ℝ) = A'.col l := by simp [mulVec_single]
          rw [← mulVec_mulVec, hs, ← hc', mulVec_mulVec, hA, one_mulVec]
        simpa [M, mulVec_single] using congrFun h1 k
      have hcol_eq : (A * M).col l = A'.col l := by
        rw [col_mul_eq_mulVec_col, hMc, hc']
      exact congrFun hcol_eq i
    have hMM : Mᵀ * M = 1 := by
      have h1 : Mᵀ * M = (A * M)ᵀ * diagonal κ * (A * M) := by
        calc Mᵀ * M
            = Mᵀ * 1 * M := by rw [Matrix.mul_one]
          _ = Mᵀ * (Aᵀ * diagonal κ * A) * M := by rw [hA]
          _ = (Mᵀ * Aᵀ) * diagonal κ * (A * M) := by simp only [Matrix.mul_assoc]
          _ = (A * M)ᵀ * diagonal κ * (A * M) := by rw [transpose_mul A M]
      rw [h1, hAM, hA']
    exact ⟨M, hAM.symm, mul_eq_one_comm.mp hMM⟩
  obtain ⟨M₁, rfl, hM₁⟩ := hchange hT₁ hT₁' hr₁
  obtain ⟨M₂, rfl, hM₂⟩ := hchange hT₂ hT₂' hr₂
  simp only [subspaceDistOfBasis]
  congr 2
  rw [transpose_mul]
  have hassoc : M₁ᵀ * T₁ᵀ * diagonal κ * (T₂ * M₂) =
      M₁ᵀ * ((T₁ᵀ * diagonal κ * T₂) * M₂) := by simp only [Matrix.mul_assoc]
  rw [hassoc, frobenius_norm_sq_transpose_mul_orth hM₁, frobenius_norm_sq_mul_orth _ hM₂]

/-- Equivalence between `subspaceDist` and `subspaceDistOfBasis` for any choice of
$\tilde{\kappa}$-orthonormal bases spanning the column spaces of `P₁` and `P₂`. -/
theorem subspaceDist_eq_of_orthonormalBasis {κ : I → ℝ} (hκ : ∀ i, 0 < κ i)
    {P₁ P₂ : Matrix I J ℝ} (hP₁ : Function.Injective P₁.mulVec)
    (hP₂ : Function.Injective P₂.mulVec) {T₁ T₂ : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁) (hT₂ : HasWeightedOrthonormalCols κ T₂)
    (hr₁ : LinearMap.range T₁.mulVecLin = LinearMap.range P₁.mulVecLin)
    (hr₂ : LinearMap.range T₂.mulVecLin = LinearMap.range P₂.mulVecLin) :
    subspaceDist κ hκ hP₁ hP₂ = subspaceDistOfBasis κ T₁ T₂ :=
  subspaceDistOfBasis_congr
    (hasWeightedOrthonormalCols_orthonormalBasisMatrix hκ hP₁) hT₁
    (hasWeightedOrthonormalCols_orthonormalBasisMatrix hκ hP₂) hT₂
    ((range_orthonormalBasisMatrix hκ hP₁).trans hr₁.symm)
    ((range_orthonormalBasisMatrix hκ hP₂).trans hr₂.symm)

private lemma projector_idempotent_and_symm {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {T : Matrix I J ℝ} (hT : HasWeightedOrthonormalCols κ T) :
    (weightedProjector κ T)ᵀ = weightedProjector κ T ∧
      weightedProjector κ T * weightedProjector κ T = weightedProjector κ T ∧
      (weightedProjector κ T).trace = (Fintype.card J : ℝ) := by
  have hΞ : (sqrtWeightScale κ T)ᵀ * sqrtWeightScale κ T = 1 :=
    (hasWeightedOrthonormalCols_iff_sqrtWeightScale hκ T).mp hT
  refine ⟨?_, ?_, ?_⟩
  · simp [weightedProjector, transpose_mul]
  · calc weightedProjector κ T * weightedProjector κ T
        = sqrtWeightScale κ T * ((sqrtWeightScale κ T)ᵀ * sqrtWeightScale κ T) *
            (sqrtWeightScale κ T)ᵀ := by simp only [weightedProjector, Matrix.mul_assoc]
      _ = weightedProjector κ T := by rw [hΞ, Matrix.mul_one, weightedProjector]
  · calc (weightedProjector κ T).trace
        = ((sqrtWeightScale κ T)ᵀ * sqrtWeightScale κ T).trace :=
          trace_mul_comm (sqrtWeightScale κ T) (sqrtWeightScale κ T)ᵀ
      _ = (1 : Matrix J J ℝ).trace := by rw [hΞ]
      _ = (Fintype.card J : ℝ) := by simp

private lemma trace_weightedProjector_mul {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    (T₁ T₂ : Matrix I J ℝ) :
    ((weightedProjector κ T₁)ᵀ * weightedProjector κ T₂).trace =
      ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 := by
  have hdiag : diagonal (fun i ↦ Real.sqrt (κ i)) * diagonal (fun i ↦ Real.sqrt (κ i)) =
      diagonal κ := by
    ext i j
    simp only [diagonal_mul_diagonal, diagonal_apply]
    split_ifs with hij
    · exact Real.mul_self_sqrt (hκ i)
    · rfl
  have hcross : (sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂ = T₁ᵀ * diagonal κ * T₂ := by
    rw [sqrtWeightScale, sqrtWeightScale, transpose_mul, diagonal_transpose]
    calc (T₁ᵀ * diagonal (fun i ↦ Real.sqrt (κ i))) *
            (diagonal (fun i ↦ Real.sqrt (κ i)) * T₂)
        = T₁ᵀ * (diagonal (fun i ↦ Real.sqrt (κ i)) *
            diagonal (fun i ↦ Real.sqrt (κ i))) * T₂ := by
          simp only [Matrix.mul_assoc]
      _ = T₁ᵀ * diagonal κ * T₂ := by rw [hdiag]
  rw [frobenius_norm_sq_eq_trace, ← hcross, transpose_mul, transpose_transpose]
  let Ξ₁ := sqrtWeightScale κ T₁
  let Ξ₂ := sqrtWeightScale κ T₂
  have htr : ((Ξ₂ᵀ * Ξ₁) * (Ξ₁ᵀ * Ξ₂)).trace =
      ((Ξ₁ * Ξ₁ᵀ) * (Ξ₂ * Ξ₂ᵀ)).trace := by
    calc ((Ξ₂ᵀ * Ξ₁) * (Ξ₁ᵀ * Ξ₂)).trace
        = ((Ξ₁ᵀ * Ξ₂) * (Ξ₂ᵀ * Ξ₁)).trace := trace_mul_comm _ _
      _ = (Ξ₁ᵀ * (Ξ₂ * Ξ₂ᵀ * Ξ₁)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ξ₂ * Ξ₂ᵀ * Ξ₁) * Ξ₁ᵀ).trace := trace_mul_comm _ _
      _ = ((Ξ₂ * Ξ₂ᵀ) * (Ξ₁ * Ξ₁ᵀ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Ξ₁ * Ξ₁ᵀ) * (Ξ₂ * Ξ₂ᵀ)).trace := trace_mul_comm _ _
  have hproj : ((weightedProjector κ T₁)ᵀ * weightedProjector κ T₂).trace =
      ((Ξ₁ * Ξ₁ᵀ) * (Ξ₂ * Ξ₂ᵀ)).trace := by
    simp only [weightedProjector, Ξ₁, Ξ₂, transpose_mul, transpose_transpose]
  exact hproj.trans htr.symm

/-- Exact Frobenius distance identity from the proof of Theorem 3.1 (line 524):
$\|M^{(1)} - M^{(2)}\|_F^2 = 2 (n^c - \|(T^{(1)})^\intercal \tilde{\kappa} T^{(2)}\|_F^2)$. -/
theorem weightedProjector_frobenius_norm_sub_sq {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {T₁ T₂ : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁) (hT₂ : HasWeightedOrthonormalCols κ T₂) :
    ‖weightedProjector κ T₁ - weightedProjector κ T₂‖ ^ 2 =
      2 * ((Fintype.card J : ℝ) - ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2) := by
  obtain ⟨hS₁, hI₁, htr₁⟩ := projector_idempotent_and_symm hκ hT₁
  obtain ⟨hS₂, hI₂, htr₂⟩ := projector_idempotent_and_symm hκ hT₂
  have hn₁ : ‖weightedProjector κ T₁‖ ^ 2 = (Fintype.card J : ℝ) := by
    rw [frobenius_norm_sq_eq_trace, hS₁, hI₁, htr₁]
  have hn₂ : ‖weightedProjector κ T₂‖ ^ 2 = (Fintype.card J : ℝ) := by
    rw [frobenius_norm_sq_eq_trace, hS₂, hI₂, htr₂]
  have htr12 : ((weightedProjector κ T₁)ᵀ * weightedProjector κ T₂).trace =
      ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 := trace_weightedProjector_mul hκ T₁ T₂
  have htr21 : ((weightedProjector κ T₂)ᵀ * weightedProjector κ T₁).trace =
      ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 := by
    calc ((weightedProjector κ T₂)ᵀ * weightedProjector κ T₁).trace
        = (weightedProjector κ T₂ * (weightedProjector κ T₁)ᵀ).trace := by rw [hS₂, hS₁]
      _ = ((weightedProjector κ T₁)ᵀ * weightedProjector κ T₂).trace := trace_mul_comm _ _
      _ = ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 := htr12
  rw [frobenius_norm_sq_eq_trace, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, ← frobenius_norm_sq_eq_trace, ← frobenius_norm_sq_eq_trace,
    hn₁, hn₂, htr12, htr21]
  ring

/-- **Theorem 3.1 (2) — Non-negativity**: $n^c - \|(T^{(1)})^\intercal \tilde{\kappa}
T^{(2)}\|_F^2 \ge 0$ whenever `κ ≥ 0` and `T₁, T₂` have $\tilde{\kappa}$-orthonormal columns. -/
theorem subspaceDist_radicand_nonneg {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {T₁ T₂ : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁) (hT₂ : HasWeightedOrthonormalCols κ T₂) :
    0 ≤ (Fintype.card J : ℝ) - ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 := by
  have h := weightedProjector_frobenius_norm_sub_sq hκ hT₁ hT₂
  have hsq : 0 ≤ ‖weightedProjector κ T₁ - weightedProjector κ T₂‖ ^ 2 := sq_nonneg _
  linarith

/-- Nonnegativity of `subspaceDistOfBasis`. -/
theorem subspaceDistOfBasis_nonneg (κ : I → ℝ) (T₁ T₂ : Matrix I J ℝ) :
    0 ≤ subspaceDistOfBasis κ T₁ T₂ :=
  Real.sqrt_nonneg _

/-- **Theorem 3.1 (4) — Symmetry**: `subspaceDistOfBasis κ T₁ T₂ = subspaceDistOfBasis κ T₂ T₁`. -/
theorem subspaceDistOfBasis_symm (κ : I → ℝ) (T₁ T₂ : Matrix I J ℝ) :
    subspaceDistOfBasis κ T₁ T₂ = subspaceDistOfBasis κ T₂ T₁ := by
  simp only [subspaceDistOfBasis]
  congr 2
  have ht : (T₁ᵀ * diagonal κ * T₂)ᵀ = T₂ᵀ * diagonal κ * T₁ := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [← frobenius_norm_transpose (T₁ᵀ * diagonal κ * T₂), ht]

/-- **Theorem 3.1 (5) — Triangle inequality**:
`subspaceDistOfBasis κ T₁ T₃ ≤ subspaceDistOfBasis κ T₁ T₂ + subspaceDistOfBasis κ T₂ T₃`. -/
theorem subspaceDistOfBasis_triangle {κ : I → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {T₁ T₂ T₃ : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁)
    (hT₂ : HasWeightedOrthonormalCols κ T₂)
    (hT₃ : HasWeightedOrthonormalCols κ T₃) :
    subspaceDistOfBasis κ T₁ T₃ ≤
      subspaceDistOfBasis κ T₁ T₂ + subspaceDistOfBasis κ T₂ T₃ := by
  have htri : ‖weightedProjector κ T₁ - weightedProjector κ T₃‖ ≤
      ‖weightedProjector κ T₁ - weightedProjector κ T₂‖ +
        ‖weightedProjector κ T₂ - weightedProjector κ T₃‖ := by
    simpa only [sub_add_sub_cancel] using
      norm_add_le (weightedProjector κ T₁ - weightedProjector κ T₂)
        (weightedProjector κ T₂ - weightedProjector κ T₃)
  have hsqrt : ∀ a b : Matrix I J ℝ,
      HasWeightedOrthonormalCols κ a → HasWeightedOrthonormalCols κ b →
      ‖weightedProjector κ a - weightedProjector κ b‖ =
        Real.sqrt 2 * subspaceDistOfBasis κ a b := by
    intro a b ha hb
    rw [← Real.sqrt_sq (norm_nonneg _), weightedProjector_frobenius_norm_sub_sq hκ ha hb,
      Real.sqrt_mul zero_le_two, subspaceDistOfBasis]
  rw [hsqrt T₁ T₃ hT₁ hT₃, hsqrt T₁ T₂ hT₁ hT₂, hsqrt T₂ T₃ hT₂ hT₃] at htri
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  nlinarith

/-- **Theorem 3.1 (3) — Positive definiteness**: for $\tilde{\kappa} > 0$ and
$\tilde{\kappa}$-orthonormal basis matrices `T₁, T₂`,
`subspaceDistOfBasis κ T₁ T₂ = 0 ↔ LinearMap.range T₁.mulVecLin = LinearMap.range T₂.mulVecLin`. -/
theorem subspaceDistOfBasis_eq_zero_iff {κ : I → ℝ} (hκ : ∀ i, 0 < κ i)
    {T₁ T₂ : Matrix I J ℝ}
    (hT₁ : HasWeightedOrthonormalCols κ T₁) (hT₂ : HasWeightedOrthonormalCols κ T₂) :
    subspaceDistOfBasis κ T₁ T₂ = 0 ↔
      LinearMap.range T₁.mulVecLin = LinearMap.range T₂.mulVecLin := by
  constructor
  · intro h0
    have hrad : (Fintype.card J : ℝ) - ‖T₁ᵀ * diagonal κ * T₂‖ ^ 2 = 0 := by
      have hsq : subspaceDistOfBasis κ T₁ T₂ ^ 2 = 0 := by rw [h0]; ring
      rwa [subspaceDistOfBasis,
        Real.sq_sqrt (subspaceDist_radicand_nonneg (fun i ↦ (hκ i).le) hT₁ hT₂)] at hsq
    have hp : ‖weightedProjector κ T₁ - weightedProjector κ T₂‖ ^ 2 = 0 := by
      rw [weightedProjector_frobenius_norm_sub_sq (fun i ↦ (hκ i).le) hT₁ hT₂, hrad]; ring
    have hp0 : weightedProjector κ T₁ = weightedProjector κ T₂ :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hp))
    let Dsqrt : Matrix I I ℝ := diagonal (fun i ↦ Real.sqrt (κ i))
    let Dinv : Matrix I I ℝ := diagonal (fun i ↦ (Real.sqrt (κ i))⁻¹)
    have hDinv_Dsqrt : Dinv * Dsqrt = 1 := diagInv_mul_diagSqrt hκ
    have hΞ₁ : (sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₁ = 1 :=
      (hasWeightedOrthonormalCols_iff_sqrtWeightScale (fun i ↦ (hκ i).le) T₁).mp hT₁
    have hΞ₂ : (sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₂ = 1 :=
      (hasWeightedOrthonormalCols_iff_sqrtWeightScale (fun i ↦ (hκ i).le) T₂).mp hT₂
    have hproj_id : ∀ {A : Matrix I J ℝ},
        (sqrtWeightScale κ A)ᵀ * sqrtWeightScale κ A = 1 →
        weightedProjector κ A * sqrtWeightScale κ A = sqrtWeightScale κ A := by
      intro A hA
      calc weightedProjector κ A * sqrtWeightScale κ A
          = sqrtWeightScale κ A * ((sqrtWeightScale κ A)ᵀ * sqrtWeightScale κ A) := by
            simp only [weightedProjector, Matrix.mul_assoc]
        _ = sqrtWeightScale κ A := by rw [hA, Matrix.mul_one]
    have h12 : sqrtWeightScale κ T₁ = sqrtWeightScale κ T₂ *
        ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) := by
      calc sqrtWeightScale κ T₁
          = weightedProjector κ T₁ * sqrtWeightScale κ T₁ := (hproj_id hΞ₁).symm
        _ = weightedProjector κ T₂ * sqrtWeightScale κ T₁ := by rw [hp0]
        _ = sqrtWeightScale κ T₂ * ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) := by
            simp only [weightedProjector, Matrix.mul_assoc]
    have h21 : sqrtWeightScale κ T₂ = sqrtWeightScale κ T₁ *
        ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) := by
      calc sqrtWeightScale κ T₂
          = weightedProjector κ T₂ * sqrtWeightScale κ T₂ := (hproj_id hΞ₂).symm
        _ = weightedProjector κ T₁ * sqrtWeightScale κ T₂ := by rw [← hp0]
        _ = sqrtWeightScale κ T₁ * ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) := by
            simp only [weightedProjector, Matrix.mul_assoc]
    have hT1_eq : T₁ = T₂ * ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) := by
      calc T₁ = (Dinv * Dsqrt) * T₁ := by rw [hDinv_Dsqrt, Matrix.one_mul]
        _ = Dinv * sqrtWeightScale κ T₁ := by simp only [sqrtWeightScale, Dsqrt, Matrix.mul_assoc]
        _ = Dinv * (sqrtWeightScale κ T₂ * ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁)) := by
            rw [← h12]
        _ = ((Dinv * Dsqrt) * T₂) * ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) := by
            simp only [sqrtWeightScale, Dsqrt, Matrix.mul_assoc]
        _ = T₂ * ((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) := by
            rw [hDinv_Dsqrt, Matrix.one_mul]
    have hT2_eq : T₂ = T₁ * ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) := by
      calc T₂ = (Dinv * Dsqrt) * T₂ := by rw [hDinv_Dsqrt, Matrix.one_mul]
        _ = Dinv * sqrtWeightScale κ T₂ := by simp only [sqrtWeightScale, Dsqrt, Matrix.mul_assoc]
        _ = Dinv * (sqrtWeightScale κ T₁ * ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂)) := by
            rw [← h21]
        _ = ((Dinv * Dsqrt) * T₁) * ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) := by
            simp only [sqrtWeightScale, Dsqrt, Matrix.mul_assoc]
        _ = T₁ * ((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) := by
            rw [hDinv_Dsqrt, Matrix.one_mul]
    ext v
    simp only [LinearMap.mem_range, mulVecLin_apply]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨((sqrtWeightScale κ T₂)ᵀ * sqrtWeightScale κ T₁) *ᵥ c, ?_⟩,
      fun ⟨c, hc⟩ ↦ ⟨((sqrtWeightScale κ T₁)ᵀ * sqrtWeightScale κ T₂) *ᵥ c, ?_⟩⟩
    · rw [mulVec_mulVec, ← hT1_eq, hc]
    · rw [mulVec_mulVec, ← hT2_eq, hc]
  · intro hr
    rw [subspaceDistOfBasis_congr hT₁ hT₂ hT₂ hT₂ hr rfl]
    simp only [subspaceDistOfBasis]
    have hcard : ‖T₂ᵀ * diagonal κ * T₂‖ ^ 2 = (Fintype.card J : ℝ) := by
      rw [hT₂, frobenius_norm_sq_eq_trace, transpose_one, Matrix.mul_one, trace_one]
    rw [hcard, sub_self, Real.sqrt_zero]

end SubspaceDist

/-! ### 3. Block-Diagonal Subdomain Assembly -/

section BlockDiagonal

/-- Block-diagonal assembly of `n` local matrices `B j : Matrix (I_loc j) (J_loc j) ℝ` into a
global matrix `Matrix (Σ j : Fin n, I_loc j) (Σ j : Fin n, J_loc j) ℝ`. -/
def blockDiagMatrix {n : ℕ} {I_loc J_loc : Fin n → Type*}
    (B : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ) :
    Matrix (Σ j : Fin n, I_loc j) (Σ j : Fin n, J_loc j) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0

/-- Entry evaluation of `blockDiagMatrix`. -/
@[simp]
theorem blockDiagMatrix_apply {n : ℕ} {I_loc J_loc : Fin n → Type*}
    (B : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ)
    (p : Σ j : Fin n, I_loc j) (q : Σ j : Fin n, J_loc j) :
    blockDiagMatrix B p q = if h : p.1 = q.1 then B p.1 p.2 (h ▸ q.2) else 0 := rfl

/-- Block-wise action of `blockDiagMatrix B *ᵥ x`. -/
@[simp]
theorem blockDiagMatrix_mulVec {n : ℕ} {I_loc J_loc : Fin n → Type*}
    [∀ j, Fintype (J_loc j)]
    (B : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ)
    (x : (Σ j : Fin n, J_loc j) → ℝ) (j : Fin n) (i : I_loc j) :
    (blockDiagMatrix B *ᵥ x) ⟨j, i⟩ = (B j *ᵥ fun k ↦ x ⟨j, k⟩) i := by
  simp only [blockDiagMatrix_apply, mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'; refine Finset.sum_eq_zero fun k _ ↦ by simp [hj'.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Global diagonal weight vector assembled from `n` local subdomain weight vectors. -/
def blockWeights {n : ℕ} {I_loc : Fin n → Type*} (κ : ∀ j : Fin n, I_loc j → ℝ) :
    (Σ j : Fin n, I_loc j) → ℝ :=
  fun p ↦ κ p.1 p.2

/-- Entry evaluation of `blockWeights`. -/
@[simp]
theorem blockWeights_apply {n : ℕ} {I_loc : Fin n → Type*} (κ : ∀ j : Fin n, I_loc j → ℝ)
    (p : Σ j : Fin n, I_loc j) :
    blockWeights κ p = κ p.1 p.2 := rfl

/-- Block-diagonal assembly preserves $\tilde{\kappa}$-orthonormal columns across subdomains. -/
theorem hasWeightedOrthonormalCols_blockDiagMatrix {n : ℕ} {I_loc J_loc : Fin n → Type*}
    [∀ j, Fintype (I_loc j)] [∀ j, DecidableEq (I_loc j)]
    [∀ j, Finite (J_loc j)] [∀ j, DecidableEq (J_loc j)]
    {κ : ∀ j : Fin n, I_loc j → ℝ} {T : ∀ j : Fin n, Matrix (I_loc j) (J_loc j) ℝ}
    (hT : ∀ j, HasWeightedOrthonormalCols (κ j) (T j)) :
    let : ∀ j, Fintype (J_loc j) := fun j ↦ Fintype.ofFinite (J_loc j)
    HasWeightedOrthonormalCols (blockWeights κ) (blockDiagMatrix T) := by
  let : ∀ j, Fintype (J_loc j) := fun j ↦ Fintype.ofFinite (J_loc j)
  rw [hasWeightedOrthonormalCols_iff]
  ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
  simp only [Matrix.mul_apply, transpose_apply, blockDiagMatrix, blockWeights, of_apply,
    diagonal_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    have hlocal := congrFun (congrFun (hT j₁) k₁) k₂
    simp only [Matrix.mul_apply, transpose_apply, diagonal_apply] at hlocal
    rw [Fintype.sum_sigma, Finset.sum_eq_single j₁]
    · simp only [↓reduceDIte]
      by_cases hk : k₁ = k₂
      · subst hk
        rw [Matrix.one_apply_eq] at hlocal ⊢
        simpa [mul_assoc] using hlocal
      · have hne : (⟨j₁, k₁⟩ : Σ j, J_loc j) ≠ ⟨j₁, k₂⟩ := fun h ↦
          hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [Matrix.one_apply_ne hk] at hlocal
        rw [Matrix.one_apply_ne hne]
        simpa [mul_assoc] using hlocal
    · intro j _ hjne
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hjne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hne : (⟨j₁, k₁⟩ : Σ j, J_loc j) ≠ ⟨j₂, k₂⟩ := fun h ↦ hj (congrArg Sigma.fst h)
    rw [one_apply_ne hne]
    refine Finset.sum_eq_zero fun ⟨j, i⟩ _ ↦ ?_
    by_cases hj1 : j = j₁
    · subst hj1; simp [hj]
    · simp [hj1]

end BlockDiagonal

end Papers.arxiv_2410_06832
