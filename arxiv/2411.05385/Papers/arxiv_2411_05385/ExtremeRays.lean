module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert J. Groenewald, Sanne ter Horst,
   Hugo J. Woerdeman, "Indefinite determinantal representations versus nonsingularities on the
   noncommutative d-torus", arXiv:2411.05385, https://arxiv.org/abs/2411.05385v1, DOI:
   https://doi.org/10.1016/j.laa.2025.04.024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2411_05385.HermitianSubspace

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Extreme Rays of $\mathcal{W}_K^\perp \cap \mathrm{PSD}$, Kronecker Kernel Criterion, and Rank

Pointed-cone structure and extreme-ray theory for the intersection
$\mathcal{W}_K^\perp \cap \mathrm{PSD} \subseteq \mathcal{H}_N$ associated with a matrix
$K \in \mathbb{C}^{N \times N}$ and an ordered block partition $N = \sum_{j=1}^d n_j$:
1. The salient pointed cone `hermOrthPsdCone` and its additive decomposition criterion for extreme
   rays (`isFaceOf_hull_singleton_hermOrthPsdCone_iff`).
2. Column-stacking vectorization (`vecCol`, `vecColLinearEquiv`) and the Kronecker identities
   $(B^T \otimes A)\,\mathrm{vec}(M) = \mathrm{vec}(A M B)$ and
   $(\overline{B} \otimes A)\,\mathrm{vec}(H) = \mathrm{vec}(A H B^*)$.
3. Exact characterization of extreme rays $0 \neq L = X X^*$ with $m = \mathrm{rank}(L)$ by
   $\dim_{\mathbb{C}} \bigcap_{j=1}^d \ker(\overline{X}_j \otimes X_j - \overline{Y}_j \otimes Y_j)
   = 1$, where $Y = K^* X$ (`isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one`).
4. Obstruction to extreme-ray generation from a common nontrivial invariant subspace of row-block
   unitary factors $V_1, \dots, V_d$
   (`not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace`).
5. Existence of nonzero extreme rays whenever $\mathcal{W}_K^\perp \cap \mathrm{PSD} \neq \{0\}$
   (`exists_isFaceOf_hermOrthPsdCone`), singularity and rank bound $\mathrm{rank}(L) \le N - 1$ for
   $N \ge 2$ (`not_posDef_of_isFaceOf_hermOrthPsdCone`, `rank_le_pred_of_isFaceOf_hermOrthPsdCone`),
   and existence of nonzero cone elements of rank at most $\max(1, N - 1)$
   (`exists_mem_hermOrthPsdCone_rank_le_max`).

## Main declarations

- `hermOrthPsdCone`, `mem_hermOrthPsdCone_iff`, `eq_zero_of_mem_hermOrthPsdCone_of_neg_mem`,
  `isFaceOf_hull_singleton_hermOrthPsdCone_iff`.
- `vecCol`, `vecColLinearEquiv`, `mulVec_kronecker_vecCol`, `mulVec_conj_kronecker_vecCol`.
- `isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one`.
- `not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace`,
  `not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace_mulVecLin`.
- `exists_isFaceOf_hermOrthPsdCone`, `not_posDef_of_isFaceOf_hermOrthPsdCone`,
  `rank_le_pred_of_isFaceOf_hermOrthPsdCone`, `exists_mem_hermOrthPsdCone_rank_le_max`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Section 2, lines 248–280 and 307–310:
- Lines 248–256 ($\mathcal{W}_K^\perp \cap \mathrm{PSD}$ and extreme-ray sum decomposition):
  `hermOrthPsdCone`, `eq_zero_of_mem_hermOrthPsdCone_of_neg_mem`,
  `isFaceOf_hull_singleton_hermOrthPsdCone_iff`.
- Lines 258–261 (column vectorization and Kronecker identity): `vecCol`, `vecColLinearEquiv`,
  `mulVec_kronecker_vecCol`, `mulVec_conj_kronecker_vecCol`.
- Lines 250–265 (Kronecker common-kernel dimension criterion for extreme rays):
  `isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one`.
- Lines 269–279 (common nontrivial invariant subspace obstruction):
  `not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace`,
  `not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace_mulVecLin`.
- Lines 307–309 (extreme-ray existence and singular rank bound $m \le \max\{1, n - 1\}$):
  `exists_isFaceOf_hermOrthPsdCone`, `not_posDef_of_isFaceOf_hermOrthPsdCone`,
  `rank_le_pred_of_isFaceOf_hermOrthPsdCone`, `exists_mem_hermOrthPsdCone_rank_le_max`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. The Pointed Cone $\mathcal{W}_K^\perp \cap \mathrm{PSD}$ and Extreme Rays -/

section Cone

variable {d N : ℕ} {n : Fin d → ℕ}

/-- The pointed convex cone $\mathcal{W}_K^\perp \cap \mathrm{PSD}$ inside the real Frobenius space
`Matrix.HermFrobenius (Fin N)` of $N \times N$ Hermitian matrices. -/
noncomputable def hermOrthPsdCone (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) : PointedCone ℝ (Matrix.HermFrobenius (Fin N)) :=
  PointedCone.ofSubmodule (hermSubspaceWK hn K)ᗮ ⊓ (ProperCone.hermPsdCone (Fin N)).toPointedCone

theorem hermOrthPsdCone_def (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) :
    hermOrthPsdCone hn K =
      PointedCone.ofSubmodule (hermSubspaceWK hn K)ᗮ ⊓
        (ProperCone.hermPsdCone (Fin N)).toPointedCone := rfl

@[simp, grind =]
theorem mem_hermOrthPsdCone_iff (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    {L : Matrix.HermFrobenius (Fin N)} :
    L ∈ hermOrthPsdCone hn K ↔ L ∈ (hermSubspaceWK hn K)ᗮ ∧ L.toMatrix.PosSemidef := .rfl

/-- Salience of `hermOrthPsdCone hn K`: if both `L` and `-L` belong to
$\mathcal{W}_K^\perp \cap \mathrm{PSD}$, then `L = 0`. -/
theorem eq_zero_of_mem_hermOrthPsdCone_of_neg_mem (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {L : Matrix.HermFrobenius (Fin N)}
    (hL : L ∈ hermOrthPsdCone hn K) (hneg : -L ∈ hermOrthPsdCone hn K) : L = 0 :=
  ProperCone.isSalient_hermPsdCone (Fin N)
    (ProperCone.mem_hermPsdCone_iff.mpr hL.2) (ProperCone.mem_hermPsdCone_iff.mpr hneg.2)

/-- Additive sum-decomposition characterization of the ray generated by an element
`L ∈ hermOrthPsdCone hn K` being a face (extreme ray) of $\mathcal{W}_K^\perp \cap
\mathrm{PSD}$: whenever `L = L₁ + L₂` with `L₁, L₂ ∈ hermOrthPsdCone hn K`, both summands lie in
the real span of `L`. -/
theorem isFaceOf_hull_singleton_hermOrthPsdCone_iff (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) {L : Matrix.HermFrobenius (Fin N)}
    (hL : L ∈ hermOrthPsdCone hn K) :
    (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K) ↔
      ∀ L₁ ∈ hermOrthPsdCone hn K, ∀ L₂ ∈ hermOrthPsdCone hn K,
        L = L₁ + L₂ → L₁ ∈ Submodule.span ℝ {L} ∧ L₂ ∈ Submodule.span ℝ {L} := by
  refine ⟨fun hFace L₁ hL₁ L₂ hL₂ hsum ↦ ?_, fun hdecomp ↦ ?_⟩
  · have hmem : L₁ + L₂ ∈ PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N))) := by
      rw [← hsum]; exact PointedCone.subset_hull (Set.mem_singleton L)
    exact ⟨PointedCone.hull_le_span ℝ {L} (hFace.mem_of_add_mem_left hL₁ hL₂ hmem),
      PointedCone.hull_le_span ℝ {L} (hFace.mem_of_add_mem_right hL₁ hL₂ hmem)⟩
  · refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hL)) fun {x y} hx hy hxy ↦ ?_
    obtain ⟨r, hr, hrL⟩ := PointedCone.mem_hull_singleton.mp hxy
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rw [zero_smul] at hrL
      have hnx : -x ∈ hermOrthPsdCone hn K := by
        rwa [show -x = y by rw [← add_eq_zero_iff_neg_eq]; exact hrL.symm]
      rw [eq_zero_of_mem_hermOrthPsdCone_of_neg_mem hn K hx hnx]
      exact Submodule.zero_mem _
    · have hinv : 0 ≤ r⁻¹ := inv_nonneg.mpr hr_pos.le
      have hx' : r⁻¹ • x ∈ hermOrthPsdCone hn K := (hermOrthPsdCone hn K).smul_mem hinv hx
      have hy' : r⁻¹ • y ∈ hermOrthPsdCone hn K := (hermOrthPsdCone hn K).smul_mem hinv hy
      have hsum : L = r⁻¹ • x + r⁻¹ • y := by rw [← smul_add, ← hrL, inv_smul_smul₀ hr_pos.ne']
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hdecomp _ hx' _ hy' hsum).1
      rcases le_or_gt 0 c with hc_nonneg | hc_neg
      · refine PointedCone.mem_hull_singleton.mpr ⟨r * c, mul_nonneg hr_pos.le hc_nonneg, ?_⟩
        rw [mul_smul, hc, smul_inv_smul₀ hr_pos.ne']
      · have hneg : -(r⁻¹ • x) ∈ hermOrthPsdCone hn K := by
          rw [← hc, ← neg_smul]
          exact (hermOrthPsdCone hn K).smul_mem (neg_nonneg.mpr hc_neg.le) hL
        have hx0 := eq_zero_of_mem_hermOrthPsdCone_of_neg_mem hn K hx' hneg
        rw [show x = 0 by rw [← smul_inv_smul₀ hr_pos.ne' x, hx0, smul_zero]]
        exact Submodule.zero_mem _

end Cone

/-! ### 2. Column-Stacking Vectorization and Kronecker Identities -/

section VecCol

/-- Column-stacking vectorization of `M : Matrix α β R`, indexed by `(col, row) : β × α`. -/
def vecCol {α β R : Type*} (M : Matrix α β R) : β × α → R := fun p ↦ M p.2 p.1

theorem vecCol_def {α β R : Type*} (M : Matrix α β R) : vecCol M = fun p ↦ M p.2 p.1 := rfl

@[simp, grind =]
theorem vecCol_apply {α β R : Type*} (M : Matrix α β R) (p : β × α) :
    vecCol M p = M p.2 p.1 := rfl

/-- `vecCol` is injective. -/
theorem vecCol_injective {α β R : Type*} : Function.Injective (@vecCol α β R) :=
  fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun h (j, i)

@[simp, grind =]
theorem vecCol_inj {α β R : Type*} {M₁ M₂ : Matrix α β R} :
    vecCol M₁ = vecCol M₂ ↔ M₁ = M₂ := vecCol_injective.eq_iff

@[simp, grind =]
theorem vecCol_zero {α β R : Type*} [Zero R] : vecCol (0 : Matrix α β R) = 0 := rfl

@[simp, grind =]
theorem vecCol_eq_zero_iff {α β R : Type*} [Zero R] {M : Matrix α β R} :
    vecCol M = 0 ↔ M = 0 := by rw [← vecCol_zero, vecCol_inj]

@[simp, grind =]
theorem vecCol_add {α β R : Type*} [Add R] (M₁ M₂ : Matrix α β R) :
    vecCol (M₁ + M₂) = vecCol M₁ + vecCol M₂ := rfl

@[simp, grind =]
theorem vecCol_sub {α β R : Type*} [Sub R] (M₁ M₂ : Matrix α β R) :
    vecCol (M₁ - M₂) = vecCol M₁ - vecCol M₂ := rfl

@[simp, grind =]
theorem vecCol_neg {α β R : Type*} [Neg R] (M : Matrix α β R) :
    vecCol (-M) = -vecCol M := rfl

@[simp, grind =]
theorem vecCol_smul {α β S R : Type*} [SMul S R] (c : S) (M : Matrix α β R) :
    vecCol (c • M) = c • vecCol M := rfl

/-- Column-stacking vectorization bundled as an `R`-linear equivalence
`Matrix α β R ≃ₗ[R] (β × α → R)`. -/
def vecColLinearEquiv (α β R : Type*) [Semiring R] : Matrix α β R ≃ₗ[R] (β × α → R) where
  toFun := vecCol
  invFun v i j := v (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vecColLinearEquiv_def (α β R : Type*) [Semiring R] (M : Matrix α β R) :
    vecColLinearEquiv α β R M = vecCol M := rfl

@[simp, grind =]
theorem vecColLinearEquiv_apply {α β R : Type*} [Semiring R] (M : Matrix α β R) :
    vecColLinearEquiv α β R M = vecCol M := rfl

@[simp, grind =]
theorem vecColLinearEquiv_symm_apply {α β R : Type*} [Semiring R] (v : β × α → R)
    (i : α) (j : β) : (vecColLinearEquiv α β R).symm v i j = v (j, i) := rfl

/-- Column-vectorization Kronecker product identity $(B^T \otimes A)\,\mathrm{vec}(M) =
\mathrm{vec}(A M B)$. -/
@[simp]
theorem mulVec_kronecker_vecCol {α α' β β' R : Type*} [CommSemiring R] [Fintype α] [Fintype β]
    (A : Matrix α' α R) (M : Matrix α β R) (B : Matrix β β' R) :
    (Bᵀ ⊗ₖ A) *ᵥ vecCol M = vecCol (A * M * B) := by
  ext ⟨j', i'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, transpose_apply,
    vecCol_apply, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Conjugate Kronecker product identity $(\overline{B} \otimes A)\,\mathrm{vec}(H) =
\mathrm{vec}(A H B^*)$. -/
@[simp]
theorem mulVec_conj_kronecker_vecCol {α α' β β' R : Type*} [CommSemiring R] [StarRing R]
    [Fintype α] [Fintype β] (A : Matrix α' α R) (H : Matrix α β R) (B : Matrix β' β R) :
    (B.map star ⊗ₖ A) *ᵥ vecCol H = vecCol (A * H * Bᴴ) := by
  rw [show B.map star = (Bᴴ)ᵀ from rfl, mulVec_kronecker_vecCol]

end VecCol

/-! ### 3. Kronecker Common-Kernel Characterization of Extreme Rays -/

section KroneckerCriterion

private lemma eq_zero_of_forall_mulVec_eq_zero {α β R : Type*} [Semiring R] [Fintype β]
    {M : Matrix α β R} (h : ∀ w : β → R, M *ᵥ w = 0) : M = 0 := by
  classical
  ext i j
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i

private lemma mul_left_inv_conj_eq {N m : ℕ} {A : Matrix (Fin m) (Fin N) ℂ}
    {X : Matrix (Fin N) (Fin m) ℂ} (hAX : A * X = 1) (H : Matrix (Fin m) (Fin m) ℂ) :
    A * (X * H * Xᴴ) * Aᴴ = H := by
  calc A * (X * H * Xᴴ) * Aᴴ = (A * X) * H * (A * X)ᴴ := by
        simp only [Matrix.mul_assoc, Matrix.conjTranspose_mul]
    _ = H := by rw [hAX, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]

private lemma exists_left_inv_of_gram_rank {N m : ℕ} {L : Matrix (Fin N) (Fin N) ℂ}
    {X : Matrix (Fin N) (Fin m) ℂ} (hXX : L = X * Xᴴ) (hm : m = L.rank) :
    ∃ A : Matrix (Fin m) (Fin N) ℂ, A * X = 1 ∧ (X * A).IsHermitian := by
  have hLrk : L.rank = Fintype.card (Fin m) := by rw [Fintype.card_fin, hm]
  have hXinj : Function.Injective X.mulVec :=
    (rank_eq_card_iff_mulVec_injective X).mp (rank_left_factor_eq hLrk hXX)
  have hGpd : (Xᴴ * X).PosDef := PosDef.conjTranspose_mul_self X hXinj
  have hGdet : IsUnit (Xᴴ * X).det := (isUnit_iff_isUnit_det _).mp hGpd.isUnit
  refine ⟨(Xᴴ * X)⁻¹ * Xᴴ, by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGdet], ?_⟩
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_nonsing_inv,
    hGpd.isHermitian.eq, Matrix.mul_assoc]

private lemma gram_factor_of_posSemidef_le {N m : ℕ} {X : Matrix (Fin N) (Fin m) ℂ}
    {A : Matrix (Fin m) (Fin N) ℂ} (hAX : A * X = 1) (hXA : (X * A).IsHermitian)
    {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef) (hLM : (X * Xᴴ - M).PosSemidef) :
    M = X * (A * M * Aᴴ) * Xᴴ ∧ (A * M * Aᴴ).PosSemidef := by
  have hker (v : Fin N → ℂ) (hv : Xᴴ *ᵥ v = 0) : M *ᵥ v = 0 := by
    have h1 : 0 ≤ star v ⬝ᵥ ((X * Xᴴ - M) *ᵥ v) := hLM.dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      dotProduct_zero, zero_sub, Right.nonneg_neg_iff] at h1
    exact hM.dotProduct_mulVec_zero_iff.mp (le_antisymm h1 (hM.dotProduct_mulVec_nonneg v))
  have hMXA : M * (1 - X * A) = 0 := by
    refine eq_zero_of_forall_mulVec_eq_zero fun w ↦ ?_
    rw [← Matrix.mulVec_mulVec]
    apply hker
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      show Xᴴ * (X * A) = Xᴴ * (X * A)ᴴ by rw [hXA.eq], Matrix.conjTranspose_mul,
      ← Matrix.mul_assoc Xᴴ Aᴴ Xᴴ, ← Matrix.conjTranspose_mul, hAX,
      Matrix.conjTranspose_one, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have hMright : M = M * Aᴴ * Xᴴ := by
    have h0 : M = M * (X * A) := sub_eq_zero.mp (by rwa [Matrix.mul_sub, Matrix.mul_one] at hMXA)
    calc M = M * (X * A) := h0
      _ = M * (X * A)ᴴ := by rw [hXA.eq]
      _ = M * Aᴴ * Xᴴ := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hMleft : M = X * A * M := by
    calc M = Mᴴ := hM.isHermitian.eq.symm
      _ = (M * Aᴴ * Xᴴ)ᴴ := congrArg Matrix.conjTranspose hMright
      _ = X * A * M := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            hM.isHermitian.eq, Matrix.mul_assoc]
  refine ⟨?_, hM.mul_mul_conjTranspose_same A⟩
  calc M = X * A * M := hMleft
    _ = X * A * (M * Aᴴ * Xᴴ) := congrArg (fun Z ↦ X * A * Z) hMright
    _ = X * (A * M * Aᴴ) * Xᴴ := by simp only [Matrix.mul_assoc]

private lemma mem_orthogonal_gram_iff_forall_rowBlock {d N m : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) (X : Matrix (Fin N) (Fin m) ℂ)
    {H : Matrix (Fin m) (Fin m) ℂ} (hH : H.IsHermitian) :
    HermFrobenius.ofIsHermitian (X * H * Xᴴ)
        (by rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]) ∈
      (hermSubspaceWK hn K)ᗮ ↔
      ∀ j : Fin d,
        rowBlock hn X j * H * (rowBlock hn X j)ᴴ -
          rowBlock hn (Kᴴ * X) j * H * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
  rw [mem_orthogonal_hermSubspaceWK_iff, HermFrobenius.toMatrix_ofIsHermitian]
  refine forall_congr' fun j ↦ ?_
  have hK : Kᴴ * (X * H * Xᴴ) * K = (Kᴴ * X * H) * (Kᴴ * X)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hK, show X * H * Xᴴ = (X * H) * Xᴴ from rfl, diagBlock_sub, diagBlock_mul_conjTranspose,
    diagBlock_mul_conjTranspose, rowBlock_mul, rowBlock_mul]

private lemma posSemidef_shift_one_add {m : ℕ} {S : Matrix (Fin m) (Fin m) ℂ}
    (hS : S.IsHermitian) :
    (((∑ i : Fin m, ∑ j : Fin m, ‖S i j‖) + 1 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℂ) +
      S).PosSemidef := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ‖S i j‖
  let c : ℝ := B + 1
  have hHerm : (c • (1 : Matrix (Fin m) (Fin m) ℂ) + S).IsHermitian := by
    have hc1 : (c • (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [Complex.real_smul]
      · simp [hij, hij.symm]
    exact hc1.add hS
  refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  rw [← Complex.re_nonneg_iff_nonneg (hHerm.star_dotProduct_mulVec_comm v v)]
  let Mv : ℝ := ∑ k : Fin m, ‖v k‖ ^ 2
  have hMv_nonneg : 0 ≤ Mv := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hpair (i j : Fin m) : ‖v i‖ * ‖v j‖ ≤ Mv := by
    have hi : ‖v i‖ ^ 2 ≤ Mv :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ i)
    have hj : ‖v j‖ ^ 2 ≤ Mv :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖v k‖) (Finset.mem_univ j)
    nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
  have hSbound : |(star v ⬝ᵥ (S *ᵥ v)).re| ≤ B * Mv := by
    calc |(star v ⬝ᵥ (S *ᵥ v)).re|
        ≤ ‖star v ⬝ᵥ (S *ᵥ v)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ i : Fin m, ∑ j : Fin m, star (v i) * (S i j * v j)‖ := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, star (v i) * (S i j * v j)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖star (v i) * (S i j * v j)‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖S i j‖ * Mv := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, show ‖v i‖ * (‖S i j‖ * ‖v j‖) =
            ‖S i j‖ * (‖v i‖ * ‖v j‖) by ring]
          exact mul_le_mul_of_nonneg_left (hpair i j) (norm_nonneg _)
      _ = B * Mv := by simp_rw [← Finset.sum_mul]; rfl
  have hc1_eq : (star v ⬝ᵥ ((c • (1 : Matrix (Fin m) (Fin m) ℂ)) *ᵥ v)).re = c * Mv := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, Complex.smul_re]
    congr 1
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Mv]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hc1_eq]
  have hlow := (abs_le.mp hSbound).1
  dsimp only [c]
  nlinarith

private lemma mem_span_one_of_finrank_iInf_ker_eq_one {d N m : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin m) ℂ) (hm_pos : 0 < m)
    (h1 : ∀ j : Fin d,
      rowBlock hn X j * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = 0)
    (hfin : Module.finrank ℂ
      ↥(⨅ j : Fin d,
        LinearMap.ker
          (((rowBlock hn X j).map star ⊗ₖ rowBlock hn X j -
              (rowBlock hn (Kᴴ * X) j).map star ⊗ₖ rowBlock hn (Kᴴ * X) j).mulVecLin)) = 1)
    {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ j : Fin d,
      rowBlock hn X j * M * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * M * (rowBlock hn (Kᴴ * X) j)ᴴ = 0) :
    M ∈ Submodule.span ℂ {(1 : Matrix (Fin m) (Fin m) ℂ)} := by
  let W : Submodule ℂ (Fin m × Fin m → ℂ) :=
    ⨅ j : Fin d,
      LinearMap.ker
        (((rowBlock hn X j).map star ⊗ₖ rowBlock hn X j -
            (rowBlock hn (Kᴴ * X) j).map star ⊗ₖ rowBlock hn (Kᴴ * X) j).mulVecLin)
  have hv₁_ne : vecCol (1 : Matrix (Fin m) (Fin m) ℂ) ≠ 0 := fun h0 ↦ by
    have h10 : (1 : Matrix (Fin m) (Fin m) ℂ) ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ = 0 := by
      rw [vecCol_eq_zero_iff.mp h0]; rfl
    simp at h10
  have hv₁_W : vecCol (1 : Matrix (Fin m) (Fin m) ℂ) ∈ W := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, mulVec_conj_kronecker_vecCol, ← vecCol_sub, vecCol_eq_zero_iff,
      Matrix.mul_one]
    exact h1
  have hMW : vecCol M ∈ W := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, mulVec_conj_kronecker_vecCol, ← vecCol_sub, vecCol_eq_zero_iff]
    exact hM
  have hW_eq : Submodule.span ℂ {vecCol (1 : Matrix (Fin m) (Fin m) ℂ)} = W :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_W))
      ((finrank_span_singleton hv₁_ne).trans hfin.symm)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (hW_eq.symm ▸ hMW)
  exact Submodule.mem_span_singleton.mpr ⟨z, vecCol_injective (by simpa [vecCol_smul] using hz)⟩

private lemma eq_real_smul_one_of_isHermitian_ker {d N m : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ)
    {L : Matrix.HermFrobenius (Fin N)} {X : Matrix (Fin N) (Fin m) ℂ}
    {A : Matrix (Fin m) (Fin N) ℂ} (hAX : A * X = 1) (hXX : L.toMatrix = X * Xᴴ)
    (hFace : ∀ L₁ ∈ hermOrthPsdCone hn K, ∀ L₂ ∈ hermOrthPsdCone hn K,
      L = L₁ + L₂ → L₁ ∈ Submodule.span ℝ {L} ∧ L₂ ∈ Submodule.span ℝ {L})
    (h1blk : ∀ j : Fin d,
      rowBlock hn X j * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = 0)
    {S : Matrix (Fin m) (Fin m) ℂ} (hS : S.IsHermitian)
    (hSblk : ∀ j : Fin d,
      rowBlock hn X j * S * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * S * (rowBlock hn (Kᴴ * X) j)ᴴ = 0) :
    ∃ r : ℝ, S = r • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  let c : ℝ := (∑ i : Fin m, ∑ j : Fin m, ‖S i j‖) + 1
  have hc_pos : 0 < c := by
    have hB : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖S i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have h2c_pos : 0 < 2 * c := by positivity
  have hP_plus : (c • (1 : Matrix (Fin m) (Fin m) ℂ) + S).PosSemidef := posSemidef_shift_one_add hS
  have hP_minus : (c • (1 : Matrix (Fin m) (Fin m) ℂ) - S).PosSemidef := by
    have hBneg : (∑ i : Fin m, ∑ j : Fin m, ‖(-S) i j‖) + 1 = c := by simp [c]
    simpa only [hBneg, sub_eq_add_neg] using posSemidef_shift_one_add hS.neg
  let H₁ : Matrix (Fin m) (Fin m) ℂ := (2 * c)⁻¹ • (c • 1 + S)
  let H₂ : Matrix (Fin m) (Fin m) ℂ := (2 * c)⁻¹ • (c • 1 - S)
  have hH₁_psd : H₁.PosSemidef := hP_plus.smul (inv_nonneg.mpr h2c_pos.le)
  have hH₂_psd : H₂.PosSemidef := hP_minus.smul (inv_nonneg.mpr h2c_pos.le)
  have hXH₁_psd : (X * H₁ * Xᴴ).PosSemidef := hH₁_psd.mul_mul_conjTranspose_same X
  have hXH₂_psd : (X * H₂ * Xᴴ).PosSemidef := hH₂_psd.mul_mul_conjTranspose_same X
  let L₁ : HermFrobenius (Fin N) := HermFrobenius.ofIsHermitian _ hXH₁_psd.isHermitian
  let L₂ : HermFrobenius (Fin N) := HermFrobenius.ofIsHermitian _ hXH₂_psd.isHermitian
  have hL₁_mem : L₁ ∈ hermOrthPsdCone hn K := by
    refine ⟨(mem_orthogonal_gram_iff_forall_rowBlock hn K X hH₁_psd.isHermitian).mpr fun j ↦ ?_,
      hXH₁_psd⟩
    dsimp only [H₁]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [sub_eq_zero.mp (h1blk j), sub_eq_zero.mp (hSblk j), sub_self]
  have hHsum : H₁ + H₂ = 1 := by
    dsimp only [H₁, H₂]
    rw [← smul_add, show (c • (1 : Matrix (Fin m) (Fin m) ℂ) + S) + (c • 1 - S) =
      (2 * c) • 1 by ext i j; simp [Complex.real_smul]; ring, inv_smul_smul₀ h2c_pos.ne']
  have hLsum : L = L₁ + L₂ := by
    apply HermFrobenius.toMatrix_injective
    rw [map_add, HermFrobenius.toMatrix_ofIsHermitian, HermFrobenius.toMatrix_ofIsHermitian,
      ← Matrix.add_mul, ← Matrix.mul_add, hHsum, Matrix.mul_one, hXX]
  have hL₂_mem : L₂ ∈ hermOrthPsdCone hn K := by
    have h1_herm : (X * (1 : Matrix (Fin m) (Fin m) ℂ) * Xᴴ).IsHermitian := by
      rw [Matrix.mul_one]; exact isHermitian_mul_conjTranspose_self X
    have hL₁_orth_L : L ∈ (hermSubspaceWK hn K)ᗮ := by
      have heq : HermFrobenius.ofIsHermitian (X * (1 : Matrix (Fin m) (Fin m) ℂ) * Xᴴ) h1_herm =
          L := HermFrobenius.toMatrix_injective (by
        rw [HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one, hXX])
      rw [← heq]
      exact (mem_orthogonal_gram_iff_forall_rowBlock hn K X isHermitian_one).mpr
        (by simpa only [Matrix.mul_one] using h1blk)
    refine ⟨?_, hXH₂_psd⟩
    rw [eq_sub_of_add_eq' hLsum.symm]
    exact (hermSubspaceWK hn K)ᗮ.sub_mem hL₁_orth_L hL₁_mem.1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hFace L₁ hL₁_mem L₂ hL₂_mem hLsum).1
  have hXH_eq : X * H₁ * Xᴴ = X * (t • (1 : Matrix (Fin m) (Fin m) ℂ)) * Xᴴ := by
    have ht' := congrArg HermFrobenius.toMatrix ht.symm
    rw [HermFrobenius.toMatrix_ofIsHermitian, map_smul, hXX] at ht'
    rw [ht', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hH₁_eq : H₁ = t • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    simpa only [mul_left_inv_conj_eq hAX] using congrArg (fun M ↦ A * M * Aᴴ) hXH_eq
  refine ⟨2 * c * t - c, ?_⟩
  have hcs : c • (1 : Matrix (Fin m) (Fin m) ℂ) + S =
      (2 * c * t) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    calc c • (1 : Matrix (Fin m) (Fin m) ℂ) + S
        = (2 * c : ℝ) • H₁ := (smul_inv_smul₀ h2c_pos.ne' _).symm
      _ = (2 * c : ℝ) • (t • (1 : Matrix (Fin m) (Fin m) ℂ)) := by rw [hH₁_eq]
      _ = (2 * c * t) • (1 : Matrix (Fin m) (Fin m) ℂ) := by rw [smul_smul]
  ext i j
  have hij := congrFun (congrFun hcs i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hij ⊢
  linear_combination hij

/-- Necessary and sufficient condition for a nonzero Gram-factored cone element
$L = X X^* \in \mathcal{W}_K^\perp \cap \mathrm{PSD}$ with $m = \mathrm{rank}(L)$ to generate an
extreme ray of `hermOrthPsdCone hn K`: the common kernel of the Kronecker operators
$\overline{X}_j \otimes X_j - \overline{Y}_j \otimes Y_j$ ($Y = K^* X$, $j \in \mathrm{Fin}\,d$)
has complex dimension $1$. -/
theorem isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one {d N : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    {L : Matrix.HermFrobenius (Fin N)} (hL : L ∈ hermOrthPsdCone hn K) (hLne : L ≠ 0)
    (X : Matrix (Fin N) (Fin m) ℂ) (hXX : L.toMatrix = X * Xᴴ) (hm : m = L.toMatrix.rank) :
    (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K) ↔
      Module.finrank ℂ
        ↥(⨅ j : Fin d,
          LinearMap.ker
            (((rowBlock hn X j).map star ⊗ₖ rowBlock hn X j -
                (rowBlock hn (Kᴴ * X) j).map star ⊗ₖ rowBlock hn (Kᴴ * X) j).mulVecLin)) = 1 := by
  have hm_pos : 0 < m := by
    by_contra! hm0
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
    exact hLne (HermFrobenius.toMatrix_eq_zero_iff.mp
      (by rw [hXX]; ext i j; simp [Matrix.mul_apply]))
  obtain ⟨A, hAX, hXA⟩ := exists_left_inv_of_gram_rank hXX hm
  let W : Submodule ℂ (Fin m × Fin m → ℂ) :=
    ⨅ j : Fin d,
      LinearMap.ker
        (((rowBlock hn X j).map star ⊗ₖ rowBlock hn X j -
            (rowBlock hn (Kᴴ * X) j).map star ⊗ₖ rowBlock hn (Kᴴ * X) j).mulVecLin)
  have hmemW (M : Matrix (Fin m) (Fin m) ℂ) :
      vecCol M ∈ W ↔
        ∀ j : Fin d,
          rowBlock hn X j * M * (rowBlock hn X j)ᴴ -
            rowBlock hn (Kᴴ * X) j * M * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, mulVec_conj_kronecker_vecCol, ← vecCol_sub, vecCol_eq_zero_iff]
  let v₁ : Fin m × Fin m → ℂ := vecCol (1 : Matrix (Fin m) (Fin m) ℂ)
  have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ by
    have h10 : (1 : Matrix (Fin m) (Fin m) ℂ) ⟨0, hm_pos⟩ ⟨0, hm_pos⟩ = 0 := by
      rw [vecCol_eq_zero_iff.mp h0]; rfl
    simp at h10
  have h1blk : ∀ j : Fin d,
      rowBlock hn X j * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
    have h1_herm : (X * (1 : Matrix (Fin m) (Fin m) ℂ) * Xᴴ).IsHermitian := by
      rw [Matrix.mul_one]; exact isHermitian_mul_conjTranspose_self X
    have hLorth : HermFrobenius.ofIsHermitian (X * (1 : Matrix (Fin m) (Fin m) ℂ) * Xᴴ) h1_herm ∈
        (hermSubspaceWK hn K)ᗮ := by
      have heq : HermFrobenius.ofIsHermitian (X * (1 : Matrix (Fin m) (Fin m) ℂ) * Xᴴ) h1_herm =
          L := HermFrobenius.toMatrix_injective (by
        rw [HermFrobenius.toMatrix_ofIsHermitian, Matrix.mul_one, hXX])
      exact heq ▸ hL.1
    simpa only [Matrix.mul_one] using
      (mem_orthogonal_gram_iff_forall_rowBlock hn K X isHermitian_one).mp hLorth
  have hv₁_mem : v₁ ∈ W := (hmemW 1).mpr (by simpa only [Matrix.mul_one] using h1blk)
  have hspan_le : Submodule.span ℂ {v₁} ≤ W :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁_mem)
  rw [isFaceOf_hull_singleton_hermOrthPsdCone_iff hn K hL]
  refine ⟨fun hFace ↦ ?_, fun hfin L₁ hL₁ L₂ hL₂ hsum ↦ ?_⟩
  · have hW_le : W ≤ Submodule.span ℂ {v₁} := by
      intro w hw
      let M : Matrix (Fin m) (Fin m) ℂ := (vecColLinearEquiv (Fin m) (Fin m) ℂ).symm w
      have hwM : vecCol M = w := (vecColLinearEquiv (Fin m) (Fin m) ℂ).apply_symm_apply w
      have hMW : vecCol M ∈ W := hwM.symm ▸ hw
      have hMconjW : vecCol Mᴴ ∈ W := by
        rw [hmemW] at hMW ⊢
        intro j
        simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
          congrArg Matrix.conjTranspose (hMW j)
      let K₁ : Matrix (Fin m) (Fin m) ℂ := (2⁻¹ : ℂ) • (M + Mᴴ)
      let K₂ : Matrix (Fin m) (Fin m) ℂ := (-(2⁻¹ : ℂ) * Complex.I) • (M - Mᴴ)
      have hK₁_herm : K₁.IsHermitian := by
        ext i j
        simp only [K₁, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul, star_mul', star_add, star_star, star_inv₀, star_ofNat]
        ring
      have hK₂_herm : K₂.IsHermitian := by
        ext i j
        simp only [K₂, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          smul_eq_mul, star_mul', star_sub, star_neg, star_inv₀, star_ofNat,
          RCLike.star_def, Complex.conj_I, starRingEnd_self_apply]
        ring
      have hK₁_W : vecCol K₁ ∈ W := W.smul_mem (2⁻¹ : ℂ) (W.add_mem hMW hMconjW)
      have hK₂_W : vecCol K₂ ∈ W := W.smul_mem (-(2⁻¹ : ℂ) * Complex.I) (W.sub_mem hMW hMconjW)
      obtain ⟨r₁, hr₁⟩ :=
        eq_real_smul_one_of_isHermitian_ker hn K hAX hXX hFace h1blk hK₁_herm ((hmemW K₁).mp hK₁_W)
      obtain ⟨r₂, hr₂⟩ :=
        eq_real_smul_one_of_isHermitian_ker hn K hAX hXX hFace h1blk hK₂_herm ((hmemW K₂).mp hK₂_W)
      have hMeq : M = ((r₁ : ℂ) + Complex.I * (r₂ : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        have hdecomp : M = K₁ + Complex.I • K₂ := by
          ext i j
          simp only [K₁, K₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            Matrix.conjTranspose_apply, smul_eq_mul]
          linear_combination ((2⁻¹ : ℂ) * (M i j - star (M j i))) * Complex.I_sq
        rw [hdecomp, hr₁, hr₂]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
        ring
      rw [← hwM, hMeq, vecCol_smul]
      exact Submodule.mem_span_singleton.mpr ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), rfl⟩
    change Module.finrank ℂ W = 1
    rw [le_antisymm hW_le hspan_le]
    exact finrank_span_singleton hv₁_ne
  · have hdiff : (X * Xᴴ - L₁.toMatrix).PosSemidef := by
      rw [show X * Xᴴ - L₁.toMatrix = L₂.toMatrix by rw [← hXX, hsum, map_add, add_sub_cancel_left]]
      exact hL₂.2
    obtain ⟨hL₁_fac, hH₁_psd⟩ := gram_factor_of_posSemidef_le hAX hXA hL₁.2 hdiff
    let H₁ : Matrix (Fin m) (Fin m) ℂ := A * L₁.toMatrix * Aᴴ
    have hL₁_orth : HermFrobenius.ofIsHermitian (X * H₁ * Xᴴ)
        (hH₁_psd.mul_mul_conjTranspose_same X).isHermitian ∈ (hermSubspaceWK hn K)ᗮ := by
      have heq : HermFrobenius.ofIsHermitian (X * H₁ * Xᴴ)
          (hH₁_psd.mul_mul_conjTranspose_same X).isHermitian = L₁ :=
        HermFrobenius.toMatrix_injective hL₁_fac.symm
      rw [heq]
      exact hL₁.1
    have hH₁_span := mem_span_one_of_finrank_iInf_ker_eq_one hn K X hm_pos h1blk hfin
      ((mem_orthogonal_gram_iff_forall_rowBlock hn K X hH₁_psd.isHermitian).mp hL₁_orth)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hH₁_span
    have hH₁_c : H₁ = c • (1 : Matrix (Fin m) (Fin m) ℂ) := hc.symm
    have hc_real : (c.re : ℂ) = c := by
      let i₀ : Fin m := ⟨0, hm_pos⟩
      have hdiag : star (H₁ i₀ i₀) = H₁ i₀ i₀ := by
        simpa only [Matrix.conjTranspose_apply] using
          congrFun (congrFun hH₁_psd.isHermitian i₀) i₀
      simp only [hH₁_c, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
        RCLike.star_def] at hdiag
      exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hdiag).symm
    have hL₁_span : L₁ = c.re • L := by
      apply HermFrobenius.toMatrix_injective
      rw [hL₁_fac, show A * L₁.toMatrix * Aᴴ = H₁ from rfl, hH₁_c, map_smul, hXX]
      ext i j; simp [Complex.real_smul, hc_real]
    have hL₂_span : L₂ = (1 - c.re) • L := by
      rw [eq_sub_of_add_eq' hsum.symm, hL₁_span, sub_smul, one_smul]
    exact ⟨Submodule.mem_span_singleton.mpr ⟨c.re, hL₁_span.symm⟩,
      Submodule.mem_span_singleton.mpr ⟨1 - c.re, hL₂_span.symm⟩⟩

end KroneckerCriterion

/-! ### 4. Common Nontrivial Invariant Subspace Obstruction -/

section InvariantSubspace

private lemma unitary_toEuclideanLin_inner {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    (x y : EuclideanSpace ℂ (Fin m)) :
    inner ℂ (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ) x)
      (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ) y) = inner ℂ x y := by
  have hU : (U : Matrix (Fin m) (Fin m) ℂ)ᴴ * (U : Matrix (Fin m) (Fin m) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.prop
  have hlhs : inner ℂ (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ) x)
      (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ) y) =
      star ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ x.ofLp) ⬝ᵥ
        ((U : Matrix (Fin m) (Fin m) ℂ) *ᵥ y.ofLp) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hrhs : inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [hlhs, hrhs, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one]

private lemma map_unitary_toEuclideanLin_eq_self {m : ℕ} (U : Matrix.unitaryGroup (Fin m) ℂ)
    {C : Submodule ℂ (EuclideanSpace ℂ (Fin m))}
    (hC : C.map (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ)) ≤ C) :
    C.map (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ)) = C := by
  have hinj : Function.Injective (Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ)) := by
    intro x y hxy
    have h0 : Matrix.toEuclideanLin (U : Matrix (Fin m) (Fin m) ℂ) (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hinner := unitary_toEuclideanLin_inner U (x - y) (x - y)
    rw [h0, inner_zero_left, eq_comm, inner_self_eq_zero] at hinner
    exact sub_eq_zero.mp hinner
  exact Submodule.eq_of_le_of_finrank_eq hC
    (C.equivMapOfInjective _ hinj).finrank_eq.symm

/-- Sufficient condition refuting extreme-ray generation in $\mathcal{W}_K^\perp \cap \mathrm{PSD}$:
if $0 \neq L = X X^* \in \mathcal{W}_K^\perp \cap \mathrm{PSD}$ with $m = \mathrm{rank}(L)$ and
unitary row-block factors $V_1, \dots, V_d \in \mathrm{U}_m(\mathbb{C})$ satisfying
$(K^* X)_j = X_j V_j$ admit a common nontrivial invariant subspace
$C \le \mathbb{C}^m$ (`C ≠ ⊥`, `C ≠ ⊤`), then $L$ does not generate an extreme ray. -/
theorem not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace {d N : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    {L : Matrix.HermFrobenius (Fin N)} (hL : L ∈ hermOrthPsdCone hn K) (hLne : L ≠ 0)
    (X : Matrix (Fin N) (Fin m) ℂ) (hXX : L.toMatrix = X * Xᴴ) (hm : m = L.toMatrix.rank)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hV : ∀ j : Fin d,
      rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ))
    (C : Submodule ℂ (EuclideanSpace ℂ (Fin m))) (hC_bot : C ≠ ⊥) (hC_top : C ≠ ⊤)
    (hC_inv : ∀ j : Fin d,
      C.map (Matrix.toEuclideanLin (V j : Matrix (Fin m) (Fin m) ℂ)) ≤ C) :
    ¬ (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K) := by
  have : CompleteSpace C := FiniteDimensional.completeSpace ℂ C
  let pC : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) := C.starProjection
  let P : Matrix (Fin m) (Fin m) ℂ := Matrix.toEuclideanLin.symm pC.toLinearMap
  have hpC_apply : Matrix.toEuclideanLin P = pC.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply pC.toLinearMap
  have hVV (j : Fin d) :
      (V j : Matrix (Fin m) (Fin m) ℂ) * (V j : Matrix (Fin m) (Fin m) ℂ)ᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (V j).prop
  have hVP (j : Fin d) :
      (V j : Matrix (Fin m) (Fin m) ℂ) * P * (V j : Matrix (Fin m) (Fin m) ℂ)ᴴ = P := by
    let u : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) :=
      Matrix.toEuclideanLin (V j : Matrix (Fin m) (Fin m) ℂ)
    have hC_eq : C.map u = C := map_unitary_toEuclideanLin_eq_self (V j) (hC_inv j)
    have hCorth_inv {w : EuclideanSpace ℂ (Fin m)} (hw : w ∈ Cᗮ) : u w ∈ Cᗮ := by
      rw [Submodule.mem_orthogonal] at hw ⊢
      intro y hy; rw [← hC_eq] at hy; obtain ⟨x, hx, rfl⟩ := hy
      rw [unitary_toEuclideanLin_inner (V j) x w]; exact hw x hx
    have hP_comm : (V j : Matrix (Fin m) (Fin m) ℂ) * P = P * (V j : Matrix (Fin m) (Fin m) ℂ) := by
      apply Matrix.toEuclideanLin.injective
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, hpC_apply]
      ext x : 1
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      have hu_in_C : u (pC x) ∈ C := hC_inv j ⟨pC x, Submodule.starProjection_apply_mem C x, rfl⟩
      have hu_in_orth : u (x - pC x) ∈ Cᗮ :=
        hCorth_inv (Submodule.sub_starProjection_mem_orthogonal x)
      rw [show u x = u (pC x) + u (x - pC x) by rw [← map_add, add_sub_cancel], map_add,
        Submodule.starProjection_eq_self_iff.mpr hu_in_C,
        (Submodule.starProjection_apply_eq_zero_iff C).mpr hu_in_orth, add_zero]
    rw [hP_comm, Matrix.mul_assoc, hVV j, Matrix.mul_one]
  obtain ⟨v, hvC, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_bot
  obtain ⟨w, hwC, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h0 ↦ hC_top ((Submodule.orthogonal_eq_bot_iff).mp h0))
  have hPv : Matrix.toEuclideanLin P v = v := by
    rw [hpC_apply, ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff.mpr hvC]
  have hPw : Matrix.toEuclideanLin P w = 0 := by
    rw [hpC_apply, ContinuousLinearMap.coe_coe,
      (Submodule.starProjection_apply_eq_zero_iff C).mpr hwC]
  have hP_not_span : P ∉ Submodule.span ℂ {(1 : Matrix (Fin m) (Fin m) ℂ)} := by
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    rw [← hc, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply, LinearMap.id_apply] at hPv hPw
    have hc0 : c = 0 := (smul_eq_zero.mp hPw).resolve_right hw_ne
    rw [hc0, zero_smul] at hPv
    exact hv_ne hPv.symm
  intro hFace
  have hm_pos : 0 < m := by
    by_contra! hm0; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
    exact hv_ne (Subsingleton.elim v 0)
  have hfin :=
    (isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one hn K hL hLne X hXX hm).mp hFace
  have h1blk (j : Fin d) :
      rowBlock hn X j * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
    rw [hV j, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V j : Matrix (Fin m) (Fin m) ℂ), hVV j, Matrix.one_mul, sub_self]
  have hPblk (j : Fin d) :
      rowBlock hn X j * P * (rowBlock hn X j)ᴴ -
        rowBlock hn (Kᴴ * X) j * P * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
    rw [hV j, Matrix.conjTranspose_mul]
    calc rowBlock hn X j * P * (rowBlock hn X j)ᴴ -
          rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ) * P *
            ((V j : Matrix (Fin m) (Fin m) ℂ)ᴴ * (rowBlock hn X j)ᴴ)
        = rowBlock hn X j * P * (rowBlock hn X j)ᴴ -
            rowBlock hn X j *
              ((V j : Matrix (Fin m) (Fin m) ℂ) * P * (V j : Matrix (Fin m) (Fin m) ℂ)ᴴ) *
              (rowBlock hn X j)ᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hVP j, sub_self]
  exact hP_not_span (mem_span_one_of_finrank_iInf_ker_eq_one hn K X hm_pos h1blk hfin hPblk)

/-- Coordinate-space variant of `not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace` for a
common nontrivial invariant subspace `C : Submodule ℂ (Fin m → ℂ)` under `(V j).mulVecLin`. -/
theorem not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace_mulVecLin
    {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j) (K : Matrix (Fin N) (Fin N) ℂ) {m : ℕ}
    {L : Matrix.HermFrobenius (Fin N)} (hL : L ∈ hermOrthPsdCone hn K) (hLne : L ≠ 0)
    (X : Matrix (Fin N) (Fin m) ℂ) (hXX : L.toMatrix = X * Xᴴ) (hm : m = L.toMatrix.rank)
    (V : Fin d → Matrix.unitaryGroup (Fin m) ℂ)
    (hV : ∀ j : Fin d,
      rowBlock hn (Kᴴ * X) j = rowBlock hn X j * (V j : Matrix (Fin m) (Fin m) ℂ))
    (C : Submodule ℂ (Fin m → ℂ)) (hC_bot : C ≠ ⊥) (hC_top : C ≠ ⊤)
    (hC_inv : ∀ j : Fin d, C.map (V j : Matrix (Fin m) (Fin m) ℂ).mulVecLin ≤ C) :
    ¬ (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K) := by
  let e : (Fin m → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin m) := (WithLp.linearEquiv 2 ℂ (Fin m → ℂ)).symm
  let C' : Submodule ℂ (EuclideanSpace ℂ (Fin m)) := C.map e.toLinearMap
  have hC'_bot : C' ≠ ⊥ := fun h0 ↦ hC_bot <| eq_bot_iff.mpr fun x hx ↦ by
    have hex : e x ∈ C' := ⟨x, hx, rfl⟩
    rw [h0, Submodule.mem_bot] at hex
    exact e.injective (hex.trans (map_zero e).symm)
  have hC'_top : C' ≠ ⊤ := fun htop ↦ hC_top <| eq_top_iff.mpr fun x _ ↦ by
    have hex : e x ∈ C' := by rw [htop]; trivial
    obtain ⟨y, hy, hyx⟩ := hex
    rwa [← e.injective hyx]
  have hC'_inv (j : Fin d) :
      C'.map (Matrix.toEuclideanLin (V j : Matrix (Fin m) (Fin m) ℂ)) ≤ C' := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨(V j : Matrix (Fin m) (Fin m) ℂ) *ᵥ x, hC_inv j ⟨x, hx, rfl⟩, rfl⟩
  exact not_isFaceOf_hermOrthPsdCone_of_common_invariant_subspace hn K hL hLne X hXX hm V hV C'
    hC'_bot hC'_top hC'_inv

end InvariantSubspace

/-! ### 5. Extreme-Ray Existence and Singular Rank Bounds -/

section RankBounds

variable {d N : ℕ} {n : Fin d → ℕ}

private lemma convex_norm_sq_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Y₁ Y₂ : E) {a b : ℝ} (hab : a + b = 1) :
    ‖a • Y₁ + b • Y₂‖ ^ 2 + a * b * ‖Y₁ - Y₂‖ ^ 2 = a * ‖Y₁‖ ^ 2 + b * ‖Y₂‖ ^ 2 := by
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real, mul_pow, mul_pow,
    sq_abs, sq_abs]
  ring

/-- Every nonzero cone `hermOrthPsdCone hn K` possesses at least one nonzero extreme-ray
generator. -/
theorem exists_isFaceOf_hermOrthPsdCone (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (hne : ∃ L₀ ∈ hermOrthPsdCone hn K, L₀ ≠ 0) :
    ∃ L ∈ hermOrthPsdCone hn K, L ≠ 0 ∧
      (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
        (hermOrthPsdCone hn K) := by
  let e : HermFrobenius (Fin N) := HermFrobenius.ofIsHermitian 1 isHermitian_one
  have he_int : e ∈ interior (ProperCone.hermPsdCone (Fin N) : Set (HermFrobenius (Fin N))) :=
    ProperCone.mem_interior_hermPsdCone_iff.mpr PosDef.one
  have he_pos : ∀ Y ∈ ProperCone.innerDual
      (ProperCone.hermPsdCone (Fin N) : Set (HermFrobenius (Fin N))), Y ≠ 0 → 0 < inner ℝ e Y :=
    fun Y hY hYne ↦ ProperCone.inner_pos_of_mem_interior_of_mem_innerDual he_int hY hYne
  obtain ⟨δ, hδ_pos, hcoerc⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_forall_innerDual_pos he_pos
  rw [ProperCone.innerDual_hermPsdCone] at he_pos hcoerc
  let S : Set (HermFrobenius (Fin N)) := {Y | Y ∈ hermOrthPsdCone hn K ∧ inner ℝ e Y = 1}
  obtain ⟨L₀, hL₀_mem, hL₀_ne⟩ := hne
  have hS_nonempty : S.Nonempty := by
    have hpos : 0 < inner ℝ e L₀ :=
      he_pos L₀ (ProperCone.mem_hermPsdCone_iff.mpr hL₀_mem.2) hL₀_ne
    exact ⟨(inner ℝ e L₀)⁻¹ • L₀,
      (hermOrthPsdCone hn K).smul_mem (inv_nonneg.mpr hpos.le) hL₀_mem,
      by rw [inner_smul_right, inv_mul_cancel₀ hpos.ne']⟩
  have hS_closed : IsClosed S :=
    ((Submodule.isClosed_of_finiteDimensional (E := HermFrobenius (Fin N)) _).inter
      (ProperCone.hermPsdCone (Fin N)).isClosed).inter
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨δ⁻¹, fun Y hY ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : δ * ‖Y‖ ≤ 1 := hY.2 ▸ hcoerc Y (ProperCone.mem_hermPsdCone_iff.mpr hY.1.2)
    rwa [mul_comm, ← le_div_iff₀ hδ_pos, one_div] at hle
  obtain ⟨L, ⟨hL_mem, hL_tr⟩, hL_max⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded).exists_isMaxOn hS_nonempty
      (continuous_norm.pow 2).continuousOn
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hL_tr
  refine ⟨L, hL_mem, hL_ne,
    (isFaceOf_hull_singleton_hermOrthPsdCone_iff hn K hL_mem).mpr fun L₁ hL₁ L₂ hL₂ hsum ↦ ?_⟩
  rcases eq_or_ne L₁ 0 with rfl | hL₁_ne
  · rw [zero_add] at hsum; subst hsum
    exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_singleton L)⟩
  rcases eq_or_ne L₂ 0 with rfl | hL₂_ne
  · rw [add_zero] at hsum; subst hsum
    exact ⟨Submodule.subset_span (Set.mem_singleton L), Submodule.zero_mem _⟩
  let a : ℝ := inner ℝ e L₁
  let b : ℝ := inner ℝ e L₂
  have ha : 0 < a := he_pos L₁ (ProperCone.mem_hermPsdCone_iff.mpr hL₁.2) hL₁_ne
  have hb : 0 < b := he_pos L₂ (ProperCone.mem_hermPsdCone_iff.mpr hL₂.2) hL₂_ne
  have hab : a + b = 1 := by dsimp only [a, b]; rw [← inner_add_right, ← hsum, hL_tr]
  let Y₁ : HermFrobenius (Fin N) := a⁻¹ • L₁
  let Y₂ : HermFrobenius (Fin N) := b⁻¹ • L₂
  have hY₁_le : ‖Y₁‖ ^ 2 ≤ ‖L‖ ^ 2 := hL_max
    ⟨(hermOrthPsdCone hn K).smul_mem (inv_nonneg.mpr ha.le) hL₁,
      by rw [inner_smul_right, inv_mul_cancel₀ ha.ne']⟩
  have hY₂_le : ‖Y₂‖ ^ 2 ≤ ‖L‖ ^ 2 := hL_max
    ⟨(hermOrthPsdCone hn K).smul_mem (inv_nonneg.mpr hb.le) hL₂,
      by rw [inner_smul_right, inv_mul_cancel₀ hb.ne']⟩
  have hL_conv : L = a • Y₁ + b • Y₂ := by
    dsimp only [Y₁, Y₂]; rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ hb.ne', hsum]
  have hident : ‖L‖ ^ 2 + a * b * ‖Y₁ - Y₂‖ ^ 2 = a * ‖Y₁‖ ^ 2 + b * ‖Y₂‖ ^ 2 := by
    rw [hL_conv]; exact convex_norm_sq_identity Y₁ Y₂ hab
  have hdiff_le : a * b * ‖Y₁ - Y₂‖ ^ 2 ≤ 0 := by
    have hupper : a * ‖Y₁‖ ^ 2 + b * ‖Y₂‖ ^ 2 ≤ (a + b) * ‖L‖ ^ 2 := by
      have := add_le_add (mul_le_mul_of_nonneg_left hY₁_le ha.le)
        (mul_le_mul_of_nonneg_left hY₂_le hb.le)
      linarith
    rw [hab, one_mul] at hupper
    linarith
  have hY_eq : Y₁ = Y₂ := by
    have hsq0 : ‖Y₁ - Y₂‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hdiff_le (mul_pos ha hb)) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  have hY₁_L : Y₁ = L := by rw [hL_conv, ← hY_eq, ← add_smul, hab, one_smul]
  have hL₁_eq : L₁ = a • L := by rw [← hY₁_L]; dsimp only [Y₁]; rw [smul_inv_smul₀ ha.ne']
  have hL₂_eq : L₂ = b • L := by rw [← hY₁_L, hY_eq]; dsimp only [Y₂]; rw [smul_inv_smul₀ hb.ne']
  exact ⟨Submodule.mem_span_singleton.mpr ⟨a, hL₁_eq.symm⟩,
    Submodule.mem_span_singleton.mpr ⟨b, hL₂_eq.symm⟩⟩

private lemma sum_sq_add_two_le_sq_sum_of_ne {d : ℕ} {n : Fin d → ℕ} {i₀ j₀ : Fin d}
    (hne : i₀ ≠ j₀) (hi₀ : 1 ≤ n i₀) (hj₀ : 1 ≤ n j₀) :
    ∑ k : Fin d, (n k) ^ 2 + 2 ≤ (∑ k : Fin d, n k) ^ 2 := by
  classical
  have hexp : (∑ k : Fin d, n k) ^ 2 =
      ∑ k : Fin d, (n k) ^ 2 + ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, n k * n l := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← sq]
  rw [hexp]
  refine Nat.add_le_add_left ?_ _
  have hterm (k l : Fin d) (hkl : l ≠ k) (hk : 1 ≤ n k) (hl : 1 ≤ n l) :
      1 ≤ ∑ m ∈ Finset.univ.erase k, n k * n m :=
    le_trans (Nat.mul_le_mul hk hl)
      (Finset.single_le_sum (f := fun m ↦ n k * n m) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hkl, Finset.mem_univ l⟩))
  have hsum2 : ∑ k ∈ ({i₀, j₀} : Finset (Fin d)), ∑ l ∈ Finset.univ.erase k, n k * n l ≤
      ∑ k : Fin d, ∑ l ∈ Finset.univ.erase k, n k * n l :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne] at hsum2
  have h1 := hterm i₀ j₀ hne.symm hi₀ hj₀
  have h2 := hterm j₀ i₀ hne hj₀ hi₀
  omega

/-- For $N \ge 2$, no extreme-ray generator of `hermOrthPsdCone hn K` is positive definite. -/
theorem not_posDef_of_isFaceOf_hermOrthPsdCone (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (hN : 2 ≤ N) {L : Matrix.HermFrobenius (Fin N)}
    (hL : L ∈ hermOrthPsdCone hn K) (hLne : L ≠ 0)
    (hFace : (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K)) :
    ¬ L.toMatrix.PosDef := by
  intro hPD
  by_cases htwo : ∃ i₀ j₀ : Fin d, i₀ ≠ j₀ ∧ 1 ≤ n i₀ ∧ 1 ≤ n j₀
  · obtain ⟨i₀, j₀, hij, hi₀, hj₀⟩ := htwo
    have hsq : ∑ k : Fin d, (n k) ^ 2 + 2 ≤ N ^ 2 := hn ▸ sum_sq_add_two_le_sq_sum_of_ne hij hi₀ hj₀
    have hdimW := finrank_hermSubspaceWK_le hn K
    have hdimSum := finrank_hermSubspaceWK_add_finrank_orthogonal hn K
    have hnot_le : ¬ (hermSubspaceWK hn K)ᗮ ≤ Submodule.span ℝ {L} := fun hle ↦ by
      have hle_fin := Submodule.finrank_mono hle
      have h1 : Module.finrank ℝ (Submodule.span ℝ {L}) ≤ 1 := (finrank_span_singleton hLne).le
      omega
    obtain ⟨M, hM_orth, hM_not_span⟩ :
        ∃ M ∈ (hermSubspaceWK hn K)ᗮ, M ∉ Submodule.span ℝ {L} := by
      by_contra! hall; exact hnot_le fun M hM ↦ hall M hM
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp (ProperCone.mem_interior_hermPsdCone_iff.mpr hPD))
    let ε : ℝ := r / (2 * (‖M‖ + 1))
    have hden : 0 < 2 * (‖M‖ + 1) := by positivity
    have hε_pos : 0 < ε := div_pos hr_pos hden
    have hε_norm : ‖ε • M‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le, div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [norm_nonneg M]
    have hplus_psd : (L + ε • M).toMatrix.PosSemidef := ProperCone.mem_hermPsdCone_iff.mp <|
      hball <| by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hε_norm
    have hminus_psd : (L - ε • M).toMatrix.PosSemidef := ProperCone.mem_hermPsdCone_iff.mp <|
      hball <| by rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hε_norm
    let L₁ : HermFrobenius (Fin N) := (2⁻¹ : ℝ) • (L + ε • M)
    let L₂ : HermFrobenius (Fin N) := (2⁻¹ : ℝ) • (L - ε • M)
    have hL₁_mem : L₁ ∈ hermOrthPsdCone hn K := (mem_hermOrthPsdCone_iff hn K).mpr
      ⟨(hermSubspaceWK hn K)ᗮ.smul_mem _
          ((hermSubspaceWK hn K)ᗮ.add_mem hL.1 ((hermSubspaceWK hn K)ᗮ.smul_mem _ hM_orth)),
        by dsimp only [L₁]; rw [map_smul]; exact hplus_psd.smul (by positivity)⟩
    have hL₂_mem : L₂ ∈ hermOrthPsdCone hn K := (mem_hermOrthPsdCone_iff hn K).mpr
      ⟨(hermSubspaceWK hn K)ᗮ.smul_mem _
          ((hermSubspaceWK hn K)ᗮ.sub_mem hL.1 ((hermSubspaceWK hn K)ᗮ.smul_mem _ hM_orth)),
        by dsimp only [L₂]; rw [map_smul]; exact hminus_psd.smul (by positivity)⟩
    have hsum : L = L₁ + L₂ := by dsimp only [L₁, L₂]; module
    have hL₁_span :=
      ((isFaceOf_hull_singleton_hermOrthPsdCone_iff hn K hL).mp hFace L₁ hL₁_mem L₂ hL₂_mem hsum).1
    have hεM_span : ε • M ∈ Submodule.span ℝ {L} := by
      rw [show ε • M = (2 : ℝ) • L₁ - L by dsimp only [L₁]; module]
      exact (Submodule.span ℝ {L}).sub_mem ((Submodule.span ℝ {L}).smul_mem 2 hL₁_span)
        (Submodule.subset_span (Set.mem_singleton L))
    exact hM_not_span (by simpa only [inv_smul_smul₀ hε_pos.ne'] using
      (Submodule.span ℝ {L}).smul_mem ε⁻¹ hεM_span)
  · push Not at htwo
    obtain ⟨j₀, hj₀_pos⟩ : ∃ j : Fin d, 0 < n j := by
      by_contra! hall
      have h0 : ∑ j : Fin d, n j = 0 :=
        Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hall j)
      omega
    have hn_zero (j : Fin d) (hj : j ≠ j₀) : n j = 0 := by
      have h := htwo j₀ j hj.symm hj₀_pos; omega
    obtain ⟨A, hA⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp hL.2
    let X : Matrix (Fin N) (Fin N) ℂ := Aᴴ
    have hXX : L.toMatrix = X * Xᴴ := by simpa only [X, Matrix.conjTranspose_conjTranspose] using hA
    have hm : N = L.toMatrix.rank := by
      rw [rank_of_isUnit L.toMatrix hPD.isUnit, Fintype.card_fin]
    obtain ⟨V, hV⟩ :=
      (mem_orthogonal_hermSubspaceWK_iff_exists_unitary_rowBlock hn K L X hXX).mp hL.1
    let U : Matrix (Fin N) (Fin N) ℂ := (V j₀ : Matrix (Fin N) (Fin N) ℂ)
    have hUU : U * Uᴴ = 1 := by
      simpa only [U, Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (V j₀).prop
    have hVj (j : Fin d) : rowBlock hn (Kᴴ * X) j = rowBlock hn X j * U := by
      rcases eq_or_ne j j₀ with rfl | hj
      · exact hV j
      · ext a _; have ha : a.1 < 0 := hn_zero j hj ▸ a.2; omega
    let i₀ : Fin N := ⟨0, by omega⟩
    let i₁ : Fin N := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
    have hexistsM : ∃ M : Matrix (Fin N) (Fin N) ℂ,
        U * M * Uᴴ = M ∧ M ∉ Submodule.span ℂ {(1 : Matrix (Fin N) (Fin N) ℂ)} := by
      by_cases hUspan : U ∈ Submodule.span ℂ {(1 : Matrix (Fin N) (Fin N) ℂ)}
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hUspan
        classical
        let E : Matrix (Fin N) (Fin N) ℂ := Matrix.single i₀ i₁ 1
        refine ⟨E, ?_, fun hEspan ↦ ?_⟩
        · calc U * E * Uᴴ = (c • 1) * E * Uᴴ := by rw [← hc]
            _ = E * ((c • 1) * Uᴴ) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
            _ = E * (U * Uᴴ) := by rw [hc]
            _ = E := by rw [hUU, Matrix.mul_one]
        · obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp hEspan
          have h01 := congrFun (congrFun hz i₀) i₁
          simp [E, hi₀₁] at h01
      · exact ⟨U, by rw [Matrix.mul_assoc, hUU, Matrix.mul_one], hUspan⟩
    obtain ⟨M, hUMU, hM_not_span⟩ := hexistsM
    have hfin :=
      (isFaceOf_hermOrthPsdCone_iff_finrank_iInf_ker_eq_one hn K hL hLne X hXX hm).mp hFace
    have h1blk (j : Fin d) :
        rowBlock hn X j * (rowBlock hn X j)ᴴ -
          rowBlock hn (Kᴴ * X) j * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
      rw [hVj j, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU,
        Matrix.one_mul, sub_self]
    have hMblk (j : Fin d) :
        rowBlock hn X j * M * (rowBlock hn X j)ᴴ -
          rowBlock hn (Kᴴ * X) j * M * (rowBlock hn (Kᴴ * X) j)ᴴ = 0 := by
      rw [hVj j, Matrix.conjTranspose_mul]
      calc rowBlock hn X j * M * (rowBlock hn X j)ᴴ -
            rowBlock hn X j * U * M * (Uᴴ * (rowBlock hn X j)ᴴ)
          = rowBlock hn X j * M * (rowBlock hn X j)ᴴ -
              rowBlock hn X j * (U * M * Uᴴ) * (rowBlock hn X j)ᴴ := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hUMU, sub_self]
    exact hM_not_span
      (mem_span_one_of_finrank_iInf_ker_eq_one hn K X (by omega) h1blk hfin hMblk)

/-- For $N \ge 2$, every nonzero extreme-ray generator of `hermOrthPsdCone hn K` is singular
and therefore satisfies $\mathrm{rank}(L) \le N - 1$. -/
theorem rank_le_pred_of_isFaceOf_hermOrthPsdCone (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (hN : 2 ≤ N) {L : Matrix.HermFrobenius (Fin N)}
    (hL : L ∈ hermOrthPsdCone hn K) (hLne : L ≠ 0)
    (hFace : (PointedCone.hull ℝ ({L} : Set (Matrix.HermFrobenius (Fin N)))).IsFaceOf
      (hermOrthPsdCone hn K)) :
    L.toMatrix.rank ≤ N - 1 := by
  have hnotPD := not_posDef_of_isFaceOf_hermOrthPsdCone hn K hN hL hLne hFace
  have hle : L.toMatrix.rank ≤ N := by simpa using L.toMatrix.rank_le_card_width
  have hne : L.toMatrix.rank ≠ N := fun hrk ↦
    hnotPD (hL.2.posDef_iff_mulVec_injective.mpr
      ((rank_eq_card_iff_mulVec_injective L.toMatrix).mp (by simpa using hrk)))
  omega

/-- Whenever $\mathcal{W}_K^\perp \cap \mathrm{PSD} \neq \{0\}$, there exists a nonzero element
$L \in \mathcal{W}_K^\perp \cap \mathrm{PSD}$ of positive rank at most $\max(1, N - 1)$. -/
theorem exists_mem_hermOrthPsdCone_rank_le_max (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) (hne : ∃ L₀ ∈ hermOrthPsdCone hn K, L₀ ≠ 0) :
    ∃ L ∈ hermOrthPsdCone hn K,
      L ≠ 0 ∧ 1 ≤ L.toMatrix.rank ∧ L.toMatrix.rank ≤ max 1 (N - 1) := by
  obtain ⟨L, hL, hLne, hFace⟩ := exists_isFaceOf_hermOrthPsdCone hn K hne
  have hrk_pos : 1 ≤ L.toMatrix.rank := by
    by_contra! hrk0
    have hr0 : LinearMap.range L.toMatrix.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega : L.toMatrix.rank = 0)
    refine hLne (HermFrobenius.toMatrix_eq_zero_iff.mp
      (eq_zero_of_forall_mulVec_eq_zero fun v ↦ ?_))
    have hmem : L.toMatrix.mulVecLin v ∈ (⊥ : Submodule ℂ (Fin N → ℂ)) :=
      hr0 ▸ LinearMap.mem_range_self _ v
    exact (Submodule.mem_bot ℂ).mp hmem
  refine ⟨L, hL, hLne, hrk_pos, ?_⟩
  by_cases hN : 2 ≤ N
  · exact (rank_le_pred_of_isFaceOf_hermOrthPsdCone hn K hN hL hLne hFace).trans (le_max_right _ _)
  · have hle : L.toMatrix.rank ≤ N := by simpa using L.toMatrix.rank_le_card_width
    omega

end RankBounds

end Papers.arxiv_2411_05385
