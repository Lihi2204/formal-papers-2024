module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v3),
   https://arxiv.org/abs/2410.18254v3, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_18254.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Prod.Lex.Basic
import TauCeti.Analysis.InnerProductSpace.BasisSpan
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.KyFan
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Tensor Product Spectral Geometry, Amir-Moéz Subspaces, and Alignment Bounds

Tensor-product spectral geometry, downward-closed spectral chains, the Amir-Moéz subspace
construction, orthogonal tensor-product dimension bounds, and alignment term comparison bounds
from Mohammad A. Alhejji, "Refining Ky Fan's majorization relation with linear programming",
`arXiv:2410.18254v3` (2025), formalized under standard Lean axioms.

## Main declarations

- `vecKron`, `prodSpan`, `prodSpectralEquiv`, `spectralChainSet`, `tensorSpectralFlag`:
  tensor-product vectors, product-basis spans, canonical downward-closed spectral orderings
  for positive semidefinite tensor products, and induced tensor spectral flags.
- `amirMoez_exists_subspace`: Amir-Moéz dimension-counting lemma producing a common subspace with
  orthonormal bases adapted to an increasing and a decreasing flag.
- `orthogonal_tensor_products`: subspace intersection dimension bound for downward-closed sets
  in the product order.
- `isMatrixMajorizedBy_sum_topEigProj_tensor`, `bound_for_alignment_terms`: spectral
  majorization and alignment-term upper bounds comparing `B₁ ⊗ C₁, B₂ ⊗ C₂` against
  `B₁^↓ ⊗ C₁^↓, B₂^↓ ⊗ C₂^↓`.

## Source correspondence

Corresponds to `main.tex` Sections 4.1–4.2 (`arXiv:2410.18254v3`):
- `subsec: order of spectrum of product` (L552-605): product order, `chain`,
  `eq: downward closed projector`.
- `subsec: bounding alignment` (L608-731): Amir-Moéz lemma (L680-691),
  `prop: orthogonal tensor products` (L634-709), `prop: bound for alignment terms` (L715-730).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_18254

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

/-! ### 1. Spectral Eigenvalue Helpers and Top-Eigenspace Projectors -/

section SpectralHelpers

/-- Construct an orthonormal basis of `ℂ^d` from an orthonormal family indexed by `Fin d`. -/
private def orthonormalBasisOfOrthonormal {d : ℕ} {v : Fin d → EuclideanSpace ℂ (Fin d)}
    (hv : Orthonormal ℂ v) : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  (Module.Basis.mk hv.linearIndependent
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv.linearIndependent, finrank_euclideanSpace_fin,
        Fintype.card_fin])).ge).toOrthonormalBasis
    (by simpa [Module.Basis.coe_mk] using hv)

@[simp]
private theorem coe_orthonormalBasisOfOrthonormal {d : ℕ} {v : Fin d → EuclideanSpace ℂ (Fin d)}
    (hv : Orthonormal ℂ v) (i : Fin d) :
    (orthonormalBasisOfOrthonormal hv i : EuclideanSpace ℂ (Fin d)) = v i := by
  simp [orthonormalBasisOfOrthonormal]

/-- Sorted eigenvalues of a positive semidefinite matrix are nonnegative. -/
theorem sortedEigenvalues_nonneg_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (i : Fin d) : 0 ≤ sortedEigenvalues hA.isHermitian i := by
  rw [sortedEigenvalues_apply]; exact Matrix.PosSemidef.eigenvalues₀_nonneg hA _

/-- If an orthonormal family of eigenvectors of a Hermitian matrix has antitone real eigenvalues,
those eigenvalues coincide with `sortedEigenvalues`. -/
theorem sortedEigenvalues_eq_of_orthonormal_eigenvectors {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {v : Fin d → EuclideanSpace ℂ (Fin d)} (hv : Orthonormal ℂ v)
    {μ : Fin d → ℝ} (hμ : Antitone μ)
    (heig : ∀ i : Fin d, A *ᵥ (v i).ofLp = (μ i : ℂ) • (v i).ofLp) :
    sortedEigenvalues hA = μ := by
  let e : Fin d ≃ Fin (Fintype.card (Fin d)) := finCongr (Fintype.card_fin d).symm
  let w : OrthonormalBasis (Fin (Fintype.card (Fin d))) ℂ (EuclideanSpace ℂ (Fin d)) :=
    (orthonormalBasisOfOrthonormal hv).reindex e
  let μ' : Fin (Fintype.card (Fin d)) → ℝ := fun j ↦ μ (e.symm j)
  have hμ' : Antitone μ' := fun a b hab ↦ hμ (by simpa [e] using hab)
  have hw : ∀ j, A.toEuclideanLin (w j) = (μ' j : ℂ) • w j := fun j ↦ by
    apply PiLp.ext; intro a
    simpa [w, μ', Matrix.toLpLin_apply, PiLp.smul_apply] using congrFun (heig (e.symm j)) a
  have hEq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) finrank_euclideanSpace w hμ' hw
  funext i
  simpa [sortedEigenvalues_apply, Matrix.IsHermitian.eigenvalues₀, μ', e] using congrFun hEq (e i)

/-- If an orthonormal family of eigenvectors of a Hermitian matrix has real eigenvalues `μ`,
then `sortedEigenvalues` equals `TauCeti.decSort μ`. -/
theorem sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    {v : Fin d → EuclideanSpace ℂ (Fin d)} (hv : Orthonormal ℂ v) {μ : Fin d → ℝ}
    (heig : ∀ i : Fin d, A *ᵥ (v i).ofLp = (μ i : ℂ) • (v i).ofLp) :
    sortedEigenvalues hA = TauCeti.decSort μ := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort μ
  rw [hσ]
  exact sortedEigenvalues_eq_of_orthonormal_eigenvectors hA
    (hv.comp σ σ.injective) (hσ ▸ TauCeti.decSort_antitone μ) (fun i ↦ heig (σ i))

/-- Sorted eigenvalues of a real diagonal matrix equal `TauCeti.decSort` of its diagonal. -/
private theorem sortedEigenvalues_diagonal {d : ℕ} (μ : Fin d → ℝ)
    (hD : (Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ)).IsHermitian) :
    sortedEigenvalues hD = TauCeti.decSort μ := by
  refine sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hD
    (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal fun i ↦ ?_
  ext a
  simp only [EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal, PiLp.ofLp_single,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Sorted eigenvalues of an antitone real diagonal matrix recover the diagonal. -/
private theorem sortedEigenvalues_diagonal_of_antitone {d : ℕ} {μ : Fin d → ℝ} (hμ : Antitone μ)
    (hD : (Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ)).IsHermitian) :
    sortedEigenvalues hD = μ := by
  rw [sortedEigenvalues_diagonal μ hD, TauCeti.decSort_eq_self_of_antitone hμ]

/-- An antitone real diagonal matrix is fixed by `alignmentMap`. -/
theorem alignmentMap_diagonal_of_antitone {d : ℕ} {μ : Fin d → ℝ} (hμ : Antitone μ) :
    alignmentMap (Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ)) =
      Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ) := by
  have hD : (Matrix.diagonal fun i : Fin d ↦ (μ i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_ofReal μ
  rw [alignmentMap_of_isHermitian hD, sortedEigenvalues_diagonal_of_antitone hμ hD]

/-- Aligning a Hermitian matrix preserves its sorted eigenvalues. -/
theorem sortedEigenvalues_alignmentMap {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    sortedEigenvalues (isHermitian_alignmentMap X) = sortedEigenvalues hX := by
  have hD : (Matrix.diagonal fun i : Fin d ↦ (sortedEigenvalues hX i : ℂ)).IsHermitian :=
    Matrix.isHermitian_diagonal_ofReal (sortedEigenvalues hX)
  have hcongr : sortedEigenvalues (isHermitian_alignmentMap X) = sortedEigenvalues hD := by
    have hEq := alignmentMap_of_isHermitian hX; congr 1
  rw [hcongr, sortedEigenvalues_diagonal_of_antitone (sortedEigenvalues_antitone hX) hD]

/-- Standard-basis spectral flag for `alignmentMap X`. -/
def alignmentSpectralFlag {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian) :
    SpectralFlag (isHermitian_alignmentMap X) where
  vec := EuclideanSpace.basisFun (Fin d) ℂ
  orthonormal := (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal
  mulVec_eq i := by
    rw [sortedEigenvalues_alignmentMap hX, alignmentMap_of_isHermitian hX]
    ext a
    simp only [EuclideanSpace.basisFun_apply, Matrix.mulVec_diagonal, PiLp.ofLp_single,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp

/-- Eigenvector sequence of `alignmentSpectralFlag` is the standard basis of `ℂ^d`. -/
@[simp]
theorem alignmentSpectralFlag_vec {d : ℕ} {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
    (i : Fin d) : (alignmentSpectralFlag hX).vec i = EuclideanSpace.basisFun (Fin d) ℂ i := by rfl

/-- `topEigProj V ℓ` is an orthogonal projector matrix. -/
private theorem isStarProjection_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ) : IsStarProjection (topEigProj V ℓ) := by
  rw [topEigProj_def]
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ
  have hEq : (∑ i ∈ S, rankOneProj V i) =
      ∑ k : S, Matrix.vecMulVec (V.vec k.1).ofLp (star (V.vec k.1).ofLp) := by
    rw [← Finset.sum_attach S]; exact Finset.sum_congr rfl fun k _ ↦ rankOneProj_def V k.1
  rw [hEq]
  exact Matrix.isStarProjection_sum_vecMulVec (V.orthonormal.comp Subtype.val Subtype.val_injective)

/-- `topEigProj V ℓ` is Hermitian. -/
private theorem isHermitian_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : (topEigProj V ℓ).IsHermitian :=
  (isStarProjection_topEigProj V ℓ).isHermitian

/-- Action of `rankOneProj V i` on a vector `u`. -/
private theorem mulVec_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) (u : EuclideanSpace ℂ (Fin d)) :
    rankOneProj V i *ᵥ u.ofLp = ⟪V.vec i, u⟫_ℂ • (V.vec i).ofLp := by
  ext a
  simp only [rankOneProj_def, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `topEigProj V ℓ` on a vector `u`. -/
private theorem mulVec_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) (u : EuclideanSpace ℂ (Fin d)) :
    topEigProj V ℓ *ᵥ u.ofLp =
      ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < ℓ), ⟪V.vec i, u⟫_ℂ • (V.vec i).ofLp := by
  rw [topEigProj_def, Matrix.sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ mulVec_rankOneProj V i u

/-- `topEigProj V ℓ` acts as the identity on `topEigSpace V ℓ`. -/
private theorem mulVec_topEigProj_of_mem {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ) {u : EuclideanSpace ℂ (Fin d)}
    (hu : u ∈ topEigSpace V ℓ) : topEigProj V ℓ *ᵥ u.ofLp = u.ofLp := by
  rw [topEigSpace_def] at hu
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [Matrix.mulVec_add, hx, hy])
    (fun _ _ _ hx ↦ by simp [Matrix.mulVec_smul, hx]) hu
  rintro _ ⟨j, hj, rfl⟩
  rw [mulVec_topEigProj, Finset.sum_eq_single j]
  · have h1 : ⟪V.vec j, V.vec j⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, V.orthonormal.1 j]; simp
    rw [h1, one_smul]
  · intro i _ hij; rw [V.orthonormal.2 hij, zero_smul]
  · intro hnj; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) hnj

/-- `topEigProj V ℓ` annihilates `(topEigSpace V ℓ)ᗮ`. -/
private theorem mulVec_topEigProj_of_mem_orthogonal {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ) {u : EuclideanSpace ℂ (Fin d)}
    (hu : u ∈ (topEigSpace V ℓ)ᗮ) : topEigProj V ℓ *ᵥ u.ofLp = 0 := by
  rw [mulVec_topEigProj]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hmem : V.vec i ∈ topEigSpace V ℓ := by
    rw [topEigSpace_def]; exact Submodule.subset_span ⟨i, (Finset.mem_filter.mp hi).2, rfl⟩
  simp [(Submodule.mem_orthogonal _ _).mp hu _ hmem]

/-- Quadratic form of `topEigProj V ℓ` lies in `[0, ‖u‖²]`. -/
private theorem re_inner_topEigProj_bounds {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ) (u : EuclideanSpace ℂ (Fin d)) :
    0 ≤ RCLike.re ⟪(topEigProj V ℓ).toEuclideanLin u, u⟫_ℂ ∧
      RCLike.re ⟪(topEigProj V ℓ).toEuclideanLin u, u⟫_ℂ ≤ ‖u‖ ^ 2 := by
  let S : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ
  have hEq : RCLike.re ⟪(topEigProj V ℓ).toEuclideanLin u, u⟫_ℂ =
      ∑ i ∈ S, ‖⟪V.vec i, u⟫_ℂ‖ ^ 2 := by
    have hvec : (topEigProj V ℓ).toEuclideanLin u = ∑ i ∈ S, ⟪V.vec i, u⟫_ℂ • V.vec i := by
      apply PiLp.ext; intro a
      simpa [S, Matrix.toLpLin_apply] using congrFun (mulVec_topEigProj V ℓ u) a
    rw [hvec, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hEq]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
  have hparseval : ∑ i : Fin d, ‖⟪V.vec i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 := by
    simpa using (orthonormalBasisOfOrthonormal V.orthonormal).sum_sq_norm_inner_right u
  exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq hparseval

/-- Real part of the trace of `topEigProj V ℓ`. -/
private theorem re_trace_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) :
    RCLike.re (topEigProj V ℓ).trace =
      ((Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ).card : ℝ) := by
  rw [topEigProj_def, Matrix.trace_sum, map_sum]
  have h1 : ∀ i : Fin d, RCLike.re (rankOneProj V i).trace = 1 := fun i ↦ by
    have htr : (rankOneProj V i).trace = ⟪V.vec i, V.vec i⟫_ℂ := by
      simp only [Matrix.trace, Matrix.diag, rankOneProj_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
    rw [htr, inner_self_eq_norm_sq_to_K, V.orthonormal.1 i]; simp
  simp [h1]

end SpectralHelpers

/-! ### 2. Tensor Product Vectors, Product Spans, and Downward-Closed Spectral Chains -/

section TensorSpectralOrder

/-- Kronecker tensor product of Euclidean vectors `u ∈ ℂ^{dB}` and `v ∈ ℂ^{dC}` in
`ℂ^{dB * dC}` indexed via `finProdFinEquiv`. -/
def vecKron {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB)) (v : EuclideanSpace ℂ (Fin dC)) :
    EuclideanSpace ℂ (Fin (dB * dC)) :=
  WithLp.toLp 2 fun k : Fin (dB * dC) ↦
    u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2

/-- Definitional unfolding of `vecKron`. -/
theorem vecKron_def {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB)) (v : EuclideanSpace ℂ (Fin dC)) :
    vecKron u v = WithLp.toLp 2 fun k : Fin (dB * dC) ↦
      u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `vecKron`. -/
@[simp]
theorem vecKron_apply {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB)) (v : EuclideanSpace ℂ (Fin dC))
    (k : Fin (dB * dC)) :
    (vecKron u v).ofLp k =
      u.ofLp (finProdFinEquiv.symm k).1 * v.ofLp (finProdFinEquiv.symm k).2 := by rfl

/-- Coordinate evaluation of `vecKron` at `finProdFinEquiv (i, j)`. -/
theorem vecKron_apply_finProdFinEquiv {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB))
    (v : EuclideanSpace ℂ (Fin dC)) (i : Fin dB) (j : Fin dC) :
    (vecKron u v).ofLp (finProdFinEquiv (i, j)) = u.ofLp i * v.ofLp j := by simp

/-- Left zero annihilation for `vecKron`. -/
@[simp]
theorem vecKron_zero_left {dB dC : ℕ} (v : EuclideanSpace ℂ (Fin dC)) :
    vecKron (0 : EuclideanSpace ℂ (Fin dB)) v = 0 := by apply PiLp.ext; intro k; simp

/-- Right zero annihilation for `vecKron`. -/
@[simp]
theorem vecKron_zero_right {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB)) :
    vecKron u (0 : EuclideanSpace ℂ (Fin dC)) = 0 := by apply PiLp.ext; intro k; simp

/-- Left additivity of `vecKron`. -/
theorem vecKron_add_left {dB dC : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin dB))
    (v : EuclideanSpace ℂ (Fin dC)) :
    vecKron (u₁ + u₂) v = vecKron u₁ v + vecKron u₂ v := by apply PiLp.ext; intro k; simp [add_mul]

/-- Right additivity of `vecKron`. -/
theorem vecKron_add_right {dB dC : ℕ} (u : EuclideanSpace ℂ (Fin dB))
    (v₁ v₂ : EuclideanSpace ℂ (Fin dC)) :
    vecKron u (v₁ + v₂) = vecKron u v₁ + vecKron u v₂ := by apply PiLp.ext; intro k; simp [mul_add]

/-- Left scalar linearity of `vecKron`. -/
theorem vecKron_smul_left {dB dC : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin dB))
    (v : EuclideanSpace ℂ (Fin dC)) :
    vecKron (c • u) v = c • vecKron u v := by apply PiLp.ext; intro k; simp [mul_assoc]

/-- Right scalar linearity of `vecKron`. -/
theorem vecKron_smul_right {dB dC : ℕ} (c : ℂ) (u : EuclideanSpace ℂ (Fin dB))
    (v : EuclideanSpace ℂ (Fin dC)) :
    vecKron u (c • v) = c • vecKron u v := by apply PiLp.ext; intro k; simp [mul_left_comm]

/-- Tensor product of standard basis vectors is the corresponding standard basis vector. -/
theorem vecKron_basisFun {dB dC : ℕ} (i : Fin dB) (j : Fin dC) :
    vecKron (EuclideanSpace.basisFun (Fin dB) ℂ i) (EuclideanSpace.basisFun (Fin dC) ℂ j) =
      EuclideanSpace.basisFun (Fin (dB * dC)) ℂ (finProdFinEquiv (i, j)) := by
  apply PiLp.ext; intro k
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [vecKron_apply_finProdFinEquiv, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Pi.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ha, hb]

/-- Inner product of Kronecker tensor-product vectors factors multiplicatively. -/
theorem inner_vecKron {dB dC : ℕ} (u₁ u₂ : EuclideanSpace ℂ (Fin dB))
    (v₁ v₂ : EuclideanSpace ℂ (Fin dC)) :
    ⟪vecKron u₁ v₁, vecKron u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, vecKron_apply]
  rw [← finProdFinEquiv.sum_comp (fun k : Fin (dB * dC) ↦
    u₂.ofLp (finProdFinEquiv.symm k).1 * v₂.ofLp (finProdFinEquiv.symm k).2 *
      star (u₁.ofLp (finProdFinEquiv.symm k).1 * v₁.ofLp (finProdFinEquiv.symm k).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_mul]; ring

/-- Tensor products of orthonormal families form an orthonormal family. -/
theorem orthonormal_vecKron {dB dC : ℕ} {ι κ : Type*}
    {f : ι → EuclideanSpace ℂ (Fin dB)} {g : κ → EuclideanSpace ℂ (Fin dC)}
    (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g) :
    Orthonormal ℂ (fun p : ι × κ ↦ vecKron (f p.1) (g p.2)) := by
  classical
  rw [orthonormal_iff_ite] at hf hg ⊢
  intro p q
  rw [inner_vecKron, hf p.1 q.1, hg p.2 q.2]
  simp only [Prod.ext_iff]; split_ifs <;> simp_all

/-- Action of a reindexed Kronecker product matrix on a tensor-product vector. -/
theorem mulVec_reindex_kronecker_vecKron {dB dC : ℕ}
    (B : Matrix (Fin dB) (Fin dB) ℂ) (C : Matrix (Fin dC) (Fin dC) ℂ)
    (u : EuclideanSpace ℂ (Fin dB)) (v : EuclideanSpace ℂ (Fin dC)) :
    (B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv *ᵥ (vecKron u v).ofLp =
      (vecKron (WithLp.toLp 2 (B *ᵥ u.ofLp)) (WithLp.toLp 2 (C *ᵥ v.ofLp))).ofLp := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, vecKron_apply]
  rw [← finProdFinEquiv.sum_comp (fun m : Fin (dB * dC) ↦
    B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm m).1 *
      C (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm m).2 *
      (u.ofLp (finProdFinEquiv.symm m).1 * v.ofLp (finProdFinEquiv.symm m).2))]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Tensor product of eigenvectors is an eigenvector of the reindexed Kronecker product. -/
theorem mulVec_reindex_kronecker_vecKron_of_eigenvector {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    {u : EuclideanSpace ℂ (Fin dB)} {v : EuclideanSpace ℂ (Fin dC)} {a b : ℂ}
    (hB : B *ᵥ u.ofLp = a • u.ofLp) (hC : C *ᵥ v.ofLp = b • v.ofLp) :
    (B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv *ᵥ (vecKron u v).ofLp =
      (a * b) • (vecKron u v).ofLp := by
  rw [mulVec_reindex_kronecker_vecKron, hB, hC]
  ext k; simp only [vecKron_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Reindexed Kronecker product of Hermitian matrices is Hermitian. -/
theorem isHermitian_reindex_kronecker {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) :
    ((B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv).IsHermitian :=
  (hB.kronecker hC).submatrix _

/-- Subspace spanned by tensor-product vectors `f i ⊗ g j` for `(i, j) ∈ S`. -/
def prodSpan {dB dC : ℕ} {ι κ : Type*}
    (f : ι → EuclideanSpace ℂ (Fin dB)) (g : κ → EuclideanSpace ℂ (Fin dC))
    (S : Set (ι × κ)) : Submodule ℂ (EuclideanSpace ℂ (Fin (dB * dC))) :=
  Submodule.span ℂ ((fun p : ι × κ ↦ vecKron (f p.1) (g p.2)) '' S)

/-- Definitional unfolding of `prodSpan`. -/
theorem prodSpan_def {dB dC : ℕ} {ι κ : Type*}
    (f : ι → EuclideanSpace ℂ (Fin dB)) (g : κ → EuclideanSpace ℂ (Fin dC)) (S : Set (ι × κ)) :
    prodSpan f g S = Submodule.span ℂ ((fun p : ι × κ ↦ vecKron (f p.1) (g p.2)) '' S) := by rfl

/-- Monotonicity of `prodSpan` with respect to the index set. -/
theorem prodSpan_mono {dB dC : ℕ} {ι κ : Type*}
    (f : ι → EuclideanSpace ℂ (Fin dB)) (g : κ → EuclideanSpace ℂ (Fin dC))
    {S T : Set (ι × κ)} (hST : S ⊆ T) : prodSpan f g S ≤ prodSpan f g T :=
  Submodule.span_mono (Set.image_mono hST)

/-- Generator membership in `prodSpan`. -/
theorem vecKron_mem_prodSpan {dB dC : ℕ} {ι κ : Type*}
    (f : ι → EuclideanSpace ℂ (Fin dB)) (g : κ → EuclideanSpace ℂ (Fin dC))
    {S : Set (ι × κ)} {p : ι × κ} (hp : p ∈ S) : vecKron (f p.1) (g p.2) ∈ prodSpan f g S :=
  Submodule.subset_span ⟨p, hp, rfl⟩

/-- Dimension of `prodSpan f g S` equals `S.card` when `f` and `g` are orthonormal. -/
theorem finrank_prodSpan_of_orthonormal {dB dC : ℕ} {ι κ : Type*}
    {f : ι → EuclideanSpace ℂ (Fin dB)} {g : κ → EuclideanSpace ℂ (Fin dC)}
    (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g) (S : Finset (ι × κ)) :
    Module.finrank ℂ (prodSpan f g (S : Set (ι × κ))) = S.card := by
  let ψ : ι × κ → EuclideanSpace ℂ (Fin (dB * dC)) := fun p ↦ vecKron (f p.1) (g p.2)
  have hli : LinearIndependent ℂ (fun p : S ↦ ψ p.1) :=
    (orthonormal_vecKron hf hg).linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : prodSpan f g (S : Set (ι × κ)) = Submodule.span ℂ (Set.range fun p : S ↦ ψ p.1) := by
    rw [prodSpan_def]; congr 1; ext x; simp [ψ]
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- Orthogonal complement of `prodSpan f g S` for orthonormal bases `f, g` is `prodSpan f g Sᶜ`. -/
theorem orthogonal_prodSpan_of_orthonormal {dB dC : ℕ}
    {f : Fin dB → EuclideanSpace ℂ (Fin dB)} {g : Fin dC → EuclideanSpace ℂ (Fin dC)}
    (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g) (S : Set (Fin dB × Fin dC)) :
    (prodSpan f g S)ᗮ = prodSpan f g Sᶜ := by
  have horth := orthonormal_vecKron hf hg
  let b : OrthonormalBasis (Fin dB × Fin dC) ℂ (EuclideanSpace ℂ (Fin (dB * dC))) :=
    (Module.Basis.mk horth.linearIndependent
      (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card horth.linearIndependent, finrank_euclideanSpace_fin]
        simp)).ge).toOrthonormalBasis
      (by simpa [Module.Basis.coe_mk] using horth)
  have hb : ∀ T : Set (Fin dB × Fin dC), prodSpan f g T = b.spanIndices T := fun T ↦ by
    rw [prodSpan_def, OrthonormalBasis.spanIndices_eq_span]; congr 1; ext x; simp [b]
  rw [hb S, hb Sᶜ, b.orthogonal_spanIndices S]

/-- Bilinear membership of `vecKron u v` in `prodSpan f g (A ×ˢ B)`. -/
theorem vecKron_mem_prodSpan_of_mem_span {dB dC : ℕ} {ι κ : Type*}
    {f : ι → EuclideanSpace ℂ (Fin dB)} {g : κ → EuclideanSpace ℂ (Fin dC)}
    {A : Set ι} {B : Set κ} {u : EuclideanSpace ℂ (Fin dB)} {v : EuclideanSpace ℂ (Fin dC)}
    (hu : u ∈ Submodule.span ℂ (f '' A)) (hv : v ∈ Submodule.span ℂ (g '' B)) :
    vecKron u v ∈ prodSpan f g (A ×ˢ B) := by
  refine Submodule.span_induction ?_ (by rw [vecKron_zero_left]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [vecKron_add_left]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hx ↦ by rw [vecKron_smul_left]; exact Submodule.smul_mem _ c hx) hu
  rintro _ ⟨i, hi, rfl⟩
  refine Submodule.span_induction ?_ (by rw [vecKron_zero_right]; exact Submodule.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [vecKron_add_right]; exact Submodule.add_mem _ h₁ h₂)
    (fun c _ _ hy ↦ by rw [vecKron_smul_right]; exact Submodule.smul_mem _ c hy) hv
  rintro _ ⟨j, hj, rfl⟩
  exact vecKron_mem_prodSpan f g (p := (i, j)) ⟨hi, hj⟩

/-- `prodSpan f₁ g₁ Set.univ` depends only on the spans of `f₁` and `g₁`. -/
theorem prodSpan_univ_eq_of_span_eq {dB dC : ℕ} {ι κ : Type*}
    {f₁ f₂ : ι → EuclideanSpace ℂ (Fin dB)} {g₁ g₂ : κ → EuclideanSpace ℂ (Fin dC)}
    (hf : Submodule.span ℂ (Set.range f₁) = Submodule.span ℂ (Set.range f₂))
    (hg : Submodule.span ℂ (Set.range g₁) = Submodule.span ℂ (Set.range g₂)) :
    prodSpan f₁ g₁ Set.univ = prodSpan f₂ g₂ Set.univ := by
  have hle : ∀ {f f' : ι → EuclideanSpace ℂ (Fin dB)} {g g' : κ → EuclideanSpace ℂ (Fin dC)},
      Submodule.span ℂ (Set.range f) = Submodule.span ℂ (Set.range f') →
      Submodule.span ℂ (Set.range g) = Submodule.span ℂ (Set.range g') →
      prodSpan f g Set.univ ≤ prodSpan f' g' Set.univ := fun {f f' g g'} hfe hge ↦ by
    rw [prodSpan_def, Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, _, rfl⟩
    have hfi : f i ∈ Submodule.span ℂ (f' '' Set.univ) := by
      rw [Set.image_univ, ← hfe]; exact Submodule.subset_span ⟨i, rfl⟩
    have hgj : g j ∈ Submodule.span ℂ (g' '' Set.univ) := by
      rw [Set.image_univ, ← hge]; exact Submodule.subset_span ⟨j, rfl⟩
    simpa [Set.univ_prod_univ] using vecKron_mem_prodSpan_of_mem_span hfi hgj
  exact le_antisymm (hle hf hg) (hle hf.symm hg.symm)

/-- Product of sorted eigenvalues of PSD matrices is antitone in the product partial order. -/
theorem mul_sortedEigenvalues_antitone {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) :
    Antitone (fun p : Fin dB × Fin dC ↦
      sortedEigenvalues hB.isHermitian p.1 * sortedEigenvalues hC.isHermitian p.2) :=
  fun _ _ hpq ↦ mul_le_mul (sortedEigenvalues_antitone hB.isHermitian hpq.1)
    (sortedEigenvalues_antitone hC.isHermitian hpq.2)
    (sortedEigenvalues_nonneg_of_posSemidef hC _)
    (sortedEigenvalues_nonneg_of_posSemidef hB _)

/-- Canonical downward-closed spectral ordering of `Fin dB × Fin dC` for real vectors `x, y`,
sorting by decreasing product `x i * y j` with lexicographic tie-breaking. -/
def prodSpectralEquiv {dB dC : ℕ} (x : Fin dB → ℝ) (y : Fin dC → ℝ) :
    Fin (dB * dC) ≃ Fin dB × Fin dC :=
  (Tuple.sort fun k : Fin (dB * dC) ↦
    let p := finProdFinEquiv.symm k
    toLex (OrderDual.toDual (x p.1 * y p.2), toLex p)).trans finProdFinEquiv.symm

/-- Definitional unfolding of `prodSpectralEquiv`. -/
theorem prodSpectralEquiv_def {dB dC : ℕ} (x : Fin dB → ℝ) (y : Fin dC → ℝ) :
    prodSpectralEquiv x y =
      (Tuple.sort fun k : Fin (dB * dC) ↦
        let p := finProdFinEquiv.symm k
        toLex (OrderDual.toDual (x p.1 * y p.2), toLex p)).trans finProdFinEquiv.symm := by rfl

/-- Prefix index set `Υ_ℓ(σ) = {p ∈ Fin dB × Fin dC | σ⁻¹(p) < ℓ}`. -/
def spectralChainSet {dB dC : ℕ} (σ : Fin (dB * dC) ≃ Fin dB × Fin dC) (ℓ : ℕ) :
    Finset (Fin dB × Fin dC) :=
  Finset.univ.filter fun p : Fin dB × Fin dC ↦ (σ.symm p : ℕ) < ℓ

/-- Definitional unfolding of `spectralChainSet`. -/
theorem spectralChainSet_def {dB dC : ℕ} (σ : Fin (dB * dC) ≃ Fin dB × Fin dC) (ℓ : ℕ) :
    spectralChainSet σ ℓ =
      Finset.univ.filter fun p : Fin dB × Fin dC ↦ (σ.symm p : ℕ) < ℓ := by rfl

/-- Membership characterization for `spectralChainSet`. -/
@[simp]
theorem mem_spectralChainSet_iff {dB dC : ℕ} (σ : Fin (dB * dC) ≃ Fin dB × Fin dC) (ℓ : ℕ)
    (p : Fin dB × Fin dC) : p ∈ spectralChainSet σ ℓ ↔ (σ.symm p : ℕ) < ℓ := by
  simp [spectralChainSet_def]

/-- Cardinality of `spectralChainSet σ ℓ` equals `|{j < ℓ}|`. -/
theorem card_spectralChainSet {dB dC : ℕ} (σ : Fin (dB * dC) ≃ Fin dB × Fin dC) (ℓ : ℕ) :
    (spectralChainSet σ ℓ).card =
      (Finset.univ.filter fun j : Fin (dB * dC) ↦ (j : ℕ) < ℓ).card :=
  Finset.card_bij (fun p _ ↦ σ.symm p)
    (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_spectralChainSet_iff σ ℓ p).mp hp⟩)
    (fun _ _ _ _ h ↦ σ.symm.injective h)
    (fun j hj ↦ ⟨σ j, (mem_spectralChainSet_iff σ ℓ (σ j)).mpr
      (by simpa using (Finset.mem_filter.mp hj).2), by simp⟩)

/-- `prodSpectralEquiv x y` orders the products `x i * y j` in decreasing order. -/
theorem antitone_prodSpectralEquiv {dB dC : ℕ} (x : Fin dB → ℝ) (y : Fin dC → ℝ) :
    Antitone (fun t : Fin (dB * dC) ↦
      x (prodSpectralEquiv x y t).1 * y (prodSpectralEquiv x y t).2) := by
  let key : Fin (dB * dC) → ℝᵒᵈ ×ₗ (Fin dB ×ₗ Fin dC) := fun k ↦
    let p := finProdFinEquiv.symm k
    toLex (OrderDual.toDual (x p.1 * y p.2), toLex p)
  intro a b hab
  have hle := Tuple.monotone_sort key hab
  rw [Prod.Lex.le_iff] at hle
  exact hle.elim le_of_lt fun ⟨heq, _⟩ ↦ le_of_eq heq.symm

/-- For antitone nonnegative `x, y`, every prefix `spectralChainSet (prodSpectralEquiv x y) ℓ`
is downward closed in the product partial order on `Fin dB × Fin dC`. -/
theorem isLowerSet_spectralChainSet_prodSpectralEquiv {dB dC : ℕ}
    {x : Fin dB → ℝ} {y : Fin dC → ℝ}
    (hx : Antitone x) (hy : Antitone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ j, 0 ≤ y j) (ℓ : ℕ) :
    IsLowerSet (spectralChainSet (prodSpectralEquiv x y) ℓ : Set (Fin dB × Fin dC)) := by
  let key : Fin (dB * dC) → ℝᵒᵈ ×ₗ (Fin dB ×ₗ Fin dC) := fun k ↦
    let p := finProdFinEquiv.symm k
    toLex (OrderDual.toDual (x p.1 * y p.2), toLex p)
  have hkinj : Function.Injective key := fun k₁ k₂ hk ↦
    finProdFinEquiv.symm.injective (congrArg ofLex (congrArg (fun z ↦ (ofLex z).2) hk))
  have hstrict : StrictMono (key ∘ Tuple.sort key) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkinj.comp (Tuple.sort key).injective)
  intro p q hqp hp
  simp only [Finset.mem_coe, mem_spectralChainSet_iff] at hp ⊢
  have hprod : x p.1 * y p.2 ≤ x q.1 * y q.2 :=
    mul_le_mul (hx hqp.1) (hy hqp.2) (hy0 p.2) (hx0 q.1)
  have hkey : key (finProdFinEquiv q) ≤ key (finProdFinEquiv p) := by
    simp only [key, Equiv.symm_apply_apply, Prod.Lex.le_iff, ofLex_toLex]
    rcases lt_or_eq_of_le hprod with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq.symm, ?_⟩
      rcases lt_or_eq_of_le hqp.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, hqp.2⟩
  have hpeq : prodSpectralEquiv x y = (Tuple.sort key).trans finProdFinEquiv.symm := rfl
  have hidx : (prodSpectralEquiv x y).symm q ≤ (prodSpectralEquiv x y).symm p := by
    rw [← hstrict.le_iff_le]
    simpa only [hpeq, Equiv.symm_trans_apply, Equiv.symm_symm,
      Function.comp_apply, Equiv.apply_symm_apply] using hkey
  exact lt_of_le_of_lt hidx hp

/-- Existence of a downward-closed spectral ordering for any pair of PSD matrices `B, C`. -/
theorem exists_isLowerSet_prodSpectralEquiv {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) :
    ∃ σ : Fin (dB * dC) ≃ Fin dB × Fin dC,
      Antitone (fun t : Fin (dB * dC) ↦
        sortedEigenvalues hB.isHermitian (σ t).1 * sortedEigenvalues hC.isHermitian (σ t).2) ∧
      ∀ ℓ : ℕ, IsLowerSet (spectralChainSet σ ℓ : Set (Fin dB × Fin dC)) :=
  ⟨prodSpectralEquiv (sortedEigenvalues hB.isHermitian) (sortedEigenvalues hC.isHermitian),
    antitone_prodSpectralEquiv _ _,
    fun ℓ ↦ isLowerSet_spectralChainSet_prodSpectralEquiv
      (sortedEigenvalues_antitone hB.isHermitian) (sortedEigenvalues_antitone hC.isHermitian)
      (sortedEigenvalues_nonneg_of_posSemidef hB)
      (sortedEigenvalues_nonneg_of_posSemidef hC) ℓ⟩

/-- Transporting antitonicity of eigenvalue products across `alignmentMap`. -/
theorem antitone_mul_sortedEigenvalues_alignmentMap {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) {σ : Fin (dB * dC) ≃ Fin dB × Fin dC}
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2)) :
    Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues (isHermitian_alignmentMap B) (σ t).1 *
        sortedEigenvalues (isHermitian_alignmentMap C) (σ t).2) := fun _ _ hab ↦ by
  rw [sortedEigenvalues_alignmentMap hB, sortedEigenvalues_alignmentMap hC]; exact hσ hab

/-- Sorted eigenvalues of `(B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv` along any
antitone spectral ordering `σ`. -/
theorem sortedEigenvalues_reindex_kronecker {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.IsHermitian) (hC : C.IsHermitian) (σ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2)) :
    sortedEigenvalues (isHermitian_reindex_kronecker hB hC) =
      fun t : Fin (dB * dC) ↦ sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2 := by
  let VB := SpectralFlag.canonical hB
  let VC := SpectralFlag.canonical hC
  refine sortedEigenvalues_eq_of_orthonormal_eigenvectors (isHermitian_reindex_kronecker hB hC)
    ((orthonormal_vecKron VB.orthonormal VC.orthonormal).comp σ σ.injective) hσ fun t ↦ by
    simpa [Complex.ofReal_mul] using
      mulVec_reindex_kronecker_vecKron_of_eigenvector (VB.mulVec_eq (σ t).1) (VC.mulVec_eq (σ t).2)

/-- Tensor-product spectral flag on `(B ⊗ₖ C).reindex finProdFinEquiv finProdFinEquiv` induced
by flags `VB`, `VC` and an antitone ordering `σ`. -/
def tensorSpectralFlag {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    {hB : B.IsHermitian} {hC : C.IsHermitian}
    (VB : SpectralFlag hB) (VC : SpectralFlag hC) (σ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2)) :
    SpectralFlag (isHermitian_reindex_kronecker hB hC) where
  vec t := vecKron (VB.vec (σ t).1) (VC.vec (σ t).2)
  orthonormal := (orthonormal_vecKron VB.orthonormal VC.orthonormal).comp σ σ.injective
  mulVec_eq t := by
    rw [sortedEigenvalues_reindex_kronecker hB hC σ hσ]
    simpa [Complex.ofReal_mul] using
      mulVec_reindex_kronecker_vecKron_of_eigenvector (VB.mulVec_eq (σ t).1) (VC.mulVec_eq (σ t).2)

/-- Eigenvector sequence of `tensorSpectralFlag` along the ordering `σ`. -/
@[simp]
theorem tensorSpectralFlag_vec {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    {hB : B.IsHermitian} {hC : C.IsHermitian}
    (VB : SpectralFlag hB) (VC : SpectralFlag hC) (σ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2)) (t : Fin (dB * dC)) :
    (tensorSpectralFlag VB VC σ hσ).vec t = vecKron (VB.vec (σ t).1) (VC.vec (σ t).2) := by rfl

/-- The largest-`ℓ` eigenspace of `tensorSpectralFlag` equals `prodSpan VB.vec VC.vec Υ_ℓ`. -/
theorem topEigSpace_tensorSpectralFlag {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    {hB : B.IsHermitian} {hC : C.IsHermitian}
    (VB : SpectralFlag hB) (VC : SpectralFlag hC) (σ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB (σ t).1 * sortedEigenvalues hC (σ t).2)) (ℓ : ℕ) :
    topEigSpace (tensorSpectralFlag VB VC σ hσ) ℓ =
      prodSpan VB.vec VC.vec (spectralChainSet σ ℓ : Set (Fin dB × Fin dC)) := by
  rw [topEigSpace_def, prodSpan_def]; congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, mem_spectralChainSet_iff,
    tensorSpectralFlag_vec]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨σ t, by simpa using ht, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨σ.symm p, hp, by simp [h]⟩⟩

/-- Aligning both factors preserves the sorted spectrum of the reindexed Kronecker product. -/
theorem sortedEigenvalues_reindex_kronecker_alignmentMap {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) :
    sortedEigenvalues (isHermitian_reindex_kronecker
        (isHermitian_alignmentMap B) (isHermitian_alignmentMap C)) =
      sortedEigenvalues (isHermitian_reindex_kronecker hB.isHermitian hC.isHermitian) := by
  let σ := prodSpectralEquiv (sortedEigenvalues hB.isHermitian) (sortedEigenvalues hC.isHermitian)
  have hσ := antitone_prodSpectralEquiv
    (sortedEigenvalues hB.isHermitian) (sortedEigenvalues hC.isHermitian)
  have hσ' := antitone_mul_sortedEigenvalues_alignmentMap hB.isHermitian hC.isHermitian hσ
  rw [sortedEigenvalues_reindex_kronecker _ _ σ hσ',
    sortedEigenvalues_reindex_kronecker _ _ σ hσ]
  funext t
  rw [sortedEigenvalues_alignmentMap hB.isHermitian, sortedEigenvalues_alignmentMap hC.isHermitian]

/-- Top-`ℓ` projector of the aligned tensor spectral flag is the diagonal indicator of `Υ_ℓ`. -/
theorem topEigProj_tensorSpectralFlag_alignmentMap {dB dC : ℕ}
    {B : Matrix (Fin dB) (Fin dB) ℂ} {C : Matrix (Fin dC) (Fin dC) ℂ}
    {hB : B.IsHermitian} {hC : C.IsHermitian} (σ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues (isHermitian_alignmentMap B) (σ t).1 *
        sortedEigenvalues (isHermitian_alignmentMap C) (σ t).2)) (ℓ : ℕ) :
    topEigProj (tensorSpectralFlag (alignmentSpectralFlag hB) (alignmentSpectralFlag hC) σ hσ) ℓ =
      Matrix.diagonal fun k : Fin (dB * dC) ↦
        if finProdFinEquiv.symm k ∈ spectralChainSet σ ℓ then (1 : ℂ) else 0 := by
  ext a b; rw [topEigProj_def, Matrix.sum_apply, Matrix.diagonal_apply]
  have hterm : ∀ t : Fin (dB * dC),
      rankOneProj (tensorSpectralFlag (alignmentSpectralFlag hB) (alignmentSpectralFlag hC) σ hσ)
        t a b =
      if a = finProdFinEquiv (σ t) ∧ b = finProdFinEquiv (σ t) then 1 else 0 := fun t ↦ by
    rw [rankOneProj_apply, tensorSpectralFlag_vec, alignmentSpectralFlag_vec,
      alignmentSpectralFlag_vec, vecKron_basisFun]
    simp only [EuclideanSpace.basisFun_apply, PiLp.ofLp_single, Pi.single_apply]
    by_cases ha : a = finProdFinEquiv (σ t) <;> by_cases hb : b = finProdFinEquiv (σ t) <;>
      simp [ha, hb]
  simp_rw [hterm]
  by_cases hab : a = b
  · subst hab; simp only [and_self, ↓reduceIte]
    by_cases hmem : finProdFinEquiv.symm a ∈ spectralChainSet σ ℓ
    · simp only [hmem, ↓reduceIte]
      rw [Finset.sum_eq_single (σ.symm (finProdFinEquiv.symm a))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      · intro t _ hne
        have hne' : a ≠ finProdFinEquiv (σ t) := fun h ↦ hne <| by
          rw [h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp only [hne', ↓reduceIte]
      · exact fun hnot ↦ (hnot <| Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_spectralChainSet_iff σ ℓ _).mp hmem⟩).elim
    · simp only [hmem, ↓reduceIte]; refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : a ≠ finProdFinEquiv (σ t) := fun h ↦ hmem <| by
        rw [mem_spectralChainSet_iff, h]; simpa using (Finset.mem_filter.mp ht).2
      simp only [hne, ↓reduceIte]
  · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    have hnot : ¬ (a = finProdFinEquiv (σ t) ∧ b = finProdFinEquiv (σ t)) :=
      fun ⟨h1, h2⟩ ↦ hab (h1.trans h2.symm)
    simp only [hnot, ↓reduceIte]

end TensorSpectralOrder

/-! ### 3. Amir-Moéz Lemma, Orthogonal Tensor Products, and Alignment Bounds -/

section AmirMoezAndAlignment

/-- Flag intersection existence theorem underlying Amir-Moéz's lemma: given an increasing chain
`M` and a decreasing chain `N` of length `T` in a finite-dimensional vector space satisfying
`dim (M_t ∩ N_s) ≥ t - s + 1` for `s ≤ t`, there exists a `T`-dimensional subspace `W` with
`dim (W ∩ M_t) ≥ t + 1` and `dim (W ∩ N_t) ≥ T - t` for all `t`. -/
theorem exists_subspace_finrank_inf_ge {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] :
    ∀ (T : ℕ) (M N : Fin T → Submodule K E),
      Monotone M → Antitone N →
      (∀ s t : Fin T, s ≤ t → (t : ℕ) - (s : ℕ) + 1 ≤ Module.finrank K ↥(M t ⊓ N s)) →
      ∃ W : Submodule K E,
        Module.finrank K W = T ∧
        (∀ t : Fin T, (t : ℕ) + 1 ≤ Module.finrank K ↥(W ⊓ M t)) ∧
        (∀ t : Fin T, T - (t : ℕ) ≤ Module.finrank K ↥(W ⊓ N t))
  | 0, _, _, _, _, _ => ⟨⊥, by simp, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | k + 1, M, N, hM, hN, hdim => by
    obtain ⟨W', hW'rank, hW'M, hW'N⟩ := exists_subspace_finrank_inf_ge k
      (fun t ↦ M t.castSucc) (fun t ↦ N t.castSucc)
      (fun _ _ h ↦ hM (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun _ _ h ↦ hN (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun s t h ↦ hdim s.castSucc t.castSucc (Fin.castSucc_le_castSucc_iff.mpr h))
    have hW'leM : W' ≤ M (Fin.last k) := by
      cases k with
      | zero => rw [Submodule.finrank_eq_zero.mp hW'rank]; exact bot_le
      | succ m =>
        have heq : W' ⊓ M (Fin.last m).castSucc = W' :=
          Submodule.eq_of_le_of_finrank_le inf_le_left
            (by simpa [hW'rank] using hW'M (Fin.last m))
        exact (inf_eq_left.mp heq).trans (hM (Fin.le_last _))
    let S : Finset (Fin (k + 1)) :=
      Finset.univ.filter fun s : Fin (k + 1) ↦ Module.finrank K ↥(W' ⊓ N s) ≤ k - (s : ℕ)
    have h0mem : (0 : Fin (k + 1)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, Nat.sub_zero]
      exact (Submodule.finrank_mono inf_le_left).trans_eq hW'rank
    let s₀ : Fin (k + 1) := S.max' ⟨0, h0mem⟩
    have hs₀_le : Module.finrank K ↥(W' ⊓ N s₀) ≤ k - (s₀ : ℕ) :=
      (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0mem⟩)).2
    have hinf_eq : W' ⊓ (M (Fin.last k) ⊓ N s₀) = W' ⊓ N s₀ := by
      ext x; simp only [Submodule.mem_inf]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hW'leM h1, h3⟩⟩
    have hstrict : Module.finrank K ↥(W' ⊓ (M (Fin.last k) ⊓ N s₀)) <
        Module.finrank K ↥(M (Fin.last k) ⊓ N s₀) := by
      rw [hinf_eq]; have hdim_s₀ := hdim s₀ (Fin.last k) (Fin.le_last s₀)
      simp only [Fin.val_last] at hdim_s₀; omega
    obtain ⟨v, hvMN, hvnotW'⟩ : ∃ v ∈ M (Fin.last k) ⊓ N s₀, v ∉ W' := by
      by_contra h; push Not at h
      have hle : M (Fin.last k) ⊓ N s₀ ≤ W' := h
      rw [inf_eq_right.mpr hle] at hstrict; exact lt_irrefl _ hstrict
    have hv0 : v ≠ 0 := fun h0 ↦ hvnotW' (h0 ▸ W'.zero_mem)
    have hsup_rank : ∀ U : Submodule K E, U ≤ W' →
        Module.finrank K ↥(U ⊔ (K ∙ v)) = Module.finrank K U + 1 := fun U hU ↦ by
      have hdisj : U ⊓ (K ∙ v) = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        rcases Submodule.mem_inf.mp hx with ⟨hxU, hxv⟩
        rcases Submodule.mem_span_singleton.mp hxv with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exact absurd (hU (by simpa [smul_smul, inv_mul_cancel₀ hc] using U.smul_mem c⁻¹ hxU))
            hvnotW'
      have hgr := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ v)
      rwa [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hgr
    refine ⟨W' ⊔ (K ∙ v), by rw [hsup_rank W' le_rfl, hW'rank], fun t ↦ ?_, fun t ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun t' ↦
        (hW'M t').trans (Submodule.finrank_mono (inf_le_inf_right _ le_sup_left))) t
      have hWle : W' ⊔ (K ∙ v) ≤ M (Fin.last k) :=
        sup_le hW'leM (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvMN.1))
      rw [inf_eq_left.mpr hWle, hsup_rank W' le_rfl, hW'rank, Fin.val_last]
    · by_cases ht : s₀ < t
      · have hgt : k - (t : ℕ) < Module.finrank K ↥(W' ⊓ N t) := by
          simpa [S] using fun htS ↦ not_le_of_gt ht (Finset.le_max' S t htS)
        have hmono : Module.finrank K ↥(W' ⊓ N t) ≤ Module.finrank K ↥((W' ⊔ (K ∙ v)) ⊓ N t) :=
          Submodule.finrank_mono (inf_le_inf_right _ le_sup_left)
        have htk : (t : ℕ) ≤ k := Nat.le_of_lt_succ t.2
        omega
      · have hvNt : v ∈ N t := hN (le_of_not_gt ht) hvMN.2
        have hle : (W' ⊓ N t) ⊔ (K ∙ v) ≤ (W' ⊔ (K ∙ v)) ⊓ N t :=
          sup_le (inf_le_inf_right _ le_sup_left)
            (le_inf le_sup_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvNt)))
        have hrank_add : Module.finrank K ↥(W' ⊓ N t) + 1 ≤
            Module.finrank K ↥((W' ⊔ (K ∙ v)) ⊓ N t) := by
          rw [← hsup_rank (W' ⊓ N t) inf_le_left]; exact Submodule.finrank_mono hle
        revert hrank_add
        refine Fin.lastCases (fun h ↦ by simp only [Fin.val_last]; omega) (fun t' h ↦ ?_) t
        have hbase := hW'N t'; have htk' : (t' : ℕ) ≤ k := le_of_lt t'.2
        simp only [Fin.val_castSucc] at h ⊢; omega

/-- Gram-Schmidt along a flag: any `T`-dimensional subspace `W ≤ ℂ^d` satisfying
`dim (W ∩ M_t) ≥ t + 1` admits an orthonormal basis `(u_0, ..., u_{T-1})` with `u_t ∈ M_t`. -/
theorem exists_orthonormal_basis_of_flag {d T : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (hW : Module.finrank ℂ W = T)
    (M : Fin T → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (hM : ∀ t : Fin T, (t : ℕ) + 1 ≤ Module.finrank ℂ ↥(W ⊓ M t)) :
    ∃ u : Fin T → EuclideanSpace ℂ (Fin d),
      Orthonormal ℂ u ∧ Submodule.span ℂ (Set.range u) = W ∧ ∀ t : Fin T, u t ∈ M t := by
  have hbuild : ∀ n : ℕ, (hn : n ≤ T) → ∃ u : Fin n → EuclideanSpace ℂ (Fin d),
      Orthonormal ℂ u ∧ (∀ i : Fin n, u i ∈ W) ∧
      (∀ i : Fin n, u i ∈ M ⟨i.1, lt_of_lt_of_le i.2 hn⟩) := by
    intro n; induction n with
    | zero =>
      exact fun _ ↦ ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro hm; obtain ⟨u', hu'orth, hu'W, hu'M⟩ := ih (Nat.le_of_succ_le hm)
      let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range u')
      have hUrank : Module.finrank ℂ U = m := by
        rw [finrank_span_eq_card hu'orth.linearIndependent, Fintype.card_fin]
      have hUorth : Module.finrank ℂ U + Module.finrank ℂ Uᗮ = d := by
        simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal U
      let tm : Fin T := ⟨m, hm⟩
      have hlt : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) <
          Module.finrank ℂ ↥(W ⊓ M tm) + Module.finrank ℂ Uᗮ := by
        have hmt := hM tm; simp only [tm, finrank_euclideanSpace_fin] at hmt ⊢; omega
      obtain ⟨x, hx, hx0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.inf_ne_bot_of_finrank_lt hlt)
      rcases Submodule.mem_inf.mp hx with ⟨⟨hxW, hxM⟩, hxorth⟩
      let v : EuclideanSpace ℂ (Fin d) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hnv : ‖v‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      have hvorth : ∀ i : Fin m, ⟪u' i, v⟫_ℂ = 0 := fun i ↦
        (Submodule.mem_orthogonal U v).mp (Uᗮ.smul_mem _ hxorth) (u' i)
          (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨Fin.snoc u' v, ?_,
        fun i ↦ Fin.lastCases (by simpa using W.smul_mem _ hxW) (fun i' ↦ by simpa using hu'W i') i,
        fun i ↦ Fin.lastCases (by simpa [tm] using (M tm).smul_mem _ hxM)
          (fun i' ↦ by simpa using hu'M i') i⟩
      rw [orthonormal_iff_ite]; intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hnv]
      · have h0 : ⟪v, u' j'⟫_ℂ = 0 := by rw [← inner_conj_symm, hvorth j', map_zero]
        simp [(Fin.castSucc_ne_last j').symm, h0]
      · simp [Fin.castSucc_ne_last i', hvorth i']
      · simp [Fin.castSucc_inj, (orthonormal_iff_ite.mp hu'orth) i' j']
  obtain ⟨u, huorth, huW, huM⟩ := hbuild T le_rfl
  have hle : Submodule.span ℂ (Set.range u) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact huW i)
  have hspan_rank : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = T := by
    rw [finrank_span_eq_card huorth.linearIndependent, Fintype.card_fin]
  exact ⟨u, huorth, Submodule.eq_of_le_of_finrank_le hle (by omega), huM⟩

/-- Amir-Moéz subspace lemma: for any two orthonormal bases `f, g` of `ℂ^d` and any subset
`I ⊆ Fin d`, there exist orthonormal bases `f', g'` of a common subspace `W ≤ ℂ^d` indexed by
`I` such that `f' i ∈ span {f a | a ≤ i}` and `g' i ∈ span {g a | i ≤ a}`. -/
theorem amirMoez_exists_subspace {d : ℕ}
    {f g : Fin d → EuclideanSpace ℂ (Fin d)} (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g)
    (I : Finset (Fin d)) :
    ∃ (f' g' : I → EuclideanSpace ℂ (Fin d)),
      Orthonormal ℂ f' ∧ Orthonormal ℂ g' ∧
      Submodule.span ℂ (Set.range f') = Submodule.span ℂ (Set.range g') ∧
      (∀ i : I, f' i ∈ Submodule.span ℂ (f '' {a : Fin d | a ≤ i.1})) ∧
      (∀ i : I, g' i ∈ Submodule.span ℂ (g '' {a : Fin d | i.1 ≤ a})) := by
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let bf := orthonormalBasisOfOrthonormal hf
  let bg := orthonormalBasisOfOrthonormal hg
  let M : Fin I.card → Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun t ↦ bf.spanIndices {a : Fin d | a ≤ (e t).1}
  let N : Fin I.card → Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun t ↦ bg.spanIndices {a : Fin d | (e t).1 ≤ a}
  have hMmono : Monotone M := fun _ _ hst ↦
    bf.spanIndices_mono fun _ ha ↦ le_trans ha (Subtype.coe_le_coe.mpr (e.monotone hst))
  have hNanti : Antitone N := fun _ _ hst ↦
    bg.spanIndices_mono fun _ ha ↦ le_trans (Subtype.coe_le_coe.mpr (e.monotone hst)) ha
  have hdim : ∀ s t : Fin I.card, s ≤ t →
      (t : ℕ) - (s : ℕ) + 1 ≤ Module.finrank ℂ ↥(M t ⊓ N s) := fun s t hst ↦ by
    have hMdim : Module.finrank ℂ (M t) = ((e t).1 : ℕ) + 1 := by
      rw [show M t = bf.spanIndices ↑(Finset.Iic (e t).1) by
        simp only [M]; congr 1; ext a; simp, bf.finrank_spanIndices, Fin.card_Iic]
    have hNdim : Module.finrank ℂ (N s) = d - ((e s).1 : ℕ) := by
      rw [show N s = bg.spanIndices ↑(Finset.Ici (e s).1) by
        simp only [N]; congr 1; ext a; simp, bg.finrank_spanIndices, Fin.card_Ici]
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq (M t) (N s)
    rw [hMdim, hNdim] at hgr
    have hsup : Module.finrank ℂ ↥(M t ⊔ N s) ≤ d := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (M t ⊔ N s)
    have hstep : ∀ k : ℕ, ∀ (a : Fin I.card) (h : (a : ℕ) + k < I.card),
        ((e a).1 : ℕ) + k ≤ ((e ⟨a.1 + k, h⟩).1 : ℕ) := by
      intro k; induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a h; have h1 := ih a (Nat.lt_of_succ_lt h)
        have h2 : ((e ⟨a.1 + k, Nat.lt_of_succ_lt h⟩).1 : ℕ) < ((e ⟨a.1 + (k + 1), h⟩).1 : ℕ) :=
          e.strictMono (by simp [Fin.lt_def])
        omega
    have hs_add : (s : ℕ) + ((t : ℕ) - (s : ℕ)) < I.card := by
      have : (s : ℕ) ≤ (t : ℕ) := hst; have := t.2; omega
    have hgap := hstep ((t : ℕ) - (s : ℕ)) s hs_add
    rw [show (⟨(s : ℕ) + ((t : ℕ) - (s : ℕ)), hs_add⟩ : Fin I.card) = t from
      Fin.ext (Nat.add_sub_of_le hst)] at hgap
    have hse : ((e s).1 : ℕ) ≤ d := le_of_lt (e s).1.2
    omega
  obtain ⟨W, hWrank, hWM, hWN⟩ := exists_subspace_finrank_inf_ge I.card M N hMmono hNanti hdim
  obtain ⟨f₀, hf₀orth, hf₀span, hf₀M⟩ := exists_orthonormal_basis_of_flag W hWrank M hWM
  obtain ⟨g₀, hg₀orth, hg₀span, hg₀N⟩ := exists_orthonormal_basis_of_flag W hWrank
    (fun t ↦ N t.rev) fun t ↦ by
      have h := hWN t.rev; simp only [Fin.val_rev] at h; have := t.2; omega
  refine ⟨f₀ ∘ e.symm, g₀ ∘ (Fin.rev ∘ e.symm),
    hf₀orth.comp _ e.symm.injective, hg₀orth.comp _ (Fin.rev_injective.comp e.symm.injective),
    by rw [e.symm.surjective.range_comp f₀,
      (Fin.rev_surjective.comp e.symm.surjective).range_comp g₀, hf₀span, hg₀span],
    fun i ↦ ?_, fun i ↦ ?_⟩
  · have hEq : M (e.symm i) = Submodule.span ℂ (f '' {a : Fin d | a ≤ i.1}) := by
      simp only [M, OrderIso.apply_symm_apply, OrthonormalBasis.spanIndices_eq_span]
      congr 1; ext x; simp [bf]
    exact hEq ▸ hf₀M (e.symm i)
  · have hEq : N (e.symm i).rev.rev = Submodule.span ℂ (g '' {a : Fin d | i.1 ≤ a}) := by
      simp only [Fin.rev_rev, N, OrderIso.apply_symm_apply, OrthonormalBasis.spanIndices_eq_span]
      congr 1; ext x; simp [bg]
    exact hEq ▸ hg₀N (e.symm i).rev

/-- Orthogonal tensor-product dimension bound: for any two orthonormal bases `fB, gB` of `ℂ^{dB}`,
`fC, gC` of `ℂ^{dC}`, and downward-closed sets `Υ, Υ' ⊆ Fin dB × Fin dC`,
`|Υ \ Υ'| ≤ dim (F_Υ ∩ (G_{Υ'})ᗮ)`. -/
theorem orthogonal_tensor_products {dB dC : ℕ}
    {fB gB : Fin dB → EuclideanSpace ℂ (Fin dB)} {fC gC : Fin dC → EuclideanSpace ℂ (Fin dC)}
    (hfB : Orthonormal ℂ fB) (hgB : Orthonormal ℂ gB)
    (hfC : Orthonormal ℂ fC) (hgC : Orthonormal ℂ gC)
    {Υ Υ' : Finset (Fin dB × Fin dC)}
    (hΥ : IsLowerSet (Υ : Set (Fin dB × Fin dC)))
    (hΥ' : IsLowerSet (Υ' : Set (Fin dB × Fin dC))) :
    (Υ \ Υ').card ≤
      Module.finrank ℂ ↥(prodSpan fB fC (Υ : Set (Fin dB × Fin dC)) ⊓
        (prodSpan gB gC (Υ' : Set (Fin dB × Fin dC)))ᗮ) := by
  classical
  let Δ : Finset (Fin dB × Fin dC) := Υ \ Υ'
  have hdown_sub : (lowerClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) ⊆
      (Υ : Set (Fin dB × Fin dC)) := fun p hp ↦
    let ⟨q, hq, hpq⟩ := mem_lowerClosure.mp hp
    hΥ hpq (Finset.mem_sdiff.mp hq).1
  have hup_sub : (upperClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) ⊆
      (Υ' : Set (Fin dB × Fin dC))ᶜ := fun p hp hpΥ' ↦
    let ⟨q, hq, hqp⟩ := mem_upperClosure.mp hp
    (Finset.mem_sdiff.mp hq).2 (hΥ' hqp hpΥ')
  have hinter_eq : (lowerClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) ∩
      (upperClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) =
      (Δ : Set (Fin dB × Fin dC)) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lowerClosure, mem_upperClosure]
    exact ⟨fun ⟨⟨_, hq₁, hpq₁⟩, ⟨_, hq₂, hq₂p⟩⟩ ↦
      Finset.mem_sdiff.mpr ⟨hΥ hpq₁ (Finset.mem_sdiff.mp hq₁).1,
        fun hpΥ' ↦ (Finset.mem_sdiff.mp hq₂).2 (hΥ' hq₂p hpΥ')⟩,
      fun hp ↦ ⟨⟨p, hp, le_rfl⟩, ⟨p, hp, le_rfl⟩⟩⟩
  let Δ₁ : Finset (Fin dB) := Δ.image Prod.fst
  let Δ₂ : Finset (Fin dC) := Δ.image Prod.snd
  have hprod_sub : ∀ p ∈ Δ₁ ×ˢ Δ₂,
      p ∈ (lowerClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) ∨
      p ∈ (upperClosure (Δ : Set (Fin dB × Fin dC)) : Set (Fin dB × Fin dC)) := fun p hp ↦ by
    rcases Finset.mem_image.mp (Finset.mem_product.mp hp).1 with ⟨q, hqΔ, hq1⟩
    by_cases h2 : p.2 ≤ q.2
    · exact Or.inl (mem_lowerClosure.mpr ⟨q, hqΔ, ⟨le_of_eq hq1.symm, h2⟩⟩)
    · exact Or.inr (mem_upperClosure.mpr ⟨q, hqΔ, ⟨le_of_eq hq1, le_of_not_ge h2⟩⟩)
  have hΔ_sub_prod : Δ ⊆ Δ₁ ×ˢ Δ₂ := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  obtain ⟨fB', gB', hfB', hgB', hWB, hfB'mem, hgB'mem⟩ := amirMoez_exists_subspace hfB hgB Δ₁
  obtain ⟨fC', gC', hfC', hgC', hWC, hfC'mem, hgC'mem⟩ := amirMoez_exists_subspace hfC hgC Δ₂
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (dB * dC))) := prodSpan fB' fC' Set.univ
  have hW_eq : W = prodSpan gB' gC' Set.univ := prodSpan_univ_eq_of_span_eq hWB hWC
  have hW_dim : Module.finrank ℂ W = (Δ₁ ×ˢ Δ₂).card := by
    have h2 := finrank_prodSpan_of_orthonormal hfB' hfC' (Finset.univ : Finset (Δ₁ × Δ₂))
    rw [Finset.coe_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, ← Finset.card_product] at h2
    exact h2
  have hsub_card : ∀ P : Fin dB × Fin dC → Prop,
      (Finset.univ.filter fun p : Δ₁ × Δ₂ ↦ P (p.1.1, p.2.1)).card =
        ((Δ₁ ×ˢ Δ₂).filter P).card := fun P ↦
    Finset.card_bij (fun p _ ↦ (p.1.1, p.2.1))
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨p.1.2, p.2.2⟩, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))
      (fun p hp ↦ let ⟨hprod, hmem⟩ := Finset.mem_filter.mp hp
        let ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
        ⟨(⟨p.1, hp1⟩, ⟨p.2, hp2⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, rfl⟩)
  let L : Set (Fin dB × Fin dC) := lowerClosure (Δ : Set (Fin dB × Fin dC))
  let U : Set (Fin dB × Fin dC) := upperClosure (Δ : Set (Fin dB × Fin dC))
  let F := prodSpan fB fC L
  let G := prodSpan gB gC U
  let A : Finset (Fin dB × Fin dC) := (Δ₁ ×ˢ Δ₂).filter (· ∈ L)
  let B : Finset (Fin dB × Fin dC) := (Δ₁ ×ˢ Δ₂).filter (· ∈ U)
  let A' : Finset (Δ₁ × Δ₂) := Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ L
  let B' : Finset (Δ₁ × Δ₂) := Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ U
  have hFdim : A.card ≤ Module.finrank ℂ ↥(F ⊓ W) := by
    rw [← hsub_card, ← finrank_prodSpan_of_orthonormal hfB' hfC' A']
    refine Submodule.finrank_mono (by
      rw [prodSpan_def, Submodule.span_le]; rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      refine ⟨prodSpan_mono fB fC ?_ (vecKron_mem_prodSpan_of_mem_span (hfB'mem i) (hfC'mem j)),
        vecKron_mem_prodSpan fB' fC' (Set.mem_univ _)⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      rcases mem_lowerClosure.mp (Finset.mem_filter.mp hij).2 with ⟨q, hqΔ, hqle⟩
      exact mem_lowerClosure.mpr ⟨q, hqΔ, ⟨ha.trans hqle.1, hb.trans hqle.2⟩⟩)
  have hGdim : B.card ≤ Module.finrank ℂ ↥(G ⊓ W) := by
    rw [← hsub_card, ← finrank_prodSpan_of_orthonormal hgB' hgC' B']
    refine Submodule.finrank_mono (by
      rw [prodSpan_def, Submodule.span_le]; rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      refine ⟨prodSpan_mono gB gC ?_ (vecKron_mem_prodSpan_of_mem_span (hgB'mem i) (hgC'mem j)),
        hW_eq ▸ vecKron_mem_prodSpan gB' gC' (Set.mem_univ _)⟩
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      rcases mem_upperClosure.mp (Finset.mem_filter.mp hij).2 with ⟨q, hqΔ, hqle⟩
      exact mem_upperClosure.mpr ⟨q, hqΔ, ⟨hqle.1.trans ha, hqle.2.trans hb⟩⟩)
  have hAB_union : A ∪ B = Δ₁ ×ˢ Δ₂ := by
    ext p; simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hp ↦ (hprod_sub p hp).imp (⟨hp, ·⟩) (⟨hp, ·⟩)⟩
  have hAB_inter : A ∩ B = Δ := by
    ext p; simp only [A, B, Finset.mem_inter, Finset.mem_filter]
    refine ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ?_, fun hp ↦ ?_⟩
    · have : p ∈ L ∩ U := ⟨h1, h2⟩
      rwa [hinter_eq] at this
    · have h12 : p ∈ L ∩ U := hinter_eq.symm ▸ hp
      exact ⟨⟨hΔ_sub_prod hp, h12.1⟩, ⟨hΔ_sub_prod hp, h12.2⟩⟩
  have hie : A.card + B.card = (Δ₁ ×ˢ Δ₂).card + Δ.card := by
    rw [← hAB_union, ← hAB_inter, Finset.card_union_add_card_inter]
  have hgr := Submodule.finrank_sup_add_finrank_inf_eq (F ⊓ W) (G ⊓ W)
  have hsup_dim : Module.finrank ℂ ↥((F ⊓ W) ⊔ (G ⊓ W)) ≤ (Δ₁ ×ˢ Δ₂).card :=
    (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans_eq hW_dim
  have hinf_dim : Module.finrank ℂ ↥((F ⊓ W) ⊓ (G ⊓ W)) ≤
      Module.finrank ℂ ↥(prodSpan fB fC (Υ : Set _) ⊓ (prodSpan gB gC (Υ' : Set _))ᗮ) := by
    refine Submodule.finrank_mono ((le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans inf_le_left)).trans ?_)
    rw [orthogonal_prodSpan_of_orthonormal hgB hgC]
    exact inf_le_inf (prodSpan_mono fB fC hdown_sub) (prodSpan_mono gB gC hup_sub)
  change Δ.card ≤ _; omega

/-- Ky Fan sum of a sum of two standard-basis diagonal projectors indexed by `Υ₁, Υ₂`. -/
private theorem opKyFanSum_sum_diagonal_indicators {dB dC : ℕ} (Υ₁ Υ₂ : Finset (Fin dB × Fin dC))
    (hD : (Matrix.diagonal fun k : Fin (dB * dC) ↦
      (((if finProdFinEquiv.symm k ∈ Υ₁ then (1 : ℝ) else 0) +
        (if finProdFinEquiv.symm k ∈ Υ₂ then (1 : ℝ) else 0) : ℝ) : ℂ)).IsHermitian) (k : ℕ) :
    opKyFanSum k hD = (min k (Υ₁ ∩ Υ₂).card : ℝ) + (min k (Υ₁ ∪ Υ₂).card : ℝ) := by
  classical
  let d := dB * dC
  let μ : Fin d → ℝ := fun j ↦ (if finProdFinEquiv.symm j ∈ Υ₁ then (1 : ℝ) else 0) +
    (if finProdFinEquiv.symm j ∈ Υ₂ then (1 : ℝ) else 0)
  let P₁ : Finset (Fin d) := Finset.univ.filter fun j ↦ finProdFinEquiv.symm j ∈ Υ₁
  let P₂ : Finset (Fin d) := Finset.univ.filter fun j ↦ finProdFinEquiv.symm j ∈ Υ₂
  have hcard_map : ∀ T : Finset (Fin dB × Fin dC),
      (Finset.univ.filter fun j : Fin d ↦ finProdFinEquiv.symm j ∈ T).card = T.card := fun T ↦
    Finset.card_bij (fun j _ ↦ finProdFinEquiv.symm j)
      (fun _ hj ↦ (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
      (fun p hp ↦ ⟨finProdFinEquiv p,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp⟩, by simp⟩)
  have hPinter : (P₁ ∩ P₂).card = (Υ₁ ∩ Υ₂).card := by
    rw [← hcard_map (Υ₁ ∩ Υ₂)]; congr 1; ext j; simp [P₁, P₂]
  have hPunion : (P₁ ∪ P₂).card = (Υ₁ ∪ Υ₂).card := by
    rw [← hcard_map (Υ₁ ∪ Υ₂)]; congr 1; ext j; simp [P₁, P₂]
  have hsum_set : ∀ S : Finset (Fin d),
      ∑ j ∈ S, μ j = ((S ∩ (P₁ ∩ P₂)).card : ℝ) + ((S ∩ (P₁ ∪ P₂)).card : ℝ) := fun S ↦ by
    have hind : ∀ (Υ : Finset (Fin dB × Fin dC)),
        ∑ j ∈ S, (if finProdFinEquiv.symm j ∈ Υ then (1 : ℝ) else 0) =
          ((S ∩ Finset.univ.filter fun j ↦ finProdFinEquiv.symm j ∈ Υ).card : ℝ) := fun Υ ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext j; simp
    have hie : (S ∩ P₁).card + (S ∩ P₂).card = (S ∩ (P₁ ∩ P₂)).card + (S ∩ (P₁ ∪ P₂)).card := by
      rw [← Finset.card_union_add_card_inter, add_comm]; congr 1 <;> (congr 1; ext x; simp; tauto)
    simp only [μ, Finset.sum_add_distrib, hind Υ₁, hind Υ₂]; exact_mod_cast hie
  rw [opKyFanSum_eq_kyFanSum, sortedEigenvalues_diagonal μ hD, kyFanSum_def,
    TauCeti.decSort_decSort, ← kyFanSum_def]
  by_cases hk : k ≤ d
  · refine le_antisymm ?_ ?_
    · rw [kyFanSum_eq_sum_fin hk]; obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort μ; rw [hτ]
      let S : Finset (Fin d) := Finset.univ.image fun j : Fin k ↦ τ (Fin.castLE hk j)
      have hinj : Function.Injective (fun j : Fin k ↦ τ (Fin.castLE hk j)) := fun a b h ↦
        Fin.ext (by simpa using congrArg Fin.val (τ.injective h))
      have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hinj]; simp
      rw [show (∑ j : Fin k, (μ ∘ τ) (Fin.castLE hk j)) = ∑ j ∈ S, μ j from
        (Finset.sum_image (fun _ _ _ _ h ↦ hinj h)).symm, hsum_set S]
      have h1 : (S ∩ (P₁ ∩ P₂)).card ≤ min k (Υ₁ ∩ Υ₂).card := by
        rw [← hScard, ← hPinter]; exact le_min (Finset.card_le_card Finset.inter_subset_left)
          (Finset.card_le_card Finset.inter_subset_right)
      have h2 : (S ∩ (P₁ ∪ P₂)).card ≤ min k (Υ₁ ∪ Υ₂).card := by
        rw [← hScard, ← hPunion]; exact le_min (Finset.card_le_card Finset.inter_subset_left)
          (Finset.card_le_card Finset.inter_subset_right)
      exact_mod_cast add_le_add h1 h2
    · have hsub : P₁ ∩ P₂ ⊆ P₁ ∪ P₂ := Finset.inter_subset_left.trans Finset.subset_union_left
      have hcard_le : (P₁ ∩ P₂).card ≤ (P₁ ∪ P₂).card := Finset.card_le_card hsub
      have hex : ∃ S : Finset (Fin d), S.card = k ∧ (S ∩ (P₁ ∩ P₂)).card = min k (P₁ ∩ P₂).card ∧
          (S ∩ (P₁ ∪ P₂)).card = min k (P₁ ∪ P₂).card := by
        by_cases h1 : k ≤ (P₁ ∩ P₂).card
        · obtain ⟨S, hSP, hSc⟩ := Finset.exists_subset_card_eq h1
          exact ⟨S, hSc, by rw [Finset.inter_eq_left.mpr hSP, hSc, min_eq_left h1],
            by rw [Finset.inter_eq_left.mpr (hSP.trans hsub), hSc, min_eq_left (h1.trans hcard_le)]⟩
        · by_cases h2 : k ≤ (P₁ ∪ P₂).card
          · have hdiff : k - (P₁ ∩ P₂).card ≤ ((P₁ ∪ P₂) \ (P₁ ∩ P₂)).card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega
            obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hdiff
            have hdisj : Disjoint (P₁ ∩ P₂) T :=
              Finset.disjoint_right.mpr fun x hxT hxI ↦ (Finset.mem_sdiff.mp (hTsub hxT)).2 hxI
            refine ⟨(P₁ ∩ P₂) ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hTc]; omega, ?_, ?_⟩
            · rw [show ((P₁ ∩ P₂) ∪ T) ∩ (P₁ ∩ P₂) = P₁ ∩ P₂ by ext; simp,
                min_eq_right (le_of_not_ge h1)]
            · rw [Finset.inter_eq_left.mpr
                (Finset.union_subset hsub (hTsub.trans Finset.sdiff_subset)),
                Finset.card_union_of_disjoint hdisj, hTc, min_eq_left h2]; omega
          · have hdiff : k - (P₁ ∪ P₂).card ≤ (P₁ ∪ P₂)ᶜ.card := by
              rw [Finset.card_compl, Fintype.card_fin]; omega
            obtain ⟨T, hTsub, hTc⟩ := Finset.exists_subset_card_eq hdiff
            have hdisj : Disjoint (P₁ ∪ P₂) T :=
              Finset.disjoint_right.mpr fun x hxT ↦ Finset.mem_compl.mp (hTsub hxT)
            exact ⟨(P₁ ∪ P₂) ∪ T, by rw [Finset.card_union_of_disjoint hdisj, hTc]; omega,
              by rw [Finset.inter_eq_right.mpr (hsub.trans Finset.subset_union_left),
                min_eq_right (hcard_le.trans (le_of_not_ge h2))],
              by rw [Finset.inter_eq_right.mpr Finset.subset_union_left,
                min_eq_right (le_of_not_ge h2)]⟩
      obtain ⟨S, hSc, hSi, hSu⟩ := hex
      have hle := TauCeti.sum_le_prefixSum_decSort μ S
      rwa [hSc, ← kyFanSum_eq_prefixSum, hsum_set S, hSi, hSu, hPinter, hPunion,
        Nat.cast_min, Nat.cast_min] at hle
  · have hge : d ≤ k := Nat.le_of_not_le hk
    rw [kyFanSum_eq_sum_of_le hge, hsum_set Finset.univ]
    have h1 : ((Υ₁ ∩ Υ₂).card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_trans (by simpa [d] using Finset.card_le_univ (Υ₁ ∩ Υ₂)) hge)
    have h2 : ((Υ₁ ∪ Υ₂).card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr (le_trans (by simpa [d] using Finset.card_le_univ (Υ₁ ∪ Υ₂)) hge)
    simp [hPinter, hPunion, min_eq_right h1, min_eq_right h2]

/-- Spectral majorization of projector sums for tensor products against their aligned
counterparts along downward-closed spectral chains. -/
theorem isMatrixMajorizedBy_sum_topEigProj_tensor {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian} {hC₁ : C₁.IsHermitian} {hC₂ : C₂.IsHermitian}
    (VB₁ : SpectralFlag hB₁) (VC₁ : SpectralFlag hC₁)
    (VB₂ : SpectralFlag hB₂) (VC₂ : SpectralFlag hC₂)
    (σ₁ σ₂ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ₁ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB₁ (σ₁ t).1 * sortedEigenvalues hC₁ (σ₁ t).2))
    (hσ₂ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB₂ (σ₂ t).1 * sortedEigenvalues hC₂ (σ₂ t).2))
    (hdc₁ : ∀ ℓ : ℕ, IsLowerSet (spectralChainSet σ₁ ℓ : Set (Fin dB × Fin dC)))
    (hdc₂ : ∀ ℓ : ℕ, IsLowerSet (spectralChainSet σ₂ ℓ : Set (Fin dB × Fin dC)))
    (ℓ₁ ℓ₂ : ℕ) :
    IsMatrixMajorizedBy
      (topEigProj (tensorSpectralFlag VB₁ VC₁ σ₁ hσ₁) ℓ₁ +
        topEigProj (tensorSpectralFlag VB₂ VC₂ σ₂ hσ₂) ℓ₂)
      (topEigProj (tensorSpectralFlag (alignmentSpectralFlag hB₁)
          (alignmentSpectralFlag hC₁) σ₁
          (antitone_mul_sortedEigenvalues_alignmentMap hB₁ hC₁ hσ₁)) ℓ₁ +
        topEigProj (tensorSpectralFlag (alignmentSpectralFlag hB₂)
          (alignmentSpectralFlag hC₂) σ₂
          (antitone_mul_sortedEigenvalues_alignmentMap hB₂ hC₂ hσ₂)) ℓ₂) := by
  classical
  let d := dB * dC
  let V₁ := tensorSpectralFlag VB₁ VC₁ σ₁ hσ₁
  let V₂ := tensorSpectralFlag VB₂ VC₂ σ₂ hσ₂
  let V₁' := tensorSpectralFlag (alignmentSpectralFlag hB₁) (alignmentSpectralFlag hC₁) σ₁
    (antitone_mul_sortedEigenvalues_alignmentMap hB₁ hC₁ hσ₁)
  let V₂' := tensorSpectralFlag (alignmentSpectralFlag hB₂) (alignmentSpectralFlag hC₂) σ₂
    (antitone_mul_sortedEigenvalues_alignmentMap hB₂ hC₂ hσ₂)
  let A := topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂
  let A_rhs := topEigProj V₁' ℓ₁ + topEigProj V₂' ℓ₂
  have hA : A.IsHermitian := (isHermitian_topEigProj V₁ ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
  have hArhs : A_rhs.IsHermitian :=
    (isHermitian_topEigProj V₁' ℓ₁).add (isHermitian_topEigProj V₂' ℓ₂)
  let Υ₁ := spectralChainSet σ₁ ℓ₁
  let Υ₂ := spectralChainSet σ₂ ℓ₂
  have hArhs_eq : A_rhs = Matrix.diagonal fun k : Fin d ↦
      (((if finProdFinEquiv.symm k ∈ Υ₁ then (1 : ℝ) else 0) +
        (if finProdFinEquiv.symm k ∈ Υ₂ then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    simp only [A_rhs, V₁', V₂', topEigProj_tensorSpectralFlag_alignmentMap, Υ₁, Υ₂]
    ext a b; by_cases hab : a = b
    · subst hab; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.ofReal_add]
      split_ifs <;> simp
    · simp [hab]
  have hArhs_kyFan : ∀ k : ℕ, opKyFanSum k hArhs =
      (min k (Υ₁ ∩ Υ₂).card : ℝ) + (min k (Υ₁ ∪ Υ₂).card : ℝ) := fun k ↦ by
    have hD : (Matrix.diagonal fun j : Fin d ↦
        (((if finProdFinEquiv.symm j ∈ Υ₁ then (1 : ℝ) else 0) +
          (if finProdFinEquiv.symm j ∈ Υ₂ then (1 : ℝ) else 0) : ℝ) : ℂ)).IsHermitian :=
      hArhs_eq ▸ hArhs
    have hcongr : opKyFanSum k hArhs = opKyFanSum k hD := by congr 1
    rw [hcongr, opKyFanSum_sum_diagonal_indicators Υ₁ Υ₂ hD k]
  let U₁ : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := topEigSpace V₁ ℓ₁ ⊓ (topEigSpace V₂ ℓ₂)ᗮ
  let U₂ : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := topEigSpace V₂ ℓ₂ ⊓ (topEigSpace V₁ ℓ₁)ᗮ
  let E₁ : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := U₁ ⊔ U₂
  have hU₁_dim : (Υ₁ \ Υ₂).card ≤ Module.finrank ℂ U₁ := by
    change (Υ₁ \ Υ₂).card ≤ Module.finrank ℂ ↥(topEigSpace V₁ ℓ₁ ⊓ (topEigSpace V₂ ℓ₂)ᗮ)
    rw [topEigSpace_tensorSpectralFlag, topEigSpace_tensorSpectralFlag]
    exact orthogonal_tensor_products VB₁.orthonormal VB₂.orthonormal
      VC₁.orthonormal VC₂.orthonormal (hdc₁ ℓ₁) (hdc₂ ℓ₂)
  have hU₂_dim : (Υ₂ \ Υ₁).card ≤ Module.finrank ℂ U₂ := by
    change (Υ₂ \ Υ₁).card ≤ Module.finrank ℂ ↥(topEigSpace V₂ ℓ₂ ⊓ (topEigSpace V₁ ℓ₁)ᗮ)
    rw [topEigSpace_tensorSpectralFlag, topEigSpace_tensorSpectralFlag]
    exact orthogonal_tensor_products VB₂.orthonormal VB₁.orthonormal
      VC₂.orthonormal VC₁.orthonormal (hdc₂ ℓ₂) (hdc₁ ℓ₁)
  have hE₁_dim : (Υ₁ \ Υ₂).card + (Υ₂ \ Υ₁).card ≤ Module.finrank ℂ E₁ := by
    have hdisj : U₁ ⊓ U₂ = ⊥ := by
      rw [eq_bot_iff]; intro u hu
      rcases Submodule.mem_inf.mp hu with ⟨⟨hu1, _⟩, ⟨_, hu1p⟩⟩
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hu1p u hu1)
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq U₁ U₂
    rw [hdisj, finrank_bot, add_zero] at hgr
    change (Υ₁ \ Υ₂).card + (Υ₂ \ Υ₁).card ≤ Module.finrank ℂ ↥(U₁ ⊔ U₂); omega
  have hA_on_E₁ : ∀ u ∈ E₁, A.toEuclideanLin u = u := by
    intro u hu; rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have h1 : A *ᵥ u₁.ofLp = u₁.ofLp := by
      dsimp only [A]; rw [Matrix.add_mulVec, mulVec_topEigProj_of_mem V₁ ℓ₁ hu₁.1,
        mulVec_topEigProj_of_mem_orthogonal V₂ ℓ₂ hu₁.2, add_zero]
    have h2 : A *ᵥ u₂.ofLp = u₂.ofLp := by
      dsimp only [A]; rw [Matrix.add_mulVec, mulVec_topEigProj_of_mem_orthogonal V₁ ℓ₁ hu₂.2,
        mulVec_topEigProj_of_mem V₂ ℓ₂ hu₂.1, zero_add]
    apply PiLp.ext; intro i
    simpa [Matrix.toLpLin_apply] using congrFun (by rw [Matrix.mulVec_add, h1, h2] :
      A *ᵥ (u₁.ofLp + u₂.ofLp) = u₁.ofLp + u₂.ofLp) i
  have hT_symm : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hT_inv : ∀ y ∈ E₁ᗮ, A.toEuclideanLin y ∈ E₁ᗮ := fun y hy ↦
    (Submodule.mem_orthogonal E₁ _).mpr fun x hx ↦ by
      rw [← hT_symm x y, hA_on_E₁ x hx]; exact (Submodule.mem_orthogonal E₁ y).mp hy x hx
  let Tperp : E₁ᗮ →ₗ[ℂ] E₁ᗮ := A.toEuclideanLin.restrict hT_inv
  have hTperp_symm : Tperp.IsSymmetric := fun x y ↦ hT_symm x.1 y.1
  let r := Module.finrank ℂ E₁
  let s := Module.finrank ℂ E₁ᗮ
  have hs_rank : Module.finrank ℂ E₁ᗮ = s := rfl
  have hrs : r + s = d := by
    simpa [r, s, finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal E₁
  let b₁ : OrthonormalBasis (Fin r) ℂ E₁ := stdOrthonormalBasis ℂ E₁
  let b₂ : OrthonormalBasis (Fin s) ℂ E₁ᗮ := hTperp_symm.eigenvectorBasis hs_rank
  let μ₂ : Fin s → ℝ := hTperp_symm.eigenvalues hs_rank
  let eSum : Fin d ≃ Fin r ⊕ Fin s := (finCongr hrs.symm).trans finSumFinEquiv.symm
  let w : Fin d → EuclideanSpace ℂ (Fin d) := fun i ↦
    Sum.elim (fun a ↦ (b₁ a : EuclideanSpace ℂ (Fin d)))
      (fun b ↦ (b₂ b : EuclideanSpace ℂ (Fin d))) (eSum i)
  let ν : Fin d → ℝ := fun i ↦ Sum.elim (fun _ ↦ (1 : ℝ)) μ₂ (eSum i)
  have hw_orth : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro i j
    cases hi : eSum i with
    | inl a =>
      cases hj : eSum j with
      | inl a' =>
        have hEq : (i = j) ↔ (a = a') := ⟨fun h ↦ Sum.inl.inj (hi.symm.trans (h ▸ hj)),
          fun h ↦ eSum.injective (hi.trans (h ▸ hj.symm))⟩
        simpa [w, hi, hj, hEq] using (orthonormal_iff_ite.mp b₁.orthonormal) a a'
      | inr b =>
        have hne : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj
        simp [w, hi, hj, hne, (Submodule.mem_orthogonal E₁ _).mp (b₂ b).2 _ (b₁ a).2]
    | inr b =>
      cases hj : eSum j with
      | inl a =>
        have hne : i ≠ j := by rintro rfl; rw [hi] at hj; cases hj
        simp [w, hi, hj, hne, (Submodule.mem_orthogonal' E₁ _).mp (b₂ b).2 _ (b₁ a).2]
      | inr b' =>
        have hEq : (i = j) ↔ (b = b') := ⟨fun h ↦ Sum.inr.inj (hi.symm.trans (h ▸ hj)),
          fun h ↦ eSum.injective (hi.trans (h ▸ hj.symm))⟩
        simpa [w, hi, hj, hEq] using (orthonormal_iff_ite.mp b₂.orthonormal) b b'
  have hw_eig : ∀ i : Fin d, A *ᵥ (w i).ofLp = (ν i : ℂ) • (w i).ofLp := fun i ↦ by
    cases hi : eSum i with
    | inl a =>
      have h1 := hA_on_E₁ (b₁ a : EuclideanSpace ℂ (Fin d)) (b₁ a).2
      ext k; simpa [w, ν, hi, Matrix.toLpLin_apply] using congrFun (congrArg WithLp.ofLp h1) k
    | inr b =>
      ext k; have h2 : Tperp (b₂ b) = (μ₂ b : ℝ) • b₂ b :=
        hTperp_symm.apply_eigenvectorBasis hs_rank b
      simpa [d, Tperp, w, ν, hi, Matrix.toLpLin_apply, Complex.real_smul] using
        congrArg (fun x : E₁ᗮ ↦ x.1.ofLp k) h2
  have hν_bounds : ∀ i : Fin d, 0 ≤ ν i ∧ ν i ≤ 2 := fun i ↦ by
    have hlin : A.toEuclideanLin (w i) = (ν i : ℂ) • w i := by
      apply PiLp.ext; intro k; simpa [Matrix.toLpLin_apply] using congrFun (hw_eig i) k
    have hre : RCLike.re ⟪A.toEuclideanLin (w i), w i⟫_ℂ = ν i := by
      rw [hlin, inner_smul_left, inner_self_eq_norm_sq_to_K, hw_orth.1 i]; simp
    have hb1 := re_inner_topEigProj_bounds V₁ ℓ₁ (w i)
    have hb2 := re_inner_topEigProj_bounds V₂ ℓ₂ (w i)
    have hnorm : ‖w i‖ ^ 2 = 1 := by rw [hw_orth.1 i]; ring
    have hadd : RCLike.re ⟪A.toEuclideanLin (w i), w i⟫_ℂ =
        RCLike.re ⟪(topEigProj V₁ ℓ₁).toEuclideanLin (w i), w i⟫_ℂ +
          RCLike.re ⟪(topEigProj V₂ ℓ₂).toEuclideanLin (w i), w i⟫_ℂ := by
      simp [A, map_add, inner_add_left]
    rw [← hre, hadd]; constructor <;> linarith
  have hν_spec : sortedEigenvalues hA = TauCeti.decSort ν :=
    sortedEigenvalues_eq_decSort_of_orthonormal_eigenvectors hA hw_orth hw_eig
  let m₂ : ℕ := (Υ₁ ∩ Υ₂).card
  let m₁ : ℕ := (Υ₁ \ Υ₂).card + (Υ₂ \ Υ₁).card
  have hm_union : m₂ + m₁ = (Υ₁ ∪ Υ₂).card := by
    have := Finset.card_union_add_card_inter Υ₁ Υ₂; have := Finset.card_inter_add_card_sdiff Υ₁ Υ₂
    have h3 := Finset.card_inter_add_card_sdiff Υ₂ Υ₁; rw [Finset.inter_comm] at h3; omega
  have hsum_ν : ∑ i : Fin d, ν i = 2 * (m₂ : ℝ) + (m₁ : ℝ) := by
    rw [← TauCeti.sum_decSort ν, ← hν_spec, sum_sortedEigenvalues_eq_re_trace hA]
    simp only [A, Matrix.trace_add, map_add, re_trace_topEigProj,
      ← card_spectralChainSet σ₁ ℓ₁, ← card_spectralChainSet σ₂ ℓ₂]
    have := Finset.card_inter_add_card_sdiff Υ₁ Υ₂
    have h2 := Finset.card_inter_add_card_sdiff Υ₂ Υ₁; rw [Finset.inter_comm] at h2
    exact_mod_cast (by omega : Υ₁.card + Υ₂.card = 2 * m₂ + m₁)
  let I₁ : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < m₁
  have hI₁_val : ∀ i ∈ I₁, ν i = 1 := fun i hi ↦ by
    have hir : (i : ℕ) < r := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hE₁_dim
    have hcast : Fin.cast hrs.symm i = Fin.castAdd s ⟨i.1, hir⟩ := Fin.ext rfl
    have he : eSum i = Sum.inl ⟨i.1, hir⟩ := by
      simp only [eSum, Equiv.trans_apply, finCongr_apply, hcast, finSumFinEquiv_symm_apply_castAdd]
    simp [ν, he]
  have hI₁_card : I₁.card = m₁ := by
    have hm₁_le_d : m₁ ≤ d := by omega
    simpa using (Finset.card_bij (fun (a : Fin m₁) _ ↦ Fin.castLE hm₁_le_d a)
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm
  have hsum_I₂ : ∑ i ∈ I₁ᶜ, ν i = 2 * (m₂ : ℝ) := by
    have := Finset.sum_add_sum_compl I₁ ν
    have : ∑ i ∈ I₁, ν i = (m₁ : ℝ) := by
      rw [Finset.sum_congr rfl hI₁_val, Finset.sum_const, nsmul_eq_mul, mul_one, hI₁_card]
    linarith
  rw [isMatrixMajorizedBy_iff_kyFanSum hA hArhs]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [hArhs_kyFan k, opKyFanSum_eq_kyFanSum, hν_spec, kyFanSum_eq_sum_fin hk,
      TauCeti.decSort_decSort]
    obtain ⟨τ, hτ⟩ := TauCeti.exists_perm_decSort ν; rw [hτ]
    let S : Finset (Fin d) := Finset.univ.image fun j : Fin k ↦ τ (Fin.castLE hk j)
    have hinj : Function.Injective (fun j : Fin k ↦ τ (Fin.castLE hk j)) := fun a b h ↦
      Fin.ext (by simpa using congrArg Fin.val (τ.injective h))
    have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hinj]; simp
    rw [show (∑ j : Fin k, (ν ∘ τ) (Fin.castLE hk j)) = ∑ i ∈ S, ν i from
      (Finset.sum_image (fun _ _ _ _ h ↦ hinj h)).symm]
    have hdisj : Disjoint (S ∩ I₁) (S ∩ I₁ᶜ) := Finset.disjoint_left.mpr fun i h1 h2 ↦
      Finset.mem_compl.mp (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
    have hun : (S ∩ I₁) ∪ (S ∩ I₁ᶜ) = S := by ext i; by_cases i ∈ I₁ <;> simp
    have hab_eq : ((S ∩ I₁).card : ℝ) + ((S ∩ I₁ᶜ).card : ℝ) = (k : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hdisj, hun, hScard])
    have ha_le : ((S ∩ I₁).card : ℝ) ≤ (m₁ : ℝ) := by
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans_eq hI₁_card
    have hsum1 : ∑ i ∈ S ∩ I₁, ν i = ((S ∩ I₁).card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ hI₁_val i (Finset.mem_inter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum2_le_2b : ∑ i ∈ S ∩ I₁ᶜ, ν i ≤ 2 * ((S ∩ I₁ᶜ).card : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ (hν_bounds i).2).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    have hsum2_le_2m₂ : ∑ i ∈ S ∩ I₁ᶜ, ν i ≤ 2 * (m₂ : ℝ) := by
      rw [← hsum_I₂]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun i _ _ ↦ (hν_bounds i).1
    have hm₁_nn : (0 : ℝ) ≤ (m₁ : ℝ) := Nat.cast_nonneg _
    have hm₂_eq : ((Υ₁ ∩ Υ₂).card : ℝ) = (m₂ : ℝ) := rfl
    rw [← hun, Finset.sum_union hdisj, hsum1, ← hm_union, hm₂_eq, Nat.cast_add]
    rcases le_total (k : ℝ) (m₂ : ℝ) with hkm₂ | hm₂k <;>
      rcases le_total (k : ℝ) ((m₂ : ℝ) + (m₁ : ℝ)) with hkm | hmk
    · rw [min_eq_left hkm₂, min_eq_left hkm]; linarith
    · rw [min_eq_left hkm₂, min_eq_right hmk]; linarith
    · rw [min_eq_right hm₂k, min_eq_left hkm]
      by_cases hbm : ((S ∩ I₁ᶜ).card : ℝ) ≤ (m₂ : ℝ) <;> linarith
    · rw [min_eq_right hm₂k, min_eq_right hmk]; linarith
  · rw [hArhs_kyFan d, opKyFanSum_eq_kyFanSum, hν_spec, kyFanSum_eq_sum_of_le le_rfl,
      TauCeti.sum_decSort, hsum_ν]
    have hm₂_cast : ((Υ₁ ∩ Υ₂).card : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (by simpa [d] using Finset.card_le_univ (Υ₁ ∩ Υ₂))
    have hun_cast : ((Υ₁ ∪ Υ₂).card : ℝ) ≤ (d : ℝ) :=
      Nat.cast_le.mpr (by simpa [d] using Finset.card_le_univ (Υ₁ ∪ Υ₂))
    rw [min_eq_right hm₂_cast, min_eq_right hun_cast, ← hm_union]; push_cast; ring

/-- Alignment term comparison bound along downward-closed spectral chains: every alignment term of
`B₁ ⊗ C₁, B₂ ⊗ C₂` is bounded above by the corresponding alignment term of
`B₁^↓ ⊗ C₁^↓, B₂^↓ ⊗ C₂^↓`. -/
theorem bound_for_alignment_terms {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian} {hC₁ : C₁.IsHermitian} {hC₂ : C₂.IsHermitian}
    (VB₁ : SpectralFlag hB₁) (VC₁ : SpectralFlag hC₁)
    (VB₂ : SpectralFlag hB₂) (VC₂ : SpectralFlag hC₂)
    (σ₁ σ₂ : Fin (dB * dC) ≃ Fin dB × Fin dC)
    (hσ₁ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB₁ (σ₁ t).1 * sortedEigenvalues hC₁ (σ₁ t).2))
    (hσ₂ : Antitone (fun t : Fin (dB * dC) ↦
      sortedEigenvalues hB₂ (σ₂ t).1 * sortedEigenvalues hC₂ (σ₂ t).2))
    (hdc₁ : ∀ ℓ : ℕ, IsLowerSet (spectralChainSet σ₁ ℓ : Set (Fin dB × Fin dC)))
    (hdc₂ : ∀ ℓ : ℕ, IsLowerSet (spectralChainSet σ₂ ℓ : Set (Fin dB × Fin dC)))
    (k ℓ₁ ℓ₂ : ℕ) :
    alignmentTermVal (tensorSpectralFlag VB₁ VC₁ σ₁ hσ₁)
        (tensorSpectralFlag VB₂ VC₂ σ₂ hσ₂) k ℓ₁ ℓ₂ ≤
      alignmentTermVal
        (tensorSpectralFlag (alignmentSpectralFlag hB₁) (alignmentSpectralFlag hC₁) σ₁
          (antitone_mul_sortedEigenvalues_alignmentMap hB₁ hC₁ hσ₁))
        (tensorSpectralFlag (alignmentSpectralFlag hB₂) (alignmentSpectralFlag hC₂) σ₂
          (antitone_mul_sortedEigenvalues_alignmentMap hB₂ hC₂ hσ₂))
        k ℓ₁ ℓ₂ := by
  let V₁ := tensorSpectralFlag VB₁ VC₁ σ₁ hσ₁
  let V₂ := tensorSpectralFlag VB₂ VC₂ σ₂ hσ₂
  let V₁' := tensorSpectralFlag (alignmentSpectralFlag hB₁) (alignmentSpectralFlag hC₁) σ₁
    (antitone_mul_sortedEigenvalues_alignmentMap hB₁ hC₁ hσ₁)
  let V₂' := tensorSpectralFlag (alignmentSpectralFlag hB₂) (alignmentSpectralFlag hC₂) σ₂
    (antitone_mul_sortedEigenvalues_alignmentMap hB₂ hC₂ hσ₂)
  have h1 := (isHermitian_topEigProj V₁ ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
  have h2 := (isHermitian_topEigProj V₁' ℓ₁).add (isHermitian_topEigProj V₂' ℓ₂)
  rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ h1, alignmentTermVal_eq V₁' V₂' k ℓ₁ ℓ₂ h2]
  have hmaj := (isMatrixMajorizedBy_iff_kyFanSum h1 h2).mp
    (isMatrixMajorizedBy_sum_topEigProj_tensor VB₁ VC₁ VB₂ VC₂ σ₁ σ₂ hσ₁ hσ₂ hdc₁ hdc₂ ℓ₁ ℓ₂)
  by_cases hk : k ≤ dB * dC
  · exact hmaj.1 k hk
  · have hge : dB * dC ≤ k := Nat.le_of_not_le hk
    rw [opKyFanSum_eq_re_trace hge h1, opKyFanSum_eq_re_trace hge h2,
      ← opKyFanSum_eq_re_trace le_rfl h1, ← opKyFanSum_eq_re_trace le_rfl h2, hmaj.2]

/-- Alignment term comparison bound for positive semidefinite tensor products along the canonical
downward-closed spectral orderings `prodSpectralEquiv`. -/
theorem bound_for_alignment_terms_prodSpectralEquiv {dB dC : ℕ}
    {B₁ B₂ : Matrix (Fin dB) (Fin dB) ℂ} {C₁ C₂ : Matrix (Fin dC) (Fin dC) ℂ}
    (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (VB₁ : SpectralFlag hB₁.isHermitian) (VC₁ : SpectralFlag hC₁.isHermitian)
    (VB₂ : SpectralFlag hB₂.isHermitian) (VC₂ : SpectralFlag hC₂.isHermitian) (k ℓ₁ ℓ₂ : ℕ) :
    alignmentTermVal
        (tensorSpectralFlag VB₁ VC₁
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian)) (antitone_prodSpectralEquiv _ _))
        (tensorSpectralFlag VB₂ VC₂
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian)) (antitone_prodSpectralEquiv _ _)) k ℓ₁ ℓ₂ ≤
      alignmentTermVal
        (tensorSpectralFlag (alignmentSpectralFlag hB₁.isHermitian)
          (alignmentSpectralFlag hC₁.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₁.isHermitian)
            (sortedEigenvalues hC₁.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        (tensorSpectralFlag (alignmentSpectralFlag hB₂.isHermitian)
          (alignmentSpectralFlag hC₂.isHermitian)
          (prodSpectralEquiv (sortedEigenvalues hB₂.isHermitian)
            (sortedEigenvalues hC₂.isHermitian))
          (antitone_mul_sortedEigenvalues_alignmentMap _ _ (antitone_prodSpectralEquiv _ _)))
        k ℓ₁ ℓ₂ :=
  bound_for_alignment_terms VB₁ VC₁ VB₂ VC₂ _ _
    (antitone_prodSpectralEquiv _ _) (antitone_prodSpectralEquiv _ _)
    (isLowerSet_spectralChainSet_prodSpectralEquiv
      (sortedEigenvalues_antitone hB₁.isHermitian) (sortedEigenvalues_antitone hC₁.isHermitian)
      (sortedEigenvalues_nonneg_of_posSemidef hB₁) (sortedEigenvalues_nonneg_of_posSemidef hC₁))
    (isLowerSet_spectralChainSet_prodSpectralEquiv
      (sortedEigenvalues_antitone hB₂.isHermitian) (sortedEigenvalues_antitone hC₂.isHermitian)
      (sortedEigenvalues_nonneg_of_posSemidef hB₂) (sortedEigenvalues_nonneg_of_posSemidef hC₂))
    k ℓ₁ ℓ₂

end AmirMoezAndAlignment

end Papers.arxiv_2410_18254
