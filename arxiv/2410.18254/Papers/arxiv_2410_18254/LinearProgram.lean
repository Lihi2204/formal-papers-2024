module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Alhejji, "Refining Ky Fan's
   majorization relation with linear programming", arXiv:2410.18254 (v1),
   https://arxiv.org/abs/2410.18254v1, DOI: https://doi.org/10.1007/s00023-025-01592-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18254.Defs
import TauCeti.Analysis.InnerProductSpace.KyFan

/-!
# Linear Programming Refinements of Ky Fan's Majorization Relation

Formalization of Sections 1–3.0 of Mohammad A. Alhejji, "Refining Ky Fan's majorization relation
with linear programming", `arXiv:2410.18254v1` (2025), under standard Lean axioms.

## Main declarations

- **Spectral flags, projectors, Ky Fan's maximum principle, and majorization**:
  `isStarProjection_rankOneProj`, `sum_rankOneProj_eq_one`, `spectral_decomp_eq_sum_rankOneProj`,
  `topEigProj_eq_subspaceProj_topEigSpace`, `finrank_topEigSpace`, `topEigProj_mono`,
  `isStarProjection_subspaceProj`, `trace_subspaceProj_eq_finrank`, `opKyFanSum_add_le`,
  `opKyFanSum_eq_max_re_trace_subspaceProj`, `kyFan_majorization`, `isMatrixMajorizedBy_refl`,
  `isMatrixMajorizedBy_trans`, `isMatrixMajorizedBy_of_unitary_conj`,
  `opKyFanSum_mono_of_posSemidef_sub`.
- **Conic Ky Fan majorization, perfect alignment equality, and `n = 1` spin alignment**:
  `isHermitian_real_smul`, `sortedEigenvalues_smul_of_nonneg`, `alignmentMap_smul_of_nonneg`,
  `kyFan_majorization_conic`, `sortedEigenvalues_add_eq_iff_exists_orthonormal`,
  `sortedEigenvalues_add_eq_iff_isPerfectlyAligned`, `spin_alignment_n1`.
- **Overlap vectors, basic polyhedron, LP bound, and flag independence**:
  `re_trace_subspaceProj_mul_add_eq_lpObjective`, `overlapVec_mem_basicPolyhedron`,
  `isCompact_basicPolyhedron`, `convex_basicPolyhedron`, `overlapVec_mem_alignedPolyhedron`,
  `lpObjective_le_opKyFanSum_add_of_mem_basicPolyhedron`, `lpObjective_prefixInd_elim_eq`,
  `linear_programming_bound`, `lpBound_le_of_alignedPolyhedron_subset`,
  `alignedPolyhedron_subset_of_alignmentTerm_le`, `lpBound_le_of_alignmentTerm_le`,
  `lpBound_eq_of_spectralFlag`.

## Source correspondence

Corresponds to `main.tex` Sections 1–3.0 (`arXiv:2410.18254v1`):
- `n = 1` spin alignment (L101-107), Niezgoda / perfect-alignment equality (`def: alignment map`,
  `def: perfect alignment`, L108-116), `eq: Ky Fan majorization relation with da` (L120-125).
- `eq: majorization cond` (L159-164), `eq: Ky Fan maximum principle` (L172-175),
  `eq: subspace flag` (L176-186), `eq: rewriting of tr form` (L213-219),
  `eq: basic conditions` (L223-228), `def: lin program` (L236-243).
- `ineq: alignment cons` (L265-271), `thm: linear programming bound` (L273-286),
  Remarks 2–3 (`def: lin program upper`, `eq: alignment comparison`, `eq: flag action`, L296-357).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_18254
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Spectral Flag & Projector APIs, Ky Fan's Maximum Principle, and Majorization -/

section SpectralAndKyFan

private lemma card_filter_Ico {d a b : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b).card = b - a := by
  have h : (Finset.univ.filter fun j : Fin d ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b).card =
      Fintype.card (Fin (b - a)) :=
    Finset.card_bij (fun j hj ↦ ⟨j.1 - a, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
      (fun t _ ↦ ⟨⟨a + t.1, by have := t.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right a t.1, by dsimp; omega⟩,
        Fin.ext (by simp)⟩)
  simpa using h
private lemma card_filter_lt {d k : ℕ} (hk : k ≤ d) :
    (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k).card = k := by
  simpa using card_filter_Ico (d := d) (Nat.zero_le k) hk

/-- Orthonormal basis of `ℂ^d` determined by a `SpectralFlag`. -/
def SpectralFlag.orthonormalBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  (Module.Basis.mk V.orthonormal.linearIndependent (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card V.orthonormal.linearIndependent, finrank_euclideanSpace_fin,
      Fintype.card_fin])).ge).toOrthonormalBasis
    (by simpa [Module.Basis.coe_mk] using V.orthonormal)
/-- Definitional unfolding of `SpectralFlag.orthonormalBasis`. -/
theorem SpectralFlag.orthonormalBasis_def {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) : V.orthonormalBasis =
      (Module.Basis.mk V.orthonormal.linearIndependent (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card V.orthonormal.linearIndependent, finrank_euclideanSpace_fin,
          Fintype.card_fin])).ge).toOrthonormalBasis
        (by simpa [Module.Basis.coe_mk] using V.orthonormal) := by rfl
@[simp] theorem SpectralFlag.orthonormalBasis_apply {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (i : Fin d) :
    V.orthonormalBasis i = V.vec i := by simp [SpectralFlag.orthonormalBasis_def]

private lemma vecMulVec_mul_vecMulVec {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    Matrix.vecMulVec u.ofLp (star u.ofLp) * Matrix.vecMulVec v.ofLp (star v.ofLp) =
      ⟪u, v⟫_ℂ • Matrix.vecMulVec u.ofLp (star v.ofLp) := by
  ext a b; simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', Finset.sum_mul, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma vecMulVec_mulVec {d : ℕ} (u x : EuclideanSpace ℂ (Fin d)) :
    Matrix.vecMulVec u.ofLp (star u.ofLp) *ᵥ x.ofLp = (⟪u, x⟫_ℂ • u).ofLp := by
  ext a; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply', Finset.sum_mul,
    RCLike.star_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma trace_vecMulVec_mul {d : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.vecMulVec u.ofLp (star u.ofLp) * A).trace = ⟪u, A.toEuclideanLin u⟫_ℂ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply', Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, RCLike.star_def]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every orthogonal projection matrix is positive semidefinite. -/
theorem posSemidef_of_isStarProjection {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.isIdempotentElem.eq]
  rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self P
/-- Complement `1 - P` of an orthogonal projection matrix is an orthogonal projection. -/
theorem isStarProjection_one_sub {d : ℕ} {P : Matrix (Fin d) (Fin d) ℂ}
    (hP : IsStarProjection P) : IsStarProjection (1 - P) :=
  ⟨by change (1 - P) * (1 - P) = 1 - P
      simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hP.isIdempotentElem.eq]; abel,
   by change (1 - P)ᴴ = 1 - P
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.isHermitian.eq]⟩
/-- Distinct rank-one spectral projectors are mutually orthogonal. -/
theorem rankOneProj_mul_eq_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {i j : Fin d} (hij : i ≠ j) : rankOneProj V i * rankOneProj V j = 0 := by
  rw [rankOneProj_def, rankOneProj_def, vecMulVec_mul_vecMulVec, V.orthonormal.2 hij, zero_smul]
/-- Each rank-one spectral projector `Π_i(A)` is an orthogonal projection. -/
theorem isStarProjection_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) : IsStarProjection (rankOneProj V i) :=
  ⟨by change rankOneProj V i * rankOneProj V i = rankOneProj V i
      rw [rankOneProj_def, vecMulVec_mul_vecMulVec, inner_self_eq_norm_sq_to_K, V.orthonormal.1 i]
      simp,
   by change (rankOneProj V i)ᴴ = rankOneProj V i
      simp [rankOneProj_def, Matrix.conjTranspose_vecMulVec]⟩
/-- Each rank-one spectral projector `Π_i(A)` is Hermitian. -/
theorem isHermitian_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) : (rankOneProj V i).IsHermitian :=
  (isStarProjection_rankOneProj V i).isHermitian
/-- Each rank-one spectral projector `Π_i(A)` is positive semidefinite. -/
theorem posSemidef_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) : (rankOneProj V i).PosSemidef :=
  posSemidef_of_isStarProjection (isStarProjection_rankOneProj V i)
/-- Trace of each rank-one spectral projector `Π_i(A)` equals `1`. -/
theorem trace_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (i : Fin d) : (rankOneProj V i).trace = 1 := by
  have h := trace_vecMulVec_mul (V.vec i) (1 : Matrix (Fin d) (Fin d) ℂ)
  have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (V.vec i) = V.vec i :=
    WithLp.ofLp_injective 2 (by simp)
  rw [Matrix.mul_one, ← rankOneProj_def] at h
  rw [h, h1, inner_self_eq_norm_sq_to_K, V.orthonormal.1 i]; simp
/-- Resolution of the identity: `∑ i : Fin d, Π_i(A) = 1`. -/
theorem sum_rankOneProj_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) : ∑ i : Fin d, rankOneProj V i = 1 := by
  apply Matrix.ext_of_mulVec_single; intro j
  let x : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  rw [show Pi.single j (1 : ℂ) = x.ofLp from rfl, Matrix.sum_mulVec, Matrix.one_mulVec]
  simpa only [rankOneProj_def, vecMulVec_mulVec, SpectralFlag.orthonormalBasis_apply,
    WithLp.ofLp_sum] using congrArg WithLp.ofLp (V.orthonormalBasis.sum_repr' x)
/-- Spectral decomposition of `A` in terms of any spectral flag `V`: `A = ∑ i, λ_i(A) • Π_i(A)`. -/
theorem spectral_decomp_eq_sum_rankOneProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) :
    A = ∑ i : Fin d, (sortedEigenvalues hA i : ℂ) • rankOneProj V i := by
  calc A = A * ∑ i : Fin d, rankOneProj V i := by rw [sum_rankOneProj_eq_one V, Matrix.mul_one]
    _ = ∑ i : Fin d, A * rankOneProj V i := Finset.mul_sum ..
    _ = ∑ i : Fin d, (sortedEigenvalues hA i : ℂ) • rankOneProj V i :=
        Finset.sum_congr rfl fun i _ ↦ by
          ext a b; have heig := congrFun (V.mulVec_eq i) a
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig
          simp only [rankOneProj_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, heig]

/-- Action of `subspaceProj W` as a Euclidean linear map equals `W.starProjection`. -/
theorem toEuclideanLin_subspaceProj {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    (subspaceProj W).toEuclideanLin = W.starProjection.toLinearMap := by
  rw [subspaceProj_def]; apply LinearMap.ext; intro x
  let b := (EuclideanSpace.basisFun (Fin d) ℂ).toBasis
  have hrepr : ∀ v : EuclideanSpace ℂ (Fin d), b.repr v = v.ofLp := fun v ↦ by
    ext i; simp [b, EuclideanSpace.basisFun_repr]
  ext i; have hi := congrFun (LinearMap.toMatrix_mulVec_repr b b W.starProjection.toLinearMap x) i
  rwa [hrepr, hrepr] at hi
/-- `subspaceProj W` is an orthogonal projection matrix. -/
theorem isStarProjection_subspaceProj {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    IsStarProjection (subspaceProj W) := by
  refine ⟨?_, ?_⟩
  · change subspaceProj W * subspaceProj W = subspaceProj W
    apply Matrix.toEuclideanLin.injective; apply LinearMap.ext; intro x
    have hmul : (subspaceProj W * subspaceProj W).toEuclideanLin x =
        (subspaceProj W).toEuclideanLin ((subspaceProj W).toEuclideanLin x) :=
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
    rw [hmul, toEuclideanLin_subspaceProj]
    exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)
  · change (subspaceProj W)ᴴ = subspaceProj W
    rw [← Matrix.IsHermitian, ← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_subspaceProj]
    intro x y; change ⟪W.starProjection x, y⟫_ℂ = ⟪x, W.starProjection y⟫_ℂ
    conv_lhs => rw [← W.starProjection_add_starProjection_orthogonal y]
    conv_rhs => rw [← W.starProjection_add_starProjection_orthogonal x]
    rw [inner_add_right, inner_add_left,
      Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
        (Wᗮ.starProjection_apply_mem y),
      Submodule.inner_left_of_mem_orthogonal (W.starProjection_apply_mem y)
        (Wᗮ.starProjection_apply_mem x), add_zero]
/-- `subspaceProj W` is Hermitian. -/
theorem isHermitian_subspaceProj {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    (subspaceProj W).IsHermitian := (isStarProjection_subspaceProj W).isHermitian
/-- `subspaceProj W` is positive semidefinite. -/
theorem posSemidef_subspaceProj {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    (subspaceProj W).PosSemidef := posSemidef_of_isStarProjection (isStarProjection_subspaceProj W)
/-- Expansion of `subspaceProj W` in any orthonormal basis `b` of `W`: `P_W = ∑ j, b_j b_j^*`. -/
theorem subspaceProj_eq_sum_vecMulVec_of_orthonormalBasis {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (b : OrthonormalBasis ι ℂ W) :
    subspaceProj W = ∑ j : ι, Matrix.vecMulVec ((b j : EuclideanSpace ℂ (Fin d))).ofLp
      (star ((b j : EuclideanSpace ℂ (Fin d))).ofLp) := by
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_subspaceProj]
  apply LinearMap.ext; intro x; change (W.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin d)) = _
  have hrepr : ∑ j : ι, ⟪b j, W.orthogonalProjectionOnto x⟫_ℂ • (b j : EuclideanSpace ℂ (Fin d)) =
      (W.orthogonalProjectionOnto x : EuclideanSpace ℂ (Fin d)) := by
    simpa [Submodule.coe_sum] using congrArg (fun w : W ↦ (w : EuclideanSpace ℂ (Fin d)))
      (b.sum_repr' (W.orthogonalProjectionOnto x))
  rw [← hrepr]; apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, Matrix.sum_mulVec, WithLp.ofLp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [vecMulVec_mulVec]
  have hinner :
      ⟪(b j : EuclideanSpace ℂ (Fin d)), x⟫_ℂ = ⟪b j, W.orthogonalProjectionOnto x⟫_ℂ := by
    change _ = ⟪(b j : EuclideanSpace ℂ (Fin d)), W.starProjection x⟫_ℂ
    conv_lhs => rw [← W.starProjection_add_starProjection_orthogonal x]
    rw [inner_add_right, Submodule.inner_right_of_mem_orthogonal (b j).2
      (Wᗮ.starProjection_apply_mem x), add_zero]
  rw [hinner]
/-- Complex trace of `subspaceProj W` equals `Module.finrank ℂ W`. -/
theorem trace_subspaceProj_eq_finrank_coe {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    (subspaceProj W).trace = (Module.finrank ℂ W : ℂ) := by
  let b := stdOrthonormalBasis ℂ W
  rw [subspaceProj_eq_sum_vecMulVec_of_orthonormalBasis W b, Matrix.trace_sum]
  have hterm : ∀ j : Fin (Module.finrank ℂ W),
      (Matrix.vecMulVec ((b j : EuclideanSpace ℂ (Fin d))).ofLp
        (star ((b j : EuclideanSpace ℂ (Fin d))).ofLp)).trace = 1 := fun j ↦ by
    have h := trace_vecMulVec_mul (b j : EuclideanSpace ℂ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℂ)
    have h1 : (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin (b j : EuclideanSpace ℂ (Fin d)) =
        (b j : EuclideanSpace ℂ (Fin d)) := WithLp.ofLp_injective 2 (by simp)
    rw [Matrix.mul_one] at h; rw [h, h1, inner_self_eq_norm_sq_to_K, Submodule.norm_coe,
      b.orthonormal.1 j]; simp
  simp [hterm]
/-- Real part of the trace of `subspaceProj W` equals `Module.finrank ℂ W`. -/
theorem trace_subspaceProj_eq_finrank {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    RCLike.re (subspaceProj W).trace = (Module.finrank ℂ W : ℝ) := by
  rw [trace_subspaceProj_eq_finrank_coe]; simp
/-- Rank of `subspaceProj W` equals `Module.finrank ℂ W`. -/
theorem rank_subspaceProj_eq_finrank {d : ℕ} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    (subspaceProj W).rank = Module.finrank ℂ W := by
  have h := Matrix.isStarProjection_re_trace_eq_rank (isStarProjection_subspaceProj W)
  rw [trace_subspaceProj_eq_finrank W] at h; exact_mod_cast h.symm
/-- Trace of `P_W A` in terms of any orthonormal basis `b` of `W`. -/
theorem re_trace_subspaceProj_mul_eq_sum_inner {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (b : OrthonormalBasis ι ℂ W)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    RCLike.re (subspaceProj W * A).trace = ∑ j : ι, RCLike.re ⟪(b j : EuclideanSpace ℂ (Fin d)),
      A.toEuclideanLin (b j : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
  rw [subspaceProj_eq_sum_vecMulVec_of_orthonormalBasis W b, Finset.sum_mul, Matrix.trace_sum,
    map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [trace_vecMulVec_mul]

/-- Each largest-`ℓ` spectral projector `P_{↓ℓ}(A)` is an orthogonal projection. -/
theorem isStarProjection_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : IsStarProjection (topEigProj V ℓ) := by
  rw [topEigProj_def]; exact Matrix.isStarProjection_sum_of_pairwise_mul_eq_zero
    (fun i _ ↦ isStarProjection_rankOneProj V i) (fun i _ j _ hij ↦ rankOneProj_mul_eq_zero V hij)
/-- Each largest-`ℓ` spectral projector `P_{↓ℓ}(A)` is Hermitian. -/
theorem isHermitian_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : (topEigProj V ℓ).IsHermitian :=
  (isStarProjection_topEigProj V ℓ).isHermitian
/-- Each largest-`ℓ` spectral projector `P_{↓ℓ}(A)` is positive semidefinite. -/
theorem posSemidef_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) : (topEigProj V ℓ).PosSemidef :=
  posSemidef_of_isStarProjection (isStarProjection_topEigProj V ℓ)
/-- `topEigProj V ℓ` coincides with `subspaceProj (topEigSpace V ℓ)`. -/
theorem topEigProj_eq_subspaceProj_topEigSpace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ) :
    topEigProj V ℓ = subspaceProj (topEigSpace V ℓ) := by
  let I := {i : Fin d // (i : ℕ) < ℓ}
  let w : I → topEigSpace V ℓ := fun i ↦
    ⟨V.vec i.1, by rw [topEigSpace_def]; exact Submodule.subset_span ⟨i.1, i.2, rfl⟩⟩
  have hw_orth : Orthonormal ℂ w :=
    ⟨fun i ↦ V.orthonormal.1 i.1, fun i j hij ↦ V.orthonormal.2 fun h ↦ hij (Subtype.ext h)⟩
  have hw_span : ⊤ ≤ Submodule.span ℂ (Set.range w) := fun ⟨v, hv⟩ _ ↦ by
    rw [topEigSpace_def] at hv; exact Submodule.span_induction
      (p := fun y hy ↦ (⟨y, by rwa [topEigSpace_def]⟩ : topEigSpace V ℓ) ∈
        Submodule.span ℂ (Set.range w))
      (by rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hv
  let b : OrthonormalBasis I ℂ (topEigSpace V ℓ) :=
    (Module.Basis.mk hw_orth.linearIndependent hw_span).toOrthonormalBasis
      (by simpa [Module.Basis.coe_mk] using hw_orth)
  rw [subspaceProj_eq_sum_vecMulVec_of_orthonormalBasis (topEigSpace V ℓ) b, topEigProj_def,
    Finset.sum_subtype (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ)
      (p := fun j : Fin d ↦ (j : ℕ) < ℓ) (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (b i : EuclideanSpace ℂ (Fin d)) = V.vec i.1 by simp [b, w], rankOneProj_def]
/-- Dimension of `topEigSpace V ℓ` equals `ℓ` whenever `ℓ ≤ d`. -/
theorem finrank_topEigSpace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {ℓ : ℕ} (hℓ : ℓ ≤ d) : Module.finrank ℂ (topEigSpace V ℓ) = ℓ := by
  have htr : RCLike.re (topEigProj V ℓ).trace = (ℓ : ℝ) := by
    rw [topEigProj_def, Matrix.trace_sum, map_sum, Finset.sum_congr rfl fun i _ ↦
      show RCLike.re (rankOneProj V i).trace = 1 by rw [trace_rankOneProj V i]; simp,
      Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt hℓ]
  rw [topEigProj_eq_subspaceProj_topEigSpace, trace_subspaceProj_eq_finrank] at htr
  exact_mod_cast htr
private lemma posSemidef_sum {d : ℕ} {ι : Type*} {s : Finset ι}
    {M : ι → Matrix (Fin d) (Fin d) ℂ} (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (hM a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))
/-- Monotonicity of largest-`ℓ` spectral projectors in the Loewner order. -/
theorem topEigProj_mono {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    (topEigProj V ℓ₂ - topEigProj V ℓ₁).PosSemidef := by
  rw [topEigProj_def, topEigProj_def]
  have hsub : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ₁) ⊆
      Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < ℓ₂ := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 h⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  exact posSemidef_sum fun i _ ↦ posSemidef_rankOneProj V i
/-- Rank of `topEigProj V ℓ` equals `ℓ` whenever `ℓ ≤ d`. -/
theorem rank_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {ℓ : ℕ} (hℓ : ℓ ≤ d) : (topEigProj V ℓ).rank = ℓ := by
  rw [topEigProj_eq_subspaceProj_topEigSpace, rank_subspaceProj_eq_finrank,
    finrank_topEigSpace V hℓ]
/-- Trace of `topEigProj V ℓ` equals `ℓ` whenever `ℓ ≤ d`. -/
theorem re_trace_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {ℓ : ℕ} (hℓ : ℓ ≤ d) : RCLike.re (topEigProj V ℓ).trace = (ℓ : ℝ) := by
  rw [topEigProj_eq_subspaceProj_topEigSpace, trace_subspaceProj_eq_finrank,
    finrank_topEigSpace V hℓ]

/-- Upper-bound direction of Ky Fan's maximum principle: `dim W = k → Re tr(P_W A) ≤ s_k(A)`. -/
theorem re_trace_subspaceProj_mul_le_opKyFanSum {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (hW : Module.finrank ℂ W = k) : RCLike.re (subspaceProj W * A).trace ≤ opKyFanSum k hA := by
  let b := stdOrthonormalBasis ℂ W; rw [re_trace_subspaceProj_mul_eq_sum_inner W b A]
  let w : Fin (Module.finrank ℂ W) → EuclideanSpace ℂ (Fin d) := fun j ↦ (b j : _)
  have hw : Orthonormal ℂ w := ⟨fun j ↦ by
    change ‖(b j : EuclideanSpace ℂ (Fin d))‖ = 1; rw [Submodule.norm_coe]; exact b.orthonormal.1 j,
    fun _ _ hij ↦ b.orthonormal.2 hij⟩
  have hle :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).sum_re_inner_apply_self_le_sum_eigenvalues
      (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hw
  simp_rw [show ∀ j, RCLike.re ⟪(b j : EuclideanSpace ℂ (Fin d)),
    A.toEuclideanLin (b j : EuclideanSpace ℂ (Fin d))⟫_ℂ =
    RCLike.re ⟪A.toEuclideanLin (w j), w j⟫_ℂ from fun _ ↦ by
      rw [← inner_conj_symm]; exact Complex.conj_re _]
  refine hle.trans_eq ?_; rw [opKyFanSum_def]; congr 1; ext j; simp [hW]

/-- Attainment of Ky Fan's maximum principle at `topEigSpace V k`. -/
theorem re_trace_subspaceProj_topEigSpace_mul {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V : SpectralFlag hA) :
    RCLike.re (subspaceProj (topEigSpace V k) * A).trace = opKyFanSum k hA := by
  have hspec := spectral_decomp_eq_sum_rankOneProj V
  calc RCLike.re (subspaceProj (topEigSpace V k) * A).trace
      = RCLike.re ((∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), rankOneProj V i) *
          (∑ j : Fin d, (sortedEigenvalues hA j : ℂ) • rankOneProj V j)).trace := by
          rw [← topEigProj_eq_subspaceProj_topEigSpace, topEigProj_def]
          exact congrArg (fun M ↦ RCLike.re ((∑ i ∈ Finset.univ.filter
            (fun j : Fin d ↦ (j : ℕ) < k), rankOneProj V i) * M).trace) hspec
    _ = ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), sortedEigenvalues hA i := by
          rw [Finset.sum_mul, Matrix.trace_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Matrix.trace_sum, map_sum,
            Finset.sum_eq_single i (fun j _ hji ↦ by
              rw [Matrix.mul_smul, rankOneProj_mul_eq_zero V hji.symm, smul_zero,
                Matrix.trace_zero, map_zero]) (fun hi ↦ (hi (Finset.mem_univ i)).elim),
            Matrix.mul_smul, (isStarProjection_rankOneProj V i).isIdempotentElem.eq,
            Matrix.trace_smul, trace_rankOneProj V i, smul_eq_mul, mul_one]; simp
    _ = opKyFanSum k hA := by rw [opKyFanSum_eq_kyFanSum, kyFanSum_def, decSort_sortedEigenvalues]

/-- Ky Fan's maximum principle: `s_k(A) = max_{dim W = k} Re tr(P_W A)` for `k ≤ d`. -/
theorem opKyFanSum_eq_max_re_trace_subspaceProj {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hk : k ≤ d) :
    (∀ W : Submodule ℂ (EuclideanSpace ℂ (Fin d)), Module.finrank ℂ W = k →
      RCLike.re (subspaceProj W * A).trace ≤ opKyFanSum k hA) ∧
    (∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin d)), Module.finrank ℂ W = k ∧
      RCLike.re (subspaceProj W * A).trace = opKyFanSum k hA) :=
  ⟨fun W hW ↦ re_trace_subspaceProj_mul_le_opKyFanSum hA W hW,
    ⟨topEigSpace (SpectralFlag.canonical hA) k, finrank_topEigSpace (SpectralFlag.canonical hA) hk,
      re_trace_subspaceProj_topEigSpace_mul (SpectralFlag.canonical hA)⟩⟩

/-- Subadditivity of Ky Fan sums: `s_k(A₁ + A₂) ≤ s_k(A₁) + s_k(A₂)`. -/
theorem opKyFanSum_add_le {d : ℕ} (k : ℕ) {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    opKyFanSum k (hA₁.add hA₂) ≤ opKyFanSum k hA₁ + opKyFanSum k hA₂ := by
  by_cases hk : k ≤ d
  · obtain ⟨W, hWdim, hWeq⟩ := (opKyFanSum_eq_max_re_trace_subspaceProj (hA₁.add hA₂) hk).2
    rw [← hWeq, mul_add, Matrix.trace_add, map_add]
    exact add_le_add (re_trace_subspaceProj_mul_le_opKyFanSum hA₁ W hWdim)
      (re_trace_subspaceProj_mul_le_opKyFanSum hA₂ W hWdim)
  · have hle : d ≤ k := Nat.le_of_not_le hk
    rw [opKyFanSum_eq_re_trace hle, opKyFanSum_eq_re_trace hle, opKyFanSum_eq_re_trace hle,
      Matrix.trace_add, map_add]

/-- Reflexivity of spectral majorization on Hermitian matrices. -/
theorem isMatrixMajorizedBy_refl {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) : IsMatrixMajorizedBy A A :=
  (isMatrixMajorizedBy_iff_eigenvalues₀ hA hA).mpr (TauCeti.MajorizedBy.refl _)

/-- Transitivity of spectral majorization. -/
theorem isMatrixMajorizedBy_trans {n : Type*} [Fintype n] [DecidableEq n]
    {A B C : Matrix n n ℂ} (hAB : IsMatrixMajorizedBy A B) (hBC : IsMatrixMajorizedBy B C) :
    IsMatrixMajorizedBy A C := by
  rw [isMatrixMajorizedBy_def] at hAB hBC ⊢
  obtain ⟨hA, _, hab⟩ := hAB; obtain ⟨_, hC, hbc⟩ := hBC; exact ⟨hA, hC, hab.trans hbc⟩

/-- Unitary conjugation `U * A * Uᴴ` preserves sorted eigenvalues. -/
theorem sortedEigenvalues_unitary_conj {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    sortedEigenvalues (Matrix.isHermitian_mul_mul_conjTranspose U hA) = sortedEigenvalues hA := by
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  ext i; rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
  have h1 := Matrix.IsHermitian.eigenvalues₀_congr
    (by rw [Matrix.conjTranspose_conjTranspose] : U * A * Uᴴ = (Uᴴ)ᴴ * A * Uᴴ)
    (Matrix.isHermitian_mul_mul_conjTranspose U hA)
    (Matrix.isHermitian_conjTranspose_mul_mul Uᴴ hA)
  rw [congrFun h1]; exact Matrix.IsHermitian.eigenvalues₀_conjTranspose_mul_mul_of_unitary hA hU' _

/-- Unitary conjugation `U * A * Uᴴ` preserves Ky Fan sums. -/
theorem opKyFanSum_unitary_conj {d : ℕ} (k : ℕ) {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    opKyFanSum k (Matrix.isHermitian_mul_mul_conjTranspose U hA) = opKyFanSum k hA := by
  rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, sortedEigenvalues_unitary_conj hA hU]

/-- Spectral majorization is invariant under unitary conjugation. -/
theorem isMatrixMajorizedBy_of_unitary_conj {d : ℕ} {A U : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    IsMatrixMajorizedBy (U * A * Uᴴ) A ∧ IsMatrixMajorizedBy A (U * A * Uᴴ) := by
  have hUAU := Matrix.isHermitian_mul_mul_conjTranspose U hA
  rw [isMatrixMajorizedBy_iff_of_isHermitian hUAU hA,
    isMatrixMajorizedBy_iff_of_isHermitian hA hUAU, sortedEigenvalues_unitary_conj hA hU]
  exact ⟨TauCeti.MajorizedBy.refl _, TauCeti.MajorizedBy.refl _⟩

/-- Sorted eigenvalues of `alignmentMap A₁ + alignmentMap A₂` equal `λ(A₁) + λ(A₂)`. -/
theorem sortedEigenvalues_alignmentMap_add {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    sortedEigenvalues ((isHermitian_alignmentMap A₁).add (isHermitian_alignmentMap A₂)) =
      sortedEigenvalues hA₁ + sortedEigenvalues hA₂ := by
  have hda : alignmentMap A₁ + alignmentMap A₂ =
      Matrix.diagonal fun i ↦ ((sortedEigenvalues hA₁ i + sortedEigenvalues hA₂ i : ℝ) : ℂ) := by
    rw [alignmentMap_of_isHermitian hA₁, alignmentMap_of_isHermitian hA₂]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hHda := (isHermitian_alignmentMap A₁).add (isHermitian_alignmentMap A₂)
  ext i; rw [sortedEigenvalues_apply, Pi.add_apply]
  have hc := Matrix.IsHermitian.eigenvalues₀_congr hda hHda
    (Matrix.isHermitian_diagonal_ofReal (𝕜 := ℂ) _)
  rw [congrFun hc, Matrix.IsHermitian.eigenvalues₀_diagonal_of_antitone
    ((sortedEigenvalues_antitone hA₁).add (sortedEigenvalues_antitone hA₂))]; simp

/-- Ky Fan's majorization relation: `A₁ + A₂ ⪯ A₁^↓ + A₂^↓` for Hermitian `A₁, A₂`. -/
theorem kyFan_majorization {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    IsMatrixMajorizedBy (A₁ + A₂) (alignmentMap A₁ + alignmentMap A₂) := by
  have hHda := (isHermitian_alignmentMap A₁).add (isHermitian_alignmentMap A₂)
  have hky : ∀ k, opKyFanSum k hHda = opKyFanSum k hA₁ + opKyFanSum k hA₂ := fun k ↦ by
    rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def,
      kyFanSum_def, kyFanSum_def, decSort_sortedEigenvalues, decSort_sortedEigenvalues,
      decSort_sortedEigenvalues, sortedEigenvalues_alignmentMap_add hA₁ hA₂]
    exact Finset.sum_add_distrib
  rw [isMatrixMajorizedBy_iff_kyFanSum (hA₁.add hA₂) hHda]
  refine ⟨fun k _ ↦ by rw [hky k]; exact opKyFanSum_add_le k hA₁ hA₂, ?_⟩
  rw [hky d, opKyFanSum_eq_re_trace le_rfl, opKyFanSum_eq_re_trace le_rfl,
    opKyFanSum_eq_re_trace le_rfl, Matrix.trace_add, map_add]

/-- Positive semidefinite quadratic form nonnegativity for `Re tr(P_W M)`. -/
theorem re_trace_subspaceProj_mul_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.PosSemidef) (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    0 ≤ RCLike.re (subspaceProj W * M).trace := by
  let b := stdOrthonormalBasis ℂ W; rw [re_trace_subspaceProj_mul_eq_sum_inner W b M]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  let bj : EuclideanSpace ℂ (Fin d) := b j
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 bj.ofLp
  have hinner : ⟪bj, M.toEuclideanLin bj⟫_ℂ = star bj.ofLp ⬝ᵥ (M *ᵥ bj.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.toLpLin_apply, dotProduct,
      Pi.star_apply, RCLike.star_def]
  rw [hinner]; exact (RCLike.nonneg_iff.mp hq).1

/-- Monotonicity of Ky Fan sums under the Loewner order: `(B - A).PosSemidef → s_k(A) ≤ s_k(B)`. -/
theorem opKyFanSum_mono_of_posSemidef_sub {d : ℕ} (k : ℕ) {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    opKyFanSum k hA ≤ opKyFanSum k hB := by
  by_cases hk : k ≤ d
  · obtain ⟨W, hWdim, hWeq⟩ := (opKyFanSum_eq_max_re_trace_subspaceProj hA hk).2
    have hnn := re_trace_subspaceProj_mul_nonneg_of_posSemidef hBA W
    rw [mul_sub, Matrix.trace_sub, map_sub] at hnn
    exact hWeq.symm.trans_le ((by linarith : RCLike.re (subspaceProj W * A).trace ≤
      RCLike.re (subspaceProj W * B).trace).trans
      (re_trace_subspaceProj_mul_le_opKyFanSum hB W hWdim))
  · have hle : d ≤ k := Nat.le_of_not_le hk
    rw [opKyFanSum_eq_re_trace hle, opKyFanSum_eq_re_trace hle]
    have hnn := re_trace_subspaceProj_mul_nonneg_of_posSemidef hBA ⊤
    have htop : subspaceProj (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) = 1 := by
      apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_subspaceProj]
      apply LinearMap.ext; intro x
      change (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin d))).starProjection x =
        (1 : Matrix (Fin d) (Fin d) ℂ).toEuclideanLin x
      rw [Submodule.starProjection_top]; exact WithLp.ofLp_injective 2 (by simp)
    rw [htop, Matrix.one_mul, Matrix.trace_sub, map_sub] at hnn; linarith

/-- If an orthonormal family `v` satisfies `A *ᵥ v_i = μ_i • v_i` with `μ` antitone, then
`sortedEigenvalues hA = μ`. -/
theorem sortedEigenvalues_eq_of_orthonormal_mulVec {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {v : Fin d → EuclideanSpace ℂ (Fin d)} (hv : Orthonormal ℂ v)
    {μ : Fin d → ℝ} (hμ : Antitone μ)
    (heig : ∀ i : Fin d, A *ᵥ (v i).ofLp = (μ i : ℂ) • (v i).ofLp) : sortedEigenvalues hA = μ := by
  let b0 : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    (Module.Basis.mk hv.linearIndependent (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv.linearIndependent, finrank_euclideanSpace_fin,
        Fintype.card_fin])).ge).toOrthonormalBasis (by simpa [Module.Basis.coe_mk] using hv)
  let b := b0.reindex (finCongr (Fintype.card_fin d)).symm
  let μ' : Fin (Fintype.card (Fin d)) → ℝ := fun r ↦ μ (Fin.cast (Fintype.card_fin d) r)
  have hbeig : ∀ r, A.toEuclideanLin (b r) = (μ' r : ℂ) • b r := fun r ↦
    WithLp.ofLp_injective 2 (by
      have hbr : b r = v (Fin.cast (Fintype.card_fin d) r) := by simp [b, b0]
      rw [hbr]; simpa [μ'] using heig (Fin.cast (Fintype.card_fin d) r))
  have hres := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) b
    (fun _ _ hrs ↦ hμ (by simpa only [Fin.le_def, Fin.val_cast] using hrs)) hbeig
  ext i; rw [sortedEigenvalues_apply]
  simpa [μ', Matrix.IsHermitian.eigenvalues₀] using
    congrFun hres (finCongr (Fintype.card_fin d).symm i)

/-- Sorted eigenvalues of `topEigProj V ℓ` are `1` on `i < ℓ` and `0` on `ℓ ≤ i`. -/
theorem sortedEigenvalues_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) (ℓ : ℕ) :
    sortedEigenvalues (isHermitian_topEigProj V ℓ) =
      fun i : Fin d ↦ if (i : ℕ) < ℓ then 1 else 0 := by
  refine sortedEigenvalues_eq_of_orthonormal_mulVec (isHermitian_topEigProj V ℓ) V.orthonormal
    (fun i j hij ↦ by
      by_cases hj : (j : ℕ) < ℓ
      · have hi : (i : ℕ) < ℓ := lt_of_le_of_lt hij hj; simp [hi, hj]
      · by_cases hi : (i : ℕ) < ℓ <;> simp [hi, hj]) (fun i ↦ ?_)
  rw [topEigProj_def, Matrix.sum_mulVec]
  have hterm : ∀ j : Fin d, rankOneProj V j *ᵥ (V.vec i).ofLp =
      if j = i then (V.vec i).ofLp else 0 := fun j ↦ by
    rw [rankOneProj_def, vecMulVec_mulVec]; split_ifs with hji
    · subst hji; rw [inner_self_eq_norm_sq_to_K, V.orthonormal.1 j]; simp
    · rw [V.orthonormal.2 hji]; simp
  simp_rw [hterm]; rw [Finset.sum_ite_eq' _ i]; by_cases hi : (i : ℕ) < ℓ <;> simp [hi]

/-- Ky Fan sum of `topEigProj V ℓ` equals `min ℓ k` whenever `ℓ ≤ d`. -/
theorem opKyFanSum_topEigProj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (V : SpectralFlag hA) {ℓ : ℕ} (hℓ : ℓ ≤ d) (k : ℕ) :
    opKyFanSum k (isHermitian_topEigProj V ℓ) = (min ℓ k : ℝ) := by
  rw [opKyFanSum_eq_kyFanSum, kyFanSum_def, decSort_sortedEigenvalues,
    sortedEigenvalues_topEigProj V ℓ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hf : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < k).filter (fun j : Fin d ↦ (j : ℕ) < ℓ) =
      Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < min ℓ k := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff, and_comm]
  rw [hf, card_filter_lt (le_trans (min_le_left _ _) hℓ), Nat.cast_min]

/-- Real scalar multiple of a Hermitian matrix is Hermitian. -/
theorem isHermitian_real_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (c : ℝ) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.conjTranspose_smul, hA.eq]
  simp

/-- Nonnegative scalar multiplication scales `sortedEigenvalues`. -/
theorem sortedEigenvalues_smul_of_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    sortedEigenvalues (isHermitian_real_smul hA c) = c • sortedEigenvalues hA :=
  sortedEigenvalues_eq_of_orthonormal_mulVec (isHermitian_real_smul hA c)
    (SpectralFlag.canonical hA).orthonormal
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (sortedEigenvalues_antitone hA hij) hc) fun i ↦ by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c A, Matrix.smul_mulVec,
        (SpectralFlag.canonical hA).mulVec_eq i, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        mul_smul]; rfl

/-- Nonnegative scalar multiplication commutes with `alignmentMap` on Hermitian matrices. -/
theorem alignmentMap_smul_of_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) : alignmentMap (c • A) = c • alignmentMap A := by
  rw [alignmentMap_of_isHermitian (isHermitian_real_smul hA c), alignmentMap_of_isHermitian hA,
    sortedEigenvalues_smul_of_nonneg hA hc]
  ext i j; by_cases hij : i = j <;> simp [hij, RCLike.real_smul_eq_coe_smul (K := ℂ)]

/-- Conic combination Ky Fan majorization: `c₁ • A₁ + c₂ • A₂ ⪯ c₁ • A₁^↓ + c₂ • A₂^↓` for
Hermitian `A₁, A₂` and `c₁, c₂ ≥ 0`. -/
theorem kyFan_majorization_conic {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    IsMatrixMajorizedBy (c₁ • A₁ + c₂ • A₂) (c₁ • alignmentMap A₁ + c₂ • alignmentMap A₂) := by
  rw [← alignmentMap_smul_of_nonneg hA₁ hc₁, ← alignmentMap_smul_of_nonneg hA₂ hc₂]
  exact kyFan_majorization (isHermitian_real_smul hA₁ c₁) (isHermitian_real_smul hA₂ c₂)

private lemma exists_orthonormal_of_sortedEigenvalues_add_eq {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    (hsum : sortedEigenvalues (hA₁.add hA₂) = sortedEigenvalues hA₁ + sortedEigenvalues hA₂) :
    ∃ w : Fin d → EuclideanSpace ℂ (Fin d), Orthonormal ℂ w ∧
      ∀ i : Fin d, A₁ *ᵥ (w i).ofLp = (sortedEigenvalues hA₁ i : ℂ) • (w i).ofLp ∧
        A₂ *ᵥ (w i).ofLp = (sortedEigenvalues hA₂ i : ℂ) • (w i).ofLp := by
  let V := SpectralFlag.canonical (hA₁.add hA₂)
  have hky_add : ∀ k, opKyFanSum k (hA₁.add hA₂) = opKyFanSum k hA₁ + opKyFanSum k hA₂ := fun k ↦ by
    rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def,
      kyFanSum_def, kyFanSum_def, decSort_sortedEigenvalues, decSort_sortedEigenvalues,
      decSort_sortedEigenvalues, hsum]; exact Finset.sum_add_distrib
  have hpref : ∀ k : ℕ, k ≤ d → RCLike.re (topEigProj V k * A₁).trace = opKyFanSum k hA₁ :=
    fun k hk ↦ by
      have hdim := finrank_topEigSpace V hk
      have hle1 := re_trace_subspaceProj_mul_le_opKyFanSum hA₁ (topEigSpace V k) hdim
      have hle2 := re_trace_subspaceProj_mul_le_opKyFanSum hA₂ (topEigSpace V k) hdim
      have heq := re_trace_subspaceProj_topEigSpace_mul V (k := k)
      rw [mul_add, Matrix.trace_add, map_add, hky_add k] at heq
      rw [topEigProj_eq_subspaceProj_topEigSpace]; linarith
  have hdiag : ∀ i : Fin d, RCLike.re ⟪V.vec i, A₁.toEuclideanLin (V.vec i)⟫_ℂ =
      sortedEigenvalues hA₁ i := fun i ↦ by
    have h1 := hpref ((i : ℕ) + 1) (Nat.succ_le_of_lt i.2); have h0 := hpref (i : ℕ) (le_of_lt i.2)
    have hfilt : (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < (i : ℕ) + 1) =
        insert i (Finset.univ.filter fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦ h.elim (fun e ↦ by subst e; omega) (by omega)⟩
    have hni : i ∉ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < (i : ℕ)) := by simp
    have hky1 : opKyFanSum ((i : ℕ) + 1) hA₁ =
        sortedEigenvalues hA₁ i + opKyFanSum (i : ℕ) hA₁ := by
      rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def, kyFanSum_def,
        decSort_sortedEigenvalues, hfilt, Finset.sum_insert hni]
    rw [topEigProj_def, hfilt, Finset.sum_insert hni, add_mul, Matrix.trace_add, map_add,
      ← topEigProj_def, h0, rankOneProj_def, trace_vecMulVec_mul, hky1] at h1; linarith
  have htr_sq : ∀ {B : Matrix (Fin d) (Fin d) ℂ} {hB : B.IsHermitian} (U : SpectralFlag hB),
      ∑ i : Fin d, ‖A₁.toEuclideanLin (U.vec i)‖ ^ 2 = RCLike.re (A₁ * A₁).trace := fun U ↦ by
    calc ∑ i : Fin d, ‖A₁.toEuclideanLin (U.vec i)‖ ^ 2
        = ∑ i : Fin d, RCLike.re ⟪U.vec i, (A₁ * A₁).toEuclideanLin (U.vec i)⟫_ℂ :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hmul : (A₁ * A₁).toEuclideanLin (U.vec i) =
                A₁.toEuclideanLin (A₁.toEuclideanLin (U.vec i)) :=
              WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec])
            rw [hmul, ← Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₁,
              inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
      _ = RCLike.re ((∑ i : Fin d, rankOneProj U i) * (A₁ * A₁)).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [rankOneProj_def, trace_vecMulVec_mul]
      _ = RCLike.re (A₁ * A₁).trace := by rw [sum_rankOneProj_eq_one U, Matrix.one_mul]
  have hsq_eq : ∑ i : Fin d, ‖A₁.toEuclideanLin (V.vec i)‖ ^ 2 =
      ∑ i : Fin d, (sortedEigenvalues hA₁ i) ^ 2 := by
    rw [htr_sq V, ← htr_sq (SpectralFlag.canonical hA₁)]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he : A₁.toEuclideanLin ((SpectralFlag.canonical hA₁).vec i) =
        (sortedEigenvalues hA₁ i : ℂ) • (SpectralFlag.canonical hA₁).vec i :=
      WithLp.ofLp_injective 2 ((SpectralFlag.canonical hA₁).mulVec_eq i)
    rw [he, norm_smul, (SpectralFlag.canonical hA₁).orthonormal.1 i, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  have hu0 : ∀ i : Fin d,
      A₁.toEuclideanLin (V.vec i) = (sortedEigenvalues hA₁ i : ℂ) • V.vec i := fun i ↦ by
    have hsum0 : ∑ j : Fin d,
        ‖A₁.toEuclideanLin (V.vec j) - (sortedEigenvalues hA₁ j : ℂ) • V.vec j‖ ^ 2 = 0 := by
      have hterm : ∀ j : Fin d,
          ‖A₁.toEuclideanLin (V.vec j) - (sortedEigenvalues hA₁ j : ℂ) • V.vec j‖ ^ 2 =
            ‖A₁.toEuclideanLin (V.vec j)‖ ^ 2 - (sortedEigenvalues hA₁ j) ^ 2 := fun j ↦ by
        rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₁,
          ← Complex.real_smul, RCLike.smul_re, hdiag j, norm_smul, V.orthonormal.1 j, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, hsq_eq, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
      (Finset.mem_univ i)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hi0))
  refine ⟨V.vec, V.orthonormal, fun i ↦ ?_⟩
  have h1 : A₁ *ᵥ (V.vec i).ofLp = (sortedEigenvalues hA₁ i : ℂ) • (V.vec i).ofLp :=
    congrArg WithLp.ofLp (hu0 i)
  have h12 := V.mulVec_eq i
  rw [Matrix.add_mulVec, h1, hsum, Pi.add_apply, Complex.ofReal_add, add_smul] at h12
  exact ⟨h1, add_left_cancel h12⟩
private lemma isPerfectlyAligned_of_exists_orthonormal {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {w : Fin d → EuclideanSpace ℂ (Fin d)}
    (hw : Orthonormal ℂ w) (heig : ∀ i : Fin d,
      A₁ *ᵥ (w i).ofLp = (sortedEigenvalues hA₁ i : ℂ) • (w i).ofLp ∧
        A₂ *ᵥ (w i).ofLp = (sortedEigenvalues hA₂ i : ℂ) • (w i).ofLp) :
    IsPerfectlyAligned ![A₁, A₂] := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ star ((w i).ofLp j)
  have hinner : ∀ i k : Fin d, ⟪w i, w k⟫_ℂ = if i = k then 1 else 0 := fun i k ↦ by
    split_ifs with hik
    · subst hik; rw [inner_self_eq_norm_sq_to_K, hw.1 i]; simp
    · exact hw.2 hik
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i k
    simpa [U, Matrix.mul_apply, Matrix.one_apply, PiLp.inner_apply, RCLike.inner_apply',
      RCLike.star_def, mul_comm] using hinner i k
  have hconj : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian),
      (∀ k : Fin d, X *ᵥ (w k).ofLp = (sortedEigenvalues hX k : ℂ) • (w k).ofLp) →
        alignmentMap X = U * X * Uᴴ := fun {X} hX hXeig ↦ by
    rw [alignmentMap_of_isHermitian hX]; ext i k; rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hcol : ∀ j : Fin d, (X * Uᴴ) j k = (sortedEigenvalues hX k : ℂ) * (w k).ofLp j :=
      fun j ↦ by simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hXeig k) j
    simp_rw [hcol, U, Matrix.of_apply]
    have hip : ∑ j : Fin d, star ((w i).ofLp j) * ((sortedEigenvalues hX k : ℂ) * (w k).ofLp j) =
        (sortedEigenvalues hX k : ℂ) * ⟪w i, w k⟫_ℂ := by
      rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp only [RCLike.inner_apply', RCLike.star_def]; ring
    rw [hip, hinner i k]; by_cases hik : i = k <;> simp [hik]
  exact isPerfectlyAligned_iff.mpr ⟨Fin.forall_fin_two.mpr ⟨hA₁, hA₂⟩, U, hU,
    Fin.forall_fin_two.mpr ⟨hconj hA₁ fun i ↦ (heig i).1, hconj hA₂ fun i ↦ (heig i).2⟩⟩
/-- Equality `λ(A₁ + A₂) = λ(A₁) + λ(A₂)` holds if and only if `A₁` and `A₂` admit a common
orthonormal eigenbasis ordered by decreasing eigenvalues. -/
theorem sortedEigenvalues_add_eq_iff_exists_orthonormal {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    sortedEigenvalues (hA₁.add hA₂) = sortedEigenvalues hA₁ + sortedEigenvalues hA₂ ↔
      ∃ w : Fin d → EuclideanSpace ℂ (Fin d), Orthonormal ℂ w ∧
        ∀ i : Fin d, A₁ *ᵥ (w i).ofLp = (sortedEigenvalues hA₁ i : ℂ) • (w i).ofLp ∧
          A₂ *ᵥ (w i).ofLp = (sortedEigenvalues hA₂ i : ℂ) • (w i).ofLp :=
  ⟨exists_orthonormal_of_sortedEigenvalues_add_eq hA₁ hA₂, fun ⟨_, hw, heig⟩ ↦
    sortedEigenvalues_eq_of_orthonormal_mulVec (hA₁.add hA₂) hw
      ((sortedEigenvalues_antitone hA₁).add (sortedEigenvalues_antitone hA₂)) fun i ↦ by
        rw [Matrix.add_mulVec, (heig i).1, (heig i).2, Pi.add_apply, Complex.ofReal_add, add_smul]⟩
/-- Equality `λ(A₁ + A₂) = λ(A₁) + λ(A₂)` holds if and only if `![A₁, A₂]` is perfectly aligned. -/
theorem sortedEigenvalues_add_eq_iff_isPerfectlyAligned {d : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    sortedEigenvalues (hA₁.add hA₂) = sortedEigenvalues hA₁ + sortedEigenvalues hA₂ ↔
      IsPerfectlyAligned ![A₁, A₂] := by
  refine ⟨fun h ↦ let ⟨_, hw, heig⟩ := exists_orthonormal_of_sortedEigenvalues_add_eq hA₁ hA₂ h
    isPerfectlyAligned_of_exists_orthonormal hA₁ hA₂ hw heig, fun h ↦ ?_⟩
  obtain ⟨_, U, hU, halign⟩ := isPerfectlyAligned_iff.mp h
  have hsum_align : alignmentMap A₁ + alignmentMap A₂ = U * (A₁ + A₂) * Uᴴ := by
    simpa [← Matrix.add_mul, ← Matrix.mul_add] using congrArg₂ (· + ·) (halign 0) (halign 1)
  rw [← sortedEigenvalues_unitary_conj (hA₁.add hA₂) hU,
    ← sortedEigenvalues_alignmentMap_add hA₁ hA₂]; ext i
  rw [sortedEigenvalues_apply, sortedEigenvalues_apply]
  exact congrFun (Matrix.IsHermitian.eigenvalues₀_congr hsum_align.symm
    (Matrix.isHermitian_mul_mul_conjTranspose U (hA₁.add hA₂))
    ((isHermitian_alignmentMap A₁).add (isHermitian_alignmentMap A₂))) _
private lemma exists_orthonormal_top_eigenvector {d : ℕ} [NeZero d]
    {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) {vM : EuclideanSpace ℂ (Fin d)}
    (hvM : ‖vM‖ = 1) (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp) :
    ∃ w : Fin d → EuclideanSpace ℂ (Fin d), Orthonormal ℂ w ∧
      (∀ i : Fin d, Matrix.pureStateDensity vM *ᵥ (w i).ofLp =
        ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (w i).ofLp) ∧
      (∀ i : Fin d, M *ᵥ (w i).ofLp = (sortedEigenvalues hM i : ℂ) • (w i).ofLp) := by
  have hP : (Matrix.pureStateDensity vM).IsHermitian := Matrix.pureStateDensity_isHermitian vM
  have hPv : ∀ x : EuclideanSpace ℂ (Fin d),
      Matrix.pureStateDensity vM *ᵥ x.ofLp = (⟪vM, x⟫_ℂ • vM).ofLp := fun x ↦ by
    change Matrix.vecMulVec vM.ofLp (star vM.ofLp) *ᵥ x.ofLp = _; exact vecMulVec_mulVec vM x
  let hB := hM.add hP; let W := SpectralFlag.canonical hB
  have hray : ∀ {X : Matrix (Fin d) (Fin d) ℂ} (hX : X.IsHermitian)
      {x : EuclideanSpace ℂ (Fin d)}, ‖x‖ = 1 →
        RCLike.re ⟪x, X.toEuclideanLin x⟫_ℂ ≤ sortedEigenvalues hX 0 := fun {X} hX {x} hx ↦ by
    have hf : Orthonormal ℂ (fun _ : Fin 1 ↦ x) :=
      ⟨fun _ ↦ hx, fun i j h ↦ absurd (Subsingleton.elim i j) h⟩
    have hle :=
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hX).sum_re_inner_apply_self_le_sum_eigenvalues
        (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin d)) hf
    have h1 : (Finset.univ.filter fun j : Fin (Fintype.card (Fin d)) ↦
        (j : ℕ) < Fintype.card (Fin 1)) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.card_fin,
        Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
    rw [Fin.sum_univ_one, h1, Finset.sum_singleton, ← inner_conj_symm, RCLike.conj_re] at hle
    exact hle.trans_eq (by simp [sortedEigenvalues_apply, Matrix.IsHermitian.eigenvalues₀])
  have hBvM : (M + Matrix.pureStateDensity vM).toEuclideanLin vM =
      ((sortedEigenvalues hM 0 + 1 : ℝ) : ℂ) • vM := WithLp.ofLp_injective 2 <| by
    simp [Matrix.toLpLin_apply, heig, hPv vM, inner_self_eq_norm_sq_to_K, hvM, add_smul]
  have htop_ge : sortedEigenvalues hM 0 + 1 ≤ sortedEigenvalues hB 0 := by
    have := hray hB hvM; rw [hBvM, inner_smul_right, inner_self_eq_norm_sq_to_K, hvM] at this
    simpa using this
  let α : ℂ := ⟪vM, W.vec 0⟫_ℂ
  have hα_le : ‖α‖ ^ 2 ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) vM (W.vec 0)
    rw [hvM, W.orthonormal.1 0, mul_one] at hcs; nlinarith [norm_nonneg α]
  have hα2 : RCLike.re (α * ⟪W.vec 0, vM⟫_ℂ) = ‖α‖ ^ 2 := by
    have hconj : ⟪W.vec 0, vM⟫_ℂ = star α := by rw [← inner_conj_symm]; rfl
    rw [hconj, show α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) by
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul]; norm_cast]; exact Complex.ofReal_re _
  have hW0_eq : RCLike.re ⟪W.vec 0, (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0)⟫_ℂ =
      sortedEigenvalues hB 0 := by
    rw [show (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0) =
        (sortedEigenvalues hB 0 : ℂ) • W.vec 0
      from WithLp.ofLp_injective 2 (W.mulVec_eq 0), inner_smul_right, inner_self_eq_norm_sq_to_K,
      W.orthonormal.1 0]; simp
  have hW0_split :
      RCLike.re ⟪W.vec 0, (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0)⟫_ℂ =
      RCLike.re ⟪W.vec 0, M.toEuclideanLin (W.vec 0)⟫_ℂ + ‖α‖ ^ 2 := by
    rw [show (M + Matrix.pureStateDensity vM).toEuclideanLin (W.vec 0) =
        M.toEuclideanLin (W.vec 0) + α • vM from
      WithLp.ofLp_injective 2 (by simp [Matrix.toLpLin_apply, hPv (W.vec 0), α]),
      inner_add_right, map_add, inner_smul_right, hα2]
  have hα_sq : ‖α‖ ^ 2 = 1 := by linarith [hray hM (W.orthonormal.1 0)]
  have hW0_col : W.vec 0 = α • vM := by
    have h0 : ‖W.vec 0 - α • vM‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), W.orthonormal.1 0, norm_smul, hvM, mul_one, inner_smul_right, hα2]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_sq
  have hP_eig : ∀ i : Fin d, Matrix.pureStateDensity vM *ᵥ (W.vec i).ofLp =
      ((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) • (W.vec i).ofLp := fun i ↦ by
    rw [hPv (W.vec i)]; by_cases hi : i = 0
    · subst hi; simp only [↓reduceIte, Complex.ofReal_one, one_smul]
      exact congrArg WithLp.ofLp hW0_col.symm
    · have horth : ⟪W.vec 0, W.vec i⟫_ℂ = 0 := W.orthonormal.2 (Ne.symm hi)
      rw [hW0_col, inner_smul_left] at horth
      simp [hi, (mul_eq_zero.mp horth).resolve_left (star_ne_zero.mpr hα_ne)]
  let μ : Fin d → ℝ := fun i ↦ if i = 0 then sortedEigenvalues hM 0 else sortedEigenvalues hB i
  have hM_μ : ∀ i : Fin d, M *ᵥ (W.vec i).ofLp = (μ i : ℂ) • (W.vec i).ofLp := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp only [μ, ↓reduceIte]
      rw [congrArg WithLp.ofLp hW0_col, WithLp.ofLp_smul, Matrix.mulVec_smul, heig, smul_comm]
    · have hBi := W.mulVec_eq i; rw [Matrix.add_mulVec, hP_eig i] at hBi; simpa [μ, hi] using hBi
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    by_cases hi : i = 0
    · subst hi; by_cases hj : j = 0
      · subst hj; exact le_rfl
      · simp only [μ, ↓reduceIte, hj]
        have hMj : M.toEuclideanLin (W.vec j) = (sortedEigenvalues hB j : ℂ) • W.vec j :=
          WithLp.ofLp_injective 2 (by simpa [μ, hj] using hM_μ j)
        have := hray hM (W.orthonormal.1 j)
        rw [hMj, inner_smul_right, inner_self_eq_norm_sq_to_K, W.orthonormal.1 j] at this
        simpa using this
    · have hj : j ≠ 0 := fun h ↦ by subst h; exact hi (le_antisymm hij (Fin.zero_le i))
      simp only [μ, hi, hj, ↓reduceIte]; exact sortedEigenvalues_antitone hB hij
  have hμ_eq := sortedEigenvalues_eq_of_orthonormal_mulVec hM W.orthonormal hμ_anti hM_μ
  exact ⟨W.vec, W.orthonormal, hP_eig, fun i ↦ by rw [hμ_eq]; exact hM_μ i⟩
/-- Single-copy (`n = 1`) spin alignment majorization: for Hermitian `M`, pure state `ψ`, unit top
eigenvector `vM` of `M`, and nonnegative weights `p₁, p₀ ≥ 0`,
`p₁ • ψ + p₀ • M ⪯ p₁ • vM vM^* + p₀ • M`. -/
theorem spin_alignment_n1 {d : ℕ} [NeZero d] {M ψ : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsHermitian) (hψ : IsPureState ψ) {vM : EuclideanSpace ℂ (Fin d)} (hvM : ‖vM‖ = 1)
    (heig : M *ᵥ vM.ofLp = (sortedEigenvalues hM 0 : ℂ) • vM.ofLp)
    {p₁ p₀ : ℝ} (hp₁ : 0 ≤ p₁) (hp₀ : 0 ≤ p₀) :
    IsMatrixMajorizedBy (p₁ • ψ + p₀ • M) (p₁ • Matrix.pureStateDensity vM + p₀ • M) := by
  obtain ⟨u, hu, rfl⟩ := isPureState_iff.mp hψ
  have hPu : ∀ {v : EuclideanSpace ℂ (Fin d)}, (Matrix.pureStateDensity v).IsHermitian :=
    fun {v} ↦ Matrix.pureStateDensity_isHermitian v
  have hzero : sortedEigenvalues
      (Matrix.isHermitian_zero : (0 : Matrix (Fin d) (Fin d) ℂ).IsHermitian) = 0 :=
    sortedEigenvalues_eq_of_orthonormal_mulVec Matrix.isHermitian_zero
      (EuclideanSpace.basisFun (Fin d) ℂ).orthonormal antitone_const fun _ ↦ by
        rw [Matrix.zero_mulVec, Pi.zero_apply, Complex.ofReal_zero, zero_smul]
  have hPspec : ∀ {v : EuclideanSpace ℂ (Fin d)} (hv : ‖v‖ = 1),
      sortedEigenvalues (hPu (v := v)) = fun i : Fin d ↦ if i = 0 then 1 else 0 := fun hv ↦ by
    obtain ⟨w, hw, hPe, _⟩ := exists_orthonormal_top_eigenvector Matrix.isHermitian_zero hv
      (by rw [Matrix.zero_mulVec, hzero, Pi.zero_apply, Complex.ofReal_zero, zero_smul])
    refine sortedEigenvalues_eq_of_orthonormal_mulVec hPu hw (fun i j hij ↦ ?_) hPe
    by_cases hj : j = 0
    · subst hj; rw [le_antisymm hij (Fin.zero_le i)]
    · by_cases hi : i = 0 <;> simp [hi, hj]
  have halign_eq : alignmentMap (p₁ • Matrix.pureStateDensity u) =
      alignmentMap (p₁ • Matrix.pureStateDensity vM) := by
    rw [alignmentMap_of_isHermitian (isHermitian_real_smul hPu p₁),
      alignmentMap_of_isHermitian (isHermitian_real_smul hPu p₁),
      sortedEigenvalues_smul_of_nonneg hPu hp₁,
      sortedEigenvalues_smul_of_nonneg hPu hp₁, hPspec hu, hPspec hvM]
  have hB₁ := isHermitian_real_smul (hPu (v := vM)) p₁; have hB₂ := isHermitian_real_smul hM p₀
  have hstep1 := kyFan_majorization (isHermitian_real_smul (hPu (v := u)) p₁) hB₂
  rw [halign_eq] at hstep1; refine isMatrixMajorizedBy_trans hstep1 ?_
  obtain ⟨w, hw, hPe, hMe⟩ := exists_orthonormal_top_eigenvector hM hvM heig
  have hsum_eq : sortedEigenvalues (hB₁.add hB₂) = sortedEigenvalues hB₁ + sortedEigenvalues hB₂ :=
    (sortedEigenvalues_add_eq_iff_exists_orthonormal hB₁ hB₂).mpr ⟨w, hw, fun i ↦
      ⟨by rw [sortedEigenvalues_smul_of_nonneg hPu hp₁,
            RCLike.real_smul_eq_coe_smul (K := ℂ) p₁ (Matrix.pureStateDensity vM),
            Matrix.smul_mulVec, hPe i, hPspec hvM, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            mul_smul]; rfl,
       by rw [sortedEigenvalues_smul_of_nonneg hM hp₀, RCLike.real_smul_eq_coe_smul (K := ℂ) p₀ M,
            Matrix.smul_mulVec, hMe i, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            mul_smul]; rfl⟩⟩
  rw [isMatrixMajorizedBy_iff_of_isHermitian
    ((isHermitian_alignmentMap _).add (isHermitian_alignmentMap _)) (hB₁.add hB₂),
    sortedEigenvalues_alignmentMap_add hB₁ hB₂, hsum_eq]; exact TauCeti.MajorizedBy.refl _

end SpectralAndKyFan

/-! ### 2. Overlap Vectors and the Basic Polyhedron -/

section OverlapAndBasicPolyhedron

/-- Rewriting `Re tr(P_W A)` as `∑ i, λ_i(A) * x_{W,i}` for any spectral flag `V`. -/
theorem re_trace_subspaceProj_mul_eq_sum_overlapVecPart {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) :
    RCLike.re (subspaceProj W * A).trace =
      ∑ i : Fin d, sortedEigenvalues hA i * overlapVecPart W V i := by
  rw [congrArg (fun M ↦ RCLike.re (subspaceProj W * M).trace)
    (spectral_decomp_eq_sum_rankOneProj V), Finset.mul_sum, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, overlapVecPart_apply]; simp

/-- Linearization of `Re tr(P_W (A₁ + A₂))` as `lpObjective hA₁ hA₂ (overlapVec W V₁ V₂)`. -/
theorem re_trace_subspaceProj_mul_add_eq_lpObjective {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    RCLike.re (subspaceProj W * (A₁ + A₂)).trace = lpObjective hA₁ hA₂ (overlapVec W V₁ V₂) := by
  rw [mul_add, Matrix.trace_add, map_add, re_trace_subspaceProj_mul_eq_sum_overlapVecPart W V₁,
    re_trace_subspaceProj_mul_eq_sum_overlapVecPart W V₂, lpObjective_apply]; simp

/-- Overlap coordinates are nonnegative. -/
theorem overlapVecPart_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) (i : Fin d) :
    0 ≤ overlapVecPart W V i := by
  rw [overlapVecPart_apply, ← (isHermitian_subspaceProj W).eq]
  exact Matrix.re_trace_conjTranspose_mul_nonneg_of_isStarProjection
    (isStarProjection_subspaceProj W) (isStarProjection_rankOneProj V i)

/-- Overlap coordinates are at most `1`. -/
theorem overlapVecPart_le_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) (i : Fin d) :
    overlapVecPart W V i ≤ 1 := by
  have hcomp := isStarProjection_one_sub (isStarProjection_subspaceProj W)
  have hnn := Matrix.re_trace_conjTranspose_mul_nonneg_of_isStarProjection hcomp
    (isStarProjection_rankOneProj V i)
  rw [hcomp.isHermitian.eq, sub_mul, Matrix.one_mul, Matrix.trace_sub, map_sub,
    trace_rankOneProj V i] at hnn
  rw [overlapVecPart_apply]; simp only [RCLike.one_re] at hnn; linarith

/-- Overlap coordinates sum to `dim W`. -/
theorem sum_overlapVecPart_eq_finrank {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian}
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (V : SpectralFlag hA) :
    ∑ i : Fin d, overlapVecPart W V i = (Module.finrank ℂ W : ℝ) := by
  simp_rw [overlapVecPart_apply]
  rw [← map_sum, ← Matrix.trace_sum, ← Finset.mul_sum, sum_rankOneProj_eq_one V, Matrix.mul_one,
    trace_subspaceProj_eq_finrank W]

/-- For every `k`-dimensional subspace `W`, `overlapVec W V₁ V₂ ∈ basicPolyhedron d k`. -/
theorem overlapVec_mem_basicPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (hW : Module.finrank ℂ W = k) (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    overlapVec W V₁ V₂ ∈ basicPolyhedron d k := by
  rw [mem_basicPolyhedron_iff]; refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · cases z <;> simp only [overlapVec_inl, overlapVec_inr]
    · exact ⟨overlapVecPart_nonneg W V₁ _, overlapVecPart_le_one W V₁ _⟩
    · exact ⟨overlapVecPart_nonneg W V₂ _, overlapVecPart_le_one W V₂ _⟩
  · simp_rw [overlapVec_inl]; rw [sum_overlapVecPart_eq_finrank W V₁, hW]
  · simp_rw [overlapVec_inr]; rw [sum_overlapVecPart_eq_finrank W V₂, hW]

/-- `basicPolyhedron d k` is bounded (contained in `[0, 1]^{2d}`). -/
theorem isBounded_basicPolyhedron (d k : ℕ) : Bornology.IsBounded (basicPolyhedron d k) :=
  (Metric.isBounded_Icc (0 : Fin d ⊕ Fin d → ℝ) (fun _ ↦ 1)).subset fun _ hx ↦
    ⟨fun z ↦ ((mem_basicPolyhedron_iff.mp hx).1 z).1,
     fun z ↦ ((mem_basicPolyhedron_iff.mp hx).1 z).2⟩

/-- `basicPolyhedron d k` is closed. -/
theorem isClosed_basicPolyhedron (d k : ℕ) : IsClosed (basicPolyhedron d k) := by
  have heq : basicPolyhedron d k =
      (⋂ z : Fin d ⊕ Fin d, {x : Fin d ⊕ Fin d → ℝ | 0 ≤ x z ∧ x z ≤ 1}) ∩
      {x | ∑ i : Fin d, x (Sum.inl i) = (k : ℝ)} ∩ {x | ∑ j : Fin d, x (Sum.inr j) = (k : ℝ)} := by
    ext x; simp [mem_basicPolyhedron_iff, and_assoc]
  rw [heq]
  exact ((isClosed_iInter fun z ↦ (isClosed_le continuous_const (continuous_apply z)).inter
    (isClosed_le (continuous_apply z) continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter (isClosed_eq (by fun_prop) continuous_const)

/-- `basicPolyhedron d k` is compact. -/
theorem isCompact_basicPolyhedron (d k : ℕ) : IsCompact (basicPolyhedron d k) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_basicPolyhedron d k)
    (isBounded_basicPolyhedron d k)

/-- `basicPolyhedron d k` is convex. -/
theorem convex_basicPolyhedron (d k : ℕ) : Convex ℝ (basicPolyhedron d k) := by
  intro x hx y hy a b ha hb hab; rw [mem_basicPolyhedron_iff] at hx hy ⊢
  refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 z).1, (hy.1 z).1], by nlinarith [(hx.1 z).2, (hy.1 z).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.1, hy.2.1]; nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2.2, hy.2.2]; nlinarith

private lemma sum_prefixInd_eq {d k : ℕ} (hk : k ≤ d) :
    ∑ i : Fin d, prefixInd (d := d) k i = (k : ℝ) := by
  simp_rw [prefixInd_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt hk]

/-- `1_{[k]} ⊕ 1_{[k]}` belongs to `basicPolyhedron d k` whenever `k ≤ d`. -/
theorem prefixInd_elim_mem_basicPolyhedron {d k : ℕ} (hk : k ≤ d) :
    Sum.elim (prefixInd (d := d) k) (prefixInd (d := d) k) ∈ basicPolyhedron d k := by
  rw [mem_basicPolyhedron_iff]; refine ⟨fun z ↦ ?_, ?_, ?_⟩
  · cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, prefixInd_apply] <;> split_ifs <;> norm_num
  · simp_rw [Sum.elim_inl]; exact sum_prefixInd_eq hk
  · simp_rw [Sum.elim_inr]; exact sum_prefixInd_eq hk

/-- `basicPolyhedron d k` is nonempty whenever `k ≤ d`. -/
theorem basicPolyhedron_nonempty_of_le {d k : ℕ} (hk : k ≤ d) :
    (basicPolyhedron d k).Nonempty := ⟨_, prefixInd_elim_mem_basicPolyhedron hk⟩

private lemma sum_antitone_mul_le_sum_prefix {d k : ℕ} {μ c : Fin d → ℝ} (hμ : Antitone μ)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (hsum : ∑ i, c i = (k : ℝ)) :
    ∑ i : Fin d, μ i * c i ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), μ i := by
  have hk : k ≤ d := by
    have hle : ∑ i : Fin d, c i ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hc1 i
    simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hle; exact_mod_cast hle
  by_cases hkd : k = d
  · subst hkd; have hsum1 : ∑ i : Fin k, c i = ∑ _i : Fin k, (1 : ℝ) := by simp [hsum]
    have hci : ∀ i : Fin k, c i = 1 := fun i ↦
      (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hc1 j)).mp hsum1 i (Finset.mem_univ i)
    rw [Finset.filter_true_of_mem fun i _ ↦ i.2]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hci i, mul_one])
  · have hklt : k < d := lt_of_le_of_ne hk hkd; let k' : Fin d := ⟨k, hklt⟩; let t : ℝ := μ k'
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ (j : ℕ) < k) (fun i ↦ μ i * c i)).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin d ↦ (j : ℕ) < k) c).symm
    have hnn1 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k),
        (μ i - t) * (1 - c i) := Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (by linarith [hμ (le_of_lt (Finset.mem_filter.mp hi).2 : i ≤ k')]) (by linarith [hc1 i])
    have hnn2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < k),
        (t - μ i) * c i := Finset.sum_nonneg fun i hi ↦ mul_nonneg
      (by linarith [hμ (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2 : k' ≤ i)]) (hc0 i)
    simp_rw [mul_sub, sub_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, card_filter_lt hk] at hnn1 hnn2
    have ht : t * (∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k), c i) +
        t * (∑ i ∈ Finset.univ.filter (fun j : Fin d ↦ ¬ (j : ℕ) < k), c i) = (k : ℝ) * t := by
      rw [← mul_add, ← hsplit2, hsum, mul_comm]
    linarith [hsplit1, ht]

/-- Objective upper bound on `basicPolyhedron d k`: for every `x ∈ basicPolyhedron d k`,
`lpObjective hA₁ hA₂ x ≤ s_k(A₁) + s_k(A₂)`. -/
theorem lpObjective_le_opKyFanSum_add_of_mem_basicPolyhedron {d k : ℕ}
    {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ} (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian)
    {x : Fin d ⊕ Fin d → ℝ} (hx : x ∈ basicPolyhedron d k) :
    lpObjective hA₁ hA₂ x ≤ opKyFanSum k hA₁ + opKyFanSum k hA₂ := by
  rw [mem_basicPolyhedron_iff] at hx
  rw [lpObjective_apply, opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def,
    kyFanSum_def, decSort_sortedEigenvalues, decSort_sortedEigenvalues]
  exact add_le_add
    (sum_antitone_mul_le_sum_prefix (sortedEigenvalues_antitone hA₁)
      (fun i ↦ (hx.1 (Sum.inl i)).1) (fun i ↦ (hx.1 (Sum.inl i)).2) hx.2.1)
    (sum_antitone_mul_le_sum_prefix (sortedEigenvalues_antitone hA₂)
      (fun j ↦ (hx.1 (Sum.inr j)).1) (fun j ↦ (hx.1 (Sum.inr j)).2) hx.2.2)

/-- Attainment of the basic-polyhedron LP optimum at `1_{[k]} ⊕ 1_{[k]}`. -/
theorem lpObjective_prefixInd_elim_eq {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) :
    lpObjective hA₁ hA₂ (Sum.elim (prefixInd (d := d) k) (prefixInd (d := d) k)) =
      opKyFanSum k hA₁ + opKyFanSum k hA₂ := by
  rw [lpObjective_apply, opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def,
    kyFanSum_def, decSort_sortedEigenvalues, decSort_sortedEigenvalues]
  simp only [Sum.elim_inl, Sum.elim_inr, prefixInd_apply, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter]

end OverlapAndBasicPolyhedron

/-! ### 3. Alignment Terms, LP Upper Bound, and Spectral-Flag Independence -/

section AlignmentAndLPBound

/-- Linearized alignment sum for an overlap vector `overlapVec W V₁ V₂`. -/
theorem overlapVec_prefix_sum_eq {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (ℓ₁ ℓ₂ : ℕ) :
    (∑ i : Fin d, prefixInd ℓ₁ i * overlapVec W V₁ V₂ (Sum.inl i)) +
      (∑ j : Fin d, prefixInd ℓ₂ j * overlapVec W V₁ V₂ (Sum.inr j)) =
      RCLike.re (subspaceProj W * (topEigProj V₁ ℓ₁ + topEigProj V₂ ℓ₂)).trace := by
  have hpart : ∀ {A : Matrix (Fin d) (Fin d) ℂ} {hA : A.IsHermitian} (V : SpectralFlag hA) (ℓ : ℕ),
      ∑ i : Fin d, prefixInd ℓ i * overlapVecPart W V i =
        RCLike.re (subspaceProj W * topEigProj V ℓ).trace := fun V ℓ ↦ by
    simp only [prefixInd_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      overlapVecPart_apply, topEigProj_def, Finset.mul_sum, Matrix.trace_sum, map_sum]
  simp_rw [overlapVec_inl, overlapVec_inr]
  rw [mul_add, Matrix.trace_add, map_add, hpart V₁ ℓ₁, hpart V₂ ℓ₂]

/-- Every `k`-dimensional subspace `W` yields a feasible point `overlapVec W V₁ V₂ ∈ P_1^{(k)}`. -/
theorem overlapVec_mem_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (W : Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (hW : Module.finrank ℂ W = k) (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    overlapVec W V₁ V₂ ∈ alignedPolyhedron V₁ V₂ k := by
  rw [mem_alignedPolyhedron_iff]
  refine ⟨overlapVec_mem_basicPolyhedron W hW V₁ V₂, fun ℓ₁ ℓ₂ _ _ _ _ ↦ ?_⟩
  have hsum := (isHermitian_topEigProj V₁ ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
  rw [overlapVec_prefix_sum_eq W V₁ V₂ ℓ₁ ℓ₂, alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ hsum]
  exact re_trace_subspaceProj_mul_le_opKyFanSum hsum W hW

/-- `alignedPolyhedron V₁ V₂ k` is nonempty whenever `k ≤ d`. -/
theorem alignedPolyhedron_nonempty {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) : (alignedPolyhedron V₁ V₂ k).Nonempty :=
  ⟨overlapVec (topEigSpace V₁ k) V₁ V₂,
    overlapVec_mem_alignedPolyhedron (topEigSpace V₁ k) (finrank_topEigSpace V₁ hk) V₁ V₂⟩

/-- `alignedPolyhedron V₁ V₂ k` is bounded. -/
theorem isBounded_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    Bornology.IsBounded (alignedPolyhedron V₁ V₂ k) :=
  (isBounded_basicPolyhedron d k).subset fun _ hx ↦ (mem_alignedPolyhedron_iff.mp hx).1

/-- `alignedPolyhedron V₁ V₂ k` is closed. -/
theorem isClosed_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    IsClosed (alignedPolyhedron V₁ V₂ k) := by
  have heq : alignedPolyhedron V₁ V₂ k = basicPolyhedron d k ∩
      ⋂ (ℓ₁ : ℕ) (ℓ₂ : ℕ) (_ : 1 ≤ ℓ₁) (_ : ℓ₁ ≤ d) (_ : 1 ≤ ℓ₂) (_ : ℓ₂ ≤ d),
        {x : Fin d ⊕ Fin d → ℝ | (∑ i : Fin d, prefixInd ℓ₁ i * x (Sum.inl i)) +
          (∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j)) ≤ alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂} := by
    ext x; simp [mem_alignedPolyhedron_iff]
  rw [heq]; exact (isClosed_basicPolyhedron d k).inter
    (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le (by fun_prop) continuous_const)

/-- `alignedPolyhedron V₁ V₂ k` is compact. -/
theorem isCompact_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    IsCompact (alignedPolyhedron V₁ V₂ k) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_alignedPolyhedron V₁ V₂)
    (isBounded_alignedPolyhedron V₁ V₂)
/-- `alignedPolyhedron V₁ V₂ k` is convex. -/
theorem convex_alignedPolyhedron {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    Convex ℝ (alignedPolyhedron V₁ V₂ k) := by
  intro x hx y hy a b ha hb hab; rw [mem_alignedPolyhedron_iff] at hx hy ⊢
  refine ⟨convex_basicPolyhedron d k hx.1 hy.1 ha hb hab, fun ℓ₁ ℓ₂ h1 h2 h3 h4 ↦ ?_⟩
  have hL : ∀ (c u : Fin d → ℝ) (t : ℝ),
      ∑ i : Fin d, c i * (t * u i) = t * ∑ i : Fin d, c i * u i := fun c u t ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hL]
  have hx' := mul_le_mul_of_nonneg_left (hx.2 ℓ₁ ℓ₂ h1 h2 h3 h4) ha
  have hy' := mul_le_mul_of_nonneg_left (hy.2 ℓ₁ ℓ₂ h1 h2 h3 h4) hb
  have hab' : (a + b) * alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ = alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ := by
    rw [hab, one_mul]
  linarith
/-- Continuity of `lpObjective hA₁ hA₂`. -/
theorem continuous_lpObjective {d : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) : Continuous (lpObjective hA₁ hA₂) := by
  rw [lpObjective_def]; fun_prop
/-- Boundedness above of `lpObjective` on any subset of `basicPolyhedron d k`. -/
theorem bddAbove_lpObjective_image_of_subset {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    (hA₁ : A₁.IsHermitian) (hA₂ : A₂.IsHermitian) {P : Set (Fin d ⊕ Fin d → ℝ)}
    (hP : P ⊆ basicPolyhedron d k) : BddAbove (lpObjective hA₁ hA₂ '' P) :=
  ⟨opKyFanSum k hA₁ + opKyFanSum k hA₂, fun _ ⟨_, hx, h⟩ ↦
    h ▸ lpObjective_le_opKyFanSum_add_of_mem_basicPolyhedron hA₁ hA₂ (hP hx)⟩
/-- `lpObjective hA₁ hA₂ '' alignedPolyhedron V₁ V₂ k` is bounded above. -/
theorem alignedPolyhedron_bddAbove {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    BddAbove (lpObjective hA₁ hA₂ '' alignedPolyhedron V₁ V₂ k) :=
  bddAbove_lpObjective_image_of_subset hA₁ hA₂ fun _ hx ↦ (mem_alignedPolyhedron_iff.mp hx).1

/-- Linear programming upper bound on Ky Fan eigenvalue sums: for Hermitian `A₁, A₂` on `ℂ^d`,
any spectral flags `V₁, V₂`, and `k ≤ d`, `s_k(A₁ + A₂) ≤ u_k(A₁, A₂)`. -/
theorem linear_programming_bound {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) : opKyFanSum k (hA₁.add hA₂) ≤ lpBound V₁ V₂ k := by
  obtain ⟨W, hWdim, hWeq⟩ := (opKyFanSum_eq_max_re_trace_subspaceProj (hA₁.add hA₂) hk).2
  rw [← hWeq, re_trace_subspaceProj_mul_add_eq_lpObjective W V₁ V₂, lpBound_def]
  exact le_csSup (alignedPolyhedron_bddAbove V₁ V₂)
    ⟨overlapVec W V₁ V₂, overlapVec_mem_alignedPolyhedron W hWdim V₁ V₂, rfl⟩
/-- `lpBound V₁ V₂ k ≤ s_k(A₁) + s_k(A₂)` whenever `k ≤ d`. -/
theorem lpBound_le_opKyFanSum_add {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) : lpBound V₁ V₂ k ≤ opKyFanSum k hA₁ + opKyFanSum k hA₂ := by
  rw [lpBound_def]; refine csSup_le ((alignedPolyhedron_nonempty V₁ V₂ hk).image _) ?_
  rintro _ ⟨_, hx, rfl⟩
  exact lpObjective_le_opKyFanSum_add_of_mem_basicPolyhedron hA₁ hA₂
    (mem_alignedPolyhedron_iff.mp hx).1
/-- Any relaxation `P_1^{(k)} ⊆ P ⊆ P_0^{(k)}` yields an LP optimum sandwiching `s_k(A₁ + A₂)` and
`s_k(A₁) + s_k(A₂)`. -/
theorem lpBound_le_of_alignedPolyhedron_subset {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (hk : k ≤ d) {P : Set (Fin d ⊕ Fin d → ℝ)} (h₁ : alignedPolyhedron V₁ V₂ k ⊆ P)
    (h₂ : P ⊆ basicPolyhedron d k) : opKyFanSum k (hA₁.add hA₂) ≤ lpBound V₁ V₂ k ∧
      lpBound V₁ V₂ k ≤ sSup (lpObjective hA₁ hA₂ '' P) ∧
      sSup (lpObjective hA₁ hA₂ '' P) ≤ opKyFanSum k hA₁ + opKyFanSum k hA₂ :=
  ⟨linear_programming_bound V₁ V₂ hk, by
    rw [lpBound_def]; exact csSup_le_csSup (bddAbove_lpObjective_image_of_subset hA₁ hA₂ h₂)
      ((alignedPolyhedron_nonempty V₁ V₂ hk).image _) (Set.image_mono h₁),
   csSup_le (((alignedPolyhedron_nonempty V₁ V₂ hk).mono h₁).image _) fun _ ⟨_, hx, h⟩ ↦
      h ▸ lpObjective_le_opKyFanSum_add_of_mem_basicPolyhedron hA₁ hA₂ (h₂ hx)⟩
/-- Pointwise dominance of alignment terms implies inclusion of alignment-constrained polyhedra. -/
theorem alignedPolyhedron_subset_of_alignmentTerm_le {d k : ℕ}
    {A₁ A₂ B₁ B₂ : Matrix (Fin d) (Fin d) ℂ} {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian}
    {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂)
    (W₁ : SpectralFlag hB₁) (W₂ : SpectralFlag hB₂)
    (hα : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ ≤ alignmentTermVal W₁ W₂ k ℓ₁ ℓ₂) :
    alignedPolyhedron V₁ V₂ k ⊆ alignedPolyhedron W₁ W₂ k := fun _ hx ↦ by
  rw [mem_alignedPolyhedron_iff] at hx ⊢
  exact ⟨hx.1, fun ℓ₁ ℓ₂ h1 h2 h3 h4 ↦ (hx.2 ℓ₁ ℓ₂ h1 h2 h3 h4).trans (hα ℓ₁ ℓ₂ h1 h2 h3 h4)⟩
/-- Monotonicity of `lpBound` under pointwise alignment-term comparison for isospectral pairs. -/
theorem lpBound_le_of_alignmentTerm_le {d k : ℕ} {A₁ A₂ B₁ B₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian}
    (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) (W₁ : SpectralFlag hB₁) (W₂ : SpectralFlag hB₂)
    (hk : k ≤ d) (heq₁ : sortedEigenvalues hA₁ = sortedEigenvalues hB₁)
    (heq₂ : sortedEigenvalues hA₂ = sortedEigenvalues hB₂)
    (hα : ∀ ℓ₁ ℓ₂ : ℕ, 1 ≤ ℓ₁ → ℓ₁ ≤ d → 1 ≤ ℓ₂ → ℓ₂ ≤ d →
      alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ ≤ alignmentTermVal W₁ W₂ k ℓ₁ ℓ₂) :
    lpBound V₁ V₂ k ≤ lpBound W₁ W₂ k := by
  have hobj : lpObjective hA₁ hA₂ = lpObjective hB₁ hB₂ := by
    ext x; rw [lpObjective_apply, lpObjective_apply, heq₁, heq₂]
  rw [lpBound_def, lpBound_def, hobj]; exact csSup_le_csSup (alignedPolyhedron_bddAbove W₁ W₂)
    ((alignedPolyhedron_nonempty V₁ V₂ hk).image _)
    (Set.image_mono (alignedPolyhedron_subset_of_alignmentTerm_le V₁ V₂ W₁ W₂ hα))
/-- Symmetry of alignment terms in `(V₁, ℓ₁)` and `(V₂, ℓ₂)`. -/
theorem alignmentTermVal_comm {d k ℓ₁ ℓ₂ : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    alignmentTermVal V₁ V₂ k ℓ₁ ℓ₂ = alignmentTermVal V₂ V₁ k ℓ₂ ℓ₁ := by
  have h1 := (isHermitian_topEigProj V₁ ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
  have h2 := (isHermitian_topEigProj V₂ ℓ₂).add (isHermitian_topEigProj V₁ ℓ₁)
  rw [alignmentTermVal_eq V₁ V₂ k ℓ₁ ℓ₂ h1, alignmentTermVal_eq V₂ V₁ k ℓ₂ ℓ₁ h2,
    opKyFanSum_def, opKyFanSum_def]
  simp [Matrix.IsHermitian.eigenvalues₀_congr (add_comm _ _) h1 h2]
/-- Symmetry of `lpBound` in the two summands. -/
theorem lpBound_comm {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ : SpectralFlag hA₁) (V₂ : SpectralFlag hA₂) :
    lpBound V₁ V₂ k = lpBound V₂ V₁ k := by
  have hswap : ∀ {B₁ B₂ : Matrix (Fin d) (Fin d) ℂ} {hB₁ : B₁.IsHermitian} {hB₂ : B₂.IsHermitian}
      (U₁ : SpectralFlag hB₁) (U₂ : SpectralFlag hB₂),
      lpObjective hB₁ hB₂ '' alignedPolyhedron U₁ U₂ k ⊆
        lpObjective hB₂ hB₁ '' alignedPolyhedron U₂ U₁ k := by
    rintro B₁ B₂ hB₁ hB₂ U₁ U₂ _ ⟨x, hx, rfl⟩
    refine ⟨x ∘ Equiv.sumComm (Fin d) (Fin d), ?_, by simp [lpObjective_apply, add_comm]⟩
    rw [mem_alignedPolyhedron_iff] at hx ⊢; refine ⟨?_, fun ℓ₁ ℓ₂ h1 h2 h3 h4 ↦ ?_⟩
    · rw [mem_basicPolyhedron_iff] at hx ⊢
      exact ⟨fun z ↦ hx.1.1 (Equiv.sumComm _ _ z), hx.1.2.2, hx.1.2.1⟩
    · simpa [Function.comp_apply, add_comm, alignmentTermVal_comm U₂ U₁] using
        hx.2 ℓ₂ ℓ₁ h3 h4 h1 h2
  rw [lpBound_def, lpBound_def, Set.Subset.antisymm (hswap V₁ V₂) (hswap V₂ V₁)]
private lemma mem_iff_val_lt_card_of_downward {d : ℕ} {s : Finset (Fin d)}
    (hs : ∀ a b : Fin d, b ∈ s → a ≤ b → a ∈ s) (j : Fin d) : j ∈ s ↔ (j : ℕ) < s.card := by
  refine ⟨fun hj ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra hle
    have hsub : Finset.univ.filter (fun a : Fin d ↦ (a : ℕ) < (j : ℕ) + 1) ⊆ s :=
      fun a ha ↦ hs a j hj (Nat.lt_succ_iff.mp (Finset.mem_filter.mp ha).2)
    have := Finset.card_le_card hsub; rw [card_filter_lt (Nat.succ_le_of_lt j.2)] at this; omega
  · by_contra hj
    have hsub : s ⊆ Finset.univ.filter (fun a : Fin d ↦ (a : ℕ) < (j : ℕ)) := fun a ha ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by by_contra hge; exact hj (hs j a ha (Nat.le_of_not_lt hge))⟩
    have := Finset.card_le_card hsub; rw [card_filter_lt (le_of_lt j.2)] at this; omega
private lemma topEigProj_eq_of_strictDrop {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    {hA : A.IsHermitian} (V V' : SpectralFlag hA) {ℓ : ℕ}
    (hdrop : ∀ i j : Fin d, (i : ℕ) < ℓ → ℓ ≤ (j : ℕ) →
      sortedEigenvalues hA j < sortedEigenvalues hA i) : topEigProj V ℓ = topEigProj V' ℓ := by
  rw [topEigProj_eq_subspaceProj_topEigSpace, topEigProj_eq_subspaceProj_topEigSpace]; congr 1
  have hle : ∀ (U U' : SpectralFlag hA), topEigSpace U ℓ ≤ topEigSpace U' ℓ := fun U U' ↦ by
    rw [topEigSpace_def]; refine Submodule.span_le.mpr ?_; rintro _ ⟨i, hi, rfl⟩
    have horth : ∀ j : Fin d, ℓ ≤ (j : ℕ) → ⟪U'.vec j, U.vec i⟫_ℂ = 0 := fun j hj ↦ by
      have hmul : (sortedEigenvalues hA i : ℂ) * ⟪U'.vec j, U.vec i⟫_ℂ =
          (sortedEigenvalues hA j : ℂ) * ⟪U'.vec j, U.vec i⟫_ℂ := by
        calc (sortedEigenvalues hA i : ℂ) * ⟪U'.vec j, U.vec i⟫_ℂ
            = ⟪U'.vec j, A.toEuclideanLin (U.vec i)⟫_ℂ := by
              rw [show A.toEuclideanLin (U.vec i) = (sortedEigenvalues hA i : ℂ) • U.vec i from
                WithLp.ofLp_injective 2 (U.mulVec_eq i), inner_smul_right]
          _ = ⟪A.toEuclideanLin (U'.vec j), U.vec i⟫_ℂ :=
              (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA (U'.vec j) (U.vec i)).symm
          _ = (sortedEigenvalues hA j : ℂ) * ⟪U'.vec j, U.vec i⟫_ℂ := by
              rw [show A.toEuclideanLin (U'.vec j) = (sortedEigenvalues hA j : ℂ) • U'.vec j from
                WithLp.ofLp_injective 2 (U'.mulVec_eq j), inner_smul_left]; simp
      have hne : (sortedEigenvalues hA i : ℂ) - (sortedEigenvalues hA j : ℂ) ≠ 0 := fun h0 ↦ by
        have := Complex.ofReal_injective (sub_eq_zero.mp h0); linarith [hdrop i j hi hj]
      exact (mul_eq_zero.mp (by linear_combination hmul :
        ((sortedEigenvalues hA i : ℂ) - (sortedEigenvalues hA j : ℂ)) *
          ⟪U'.vec j, U.vec i⟫_ℂ = 0)).resolve_left hne
    rw [← U'.orthonormalBasis.sum_repr' (U.vec i)]; refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < ℓ
    · rw [SpectralFlag.orthonormalBasis_apply, topEigSpace_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [SpectralFlag.orthonormalBasis_apply, horth j (Nat.le_of_not_lt hj), zero_smul]
      exact Submodule.zero_mem _
  exact le_antisymm (hle V V') (hle V' V)
private lemma sum_range_max_min_eq_min {S : ℝ} (hS : 0 ≤ S) (m : ℕ) :
    ∑ r ∈ Finset.range m, max (0 : ℝ) (min 1 (S - (r : ℝ))) = min (m : ℝ) S := by
  induction m with
  | zero => simp [hS]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]; by_cases h1 : S ≤ (m : ℝ)
      · rw [min_eq_right h1, min_eq_right (by linarith), min_eq_right (by linarith),
          max_eq_left (by linarith), add_zero]
      · push Not at h1; by_cases h2 : S ≤ (m : ℝ) + 1
        · rw [min_eq_left (le_of_lt h1), min_eq_right h2, min_eq_right (by linarith),
            max_eq_right (by linarith)]; ring
        · push Not at h2
          rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2), min_eq_left (by linarith),
            max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
private lemma lpBound_le_of_spectralFlag_left {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ V₁' : SpectralFlag hA₁)
    (V₂ : SpectralFlag hA₂) (hk : k ≤ d) : lpBound V₁ V₂ k ≤ lpBound V₁' V₂ k := by
  rw [lpBound_def, lpBound_def]; refine csSup_le ((alignedPolyhedron_nonempty V₁ V₂ hk).image _) ?_
  rintro _ ⟨x, hx, rfl⟩; let lam := sortedEigenvalues hA₁
  have hlam : Antitone lam := sortedEigenvalues_antitone hA₁
  let blkStart : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin d ↦ lam i < lam j).card
  let blkEnd : Fin d → ℕ := fun i ↦ (Finset.univ.filter fun j : Fin d ↦ lam i ≤ lam j).card
  have hStart_iff : ∀ i j : Fin d, (j : ℕ) < blkStart i ↔ lam i < lam j := fun i j ↦ by
    simpa [blkStart] using (mem_iff_val_lt_card_of_downward
      (s := Finset.univ.filter fun r : Fin d ↦ lam i < lam r) (fun a b hb hab ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le (Finset.mem_filter.mp hb).2 (hlam hab)⟩) j).symm
  have hEnd_iff : ∀ i j : Fin d, (j : ℕ) < blkEnd i ↔ lam i ≤ lam j := fun i j ↦ by
    simpa [blkEnd] using (mem_iff_val_lt_card_of_downward
      (s := Finset.univ.filter fun r : Fin d ↦ lam i ≤ lam r) (fun a b hb hab ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_trans (Finset.mem_filter.mp hb).2 (hlam hab)⟩) j).symm
  have hEq_iff : ∀ i j : Fin d, lam j = lam i ↔ blkStart i ≤ (j : ℕ) ∧ (j : ℕ) < blkEnd i :=
    fun i j ↦ by rw [hEnd_iff, ← not_lt, hStart_iff]; constructor <;> intro h <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  have hStart_le : ∀ i : Fin d, blkStart i ≤ (i : ℕ) := fun i ↦ by
    by_contra h; exact lt_irrefl _ ((hStart_iff i i).mp (Nat.lt_of_not_le h))
  have hlt_End : ∀ i : Fin d, (i : ℕ) < blkEnd i := fun i ↦ (hEnd_iff i i).mpr le_rfl
  have hEnd_le : ∀ i : Fin d, blkEnd i ≤ d := fun i ↦ by
    simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin d ↦ lam i ≤ lam j)
  have hStart_drop : ∀ i a b : Fin d, (a : ℕ) < blkStart i → blkStart i ≤ (b : ℕ) →
      lam b < lam a := fun i a b ha hb ↦ by
    have : ¬ lam i < lam b := fun h ↦ absurd ((hStart_iff i b).mpr h) (not_lt_of_ge hb)
    linarith [(hStart_iff i a).mp ha]
  have hEnd_drop : ∀ i a b : Fin d, (a : ℕ) < blkEnd i → blkEnd i ≤ (b : ℕ) →
      lam b < lam a := fun i a b ha hb ↦ by
    have : ¬ lam i ≤ lam b := fun h ↦ absurd ((hEnd_iff i b).mpr h) (not_lt_of_ge hb)
    linarith [(hEnd_iff i a).mp ha]
  let blkMass : Fin d → ℝ := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i), x (Sum.inl j)
  let u' : Fin d → ℝ := fun i ↦ max 0 (min 1 (blkMass i - ((blkEnd i - 1 - (i : ℕ) : ℕ) : ℝ)))
  let x' : Fin d ⊕ Fin d → ℝ := Sum.elim u' (fun j ↦ x (Sum.inr j))
  have hx0 : ∀ i : Fin d, 0 ≤ x (Sum.inl i) ∧ x (Sum.inl i) ≤ 1 :=
    fun i ↦ (mem_basicPolyhedron_iff.mp (mem_alignedPolyhedron_iff.mp hx).1).1 (Sum.inl i)
  have hblk_suffix : ∀ (i₀ : Fin d) (ℓ : ℕ), blkStart i₀ ≤ ℓ → ℓ ≤ blkEnd i₀ →
      ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ ℓ ≤ (r : ℕ) ∧ (r : ℕ) < blkEnd i₀), u' j =
        min ((blkEnd i₀ - ℓ : ℕ) : ℝ) (blkMass i₀) := fun i₀ ℓ hℓa hℓb ↦ by
    calc ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ ℓ ≤ (r : ℕ) ∧ (r : ℕ) < blkEnd i₀), u' j
        = ∑ r ∈ Finset.range (blkEnd i₀ - ℓ), max (0 : ℝ) (min 1 (blkMass i₀ - (r : ℝ))) :=
          Finset.sum_bij (fun j _ ↦ blkEnd i₀ - 1 - (j : ℕ))
            (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
              exact Fin.ext (by omega))
            (fun r hr ↦ by
              have := Finset.mem_range.mp hr; have := hEnd_le i₀
              exact ⟨⟨blkEnd i₀ - 1 - r, by omega⟩, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by simp only; omega⟩)
            (fun j hj ↦ by
              have hj' := (Finset.mem_filter.mp hj).2
              have hl : lam j = lam i₀ := (hEq_iff i₀ j).mpr ⟨le_trans hℓa hj'.1, hj'.2⟩
              simp only [u', blkMass, blkEnd, hl])
      _ = min ((blkEnd i₀ - ℓ : ℕ) : ℝ) (blkMass i₀) :=
          sum_range_max_min_eq_min (Finset.sum_nonneg fun j _ ↦ (hx0 j).1) (blkEnd i₀ - ℓ)
  have hblk_total : ∀ i₀ : Fin d,
      ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i₀), u' j = blkMass i₀ := fun i₀ ↦ by
    have hfilt : (Finset.univ.filter fun r : Fin d ↦ lam r = lam i₀) =
        Finset.univ.filter fun r : Fin d ↦ blkStart i₀ ≤ (r : ℕ) ∧ (r : ℕ) < blkEnd i₀ := by
      ext r; simp [hEq_iff i₀ r]
    have hle_ab : blkStart i₀ ≤ blkEnd i₀ := le_of_lt (lt_of_le_of_lt (hStart_le i₀) (hlt_End i₀))
    rw [hfilt, hblk_suffix i₀ (blkStart i₀) le_rfl hle_ab]
    exact min_eq_right ((Finset.sum_le_sum fun r _ ↦ (hx0 r).2).trans_eq (by
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_Ico hle_ab (hEnd_le i₀)]))
  have hprefix_drop : ∀ ℓ : ℕ, (∀ a b : Fin d, (a : ℕ) < ℓ → ℓ ≤ (b : ℕ) → lam b < lam a) →
      ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < ℓ), u' j =
        ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < ℓ), x (Sum.inl j) := fun ℓ hdrop ↦ by
    let s := Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < ℓ
    rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (fun a ha ↦ Finset.mem_image_of_mem lam ha)]
    symm; rw [← Finset.sum_fiberwise_of_maps_to (g := lam)
      (fun a ha ↦ Finset.mem_image_of_mem lam ha)]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hv
    have hcomp : (s.filter fun r : Fin d ↦ lam r = lam i₀) =
        Finset.univ.filter fun r : Fin d ↦ lam r = lam i₀ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, and_iff_right_iff_imp]
      intro hr; by_contra hge
      linarith [hdrop i₀ r (Finset.mem_filter.mp hi₀).2 (Nat.le_of_not_lt hge)]
    rw [hcomp, hblk_total i₀]
  have hobj_eq : lpObjective hA₁ hA₂ x' = lpObjective hA₁ hA₂ x := by
    rw [lpObjective_apply, lpObjective_apply]; congr 1; simp only [x', Sum.elim_inl]
    rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (fun a ha ↦ Finset.mem_image_of_mem lam ha)]
    symm; rw [← Finset.sum_fiberwise_of_maps_to (g := lam)
      (fun a ha ↦ Finset.mem_image_of_mem lam ha)]; refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 : ∀ f : Fin d → ℝ,
        ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i₀), lam j * f j =
          lam i₀ * ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i₀), f j := fun f ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    change ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i₀), lam j * x (Sum.inl j) =
      ∑ j ∈ Finset.univ.filter (fun r : Fin d ↦ lam r = lam i₀), lam j * u' j
    rw [h1, h1, hblk_total i₀]
  have hpref_eq : ∀ m : ℕ, ∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < m), x (Sum.inl i) =
      ∑ i : Fin d, prefixInd m i * x (Sum.inl i) := fun m ↦ by
    simp only [prefixInd_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  have hx'_mem : x' ∈ alignedPolyhedron V₁' V₂ k := by
    have hxb := (mem_alignedPolyhedron_iff.mp hx).1; have hxa := (mem_alignedPolyhedron_iff.mp hx).2
    rw [mem_alignedPolyhedron_iff]; refine ⟨?_, fun ℓ₁ ℓ₂ h1 h2 h3 h4 ↦ ?_⟩
    · rw [mem_basicPolyhedron_iff] at hxb ⊢; refine ⟨fun z ↦ ?_, ?_, hxb.2.2⟩
      · cases z with
        | inl i => exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
        | inr j => exact hxb.1 (Sum.inr j)
      · have hd := hprefix_drop d (fun _ b _ hb ↦ absurd b.2 (not_lt_of_ge hb))
        have hf : (Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < d) = Finset.univ :=
          Finset.filter_true_of_mem fun r _ ↦ r.2
        simp only [x', Sum.elim_inl]; rw [← hf, hd, hf, hxb.2.1]
    · let i₀ : Fin d := ⟨ℓ₁ - 1, by omega⟩; let a := blkStart i₀; let b := blkEnd i₀
      have hi₀ : (i₀ : ℕ) = ℓ₁ - 1 := rfl; have hb_le : b ≤ d := hEnd_le i₀
      have ha_lt : a < ℓ₁ := by have := hStart_le i₀; omega
      have hle_b : ℓ₁ ≤ b := by have := hlt_End i₀; omega
      have hu'_pref : ∑ i : Fin d, prefixInd ℓ₁ i * u' i =
          max (∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < a), x (Sum.inl i))
            ((∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < b), x (Sum.inl i)) -
              ((b - ℓ₁ : ℕ) : ℝ)) := by
        simp only [prefixInd_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        have hsum1 : (∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < ℓ₁), u' i) +
            (∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ ℓ₁ ≤ (r : ℕ) ∧ (r : ℕ) < b), u' i) =
            ∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < b), x (Sum.inl i) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂; omega),
            show (Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < ℓ₁) ∪
              (Finset.univ.filter fun r : Fin d ↦ ℓ₁ ≤ (r : ℕ) ∧ (r : ℕ) < b) =
              Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < b from by
                ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                omega, hprefix_drop b (hEnd_drop i₀)]
        have hsum2 : (∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < a), x (Sum.inl i)) +
            blkMass i₀ = ∑ i ∈ Finset.univ.filter (fun r : Fin d ↦ (r : ℕ) < b), x (Sum.inl i) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun r h₁ h₂ ↦ by
            have := (Finset.mem_filter.mp h₁).2
            have := (hEq_iff i₀ r).mp (Finset.mem_filter.mp h₂).2; omega),
            show (Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < a) ∪
              (Finset.univ.filter fun r : Fin d ↦ lam r = lam i₀) =
              Finset.univ.filter fun r : Fin d ↦ (r : ℕ) < b from by
                ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                  hEq_iff i₀ r]; omega]
        have hsuf := hblk_suffix i₀ ℓ₁ (le_of_lt ha_lt) hle_b
        rcases le_total ((b - ℓ₁ : ℕ) : ℝ) (blkMass i₀) with hle | hge
        · rw [min_eq_left hle] at hsuf; rw [max_eq_right (by linarith)]; linarith
        · rw [min_eq_right hge] at hsuf; rw [max_eq_left (by linarith)]; linarith
      simp only [x', Sum.elim_inl, Sum.elim_inr]; rw [hu'_pref, max_add]; refine max_le ?_ ?_
      · by_cases ha0 : a = 0
        · simp only [ha0, Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
          rw [mem_basicPolyhedron_iff] at hxb
          have h1 : ∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j) ≤ (ℓ₂ : ℝ) :=
            (Finset.sum_le_sum fun j _ ↦ by
              have : 0 ≤ prefixInd ℓ₂ j := by simp [prefixInd_apply]; split_ifs <;> norm_num
              nlinarith [(hxb.1 (Sum.inr j)).2]).trans_eq (sum_prefixInd_eq h4)
          have h2 : ∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j) ≤ (k : ℝ) :=
            (Finset.sum_le_sum fun j _ ↦ by
              have : prefixInd ℓ₂ j ≤ 1 := by simp [prefixInd_apply]; split_ifs <;> norm_num
              nlinarith [(hxb.1 (Sum.inr j)).1]).trans_eq hxb.2.2
          have hv_le : ∑ j : Fin d, prefixInd ℓ₂ j * x (Sum.inr j) ≤ (min ℓ₂ k : ℝ) :=
            le_trans (le_min h1 h2) (by exact_mod_cast le_rfl)
          have hH := (isHermitian_topEigProj V₁' ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
          refine hv_le.trans ((opKyFanSum_topEigProj V₂ h4 k).symm.trans_le ?_)
          rw [alignmentTermVal_eq V₁' V₂ k ℓ₁ ℓ₂ hH]
          exact opKyFanSum_mono_of_posSemidef_sub k (isHermitian_topEigProj V₂ ℓ₂) hH
            (by simpa only [add_sub_cancel_right] using posSemidef_topEigProj V₁' ℓ₁)
        · have hcons := hxa a ℓ₂ (Nat.pos_of_ne_zero ha0) (le_trans (le_of_lt ha_lt) h2) h3 h4
          have hα_eq : alignmentTermVal V₁ V₂ k a ℓ₂ = alignmentTermVal V₁' V₂ k a ℓ₂ := by
            rw [alignmentTermVal_def, alignmentTermVal_def,
              topEigProj_eq_of_strictDrop V₁ V₁' (hStart_drop i₀)]
          have hHa := (isHermitian_topEigProj V₁' a).add (isHermitian_topEigProj V₂ ℓ₂)
          have hH1 := (isHermitian_topEigProj V₁' ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
          rw [hpref_eq a]; refine hcons.trans (hα_eq.trans_le ?_)
          rw [alignmentTermVal_eq V₁' V₂ k a ℓ₂ hHa, alignmentTermVal_eq V₁' V₂ k ℓ₁ ℓ₂ hH1]
          refine opKyFanSum_mono_of_posSemidef_sub k hHa hH1 ?_
          rw [add_sub_add_right_eq_sub]; exact topEigProj_mono V₁' (le_of_lt ha_lt)
      · have hcons := hxa b ℓ₂ (le_trans h1 hle_b) hb_le h3 h4
        have hα_eq : alignmentTermVal V₁ V₂ k b ℓ₂ = alignmentTermVal V₁' V₂ k b ℓ₂ := by
          rw [alignmentTermVal_def, alignmentTermVal_def,
            topEigProj_eq_of_strictDrop V₁ V₁' (hEnd_drop i₀)]
        have hdiff_psd := topEigProj_mono V₁' hle_b; have hdiff_H := hdiff_psd.isHermitian
        have hH1 := (isHermitian_topEigProj V₁' ℓ₁).add (isHermitian_topEigProj V₂ ℓ₂)
        have hHb := (isHermitian_topEigProj V₁' b).add (isHermitian_topEigProj V₂ ℓ₂)
        have hsubadd : alignmentTermVal V₁' V₂ k b ℓ₂ ≤
            alignmentTermVal V₁' V₂ k ℓ₁ ℓ₂ + opKyFanSum k hdiff_H := by
          rw [alignmentTermVal_eq V₁' V₂ k b ℓ₂ hHb, alignmentTermVal_eq V₁' V₂ k ℓ₁ ℓ₂ hH1]
          have hc : opKyFanSum k hHb = opKyFanSum k (hH1.add hdiff_H) := by
            rw [opKyFanSum_def, opKyFanSum_def]; simp [Matrix.IsHermitian.eigenvalues₀_congr
              (by abel : topEigProj V₁' b + topEigProj V₂ ℓ₂ =
                (topEigProj V₁' ℓ₁ + topEigProj V₂ ℓ₂) + (topEigProj V₁' b - topEigProj V₁' ℓ₁))
              hHb (hH1.add hdiff_H)]
          rw [hc]; exact opKyFanSum_add_le k hH1 hdiff_H
        have hdiff_le : opKyFanSum k hdiff_H ≤ ((b - ℓ₁ : ℕ) : ℝ) := by
          have htr : opKyFanSum k hdiff_H ≤ opKyFanSum d hdiff_H := by
            rw [opKyFanSum_eq_kyFanSum, opKyFanSum_eq_kyFanSum, kyFanSum_def, kyFanSum_def,
              decSort_sortedEigenvalues]
            exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ by simp) fun _ _ _ ↦ by
              rw [sortedEigenvalues_apply]; exact Matrix.PosSemidef.eigenvalues₀_nonneg hdiff_psd _
          rw [opKyFanSum_eq_re_trace le_rfl, Matrix.trace_sub, map_sub,
            re_trace_topEigProj V₁' hb_le, re_trace_topEigProj V₁' h2] at htr
          linarith [Nat.cast_sub (R := ℝ) hle_b]
        rw [hpref_eq b]; linarith
  rw [← hobj_eq]; exact le_csSup (alignedPolyhedron_bddAbove V₁' V₂) ⟨x', hx'_mem, rfl⟩

/-- The linear programming upper bound `lpBound V₁ V₂ k` is independent of the choice of spectral
decompositions `V₁, V₂` of `A₁, A₂`. -/
theorem lpBound_eq_of_spectralFlag {d k : ℕ} {A₁ A₂ : Matrix (Fin d) (Fin d) ℂ}
    {hA₁ : A₁.IsHermitian} {hA₂ : A₂.IsHermitian} (V₁ V₁' : SpectralFlag hA₁)
    (V₂ V₂' : SpectralFlag hA₂) (hk : k ≤ d) : lpBound V₁ V₂ k = lpBound V₁' V₂' k := by
  have h1 := le_antisymm (lpBound_le_of_spectralFlag_left V₁ V₁' V₂ hk)
    (lpBound_le_of_spectralFlag_left V₁' V₁ V₂ hk)
  refine h1.trans ?_; rw [lpBound_comm V₁' V₂, lpBound_comm V₁' V₂']
  exact le_antisymm (lpBound_le_of_spectralFlag_left V₂ V₂' V₁' hk)
    (lpBound_le_of_spectralFlag_left V₂' V₂ V₁' hk)

end AlignmentAndLPBound

end Papers.arxiv_2410_18254
