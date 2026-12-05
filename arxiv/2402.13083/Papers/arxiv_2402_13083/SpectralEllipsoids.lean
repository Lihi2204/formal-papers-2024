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

public import Papers.arxiv_2402_13083.Defs

import TauCeti.LinearAlgebra.Matrix.Range

/-!
# Rank-One PSD Matrices, Eigenvalue-Sum Ellipsoids, and Moore–Penrose Ellipsoid Rigidity

This module formalizes the rank-one characterizations, spectral ellipsoid minus-order dominance,
and Moore–Penrose ellipsoid rigidity from Section 2 of Gregor Dolinar, Dijana Ilišević, Bojan
Kuzma, and Janko Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with
respect to minus partial order"* (`arXiv:2402.13083v1`,
`MPO-PSD1.tex`), proved under standard Lean axioms:

1. **Rank-one positive semidefinite and orthogonal projection matrices** (Section 2):
   `rank_vecMulVec_of_ne_zero`, `posSemidef_and_rank_eq_one_iff`, and
   `isOrthProj_and_rank_eq_one_iff`.
2. **Eigenvalue-sum ellipsoid dominance** (Section 2, Lemma 2.2):
   `vecMulVec_star_self_minusLE_sum_orthonormal_iff` and the standard-basis specialization
   `vecMulVec_star_self_minusLE_sum_single_iff`.
3. **Moore–Penrose ellipsoids and rank-one determination of PSD matrices** (Section 2, Remark 2.3
   and equation (3)): `psdEllipsoid`, `isHermitian_vecMulVec_minusLE_iff_mem_psdEllipsoid`,
   `vecMulVec_minusLE_iff_mem_psdEllipsoid`, `psdEllipsoid_eq_iff`, `eq_iff_psdEllipsoid_eq`,
   `eq_iff_forall_vecMulVec_minusLE`, and `eq_iff_forall_rank_one_minusLE`.

## Main declarations

* `Papers.arxiv_2402_13083.rank_vecMulVec_of_ne_zero`,
  `Papers.arxiv_2402_13083.posSemidef_and_rank_eq_one_iff`,
  `Papers.arxiv_2402_13083.isOrthProj_and_rank_eq_one_iff`.
* `Papers.arxiv_2402_13083.vecMulVec_star_self_minusLE_sum_orthonormal_iff`,
  `Papers.arxiv_2402_13083.vecMulVec_star_self_minusLE_sum_single_iff`.
* `Papers.arxiv_2402_13083.psdEllipsoid`,
  `Papers.arxiv_2402_13083.isHermitian_vecMulVec_minusLE_iff_mem_psdEllipsoid`,
  `Papers.arxiv_2402_13083.vecMulVec_minusLE_iff_mem_psdEllipsoid`,
  `Papers.arxiv_2402_13083.psdEllipsoid_eq_iff`,
  `Papers.arxiv_2402_13083.eq_iff_psdEllipsoid_eq`,
  `Papers.arxiv_2402_13083.eq_iff_forall_vecMulVec_minusLE`,
  `Papers.arxiv_2402_13083.eq_iff_forall_rank_one_minusLE`.

## Source correspondence

* `MPO-PSD1.tex` (`arXiv:2402.13083v1`):
  - Section 2, rank-one positive semidefinite and orthogonal projection matrices (lines 225–246):
    `rank_vecMulVec_of_ne_zero`, `posSemidef_and_rank_eq_one_iff`,
    `isOrthProj_and_rank_eq_one_iff`.
  - `\label{lem:2.2}` / `\label{Lemma_ellipse}` and `\label{en_Lemma_ellipse}` (Lemma 2.2,
    lines 265–345): `vecMulVec_star_self_minusLE_sum_orthonormal_iff`,
    `vecMulVec_star_self_minusLE_sum_single_iff`.
  - `\label{rem:geometric}` and `\label{eq:ellipse}` (Remark 2.3 and equation (3), lines 347–381):
    `psdEllipsoid`, `isHermitian_vecMulVec_minusLE_iff_mem_psdEllipsoid`,
    `vecMulVec_minusLE_iff_mem_psdEllipsoid`, `psdEllipsoid_eq_iff`, `eq_iff_psdEllipsoid_eq`,
    `eq_iff_forall_vecMulVec_minusLE`, `eq_iff_forall_rank_one_minusLE`.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix PaperLib.Matrix
open scoped Matrix InnerProductSpace ComplexOrder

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

/-! ### 1. Rank-one positive semidefinite matrices and rank-one orthogonal projectors -/

section RankOneCharacterizations

/-- Over any field `K`, the outer product `vecMulVec x y` of two nonzero vectors has rank `1`. -/
theorem rank_vecMulVec_of_ne_zero {m n K : Type*} [Field K] [Fintype n]
    {x : m → K} {y : n → K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (Matrix.vecMulVec x y).rank = 1 := by
  classical
  have hy_ex : ∃ j : n, y j ≠ 0 := Function.ne_iff.mp hy
  obtain ⟨j, hj⟩ := hy_ex
  have hrange : LinearMap.range (Matrix.vecMulVec x y).mulVecLin =
      Submodule.span K ({x} : Set (m → K)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [mulVecLin_apply, vecMulVec_mulVec_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x))
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨(y j)⁻¹ • Pi.single j 1, ?_⟩
      rw [mulVecLin_apply, vecMulVec_mulVec_comm, dotProduct_smul, dotProduct_single_one,
        smul_eq_mul, inv_mul_cancel₀ hj, one_smul]
  rw [Matrix.rank, hrange, finrank_span_singleton hx]

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Characterization of rank-one positive semidefinite matrices.** A square matrix
`A : Matrix n n 𝕜` over `[RCLike 𝕜]` is positive semidefinite of rank `1` if and only if
`A = vecMulVec x (star x)` for some nonzero vector `x : n → 𝕜`. -/
theorem posSemidef_and_rank_eq_one_iff {A : Matrix n n 𝕜} :
    A.PosSemidef ∧ A.rank = 1 ↔ ∃ x : n → 𝕜, x ≠ 0 ∧ A = Matrix.vecMulVec x (star x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hA, hrank⟩
    classical
    have hA_ne : A ≠ 0 := by
      rintro rfl
      simp at hrank
    have hdiag_ex : ∃ i : n, A i i ≠ 0 := by
      by_contra! hzero
      apply hA_ne
      ext r c
      have hrc : (A *ᵥ Pi.single c 1) r = 0 := by
        have hdot : star (Pi.single c (1 : 𝕜)) ⬝ᵥ (A *ᵥ Pi.single c 1) = 0 := by
          simp [hzero c]
        exact congrFun (hA.dotProduct_mulVec_zero_iff.mp hdot) r
      simpa [mulVec_single_one] using hrc
    obtain ⟨i, hii_ne⟩ := hdiag_ex
    have hii_nonneg : 0 ≤ A i i := hA.diag_nonneg
    have hre_nonneg : 0 ≤ RCLike.re (A i i) := (RCLike.nonneg_iff.mp hii_nonneg).1
    have hAii_eq : ((RCLike.re (A i i) : ℝ) : 𝕜) = A i i := by
      apply RCLike.ext
      · simp
      · simp [(RCLike.nonneg_iff.mp hii_nonneg).2]
    have hre_pos : 0 < RCLike.re (A i i) :=
      lt_of_le_of_ne hre_nonneg fun h0 ↦ hii_ne (by rw [← hAii_eq, ← h0, RCLike.ofReal_zero])
    let s : ℝ := Real.sqrt (RCLike.re (A i i))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hre_pos
    have hs_ne : (s : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs_pos.ne'
    have hs_sq : (s : 𝕜) * (s : 𝕜) = A i i := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hre_nonneg, hAii_eq]
    let c : n → 𝕜 := A.col i
    have hc_ne : c ≠ 0 := fun h ↦ hii_ne (congrFun h i)
    have hc_mem : c ∈ LinearMap.range A.mulVecLin := Matrix.col_mem_range_mulVecLin A i
    have hspan_le : Submodule.span 𝕜 ({c} : Set (n → 𝕜)) ≤ LinearMap.range A.mulVecLin := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact hc_mem
    have hspan_eq : Submodule.span 𝕜 ({c} : Set (n → 𝕜)) = LinearMap.range A.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le ((finrank_span_singleton hc_ne).trans hrank.symm)
    let x : n → 𝕜 := fun k ↦ A k i / (s : 𝕜)
    have hx_ne : x ≠ 0 := by
      intro hx0
      have hxi := congrFun hx0 i
      dsimp [x] at hxi
      exact hii_ne ((div_eq_zero_iff.mp hxi).resolve_right hs_ne)
    refine ⟨x, hx_ne, ?_⟩
    ext k j
    have hcj : A.col j ∈ Submodule.span 𝕜 ({c} : Set (n → 𝕜)) :=
      hspan_eq.symm ▸ Matrix.col_mem_range_mulVecLin A j
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hcj
    have hμi : μ * A i i = A i j := congrFun hμ i
    have hμk : μ * A k i = A k j := congrFun hμ k
    have hAij : A i j = star (A j i) := (hA.isHermitian.apply i j).symm
    simp only [vecMulVec_apply, Pi.star_apply, x, map_div₀, RCLike.star_def, RCLike.conj_ofReal]
    rw [div_mul_div_comm, hs_sq, eq_div_iff hii_ne]
    calc A k j * A i i = (μ * A k i) * A i i := by rw [hμk]
      _ = A k i * (μ * A i i) := by ring
      _ = A k i * A i j := by rw [hμi]
      _ = A k i * (starRingEnd 𝕜) (A j i) := by rw [← RCLike.star_def, hAij]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, rank_vecMulVec_of_ne_zero hx (star_ne_zero.mpr hx)⟩
    simpa only [star_star] using posSemidef_vecMulVec_star_self (star x)

/-- **Characterization of rank-one orthogonal projection matrices.** A square matrix
`P : Matrix n n 𝕜` over `[RCLike 𝕜]` is an orthogonal projection of rank `1` if and only if
`P = vecMulVec x (star x)` for some unit vector `x : n → 𝕜` (`star x ⬝ᵥ x = 1`). -/
theorem isOrthProj_and_rank_eq_one_iff {P : Matrix n n 𝕜} :
    IsOrthProj P ∧ P.rank = 1 ↔
      ∃ x : n → 𝕜, star x ⬝ᵥ x = 1 ∧ P = Matrix.vecMulVec x (star x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hP, hrank⟩
    obtain ⟨x, hx, rfl⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨hP.posSemidef, hrank⟩
    refine ⟨x, ?_, rfl⟩
    have hIdem : (star x ⬝ᵥ x) • Matrix.vecMulVec x (star x) = Matrix.vecMulVec x (star x) := by
      simpa only [vecMulVec_mul_vecMulVec_comm] using hP.isIdempotentElem.eq
    have hEval := congrArg (· *ᵥ x) hIdem
    simp only [smul_mulVec, vecMulVec_mulVec_comm] at hEval
    have hxx : star x ⬝ᵥ x ≠ 0 := dotProduct_star_self_eq_zero.not.mpr hx
    exact smul_left_injective 𝕜 (smul_ne_zero hxx hx) (by simpa only [one_smul] using hEval)
  · rintro ⟨x, hx1, rfl⟩
    have hx : x ≠ 0 := by
      rintro rfl
      simp at hx1
    have hHerm : (Matrix.vecMulVec x (star x)).IsHermitian := by
      rw [IsHermitian, conjTranspose_vecMulVec, star_star]
    have hIdem : IsIdempotentElem (Matrix.vecMulVec x (star x)) := by
      rw [IsIdempotentElem, vecMulVec_mul_vecMulVec_comm, hx1, one_smul]
    exact ⟨isOrthProj_iff.mpr ⟨hHerm, hIdem⟩, rank_vecMulVec_of_ne_zero hx (star_ne_zero.mpr hx)⟩

end RankOneCharacterizations

/-! ### 2. Eigenvalue-sum ellipsoid dominance -/

section SpectralEllipsoid

/-- **Orthonormal spectral form of rank-one minus dominance.** Let `u : κ → n → 𝕜` be an
orthonormal family in `EuclideanSpace 𝕜 n` and `α : κ → ℝ` satisfy `0 < α k` for every `k`. For
`A = ∑ k : κ, (α k : 𝕜) • vecMulVec (u k) (star (u k))` and any nonzero vector `x : n → 𝕜`, one has
`(vecMulVec x (star x)).MinusLE A` if and only if `x = ∑ k : κ, β k • u k` for scalars `β : κ → 𝕜`
satisfying `∑ k : κ, ‖β k‖ ^ 2 / α k = 1`. -/
theorem vecMulVec_star_self_minusLE_sum_orthonormal_iff {n κ 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [Fintype κ] {u : κ → n → 𝕜}
    (hu : Orthonormal 𝕜 (fun k : κ ↦ WithLp.toLp 2 (u k)))
    {α : κ → ℝ} (hα : ∀ k : κ, 0 < α k) {A : Matrix n n 𝕜}
    (hA : A = ∑ k : κ, (α k : 𝕜) • Matrix.vecMulVec (u k) (star (u k)))
    {x : n → 𝕜} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).MinusLE A ↔
      ∃ β : κ → 𝕜, x = ∑ k : κ, β k • u k ∧ ∑ k : κ, ‖β k‖ ^ 2 / α k = 1 := by
  classical
  have horth : ∀ k l : κ, star (u k) ⬝ᵥ u l = if k = l then 1 else 0 := by
    intro k l
    have h := orthonormal_iff_ite.mp hu k l
    rwa [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      dotProduct_comm] at h
  have hAHerm : A.IsHermitian := by
    rw [hA]
    refine isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_sum Finset.univ fun k _ ↦ ?_)
    rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_eq_conjTranspose,
      conjTranspose_vecMulVec, star_star]
  have hAmul : ∀ z : n → 𝕜, A *ᵥ z = ∑ k : κ, ((α k : 𝕜) * (star (u k) ⬝ᵥ z)) • u k := by
    intro z
    rw [hA, sum_mulVec]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mulVec, vecMulVec_mulVec_comm, smul_smul]
  rw [vecMulVec_star_self_minusLE_iff hAHerm hx]
  refine ⟨?_, ?_⟩
  · rintro ⟨-, z, hzx, hxAz⟩
    let β : κ → 𝕜 := fun k ↦ (α k : 𝕜) * (star (u k) ⬝ᵥ z)
    have hxβ : x = ∑ k : κ, β k • u k := hxAz.trans (hAmul z)
    refine ⟨β, hxβ, ?_⟩
    have hzu : ∀ k : κ, star z ⬝ᵥ u k = star (β k) / (α k : 𝕜) := by
      intro k
      have hα_ne : (α k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hα k).ne'
      have h1 : star (u k) ⬝ᵥ z = β k / (α k : 𝕜) := by
        dsimp [β]; rw [mul_div_cancel_left₀ _ hα_ne]
      calc star z ⬝ᵥ u k = star (star (u k) ⬝ᵥ z) := star_dotProduct z (u k)
        _ = star (β k / (α k : 𝕜)) := by rw [h1]
        _ = star (β k) / (α k : 𝕜) := by
            rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal]
    have hcast : ((∑ k : κ, ‖β k‖ ^ 2 / α k : ℝ) : 𝕜) = ((1 : ℝ) : 𝕜) := by
      rw [RCLike.ofReal_one, RCLike.ofReal_sum, ← hzx, hxβ, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul, hzu k, mul_div_assoc', RCLike.ofReal_div,
        RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
    exact RCLike.ofReal_injective hcast
  · rintro ⟨β, hxβ, hsum⟩
    let z : n → 𝕜 := ∑ l : κ, (β l / (α l : 𝕜)) • u l
    have huz : ∀ k : κ, star (u k) ⬝ᵥ z = β k / (α k : 𝕜) := by
      intro k
      simp only [z, dotProduct_sum, dotProduct_smul, horth k, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hAz : A *ᵥ z = x := by
      rw [hAmul z, hxβ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hα_ne : (α k : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hα k).ne'
      rw [huz k, mul_div_cancel₀ _ hα_ne]
    refine ⟨⟨z, hAz⟩, z, ?_, hAz.symm⟩
    rw [hxβ, dotProduct_sum]
    calc (∑ k : κ, star z ⬝ᵥ (β k • u k))
        = ∑ k : κ, ((‖β k‖ ^ 2 / α k : ℝ) : 𝕜) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hzk : star z ⬝ᵥ u k = star (β k) / (α k : 𝕜) := by
            calc star z ⬝ᵥ u k = star (star (u k) ⬝ᵥ z) := star_dotProduct z (u k)
              _ = star (β k / (α k : 𝕜)) := by rw [huz k]
              _ = star (β k) / (α k : 𝕜) := by
                  rw [star_div₀, RCLike.star_def, RCLike.conj_ofReal]
          rw [dotProduct_smul, smul_eq_mul, hzk, mul_div_assoc', RCLike.ofReal_div,
            RCLike.ofReal_pow, RCLike.star_def, RCLike.mul_conj]
      _ = ((∑ k : κ, ‖β k‖ ^ 2 / α k : ℝ) : 𝕜) := (RCLike.ofReal_sum _ _).symm
      _ = 1 := by rw [hsum, RCLike.ofReal_one]

/-- **Standard-basis eigenvalue-sum ellipsoid characterization.** Let `idx : Fin j → n` be
injective and `α : Fin j → ℝ` satisfy `0 < α k` for every `k`. For
`A = ∑ k : Fin j, (α k : 𝕜) • vecMulVec (Pi.single (idx k) 1) (star (Pi.single (idx k) 1))` and any
nonzero vector `x : n → 𝕜`, `(vecMulVec x (star x)).MinusLE A` holds if and only if there exists
`β : Fin j → 𝕜` such that `x = ∑ k : Fin j, β k • Pi.single (idx k) 1` and
`∑ k : Fin j, ‖β k‖ ^ 2 / α k = 1`. -/
theorem vecMulVec_star_self_minusLE_sum_single_iff {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {j : ℕ} {idx : Fin j → n} (hidx : Function.Injective idx)
    {α : Fin j → ℝ} (hα : ∀ k : Fin j, 0 < α k) {A : Matrix n n 𝕜}
    (hA : A = ∑ k : Fin j,
      (α k : 𝕜) • Matrix.vecMulVec (Pi.single (idx k) 1) (star (Pi.single (idx k) 1)))
    {x : n → 𝕜} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).MinusLE A ↔
      ∃ β : Fin j → 𝕜,
        x = ∑ k : Fin j, β k • Pi.single (idx k) 1 ∧ ∑ k : Fin j, ‖β k‖ ^ 2 / α k = 1 := by
  have hu : Orthonormal 𝕜
      (fun k : Fin j ↦ WithLp.toLp 2 (Pi.single (idx k) (1 : 𝕜) : n → 𝕜)) := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      dotProduct_comm]
    have hst : star (Pi.single (idx k) (1 : 𝕜) : n → 𝕜) = Pi.single (idx k) 1 := by
      ext m; by_cases hm : m = idx k <;> simp [hm]
    rw [hst, single_dotProduct, one_mul]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, Pi.single_eq_of_ne (hidx.ne hkl)]
  exact vecMulVec_star_self_minusLE_sum_orthonormal_iff hu hα hA hx

end SpectralEllipsoid

/-! ### 3. Moore–Penrose ellipsoids and rank-one determination of PSD matrices -/

section PsdEllipsoid

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Moore–Penrose ellipsoid** `𝔈_A = {x ∈ Im A : x* A† x = 1}` induced by a square matrix
`A : Matrix n n 𝕜`. -/
noncomputable def psdEllipsoid (A : Matrix n n 𝕜) : Set (n → 𝕜) :=
  {x | x ∈ LinearMap.range A.mulVecLin ∧ star x ⬝ᵥ (A.pinv *ᵥ x) = 1}

/-- Definitional unfolding of `psdEllipsoid`. -/
theorem psdEllipsoid_def (A : Matrix n n 𝕜) :
    psdEllipsoid A = {x | x ∈ LinearMap.range A.mulVecLin ∧ star x ⬝ᵥ (A.pinv *ᵥ x) = 1} := by
  rfl

/-- Membership characterization for `psdEllipsoid`. -/
@[simp, grind =]
theorem mem_psdEllipsoid_iff {A : Matrix n n 𝕜} {x : n → 𝕜} :
    x ∈ psdEllipsoid A ↔ x ∈ LinearMap.range A.mulVecLin ∧ star x ⬝ᵥ (A.pinv *ᵥ x) = 1 := by
  rfl

/-- The zero vector never belongs to `psdEllipsoid A`. -/
theorem zero_notMem_psdEllipsoid (A : Matrix n n 𝕜) : (0 : n → 𝕜) ∉ psdEllipsoid A := by
  simp

/-- The Moore–Penrose ellipsoid of the zero matrix is empty. -/
@[simp]
theorem psdEllipsoid_zero : psdEllipsoid (0 : Matrix n n 𝕜) = ∅ := by
  ext x
  simp

/-- Central symmetry (`x ↦ -x`) of `psdEllipsoid`. -/
theorem neg_mem_psdEllipsoid_iff {A : Matrix n n 𝕜} {x : n → 𝕜} :
    -x ∈ psdEllipsoid A ↔ x ∈ psdEllipsoid A := by
  simp only [mem_psdEllipsoid_iff, neg_mem_iff, star_neg, mulVec_neg, neg_dotProduct_neg]

/-- For a Hermitian matrix `A : Matrix n n 𝕜` and any nonzero vector `x : n → 𝕜`,
`(vecMulVec x (star x)).MinusLE A` holds if and only if `x ∈ psdEllipsoid A`. -/
theorem isHermitian_vecMulVec_minusLE_iff_mem_psdEllipsoid {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) {x : n → 𝕜} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).MinusLE A ↔ x ∈ psdEllipsoid A := by
  rw [vecMulVec_star_self_minusLE_iff hA hx, mem_psdEllipsoid_iff]
  have hPinvH : A.pinv.IsHermitian := by
    rw [IsHermitian, ← pinv_conjTranspose, hA.eq]
  refine and_congr_right fun hxRange ↦ ⟨?_, ?_⟩
  · rintro ⟨z, hzx, rfl⟩
    rw [mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      ← Matrix.mul_assoc, hA.eq, mul_pinv_mul_self, hzx]
  · intro hpinv
    obtain ⟨u, hu⟩ := hxRange
    rw [mulVecLin_apply] at hu
    refine ⟨A.pinv *ᵥ x, ?_, ?_⟩
    · rw [star_mulVec, ← dotProduct_mulVec, hPinvH.eq, hpinv]
    · rw [← hu, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]

/-- **Ellipsoid characterization of rank-one PSD minus dominance.** For a positive semidefinite
matrix `A : Matrix n n 𝕜` and a nonzero vector `x : n → 𝕜`, `(vecMulVec x (star x)).MinusLE A`
holds if and only if `x ∈ psdEllipsoid A`. -/
theorem vecMulVec_minusLE_iff_mem_psdEllipsoid {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) {x : n → 𝕜} (hx : x ≠ 0) :
    (Matrix.vecMulVec x (star x)).MinusLE A ↔ x ∈ psdEllipsoid A :=
  isHermitian_vecMulVec_minusLE_iff_mem_psdEllipsoid hA.isHermitian hx

private lemma exists_pos_smul_mem_psdEllipsoid {M : Matrix n n 𝕜}
    (hM : M.PosSemidef) {x : n → 𝕜} (hxRange : x ∈ LinearMap.range M.mulVecLin) (hx : x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ (c : 𝕜) • x ∈ psdEllipsoid M := by
  have ⟨z, hz⟩ := hxRange
  rw [mulVecLin_apply] at hz
  have hq_eq : star x ⬝ᵥ (M.pinv *ᵥ x) = star z ⬝ᵥ (M *ᵥ z) := by
    rw [← hz, mulVec_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec,
      ← Matrix.mul_assoc, hM.isHermitian.eq, mul_pinv_mul_self]
  have hq_nonneg : 0 ≤ star x ⬝ᵥ (M.pinv *ᵥ x) := hq_eq ▸ hM.dotProduct_mulVec_nonneg z
  have hq_ne : star x ⬝ᵥ (M.pinv *ᵥ x) ≠ 0 := by
    rw [hq_eq, ne_eq, hM.dotProduct_mulVec_zero_iff, hz]
    exact hx
  let r : ℝ := RCLike.re (star x ⬝ᵥ (M.pinv *ᵥ x))
  have hr_nonneg : 0 ≤ r := (RCLike.nonneg_iff.mp hq_nonneg).1
  have hr_eq : (r : 𝕜) = star x ⬝ᵥ (M.pinv *ᵥ x) := by
    apply RCLike.ext
    · simp [r]
    · simp [(RCLike.nonneg_iff.mp hq_nonneg).2]
  have hr_pos : 0 < r :=
    lt_of_le_of_ne hr_nonneg fun h0 ↦ hq_ne (by rw [← hr_eq, ← h0, RCLike.ofReal_zero])
  let c : ℝ := (Real.sqrt r)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hr_pos)
  refine ⟨c, hc_pos, mem_psdEllipsoid_iff.mpr ⟨Submodule.smul_mem _ _ hxRange, ?_⟩⟩
  rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, RCLike.star_def,
    RCLike.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul, ← hr_eq,
    ← RCLike.ofReal_mul]
  have hc_sq : c * c * r = 1 := by
    dsimp [c]
    rw [← mul_inv, Real.mul_self_sqrt hr_nonneg, inv_mul_cancel₀ hr_pos.ne']
  rw [hc_sq, RCLike.ofReal_one]

private lemma isOrthProj_mul_pinv (M : Matrix n n 𝕜) : IsOrthProj (M * M.pinv) :=
  isOrthProj_iff.mpr ⟨isHermitian_mul_pinv M,
    (isMoorePenroseInverse_pinv M).isInnerInverse.isIdempotentElem_mul_left⟩

private lemma range_mul_pinv_eq (M : Matrix n n 𝕜) :
    LinearMap.range (M * M.pinv).mulVecLin = LinearMap.range M.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range M.pinv.mulVecLin M.mulVecLin
  · rintro _ ⟨u, rfl⟩
    refine ⟨M *ᵥ u, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]

private lemma isHermitian_mul_pinv_comm {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    M * M.pinv = M.pinv * M := by
  calc M * M.pinv = (M * M.pinv)ᴴ := (isHermitian_mul_pinv M).eq.symm
    _ = M.pinvᴴ * Mᴴ := conjTranspose_mul M M.pinv
    _ = Mᴴ.pinv * Mᴴ := by rw [pinv_conjTranspose]
    _ = M.pinv * M := by rw [hM.eq]

private lemma isHermitian_conjTranspose_mul_pinv_sandwich {M : Matrix n n 𝕜}
    (hM : M.IsHermitian) :
    (M * M.pinv)ᴴ * M.pinv * (M * M.pinv) = M.pinv := by
  calc (M * M.pinv)ᴴ * M.pinv * (M * M.pinv)
      = (M * M.pinv) * M.pinv * (M * M.pinv) := by rw [(isHermitian_mul_pinv M).eq]
    _ = (M.pinv * M * M.pinv) * (M * M.pinv) := by rw [isHermitian_mul_pinv_comm hM]
    _ = M.pinv * (M * M.pinv) := by rw [pinv_mul_self_mul_pinv]
    _ = M.pinv * M * M.pinv := (Matrix.mul_assoc M.pinv M M.pinv).symm
    _ = M.pinv := pinv_mul_self_mul_pinv M

private lemma eq_zero_of_isHermitian_forall_dotProduct_mulVec_zero {D : Matrix n n 𝕜}
    (hD : D.IsHermitian) (h : ∀ v : n → 𝕜, star v ⬝ᵥ (D *ᵥ v) = 0) : D = 0 := by
  classical
  have hst : ∀ k : n, star (Pi.single k (1 : 𝕜) : n → 𝕜) = Pi.single k 1 := by
    intro k; ext m; by_cases hm : m = k <;> simp [hm]
  have hdiag : ∀ i : n, D i i = 0 := fun i ↦ by
    simpa [hst i, mulVec_single_one] using h (Pi.single i 1)
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · let z : 𝕜 := D i j
    let c : 𝕜 := star z
    let v : n → 𝕜 := Pi.single i 1 + c • Pi.single j 1
    have hv : star v ⬝ᵥ (D *ᵥ v) = c * D i j + star c * D j i := by
      simp only [v, star_add, star_smul, hst, mulVec_add, mulVec_smul, mulVec_single_one,
        add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, single_dotProduct,
        one_mul, Matrix.col_apply, smul_eq_mul, hdiag i, hdiag j, mul_zero, add_zero, zero_add]
      ring
    have h0 : c * D i j + star c * D j i = 0 := hv.symm.trans (h v)
    have hDji : D j i = star z := (hD.apply j i).symm
    have h0' : star z * z + z * star z = 0 := by
      simpa only [c, z, hDji, star_star] using h0
    have hsq : ((2 * ‖z‖ ^ 2 : ℝ) : 𝕜) = 0 := by
      calc ((2 * ‖z‖ ^ 2 : ℝ) : 𝕜)
          = ((‖z‖ ^ 2 : ℝ) : 𝕜) + ((‖z‖ ^ 2 : ℝ) : 𝕜) := by
              rw [two_mul, RCLike.ofReal_add]
        _ = z * star z + z * star z := by
              rw [RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.star_def]
        _ = star z * z + z * star z := by rw [mul_comm z (star z)]
        _ = 0 := h0'
    have hreal : 2 * ‖z‖ ^ 2 = 0 := RCLike.ofReal_eq_zero.mp hsq
    have hnorm : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    exact norm_eq_zero.mp hnorm

/-- **Moore–Penrose ellipsoid rigidity for positive semidefinite matrices.** Two positive
semidefinite matrices `A, B : Matrix n n 𝕜` have the same ellipsoid `psdEllipsoid` if and only if
`A = B`. -/
theorem psdEllipsoid_eq_iff {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    psdEllipsoid A = psdEllipsoid B ↔ A = B := by
  refine ⟨fun hE ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hRange : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin := by
    refine le_antisymm ?_ ?_
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · obtain ⟨c, hc_pos, hcx⟩ := exists_pos_smul_mem_psdEllipsoid hA hx hx0
        rw [hE, mem_psdEllipsoid_iff] at hcx
        have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
        have hmem := Submodule.smul_mem B.mulVecLin.range (c : 𝕜)⁻¹ hcx.1
        rwa [inv_smul_smul₀ hc_ne] at hmem
    · intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Submodule.zero_mem _
      · obtain ⟨c, hc_pos, hcx⟩ := exists_pos_smul_mem_psdEllipsoid hB hx hx0
        rw [← hE, mem_psdEllipsoid_iff] at hcx
        have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
        have hmem := Submodule.smul_mem A.mulVecLin.range (c : 𝕜)⁻¹ hcx.1
        rwa [inv_smul_smul₀ hc_ne] at hmem
  have hQuadOnRange : ∀ x ∈ LinearMap.range A.mulVecLin,
      star x ⬝ᵥ (A.pinv *ᵥ x) = star x ⬝ᵥ (B.pinv *ᵥ x) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · obtain ⟨c, hc_pos, hcxA⟩ := exists_pos_smul_mem_psdEllipsoid hA hx hx0
      have hcxB : (c : 𝕜) • x ∈ psdEllipsoid B := hE ▸ hcxA
      have h1A := (mem_psdEllipsoid_iff.mp hcxA).2
      have h1B := (mem_psdEllipsoid_iff.mp hcxB).2
      have hEq : star ((c : 𝕜) • x) ⬝ᵥ (A.pinv *ᵥ ((c : 𝕜) • x)) =
          star ((c : 𝕜) • x) ⬝ᵥ (B.pinv *ᵥ ((c : 𝕜) • x)) := h1A.trans h1B.symm
      simp only [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        ← mul_assoc] at hEq
      have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hc_pos.ne'
      have hcc_ne : (c : 𝕜) * star (c : 𝕜) ≠ 0 := mul_ne_zero hc_ne (star_ne_zero.mpr hc_ne)
      exact mul_left_cancel₀ hcc_ne hEq
  let P : Matrix n n 𝕜 := A * A.pinv
  have hPQ : P = B * B.pinv :=
    (isOrthProj_mul_pinv A).eq_of_range_mulVecLin_eq (isOrthProj_mul_pinv B)
      ((range_mul_pinv_eq A).trans (hRange.trans (range_mul_pinv_eq B).symm))
  have hPinvA : Pᴴ * A.pinv * P = A.pinv :=
    isHermitian_conjTranspose_mul_pinv_sandwich hA.isHermitian
  have hPinvB : Pᴴ * B.pinv * P = B.pinv :=
    hPQ.symm ▸ isHermitian_conjTranspose_mul_pinv_sandwich hB.isHermitian
  have hQuadAll : ∀ v : n → 𝕜, star v ⬝ᵥ ((A.pinv - B.pinv) *ᵥ v) = 0 := by
    intro v
    have hPv : P *ᵥ v ∈ LinearMap.range A.mulVecLin := by
      rw [← range_mul_pinv_eq A]
      exact ⟨v, rfl⟩
    have hA_v : star v ⬝ᵥ (A.pinv *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (A.pinv *ᵥ (P *ᵥ v)) := by
      conv_lhs => rw [← hPinvA]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    have hB_v : star v ⬝ᵥ (B.pinv *ᵥ v) = star (P *ᵥ v) ⬝ᵥ (B.pinv *ᵥ (P *ᵥ v)) := by
      conv_lhs => rw [← hPinvB]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [sub_mulVec, dotProduct_sub, hA_v, hB_v, hQuadOnRange (P *ᵥ v) hPv, sub_self]
  have hAH : A.pinv.IsHermitian := by rw [IsHermitian, ← pinv_conjTranspose, hA.isHermitian.eq]
  have hBH : B.pinv.IsHermitian := by rw [IsHermitian, ← pinv_conjTranspose, hB.isHermitian.eq]
  have hPinvEq : A.pinv = B.pinv :=
    sub_eq_zero.mp (eq_zero_of_isHermitian_forall_dotProduct_mulVec_zero (hAH.sub hBH) hQuadAll)
  calc A = A.pinv.pinv := (pinv_pinv A).symm
    _ = B.pinv.pinv := by rw [hPinvEq]
    _ = B := pinv_pinv B

/-- Symmetric form of `psdEllipsoid_eq_iff`. -/
theorem eq_iff_psdEllipsoid_eq {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A = B ↔ psdEllipsoid A = psdEllipsoid B :=
  (psdEllipsoid_eq_iff hA hB).symm

/-- **Determination of positive semidefinite matrices by rank-one outer products.** Two positive
semidefinite matrices `A, B : Matrix n n 𝕜` are equal if and only if they dominate the same rank-one
positive semidefinite matrices `vecMulVec x (star x)` (`x ≠ 0`) in the minus partial order. -/
theorem eq_iff_forall_vecMulVec_minusLE {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A = B ↔
      ∀ x : n → 𝕜, x ≠ 0 →
        ((Matrix.vecMulVec x (star x)).MinusLE A ↔ (Matrix.vecMulVec x (star x)).MinusLE B) := by
  rw [eq_iff_psdEllipsoid_eq hA hB]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [vecMulVec_minusLE_iff_mem_psdEllipsoid hA hx,
      vecMulVec_minusLE_iff_mem_psdEllipsoid hB hx, h]
  · ext x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid hA hx,
        ← vecMulVec_minusLE_iff_mem_psdEllipsoid hB hx]
      exact h x hx

/-- **Determination of positive semidefinite matrices by rank-one PSD minus dominance.** Two
positive semidefinite matrices `A, B : Matrix n n 𝕜` are equal if and only if for every rank-one
positive semidefinite matrix `C : Matrix n n 𝕜`, `C.MinusLE A ↔ C.MinusLE B`. -/
theorem eq_iff_forall_rank_one_minusLE {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A = B ↔ ∀ C : Matrix n n 𝕜, C.PosSemidef → C.rank = 1 → (C.MinusLE A ↔ C.MinusLE B) := by
  rw [eq_iff_forall_vecMulVec_minusLE hA hB]
  refine ⟨fun h C hCPos hCRank ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨hCPos, hCRank⟩
    exact h x hx
  · have ⟨hPos, hRank⟩ := posSemidef_and_rank_eq_one_iff.mpr ⟨x, hx, rfl⟩
    exact h (Matrix.vecMulVec x (star x)) hPos hRank

end PsdEllipsoid

end Papers.arxiv_2402_13083
