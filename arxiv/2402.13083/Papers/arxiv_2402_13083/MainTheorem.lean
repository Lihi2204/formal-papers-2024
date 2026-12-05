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

public import Papers.arxiv_2402_13083.PlanarEllipses
public import Papers.arxiv_2402_13083.ProjectorReduction
public import Papers.arxiv_2402_13083.SpectralEllipsoids

import Papers.arxiv_2402_13083.EllipseRigidity

/-!
# Main Bi-Monotone Preserver Theorem (`arXiv:2402.13083v1`, Section 4b)

This module completes the formalization of Gregor Dolinar, Dijana Ilišević, Bojan Kuzma, and
Janko Marovt, *"Bi-monotone maps on the set of all variance-covariance matrices with respect to
minus partial order"* (`arXiv:2402.13083v1`, `MPO-PSD1.tex`),
proved under standard Lean axioms:

1. **Rank-two PSD ellipsoids and planar concentric ellipses** (Section 2 & Section 4, lines
   210–214 and 1273–1276): every positive semidefinite matrix `A` of rank `2` induces a subspace
   concentric ellipse `IsSubspaceConcentricEllipse (LinearMap.range A.mulVecLin) (psdEllipsoid A)`
   (`isSubspaceConcentricEllipse_psdEllipsoid`), and via `embedFin2` and `padFin2` onto
   `Π₀ = LinearMap.range (prefixProj n 2).mulVecLin`, positive definite `2 × 2` matrices `Q`
   correspond bijectively to rank-two PSD matrices with range `Π₀` via `Q ↦ padFin2 Q⁻¹`.
2. **Step 6: Orthogonal congruence normalization and rank-one rigidity** (Section 4, lines
   1265–1286): combining Mackey's projector reduction (`ProjectorReduction.lean`), Lemma 3.1's
   plane-preservation criterion (`PlanarEllipses.lean`), planar concentric ellipse rigidity
   (`EllipseRigidity.lean`), and Householder orthogonal reflections yields orthogonal matrices
   `U, V ∈ orthogonalGroup (Fin n) ℝ` such that `posSemidefCongr Uᵀ ∘ Φ ∘ posSemidefCongr Vᵀ`
   fixes every rank-one positive semidefinite matrix
   (`IsMinusBiMonotone.exists_orthogonal_congr_eq_on_rank_one`).
3. **Step 7, Theorem 2 (Main Result), and Theorem 1 (Golubić–Marovt)** (lines 197–206, 1138–1147,
   1288–1296): rank-one determination upgrades Step 6 to full identity
   (`IsMinusBiMonotone.eq_of_eq_on_rank_one`), characterizing all surjective minus bi-monotone maps
   on `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` (`3 ≤ n`) as invertible congruences
   `A ↦ S * A * Sᵀ` (`surjective_and_minusLE_iff_exists_isUnit_congr`,
   `surjective_and_isMinusBiMonotone_iff`, `surjOn_posSemidef_and_minusLE_iff`), together with the
   additive Golubić–Marovt characterization
   (`surjective_and_add_and_minusLE_iff_exists_isUnit_congr`).
4. **Intended-domain joint non-vacuity (`n = 3`) and dimension sharpness (`n = 1`) witnesses**:
   concrete non-orthogonal shear-scaling congruence witness at `n = 3`
   (`fin_three_shear_congr_witness`) and nonlinear square counterexample `x ↦ x²` at `n = 1`
   showing `3 ≤ n` cannot be dropped (`fin_one_sq_surjective_minusBiMonotone_not_congr`).

## Main declarations

* `Papers.arxiv_2402_13083.embedFin2`, `Papers.arxiv_2402_13083.padFin2`,
  `Papers.arxiv_2402_13083.psdEllipsoid_prefixProj_two`,
  `Papers.arxiv_2402_13083.isSubspaceConcentricEllipse_psdEllipsoid`,
  `Papers.arxiv_2402_13083.posSemidef_padFin2_inv`,
  `Papers.arxiv_2402_13083.range_mulVecLin_padFin2_inv`,
  `Papers.arxiv_2402_13083.rank_padFin2_inv`,
  `Papers.arxiv_2402_13083.psdEllipsoid_padFin2_inv`,
  `Papers.arxiv_2402_13083.exists_posDef_psdEllipsoid_eq_image_planarEllipse`.
* `Papers.arxiv_2402_13083.IsMinusBiMonotone.exists_orthogonal_congr_eq_on_rank_one`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.eq_of_eq_on_rank_one`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.exists_isUnit_congr_of_surjective`.
* `Papers.arxiv_2402_13083.surjective_and_isMinusBiMonotone_iff`,
  `Papers.arxiv_2402_13083.surjective_and_minusLE_iff_exists_isUnit_congr`,
  `Papers.arxiv_2402_13083.surjOn_posSemidef_and_minusLE_iff`,
  `Papers.arxiv_2402_13083.surjective_and_add_and_minusLE_iff_exists_isUnit_congr`.
* `Papers.arxiv_2402_13083.fin_three_shear_congr_witness`,
  `Papers.arxiv_2402_13083.exists_fin_three_joint_nonvacuity_witness`,
  `Papers.arxiv_2402_13083.fin_one_sq_surjective_minusBiMonotone_not_congr`,
  `Papers.arxiv_2402_13083.exists_fin_one_surjective_minusBiMonotone_not_congr`.

## Source correspondence

* `MPO-PSD1.tex` (`arXiv:2402.13083v1`):
  - Theorem 1 (lines 197–206): `surjective_and_add_and_minusLE_iff_exists_isUnit_congr`.
  - Theorem 2 (lines 1138–1147): `surjective_and_minusLE_iff_exists_isUnit_congr`,
    `surjective_and_isMinusBiMonotone_iff`, `surjOn_posSemidef_and_minusLE_iff`.
  - Step 6 (lines 1265–1286): `isSubspaceConcentricEllipse_psdEllipsoid`,
    `psdEllipsoid_padFin2_inv`, `exists_posDef_psdEllipsoid_eq_image_planarEllipse`,
    `IsMinusBiMonotone.exists_orthogonal_congr_eq_on_rank_one`.
  - Step 7 (lines 1288–1296): `IsMinusBiMonotone.eq_of_eq_on_rank_one`,
    `IsMinusBiMonotone.exists_isUnit_congr_of_surjective`.

## Formalization Notes

* In Step 6 (line 1284 of `arXiv:2402.13083v1`), the paper invokes Section 3 to state that the
  induced planar map is the identity on `ℝ²`. As shown in
  `Papers.arxiv_2402_13083.EllipseRigidity`
  (`Papers.arxiv_2402_13083.exists_bijective_mapsConcentricEllipses_unitCircle_id_not_id`), a
  planar lift can flip signs on concentric ellipses (`φ x = ±x`), which nonetheless induces the
  exact identity on all rank-one positive semidefinite outer products
  `vecMulVec (embedFin2 x) (embedFin2 x)` since `(-v) ⊗ (-v)ᵀ = v ⊗ vᵀ`; Step 6 and Theorem 2 hold
  unconditionally as stated.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix PaperLib.Matrix
open scoped Matrix

/-! ### 1. Bridge between rank-two PSD matrices and subspace/planar concentric ellipses -/

section RankTwoEllipses

/-- Canonical coordinate embedding `ℝ² → ℝⁿ` into the first two coordinates, mapping `x` to
`(x 0, x 1, 0, …, 0)`. -/
def embedFin2 {n : ℕ} (x : Fin 2 → ℝ) : Fin n → ℝ :=
  fun i ↦ if (i : ℕ) = 0 then x 0 else if (i : ℕ) = 1 then x 1 else 0

/-- Definitional unfolding of `embedFin2`. -/
theorem embedFin2_def {n : ℕ} (x : Fin 2 → ℝ) :
    embedFin2 (n := n) x =
      fun (i : Fin n) ↦ if (i : ℕ) = 0 then x 0 else if (i : ℕ) = 1 then x 1 else 0 := by
  rfl

/-- Coordinate evaluation of `embedFin2`. -/
@[simp, grind =]
theorem embedFin2_apply {n : ℕ} (x : Fin 2 → ℝ) (i : Fin n) :
    embedFin2 (n := n) x i =
      if (i : ℕ) = 0 then x 0 else if (i : ℕ) = 1 then x 1 else 0 := by
  rfl

/-- Zero-padding of a `2 × 2` real matrix `M` into the top-left `2 × 2` block of `Matrix (Fin n)
(Fin n) ℝ`. -/
def padFin2 {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then M 0 0 else if (j : ℕ) = 1 then M 0 1 else 0
    else if (i : ℕ) = 1 then
      if (j : ℕ) = 0 then M 1 0 else if (j : ℕ) = 1 then M 1 1 else 0
    else 0

/-- Definitional unfolding of `padFin2`. -/
theorem padFin2_def {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) :
    padFin2 (n := n) M = fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then M 0 0 else if (j : ℕ) = 1 then M 0 1 else 0
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 0 then M 1 0 else if (j : ℕ) = 1 then M 1 1 else 0
      else 0 := by
  rfl

/-- Entrywise evaluation of `padFin2`. -/
@[simp, grind =]
theorem padFin2_apply {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin n) :
    padFin2 (n := n) M i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then M 0 0 else if (j : ℕ) = 1 then M 0 1 else 0
      else if (i : ℕ) = 1 then
        if (j : ℕ) = 0 then M 1 0 else if (j : ℕ) = 1 then M 1 1 else 0
      else 0 := by
  rfl

private def embedFin2Mat (n : ℕ) : Matrix (Fin n) (Fin 2) ℝ :=
  fun i k ↦ if (i : ℕ) = (k : ℕ) then 1 else 0

private lemma embedFin2Mat_mulVec {n : ℕ} (x : Fin 2 → ℝ) :
    embedFin2Mat n *ᵥ x = embedFin2 x := by
  ext i; simp only [mulVec, dotProduct, Fin.sum_univ_two, embedFin2Mat, Fin.val_zero, Fin.val_one,
    embedFin2_apply]
  by_cases h0 : (i : ℕ) = 0
  · simp [h0]
  · by_cases h1 : (i : ℕ) = 1 <;> simp [h0, h1]

private lemma transpose_embedFin2Mat_mulVec {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℝ) :
    (embedFin2Mat n)ᵀ *ᵥ y = ![y ⟨0, by omega⟩, y ⟨1, by omega⟩] := by
  ext k; fin_cases k
  · rw [mulVec, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [embedFin2Mat]
    · intro j _ hj; simp [embedFin2Mat, show (j : ℕ) ≠ 0 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [mulVec, dotProduct, Finset.sum_eq_single ⟨1, by omega⟩]
    · simp [embedFin2Mat]
    · intro j _ hj; simp [embedFin2Mat, show (j : ℕ) ≠ 1 from fun h ↦ hj (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma transpose_embedFin2Mat_mul_self {n : ℕ} (hn : 2 ≤ n) :
    (embedFin2Mat n)ᵀ * embedFin2Mat n = 1 := by
  ext k l
  have hcol : ((embedFin2Mat n)ᵀ * embedFin2Mat n) k l =
      ((embedFin2Mat n)ᵀ *ᵥ (embedFin2Mat n *ᵥ Pi.single l 1)) k := by
    rw [mulVec_mulVec, mulVec_single_one]; rfl
  rw [hcol, embedFin2Mat_mulVec, transpose_embedFin2Mat_mulVec hn]
  fin_cases k <;> fin_cases l <;> simp

private lemma embedFin2Mat_mul_transpose {n : ℕ} :
    embedFin2Mat n * (embedFin2Mat n)ᵀ = prefixProj n 2 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, prefixProj_apply]
  simp only [embedFin2Mat, transpose_apply, Fin.val_zero, Fin.val_one]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · by_cases h1 : (i : ℕ) = 1
      · simp [h1]
      · simp [h0, h1, show ¬ (i : ℕ) < 2 by omega]
  · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    by_cases h0 : (i : ℕ) = 0
    · simp [hij, h0, show (j : ℕ) ≠ 0 by omega]
    · by_cases h1 : (i : ℕ) = 1
      · simp [hij, h1, show (j : ℕ) ≠ 1 by omega]
      · simp [hij, h0, h1]

private lemma padFin2_eq_mul_embedFin2Mat {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℝ) :
    padFin2 (n := n) M = embedFin2Mat n * M * (embedFin2Mat n)ᵀ := by
  ext i j; simp only [padFin2_apply, Matrix.mul_apply, Fin.sum_univ_two, embedFin2Mat,
    transpose_apply, Fin.val_zero, Fin.val_one]
  by_cases hi0 : (i : ℕ) = 0
  · by_cases hj0 : (j : ℕ) = 0
    · simp [hi0, hj0]
    · by_cases hj1 : (j : ℕ) = 1 <;> simp [hi0, hj0, hj1]
  · by_cases hi1 : (i : ℕ) = 1
    · by_cases hj0 : (j : ℕ) = 0
      · simp [hi1, hj0]
      · by_cases hj1 : (j : ℕ) = 1 <;> simp [hi1, hj0, hj1]
    · simp [hi0, hi1]

private lemma embedFin2_zero {n : ℕ} : embedFin2 (n := n) 0 = 0 := by
  rw [← embedFin2Mat_mulVec, mulVec_zero]

private lemma embedFin2_neg {n : ℕ} (x : Fin 2 → ℝ) :
    embedFin2 (n := n) (-x) = -embedFin2 (n := n) x := by
  rw [← embedFin2Mat_mulVec, ← embedFin2Mat_mulVec, mulVec_neg]

private lemma embedFin2_smul {n : ℕ} (c : ℝ) (x : Fin 2 → ℝ) :
    embedFin2 (n := n) (c • x) = c • embedFin2 (n := n) x := by
  rw [← embedFin2Mat_mulVec, ← embedFin2Mat_mulVec, mulVec_smul]

/-- For `2 ≤ n`, `embedFin2` is injective. -/
theorem embedFin2_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (embedFin2 (n := n)) := by
  intro x₁ x₂ h
  have hL := congrArg ((embedFin2Mat n)ᵀ *ᵥ ·) h
  rwa [← embedFin2Mat_mulVec, ← embedFin2Mat_mulVec, mulVec_mulVec, mulVec_mulVec,
    transpose_embedFin2Mat_mul_self hn, one_mulVec, one_mulVec] at hL

/-- For `2 ≤ n`, `embedFin2` preserves standard dot products. -/
theorem embedFin2_dotProduct_embedFin2 {n : ℕ} (hn : 2 ≤ n) (x y : Fin 2 → ℝ) :
    embedFin2 (n := n) x ⬝ᵥ embedFin2 (n := n) y = x ⬝ᵥ y := by
  rw [← embedFin2Mat_mulVec, ← embedFin2Mat_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, transpose_embedFin2Mat_mul_self hn, one_mulVec]

private lemma range_embedFin2Mat_eq_range_prefixProj {n : ℕ} (hn : 2 ≤ n) :
    LinearMap.range (embedFin2Mat n).mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin := by
  rw [← embedFin2Mat_mul_transpose]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨embedFin2Mat n *ᵥ x, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
      transpose_embedFin2Mat_mul_self hn, Matrix.mul_one]
  · rintro _ ⟨y, rfl⟩
    exact ⟨(embedFin2Mat n)ᵀ *ᵥ y, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]⟩

private noncomputable def embedFin2LinearEquiv {n : ℕ} (hn : 2 ≤ n) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] LinearMap.range (prefixProj n 2).mulVecLin :=
  (LinearEquiv.ofInjective (embedFin2Mat n).mulVecLin fun x₁ x₂ h ↦
      embedFin2_injective hn (by simpa only [mulVecLin_apply, embedFin2Mat_mulVec] using h)).trans
    (LinearEquiv.ofEq _ _ (range_embedFin2Mat_eq_range_prefixProj hn))

private lemma coe_embedFin2LinearEquiv {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ℝ) :
    (embedFin2LinearEquiv hn x : Fin n → ℝ) = embedFin2 (n := n) x := by
  change (embedFin2Mat n).mulVecLin x = embedFin2 (n := n) x
  exact embedFin2Mat_mulVec x

private lemma mul_vecMulVec_self_mul_transpose {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    M * vecMulVec v v * Mᵀ = vecMulVec (M *ᵥ v) (M *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, transpose_transpose]

private lemma isOrthProj_mem_psdEllipsoid_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsOrthProj P) {y : Fin n → ℝ} :
    y ∈ psdEllipsoid P ↔ y ∈ LinearMap.range P.mulVecLin ∧ y ⬝ᵥ y = 1 := by
  by_cases hy : y = 0
  · subst hy; simp
  · rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid hP.posSemidef hy,
      vecMulVec_star_self_minusLE_iff hP.isHermitian hy]
    simp only [star_trivial]
    refine and_congr_right fun hyR ↦ ⟨?_, fun hy1 ↦ ?_⟩
    · rintro ⟨z, hzy, rfl⟩
      rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hP.isHermitian).eq,
        mulVec_mulVec, hP.isIdempotentElem.eq, dotProduct_comm, hzy]
    · obtain ⟨u, rfl⟩ := hyR
      exact ⟨P *ᵥ u, hy1, by rw [mulVecLin_apply, mulVec_mulVec, hP.isIdempotentElem.eq]⟩

/-- For `2 ≤ n`, the Moore–Penrose ellipsoid of `prefixProj n 2` is the embedded unit circle
`embedFin2 '' unitCircle2D`. -/
theorem psdEllipsoid_prefixProj_two {n : ℕ} (hn : 2 ≤ n) :
    psdEllipsoid (prefixProj n 2) = embedFin2 '' unitCircle2D := by
  ext y
  rw [isOrthProj_mem_psdEllipsoid_iff (isOrthProj_prefixProj n 2),
    ← range_embedFin2Mat_eq_range_prefixProj hn]
  simp only [LinearMap.mem_range, mulVecLin_apply, embedFin2Mat_mulVec, Set.mem_image,
    mem_unitCircle2D_iff]
  exact ⟨fun ⟨⟨x, hxy⟩, hy1⟩ ↦ ⟨x, by rwa [← hxy, embedFin2_dotProduct_embedFin2 hn] at hy1, hxy⟩,
    fun ⟨x, hx1, hxy⟩ ↦ ⟨⟨x, hxy⟩, by rwa [← hxy, embedFin2_dotProduct_embedFin2 hn]⟩⟩

/-- **Rank-two PSD ellipsoid theorem.** Every positive semidefinite matrix
`A : Matrix (Fin n) (Fin n) ℝ` of rank `2` induces a concentric ellipse `psdEllipsoid A` in its
2-dimensional column space `LinearMap.range A.mulVecLin`. -/
theorem isSubspaceConcentricEllipse_psdEllipsoid {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hr : A.rank = 2) :
    IsSubspaceConcentricEllipse (LinearMap.range A.mulVecLin) (psdEllipsoid A) := by
  have hn : 2 ≤ n := by simpa only [hr, Fintype.card_fin] using A.rank_le_card_width
  obtain ⟨_, ⟨uR, rfl⟩, hRA⟩ := exists_isUnit_mul_mul_transpose_eq_prefixProj hA
  rw [hr] at hRA
  let S : Matrix (Fin n) (Fin n) ℝ := ↑uR⁻¹
  have hSR : S * (uR : Matrix (Fin n) (Fin n) ℝ) = 1 := Units.inv_mul uR
  have hRS : (uR : Matrix (Fin n) (Fin n) ℝ) * S = 1 := Units.mul_inv uR
  have hR_unit : IsUnit (uR : Matrix (Fin n) (Fin n) ℝ) := uR.isUnit
  have hRT_unit : IsUnit (uR : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det _).mp hR_unit
  have hSE : A = (S * embedFin2Mat n) * (S * embedFin2Mat n)ᵀ := by
    calc A = (S * (uR : Matrix (Fin n) (Fin n) ℝ)) * A *
            (S * (uR : Matrix (Fin n) (Fin n) ℝ))ᵀ := by
          rw [hSR, transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = S * ((uR : Matrix (Fin n) (Fin n) ℝ) * A * (uR : Matrix (Fin n) (Fin n) ℝ)ᵀ) * Sᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = (S * embedFin2Mat n) * (S * embedFin2Mat n)ᵀ := by
          rw [hRA, ← embedFin2Mat_mul_transpose]; simp only [transpose_mul, Matrix.mul_assoc]
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (S * embedFin2Mat n).mulVecLin
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    have h1 := congrArg (fun v ↦ (embedFin2Mat n)ᵀ *ᵥ ((uR : Matrix (Fin n) (Fin n) ℝ) *ᵥ v)) h
    simpa only [f, mulVecLin_apply, mulVec_mulVec, ← Matrix.mul_assoc, hRS, Matrix.one_mul,
      transpose_embedFin2Mat_mul_self hn, one_mulVec] using h1
  have hf_range : LinearMap.range f = LinearMap.range A.mulVecLin := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨(uR : Matrix (Fin n) (Fin n) ℝ)ᵀ *ᵥ (embedFin2Mat n *ᵥ x), ?_⟩
      simp only [f, hSE, mulVecLin_apply, mulVec_mulVec, transpose_mul]
      have hmid : S * embedFin2Mat n * ((embedFin2Mat n)ᵀ * Sᵀ) *
          ((uR : Matrix (Fin n) (Fin n) ℝ)ᵀ * embedFin2Mat n) =
          S * embedFin2Mat n * ((embedFin2Mat n)ᵀ * ((uR : Matrix (Fin n) (Fin n) ℝ) * S)ᵀ *
            embedFin2Mat n) := by simp only [transpose_mul, Matrix.mul_assoc]
      rw [hmid, hRS, transpose_one, Matrix.mul_one, transpose_embedFin2Mat_mul_self hn,
        Matrix.mul_one]
    · rintro _ ⟨v, rfl⟩
      exact ⟨(S * embedFin2Mat n)ᵀ *ᵥ v, by simp only [f, hSE, mulVecLin_apply, mulVec_mulVec]⟩
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] LinearMap.range A.mulVecLin :=
    (LinearEquiv.ofInjective f hf_inj).trans (LinearEquiv.ofEq _ _ hf_range)
  have he_coe : ∀ x : Fin 2 → ℝ, (e x : Fin n → ℝ) = S *ᵥ embedFin2 x := fun x ↦ by
    change (S * embedFin2Mat n) *ᵥ x = S *ᵥ embedFin2 x
    rw [← mulVec_mulVec, embedFin2Mat_mulVec]
  rw [isSubspaceConcentricEllipse_iff]
  refine ⟨hr, e, 1, PosDef.one, ?_⟩
  ext z; simp only [Set.mem_image, Function.comp_apply, he_coe, ← unitCircle2D_def]
  by_cases hz : z = 0
  · subst hz; simp only [zero_notMem_psdEllipsoid, false_iff, not_exists, not_and]
    intro x hx h0
    have hx0 : embedFin2 (n := n) x = 0 := by
      simpa only [mulVec_mulVec, hRS, one_mulVec, mulVec_zero] using
        congrArg ((uR : Matrix (Fin n) (Fin n) ℝ) *ᵥ ·) h0
    exact zero_notMem_planarEllipse 1 (embedFin2_injective hn (hx0.trans embedFin2_zero.symm) ▸ hx)
  · have hRz : (uR : Matrix (Fin n) (Fin n) ℝ) *ᵥ z ≠ 0 := fun h0 ↦ hz <| by
      simpa only [mulVec_mulVec, hSR, one_mulVec, mulVec_zero] using congrArg (S *ᵥ ·) h0
    have hconj : (uR : Matrix (Fin n) (Fin n) ℝ) * vecMulVec z (star z) *
        (uR : Matrix (Fin n) (Fin n) ℝ)ᵀ =
        vecMulVec ((uR : Matrix (Fin n) (Fin n) ℝ) *ᵥ z)
          (star ((uR : Matrix (Fin n) (Fin n) ℝ) *ᵥ z)) := by
      simp only [star_trivial]; exact mul_vecMulVec_self_mul_transpose _ z
    rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid hA hz, Matrix.MinusLE,
      ← PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff hR_unit hRT_unit, hRA, hconj, ← Matrix.MinusLE,
      vecMulVec_minusLE_iff_mem_psdEllipsoid (posSemidef_prefixProj n 2) hRz,
      psdEllipsoid_prefixProj_two hn]
    simp only [Set.mem_image]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, ?_⟩⟩
    · simpa only [mulVec_mulVec, hSR, one_mulVec] using congrArg (S *ᵥ ·) hxz
    · rw [← hxz, mulVec_mulVec, hRS, one_mulVec]

private lemma posDef_inv_two {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) : Q⁻¹.PosDef := by
  have hQu : IsUnit Q := hQ.isUnit
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQu
  have hQinv_u : IsUnit Q⁻¹ := isUnit_nonsing_inv_iff.mpr hQu
  have hEq : Q⁻¹ = Q⁻¹ * Q * (Q⁻¹)ᵀ := by
    rw [nonsing_inv_mul Q hQdet, Matrix.one_mul, transpose_nonsing_inv,
      (isHermitian_iff_isSymm.mp hQ.isHermitian).eq]
  rw [hEq]
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_right_conjugate_iff hQinv_u (x := Q)).mpr hQ

/-- Padding `Q⁻¹` by zeros to `Fin n` for a positive definite `2 × 2` real matrix `Q` yields a
positive semidefinite `n × n` matrix. -/
theorem posSemidef_padFin2_inv {n : ℕ} {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosDef) :
    (padFin2 (n := n) Q⁻¹).PosSemidef := by
  rw [padFin2_eq_mul_embedFin2Mat]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posDef_inv_two hQ).posSemidef.mul_mul_conjTranspose_same (embedFin2Mat n)

/-- For `2 ≤ n` and `Q.PosDef`, the column space of `padFin2 Q⁻¹` equals
`LinearMap.range (prefixProj n 2).mulVecLin`. -/
theorem range_mulVecLin_padFin2_inv {n : ℕ} (hn : 2 ≤ n) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) :
    LinearMap.range (padFin2 (n := n) Q⁻¹).mulVecLin =
      LinearMap.range (prefixProj n 2).mulVecLin := by
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  rw [padFin2_eq_mul_embedFin2Mat, ← range_embedFin2Mat_eq_range_prefixProj hn]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨Q⁻¹ *ᵥ ((embedFin2Mat n)ᵀ *ᵥ v), by simp only [mulVecLin_apply, mulVec_mulVec,
      Matrix.mul_assoc]⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨embedFin2Mat n *ᵥ (Q *ᵥ x), ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec]
    have hmat : embedFin2Mat n * Q⁻¹ * (embedFin2Mat n)ᵀ * embedFin2Mat n * Q = embedFin2Mat n :=
      calc embedFin2Mat n * Q⁻¹ * (embedFin2Mat n)ᵀ * embedFin2Mat n * Q
          = embedFin2Mat n * (Q⁻¹ * (((embedFin2Mat n)ᵀ * embedFin2Mat n) * Q)) := by
            simp only [Matrix.mul_assoc]
        _ = embedFin2Mat n := by
            rw [transpose_embedFin2Mat_mul_self hn, Matrix.one_mul, nonsing_inv_mul Q hQdet,
              Matrix.mul_one]
    rw [hmat]

/-- For `2 ≤ n` and `Q.PosDef`, `padFin2 Q⁻¹` has rank `2`. -/
theorem rank_padFin2_inv {n : ℕ} (hn : 2 ≤ n) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) : (padFin2 (n := n) Q⁻¹).rank = 2 := by
  rw [Matrix.rank, range_mulVecLin_padFin2_inv hn hQ, ← Matrix.rank, rank_prefixProj hn]

/-- For `2 ≤ n` and `Q.PosDef`, the Moore–Penrose ellipsoid of `padFin2 Q⁻¹` is the embedded
planar concentric ellipse `embedFin2 '' planarEllipse Q`. -/
theorem psdEllipsoid_padFin2_inv {n : ℕ} (hn : 2 ≤ n) {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosDef) :
    psdEllipsoid (padFin2 (n := n) Q⁻¹) = embedFin2 '' planarEllipse Q := by
  have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hpsd := posSemidef_padFin2_inv (n := n) hQ
  ext y; by_cases hy : y = 0
  · subst hy; simp only [zero_notMem_psdEllipsoid, Set.mem_image, false_iff, not_exists, not_and]
    exact fun x hx h0 ↦
      zero_notMem_planarEllipse Q (embedFin2_injective hn (h0.trans embedFin2_zero.symm) ▸ hx)
  · rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid hpsd hy,
      vecMulVec_star_self_minusLE_iff hpsd.isHermitian hy,
      range_mulVecLin_padFin2_inv hn hQ, ← range_embedFin2Mat_eq_range_prefixProj hn]
    simp only [star_trivial, LinearMap.mem_range, mulVecLin_apply, embedFin2Mat_mulVec,
      Set.mem_image, mem_planarEllipse_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, rfl⟩, w, hwy, hyw⟩
      rw [padFin2_eq_mul_embedFin2Mat, ← mulVec_mulVec, ← mulVec_mulVec,
        embedFin2Mat_mulVec] at hyw
      have hQx : Q *ᵥ x = (embedFin2Mat n)ᵀ *ᵥ w := by
        rw [embedFin2_injective hn hyw, mulVec_mulVec, mul_nonsing_inv Q hQdet, one_mulVec]
      refine ⟨x, ?_, rfl⟩
      rw [hQx, dotProduct_comm x, mulVec_transpose, ← dotProduct_mulVec, embedFin2Mat_mulVec, hwy]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, embedFin2 (Q *ᵥ x), ?_, ?_⟩
      · rw [embedFin2_dotProduct_embedFin2 hn, dotProduct_comm, hx]
      · rw [padFin2_eq_mul_embedFin2Mat, ← embedFin2Mat_mulVec (Q *ᵥ x), mulVec_mulVec,
          Matrix.mul_assoc (embedFin2Mat n * Q⁻¹), transpose_embedFin2Mat_mul_self hn,
          Matrix.mul_one, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul Q hQdet, Matrix.mul_one,
          embedFin2Mat_mulVec]

/-- **Converse planar ellipse representation on `Π₀`.** Every rank-two positive semidefinite matrix
`A : Matrix (Fin n) (Fin n) ℝ` (`2 ≤ n`) with column space
`LinearMap.range (prefixProj n 2).mulVecLin` has `psdEllipsoid A = embedFin2 '' planarEllipse Q`
and `A = padFin2 Q⁻¹` for a positive definite `2 × 2` real matrix `Q`. -/
theorem exists_posDef_psdEllipsoid_eq_image_planarEllipse {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hr : A.rank = 2)
    (hrange : LinearMap.range A.mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.PosDef ∧
      psdEllipsoid A = embedFin2 '' planarEllipse Q ∧ A = padFin2 Q⁻¹ := by
  have hEll : IsSubspaceConcentricEllipse (LinearMap.range (prefixProj n 2).mulVecLin)
      (psdEllipsoid A) := hrange ▸ isSubspaceConcentricEllipse_psdEllipsoid hA hr
  obtain ⟨Q, hQ, hAE⟩ := hEll.exists_posDef_of_linearEquiv (embedFin2LinearEquiv hn)
  have hfn : (Subtype.val ∘ embedFin2LinearEquiv hn : (Fin 2 → ℝ) → (Fin n → ℝ)) = embedFin2 :=
    funext (coe_embedFin2LinearEquiv hn)
  rw [hfn] at hAE
  exact ⟨Q, hQ, hAE, (psdEllipsoid_eq_iff hA (posSemidef_padFin2_inv hQ)).mp
    (hAE.trans (psdEllipsoid_padFin2_inv hn hQ).symm)⟩

end RankTwoEllipses

/-! ### 2. Orthogonal congruence normalization and rank-one rigidity -/

section OrthogonalCongrAndRankOne

private lemma vecMulVec_self_eq_iff {m : Type*} {v w : m → ℝ} :
    vecMulVec v v = vecMulVec w w ↔ v = w ∨ v = -w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hw : w = 0
    · subst hw; left; by_contra hv
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
      exact hj (mul_self_eq_zero.mp (by simpa [vecMulVec_apply] using congrFun (congrFun h j) j))
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
      have hjj : v j ^ 2 = w j ^ 2 := by
        simpa only [vecMulVec_apply, sq] using congrFun (congrFun h j) j
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hjj with hvj | hvj
      · exact Or.inl <| funext fun i ↦ mul_right_cancel₀ hj <| by
          simpa only [vecMulVec_apply, hvj] using congrFun (congrFun h i) j
      · refine Or.inr <| funext fun i ↦ mul_right_cancel₀ (neg_ne_zero.mpr hj) ?_
        have h1 : v i * v j = w i * w j := by
          simpa only [vecMulVec_apply] using congrFun (congrFun h i) j
        rw [hvj] at h1; change v i * -w j = -w i * -w j; linarith
  · rintro (rfl | rfl)
    · rfl
    · ext i j; simp [vecMulVec_apply]

private lemma vecMulVec_neg_neg {m : Type*} (v : m → ℝ) :
    vecMulVec (-v) (-v) = vecMulVec v v := by
  ext i j; simp [vecMulVec_apply]

private lemma vec_ne_neg_self {m : Type*} {v : m → ℝ} (hv : v ≠ 0) : v ≠ -v := fun h ↦
  hv <| funext fun i ↦ by
    have hi : v i = -v i := congrFun h i
    change v i = 0
    linarith

private lemma posSemidef_vecMulVec_self_real {m : Type*} [Finite m] (v : m → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_star_self v

private lemma orthProjMatrix_span_singleton_of_dotProduct_eq_one {n : ℕ}
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    orthProjMatrix (Submodule.span ℝ ({u} : Set (Fin n → ℝ))) = vecMulVec u u := by
  have hOP : IsOrthProj (vecMulVec u u) :=
    (isOrthProj_and_rank_eq_one_iff.mpr ⟨u, by simpa only [star_trivial] using hu,
      by simp only [star_trivial]⟩).1
  refine (eq_orthProjMatrix_of_isOrthProj hOP (le_antisymm ?_ ?_)).symm
  · rintro _ ⟨v, rfl⟩; rw [mulVecLin_apply, vecMulVec_mulVec, op_smul_eq_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨u, by rw [mulVecLin_apply, vecMulVec_mulVec, op_smul_eq_smul, hu, one_smul]⟩

private lemma isUnit_of_mem_orthogonalGroup {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) : IsUnit W :=
  isUnit_iff_exists.mpr ⟨Wᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW⟩

private lemma transpose_mem_orthogonalGroup {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Wᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr <| by
    rw [transpose_transpose]; exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW

private lemma posSemidefCongr_orthProjMatrix_of_mem_orthogonalGroup {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Submodule ℝ (Fin n → ℝ)) :
    posSemidefCongr W ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩ =
      ⟨orthProjMatrix (M.map W.mulVecLin), posSemidef_orthProjMatrix _⟩ := by
  have hWu : W ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW
  exact Subtype.ext <| by
    simpa only [coe_posSemidefCongr, conjTranspose_eq_transpose_of_trivial] using
      unitary_mul_orthProjMatrix_mul_conjTranspose hWu M

private lemma central_symm_ncard_four_eq {n : ℕ} {S : Set (Fin n → ℝ)}
    (hcard : S.ncard = 4) (h0 : (0 : Fin n → ℝ) ∉ S) (hsym : ∀ v, -v ∈ S ↔ v ∈ S) :
    ∃ v₁ v₂ : Fin n → ℝ,
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₂ ≠ v₁ ∧ v₂ ≠ -v₁ ∧ S = {v₁, -v₁, v₂, -v₂} := by
  have hfin : S.Finite := Set.finite_of_ncard_ne_zero (by omega)
  obtain ⟨v₁, hv₁S⟩ := Set.nonempty_of_ncard_ne_zero (s := S) (by omega)
  have hv₁0 : v₁ ≠ 0 := fun h ↦ h0 (h ▸ hv₁S)
  have hnv₁S : -v₁ ∈ S := (hsym v₁).mpr hv₁S
  let P₁ : Set (Fin n → ℝ) := {v₁, -v₁}
  have hP₁_card : P₁.ncard = 2 := Set.ncard_pair (vec_ne_neg_self hv₁0)
  have hdiff_ne : (S \ P₁).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    have hle := Set.ncard_le_ncard hempty ((Set.finite_singleton _).insert _)
    omega
  obtain ⟨v₂, hv₂S, hv₂P⟩ := hdiff_ne
  simp only [P₁, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv₂P
  have hv₂0 : v₂ ≠ 0 := fun h ↦ h0 (h ▸ hv₂S)
  have hnv₂S : -v₂ ∈ S := (hsym v₂).mpr hv₂S
  let Q₄ : Set (Fin n → ℝ) := {v₁, -v₁, v₂, -v₂}
  have hQ₄_sub : Q₄ ⊆ S := by rintro x (rfl | rfl | rfl | rfl) <;> assumption
  have h1_not : v₁ ∉ ({-v₁, v₂, -v₂} : Set (Fin n → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨vec_ne_neg_self hv₁0, Ne.symm hv₂P.1, fun h ↦ hv₂P.2 (by rw [h, neg_neg])⟩
  have h2_not : -v₁ ∉ ({v₂, -v₂} : Set (Fin n → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨Ne.symm hv₂P.2, fun h ↦ hv₂P.1 (neg_inj.mp h.symm)⟩
  have hQ₄_enc : Q₄.encard = 4 := by
    rw [Set.encard_insert_of_notMem h1_not, Set.encard_insert_of_notMem h2_not,
      Set.encard_pair (vec_ne_neg_self hv₂0)]; rfl
  have hS_enc : S.encard = 4 := by rw [← hfin.cast_ncard_eq, hcard]; rfl
  exact ⟨v₁, v₂, hv₁0, hv₂0, hv₂P.1, hv₂P.2,
    (hfin.eq_of_subset_of_encard_le' hQ₄_sub (by rw [hS_enc, hQ₄_enc])).symm⟩

private lemma encard_inter_psdEllipsoid_map_eq_four {n : ℕ}
    {Ψ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Ψ) (hsurj : Function.Surjective Ψ)
    (C B : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef})
    (hcard : (psdEllipsoid C.1 ∩ psdEllipsoid B.1).ncard = 4) :
    (psdEllipsoid (Ψ C).1 ∩ psdEllipsoid (Ψ B).1).encard = 4 := by
  obtain ⟨v₁, v₂, hv₁0, hv₂0, hne1, hne2, hSet⟩ := central_symm_ncard_four_eq hcard
    (fun h ↦ zero_notMem_psdEllipsoid C.1 h.1)
    (fun v ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨neg_mem_psdEllipsoid_iff.mp h1, neg_mem_psdEllipsoid_iff.mp h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨neg_mem_psdEllipsoid_iff.mpr h1, neg_mem_psdEllipsoid_iff.mpr h2⟩⟩)
  let R₁ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨vecMulVec v₁ v₁, posSemidef_vecMulVec_self_real v₁⟩
  let R₂ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨vecMulVec v₂ v₂, posSemidef_vecMulVec_self_real v₂⟩
  have hR₁_ne_R₂ : R₁ ≠ R₂ := fun h ↦ by
    rcases vecMulVec_self_eq_iff.mp (congrArg Subtype.val h) with rfl | rfl
    · exact hne1 rfl
    · exact hne2 (neg_neg v₂).symm
  obtain ⟨w₁, hw₁0, hw₁_eq⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨(Ψ R₁).2,
    (hbi.rank_eq_of_surjective hsurj R₁).trans (rank_vecMulVec_of_ne_zero hv₁0 hv₁0)⟩
  obtain ⟨w₂, hw₂0, hw₂_eq⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨(Ψ R₂).2,
    (hbi.rank_eq_of_surjective hsurj R₂).trans (rank_vecMulVec_of_ne_zero hv₂0 hv₂0)⟩
  simp only [star_trivial] at hw₁_eq hw₂_eq
  have hw_ne1 : w₁ ≠ w₂ := fun h ↦
    hR₁_ne_R₂ <| hbi.injective <| Subtype.ext (by rw [hw₁_eq, hw₂_eq, h])
  have hw_ne2 : w₁ ≠ -w₂ := fun h ↦ hR₁_ne_R₂ <| hbi.injective <| Subtype.ext <| by
    rw [hw₁_eq, hw₂_eq, vecMulVec_self_eq_iff]; exact Or.inr h
  have hOutSet : psdEllipsoid (Ψ C).1 ∩ psdEllipsoid (Ψ B).1 = {w₁, -w₁, w₂, -w₂} := by
    ext w; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hw0 : w = 0
    · subst hw0; simp only [zero_notMem_psdEllipsoid, false_and, false_iff, not_or]
      exact ⟨hw₁0.symm, (neg_ne_zero.mpr hw₁0).symm, hw₂0.symm, (neg_ne_zero.mpr hw₂0).symm⟩
    · rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid (Ψ C).2 hw0,
        ← vecMulVec_minusLE_iff_mem_psdEllipsoid (Ψ B).2 hw0]; simp only [star_trivial]
      let Rw : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
        ⟨vecMulVec w w, posSemidef_vecMulVec_self_real w⟩
      obtain ⟨X, hX⟩ := hsurj Rw
      have hX_rk : X.1.rank = 1 := by
        have h1 := hbi.rank_eq_of_surjective hsurj X; rw [hX] at h1
        exact h1.symm.trans (rank_vecMulVec_of_ne_zero hw0 hw0)
      obtain ⟨u, hu0, hu_eq⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨X.2, hX_rk⟩
      simp only [star_trivial] at hu_eq
      have hRw_iff : Rw.1.MinusLE (Ψ C).1 ∧ Rw.1.MinusLE (Ψ B).1 ↔ X = R₁ ∨ X = R₂ := by
        rw [← (show (Ψ X).1 = Rw.1 from congrArg Subtype.val hX), ← hbi X C, ← hbi X B, hu_eq,
          (show vecMulVec u u = vecMulVec u (star u) by simp),
          vecMulVec_minusLE_iff_mem_psdEllipsoid C.2 hu0,
          vecMulVec_minusLE_iff_mem_psdEllipsoid B.2 hu0, ← Set.mem_inter_iff, hSet]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, hu_eq, R₁, R₂,
          vecMulVec_self_eq_iff]; tauto
      have hX_Ψ : X = R₁ ∨ X = R₂ ↔ Rw = Ψ R₁ ∨ Rw = Ψ R₂ := by
        rw [← hX, hbi.injective.eq_iff, hbi.injective.eq_iff]
      rw [hRw_iff, hX_Ψ]
      simp only [Subtype.ext_iff, Rw, hw₁_eq, hw₂_eq, vecMulVec_self_eq_iff]; tauto
  have h1_not : w₁ ∉ ({-w₁, w₂, -w₂} : Set (Fin n → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨vec_ne_neg_self hw₁0, hw_ne1, hw_ne2⟩
  have h2_not : -w₁ ∉ ({w₂, -w₂} : Set (Fin n → ℝ)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h ↦ hw_ne2 (by rw [← h, neg_neg]), fun h ↦ hw_ne1 (neg_inj.mp h)⟩
  rw [hOutSet, Set.encard_insert_of_notMem h1_not, Set.encard_insert_of_notMem h2_not,
    Set.encard_pair (vec_ne_neg_self hw₂0)]; rfl

private def halfPlanePos : Set (Fin 2 → ℝ) := {z | 0 < z 1 ∨ (z 1 = 0 ∧ 0 < z 0)}

private lemma mem_halfPlanePos_xor_neg {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    (z ∈ halfPlanePos ∧ -z ∉ halfPlanePos) ∨ (z ∉ halfPlanePos ∧ -z ∈ halfPlanePos) := by
  simp only [halfPlanePos, Set.mem_ofPred_eq, Pi.neg_apply]
  rcases lt_trichotomy (z 1) 0 with h1lt | h1eq | h1gt
  · exact Or.inr ⟨by rintro (h | ⟨h, _⟩) <;> linarith, Or.inl (by linarith)⟩
  · have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i <;> assumption)
    rcases lt_or_gt_of_ne hz0 with h0lt | h0gt
    · exact Or.inr ⟨by simp [h1eq, h0lt.le], Or.inr ⟨by linarith, by linarith⟩⟩
    · exact Or.inl ⟨Or.inr ⟨h1eq, h0gt⟩, by simp [h1eq, h0gt.le]⟩
  · exact Or.inl ⟨Or.inl h1gt, by rintro (h | ⟨h, _⟩) <;> linarith⟩

private lemma map_prefixProj_two_of_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (LinearMap.range (prefixProj n 2).mulVecLin).map (diagonal d).mulVecLin =
      LinearMap.range (prefixProj n 2).mulVecLin := by
  have hcomm : prefixProj n 2 * diagonal d = diagonal d * prefixProj n 2 := by
    rw [prefixProj_def, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; funext i; ring
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨diagonal d *ᵥ u, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, hcomm,
      ← mulVec_mulVec, mulVecLin_apply]⟩
  · rintro _ ⟨u, rfl⟩
    refine ⟨prefixProj n 2 *ᵥ (diagonal (fun i ↦ (d i)⁻¹) *ᵥ u), ⟨_, rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← hcomm, mulVec_mulVec,
      Matrix.mul_assoc, diagonal_mul_diagonal,
      show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) from funext fun i ↦ mul_inv_cancel₀ (hd i).ne',
      diagonal_one, Matrix.mul_one]

private lemma range_map_eq_prefixProj_two_of_diagonal {n : ℕ} (hn : 2 ≤ n)
    {Ψ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Ψ) (hsurj : Function.Surjective Ψ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hproj : ∀ M : Submodule ℝ (Fin n → ℝ),
      (Ψ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
        orthProjMatrix (M.map (diagonal d).mulVecLin)) :
    (Ψ ⟨prefixProj n 2, posSemidef_prefixProj n 2⟩).1 = prefixProj n 2 ∧
      ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
        A.1.rank = 2 →
        LinearMap.range A.1.mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin →
        LinearMap.range (Ψ A).1.mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin := by
  let P₂ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨prefixProj n 2, posSemidef_prefixProj n 2⟩
  have hP₂_orth : orthProjMatrix (LinearMap.range (prefixProj n 2).mulVecLin) = prefixProj n 2 :=
    (isOrthProj_prefixProj n 2).orthProjMatrix_range_mulVecLin
  have hΨP₂ : (Ψ P₂).1 = prefixProj n 2 := by
    rw [show P₂ = ⟨orthProjMatrix (LinearMap.range (prefixProj n 2).mulVecLin),
      posSemidef_orthProjMatrix _⟩ from Subtype.ext hP₂_orth.symm, hproj,
      map_prefixProj_two_of_diagonal hd, hP₂_orth]
  refine ⟨hΨP₂, fun A hrA hrangeA ↦ ?_⟩
  have hEllA : IsSubspaceConcentricEllipse (LinearMap.range (prefixProj n 2).mulVecLin)
      (psdEllipsoid A.1) := hrangeA ▸ isSubspaceConcentricEllipse_psdEllipsoid A.2 hrA
  have hEllP₂ : IsSubspaceConcentricEllipse (LinearMap.range (prefixProj n 2).mulVecLin)
      (psdEllipsoid P₂.1) := isSubspaceConcentricEllipse_psdEllipsoid P₂.2 (rank_prefixProj hn)
  obtain ⟨E, hEllE, hcA, hcP₂⟩ := hEllA.exists_ncard_inter_eq_four hEllP₂
  obtain ⟨Q_E, hQE, hE_img⟩ := hEllE.exists_posDef_of_linearEquiv (embedFin2LinearEquiv hn)
  have hfn : (Subtype.val ∘ embedFin2LinearEquiv hn : (Fin 2 → ℝ) → (Fin n → ℝ)) = embedFin2 :=
    funext (coe_embedFin2LinearEquiv hn)
  rw [hfn] at hE_img
  let C : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨padFin2 Q_E⁻¹, posSemidef_padFin2_inv hQE⟩
  have hCE : psdEllipsoid C.1 = E := (psdEllipsoid_padFin2_inv hn hQE).trans hE_img.symm
  rw [← hCE] at hcA hcP₂
  have hcardA := encard_inter_psdEllipsoid_map_eq_four hbi hsurj C A hcA
  have hcardP₂ := encard_inter_psdEllipsoid_map_eq_four hbi hsurj C P₂ hcP₂
  have hEllΨA := isSubspaceConcentricEllipse_psdEllipsoid (Ψ A).2
    ((hbi.rank_eq_of_surjective hsurj A).trans hrA)
  have hEllΨC := isSubspaceConcentricEllipse_psdEllipsoid (Ψ C).2
    ((hbi.rank_eq_of_surjective hsurj C).trans (rank_padFin2_inv hn hQE))
  rw [hΨP₂] at hcardP₂
  exact (hEllΨA.eq_iff_exists_four_le_encard_inter hEllP₂).mpr
    ⟨LinearMap.range (Ψ C).1.mulVecLin, psdEllipsoid (Ψ C).1, hEllΨC,
      hcardA.trans hcardP₂.symm, hcardA.symm.le⟩

private lemma exists_halfPlanePos_map_vecMulVec {n : ℕ} (hn : 2 ≤ n)
    {Ψ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Ψ) (hsurj : Function.Surjective Ψ)
    (hRangePlane : ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}, A.1.rank = 2 →
      LinearMap.range A.1.mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin →
      LinearMap.range (Ψ A).1.mulVecLin = LinearMap.range (prefixProj n 2).mulVecLin)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ∃ y : Fin 2 → ℝ, y ∈ halfPlanePos ∧
      (Ψ ⟨vecMulVec (embedFin2 x) (embedFin2 x),
        posSemidef_vecMulVec_self_real (embedFin2 x)⟩).1 =
        vecMulVec (embedFin2 y) (embedFin2 y) := by
  have hs : 0 < x ⬝ᵥ x := by simpa using PosDef.one.dotProduct_mulVec_pos hx
  let Qx : Matrix (Fin 2) (Fin 2) ℝ := (x ⬝ᵥ x)⁻¹ • 1
  have hQx : Qx.PosDef := PosDef.one.smul (inv_pos.mpr hs)
  have hx_mem : x ∈ planarEllipse Qx := by
    rw [mem_planarEllipse_iff, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      inv_mul_cancel₀ hs.ne']
  let Ax : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨padFin2 Qx⁻¹, posSemidef_padFin2_inv hQx⟩
  let Rx : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨vecMulVec (embedFin2 x) (embedFin2 x), posSemidef_vecMulVec_self_real (embedFin2 x)⟩
  have hex0 : embedFin2 (n := n) x ≠ 0 :=
    fun h0 ↦ hx (embedFin2_injective hn (h0.trans embedFin2_zero.symm))
  have hle : Rx.1.MinusLE Ax.1 := by
    rw [show Rx.1 = vecMulVec (embedFin2 x) (star (embedFin2 x)) by simp [Rx],
      vecMulVec_minusLE_iff_mem_psdEllipsoid Ax.2 hex0, psdEllipsoid_padFin2_inv hn hQx]
    exact ⟨x, hx_mem, rfl⟩
  have hΨle : (Ψ Rx).1.MinusLE (Ψ Ax).1 := (hbi Rx Ax).mp hle
  obtain ⟨w, hw0, hw_eq⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨(Ψ Rx).2,
    (hbi.rank_eq_of_surjective hsurj Rx).trans (rank_vecMulVec_of_ne_zero hex0 hex0)⟩
  simp only [star_trivial] at hw_eq
  have hw_ell : w ∈ psdEllipsoid (Ψ Ax).1 := by
    rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid (Ψ Ax).2 hw0]
    simpa only [star_trivial, ← hw_eq] using hΨle
  have hw_range : w ∈ LinearMap.range (embedFin2Mat n).mulVecLin := by
    rw [range_embedFin2Mat_eq_range_prefixProj hn,
      ← hRangePlane Ax (rank_padFin2_inv hn hQx) (range_mulVecLin_padFin2_inv hn hQx)]
    exact (mem_psdEllipsoid_iff.mp hw_ell).1
  obtain ⟨y₀, hy₀⟩ := hw_range
  rw [mulVecLin_apply, embedFin2Mat_mulVec] at hy₀
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ hw0 (by rw [← hy₀, h0, embedFin2_zero])
  rcases mem_halfPlanePos_xor_neg hy₀_ne with ⟨hyP, _⟩ | ⟨_, hnyP⟩
  · exact ⟨y₀, hyP, by rw [hw_eq, ← hy₀]⟩
  · exact ⟨-y₀, hnyP, by rw [hw_eq, ← hy₀, embedFin2_neg, vecMulVec_neg_neg]⟩

private lemma eq_of_map_orthProjMatrix_diagonal {n : ℕ} (hn : 2 ≤ n)
    {Ψ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Ψ) (hsurj : Function.Surjective Ψ)
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i)
    (hproj : ∀ M : Submodule ℝ (Fin n → ℝ),
      (Ψ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
        orthProjMatrix (M.map (diagonal d).mulVecLin)) :
    d ⟨1, by omega⟩ = d ⟨0, by omega⟩ ∧
      ∀ x : Fin 2 → ℝ,
        (Ψ ⟨vecMulVec (embedFin2 x) (embedFin2 x),
          posSemidef_vecMulVec_self_real (embedFin2 x)⟩).1 =
          vecMulVec (embedFin2 x) (embedFin2 x) := by
  classical
  obtain ⟨_, hRangePlane⟩ := range_map_eq_prefixProj_two_of_diagonal hn hbi hsurj hd hproj
  let R2 (x : Fin 2 → ℝ) : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} :=
    ⟨vecMulVec (embedFin2 x) (embedFin2 x), posSemidef_vecMulVec_self_real (embedFin2 x)⟩
  have hR2_neg : ∀ x : Fin 2 → ℝ, R2 (-x) = R2 x := fun x ↦
    Subtype.ext (by dsimp only [R2]; rw [embedFin2_neg, vecMulVec_neg_neg])
  let D₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![d ⟨0, by omega⟩, d ⟨1, by omega⟩]
  let φK (x : Fin 2 → ℝ) : Fin 2 → ℝ := (‖WithLp.toLp 2 (D₂ *ᵥ x)‖)⁻¹ • (D₂ *ᵥ x)
  have hD₂_ne : ∀ {x : Fin 2 → ℝ}, x ≠ 0 → D₂ *ᵥ x ≠ 0 := fun {x} hx h0 ↦ hx <| by
    ext k; fin_cases k
    · have hc : d ⟨0, by omega⟩ * x 0 = 0 := by simpa [D₂, mulVec_diagonal] using congrFun h0 0
      exact (mul_eq_zero.mp hc).resolve_left (hd ⟨0, by omega⟩).ne'
    · have hc : d ⟨1, by omega⟩ * x 1 = 0 := by simpa [D₂, mulVec_diagonal] using congrFun h0 1
      exact (mul_eq_zero.mp hc).resolve_left (hd ⟨1, by omega⟩).ne'
  have hφK_mem : ∀ {x : Fin 2 → ℝ}, x ≠ 0 → φK x ∈ unitCircle2D := fun {x} hx ↦ by
    rw [unitCircle2D_eq_planarCircle_one, mem_planarCircle_iff]
    have hnorm : ‖WithLp.toLp 2 (D₂ *ᵥ x)‖ ≠ 0 := norm_ne_zero_iff.mpr
      ((WithLp.toLp_eq_zero 2).not.mpr (hD₂_ne hx))
    have hsmul : WithLp.toLp 2 (φK x) =
        (‖WithLp.toLp 2 (D₂ *ᵥ x)‖)⁻¹ • WithLp.toLp 2 (D₂ *ᵥ x) := rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]
  have hΨ_on_K : ∀ x ∈ unitCircle2D, (Ψ (R2 x)).1 = (R2 (φK x)).1 := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_planarEllipse 1 (h ▸ hx)
    have hu1 : embedFin2 (n := n) x ⬝ᵥ embedFin2 (n := n) x = 1 := by
      rw [embedFin2_dotProduct_embedFin2 hn]; exact mem_unitCircle2D_iff.mp hx
    have hP_x : R2 x =
        ⟨orthProjMatrix (Submodule.span ℝ ({embedFin2 (n := n) x} : Set (Fin n → ℝ))),
          posSemidef_orthProjMatrix _⟩ :=
      Subtype.ext (orthProjMatrix_span_singleton_of_dotProduct_eq_one hu1).symm
    have hd_emb : diagonal d *ᵥ embedFin2 (n := n) x = embedFin2 (n := n) (D₂ *ᵥ x) := by
      ext i; simp only [mulVec_diagonal, embedFin2_apply, D₂, cons_val_zero, cons_val_one]
      by_cases h0 : (i : ℕ) = 0
      · rw [ite_eq_left h0, show i = ⟨0, by omega⟩ from Fin.ext h0]; simp
      · by_cases h1 : (i : ℕ) = 1
        · rw [ite_eq_right h0, ite_eq_left h1, show i = ⟨1, by omega⟩ from Fin.ext h1]; simp
        · simp [h0, h1]
    have hnorm_ne : (‖WithLp.toLp 2 (D₂ *ᵥ x)‖)⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr (hD₂_ne hx0)))
    have hspan_eq : (Submodule.span ℝ ({embedFin2 (n := n) x} : Set (Fin n → ℝ))).map
        (diagonal d).mulVecLin =
        Submodule.span ℝ ({embedFin2 (n := n) (φK x)} : Set (Fin n → ℝ)) := by
      rw [LinearMap.map_span, Set.image_singleton, mulVecLin_apply, hd_emb]
      change Submodule.span ℝ {embedFin2 (n := n) (D₂ *ᵥ x)} =
        Submodule.span ℝ {embedFin2 (n := n) ((‖WithLp.toLp 2 (D₂ *ᵥ x)‖)⁻¹ • (D₂ *ᵥ x))}
      rw [embedFin2_smul, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hnorm_ne)]
    have hv1 : embedFin2 (n := n) (φK x) ⬝ᵥ embedFin2 (n := n) (φK x) = 1 := by
      rw [embedFin2_dotProduct_embedFin2 hn]; exact mem_unitCircle2D_iff.mp (hφK_mem hx0)
    rw [hP_x, hproj, hspan_eq, orthProjMatrix_span_singleton_of_dotProduct_eq_one hv1]
  let posRep (M : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) : Fin 2 → ℝ :=
    if h : ∃ y : Fin 2 → ℝ, y ∈ halfPlanePos ∧ (Ψ M).1 = (R2 y).1 then h.choose else 0
  have hposRep_spec : ∀ {x : Fin 2 → ℝ}, x ≠ 0 →
      posRep (R2 x) ∈ halfPlanePos ∧ (Ψ (R2 x)).1 = (R2 (posRep (R2 x))).1 := fun hx ↦ by
    have hex := exists_halfPlanePos_map_vecMulVec hn hbi hsurj hRangePlane hx
    dsimp only [posRep]; rw [dite_eq_left hex]; exact hex.choose_spec
  let φ (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
    if x = 0 then 0
    else if x ∈ unitCircle2D then φK x
    else if x ∈ halfPlanePos then posRep (R2 x)
    else -posRep (R2 x)
  have hφ_zero : φ 0 = 0 := by dsimp only [φ]; rw [ite_eq_left rfl]
  have hφ_K : ∀ x ∈ unitCircle2D, φ x = φK x := fun x hx ↦ by
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_planarEllipse 1 (h ▸ hx)
    dsimp only [φ]; rw [ite_eq_right hx0, ite_eq_left hx]
  have hΨ_R2 : ∀ x : Fin 2 → ℝ, Ψ (R2 x) = R2 (φ x) := fun x ↦ Subtype.ext <| by
    by_cases hx0 : x = 0
    · subst hx0; rw [hφ_zero]
      have hR0 : R2 0 = ⟨0, PosSemidef.zero⟩ := Subtype.ext (by simp [R2, embedFin2_zero])
      rw [hR0, hbi.map_zero_of_surjective hsurj]
    · by_cases hxK : x ∈ unitCircle2D
      · rw [hφ_K x hxK]; exact hΨ_on_K x hxK
      · by_cases hxP : x ∈ halfPlanePos
        · have hc : φ x = posRep (R2 x) := by
            dsimp only [φ]; rw [ite_eq_right hx0, ite_eq_right hxK, ite_eq_left hxP]
          rw [hc]; exact (hposRep_spec hx0).2
        · have hc : φ x = -posRep (R2 x) := by
            dsimp only [φ]; rw [ite_eq_right hx0, ite_eq_right hxK, ite_eq_right hxP]
          rw [hc, hR2_neg]; exact (hposRep_spec hx0).2
  have hφ_eq_zero_iff : ∀ x : Fin 2 → ℝ, φ x = 0 ↔ x = 0 := fun x ↦ by
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ h0 ▸ hφ_zero⟩
    have h1 := hΨ_R2 x; rw [h0] at h1
    have hR0 : R2 0 = ⟨0, PosSemidef.zero⟩ := Subtype.ext (by simp [R2, embedFin2_zero])
    have hΨ0 : Ψ ⟨0, PosSemidef.zero⟩ = ⟨0, PosSemidef.zero⟩ :=
      Subtype.ext (hbi.map_zero_of_surjective hsurj)
    rw [hR0, ← hΨ0] at h1
    have hxR := congrArg Subtype.val (hbi.injective h1)
    rw [← hR0] at hxR
    rcases vecMulVec_self_eq_iff.mp hxR with h | h <;>
      exact embedFin2_injective hn (by simpa [embedFin2_zero] using h)
  have hφ_neg : ∀ x : Fin 2 → ℝ, φ (-x) = -φ x := fun x ↦ by
    by_cases hx0 : x = 0
    · subst hx0; rw [neg_zero, hφ_zero, neg_zero]
    · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
      by_cases hxK : x ∈ unitCircle2D
      · have hnxK : -x ∈ unitCircle2D := neg_mem_planarEllipse_iff.mpr hxK
        rw [hφ_K (-x) hnxK, hφ_K x hxK]
        have hnorm_neg : ‖WithLp.toLp 2 (D₂ *ᵥ (-x))‖ = ‖WithLp.toLp 2 (D₂ *ᵥ x)‖ := by
          rw [mulVec_neg]; exact norm_neg (WithLp.toLp 2 (D₂ *ᵥ x))
        dsimp only [φK]; rw [hnorm_neg, mulVec_neg, smul_neg]
      · have hnxK : -x ∉ unitCircle2D := fun h ↦ hxK (neg_neg x ▸ neg_mem_planarEllipse_iff.mpr h)
        rcases mem_halfPlanePos_xor_neg hx0 with ⟨hxP, hnxP⟩ | ⟨hxP, hnxP⟩
        · dsimp only [φ]
          rw [ite_eq_right hnx0, ite_eq_right hnxK, ite_eq_right hnxP, ite_eq_right hx0,
            ite_eq_right hxK, ite_eq_left hxP, hR2_neg]
        · dsimp only [φ]
          rw [ite_eq_right hnx0, ite_eq_right hnxK, ite_eq_left hnxP, ite_eq_right hx0,
            ite_eq_right hxK, ite_eq_right hxP, hR2_neg, neg_neg]
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
    have hR_eq : R2 x₁ = R2 x₂ := hbi.injective ((hΨ_R2 x₁).trans (h ▸ (hΨ_R2 x₂).symm))
    rcases vecMulVec_self_eq_iff.mp (congrArg Subtype.val hR_eq) with hpos | hneg
    · exact embedFin2_injective hn hpos
    · rw [← embedFin2_neg] at hneg
      have hx₁₂ : x₁ = -x₂ := embedFin2_injective hn hneg
      by_cases hx₂0 : x₂ = 0
      · subst hx₂0; simp [hx₁₂]
      · rw [hx₁₂, hφ_neg] at h
        exact absurd h.symm (vec_ne_neg_self ((hφ_eq_zero_iff x₂).not.mpr hx₂0))
  have hφ_surj : Function.Surjective φ := by
    let eΨ := Equiv.ofBijective Ψ (hbi.bijective_of_surjective hsurj)
    have hsymm_bi : IsMinusBiMonotone eΨ.symm := hbi.symm hsurj
    have hsymm_proj : ∀ N : Submodule ℝ (Fin n → ℝ),
        (eΨ.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1 =
          orthProjMatrix (N.map (diagonal fun i ↦ (d i)⁻¹).mulVecLin) := fun N ↦ by
      let M := N.map (diagonal fun i ↦ (d i)⁻¹).mulVecLin
      have hMN : M.map (diagonal d).mulVecLin = N := by
        rw [← Submodule.map_comp, ← mulVecLin_mul, diagonal_mul_diagonal,
          show (fun i ↦ d i * (d i)⁻¹) = fun _ ↦ (1 : ℝ) from
            funext fun i ↦ mul_inv_cancel₀ (hd i).ne', diagonal_one, mulVecLin_one,
          Submodule.map_id]
      have hfwd : eΨ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩ =
          ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩ :=
        Subtype.ext ((hproj M).trans (congrArg orthProjMatrix hMN))
      exact congrArg Subtype.val (eΨ.symm_apply_eq.mpr hfwd.symm)
    obtain ⟨_, hInvPlane⟩ := range_map_eq_prefixProj_two_of_diagonal hn hsymm_bi
      eΨ.symm.surjective (fun i ↦ inv_pos.mpr (hd i)) hsymm_proj
    intro y; by_cases hy0 : y = 0
    · exact ⟨0, hy0 ▸ hφ_zero⟩
    · obtain ⟨x, -, hx_eq⟩ := exists_halfPlanePos_map_vecMulVec hn hsymm_bi eΨ.symm.surjective
        hInvPlane hy0
      have hΨx : Ψ (R2 x) = R2 y := by
        have hEq : R2 x = eΨ.symm (R2 y) := Subtype.ext hx_eq.symm
        change eΨ (R2 x) = R2 y; rw [hEq, eΨ.apply_symm_apply]
      rcases vecMulVec_self_eq_iff.mp (congrArg Subtype.val ((hΨ_R2 x).symm.trans hΨx)) with
        hpos | hneg
      · exact ⟨x, embedFin2_injective hn hpos⟩
      · rw [← embedFin2_neg] at hneg
        exact ⟨-x, by rw [hφ_neg, embedFin2_injective hn hneg, neg_neg]⟩
  have hφ_maps : MapsConcentricEllipsesInto φ := by
    rw [mapsConcentricEllipsesInto_iff]
    rintro _ ⟨Q, hQ, rfl⟩
    let A : {M : Matrix (Fin n) (Fin n) ℝ // M.PosSemidef} :=
      ⟨padFin2 Q⁻¹, posSemidef_padFin2_inv hQ⟩
    have hrΨA : (Ψ A).1.rank = 2 :=
      (hbi.rank_eq_of_surjective hsurj A).trans (rank_padFin2_inv hn hQ)
    obtain ⟨Q', hQ', hEll', _⟩ := exists_posDef_psdEllipsoid_eq_image_planarEllipse hn (Ψ A).2
      hrΨA (hRangePlane A (rank_padFin2_inv hn hQ) (range_mulVecLin_padFin2_inv hn hQ))
    refine ⟨planarEllipse Q', isConcentricEllipse_planarEllipse hQ', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x ≠ 0 := fun h ↦ zero_notMem_planarEllipse Q (h ▸ hx)
    have hex0 : embedFin2 (n := n) x ≠ 0 :=
      fun h0 ↦ hx0 (embedFin2_injective hn (h0.trans embedFin2_zero.symm))
    have heφ0 : embedFin2 (n := n) (φ x) ≠ 0 := fun h0 ↦
      ((hφ_eq_zero_iff x).not.mpr hx0) (embedFin2_injective hn (h0.trans embedFin2_zero.symm))
    have hle : (R2 x).1.MinusLE A.1 := by
      rw [show (R2 x).1 = vecMulVec (embedFin2 x) (star (embedFin2 x)) by simp [R2],
        vecMulVec_minusLE_iff_mem_psdEllipsoid A.2 hex0, psdEllipsoid_padFin2_inv hn hQ]
      exact ⟨x, hx, rfl⟩
    have hΨle : (R2 (φ x)).1.MinusLE (Ψ A).1 := by rw [← hΨ_R2 x]; exact (hbi (R2 x) A).mp hle
    have hmem : embedFin2 (n := n) (φ x) ∈ psdEllipsoid (Ψ A).1 := by
      rw [← vecMulVec_minusLE_iff_mem_psdEllipsoid (Ψ A).2 heφ0]
      simpa only [R2, star_trivial] using hΨle
    rw [hEll'] at hmem; obtain ⟨z, hz, hzx⟩ := hmem; exact embedFin2_injective hn hzx ▸ hz
  obtain ⟨hd_eq, hφ_id⟩ := eq_and_apply_eq_or_neg_of_mapsConcentricEllipses ⟨hφ_inj, hφ_surj⟩
    hφ_maps (hd ⟨0, by omega⟩) (hd ⟨1, by omega⟩) hφ_K
  refine ⟨hd_eq, fun x ↦ ?_⟩
  have h1 := congrArg Subtype.val (hΨ_R2 x)
  rcases hφ_id x with hpos | hneg
  · rwa [hpos] at h1
  · rwa [hneg, hR2_neg] at h1

private lemma exists_orthogonal_mulVec_eq_embedFin2 {n : ℕ} (hn : 2 ≤ n)
    {v : Fin n → ℝ} (hv : v ≠ 0) :
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin 2 → ℝ),
      W ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ W *ᵥ v = embedFin2 x := by
  have hvv : 0 < v ⬝ᵥ v := by simpa using PosDef.one.dotProduct_mulVec_pos hv
  let r : ℝ := Real.sqrt (v ⬝ᵥ v)
  have hr : 0 < r := Real.sqrt_pos.mpr hvv
  let u : Fin n → ℝ := r⁻¹ • v
  have hu_dot : u ⬝ᵥ u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
    rw [← sq, inv_pow, Real.sq_sqrt hvv.le, inv_mul_cancel₀ hvv.ne']
  have hv_eq : v = r • u := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let e₀ : Fin n → ℝ := Pi.single ⟨0, by omega⟩ 1
  have he₀_emb : r • e₀ = embedFin2 (n := n) ![r, 0] := by
    ext i; simp only [e₀, Pi.smul_apply, smul_eq_mul, embedFin2_apply, cons_val_zero, cons_val_one]
    by_cases h0 : (i : ℕ) = 0
    · rw [ite_eq_left h0, show i = ⟨0, by omega⟩ from Fin.ext h0, Pi.single_eq_same, mul_one]
    · have hi : i ≠ ⟨0, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
      simp [hi, h0]
  by_cases hue : u = e₀
  · exact ⟨1, ![r, 0], Submonoid.one_mem _, by rw [one_mulVec, hv_eq, hue, he₀_emb]⟩
  · let w : Fin n → ℝ := u - e₀
    have hww : 0 < w ⬝ᵥ w := by
      have hp := PosDef.one.dotProduct_mulVec_pos (x := w) (sub_ne_zero.mpr hue)
      simpa only [star_trivial, one_mulVec] using hp
    have he₀_dot : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
    have hww_eq : w ⬝ᵥ w = 2 * (w ⬝ᵥ u) := by
      have h1 : w ⬝ᵥ w = u ⬝ᵥ u - u ⬝ᵥ e₀ - e₀ ⬝ᵥ u + e₀ ⬝ᵥ e₀ := by
        simp only [w, sub_dotProduct, dotProduct_sub]; ring
      have h2 : w ⬝ᵥ u = u ⬝ᵥ u - e₀ ⬝ᵥ u := by simp only [w, sub_dotProduct]
      rw [h1, h2, hu_dot, he₀_dot, dotProduct_comm u e₀]; ring
    let c : ℝ := 2 / (w ⬝ᵥ w)
    let W : Matrix (Fin n) (Fin n) ℝ := 1 - c • vecMulVec w w
    have hWT : Wᵀ = W := by
      rw [transpose_sub, transpose_one, transpose_smul]
      congr 2; ext i j; simp [vecMulVec_apply, mul_comm]
    have hWW : W * W = 1 := by
      have hmul : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
        ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
          dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc_cancel : c * c * (w ⬝ᵥ w) - 2 * c = 0 := by dsimp [c]; field_simp [hww.ne']; ring
      ext i j
      have hji := congrFun (congrFun hmul i) j
      simp only [Matrix.smul_apply, smul_eq_mul] at hji
      simp only [W, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hji]
      linear_combination vecMulVec w w i j * hc_cancel
    have hW_orth : W ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, hWT]; exact hWW
    have hWu : W *ᵥ u = e₀ := by
      have hwu_ne : w ⬝ᵥ u ≠ 0 := fun h0 ↦ hww.ne' (by rw [hww_eq, h0, mul_zero])
      have hcu : c * (w ⬝ᵥ u) = 1 := by
        dsimp [c]
        rw [hww_eq, div_mul_eq_mul_div, mul_div_mul_left _ _ two_ne_zero, div_self hwu_ne]
      calc W *ᵥ u = u - c • (vecMulVec w w *ᵥ u) := by rw [sub_mulVec, one_mulVec, smul_mulVec]
        _ = u - (c * (w ⬝ᵥ u)) • w := by rw [vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
        _ = e₀ := by rw [hcu, one_smul]; exact sub_sub_cancel u e₀
    exact ⟨W, ![r, 0], hW_orth, by rw [hv_eq, mulVec_smul, hWu, he₀_emb]⟩

/-- **Orthogonal congruence normalization and rank-one rigidity.** For `3 ≤ n` and any surjective
minus bi-monotone map `Φ` on `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` fixing `1`, there
exist orthogonal matrices `U, V ∈ Matrix.orthogonalGroup (Fin n) ℝ` such that
`posSemidefCongr Uᵀ ∘ Φ ∘ posSemidefCongr Vᵀ` fixes every rank-one positive semidefinite matrix. -/
theorem IsMinusBiMonotone.exists_orthogonal_congr_eq_on_rank_one {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) (hn : 3 ≤ n) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ,
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
        A.1.rank = 1 → ((posSemidefCongr Uᵀ ∘ Φ ∘ posSemidefCongr Vᵀ) A).1 = A.1 := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨T, hT, hT_proj⟩ := hbi.exists_isUnit_map_orthProjMatrix hsurj hI hn
  obtain ⟨U, V, lam, hU, hV, hlam_pos, hlam_max, hlam_min, hT_eq⟩ :=
    exists_orthogonal_mul_diagonal_mul_orthogonal_max_min hn2 hT
  have hUT := transpose_mem_orthogonalGroup hU; have hVT := transpose_mem_orthogonalGroup hV
  have hUT_unit := isUnit_of_mem_orthogonalGroup hUT
  have hVT_unit := isUnit_of_mem_orthogonalGroup hVT
  let Φ' := posSemidefCongr Uᵀ ∘ Φ ∘ posSemidefCongr Vᵀ
  have hbi' : IsMinusBiMonotone Φ' :=
    (isMinusBiMonotone_posSemidefCongr hUT_unit).comp
      (hbi.comp (isMinusBiMonotone_posSemidefCongr hVT_unit))
  have hsurj' : Function.Surjective Φ' :=
    (surjective_posSemidefCongr hUT_unit).comp
      (hsurj.comp (surjective_posSemidefCongr hVT_unit))
  have hUTV_diag : Uᵀ * T * Vᵀ = diagonal lam := by
    rw [hT_eq]
    calc Uᵀ * (U * diagonal lam * V) * Vᵀ
        = (Uᵀ * U) * diagonal lam * (V * Vᵀ) := by simp only [Matrix.mul_assoc]
      _ = diagonal lam := by
          rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU,
            (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV, Matrix.one_mul, Matrix.mul_one]
  have hΦ'_proj : ∀ M : Submodule ℝ (Fin n → ℝ),
      (Φ' ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
        orthProjMatrix (M.map (diagonal lam).mulVecLin) := fun M ↦ by
    have h1 : Φ ⟨orthProjMatrix (M.map Vᵀ.mulVecLin), posSemidef_orthProjMatrix _⟩ =
        ⟨orthProjMatrix ((M.map Vᵀ.mulVecLin).map T.mulVecLin), posSemidef_orthProjMatrix _⟩ :=
      Subtype.ext (hT_proj (M.map Vᵀ.mulVecLin))
    simp only [Φ', Function.comp_apply,
      posSemidefCongr_orthProjMatrix_of_mem_orthogonalGroup hVT M, h1,
      posSemidefCongr_orthProjMatrix_of_mem_orthogonalGroup hUT]
    congr 1
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← mulVecLin_mul, ← mulVecLin_mul, hUTV_diag]
  obtain ⟨hlam_eq, _⟩ := eq_of_map_orthProjMatrix_diagonal hn2 hbi' hsurj' hlam_pos hΦ'_proj
  have hlam_const : ∀ i : Fin n, lam i = lam ⟨0, by omega⟩ := fun i ↦
    le_antisymm (hlam_max i) (hlam_eq ▸ hlam_min i)
  have hΦ'_fix_proj : ∀ M : Submodule ℝ (Fin n → ℝ),
      (Φ' ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 = orthProjMatrix M := fun M ↦ by
    rw [hΦ'_proj M]; congr 1
    have hdiag_smul : diagonal lam = lam ⟨0, by omega⟩ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [hlam_const i]
      · simp [hij]
    ext y; simp only [Submodule.mem_map, hdiag_smul, mulVecLin_apply, smul_mulVec, one_mulVec]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ Submodule.smul_mem M _ hu, fun hy ↦
      ⟨(lam ⟨0, by omega⟩)⁻¹ • y, Submodule.smul_mem M _ hy,
        smul_inv_smul₀ (hlam_pos ⟨0, by omega⟩).ne' y⟩⟩
  refine ⟨U, V, hU, hV, fun R hR_rk ↦ ?_⟩
  obtain ⟨v, hv0, hv_eq⟩ := posSemidef_and_rank_eq_one_iff.mp ⟨R.2, hR_rk⟩
  simp only [star_trivial] at hv_eq
  obtain ⟨W, x, hW, hWv⟩ := exists_orthogonal_mulVec_eq_embedFin2 hn2 hv0
  have hWT := transpose_mem_orthogonalGroup hW
  have hW_unit := isUnit_of_mem_orthogonalGroup hW
  have hWT_unit := isUnit_of_mem_orthogonalGroup hWT
  let ΨW := posSemidefCongr W ∘ Φ' ∘ posSemidefCongr Wᵀ
  have hΨW_bi : IsMinusBiMonotone ΨW :=
    (isMinusBiMonotone_posSemidefCongr hW_unit).comp
      (hbi'.comp (isMinusBiMonotone_posSemidefCongr hWT_unit))
  have hΨW_surj : Function.Surjective ΨW :=
    (surjective_posSemidefCongr hW_unit).comp
      (hsurj'.comp (surjective_posSemidefCongr hWT_unit))
  have hΨW_proj : ∀ M : Submodule ℝ (Fin n → ℝ),
      (ΨW ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
        orthProjMatrix (M.map (diagonal fun _ : Fin n ↦ (1 : ℝ)).mulVecLin) := fun M ↦ by
    have h1 : Φ' ⟨orthProjMatrix (M.map Wᵀ.mulVecLin), posSemidef_orthProjMatrix _⟩ =
        ⟨orthProjMatrix (M.map Wᵀ.mulVecLin), posSemidef_orthProjMatrix _⟩ :=
      Subtype.ext (hΦ'_fix_proj (M.map Wᵀ.mulVecLin))
    simp only [ΨW, Function.comp_apply,
      posSemidefCongr_orthProjMatrix_of_mem_orthogonalGroup hWT M, h1,
      posSemidefCongr_orthProjMatrix_of_mem_orthogonalGroup hW]
    congr 1
    rw [← Submodule.map_comp, ← mulVecLin_mul, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hW,
      diagonal_one]
  obtain ⟨_, hΨW_rk1⟩ := eq_of_map_orthProjMatrix_diagonal hn2 hΨW_bi hΨW_surj
    (fun _ ↦ zero_lt_one) hΨW_proj
  have hWR : posSemidefCongr W R =
      ⟨vecMulVec (embedFin2 x) (embedFin2 x), posSemidef_vecMulVec_self_real (embedFin2 x)⟩ :=
    Subtype.ext (by rw [coe_posSemidefCongr, hv_eq, mul_vecMulVec_self_mul_transpose, hWv])
  have hWT_WR : posSemidefCongr Wᵀ (posSemidefCongr W R) = R := by
    rw [← posSemidefCongr_mul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hW,
      posSemidefCongr_one]
  have hΨW_apply : (ΨW (posSemidefCongr W R)).1 = (posSemidefCongr W R).1 := by
    rw [hWR]; exact hΨW_rk1 x
  have hCongrEq : posSemidefCongr W (Φ' R) = posSemidefCongr W R :=
    Subtype.ext (by simpa only [ΨW, Function.comp_apply, hWT_WR] using hΨW_apply)
  exact congrArg Subtype.val ((bijective_posSemidefCongr hW_unit).injective hCongrEq)

end OrthogonalCongrAndRankOne

/-! ### 3. Main bi-monotone and additive minus-order preserver characterizations -/

section MainTheorems

/-- **Global identity from rank-one identity.** Any minus bi-monotone map `Φ` on
`{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` that fixes every rank-one positive semidefinite
matrix is the identity on all positive semidefinite matrices. -/
theorem IsMinusBiMonotone.eq_of_eq_on_rank_one {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ)
    (hrk1 : ∀ R : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
      R.1.rank = 1 → (Φ R).1 = R.1)
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) :
    Φ A = A := by
  apply Subtype.ext
  refine (eq_iff_forall_rank_one_minusLE (Φ A).2 A.2).mpr fun C hCPos hCRank ↦ ?_
  have hfix : (Φ ⟨C, hCPos⟩).1 = C := hrk1 ⟨C, hCPos⟩ hCRank
  exact (hfix ▸ hbi ⟨C, hCPos⟩ A).symm

/-- **Congruence form of surjective minus bi-monotone maps.** For `3 ≤ n`, every surjective minus
bi-monotone map `Φ` on `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` has the form
`(Φ A).1 = S * A.1 * Sᵀ` for an invertible matrix `S : Matrix (Fin n) (Fin n) ℝ`. -/
theorem IsMinusBiMonotone.exists_isUnit_congr_of_surjective {n : ℕ} (hn : 3 ≤ n)
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) :
    ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧
      ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}, (Φ A).1 = S * A.1 * Sᵀ := by
  obtain ⟨-, C, -, hC_unit, -, -, hΨ_surj, hΨ_bi, hΨ_I, hΦ_C⟩ :=
    hbi.exists_isUnit_isSymm_congr_map_one hsurj
  let Ψ := posSemidefCongr C⁻¹ ∘ Φ
  obtain ⟨U, V, hU, hV, hrk1⟩ := hΨ_bi.exists_orthogonal_congr_eq_on_rank_one hΨ_surj hΨ_I hn
  have hUT_unit := isUnit_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hU)
  have hVT_unit := isUnit_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)
  let Φ' := posSemidefCongr Uᵀ ∘ Ψ ∘ posSemidefCongr Vᵀ
  have hbi' : IsMinusBiMonotone Φ' :=
    (isMinusBiMonotone_posSemidefCongr hUT_unit).comp
      (hΨ_bi.comp (isMinusBiMonotone_posSemidefCongr hVT_unit))
  have hΦ'_id : ∀ X, Φ' X = X := hbi'.eq_of_eq_on_rank_one hrk1
  refine ⟨C * U * V, (hC_unit.mul (isUnit_of_mem_orthogonalGroup hU)).mul
    (isUnit_of_mem_orthogonalGroup hV), fun A ↦ ?_⟩
  have hV_cancel : posSemidefCongr Vᵀ (posSemidefCongr V A) = A := by
    rw [← posSemidefCongr_mul, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV,
      posSemidefCongr_one]
  have hEq := congrArg (posSemidefCongr U) (hΦ'_id (posSemidefCongr V A))
  simp only [Φ', Function.comp_apply, hV_cancel, ← posSemidefCongr_mul,
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hU, posSemidefCongr_one] at hEq
  have hΨA : (Ψ A).1 = (U * V) * A.1 * (U * V)ᵀ := congrArg Subtype.val hEq
  rw [hΦ_C A]; change C * (Ψ A).1 * Cᵀ = (C * U * V) * A.1 * (C * U * V)ᵀ
  rw [hΨA]; simp only [transpose_mul, Matrix.mul_assoc]

/-- Predicate-form characterization of surjective minus bi-monotone maps using
`IsMinusBiMonotone`. -/
theorem surjective_and_isMinusBiMonotone_iff {n : ℕ} (hn : 3 ≤ n)
    (Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) :
    (Function.Surjective Φ ∧ IsMinusBiMonotone Φ) ↔
      ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  refine ⟨fun ⟨hsurj, hbi⟩ ↦ hbi.exists_isUnit_congr_of_surjective hn hsurj, ?_⟩
  rintro ⟨S, hS, hSA⟩
  have hΦ_eq : Φ = posSemidefCongr S := funext fun A ↦ Subtype.ext (hSA A)
  rw [hΦ_eq]
  exact ⟨surjective_posSemidefCongr hS, isMinusBiMonotone_posSemidefCongr hS⟩

/-- **Dolinar–Ilišević–Kuzma–Marovt minus-order bi-monotone preserver characterization.** For
`3 ≤ n`, a map `Φ` on the cone `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` of real positive
semidefinite matrices is surjective and preserves Hartwig's minus partial order `≤⁻` in both
directions if and only if there exists an invertible matrix `S : Matrix (Fin n) (Fin n) ℝ` such
that `(Φ A).1 = S * A.1 * Sᵀ` for every positive semidefinite matrix `A`. -/
theorem surjective_and_minusLE_iff_exists_isUnit_congr {n : ℕ} (hn : 3 ≤ n)
    (Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) :
    (Function.Surjective Φ ∧
      ∀ A B : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
        A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1) ↔
      ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  rw [← isMinusBiMonotone_iff]
  exact surjective_and_isMinusBiMonotone_iff hn Φ

/-- `Set`-level characterization of ambient maps
`Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ` preserving and surjecting onto
`{A | A.PosSemidef}` that are bi-monotone with respect to Hartwig's minus partial order. -/
theorem surjOn_posSemidef_and_minusLE_iff {n : ℕ} (hn : 3 ≤ n)
    (Φ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :
    (Set.MapsTo Φ {A | A.PosSemidef} {A | A.PosSemidef} ∧
      Set.SurjOn Φ {A | A.PosSemidef} {A | A.PosSemidef} ∧
      ∀ ⦃A B : Matrix (Fin n) (Fin n) ℝ⦄, A.PosSemidef → B.PosSemidef →
        (A.MinusLE B ↔ (Φ A).MinusLE (Φ B))) ↔
      ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧
        ∀ A : Matrix (Fin n) (Fin n) ℝ, A.PosSemidef → Φ A = S * A * Sᵀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hMaps, hSurj, hBi⟩
    let Φ_sub : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
        {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} := fun A ↦ ⟨Φ A.1, hMaps A.2⟩
    have hSurj_sub : Function.Surjective Φ_sub := fun B ↦ by
      obtain ⟨A, hA, hAB⟩ := hSurj B.2; exact ⟨⟨A, hA⟩, Subtype.ext hAB⟩
    obtain ⟨S, hS, hSA⟩ := (surjective_and_minusLE_iff_exists_isUnit_congr hn Φ_sub).mp
      ⟨hSurj_sub, fun A B ↦ hBi A.2 B.2⟩
    exact ⟨S, hS, fun A hA ↦ hSA ⟨A, hA⟩⟩
  · rintro ⟨S, hS, hSA⟩
    refine ⟨fun A hA ↦ ?_, fun B hB ↦ ?_, fun A B hA hB ↦ ?_⟩
    · change (Φ A).PosSemidef; rw [hSA A hA]; exact (posSemidefCongr S ⟨A, hA⟩).2
    · obtain ⟨A, hAB⟩ := surjective_posSemidefCongr hS ⟨B, hB⟩
      exact ⟨A.1, A.2, (hSA A.1 A.2).trans (congrArg Subtype.val hAB)⟩
    · rw [hSA A hA, hSA B hB]
      exact isMinusBiMonotone_posSemidefCongr hS ⟨A, hA⟩ ⟨B, hB⟩

/-- **Golubić–Marovt additive minus-order preserver characterization.** For `3 ≤ n`, a map `Φ` on
`{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` is surjective, additive, and bi-monotone with
respect to Hartwig's minus partial order `≤⁻` if and only if there exists an invertible matrix
`S : Matrix (Fin n) (Fin n) ℝ` such that `(Φ A).1 = S * A.1 * Sᵀ` for every positive semidefinite
matrix `A`. -/
theorem surjective_and_add_and_minusLE_iff_exists_isUnit_congr {n : ℕ} (hn : 3 ≤ n)
    (Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) :
    (Function.Surjective Φ ∧
      (∀ A B : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
        (Φ ⟨A.1 + B.1, A.2.add B.2⟩).1 = (Φ A).1 + (Φ B).1) ∧
      ∀ A B : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
        A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1) ↔
      ∃ S : Matrix (Fin n) (Fin n) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  refine ⟨fun ⟨hsurj, _, hbi⟩ ↦
    (surjective_and_minusLE_iff_exists_isUnit_congr hn Φ).mp ⟨hsurj, hbi⟩, ?_⟩
  rintro ⟨S, hS, hSA⟩
  obtain ⟨hsurj, hbi⟩ := (surjective_and_minusLE_iff_exists_isUnit_congr hn Φ).mpr ⟨S, hS, hSA⟩
  refine ⟨hsurj, fun A B ↦ ?_, hbi⟩
  rw [hSA ⟨A.1 + B.1, A.2.add B.2⟩, hSA A, hSA B, Matrix.mul_add, Matrix.add_mul]

end MainTheorems

/-! ### 4. Intended-domain joint non-vacuity (`n = 3`) and dimension sharpness (`n = 1`) -/

section Witnesses

/-- **Joint intended-domain non-vacuity witness (`n = 3`).** For the concrete non-orthogonal
shear-scaling matrix `S₀ = ![![2, 1, 0], ![0, 3, 0], ![0, 0, 1]]` (`det S₀ = 6`, `S₀ * S₀ᵀ ≠ 1`),
`Φ = posSemidefCongr S₀` is surjective, additive, and minus bi-monotone at `n = 3` while being
neither the identity nor unital. -/
theorem fin_three_shear_congr_witness :
    let S₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), 1, 0], ![0, 3, 0], ![0, 0, 1]]
    let Φ := posSemidefCongr S₀
    (3 ≤ (3 : ℕ)) ∧
      S₀.det = 6 ∧
      S₀ * S₀ᵀ ≠ 1 ∧
      Function.Surjective Φ ∧
      (∀ A B : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
        (Φ ⟨A.1 + B.1, A.2.add B.2⟩).1 = (Φ A).1 + (Φ B).1) ∧
      IsMinusBiMonotone Φ ∧
      (∀ A B : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
        A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1) ∧
      Φ ≠ id ∧
      (Φ ⟨1, PosSemidef.one⟩).1 ≠ 1 ∧
      ∃ S : Matrix (Fin 3) (Fin 3) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  intro S₀ Φ
  have hdet : S₀.det = 6 := by rw [Matrix.det_fin_three]; simp [S₀]; norm_num
  have hS₀ : IsUnit S₀ :=
    (Matrix.isUnit_iff_isUnit_det S₀).mpr (by rw [hdet]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hSST : S₀ * S₀ᵀ ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    simp [S₀, Matrix.mul_apply, Fin.sum_univ_three] at h00
  have hsurj : Function.Surjective Φ := surjective_posSemidefCongr hS₀
  have hbi : IsMinusBiMonotone Φ := isMinusBiMonotone_posSemidefCongr hS₀
  have hadd : ∀ A B : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
      (Φ ⟨A.1 + B.1, A.2.add B.2⟩).1 = (Φ A).1 + (Φ B).1 :=
    fun A B ↦ congrArg Subtype.val (posSemidefCongr_add S₀ A B)
  have hne1 : (Φ ⟨1, PosSemidef.one⟩).1 ≠ 1 := by
    simpa only [Φ, coe_posSemidefCongr, Matrix.mul_one] using hSST
  have hne_id : Φ ≠ id := fun hid ↦ hne1 (by rw [hid]; rfl)
  exact ⟨le_rfl, hdet, hSST, hsurj, hadd, hbi, hbi, hne_id, hne1, S₀, hS₀, fun _ ↦ rfl⟩

/-- Existential intended-domain joint non-vacuity witness at `n = 3`. -/
theorem exists_fin_three_joint_nonvacuity_witness :
    ∃ Φ : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef} →
        {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
      Function.Surjective Φ ∧
      (∀ A B : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
        (Φ ⟨A.1 + B.1, A.2.add B.2⟩).1 = (Φ A).1 + (Φ B).1) ∧
      IsMinusBiMonotone Φ ∧
      Φ ≠ id ∧
      (Φ ⟨1, PosSemidef.one⟩).1 ≠ 1 ∧
      ∃ S : Matrix (Fin 3) (Fin 3) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  obtain ⟨_, _, _, hsurj, hadd, hbi, _, hne_id, hne1, hcongr⟩ := fin_three_shear_congr_witness
  exact ⟨_, hsurj, hadd, hbi, hne_id, hne1, hcongr⟩

private lemma fin_one_eq_of (M : Matrix (Fin 1) (Fin 1) ℝ) : M = Matrix.of ![![M 0 0]] := by
  ext i j; fin_cases i; fin_cases j; rfl

private lemma posSemidef_fin_one_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (Matrix.of ![![c]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; fin_cases i; fin_cases j; rfl)
    fun x ↦ ?_
  simp only [star_trivial, dotProduct, Fin.sum_univ_one, mulVec, of_apply, cons_val_zero]
  rw [show x 0 * (c * x 0) = c * x 0 ^ 2 by ring]; exact mul_nonneg hc (sq_nonneg _)

private lemma minusLE_fin_one_iff {A B : Matrix (Fin 1) (Fin 1) ℝ} :
    A.MinusLE B ↔ A 0 0 = 0 ∨ A 0 0 = B 0 0 := by
  rw [Matrix.MinusLE, minusLE_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, hGA, -⟩
    have h1 : A 0 0 * G 0 0 * A 0 0 = A 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun hG.mul_mul_eq_self 0) 0
    have h2 : G 0 0 * A 0 0 = G 0 0 * B 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_one] using congrFun (congrFun hGA 0) 0
    by_cases h0 : A 0 0 = 0
    · exact Or.inl h0
    · right
      have hG0 : G 0 0 ≠ 0 := fun hg ↦ h0 (by rw [hg, mul_zero, zero_mul] at h1; exact h1.symm)
      exact mul_left_cancel₀ hG0 h2
  · rintro (h0 | heq)
    · rw [← minusLE_iff]
      exact (show A = 0 by rw [fin_one_eq_of A, h0]; ext i j; fin_cases i; fin_cases j; rfl) ▸
        zero_minusLE B
    · rw [← minusLE_iff]
      exact (show A = B by rw [fin_one_eq_of A, fin_one_eq_of B, heq]) ▸ minusLE_refl B

/-- **Dimension sharpness witness (`n = 1`).** On `Fin 1`, the nonlinear entrywise squaring map
`Φ A = ⟨Matrix.of ![![(A.1 0 0) ^ 2]], _⟩` is surjective and minus bi-monotone on
`{A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef}`, yet is not of the form `A ↦ S * A * Sᵀ` for any
invertible `S : Matrix (Fin 1) (Fin 1) ℝ`, showing that the dimension hypothesis `3 ≤ n` cannot be
omitted in the minus bi-monotone preserver characterization. -/
theorem fin_one_sq_surjective_minusBiMonotone_not_congr :
    let Φ : {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef} →
        {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef} :=
      fun A ↦ ⟨Matrix.of ![![(A.1 0 0) ^ 2]], by
        rw [show (Matrix.of ![![(A.1 0 0) ^ 2]] : Matrix (Fin 1) (Fin 1) ℝ) =
          (A.1 0 0) ^ 2 • 1 by ext i j; fin_cases i; fin_cases j; simp]
        exact PosSemidef.one.smul (sq_nonneg _)⟩
    Function.Surjective Φ ∧
      IsMinusBiMonotone Φ ∧
      (∀ A B : {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef},
        A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1) ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  intro Φ
  have hsurj : Function.Surjective Φ := fun B ↦ by
    have hb : 0 ≤ B.1 0 0 := B.2.diag_nonneg
    refine ⟨⟨Matrix.of ![![Real.sqrt (B.1 0 0)]],
      posSemidef_fin_one_of_nonneg (Real.sqrt_nonneg _)⟩, Subtype.ext ?_⟩
    simp only [Φ, of_apply, cons_val_zero, Real.sq_sqrt hb]; exact (fin_one_eq_of B.1).symm
  have hbi : IsMinusBiMonotone Φ := by
    rw [isMinusBiMonotone_iff]; intro A B
    rw [minusLE_fin_one_iff, minusLE_fin_one_iff]
    simp only [Φ, of_apply, cons_val_zero, sq_eq_zero_iff,
      sq_eq_sq₀ A.2.diag_nonneg B.2.diag_nonneg]
  refine ⟨hsurj, hbi, hbi, ?_⟩
  rintro ⟨S, -, hSA⟩
  have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (hSA ⟨1, PosSemidef.one⟩)
  have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0)
    (hSA ⟨(2 : ℝ) • 1, PosSemidef.one.smul zero_le_two⟩)
  simp only [Φ, of_apply, cons_val_zero, one_apply_eq, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Fin.sum_univ_one, transpose_apply] at h1 h2
  nlinarith

/-- Existential dimension sharpness witness on `Fin 1`. -/
theorem exists_fin_one_surjective_minusBiMonotone_not_congr :
    ∃ Φ : {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef} →
        {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef},
      Function.Surjective Φ ∧
      IsMinusBiMonotone Φ ∧
      ¬ ∃ S : Matrix (Fin 1) (Fin 1) ℝ, IsUnit S ∧
        ∀ A : {A : Matrix (Fin 1) (Fin 1) ℝ // A.PosSemidef},
          (Φ A).1 = S * A.1 * Sᵀ := by
  obtain ⟨hsurj, hbi, _, hnot⟩ := fin_one_sq_surjective_minusBiMonotone_not_congr
  exact ⟨_, hsurj, hbi, hnot⟩

end Witnesses

end Papers.arxiv_2402_13083
