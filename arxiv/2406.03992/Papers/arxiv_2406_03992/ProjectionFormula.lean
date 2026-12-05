module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oskar Kędzierski, "Generalized Wedderburn
   Rank Reduction", arXiv:2406.03992, https://arxiv.org/abs/2406.03992. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03992.GrevilleAndClassic
public import Mathlib.Data.List.TFAE

/-!
# The Oblique Projection Formula and Reverse-Order Law Equivalences

This module formalizes Section 4 (`proj.tex`) of Oskar Kędzierski, *Generalized Wedderburn Rank
Reduction* (`arXiv:2406.03992v1`) under standard Lean axioms:

1. **Uniqueness and orthogonality of idempotent projections** (`proj.tex:77, 114`):
   `eq_of_isIdempotentElem_of_range_eq_of_ker_eq`, `isIdempotentElem_isCompl_range_ker`,
   `isOrthProjection_iff_range_ker_orthogonal`,
   `isOrthProjection_iff_range_eq_range_conjTranspose`,
   `isOrthProjection_iff_ker_eq_ker_conjTranspose`.
2. **Oblique projection `obliqueProj A B = A * (Bᴴ * A).pinv * Bᴴ` and Lemma 4.2**
   (`\label{lem:proj_dim}`, `proj.tex:18-48`):
   `obliqueProj_def`, `obliqueProj_conjTranspose`, `isIdempotentElem_obliqueProj`,
   `rank_obliqueProj`, `ker_obliqueProj`, `range_obliqueProj`.
3. **Lemma 4.1 (`\label{lem:proj}`, `proj.tex:3-14`) and Examples 4.3–4.4 (`proj.tex:50-58`)**:
   `rank_eq_of_isCompl_range_ker_conjTranspose`, `obliqueProj_of_isCompl`, `obliqueProj_self`,
   `obliqueProj_eq_one_of_full_row_rank`.
4. **Pseudoinverses of projections (Lemmas 4.5–4.6, Corollaries 4.7–4.8, `proj.tex:68-123`)**:
   `isIdempotentElem_pinv_iff_of_isIdempotentElem`, `isIdempotentElem_pinv_iff_isOrthProjection`,
   `pinv_mul_of_isOrthProjection`, `pinv_mul_orthProj_eq_prescribed_proj`,
   `exists_obliqueProj_eq_of_isIdempotentElem`, `one_sub_obliqueProj`.
5. **Products of orthogonal projections and the reverse-order law (Lemmas 4.9, 4.11, 4.12 and
   Corollary 4.10, `proj.tex:126-169`)**:
   `mul_mulVec_eq_self_iff_of_isOrthProjection`,
   `range_mul_of_isOrthProjection_of_isIdempotentElem`, `obliqueProj_of_pinv_mul_eq`,
   `finrank_range_inf_range_conjTranspose_of_pinv_mul_eq`, `pinv_mul_eq_tfae`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_03992

open Matrix

/-! ### Projection Geometry, Uniqueness, and Orthogonality -/

section ProjectionGeometry

variable {R m : Type*} [CommRing R] [Fintype m]

private lemma mulVec_eq_self_of_isIdempotentElem_of_mem_range {P : Matrix m m R}
    (hP : IsIdempotentElem P) {v : m → R} (hv : v ∈ LinearMap.range P.mulVecLin) :
    P *ᵥ v = v := by
  rcases hv with ⟨u, rfl⟩
  rw [mulVecLin_apply, mulVec_mulVec, hP.eq]

private lemma mem_range_iff_mulVec_eq_self_of_isIdempotentElem {P : Matrix m m R}
    (hP : IsIdempotentElem P) (v : m → R) :
    v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v :=
  ⟨mulVec_eq_self_of_isIdempotentElem_of_mem_range hP, fun h ↦ ⟨v, h⟩⟩

private lemma sub_mulVec_mem_ker_of_isIdempotentElem {P : Matrix m m R}
    (hP : IsIdempotentElem P) (v : m → R) :
    v - P *ᵥ v ∈ LinearMap.ker P.mulVecLin := by
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, hP.eq, sub_self]

/-- Two idempotent matrices with the same range and the same null space are equal. -/
theorem eq_of_isIdempotentElem_of_range_eq_of_ker_eq {P Q : Matrix m m R}
    (hP : IsIdempotentElem P) (hQ : IsIdempotentElem Q)
    (hr : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin)
    (hk : LinearMap.ker P.mulVecLin = LinearMap.ker Q.mulVecLin) :
    P = Q := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
  rw [toLin'_apply, toLin'_apply]
  have hPv : P *ᵥ v ∈ LinearMap.range Q.mulVecLin := hr ▸ ⟨v, rfl⟩
  have hQPv : Q *ᵥ (P *ᵥ v) = P *ᵥ v :=
    mulVec_eq_self_of_isIdempotentElem_of_mem_range hQ hPv
  have hsub : v - P *ᵥ v ∈ LinearMap.ker Q.mulVecLin :=
    hk ▸ sub_mulVec_mem_ker_of_isIdempotentElem hP v
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, sub_eq_zero] at hsub
  rw [hsub, hQPv]

/-- For an idempotent matrix `P`, its column space and null space are complementary submodules. -/
theorem isIdempotentElem_isCompl_range_ker {P : Matrix m m R} (hP : IsIdempotentElem P) :
    IsCompl (LinearMap.range P.mulVecLin) (LinearMap.ker P.mulVecLin) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v hv_r hv_k
    have h1 : P *ᵥ v = v := mulVec_eq_self_of_isIdempotentElem_of_mem_range hP hv_r
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv_k
    exact h1.symm.trans hv_k
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have h1 : P *ᵥ v ∈ LinearMap.range P.mulVecLin := ⟨v, rfl⟩
    have h2 : v - P *ᵥ v ∈ LinearMap.ker P.mulVecLin :=
      sub_mulVec_mem_ker_of_isIdempotentElem hP v
    simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2

private lemma star_mulVec_dotProduct [StarRing R] {n : Type*} [Fintype n]
    (A : Matrix m n R) (x : n → R) (y : m → R) :
    star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Aᴴ *ᵥ y) := by
  have hvec : star (A *ᵥ x) = star x ᵥ* Aᴴ := by
    ext i
    simp only [Pi.star_apply, mulVec, dotProduct, star_sum, star_mul, vecMul, conjTranspose_apply]
  rw [hvec, dotProduct_mulVec]

private lemma star_dotProduct_comm [StarRing R] (u v : m → R) :
    star (star u ⬝ᵥ v) = star v ⬝ᵥ u := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]

/-- An idempotent matrix `P` is an orthogonal projection if and only if its column space and null
space are orthogonal with respect to the Hermitian inner product `star u ⬝ᵥ v`. -/
theorem isOrthProjection_iff_range_ker_orthogonal [StarRing R] {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    IsOrthProjection P ↔
      ∀ u ∈ LinearMap.range P.mulVecLin, ∀ v ∈ LinearMap.ker P.mulVecLin, star u ⬝ᵥ v = 0 := by
  refine ⟨fun hOrth u hu v hv ↦ ?_, fun horth ↦ ⟨hP, ?_⟩⟩
  · rcases hu with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv
    rw [mulVecLin_apply, star_mulVec_dotProduct, hOrth.isHermitian.eq, hv, dotProduct_zero]
  · rw [IsHermitian]
    have hform : ∀ x y : m → R, star x ⬝ᵥ (Pᴴ *ᵥ y) = star x ⬝ᵥ (P *ᵥ y) := by
      intro x y
      have h1 : star (P *ᵥ x) ⬝ᵥ (y - P *ᵥ y) = 0 :=
        horth (P *ᵥ x) ⟨x, rfl⟩ (y - P *ᵥ y) (sub_mulVec_mem_ker_of_isIdempotentElem hP y)
      have h2 : star (P *ᵥ y) ⬝ᵥ (x - P *ᵥ x) = 0 :=
        horth (P *ᵥ y) ⟨y, rfl⟩ (x - P *ᵥ x) (sub_mulVec_mem_ker_of_isIdempotentElem hP x)
      have h2' : star (x - P *ᵥ x) ⬝ᵥ (P *ᵥ y) = 0 := by
        simpa only [star_dotProduct_comm, star_zero] using congrArg star h2
      have ha : star (P *ᵥ x) ⬝ᵥ y = star (P *ᵥ x) ⬝ᵥ (P *ᵥ y) := by
        rw [dotProduct_sub, sub_eq_zero] at h1
        exact h1
      have hb : star x ⬝ᵥ (P *ᵥ y) = star (P *ᵥ x) ⬝ᵥ (P *ᵥ y) := by
        rw [star_sub, sub_dotProduct, sub_eq_zero] at h2'
        exact h2'
      rw [← star_mulVec_dotProduct, ha, hb]
    classical
    ext i j
    have hij := hform (Pi.single i 1) (Pi.single j 1)
    have hstar : star (Pi.single i (1 : R) : m → R) = Pi.single i 1 := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk]
    rw [hstar, single_dotProduct, single_dotProduct, one_mul, one_mul,
      mulVec_single_one, mulVec_single_one] at hij
    exact hij

/-- An idempotent matrix `P` is an orthogonal projection if and only if
$\mathcal{C}(P) = \mathcal{C}(P^*)$. -/
theorem isOrthProjection_iff_range_eq_range_conjTranspose [StarRing R] {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    IsOrthProjection P ↔ LinearMap.range P.mulVecLin = LinearMap.range Pᴴ.mulVecLin := by
  refine ⟨fun h ↦ by rw [h.isHermitian.eq], fun hrange ↦ ?_⟩
  rw [isOrthProjection_iff_range_ker_orthogonal hP]
  intro u hu v hv
  rw [hrange] at hu
  rcases hu with ⟨x, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv
  rw [mulVecLin_apply, star_mulVec_dotProduct, conjTranspose_conjTranspose, hv, dotProduct_zero]

private lemma isIdempotentElem_conjTranspose [StarRing R] {P : Matrix m m R}
    (hP : IsIdempotentElem P) : IsIdempotentElem Pᴴ := by
  rw [IsIdempotentElem, ← conjTranspose_mul, hP.eq]

private lemma isIdempotentElem_one_sub [DecidableEq m] {P : Matrix m m R}
    (hP : IsIdempotentElem P) : IsIdempotentElem (1 - P) := by
  rw [IsIdempotentElem]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.eq, sub_self,
    sub_zero]

private lemma range_one_sub_of_isIdempotentElem [DecidableEq m] {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hy ↦ ⟨y, by rw [sub_mulVec, one_mulVec, hy, sub_zero]⟩⟩
  rintro ⟨x, rfl⟩
  rw [sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, hP.eq, sub_self]

private lemma ker_one_sub_of_isIdempotentElem [DecidableEq m] {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    LinearMap.ker (1 - P).mulVecLin = LinearMap.range P.mulVecLin := by
  ext y
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm,
    mem_range_iff_mulVec_eq_self_of_isIdempotentElem hP]

end ProjectionGeometry

section ProjectionGeometryField

variable {R m : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m]

/-- An idempotent matrix `P` over a star-ordered field is an orthogonal projection if and only if
$\mathcal{N}(P) = \mathcal{N}(P^*)$. -/
theorem isOrthProjection_iff_ker_eq_ker_conjTranspose {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    IsOrthProjection P ↔ LinearMap.ker P.mulVecLin = LinearMap.ker Pᴴ.mulVecLin := by
  rw [isOrthProjection_iff_range_eq_range_conjTranspose hP,
    range_mulVecLin_eq_iff_ker_conjTranspose_eq, conjTranspose_conjTranspose, eq_comm]

/-- Every orthogonal projection is its own Moore–Penrose pseudoinverse. -/
theorem IsOrthProjection.pinv_eq_self {P : Matrix m m R} (hP : IsOrthProjection P) :
    P.pinv = P := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hPP : P * P = P := hP.mul_self
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hPP, hPP]
  · rw [hPP, hPP]
  · rw [hPP]; exact hP.isHermitian
  · rw [hPP]; exact hP.isHermitian

private lemma eq_zero_of_star_dotProduct_self_eq_zero {n : Type*} [Fintype n] {w : n → R}
    (hw : star w ⬝ᵥ w = 0) : w = 0 := by
  have hsum : ∑ i : n, star (w i) * w i = 0 := hw
  have hnonneg : ∀ i ∈ (Finset.univ : Finset n), (0 : R) ≤ star (w i) * w i :=
    fun i _ ↦ star_mul_self_nonneg (w i)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  ext i
  have hi : star (w i) * w i = 0 := hzero i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h1 | h2
  · exact star_eq_zero.mp h1
  · exact h2

omit [Fintype m] in
private lemma eq_zero_of_mul_conjTranspose_self_eq_zero {n : Type*} [Fintype n]
    {E : Matrix m n R} (hE : E * Eᴴ = 0) : E = 0 := by
  have h : (Eᴴ)ᴴ * Eᴴ = 0 := by rwa [conjTranspose_conjTranspose]
  have hEH : Eᴴ = 0 := conjTranspose_mul_self_eq_zero.mp h
  calc E = (Eᴴ)ᴴ := (conjTranspose_conjTranspose E).symm
    _ = 0 := by rw [hEH, conjTranspose_zero]

end ProjectionGeometryField

/-! ### The Oblique Projection Formula and Dimension / Subspace Identities -/

section ObliqueProjection

variable {R m n p q k : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype k]

/-- The oblique projection matrix $P = A (B^* A)^+ B^*$ associated to matrices
`A : Matrix m p R` and `B : Matrix m q R`. -/
def obliqueProj (A : Matrix m p R) (B : Matrix m q R) : Matrix m m R :=
  A * (Bᴴ * A).pinv * Bᴴ

/-- Definitional expansion of `obliqueProj`. -/
theorem obliqueProj_def (A : Matrix m p R) (B : Matrix m q R) :
    obliqueProj A B = A * (Bᴴ * A).pinv * Bᴴ := by rfl

/-- The conjugate transpose of `obliqueProj A B` swaps the two factors. -/
@[simp] theorem obliqueProj_conjTranspose (A : Matrix m p R) (B : Matrix m q R) :
    (obliqueProj A B)ᴴ = obliqueProj B A := by
  rw [obliqueProj_def, obliqueProj_def]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, ← pinv_conjTranspose,
    Matrix.mul_assoc]

/-- For arbitrary matrices `A` and `B`, `obliqueProj A B` is always idempotent. -/
@[simp] theorem isIdempotentElem_obliqueProj (A : Matrix m p R) (B : Matrix m q R) :
    IsIdempotentElem (obliqueProj A B) := by
  rw [IsIdempotentElem, obliqueProj_def]
  calc (A * (Bᴴ * A).pinv * Bᴴ) * (A * (Bᴴ * A).pinv * Bᴴ)
      = A * ((Bᴴ * A).pinv * (Bᴴ * A) * (Bᴴ * A).pinv) * Bᴴ := by simp only [Matrix.mul_assoc]
    _ = A * (Bᴴ * A).pinv * Bᴴ := by rw [pinv_mul_self_mul_pinv]

/-- **Rank formula for the oblique projection**: for any `A : Matrix m p R` and
`B : Matrix m q R`, $\mathrm{rank}(A(B^*A)^+B^*) = \mathrm{rank}(B^*A)$. -/
theorem rank_obliqueProj (A : Matrix m p R) (B : Matrix m q R) :
    (obliqueProj A B).rank = (Bᴴ * A).rank := by
  refine le_antisymm ?_ ?_
  · calc (obliqueProj A B).rank
        = (A * (Bᴴ * A).pinv * Bᴴ).rank := by rw [obliqueProj_def]
      _ ≤ (A * (Bᴴ * A).pinv).rank := rank_mul_le_left _ _
      _ ≤ (Bᴴ * A).pinv.rank := rank_mul_le_right _ _
      _ = (Bᴴ * A).rank := rank_pinv _
  · have hsand : Bᴴ * obliqueProj A B * A = Bᴴ * A := by
      rw [obliqueProj_def]
      calc Bᴴ * (A * (Bᴴ * A).pinv * Bᴴ) * A
          = (Bᴴ * A) * (Bᴴ * A).pinv * (Bᴴ * A) := by simp only [Matrix.mul_assoc]
        _ = Bᴴ * A := mul_pinv_mul_self _
    calc (Bᴴ * A).rank
        = (Bᴴ * obliqueProj A B * A).rank := by rw [hsand]
      _ ≤ (Bᴴ * obliqueProj A B).rank := rank_mul_le_left _ _
      _ ≤ (obliqueProj A B).rank := rank_mul_le_right _ _

/-- **Null space of the oblique projection**: for any `A : Matrix m p R` and `B : Matrix m q R`,
$\mathcal{N}(A(B^*A)^+B^*) = \mathcal{N}(A^*BB^*)$. -/
theorem ker_obliqueProj (A : Matrix m p R) (B : Matrix m q R) :
    LinearMap.ker (obliqueProj A B).mulVecLin = LinearMap.ker (Aᴴ * B * Bᴴ).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  have hkey : ((Bᴴ * A) * (Bᴴ * A).pinv) *ᵥ (Bᴴ *ᵥ x) = 0 ↔ (Aᴴ * B * Bᴴ) *ᵥ x = 0 := by
    have hker := SetLike.ext_iff.mp (ker_mul_pinv (Bᴴ * A)) (Bᴴ *ᵥ x)
    simp only [LinearMap.mem_ker, mulVecLin_apply, conjTranspose_mul,
      conjTranspose_conjTranspose, mulVec_mulVec, Matrix.mul_assoc] at hker
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using hker
  refine ⟨fun h ↦ hkey.mp ?_, fun h ↦ ?_⟩
  · calc ((Bᴴ * A) * (Bᴴ * A).pinv) *ᵥ (Bᴴ *ᵥ x)
        = Bᴴ *ᵥ (obliqueProj A B *ᵥ x) := by
          rw [obliqueProj_def]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h, mulVec_zero]
  · have hBP : Bᴴ *ᵥ (obliqueProj A B *ᵥ x) = 0 := by
      have h0 := hkey.mpr h
      rw [obliqueProj_def]
      simpa only [mulVec_mulVec, Matrix.mul_assoc] using h0
    calc obliqueProj A B *ᵥ x
        = (obliqueProj A B * obliqueProj A B) *ᵥ x := by
          rw [(isIdempotentElem_obliqueProj A B).eq]
      _ = (A * (Bᴴ * A).pinv) *ᵥ (Bᴴ *ᵥ (obliqueProj A B *ᵥ x)) := by
          nth_rw 1 [obliqueProj_def]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [hBP, mulVec_zero]

/-- **Column space of the oblique projection**: for any `A : Matrix m p R` and `B : Matrix m q R`,
$\mathcal{C}(A(B^*A)^+B^*) = \mathcal{C}(AA^*B)$. -/
theorem range_obliqueProj (A : Matrix m p R) (B : Matrix m q R) :
    LinearMap.range (obliqueProj A B).mulVecLin = LinearMap.range (A * Aᴴ * B).mulVecLin := by
  rw [range_mulVecLin_eq_iff_ker_conjTranspose_eq, obliqueProj_conjTranspose, ker_obliqueProj]
  congr 2
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

omit [PartialOrder R] [StarOrderedRing R] in
/-- Under the complementarity assumption $\mathcal{C}(A) \oplus \mathcal{N}(B^*) = \mathbb{K}^m$,
the matrices $A$, $B$, and $B^*A$ all have the same rank. -/
theorem rank_eq_of_isCompl_range_ker_conjTranspose {A : Matrix m p R} {B : Matrix m q R}
    (h : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker Bᴴ.mulVecLin)) :
    A.rank = B.rank ∧ B.rank = (Bᴴ * A).rank := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.ker Bᴴ.mulVecLin)
  rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum
  have hBnull := Bᴴ.mulVecLin.finrank_range_add_finrank_ker
  change Bᴴ.rank + Module.finrank R (LinearMap.ker Bᴴ.mulVecLin) =
    Module.finrank R (m → R) at hBnull
  change Module.finrank R (m → R) =
    A.rank + Module.finrank R (LinearMap.ker Bᴴ.mulVecLin) at hsum
  have hAB : A.rank = B.rank := by
    rw [rank_conjTranspose_of_field] at hBnull
    omega
  let f : LinearMap.range A.mulVecLin →ₗ[R] (q → R) :=
    Bᴴ.mulVecLin.comp (LinearMap.range A.mulVecLin).subtype
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv⟩ hfv
    have hvker : v ∈ LinearMap.ker Bᴴ.mulVecLin := hfv
    have hv0 : v = 0 := Submodule.disjoint_def.mp h.disjoint v hv hvker
    exact Subtype.ext hv0
  have hfrange : LinearMap.range f = LinearMap.range (Bᴴ * A).mulVecLin := by
    ext y
    simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      mulVecLin_apply, Subtype.exists]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (mulVec_mulVec x Bᴴ A).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨A *ᵥ x, ⟨x, rfl⟩, mulVec_mulVec x Bᴴ A⟩
  have hrankBA : (Bᴴ * A).rank = A.rank := by
    change Module.finrank R (LinearMap.range (Bᴴ * A).mulVecLin) =
      Module.finrank R (LinearMap.range A.mulVecLin)
    rw [← hfrange]
    exact LinearMap.finrank_range_of_inj hfinj
  exact ⟨hAB, by omega⟩

/-- **Classical oblique projection formula**: if
$\mathcal{C}(A) \oplus \mathcal{N}(B^*) = \mathbb{K}^m$, then $P = A(B^*A)^+B^*$ is the
projection onto $\mathcal{C}(A)$ along $\mathcal{N}(B^*)$. -/
theorem obliqueProj_of_isCompl {A : Matrix m p R} {B : Matrix m q R}
    (h : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker Bᴴ.mulVecLin)) :
    IsIdempotentElem (obliqueProj A B) ∧
      LinearMap.range (obliqueProj A B).mulVecLin = LinearMap.range A.mulVecLin ∧
      LinearMap.ker (obliqueProj A B).mulVecLin = LinearMap.ker Bᴴ.mulVecLin := by
  obtain ⟨hAB, hBA⟩ := rank_eq_of_isCompl_range_ker_conjTranspose h
  have hrankP : (obliqueProj A B).rank = (Bᴴ * A).rank := rank_obliqueProj A B
  refine ⟨isIdempotentElem_obliqueProj A B, ?_, ?_⟩
  · have hPeq : obliqueProj A B = A * ((Bᴴ * A).pinv * Bᴴ) := by
      rw [obliqueProj_def, Matrix.mul_assoc]
    rw [hPeq]
    refine range_mulVecLin_mul_eq_of_rank_eq ?_
    rw [← hPeq, hrankP, ← hBA, hAB]
  · have hPeq : obliqueProj A B = (A * (Bᴴ * A).pinv) * Bᴴ := obliqueProj_def A B
    rw [hPeq]
    refine ker_mulVecLin_mul_eq_of_rank_eq ?_
    rw [← hPeq, hrankP, rank_conjTranspose_of_field, ← hBA]

/-- When $A = B$, the oblique projection simplifies to the orthogonal column-space projector
$A(A^*A)^+A^* = AA^+$. -/
theorem obliqueProj_self (A : Matrix m p R) : obliqueProj A A = A * A.pinv := by
  have hcompl : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker Aᴴ.mulVecLin) := by
    simpa only [conjTranspose_conjTranspose] using
      (isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose Aᴴ).symm
  obtain ⟨hId, hr, hk⟩ := obliqueProj_of_isCompl hcompl
  exact eq_of_isIdempotentElem_of_range_eq_of_ker_eq hId (isIdempotentElem_mul_pinv A)
    (hr.trans (range_mul_pinv A).symm) (hk.trans (ker_mul_pinv A).symm)

/-- If $A$ and $B$ both have full row rank, then $A(B^*A)^+B^* = I$. -/
theorem obliqueProj_eq_one_of_full_row_rank [DecidableEq m] {A : Matrix m p R} {B : Matrix m q R}
    (hA : A.rank = Fintype.card m) (hB : B.rank = Fintype.card m) :
    obliqueProj A B = 1 := by
  have hrA : LinearMap.range A.mulVecLin = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    change A.rank = Module.finrank R (m → R)
    rw [hA, Module.finrank_pi]
  have hkB : LinearMap.ker Bᴴ.mulVecLin = ⊥ := by
    rw [← Submodule.finrank_eq_zero]
    have hnull := Bᴴ.mulVecLin.finrank_range_add_finrank_ker
    change Bᴴ.rank + Module.finrank R (LinearMap.ker Bᴴ.mulVecLin) =
      Module.finrank R (m → R) at hnull
    rw [rank_conjTranspose_of_field, hB, Module.finrank_pi] at hnull
    omega
  have hcompl : IsCompl (LinearMap.range A.mulVecLin) (LinearMap.ker Bᴴ.mulVecLin) := by
    rw [hrA, hkB]
    exact isCompl_top_bot
  obtain ⟨hId, hr, hk⟩ := obliqueProj_of_isCompl hcompl
  have hId1 : IsIdempotentElem (1 : Matrix m m R) := by
    rw [IsIdempotentElem, Matrix.mul_one]
  have hr1 : LinearMap.range (1 : Matrix m m R).mulVecLin = ⊤ := by
    rw [mulVecLin_one, LinearMap.range_id]
  have hk1 : LinearMap.ker (1 : Matrix m m R).mulVecLin = ⊥ := by
    rw [mulVecLin_one, LinearMap.ker_id]
  exact eq_of_isIdempotentElem_of_range_eq_of_ker_eq hId hId1
    (hr.trans (hrA.trans hr1.symm)) (hk.trans (hkB.trans hk1.symm))

/-! ### Pseudoinverses of Projections and Complementary Projections -/

/-- For an idempotent matrix `P`, its Moore–Penrose pseudoinverse `P.pinv` is idempotent if and
only if `P.pinv = Pᴴ` and `Pᴴ = P`. -/
theorem isIdempotentElem_pinv_iff_of_isIdempotentElem {P : Matrix m m R}
    (hP : IsIdempotentElem P) :
    IsIdempotentElem P.pinv ↔ P.pinv = Pᴴ ∧ Pᴴ = P := by
  refine ⟨fun hPinv ↦ ?_, fun ⟨h1, h2⟩ ↦ by rwa [h1, h2]⟩
  have hPH_id : IsIdempotentElem Pᴴ := isIdempotentElem_conjTranspose hP
  have hpinv_eq : P.pinv = Pᴴ :=
    eq_of_isIdempotentElem_of_range_eq_of_ker_eq hPinv hPH_id (range_pinv P) (ker_pinv P)
  have hPPH_id : (P * Pᴴ) * (P * Pᴴ) = P * Pᴴ := by
    rw [← hpinv_eq]
    exact (isIdempotentElem_mul_pinv P).eq
  let E : Matrix m m R := P - P * Pᴴ
  have hEH : Eᴴ = Pᴴ - P * Pᴴ := by
    dsimp [E]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
  have hEE : E * Eᴴ = 0 := by
    rw [hEH]
    dsimp [E]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have t1 : P * (P * Pᴴ) = P * Pᴴ := by rw [← Matrix.mul_assoc, hP.eq]
    have t2 : (P * Pᴴ) * Pᴴ = P * Pᴴ := by rw [Matrix.mul_assoc, hPH_id.eq]
    rw [t1, t2, hPPH_id, sub_self]
  have hE0 : P = P * Pᴴ := sub_eq_zero.mp (eq_zero_of_mul_conjTranspose_self_eq_zero hEE)
  have hPH_eq : Pᴴ = P := by
    calc Pᴴ = (P * Pᴴ)ᴴ := by rw [← hE0]
      _ = P * Pᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = P := hE0.symm
  exact ⟨hpinv_eq, hPH_eq⟩

/-- An idempotent matrix `P` has an idempotent Moore–Penrose pseudoinverse if and only if `P` is
an orthogonal projection. -/
theorem isIdempotentElem_pinv_iff_isOrthProjection {P : Matrix m m R} (hP : IsIdempotentElem P) :
    IsIdempotentElem P.pinv ↔ IsOrthProjection P := by
  rw [isIdempotentElem_pinv_iff_of_isIdempotentElem hP]
  refine ⟨fun ⟨_, hPH⟩ ↦ ⟨hP, hPH⟩, fun hOrth ↦ ?_⟩
  exact ⟨hOrth.pinv_eq_self.trans hOrth.isHermitian.eq.symm, hOrth.isHermitian.eq⟩

/-- For two orthogonal projections `P` and `Q`, the pseudoinverse of `P * Q` satisfies
$(PQ)^+ = Q(PQ)^+P$ and is itself idempotent. -/
theorem pinv_mul_of_isOrthProjection {P Q : Matrix n n R}
    (hP : IsOrthProjection P) (hQ : IsOrthProjection Q) :
    (P * Q).pinv = Q * (P * Q).pinv * P ∧ IsIdempotentElem (P * Q).pinv := by
  have hP2 : P * P = P := hP.mul_self
  have hQ2 : Q * Q = Q := hQ.mul_self
  have hPH : Pᴴ = P := hP.isHermitian.eq
  have hQH : Qᴴ = Q := hQ.isHermitian.eq
  have hmulP : (P * Q) * (P * Q).pinv * P = (P * Q) * (P * Q).pinv := by
    calc (P * Q) * (P * Q).pinv * P
        = (P * ((P * Q) * (P * Q).pinv))ᴴ := by
          rw [conjTranspose_mul, (isHermitian_mul_pinv (P * Q)).eq, hPH]
      _ = ((P * Q) * (P * Q).pinv)ᴴ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP2]
      _ = (P * Q) * (P * Q).pinv := (isHermitian_mul_pinv (P * Q)).eq
  have hQmul : Q * ((P * Q).pinv * (P * Q)) = (P * Q).pinv * (P * Q) := by
    calc Q * ((P * Q).pinv * (P * Q))
        = (((P * Q).pinv * (P * Q)) * Q)ᴴ := by
          rw [conjTranspose_mul, (isHermitian_pinv_mul (P * Q)).eq, hQH]
      _ = ((P * Q).pinv * (P * Q))ᴴ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ2]
      _ = (P * Q).pinv * (P * Q) := (isHermitian_pinv_mul (P * Q)).eq
  have hpinv : (P * Q).pinv = Q * (P * Q).pinv * P := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · calc (P * Q) * (Q * (P * Q).pinv * P) * (P * Q)
          = P * (Q * Q) * (P * Q).pinv * (P * P) * Q := by simp only [Matrix.mul_assoc]
        _ = (P * Q) * (P * Q).pinv * (P * Q) := by rw [hP2, hQ2]; simp only [Matrix.mul_assoc]
        _ = P * Q := mul_pinv_mul_self _
    · calc (Q * (P * Q).pinv * P) * (P * Q) * (Q * (P * Q).pinv * P)
          = Q * (P * Q).pinv * (P * P) * (Q * Q) * (P * Q).pinv * P := by
            simp only [Matrix.mul_assoc]
        _ = Q * ((P * Q).pinv * (P * Q) * (P * Q).pinv) * P := by
            rw [hP2, hQ2]; simp only [Matrix.mul_assoc]
        _ = Q * (P * Q).pinv * P := by rw [pinv_mul_self_mul_pinv]
    · have heq : (P * Q) * (Q * (P * Q).pinv * P) = (P * Q) * (P * Q).pinv := by
        calc (P * Q) * (Q * (P * Q).pinv * P)
            = P * (Q * Q) * (P * Q).pinv * P := by simp only [Matrix.mul_assoc]
          _ = (P * Q) * (P * Q).pinv * P := by rw [hQ2]
          _ = (P * Q) * (P * Q).pinv := hmulP
      rw [heq]
      exact isHermitian_mul_pinv _
    · have heq : (Q * (P * Q).pinv * P) * (P * Q) = (P * Q).pinv * (P * Q) := by
        calc (Q * (P * Q).pinv * P) * (P * Q)
            = Q * (P * Q).pinv * (P * P) * Q := by simp only [Matrix.mul_assoc]
          _ = Q * ((P * Q).pinv * (P * Q)) := by rw [hP2]; simp only [Matrix.mul_assoc]
          _ = (P * Q).pinv * (P * Q) := hQmul
      rw [heq]
      exact isHermitian_pinv_mul _
  refine ⟨hpinv, ?_⟩
  rw [IsIdempotentElem]
  calc (P * Q).pinv * (P * Q).pinv
      = (Q * (P * Q).pinv * P) * (Q * (P * Q).pinv * P) := by rw [← hpinv]
    _ = Q * ((P * Q).pinv * (P * Q) * (P * Q).pinv) * P := by simp only [Matrix.mul_assoc]
    _ = Q * (P * Q).pinv * P := by rw [pinv_mul_self_mul_pinv]
    _ = (P * Q).pinv := hpinv.symm

/-- **Prescribed projection via pseudoinverse**: if $V \oplus W = \mathbb{K}^m$, $P_V$ is an
orthogonal projection onto $V$, and $P_{W^\perp}$ is an orthogonal projection with null space $W$,
then $(P_{W^\perp} P_V)^+ = P_V (P_{W^\perp} P_V)^+ P_{W^\perp}$ is the projection onto $V$
along $W$. -/
theorem pinv_mul_orthProj_eq_prescribed_proj {V W : Submodule R (m → R)} (hVW : IsCompl V W)
    {PV PWperp : Matrix m m R} (hPV : IsOrthProjection PV) (hPW : IsOrthProjection PWperp)
    (hrV : LinearMap.range PV.mulVecLin = V) (hkW : LinearMap.ker PWperp.mulVecLin = W) :
    IsIdempotentElem (PWperp * PV).pinv ∧
      LinearMap.range (PWperp * PV).pinv.mulVecLin = V ∧
      LinearMap.ker (PWperp * PV).pinv.mulVecLin = W ∧
      (PWperp * PV).pinv = obliqueProj PV PWperp := by
  have heq : (PWperp * PV).pinv = obliqueProj PV PWperp := by
    rw [obliqueProj_def, hPW.isHermitian.eq]
    exact (pinv_mul_of_isOrthProjection hPW hPV).1
  have hcompl : IsCompl (LinearMap.range PV.mulVecLin) (LinearMap.ker PWperpᴴ.mulVecLin) := by
    rwa [hrV, hPW.isHermitian.eq, hkW]
  obtain ⟨hId, hr, hk⟩ := obliqueProj_of_isCompl hcompl
  rw [hrV] at hr
  rw [hPW.isHermitian.eq, hkW] at hk
  rw [← heq] at hId hr hk
  exact ⟨hId, hr, hk, heq⟩

/-- Every idempotent matrix can be written in oblique-projection form $P = A(B^*A)^+B^*$. -/
theorem exists_obliqueProj_eq_of_isIdempotentElem {P : Matrix m m R} (hP : IsIdempotentElem P) :
    ∃ (A B : Matrix m m R), P = obliqueProj A B := by
  refine ⟨P, Pᴴ, ?_⟩
  rw [obliqueProj_def, conjTranspose_conjTranspose, hP.eq, mul_pinv_mul_self]

private lemma isOrthProjection_one_sub_mul_pinv [DecidableEq m] (M : Matrix m k R) :
    IsOrthProjection (1 - M * M.pinv) :=
  ⟨isIdempotentElem_one_sub (isIdempotentElem_mul_pinv M), by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, (isHermitian_mul_pinv M).eq]⟩

private lemma range_one_sub_mul_pinv [DecidableEq m] (M : Matrix m k R) :
    LinearMap.range (1 - M * M.pinv).mulVecLin = LinearMap.ker Mᴴ.mulVecLin :=
  (range_one_sub_of_isIdempotentElem (isIdempotentElem_mul_pinv M)).trans (ker_mul_pinv M)

private lemma ker_one_sub_mul_pinv [DecidableEq m] (M : Matrix m k R) :
    LinearMap.ker (1 - M * M.pinv).mulVecLin = LinearMap.range M.mulVecLin :=
  (ker_one_sub_of_isIdempotentElem (isIdempotentElem_mul_pinv M)).trans (range_mul_pinv M)

/-- **Complementary oblique projection formula**: for any $A \in \mathbb{K}^{m \times p}$ and
$B \in \mathbb{K}^{m \times q}$, the complementary projection $I - A(B^*A)^+B^*$ is given by
$C(DC)^+D$ where $C = I - (BB^*A)(BB^*A)^+$ and $D = I - (AA^*B)(AA^*B)^+$. -/
theorem one_sub_obliqueProj [DecidableEq m] (A : Matrix m p R) (B : Matrix m q R) :
    1 - obliqueProj A B =
      (1 - (B * Bᴴ * A) * (B * Bᴴ * A).pinv) *
        ((1 - (A * Aᴴ * B) * (A * Aᴴ * B).pinv) *
          (1 - (B * Bᴴ * A) * (B * Bᴴ * A).pinv)).pinv *
        (1 - (A * Aᴴ * B) * (A * Aᴴ * B).pinv) := by
  let P : Matrix m m R := obliqueProj A B
  let C : Matrix m m R := 1 - (B * Bᴴ * A) * (B * Bᴴ * A).pinv
  let D : Matrix m m R := 1 - (A * Aᴴ * B) * (A * Aᴴ * B).pinv
  have hP : IsIdempotentElem P := isIdempotentElem_obliqueProj A B
  have hDH : Dᴴ = D := (isOrthProjection_one_sub_mul_pinv (A * Aᴴ * B)).isHermitian.eq
  have hrC : LinearMap.range C.mulVecLin = LinearMap.ker P.mulVecLin := by
    rw [range_one_sub_mul_pinv, ker_obliqueProj]
    congr 2
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hkD : LinearMap.ker Dᴴ.mulVecLin = LinearMap.range P.mulVecLin := by
    rw [hDH, ker_one_sub_mul_pinv, range_obliqueProj]
  have hcompl : IsCompl (LinearMap.range C.mulVecLin) (LinearMap.ker Dᴴ.mulVecLin) := by
    rw [hrC, hkD]
    exact (isIdempotentElem_isCompl_range_ker hP).symm
  obtain ⟨hIdCD, hrCD, hkCD⟩ := obliqueProj_of_isCompl hcompl
  have heq : 1 - P = obliqueProj C D :=
    eq_of_isIdempotentElem_of_range_eq_of_ker_eq (isIdempotentElem_one_sub hP) hIdCD
      ((range_one_sub_of_isIdempotentElem hP).trans (hrC.symm.trans hrCD.symm))
      ((ker_one_sub_of_isIdempotentElem hP).trans (hkD.symm.trans hkCD.symm))
  simpa only [P, C, D, obliqueProj_def, hDH] using heq

/-! ### Products of Orthogonal Projections and the Reverse-Order Law -/

/-- A vector is fixed by the product `P * Q` of two orthogonal projections if and only if it lies
in the intersection of their ranges. -/
theorem mul_mulVec_eq_self_iff_of_isOrthProjection {P Q : Matrix n n R}
    (hP : IsOrthProjection P) (hQ : IsOrthProjection Q) (v : n → R) :
    (P * Q) *ᵥ v = v ↔ v ∈ LinearMap.range P.mulVecLin ∧ v ∈ LinearMap.range Q.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun ⟨hvP, hvQ⟩ ↦ ?_⟩
  · have hvP : v ∈ LinearMap.range P.mulVecLin :=
      ⟨Q *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, h]⟩
    have hPv : P *ᵥ v = v :=
      mulVec_eq_self_of_isIdempotentElem_of_mem_range hP.isIdempotentElem hvP
    let w : n → R := v - Q *ᵥ v
    have hwQ : w ∈ LinearMap.ker Q.mulVecLin :=
      sub_mulVec_mem_ker_of_isIdempotentElem hQ.isIdempotentElem v
    have hwP : w ∈ LinearMap.ker P.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      dsimp [w]
      rw [mulVec_sub, hPv, mulVec_mulVec, h, sub_self]
    have h1 : star v ⬝ᵥ w = 0 :=
      (isOrthProjection_iff_range_ker_orthogonal hP.isIdempotentElem).mp hP v hvP w hwP
    have h2 : star (Q *ᵥ v) ⬝ᵥ w = 0 :=
      (isOrthProjection_iff_range_ker_orthogonal hQ.isIdempotentElem).mp
        hQ (Q *ᵥ v) ⟨v, rfl⟩ w hwQ
    have hww : star w ⬝ᵥ w = 0 := by
      dsimp [w]
      rw [star_sub, sub_dotProduct, h1, h2, sub_self]
    have hw0 : w = 0 := eq_zero_of_star_dotProduct_self_eq_zero hww
    have hQv : Q *ᵥ v = v := (sub_eq_zero.mp hw0).symm
    exact ⟨hvP, ⟨v, hQv⟩⟩
  · rw [← mulVec_mulVec,
      mulVec_eq_self_of_isIdempotentElem_of_mem_range hQ.isIdempotentElem hvQ,
      mulVec_eq_self_of_isIdempotentElem_of_mem_range hP.isIdempotentElem hvP]

/-- If the product `P * Q` of two orthogonal projections is idempotent, then its column space is
the intersection $\mathcal{C}(P) \cap \mathcal{C}(Q)$. -/
theorem range_mul_of_isOrthProjection_of_isIdempotentElem {P Q : Matrix n n R}
    (hP : IsOrthProjection P) (hQ : IsOrthProjection Q) (hPQ : IsIdempotentElem (P * Q)) :
    LinearMap.range (P * Q).mulVecLin =
      LinearMap.range P.mulVecLin ⊓ LinearMap.range Q.mulVecLin := by
  ext v
  rw [Submodule.mem_inf, mem_range_iff_mulVec_eq_self_of_isIdempotentElem hPQ,
    mul_mulVec_eq_self_iff_of_isOrthProjection hP hQ]

/-- **Consequences of the reverse-order law for `obliqueProj`**: if $(B^*A)^+ = A^+(B^*)^+$, then
$P = A(B^*A)^+B^* = AA^+BB^+$ is the orthogonal projection onto
$\mathcal{C}(A) \cap \mathcal{C}(B)$ with orthogonal null-space decomposition
$\mathcal{N}(P) = (\mathcal{N}(A^*) \cap \mathcal{C}(B)) \oplus^\perp \mathcal{N}(B^*)$. -/
theorem obliqueProj_of_pinv_mul_eq {A : Matrix m p R} {B : Matrix m q R}
    (hROL : (Bᴴ * A).pinv = A.pinv * Bᴴ.pinv) :
    obliqueProj A B = (A * A.pinv) * (B * B.pinv) ∧
      IsOrthProjection (obliqueProj A B) ∧
      LinearMap.range (obliqueProj A B).mulVecLin =
        LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin ∧
      LinearMap.ker (obliqueProj A B).mulVecLin =
        (LinearMap.ker Aᴴ.mulVecLin ⊓ LinearMap.range B.mulVecLin) ⊔ LinearMap.ker Bᴴ.mulVecLin ∧
      (∀ u ∈ LinearMap.ker Aᴴ.mulVecLin ⊓ LinearMap.range B.mulVecLin,
        ∀ w ∈ LinearMap.ker Bᴴ.mulVecLin, star u ⬝ᵥ w = 0) := by
  have hEq : obliqueProj A B = (A * A.pinv) * (B * B.pinv) := by
    rw [obliqueProj_def, hROL, pinv_conjTranspose]
    calc A * (A.pinv * B.pinvᴴ) * Bᴴ
        = (A * A.pinv) * (B * B.pinv)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A * A.pinv) * (B * B.pinv) := by rw [(isHermitian_mul_pinv B).eq]
  have hId : IsIdempotentElem (obliqueProj A B) := isIdempotentElem_obliqueProj A B
  have hIdProd : IsIdempotentElem ((A * A.pinv) * (B * B.pinv)) := hEq ▸ hId
  have hPA : IsOrthProjection (A * A.pinv) := isOrthProjection_mul_pinv A
  have hPB : IsOrthProjection (B * B.pinv) := isOrthProjection_mul_pinv B
  have hRange : LinearMap.range (obliqueProj A B).mulVecLin =
      LinearMap.range A.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
    rw [hEq, range_mul_of_isOrthProjection_of_isIdempotentElem hPA hPB hIdProd,
      range_mul_pinv, range_mul_pinv]
  have hOrth : IsOrthProjection (obliqueProj A B) := by
    rw [isOrthProjection_iff_range_ker_orthogonal hId]
    intro u hu v hv
    rw [hRange, Submodule.mem_inf] at hu
    have huA : (A * A.pinv) *ᵥ u = u := (mul_pinv_mulVec_eq_iff_mem_range A u).mpr hu.1
    have huB : (B * B.pinv) *ᵥ u = u := (mul_pinv_mulVec_eq_iff_mem_range B u).mpr hu.2
    rw [LinearMap.mem_ker, mulVecLin_apply, hEq] at hv
    calc star u ⬝ᵥ v
        = star ((B * B.pinv) *ᵥ ((A * A.pinv) *ᵥ u)) ⬝ᵥ v := by rw [huA, huB]
      _ = star ((A * A.pinv) *ᵥ u) ⬝ᵥ ((B * B.pinv)ᴴ *ᵥ v) := star_mulVec_dotProduct _ _ _
      _ = star u ⬝ᵥ ((A * A.pinv)ᴴ *ᵥ ((B * B.pinv)ᴴ *ᵥ v)) := star_mulVec_dotProduct _ _ _
      _ = star u ⬝ᵥ (((A * A.pinv) * (B * B.pinv)) *ᵥ v) := by
          rw [hPA.isHermitian.eq, hPB.isHermitian.eq, mulVec_mulVec]
      _ = 0 := by rw [hv, dotProduct_zero]
  have hKer : LinearMap.ker (obliqueProj A B).mulVecLin =
      (LinearMap.ker Aᴴ.mulVecLin ⊓ LinearMap.range B.mulVecLin) ⊔
        LinearMap.ker Bᴴ.mulVecLin := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply, hEq, ← mulVec_mulVec] at hx
      have h1 : (B * B.pinv) *ᵥ x ∈ LinearMap.ker Aᴴ.mulVecLin ⊓ LinearMap.range B.mulVecLin := by
        refine ⟨?_, ?_⟩
        · rw [← ker_mul_pinv A]
          exact hx
        · rw [← range_mul_pinv B]
          exact ⟨x, rfl⟩
      have h2 : x - (B * B.pinv) *ᵥ x ∈ LinearMap.ker Bᴴ.mulVecLin := by
        rw [← ker_mul_pinv B]
        exact sub_mulVec_mem_ker_of_isIdempotentElem hPB.isIdempotentElem x
      simpa only [add_sub_cancel] using Submodule.add_mem_sup h1 h2
    · intro u hu
      rw [Submodule.mem_inf] at hu
      rw [LinearMap.mem_ker, mulVecLin_apply, hEq, ← mulVec_mulVec,
        (mul_pinv_mulVec_eq_iff_mem_range B u).mpr hu.2]
      have hu' : u ∈ LinearMap.ker (A * A.pinv).mulVecLin := by
        rw [ker_mul_pinv A]
        exact hu.1
      exact hu'
    · intro w hw
      rw [← ker_mul_pinv B, LinearMap.mem_ker, mulVecLin_apply] at hw
      rw [LinearMap.mem_ker, mulVecLin_apply, hEq, ← mulVec_mulVec, hw, mulVec_zero]
  have hOrthSum : ∀ u ∈ LinearMap.ker Aᴴ.mulVecLin ⊓ LinearMap.range B.mulVecLin,
      ∀ w ∈ LinearMap.ker Bᴴ.mulVecLin, star u ⬝ᵥ w = 0 := by
    intro u hu w hw
    have huB : u ∈ LinearMap.range (B * B.pinv).mulVecLin := by
      rw [range_mul_pinv B]
      exact hu.2
    have hwB : w ∈ LinearMap.ker (B * B.pinv).mulVecLin := by
      rwa [ker_mul_pinv B]
    exact (isOrthProjection_iff_range_ker_orthogonal hPB.isIdempotentElem).mp hPB u huB w hwB
  exact ⟨hEq, hOrth, hRange, hKer, hOrthSum⟩

/-- If the reverse-order law $(AB)^+ = B^+A^+$ holds, then
$\dim(\mathcal{C}(B) \cap \mathcal{C}(A^*)) = \mathrm{rank}(AB)$. -/
theorem finrank_range_inf_range_conjTranspose_of_pinv_mul_eq
    {A : Matrix m n R} {B : Matrix n k R} (hROL : (A * B).pinv = B.pinv * A.pinv) :
    Module.finrank R ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.range Aᴴ.mulVecLin) =
      (A * B).rank := by
  have hROL' : ((Aᴴ)ᴴ * B).pinv = B.pinv * ((Aᴴ)ᴴ).pinv := by
    simpa only [conjTranspose_conjTranspose] using hROL
  have hRange := (obliqueProj_of_pinv_mul_eq hROL').2.2.1
  calc Module.finrank R ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.range Aᴴ.mulVecLin)
      = Module.finrank R ↥(LinearMap.range (obliqueProj B Aᴴ).mulVecLin) := by rw [hRange]
    _ = (obliqueProj B Aᴴ).rank := rfl
    _ = ((Aᴴ)ᴴ * B).rank := rank_obliqueProj B Aᴴ
    _ = (A * B).rank := by rw [conjTranspose_conjTranspose]

/-- **Four-way characterization of the reverse-order law** (`(A * B).pinv = B.pinv * A.pinv`):
1. $(AB)^+ = B^+ A^+$,
2. $B(AB)^+A$ is an orthogonal projection,
3. $\mathcal{C}(BB^*A^*) \oplus \mathcal{N}(B^*A^*A)$ is an orthogonal decomposition,
4. $\mathcal{C}(BB^*A^*) = \mathcal{C}(A^*AB)$. -/
theorem pinv_mul_eq_tfae (A : Matrix m n R) (B : Matrix n k R) :
    List.TFAE
      [ (A * B).pinv = B.pinv * A.pinv,
        IsOrthProjection (B * (A * B).pinv * A),
        IsCompl (LinearMap.range (B * Bᴴ * Aᴴ).mulVecLin)
          (LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin) ∧
          (∀ u ∈ LinearMap.range (B * Bᴴ * Aᴴ).mulVecLin,
            ∀ v ∈ LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin, star u ⬝ᵥ v = 0),
        LinearMap.range (B * Bᴴ * Aᴴ).mulVecLin =
          LinearMap.range (Aᴴ * A * B).mulVecLin ] := by
  have hP : obliqueProj B Aᴴ = B * (A * B).pinv * A := by
    rw [obliqueProj_def, conjTranspose_conjTranspose]
  have hrP : LinearMap.range (B * (A * B).pinv * A).mulVecLin =
      LinearMap.range (B * Bᴴ * Aᴴ).mulVecLin := by
    rw [← hP, range_obliqueProj]
  have hkP : LinearMap.ker (B * (A * B).pinv * A).mulVecLin =
      LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin := by
    rw [← hP, ker_obliqueProj, conjTranspose_conjTranspose]
  have hrPH : LinearMap.range (B * (A * B).pinv * A)ᴴ.mulVecLin =
      LinearMap.range (Aᴴ * A * B).mulVecLin := by
    rw [← hP, obliqueProj_conjTranspose, range_obliqueProj, conjTranspose_conjTranspose]
  tfae_have 1 → 2 := fun hROL ↦ by
    have hROL' : ((Aᴴ)ᴴ * B).pinv = B.pinv * ((Aᴴ)ᴴ).pinv := by
      simpa only [conjTranspose_conjTranspose] using hROL
    rw [← hP]
    exact (obliqueProj_of_pinv_mul_eq hROL').2.1
  tfae_have 2 → 3 := fun hOrth ↦ by
    rw [← hrP, ← hkP]
    exact ⟨isIdempotentElem_isCompl_range_ker hOrth.isIdempotentElem,
      (isOrthProjection_iff_range_ker_orthogonal hOrth.isIdempotentElem).mp hOrth⟩
  tfae_have 3 → 4 := fun ⟨_, horth⟩ ↦ by
    have hId : IsIdempotentElem (B * (A * B).pinv * A) := hP ▸ isIdempotentElem_obliqueProj B Aᴴ
    have hOrth : IsOrthProjection (B * (A * B).pinv * A) := by
      rw [isOrthProjection_iff_range_ker_orthogonal hId, hrP, hkP]
      exact horth
    rw [← hrP, ← hrPH, hOrth.isHermitian.eq]
  tfae_have 4 → 1 := fun hEq ↦ by
    rw [pinv_mul_eq_iff_greville]
    refine ⟨?_, ?_⟩
    · rw [hEq, Matrix.mul_assoc, mulVecLin_mul]
      exact LinearMap.range_comp_le_range (A * B).mulVecLin Aᴴ.mulVecLin
    · rw [← hEq, Matrix.mul_assoc, mulVecLin_mul]
      exact LinearMap.range_comp_le_range (Bᴴ * Aᴴ).mulVecLin B.mulVecLin
  tfae_finish

end ObliqueProjection

end Papers.arxiv_2406_03992
