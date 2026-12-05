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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Classical Wedderburn Rank Reduction and Greville's Reverse-Order Law

This module formalizes Section 1 (`introduction.tex`), Section 2 (`notation.tex`), and Section 3
(`prelim.tex`) of Oskar Kędzierski, *Generalized Wedderburn Rank Reduction* (`arXiv:2406.03992v1`):

1. **Moore–Penrose orthogonal projections and range/kernel dualities** (`prelim.tex:3-14`,
   `notation.tex:1-4`):
   - `isIdempotentElem_mul_pinv`, `isIdempotentElem_pinv_mul`
   - `range_mul_pinv`, `ker_mul_pinv`, `range_pinv_mul`, `ker_pinv_mul`, `range_pinv`, `ker_pinv`
   - `mul_pinv_mulVec_eq_iff_mem_range`, `pinv_mul_mulVec_eq_iff_mem_range_conjTranspose`
   - `range_mulVecLin_le_iff_ker_conjTranspose_le`, `range_mulVecLin_eq_iff_ker_conjTranspose_eq`
2. **Row-space and column-space cancellation (Lemma 3.1,
   `prelim.tex:20-27`)**:
   - `range_mulVecLin_mul_mul_conjTranspose`: $\mathcal{C}(AB) = \mathcal{C}(ABB^*)$.
   - `ker_mulVecLin_conjTranspose_mul_mul`: $\mathcal{N}(AB) = \mathcal{N}(A^*AB)$.
3. **Equal-rank null-space and column-space identities (Lemma 3.2,
   `prelim.tex:31-39`)**:
   - `ker_mulVecLin_mul_eq_of_rank_eq`, `ker_mulVecLin_mul_eq_of_rank_eq_of_rank_eq`
   - `range_mulVecLin_mul_eq_of_rank_eq`
4. **Greville's reverse-order law and equal-rank specialization (`\label{eq:Grevilles_cond}`,
   Corollary 3.3 `\label{cor:Greville_cond}`, `prelim.tex:16-18, 40-47`)**:
   - `pinv_mul_eq_iff_greville`: $(AB)^+ = B^+ A^+ \iff
     \mathcal{C}(BB^*A^*) \subseteq \mathcal{C}(A^*) \land
     \mathcal{C}(A^*AB) \subseteq \mathcal{C}(B)$.
   - `pinv_mul_eq_iff_ker_greville`: dual null-space formulation of Greville's condition.
   - `pinv_mul_eq_iff_ker_eq_of_rank_eq`: if $\mathrm{rank}(A) = \mathrm{rank}(B) =
     \mathrm{rank}(AB)$, then $(AB)^+ = B^+ A^+ \iff \mathcal{N}(B^*) = \mathcal{N}(A)$.
5. **Classical Wedderburn rank reduction formula (Lemma 1.1,
   `introduction.tex:2-41`)**:
   - `ker_classicWedderburnBlock_eq_sup`, `disjoint_ker_range_of_isUnit_conjTranspose_mul_mul`:
     $\mathcal{N}(A - AXM^{-1}Y^*A) = \mathcal{N}(A) \oplus \mathcal{C}(X)$.
   - `rank_classicWedderburnBlock`: $\mathrm{rank}(A - AXM^{-1}Y^*A) = \mathrm{rank}(A) - k$.
   - `rank_classicWedderburnVec`: $\mathrm{rank}(A - \omega^{-1} A x y^* A) = \mathrm{rank}(A) - 1$
     when $\omega = y^* A x \neq 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_03992

open Matrix

/-! ### Section 2 & Section 3.1: Moore–Penrose Orthogonal Projections and Range/Kernel Dualities -/

section OrthProjectionDefs

variable {R m : Type*} [Semiring R] [StarRing R] [Fintype m]

/-- A square matrix `P` is an *orthogonal projection* (`notation.tex:3-4`) if it is idempotent
(`P * P = P`) and Hermitian (`Pᴴ = P`). -/
@[expose] def IsOrthProjection (P : Matrix m m R) : Prop :=
  IsIdempotentElem P ∧ P.IsHermitian

/-- Definitional expansion of `IsOrthProjection`. -/
theorem isOrthProjection_def (P : Matrix m m R) :
    IsOrthProjection P ↔ IsIdempotentElem P ∧ P.IsHermitian := Iff.rfl

/-- Characterization of `IsOrthProjection P` as `P * P = P ∧ P.IsHermitian`. -/
@[simp, grind =] theorem isOrthProjection_iff {P : Matrix m m R} :
    IsOrthProjection P ↔ P * P = P ∧ P.IsHermitian := Iff.rfl

/-- Extracts idempotence `P * P = P` from `IsOrthProjection P`. -/
theorem IsOrthProjection.mul_self {P : Matrix m m R} (hP : IsOrthProjection P) :
    P * P = P := hP.1

/-- Extracts `IsIdempotentElem P` from `IsOrthProjection P`. -/
theorem IsOrthProjection.isIdempotentElem {P : Matrix m m R} (hP : IsOrthProjection P) :
    IsIdempotentElem P := hP.1

/-- Extracts Hermitian symmetry `P.IsHermitian` from `IsOrthProjection P`. -/
theorem IsOrthProjection.isHermitian {P : Matrix m m R} (hP : IsOrthProjection P) :
    P.IsHermitian := hP.2

end OrthProjectionDefs

section MoorePenroseProjections

variable {R m n k l : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype k] [Fintype l]

/-- For any matrix `A`, `A * A.pinv` is idempotent (`prelim.tex:10`). -/
theorem isIdempotentElem_mul_pinv (A : Matrix m n R) :
    IsIdempotentElem (A * A.pinv) :=
  (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_left

/-- For any matrix `A`, `A.pinv * A` is idempotent (`prelim.tex:10`). -/
theorem isIdempotentElem_pinv_mul (A : Matrix m n R) :
    IsIdempotentElem (A.pinv * A) :=
  (isMoorePenroseInverse_pinv A).isInnerInverse.isIdempotentElem_mul_right

/-- For any matrix `A`, `A * A.pinv` is an orthogonal projection (`prelim.tex:10`). -/
theorem isOrthProjection_mul_pinv (A : Matrix m n R) :
    IsOrthProjection (A * A.pinv) :=
  ⟨isIdempotentElem_mul_pinv A, isHermitian_mul_pinv A⟩

/-- For any matrix `A`, `A.pinv * A` is an orthogonal projection (`prelim.tex:10`). -/
theorem isOrthProjection_pinv_mul (A : Matrix m n R) :
    IsOrthProjection (A.pinv * A) :=
  ⟨isIdempotentElem_pinv_mul A, isHermitian_pinv_mul A⟩

/-- Additional normal-equation matrix identity `A.pinv * A * Aᴴ = Aᴴ`. -/
theorem pinv_mul_self_mul_conjTranspose (A : Matrix m n R) :
    A.pinv * A * Aᴴ = Aᴴ := by
  calc A.pinv * A * Aᴴ
      = (A.pinv * A)ᴴ * Aᴴ := by rw [(isHermitian_pinv_mul A).eq]
    _ = (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul, Matrix.mul_assoc]
    _ = Aᴴ := by rw [mul_pinv_mul_self]

/-- Additional normal-equation matrix identity `A * Aᴴ * A.pinvᴴ = A`. -/
theorem mul_conjTranspose_mul_pinv_conjTranspose (A : Matrix m n R) :
    A * Aᴴ * A.pinvᴴ = A := by
  have h := congrArg conjTranspose (pinv_mul_self_mul_conjTranspose A)
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- Additional normal-equation matrix identity `A.pinvᴴ * Aᴴ * A = A`. -/
theorem pinv_conjTranspose_mul_conjTranspose_mul_self (A : Matrix m n R) :
    A.pinvᴴ * Aᴴ * A = A := by
  calc A.pinvᴴ * Aᴴ * A
      = (A * A.pinv)ᴴ * A := by rw [← conjTranspose_mul]
    _ = A * A.pinv * A := by rw [(isHermitian_mul_pinv A).eq]
    _ = A := mul_pinv_mul_self A

/-- Additional normal-equation matrix identity `Aᴴ * A.pinvᴴ * A.pinv = A.pinv`. -/
theorem conjTranspose_mul_pinv_conjTranspose_mul_pinv (A : Matrix m n R) :
    Aᴴ * A.pinvᴴ * A.pinv = A.pinv := by
  calc Aᴴ * A.pinvᴴ * A.pinv
      = (A.pinv * A)ᴴ * A.pinv := by rw [← conjTranspose_mul]
    _ = A.pinv * A * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
    _ = A.pinv := pinv_mul_self_mul_pinv A

/-- Contraction identity `A * Aᴴ * A.pinvᴴ * A.pinv = A * A.pinv`. -/
theorem mul_conjTranspose_mul_pinv_conjTranspose_mul_pinv (A : Matrix m n R) :
    A * Aᴴ * A.pinvᴴ * A.pinv = A * A.pinv := by
  rw [mul_conjTranspose_mul_pinv_conjTranspose]

/-- Contraction identity `A.pinv * A.pinvᴴ * Aᴴ * A = A.pinv * A`. -/
theorem pinv_mul_pinv_conjTranspose_mul_conjTranspose_mul_self (A : Matrix m n R) :
    A.pinv * A.pinvᴴ * Aᴴ * A = A.pinv * A := by
  calc A.pinv * A.pinvᴴ * Aᴴ * A
      = A.pinv * (A.pinvᴴ * Aᴴ * A) := by simp only [Matrix.mul_assoc]
    _ = A.pinv * A := by rw [pinv_conjTranspose_mul_conjTranspose_mul_self]

/-- The column space of `A * A.pinv` equals the column space of `A` (`prelim.tex:12`,
$\mathcal{C}(AA^+) = \mathcal{C}(A)$). -/
theorem range_mul_pinv (A : Matrix m n R) :
    LinearMap.range (A * A.pinv).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.pinv.mulVecLin A.mulVecLin
  · rintro _ ⟨x, rfl⟩
    exact ⟨A *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]⟩

/-- The null space of `A * A.pinv` equals the null space of `Aᴴ` (`prelim.tex:12`,
$\mathcal{N}(AA^+) = \mathcal{N}(A^*)$). -/
theorem ker_mul_pinv (A : Matrix m n R) :
    LinearMap.ker (A * A.pinv).mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Aᴴ *ᵥ x = (Aᴴ * A * A.pinv) *ᵥ x := by rw [conjTranspose_mul_self_mul_pinv]
      _ = Aᴴ *ᵥ ((A * A.pinv) *ᵥ x) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [h, mulVec_zero]
  · calc (A * A.pinv) *ᵥ x = (A * A.pinv)ᴴ *ᵥ x := by rw [(isHermitian_mul_pinv A).eq]
      _ = A.pinvᴴ *ᵥ (Aᴴ *ᵥ x) := by rw [conjTranspose_mul, mulVec_mulVec]
      _ = 0 := by rw [h, mulVec_zero]

/-- The column space of `A.pinv * A` equals the column space of `Aᴴ` (`prelim.tex:13`,
$\mathcal{C}(A^+A) = \mathcal{C}(A^*)$). -/
theorem range_pinv_mul (A : Matrix m n R) :
    LinearMap.range (A.pinv * A).mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  have h := range_mul_pinv Aᴴ
  rwa [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq] at h

/-- The null space of `A.pinv * A` equals the null space of `A` (`prelim.tex:13`,
$\mathcal{N}(A^+A) = \mathcal{N}(A)$). -/
theorem ker_pinv_mul (A : Matrix m n R) :
    LinearMap.ker (A.pinv * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← mulVec_mulVec, h, mulVec_zero]⟩
  calc A *ᵥ x = (A * (A.pinv * A)) *ᵥ x := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    _ = A *ᵥ ((A.pinv * A) *ᵥ x) := by rw [mulVec_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

/-- The column space of `A.pinv` equals the column space of `Aᴴ`
($\mathcal{C}(A^+) = \mathcal{C}(A^*)$). -/
theorem range_pinv (A : Matrix m n R) :
    LinearMap.range A.pinv.mulVecLin = LinearMap.range Aᴴ.mulVecLin := by
  rw [← range_pinv_mul A]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨A.pinv *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, pinv_mul_self_mul_pinv]⟩
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range A.mulVecLin A.pinv.mulVecLin

/-- The null space of `A.pinv` equals the null space of `Aᴴ`
($\mathcal{N}(A^+) = \mathcal{N}(A^*)$). -/
theorem ker_pinv (A : Matrix m n R) :
    LinearMap.ker A.pinv.mulVecLin = LinearMap.ker Aᴴ.mulVecLin := by
  rw [← ker_mul_pinv A]
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun h ↦ by rw [← mulVec_mulVec, h, mulVec_zero], fun h ↦ ?_⟩
  calc A.pinv *ᵥ x = (A.pinv * (A * A.pinv)) *ᵥ x := by
        rw [← Matrix.mul_assoc, pinv_mul_self_mul_pinv]
    _ = A.pinv *ᵥ ((A * A.pinv) *ᵥ x) := by rw [mulVec_mulVec]
    _ = 0 := by rw [h, mulVec_zero]

/-- A vector `v` lies in the column space of `A` if and only if `(A * A.pinv) *ᵥ v = v`. -/
theorem mul_pinv_mulVec_eq_iff_mem_range (A : Matrix m n R) (v : m → R) :
    (A * A.pinv) *ᵥ v = v ↔ v ∈ LinearMap.range A.mulVecLin := by
  refine ⟨fun h ↦ ⟨A.pinv *ᵥ v, by rw [mulVecLin_apply, mulVec_mulVec, h]⟩, ?_⟩
  rintro ⟨x, rfl⟩
  simp only [mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]

/-- A matrix `B` has column space contained in `A`'s column space if and only if
`(A * A.pinv) * B = B`. -/
theorem range_mulVecLin_le_iff_mul_pinv_mul_eq (A : Matrix m n R) (B : Matrix m k R) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range A.mulVecLin ↔ (A * A.pinv) * B = B := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec]
    exact (mul_pinv_mulVec_eq_iff_mem_range A (B *ᵥ x)).mpr (h ⟨x, rfl⟩)
  · rw [← h, Matrix.mul_assoc, mulVecLin_mul]
    exact LinearMap.range_comp_le_range (A.pinv * B).mulVecLin A.mulVecLin

/-- A matrix `B` has column space contained in `Aᴴ`'s column space if and only if
`(A.pinv * A) * B = B`. -/
theorem range_mulVecLin_le_conjTranspose_iff_pinv_mul_mul_eq
    (A : Matrix m n R) (B : Matrix n k R) :
    LinearMap.range B.mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin ↔ (A.pinv * A) * B = B := by
  have h := range_mulVecLin_le_iff_mul_pinv_mul_eq Aᴴ B
  rwa [pinv_conjTranspose, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq] at h

/-- **Orthogonal-complement inclusion duality** (`notation.tex:1-2`, `prelim.tex:45-47`):
for matrices `A : Matrix m n R` and `B : Matrix m k R`, one has
$\mathcal{C}(A) \subseteq \mathcal{C}(B) \iff \mathcal{N}(B^*) \subseteq \mathcal{N}(A^*)$. -/
theorem range_mulVecLin_le_iff_ker_conjTranspose_le
    (A : Matrix m n R) (B : Matrix m k R) :
    LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin ↔
      LinearMap.ker Bᴴ.mulVecLin ≤ LinearMap.ker Aᴴ.mulVecLin := by
  classical
  rw [range_mulVecLin_le_iff_mul_pinv_mul_eq B A, ← ker_mul_pinv B]
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    calc Aᴴ *ᵥ x = ((B * B.pinv * A)ᴴ) *ᵥ x := by rw [h]
      _ = Aᴴ *ᵥ ((B * B.pinv)ᴴ *ᵥ x) := by rw [conjTranspose_mul, mulVec_mulVec]
      _ = Aᴴ *ᵥ ((B * B.pinv) *ᵥ x) := by rw [(isHermitian_mul_pinv B).eq]
      _ = 0 := by rw [hx, mulVec_zero]
  · let E : Matrix m n R := A - (B * B.pinv) * A
    have hBE : (B * B.pinv) * E = 0 := by
      dsimp [E]
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, (isIdempotentElem_mul_pinv B).eq, sub_self]
    have hAE : Aᴴ * E = 0 := by
      refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
      rw [toLin'_apply, toLin'_apply, zero_mulVec, ← mulVec_mulVec]
      have hEx : E *ᵥ x ∈ LinearMap.ker (B * B.pinv).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hBE, zero_mulVec]
      exact h hEx
    have hEE : Eᴴ * E = 0 := by
      calc Eᴴ * E = (Aᴴ - Aᴴ * (B * B.pinv)ᴴ) * E := by
            dsimp [E]
            rw [conjTranspose_sub, conjTranspose_mul]
        _ = Aᴴ * E - Aᴴ * ((B * B.pinv) * E) := by
            rw [Matrix.sub_mul, (isHermitian_mul_pinv B).eq, Matrix.mul_assoc]
        _ = 0 := by rw [hAE, hBE, Matrix.mul_zero, sub_self]
    exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hEE)).symm

/-- **Orthogonal-complement equality duality**: for matrices `A : Matrix m n R` and
`B : Matrix m k R`, one has
$\mathcal{C}(A) = \mathcal{C}(B) \iff \mathcal{N}(A^*) = \mathcal{N}(B^*)$. -/
theorem range_mulVecLin_eq_iff_ker_conjTranspose_eq
    (A : Matrix m n R) (B : Matrix m k R) :
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ↔
      LinearMap.ker Aᴴ.mulVecLin = LinearMap.ker Bᴴ.mulVecLin := by
  rw [le_antisymm_iff, le_antisymm_iff, range_mulVecLin_le_iff_ker_conjTranspose_le,
    range_mulVecLin_le_iff_ker_conjTranspose_le, and_comm]

/-- Two matrices `A : Matrix m n R` and `B : Matrix m k R` have the same column space if and only
if their orthogonal column-space projectors coincide (`A * A.pinv = B * B.pinv`). -/
theorem range_mulVecLin_eq_iff_mul_pinv_eq
    (A : Matrix m n R) (B : Matrix m k R) :
    LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin ↔
      A * A.pinv = B * B.pinv := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hAB : (A * A.pinv) * B = B :=
      (range_mulVecLin_le_iff_mul_pinv_mul_eq A B).mp h.ge
    have hBA : (B * B.pinv) * A = A :=
      (range_mulVecLin_le_iff_mul_pinv_mul_eq B A).mp h.le
    calc A * A.pinv = ((B * B.pinv) * A) * A.pinv := by rw [hBA]
      _ = (B * B.pinv) * (A * A.pinv) := by rw [Matrix.mul_assoc]
      _ = ((A * A.pinv) * (B * B.pinv))ᴴ := by
          rw [conjTranspose_mul, (isHermitian_mul_pinv A).eq, (isHermitian_mul_pinv B).eq]
      _ = (B * B.pinv)ᴴ := by rw [← Matrix.mul_assoc, hAB]
      _ = B * B.pinv := (isHermitian_mul_pinv B).eq
  · rw [← range_mul_pinv A, ← range_mul_pinv B, h]

/-- Two matrices `A : Matrix m n R` and `B : Matrix k n R` have the same row space
($\mathcal{C}(A^*) = \mathcal{C}(B^*)$) if and only if `A.pinv * A = B.pinv * B`. -/
theorem range_conjTranspose_eq_iff_pinv_mul_eq
    (A : Matrix m n R) (B : Matrix k n R) :
    LinearMap.range Aᴴ.mulVecLin = LinearMap.range Bᴴ.mulVecLin ↔
      A.pinv * A = B.pinv * B := by
  have h := range_mulVecLin_eq_iff_mul_pinv_eq Aᴴ Bᴴ
  rwa [pinv_conjTranspose, pinv_conjTranspose, ← conjTranspose_mul, ← conjTranspose_mul,
    (isHermitian_pinv_mul A).eq, (isHermitian_pinv_mul B).eq] at h

end MoorePenroseProjections

/-! ### Section 3.2: Row/Column Cancellation and Equal-Rank Null Spaces (Lemmas 3.1–3.2) -/

section CancelAndEqualRank

variable {R m n k : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype n] [Fintype k]

/-- For any matrix `B : Matrix n k R`, $\mathcal{C}(BB^*) = \mathcal{C}(B)$ (`prelim.tex:26`). -/
theorem range_mulVecLin_mul_conjTranspose (B : Matrix n k R) :
    LinearMap.range (B * Bᴴ).mulVecLin = LinearMap.range B.mulVecLin := by
  refine le_antisymm ?_ ?_
  · rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range Bᴴ.mulVecLin B.mulVecLin
  · rintro _ ⟨x, rfl⟩
    refine ⟨B.pinvᴴ *ᵥ x, ?_⟩
    simp only [mulVecLin_apply, mulVec_mulVec, mul_conjTranspose_mul_pinv_conjTranspose]

/-- **Lemma 3.1, part 1 (`\label{lem:cancel_in_rowsp_and_colsp}`, `prelim.tex:20-27`).**
For any matrices `A : Matrix m n R` and `B : Matrix n k R`,
$\mathcal{C}(AB) = \mathcal{C}(ABB^*)$. -/
theorem range_mulVecLin_mul_mul_conjTranspose (A : Matrix m n R) (B : Matrix n k R) :
    LinearMap.range (A * B * Bᴴ).mulVecLin = LinearMap.range (A * B).mulVecLin := by
  rw [Matrix.mul_assoc, mulVecLin_mul A (B * Bᴴ), mulVecLin_mul A B, LinearMap.range_comp,
    LinearMap.range_comp, range_mulVecLin_mul_conjTranspose]

/-- **Lemma 3.1, part 2 (`\label{lem:cancel_in_rowsp_and_colsp}`, `prelim.tex:20-27`).**
For any matrices `A : Matrix m n R` and `B : Matrix n k R`,
$\mathcal{N}(AB) = \mathcal{N}(A^*AB)$. -/
theorem ker_mulVecLin_conjTranspose_mul_mul [Fintype m] (A : Matrix m n R) (B : Matrix n k R) :
    LinearMap.ker (Aᴴ * A * B).mulVecLin = LinearMap.ker (A * B).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker, mulVecLin_apply]
  have h : (Aᴴ * A * B) *ᵥ x = (Aᴴ * A) *ᵥ (B *ᵥ x) := by
    rw [mulVec_mulVec]
  rw [h, ← mulVecLin_apply (Aᴴ * A), ← LinearMap.mem_ker,
    ker_mulVecLin_conjTranspose_mul_self, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec]

/-- Combined statement of **Lemma 3.1 (`\label{lem:cancel_in_rowsp_and_colsp}`,
`prelim.tex:20-27`)**:
$\mathcal{C}(AB) = \mathcal{C}(ABB^*)$ and $\mathcal{N}(AB) = \mathcal{N}(A^*AB)$. -/
theorem cancel_in_rowsp_and_colsp [Fintype m] (A : Matrix m n R) (B : Matrix n k R) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range (A * B * Bᴴ).mulVecLin ∧
      LinearMap.ker (A * B).mulVecLin = LinearMap.ker (Aᴴ * A * B).mulVecLin :=
  ⟨(range_mulVecLin_mul_mul_conjTranspose A B).symm,
    (ker_mulVecLin_conjTranspose_mul_mul A B).symm⟩

omit [PartialOrder R] [StarRing R] [StarOrderedRing R] in
/-- **Equal-rank null-space lemma (general form of Lemma 3.2, `prelim.tex:31-39`).**
If $\mathrm{rank}(AB) = \mathrm{rank}(B)$, then $\mathcal{N}(AB) = \mathcal{N}(B)$. -/
theorem ker_mulVecLin_mul_eq_of_rank_eq {A : Matrix m n R} {B : Matrix n k R}
    (hrank : (A * B).rank = B.rank) :
    LinearMap.ker (A * B).mulVecLin = LinearMap.ker B.mulVecLin := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
    rw [← mulVec_mulVec, hx, mulVec_zero]
  · have h1 := (A * B).mulVecLin.finrank_range_add_finrank_ker
    have h2 := B.mulVecLin.finrank_range_add_finrank_ker
    change (A * B).rank + Module.finrank R (LinearMap.ker (A * B).mulVecLin) =
      Module.finrank R (k → R) at h1
    change B.rank + Module.finrank R (LinearMap.ker B.mulVecLin) =
      Module.finrank R (k → R) at h2
    omega

omit [PartialOrder R] [StarRing R] [StarOrderedRing R] in
/-- **Lemma 3.2 (`\label{lem:null_equal_ranks}`, `prelim.tex:31-39`).**
If $\mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(AB)$, then
$\mathcal{N}(AB) = \mathcal{N}(B)$. -/
theorem ker_mulVecLin_mul_eq_of_rank_eq_of_rank_eq {A : Matrix m n R} {B : Matrix n k R}
    (_hAB : A.rank = B.rank) (hB : B.rank = (A * B).rank) :
    LinearMap.ker (A * B).mulVecLin = LinearMap.ker B.mulVecLin :=
  ker_mulVecLin_mul_eq_of_rank_eq hB.symm

omit [PartialOrder R] [StarRing R] [StarOrderedRing R] in
/-- Dual equal-rank column-space lemma: if $\mathrm{rank}(AB) = \mathrm{rank}(A)$, then
$\mathcal{C}(AB) = \mathcal{C}(A)$. -/
theorem range_mulVecLin_mul_eq_of_rank_eq {A : Matrix m n R} {B : Matrix n k R}
    (hrank : (A * B).rank = A.rank) :
    LinearMap.range (A * B).mulVecLin = LinearMap.range A.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ hrank
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range B.mulVecLin A.mulVecLin

end CancelAndEqualRank

/-! ### Section 3.3: Greville's Condition and Corollary 3.3 (`prelim.tex:16-18, 40-47`) -/

section Greville

variable {R m n k : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype k]

private lemma commute_of_isOrthProjection_mul_isIdempotentElem
    {P Q : Matrix n n R} (hP : IsOrthProjection P) (hQ : IsOrthProjection Q)
    (hPQ : IsIdempotentElem (P * Q)) :
    P * Q = Q * P := by
  let D : Matrix n n R := P * Q - Q * P * Q
  have hP2 : P * P = P := hP.1
  have hQ2 : Q * Q = Q := hQ.1
  have hPH : Pᴴ = P := hP.2
  have hQH : Qᴴ = Q := hQ.2
  have hPQ2 : (P * Q) * (P * Q) = P * Q := hPQ
  have hDH : Dᴴ = Q * P - Q * P * Q := by
    dsimp [D]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      hPH, hQH, Matrix.mul_assoc]
  have hDD : Dᴴ * D = 0 := by
    rw [hDH]
    dsimp [D]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have hTerm1 : (Q * P) * (P * Q) = Q * P * Q := by
      calc (Q * P) * (P * Q) = Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hP2]
    have hTerm2 : (Q * P) * (Q * P * Q) = Q * P * Q := by
      calc (Q * P) * (Q * P * Q) = Q * ((P * Q) * (P * Q)) := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hPQ2, Matrix.mul_assoc]
    have hTerm3 : (Q * P * Q) * (P * Q) = Q * P * Q := by
      calc (Q * P * Q) * (P * Q) = Q * ((P * Q) * (P * Q)) := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hPQ2, Matrix.mul_assoc]
    have hTerm4 : (Q * P * Q) * (Q * P * Q) = Q * P * Q := by
      calc (Q * P * Q) * (Q * P * Q) = Q * P * (Q * Q) * P * Q := by
            simp only [Matrix.mul_assoc]
        _ = (Q * P) * (Q * P * Q) := by rw [hQ2]; simp only [Matrix.mul_assoc]
        _ = Q * P * Q := hTerm2
    rw [hTerm1, hTerm2, hTerm3, hTerm4, sub_self]
  have hD0 : P * Q = Q * P * Q := sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hDD)
  calc P * Q = Q * P * Q := hD0
    _ = (Q * P * Q)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, hPH, hQH, Matrix.mul_assoc]
    _ = (P * Q)ᴴ := by rw [← hD0]
    _ = Q * P := by rw [conjTranspose_mul, hPH, hQH]

omit [PartialOrder R] [StarOrderedRing R] in
private lemma commute_of_isHermitian_sandwich {P K : Matrix n n R}
    (hP : P.IsHermitian) (hK : K.IsHermitian) (h : P * K * P = K * P) :
    P * K = K * P := by
  calc P * K = (K * P)ᴴ := by rw [conjTranspose_mul, hP.eq, hK.eq]
    _ = (P * K * P)ᴴ := by rw [h]
    _ = P * K * P := by rw [conjTranspose_mul, conjTranspose_mul, hP.eq, hK.eq, Matrix.mul_assoc]
    _ = K * P := h

omit [PartialOrder R] [StarOrderedRing R] in
private lemma commute_of_isHermitian_sandwich_right {P K : Matrix n n R}
    (hP : P.IsHermitian) (hK : K.IsHermitian) (h : P * K * P = P * K) :
    P * K = K * P := by
  calc P * K = P * K * P := h.symm
    _ = (P * K * P)ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, hP.eq, hK.eq, Matrix.mul_assoc]
    _ = (P * K)ᴴ := by rw [h]
    _ = K * P := by rw [conjTranspose_mul, hP.eq, hK.eq]

/-- **Greville's reverse-order law condition (`\label{eq:Grevilles_cond}`, `prelim.tex:16-18`).**
For composable matrices `A : Matrix m n R` and `B : Matrix n k R` over a star-ordered field `R`,
$$(AB)^+ = B^+ A^+ \iff
  \mathcal{C}(BB^*A^*) \subseteq \mathcal{C}(A^*) \land
  \mathcal{C}(A^*AB) \subseteq \mathcal{C}(B).$$ -/
theorem pinv_mul_eq_iff_greville (A : Matrix m n R) (B : Matrix n k R) :
    (A * B).pinv = B.pinv * A.pinv ↔
      LinearMap.range (B * Bᴴ * Aᴴ).mulVecLin ≤ LinearMap.range Aᴴ.mulVecLin ∧
        LinearMap.range (Aᴴ * A * B).mulVecLin ≤ LinearMap.range B.mulVecLin := by
  rw [range_mulVecLin_le_conjTranspose_iff_pinv_mul_mul_eq A (B * Bᴴ * Aᴴ),
    range_mulVecLin_le_iff_mul_pinv_mul_eq B (Aᴴ * A * B)]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hIdemp : IsIdempotentElem ((B * B.pinv) * (A.pinv * A)) := by
      rw [IsIdempotentElem]
      calc ((B * B.pinv) * (A.pinv * A)) * ((B * B.pinv) * (A.pinv * A))
          = B * ((B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv)) * A := by
            simp only [Matrix.mul_assoc]
        _ = B * ((A * B).pinv * (A * B) * (A * B).pinv) * A := by rw [← h]
        _ = B * (A * B).pinv * A := by rw [pinv_mul_self_mul_pinv]
        _ = (B * B.pinv) * (A.pinv * A) := by
            rw [h]
            simp only [Matrix.mul_assoc]
    have hComm : (B * B.pinv) * (A.pinv * A) = (A.pinv * A) * (B * B.pinv) :=
      commute_of_isOrthProjection_mul_isIdempotentElem
        (isOrthProjection_mul_pinv B) (isOrthProjection_pinv_mul A) hIdemp
    have hHerm1 : (A * B * (B.pinv * A.pinv)).IsHermitian := by
      rw [← h]
      exact isHermitian_mul_pinv (A * B)
    have hHerm2 : ((B.pinv * A.pinv) * (A * B)).IsHermitian := by
      rw [← h]
      exact isHermitian_pinv_mul (A * B)
    have hPen1 : (A * B) * (B.pinv * A.pinv) * (A * B) = A * B := by
      rw [← h, mul_pinv_mul_self]
    refine ⟨?_, ?_⟩
    · calc (A.pinv * A) * (B * Bᴴ * Aᴴ)
          = (A.pinv * A) * ((B * B.pinv * B) * Bᴴ * Aᴴ) := by rw [mul_pinv_mul_self]
        _ = ((A.pinv * A) * (B * B.pinv)) * (B * Bᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = ((B * B.pinv) * (A.pinv * A)) * (B * Bᴴ * Aᴴ) := by rw [hComm]
        _ = B * ((B.pinv * A.pinv) * (A * B)) * (Bᴴ * Aᴴ) := by simp only [Matrix.mul_assoc]
        _ = B * ((B.pinv * A.pinv) * (A * B))ᴴ * (A * B)ᴴ := by
            rw [hHerm2.eq, conjTranspose_mul]
        _ = B * ((A * B) * (B.pinv * A.pinv) * (A * B))ᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = B * (A * B)ᴴ := by rw [hPen1]
        _ = B * Bᴴ * Aᴴ := by rw [conjTranspose_mul, Matrix.mul_assoc]
    · calc (B * B.pinv) * (Aᴴ * A * B)
          = (B * B.pinv) * ((A.pinv * A * Aᴴ) * A * B) := by
            rw [pinv_mul_self_mul_conjTranspose]
        _ = ((B * B.pinv) * (A.pinv * A)) * (Aᴴ * A * B) := by simp only [Matrix.mul_assoc]
        _ = ((A.pinv * A) * (B * B.pinv)) * (Aᴴ * A * B) := by rw [hComm]
        _ = (A.pinv * A)ᴴ * (B * B.pinv)ᴴ * Aᴴ * (A * B) := by
            rw [(isHermitian_pinv_mul A).eq, (isHermitian_mul_pinv B).eq]
            simp only [Matrix.mul_assoc]
        _ = Aᴴ * (A * B * (B.pinv * A.pinv))ᴴ * (A * B) := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = Aᴴ * ((A * B) * (B.pinv * A.pinv) * (A * B)) := by
            rw [hHerm1.eq]
            simp only [Matrix.mul_assoc]
        _ = Aᴴ * A * B := by rw [hPen1, Matrix.mul_assoc]
  · have h1' : (A.pinv * A) * (B * Bᴴ) * (A.pinv * A) = (B * Bᴴ) * (A.pinv * A) := by
      calc (A.pinv * A) * (B * Bᴴ) * (A.pinv * A)
          = (A.pinv * A) * (B * Bᴴ) * (A.pinv * A)ᴴ := by rw [(isHermitian_pinv_mul A).eq]
        _ = ((A.pinv * A) * (B * Bᴴ * Aᴴ)) * A.pinvᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (B * Bᴴ * Aᴴ) * A.pinvᴴ := by rw [h1]
        _ = (B * Bᴴ) * (A.pinv * A)ᴴ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (B * Bᴴ) * (A.pinv * A) := by rw [(isHermitian_pinv_mul A).eq]
    have hComm1 : (A.pinv * A) * (B * Bᴴ) = (B * Bᴴ) * (A.pinv * A) :=
      commute_of_isHermitian_sandwich (isHermitian_pinv_mul A)
        (isHermitian_mul_conjTranspose_self B) h1'
    have h2' : (B * B.pinv) * (Aᴴ * A) * (B * B.pinv) = (Aᴴ * A) * (B * B.pinv) := by
      calc (B * B.pinv) * (Aᴴ * A) * (B * B.pinv)
          = ((B * B.pinv) * (Aᴴ * A * B)) * B.pinv := by simp only [Matrix.mul_assoc]
        _ = (Aᴴ * A * B) * B.pinv := by rw [h2]
        _ = (Aᴴ * A) * (B * B.pinv) := by simp only [Matrix.mul_assoc]
    have hComm2 : (B * B.pinv) * (Aᴴ * A) = (Aᴴ * A) * (B * B.pinv) :=
      commute_of_isHermitian_sandwich (isHermitian_mul_pinv B)
        (isHermitian_conjTranspose_mul_self A) h2'
    have hStep1 : (A.pinv * A) * (B * B.pinv) =
        A.pinv * A.pinvᴴ * (B * B.pinv) * (Aᴴ * A) := by
      calc (A.pinv * A) * (B * B.pinv)
          = (A.pinv * A.pinvᴴ * Aᴴ * A) * (B * B.pinv) := by
            rw [pinv_mul_pinv_conjTranspose_mul_conjTranspose_mul_self]
        _ = A.pinv * A.pinvᴴ * ((Aᴴ * A) * (B * B.pinv)) := by simp only [Matrix.mul_assoc]
        _ = A.pinv * A.pinvᴴ * (B * B.pinv) * (Aᴴ * A) := by
            rw [← hComm2]
            simp only [Matrix.mul_assoc]
    have hStep2 : (A.pinv * A) * (B * B.pinv) * (A.pinv * A) =
        (A.pinv * A) * (B * B.pinv) := by
      calc (A.pinv * A) * (B * B.pinv) * (A.pinv * A)
          = A.pinv * A.pinvᴴ * (B * B.pinv) * (Aᴴ * (A * A.pinv * A)) := by
            rw [hStep1]
            simp only [Matrix.mul_assoc]
        _ = A.pinv * A.pinvᴴ * (B * B.pinv) * (Aᴴ * A) := by rw [mul_pinv_mul_self]
        _ = (A.pinv * A) * (B * B.pinv) := hStep1.symm
    have hCommProj : (A.pinv * A) * (B * B.pinv) = (B * B.pinv) * (A.pinv * A) :=
      commute_of_isHermitian_sandwich_right (isHermitian_pinv_mul A)
        (isHermitian_mul_pinv B) hStep2
    have hHermLeft : (A * B * (B.pinv * A.pinv)).IsHermitian := by
      rw [IsHermitian]
      calc (A * B * (B.pinv * A.pinv))ᴴ
          = A.pinvᴴ * (B * B.pinv)ᴴ * Aᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = A.pinvᴴ * (B * B.pinv) * (Aᴴ * A * A.pinv) := by
            rw [(isHermitian_mul_pinv B).eq, conjTranspose_mul_self_mul_pinv]
        _ = A.pinvᴴ * ((B * B.pinv) * (Aᴴ * A)) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = (A.pinvᴴ * Aᴴ * A) * (B * B.pinv) * A.pinv := by
            rw [hComm2]
            simp only [Matrix.mul_assoc]
        _ = A * B * (B.pinv * A.pinv) := by
            rw [pinv_conjTranspose_mul_conjTranspose_mul_self]
            simp only [Matrix.mul_assoc]
    have hHermRight : ((B.pinv * A.pinv) * (A * B)).IsHermitian := by
      rw [IsHermitian]
      calc ((B.pinv * A.pinv) * (A * B))ᴴ
          = Bᴴ * (A.pinv * A)ᴴ * B.pinvᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
        _ = (B.pinv * B * Bᴴ) * (A.pinv * A) * B.pinvᴴ := by
            rw [(isHermitian_pinv_mul A).eq, pinv_mul_self_mul_conjTranspose]
        _ = B.pinv * ((B * Bᴴ) * (A.pinv * A)) * B.pinvᴴ := by simp only [Matrix.mul_assoc]
        _ = B.pinv * (A.pinv * A) * (B * Bᴴ * B.pinvᴴ) := by
            rw [← hComm1]
            simp only [Matrix.mul_assoc]
        _ = (B.pinv * A.pinv) * (A * B) := by
            rw [mul_conjTranspose_mul_pinv_conjTranspose]
            simp only [Matrix.mul_assoc]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, hHermLeft, hHermRight⟩
    · calc (A * B) * (B.pinv * A.pinv) * (A * B)
          = A * ((B * B.pinv) * (A.pinv * A)) * B := by simp only [Matrix.mul_assoc]
        _ = (A * A.pinv * A) * (B * B.pinv * B) := by
            rw [← hCommProj]
            simp only [Matrix.mul_assoc]
        _ = A * B := by rw [mul_pinv_mul_self, mul_pinv_mul_self]
    · calc (B.pinv * A.pinv) * (A * B) * (B.pinv * A.pinv)
          = B.pinv * ((A.pinv * A) * (B * B.pinv)) * A.pinv := by simp only [Matrix.mul_assoc]
        _ = (B.pinv * B * B.pinv) * (A.pinv * A * A.pinv) := by
            rw [hCommProj]
            simp only [Matrix.mul_assoc]
        _ = B.pinv * A.pinv := by rw [pinv_mul_self_mul_pinv, pinv_mul_self_mul_pinv]

/-- **Dual null-space formulation of Greville's condition (`prelim.tex:45-47`).**
$$(AB)^+ = B^+ A^+ \iff
  \mathcal{N}(A) \subseteq \mathcal{N}(ABB^*) \land
  \mathcal{N}(B^*) \subseteq \mathcal{N}(B^*A^*A).$$ -/
theorem pinv_mul_eq_iff_ker_greville (A : Matrix m n R) (B : Matrix n k R) :
    (A * B).pinv = B.pinv * A.pinv ↔
      LinearMap.ker A.mulVecLin ≤ LinearMap.ker (A * B * Bᴴ).mulVecLin ∧
        LinearMap.ker Bᴴ.mulVecLin ≤ LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin := by
  rw [pinv_mul_eq_iff_greville, range_mulVecLin_le_iff_ker_conjTranspose_le,
    range_mulVecLin_le_iff_ker_conjTranspose_le]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- **Corollary 3.3 (`\label{cor:Greville_cond}`, `prelim.tex:40-47`).**
If $\mathrm{rank}(A) = \mathrm{rank}(B) = \mathrm{rank}(AB)$, then
$$(AB)^+ = B^+ A^+ \iff \mathcal{N}(B^*) = \mathcal{N}(A).$$ -/
theorem pinv_mul_eq_iff_ker_eq_of_rank_eq {A : Matrix m n R} {B : Matrix n k R}
    (hAB : A.rank = B.rank) (hB : B.rank = (A * B).rank) :
    (A * B).pinv = B.pinv * A.pinv ↔
      LinearMap.ker Bᴴ.mulVecLin = LinearMap.ker A.mulVecLin := by
  rw [pinv_mul_eq_iff_ker_greville]
  have hker1 : LinearMap.ker (A * B * Bᴴ).mulVecLin = LinearMap.ker Bᴴ.mulVecLin := by
    refine ker_mulVecLin_mul_eq_of_rank_eq ?_
    have hrange := range_mulVecLin_mul_mul_conjTranspose A B
    have hr : (A * B * Bᴴ).rank = (A * B).rank := by
      change Module.finrank R (LinearMap.range (A * B * Bᴴ).mulVecLin) =
        Module.finrank R (LinearMap.range (A * B).mulVecLin)
      rw [hrange]
    rw [hr, rank_conjTranspose_of_field, hB]
  have hker2 : LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin = LinearMap.ker A.mulVecLin := by
    have hkerA : LinearMap.ker (Bᴴ * Aᴴ * A).mulVecLin =
        LinearMap.ker ((Bᴴ * Aᴴ) * A).mulVecLin := rfl
    rw [hkerA]
    refine ker_mulVecLin_mul_eq_of_rank_eq ?_
    have hadj : (Bᴴ * Aᴴ) * A = (Aᴴ * A * B)ᴴ := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have hr : ((Bᴴ * Aᴴ) * A).rank = (A * B).rank := by
      rw [hadj, rank_conjTranspose_of_field]
      change Module.finrank R (LinearMap.range (Aᴴ * A * B).mulVecLin) =
        Module.finrank R (LinearMap.range (A * B).mulVecLin)
      have hkerEq := ker_mulVecLin_conjTranspose_mul_mul A B
      have h1 := (Aᴴ * A * B).mulVecLin.finrank_range_add_finrank_ker
      have h2 := (A * B).mulVecLin.finrank_range_add_finrank_ker
      rw [hkerEq] at h1
      omega
    rw [hr, ← hB, ← hAB]
  rw [hker1, hker2, le_antisymm_iff, and_comm]

end Greville

/-! ### Section 1: Classical Wedderburn Rank Reduction (Lemma 1.1, `introduction.tex:2-41`) -/

section ClassicalWedderburn

variable {R m n k : Type*} [Field R] [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]

/-- The **classical block Wedderburn rank reduction** $A - AX(Y^*AX)^{-1}Y^*A$
(`introduction.tex:8-11`), defined over any field with a star involution. -/
@[expose] def classicWedderburnBlock [StarRing R] (A : Matrix m n R) (X : Matrix n k R)
    (Y : Matrix m k R) : Matrix m n R :=
  A - (A * X) * (Yᴴ * A * X)⁻¹ * (Yᴴ * A)

/-- Definitional expansion of `classicWedderburnBlock`. -/
theorem classicWedderburnBlock_def [StarRing R] (A : Matrix m n R) (X : Matrix n k R)
    (Y : Matrix m k R) :
    classicWedderburnBlock A X Y = A - (A * X) * (Yᴴ * A * X)⁻¹ * (Yᴴ * A) := rfl

/-- Right-multiplying `classicWedderburnBlock A X Y` by `X` gives `0` when $M = Y^*AX$ is
invertible (`introduction.tex:27`). -/
theorem classicWedderburnBlock_mul_self [StarRing R] {A : Matrix m n R} {X : Matrix n k R}
    {Y : Matrix m k R} (hM : IsUnit (Yᴴ * A * X)) :
    classicWedderburnBlock A X Y * X = 0 := by
  have hdet : IsUnit (Yᴴ * A * X).det := (isUnit_iff_isUnit_det _).mp hM
  rw [classicWedderburnBlock_def, Matrix.sub_mul]
  calc A * X - A * X * (Yᴴ * A * X)⁻¹ * (Yᴴ * A) * X
      = A * X - A * X * ((Yᴴ * A * X)⁻¹ * (Yᴴ * A * X)) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [(Yᴴ * A * X).nonsing_inv_mul hdet, Matrix.mul_one, sub_self]

/-- If $M = Y^*AX$ is invertible, then $X$ has full column rank $\mathrm{rank}(X) = k$ and
$\mathrm{rank}(AX) = k$ (`introduction.tex:25, 28`). -/
theorem rank_eq_card_of_isUnit_conjTranspose_mul_mul [StarRing R] {A : Matrix m n R}
    {X : Matrix n k R} {Y : Matrix m k R} (hM : IsUnit (Yᴴ * A * X)) :
    X.rank = Fintype.card k ∧ (A * X).rank = Fintype.card k := by
  have hMrank : (Yᴴ * A * X).rank = Fintype.card k := by
    rw [rank_eq_card_iff_mulVec_injective, mulVec_injective_iff_isUnit]
    exact hM
  have hAX : (A * X).rank = Fintype.card k := by
    refine le_antisymm (rank_le_card_width (A * X)) ?_
    calc Fintype.card k = (Yᴴ * (A * X)).rank := by rw [← Matrix.mul_assoc, hMrank]
      _ ≤ (A * X).rank := rank_mul_le_right Yᴴ (A * X)
  have hX : X.rank = Fintype.card k := by
    refine le_antisymm (rank_le_card_width X) ?_
    calc Fintype.card k = (A * X).rank := hAX.symm
      _ ≤ X.rank := rank_mul_le_right A X
  exact ⟨hX, hAX⟩

/-- If $M = Y^*AX$ is invertible, then $\mathcal{N}(A) \cap \mathcal{C}(X) = \{0\}$
(`introduction.tex:28, 38`). -/
theorem disjoint_ker_range_of_isUnit_conjTranspose_mul_mul [StarRing R] {A : Matrix m n R}
    {X : Matrix n k R} {Y : Matrix m k R} (hM : IsUnit (Yᴴ * A * X)) :
    Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.range X.mulVecLin) := by
  have hdet : IsUnit (Yᴴ * A * X).det := (isUnit_iff_isUnit_det _).mp hM
  rw [Submodule.disjoint_def]
  rintro v hv ⟨u, rfl⟩
  rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply] at hv
  rw [mulVecLin_apply]
  have hMu : (Yᴴ * A * X) *ᵥ u = 0 := by
    calc (Yᴴ * A * X) *ᵥ u = Yᴴ *ᵥ (A *ᵥ (X *ᵥ u)) := by
          simp only [Matrix.mul_assoc, mulVec_mulVec]
      _ = 0 := by rw [hv, mulVec_zero]
  have hu : u = 0 := by
    calc u = ((Yᴴ * A * X)⁻¹ * (Yᴴ * A * X)) *ᵥ u := by
          rw [(Yᴴ * A * X).nonsing_inv_mul hdet, one_mulVec]
      _ = (Yᴴ * A * X)⁻¹ *ᵥ ((Yᴴ * A * X) *ᵥ u) := by rw [mulVec_mulVec]
      _ = 0 := by rw [hMu, mulVec_zero]
  rw [hu, mulVec_zero]

/-- **Null-space direct-sum decomposition for the classical Wedderburn reduction
(`introduction.tex:38`).** If $M = Y^*AX$ is invertible, then
$\mathcal{N}(A - AXM^{-1}Y^*A) = \mathcal{N}(A) \oplus \mathcal{C}(X)$. -/
theorem ker_classicWedderburnBlock_eq_sup [StarRing R] {A : Matrix m n R}
    {X : Matrix n k R} {Y : Matrix m k R} (hM : IsUnit (Yᴴ * A * X)) :
    LinearMap.ker (classicWedderburnBlock A X Y).mulVecLin =
      LinearMap.ker A.mulVecLin ⊔ LinearMap.range X.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro u hu
    rw [LinearMap.mem_ker, mulVecLin_apply, classicWedderburnBlock_def, sub_mulVec,
      sub_eq_zero] at hu
    let lam : k → R := ((Yᴴ * A * X)⁻¹ * (Yᴴ * A)) *ᵥ u
    have hAlam : A *ᵥ (u - X *ᵥ lam) = 0 := by
      rw [mulVec_sub]
      have hXlam : A *ᵥ (X *ᵥ lam) = (A * X * (Yᴴ * A * X)⁻¹ * (Yᴴ * A)) *ᵥ u := by
        dsimp [lam]
        simp only [Matrix.mul_assoc, mulVec_mulVec]
      rw [hXlam, ← hu, sub_self]
    have h1 : u - X *ᵥ lam ∈ LinearMap.ker A.mulVecLin := hAlam
    have h2 : X *ᵥ lam ∈ LinearMap.range X.mulVecLin := ⟨lam, rfl⟩
    simpa only [sub_add_cancel] using Submodule.add_mem_sup h1 h2
  · intro u hu
    rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    rw [classicWedderburnBlock_def, sub_mulVec, hu]
    have h0 : (A * X * (Yᴴ * A * X)⁻¹ * (Yᴴ * A)) *ᵥ u =
        (A * X * (Yᴴ * A * X)⁻¹ * Yᴴ) *ᵥ (A *ᵥ u) := by
      simp only [Matrix.mul_assoc, mulVec_mulVec]
    rw [h0, hu, mulVec_zero, sub_self]
  · rintro _ ⟨u, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
      classicWedderburnBlock_mul_self hM, zero_mulVec]

/-- **Lemma 1.1, block form (`\label{lem:classic_wedd}`, `introduction.tex:8-11, 40`).**
If $X \in \mathbb{K}^{n \times k}, Y \in \mathbb{K}^{m \times k}$ and $M = Y^*AX \in
\mathbb{K}^{k \times k}$ is invertible, then $\mathrm{Fintype.card}\ k \le \mathrm{rank}(A)$ and
$$\mathrm{rank}(A - AXM^{-1}Y^*A) = \mathrm{rank}(A) - k.$$ -/
theorem rank_classicWedderburnBlock [StarRing R] {A : Matrix m n R}
    {X : Matrix n k R} {Y : Matrix m k R} (hM : IsUnit (Yᴴ * A * X)) :
    Fintype.card k ≤ A.rank ∧
      (classicWedderburnBlock A X Y).rank = A.rank - Fintype.card k := by
  obtain ⟨hXrank, hAXrank⟩ := rank_eq_card_of_isUnit_conjTranspose_mul_mul hM
  have hle : Fintype.card k ≤ A.rank := by
    rw [← hAXrank]
    exact rank_mul_le_left A X
  have hdisj := disjoint_ker_range_of_isUnit_conjTranspose_mul_mul hM
  have hker := ker_classicWedderburnBlock_eq_sup hM
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker A.mulVecLin) (LinearMap.range X.mulVecLin)
  rw [hdisj.eq_bot, finrank_bot, add_zero, ← hker] at hsup
  have h1 := (classicWedderburnBlock A X Y).mulVecLin.finrank_range_add_finrank_ker
  have h2 := A.mulVecLin.finrank_range_add_finrank_ker
  change (classicWedderburnBlock A X Y).rank +
    Module.finrank R (LinearMap.ker (classicWedderburnBlock A X Y).mulVecLin) =
    Module.finrank R (n → R) at h1
  change A.rank + Module.finrank R (LinearMap.ker A.mulVecLin) =
    Module.finrank R (n → R) at h2
  change Module.finrank R (LinearMap.range X.mulVecLin) = Fintype.card k at hXrank
  exact ⟨hle, by omega⟩

/-- The **classical rank-1 Wedderburn rank reduction** $A - \omega^{-1} A x y^* A$
(`introduction.tex:3-7`), where $\omega = y^* A x$. -/
@[expose] def classicWedderburnVec [StarRing R] (A : Matrix m n R) (x : n → R) (y : m → R) :
    Matrix m n R :=
  A - (star y ⬝ᵥ (A *ᵥ x))⁻¹ • (A * vecMulVec x (star y) * A)

/-- Definitional expansion of `classicWedderburnVec`. -/
theorem classicWedderburnVec_def [StarRing R] (A : Matrix m n R) (x : n → R) (y : m → R) :
    classicWedderburnVec A x y =
      A - (star y ⬝ᵥ (A *ᵥ x))⁻¹ • (A * vecMulVec x (star y) * A) := rfl

private lemma fin_one_conjTranspose_mul_mul_apply [StarRing R]
    (A : Matrix m n R) (x : n → R) (y : m → R) (a b : Fin 1) :
    ((Matrix.of fun i (_ : Fin 1) ↦ y i)ᴴ * A *
      (Matrix.of fun i (_ : Fin 1) ↦ x i)) a b = star y ⬝ᵥ (A *ᵥ x) := by
  change (star y ᵥ* A) ⬝ᵥ x = star y ⬝ᵥ (A *ᵥ x)
  exact (dotProduct_mulVec (star y) A x).symm

/-- `classicWedderburnVec A x y` coincides with `classicWedderburnBlock` on single-column
matrices `col (Fin 1) x` and `col (Fin 1) y`. -/
theorem classicWedderburnVec_eq_classicWedderburnBlock [StarRing R]
    (A : Matrix m n R) (x : n → R) (y : m → R) :
    classicWedderburnVec A x y =
      classicWedderburnBlock A (Matrix.of fun i (_ : Fin 1) ↦ x i)
        (Matrix.of fun i (_ : Fin 1) ↦ y i) := by
  let X : Matrix n (Fin 1) R := Matrix.of fun i _ ↦ x i
  let Y : Matrix m (Fin 1) R := Matrix.of fun i _ ↦ y i
  have hM : Yᴴ * A * X = Matrix.of fun (_ _ : Fin 1) ↦ star y ⬝ᵥ (A *ᵥ x) := by
    ext a b
    exact fin_one_conjTranspose_mul_mul_apply A x y a b
  have hMinv : (Yᴴ * A * X)⁻¹ = Matrix.of fun (_ _ : Fin 1) ↦ (star y ⬝ᵥ (A *ᵥ x))⁻¹ := by
    rw [hM]
    ext a b
    fin_cases a
    fin_cases b
    by_cases hω : star y ⬝ᵥ (A *ᵥ x) = 0
    · have h0 : (Matrix.of fun (_ _ : Fin 1) ↦ star y ⬝ᵥ (A *ᵥ x)) = 0 := by
        ext; simp [hω]
      rw [h0, Matrix.inv_zero]
      simp [hω]
    · have hdet : (Matrix.of fun (_ _ : Fin 1) ↦ star y ⬝ᵥ (A *ᵥ x)).det =
          star y ⬝ᵥ (A *ᵥ x) := by
        simp
      rw [inv_def, hdet, Ring.inverse_eq_inv', adjugate_fin_one]
      simp
  rw [classicWedderburnVec_def, classicWedderburnBlock_def, hMinv]
  congr 1
  ext i j
  have hLHS : ((star y ⬝ᵥ (A *ᵥ x))⁻¹ • (A * vecMulVec x (star y) * A)) i j =
      (star y ⬝ᵥ (A *ᵥ x))⁻¹ * ((∑ a : n, A i a * x a) * (∑ b : m, star (y b) * A b j)) := by
    simp only [Matrix.smul_apply, smul_eq_mul]
    congr 1
    calc (A * vecMulVec x (star y) * A) i j
        = ∑ b : m, ∑ a : n, A i a * (x a * star (y b)) * A b j := by
          simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
      _ = ∑ a : n, ∑ b : m, (A i a * x a) * (star (y b) * A b j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
      _ = (∑ a : n, A i a * x a) * (∑ b : m, star (y b) * A b j) := by
          rw [Finset.sum_mul_sum]
  have hRHS : (A * X * (Matrix.of fun (_ _ : Fin 1) ↦ (star y ⬝ᵥ (A *ᵥ x))⁻¹) * (Yᴴ * A)) i j =
      (star y ⬝ᵥ (A *ᵥ x))⁻¹ * ((∑ a : n, A i a * x a) * (∑ b : m, star (y b) * A b j)) := by
    simp only [X, Y, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, conjTranspose_apply, of_apply]
    ring
  rw [hLHS, hRHS]

/-- **Lemma 1.1, rank-1 form (`\label{lem:classic_wedd}`, `introduction.tex:2-7`).**
Let $A \in \mathbb{K}^{m \times n}$, $x \in \mathbb{K}^n$, and $y \in \mathbb{K}^m$. If
$\omega = y^* A x \neq 0$, then $1 \le \mathrm{rank}(A)$ and
$$\mathrm{rank}(A - \omega^{-1} A x y^* A) = \mathrm{rank}(A) - 1.$$ -/
theorem rank_classicWedderburnVec [StarRing R] {A : Matrix m n R} {x : n → R} {y : m → R}
    (hω : star y ⬝ᵥ (A *ᵥ x) ≠ 0) :
    1 ≤ A.rank ∧ (classicWedderburnVec A x y).rank = A.rank - 1 := by
  let X : Matrix n (Fin 1) R := Matrix.of fun i _ ↦ x i
  let Y : Matrix m (Fin 1) R := Matrix.of fun i _ ↦ y i
  have hM : IsUnit (Yᴴ * A * X) := by
    rw [isUnit_iff_isUnit_det]
    have hdet : (Yᴴ * A * X).det = star y ⬝ᵥ (A *ᵥ x) := by
      rw [det_fin_one]
      exact fin_one_conjTranspose_mul_mul_apply A x y 0 0
    rw [hdet]
    exact Ne.isUnit hω
  rw [classicWedderburnVec_eq_classicWedderburnBlock]
  simpa only [Fintype.card_fin] using rank_classicWedderburnBlock hM

end ClassicalWedderburn

end Papers.arxiv_2406_03992

