module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas El Hachimi, Khalide Jbilou, Ahmed
   Ratnani, "Non-negative Einstein tensor factorization for unmixing hyperspectral images",
   arXiv:2406.11471 (v1), https://arxiv.org/abs/2406.11471. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.11471/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Einstein Tensor Preliminaries

This module formalizes real `N`-order tensors, mode-split matricization, `n`-mode matrix and vector
products, the Einstein product, special Einstein tensors, trace, inner product, Frobenius norm, and
Einstein rank under standard Lean axioms for `arXiv:2406.11471v1`.

## Main declarations

- `Papers.«arxiv-2406.11471».MultiIdx`, `Papers.«arxiv-2406.11471».Tensor`,
  `Papers.«arxiv-2406.11471».splitIdxEquiv`, `Papers.«arxiv-2406.11471».joinIdx`,
  `Papers.«arxiv-2406.11471».singleIdxEquiv`, `Papers.«arxiv-2406.11471».lexIdxEquiv`: multi-indices
  and mode-split / lexicographical equivalences.
- `Papers.«arxiv-2406.11471».unfoldMat`, `Papers.«arxiv-2406.11471».matToTensor`,
  `Papers.«arxiv-2406.11471».rightSlice`, `Papers.«arxiv-2406.11471».leftSlice`: matricization,
  2-mode matrix embedding, and mode-group slices.
- `Papers.«arxiv-2406.11471».modeProd`, `Papers.«arxiv-2406.11471».modeVecProd`,
  `Papers.«arxiv-2406.11471».lastModeProd`, `Papers.«arxiv-2406.11471».firstModeProd`,
  `Papers.«arxiv-2406.11471».lastModeVecProd`, `Papers.«arxiv-2406.11471».firstModeVecProd`:
  general and boundary mode contractions.
- `Papers.«arxiv-2406.11471».einsteinProd`, `Papers.«arxiv-2406.11471».tensorOuterProd`,
  `Papers.«arxiv-2406.11471».einsteinTranspose`, `Papers.«arxiv-2406.11471».IsModeDiagonalTensor`,
  `Papers.«arxiv-2406.11471».IsPseudoDiagonalTensor`, `Papers.«arxiv-2406.11471».einsteinId`,
  `Papers.«arxiv-2406.11471».IsOrthonormalTensor`, `Papers.«arxiv-2406.11471».IsInvertibleTensor`,
  `Papers.«arxiv-2406.11471».einsteinInv`, `Papers.«arxiv-2406.11471».einsteinTrace`,
  `Papers.«arxiv-2406.11471».tensorInner`, `Papers.«arxiv-2406.11471».einsteinInner`,
  `Papers.«arxiv-2406.11471».frobNorm`, `Papers.«arxiv-2406.11471».einsteinRank`: Einstein algebra,
  special tensors, trace, inner product, Frobenius norm, and rank.

## Source correspondence

- Section 2, Definition 2.1 (lines 143–157): `modeProd`, `modeVecProd`, `lastModeProd`,
  `firstModeProd`, `lastModeVecProd`, `firstModeVecProd`, and boundary coordinatewise bridges.
- Section 2, Definition 2.2 and mode-product bridges (lines 160–175): `einsteinProd`,
  `tensorOuterProd`, `einsteinProd_eq_sum_tensorOuterProd`,
  `einsteinProd_matToTensor_eq_lastModeProd_transpose`, `matToTensor_einsteinProd_eq_firstModeProd`.
- Section 2, special tensors, trace, inner product, norm, rank (lines 178–207):
  `einsteinTranspose`, `IsModeDiagonalTensor`, `IsPseudoDiagonalTensor`, `einsteinId`,
  `IsOrthonormalTensor`, `IsInvertibleTensor`, `einsteinInv`, `einsteinTrace`, `tensorInner`,
  `einsteinInner`, `frobNorm`, `einsteinRank`.
- Section 2, Proposition 2.3 (lines 209–214): `einsteinTranspose_einsteinProd`.
- Section 2, Proposition 2.4 (lines 216–221): `frobNorm_einsteinProd_of_isOrthonormalTensor` and
  `frobNorm_einsteinProd_of_isOrthonormalTensor_left`.
-/

@[expose] public section
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2406_11471

/-! ### 1. Multi-Indices, Real Tensors, and Mode-Split Matricization -/

/-- Multi-index over finite mode dimensions `I : Fin N → ℕ`. -/
abbrev MultiIdx {N : ℕ} (I : Fin N → ℕ) : Type := (k : Fin N) → Fin (I k)

/-- Real `N`-order tensor with mode dimensions `I : Fin N → ℕ`. -/
abbrev Tensor {N : ℕ} (I : Fin N → ℕ) : Type := MultiIdx I → ℝ

theorem card_multiIdx {N : ℕ} (I : Fin N → ℕ) :
    Fintype.card (MultiIdx I) = ∏ k : Fin N, I k := by simp [MultiIdx]
theorem tensor_nonneg_iff {N : ℕ} {I : Fin N → ℕ} {A : Tensor I} :
    0 ≤ A ↔ ∀ idx : MultiIdx I, 0 ≤ A idx := Pi.le_def

section ModeSplit
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ}

/-- Canonical equivalence splitting a multi-index on `Fin.append I J` into left and right parts. -/
def splitIdxEquiv (I : Fin N → ℕ) (J : Fin M → ℕ) :
    MultiIdx (Fin.append I J) ≃ MultiIdx I × MultiIdx J where
  toFun idx := (fun k ↦ Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd M k)),
    fun l ↦ Fin.cast (Fin.append_right I J l) (idx (Fin.natAdd N l)))
  invFun p := Fin.addCases (motive := fun m ↦ Fin (Fin.append I J m))
    (fun k ↦ Fin.cast (Fin.append_left I J k).symm (p.1 k))
    (fun l ↦ Fin.cast (Fin.append_right I J l).symm (p.2 l))
  left_inv idx := by ext m; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) m <;> simp
  right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp

theorem splitIdxEquiv_def (I : Fin N → ℕ) (J : Fin M → ℕ) (idx : MultiIdx (Fin.append I J)) :
    splitIdxEquiv I J idx = (fun k ↦ Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd M k)),
      fun l ↦ Fin.cast (Fin.append_right I J l) (idx (Fin.natAdd N l))) := rfl

/-- Concatenate left and right multi-indices `i : MultiIdx I` and `j : MultiIdx J`. -/
abbrev joinIdx (i : MultiIdx I) (j : MultiIdx J) : MultiIdx (Fin.append I J) :=
  (splitIdxEquiv I J).symm (i, j)

@[grind =] theorem splitIdxEquiv_joinIdx (i : MultiIdx I) (j : MultiIdx J) :
    splitIdxEquiv I J (joinIdx i j) = (i, j) := (splitIdxEquiv I J).apply_symm_apply (i, j)
@[simp, grind =] theorem joinIdx_fst_snd (idx : MultiIdx (Fin.append I J)) :
    joinIdx (splitIdxEquiv I J idx).1 (splitIdxEquiv I J idx).2 = idx :=
  (splitIdxEquiv I J).symm_apply_apply idx
@[simp, grind =] theorem splitIdxEquiv_fst_apply (idx : MultiIdx (Fin.append I J)) (k : Fin N) :
    (splitIdxEquiv I J idx).1 k = Fin.cast (Fin.append_left I J k) (idx (Fin.castAdd M k)) := rfl
@[simp, grind =] theorem splitIdxEquiv_snd_apply (idx : MultiIdx (Fin.append I J)) (l : Fin M) :
    (splitIdxEquiv I J idx).2 l = Fin.cast (Fin.append_right I J l) (idx (Fin.natAdd N l)) := rfl
@[simp, grind =] theorem joinIdx_castAdd (i : MultiIdx I) (j : MultiIdx J) (k : Fin N) :
    joinIdx i j (Fin.castAdd M k) = Fin.cast (Fin.append_left I J k).symm (i k) := by
  simp [joinIdx, splitIdxEquiv]
@[simp, grind =] theorem joinIdx_natAdd (i : MultiIdx I) (j : MultiIdx J) (l : Fin M) :
    joinIdx i j (Fin.natAdd N l) = Fin.cast (Fin.append_right I J l).symm (j l) := by
  simp [joinIdx, splitIdxEquiv]

theorem forall_multiIdx_append {P : MultiIdx (Fin.append I J) → Prop} :
    (∀ idx, P idx) ↔ ∀ (i : MultiIdx I) (j : MultiIdx J), P (joinIdx i j) :=
  ⟨fun h i j ↦ h (joinIdx i j), fun h idx ↦ joinIdx_fst_snd idx ▸ h _ _⟩
theorem tensor_ext_joinIdx {A B : Tensor (Fin.append I J)}
    (h : ∀ (i : MultiIdx I) (j : MultiIdx J), A (joinIdx i j) = B (joinIdx i j)) : A = B := by
  ext idx; rw [← joinIdx_fst_snd idx]; exact h _ _
theorem sum_multiIdx_append {α : Type*} [AddCommMonoid α] (f : MultiIdx (Fin.append I J) → α) :
    ∑ idx : MultiIdx (Fin.append I J), f idx =
      ∑ i : MultiIdx I, ∑ j : MultiIdx J, f (joinIdx i j) := by
  rw [← (splitIdxEquiv I J).symm.sum_comp, Fintype.sum_prod_type]

/-- Mode-split matricization linear equivalence `Tensor (Fin.append I J) ≃ₗ[ℝ] Matrix ... ℝ`. -/
def unfoldMat : Tensor (Fin.append I J) ≃ₗ[ℝ] Matrix (MultiIdx I) (MultiIdx J) ℝ where
  toFun A := Matrix.of fun i j ↦ A (joinIdx i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun M idx := M (splitIdxEquiv I J idx).1 (splitIdxEquiv I J idx).2
  left_inv A := by ext idx; simp [Matrix.of_apply]
  right_inv M := by ext i j; simp [Matrix.of_apply]

theorem unfoldMat_def (A : Tensor (Fin.append I J)) :
    unfoldMat A = Matrix.of fun i j ↦ A (joinIdx i j) := rfl
@[simp, grind =] theorem unfoldMat_apply (A : Tensor (Fin.append I J))
    (i : MultiIdx I) (j : MultiIdx J) : unfoldMat A i j = A (joinIdx i j) := rfl
@[simp, grind =] theorem unfoldMat_symm_apply (M : Matrix (MultiIdx I) (MultiIdx J) ℝ)
    (idx : MultiIdx (Fin.append I J)) :
    unfoldMat.symm M idx = M (splitIdxEquiv I J idx).1 (splitIdxEquiv I J idx).2 := rfl
theorem unfoldMat_symm_apply_joinIdx (M : Matrix (MultiIdx I) (MultiIdx J) ℝ)
    (i : MultiIdx I) (j : MultiIdx J) : unfoldMat.symm M (joinIdx i j) = M i j := by simp
theorem unfoldMat_nonneg_iff {A : Tensor (Fin.append I J)} :
    (∀ (i : MultiIdx I) (j : MultiIdx J), 0 ≤ unfoldMat A i j) ↔ 0 ≤ A := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]; rfl
theorem unfoldMat_symm_nonneg_iff {M : Matrix (MultiIdx I) (MultiIdx J) ℝ} :
    0 ≤ unfoldMat.symm M ↔ ∀ (i : MultiIdx I) (j : MultiIdx J), 0 ≤ M i j := by
  rw [← unfoldMat_nonneg_iff, LinearEquiv.apply_symm_apply]

/-- Right mode-group slice `A(:, j) : Tensor I` fixing `j : MultiIdx J`. -/
def rightSlice (A : Tensor (Fin.append I J)) (j : MultiIdx J) : Tensor I := fun i ↦ A (joinIdx i j)
/-- Left mode-group slice `A(i, :) : Tensor J` fixing `i : MultiIdx I`. -/
def leftSlice (A : Tensor (Fin.append I J)) (i : MultiIdx I) : Tensor J := fun j ↦ A (joinIdx i j)

theorem rightSlice_def (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice A j = fun i ↦ A (joinIdx i j) := rfl
theorem leftSlice_def (A : Tensor (Fin.append I J)) (i : MultiIdx I) :
    leftSlice A i = fun j ↦ A (joinIdx i j) := rfl
@[simp, grind =] theorem rightSlice_apply (A : Tensor (Fin.append I J))
    (j : MultiIdx J) (i : MultiIdx I) : rightSlice A j i = A (joinIdx i j) := rfl
@[simp, grind =] theorem leftSlice_apply (A : Tensor (Fin.append I J))
    (i : MultiIdx I) (j : MultiIdx J) : leftSlice A i j = A (joinIdx i j) := rfl
@[simp] theorem rightSlice_zero (j : MultiIdx J) :
    rightSlice (0 : Tensor (Fin.append I J)) j = 0 := rfl
@[simp] theorem rightSlice_add (A B : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice (A + B) j = rightSlice A j + rightSlice B j := rfl
@[simp] theorem rightSlice_sub (A B : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice (A - B) j = rightSlice A j - rightSlice B j := rfl
@[simp] theorem rightSlice_smul (c : ℝ) (A : Tensor (Fin.append I J)) (j : MultiIdx J) :
    rightSlice (c • A) j = c • rightSlice A j := rfl
@[simp] theorem leftSlice_zero (i : MultiIdx I) :
    leftSlice (0 : Tensor (Fin.append I J)) i = 0 := rfl
@[simp] theorem leftSlice_add (A B : Tensor (Fin.append I J)) (i : MultiIdx I) :
    leftSlice (A + B) i = leftSlice A i + leftSlice B i := rfl
@[simp] theorem leftSlice_sub (A B : Tensor (Fin.append I J)) (i : MultiIdx I) :
    leftSlice (A - B) i = leftSlice A i - leftSlice B i := rfl
@[simp] theorem leftSlice_smul (c : ℝ) (A : Tensor (Fin.append I J)) (i : MultiIdx I) :
    leftSlice (c • A) i = c • leftSlice A i := rfl

theorem nonneg_iff_forall_rightSlice {A : Tensor (Fin.append I J)} :
    0 ≤ A ↔ ∀ j : MultiIdx J, 0 ≤ rightSlice A j := by
  simp only [tensor_nonneg_iff, forall_multiIdx_append, rightSlice_apply]; exact forall_comm
theorem nonneg_iff_forall_leftSlice {A : Tensor (Fin.append I J)} :
    0 ≤ A ↔ ∀ i : MultiIdx I, 0 ≤ leftSlice A i := by
  simp only [tensor_nonneg_iff, forall_multiIdx_append, leftSlice_apply]
theorem tensor_eq_iff_forall_rightSlice {A B : Tensor (Fin.append I J)} :
    A = B ↔ ∀ j : MultiIdx J, rightSlice A j = rightSlice B j :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ tensor_ext_joinIdx fun i j ↦ congrFun (h j) i⟩
theorem tensor_eq_iff_forall_leftSlice {A B : Tensor (Fin.append I J)} :
    A = B ↔ ∀ i : MultiIdx I, leftSlice A i = leftSlice B i :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ tensor_ext_joinIdx fun i j ↦ congrFun (h i) j⟩
end ModeSplit

/-- Equivalence between `1`-mode multi-indices on `![r]` and `Fin r`. -/
def singleIdxEquiv (r : ℕ) : MultiIdx ![r] ≃ Fin r where
  toFun idx := idx 0
  invFun k := fun i ↦ Fin.cast (by rw [Subsingleton.elim i 0]; rfl) k
  left_inv idx := by ext i; rw [Subsingleton.elim i 0]; rfl
  right_inv _ := rfl

@[simp, grind =] theorem singleIdxEquiv_apply (r : ℕ) (idx : MultiIdx ![r]) :
    singleIdxEquiv r idx = idx 0 := rfl
@[simp, grind =] theorem singleIdxEquiv_symm_apply (r : ℕ) (k : Fin r) (i : Fin 1) :
    (singleIdxEquiv r).symm k i = Fin.cast (by rw [Subsingleton.elim i 0]; rfl) k := rfl
@[simp, grind =] theorem singleIdxEquiv_symm_apply_zero (r : ℕ) (k : Fin r) :
    (singleIdxEquiv r).symm k 0 = k := rfl

/-- Deterministic inductive lexicographical equivalence `MultiIdx I ≃ Fin (∏ k, I k)`. -/
def lexIdxEquiv {N : ℕ} : (I : Fin N → ℕ) → MultiIdx I ≃ Fin (∏ k : Fin N, I k) :=
  match N with
  | 0 => fun _ ↦
    { toFun := fun _ ↦ ⟨0, by simp⟩, invFun := fun _ i ↦ i.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun k ↦ Fin.ext <| (Nat.lt_one_iff.mp (by simpa using k.2)).symm }
  | N + 1 => fun I ↦
    ((Fin.consEquiv (fun k : Fin (N + 1) ↦ Fin (I k))).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin (I 0))) (lexIdxEquiv (Fin.tail I)))).trans
      (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ I).symm))

theorem lexIdxEquiv_def {N : ℕ} (I : Fin (N + 1) → ℕ) :
    lexIdxEquiv I = ((Fin.consEquiv (fun k : Fin (N + 1) ↦ Fin (I k))).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin (I 0))) (lexIdxEquiv (Fin.tail I)))).trans
      (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ I).symm)) := rfl
@[simp, grind =] theorem lexIdxEquiv_zero_apply_val (I : Fin 0 → ℕ) (idx : MultiIdx I) :
    (lexIdxEquiv I idx : ℕ) = 0 := rfl
@[simp, grind =] theorem lexIdxEquiv_succ_apply_val {N : ℕ} (I : Fin (N + 1) → ℕ)
    (idx : MultiIdx I) : (lexIdxEquiv I idx : ℕ) =
      (lexIdxEquiv (Fin.tail I) (Fin.tail idx) : ℕ) + (∏ k : Fin N, I k.succ) * (idx 0 : ℕ) := rfl

/-- Linear equivalence identifying `m × n` real matrices with `Tensor (Fin.append ![m] ![n])`. -/
def matToTensor {m n : ℕ} : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Tensor (Fin.append ![m] ![n]) :=
  (Matrix.reindexLinearEquiv ℝ ℝ (singleIdxEquiv m).symm (singleIdxEquiv n).symm).trans
    unfoldMat.symm

theorem matToTensor_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : matToTensor M =
    unfoldMat.symm (Matrix.reindex (singleIdxEquiv m).symm (singleIdxEquiv n).symm M) := rfl
@[simp, grind =] theorem unfoldMat_matToTensor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    unfoldMat (matToTensor M) =
      Matrix.reindex (singleIdxEquiv m).symm (singleIdxEquiv n).symm M := by simp [matToTensor]
@[simp, grind =] theorem matToTensor_apply_joinIdx {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : MultiIdx ![m]) (j : MultiIdx ![n]) :
    matToTensor M (joinIdx i j) = M (singleIdxEquiv m i) (singleIdxEquiv n j) := by
  rw [matToTensor_def, unfoldMat_symm_apply_joinIdx]; rfl
@[simp, grind =] theorem matToTensor_symm_apply {m n : ℕ} (A : Tensor (Fin.append ![m] ![n]))
    (a : Fin m) (b : Fin n) : matToTensor.symm A a b =
      A (joinIdx ((singleIdxEquiv m).symm a) ((singleIdxEquiv n).symm b)) := rfl
theorem matToTensor_nonneg_iff {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} :
    (∀ (a : Fin m) (b : Fin n), 0 ≤ M a b) ↔ 0 ≤ matToTensor M := by
  rw [← unfoldMat_nonneg_iff]
  exact ⟨fun h i j ↦ by simpa using h (singleIdxEquiv m i) (singleIdxEquiv n j),
    fun h a b ↦ by simpa using h ((singleIdxEquiv m).symm a) ((singleIdxEquiv n).symm b)⟩

/-! ### 2. Mode Products (Matrix and Vector Contractions) -/

section GeneralModeProd
variable {d : ℕ} {D : Fin d → ℕ}

/-- Replace the `n`-th coordinate of `idx` with `k : Fin (D n)`. -/
def replaceMultiIdx (n : Fin d) {J₀ : ℕ}
    (idx : MultiIdx (Function.update D n J₀)) (k : Fin (D n)) : MultiIdx D :=
  fun m ↦ if h : m = n then Fin.cast (congrArg D h.symm) k
    else Fin.cast (Function.update_of_ne h J₀ D) (idx m)

/-- Update the `n`-th coordinate of `i : MultiIdx D` to `j : Fin J₀`. -/
def updateMultiIdx (i : MultiIdx D) (n : Fin d) {J₀ : ℕ}
    (j : Fin J₀) : MultiIdx (Function.update D n J₀) :=
  fun m ↦ if h : m = n then Fin.cast (by rw [h, Function.update_self]) j
    else Fin.cast (Function.update_of_ne h J₀ D).symm (i m)

@[simp, grind =] theorem replaceMultiIdx_same (n : Fin d) {J₀ : ℕ}
    (idx : MultiIdx (Function.update D n J₀)) (k : Fin (D n)) :
    replaceMultiIdx n idx k n = k := by simp [replaceMultiIdx]
@[simp, grind =] theorem replaceMultiIdx_of_ne (n : Fin d) {J₀ : ℕ}
    (idx : MultiIdx (Function.update D n J₀)) (k : Fin (D n)) {m : Fin d} (h : m ≠ n) :
    replaceMultiIdx n idx k m = Fin.cast (Function.update_of_ne h J₀ D) (idx m) := by
  simp [replaceMultiIdx, h]
@[simp, grind =] theorem replaceMultiIdx_updateMultiIdx (i : MultiIdx D) (n : Fin d) {J₀ : ℕ}
    (j : Fin J₀) (k : Fin (D n)) :
    replaceMultiIdx n (updateMultiIdx i n j) k = Function.update i n k := by
  ext m; by_cases h : m = n
  · subst h; simp [replaceMultiIdx]
  · simp [replaceMultiIdx, updateMultiIdx, h]
@[simp, grind =] theorem updateMultiIdx_same_cast (i : MultiIdx D) (n : Fin d) {J₀ : ℕ}
    (j : Fin J₀) : Fin.cast (Function.update_self n J₀ D) (updateMultiIdx i n j n) = j := by
  simp [updateMultiIdx]

/-- General `n`-mode matrix product `A ×_n U` of `A : Tensor D` and `U : Matrix (Fin J₀) ... ℝ`. -/
def modeProd (A : Tensor D) (n : Fin d) {J₀ : ℕ}
    (U : Matrix (Fin J₀) (Fin (D n)) ℝ) : Tensor (Function.update D n J₀) :=
  fun idx ↦ ∑ k : Fin (D n),
    A (replaceMultiIdx n idx k) * U (Fin.cast (Function.update_self n J₀ D) (idx n)) k

theorem modeProd_def (A : Tensor D) (n : Fin d) {J₀ : ℕ} (U : Matrix (Fin J₀) (Fin (D n)) ℝ) :
    modeProd A n U = fun idx ↦ ∑ k : Fin (D n),
      A (replaceMultiIdx n idx k) * U (Fin.cast (Function.update_self n J₀ D) (idx n)) k := rfl
@[simp, grind =] theorem modeProd_apply (A : Tensor D) (n : Fin d) {J₀ : ℕ}
    (U : Matrix (Fin J₀) (Fin (D n)) ℝ) (idx : MultiIdx (Function.update D n J₀)) :
    modeProd A n U idx = ∑ k : Fin (D n),
      A (replaceMultiIdx n idx k) * U (Fin.cast (Function.update_self n J₀ D) (idx n)) k := rfl
theorem modeProd_apply_updateMultiIdx (A : Tensor D) (n : Fin d) {J₀ : ℕ}
    (U : Matrix (Fin J₀) (Fin (D n)) ℝ) (i : MultiIdx D) (j : Fin J₀) :
    modeProd A n U (updateMultiIdx i n j) = ∑ k : Fin (D n), A (Function.update i n k) * U j k := by
  simp [modeProd]
end GeneralModeProd

/-- General `n`-mode vector product `A \bar{×}_n b` contracting the `n`-th mode of `A`. -/
def modeVecProd {d : ℕ} {D : Fin (d + 1) → ℕ} (A : Tensor D) (n : Fin (d + 1))
    (b : Fin (D n) → ℝ) : Tensor (Fin.removeNth n D) :=
  fun idx ↦ ∑ k : Fin (D n), A (n.insertNth k idx) * b k

theorem modeVecProd_def {d : ℕ} {D : Fin (d + 1) → ℕ} (A : Tensor D) (n : Fin (d + 1))
    (b : Fin (D n) → ℝ) :
    modeVecProd A n b = fun idx ↦ ∑ k : Fin (D n), A (n.insertNth k idx) * b k := rfl
@[simp, grind =] theorem modeVecProd_apply {d : ℕ} {D : Fin (d + 1) → ℕ} (A : Tensor D)
    (n : Fin (d + 1)) (b : Fin (D n) → ℝ) (idx : MultiIdx (Fin.removeNth n D)) :
    modeVecProd A n b idx = ∑ k : Fin (D n), A (n.insertNth k idx) * b k := rfl

section BoundaryModeProd
variable {N M : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {r s t : ℕ}

/-- Typed boundary matrix contraction along the last mode of `A : Tensor (Fin.append I ![r])`. -/
def lastModeProd (A : Tensor (Fin.append I ![r])) (U : Matrix (Fin s) (Fin r) ℝ) :
    Tensor (Fin.append I ![s]) := fun idx ↦ let p := splitIdxEquiv I ![s] idx
  ∑ k : Fin r, A (joinIdx p.1 ((singleIdxEquiv r).symm k)) * U (singleIdxEquiv s p.2) k

theorem lastModeProd_def (A : Tensor (Fin.append I ![r])) (U : Matrix (Fin s) (Fin r) ℝ) :
    lastModeProd A U = fun idx ↦ let p := splitIdxEquiv I ![s] idx
      ∑ k : Fin r, A (joinIdx p.1 ((singleIdxEquiv r).symm k)) * U (singleIdxEquiv s p.2) k := rfl
@[simp, grind =] theorem lastModeProd_apply_joinIdx (A : Tensor (Fin.append I ![r]))
    (U : Matrix (Fin s) (Fin r) ℝ) (i : MultiIdx I) (j : MultiIdx ![s]) :
    lastModeProd A U (joinIdx i j) =
      ∑ k : Fin r, A (joinIdx i ((singleIdxEquiv r).symm k)) * U (singleIdxEquiv s j) k := by
  simp [lastModeProd]
@[simp] theorem unfoldMat_lastModeProd (A : Tensor (Fin.append I ![r]))
    (U : Matrix (Fin s) (Fin r) ℝ) : unfoldMat (lastModeProd A U) =
      unfoldMat A * Matrix.reindex (singleIdxEquiv r).symm (singleIdxEquiv s).symm Uᵀ := by
  ext i j; simp only [unfoldMat_apply, lastModeProd_apply_joinIdx, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.transpose_apply]
  rw [← (singleIdxEquiv r).symm.sum_comp]; simp
@[simp] theorem lastModeProd_one (A : Tensor (Fin.append I ![r])) :
    lastModeProd A (1 : Matrix (Fin r) (Fin r) ℝ) = A := unfoldMat.injective (by simp)
theorem lastModeProd_lastModeProd (A : Tensor (Fin.append I ![r])) (U : Matrix (Fin s) (Fin r) ℝ)
    (V : Matrix (Fin t) (Fin s) ℝ) : lastModeProd (lastModeProd A U) V = lastModeProd A (V * U) :=
  unfoldMat.injective <| by
    rw [unfoldMat_lastModeProd, unfoldMat_lastModeProd, unfoldMat_lastModeProd, Matrix.mul_assoc]
    congr 1; ext; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.transpose_apply]; rw [← (singleIdxEquiv s).symm.sum_comp]
    simp [mul_comm]
@[simp] theorem lastModeProd_zero_left (U : Matrix (Fin s) (Fin r) ℝ) :
    lastModeProd (0 : Tensor (Fin.append I ![r])) U = 0 := tensor_ext_joinIdx fun _ _ ↦ by simp
@[simp] theorem lastModeProd_zero_right (A : Tensor (Fin.append I ![r])) :
    lastModeProd A (0 : Matrix (Fin s) (Fin r) ℝ) = 0 := tensor_ext_joinIdx fun _ _ ↦ by simp
theorem lastModeProd_add_left (A₁ A₂ : Tensor (Fin.append I ![r])) (U : Matrix (Fin s) (Fin r) ℝ) :
    lastModeProd (A₁ + A₂) U = lastModeProd A₁ U + lastModeProd A₂ U :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
theorem lastModeProd_add_right (A : Tensor (Fin.append I ![r])) (U₁ U₂ : Matrix (Fin s) (Fin r) ℝ) :
    lastModeProd A (U₁ + U₂) = lastModeProd A U₁ + lastModeProd A U₂ :=
  tensor_ext_joinIdx fun _ _ ↦ by
    simp only [lastModeProd_apply_joinIdx, Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
theorem lastModeProd_smul_left (c : ℝ) (A : Tensor (Fin.append I ![r]))
    (U : Matrix (Fin s) (Fin r) ℝ) : lastModeProd (c • A) U = c • lastModeProd A U :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum]
theorem lastModeProd_smul_right (A : Tensor (Fin.append I ![r])) (c : ℝ)
    (U : Matrix (Fin s) (Fin r) ℝ) : lastModeProd A (c • U) = c • lastModeProd A U :=
  tensor_ext_joinIdx fun _ _ ↦ by
    simp only [lastModeProd_apply_joinIdx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
theorem lastModeProd_nonneg {A : Tensor (Fin.append I ![r])} {U : Matrix (Fin s) (Fin r) ℝ}
    (hA : 0 ≤ A) (hU : ∀ j k, 0 ≤ U j k) : 0 ≤ lastModeProd A U := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hA _) (hU _ _)

/-- Typed boundary matrix contraction along the first mode of `A : Tensor (Fin.append ![r] J)`. -/
def firstModeProd (A : Tensor (Fin.append ![r] J)) (U : Matrix (Fin s) (Fin r) ℝ) :
    Tensor (Fin.append ![s] J) := fun idx ↦ let p := splitIdxEquiv ![s] J idx
  ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) p.2) * U (singleIdxEquiv s p.1) k

theorem firstModeProd_def (A : Tensor (Fin.append ![r] J)) (U : Matrix (Fin s) (Fin r) ℝ) :
    firstModeProd A U = fun idx ↦ let p := splitIdxEquiv ![s] J idx
      ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) p.2) * U (singleIdxEquiv s p.1) k := rfl
@[simp, grind =] theorem firstModeProd_apply_joinIdx (A : Tensor (Fin.append ![r] J))
    (U : Matrix (Fin s) (Fin r) ℝ) (i : MultiIdx ![s]) (j : MultiIdx J) :
    firstModeProd A U (joinIdx i j) =
      ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) j) * U (singleIdxEquiv s i) k := by
  simp [firstModeProd]
@[simp] theorem unfoldMat_firstModeProd (A : Tensor (Fin.append ![r] J))
    (U : Matrix (Fin s) (Fin r) ℝ) : unfoldMat (firstModeProd A U) =
      Matrix.reindex (singleIdxEquiv s).symm (singleIdxEquiv r).symm U * unfoldMat A := by
  ext i j; simp only [unfoldMat_apply, firstModeProd_apply_joinIdx, Matrix.mul_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [← (singleIdxEquiv r).symm.sum_comp]; simp [mul_comm]
@[simp] theorem firstModeProd_one (A : Tensor (Fin.append ![r] J)) :
    firstModeProd A (1 : Matrix (Fin r) (Fin r) ℝ) = A := unfoldMat.injective (by simp)
theorem firstModeProd_firstModeProd (A : Tensor (Fin.append ![r] J)) (U : Matrix (Fin s) (Fin r) ℝ)
    (V : Matrix (Fin t) (Fin s) ℝ) :
    firstModeProd (firstModeProd A U) V = firstModeProd A (V * U) :=
  unfoldMat.injective <| by
    rw [unfoldMat_firstModeProd, unfoldMat_firstModeProd, unfoldMat_firstModeProd,
      ← Matrix.mul_assoc]; congr 1; ext
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← (singleIdxEquiv s).symm.sum_comp]; simp
@[simp] theorem firstModeProd_zero_left (U : Matrix (Fin s) (Fin r) ℝ) :
    firstModeProd (0 : Tensor (Fin.append ![r] J)) U = 0 := tensor_ext_joinIdx fun _ _ ↦ by simp
@[simp] theorem firstModeProd_zero_right (A : Tensor (Fin.append ![r] J)) :
    firstModeProd A (0 : Matrix (Fin s) (Fin r) ℝ) = 0 := tensor_ext_joinIdx fun _ _ ↦ by simp
theorem firstModeProd_add_left (A₁ A₂ : Tensor (Fin.append ![r] J)) (U : Matrix (Fin s) (Fin r) ℝ) :
    firstModeProd (A₁ + A₂) U = firstModeProd A₁ U + firstModeProd A₂ U :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
theorem firstModeProd_add_right (A : Tensor (Fin.append ![r] J))
    (U₁ U₂ : Matrix (Fin s) (Fin r) ℝ) :
    firstModeProd A (U₁ + U₂) = firstModeProd A U₁ + firstModeProd A U₂ :=
  tensor_ext_joinIdx fun _ _ ↦ by
    simp only [firstModeProd_apply_joinIdx, Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _
theorem firstModeProd_smul_left (c : ℝ) (A : Tensor (Fin.append ![r] J))
    (U : Matrix (Fin s) (Fin r) ℝ) : firstModeProd (c • A) U = c • firstModeProd A U :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_assoc, Finset.mul_sum]
theorem firstModeProd_smul_right (A : Tensor (Fin.append ![r] J)) (c : ℝ)
    (U : Matrix (Fin s) (Fin r) ℝ) : firstModeProd A (c • U) = c • firstModeProd A U :=
  tensor_ext_joinIdx fun _ _ ↦ by
    simp only [firstModeProd_apply_joinIdx, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
theorem firstModeProd_nonneg {A : Tensor (Fin.append ![r] J)} {U : Matrix (Fin s) (Fin r) ℝ}
    (hA : 0 ≤ A) (hU : ∀ i k, 0 ≤ U i k) : 0 ≤ firstModeProd A U := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hA _) (hU _ _)

/-- Typed boundary vector contraction along the last mode of `A : Tensor (Fin.append I ![r])`. -/
def lastModeVecProd (A : Tensor (Fin.append I ![r])) (b : Fin r → ℝ) : Tensor I :=
  fun i ↦ ∑ k : Fin r, A (joinIdx i ((singleIdxEquiv r).symm k)) * b k

theorem lastModeVecProd_def (A : Tensor (Fin.append I ![r])) (b : Fin r → ℝ) :
    lastModeVecProd A b = fun i ↦ ∑ k : Fin r, A (joinIdx i ((singleIdxEquiv r).symm k)) * b k :=
  rfl
@[simp, grind =] theorem lastModeVecProd_apply (A : Tensor (Fin.append I ![r]))
    (b : Fin r → ℝ) (i : MultiIdx I) :
    lastModeVecProd A b i = ∑ k : Fin r, A (joinIdx i ((singleIdxEquiv r).symm k)) * b k := rfl
theorem lastModeVecProd_eq_mulVec (A : Tensor (Fin.append I ![r])) (b : Fin r → ℝ) :
    lastModeVecProd A b = unfoldMat A *ᵥ (b ∘ singleIdxEquiv r) := by
  ext i; simp only [lastModeVecProd_apply, Matrix.mulVec, dotProduct, unfoldMat_apply,
    Function.comp_apply]; rw [← (singleIdxEquiv r).symm.sum_comp]; simp
@[simp] theorem lastModeVecProd_zero_left (b : Fin r → ℝ) :
    lastModeVecProd (0 : Tensor (Fin.append I ![r])) b = 0 := by ext; simp
@[simp] theorem lastModeVecProd_zero_right (A : Tensor (Fin.append I ![r])) :
    lastModeVecProd A 0 = 0 := by ext; simp
theorem lastModeVecProd_add_left (A₁ A₂ : Tensor (Fin.append I ![r])) (b : Fin r → ℝ) :
    lastModeVecProd (A₁ + A₂) b = lastModeVecProd A₁ b + lastModeVecProd A₂ b := by
  ext; simp [add_mul, Finset.sum_add_distrib]
theorem lastModeVecProd_add_right (A : Tensor (Fin.append I ![r])) (b₁ b₂ : Fin r → ℝ) :
    lastModeVecProd A (b₁ + b₂) = lastModeVecProd A b₁ + lastModeVecProd A b₂ := by
  ext; simp [mul_add, Finset.sum_add_distrib]
theorem lastModeVecProd_smul_left (c : ℝ) (A : Tensor (Fin.append I ![r])) (b : Fin r → ℝ) :
    lastModeVecProd (c • A) b = c • lastModeVecProd A b := by ext; simp [mul_assoc, Finset.mul_sum]
theorem lastModeVecProd_smul_right (A : Tensor (Fin.append I ![r])) (c : ℝ) (b : Fin r → ℝ) :
    lastModeVecProd A (c • b) = c • lastModeVecProd A b := by
  ext; simp [mul_left_comm, Finset.mul_sum]

/-- Typed boundary vector contraction along the first mode of `A : Tensor (Fin.append ![r] J)`. -/
def firstModeVecProd (A : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) : Tensor J :=
  fun j ↦ ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) j) * b k

theorem firstModeVecProd_def (A : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) :
    firstModeVecProd A b = fun j ↦ ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) j) * b k :=
  rfl
@[simp, grind =] theorem firstModeVecProd_apply (A : Tensor (Fin.append ![r] J))
    (b : Fin r → ℝ) (j : MultiIdx J) :
    firstModeVecProd A b j = ∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) j) * b k := rfl
theorem firstModeVecProd_eq_vecMul (A : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) :
    firstModeVecProd A b = (b ∘ singleIdxEquiv r) ᵥ* unfoldMat A := by
  ext j; simp only [firstModeVecProd_apply, Matrix.vecMul, dotProduct, unfoldMat_apply,
    Function.comp_apply]; rw [← (singleIdxEquiv r).symm.sum_comp]; simp [mul_comm]
@[simp] theorem firstModeVecProd_zero_left (b : Fin r → ℝ) :
    firstModeVecProd (0 : Tensor (Fin.append ![r] J)) b = 0 := by ext; simp
@[simp] theorem firstModeVecProd_zero_right (A : Tensor (Fin.append ![r] J)) :
    firstModeVecProd A 0 = 0 := by ext; simp
theorem firstModeVecProd_add_left (A₁ A₂ : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) :
    firstModeVecProd (A₁ + A₂) b = firstModeVecProd A₁ b + firstModeVecProd A₂ b := by
  ext; simp [add_mul, Finset.sum_add_distrib]
theorem firstModeVecProd_add_right (A : Tensor (Fin.append ![r] J)) (b₁ b₂ : Fin r → ℝ) :
    firstModeVecProd A (b₁ + b₂) = firstModeVecProd A b₁ + firstModeVecProd A b₂ := by
  ext; simp [mul_add, Finset.sum_add_distrib]
theorem firstModeVecProd_smul_left (c : ℝ) (A : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) :
    firstModeVecProd (c • A) b = c • firstModeVecProd A b := by
  ext; simp [mul_assoc, Finset.mul_sum]
theorem firstModeVecProd_smul_right (A : Tensor (Fin.append ![r] J)) (c : ℝ) (b : Fin r → ℝ) :
    firstModeVecProd A (c • b) = c • firstModeVecProd A b := by
  ext; simp [mul_left_comm, Finset.mul_sum]

theorem update_append_last (I : Fin N → ℕ) (r s : ℕ) :
    Function.update (Fin.append I ![r]) (Fin.natAdd N 0) s = Fin.append I ![s] := by
  ext m; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
  · have hne : Fin.castAdd 1 a ≠ Fin.natAdd N 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [Function.update_of_ne hne]
  · rw [Subsingleton.elim b 0]; simp

theorem update_append_first (J : Fin M → ℕ) (r s : ℕ) :
    Function.update (Fin.append ![r] J) (Fin.castAdd M 0) s = Fin.append ![s] J := by
  ext m; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
  · rw [Subsingleton.elim a 0]; simp
  · have hne : Fin.natAdd 1 b ≠ Fin.castAdd M 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [Function.update_of_ne hne]

/-- Coordinatewise agreement between `lastModeProd` and general `modeProd` at `Fin.natAdd N 0`. -/
theorem lastModeProd_eq_modeProd_apply (A : Tensor (Fin.append I ![r]))
    (U : Matrix (Fin s) (Fin r) ℝ) (idx : MultiIdx (Fin.append I ![s])) :
    lastModeProd A U idx = modeProd A (Fin.natAdd N 0)
      (U.submatrix id (Fin.cast (Fin.append_right I ![r] 0)))
      (fun m ↦ Fin.cast (congrFun (update_append_last I r s).symm m) (idx m)) := by
  simp only [lastModeProd_def, modeProd_apply, Matrix.submatrix_apply, id_eq]
  let e : Fin (Fin.append I ![r] (Fin.natAdd N 0)) ≃ Fin r := finCongr (Fin.append_right I ![r] 0)
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; congr 1; ext m
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
  · have hne : Fin.castAdd 1 a ≠ Fin.natAdd N 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega
    simp [replaceMultiIdx_of_ne _ _ _ hne]
  · rw [Subsingleton.elim b 0]; simp [e]; rfl

/-- Coordinatewise agreement between `firstModeProd` and general `modeProd` at `Fin.castAdd M 0`. -/
theorem firstModeProd_eq_modeProd_apply (A : Tensor (Fin.append ![r] J))
    (U : Matrix (Fin s) (Fin r) ℝ) (idx : MultiIdx (Fin.append ![s] J)) :
    firstModeProd A U idx = modeProd A (Fin.castAdd M 0)
      (U.submatrix id (Fin.cast (Fin.append_left ![r] J 0)))
      (fun m ↦ Fin.cast (congrFun (update_append_first J r s).symm m) (idx m)) := by
  simp only [firstModeProd_def, modeProd_apply, Matrix.submatrix_apply, id_eq]
  let e : Fin (Fin.append ![r] J (Fin.castAdd M 0)) ≃ Fin r := finCongr (Fin.append_left ![r] J 0)
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; congr 1; ext m
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
  · rw [Subsingleton.elim a 0]; simp [e]; rfl
  · have hne : Fin.natAdd 1 b ≠ Fin.castAdd M 0 := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    simp [replaceMultiIdx_of_ne _ _ _ hne]

theorem removeNth_append_last (I : Fin N → ℕ) (r : ℕ) :
    Fin.removeNth (Fin.natAdd N (0 : Fin 1)) (Fin.append I ![r]) = I := by
  ext k; have hlt : k.castSucc < Fin.natAdd N (0 : Fin 1) := by simp [Fin.lt_def]
  have hsucc : (Fin.natAdd N (0 : Fin 1)).succAbove k = Fin.castAdd 1 k := by
    ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
  simp [Fin.removeNth, hsucc]

/-- Coordinatewise agreement between `lastModeVecProd` and `modeVecProd` at `Fin.natAdd N 0`. -/
theorem lastModeVecProd_eq_modeVecProd_apply (A : Tensor (Fin.append I ![r]))
    (b : Fin r → ℝ) (i : MultiIdx I) :
    lastModeVecProd A b i = modeVecProd A (Fin.natAdd N 0)
      (b ∘ Fin.cast (Fin.append_right I ![r] 0))
      (fun k ↦ Fin.cast (congrFun (removeNth_append_last I r).symm k) (i k)) := by
  simp only [lastModeVecProd_apply, modeVecProd_apply, Function.comp_apply]
  let α : Fin (N + 1) → Type := fun m ↦ Fin (Fin.append I ![r] m)
  let idx' : (j : Fin N) → α ((Fin.natAdd N 0).succAbove j) :=
    fun j ↦ Fin.cast (congrFun (removeNth_append_last I r).symm j) (i j)
  let e : Fin (Fin.append I ![r] (Fin.natAdd N 0)) ≃ Fin r := finCongr (Fin.append_right I ![r] 0)
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; congr 1; ext m
  refine Fin.addCases (fun a ↦ ?_) (fun c ↦ ?_) m
  · have hlt : a.castSucc < Fin.natAdd N (0 : Fin 1) := by simp [Fin.lt_def]
    have hsucc : (Fin.natAdd N (0 : Fin 1)).succAbove a = Fin.castAdd 1 a := by
      ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hp := congrArg Fin.val (Fin.insertNth_apply_succAbove (α := α) (Fin.natAdd N 0) k idx' a)
    change (joinIdx i ((singleIdxEquiv r).symm (e k)) (Fin.castAdd 1 a)).1 =
      (Fin.insertNth (α := α) (Fin.natAdd N 0) k idx' (Fin.castAdd 1 a)).1
    rw [joinIdx_castAdd, Fin.val_cast, ← hsucc, hp]; rfl
  · rw [Subsingleton.elim c 0]
    have hp0 := congrArg Fin.val (Fin.insertNth_apply_same (α := α) (Fin.natAdd N 0) k idx')
    change (joinIdx i ((singleIdxEquiv r).symm (e k)) (Fin.natAdd N 0)).1 =
      (Fin.insertNth (α := α) (Fin.natAdd N 0) k idx' (Fin.natAdd N 0)).1
    rw [hp0]; simp [e]; rfl
end BoundaryModeProd

/-- Coordinatewise agreement between `firstModeVecProd` and `modeVecProd` at mode `0`. -/
theorem firstModeVecProd_eq_modeVecProd_apply {M r : ℕ} {J : Fin M → ℕ}
    (A : Tensor (Fin.append ![r] J)) (b : Fin r → ℝ) (j : MultiIdx J) :
    firstModeVecProd A b j = modeVecProd (D := Fin.cons (α := fun _ ↦ ℕ) r J)
      (fun idx ↦ A (joinIdx ((singleIdxEquiv r).symm (Fin.cast (by simp) (idx 0)))
        (fun m ↦ idx m.succ))) 0 (b ∘ Fin.cast (by simp))
      (fun m ↦ Fin.cast (by simp [Fin.removeNth]) (j m)) := by
  let D' : Fin (M + 1) → ℕ := Fin.cons (α := fun _ ↦ ℕ) r J
  change (∑ k : Fin r, A (joinIdx ((singleIdxEquiv r).symm k) j) * b k) = ∑ k : Fin (D' 0), _
  let e : Fin (D' 0) ≃ Fin r := finCongr (by simp [D'])
  rw [← e.sum_comp]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1

/-! ### 3. Einstein Product, Outer Product, and Mode-Product Bridges -/

section EinsteinAlgebra
variable {N M K P : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {L : Fin K → ℕ} {Q : Fin P → ℕ}

/-- Einstein product `A *_M B` contracting the shared `M` modes `J`. -/
def einsteinProd (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L)) :
    Tensor (Fin.append I L) :=
  fun idx ↦ let p := splitIdxEquiv I L idx; ∑ j : MultiIdx J, A (joinIdx p.1 j) * B (joinIdx j p.2)

theorem einsteinProd_def (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L)) :
    einsteinProd A B = fun idx ↦ let p := splitIdxEquiv I L idx
      ∑ j : MultiIdx J, A (joinIdx p.1 j) * B (joinIdx j p.2) := rfl
@[simp, grind =] theorem einsteinProd_apply_joinIdx (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) (i : MultiIdx I) (l : MultiIdx L) :
    einsteinProd A B (joinIdx i l) = ∑ j : MultiIdx J, A (joinIdx i j) * B (joinIdx j l) := by
  simp [einsteinProd]
@[simp] theorem unfoldMat_einsteinProd (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) : unfoldMat (einsteinProd A B) = unfoldMat A * unfoldMat B := by
  ext i l; simp [Matrix.mul_apply]
theorem einsteinProd_assoc (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L))
    (C : Tensor (Fin.append L Q)) :
    einsteinProd (einsteinProd A B) C = einsteinProd A (einsteinProd B C) :=
  unfoldMat.injective (by simp [Matrix.mul_assoc])
@[simp] theorem einsteinProd_zero (A : Tensor (Fin.append I J)) :
    einsteinProd A (0 : Tensor (Fin.append J L)) = 0 := unfoldMat.injective (by simp)
@[simp] theorem zero_einsteinProd (B : Tensor (Fin.append J L)) :
    einsteinProd (0 : Tensor (Fin.append I J)) B = 0 := unfoldMat.injective (by simp)
theorem einsteinProd_add (A : Tensor (Fin.append I J)) (B₁ B₂ : Tensor (Fin.append J L)) :
    einsteinProd A (B₁ + B₂) = einsteinProd A B₁ + einsteinProd A B₂ :=
  unfoldMat.injective (by simp [Matrix.mul_add])
theorem add_einsteinProd (A₁ A₂ : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L)) :
    einsteinProd (A₁ + A₂) B = einsteinProd A₁ B + einsteinProd A₂ B :=
  unfoldMat.injective (by simp [Matrix.add_mul])
theorem einsteinProd_sub (A : Tensor (Fin.append I J)) (B₁ B₂ : Tensor (Fin.append J L)) :
    einsteinProd A (B₁ - B₂) = einsteinProd A B₁ - einsteinProd A B₂ :=
  unfoldMat.injective (by simp [Matrix.mul_sub])
theorem sub_einsteinProd (A₁ A₂ : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L)) :
    einsteinProd (A₁ - A₂) B = einsteinProd A₁ B - einsteinProd A₂ B :=
  unfoldMat.injective (by simp [Matrix.sub_mul])
@[simp] theorem einsteinProd_smul (A : Tensor (Fin.append I J)) (c : ℝ)
    (B : Tensor (Fin.append J L)) : einsteinProd A (c • B) = c • einsteinProd A B :=
  unfoldMat.injective (by simp)
@[simp] theorem smul_einsteinProd (c : ℝ) (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) : einsteinProd (c • A) B = c • einsteinProd A B :=
  unfoldMat.injective (by simp)
theorem einsteinProd_nonneg {A : Tensor (Fin.append I J)} {B : Tensor (Fin.append J L)}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ einsteinProd A B := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  exact fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hA _) (hB _)

/-- Outer product `u ∘ v` of tensors `u : Tensor I` and `v : Tensor J`. -/
def tensorOuterProd (u : Tensor I) (v : Tensor J) : Tensor (Fin.append I J) :=
  fun idx ↦ let p := splitIdxEquiv I J idx; u p.1 * v p.2

theorem tensorOuterProd_def (u : Tensor I) (v : Tensor J) :
    tensorOuterProd u v = fun idx ↦ let p := splitIdxEquiv I J idx; u p.1 * v p.2 := rfl
@[simp, grind =] theorem tensorOuterProd_apply_joinIdx (u : Tensor I) (v : Tensor J)
    (i : MultiIdx I) (j : MultiIdx J) :
    tensorOuterProd u v (joinIdx i j) = u i * v j := by simp [tensorOuterProd]
@[simp] theorem unfoldMat_tensorOuterProd (u : Tensor I) (v : Tensor J) :
    unfoldMat (tensorOuterProd u v) = Matrix.vecMulVec u v := by ext; simp [Matrix.vecMulVec_apply]
@[simp] theorem tensorOuterProd_zero_left (v : Tensor J) : tensorOuterProd (0 : Tensor I) v = 0 :=
  tensor_ext_joinIdx fun _ _ ↦ by simp
@[simp] theorem tensorOuterProd_zero_right (u : Tensor I) : tensorOuterProd u (0 : Tensor J) = 0 :=
  tensor_ext_joinIdx fun _ _ ↦ by simp
theorem tensorOuterProd_add_left (u₁ u₂ : Tensor I) (v : Tensor J) :
    tensorOuterProd (u₁ + u₂) v = tensorOuterProd u₁ v + tensorOuterProd u₂ v :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [add_mul]
theorem tensorOuterProd_add_right (u : Tensor I) (v₁ v₂ : Tensor J) :
    tensorOuterProd u (v₁ + v₂) = tensorOuterProd u v₁ + tensorOuterProd u v₂ :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_add]
theorem tensorOuterProd_smul_left (c : ℝ) (u : Tensor I) (v : Tensor J) :
    tensorOuterProd (c • u) v = c • tensorOuterProd u v :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_assoc]
theorem tensorOuterProd_smul_right (u : Tensor I) (c : ℝ) (v : Tensor J) :
    tensorOuterProd u (c • v) = c • tensorOuterProd u v :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_left_comm]
theorem tensorOuterProd_nonneg {u : Tensor I} {v : Tensor J} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ tensorOuterProd u v := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  intro i j; rw [tensorOuterProd_apply_joinIdx]; exact mul_nonneg (hu i) (hv j)

theorem einsteinProd_eq_sum_tensorOuterProd_multiIdx
    (X : Tensor (Fin.append I J)) (Y : Tensor (Fin.append J L)) :
    einsteinProd X Y = ∑ j : MultiIdx J, tensorOuterProd (rightSlice X j) (leftSlice Y j) :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [Finset.sum_apply]

/-- Rank-`r` sum-of-outer-products decomposition of `X *_1 Y`. -/
theorem einsteinProd_eq_sum_tensorOuterProd {r : ℕ}
    (X : Tensor (Fin.append I ![r])) (Y : Tensor (Fin.append ![r] J)) :
    einsteinProd X Y = ∑ k : Fin r, tensorOuterProd (rightSlice X ((singleIdxEquiv r).symm k))
      (leftSlice Y ((singleIdxEquiv r).symm k)) := by
  rw [einsteinProd_eq_sum_tensorOuterProd_multiIdx, ← (singleIdxEquiv r).symm.sum_comp]

/-- Right `1`-mode Einstein contraction with a matrix `B` equals `lastModeProd` with `Bᵀ`. -/
theorem einsteinProd_matToTensor_eq_lastModeProd_transpose {r s : ℕ}
    (A : Tensor (Fin.append I ![r])) (B : Matrix (Fin r) (Fin s) ℝ) :
    einsteinProd A (matToTensor B) = lastModeProd A Bᵀ := unfoldMat.injective (by simp)
theorem lastModeProd_eq_einsteinProd_matToTensor_transpose {r s : ℕ}
    (A : Tensor (Fin.append I ![r])) (U : Matrix (Fin s) (Fin r) ℝ) :
    lastModeProd A U = einsteinProd A (matToTensor Uᵀ) := by
  rw [einsteinProd_matToTensor_eq_lastModeProd_transpose, Matrix.transpose_transpose]

/-- Left `1`-mode Einstein contraction with a matrix `B` equals `firstModeProd A B`. -/
theorem matToTensor_einsteinProd_eq_firstModeProd {r s : ℕ}
    (B : Matrix (Fin s) (Fin r) ℝ) (A : Tensor (Fin.append ![r] J)) :
    einsteinProd (matToTensor B) A = firstModeProd A B := unfoldMat.injective (by simp)
theorem firstModeProd_eq_matToTensor_einsteinProd {r s : ℕ}
    (A : Tensor (Fin.append ![r] J)) (U : Matrix (Fin s) (Fin r) ℝ) :
    firstModeProd A U = einsteinProd (matToTensor U) A :=
  (matToTensor_einsteinProd_eq_firstModeProd U A).symm

@[simp] theorem einsteinProd_matToTensor {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    einsteinProd (matToTensor A) (matToTensor B) = matToTensor (A * B) :=
  unfoldMat.injective <| by
    ext; simp only [unfoldMat_einsteinProd, unfoldMat_matToTensor, Matrix.mul_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← (singleIdxEquiv m).symm.sum_comp]; simp
end EinsteinAlgebra

/-! ### 4. Special Einstein Tensors, Trace, Inner Product, Frobenius Norm, and Rank -/

section SpecialTensors
variable {N M K : ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {L : Fin K → ℕ}

/-- Einstein transpose `A^T` swapping the left mode block `I` and right mode block `J`. -/
def einsteinTranspose (A : Tensor (Fin.append I J)) : Tensor (Fin.append J I) :=
  fun idx ↦ let p := splitIdxEquiv J I idx; A (joinIdx p.2 p.1)

theorem einsteinTranspose_def (A : Tensor (Fin.append I J)) :
    einsteinTranspose A = fun idx ↦ let p := splitIdxEquiv J I idx; A (joinIdx p.2 p.1) := rfl
@[simp, grind =] theorem einsteinTranspose_apply_joinIdx (A : Tensor (Fin.append I J))
    (j : MultiIdx J) (i : MultiIdx I) :
    einsteinTranspose A (joinIdx j i) = A (joinIdx i j) := by simp [einsteinTranspose]
@[simp] theorem unfoldMat_einsteinTranspose (A : Tensor (Fin.append I J)) :
    unfoldMat (einsteinTranspose A) = (unfoldMat A)ᵀ := by ext; simp
@[simp] theorem einsteinTranspose_einsteinTranspose (A : Tensor (Fin.append I J)) :
    einsteinTranspose (einsteinTranspose A) = A := unfoldMat.injective (by simp)
@[simp] theorem einsteinTranspose_zero : einsteinTranspose (0 : Tensor (Fin.append I J)) = 0 :=
  unfoldMat.injective (by simp)
theorem einsteinTranspose_add (A B : Tensor (Fin.append I J)) :
    einsteinTranspose (A + B) = einsteinTranspose A + einsteinTranspose B :=
  unfoldMat.injective (by simp)
theorem einsteinTranspose_sub (A B : Tensor (Fin.append I J)) :
    einsteinTranspose (A - B) = einsteinTranspose A - einsteinTranspose B :=
  unfoldMat.injective (by simp)
@[simp] theorem einsteinTranspose_smul (c : ℝ) (A : Tensor (Fin.append I J)) :
    einsteinTranspose (c • A) = c • einsteinTranspose A := unfoldMat.injective (by simp)
@[simp] theorem einsteinTranspose_nonneg_iff {A : Tensor (Fin.append I J)} :
    0 ≤ einsteinTranspose A ↔ 0 ≤ A := by
  simp only [← unfoldMat_nonneg_iff, unfoldMat_einsteinTranspose, Matrix.transpose_apply]
  exact forall_comm
@[simp] theorem einsteinTranspose_matToTensor {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    einsteinTranspose (matToTensor M) = matToTensor Mᵀ :=
  tensor_ext_joinIdx fun _ _ ↦ by
    rw [einsteinTranspose_apply_joinIdx, matToTensor_apply_joinIdx, matToTensor_apply_joinIdx]; rfl
@[simp] theorem einsteinTranspose_tensorOuterProd (u : Tensor I) (v : Tensor J) :
    einsteinTranspose (tensorOuterProd u v) = tensorOuterProd v u :=
  tensor_ext_joinIdx fun _ _ ↦ by simp [mul_comm]

/-- The Einstein transpose of an Einstein product reverses the order of the factors:
`(A *_M B)^T = B^T *_M A^T`. -/
theorem einsteinTranspose_einsteinProd (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) : einsteinTranspose (einsteinProd A B) =
      einsteinProd (einsteinTranspose B) (einsteinTranspose A) :=
  unfoldMat.injective (by simp [Matrix.transpose_mul])

/-- Modewise diagonal Einstein tensor: `D (joinIdx i j) = 0` whenever `i` and `j` differ in at
least one of the first `min N M` modes. -/
def IsModeDiagonalTensor (D : Tensor (Fin.append I J)) : Prop :=
  ∀ (i : MultiIdx I) (j : MultiIdx J),
    (∃ k : Fin (min N M), (i (Fin.castLE (Nat.min_le_left N M) k)).1 ≠
      (j (Fin.castLE (Nat.min_le_right N M) k)).1) → D (joinIdx i j) = 0

theorem isModeDiagonalTensor_def (D : Tensor (Fin.append I J)) :
    IsModeDiagonalTensor D = ∀ (i : MultiIdx I) (j : MultiIdx J),
      (∃ k : Fin (min N M), (i (Fin.castLE (Nat.min_le_left N M) k)).1 ≠
        (j (Fin.castLE (Nat.min_le_right N M) k)).1) → D (joinIdx i j) = 0 := rfl
@[simp, grind =] theorem isModeDiagonalTensor_iff {D : Tensor (Fin.append I J)} :
    IsModeDiagonalTensor D ↔ ∀ (i : MultiIdx I) (j : MultiIdx J),
      (∃ k : Fin (min N M), (i (Fin.castLE (Nat.min_le_left N M) k)).1 ≠
        (j (Fin.castLE (Nat.min_le_right N M) k)).1) → D (joinIdx i j) = 0 := Iff.rfl
theorem isModeDiagonalTensor_self_iff {D : Tensor (Fin.append I I)} :
    IsModeDiagonalTensor D ↔ ∀ (i j : MultiIdx I), i ≠ j → D (joinIdx i j) = 0 := by
  rw [isModeDiagonalTensor_iff]; constructor
  · intro hD i j hij; obtain ⟨k, hk⟩ := Function.ne_iff.mp hij
    refine hD i j ⟨Fin.cast (Nat.min_self N).symm k, ?_⟩
    change (i k).1 ≠ (j k).1; exact Fin.val_ne_of_ne hk
  · intro hD i j ⟨k, hk⟩; exact hD i j fun heq ↦ hk (by subst heq; rfl)

/-- Pseudo-diagonal Einstein tensor: `D (joinIdx i j) = 0` whenever the lexicographical positions of
`i` and `j` differ. -/
def IsPseudoDiagonalTensor (D : Tensor (Fin.append I J)) : Prop :=
  ∀ (i : MultiIdx I) (j : MultiIdx J),
    (lexIdxEquiv I i : ℕ) ≠ (lexIdxEquiv J j : ℕ) → D (joinIdx i j) = 0

theorem isPseudoDiagonalTensor_def (D : Tensor (Fin.append I J)) :
    IsPseudoDiagonalTensor D = ∀ (i : MultiIdx I) (j : MultiIdx J),
      (lexIdxEquiv I i : ℕ) ≠ (lexIdxEquiv J j : ℕ) → D (joinIdx i j) = 0 := rfl
@[simp, grind =] theorem isPseudoDiagonalTensor_iff {D : Tensor (Fin.append I J)} :
    IsPseudoDiagonalTensor D ↔ ∀ (i : MultiIdx I) (j : MultiIdx J),
      (lexIdxEquiv I i : ℕ) ≠ (lexIdxEquiv J j : ℕ) → D (joinIdx i j) = 0 := Iff.rfl
theorem isModeDiagonalTensor_self_iff_isPseudoDiagonalTensor {D : Tensor (Fin.append I I)} :
    IsModeDiagonalTensor D ↔ IsPseudoDiagonalTensor D := by
  rw [isModeDiagonalTensor_self_iff, isPseudoDiagonalTensor_iff]
  refine forall₂_congr fun _ _ ↦ imp_congr_left ?_
  rw [ne_eq, ne_eq, Fin.val_inj, (lexIdxEquiv I).apply_eq_iff_eq]

/-- Identity Einstein tensor `I_N` on `Fin.append I I`. -/
def einsteinId (I : Fin N → ℕ) : Tensor (Fin.append I I) :=
  fun idx ↦ let p := splitIdxEquiv I I idx; if p.1 = p.2 then 1 else 0

theorem einsteinId_def (I : Fin N → ℕ) :
    einsteinId I = fun idx ↦ let p := splitIdxEquiv I I idx; if p.1 = p.2 then 1 else 0 := rfl
@[simp, grind =] theorem einsteinId_apply_joinIdx (I : Fin N → ℕ) (i j : MultiIdx I) :
    einsteinId I (joinIdx i j) = if i = j then 1 else 0 := by simp [einsteinId]
@[simp] theorem unfoldMat_einsteinId (I : Fin N → ℕ) : unfoldMat (einsteinId I) = 1 := by
  ext; simp [Matrix.one_apply]
@[simp] theorem einsteinProd_einsteinId (A : Tensor (Fin.append I J)) :
    einsteinProd A (einsteinId J) = A := unfoldMat.injective (by simp)
@[simp] theorem einsteinId_einsteinProd (A : Tensor (Fin.append I J)) :
    einsteinProd (einsteinId I) A = A := unfoldMat.injective (by simp)
@[simp] theorem einsteinTranspose_einsteinId (I : Fin N → ℕ) :
    einsteinTranspose (einsteinId I) = einsteinId I := unfoldMat.injective (by simp)
theorem isModeDiagonalTensor_einsteinId (I : Fin N → ℕ) : IsModeDiagonalTensor (einsteinId I) :=
  isModeDiagonalTensor_self_iff.mpr fun _ _ hij ↦ by simp [hij]
theorem einsteinId_nonneg (I : Fin N → ℕ) : 0 ≤ einsteinId I := by
  rw [tensor_nonneg_iff, forall_multiIdx_append]
  intro i j; rw [einsteinId_apply_joinIdx]; split_ifs <;> norm_num

/-- Orthonormal Einstein tensor `Q` satisfying `Q^T *_N Q = I_N` and `Q *_N Q^T = I_N`. -/
def IsOrthonormalTensor (Q : Tensor (Fin.append I I)) : Prop :=
  einsteinProd (einsteinTranspose Q) Q = einsteinId I ∧
    einsteinProd Q (einsteinTranspose Q) = einsteinId I

theorem isOrthonormalTensor_def (Q : Tensor (Fin.append I I)) : IsOrthonormalTensor Q =
    (einsteinProd (einsteinTranspose Q) Q = einsteinId I ∧
      einsteinProd Q (einsteinTranspose Q) = einsteinId I) := rfl
@[simp, grind =] theorem isOrthonormalTensor_iff {Q : Tensor (Fin.append I I)} :
    IsOrthonormalTensor Q ↔ einsteinProd (einsteinTranspose Q) Q = einsteinId I ∧
      einsteinProd Q (einsteinTranspose Q) = einsteinId I := Iff.rfl
theorem isOrthonormalTensor_iff_unfoldMat {Q : Tensor (Fin.append I I)} :
    IsOrthonormalTensor Q ↔
      (unfoldMat Q)ᵀ * unfoldMat Q = 1 ∧ unfoldMat Q * (unfoldMat Q)ᵀ = 1 := by
  rw [isOrthonormalTensor_iff, ← unfoldMat.injective.eq_iff, ← unfoldMat.injective.eq_iff]; simp
theorem isOrthonormalTensor_einsteinId (I : Fin N → ℕ) : IsOrthonormalTensor (einsteinId I) := by
  simp
theorem isOrthonormalTensor_einsteinTranspose {Q : Tensor (Fin.append I I)}
    (hQ : IsOrthonormalTensor Q) : IsOrthonormalTensor (einsteinTranspose Q) := by
  rcases isOrthonormalTensor_iff.mp hQ with ⟨h1, h2⟩
  exact isOrthonormalTensor_iff.mpr ⟨by simpa using h2, by simpa using h1⟩
theorem isOrthonormalTensor_einsteinProd {Q₁ Q₂ : Tensor (Fin.append I I)}
    (hQ₁ : IsOrthonormalTensor Q₁) (hQ₂ : IsOrthonormalTensor Q₂) :
    IsOrthonormalTensor (einsteinProd Q₁ Q₂) := by
  rw [isOrthonormalTensor_iff_unfoldMat] at hQ₁ hQ₂ ⊢
  rcases hQ₁ with ⟨h1L, h1R⟩; rcases hQ₂ with ⟨h2L, h2R⟩
  exact ⟨by rw [unfoldMat_einsteinProd, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (unfoldMat Q₁)ᵀ, h1L, Matrix.one_mul, h2L],
    by rw [unfoldMat_einsteinProd, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (unfoldMat Q₂), h2R, Matrix.one_mul, h1R]⟩

/-- Invertibility of a square Einstein tensor on `Fin.append I I` under `einsteinProd`. -/
def IsInvertibleTensor (A : Tensor (Fin.append I I)) : Prop :=
  ∃ B : Tensor (Fin.append I I),
    einsteinProd A B = einsteinId I ∧ einsteinProd B A = einsteinId I

theorem isInvertibleTensor_def (A : Tensor (Fin.append I I)) : IsInvertibleTensor A =
    ∃ B : Tensor (Fin.append I I),
      einsteinProd A B = einsteinId I ∧ einsteinProd B A = einsteinId I := rfl
@[simp, grind =] theorem isInvertibleTensor_iff {A : Tensor (Fin.append I I)} :
    IsInvertibleTensor A ↔ ∃ B : Tensor (Fin.append I I),
      einsteinProd A B = einsteinId I ∧ einsteinProd B A = einsteinId I := Iff.rfl

/-- Einstein inverse `A⁻¹` transported from nonsingular matrix inversion on `unfoldMat A`. -/
noncomputable def einsteinInv (A : Tensor (Fin.append I I)) : Tensor (Fin.append I I) :=
  unfoldMat.symm (unfoldMat A)⁻¹

theorem einsteinInv_def (A : Tensor (Fin.append I I)) :
    einsteinInv A = unfoldMat.symm (unfoldMat A)⁻¹ := rfl
@[simp] theorem unfoldMat_einsteinInv (A : Tensor (Fin.append I I)) :
    unfoldMat (einsteinInv A) = (unfoldMat A)⁻¹ := by simp [einsteinInv]
theorem isInvertibleTensor_iff_isUnit_unfoldMat {A : Tensor (Fin.append I I)} :
    IsInvertibleTensor A ↔ IsUnit (unfoldMat A) := by
  constructor
  · rintro ⟨B, hAB, hBA⟩
    exact ⟨⟨unfoldMat A, unfoldMat B, by simpa using congrArg unfoldMat hAB,
      by simpa using congrArg unfoldMat hBA⟩, rfl⟩
  · intro hA; have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
    exact ⟨einsteinInv A, unfoldMat.injective (by simp [Matrix.mul_nonsing_inv _ hdet]),
      unfoldMat.injective (by simp [Matrix.nonsing_inv_mul _ hdet])⟩

theorem einsteinProd_einsteinInv {A : Tensor (Fin.append I I)} (hA : IsInvertibleTensor A) :
    einsteinProd A (einsteinInv A) = einsteinId I := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isInvertibleTensor_iff_isUnit_unfoldMat.mp hA)
  exact unfoldMat.injective (by simp [Matrix.mul_nonsing_inv _ hdet])
theorem einsteinInv_einsteinProd {A : Tensor (Fin.append I I)} (hA : IsInvertibleTensor A) :
    einsteinProd (einsteinInv A) A = einsteinId I := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (isInvertibleTensor_iff_isUnit_unfoldMat.mp hA)
  exact unfoldMat.injective (by simp [Matrix.nonsing_inv_mul _ hdet])
theorem IsOrthonormalTensor.isInvertibleTensor {Q : Tensor (Fin.append I I)}
    (hQ : IsOrthonormalTensor Q) : IsInvertibleTensor Q := ⟨einsteinTranspose Q, hQ.2, hQ.1⟩

/-- Trace of a square Einstein tensor `A : Tensor (Fin.append I I)` summing diagonal entries. -/
def einsteinTrace (A : Tensor (Fin.append I I)) : ℝ := ∑ i : MultiIdx I, A (joinIdx i i)

theorem einsteinTrace_def (A : Tensor (Fin.append I I)) :
    einsteinTrace A = ∑ i : MultiIdx I, A (joinIdx i i) := rfl
@[simp] theorem einsteinTrace_eq_matrix_trace (A : Tensor (Fin.append I I)) :
    einsteinTrace A = Matrix.trace (unfoldMat A) := rfl
theorem einsteinTrace_einsteinProd_comm (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J I)) :
    einsteinTrace (einsteinProd A B) = einsteinTrace (einsteinProd B A) := by
  rw [einsteinTrace_eq_matrix_trace, einsteinTrace_eq_matrix_trace, unfoldMat_einsteinProd,
    unfoldMat_einsteinProd, Matrix.trace_mul_comm]
theorem einsteinTrace_add (A B : Tensor (Fin.append I I)) :
    einsteinTrace (A + B) = einsteinTrace A + einsteinTrace B := by simp
theorem einsteinTrace_smul (c : ℝ) (A : Tensor (Fin.append I I)) :
    einsteinTrace (c • A) = c * einsteinTrace A := by simp
end SpecialTensors

section InnerNormRank
variable {d N M K : ℕ} {D : Fin d → ℕ} {I : Fin N → ℕ} {J : Fin M → ℕ} {L : Fin K → ℕ}

/-- Entrywise Euclidean inner product on `Tensor D`. -/
def tensorInner (A B : Tensor D) : ℝ := ∑ idx : MultiIdx D, A idx * B idx

theorem tensorInner_def (A B : Tensor D) : tensorInner A B = ∑ idx : MultiIdx D, A idx * B idx :=
  rfl

/-- Einstein trace inner product `⟨A, B⟩ = \mathrm{tr}(A^T *_N B)` on `Tensor (Fin.append I J)`. -/
def einsteinInner (A B : Tensor (Fin.append I J)) : ℝ :=
  einsteinTrace (einsteinProd (einsteinTranspose A) B)

theorem einsteinInner_def (A B : Tensor (Fin.append I J)) :
    einsteinInner A B = einsteinTrace (einsteinProd (einsteinTranspose A) B) := rfl
@[simp] theorem einsteinInner_eq_tensorInner (A B : Tensor (Fin.append I J)) :
    einsteinInner A B = tensorInner A B := by
  simp only [einsteinInner_def, einsteinTrace_def, einsteinProd_apply_joinIdx,
    einsteinTranspose_apply_joinIdx, tensorInner_def, sum_multiIdx_append]; exact Finset.sum_comm
/-- Symmetry of the Einstein trace inner product:
`\mathrm{tr}(A^T *_N B) = \mathrm{tr}(B^T *_N A)`. -/
theorem einsteinInner_eq_trace_right (A B : Tensor (Fin.append I J)) :
    einsteinInner A B = einsteinTrace (einsteinProd (einsteinTranspose B) A) := by
  change einsteinInner A B = einsteinInner B A; simp [tensorInner_def, mul_comm]

theorem tensorInner_comm (A B : Tensor D) : tensorInner A B = tensorInner B A := by
  simp [tensorInner_def, mul_comm]
theorem einsteinInner_comm (A B : Tensor (Fin.append I J)) :
    einsteinInner A B = einsteinInner B A := by simp [tensorInner_comm]
@[simp] theorem tensorInner_zero_left (B : Tensor D) : tensorInner 0 B = 0 := by
  simp [tensorInner_def]
@[simp] theorem tensorInner_zero_right (A : Tensor D) : tensorInner A 0 = 0 := by
  simp [tensorInner_def]
theorem tensorInner_add_left (A₁ A₂ B : Tensor D) :
    tensorInner (A₁ + A₂) B = tensorInner A₁ B + tensorInner A₂ B := by
  simp [tensorInner_def, add_mul, Finset.sum_add_distrib]
theorem tensorInner_add_right (A B₁ B₂ : Tensor D) :
    tensorInner A (B₁ + B₂) = tensorInner A B₁ + tensorInner A B₂ := by
  simp [tensorInner_def, mul_add, Finset.sum_add_distrib]
theorem tensorInner_sub_left (A₁ A₂ B : Tensor D) :
    tensorInner (A₁ - A₂) B = tensorInner A₁ B - tensorInner A₂ B := by
  simp [tensorInner_def, sub_mul, Finset.sum_sub_distrib]
theorem tensorInner_sub_right (A B₁ B₂ : Tensor D) :
    tensorInner A (B₁ - B₂) = tensorInner A B₁ - tensorInner A B₂ := by
  simp [tensorInner_def, mul_sub, Finset.sum_sub_distrib]
theorem tensorInner_smul_left (c : ℝ) (A B : Tensor D) :
    tensorInner (c • A) B = c * tensorInner A B := by
  simp [tensorInner_def, mul_assoc, Finset.mul_sum]
theorem tensorInner_smul_right (A : Tensor D) (c : ℝ) (B : Tensor D) :
    tensorInner A (c • B) = c * tensorInner A B := by
  simp [tensorInner_def, mul_left_comm, Finset.mul_sum]
theorem tensorInner_self_nonneg (A : Tensor D) : 0 ≤ tensorInner A A :=
  Finset.sum_nonneg fun idx _ ↦ mul_self_nonneg (A idx)

theorem tensorInner_einsteinProd_left (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L))
    (C : Tensor (Fin.append I L)) :
    tensorInner (einsteinProd A B) C = tensorInner B (einsteinProd (einsteinTranspose A) C) := by
  rw [← einsteinInner_eq_tensorInner, ← einsteinInner_eq_tensorInner, einsteinInner_def,
    einsteinInner_def, einsteinTranspose_einsteinProd, einsteinProd_assoc]
theorem tensorInner_einsteinProd_right (A : Tensor (Fin.append I L)) (B : Tensor (Fin.append I J))
    (C : Tensor (Fin.append J L)) :
    tensorInner A (einsteinProd B C) = tensorInner (einsteinProd A (einsteinTranspose C)) B := by
  rw [← einsteinInner_eq_tensorInner, ← einsteinInner_eq_tensorInner, einsteinInner_def,
    einsteinInner_def, einsteinTranspose_einsteinProd, einsteinTranspose_einsteinTranspose,
    einsteinTrace_einsteinProd_comm, einsteinProd_assoc,
    einsteinTrace_einsteinProd_comm B (einsteinProd C (einsteinTranspose A))]

/-- Bridge identifying `tensorInner` with the `L²` Euclidean inner product on `PiLp 2`. -/
theorem tensorInner_eq_euclidean_inner (A B : Tensor D) :
    tensorInner A B = ⟪WithLp.toLp 2 A, WithLp.toLp 2 B⟫_ℝ := by
  simp [tensorInner_def, PiLp.inner_apply, mul_comm]

/-- Frobenius norm `‖A‖_F = √⟨A, A⟩` of a real tensor `A : Tensor D`. -/
noncomputable def frobNorm (A : Tensor D) : ℝ := Real.sqrt (tensorInner A A)

theorem frobNorm_def (A : Tensor D) : frobNorm A = Real.sqrt (tensorInner A A) := rfl
theorem frobNorm_eq_sqrt_einsteinTrace (A : Tensor (Fin.append I J)) :
    frobNorm A = Real.sqrt (einsteinTrace (einsteinProd (einsteinTranspose A) A)) := by
  rw [frobNorm_def, ← einsteinInner_eq_tensorInner, einsteinInner_def]
/-- Bridge identifying `frobNorm A` with the Euclidean `L²` norm `‖WithLp.toLp 2 A‖`. -/
theorem frobNorm_eq_euclidean_norm (A : Tensor D) : frobNorm A = ‖WithLp.toLp 2 A‖ := by
  rw [frobNorm_def, PiLp.norm_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs, sq]
theorem frobNorm_sq (A : Tensor D) : frobNorm A ^ 2 = ∑ idx : MultiIdx D, (A idx) ^ 2 := by
  rw [frobNorm_def, Real.sq_sqrt (tensorInner_self_nonneg A), tensorInner_def]; simp [sq]
theorem frobNorm_sq_eq_tensorInner (A : Tensor D) : frobNorm A ^ 2 = tensorInner A A :=
  Real.sq_sqrt (tensorInner_self_nonneg A)
theorem frobNorm_nonneg (A : Tensor D) : 0 ≤ frobNorm A := Real.sqrt_nonneg _
@[simp] theorem frobNorm_zero : frobNorm (0 : Tensor D) = 0 := by simp [frobNorm_eq_euclidean_norm]
@[simp] theorem frobNorm_eq_zero_iff {A : Tensor D} : frobNorm A = 0 ↔ A = 0 := by
  rw [frobNorm_eq_euclidean_norm, norm_eq_zero, WithLp.toLp_eq_zero]
@[simp] theorem frobNorm_neg (A : Tensor D) : frobNorm (-A) = frobNorm A := by
  rw [frobNorm_eq_euclidean_norm, frobNorm_eq_euclidean_norm, WithLp.toLp_neg, norm_neg]
theorem frobNorm_smul (c : ℝ) (A : Tensor D) : frobNorm (c • A) = |c| * frobNorm A := by
  rw [frobNorm_eq_euclidean_norm, frobNorm_eq_euclidean_norm,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
theorem frobNorm_sub_comm (A B : Tensor D) : frobNorm (A - B) = frobNorm (B - A) := by
  rw [← frobNorm_neg (A - B), neg_sub]
theorem frobNorm_add_le (A B : Tensor D) : frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  rw [frobNorm_eq_euclidean_norm, frobNorm_eq_euclidean_norm, frobNorm_eq_euclidean_norm,
    WithLp.toLp_add]; exact norm_add_le _ _
theorem abs_tensorInner_le_mul_frobNorm (A B : Tensor D) :
    |tensorInner A B| ≤ frobNorm A * frobNorm B := by
  rw [tensorInner_eq_euclidean_inner, frobNorm_eq_euclidean_norm, frobNorm_eq_euclidean_norm]
  exact abs_real_inner_le_norm _ _
@[simp] theorem frobNorm_einsteinTranspose (A : Tensor (Fin.append I J)) :
    frobNorm (einsteinTranspose A) = frobNorm A := by
  rw [frobNorm_eq_sqrt_einsteinTrace, frobNorm_eq_sqrt_einsteinTrace,
    einsteinTranspose_einsteinTranspose, einsteinTrace_einsteinProd_comm]

/-- Bridge identifying `frobNorm A` with the Frobenius matrix norm of `unfoldMat A`. -/
theorem frobNorm_eq_matrix_frobenius_norm (A : Tensor (Fin.append I J)) :
    frobNorm A = (open scoped Matrix.Norms.Frobenius in ‖unfoldMat A‖) := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, frobNorm_def, tensorInner_def,
    sum_multiIdx_append]
  congr 1; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [unfoldMat_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs, sq]

theorem frobNorm_einsteinProd_le (A : Tensor (Fin.append I J)) (B : Tensor (Fin.append J L)) :
    frobNorm (einsteinProd A B) ≤ frobNorm A * frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_matrix_frobenius_norm, frobNorm_eq_matrix_frobenius_norm,
    frobNorm_eq_matrix_frobenius_norm, unfoldMat_einsteinProd]; exact Matrix.frobenius_norm_mul _ _

/-- Right multiplication by an orthonormal Einstein tensor preserves the Frobenius norm:
`‖A *_M U‖_F = ‖A‖_F`. -/
theorem frobNorm_einsteinProd_of_isOrthonormalTensor (A : Tensor (Fin.append I J))
    {U : Tensor (Fin.append J J)} (hU : IsOrthonormalTensor U) :
    frobNorm (einsteinProd A U) = frobNorm A := by
  rw [frobNorm_eq_sqrt_einsteinTrace, frobNorm_eq_sqrt_einsteinTrace,
    einsteinTranspose_einsteinProd, einsteinTrace_einsteinProd_comm, einsteinProd_assoc,
    ← einsteinProd_assoc U (einsteinTranspose U) (einsteinTranspose A), hU.2,
    einsteinId_einsteinProd, einsteinTrace_einsteinProd_comm]

/-- Left multiplication by an orthonormal Einstein tensor preserves the Frobenius norm:
`‖U *_N A‖_F = ‖A‖_F`. -/
theorem frobNorm_einsteinProd_of_isOrthonormalTensor_left {U : Tensor (Fin.append I I)}
    (hU : IsOrthonormalTensor U) (A : Tensor (Fin.append I J)) :
    frobNorm (einsteinProd U A) = frobNorm A := by
  rw [frobNorm_eq_sqrt_einsteinTrace, frobNorm_eq_sqrt_einsteinTrace,
    einsteinTranspose_einsteinProd, einsteinProd_assoc,
    ← einsteinProd_assoc (einsteinTranspose U) U A, hU.1, einsteinId_einsteinProd]

/-- Einstein rank of a mode-split tensor `A : Tensor (Fin.append I J)`, defined as the matrix rank
of `unfoldMat A`. -/
noncomputable def einsteinRank (A : Tensor (Fin.append I J)) : ℕ := (unfoldMat A).rank

theorem einsteinRank_def (A : Tensor (Fin.append I J)) : einsteinRank A = (unfoldMat A).rank := rfl
theorem einsteinRank_le_min (A : Tensor (Fin.append I J)) :
    einsteinRank A ≤ min (∏ k : Fin N, I k) (∏ k : Fin M, J k) :=
  le_min ((Matrix.rank_le_card_height (unfoldMat A)).trans_eq (card_multiIdx I))
    ((Matrix.rank_le_card_width (unfoldMat A)).trans_eq (card_multiIdx J))
@[simp] theorem einsteinRank_einsteinTranspose (A : Tensor (Fin.append I J)) :
    einsteinRank (einsteinTranspose A) = einsteinRank A := by simp [einsteinRank]
theorem einsteinRank_einsteinProd_le_left (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) : einsteinRank (einsteinProd A B) ≤ einsteinRank A := by
  simpa [einsteinRank] using Matrix.rank_mul_le_left (unfoldMat A) (unfoldMat B)
theorem einsteinRank_einsteinProd_le_right (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) : einsteinRank (einsteinProd A B) ≤ einsteinRank B := by
  simpa [einsteinRank] using Matrix.rank_mul_le_right (unfoldMat A) (unfoldMat B)
theorem einsteinRank_einsteinProd_le_min (A : Tensor (Fin.append I J))
    (B : Tensor (Fin.append J L)) :
    einsteinRank (einsteinProd A B) ≤ min (einsteinRank A) (einsteinRank B) :=
  le_min (einsteinRank_einsteinProd_le_left A B) (einsteinRank_einsteinProd_le_right A B)
@[simp] theorem einsteinRank_zero : einsteinRank (0 : Tensor (Fin.append I J)) = 0 := by
  simp [einsteinRank]
@[simp] theorem einsteinRank_eq_zero_iff {A : Tensor (Fin.append I J)} :
    einsteinRank A = 0 ↔ A = 0 := by
  rw [einsteinRank_def, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  refine ⟨fun h ↦ unfoldMat.injective ?_, fun h ↦ by subst h; simp⟩
  ext i j; classical
  simpa [Matrix.mulVecLin_apply] using congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
@[simp] theorem einsteinRank_einsteinId (I : Fin N → ℕ) :
    einsteinRank (einsteinId I) = ∏ k : Fin N, I k := by simp [einsteinRank]
theorem einsteinRank_tensorOuterProd_le_one (u : Tensor I) (v : Tensor J) :
    einsteinRank (tensorOuterProd u v) ≤ 1 := by
  simpa [einsteinRank] using Matrix.rank_vecMulVec_le u v
theorem einsteinRank_einsteinProd_of_isOrthonormalTensor_left {U : Tensor (Fin.append I I)}
    (hU : IsOrthonormalTensor U) (A : Tensor (Fin.append I J)) :
    einsteinRank (einsteinProd U A) = einsteinRank A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isInvertibleTensor_iff_isUnit_unfoldMat.mp hU.isInvertibleTensor)
  simpa [einsteinRank] using Matrix.rank_mul_eq_right_of_isUnit_det (unfoldMat U) (unfoldMat A) hdet
theorem einsteinRank_einsteinProd_of_isOrthonormalTensor_right (A : Tensor (Fin.append I J))
    {U : Tensor (Fin.append J J)} (hU : IsOrthonormalTensor U) :
    einsteinRank (einsteinProd A U) = einsteinRank A := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (isInvertibleTensor_iff_isUnit_unfoldMat.mp hU.isInvertibleTensor)
  simpa [einsteinRank] using Matrix.rank_mul_eq_left_of_isUnit_det (unfoldMat U) (unfoldMat A) hdet
end InnerNormRank

end Papers.arxiv_2406_11471
