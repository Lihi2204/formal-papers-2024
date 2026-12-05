module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Batselier, "Constructing structured
   tensor priors for Bayesian inverse problems", arXiv:2406.17597 (v1),
   https://arxiv.org/abs/2406.17597. Original paper copyright (c) 2024 Kim Batselier, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.LinearAlgebra.TensorProduct.TuckerOperator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2406_17597.Defs

/-!
# Fixed-Entry, Triangular, and Mode-Sum Constrained Tensors (`arXiv:2406.17597v1`)

This module formalizes Subsections 2.1 and 2.2 together with Applications 7.1 (Examples 7.1 and
7.2) of Kim Batselier, *Constructing structured tensor priors for Bayesian inverse problems*,
`arXiv:2406.17597v1` (`ex_article.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2406_17597.fixedEntryMatrix`,
  `Papers.arxiv_2406_17597.IsLowerTriangularTensor`,
  `Papers.arxiv_2406_17597.IsUpperTriangularTensor`,
  `Papers.arxiv_2406_17597.lowerTriangularConstraintMatrix`,
  `Papers.arxiv_2406_17597.upperTriangularConstraintMatrix`: fixed-entry selection matrices and
  stacked Kronecker constraint matrices for lower- and upper-triangular $D$-way tensors.
* `Papers.arxiv_2406_17597.iteratedModeKronecker`, `Papers.arxiv_2406_17597.modeSumFactor`,
  `Papers.arxiv_2406_17597.onesNullBasis`, `Papers.arxiv_2406_17597.lastModeSumNullMatrix`:
  reverse-ordered mode Kronecker products
  $\boldsymbol{A}_D \otimes \cdots \otimes \boldsymbol{A}_1$,
  $n$-mode sum contractions, and explicit block-nullspace sampling for prescribed last-mode sums.

## Source correspondence

* Subsection 2.1 (`\label{def:triangulartensor}`, `ex_article.tex:196-236`) & Example 7.1
  (`ex_article.tex:815-838`):
  `fixedEntryMatrix`, `isConstrainedTensor_fixedEntryMatrix_iff`, `IsLowerTriangularTensor`,
  `IsUpperTriangularTensor`, `card_strictLowerPair`, `card_strictUpperPair`,
  `lowerPairSelectMatrix`, `upperPairSelectMatrix`, `lowerTriangularConstraintMatrix`,
  `upperTriangularConstraintMatrix`, `card_lowerTriangularRowIdx`, `card_upperTriangularRowIdx`,
  `isConstrainedTensor_lowerTriangularConstraintMatrix_iff`,
  `isConstrainedTensor_upperTriangularConstraintMatrix_iff`,
  `dim_lowerTriangularConstraintMatrix_three_three`, `lowerTriangularBlockRow_three_three_zero`,
  `lowerTriangularBlockRow_three_three_one`, `card_strictLowerMultiIndices_three_three`,
  `strictLowerBothBlocks_three_three_iff`.
* Subsection 2.2 (`\label{lem:constantsum}`, `ex_article.tex:249-285`) & Example 7.2
  (`ex_article.tex:839-867`): `iteratedModeKronecker`, `iteratedModeKronecker_mulVec_tensorVec`,
  `modeSumDim`, `modeSumFactor`, `multilinearContract_modeSumFactor_apply`,
  `multilinearContract_modeSumFactor_eq_iff`, `isConstrainedTensor_modeSumFactor_iff`,
  `iteratedModeKronecker_two_by_three_rowSum`, `rowSum_two_by_three_iff`, `onesNullBasis`,
  `lastModeSumMatrix`, `lastModeSumNullMatrix`, `lastModeSumNullMatrix_mulVec_zero`,
  `lastModeSumNullMatrix_mulVec_succ`, `injective_mulVecLin_lastModeSumNullMatrix`,
  `range_lastModeSumNullMatrix_eq_ker`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2406_17597

open Matrix
open scoped BigOperators Kronecker

/-! ### 1. Tensors with fixed entries and triangular tensors -/

/-- Canonical-basis selection matrix whose `i`-th row selects entry `idx i`. -/
def fixedEntryMatrix {D I : ℕ} (J : Fin D → ℕ) (idx : Fin I → ((d : Fin D) → Fin (J d))) :
    Matrix (Fin I) (Fin (∏ d, J d)) ℝ :=
  Matrix.of fun i ↦ Pi.single (multiIndexEquiv J (idx i)) 1

@[simp, grind =]
theorem fixedEntryMatrix_apply {D I : ℕ} (J : Fin D → ℕ)
    (idx : Fin I → ((d : Fin D) → Fin (J d))) (i : Fin I) (p : Fin (∏ d, J d)) :
    fixedEntryMatrix J idx i p =
      (Pi.single (multiIndexEquiv J (idx i)) (1 : ℝ) : Fin (∏ d, J d) → ℝ) p := by rfl

/-- Multiplying `fixedEntryMatrix J idx` by `tensorVec J W` extracts `fun i ↦ W (idx i)`. -/
@[simp, grind =]
theorem fixedEntryMatrix_mulVec_tensorVec {D I : ℕ} (J : Fin D → ℕ)
    (idx : Fin I → ((d : Fin D) → Fin (J d))) (W : TensorArray J) :
    fixedEntryMatrix J idx *ᵥ tensorVec J W = fun i ↦ W (idx i) := by
  ext i; simp only [Matrix.mulVec, dotProduct, fixedEntryMatrix_apply]
  rw [Finset.sum_eq_single (multiIndexEquiv J (idx i))
    (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, zero_mul])
    (fun hm ↦ False.elim (hm (Finset.mem_univ _))),
    Pi.single_eq_same, one_mul, tensorVec_multiIndexEquiv]

/-- `W` is `(fixedEntryMatrix J idx, b)`-constrained iff `W (idx i) = b i` for all `i`. -/
theorem isConstrainedTensor_fixedEntryMatrix_iff {D I : ℕ} (J : Fin D → ℕ)
    (idx : Fin I → ((d : Fin D) → Fin (J d))) (b : Fin I → ℝ) (W : TensorArray J) :
    IsConstrainedTensor J (fixedEntryMatrix J idx) b W ↔ ∀ i : Fin I, W (idx i) = b i := by
  rw [isConstrainedTensor_iff, fixedEntryMatrix_mulVec_tensorVec, funext_iff]

/-- A $D$-way tensor `W` is lower triangular if `W j = 0` whenever `j_d < j_{d+1}`. -/
def IsLowerTriangularTensor {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) : Prop :=
  ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
    (j d : ℕ) < (j ⟨d.1 + 1, hd⟩ : ℕ) → W j = 0

theorem isLowerTriangularTensor_def {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) :
    IsLowerTriangularTensor W ↔ ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
      (j d : ℕ) < (j ⟨d.1 + 1, hd⟩ : ℕ) → W j = 0 := by rfl

@[simp, grind =]
theorem isLowerTriangularTensor_iff {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J} :
    IsLowerTriangularTensor W ↔ ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
      (j d : ℕ) < (j ⟨d.1 + 1, hd⟩ : ℕ) → W j = 0 := by rfl

/-- A $D$-way tensor `W` is upper triangular if `W j = 0` whenever `j_{d+1} < j_d`. -/
def IsUpperTriangularTensor {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) : Prop :=
  ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
    (j ⟨d.1 + 1, hd⟩ : ℕ) < (j d : ℕ) → W j = 0

theorem isUpperTriangularTensor_def {D : ℕ} {J : Fin D → ℕ} (W : TensorArray J) :
    IsUpperTriangularTensor W ↔ ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
      (j ⟨d.1 + 1, hd⟩ : ℕ) < (j d : ℕ) → W j = 0 := by rfl

@[simp, grind =]
theorem isUpperTriangularTensor_iff {D : ℕ} {J : Fin D → ℕ} {W : TensorArray J} :
    IsUpperTriangularTensor W ↔ ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : (k : Fin D) → Fin (J k)),
      (j ⟨d.1 + 1, hd⟩ : ℕ) < (j d : ℕ) → W j = 0 := by rfl

/-- For `D = 2`, `IsLowerTriangularTensor W` reduces to `(j 0 : ℕ) < (j 1 : ℕ) → W j = 0`. -/
theorem isLowerTriangularTensor_two_iff {J : Fin 2 → ℕ} (W : TensorArray J) :
    IsLowerTriangularTensor W ↔
      ∀ j : (k : Fin 2) → Fin (J k), (j 0 : ℕ) < (j 1 : ℕ) → W j = 0 :=
  ⟨fun h j hj ↦ h 0 (by decide) j hj,
   fun h d _ j hj ↦ by obtain rfl : d = 0 := Fin.ext (by omega); exact h j hj⟩

/-- For `D = 2`, `IsUpperTriangularTensor W` reduces to `(j 1 : ℕ) < (j 0 : ℕ) → W j = 0`. -/
theorem isUpperTriangularTensor_two_iff {J : Fin 2 → ℕ} (W : TensorArray J) :
    IsUpperTriangularTensor W ↔
      ∀ j : (k : Fin 2) → Fin (J k), (j 1 : ℕ) < (j 0 : ℕ) → W j = 0 :=
  ⟨fun h j hj ↦ h 0 (by decide) j hj,
   fun h d _ j hj ↦ by obtain rfl : d = 0 := Fin.ext (by omega); exact h j hj⟩

/-- Subtype of strictly increasing index pairs `(a, b) : Fin J × Fin J` with `a < b`. -/
abbrev StrictLowerPair (J : ℕ) : Type := {p : Fin J × Fin J // p.1 < p.2}

/-- Subtype of strictly decreasing index pairs `(a, b) : Fin J × Fin J` with `b < a`. -/
abbrev StrictUpperPair (J : ℕ) : Type := {p : Fin J × Fin J // p.2 < p.1}

private def strictPairSwapEquiv (J : ℕ) : StrictLowerPair J ≃ StrictUpperPair J :=
  ⟨fun p ↦ ⟨p.1.swap, p.2⟩, fun p ↦ ⟨p.1.swap, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- There are `J * (J - 1) / 2` strictly increasing index pairs in `Fin J × Fin J`. -/
theorem card_strictLowerPair (J : ℕ) :
    Fintype.card (StrictLowerPair J) = J * (J - 1) / 2 := by
  have hsum : ∀ n : ℕ, (∑ b : Fin n, b.1) = n * (n - 1) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc] at ih ⊢
      rcases m with _ | m'; · simp
      obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (m' + 1)
      have hk' : (m' + 1) * m' = k + k := hk
      rw [ih, show (m' + 1) * (m' + 1 - 1) / 2 = k by omega,
        show (m' + 2) * (m' + 2 - 1) = 2 * (k + (m' + 1)) by
          change (m' + 2) * (m' + 1) = 2 * (k + (m' + 1)); nlinarith,
        Nat.mul_div_right _ (by decide)]
  have e : StrictLowerPair J ≃ Σ b : Fin J, Fin b.1 :=
    ⟨fun p ↦ ⟨p.1.2, ⟨p.1.1.1, p.2⟩⟩, fun q ↦ ⟨(⟨q.2.1, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]; simpa [Fintype.card_fin] using hsum J

/-- There are `J * (J - 1) / 2` strictly decreasing index pairs in `Fin J × Fin J`. -/
theorem card_strictUpperPair (J : ℕ) :
    Fintype.card (StrictUpperPair J) = J * (J - 1) / 2 := by
  rw [Fintype.card_congr (strictPairSwapEquiv J).symm, card_strictLowerPair]

private lemma prod_const_fin (D J : ℕ) : (∏ _ : Fin D, J) = J ^ D := by simp

private def uniformIndexEquiv (D J : ℕ) : (Fin D → Fin J) ≃ Fin (J ^ D) :=
  (multiIndexEquiv (fun _ : Fin D ↦ J)).trans (finCongr (prod_const_fin D J))

private lemma val_uniformIndexEquiv (D J : ℕ) (j : Fin D → Fin J) :
    (uniformIndexEquiv D J j : ℕ) = ∑ d : Fin D, (j d : ℕ) * J ^ d.1 := by
  rw [uniformIndexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, val_multiIndexEquiv]
  simp

/-- The `(J * (J - 1) / 2) × J^2` selection matrix `L` for strictly increasing index pairs. -/
def lowerPairSelectMatrix (J : ℕ) : Matrix (StrictLowerPair J) (Fin (J ^ 2)) ℝ :=
  Matrix.of fun p ↦ Pi.single (uniformIndexEquiv 2 J ![p.1.1, p.1.2]) 1

@[simp, grind =]
theorem lowerPairSelectMatrix_apply (J : ℕ) (p : StrictLowerPair J) (c : Fin (J ^ 2)) :
    lowerPairSelectMatrix J p c =
      (Pi.single (Fin.cast (by simp) (multiIndexEquiv (fun _ : Fin 2 ↦ J) ![p.1.1, p.1.2]))
        (1 : ℝ) : Fin (J ^ 2) → ℝ) c := by rfl

/-- The `(J * (J - 1) / 2) × J^2` selection matrix for strictly decreasing index pairs. -/
def upperPairSelectMatrix (J : ℕ) : Matrix (StrictUpperPair J) (Fin (J ^ 2)) ℝ :=
  Matrix.of fun p ↦ Pi.single (uniformIndexEquiv 2 J ![p.1.1, p.1.2]) 1

@[simp, grind =]
theorem upperPairSelectMatrix_apply (J : ℕ) (p : StrictUpperPair J) (c : Fin (J ^ 2)) :
    upperPairSelectMatrix J p c =
      (Pi.single (Fin.cast (by simp) (multiIndexEquiv (fun _ : Fin 2 ↦ J) ![p.1.1, p.1.2]))
        (1 : ℝ) : Fin (J ^ 2) → ℝ) c := by rfl

private lemma pow_split_consec {D : ℕ} (J : ℕ) (s : Fin (D - 1)) :
    (J ^ (D - 2 - s.1) * J ^ 2) * J ^ s.1 = ∏ _ : Fin D, J := by
  rw [prod_const_fin, ← pow_add, ← pow_add]; congr 1; omega

/-- Column equivalence identifying the three-factor Kronecker column index with flat
column-major indices `Fin (∏ _ : Fin D, J)`. -/
def triangularColEquiv {D : ℕ} (J : ℕ) (s : Fin (D - 1)) :
    ((Fin (J ^ (D - 2 - s.1)) × Fin (J ^ 2)) × Fin (J ^ s.1)) ≃ Fin (∏ _ : Fin D, J) :=
  ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (J ^ s.1)))).trans finProdFinEquiv).trans
    (finCongr (pow_split_consec J s))

/-- Row index type of block `s` of the lower-triangular Kronecker constraint matrix. -/
abbrev LowerBlockRowIdx (D J : ℕ) (s : Fin (D - 1)) : Type :=
  (Fin (J ^ (D - 2 - s.1)) × StrictLowerPair J) × Fin (J ^ s.1)

/-- Row index type of block `s` of the upper-triangular Kronecker constraint matrix. -/
abbrev UpperBlockRowIdx (D J : ℕ) (s : Fin (D - 1)) : Type :=
  (Fin (J ^ (D - 2 - s.1)) × StrictUpperPair J) × Fin (J ^ s.1)

private def pairBlockRow {D J : ℕ} (P : Fin J × Fin J → Prop) (s : Fin (D - 1)) :
    Matrix ((Fin (J ^ (D - 2 - s.1)) × {p : Fin J × Fin J // P p}) × Fin (J ^ s.1))
      (Fin (∏ _ : Fin D, J)) ℝ :=
  (((1 : Matrix (Fin (J ^ (D - 2 - s.1))) (Fin (J ^ (D - 2 - s.1))) ℝ) ⊗ₖ
      Matrix.of fun q : {p : Fin J × Fin J // P p} ↦
        Pi.single (uniformIndexEquiv 2 J ![q.1.1, q.1.2]) (1 : ℝ)) ⊗ₖ
    (1 : Matrix (Fin (J ^ s.1)) (Fin (J ^ s.1)) ℝ)).submatrix id (triangularColEquiv J s).symm

/-- Block row `s` (`I_{J^{D-2-s}} ⊗ L ⊗ I_{J^s}`) of the lower-triangular constraint matrix. -/
def lowerTriangularBlockRow (D J : ℕ) (s : Fin (D - 1)) :
    Matrix (LowerBlockRowIdx D J s) (Fin (∏ _ : Fin D, J)) ℝ :=
  pairBlockRow (fun p ↦ p.1 < p.2) s

theorem lowerTriangularBlockRow_def (D J : ℕ) (s : Fin (D - 1)) :
    lowerTriangularBlockRow D J s =
      (((1 : Matrix (Fin (J ^ (D - 2 - s.1))) (Fin (J ^ (D - 2 - s.1))) ℝ) ⊗ₖ
          lowerPairSelectMatrix J) ⊗ₖ
        (1 : Matrix (Fin (J ^ s.1)) (Fin (J ^ s.1)) ℝ)).submatrix id
          (triangularColEquiv J s).symm := by rfl

/-- Block row `s` (`I_{J^{D-2-s}} ⊗ U ⊗ I_{J^s}`) of the upper-triangular constraint matrix. -/
def upperTriangularBlockRow (D J : ℕ) (s : Fin (D - 1)) :
    Matrix (UpperBlockRowIdx D J s) (Fin (∏ _ : Fin D, J)) ℝ :=
  pairBlockRow (fun p ↦ p.2 < p.1) s

theorem upperTriangularBlockRow_def (D J : ℕ) (s : Fin (D - 1)) :
    upperTriangularBlockRow D J s =
      (((1 : Matrix (Fin (J ^ (D - 2 - s.1))) (Fin (J ^ (D - 2 - s.1))) ℝ) ⊗ₖ
          upperPairSelectMatrix J) ⊗ₖ
        (1 : Matrix (Fin (J ^ s.1)) (Fin (J ^ s.1)) ℝ)).submatrix id
          (triangularColEquiv J s).symm := by rfl

/-- Total row index type stacking the `D - 1` lower-triangular Kronecker block rows. -/
abbrev LowerTriangularRowIdx (D J : ℕ) : Type := Σ s : Fin (D - 1), LowerBlockRowIdx D J s

/-- Total row index type stacking the `D - 1` upper-triangular Kronecker block rows. -/
abbrev UpperTriangularRowIdx (D J : ℕ) : Type := Σ s : Fin (D - 1), UpperBlockRowIdx D J s

/-- Stacked `(D - 1)`-block Kronecker constraint matrix for lower-triangular cubical tensors. -/
def lowerTriangularConstraintMatrix (D J : ℕ) :
    Matrix (LowerTriangularRowIdx D J) (Fin (∏ _ : Fin D, J)) ℝ :=
  Matrix.of fun r c ↦ lowerTriangularBlockRow D J r.1 r.2 c

@[simp, grind =]
theorem lowerTriangularConstraintMatrix_apply (D J : ℕ)
    (r : LowerTriangularRowIdx D J) (c : Fin (∏ _ : Fin D, J)) :
    lowerTriangularConstraintMatrix D J r c = lowerTriangularBlockRow D J r.1 r.2 c := by rfl

/-- Stacked `(D - 1)`-block Kronecker constraint matrix for upper-triangular cubical tensors. -/
def upperTriangularConstraintMatrix (D J : ℕ) :
    Matrix (UpperTriangularRowIdx D J) (Fin (∏ _ : Fin D, J)) ℝ :=
  Matrix.of fun r c ↦ upperTriangularBlockRow D J r.1 r.2 c

@[simp, grind =]
theorem upperTriangularConstraintMatrix_apply (D J : ℕ)
    (r : UpperTriangularRowIdx D J) (c : Fin (∏ _ : Fin D, J)) :
    upperTriangularConstraintMatrix D J r c = upperTriangularBlockRow D J r.1 r.2 c := by rfl

/-- `lowerTriangularConstraintMatrix D J` has `(D - 1) * (J - 1) * J ^ (D - 1) / 2` rows. -/
theorem card_lowerTriangularRowIdx (D J : ℕ) :
    Fintype.card (LowerTriangularRowIdx D J) = (D - 1) * (J - 1) * J ^ (D - 1) / 2 := by
  rw [Fintype.card_sigma]
  rcases le_or_gt 2 D with hD | hD
  · rcases eq_or_lt_of_le (Nat.zero_le J) with rfl | hJ
    · simp [LowerBlockRowIdx, zero_pow (by omega : D - 1 ≠ 0)]
    · obtain ⟨k, hk⟩ := Nat.even_mul_pred_self J
      have hblock (s : Fin (D - 1)) :
          Fintype.card (LowerBlockRowIdx D J s) = k * J ^ (D - 2) := by
        simp only [LowerBlockRowIdx, Fintype.card_prod, Fintype.card_fin, card_strictLowerPair,
          show J * (J - 1) / 2 = k by omega]
        rw [show (J ^ (D - 2 - s.1) * k) * J ^ s.1 = k * (J ^ (D - 2 - s.1) * J ^ s.1) by ring,
          ← pow_add, show D - 2 - s.1 + s.1 = D - 2 by omega]
      simp_rw [hblock, Finset.sum_const, Finset.card_fin, smul_eq_mul]
      have hpow : J ^ (D - 1) = J * J ^ (D - 2) := by
        conv_lhs => rw [show D - 1 = (D - 2) + 1 by omega, pow_succ']
      rw [show (D - 1) * (J - 1) * J ^ (D - 1) = 2 * ((D - 1) * (k * J ^ (D - 2))) by
        rw [hpow, show (D - 1) * (J - 1) * (J * J ^ (D - 2)) =
          (D - 1) * ((J * (J - 1)) * J ^ (D - 2)) by ring, hk]; ring,
        Nat.mul_div_right _ (by decide)]
  · simp [show D - 1 = 0 by omega]

/-- `upperTriangularConstraintMatrix D J` has `(D - 1) * (J - 1) * J ^ (D - 1) / 2` rows. -/
theorem card_upperTriangularRowIdx (D J : ℕ) :
    Fintype.card (UpperTriangularRowIdx D J) = (D - 1) * (J - 1) * J ^ (D - 1) / 2 := by
  let e : UpperTriangularRowIdx D J ≃ LowerTriangularRowIdx D J :=
    Equiv.sigmaCongrRight fun _ ↦ Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (strictPairSwapEquiv J).symm) (Equiv.refl _)
  rw [Fintype.card_congr e, card_lowerTriangularRowIdx]

private lemma val_uniformIndexEquiv_split (a b J : ℕ) (j : Fin (a + b) → Fin J) :
    (uniformIndexEquiv (a + b) J j : ℕ) =
      (uniformIndexEquiv a J (fun k ↦ j (Fin.castAdd b k)) : ℕ) +
        J ^ a * (uniformIndexEquiv b J (fun k ↦ j (Fin.natAdd a k)) : ℕ) := by
  simp only [val_uniformIndexEquiv, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd,
    Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring

private def assembleConsecModes {D J : ℕ} (s : Fin (D - 1))
    (uHigh : Fin (D - 2 - s.1) → Fin J) (a b : Fin J) (uLow : Fin s.1 → Fin J) (d : Fin D) :
    Fin J :=
  if h1 : d.1 < s.1 then uLow ⟨d.1, h1⟩ else if h2 : d.1 = s.1 then a
  else if h3 : d.1 = s.1 + 1 then b else uHigh ⟨d.1 - (s.1 + 2), by omega⟩

private lemma triangularColEquiv_assembleConsecModes {D J : ℕ} (s : Fin (D - 1))
    (uHigh : Fin (D - 2 - s.1) → Fin J) (a b : Fin J) (uLow : Fin s.1 → Fin J) :
    triangularColEquiv J s
        ((uniformIndexEquiv (D - 2 - s.1) J uHigh, uniformIndexEquiv 2 J ![a, b]),
          uniformIndexEquiv s.1 J uLow) =
      multiIndexEquiv (fun _ : Fin D ↦ J) (assembleConsecModes s uHigh a b uLow) := by
  ext; simp only [triangularColEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, finCongr_apply,
    Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Prod.map_apply, Equiv.refl_apply]
  let j := assembleConsecModes s uHigh a b uLow
  have hD : (s.1 + 2) + (D - 2 - s.1) = D := by omega
  let j' : Fin ((s.1 + 2) + (D - 2 - s.1)) → Fin J := j ∘ Fin.cast hD
  have htot : (multiIndexEquiv (fun _ : Fin D ↦ J) j : ℕ) =
      (uniformIndexEquiv ((s.1 + 2) + (D - 2 - s.1)) J j' : ℕ) := by
    simp only [val_uniformIndexEquiv, val_multiIndexEquiv, prod_const_fin]
    exact Fintype.sum_equiv (finCongr hD.symm) _ _ fun _ ↦ rfl
  rw [htot, val_uniformIndexEquiv_split (s.1 + 2) (D - 2 - s.1) J j',
    val_uniformIndexEquiv_split s.1 2 J,
    show (fun k : Fin s.1 ↦ j' (Fin.castAdd (D - 2 - s.1) (Fin.castAdd 2 k))) = uLow by
      ext k; simp [j', j, assembleConsecModes, k.2],
    show (fun k : Fin 2 ↦ j' (Fin.castAdd (D - 2 - s.1) (Fin.natAdd s.1 k))) = ![a, b] by
      ext k; fin_cases k <;> simp [j', j, assembleConsecModes, show ¬ s.1 + 1 < s.1 by omega],
    show (fun k : Fin (D - 2 - s.1) ↦ j' (Fin.natAdd (s.1 + 2) k)) = uHigh by
      ext k; simp [j', j, assembleConsecModes, show ¬ s.1 + 2 + k.1 < s.1 by omega,
        show s.1 + 2 + k.1 ≠ s.1 by omega, show s.1 + 2 + k.1 ≠ s.1 + 1 by omega],
    pow_add]; ring

private lemma pairBlockRow_mulVec_tensorVec {D J : ℕ} {P : Fin J × Fin J → Prop}
    (s : Fin (D - 1)) (W : UniformTensor D J) (uHigh : Fin (D - 2 - s.1) → Fin J)
    (p : {p : Fin J × Fin J // P p}) (uLow : Fin s.1 → Fin J) :
    (pairBlockRow P s *ᵥ tensorVec (fun _ : Fin D ↦ J) W)
        ((uniformIndexEquiv (D - 2 - s.1) J uHigh, p), uniformIndexEquiv s.1 J uLow) =
      W (assembleConsecModes s uHigh p.1.1 p.1.2 uLow) := by
  classical
  let c₀ := triangularColEquiv J s
    ((uniformIndexEquiv (D - 2 - s.1) J uHigh, uniformIndexEquiv 2 J ![p.1.1, p.1.2]),
      uniformIndexEquiv s.1 J uLow)
  simp only [pairBlockRow, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_eq_single c₀]
  · rw [(triangularColEquiv J s).symm_apply_apply]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, Matrix.of_apply,
      Pi.single_eq_same, c₀, triangularColEquiv_assembleConsecModes, tensorVec_multiIndexEquiv]
    ring
  · intro c _ hc
    set q := (triangularColEquiv J s).symm c with hq
    have hq_ne : q ≠ ((uniformIndexEquiv (D - 2 - s.1) J uHigh,
        uniformIndexEquiv 2 J ![p.1.1, p.1.2]), uniformIndexEquiv s.1 J uLow) := fun heq ↦
      hc ((triangularColEquiv J s).symm.injective
        ((hq.symm.trans heq).trans ((triangularColEquiv J s).symm_apply_apply _).symm))
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases h1 : uniformIndexEquiv (D - 2 - s.1) J uHigh = q.1.1
    · by_cases h2 : q.1.2 = uniformIndexEquiv 2 J ![p.1.1, p.1.2]
      · simp [show uniformIndexEquiv s.1 J uLow ≠ q.2 from fun h3 ↦ by
          rcases q with ⟨⟨_, _⟩, _⟩; simp only at h1 h2 h3; exact hq_ne (by rw [h1, h2, h3])]
      · simp [Pi.single_eq_of_ne h2]
    · simp [h1]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ c₀))

private lemma stackedPairConstraint_iff {D J : ℕ} {P : Fin J × Fin J → Prop}
    (W : UniformTensor D J) :
    (Matrix.of (fun (r : Σ s : Fin (D - 1),
        (Fin (J ^ (D - 2 - s.1)) × {p : Fin J × Fin J // P p}) × Fin (J ^ s.1)) c ↦
      pairBlockRow P r.1 r.2 c) *ᵥ tensorVec (fun _ : Fin D ↦ J) W = 0) ↔
      ∀ (d : Fin D) (hd : d.1 + 1 < D) (j : Fin D → Fin J),
        P (j d, j ⟨d.1 + 1, hd⟩) → W j = 0 := by
  refine ⟨fun h d hd j hp ↦ ?_, fun h ↦ ?_⟩
  · let s : Fin (D - 1) := ⟨d.1, by omega⟩
    let uHigh : Fin (D - 2 - s.1) → Fin J := fun k ↦ j ⟨s.1 + 2 + k.1, by omega⟩
    let uLow : Fin s.1 → Fin J := fun k ↦ j ⟨k.1, by omega⟩
    let p : {p : Fin J × Fin J // P p} := ⟨(j d, j ⟨d.1 + 1, hd⟩), hp⟩
    have hrow : (pairBlockRow P s *ᵥ tensorVec (fun _ : Fin D ↦ J) W)
        ((uniformIndexEquiv (D - 2 - s.1) J uHigh, p), uniformIndexEquiv s.1 J uLow) = 0 :=
      congr_fun h ⟨s, ((uniformIndexEquiv (D - 2 - s.1) J uHigh, p),
        uniformIndexEquiv s.1 J uLow)⟩
    rw [pairBlockRow_mulVec_tensorVec, show assembleConsecModes s uHigh p.1.1 p.1.2 uLow = j by
      funext m; simp only [assembleConsecModes, uLow, uHigh, p, s]
      split_ifs with h1 h2 h3 <;>
        first | rfl | exact congr_arg j (Fin.ext (by (try dsimp); omega))] at hrow
    exact hrow
  · ext ⟨s, ⟨hIdx, p⟩, lIdx⟩
    obtain ⟨uHigh, rfl⟩ := (uniformIndexEquiv (D - 2 - s.1) J).surjective hIdx
    obtain ⟨uLow, rfl⟩ := (uniformIndexEquiv s.1 J).surjective lIdx
    change (pairBlockRow P s *ᵥ tensorVec (fun _ : Fin D ↦ J) W)
      ((uniformIndexEquiv (D - 2 - s.1) J uHigh, p), uniformIndexEquiv s.1 J uLow) = 0
    rw [pairBlockRow_mulVec_tensorVec]
    let d : Fin D := ⟨s.1, by omega⟩
    have hd : d.1 + 1 < D := by simp [d]; omega
    let j := assembleConsecModes s uHigh p.1.1 p.1.2 uLow
    refine h d hd j ?_
    rw [show j d = p.1.1 by simp [j, d, assembleConsecModes],
      show j ⟨d.1 + 1, hd⟩ = p.1.2 by
        simp [j, d, assembleConsecModes, show ¬ s.1 + 1 < s.1 by omega]]
    exact p.2

/-- A cubical $D$-way tensor `W` is `(lowerTriangularConstraintMatrix D J, 0)`-constrained
iff `W` is lower triangular. -/
theorem isConstrainedTensor_lowerTriangularConstraintMatrix_iff {D J : ℕ}
    (W : UniformTensor D J) :
    IsConstrainedTensor (fun _ : Fin D ↦ J) (lowerTriangularConstraintMatrix D J) 0 W ↔
      IsLowerTriangularTensor W :=
  isConstrainedTensor_iff.trans <| (stackedPairConstraint_iff (P := fun p ↦ p.1 < p.2) W).trans
    isLowerTriangularTensor_iff.symm

/-- A cubical $D$-way tensor `W` is `(upperTriangularConstraintMatrix D J, 0)`-constrained
iff `W` is upper triangular. -/
theorem isConstrainedTensor_upperTriangularConstraintMatrix_iff {D J : ℕ}
    (W : UniformTensor D J) :
    IsConstrainedTensor (fun _ : Fin D ↦ J) (upperTriangularConstraintMatrix D J) 0 W ↔
      IsUpperTriangularTensor W :=
  isConstrainedTensor_iff.trans <| (stackedPairConstraint_iff (P := fun p ↦ p.2 < p.1) W).trans
    isUpperTriangularTensor_iff.symm

/-- For $3 \times 3 \times 3$ lower-triangular tensors, the constraint matrix is `18 × 27`. -/
theorem dim_lowerTriangularConstraintMatrix_three_three :
    Fintype.card (LowerTriangularRowIdx 3 3) = 18 ∧
      Fintype.card (Fin (∏ _ : Fin 3, 3)) = 27 := by rw [card_lowerTriangularRowIdx]; decide

/-- For `D = 3, J = 3`, block row `0` equals `I_3 ⊗ L` along `triangularColEquiv`. -/
theorem lowerTriangularBlockRow_three_three_zero (i : Fin 3) (p : StrictLowerPair 3)
    (c : Fin 3 × Fin 9) :
    lowerTriangularBlockRow 3 3 0 ((i, p), 0) (triangularColEquiv 3 0 ((c.1, c.2), 0)) =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ lowerPairSelectMatrix 3) (i, p) c := by
  simp [lowerTriangularBlockRow_def]

/-- For `D = 3, J = 3`, block row `1` equals `L ⊗ I_3` along `triangularColEquiv`. -/
theorem lowerTriangularBlockRow_three_three_one (p : StrictLowerPair 3) (i : Fin 3)
    (c : Fin 9 × Fin 3) :
    lowerTriangularBlockRow 3 3 1 ((0, p), i) (triangularColEquiv 3 1 ((0, c.1), c.2)) =
      (lowerPairSelectMatrix 3 ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (p, i) c := by
  simp [lowerTriangularBlockRow_def]

/-- Exactly `17` multi-indices `j : Fin 3 → Fin 3` satisfy `j 0 < j 1 ∨ j 1 < j 2`. -/
theorem card_strictLowerMultiIndices_three_three :
    (Finset.univ.filter fun j : Fin 3 → Fin 3 ↦ j 0 < j 1 ∨ j 1 < j 2).card = 17 := by decide

/-- On `Fin 3 → Fin 3`, `![0, 1, 2]` is the unique index selected by both block rows. -/
theorem strictLowerBothBlocks_three_three_iff (j : Fin 3 → Fin 3) :
    (j 0 < j 1 ∧ j 1 < j 2) ↔ j = ![0, 1, 2] :=
  ⟨fun ⟨_, _⟩ ↦ by ext d; fin_cases d <;> simp <;> omega, fun h ↦ by subst h; decide⟩

/-! ### 2. Known sum of entries and reverse-ordered Kronecker products -/

/-- Equivalence splitting flat column-major indices into the last mode and initial modes. -/
def prodCastEquiv {d : ℕ} (M : Fin (d + 1) → ℕ) :
    Fin (M (Fin.last d)) × Fin (∏ k : Fin d, M k.castSucc) ≃ Fin (∏ k : Fin (d + 1), M k) :=
  finProdFinEquiv.trans (finCongr ((mul_comm _ _).trans (Fin.prod_univ_castSucc M).symm))

private lemma prodCastEquiv_multiIndexEquiv {d : ℕ} (M : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (M k)) :
    prodCastEquiv M
        (i (Fin.last d),
          multiIndexEquiv (fun k : Fin d ↦ M k.castSucc) (fun k ↦ i k.castSucc)) =
      multiIndexEquiv M i := by
  ext; simp only [prodCastEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finProdFinEquiv, Equiv.coe_fn_mk]; rw [val_multiIndexEquiv_succ]

/-- Reverse-ordered Kronecker product $A_D \otimes \cdots \otimes A_1$ in column-major order. -/
def iteratedModeKronecker : {D : ℕ} → {M N : Fin D → ℕ} →
    ((d : Fin D) → Matrix (Fin (M d)) (Fin (N d)) ℝ) →
    Matrix (Fin (∏ d, M d)) (Fin (∏ d, N d)) ℝ
  | 0, _, _, _ => Matrix.of fun _ _ ↦ 1
  | d + 1, M, N, A =>
      (A (Fin.last d) ⊗ₖ iteratedModeKronecker (fun k : Fin d ↦ A k.castSucc)).reindex
        (prodCastEquiv M) (prodCastEquiv N)

@[simp, grind =]
theorem iteratedModeKronecker_zero {M N : Fin 0 → ℕ}
    (A : (d : Fin 0) → Matrix (Fin (M d)) (Fin (N d)) ℝ) :
    iteratedModeKronecker A = Matrix.of fun _ _ ↦ 1 := by rfl

theorem iteratedModeKronecker_succ {d : ℕ} {M N : Fin (d + 1) → ℕ}
    (A : (k : Fin (d + 1)) → Matrix (Fin (M k)) (Fin (N k)) ℝ) :
    iteratedModeKronecker A =
      (A (Fin.last d) ⊗ₖ iteratedModeKronecker (fun k : Fin d ↦ A k.castSucc)).submatrix
        (prodCastEquiv M).symm (prodCastEquiv N).symm := by rfl

/-- Entrywise product formula for `iteratedModeKronecker A` along `multiIndexEquiv`. -/
@[grind =]
theorem iteratedModeKronecker_multiIndexEquiv {D : ℕ} {M N : Fin D → ℕ}
    (A : (d : Fin D) → Matrix (Fin (M d)) (Fin (N d)) ℝ)
    (i : (d : Fin D) → Fin (M d)) (j : (d : Fin D) → Fin (N d)) :
    iteratedModeKronecker A (multiIndexEquiv M i) (multiIndexEquiv N j) =
      ∏ d : Fin D, A d (i d) (j d) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [iteratedModeKronecker_succ, ← prodCastEquiv_multiIndexEquiv M i,
      ← prodCastEquiv_multiIndexEquiv N j, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, ih, Fin.prod_univ_castSucc, mul_comm]

/-- Reindexing `Matrix.modeKronOp A` via `multiIndexEquiv` recovers `iteratedModeKronecker`. -/
theorem iteratedModeKronecker_eq_reindex_modeKronOp {D : ℕ} {M N : Fin D → ℕ}
    (A : (d : Fin D) → Matrix (Fin (M d)) (Fin (N d)) ℝ) :
    iteratedModeKronecker A =
      (Matrix.modeKronOp A).reindex (multiIndexEquiv M) (multiIndexEquiv N) := by
  ext r c; obtain ⟨i, rfl⟩ := (multiIndexEquiv M).surjective r
  obtain ⟨j, rfl⟩ := (multiIndexEquiv N).surjective c
  rw [iteratedModeKronecker_multiIndexEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.modeKronOp_apply]

/-- `iteratedModeKronecker A *ᵥ tensorVec N W` computes the vectorized mode product
`tensorVec M (Matrix.multilinearContract A W)`. -/
theorem iteratedModeKronecker_mulVec_tensorVec {D : ℕ} {M N : Fin D → ℕ}
    (A : (d : Fin D) → Matrix (Fin (M d)) (Fin (N d)) ℝ) (W : TensorArray N) :
    iteratedModeKronecker A *ᵥ tensorVec N W =
      tensorVec M (Matrix.multilinearContract A W) := by
  ext r; obtain ⟨i, rfl⟩ := (multiIndexEquiv M).surjective r
  rw [tensorVec_multiIndexEquiv, Matrix.multilinearContract_apply]
  simp only [Matrix.mulVec, dotProduct, ← (multiIndexEquiv N).sum_comp]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedModeKronecker_multiIndexEquiv, tensorVec_multiIndexEquiv]

/-- Output mode dimensions `modeSumDim J 𝓙 d` (`1` if `d ∈ 𝓙`, else `J d`). -/
def modeSumDim {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D)) (d : Fin D) : ℕ :=
  if d ∈ 𝓙 then 1 else J d

@[simp, grind =]
theorem modeSumDim_of_mem {D : ℕ} (J : Fin D → ℕ) {𝓙 : Finset (Fin D)}
    {d : Fin D} (hd : d ∈ 𝓙) : modeSumDim J 𝓙 d = 1 := by simp [modeSumDim, hd]

@[simp, grind =]
theorem modeSumDim_of_notMem {D : ℕ} (J : Fin D → ℕ) {𝓙 : Finset (Fin D)}
    {d : Fin D} (hd : d ∉ 𝓙) : modeSumDim J 𝓙 d = J d := by simp [modeSumDim, hd]

/-- Mode matrix factor `A_d` for summing over modes `𝓙` (`1^T` if `d ∈ 𝓙`, else `I`). -/
def modeSumFactor {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D)) (d : Fin D) :
    Matrix (Fin (modeSumDim J 𝓙 d)) (Fin (J d)) ℝ :=
  Matrix.of fun a b ↦ if d ∈ 𝓙 then 1 else if a.1 = b.1 then 1 else 0

@[simp, grind =]
theorem modeSumFactor_apply {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D))
    (d : Fin D) (a : Fin (modeSumDim J 𝓙 d)) (b : Fin (J d)) :
    modeSumFactor J 𝓙 d a b = if d ∈ 𝓙 then 1 else if a.1 = b.1 then 1 else 0 := by rfl

theorem modeSumFactor_of_mem {D : ℕ} (J : Fin D → ℕ) {𝓙 : Finset (Fin D)} {d : Fin D}
    (hd : d ∈ 𝓙) : modeSumFactor J 𝓙 d = Matrix.of (fun _ _ ↦ 1) := by ext; simp [hd]

theorem modeSumFactor_of_notMem {D : ℕ} (J : Fin D → ℕ) {𝓙 : Finset (Fin D)} {d : Fin D}
    (hd : d ∉ 𝓙) : modeSumFactor J 𝓙 d =
      (1 : Matrix (Fin (J d)) (Fin (J d)) ℝ).submatrix
        (Fin.cast (modeSumDim_of_notMem J hd)) id := by
  ext; simp [hd, Matrix.one_apply, Fin.ext_iff]

/-- Fiber-sum formula for `Matrix.multilinearContract (modeSumFactor J 𝓙) W`. -/
theorem multilinearContract_modeSumFactor_apply {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D))
    (W : TensorArray J) (ω : (d : Fin D) → Fin (modeSumDim J 𝓙 d)) :
    Matrix.multilinearContract (modeSumFactor J 𝓙) W ω =
      ∑ j ∈ Finset.univ.filter (fun j : (d : Fin D) → Fin (J d) ↦
          ∀ d ∉ 𝓙, (j d : ℕ) = (ω d : ℕ)), W j := by
  rw [Matrix.multilinearContract_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hall : ∀ d ∉ 𝓙, (j d : ℕ) = (ω d : ℕ)
  · have hprod : (∏ d : Fin D, modeSumFactor J 𝓙 d (ω d) (j d)) = 1 :=
      Finset.prod_eq_one fun d _ ↦ by
        by_cases hd : d ∈ 𝓙 <;> simp [hd, fun h : d ∉ 𝓙 ↦ (hall d h).symm]
    rw [hprod, one_mul, ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
  · have hall' := hall; push Not at hall'; obtain ⟨d₀, hd₀, hne⟩ := hall'
    rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀, Ne.symm hne]), zero_mul,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]

/-- Vectorized Kronecker characterization of tensors whose sum over modes `𝓙` equals `B`. -/
theorem multilinearContract_modeSumFactor_eq_iff {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D))
    (W : TensorArray J) (B : TensorArray (modeSumDim J 𝓙)) :
    Matrix.multilinearContract (modeSumFactor J 𝓙) W = B ↔
      iteratedModeKronecker (modeSumFactor J 𝓙) *ᵥ tensorVec J W =
        tensorVec (modeSumDim J 𝓙) B := by
  rw [iteratedModeKronecker_mulVec_tensorVec]
  exact (tensorVec (modeSumDim J 𝓙)).injective.eq_iff.symm

/-- Equivalence with `IsConstrainedTensor` for tensors with prescribed mode sums `B`. -/
theorem isConstrainedTensor_modeSumFactor_iff {D : ℕ} (J : Fin D → ℕ) (𝓙 : Finset (Fin D))
    (W : TensorArray J) (B : TensorArray (modeSumDim J 𝓙)) :
    IsConstrainedTensor J (iteratedModeKronecker (modeSumFactor J 𝓙))
        (tensorVec (modeSumDim J 𝓙) B) W ↔
      Matrix.multilinearContract (modeSumFactor J 𝓙) W = B := by
  rw [isConstrainedTensor_iff, multilinearContract_modeSumFactor_eq_iff]

/-- Dependent 2-way multi-index constructor on `J = ![2, 3]`. -/
def twoByThreeIdx (r : Fin 2) (c : Fin 3) : (d : Fin 2) → Fin (![2, 3] d)
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => c

/-- Output row multi-index on `modeSumDim ![2, 3] {1}` corresponding to row `r : Fin 2`. -/
def twoByThreeRowOutIdx (r : Fin 2) : (d : Fin 2) → Fin (modeSumDim ![2, 3] {1} d)
  | ⟨0, _⟩ => Fin.cast
      (modeSumDim_of_notMem ![2, 3] (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))).symm r
  | ⟨1, _⟩ => Fin.cast
      (modeSumDim_of_mem ![2, 3] (Finset.mem_singleton_self (1 : Fin 2))).symm 0

/-- For `J = ![2, 3]` and `𝓙 = {1}`, `iteratedModeKronecker` matches `1_3^T ⊗ I_2`. -/
theorem iteratedModeKronecker_two_by_three_rowSum (r r' : Fin 2) (c : Fin 3) :
    iteratedModeKronecker (modeSumFactor ![2, 3] {1})
        (multiIndexEquiv (modeSumDim ![2, 3] {1}) (twoByThreeRowOutIdx r))
        (multiIndexEquiv ![2, 3] (twoByThreeIdx r' c)) =
      ((Matrix.of fun _ : Fin 1 ↦ fun _ : Fin 3 ↦ (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0, r) (c, r') := by
  rw [iteratedModeKronecker_multiIndexEquiv, Fin.prod_univ_two, modeSumFactor_apply,
    modeSumFactor_apply]
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  simp [twoByThreeRowOutIdx, twoByThreeIdx, h0, h1, Matrix.one_apply, Fin.ext_iff]; rfl

/-- For a $2 \times 3$ matrix (`J = ![2, 3]`), the row-sum constraint with `b = 1_2` holds iff
every row sums to `1`. -/
theorem rowSum_two_by_three_iff (W : TensorArray ![2, 3]) :
    IsConstrainedTensor ![2, 3] (iteratedModeKronecker (modeSumFactor ![2, 3] {1}))
        (fun _ ↦ 1) W ↔ ∀ r : Fin 2, ∑ c : Fin 3, W (twoByThreeIdx r c) = 1 := by
  have hb : (fun _ : Fin (∏ d, modeSumDim ![2, 3] {1} d) ↦ (1 : ℝ)) =
      tensorVec (modeSumDim ![2, 3] {1}) (fun _ ↦ 1) := by ext; simp
  rw [hb, isConstrainedTensor_modeSumFactor_iff, funext_iff]
  let e23 : (Fin 2 × Fin 3) ≃ ((d : Fin 2) → Fin (![2, 3] d)) :=
    ⟨fun rc ↦ twoByThreeIdx rc.1 rc.2, fun j ↦ (j 0, j 1), fun _ ↦ rfl,
      fun j ↦ by funext d; fin_cases d <;> rfl⟩
  have he23 (r' : Fin 2) (c : Fin 3) : e23 (r', c) = twoByThreeIdx r' c := rfl
  have h0 : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  have h1 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := Finset.mem_singleton_self 1
  have hrow (r : Fin 2) :
      Matrix.multilinearContract (modeSumFactor ![2, 3] {1}) W (twoByThreeRowOutIdx r) =
        ∑ c : Fin 3, W (twoByThreeIdx r c) := by
    have hr : (twoByThreeRowOutIdx r 0 : ℕ) = r.1 := rfl
    rw [Matrix.multilinearContract_apply, ← e23.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single r]
    · exact Finset.sum_congr rfl fun c _ ↦ by
        have hc0 : (twoByThreeIdx r c 0 : ℕ) = r.1 := rfl
        rw [he23, Fin.prod_univ_two, modeSumFactor_apply, modeSumFactor_apply]
        simp [h0, h1, hr, hc0]
    · intro r' _ hr'; refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hc0 : (twoByThreeIdx r' c 0 : ℕ) = r'.1 := rfl
      rw [he23, Fin.prod_univ_two, modeSumFactor_apply]
      simp [h0, hr, hc0, Fin.val_ne_of_ne hr'.symm]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ r))
  refine ⟨fun h r ↦ (hrow r).symm.trans (h _), fun h ω ↦ ?_⟩
  let r : Fin 2 := Fin.cast (modeSumDim_of_notMem ![2, 3] h0) (ω 0)
  have hω : ω = twoByThreeRowOutIdx r := by
    funext d; fin_cases d
    · rfl
    · change ω 1 = twoByThreeRowOutIdx r 1
      have a : (ω 1 : ℕ) < 1 := (ω 1).2.trans_eq (modeSumDim_of_mem ![2, 3] h1)
      have b : (twoByThreeRowOutIdx r 1 : ℕ) < 1 :=
        (twoByThreeRowOutIdx r 1).2.trans_eq (modeSumDim_of_mem ![2, 3] h1)
      exact Fin.ext (by omega)
  rw [hω, hrow r, h r]

/-- Explicit `J × (J - 1)` nullspace basis of `1_J^T` (`row 0 = 1`, `row (r + 1) = -e_r`). -/
def onesNullBasis (J : ℕ) : Matrix (Fin J) (Fin (J - 1)) ℝ :=
  Matrix.of fun i r ↦ if i.1 = 0 then 1 else if i.1 = r.1 + 1 then -1 else 0

@[simp, grind =]
theorem onesNullBasis_apply (J : ℕ) (i : Fin J) (r : Fin (J - 1)) :
    onesNullBasis J i r = if i.1 = 0 then 1 else if i.1 = r.1 + 1 then -1 else 0 := by rfl

/-- Last-mode sum Kronecker matrix `1_J^T ⊗ I_{J^{D-1}}`. -/
def lastModeSumMatrix (D J : ℕ) :
    Matrix (Fin 1 × Fin (J ^ (D - 1))) (Fin J × Fin (J ^ (D - 1))) ℝ :=
  Matrix.of (fun _ : Fin 1 ↦ fun _ : Fin J ↦ (1 : ℝ)) ⊗ₖ
    (1 : Matrix (Fin (J ^ (D - 1))) (Fin (J ^ (D - 1))) ℝ)

theorem lastModeSumMatrix_def (D J : ℕ) :
    lastModeSumMatrix D J =
      Matrix.of (fun _ : Fin 1 ↦ fun _ : Fin J ↦ (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin (J ^ (D - 1))) (Fin (J ^ (D - 1))) ℝ) := by rfl

/-- Kronecker nullspace basis matrix `onesNullBasis J ⊗ I_{J^{D-1}}`. -/
def lastModeSumNullMatrix (D J : ℕ) :
    Matrix (Fin J × Fin (J ^ (D - 1))) (Fin (J - 1) × Fin (J ^ (D - 1))) ℝ :=
  onesNullBasis J ⊗ₖ (1 : Matrix (Fin (J ^ (D - 1))) (Fin (J ^ (D - 1))) ℝ)

theorem lastModeSumNullMatrix_def (D J : ℕ) :
    lastModeSumNullMatrix D J =
      onesNullBasis J ⊗ₖ (1 : Matrix (Fin (J ^ (D - 1))) (Fin (J ^ (D - 1))) ℝ) := by rfl

/-- Block-`0` sampling identity: `(lastModeSumNullMatrix D J *ᵥ x) (0, q) = ∑ r, x (r, q)`. -/
theorem lastModeSumNullMatrix_mulVec_zero {D J : ℕ} (hJ : 1 ≤ J)
    (x : Fin (J - 1) × Fin (J ^ (D - 1)) → ℝ) (q : Fin (J ^ (D - 1))) :
    (lastModeSumNullMatrix D J *ᵥ x) (⟨0, hJ⟩, q) = ∑ r : Fin (J - 1), x (r, q) := by
  classical
  simp only [lastModeSumNullMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, onesNullBasis_apply, Matrix.one_apply, ite_true, one_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [Ne.symm hq'])
    (fun hm ↦ False.elim (hm (Finset.mem_univ q)))]; simp

/-- Block-`(r + 1)` sampling identity:
`(lastModeSumNullMatrix D J *ᵥ x) (r + 1, q) = -x (r, q)`. -/
theorem lastModeSumNullMatrix_mulVec_succ {D J : ℕ} (r : Fin (J - 1))
    (x : Fin (J - 1) × Fin (J ^ (D - 1)) → ℝ) (q : Fin (J ^ (D - 1))) :
    (lastModeSumNullMatrix D J *ᵥ x) (⟨r.1 + 1, by omega⟩, q) = -x (r, q) := by
  classical
  simp only [lastModeSumNullMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, onesNullBasis_apply, Matrix.one_apply, Nat.succ_ne_zero,
    ite_false, Nat.add_right_cancel_iff]
  rw [Finset.sum_eq_single r
    (fun r' _ hr' ↦ by simp [show r.1 ≠ r'.1 from fun h ↦ hr' (Fin.ext h.symm)])
    (fun hm ↦ False.elim (hm (Finset.mem_univ r))),
    Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [Ne.symm hq'])
      (fun hm ↦ False.elim (hm (Finset.mem_univ q)))]; simp

/-- The columns of `lastModeSumNullMatrix D J` are linearly independent. -/
theorem injective_mulVecLin_lastModeSumNullMatrix (D J : ℕ) :
    Function.Injective (lastModeSumNullMatrix D J).mulVecLin := fun x y hxy ↦ by
  ext ⟨r, q⟩
  have h1 := lastModeSumNullMatrix_mulVec_succ (D := D) r x q
  have h2 := lastModeSumNullMatrix_mulVec_succ (D := D) r y q
  have heq := congr_fun hxy (⟨r.1 + 1, by omega⟩, q); dsimp at heq; linarith

/-- For `1 ≤ J`, `range (lastModeSumNullMatrix D J)` equals `ker (lastModeSumMatrix D J)`. -/
theorem range_lastModeSumNullMatrix_eq_ker {D J : ℕ} (hJ : 1 ≤ J) :
    LinearMap.range (lastModeSumNullMatrix D J).mulVecLin =
      LinearMap.ker (lastModeSumMatrix D J).mulVecLin := by
  classical
  have hmv (w : Fin J × Fin (J ^ (D - 1)) → ℝ) (u : Fin 1) (q : Fin (J ^ (D - 1))) :
      (lastModeSumMatrix D J *ᵥ w) (u, q) = ∑ i : Fin J, w (i, q) := by
    simp only [lastModeSumMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single q (fun q' _ hq' ↦ by simp [Ne.symm hq'])
      (fun hm ↦ False.elim (hm (Finset.mem_univ q)))]; simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  ext w; rw [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    show lastModeSumMatrix D (m + 1) *ᵥ w = 0 ↔
      ∀ q : Fin ((m + 1) ^ (D - 1)), ∑ i : Fin (m + 1), w (i, q) = 0 by
      rw [funext_iff, Prod.forall]; simp_rw [hmv, Pi.zero_apply]
      exact ⟨fun h q ↦ h 0 q, fun h _ q ↦ h q⟩]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨x, rfl⟩ q
    have h0 : (0 : Fin (m + 1)) = ⟨0, hJ⟩ := rfl
    rw [Matrix.mulVecLin_apply, Fin.sum_univ_succ, h0, lastModeSumNullMatrix_mulVec_zero hJ x q,
      show (∑ r : Fin m, (lastModeSumNullMatrix D (m + 1) *ᵥ x) (r.succ, q)) =
        -∑ r : Fin (m + 1 - 1), x (r, q) by
        rw [← Finset.sum_neg_distrib]
        exact Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1).symm) _ _ fun r ↦
          lastModeSumNullMatrix_mulVec_succ (Fin.cast (Nat.add_sub_cancel m 1).symm r) x q,
      add_neg_cancel]
  · let x : Fin (m + 1 - 1) × Fin ((m + 1) ^ (D - 1)) → ℝ :=
      fun rq ↦ -w (⟨rq.1.1 + 1, by omega⟩, rq.2)
    refine ⟨x, ?_⟩; ext ⟨i, q⟩; rw [Matrix.mulVecLin_apply]
    cases i using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (m + 1)) = ⟨0, hJ⟩ := rfl
      have hq := hw q; rw [Fin.sum_univ_succ, h0] at hq
      rw [h0, lastModeSumNullMatrix_mulVec_zero hJ x q,
        show (∑ r : Fin (m + 1 - 1), x (r, q)) = -∑ r : Fin m, w (r.succ, q) by
          rw [← Finset.sum_neg_distrib]
          exact Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ fun _ ↦ rfl]
      linarith
    | succ r =>
      let r' : Fin (m + 1 - 1) := Fin.cast (Nat.add_sub_cancel m 1).symm r
      rw [show r.succ = ⟨r'.1 + 1, by omega⟩ from rfl, lastModeSumNullMatrix_mulVec_succ r' x q]
      simp [x, r']

end Papers.arxiv_2406_17597
