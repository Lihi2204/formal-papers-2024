module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v3),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.Common

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Schur-Type Operator Matrix Algebras for arXiv:2407.16416

Formalization of the first half of Section 3 of Köhldorfer and
Balazs, *Wiener pairs of Banach algebras of operator-valued matrices* (`arXiv:2407.16416`),
under standard Lean axioms.

## Main declarations

* `SchurMatrix`: weighted Schur space `S_ν^p(X; B(H))` for `X ⊆ ℝ^d` and `1 ≤ p ≤ ∞`, with
  `NormedAddCommGroup`, `NormedSpace ℂ`, `CompleteSpace`, and
  `topEquivWeightedLp` (`p = ∞` Jaffard identification).
* `SchurMatrix.schurActionCLM`, `SchurMatrix.schurImpliesBounded`, `SchurMatrix.toOpCLM`:
  operator-valued Schur's test and embedding into `B(ℓ²(X; H))`.
* `SchurMatrix.instNormedRing`, `SchurMatrix.instStarRing`, `SchurMatrix.toOpStarAlgHom`,
  `SchurMatrix.solidMatrixAlgebra`: unital Banach `⋆`-algebra.
* `SchurMatrix.toUnweightedSchur`, `SchurMatrix.toSchurTwo`,
  `SchurMatrix.spectralRadius_polyWeight_eq_unweighted`: inclusions `S_ν^1 ⊆ S^1 ⊆ S^2` and
  scaled-weight spectral radius equality.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-! ### Weighted Schur Matrix Spaces (`\label{Schurnorm}`, Completeness, `p = ∞` Remark) -/

/-- Weighted Schur space `S_ν^p(X; B(H))` of `B(H)`-valued matrices indexed by `X ⊆ ℝ^d` with
finite extended weighted Schur norm `schurENorm ν p X toMatrix < ∞`. -/
structure SchurMatrix {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ≥0∞)
    (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ where
  ofMatrix ::
  /-- Underlying `B(H)`-valued matrix. -/
  toMatrix : OpMatrix X H
  /-- Finiteness of the weighted Schur extended norm. -/
  schurENorm_lt_top : schurENorm ν p X toMatrix < ∞

namespace SchurMatrix

section Basic

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instFunLike : FunLike (SchurMatrix ν p X H) X (X → (H →L[ℂ] H)) where
  coe := SchurMatrix.toMatrix
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for `SchurMatrix`: two matrices agree iff all entries agree. -/
@[ext] theorem ext {A B : SchurMatrix ν p X H} (h : ∀ k l, A k l = B k l) : A = B :=
  DFunLike.ext A B fun k ↦ funext fun l ↦ h k l

/-- Definitional identification of `toMatrix` with function coercion. -/
theorem toMatrix_def (A : SchurMatrix ν p X H) : A.toMatrix = ⇑A := rfl
/-- Entrywise evaluation of `toMatrix`. -/
@[simp, grind =] theorem toMatrix_apply (A : SchurMatrix ν p X H) (k l : X) :
    A.toMatrix k l = A k l := rfl
/-- Entrywise evaluation of `SchurMatrix.ofMatrix`. -/
@[simp, grind =] theorem coe_ofMatrix (M : OpMatrix X H) (hM : schurENorm ν p X M < ∞)
    (k l : X) : (ofMatrix M hM : SchurMatrix ν p X H) k l = M k l := rfl

/-- Row `ℓ^p_ν` extended norm of any element of `SchurMatrix ν p X H` is finite. -/
theorem schurRowENorm_lt_top (A : SchurMatrix ν p X H) : schurRowENorm ν p X A.toMatrix < ∞ := by
  have h := A.schurENorm_lt_top; rw [schurENorm_def] at h; exact (le_max_left _ _).trans_lt h

/-- Column `ℓ^p_ν` extended norm of any element of `SchurMatrix ν p X H` is finite. -/
theorem schurColENorm_lt_top (A : SchurMatrix ν p X H) : schurColENorm ν p X A.toMatrix < ∞ := by
  have h := A.schurENorm_lt_top; rw [schurENorm_def] at h; exact (le_max_right _ _).trans_lt h

instance instNorm : Norm (SchurMatrix ν p X H) where
  norm A := (schurENorm ν p X A.toMatrix).toReal

/-- Definitional formula for the norm on `SchurMatrix`. -/
theorem norm_def (A : SchurMatrix ν p X H) : ‖A‖ = (schurENorm ν p X A.toMatrix).toReal := rfl
/-- Extended-real identity `ENNReal.ofReal ‖A‖ = schurENorm ν p X A.toMatrix`. -/
theorem ofReal_norm_eq_schurENorm (A : SchurMatrix ν p X H) :
    ENNReal.ofReal ‖A‖ = schurENorm ν p X A.toMatrix := by
  rw [norm_def, ENNReal.ofReal_toReal A.schurENorm_lt_top.ne]
/-- Norm upper bound from an extended Schur-norm upper bound. -/
theorem norm_le_of_schurENorm_le {C : ℝ} (hC : 0 ≤ C) (A : SchurMatrix ν p X H)
    (h : schurENorm ν p X A.toMatrix ≤ ENNReal.ofReal C) : ‖A‖ ≤ C :=
  (ENNReal.ofReal_le_ofReal_iff hC).mp (by rwa [ofReal_norm_eq_schurENorm])
/-- At `p = ∞`, the norm of `SchurMatrix ν ∞ X H` matches `jaffardENorm`. -/
theorem ofReal_norm_top_eq_jaffardENorm (A : SchurMatrix ν ∞ X H) :
    ENNReal.ofReal ‖A‖ = jaffardENorm ν X A.toMatrix := by
  rw [ofReal_norm_eq_schurENorm, schurENorm_top]

end Basic

section NormedSpace

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)] [Fact (1 ≤ p)]

private lemma slice_memℓp {w : X → X → ℝ} (hw : ∀ i j, 0 < w i j) (N : X → X → (H →L[ℂ] H))
    (hN : (⨆ i : X, lpENorm p (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖))) < ∞) (i : X) :
    Memℓp (fun j : X ↦ w i j * ‖N i j‖) p :=
  (lpENorm_lt_top_iff_memℓp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' fun j ↦
    mul_nonneg (hw i j).le (norm_nonneg _)).1
    ((le_iSup (fun i' : X ↦ lpENorm p (fun j : X ↦ ENNReal.ofReal (w i' j * ‖N i' j‖))) i).trans_lt
      hN)

private def mkSliceLp {w : X → X → ℝ} (hw : ∀ i j, 0 < w i j) (N : X → X → (H →L[ℂ] H))
    (hN : (⨆ i : X, lpENorm p (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖))) < ∞) :
    lp (fun i : X ↦ SequenceSpace.WeightedLp p (w i) (hw i) (H →L[ℂ] H)) ∞ :=
  ⟨fun i ↦ SequenceSpace.WeightedLp.ofMemℓp (hw := hw i) (N i) (slice_memℓp hw N hN i),
    memℓp_infty ⟨(⨆ i : X, lpENorm p (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖))).toReal, by
      rintro _ ⟨i, rfl⟩; refine (ENNReal.ofReal_le_iff_le_toReal hN.ne).mp ?_
      rw [← lpENorm_eq_ofReal_weightedLp_norm]
      exact le_iSup (fun i' : X ↦ lpENorm p (fun j : X ↦ ENNReal.ofReal (w i' j * ‖N i' j‖))) i⟩⟩

private lemma ofReal_norm_mkSliceLp {w : X → X → ℝ} (hw : ∀ i j, 0 < w i j)
    (N : X → X → (H →L[ℂ] H))
    (hN : (⨆ i : X, lpENorm p (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖))) < ∞) :
    ENNReal.ofReal ‖mkSliceLp (p := p) hw N hN‖ =
      ⨆ i : X, lpENorm p (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖)) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · refine (ENNReal.ofReal_le_ofReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦
      (ENNReal.ofReal_le_iff_le_toReal hN.ne).mp ?_)).trans ENNReal.ofReal_toReal_le
    rw [← lpENorm_eq_ofReal_weightedLp_norm]
    exact le_iSup (fun i' : X ↦ lpENorm p (fun j : X ↦ ENNReal.ofReal (w i' j * ‖N i' j‖))) i
  · rw [show (fun j : X ↦ ENNReal.ofReal (w i j * ‖N i j‖)) =
        fun j : X ↦ ENNReal.ofReal (w i j * ‖mkSliceLp (p := p) hw N hN i j‖) from rfl,
      lpENorm_eq_ofReal_weightedLp_norm]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero _ i)

/-- Row-space embedding `SchurMatrix ν p X H → SchurRowSpace ν p X H`. -/
def toRowSpace (A : SchurMatrix ν p X H) : SchurRowSpace ν p X H :=
  mkSliceLp (w := fun k l : X ↦ ν (k.1 - l.1))
    (fun k l ↦ (Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)) A.toMatrix
    (by simpa only [schurRowENorm_def] using A.schurRowENorm_lt_top)
/-- Column-space embedding `SchurMatrix ν p X H → SchurColSpace ν p X H`. -/
def toColSpace (A : SchurMatrix ν p X H) : SchurColSpace ν p X H :=
  mkSliceLp (w := fun l k : X ↦ ν (k.1 - l.1))
    (fun l k ↦ (Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)) (fun l k ↦ A.toMatrix k l)
    (by simpa only [schurColENorm_def] using A.schurColENorm_lt_top)
/-- Coordinate function characterization of `toRowSpace`. -/
theorem toRowSpace_def (A : SchurMatrix ν p X H) (k : X) : ⇑(toRowSpace A k) = A k := by
  rw [toRowSpace]; rfl
/-- Coordinate function characterization of `toColSpace`. -/
theorem toColSpace_def (A : SchurMatrix ν p X H) (l : X) :
    ⇑(toColSpace A l) = fun k : X ↦ A k l := by rw [toColSpace]; rfl
/-- Entrywise evaluation of `SchurMatrix.toRowSpace`. -/
@[simp, grind =] theorem toRowSpace_apply (A : SchurMatrix ν p X H) (k l : X) :
    toRowSpace A k l = A k l := by rw [toRowSpace]; rfl
/-- Entrywise evaluation of `SchurMatrix.toColSpace`. -/
@[simp, grind =] theorem toColSpace_apply (A : SchurMatrix ν p X H) (l k : X) :
    toColSpace A l k = A k l := by rw [toColSpace]; rfl
/-- Extended norm identification of `toRowSpace A`. -/
theorem ofReal_norm_toRowSpace (A : SchurMatrix ν p X H) :
    ENNReal.ofReal ‖toRowSpace A‖ = schurRowENorm ν p X A.toMatrix := by
  rw [toRowSpace, ofReal_norm_mkSliceLp, ← schurRowENorm_def]
/-- Extended norm identification of `toColSpace A`. -/
theorem ofReal_norm_toColSpace (A : SchurMatrix ν p X H) :
    ENNReal.ofReal ‖toColSpace A‖ = schurColENorm ν p X A.toMatrix := by
  rw [toColSpace, ofReal_norm_mkSliceLp, ← schurColENorm_def]
/-- Identification `‖A‖ = max ‖toRowSpace A‖ ‖toColSpace A‖`. -/
theorem norm_eq_max_row_col (A : SchurMatrix ν p X H) :
    ‖A‖ = max ‖toRowSpace A‖ ‖toColSpace A‖ := by
  refine (ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg
    (le_max_of_le_left (norm_nonneg _))).mp ?_
  rw [ENNReal.ofReal_toReal A.schurENorm_lt_top.ne, schurENorm_def, ← ofReal_norm_toRowSpace,
    ← ofReal_norm_toColSpace, ENNReal.ofReal_max]

/-- Extended Schur-norm finiteness from row and column embeddings. -/
lemma schurENorm_lt_top_of_rowCol (R : SchurRowSpace ν p X H) (C : SchurColSpace ν p X H)
    (hRC : ∀ k l, R k l = C l k) : schurENorm ν p X (fun k l ↦ R k l) < ∞ := by
  rw [schurENorm_def, schurRowENorm_def, schurColENorm_def, max_lt_iff]
  refine ⟨(iSup_le fun k ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ‖R‖)),
    (iSup_le fun l ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ‖C‖))⟩
  · rw [lpENorm_eq_ofReal_weightedLp_norm (R k)]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero R k)
  · simp_rw [hRC _ l]; rw [lpENorm_eq_ofReal_weightedLp_norm (C l)]
    exact ENNReal.ofReal_le_ofReal (lp.norm_apply_le_norm ENNReal.top_ne_zero C l)

/-- Extended Schur-norm finiteness for a matrix matching row and column embeddings. -/
lemma schurENorm_lt_top_of_rowCol_eq (M : OpMatrix X H) (R : SchurRowSpace ν p X H)
    (C : SchurColSpace ν p X H) (hMR : ∀ k l, M k l = R k l) (hMC : ∀ k l, M k l = C l k) :
    schurENorm ν p X M < ∞ := by
  have hM : M = fun k l ↦ R k l := funext fun k ↦ funext fun l ↦ hMR k l
  rw [hM]; exact schurENorm_lt_top_of_rowCol R C fun k l ↦ (hMR k l).symm.trans (hMC k l)

instance instZero : Zero (SchurMatrix ν p X H) :=
  ⟨ofMatrix 0 (schurENorm_lt_top_of_rowCol_eq 0 (0 : SchurRowSpace ν p X H) 0
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))⟩
instance instNeg : Neg (SchurMatrix ν p X H) :=
  ⟨fun A ↦ ofMatrix (-⇑A) (schurENorm_lt_top_of_rowCol_eq (-⇑A) (-toRowSpace A) (-toColSpace A)
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.neg_apply])
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.neg_apply]))⟩
instance instAdd : Add (SchurMatrix ν p X H) :=
  ⟨fun A B ↦ ofMatrix (⇑A + ⇑B) (schurENorm_lt_top_of_rowCol_eq (⇑A + ⇑B)
    (toRowSpace A + toRowSpace B) (toColSpace A + toColSpace B)
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply])
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply]))⟩
instance instSub : Sub (SchurMatrix ν p X H) :=
  ⟨fun A B ↦ ofMatrix (⇑A - ⇑B) (schurENorm_lt_top_of_rowCol_eq (⇑A - ⇑B)
    (toRowSpace A - toRowSpace B) (toColSpace A - toColSpace B)
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.sub_apply])
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.sub_apply]))⟩
instance instSMul : SMul ℂ (SchurMatrix ν p X H) :=
  ⟨fun c A ↦ ofMatrix (c • ⇑A) (schurENorm_lt_top_of_rowCol_eq (c • ⇑A)
    (c • toRowSpace A) (c • toColSpace A)
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply])
    (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply]))⟩
instance instSMulNat : SMul ℕ (SchurMatrix ν p X H) :=
  ⟨fun n A ↦ ofMatrix (n • ⇑A) (by
    rw [show n • ⇑A = (n : ℂ) • ⇑A from funext₂ fun _ _ ↦ (Nat.cast_smul_eq_nsmul ℂ n _).symm]
    exact ((n : ℂ) • A).schurENorm_lt_top)⟩
instance instSMulInt : SMul ℤ (SchurMatrix ν p X H) :=
  ⟨fun n A ↦ ofMatrix (n • ⇑A) (by
    rw [show n • ⇑A = (n : ℂ) • ⇑A from funext₂ fun _ _ ↦ (Int.cast_smul_eq_zsmul ℂ n _).symm]
    exact ((n : ℂ) • A).schurENorm_lt_top)⟩

instance instAddCommGroup : AddCommGroup (SchurMatrix ν p X H) :=
  Function.Injective.addCommGroup (DFunLike.coe : SchurMatrix ν p X H → X → X → (H →L[ℂ] H))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Entrywise evaluation of `0` in `SchurMatrix`. -/
@[simp, grind =] theorem zero_apply (k l : X) : (0 : SchurMatrix ν p X H) k l = 0 := rfl
/-- Entrywise evaluation of negation in `SchurMatrix`. -/
@[simp, grind =] theorem neg_apply (A : SchurMatrix ν p X H) (k l : X) : (-A) k l = -A k l := rfl
/-- Entrywise evaluation of addition in `SchurMatrix`. -/
@[simp, grind =] theorem add_apply (A B : SchurMatrix ν p X H) (k l : X) :
    (A + B) k l = A k l + B k l := rfl
/-- Entrywise evaluation of subtraction in `SchurMatrix`. -/
@[simp, grind =] theorem sub_apply (A B : SchurMatrix ν p X H) (k l : X) :
    (A - B) k l = A k l - B k l := rfl
/-- Entrywise evaluation of complex scalar multiplication in `SchurMatrix`. -/
@[simp, grind =] theorem smul_apply (c : ℂ) (A : SchurMatrix ν p X H) (k l : X) :
    (c • A) k l = c • A k l := rfl

instance instModule : Module ℂ (SchurMatrix ν p X H) :=
  Function.Injective.module ℂ ({ toFun := (⇑), map_zero' := rfl, map_add' := fun _ _ ↦ rfl })
    DFunLike.coe_injective (fun _ _ ↦ rfl)

private lemma rowCol_eq_of {A : SchurMatrix ν p X H} (R : SchurRowSpace ν p X H)
    (C : SchurColSpace ν p X H) (hR : ∀ k l, R k l = A k l) (hC : ∀ l k, C l k = A k l) :
    toRowSpace A = R ∧ toColSpace A = C :=
  ⟨lp.ext <| funext fun k ↦ SequenceSpace.WeightedLp.ext fun l ↦ by rw [toRowSpace_apply, hR],
    lp.ext <| funext fun l ↦ SequenceSpace.WeightedLp.ext fun k ↦ by rw [toColSpace_apply, hC]⟩

instance instNormedAddCommGroup : NormedAddCommGroup (SchurMatrix ν p X H) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        have h := rowCol_eq_of (A := (0 : SchurMatrix ν p X H)) 0 0
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.zero_apply])
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.zero_apply])
        rw [norm_eq_max_row_col, h.1, h.2, norm_zero, norm_zero, max_self]
      neg' := fun A ↦ by
        have h := rowCol_eq_of (A := -A) (-toRowSpace A) (-toColSpace A)
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.neg_apply])
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.neg_apply])
        rw [norm_eq_max_row_col, h.1, h.2, norm_neg, norm_neg, ← norm_eq_max_row_col]
      add_le' := fun A B ↦ by
        have h := rowCol_eq_of (A := A + B) (toRowSpace A + toRowSpace B)
          (toColSpace A + toColSpace B)
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply])
          (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply])
        rw [norm_eq_max_row_col, h.1, h.2, norm_eq_max_row_col A, norm_eq_max_row_col B]
        exact max_le ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
          ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
      eq_zero_of_map_eq_zero' := fun A hA ↦ by
        rw [norm_eq_max_row_col] at hA
        have hr : toRowSpace A = 0 := norm_eq_zero.mp
          (le_antisymm ((le_max_left _ _).trans_eq hA) (norm_nonneg _))
        exact ext fun k l ↦ by
          rw [← toRowSpace_apply A k l, hr, lp.coeFn_zero, Pi.zero_apply,
            SequenceSpace.WeightedLp.zero_apply, zero_apply] }

instance instNormedSpace : NormedSpace ℂ (SchurMatrix ν p X H) where
  norm_smul_le c A := by
    have h := rowCol_eq_of (A := c • A) (c • toRowSpace A) (c • toColSpace A)
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply])
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply])
    rw [norm_eq_max_row_col, h.1, h.2, norm_eq_max_row_col A, mul_max_of_nonneg _ _ (norm_nonneg c)]
    exact max_le (by simpa using (norm_smul_le c (toRowSpace A)).trans (le_max_left _ _))
      (by simpa using (norm_smul_le c (toColSpace A)).trans (le_max_right _ _))

/-- Linear isometric embedding of `SchurMatrix ν p X H` into `SchurRowSpace × SchurColSpace`. -/
def toRowColLI :
    SchurMatrix ν p X H →ₗᵢ[ℂ] SchurRowSpace ν p X H × SchurColSpace ν p X H where
  toFun A := (toRowSpace A, toColSpace A)
  map_add' A B := by
    have h := rowCol_eq_of (A := A + B) (toRowSpace A + toRowSpace B)
      (toColSpace A + toColSpace B)
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply])
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.add_apply])
    exact Prod.ext h.1 h.2
  map_smul' c A := by
    have h := rowCol_eq_of (A := c • A) (c • toRowSpace A) (c • toColSpace A)
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply])
      (fun _ _ ↦ by simp [SequenceSpace.WeightedLp.smul_apply])
    exact Prod.ext h.1 h.2
  norm_map' A := (norm_eq_max_row_col A).symm

/-- Definitional unfolding of `toRowColLI`. -/
theorem toRowColLI_def (A : SchurMatrix ν p X H) :
    toRowColLI A = (toRowSpace A, toColSpace A) := by rw [toRowColLI]; rfl
/-- Evaluation of `toRowColLI`. -/
@[simp, grind =] theorem toRowColLI_apply (A : SchurMatrix ν p X H) :
    toRowColLI A = (toRowSpace A, toColSpace A) := toRowColLI_def A

/-- Uniform entrywise weighted bound `ν (k - l) * ‖A k l‖ ≤ ‖A‖`. -/
theorem weight_mul_norm_apply_le_norm (A : SchurMatrix ν p X H) (k l : X) :
    ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ :=
  (ENNReal.ofReal_le_ofReal_iff (norm_nonneg A)).mp <| by
    rw [ofReal_norm_eq_schurENorm]
    exact ofReal_weight_mul_norm_le_schurENorm ν (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' X
      A.toMatrix k l

/-- Entrywise operator-norm bound `‖A k l‖ ≤ ‖A‖ / ν (k - l)`. -/
theorem norm_apply_le_div_weight (A : SchurMatrix ν p X H) (k l : X) :
    ‖A k l‖ ≤ ‖A‖ / ν (k.1 - l.1) :=
  (le_div_iff₀' ((Fact.out : ∀ x, 0 < ν x) (k.1 - l.1))).mpr (weight_mul_norm_apply_le_norm A k l)

/-- **Completeness**: `(SchurMatrix ν p X H, ‖·‖)` is a Banach space
for every `1 ≤ p ≤ ∞` whenever `H` is complete. -/
instance instCompleteSpace [CompleteSpace H] : CompleteSpace (SchurMatrix ν p X H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun F hF ↦ ?_
  have hEntry (k l : X) : ∃ Mkl : H →L[ℂ] H, Tendsto (fun n ↦ (F n) k l) atTop (𝓝 Mkl) := by
    have hkpos : 0 < ν (k.1 - l.1) := (Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)
    let K : ℝ≥0 := ⟨(ν (k.1 - l.1))⁻¹, inv_nonneg.mpr hkpos.le⟩
    have hlip : LipschitzWith K (fun A : SchurMatrix ν p X H ↦ A k l) :=
      LipschitzWith.of_dist_le_mul fun A B ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← sub_apply]
        exact (norm_apply_le_div_weight (A - B) k l).trans_eq (by
          change _ = (K : ℝ) * ‖A - B‖; rw [div_eq_inv_mul]; rfl)
    exact cauchySeq_tendsto_of_complete (hlip.uniformContinuous.comp_cauchySeq hF)
  choose M hM using hEntry
  have hPC : CauchySeq (fun n ↦ toRowColLI (F n)) :=
    toRowColLI.isometry.uniformContinuous.comp_cauchySeq hF
  obtain ⟨Rtilde, hRtilde⟩ :=
    cauchySeq_tendsto_of_complete (uniformContinuous_fst.comp_cauchySeq hPC)
  obtain ⟨Ctilde, hCtilde⟩ :=
    cauchySeq_tendsto_of_complete (uniformContinuous_snd.comp_cauchySeq hPC)
  have hRC (k l : X) : Rtilde k l = Ctilde l k := by
    have hRe : Continuous (fun R : SchurRowSpace ν p X H ↦ R k l) :=
      (continuous_apply l).comp (SequenceSpace.WeightedLp.uniformContinuous_coe.continuous.comp
        ((continuous_apply k).comp lp.uniformContinuous_coe.continuous))
    have hCe : Continuous (fun C : SchurColSpace ν p X H ↦ C l k) :=
      (continuous_apply k).comp (SequenceSpace.WeightedLp.uniformContinuous_coe.continuous.comp
        ((continuous_apply l).comp lp.uniformContinuous_coe.continuous))
    exact (tendsto_nhds_unique (hM k l) ((hRe.continuousAt.tendsto.comp hRtilde).congr
      fun n ↦ by simp)).symm.trans (tendsto_nhds_unique (hM k l)
      ((hCe.continuousAt.tendsto.comp hCtilde).congr fun n ↦ by simp))
  let A : SchurMatrix ν p X H :=
    ofMatrix (fun k l ↦ Rtilde k l) (schurENorm_lt_top_of_rowCol Rtilde Ctilde hRC)
  have hrc := rowCol_eq_of (A := A) Rtilde Ctilde (fun _ _ ↦ rfl) fun l k ↦ (hRC k l).symm
  refine ⟨A, (toRowColLI.isometry (E := SchurMatrix ν p X H)).tendsto_nhds_iff.mpr ?_⟩
  change Tendsto (fun n ↦ toRowColLI (F n)) atTop (𝓝 (toRowColLI A))
  rw [toRowColLI_apply, hrc.1, hrc.2]
  exact hRtilde.prodMk_nhds hCtilde

end NormedSpace

section TopEquiv

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]

private lemma memℓp_prod_top (A : SchurMatrix ν ∞ X H) :
    Memℓp (fun q : X × X ↦ ν (q.1.1 - q.2.1) * ‖A q.1 q.2‖) ∞ := by
  rw [memℓp_infty_iff]; refine ⟨‖A‖, ?_⟩; rintro _ ⟨⟨k, l⟩, rfl⟩; dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le
    (norm_nonneg _))]
  exact weight_mul_norm_apply_le_norm A k l

/-- At `p = ∞`, `SchurMatrix ν ∞ X H` is isometrically isomorphic to `ℓ_u^∞(X × X; B(H))` with
`u (k, l) = ν (k - l)` (Jaffard space). -/
def topEquivWeightedLp :
    SchurMatrix ν ∞ X H ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedLp ∞ (fun q : X × X ↦ ν (q.1.1 - q.2.1))
        (fun q ↦ (Fact.out : ∀ x, 0 < ν x) (q.1.1 - q.2.1)) (H →L[ℂ] H) where
  toFun A := SequenceSpace.WeightedLp.ofMemℓp (fun q : X × X ↦ A q.1 q.2) (memℓp_prod_top A)
  invFun f := ofMatrix (fun k l ↦ f (k, l)) <| by
    rw [schurENorm_top, jaffardENorm_def]
    exact (iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal
      (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f (k, l))).trans_lt
      (ENNReal.ofReal_lt_top (r := ‖f‖))
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  map_add' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  map_smul' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  norm_map' A := by
    let g : SequenceSpace.WeightedLp ∞ (fun q : X × X ↦ ν (q.1.1 - q.2.1))
        (fun q ↦ (Fact.out : ∀ x, 0 < ν x) (q.1.1 - q.2.1)) (H →L[ℂ] H) :=
      SequenceSpace.WeightedLp.ofMemℓp (fun q : X × X ↦ A q.1 q.2) (memℓp_prod_top A)
    change ‖g‖ = ‖A‖
    refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg g) (norm_nonneg A)).mp ?_
    rw [← lpENorm_eq_ofReal_weightedLp_norm g, ofReal_norm_eq_schurENorm, schurENorm_top,
      jaffardENorm_def, lpENorm_top, iSup_prod]; rfl

/-- Coordinate function characterization of `topEquivWeightedLp`. -/
theorem topEquivWeightedLp_def (A : SchurMatrix ν ∞ X H) :
    ⇑(topEquivWeightedLp A) = fun q : X × X ↦ A q.1 q.2 := by
  ext q; rw [topEquivWeightedLp]; rfl
/-- Evaluation of `topEquivWeightedLp`. -/
@[simp, grind =] theorem topEquivWeightedLp_apply (A : SchurMatrix ν ∞ X H) (q : X × X) :
    topEquivWeightedLp A q = A q.1 q.2 := by rw [topEquivWeightedLp]; rfl
/-- Evaluation of `topEquivWeightedLp.symm`. -/
@[simp, grind =] theorem topEquivWeightedLp_symm_apply
    (f : SequenceSpace.WeightedLp ∞ (fun q : X × X ↦ ν (q.1.1 - q.2.1))
      (fun q ↦ (Fact.out : ∀ x, 0 < ν x) (q.1.1 - q.2.1)) (H →L[ℂ] H)) (k l : X) :
    topEquivWeightedLp.symm f k l = f (k, l) := by rw [topEquivWeightedLp]; rfl

end TopEquiv

/-! ### Operator-Valued Schur's Test -/

section SchursTest

variable {d : ℕ} {ν m : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma summable_row_norm_of_one [Fact (∀ x, 0 < ν x)] (A : SchurMatrix ν 1 X H) (k : X) :
    Summable (fun l : X ↦ ν (k.1 - l.1) * ‖A k l‖) := by
  have h := slice_memℓp (p := 1) (fun i j : X ↦ (Fact.out : ∀ x, 0 < ν x) (i.1 - j.1))
    A.toMatrix (by simpa only [schurRowENorm_def] using A.schurRowENorm_lt_top) k
  rw [memℓp_gen_iff (by norm_num)] at h
  exact h.congr fun l ↦ by rw [toMatrix_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)), ENNReal.toReal_one, Real.rpow_one]

lemma tsum_row_norm_le_of_one [Fact (∀ x, 0 < ν x)] (A : SchurMatrix ν 1 X H) (k : X) :
    ∑' l : X, ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ :=
  (ENNReal.ofReal_le_ofReal_iff (norm_nonneg A)).mp <| by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le
      (norm_nonneg _)) (summable_row_norm_of_one A k), ofReal_norm_eq_schurENorm, schurENorm_def,
      schurRowENorm_one]
    exact (le_iSup (fun k' : X ↦ ∑' l : X, ENNReal.ofReal (ν (k'.1 - l.1) * ‖A k' l‖)) k).trans
      (le_max_left _ _)

lemma summable_col_norm_of_one [Fact (∀ x, 0 < ν x)] (A : SchurMatrix ν 1 X H) (l : X) :
    Summable (fun k : X ↦ ν (k.1 - l.1) * ‖A k l‖) := by
  have h := slice_memℓp (p := 1) (fun j i : X ↦ (Fact.out : ∀ x, 0 < ν x) (i.1 - j.1))
    (fun j i ↦ A.toMatrix i j) (by simpa only [schurColENorm_def] using A.schurColENorm_lt_top) l
  rw [memℓp_gen_iff (by norm_num)] at h
  exact h.congr fun k ↦ by rw [toMatrix_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
    ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)), ENNReal.toReal_one, Real.rpow_one]

lemma tsum_col_norm_le_of_one [Fact (∀ x, 0 < ν x)] (A : SchurMatrix ν 1 X H) (l : X) :
    ∑' k : X, ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ :=
  (ENNReal.ofReal_le_ofReal_iff (norm_nonneg A)).mp <| by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le
      (norm_nonneg _)) (summable_col_norm_of_one A l), ofReal_norm_eq_schurENorm, schurENorm_def,
      schurColENorm_one]
    exact (le_iSup (fun l' : X ↦ ∑' k : X, ENNReal.ofReal (ν (k.1 - l'.1) * ‖A k l'‖)) l).trans
      (le_max_right _ _)

private lemma schur_entry_mul_le [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (f : X → H) (k l : X) :
    m k.1 * ‖A k l (f l)‖ ≤ C * (m l.1 * ‖f l‖) * (ν (k.1 - l.1) * ‖A k l‖) := by
  have hm : 0 < m k.1 := (Fact.out : ∀ i : X, 0 < m i.1) k
  have hkl : m k.1 ≤ C * m l.1 * ν (k.1 - l.1) := by
    simpa only [add_sub_cancel] using hmod l.1 (k.1 - l.1)
  calc m k.1 * ‖A k l (f l)‖ ≤ m k.1 * (‖A k l‖ * ‖f l‖) :=
        mul_le_mul_of_nonneg_left ((A k l).le_opNorm _) hm.le
    _ ≤ (C * m l.1 * ν (k.1 - l.1)) * (‖A k l‖ * ‖f l‖) :=
        mul_le_mul_of_nonneg_right hkl (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * (m l.1 * ‖f l‖) * (ν (k.1 - l.1) * ‖A k l‖) := by ring

/-- Norm summability of `l ↦ ‖A k l (f l)‖` for every `1 ≤ p ≤ ∞`, `A ∈ S_ν^1`, `f ∈ ℓ_m^p`. -/
theorem summable_norm_schurAction [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : SchurMatrix ν 1 X H)
    (f : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H) (k : X) :
    Summable (fun l : X ↦ ‖A k l (f l)‖) := by
  have hm : 0 < m k.1 := (Fact.out : ∀ i : X, 0 < m i.1) k
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
    ((summable_row_norm_of_one A k).mul_left ((m k.1)⁻¹ * (C * ‖f‖)))
  rw [← mul_le_mul_iff_of_pos_left hm,
    show m k.1 * ((m k.1)⁻¹ * (C * ‖f‖) * (ν (k.1 - l.1) * ‖A k l‖)) =
      C * ‖f‖ * (ν (k.1 - l.1) * ‖A k l‖) by field_simp]
  exact (schur_entry_mul_le hmod A (⇑f) k l).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (SequenceSpace.WeightedLp.norm_mul_apply_le_norm hp0 f l) hC.le)
    (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)))

private lemma schurAction_single_eq [DecidableEq X] [Fact (∀ k : X, 0 < m k.1)] {p : ℝ≥0∞}
    (A : SchurMatrix ν 1 X H) (i : X) (b : H) (k : X) :
    (∑' l : X, A k l ((SequenceSpace.WeightedLp.single p i b :
      SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H) l)) = A k i b :=
  (tsum_eq_single i fun l hl ↦ by
    rw [SequenceSpace.WeightedLp.single_apply_ne i b hl, map_zero])
    |>.trans (by rw [SequenceSpace.WeightedLp.single_apply_self])

private lemma memℓp_schurAction_one_and_bound [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H)
    (f : SequenceSpace.WeightedLp 1 (fun k : X ↦ m k.1) Fact.out H) :
    ∑' k : X, ENNReal.ofReal (m k.1 * ‖∑' l : X, A k l (f l)‖) ≤
      ENNReal.ofReal (C * ‖A‖ * ‖f‖) := by
  have hm : ∀ k : X, 0 < m k.1 := Fact.out
  have hpos : ∀ x, 0 < ν x := Fact.out
  have hrow (k : X) : ENNReal.ofReal (m k.1 * ‖∑' l : X, A k l (f l)‖) ≤
      ∑' l : X, (ENNReal.ofReal C * ENNReal.ofReal (m l.1 * ‖f l‖)) *
        ENNReal.ofReal (ν (k.1 - l.1) * ‖A k l‖) := by
    have hs := summable_norm_schurAction hC hmod A f k
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (norm_tsum_le_tsum_norm hs) (hm k).le)).trans ?_
    rw [ENNReal.ofReal_mul (hm k).le, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun l ↦ ?_
    rw [← ENNReal.ofReal_mul (hm k).le, ← ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_mul (mul_nonneg hC.le (mul_nonneg (hm l).le (norm_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (schur_entry_mul_le hmod A (⇑f) k l)
  calc ∑' k : X, ENNReal.ofReal (m k.1 * ‖∑' l : X, A k l (f l)‖)
      ≤ ∑' k : X, ∑' l : X, (ENNReal.ofReal C * ENNReal.ofReal (m l.1 * ‖f l‖)) *
          ENNReal.ofReal (ν (k.1 - l.1) * ‖A k l‖) := tsum_le_tsum hrow
    _ = ∑' l : X, (ENNReal.ofReal C * ENNReal.ofReal (m l.1 * ‖f l‖)) *
          ∑' k : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖A k l‖) := by
        rw [tsum_comm]; exact tsum_congr fun l ↦ by rw [ENNReal.tsum_mul_left]
    _ ≤ ∑' l : X, (ENNReal.ofReal C * ENNReal.ofReal (m l.1 * ‖f l‖)) * ENNReal.ofReal ‖A‖ := by
        refine tsum_le_tsum fun l ↦ mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hpos _).le (norm_nonneg _))
          (summable_col_norm_of_one A l)]
        exact ENNReal.ofReal_le_ofReal (tsum_col_norm_le_of_one A l)
    _ = ENNReal.ofReal C * ENNReal.ofReal ‖A‖ * ∑' l : X, ENNReal.ofReal (m l.1 * ‖f l‖) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]; ring
    _ = ENNReal.ofReal (C * ‖A‖ * ‖f‖) := by
        have hfl := lpENorm_eq_ofReal_weightedLp_norm f; rw [lpENorm_one] at hfl
        rw [hfl, ← ENNReal.ofReal_mul hC.le,
          ← ENNReal.ofReal_mul (mul_nonneg hC.le (norm_nonneg A))]

private lemma norm_schurAction_top_bound [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H)
    (f : SequenceSpace.WeightedLp ∞ (fun k : X ↦ m k.1) Fact.out H) (k : X) :
    m k.1 * ‖∑' l : X, A k l (f l)‖ ≤ C * ‖A‖ * ‖f‖ := by
  have hm : 0 < m k.1 := (Fact.out : ∀ i : X, 0 < m i.1) k
  have hs := summable_norm_schurAction hC hmod A f k
  have hpt (l : X) : m k.1 * ‖A k l (f l)‖ ≤ C * ‖f‖ * (ν (k.1 - l.1) * ‖A k l‖) :=
    (schur_entry_mul_le hmod A (⇑f) k l).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f l) hC.le)
      (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)))
  calc m k.1 * ‖∑' l : X, A k l (f l)‖ ≤ m k.1 * ∑' l : X, ‖A k l (f l)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) hm.le
    _ = ∑' l : X, m k.1 * ‖A k l (f l)‖ := tsum_mul_left.symm
    _ ≤ ∑' l : X, C * ‖f‖ * (ν (k.1 - l.1) * ‖A k l‖) :=
        (hs.mul_left (m k.1)).tsum_le_tsum hpt ((summable_row_norm_of_one A k).mul_left (C * ‖f‖))
    _ = C * ‖f‖ * ∑' l : X, ν (k.1 - l.1) * ‖A k l‖ := tsum_mul_left
    _ ≤ C * ‖f‖ * ‖A‖ := mul_le_mul_of_nonneg_left (tsum_row_norm_le_of_one A k) (by positivity)
    _ = C * ‖A‖ * ‖f‖ := by ring

variable [CompleteSpace H]

/-- Unconditional summability of `l ↦ A k l (f l)` in `H` for every `1 ≤ p ≤ ∞`. -/
theorem summable_schurAction [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : SchurMatrix ν 1 X H)
    (f : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H) (k : X) :
    Summable (fun l : X ↦ A k l (f l)) :=
  (summable_norm_schurAction hC hmod A f k).of_norm

private def schurActionOneCLM [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y) (A : SchurMatrix ν 1 X H) :
    SequenceSpace.WeightedLp 1 (fun k : X ↦ m k.1) Fact.out H →L[ℂ]
      SequenceSpace.WeightedLp 1 (fun k : X ↦ m k.1) Fact.out H :=
  have hmem (f : SequenceSpace.WeightedLp 1 (fun k : X ↦ m k.1) Fact.out H) :
      Memℓp (fun k : X ↦ m k.1 * ‖∑' l : X, A k l (f l)‖) 1 := by
    refine (lpENorm_lt_top_iff_memℓp one_ne_zero fun k ↦
      mul_nonneg ((Fact.out : ∀ i : X, 0 < m i.1) k).le (norm_nonneg _)).1 ?_
    rw [lpENorm_one]
    exact (memℓp_schurAction_one_and_bound hC hmod A f).trans_lt ENNReal.ofReal_lt_top
  LinearMap.mkContinuous
    { toFun f := SequenceSpace.WeightedLp.ofMemℓp (fun k ↦ ∑' l : X, A k l (f l)) (hmem f)
      map_add' f g := SequenceSpace.WeightedLp.ext fun k ↦ by
        simp only [SequenceSpace.WeightedLp.coe_ofMemℓp, SequenceSpace.WeightedLp.add_apply,
          map_add]
        exact (summable_schurAction hC hmod A f k).tsum_add (summable_schurAction hC hmod A g k)
      map_smul' c f := SequenceSpace.WeightedLp.ext fun k ↦ by
        simp only [SequenceSpace.WeightedLp.coe_ofMemℓp, SequenceSpace.WeightedLp.smul_apply,
          map_smul, RingHom.id_apply]
        exact ((summable_schurAction hC hmod A f k).hasSum.const_smul c).tsum_eq }
    (C * ‖A‖) fun f ↦ (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg A)) (norm_nonneg f))).mp <| by
        have h1 := lpENorm_eq_ofReal_weightedLp_norm
          (SequenceSpace.WeightedLp.ofMemℓp (hw := Fact.out) (fun k ↦ ∑' l : X, A k l (f l))
            (hmem f))
        rw [lpENorm_one] at h1
        exact h1.symm.trans_le (memℓp_schurAction_one_and_bound hC hmod A f)

private def schurActionTopCLM [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y) (A : SchurMatrix ν 1 X H) :
    SequenceSpace.WeightedLp ∞ (fun k : X ↦ m k.1) Fact.out H →L[ℂ]
      SequenceSpace.WeightedLp ∞ (fun k : X ↦ m k.1) Fact.out H :=
  LinearMap.mkContinuous
    { toFun f := SequenceSpace.WeightedLp.ofMemℓp (fun k ↦ ∑' l : X, A k l (f l)) <| by
        rw [memℓp_infty_iff]; refine ⟨C * ‖A‖ * ‖f‖, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((Fact.out : ∀ i : X, 0 < m i.1) k).le
          (norm_nonneg _))]
        exact norm_schurAction_top_bound hC hmod A f k
      map_add' f g := SequenceSpace.WeightedLp.ext fun k ↦ by
        simp only [SequenceSpace.WeightedLp.coe_ofMemℓp, SequenceSpace.WeightedLp.add_apply,
          map_add]
        exact (summable_schurAction hC hmod A f k).tsum_add (summable_schurAction hC hmod A g k)
      map_smul' c f := SequenceSpace.WeightedLp.ext fun k ↦ by
        simp only [SequenceSpace.WeightedLp.coe_ofMemℓp, SequenceSpace.WeightedLp.smul_apply,
          map_smul, RingHom.id_apply]
        exact ((summable_schurAction hC hmod A f k).hasSum.const_smul c).tsum_eq }
    (C * ‖A‖) fun f ↦ SequenceSpace.WeightedLp.norm_le_of_forall_mul_le _
      (mul_nonneg (mul_nonneg hC.le (norm_nonneg A)) (norm_nonneg f)) fun k ↦
      norm_schurAction_top_bound hC hmod A f k

private lemma schurAction_agree [DecidableEq X] [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (i : X) (b : H) (k : X) :
    schurActionOneCLM hC hmod A (SequenceSpace.WeightedLp.single 1 i b) k =
      schurActionTopCLM hC hmod A (SequenceSpace.WeightedLp.single ∞ i b) k := by
  change (∑' l : X, _) = ∑' l : X, _
  rw [schurAction_single_eq (m := m), schurAction_single_eq (m := m)]

/-- **Operator-valued Schur's test**: matrix action of
`A ∈ S_ν^1(X; B(H))` defines a bounded operator on `ℓ_m^p(X; H)` for every `1 ≤ p ≤ ∞`. -/
def schurActionCLM [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H →L[ℂ]
      SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H := by
  classical
  exact Interpolation.weightedLpInterpOneTopCLM (schurActionOneCLM hC hmod A)
    (schurActionTopCLM hC hmod A) (schurAction_agree hC hmod A) p

/-- Entrywise series characterization of `schurActionCLM`. -/
theorem schurActionCLM_def [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H) (k : X) :
    schurActionCLM hC hmod A p f k = ∑' l : X, A k l (f l) := by
  classical
  rw [schurActionCLM]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [Interpolation.weightedLpInterpOneTopCLM_top]; rfl
  · have hhas := Interpolation.weightedLpInterpOneTopCLM_hasSum_coord (schurActionOneCLM hC hmod A)
      (schurActionTopCLM hC hmod A) (schurAction_agree hC hmod A) hp f k
    have hfun : (fun i : X ↦ schurActionOneCLM hC hmod A
        (SequenceSpace.WeightedLp.single 1 i (f i)) k) = fun i : X ↦ A k i (f i) :=
      funext fun i ↦ schurAction_single_eq (m := m) (p := 1) A i (f i) k
    rw [hfun] at hhas
    exact hhas.tsum_eq.symm

/-- Entrywise series identity `(schurActionCLM hC hmod A p f) k = ∑' l, A k l (f l)` valid
for **all** `1 ≤ p ≤ ∞`, including `p = ∞`. -/
@[simp, grind =] theorem schurActionCLM_apply [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H) (k : X) :
    schurActionCLM hC hmod A p f k = ∑' l : X, A k l (f l) :=
  schurActionCLM_def hC hmod A p f k

/-- Operator norm bound `‖schurActionCLM hC hmod A p‖ ≤ C * ‖A‖` for all `1 ≤ p ≤ ∞`. -/
theorem norm_schurActionCLM_le [Fact (∀ x, 0 < ν x)] [Fact (∀ k : X, 0 < m k.1)]
    {C : ℝ} (hC : 0 < C) (hmod : ∀ x y, m (x + y) ≤ C * m x * ν y)
    (A : SchurMatrix ν 1 X H) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖schurActionCLM hC hmod A p‖ ≤ C * ‖A‖ := by
  classical
  have h1 : ‖schurActionOneCLM hC hmod A‖ ≤ C * ‖A‖ := by
    rw [schurActionOneCLM]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC.le (norm_nonneg A)) _
  have htop : ‖schurActionTopCLM hC hmod A‖ ≤ C * ‖A‖ := by
    rw [schurActionTopCLM]
    exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hC.le (norm_nonneg A)) _
  rw [schurActionCLM]
  exact (Interpolation.norm_weightedLpInterpOneTopCLM_le_max _ _ _ p).trans (max_le h1 htop)

/-- **Operator-valued Schur's test**: 1-to-1 formulation for an
admissible weight `ν` and a `ν`-moderate positive weight `m`. -/
theorem schurImpliesBounded (hν : WeightSpace.IsAdmissibleWeight ν)
    [Fact (∀ k : X, 0 < m k.1)] (hm_mod : WeightSpace.IsModerateWeight m ν)
    (A : SchurMatrix ν 1 X H) :
    ∃ C > 0, ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
      ∃ T : SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H →L[ℂ]
          SequenceSpace.WeightedLp p (fun k : X ↦ m k.1) Fact.out H,
        (∀ f k, T f k = ∑' l : X, A k l (f l)) ∧ ‖T‖ ≤ C * ‖A‖ := by
  have : Fact (∀ x, 0 < ν x) := ⟨hν.isPosWeight⟩
  obtain ⟨C, hC, hmod⟩ := hm_mod
  exact ⟨C, hC, fun p _ ↦ ⟨schurActionCLM hC hmod A p,
    schurActionCLM_apply hC hmod A p, norm_schurActionCLM_le hC hmod A p⟩⟩

local instance instFactConstOnePos : Fact (∀ _ : X, (0 : ℝ) < 1) := ⟨fun _ ↦ zero_lt_one⟩

omit [CompleteSpace H] in
private def hilbertSeqEquiv :
    SequenceSpace.WeightedLp 2 (fun _ : X ↦ (1 : ℝ)) Fact.out H ≃ₗᵢ[ℂ] HilbertSeq X H :=
  SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv ℂ 2 (fun _ : X ↦ (1 : ℝ)) Fact.out H

omit [CompleteSpace H] in
private lemma hilbertSeqEquiv_apply
    (f : SequenceSpace.WeightedLp 2 (fun _ : X ↦ (1 : ℝ)) Fact.out H)
    (k : X) : (hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H) f k = f k := by
  rw [hilbertSeqEquiv, SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv_apply,
    RCLike.ofReal_one, one_smul]

omit [CompleteSpace H] in
private lemma hilbertSeqEquiv_symm_apply (f : HilbertSeq X H) (l : X) :
    (hilbertSeqEquiv : SequenceSpace.WeightedLp 2 (fun _ : X ↦ (1 : ℝ)) Fact.out H ≃ₗᵢ[ℂ]
      HilbertSeq X H).symm f l = f l := by
  rw [hilbertSeqEquiv, SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv_symm_apply,
    RCLike.ofReal_one, inv_one, one_smul]

private abbrev constOneWt (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ 1

omit [CompleteSpace H] in
private lemma constOneWt_mod (h1 : ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ ν x)
    (x y : EuclideanSpace ℝ (Fin d)) :
    constOneWt d (x + y) ≤ 1 * constOneWt d x * ν y := by
  simpa only [constOneWt, one_mul] using h1 y

private def toOpLM [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x) :
    SchurMatrix ν 1 X H →ₗ[ℂ] BoundedHilbertSeqOp X H :=
  let e : SequenceSpace.WeightedLp 2 (fun _ : X ↦ (1 : ℝ)) Fact.out H ≃ₗᵢ[ℂ] HilbertSeq X H :=
    hilbertSeqEquiv
  { toFun A := e.toLinearIsometry.toContinuousLinearMap ∘L
      schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2 ∘L
      e.symm.toLinearIsometry.toContinuousLinearMap
    map_add' A B := ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun k ↦ by
      change e (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) (A + B) 2
          (e.symm f)) k =
        e (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2
          (e.symm f)) k +
        e (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) B 2
          (e.symm f)) k
      simp only [e, hilbertSeqEquiv_apply, schurActionCLM_apply, hilbertSeqEquiv_symm_apply,
        add_apply]
      have hs (M : SchurMatrix ν 1 X H) :=
        (summable_schurAction (m := constOneWt d) zero_lt_one (constOneWt_mod h1) M
          (e.symm f) k).congr fun l ↦ by rw [hilbertSeqEquiv_symm_apply]
      exact (hs A).tsum_add (hs B)
    map_smul' c A := ContinuousLinearMap.ext fun f ↦ lp.ext <| funext fun k ↦ by
      change e (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) (c • A) 2
          (e.symm f)) k =
        c • e (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2
          (e.symm f)) k
      simp only [e, hilbertSeqEquiv_apply, schurActionCLM_apply, hilbertSeqEquiv_symm_apply,
        smul_apply]
      have hs := (summable_schurAction (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A
        (e.symm f) k).congr fun l ↦ by rw [hilbertSeqEquiv_symm_apply]
      exact (hs.hasSum.const_smul c).tsum_eq }

private lemma norm_toOpLM_le [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) : ‖toOpLM h1 A‖ ≤ 1 * ‖A‖ := by
  rw [one_mul]; refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun f ↦ ?_
  change ‖(hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H)
    (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2
      ((hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H).symm f))‖ ≤ ‖A‖ * ‖f‖
  rw [(hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H).norm_map _]
  refine ((schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2).le_opNorm
    _).trans ?_
  rw [(hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H).symm.norm_map f]
  exact mul_le_mul_of_nonneg_right ((norm_schurActionCLM_le (m := constOneWt d) zero_lt_one
    (constOneWt_mod h1) A 2).trans_eq (one_mul _)) (norm_nonneg f)

/-- Continuous linear embedding `toOpCLM : SchurMatrix ν 1 X H →L[ℂ] BoundedHilbertSeqOp X H`
when `1 ≤ ν x` everywhere. -/
def toOpCLM [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x) :
    SchurMatrix ν 1 X H →L[ℂ] BoundedHilbertSeqOp X H :=
  { toFun := fun A ↦ (SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv ℂ 2
        (fun _ : X ↦ (1 : ℝ)) Fact.out H).toLinearIsometry.toContinuousLinearMap ∘L
      schurActionCLM (m := fun _ ↦ (1 : ℝ)) zero_lt_one (fun _ _ ↦ by simpa using h1 _) A 2 ∘L
      (SequenceSpace.WeightedLp.rclikeLinearIsometryEquiv ℂ 2
        (fun _ : X ↦ (1 : ℝ)) Fact.out H).symm.toLinearIsometry.toContinuousLinearMap
    map_add' := fun A B ↦ by exact (toOpLM h1).map_add A B
    map_smul' := fun c A ↦ by exact (toOpLM h1).map_smul c A
    cont := by exact AddMonoidHomClass.continuous_of_bound (toOpLM h1) 1 (norm_toOpLM_le h1) }

/-- Coordinate characterization of `toOpCLM`. -/
theorem toOpCLM_def [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) (f : HilbertSeq X H) (k : X) :
    toOpCLM h1 A f k = ∑' l : X, A k l (f l) := by
  change (hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H)
    (schurActionCLM (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A 2
      ((hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H).symm f)) k = _
  rw [hilbertSeqEquiv_apply, schurActionCLM_apply]
  exact tsum_congr fun l ↦ by rw [hilbertSeqEquiv_symm_apply]

/-- Coordinate evaluation of `toOpCLM h1 A f k`. -/
@[simp, grind =] theorem toOpCLM_apply_apply [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) (f : HilbertSeq X H) (k : X) :
    toOpCLM h1 A f k = ∑' l : X, A k l (f l) := toOpCLM_def h1 A f k

/-- Strong operator convergence of `toOpCLM h1 A f k`. -/
theorem hasSum_toOpCLM_apply [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) (f : HilbertSeq X H) (k : X) :
    HasSum (fun l : X ↦ A k l (f l)) (toOpCLM h1 A f k) := by
  rw [toOpCLM_apply_apply h1 A f k]
  exact ((summable_schurAction (m := constOneWt d) zero_lt_one (constOneWt_mod h1) A
    ((hilbertSeqEquiv : _ ≃ₗᵢ[ℂ] HilbertSeq X H).symm f) k).congr fun l ↦ by
      rw [hilbertSeqEquiv_symm_apply]).hasSum

/-- The canonical operator matrix of `toOpCLM h1 A` equals `A.toMatrix`. -/
theorem opMatrix_toOpCLM [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) : InnerProductSpace.opMatrix (toOpCLM h1 A) = A.toMatrix :=
  (InnerProductSpace.eq_opMatrix_of_hasSum (toOpCLM h1 A) A.toMatrix
    (hasSum_toOpCLM_apply h1 A)).symm

/-- Entrywise operator matrix evaluation of `toOpCLM`. -/
@[simp, grind =] theorem opMatrix_toOpCLM_apply [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) (k l : X) :
    InnerProductSpace.opMatrix (toOpCLM h1 A) k l = A k l := by
  rw [opMatrix_toOpCLM, toMatrix_apply]

/-- Contractive operator bound `‖toOpCLM h1 A‖ ≤ ‖A‖`. -/
theorem norm_toOpCLM_apply_le [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) : ‖toOpCLM h1 A‖ ≤ ‖A‖ :=
  (norm_toOpLM_le h1 A).trans_eq (one_mul _)

/-- Injectivity of `toOpCLM h1`. -/
theorem toOpCLM_injective [Fact (∀ x, 0 < ν x)] (h1 : ∀ x, 1 ≤ ν x) :
    Function.Injective (toOpCLM h1 : SchurMatrix ν 1 X H → BoundedHilbertSeqOp X H) :=
  fun A B hAB ↦ ext fun k l ↦ by
    rw [← opMatrix_toOpCLM_apply h1 A k l, hAB, opMatrix_toOpCLM_apply]

end SchursTest

end SchurMatrix
end Papers.arxiv_2407_16416
