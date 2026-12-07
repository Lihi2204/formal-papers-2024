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

public import Papers.arxiv_2407_16416.SchurInverseClosed

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# General Off-Diagonal Decay Spaces and Repaired Lemma 4.1 for arXiv:2407.16416

Formalization of the first half of Section 4
of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*
(`arXiv:2407.16416`), proved purely under standard Lean axioms.

## Main declarations

* `JaffardMatrix`: off-diagonal decay Banach space `J_ν(X; B(H))`,
  isometric equivalence to `ℓ^∞_{ν(k-l)}(X × X; B(H))`, and completeness.
* `JaffardMatrix.toUnweightedSchur`, `JaffardMatrix.toOpOfV1`, `JaffardMatrix.mulOfSubconv`,
  `JaffardMatrix.polyWeight_satisfies_v1_v2`: repaired Lemma 4.1 (`\label{lemmaalgebrageneral}`,
  repaired `\label{generalv2}`) and Remark 4.2.
* `JaffardMatrix.jaffardOpNorm`, `JaffardMatrix.jaffardSymOpNorm`: equivalent left-regular
  operator norm and symmetrized Banach `⋆`-algebra norm.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-- Weighted off-diagonal decay matrix space `J_ν(X; B(H))`. -/
structure JaffardMatrix {d : ℕ} (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ where
  ofMatrix ::
  /-- Underlying `B(H)`-valued matrix. -/
  toMatrix : OpMatrix X H
  /-- Finiteness of the weighted supremum norm `jaffardENorm ν X toMatrix`. -/
  jaffardENorm_lt_top : jaffardENorm ν X toMatrix < ∞

namespace JaffardMatrix

section BanachSpace

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

instance instFunLike : FunLike (JaffardMatrix ν X H) X (X → (H →L[ℂ] H)) where
  coe := JaffardMatrix.toMatrix
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for `JaffardMatrix`: matrices agree iff all entries agree. -/
@[ext] theorem ext {A B : JaffardMatrix ν X H} (h : ∀ k l, A k l = B k l) : A = B :=
  DFunLike.ext A B fun k ↦ funext fun l ↦ h k l

/-- Definitional identification of `toMatrix` with function coercion. -/
theorem toMatrix_def (A : JaffardMatrix ν X H) : A.toMatrix = ⇑A := rfl
/-- Entrywise evaluation of `toMatrix`. -/
@[simp, grind =] theorem toMatrix_apply (A : JaffardMatrix ν X H) (k l : X) :
    A.toMatrix k l = A k l := rfl
/-- Entrywise evaluation of `JaffardMatrix.ofMatrix`. -/
@[simp, grind =] theorem coe_ofMatrix (M : OpMatrix X H) (hM : jaffardENorm ν X M < ∞)
    (k l : X) : (ofMatrix M hM : JaffardMatrix ν X H) k l = M k l := rfl

instance instNorm : Norm (JaffardMatrix ν X H) where
  norm A := (jaffardENorm ν X A.toMatrix).toReal

/-- Definitional formula for the norm on `JaffardMatrix`. -/
theorem norm_def (A : JaffardMatrix ν X H) : ‖A‖ = (jaffardENorm ν X A.toMatrix).toReal := rfl
/-- Extended-real identity `ENNReal.ofReal ‖A‖ = jaffardENorm ν X A.toMatrix`. -/
theorem ofReal_norm_eq_jaffardENorm (A : JaffardMatrix ν X H) :
    ENNReal.ofReal ‖A‖ = jaffardENorm ν X A.toMatrix := by
  rw [norm_def, ENNReal.ofReal_toReal A.jaffardENorm_lt_top.ne]
/-- Norm upper bound from an extended `jaffardENorm` upper bound. -/
theorem norm_le_of_jaffardENorm_le {C : ℝ} (hC : 0 ≤ C) (A : JaffardMatrix ν X H)
    (h : jaffardENorm ν X A.toMatrix ≤ ENNReal.ofReal C) : ‖A‖ ≤ C :=
  (ENNReal.ofReal_le_ofReal_iff hC).mp (by rwa [ofReal_norm_eq_jaffardENorm])

lemma jaffardENorm_add_le (M N : OpMatrix X H) :
    jaffardENorm ν X (M + N) ≤ jaffardENorm ν X M + jaffardENorm ν X N := by
  rw [jaffardENorm_def, jaffardENorm_def, jaffardENorm_def]
  refine iSup₂_le fun k l ↦ ?_
  rcases le_total (ν (k.1 - l.1)) 0 with hneg | hpos
  · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _))]
    exact bot_le
  · calc ENNReal.ofReal (ν (k.1 - l.1) * ‖(M + N) k l‖)
        ≤ ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖ + ν (k.1 - l.1) * ‖N k l‖) :=
          ENNReal.ofReal_le_ofReal (by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hpos)
      _ = ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) + ENNReal.ofReal (ν (k.1 - l.1) * ‖N k l‖) :=
          ENNReal.ofReal_add (mul_nonneg hpos (norm_nonneg _)) (mul_nonneg hpos (norm_nonneg _))
      _ ≤ (⨆ k' : X, ⨆ l' : X, ENNReal.ofReal (ν (k'.1 - l'.1) * ‖M k' l'‖)) +
            (⨆ k' : X, ⨆ l' : X, ENNReal.ofReal (ν (k'.1 - l'.1) * ‖N k' l'‖)) :=
          add_le_add
            (le_iSup₂ (f := fun k' l' : X ↦ ENNReal.ofReal (ν (k'.1 - l'.1) * ‖M k' l'‖)) k l)
            (le_iSup₂ (f := fun k' l' : X ↦ ENNReal.ofReal (ν (k'.1 - l'.1) * ‖N k' l'‖)) k l)

lemma jaffardENorm_smul_le (c : ℂ) (M : OpMatrix X H) :
    jaffardENorm ν X (c • M) ≤ ENNReal.ofReal ‖c‖ * jaffardENorm ν X M := by
  rw [jaffardENorm_def, jaffardENorm_def]
  refine iSup₂_le fun k l ↦ ?_
  calc ENNReal.ofReal (ν (k.1 - l.1) * ‖(c • M) k l‖)
      ≤ ENNReal.ofReal (‖c‖ * (ν (k.1 - l.1) * ‖M k l‖)) :=
        ENNReal.ofReal_le_ofReal (by
          rw [Pi.smul_apply, Pi.smul_apply, norm_smul]; exact le_of_eq (by ring))
    _ = ENNReal.ofReal ‖c‖ * ENNReal.ofReal (ν (k.1 - l.1) * ‖M k l‖) :=
        ENNReal.ofReal_mul (norm_nonneg c)
    _ ≤ ENNReal.ofReal ‖c‖ * ⨆ k' : X, ⨆ l' : X, ENNReal.ofReal (ν (k'.1 - l'.1) * ‖M k' l'‖) :=
        mul_le_mul_of_nonneg_left
          (le_iSup₂ (f := fun k' l' : X ↦ ENNReal.ofReal (ν (k'.1 - l'.1) * ‖M k' l'‖)) k l)
          bot_le

instance instZero : Zero (JaffardMatrix ν X H) :=
  ⟨ofMatrix 0 (by simp [jaffardENorm_def])⟩
@[simp, grind =] theorem zero_apply (k l : X) : (0 : JaffardMatrix ν X H) k l = 0 := rfl

instance instNeg : Neg (JaffardMatrix ν X H) :=
  ⟨fun A ↦ ofMatrix (-⇑A) (by
    simpa only [jaffardENorm_def, toMatrix_apply, Pi.neg_apply, norm_neg] using
      A.jaffardENorm_lt_top)⟩
@[simp, grind =] theorem neg_apply (A : JaffardMatrix ν X H) (k l : X) : (-A) k l = -A k l := rfl

instance instAdd : Add (JaffardMatrix ν X H) :=
  ⟨fun A B ↦ ofMatrix (⇑A + ⇑B) ((jaffardENorm_add_le A.toMatrix B.toMatrix).trans_lt
    (ENNReal.add_lt_top.mpr ⟨A.jaffardENorm_lt_top, B.jaffardENorm_lt_top⟩))⟩
@[simp, grind =] theorem add_apply (A B : JaffardMatrix ν X H) (k l : X) :
    (A + B) k l = A k l + B k l := rfl

instance instSub : Sub (JaffardMatrix ν X H) :=
  ⟨fun A B ↦ ofMatrix (⇑A - ⇑B) (by
    rw [sub_eq_add_neg]
    exact (jaffardENorm_add_le A.toMatrix (-B.toMatrix)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨A.jaffardENorm_lt_top, by
        simpa only [jaffardENorm_def, Pi.neg_apply, norm_neg, toMatrix_apply] using
          B.jaffardENorm_lt_top⟩))⟩
@[simp, grind =] theorem sub_apply (A B : JaffardMatrix ν X H) (k l : X) :
    (A - B) k l = A k l - B k l := rfl

instance instSMulNat : SMul ℕ (JaffardMatrix ν X H) :=
  ⟨fun n A ↦ ofMatrix (n • ⇑A) (by
    rw [show n • ⇑A = (n : ℂ) • ⇑A from funext₂ fun _ _ ↦ (Nat.cast_smul_eq_nsmul ℂ n _).symm]
    exact (jaffardENorm_smul_le (n : ℂ) _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.jaffardENorm_lt_top))⟩
instance instSMulInt : SMul ℤ (JaffardMatrix ν X H) :=
  ⟨fun n A ↦ ofMatrix (n • ⇑A) (by
    rw [show n • ⇑A = (n : ℂ) • ⇑A from funext₂ fun _ _ ↦ (Int.cast_smul_eq_zsmul ℂ n _).symm]
    exact (jaffardENorm_smul_le (n : ℂ) _).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.jaffardENorm_lt_top))⟩

instance instAddCommGroup : AddCommGroup (JaffardMatrix ν X H) :=
  Function.Injective.addCommGroup (DFunLike.coe : JaffardMatrix ν X H → X → X → (H →L[ℂ] H))
    DFunLike.coe_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instSMul : SMul ℂ (JaffardMatrix ν X H) :=
  ⟨fun c A ↦ ofMatrix (c • ⇑A) ((jaffardENorm_smul_le c A.toMatrix).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top A.jaffardENorm_lt_top))⟩
@[simp, grind =] theorem smul_apply (c : ℂ) (A : JaffardMatrix ν X H) (k l : X) :
    (c • A) k l = c • A k l := rfl
instance instModule : Module ℂ (JaffardMatrix ν X H) :=
  Function.Injective.module ℂ
    ⟨⟨(DFunLike.coe : JaffardMatrix ν X H → X → X → (H →L[ℂ] H)), rfl⟩, fun _ _ ↦ rfl⟩
    DFunLike.coe_injective fun _ _ ↦ rfl

section PosWeightNorm

/-- Single-entry weighted bound `ν(k - l) * ‖A k l‖ ≤ ‖A‖`. -/
theorem weight_mul_norm_apply_le_norm (A : JaffardMatrix ν X H) (k l : X) :
    ν (k.1 - l.1) * ‖A k l‖ ≤ ‖A‖ := by
  have hnn : 0 ≤ ‖A‖ := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff hnn, ofReal_norm_eq_jaffardENorm]
  exact ofReal_weight_mul_norm_le_jaffardENorm ν X A.toMatrix k l

variable [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]

/-- Exact entrywise bound `‖A k l‖ ≤ ‖A‖ * (ν (k - l))⁻¹`. -/
theorem norm_entry_le (A : JaffardMatrix ν X H) (k l : X) :
    ‖A k l‖ ≤ ‖A‖ * (ν (k.1 - l.1))⁻¹ := by
  have hpos : 0 < ν (k.1 - l.1) := (Fact.out : ∀ x, 0 < ν x) _
  calc ‖A k l‖ = (ν (k.1 - l.1) * ‖A k l‖) * (ν (k.1 - l.1))⁻¹ := by
        rw [mul_comm (ν _), mul_inv_cancel_right₀ hpos.ne']
    _ ≤ ‖A‖ * (ν (k.1 - l.1))⁻¹ :=
        mul_le_mul_of_nonneg_right (weight_mul_norm_apply_le_norm A k l) (inv_nonneg.mpr hpos.le)

/-- Uniform norm characterization `‖A‖ = ⨆ p : X × X, ν (p.1 - p.2) * ‖A p.1 p.2‖`. -/
theorem norm_eq_iSup (A : JaffardMatrix ν X H) :
    ‖A‖ = ⨆ p : X × X, ν (p.1.1 - p.2.1) * ‖A p.1 p.2‖ := by
  refine le_antisymm ?_ ?_
  · refine norm_le_of_jaffardENorm_le (Real.iSup_nonneg fun p ↦
        mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _)) A ?_
    rw [jaffardENorm_def]
    refine iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal ?_
    exact le_ciSup
      ⟨‖A‖, by rintro _ ⟨q, rfl⟩; exact weight_mul_norm_apply_le_norm A q.1 q.2⟩ (k, l)
  · exact Real.iSup_le (fun p ↦ weight_mul_norm_apply_le_norm A p.1 p.2) ENNReal.toReal_nonneg

instance instNormedAddCommGroup : NormedAddCommGroup (JaffardMatrix ν X H) :=
  fast_instance% AddGroupNorm.toNormedAddCommGroup
    { toFun := norm
      map_zero' := by
        rw [norm_def, jaffardENorm_def]
        simp [toMatrix_apply]
      neg' := fun A ↦ by
        rw [norm_def, norm_def, jaffardENorm_def, jaffardENorm_def]
        simp [toMatrix_apply]
      add_le' := fun A B ↦ by
        have hnn : ∀ M : JaffardMatrix ν X H, 0 ≤ ‖M‖ := fun _ ↦ ENNReal.toReal_nonneg
        rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnn A) (hnn B)),
          ofReal_norm_eq_jaffardENorm, ENNReal.ofReal_add (hnn A) (hnn B),
          ofReal_norm_eq_jaffardENorm, ofReal_norm_eq_jaffardENorm]
        exact jaffardENorm_add_le A.toMatrix B.toMatrix
      eq_zero_of_map_eq_zero' := fun A hA ↦ by
        refine ext fun k l ↦ ?_
        have h := weight_mul_norm_apply_le_norm A k l
        rw [hA] at h
        have hpos : 0 < ν (k.1 - l.1) := (Fact.out : ∀ x, 0 < ν x) _
        have h0 : ‖A k l‖ ≤ 0 := nonpos_of_mul_nonpos_right h hpos
        rw [zero_apply]
        exact norm_le_zero_iff.mp h0 }

instance instIsBoundedSMul : IsBoundedSMul ℂ (JaffardMatrix ν X H) :=
  IsBoundedSMul.of_norm_smul_le fun c A ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg c) (norm_nonneg A)),
      ofReal_norm_eq_jaffardENorm, ENNReal.ofReal_mul (norm_nonneg c),
      ofReal_norm_eq_jaffardENorm]
    exact jaffardENorm_smul_le c A.toMatrix

instance instNormedSpace : NormedSpace ℂ (JaffardMatrix ν X H) where
  norm_smul_le := norm_smul_le

/-- Isometric equivalence `J_ν(X; B(H)) ≃ₗᵢ[ℂ] ℓ^∞_{ν(k-l)}(X × X; B(H))`. -/
def weightedLpEquiv :
    JaffardMatrix ν X H ≃ₗᵢ[ℂ]
      SequenceSpace.WeightedLp ∞ (fun p : X × X ↦ ν (p.1.1 - p.2.1))
        (fun p ↦ (Fact.out : ∀ x, 0 < ν x) (p.1.1 - p.2.1)) (H →L[ℂ] H) where
  toFun A := SequenceSpace.WeightedLp.ofMemℓp (fun p : X × X ↦ A p.1 p.2) (memℓp_infty ⟨‖A‖, by
    rintro _ ⟨p, rfl⟩
    simpa only [Real.norm_of_nonneg (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le
      (norm_nonneg _))] using weight_mul_norm_apply_le_norm A p.1 p.2⟩)
  invFun f := ofMatrix (fun k l ↦ f (k, l)) <| by
    have hle : jaffardENorm ν X (fun k l ↦ f (k, l)) ≤ ENNReal.ofReal ‖f‖ := by
      rw [jaffardENorm_def]
      exact iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal
        (SequenceSpace.WeightedLp.norm_mul_apply_le_norm ENNReal.top_ne_zero f (k, l))
    exact hle.trans_lt ENNReal.ofReal_lt_top
  left_inv _ := ext fun _ _ ↦ rfl
  right_inv _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  map_add' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  map_smul' _ _ := SequenceSpace.WeightedLp.ext fun _ ↦ rfl
  norm_map' A := by
    let y : SequenceSpace.WeightedLp ∞ (fun p : X × X ↦ ν (p.1.1 - p.2.1))
        (fun p ↦ (Fact.out : ∀ x, 0 < ν x) (p.1.1 - p.2.1)) (H →L[ℂ] H) :=
      SequenceSpace.WeightedLp.ofMemℓp (fun p : X × X ↦ A p.1 p.2) (memℓp_infty ⟨‖A‖, by
        rintro _ ⟨p, rfl⟩
        simpa only [Real.norm_of_nonneg (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le
          (norm_nonneg _))] using weight_mul_norm_apply_le_norm A p.1 p.2⟩)
    refine (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg y) (norm_nonneg A)).mp ?_
    change ENNReal.ofReal ‖y‖ = ENNReal.ofReal ‖A‖
    rw [← lpENorm_eq_ofReal_weightedLp_norm y, lpENorm_top, ofReal_norm_eq_jaffardENorm,
      jaffardENorm_def]
    refine le_antisymm (iSup_le fun p ↦ le_iSup₂ (f := fun k l ↦
      ENNReal.ofReal (ν (k.1 - l.1) * ‖A k l‖)) p.1 p.2) (iSup₂_le fun k l ↦ ?_)
    exact le_iSup (fun p : X × X ↦ ENNReal.ofReal (ν (p.1.1 - p.2.1) * ‖y p‖)) (k, l)

instance instCompleteSpace [CompleteSpace H] : CompleteSpace (JaffardMatrix ν X H) :=
  (weightedLpEquiv (ν := ν) (X := X) (H := H)).toIsometryEquiv.completeSpace_iff.mpr
    inferInstance

end PosWeightNorm
end BanachSpace

section RepairedLemma41AndStarAlgebra

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local instance instFactOnePos : Fact (∀ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) < 1) :=
  ⟨fun _ ↦ zero_lt_one⟩

/-- **Lemma 4.1, Part 1**:
if `ν` is symmetric and `∑' l, (ν (k - l))⁻¹ ≤ M` uniformly over `k ∈ X`, then
`J_ν(X; B(H)) ⊆ S^1(X; B(H))` continuously with `‖A‖_{S^1} ≤ M * ‖A‖_{J_ν}`. -/
def toUnweightedSchur [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M) :
    JaffardMatrix ν X H →L[ℂ]
      SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H :=
  have hcol (l : X) : Summable (fun k : X ↦ (ν (k.1 - l.1))⁻¹) ∧
      ∑' k : X, (ν (k.1 - l.1))⁻¹ ≤ M := by
    have heq : (fun k : X ↦ (ν (k.1 - l.1))⁻¹) = fun k : X ↦ (ν (l.1 - k.1))⁻¹ := funext fun k ↦ by
      rw [← (Fact.out : WeightSpace.IsSymmWeight ν) (k.1 - l.1), neg_sub]
    rw [heq]; exact hv1 l
  have hbd (A : JaffardMatrix ν X H) :
      schurENorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X A.toMatrix ≤
        ENNReal.ofReal (M * ‖A‖) := by
    rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
    refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
    · have hs := (hv1 k).1.mul_left ‖A‖
      calc ∑' l : X, ENNReal.ofReal (1 * ‖A k l‖)
          ≤ ∑' l : X, ENNReal.ofReal (‖A‖ * (ν (k.1 - l.1))⁻¹) :=
            tsum_le_tsum fun l ↦ ENNReal.ofReal_le_ofReal (by
              rw [one_mul]; exact A.norm_entry_le k l)
        _ = ENNReal.ofReal (∑' l : X, ‖A‖ * (ν (k.1 - l.1))⁻¹) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun l ↦ mul_nonneg (norm_nonneg A)
              (inv_nonneg.mpr ((Fact.out : ∀ x, 0 < ν x) _).le)) hs).symm
        _ ≤ ENNReal.ofReal (M * ‖A‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [tsum_mul_left, mul_comm ‖A‖]
            exact mul_le_mul_of_nonneg_right (hv1 k).2 (norm_nonneg A)
    · have hs := (hcol l).1.mul_left ‖A‖
      calc ∑' k : X, ENNReal.ofReal (1 * ‖A k l‖)
          ≤ ∑' k : X, ENNReal.ofReal (‖A‖ * (ν (k.1 - l.1))⁻¹) :=
            tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (by
              rw [one_mul]; exact A.norm_entry_le k l)
        _ = ENNReal.ofReal (∑' k : X, ‖A‖ * (ν (k.1 - l.1))⁻¹) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (norm_nonneg A)
              (inv_nonneg.mpr ((Fact.out : ∀ x, 0 < ν x) _).le)) hs).symm
        _ ≤ ENNReal.ofReal (M * ‖A‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [tsum_mul_left, mul_comm ‖A‖]
            exact mul_le_mul_of_nonneg_right (hcol l).2 (norm_nonneg A)
  LinearMap.mkContinuous
    { toFun A := SchurMatrix.ofMatrix A.toMatrix ((hbd A).trans_lt ENNReal.ofReal_lt_top)
      map_add' _ _ := SchurMatrix.ext fun _ _ ↦ rfl
      map_smul' _ _ := SchurMatrix.ext fun _ _ ↦ rfl }
    M fun A ↦ SchurMatrix.norm_le_of_schurENorm_le (mul_nonneg hM_pos.le (norm_nonneg A)) _ (hbd A)

/-- Entrywise evaluation of `JaffardMatrix.toUnweightedSchur`. -/
@[simp, grind =] theorem toUnweightedSchur_apply [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSymmWeight ν)] {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M)
    (A : JaffardMatrix ν X H) (k l : X) :
    toUnweightedSchur hM_pos hv1 A k l = A k l := by
  rw [toUnweightedSchur]; rfl

/-- Boundedness `‖A‖_{S^1} ≤ M * ‖A‖_{J_ν}`. -/
theorem norm_toUnweightedSchur_le [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M)
    (A : JaffardMatrix ν X H) :
    ‖toUnweightedSchur hM_pos hv1 A‖ ≤ M * ‖A‖ :=
  (toUnweightedSchur hM_pos hv1).le_opNorm A |>.trans
    (mul_le_mul_of_nonneg_right (by
      rw [toUnweightedSchur]; exact LinearMap.mkContinuous_norm_le _ hM_pos.le _) (norm_nonneg A))

/-- Continuous linear embedding `J_ν(X; B(H)) →L[ℂ] B(ℓ²(X; H))` under `(\ref{generalv1})`. -/
def toOpOfV1 [CompleteSpace H] [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M) :
    JaffardMatrix ν X H →L[ℂ] BoundedHilbertSeqOp X H :=
  (SchurMatrix.toOpCLM (d := d) (ν := fun _ ↦ (1 : ℝ)) (X := X) (H := H)
    (fun _ ↦ le_rfl)).comp (toUnweightedSchur hM_pos hv1)

/-- Operator matrix of `toOpOfV1 A` equals `A.toMatrix`. -/
@[simp, grind =] theorem opMatrix_toOpOfV1_apply [CompleteSpace H]
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M)
    (A : JaffardMatrix ν X H) (k l : X) :
    InnerProductSpace.opMatrix (toOpOfV1 hM_pos hv1 A) k l = A k l := by
  rw [toOpOfV1, ContinuousLinearMap.comp_apply, SchurMatrix.opMatrix_toOpCLM_apply,
    toUnweightedSchur_apply]

/-- Injectivity of `toOpOfV1`. -/
theorem toOpOfV1_injective [CompleteSpace H]
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    {M : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M) :
    Function.Injective (toOpOfV1 (X := X) (H := H) hM_pos hv1) := fun _ _ h ↦
  ext fun k l ↦ by
    rw [← opMatrix_toOpOfV1_apply hM_pos hv1, h, opMatrix_toOpOfV1_apply]

section StarAndSubconvolutive

/-- Unit matrix `1` in `JaffardMatrix ν X H`. -/
instance instOne : One (JaffardMatrix ν X H) :=
  ⟨ofMatrix (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp X H)) (by
    have hbd : jaffardENorm ν X (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp X H)) ≤
        ENNReal.ofReal (ν 0 * ‖(1 : H →L[ℂ] H)‖) := by
      rw [jaffardENorm_def]
      refine iSup₂_le fun k l ↦ ?_
      by_cases hkl : k = l
      · subst hkl; rw [InnerProductSpace.opMatrix_one_self, sub_self]
      · rw [InnerProductSpace.opMatrix_one_ne hkl, norm_zero, mul_zero, ENNReal.ofReal_zero]
        exact bot_le
    exact hbd.trans_lt ENNReal.ofReal_lt_top)⟩

@[simp, grind =] theorem one_apply_self (k : X) : (1 : JaffardMatrix ν X H) k k = 1 :=
  InnerProductSpace.opMatrix_one_self k
theorem one_apply_ne {k l : X} (hkl : k ≠ l) : (1 : JaffardMatrix ν X H) k l = 0 :=
  InnerProductSpace.opMatrix_one_ne hkl
theorem norm_one_le [Fact (∀ x, 0 < ν x)] : ‖(1 : JaffardMatrix ν X H)‖ ≤ ν 0 :=
  norm_le_of_jaffardENorm_le ((Fact.out : ∀ x, 0 < ν x) 0).le (1 : JaffardMatrix ν X H) (by
    rw [jaffardENorm_def]
    refine iSup₂_le fun k l ↦ ?_
    by_cases hkl : k = l
    · subst hkl
      rw [toMatrix_apply, one_apply_self, sub_self]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_right ((Fact.out : ∀ x, 0 < ν x) 0).le ContinuousLinearMap.norm_id_le)
    · rw [toMatrix_apply, one_apply_ne hkl, norm_zero, mul_zero, ENNReal.ofReal_zero]
      exact bot_le)

section StarStructure

variable [CompleteSpace H] [Fact (WeightSpace.IsSymmWeight ν)]

/-- Transpose-adjoint involution on `JaffardMatrix ν X H` when `ν` is symmetric. -/
instance instStar : Star (JaffardMatrix ν X H) :=
  ⟨fun A ↦ ofMatrix (opMatrixStar A.toMatrix) (by
    rw [jaffardENorm_opMatrixStar Fact.out]; exact A.jaffardENorm_lt_top)⟩

@[simp, grind =] theorem star_apply (A : JaffardMatrix ν X H) (k l : X) :
    (star A) k l = (A l k).adjoint := by
  change opMatrixStar A.toMatrix k l = _; rw [opMatrixStar_apply]; rfl

theorem norm_star_eq (A : JaffardMatrix ν X H) : ‖star A‖ = ‖A‖ := by
  rw [norm_def, norm_def, show (star A).toMatrix = opMatrixStar A.toMatrix from rfl,
    jaffardENorm_opMatrixStar Fact.out]

instance instStarAddMonoid : StarAddMonoid (JaffardMatrix ν X H) where
  __ := instStar
  star_involutive A := ext fun k l ↦ by
    rw [star_apply, star_apply, ContinuousLinearMap.adjoint_adjoint]
  star_add A B := ext fun k l ↦ by
    rw [star_apply, add_apply, add_apply, star_apply, star_apply, map_add]

instance instNormedStarGroup [Fact (∀ x, 0 < ν x)] : NormedStarGroup (JaffardMatrix ν X H) where
  norm_star_le A := (norm_star_eq A).le

instance instStarModule : StarModule ℂ (JaffardMatrix ν X H) where
  star_smul c A := ext fun k l ↦ by
    rw [star_apply, smul_apply, smul_apply, star_apply]
    exact (ContinuousLinearMap.adjoint.map_smulₛₗ c (A l k)).trans (by simp)

end StarStructure

/-- Subconvolutivity predicate (repaired `(\ref{generalv2})`) on `X`:
`∑' n, (ν (k - n))⁻¹ * (ν (n - l))⁻¹ ≤ C * (ν (k - l))⁻¹` (`0 < C`). -/
def IsSubconvolutive (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (C : ℝ) : Prop :=
  0 < C ∧ ∀ k l : X,
    Summable (fun n : X ↦ (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) ∧
    ∑' n : X, (ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹ ≤ C * (ν (k.1 - l.1))⁻¹

/-- Entrywise summability of operator norms for matrix multiplication under subconvolutivity. -/
lemma summable_norm_mul_of_subconv [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A B : JaffardMatrix ν X H) (k l : X) :
    Summable fun n : X ↦ ‖A k n‖ * ‖B n l‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun n ↦ (mul_le_mul (A.norm_entry_le k n) (B.norm_entry_le n l) (norm_nonneg _)
      (mul_nonneg (norm_nonneg A) (inv_nonneg.mpr ((Fact.out : ∀ x, 0 < ν x) _).le))).trans_eq
      (by ring))
    ((hv2.2 k l).1.mul_left (‖A‖ * ‖B‖))

lemma summable_mul_of_subconv [CompleteSpace H] [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) (k l : X) :
    Summable fun n : X ↦ A k n ∘L B n l :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _)
    (summable_norm_mul_of_subconv hv2 A B k l)).of_norm

/-- **Lemma 4.1, Part 2 (repaired `\label{lemmaalgebrageneral}` / `\label{generalv2}`)**:
under subconvolutivity `∑' n, (ν (k - n))⁻¹ * (ν (n - l))⁻¹ ≤ C * (ν (k - l))⁻¹`, matrix
multiplication `opMatrixMul` closes on `J_ν(X; B(H))` with
`‖A * B‖_{J_ν} ≤ C * ‖A‖_{J_ν} * ‖B‖_{J_ν}`. -/
lemma jaffardENorm_mul_le_of_subconv [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) :
    jaffardENorm ν X (opMatrixMul A.toMatrix B.toMatrix) ≤ ENNReal.ofReal (C * ‖A‖ * ‖B‖) := by
  rw [jaffardENorm_def]
  refine iSup₂_le fun k l ↦ ENNReal.ofReal_le_ofReal ?_
  have hpos := ((Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)).le
  have hs : Summable fun n : X ↦ ‖A k n ∘L B n l‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ ContinuousLinearMap.opNorm_comp_le (A k n) (B n l))
      (summable_norm_mul_of_subconv hv2 A B k l)
  have hpt (n : X) :
      ‖A k n ∘L B n l‖ ≤ (‖A‖ * ‖B‖) * ((ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (A.norm_entry_le k n) (B.norm_entry_le n l) (norm_nonneg _)
        (mul_nonneg (norm_nonneg A) (inv_nonneg.mpr ((Fact.out : ∀ x, 0 < ν x) _).le))).trans_eq
        (by ring))
  have hmaj : Summable fun n : X ↦ (‖A‖ * ‖B‖) * ((ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) :=
    (hv2.2 k l).1.mul_left (‖A‖ * ‖B‖)
  have hts : ∑' n : X, ‖A k n ∘L B n l‖ ≤ (‖A‖ * ‖B‖) * (C * (ν (k.1 - l.1))⁻¹) := by
    refine (hs.tsum_le_tsum hpt hmaj).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hv2.2 k l).2 (mul_nonneg (norm_nonneg A) (norm_nonneg B))
  have h1 : ν (k.1 - l.1) * ‖opMatrixMul A.toMatrix B.toMatrix k l‖ ≤
      ν (k.1 - l.1) * ((‖A‖ * ‖B‖) * (C * (ν (k.1 - l.1))⁻¹)) := by
    rw [opMatrixMul_apply]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans hts) hpos
  refine h1.trans_eq ?_
  have hne : ν (k.1 - l.1) ≠ 0 := ((Fact.out : ∀ x, 0 < ν x) (k.1 - l.1)).ne'
  field_simp [hne]

/-- Explicit matrix product in `J_ν(X; B(H))` under subconvolutivity `(\ref{generalv2})`. -/
def mulOfSubconv [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) : JaffardMatrix ν X H :=
  ofMatrix (opMatrixMul A.toMatrix B.toMatrix)
    ((jaffardENorm_mul_le_of_subconv hv2 A B).trans_lt ENNReal.ofReal_lt_top)

@[simp, grind =] theorem mulOfSubconv_apply [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) (k l : X) :
    mulOfSubconv hv2 A B k l = ∑' n : X, A k n ∘L B n l := by
  change opMatrixMul A.toMatrix B.toMatrix k l = _; rw [opMatrixMul_apply]; rfl

theorem norm_mulOfSubconv_le [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) :
    ‖mulOfSubconv hv2 A B‖ ≤ C * ‖A‖ * ‖B‖ :=
  norm_le_of_jaffardENorm_le (mul_nonneg (mul_nonneg hv2.1.le (norm_nonneg A)) (norm_nonneg B))
    _ (jaffardENorm_mul_le_of_subconv hv2 A B)

/-- Ring structure on `JaffardMatrix ν X H` induced by subconvolutive multiplication. -/
@[instance_reducible] def ringOfSubconv [CompleteSpace H] [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) : Ring (JaffardMatrix ν X H) where
  __ := instAddCommGroup
  mul := mulOfSubconv hv2
  one := 1
  npow := @npowRec _ ⟨(1 : JaffardMatrix ν X H)⟩ ⟨mulOfSubconv hv2⟩
  mul_assoc A B D := by
    let _ : Mul (JaffardMatrix ν X H) := ⟨mulOfSubconv hv2⟩
    refine ext fun k l ↦ ?_
    let F : X × X → (H →L[ℂ] H) := fun p ↦ A k p.1 ∘L B p.1 p.2 ∘L D p.2 l
    have hF_norm : Summable fun p : X × X ↦ ‖F p‖ := by
      have hrow (n : X) : Summable fun m : X ↦ ‖F (n, m)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun m ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
          ((summable_norm_mul_of_subconv hv2 B D n l).mul_left ‖A k n‖)
      refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).2 ⟨hrow, ?_⟩
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((hv2.2 k l).1.mul_left (‖A‖ * ‖B‖ * ‖D‖ * C))
      have hsum_m : Summable fun m : X ↦ (‖A k n‖ * ‖B‖ * ‖D‖) *
          ((ν (n.1 - m.1))⁻¹ * (ν (m.1 - l.1))⁻¹) := (hv2.2 n l).1.mul_left _
      have hbd_m (m : X) : ‖F (n, m)‖ ≤
          (‖A k n‖ * ‖B‖ * ‖D‖) * ((ν (n.1 - m.1))⁻¹ * (ν (m.1 - l.1))⁻¹) := by
        calc ‖F (n, m)‖ ≤ ‖A k n‖ * (‖B n m‖ * ‖D m l‖) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
          _ ≤ ‖A k n‖ * ((‖B‖ * (ν (n.1 - m.1))⁻¹) * (‖D‖ * (ν (m.1 - l.1))⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul (B.norm_entry_le n m) (D.norm_entry_le m l)
                (norm_nonneg _) (mul_nonneg (norm_nonneg B) (inv_nonneg.mpr
                  ((Fact.out : ∀ x, 0 < ν x) _).le))) (norm_nonneg _)
          _ = (‖A k n‖ * ‖B‖ * ‖D‖) * ((ν (n.1 - m.1))⁻¹ * (ν (m.1 - l.1))⁻¹) := by ring
      have hC_nn : 0 ≤ C * (ν (n.1 - l.1))⁻¹ :=
        mul_nonneg hv2.1.le (inv_nonneg.mpr ((Fact.out : ∀ x, 0 < ν x) _).le)
      have hABDn_nn : 0 ≤ ‖A k n‖ * ‖B‖ * ‖D‖ :=
        mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      calc ∑' m : X, ‖F (n, m)‖
          ≤ ∑' m : X, (‖A k n‖ * ‖B‖ * ‖D‖) * ((ν (n.1 - m.1))⁻¹ * (ν (m.1 - l.1))⁻¹) :=
            (hrow n).tsum_le_tsum hbd_m hsum_m
        _ = (‖A k n‖ * ‖B‖ * ‖D‖) * ∑' m : X, (ν (n.1 - m.1))⁻¹ * (ν (m.1 - l.1))⁻¹ :=
            tsum_mul_left
        _ ≤ (‖A k n‖ * ‖B‖ * ‖D‖) * (C * (ν (n.1 - l.1))⁻¹) :=
            mul_le_mul_of_nonneg_left (hv2.2 n l).2 hABDn_nn
        _ ≤ ((‖A‖ * (ν (k.1 - n.1))⁻¹) * ‖B‖ * ‖D‖) * (C * (ν (n.1 - l.1))⁻¹) := by
            refine mul_le_mul_of_nonneg_right ?_ hC_nn
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (A.norm_entry_le k n) (norm_nonneg B)) (norm_nonneg D)
        _ = (‖A‖ * ‖B‖ * ‖D‖ * C) * ((ν (k.1 - n.1))⁻¹ * (ν (n.1 - l.1))⁻¹) := by ring
    have hF : Summable F := hF_norm.of_norm
    have hlhs : mulOfSubconv hv2 (mulOfSubconv hv2 A B) D k l = ∑' p : X × X, F p := by
      let e := Equiv.prodComm X X
      have he : Summable fun q : X × X ↦ F (e q) := e.summable_iff.2 hF
      rw [mulOfSubconv_apply, ← e.tsum_eq F, he.tsum_prod' fun n ↦ he.prod_factor n]
      refine tsum_congr fun n ↦ ?_
      rw [mulOfSubconv_apply]
      let compR : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
        (ContinuousLinearMap.compL ℂ H H H).flip (D n l)
      exact ((summable_mul_of_subconv hv2 A B k n).hasSum.mapL compR).tsum_eq.symm.trans
        (tsum_congr fun m ↦ ContinuousLinearMap.comp_assoc _ _ _)
    have hrhs : mulOfSubconv hv2 A (mulOfSubconv hv2 B D) k l = ∑' p : X × X, F p := by
      rw [mulOfSubconv_apply, hF.tsum_prod' fun m ↦ hF.prod_factor m]
      refine tsum_congr fun m ↦ ?_
      rw [mulOfSubconv_apply]
      let compL : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.compL ℂ H H H (A k m)
      exact ((summable_mul_of_subconv hv2 B D m l).hasSum.mapL compL).tsum_eq.symm
    exact hlhs.trans hrhs.symm
  one_mul A := ext fun k l ↦ by
    change mulOfSubconv hv2 1 A k l = A k l
    rw [mulOfSubconv_apply, tsum_eq_single k fun n hn ↦ by
      rw [one_apply_ne hn.symm, ContinuousLinearMap.zero_comp],
      one_apply_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  mul_one A := ext fun k l ↦ by
    change mulOfSubconv hv2 A 1 k l = A k l
    rw [mulOfSubconv_apply, tsum_eq_single l fun n hn ↦ by
      rw [one_apply_ne hn, ContinuousLinearMap.comp_zero],
      one_apply_self, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  left_distrib A B D := ext fun k l ↦ by
    change mulOfSubconv hv2 A (B + D) k l =
      mulOfSubconv hv2 A B k l + mulOfSubconv hv2 A D k l
    simp only [mulOfSubconv_apply, add_apply, ContinuousLinearMap.comp_add]
    exact (summable_mul_of_subconv hv2 A B k l).tsum_add (summable_mul_of_subconv hv2 A D k l)
  right_distrib A B D := ext fun k l ↦ by
    change mulOfSubconv hv2 (A + B) D k l =
      mulOfSubconv hv2 A D k l + mulOfSubconv hv2 B D k l
    simp only [mulOfSubconv_apply, add_apply, ContinuousLinearMap.add_comp]
    exact (summable_mul_of_subconv hv2 A D k l).tsum_add (summable_mul_of_subconv hv2 B D k l)
  zero_mul A := ext fun k l ↦ by
    change mulOfSubconv hv2 0 A k l = 0; simp [mulOfSubconv_apply]
  mul_zero A := ext fun k l ↦ by
    change mulOfSubconv hv2 A 0 k l = 0; simp [mulOfSubconv_apply]

/-- Constructor for `IsUnit` in `(ringOfSubconv hv2)` from explicit `mulOfSubconv hv2` two-sided
inverses. -/
theorem isUnit_ringOfSubconv_of_mulOfSubconv [CompleteSpace H] [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H)
    (hAB : mulOfSubconv hv2 A B = 1) (hBA : mulOfSubconv hv2 B A = 1) :
    @IsUnit (JaffardMatrix ν X H)
      (ringOfSubconv (H := H) hv2).toSemiring.toMonoidWithZero.toMonoid A :=
  let _ := ringOfSubconv (H := H) hv2
  isUnit_iff_exists_and_exists.mpr ⟨⟨B, hAB⟩, ⟨B, hBA⟩⟩

/-- `ℂ`-algebra structure on `JaffardMatrix ν X H` induced by subconvolutive multiplication. -/
@[instance_reducible] def algebraOfSubconv [CompleteSpace H] [Fact (∀ x, 0 < ν x)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) :
    let _ := ringOfSubconv (H := H) hv2
    Algebra ℂ (JaffardMatrix ν X H) :=
  let _ := ringOfSubconv (H := H) hv2
  Algebra.ofModule
    (fun c A B ↦ ext fun k l ↦ by
      change mulOfSubconv hv2 (c • A) B k l = c • mulOfSubconv hv2 A B k l
      simp only [mulOfSubconv_apply, smul_apply, ContinuousLinearMap.smul_comp]
      exact ((summable_mul_of_subconv hv2 A B k l).hasSum.const_smul c).tsum_eq)
    (fun c A B ↦ ext fun k l ↦ by
      change mulOfSubconv hv2 A (c • B) k l = c • mulOfSubconv hv2 A B k l
      simp only [mulOfSubconv_apply, smul_apply, ContinuousLinearMap.comp_smul]
      exact ((summable_mul_of_subconv hv2 A B k l).hasSum.const_smul c).tsum_eq)

/-- `StarRing` structure on `JaffardMatrix ν X H` induced by subconvolutive multiplication. -/
@[instance_reducible] def starRingOfSubconv [CompleteSpace H] [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSymmWeight ν)] {C : ℝ} (hv2 : IsSubconvolutive ν X C) :
    let _ := ringOfSubconv (H := H) hv2
    StarRing (JaffardMatrix ν X H) :=
  let _ := ringOfSubconv (H := H) hv2
  { __ := instStarAddMonoid
    star_mul A B := ext fun k l ↦ by
      change (star (mulOfSubconv hv2 A B)) k l = mulOfSubconv hv2 (star B) (star A) k l
      rw [star_apply, mulOfSubconv_apply, mulOfSubconv_apply]
      have hsum := (summable_mul_of_subconv hv2 A B l k).hasSum.map ContinuousLinearMap.adjoint
        (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous
      exact hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [ContinuousLinearMap.adjoint_comp, star_apply B k n, star_apply A n l]) }

/-- When both `(\ref{generalv1})` and repaired `(\ref{generalv2})` hold, `toOpOfV1` preserves `1`,
`*`, and `star` (`J_ν ⊆ B(ℓ²(X; H))` as a unital `⋆`-algebra). -/
theorem toOpOfV1_starAlgHom_props [CompleteSpace H] [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSymmWeight ν)] {M C : ℝ} (hM_pos : 0 < M)
    (hv1 : ∀ k : X, Summable (fun l : X ↦ (ν (k.1 - l.1))⁻¹) ∧ ∑' l : X, (ν (k.1 - l.1))⁻¹ ≤ M)
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) :
    toOpOfV1 hM_pos hv1 (1 : JaffardMatrix ν X H) = 1 ∧
      toOpOfV1 hM_pos hv1 (mulOfSubconv hv2 A B) =
        toOpOfV1 hM_pos hv1 A * toOpOfV1 hM_pos hv1 B ∧
      toOpOfV1 hM_pos hv1 (star A) = star (toOpOfV1 hM_pos hv1 A) := by
  refine ⟨?_, ?_, ?_⟩
  · apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    rw [opMatrix_toOpOfV1_apply]
    by_cases hkl : k = l
    · subst hkl; rw [one_apply_self, InnerProductSpace.opMatrix_one_self]
    · rw [one_apply_ne hkl, InnerProductSpace.opMatrix_one_ne hkl]
  · apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    have hnorm : Summable fun n : X ↦
        ‖InnerProductSpace.opMatrix (toOpOfV1 hM_pos hv1 A) k n‖ *
          ‖InnerProductSpace.opMatrix (toOpOfV1 hM_pos hv1 B) n l‖ := by
      simpa only [opMatrix_toOpOfV1_apply] using summable_norm_mul_of_subconv hv2 A B k l
    have hhas :=
      opMatrix_comp_hasSum_norm (toOpOfV1 hM_pos hv1 A) (toOpOfV1 hM_pos hv1 B) k l hnorm
    rw [ContinuousLinearMap.mul_def]
    rw [opMatrix_toOpOfV1_apply, mulOfSubconv_apply]
    simpa only [opMatrix_toOpOfV1_apply] using hhas.tsum_eq
  · apply InnerProductSpace.eq_of_opMatrix_eq; funext k l
    rw [opMatrix_toOpOfV1_apply, star_apply, InnerProductSpace.opMatrix_star,
      opMatrix_toOpOfV1_apply]; rfl

/-- **Remark 4.2**: for `X ⊆ ℝ^d` relatively separated and `s > d`,
`polyWeight s` is admissible and satisfies both `(\ref{generalv1})` and repaired
`(\ref{generalv2})`. -/
theorem polyWeight_satisfies_v1_v2 (hX : WeightSpace.IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    WeightSpace.IsAdmissibleWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s) ∧
      (∃ M > 0, ∀ k : X,
        Summable (fun l : X ↦ (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s
          (k.1 - l.1))⁻¹) ∧
        ∑' l : X, (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s
          (k.1 - l.1))⁻¹ ≤ M) ∧
      ∃ C > 0, IsSubconvolutive (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s) X C := by
  have hs_pos : 0 < s := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  obtain ⟨M, hM, hMb⟩ := separatedlemma_a_le hX hs
  obtain ⟨C, hC, hCb⟩ := separatedlemma_b hX hs
  have hinv (x : EuclideanSpace ℝ (Fin d)) :
      (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) s x)⁻¹ = (1 + ‖x‖) ^ (-s) := by
    rw [WeightSpace.polyWeight_apply, Real.rpow_neg (by positivity)]
  refine ⟨WeightSpace.isAdmissibleWeight_polyWeight hs_pos.le,
    ⟨M, hM, fun k ↦ ⟨?_, ?_⟩⟩, ⟨C, hC, hC, fun k l ↦ ⟨?_, ?_⟩⟩⟩
  · simpa only [hinv] using hX.summable_one_add_norm_rpow_neg hs k.1
  · simpa only [hinv] using hMb k.1
  · simpa only [hinv, norm_sub_rev l.1] using hX.summable_one_add_norm_rpow_neg_mul hs k l
  · simpa only [hinv, norm_sub_rev l.1] using hCb k l

section OpNormSection

/-- **Left-regular operator norm `|||A|||_{J_ν}`**:
`sup { ‖A * B‖_{J_ν} | B ∈ J_ν, ‖B‖_{J_ν} = 1 }`. -/
def jaffardOpNorm [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) : ℝ :=
  sSup {r : ℝ | ∃ B : JaffardMatrix ν X H, ‖B‖ = 1 ∧ r = ‖mulOfSubconv hv2 A B‖}

/-- Definitional unfolding of `jaffardOpNorm`. -/
theorem jaffardOpNorm_def [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 A =
      sSup {r : ℝ | ∃ B : JaffardMatrix ν X H, ‖B‖ = 1 ∧ r = ‖mulOfSubconv hv2 A B‖} := by
  rw [jaffardOpNorm]

private lemma jaffardOpNorm_bddAbove [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) :
    BddAbove {r : ℝ | ∃ B : JaffardMatrix ν X H, ‖B‖ = 1 ∧ r = ‖mulOfSubconv hv2 A B‖} :=
  ⟨C * ‖A‖, fun _ ⟨B, hB, hr⟩ ↦ by
    rw [hr]; simpa only [hB, mul_one] using norm_mulOfSubconv_le hv2 A B⟩

theorem jaffardOpNorm_nonneg [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) : 0 ≤ jaffardOpNorm hv2 A :=
  Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

theorem jaffardOpNorm_le_mul_norm [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) : jaffardOpNorm hv2 A ≤ C * ‖A‖ :=
  Real.sSup_le (fun _ ⟨B, hB, hr⟩ ↦ by
    rw [hr]; simpa only [hB, mul_one] using norm_mulOfSubconv_le hv2 A B)
    (mul_nonneg hv2.1.le (norm_nonneg A))

variable [CompleteSpace H]

theorem norm_le_weight_zero_mul_jaffardOpNorm [Fact (∀ x, 0 < ν x)] [Nonempty X] [Nontrivial H]
    {C : ℝ} (hv2 : IsSubconvolutive ν X C) (A : JaffardMatrix ν X H) :
    (ν 0)⁻¹ * ‖A‖ ≤ jaffardOpNorm hv2 A := by
  let _ := ringOfSubconv (H := H) hv2
  let _ := algebraOfSubconv (H := H) hv2
  have h1_pos : 0 < ‖(1 : JaffardMatrix ν X H)‖ := by
    rw [norm_pos_iff]; intro h0
    obtain ⟨k⟩ := ‹Nonempty X›
    have hkk := congrArg (fun M : JaffardMatrix ν X H ↦ M k k) h0
    rw [one_apply_self, zero_apply] at hkk
    exact one_ne_zero hkk
  have h1_le : ‖(1 : JaffardMatrix ν X H)‖ ≤ ν 0 := norm_one_le
  let E : JaffardMatrix ν X H :=
    ((‖(1 : JaffardMatrix ν X H)‖⁻¹ : ℝ) : ℂ) • (1 : JaffardMatrix ν X H)
  have hE1 : ‖E‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1_pos),
      inv_mul_cancel₀ h1_pos.ne']
  have hmul : mulOfSubconv hv2 A E = ((‖(1 : JaffardMatrix ν X H)‖⁻¹ : ℝ) : ℂ) • A := by
    change A * (((‖(1 : JaffardMatrix ν X H)‖⁻¹ : ℝ) : ℂ) • 1) = _
    rw [Algebra.mul_smul_comm, mul_one]
  have hnorm_mul : ‖(1 : JaffardMatrix ν X H)‖⁻¹ * ‖A‖ = ‖mulOfSubconv hv2 A E‖ := by
    rw [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1_pos)]
  calc (ν 0)⁻¹ * ‖A‖ ≤ ‖(1 : JaffardMatrix ν X H)‖⁻¹ * ‖A‖ :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ ((Fact.out : ∀ x, 0 < ν x) 0) h1_pos).mpr h1_le)
          (norm_nonneg A)
    _ = ‖mulOfSubconv hv2 A E‖ := hnorm_mul
    _ ≤ jaffardOpNorm hv2 A := by
        rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 A) ⟨E, hE1, rfl⟩

theorem jaffardOpNorm_add_le [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A B : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 (A + B) ≤ jaffardOpNorm hv2 A + jaffardOpNorm hv2 B := by
  let _ := ringOfSubconv (H := H) hv2
  rw [jaffardOpNorm_def]
  refine Real.sSup_le (fun _ ⟨D, hD, hr⟩ ↦ ?_)
    (add_nonneg (jaffardOpNorm_nonneg hv2 A) (jaffardOpNorm_nonneg hv2 B))
  rw [hr]; change ‖(A + B) * D‖ ≤ _; rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 A) ⟨D, hD, rfl⟩)
    (by rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 B) ⟨D, hD, rfl⟩))

private lemma jaffardOpNorm_smul_le [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (c : ℂ) (A : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 (c • A) ≤ ‖c‖ * jaffardOpNorm hv2 A := by
  let _ := ringOfSubconv (H := H) hv2; let _ := algebraOfSubconv (H := H) hv2
  rw [jaffardOpNorm_def]
  refine Real.sSup_le (fun _ ⟨D, hD, hr⟩ ↦ ?_)
    (mul_nonneg (norm_nonneg c) (jaffardOpNorm_nonneg hv2 A))
  rw [hr]; change ‖(c • A) * D‖ ≤ _; rw [smul_mul_assoc, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 A) ⟨D, hD, rfl⟩

theorem jaffardOpNorm_smul [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (c : ℂ) (A : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 (c • A) = ‖c‖ * jaffardOpNorm hv2 A := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 := le_antisymm (by simpa using jaffardOpNorm_le_mul_norm hv2 (0 : JaffardMatrix ν X H))
      (jaffardOpNorm_nonneg hv2 0)
    simp [h0]
  · refine le_antisymm (jaffardOpNorm_smul_le hv2 c A) ?_
    have hinv := jaffardOpNorm_smul_le hv2 c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (norm_pos_iff.mpr hc).le
    rwa [← mul_assoc, mul_inv_cancel₀ (norm_pos_iff.mpr hc).ne', one_mul] at hmul

theorem jaffardOpNorm_mul_le [Fact (∀ x, 0 < ν x)] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A B : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 (mulOfSubconv hv2 A B) ≤ jaffardOpNorm hv2 A * jaffardOpNorm hv2 B := by
  let _ := ringOfSubconv (H := H) hv2; let _ := algebraOfSubconv (H := H) hv2
  rw [jaffardOpNorm_def]
  refine Real.sSup_le (fun _ ⟨D, hD, hr⟩ ↦ ?_)
    (mul_nonneg (jaffardOpNorm_nonneg hv2 A) (jaffardOpNorm_nonneg hv2 B))
  rw [hr]; change ‖(A * B) * D‖ ≤ _; rw [mul_assoc]
  by_cases hBD : B * D = 0
  · rw [hBD, mul_zero, norm_zero]
    exact mul_nonneg (jaffardOpNorm_nonneg hv2 A) (jaffardOpNorm_nonneg hv2 B)
  · set t := ‖B * D‖
    have ht_pos : 0 < t := norm_pos_iff.mpr hBD
    let W : JaffardMatrix ν X H := ((t⁻¹ : ℝ) : ℂ) • (B * D)
    have hW1 : ‖W‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
        inv_mul_cancel₀ ht_pos.ne']
    have hAW : ‖A * W‖ ≤ jaffardOpNorm hv2 A := by
      rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 A) ⟨W, hW1, rfl⟩
    have hBD_le : t ≤ jaffardOpNorm hv2 B := by
      rw [jaffardOpNorm_def]; exact le_csSup (jaffardOpNorm_bddAbove hv2 B) ⟨D, hD, rfl⟩
    rw [show ‖A * (B * D)‖ = ‖A * W‖ * t from by
      rw [show A * W = ((t⁻¹ : ℝ) : ℂ) • (A * (B * D)) from Algebra.mul_smul_comm _ _ _,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      field_simp [ht_pos.ne']]
    exact mul_le_mul hAW hBD_le ht_pos.le (jaffardOpNorm_nonneg hv2 A)

theorem jaffardOpNorm_star_le [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)]
    [Nonempty X] [Nontrivial H] {C : ℝ} (hv2 : IsSubconvolutive ν X C)
    (A : JaffardMatrix ν X H) :
    jaffardOpNorm hv2 (star A) ≤ C * ν 0 * jaffardOpNorm hv2 A := by
  calc jaffardOpNorm hv2 (star A) ≤ C * ‖star A‖ := jaffardOpNorm_le_mul_norm hv2 (star A)
    _ = C * ‖A‖ := by rw [norm_star_eq]
    _ ≤ C * (ν 0 * jaffardOpNorm hv2 A) := by
        refine mul_le_mul_of_nonneg_left ?_ hv2.1.le
        have h := mul_le_mul_of_nonneg_left (norm_le_weight_zero_mul_jaffardOpNorm hv2 A)
          ((Fact.out : ∀ x, 0 < ν x) 0).le
        rwa [← mul_assoc, mul_inv_cancel₀ ((Fact.out : ∀ x, 0 < ν x) 0).ne', one_mul] at h
    _ = C * ν 0 * jaffardOpNorm hv2 A := by ring

/-- Symmetrized operator norm `max (jaffardOpNorm hv2 A) (jaffardOpNorm hv2 (star A))`, which is
submultiplicative, equivalent to `‖·‖_{J_ν}`, and renders `star` an exact isometry. -/
def jaffardSymOpNorm [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A : JaffardMatrix ν X H) : ℝ :=
  max (jaffardOpNorm hv2 A) (jaffardOpNorm hv2 (star A))

theorem jaffardSymOpNorm_star [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A : JaffardMatrix ν X H) :
    jaffardSymOpNorm hv2 (star A) = jaffardSymOpNorm hv2 A := by
  simp only [jaffardSymOpNorm, star_star, max_comm]

theorem jaffardSymOpNorm_mul_le [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSymmWeight ν)] {C : ℝ}
    (hv2 : IsSubconvolutive ν X C) (A B : JaffardMatrix ν X H) :
    jaffardSymOpNorm hv2 (mulOfSubconv hv2 A B) ≤
      jaffardSymOpNorm hv2 A * jaffardSymOpNorm hv2 B := by
  let _ := ringOfSubconv (H := H) hv2; let _ := starRingOfSubconv (H := H) hv2
  simp only [jaffardSymOpNorm]
  refine max_le ?_ ?_
  · exact (jaffardOpNorm_mul_le hv2 A B).trans
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (jaffardOpNorm_nonneg hv2 B)
        (le_max_of_le_left (jaffardOpNorm_nonneg hv2 A)))
  · change jaffardOpNorm hv2 (star (A * B)) ≤ _
    rw [star_mul]
    exact (jaffardOpNorm_mul_le hv2 (star B) (star A)).trans
      ((mul_le_mul (le_max_right _ _) (le_max_right _ _) (jaffardOpNorm_nonneg hv2 (star A))
        (le_max_of_le_right (jaffardOpNorm_nonneg hv2 (star B)))).trans_eq (mul_comm _ _))

end OpNormSection
end StarAndSubconvolutive
end RepairedLemma41AndStarAlgebra
end JaffardMatrix

end Papers.arxiv_2407_16416
