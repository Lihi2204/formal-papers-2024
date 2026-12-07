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


public import Papers.arxiv_2407_16416.SchurSpace

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Weighted Schur Banach `⋆`-Algebras for arXiv:2407.16416

Formalization of Proposition 3.5 and Lemma 3.6 of Köhldorfer and Balazs, *Wiener pairs of Banach
algebras of operator-valued matrices* (`arXiv:2407.16416`), proved purely under standard Lean
axioms.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

namespace SchurMatrix
/-! ### Banach `⋆`-Algebra Structure and Solidity -/

section BanachAlgebra

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section OneInstance

lemma schurENorm_opMatrix_one_le :
    schurENorm ν 1 X (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp X H)) ≤
      ENNReal.ofReal (ν 0 * ‖(1 : H →L[ℂ] H)‖) := by
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
  refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
  · rw [tsum_eq_single k fun l hlk ↦ by
      rw [InnerProductSpace.opMatrix_one_ne hlk.symm, norm_zero, mul_zero, ENNReal.ofReal_zero]]
    rw [InnerProductSpace.opMatrix_one_self, sub_self]
  · rw [tsum_eq_single l fun k hkl ↦ by
      rw [InnerProductSpace.opMatrix_one_ne hkl, norm_zero, mul_zero, ENNReal.ofReal_zero]]
    rw [InnerProductSpace.opMatrix_one_self, sub_self]

instance instOne : One (SchurMatrix ν 1 X H) :=
  ⟨ofMatrix (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp X H))
    (schurENorm_opMatrix_one_le.trans_lt ENNReal.ofReal_lt_top)⟩

/-- Diagonal entry of `1 : SchurMatrix ν 1 X H`. -/
@[simp, grind =] theorem one_apply_self (k : X) : (1 : SchurMatrix ν 1 X H) k k = 1 :=
  InnerProductSpace.opMatrix_one_self k
/-- Off-diagonal entry of `1 : SchurMatrix ν 1 X H`. -/
theorem one_apply_ne {k l : X} (hkl : k ≠ l) : (1 : SchurMatrix ν 1 X H) k l = 0 :=
  InnerProductSpace.opMatrix_one_ne hkl
/-- Norm bound `‖(1 : SchurMatrix ν 1 X H)‖ ≤ ν 0`. -/
theorem norm_one_le [Fact (∀ x, 0 < ν x)] : ‖(1 : SchurMatrix ν 1 X H)‖ ≤ ν 0 :=
  norm_le_of_schurENorm_le ((Fact.out : ∀ x, 0 < ν x) 0).le (1 : SchurMatrix ν 1 X H) <|
    schurENorm_opMatrix_one_le.trans <| ENNReal.ofReal_le_ofReal <|
      mul_le_of_le_one_right ((Fact.out : ∀ x, 0 < ν x) 0).le ContinuousLinearMap.norm_id_le
/-- Exact identity `‖(1 : SchurMatrix ν 1 X H)‖ = ν 0` when `X` is nonempty and `H` nontrivial. -/
theorem norm_one_eq [Fact (∀ x, 0 < ν x)] [Nonempty X] [Nontrivial H] :
    ‖(1 : SchurMatrix ν 1 X H)‖ = ν 0 := by
  refine le_antisymm norm_one_le ?_
  obtain ⟨k⟩ := ‹Nonempty X›
  have h := weight_mul_norm_apply_le_norm (1 : SchurMatrix ν 1 X H) k k
  rwa [one_apply_self, sub_self, ContinuousLinearMap.one_def, ContinuousLinearMap.norm_id,
    mul_one] at h

end OneInstance

section MulAndRing

variable [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]
  [Fact (WeightSpace.IsSubmultWeight ν)]

lemma summable_mul_norm (A B : SchurMatrix ν 1 X H) (k l : X) :
    Summable (fun n : X ↦ ‖A k n‖ * ‖B n l‖) := by
  have hpos : ∀ x, 0 < ν x := Fact.out
  have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  set r := ν (k.1 - l.1); have hr : 0 < r := hpos _
  refine (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hr.le
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (fun n ↦ ?_)
    ((summable_row_norm_of_one A k).mul_right ‖B‖)).mul_left r⁻¹ |>.congr fun n ↦ by
      rw [inv_mul_cancel_left₀ hr.ne']
  have hν_kl : r ≤ ν (k.1 - n.1) * ν (n.1 - l.1) := by
    simpa only [r, sub_add_sub_cancel] using hsub (k.1 - n.1) (n.1 - l.1)
  calc r * (‖A k n‖ * ‖B n l‖)
      ≤ (ν (k.1 - n.1) * ν (n.1 - l.1)) * (‖A k n‖ * ‖B n l‖) :=
        mul_le_mul_of_nonneg_right hν_kl (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (ν (k.1 - n.1) * ‖A k n‖) * (ν (n.1 - l.1) * ‖B n l‖) := by ring
    _ ≤ (ν (k.1 - n.1) * ‖A k n‖) * ‖B‖ :=
        mul_le_mul_of_nonneg_left (weight_mul_norm_apply_le_norm B n l)
          (mul_nonneg (hpos _).le (norm_nonneg _))

lemma summable_norm_mul_entry (A B : SchurMatrix ν 1 X H) (k l : X) :
    Summable (fun n : X ↦ ‖A k n ∘L B n l‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _) (summable_mul_norm A B k l)

lemma schurENorm_one_mul_le (A B : SchurMatrix ν 1 X H) :
    schurENorm ν 1 X (opMatrixMul A.toMatrix B.toMatrix) ≤ ENNReal.ofReal (‖A‖ * ‖B‖) := by
  have hpos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  have hpt (k l : X) : ENNReal.ofReal (ν (k.1 - l.1) * ‖opMatrixMul A.toMatrix B.toMatrix k l‖) ≤
      ∑' n : X, ENNReal.ofReal (ν (k.1 - n.1) * ‖A k n‖) *
        ENNReal.ofReal (ν (n.1 - l.1) * ‖B n l‖) := by
    have hs := summable_norm_mul_entry A B k l
    rw [opMatrixMul_apply, toMatrix_def, toMatrix_def]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs)
      (hpos _).le)).trans ?_
    rw [ENNReal.ofReal_mul (hpos _).le, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    rw [← ENNReal.ofReal_mul (hpos _).le,
      ← ENNReal.ofReal_mul (mul_nonneg (hpos _).le (norm_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hν_kl : ν (k.1 - l.1) ≤ ν (k.1 - n.1) * ν (n.1 - l.1) := by
      simpa only [sub_add_sub_cancel] using hsub (k.1 - n.1) (n.1 - l.1)
    exact (mul_le_mul hν_kl (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      (mul_nonneg (hpos _).le (hpos _).le)).trans_eq (by ring)
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
  refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
  · calc ∑' l : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖opMatrixMul A.toMatrix B.toMatrix k l‖)
        ≤ ∑' n : X, ENNReal.ofReal (ν (k.1 - n.1) * ‖A k n‖) *
            ∑' l : X, ENNReal.ofReal (ν (n.1 - l.1) * ‖B n l‖) :=
          (tsum_le_tsum (hpt k)).trans_eq (by
            rw [tsum_comm]; exact tsum_congr fun n ↦ by rw [ENNReal.tsum_mul_left])
      _ ≤ (∑' n : X, ENNReal.ofReal (ν (k.1 - n.1) * ‖A k n‖)) * ENNReal.ofReal ‖B‖ := by
          rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun n ↦ mul_le_mul_right ?_ _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hpos _).le (norm_nonneg _))
            (summable_row_norm_of_one B n)]
          exact ENNReal.ofReal_le_ofReal (tsum_row_norm_le_of_one B n)
      _ ≤ ENNReal.ofReal (‖A‖ * ‖B‖) := by
          rw [ENNReal.ofReal_mul (norm_nonneg A)]; refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hpos _).le (norm_nonneg _))
            (summable_row_norm_of_one A k)]
          exact ENNReal.ofReal_le_ofReal (tsum_row_norm_le_of_one A k)
  · calc ∑' k : X, ENNReal.ofReal (ν (k.1 - l.1) * ‖opMatrixMul A.toMatrix B.toMatrix k l‖)
        ≤ ∑' n : X, (∑' k : X, ENNReal.ofReal (ν (k.1 - n.1) * ‖A k n‖)) *
            ENNReal.ofReal (ν (n.1 - l.1) * ‖B n l‖) :=
          (tsum_le_tsum fun k ↦ hpt k l).trans_eq (by
            rw [tsum_comm]; exact tsum_congr fun n ↦ by rw [ENNReal.tsum_mul_right])
      _ ≤ ENNReal.ofReal ‖A‖ * ∑' n : X, ENNReal.ofReal (ν (n.1 - l.1) * ‖B n l‖) := by
          rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun n ↦ mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hpos _).le (norm_nonneg _))
            (summable_col_norm_of_one A n)]
          exact ENNReal.ofReal_le_ofReal (tsum_col_norm_le_of_one A n)
      _ ≤ ENNReal.ofReal (‖A‖ * ‖B‖) := by
          rw [ENNReal.ofReal_mul (norm_nonneg A)]; refine mul_le_mul_right ?_ _
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (hpos _).le (norm_nonneg _))
            (summable_col_norm_of_one B l)]
          exact ENNReal.ofReal_le_ofReal (tsum_col_norm_le_of_one B l)

instance instMul : Mul (SchurMatrix ν 1 X H) :=
  ⟨fun A B ↦ ofMatrix (opMatrixMul A.toMatrix B.toMatrix)
    ((schurENorm_one_mul_le A B).trans_lt ENNReal.ofReal_lt_top)⟩

/-- Entrywise evaluation of `A * B` in `SchurMatrix ν 1 X H`. -/
@[simp, grind =] theorem mul_apply (A B : SchurMatrix ν 1 X H) (k l : X) :
    (A * B) k l = ∑' n : X, A k n ∘L B n l := by
  change opMatrixMul A.toMatrix B.toMatrix k l = _; rw [opMatrixMul_apply]; rfl

/-- Submultiplicativity `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_mul_le (A B : SchurMatrix ν 1 X H) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_le_of_schurENorm_le (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (A * B)
    (schurENorm_one_mul_le A B)

variable [CompleteSpace H]

lemma summable_mul_entry (A B : SchurMatrix ν 1 X H) (k l : X) :
    Summable (fun n : X ↦ A k n ∘L B n l) :=
  (summable_norm_mul_entry A B k l).of_norm

lemma mul_assoc_aux (A B C : SchurMatrix ν 1 X H) : A * B * C = A * (B * C) := by
  refine ext fun k l ↦ ?_
  have hpos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  let F : X × X → (H →L[ℂ] H) := fun p ↦ A k p.1 ∘L B p.1 p.2 ∘L C p.2 l
  have hF_norm : Summable fun p : X × X ↦ ‖F p‖ := by
    set r := ν (k.1 - l.1); have hr : 0 < r := hpos _
    have hrow_n (n : X) : Summable (fun m : X ↦ r * ‖F (n, m)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hr.le (norm_nonneg _))
        (fun m ↦ mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)))
          hr.le) (((summable_mul_norm B C n l).mul_left ‖A k n‖).mul_left r)
    refine ((summable_prod_of_nonneg fun _ ↦ mul_nonneg hr.le (norm_nonneg _)).2 ⟨hrow_n, ?_⟩)
      |>.mul_left r⁻¹ |>.congr fun p ↦ by rw [inv_mul_cancel_left₀ hr.ne']
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ mul_nonneg hr.le (norm_nonneg _))
      (fun n ↦ ?_) ((summable_row_norm_of_one A k).mul_right (‖B‖ * ‖C‖))
    have h1 (m : X) : r * ‖F (n, m)‖ ≤
        (ν (k.1 - n.1) * ‖A k n‖ * ‖C‖) * (ν (n.1 - m.1) * ‖B n m‖) := by
      have hν_kl : r ≤ ν (k.1 - n.1) * (ν (n.1 - m.1) * ν (m.1 - l.1)) := by
        have h' := hsub (k.1 - n.1) (n.1 - l.1); rw [sub_add_sub_cancel] at h'
        exact h'.trans (mul_le_mul_of_nonneg_left
          (by simpa only [sub_add_sub_cancel] using hsub (n.1 - m.1) (m.1 - l.1)) (hpos _).le)
      have hFp : ‖F (n, m)‖ ≤ ‖A k n‖ * (‖B n m‖ * ‖C m l‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      calc r * ‖F (n, m)‖
          ≤ (ν (k.1 - n.1) * (ν (n.1 - m.1) * ν (m.1 - l.1))) *
              (‖A k n‖ * (‖B n m‖ * ‖C m l‖)) :=
            mul_le_mul hν_kl hFp (norm_nonneg _)
              (mul_nonneg (hpos _).le (mul_nonneg (hpos _).le (hpos _).le))
        _ = (ν (k.1 - n.1) * ‖A k n‖) * (ν (n.1 - m.1) * ‖B n m‖) *
              (ν (m.1 - l.1) * ‖C m l‖) := by ring
        _ ≤ (ν (k.1 - n.1) * ‖A k n‖) * (ν (n.1 - m.1) * ‖B n m‖) * ‖C‖ :=
            mul_le_mul_of_nonneg_left (weight_mul_norm_apply_le_norm C m l)
              (mul_nonneg (mul_nonneg (hpos _).le (norm_nonneg _))
                (mul_nonneg (hpos _).le (norm_nonneg _)))
        _ = (ν (k.1 - n.1) * ‖A k n‖ * ‖C‖) * (ν (n.1 - m.1) * ‖B n m‖) := by ring
    exact ((hrow_n n).tsum_le_tsum h1 ((summable_row_norm_of_one B n).mul_left _)).trans <| by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left (tsum_row_norm_le_of_one B n)
        (mul_nonneg (mul_nonneg (hpos _).le (norm_nonneg _)) (norm_nonneg C))).trans_eq (by ring)
  have hF : Summable F := hF_norm.of_norm
  have hlhs : ((A * B) * C) k l = ∑' p : X × X, F p := by
    let e := Equiv.prodComm X X
    have he : Summable (fun q : X × X ↦ F (e q)) := e.summable_iff.2 hF
    rw [mul_apply, ← e.tsum_eq F, he.tsum_prod' fun n ↦ he.prod_factor n]
    refine tsum_congr fun n ↦ ?_; rw [mul_apply]
    let compR : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := (ContinuousLinearMap.compL ℂ H H H).flip (C n l)
    exact ((summable_mul_entry A B k n).hasSum.mapL compR).tsum_eq.symm.trans
      (tsum_congr fun m ↦ ContinuousLinearMap.comp_assoc _ _ _)
  have hrhs : (A * (B * C)) k l = ∑' p : X × X, F p := by
    rw [mul_apply, hF.tsum_prod' fun m ↦ hF.prod_factor m]
    refine tsum_congr fun m ↦ ?_; rw [mul_apply]
    let compL : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.compL ℂ H H H (A k m)
    exact ((summable_mul_entry B C m l).hasSum.mapL compL).tsum_eq.symm
  exact hlhs.trans hrhs.symm

instance instNormedRing : NormedRing (SchurMatrix ν 1 X H) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  npow := npowRec
  mul_assoc := mul_assoc_aux
  one_mul A := ext fun k l ↦ by
    rw [mul_apply, tsum_eq_single k fun n hn ↦ by
      rw [one_apply_ne hn.symm, ContinuousLinearMap.zero_comp],
      one_apply_self, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  mul_one A := ext fun k l ↦ by
    rw [mul_apply, tsum_eq_single l fun n hn ↦ by
      rw [one_apply_ne hn, ContinuousLinearMap.comp_zero],
      one_apply_self, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  left_distrib A B C := ext fun k l ↦ by
    simp only [mul_apply, add_apply, ContinuousLinearMap.comp_add]
    exact (summable_mul_entry A B k l).tsum_add (summable_mul_entry A C k l)
  right_distrib A B C := ext fun k l ↦ by
    simp only [mul_apply, add_apply, ContinuousLinearMap.add_comp]
    exact (summable_mul_entry A C k l).tsum_add (summable_mul_entry B C k l)
  zero_mul A := ext fun k l ↦ by simp [mul_apply]
  mul_zero A := ext fun k l ↦ by simp [mul_apply]
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

instance instNormedAlgebra : NormedAlgebra ℂ (SchurMatrix ν 1 X H) :=
  { Algebra.ofModule
      (fun c A B ↦ ext fun k l ↦ by
        simp only [smul_apply, mul_apply, ContinuousLinearMap.smul_comp]
        exact ((summable_mul_entry A B k l).hasSum.const_smul c).tsum_eq)
      (fun c A B ↦ ext fun k l ↦ by
        simp only [smul_apply, mul_apply, ContinuousLinearMap.comp_smul]
        exact ((summable_mul_entry A B k l).hasSum.const_smul c).tsum_eq) with
    norm_smul_le := norm_smul_le }

/-- Contractive injective unital `ℂ`-algebra embedding into `B(ℓ²(X; H))` when `1 ≤ ν x`. -/
def toOpAlgHom (h1 : ∀ x, 1 ≤ ν x) : SchurMatrix ν 1 X H →ₐ[ℂ] BoundedHilbertSeqOp X H :=
  have hone : toOpCLM (X := X) (H := H) h1 1 = 1 :=
    InnerProductSpace.eq_of_opMatrix_eq (funext₂ fun k l ↦ by rw [opMatrix_toOpCLM_apply]; rfl)
  { toFun := toOpCLM h1
    map_one' := hone
    map_mul' A B := InnerProductSpace.eq_of_opMatrix_eq (funext₂ fun k l ↦ by
      have hnorm : Summable fun n : X ↦
          ‖InnerProductSpace.opMatrix (toOpCLM h1 A) k n‖ *
            ‖InnerProductSpace.opMatrix (toOpCLM h1 B) n l‖ := by
        simpa only [opMatrix_toOpCLM_apply] using summable_mul_norm A B k l
      have hhas := opMatrix_comp_hasSum_norm (toOpCLM h1 A) (toOpCLM h1 B) k l hnorm
      change InnerProductSpace.opMatrix (toOpCLM h1 (A * B)) k l =
        InnerProductSpace.opMatrix (toOpCLM h1 A ∘L toOpCLM h1 B) k l
      rw [opMatrix_toOpCLM_apply, mul_apply]
      simpa only [opMatrix_toOpCLM_apply] using hhas.tsum_eq)
    map_zero' := (toOpCLM h1).map_zero
    map_add' := (toOpCLM h1).map_add
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hone] }

/-- Function characterization of `toOpAlgHom`. -/
theorem toOpAlgHom_def (h1 : ∀ x, 1 ≤ ν x) :
    ⇑(toOpAlgHom (X := X) (H := H) h1) = toOpCLM h1 := by funext A; rw [toOpAlgHom]; rfl
/-- Evaluation of `toOpAlgHom`. -/
@[simp, grind =] theorem toOpAlgHom_apply (h1 : ∀ x, 1 ≤ ν x) (A : SchurMatrix ν 1 X H) :
    toOpAlgHom h1 A = toOpCLM h1 A := by rw [toOpAlgHom_def]

end MulAndRing

section StarStructure

variable [CompleteSpace H] [Fact (WeightSpace.IsSymmWeight ν)]

instance instStar : Star (SchurMatrix ν 1 X H) :=
  ⟨fun A ↦ ofMatrix (opMatrixStar A.toMatrix) (by
    rw [schurENorm_opMatrixStar Fact.out]; exact A.schurENorm_lt_top)⟩

/-- Entrywise evaluation of `star` in `SchurMatrix ν 1 X H`. -/
@[simp, grind =] theorem star_apply (A : SchurMatrix ν 1 X H) (k l : X) :
    (star A) k l = (A l k).adjoint := by
  change opMatrixStar A.toMatrix k l = _; rw [opMatrixStar_apply]; rfl
/-- Symmetry of `ν` makes `star` an isometry on `SchurMatrix ν 1 X H`. -/
theorem norm_star_eq (A : SchurMatrix ν 1 X H) : ‖star A‖ = ‖A‖ := by
  rw [norm_def, norm_def, show (star A).toMatrix = opMatrixStar A.toMatrix from rfl,
    schurENorm_opMatrixStar Fact.out]
/-- Row and column Schur extended norms coincide on self-adjoint elements when `ν` is symmetric. -/
theorem schurRowENorm_eq_schurColENorm_of_isSelfAdjoint {A : SchurMatrix ν 1 X H}
    (hA : IsSelfAdjoint A) :
    schurRowENorm ν 1 X A.toMatrix = schurColENorm ν 1 X A.toMatrix := by
  have hstar : opMatrixStar A.toMatrix = A.toMatrix := funext₂ fun k l ↦ by
    simpa only [opMatrixStar_apply, toMatrix_apply, ← star_apply] using
      congrArg (fun B : SchurMatrix ν 1 X H ↦ B k l) hA.star_eq
  rw [← schurRowENorm_opMatrixStar (Fact.out : WeightSpace.IsSymmWeight ν), hstar]

variable [Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x)]

instance instStarAddMonoid : StarAddMonoid (SchurMatrix ν 1 X H) where
  __ := instStar
  star_involutive A := ext fun k l ↦ by
    rw [star_apply, star_apply, ContinuousLinearMap.adjoint_adjoint]
  star_add A B := ext fun k l ↦ by
    rw [star_apply, add_apply, add_apply, star_apply, star_apply, map_add]

instance instNormedStarGroup : NormedStarGroup (SchurMatrix ν 1 X H) where
  norm_star_le A := (norm_star_eq A).le

instance instStarModule : StarModule ℂ (SchurMatrix ν 1 X H) where
  star_smul c A := ext fun k l ↦ by
    rw [star_apply, smul_apply, smul_apply, star_apply]
    exact (ContinuousLinearMap.adjoint.map_smulₛₗ c (A l k)).trans (by simp)

variable [Fact (WeightSpace.IsSubmultWeight ν)]

instance instStarRing : StarRing (SchurMatrix ν 1 X H) where
  __ := instStarAddMonoid
  star_mul A B := ext fun k l ↦ by
    rw [star_apply, mul_apply, mul_apply]
    have hsum := (summable_mul_entry A B l k).hasSum.map ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous
    exact hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearMap.adjoint_comp, star_apply B k n, star_apply A n l])

/-- Every positive symmetric submultiplicative weight satisfies `1 ≤ ν x`. -/
theorem one_le_of_symm_submult (x : EuclideanSpace ℝ (Fin d)) : 1 ≤ ν x :=
  WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight (Fact.out : ∀ y, 0 < ν y)
    Fact.out Fact.out x

/-- **Banach `⋆`-algebra embedding**: injective continuous
unital `⋆`-algebra homomorphism `SchurMatrix ν 1 X H →⋆ₐ[ℂ] BoundedHilbertSeqOp X H`. -/
def toOpStarAlgHom : SchurMatrix ν 1 X H →⋆ₐ[ℂ] BoundedHilbertSeqOp X H :=
  { toOpAlgHom one_le_of_symm_submult with
    map_star' A := InnerProductSpace.eq_of_opMatrix_eq (funext₂ fun k l ↦ by
      change InnerProductSpace.opMatrix (toOpCLM one_le_of_symm_submult (star A)) k l =
        InnerProductSpace.opMatrix (star (toOpCLM one_le_of_symm_submult A)) k l
      rw [opMatrix_toOpCLM_apply, star_apply, InnerProductSpace.opMatrix_star,
        opMatrix_toOpCLM_apply]; rfl) }

/-- Function characterization of `toOpStarAlgHom`. -/
theorem toOpStarAlgHom_def :
    ⇑(toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) = toOpCLM one_le_of_symm_submult := by
  funext A; rw [toOpStarAlgHom]; rfl
/-- Evaluation of `toOpStarAlgHom`. -/
@[simp, grind =] theorem toOpStarAlgHom_apply (A : SchurMatrix ν 1 X H) :
    (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) A =
      toOpCLM one_le_of_symm_submult A := by rw [toOpStarAlgHom_def]
/-- Injectivity of `toOpStarAlgHom`. -/
theorem toOpStarAlgHom_injective :
    Function.Injective ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) :
      SchurMatrix ν 1 X H → BoundedHilbertSeqOp X H) :=
  fun _ _ hAB ↦ toOpCLM_injective one_le_of_symm_submult
    (by simpa only [toOpStarAlgHom_apply] using hAB)
/-- Continuity of `toOpStarAlgHom`. -/
theorem continuous_toOpStarAlgHom :
    Continuous ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) :
      SchurMatrix ν 1 X H → BoundedHilbertSeqOp X H) :=
  Continuous.congr (toOpCLM one_le_of_symm_submult).continuous fun A ↦
    (toOpStarAlgHom_apply A).symm

/-- `SchurMatrix ν 1 X H` packaged as a `SolidMatrixAlgebra` inside `B(ℓ²(X; H))`. -/
def solidMatrixAlgebra : SolidMatrixAlgebra X H where
  Carrier := SchurMatrix ν 1 X H
  toOp := toOpStarAlgHom
  toOp_injective := toOpStarAlgHom_injective
  toOp_continuous := continuous_toOpStarAlgHom
  solid a M hM := by
    have hnorm : schurENorm ν 1 X M ≤ ENNReal.ofReal ‖a‖ := by
      rw [ofReal_norm_eq_schurENorm]
      refine schurENorm_mono (fun x ↦ ((Fact.out : ∀ y, 0 < ν y) x).le) 1 fun k l ↦ ?_
      have hkl := hM k l
      rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply] at hkl
      rw [toMatrix_apply]; exact hkl
    exact ⟨ofMatrix M (hnorm.trans_lt ENNReal.ofReal_lt_top),
      funext₂ fun k l ↦ by rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply, coe_ofMatrix],
      norm_le_of_schurENorm_le (norm_nonneg a) _ hnorm⟩

/-- Equivalence of the Wiener-pair property between `solidMatrixAlgebra.toOp` and
`toOpStarAlgHom`. -/
theorem solidMatrixAlgebra_isWienerPair_iff :
    IsWienerPair (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).toOp.toAlgHom ↔
      IsWienerPair (toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)).toAlgHom := by
  unfold solidMatrixAlgebra
  rfl

/-- Membership characterization for `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_mem_iff (T : BoundedHilbertSeqOp X H) :
    T ∈ (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).toStarSubalgebra ↔
      schurENorm ν 1 X (InnerProductSpace.opMatrix T) < ∞ := by
  rw [(solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mem_toStarSubalgebra_iff]
  unfold solidMatrixAlgebra
  dsimp only
  constructor
  · rintro ⟨A, rfl⟩
    rw [toOpStarAlgHom_apply, opMatrix_toOpCLM]
    exact A.schurENorm_lt_top
  · intro hlt
    refine ⟨ofMatrix (InnerProductSpace.opMatrix T) hlt, ?_⟩
    apply InnerProductSpace.eq_of_opMatrix_eq
    rw [toOpStarAlgHom_apply, opMatrix_toOpCLM]

/-- Existence of a carrier element in `SchurMatrix.solidMatrixAlgebra` for any bounded-norm
matrix. -/
theorem solidMatrixAlgebra_exists_of_enorm (M : OpMatrix X H)
    (hM : schurENorm ν 1 X M < ∞) :
    ∃ w : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier,
      ∀ k l : X, (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat w k l = M k l := by
  unfold solidMatrixAlgebra
  refine ⟨ofMatrix M hM, fun k l ↦ ?_⟩
  rw [SolidMatrixAlgebra.mat_apply]
  change InnerProductSpace.opMatrix
    ((toOpStarAlgHom (d := d) (ν := ν) (X := X) (H := H)) (ofMatrix M hM)) k l = M k l
  rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
  rfl

/-- Extended Schur norm of a carrier element in `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_ofReal_norm
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) :
    ENNReal.ofReal ‖a‖ =
      schurENorm ν 1 X ((solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a) := by
  rw [SolidMatrixAlgebra.mat_def]
  revert a
  unfold solidMatrixAlgebra
  dsimp only
  intro a
  rw [toOpStarAlgHom_apply, opMatrix_toOpCLM]
  exact ofReal_norm_eq_schurENorm a

/-- Real norm formula for a carrier element in `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_norm_eq
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) :
    ‖a‖ = (schurENorm ν 1 X
      ((solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a)).toReal := by
  rw [← solidMatrixAlgebra_ofReal_norm a, ENNReal.toReal_ofReal (norm_nonneg a)]

/-- Weighted entrywise norm bound `ν(k - l) * ‖𝒜.mat a k l‖ ≤ ‖a‖` in
`SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_weight_mul_norm_le
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) (k l : X) :
    ν (k.1 - l.1) * ‖(solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a k l‖ ≤
      ‖a‖ := by
  rw [SolidMatrixAlgebra.mat_apply]
  revert a
  unfold solidMatrixAlgebra
  dsimp only
  intro a
  rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
  exact weight_mul_norm_apply_le_norm a k l

/-- Row norm summability in `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_summable_row_norm
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) (k : X) :
    Summable (fun l : X ↦
      ν (k.1 - l.1) * ‖(solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a k l‖) := by
  simp_rw [SolidMatrixAlgebra.mat_apply]
  revert a
  unfold solidMatrixAlgebra
  dsimp only
  intro a
  simp_rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
  exact summable_row_norm_of_one a k

/-- Row norm sum bound in `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_tsum_row_norm_le
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) (k : X) :
    (∑' l : X,
      ν (k.1 - l.1) * ‖(solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a k l‖) ≤
      ‖a‖ := by
  simp_rw [SolidMatrixAlgebra.mat_apply]
  revert a
  unfold solidMatrixAlgebra
  dsimp only
  intro a
  simp_rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
  exact tsum_row_norm_le_of_one a k

/-- Norm domination `‖a‖ ≤ C` from `schurENorm ν 1 X (𝒜.mat a) ≤ ENNReal.ofReal C` in
`SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_norm_le_of_schurENorm_le {C : ℝ} (hC : 0 ≤ C)
    (a : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier)
    (h : schurENorm ν 1 X
      ((solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a) ≤ ENNReal.ofReal C) :
    ‖a‖ ≤ C := by
  rw [solidMatrixAlgebra_norm_eq]
  exact ENNReal.toReal_le_of_le_ofReal hC h

/-- Matrix product formula in `SchurMatrix.solidMatrixAlgebra`. -/
theorem solidMatrixAlgebra_mat_mul
    (a b : (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).Carrier) (k l : X) :
    (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat (a * b) k l =
      ∑' n : X,
        (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat a k n ∘L
          (solidMatrixAlgebra (d := d) (ν := ν) (X := X) (H := H)).mat b n l := by
  simp_rw [SolidMatrixAlgebra.mat_apply]
  revert a b
  unfold solidMatrixAlgebra
  dsimp only
  intro a b
  simp_rw [toOpStarAlgHom_apply, opMatrix_toOpCLM_apply]
  exact mul_apply a b k l

/-- Specialization of `solidMatrixAlgebra` to any `WeightSpace.IsAdmissibleWeight ν`. -/
def solidMatrixAlgebraOfAdmissible (ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (hν : WeightSpace.IsAdmissibleWeight ν) : SolidMatrixAlgebra X H :=
  let _ : Fact (∀ x : EuclideanSpace ℝ (Fin d), 0 < ν x) := ⟨hν.isPosWeight⟩
  let _ : Fact (WeightSpace.IsSubmultWeight ν) := ⟨hν.isSubmultWeight⟩
  let _ : Fact (WeightSpace.IsSymmWeight ν) := ⟨hν.isSymmWeight⟩
  solidMatrixAlgebra (ν := ν)

end StarStructure
end BanachAlgebra

/-! ### Inclusions `S_ν^1 ⊆ S^1 ⊆ S^2` and Scaled-Weight Spectral Radius -/

section InclusionsAndLemma46

variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma schurENorm_le_of_exponent_le {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (A : SchurMatrix ν p X H) : schurENorm ν q X A.toMatrix ≤ ENNReal.ofReal ‖A‖ := by
  rw [schurENorm_def, schurRowENorm_def, schurColENorm_def, max_le_iff]
  refine ⟨iSup_le fun k ↦ ?_, iSup_le fun l ↦ ?_⟩
  · have h := ENNReal.ofReal_le_ofReal
      ((SequenceSpace.WeightedLp.norm_inclusionCLM_apply_le ℂ hpq (toRowSpace A k)).trans
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero (toRowSpace A) k).trans
          ((le_max_left ‖toRowSpace A‖ ‖toColSpace A‖).trans_eq (norm_eq_max_row_col A).symm)))
    rw [← lpENorm_eq_ofReal_weightedLp_norm] at h
    simpa only [SequenceSpace.WeightedLp.inclusionCLM_apply, toRowSpace_apply, toMatrix_apply]
      using h
  · have h := ENNReal.ofReal_le_ofReal
      ((SequenceSpace.WeightedLp.norm_inclusionCLM_apply_le ℂ hpq (toColSpace A l)).trans
        ((lp.norm_apply_le_norm ENNReal.top_ne_zero (toColSpace A) l).trans
          ((le_max_right ‖toRowSpace A‖ ‖toColSpace A‖).trans_eq (norm_eq_max_row_col A).symm)))
    rw [← lpENorm_eq_ofReal_weightedLp_norm] at h
    simpa only [SequenceSpace.WeightedLp.inclusionCLM_apply, toColSpace_apply, toMatrix_apply]
      using h

/-- Contractive inclusion `SchurMatrix ν p X H →L[ℂ] SchurMatrix ν q X H` for `1 ≤ p ≤ q`. -/
def inclusionExponentCLM {ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < ν x)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) :
    SchurMatrix ν p X H →L[ℂ] SchurMatrix ν q X H :=
  LinearMap.mkContinuous
    { toFun A := ofMatrix A.toMatrix
        ((schurENorm_le_of_exponent_le hpq A).trans_lt ENNReal.ofReal_lt_top)
      map_add' _ _ := ext fun _ _ ↦ rfl
      map_smul' _ _ := ext fun _ _ ↦ rfl }
    1 fun A ↦ by
      rw [one_mul]
      exact norm_le_of_schurENorm_le (norm_nonneg A) _ (schurENorm_le_of_exponent_le hpq A)

/-- Matrix characterization of `inclusionExponentCLM`. -/
theorem inclusionExponentCLM_def {ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < ν x)]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (A : SchurMatrix ν p X H) :
    (inclusionExponentCLM hpq A).toMatrix = A.toMatrix := by rw [inclusionExponentCLM]; rfl
/-- Entrywise evaluation of `inclusionExponentCLM`. -/
@[simp, grind =] theorem inclusionExponentCLM_apply {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q)
    (A : SchurMatrix ν p X H) (k l : X) :
    inclusionExponentCLM hpq A k l = A k l := by
  rw [← toMatrix_apply, inclusionExponentCLM_def]; rfl

private lemma schurENorm_scale_le {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x)
    (A : SchurMatrix ν p X H) : schurENorm u p X A.toMatrix ≤ ENNReal.ofReal (C * ‖A‖) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hmax (c a b : ℝ≥0∞) : max (c * a) (c * b) = c * max a b := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_right h c)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_right h c)]
  calc schurENorm u p X A.toMatrix
      ≤ schurENorm (fun x ↦ C * ν x) p X A.toMatrix := schurENorm_mono_weight huv p X A.toMatrix
    _ = ENNReal.ofReal C * schurENorm ν p X A.toMatrix := by
        simp_rw [schurENorm_def, schurRowENorm_def, schurColENorm_def, mul_assoc,
          ENNReal.ofReal_mul hC, lpENorm_const_mul hp0, ← ENNReal.mul_iSup, hmax]
    _ = ENNReal.ofReal (C * ‖A‖) := by
        rw [← ofReal_norm_eq_schurENorm, ← ENNReal.ofReal_mul hC]

/-- Bounded weight-change inclusion `SchurMatrix ν p X H →L[ℂ] SchurMatrix u p X H` (`u ≤ C * ν`).
-/
def inclusionWeightScaleCLM {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) :
    SchurMatrix ν p X H →L[ℂ] SchurMatrix u p X H :=
  LinearMap.mkContinuous
    { toFun A := ofMatrix A.toMatrix ((schurENorm_scale_le hC huv A).trans_lt ENNReal.ofReal_lt_top)
      map_add' _ _ := ext fun _ _ ↦ rfl
      map_smul' _ _ := ext fun _ _ ↦ rfl }
    C fun A ↦ norm_le_of_schurENorm_le (mul_nonneg hC (norm_nonneg A)) _
      (schurENorm_scale_le hC huv A)

/-- Matrix characterization of `inclusionWeightScaleCLM`. -/
theorem inclusionWeightScaleCLM_def {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) (A : SchurMatrix ν p X H) :
    (inclusionWeightScaleCLM hC huv A).toMatrix = A.toMatrix := by
  rw [inclusionWeightScaleCLM]; rfl
/-- Entrywise evaluation of `inclusionWeightScaleCLM`. -/
@[simp, grind =] theorem inclusionWeightScaleCLM_apply {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) (A : SchurMatrix ν p X H) (k l : X) :
    inclusionWeightScaleCLM hC huv A k l = A k l := by
  rw [← toMatrix_apply, inclusionWeightScaleCLM_def]; rfl
/-- Norm bound `‖inclusionWeightScaleCLM hC huv A‖ ≤ C * ‖A‖`. -/
theorem norm_inclusionWeightScaleCLM_apply_le {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) (A : SchurMatrix ν p X H) :
    ‖inclusionWeightScaleCLM hC huv A‖ ≤ C * ‖A‖ := by
  have h : ‖inclusionWeightScaleCLM (X := X) (H := H) (p := p) hC huv‖ ≤ C := by
    rw [inclusionWeightScaleCLM]; exact LinearMap.mkContinuous_norm_le _ hC _
  exact ((inclusionWeightScaleCLM hC huv).le_opNorm A).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg A))

/-- Weight-change inclusion as a unital `ℂ`-algebra homomorphism at `p = 1`. -/
def inclusionWeightAlgHom [CompleteSpace H] {u ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSubmultWeight u)] [Fact (WeightSpace.IsSubmultWeight ν)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) :
    SchurMatrix ν 1 X H →ₐ[ℂ] SchurMatrix u 1 X H where
  toFun := inclusionWeightScaleCLM hC huv
  map_one' := ext fun _ _ ↦ rfl
  map_mul' _ _ := ext fun _ _ ↦ by simp only [inclusionWeightScaleCLM_apply, mul_apply]
  map_zero' := ext fun _ _ ↦ rfl
  map_add' _ _ := ext fun _ _ ↦ rfl
  commutes' _ := ext fun _ _ ↦ rfl

/-- Evaluation of `inclusionWeightAlgHom`. -/
@[simp, grind =] theorem inclusionWeightAlgHom_apply [CompleteSpace H]
    {u ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSubmultWeight u)] [Fact (WeightSpace.IsSubmultWeight ν)]
    {C : ℝ} (hC : 0 ≤ C) (huv : ∀ x, u x ≤ C * ν x) (A : SchurMatrix ν 1 X H) (k l : X) :
    inclusionWeightAlgHom hC huv A k l = A k l := by rw [inclusionWeightAlgHom]; rfl

/-- Equivalent positive submultiplicative weights induce identical spectral radii in `S_ν^1`. -/
theorem spectralRadius_inclusionWeightAlgHom_eq [CompleteSpace H]
    {u ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < u x)] [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSubmultWeight u)] [Fact (WeightSpace.IsSubmultWeight ν)]
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (huv : ∀ x, u x ≤ C₁ * ν x)
    (hC₂ : 0 ≤ C₂) (hvu : ∀ x, ν x ≤ C₂ * u x) (A : SchurMatrix ν 1 X H) :
    spectralRadius ℂ (inclusionWeightAlgHom hC₁ huv A) = spectralRadius ℂ A := by
  refine le_antisymm (StarAlgebra.spectralRadius_map_le_of_algHom _ A) ?_
  have hcomp : inclusionWeightAlgHom hC₂ hvu (inclusionWeightAlgHom hC₁ huv A) = A :=
    ext fun _ _ ↦ by simp
  simpa only [hcomp] using StarAlgebra.spectralRadius_map_le_of_algHom
    (inclusionWeightAlgHom hC₂ hvu) (inclusionWeightAlgHom hC₁ huv A)

scoped instance instFactConstOneWeightPos :
    Fact (∀ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) < 1) := ⟨fun _ ↦ zero_lt_one⟩
scoped instance instFactConstOneWeightSubmult :
    Fact (WeightSpace.IsSubmultWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) :=
  ⟨WeightSpace.isSubmultWeight_const_one⟩
scoped instance instFactConstOneWeightSymm :
    Fact (WeightSpace.IsSymmWeight (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))) :=
  ⟨WeightSpace.isSymmWeight_const_one⟩

/-- Inclusion `S_ν^1 ⊆ S^1` for any weight `ν ≥ 1`. -/
def toUnweightedSchur [CompleteSpace H] {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (h1 : ∀ x, 1 ≤ ν x) :
    SchurMatrix ν 1 X H →ₐ[ℂ] SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H :=
  inclusionWeightAlgHom zero_le_one fun x ↦ (one_mul (ν x)).symm ▸ h1 x

/-- Definitional unfolding of `toUnweightedSchur`. -/
theorem toUnweightedSchur_def [CompleteSpace H] {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (h1 : ∀ x, 1 ≤ ν x) :
    (toUnweightedSchur (X := X) (H := H) h1 :
      SchurMatrix ν 1 X H →ₐ[ℂ] SchurMatrix _ 1 X H) =
      inclusionWeightAlgHom zero_le_one (fun x ↦ (one_mul (ν x)).symm ▸ h1 x) := by
  rw [toUnweightedSchur]
/-- Entrywise evaluation of `toUnweightedSchur`. -/
@[simp, grind =] theorem toUnweightedSchur_apply [CompleteSpace H]
    {ν : EuclideanSpace ℝ (Fin d) → ℝ} [Fact (∀ x, 0 < ν x)]
    [Fact (WeightSpace.IsSubmultWeight ν)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) (k l : X) :
    toUnweightedSchur h1 A k l = A k l := by rw [toUnweightedSchur_def, inclusionWeightAlgHom_apply]
/-- Contractive bound `‖toUnweightedSchur h1 A‖ ≤ ‖A‖`. -/
theorem norm_toUnweightedSchur_le [CompleteSpace H] {ν : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] (h1 : ∀ x, 1 ≤ ν x)
    (A : SchurMatrix ν 1 X H) : ‖toUnweightedSchur h1 A‖ ≤ ‖A‖ := by
  simpa only [toUnweightedSchur_def, inclusionWeightAlgHom, AlgHom.coe_mk, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, one_mul] using
    norm_inclusionWeightScaleCLM_apply_le zero_le_one (fun x ↦ (one_mul (ν x)).symm ▸ h1 x) A

/-- Inclusion `S^1 ⊆ S^2` needed in Barnes' lemma. -/
def toSchurTwo :
    SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H →L[ℂ]
      SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 X H :=
  inclusionExponentCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2)

/-- Definitional unfolding of `toSchurTwo`. -/
theorem toSchurTwo_def :
    (toSchurTwo (X := X) (H := H) :
      SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H →L[ℂ]
        SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 X H) =
      inclusionExponentCLM (by norm_num : (1 : ℝ≥0∞) ≤ 2) := by rw [toSchurTwo]
/-- Entrywise evaluation of `toSchurTwo`. -/
@[simp, grind =] theorem toSchurTwo_apply
    (A : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H) (k l : X) :
    toSchurTwo A k l = A k l := by rw [toSchurTwo_def, inclusionExponentCLM_apply]
/-- Norm domination `‖toSchurTwo A‖ ≤ ‖A‖`. -/
theorem norm_toSchurTwo_apply_le
    (A : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 1 X H) :
    ‖toSchurTwo A‖ ≤ ‖A‖ := by
  have h : ‖(toSchurTwo : SchurMatrix _ 1 X H →L[ℂ] SchurMatrix _ 2 X H)‖ ≤ 1 := by
    rw [toSchurTwo_def, inclusionExponentCLM]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact (toSchurTwo.le_opNorm A).trans
    ((mul_le_mul_of_nonneg_right h (norm_nonneg A)).trans_eq (one_mul _))

/-- Column vector membership `(A m l v)_m ∈ ℓ²(X; H)` for `A ∈ S^2` with `‖(A · l v)‖_{ℓ²} ≤
‖A‖ * ‖v‖`. -/
theorem colVec_memℓp_two_and_norm_le
    (A : SchurMatrix (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) 2 X H) (l : X) (v : H) :
    ∃ hmem : Memℓp (fun m : X ↦ A m l v) 2,
      ‖(⟨fun m : X ↦ A m l v, hmem⟩ : HilbertSeq X H)‖ ≤ ‖A‖ * ‖v‖ := by
  have hcol : Memℓp (fun m : X ↦ ‖A m l‖) 2 := by
    have h0 : Memℓp (fun m : X ↦ 1 * ‖toColSpace A l m‖) 2 := (toColSpace A l).memℓp_weighted
    simpa only [one_mul, toColSpace_apply] using h0
  have hmem : Memℓp (fun m : X ↦ A m l v) 2 := (hcol.const_smul ‖v‖).mono fun m ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg v) (norm_nonneg _)), mul_comm] using
      (A m l).le_opNorm v
  refine ⟨hmem, lp.norm_le_of_forall_sum_le (by norm_num)
    (mul_nonneg (norm_nonneg A) (norm_nonneg v)) fun s ↦ ?_⟩
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ∑ m ∈ s, ‖A m l v‖ ^ 2 ≤ ∑ m ∈ s, (‖A m l‖ * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((A m l).le_opNorm v) 2
    _ = (∑ m ∈ s, (1 * ‖toColSpace A l m‖) ^ (2 : ℝ≥0∞).toReal) * ‖v‖ ^ 2 := by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, one_mul, mul_pow, Finset.sum_mul,
          toColSpace_apply]
    _ ≤ ‖toColSpace A l‖ ^ (2 : ℝ≥0∞).toReal * ‖v‖ ^ 2 := by
        gcongr
        exact SequenceSpace.WeightedLp.sum_rpow_le_norm_rpow (by norm_num) (toColSpace A l) s
    _ ≤ (‖A‖ * ‖v‖) ^ 2 := by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]; gcongr
        exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (toColSpace A) l).trans
          (by rw [norm_eq_max_row_col A]; exact le_max_right _ _)

private def scaledPolyWeight (d : ℕ) (δ ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ε * ‖x‖) ^ δ

private lemma isSubmultWeight_scaledPolyWeight {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    WeightSpace.IsSubmultWeight (scaledPolyWeight d δ ε) := fun x y ↦ by
  simp only [scaledPolyWeight]
  have hle : 1 + ε * ‖x + y‖ ≤ (1 + ε * ‖x‖) * (1 + ε * ‖y‖) := by
    have htri := mul_le_mul_of_nonneg_left (norm_add_le x y) hε
    nlinarith [mul_nonneg (mul_nonneg hε (norm_nonneg x)) (mul_nonneg hε (norm_nonneg y))]
  exact (Real.rpow_le_rpow (by positivity) hle hδ).trans_eq
    (Real.mul_rpow (by positivity) (by positivity))

private lemma tsum_scaledPolyWeight_le {δ ε : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hε0 : 0 < ε)
    (y : X → EuclideanSpace ℝ (Fin d)) (a : X → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑' i : X, ENNReal.ofReal (scaledPolyWeight d δ ε (y i) * a i) ≤
      (∑' i : X, ENNReal.ofReal (1 * a i)) + ENNReal.ofReal (ε ^ δ) *
        ∑' i : X, ENNReal.ofReal (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (y i) *
          a i) := by
  rw [← ENNReal.tsum_mul_left, ← tsum_add]; refine tsum_le_tsum fun i ↦ ?_
  have h1y := (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d))
    hδ.1.le).isPosWeight (y i) |>.le
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε0.le δ),
    ← ENNReal.ofReal_add (mul_nonneg zero_le_one (ha i))
      (mul_nonneg (Real.rpow_nonneg hε0.le δ) (mul_nonneg h1y (ha i)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hadd : scaledPolyWeight d δ ε (y i) ≤
      1 + ε ^ δ * WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (y i) := by
    calc scaledPolyWeight d δ ε (y i)
        ≤ 1 ^ δ + (ε * ‖y i‖) ^ δ :=
          Real.rpow_add_le_add_rpow zero_le_one (mul_nonneg hε0.le (norm_nonneg _)) hδ.1.le hδ.2
      _ = 1 + ε ^ δ * ‖y i‖ ^ δ := by rw [Real.one_rpow, Real.mul_rpow hε0.le (norm_nonneg _)]
      _ ≤ 1 + ε ^ δ * WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ (y i) := by
          rw [WeightSpace.polyWeight_apply]
          exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg (y i))
            (le_add_of_nonneg_left zero_le_one) hδ.1.le) (Real.rpow_nonneg hε0.le δ)) 1
  nlinarith [mul_le_mul_of_nonneg_right hadd (ha i)]

private lemma schurENorm_scaledPolyWeight_le [CompleteSpace H]
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε0 : 0 < ε)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    (B : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H)
    (h1 : ∀ x : EuclideanSpace ℝ (Fin d),
      1 ≤ WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x) :
    schurENorm (scaledPolyWeight d δ ε) 1 X B.toMatrix ≤
      ENNReal.ofReal (‖toUnweightedSchur (X := X) (H := H) h1 B‖ + ε ^ δ * ‖B‖) := by
  have hcomb (f g : X → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
      (hsf : Summable f) (hsg : Summable g) {Cf Cg : ℝ}
      (hCf : ∑' i, f i ≤ Cf) (hCg : ∑' i, g i ≤ Cg) :
      (∑' i, ENNReal.ofReal (f i)) + ENNReal.ofReal (ε ^ δ) * ∑' i, ENNReal.ofReal (g i) ≤
        ENNReal.ofReal (Cf + ε ^ δ * Cg) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hsf, ← ENNReal.ofReal_tsum_of_nonneg hg hsg,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hε0.le δ),
      ← ENNReal.ofReal_add (tsum_nonneg hf)
        (mul_nonneg (Real.rpow_nonneg hε0.le δ) (tsum_nonneg hg))]
    exact ENNReal.ofReal_le_ofReal
      (add_le_add hCf (mul_le_mul_of_nonneg_left hCg (Real.rpow_nonneg hε0.le δ)))
  rw [schurENorm_def, schurRowENorm_one, schurColENorm_one, max_le_iff]
  refine ⟨iSup_le fun k ↦ (tsum_scaledPolyWeight_le hδ hε0 (fun l ↦ k.1 - l.1)
      (fun l ↦ ‖B k l‖) fun _ ↦ norm_nonneg _).trans
        (hcomb _ _ (fun _ ↦ by positivity)
          (fun l ↦ mul_nonneg (le_trans zero_le_one (h1 (k.1 - l.1))) (norm_nonneg _))
          (summable_row_norm_of_one (toUnweightedSchur (X := X) (H := H) h1 B) k)
          (summable_row_norm_of_one B k)
          (tsum_row_norm_le_of_one (toUnweightedSchur (X := X) (H := H) h1 B) k)
          (tsum_row_norm_le_of_one B k)),
    iSup_le fun l ↦ (tsum_scaledPolyWeight_le hδ hε0 (fun k ↦ k.1 - l.1)
      (fun k ↦ ‖B k l‖) fun _ ↦ norm_nonneg _).trans
        (hcomb _ _ (fun _ ↦ by positivity)
          (fun k ↦ mul_nonneg (le_trans zero_le_one (h1 (k.1 - l.1))) (norm_nonneg _))
          (summable_col_norm_of_one (toUnweightedSchur (X := X) (H := H) h1 B) l)
          (summable_col_norm_of_one B l)
          (tsum_col_norm_le_of_one (toUnweightedSchur (X := X) (H := H) h1 B) l)
          (tsum_col_norm_le_of_one B l))⟩

/-- **Scaled-weight spectral radius equality**: for `δ ∈ (0, 1]` and
`ν_δ(x) = (1 + ‖x‖)^δ`, `r_{S_{ν_δ}^1}(A) = r_{S^1}(A)` for every `A ∈ S_{ν_δ}^1(X; B(H))`. -/
theorem spectralRadius_polyWeight_eq_unweighted [CompleteSpace H]
    {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1)
    [Fact (∀ x : EuclideanSpace ℝ (Fin d),
      0 < WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x)]
    [Fact (WeightSpace.IsSubmultWeight (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ))]
    (A : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H) :
    spectralRadius ℂ A =
      spectralRadius ℂ (toUnweightedSchur (X := X) (H := H)
        (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d)) hδ.1.le).one_le
        A) := by
  have h1 : ∀ x : EuclideanSpace ℝ (Fin d),
      1 ≤ WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x :=
    (WeightSpace.isAdmissibleWeight_polyWeight (E := EuclideanSpace ℝ (Fin d)) hδ.1.le).one_le
  refine le_antisymm ?_ (StarAlgebra.spectralRadius_map_le_of_algHom
    (toUnweightedSchur (X := X) (H := H) h1) A)
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbound (B : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H)
      {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      gelfandRadius B ≤ ‖toUnweightedSchur (X := X) (H := H) h1 B‖ + ε ^ δ * ‖B‖ := by
    let μ := scaledPolyWeight d δ ε
    have : Fact (∀ x, 0 < μ x) := ⟨fun x ↦ Real.rpow_pos_of_pos (by positivity) δ⟩
    have : Fact (WeightSpace.IsSubmultWeight μ) :=
      ⟨isSubmultWeight_scaledPolyWeight hδ.1.le hε0.le⟩
    have hμ_le_ν (x : EuclideanSpace ℝ (Fin d)) :
        μ x ≤ 1 * WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x := by
      rw [one_mul, WeightSpace.polyWeight_apply]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) hδ.1.le
    have hν_le_μ (x : EuclideanSpace ℝ (Fin d)) :
        WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x ≤ ε ^ (-δ) * μ x := by
      have hlin : 1 + ‖x‖ ≤ ε⁻¹ * (1 + ε * ‖x‖) := by
        rw [mul_add, mul_one, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
        linarith [(one_le_inv₀ hε0).mpr hε1]
      calc WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ x
          = (1 + ‖x‖) ^ δ := WeightSpace.polyWeight_apply δ x
        _ ≤ (ε⁻¹ * (1 + ε * ‖x‖)) ^ δ := Real.rpow_le_rpow (by positivity) hlin hδ.1.le
        _ = ε ^ (-δ) * μ x := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hε0.le,
              ← Real.rpow_neg hε0.le]; rfl
    let φ : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H →ₐ[ℂ]
        SchurMatrix μ 1 X H := inclusionWeightAlgHom zero_le_one hμ_le_ν
    have hg1 : gelfandRadius B ≤ gelfandRadius (φ B) := by
      refine gelfandRadius_le_of_norm_pow_le (ε ^ (-δ)) fun n ↦ ?_
      have hψ := norm_inclusionWeightScaleCLM_apply_le (Real.rpow_nonneg hε0.le (-δ)) hν_le_μ
        (φ (B ^ n))
      have heq : inclusionWeightScaleCLM (Real.rpow_nonneg hε0.le (-δ)) hν_le_μ (φ (B ^ n)) =
          B ^ n := ext fun k l ↦ by
        rw [inclusionWeightScaleCLM_apply]; dsimp only [φ]; rw [inclusionWeightAlgHom_apply]
      rwa [heq, map_pow] at hψ
    exact (hg1.trans (gelfandRadius_le_norm (φ B))).trans
      (norm_le_of_schurENorm_le (add_nonneg (norm_nonneg _)
        (mul_nonneg (Real.rpow_nonneg hε0.le δ) (norm_nonneg B))) (φ B)
        (schurENorm_scaledPolyWeight_le hδ hε0 B h1))
  have hle_unweighted
      (B : SchurMatrix (WeightSpace.polyWeight (E := EuclideanSpace ℝ (Fin d)) δ) 1 X H) :
      gelfandRadius B ≤ ‖toUnweightedSchur h1 B‖ := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrp := (Real.continuous_rpow_const (q := δ) hδ.1.le).tendsto 0 |>.comp h0
    rw [Function.comp_def, Real.zero_rpow hδ.1.ne'] at hrp
    have hlim : Tendsto (fun m : ℕ ↦ ‖toUnweightedSchur h1 B‖ + ((m : ℝ) + 1)⁻¹ ^ δ * ‖B‖)
        atTop (𝓝 ‖toUnweightedSchur h1 B‖) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hrp.mul_const ‖B‖)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun (m : ℕ) ↦
      hbound B (ε := ((m : ℝ) + 1)⁻¹) (inv_pos.mpr (add_pos_of_nonneg_of_pos m.cast_nonneg
        zero_lt_one)) (inv_le_one_of_one_le₀ (le_add_of_nonneg_left m.cast_nonneg)))
  refine ge_of_tendsto (tendsto_gelfandRadius (toUnweightedSchur h1 A))
    (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  have hn0 : n ≠ 0 := by omega
  have hpow : gelfandRadius A ^ n ≤ ‖toUnweightedSchur h1 A ^ n‖ := by
    rw [← gelfandRadius_pow_of_ne_zero A hn0, ← map_pow (toUnweightedSchur h1)]
    exact hle_unweighted (A ^ n)
  calc gelfandRadius A = (gelfandRadius A ^ n) ^ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast_mul (gelfandRadius_nonneg A), mul_inv_cancel₀ (by simpa),
          Real.rpow_one]
    _ ≤ ‖toUnweightedSchur h1 A ^ n‖ ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)

end InclusionsAndLemma46

end SchurMatrix

end Papers.arxiv_2407_16416
