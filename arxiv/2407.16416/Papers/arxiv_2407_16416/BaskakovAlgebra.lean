module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_16416.BaskakovBasic
public import PaperLib.Analysis.BanachAlgebra.BeurlingWiener
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Baskakov–Gohberg–Sjöstrand Banach `⋆`-Algebra and Wiener Pair (arXiv:2407.16416 §5)

Formalization of Proposition 5.2 and Theorem 5.3
of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*
(`arXiv:2407.16416`), proved purely under standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology PaperLib
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2407_16416

/-! ### 3. Unital Banach `⋆`-Algebra Structure (Proposition 5.2) -/

namespace BaskakovMatrix
section UnitalAndRing

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma baskakovENorm_one_lt_top :
    baskakovENorm ν (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp (Fin d → ℤ) H)) < ⊤ := by
  have hdiag0 : baskakovDiagENorm
      (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp (Fin d → ℤ) H)) 0 ≤
      ENNReal.ofReal ‖(1 : H →L[ℂ] H)‖ := by
    rw [baskakovDiagENorm_def]
    exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (by
      rw [sub_zero, InnerProductSpace.opMatrix_one_self])
  have hdiag_ne {l : Fin d → ℤ} (hl : l ≠ 0) :
      baskakovDiagENorm
        (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp (Fin d → ℤ) H)) l = 0 := by
    rw [baskakovDiagENorm_def]; refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
    rw [InnerProductSpace.opMatrix_one_ne (fun h ↦ hl (by
      have h1 := congrArg (k - ·) h; simpa only [sub_self, sub_sub_cancel] using h1.symm)),
      norm_zero, ENNReal.ofReal_zero]
  rw [baskakovENorm_def, tsum_eq_single (0 : Fin d → ℤ) (fun l hl ↦ by rw [hdiag_ne hl, zero_mul])]
  exact (mul_le_mul_left hdiag0 _).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

/-- Identity element `I` in `BaskakovMatrix ν H` (requiring no `ν 0 = 1` assumption). -/
instance instOne : One (BaskakovMatrix ν H) :=
  ⟨ofMatrix (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp (Fin d → ℤ) H))
    baskakovENorm_one_lt_top⟩

theorem one_def :
    (1 : BaskakovMatrix ν H) =
      ofMatrix (InnerProductSpace.opMatrix (1 : BoundedHilbertSeqOp (Fin d → ℤ) H))
        baskakovENorm_one_lt_top := rfl
theorem toMatrix_one_self (k : Fin d → ℤ) : (1 : BaskakovMatrix ν H).toMatrix k k = 1 :=
  InnerProductSpace.opMatrix_one_self k
theorem toMatrix_one_ne {k l : Fin d → ℤ} (hkl : k ≠ l) :
    (1 : BaskakovMatrix ν H).toMatrix k l = 0 := InnerProductSpace.opMatrix_one_ne hkl
@[simp, grind =] theorem toMatrix_one (k l : Fin d → ℤ) :
    (1 : BaskakovMatrix ν H).toMatrix k l = if k = l then 1 else 0 :=
  InnerProductSpace.opMatrix_one k l

theorem norm_one_eq [Fact (∀ x, 0 < ν x)] :
    ‖(1 : BaskakovMatrix ν H)‖ = ‖(1 : H →L[ℂ] H)‖ * ν 0 := by
  rw [norm_eq_tsum_diagSup, tsum_eq_single (0 : Fin d → ℤ)]
  · rw [DiscreteConvolution.intVec_zero, show diagSup (1 : BaskakovMatrix ν H).toMatrix 0 =
        ‖(1 : H →L[ℂ] H)‖ from by
      rw [diagSup_def]; simpa only [sub_zero, toMatrix_one_self] using
        (ciSup_const : (⨆ _ : Fin d → ℤ, ‖(1 : H →L[ℂ] H)‖) = ‖(1 : H →L[ℂ] H)‖)]
  · intro l hl
    have hne (k : Fin d → ℤ) : k ≠ k - l := fun h ↦ hl (by
      have h1 := congrArg (k - ·) h; simpa only [sub_self, sub_sub_cancel] using h1.symm)
    simp [diagSup_def, hne]

theorem norm_one_eq_of_nontrivial [Fact (∀ x, 0 < ν x)] [Nontrivial H] :
    ‖(1 : BaskakovMatrix ν H)‖ = ν 0 := by
  rw [norm_one_eq, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.norm_id, one_mul]
@[simp] theorem norm_one_of_apply_zero_eq_one [Fact (∀ x, 0 < ν x)] [Nontrivial H]
    (hν0 : ν 0 = 1) : ‖(1 : BaskakovMatrix ν H)‖ = 1 := by rw [norm_one_eq_of_nontrivial, hν0]

variable [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]

private lemma summable_norm_opMatrixMul (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    Summable fun n : Fin d → ℤ ↦ ‖A.toMatrix k n‖ * ‖B.toMatrix n l‖ := by
  have hν_pos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  set r : ℝ := ν (DiscreteConvolution.intVec (k - l)); have hr : 0 < r := hν_pos _
  have hB (m : Fin d → ℤ) : diagSup B.toMatrix m * ν (DiscreteConvolution.intVec m) ≤ ‖B‖ :=
    (B.summable_diagSup_mul_weight.le_tsum m fun _ _ ↦
      mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le).trans_eq B.norm_eq_tsum_diagSup.symm
  have hle (n : Fin d → ℤ) : r * (‖A.toMatrix k n‖ * ‖B.toMatrix n l‖) ≤
      (diagSup A.toMatrix (k - n) * ν (DiscreteConvolution.intVec (k - n))) * ‖B‖ := by
    have hwt : r ≤ ν (DiscreteConvolution.intVec (k - n)) *
        ν (DiscreteConvolution.intVec (n - l)) := by
      simpa only [r, ← DiscreteConvolution.intVec_add, sub_add_sub_cancel] using
        hsub (DiscreteConvolution.intVec (k - n)) (DiscreteConvolution.intVec (n - l))
    calc r * (‖A.toMatrix k n‖ * ‖B.toMatrix n l‖)
        ≤ (ν (DiscreteConvolution.intVec (k - n)) * ν (DiscreteConvolution.intVec (n - l))) *
            (diagSup A.toMatrix (k - n) * diagSup B.toMatrix (n - l)) :=
          mul_le_mul hwt (mul_le_mul (norm_le_diagSup_sub (A.baskakovDiagENorm_lt_top (k - n)))
            (norm_le_diagSup_sub (B.baskakovDiagENorm_lt_top (n - l))) (norm_nonneg _)
            (diagSup_nonneg _ _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (hν_pos _).le (hν_pos _).le)
      _ = (diagSup A.toMatrix (k - n) * ν (DiscreteConvolution.intVec (k - n))) *
            (diagSup B.toMatrix (n - l) * ν (DiscreteConvolution.intVec (n - l))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB (n - l))
            (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
  have hs := ((Equiv.subLeft k).summable_iff.2 A.summable_diagSup_mul_weight).mul_right ‖B‖
  simpa only [inv_mul_cancel_left₀ hr.ne'] using (Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg hr.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hle hs).mul_left r⁻¹

private lemma diagSup_mul_aux (A B : BaskakovMatrix ν H) (l : Fin d → ℤ) :
    (Summable fun m : Fin d → ℤ ↦
      (diagSup A.toMatrix m * ν (DiscreteConvolution.intVec m)) *
        (diagSup B.toMatrix (l - m) * ν (DiscreteConvolution.intVec (l - m)))) ∧
    (Summable fun m : Fin d → ℤ ↦ diagSup A.toMatrix m * diagSup B.toMatrix (l - m)) := by
  have hν_pos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  have hB (m : Fin d → ℤ) : diagSup B.toMatrix m * ν (DiscreteConvolution.intVec m) ≤ ‖B‖ :=
    (B.summable_diagSup_mul_weight.le_tsum m fun _ _ ↦
      mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le).trans_eq B.norm_eq_tsum_diagSup.symm
  have hcw : Summable fun m : Fin d → ℤ ↦
      (diagSup A.toMatrix m * ν (DiscreteConvolution.intVec m)) *
        (diagSup B.toMatrix (l - m) * ν (DiscreteConvolution.intVec (l - m))) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
      (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le))
      (fun m ↦ mul_le_mul_of_nonneg_left (hB (l - m))
        (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le))
      (A.summable_diagSup_mul_weight.mul_right ‖B‖)
  refine ⟨hcw, ?_⟩
  set r : ℝ := ν (DiscreteConvolution.intVec l); have hr : 0 < r := hν_pos _
  refine (Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hr.le
    (mul_nonneg (diagSup_nonneg _ _) (diagSup_nonneg _ _))) (fun m ↦ ?_) hcw).mul_left r⁻¹
    |>.congr fun m ↦ by rw [inv_mul_cancel_left₀ hr.ne']
  have hwt : r ≤ ν (DiscreteConvolution.intVec m) * ν (DiscreteConvolution.intVec (l - m)) := by
    simpa only [r, ← DiscreteConvolution.intVec_add, add_sub_cancel] using
      hsub (DiscreteConvolution.intVec m) (DiscreteConvolution.intVec (l - m))
  exact (mul_le_mul_of_nonneg_right hwt (mul_nonneg (diagSup_nonneg _ _)
    (diagSup_nonneg _ _))).trans_eq (by ring)

private lemma norm_opMatrixMul_entry_le (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    ‖opMatrixMul A.toMatrix B.toMatrix k (k - l)‖ ≤
      ∑' m : Fin d → ℤ, diagSup A.toMatrix m * diagSup B.toMatrix (l - m) := by
  rw [opMatrixMul_apply]
  have hnorm_c : Summable fun n : Fin d → ℤ ↦ ‖A.toMatrix k n ∘L B.toMatrix n (k - l)‖ :=
    (summable_norm_opMatrixMul A B k (k - l)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _
  have hnorm_sum := (Equiv.subLeft k).summable_iff.2 (summable_norm_opMatrixMul A B k (k - l))
  calc ‖∑' n : Fin d → ℤ, A.toMatrix k n ∘L B.toMatrix n (k - l)‖
      ≤ ∑' n : Fin d → ℤ, ‖A.toMatrix k n ∘L B.toMatrix n (k - l)‖ := norm_tsum_le_tsum_norm hnorm_c
    _ ≤ ∑' n : Fin d → ℤ, ‖A.toMatrix k n‖ * ‖B.toMatrix n (k - l)‖ :=
        hnorm_c.tsum_le_tsum (fun _ ↦ ContinuousLinearMap.opNorm_comp_le _ _)
          (summable_norm_opMatrixMul A B k (k - l))
    _ = ∑' m : Fin d → ℤ, ‖A.toMatrix k (k - m)‖ * ‖B.toMatrix (k - m) (k - l)‖ :=
        ((Equiv.subLeft k).tsum_eq _).symm
    _ ≤ ∑' m : Fin d → ℤ, diagSup A.toMatrix m * diagSup B.toMatrix (l - m) :=
        hnorm_sum.tsum_le_tsum (fun m ↦ mul_le_mul
          (norm_entry_le_diagSup (A.baskakovDiagENorm_lt_top m) k) (by
            have hidx : (k - m) - (k - l) = l - m := by abel
            rw [← hidx]; exact norm_le_diagSup_sub (M := B.toMatrix) (k := k - m) (l := k - l)
              (by rw [hidx]; exact B.baskakovDiagENorm_lt_top (l - m)))
          (norm_nonneg _) (diagSup_nonneg _ _)) (diagSup_mul_aux A B l).2

theorem diagSup_opMatrixMul_le (A B : BaskakovMatrix ν H) (l : Fin d → ℤ) :
    diagSup (opMatrixMul A.toMatrix B.toMatrix) l ≤
      ∑' m : Fin d → ℤ, diagSup A.toMatrix m * diagSup B.toMatrix (l - m) :=
  diagSup_le_of_forall_le fun k ↦ norm_opMatrixMul_entry_le A B k l

lemma baskakovENorm_opMatrixMul_le (A B : BaskakovMatrix ν H) :
    baskakovENorm ν (opMatrixMul A.toMatrix B.toMatrix) ≤ ENNReal.ofReal (‖A‖ * ‖B‖) := by
  have hν_pos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  let S : (Fin d → ℤ) → ℝ := fun l ↦ ∑' m : Fin d → ℤ,
    (diagSup A.toMatrix m * ν (DiscreteConvolution.intVec m)) *
      (diagSup B.toMatrix (l - m) * ν (DiscreteConvolution.intVec (l - m)))
  have hS_nn : ∀ l, 0 ≤ S l := fun l ↦ tsum_nonneg fun m ↦
    mul_nonneg (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
      (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
  have hterm (l k : Fin d → ℤ) :
      ν (DiscreteConvolution.intVec l) * ‖opMatrixMul A.toMatrix B.toMatrix k (k - l)‖ ≤ S l := by
    refine (mul_le_mul_of_nonneg_left (norm_opMatrixMul_entry_le A B k l)
      (hν_pos _).le).trans ?_
    rw [← (diagSup_mul_aux A B l).2.tsum_mul_left]
    exact ((diagSup_mul_aux A B l).2.mul_left _).tsum_le_tsum (fun m ↦ by
      have hwt : ν (DiscreteConvolution.intVec l) ≤
          ν (DiscreteConvolution.intVec m) * ν (DiscreteConvolution.intVec (l - m)) := by
        simpa only [← DiscreteConvolution.intVec_add, add_sub_cancel] using
          hsub (DiscreteConvolution.intVec m) (DiscreteConvolution.intVec (l - m))
      exact (mul_le_mul_of_nonneg_right hwt
        (mul_nonneg (diagSup_nonneg _ _) (diagSup_nonneg _ _))).trans_eq (by ring))
      (diagSup_mul_aux A B l).1
  have hbd : baskakovENorm ν (opMatrixMul A.toMatrix B.toMatrix) ≤
      ∑' l : Fin d → ℤ, ENNReal.ofReal (S l) := by
    rw [baskakovENorm_def]; refine tsum_le_tsum fun l ↦ ?_
    have hdiag : baskakovDiagENorm (opMatrixMul A.toMatrix B.toMatrix) l ≤
        ENNReal.ofReal (S l * (ν (DiscreteConvolution.intVec l))⁻¹) := by
      rw [baskakovDiagENorm_def]
      exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
        ((le_mul_inv_iff₀ (hν_pos _)).mpr (by rw [mul_comm]; exact hterm l k))
    exact (mul_le_mul_left hdiag _).trans_eq <| by
      rw [← ENNReal.ofReal_mul (mul_nonneg (hS_nn l) (inv_nonneg.mpr (hν_pos _).le)),
        inv_mul_cancel_right₀ (hν_pos _).ne']
  have hs := DiscreteConvolution.hasSum_tsum_mul_sub
    (A.summable_diagSup_mul_weight.congr fun m ↦
      (Real.norm_of_nonneg (mul_nonneg (diagSup_nonneg A.toMatrix m) (hν_pos _).le)).symm)
    (B.summable_diagSup_mul_weight.congr fun m ↦
      (Real.norm_of_nonneg (mul_nonneg (diagSup_nonneg B.toMatrix m) (hν_pos _).le)).symm)
  rw [← A.norm_eq_tsum_diagSup, ← B.norm_eq_tsum_diagSup] at hs
  exact hbd.trans_eq <| by rw [← ENNReal.ofReal_tsum_of_nonneg hS_nn hs.summable, hs.tsum_eq]

instance instMul : Mul (BaskakovMatrix ν H) :=
  ⟨fun A B ↦ ofMatrix (opMatrixMul A.toMatrix B.toMatrix)
    ((baskakovENorm_opMatrixMul_le A B).trans_lt ENNReal.ofReal_lt_top)⟩
theorem mul_def (A B : BaskakovMatrix ν H) :
    A * B = ofMatrix (opMatrixMul A.toMatrix B.toMatrix)
      ((baskakovENorm_opMatrixMul_le A B).trans_lt ENNReal.ofReal_lt_top) := rfl
@[simp, grind =] theorem toMatrix_mul_apply (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (A * B).toMatrix k l = ∑' n : Fin d → ℤ, A.toMatrix k n ∘L B.toMatrix n l := by
  rw [mul_def, toMatrix_ofMatrix, opMatrixMul_apply]

/-- Submultiplicativity of the Baskakov–Gohberg–Sjöstrand norm: `‖A * B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_mul_le (A B : BaskakovMatrix ν H) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg A) (norm_nonneg B)),
    ofReal_norm_eq_baskakovENorm]
  exact baskakovENorm_opMatrixMul_le A B

variable [CompleteSpace H]

private lemma summable_opMatrixMul (A B : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    Summable fun n : Fin d → ℤ ↦ A.toMatrix k n ∘L B.toMatrix n l :=
  (summable_norm_opMatrixMul A B k l).of_norm_bounded fun _ ↦
    ContinuousLinearMap.opNorm_comp_le _ _

lemma mul_assoc_aux (A B C : BaskakovMatrix ν H) : A * B * C = A * (B * C) := by
  apply toMatrix_injective; ext1 k; ext1 l
  have hν_pos : ∀ x, 0 < ν x := Fact.out; have hsub : WeightSpace.IsSubmultWeight ν := Fact.out
  let F : (Fin d → ℤ) × (Fin d → ℤ) → (H →L[ℂ] H) :=
    fun p ↦ A.toMatrix k p.1 ∘L B.toMatrix p.1 p.2 ∘L C.toMatrix p.2 l
  have hC (m : Fin d → ℤ) : diagSup C.toMatrix m * ν (DiscreteConvolution.intVec m) ≤ ‖C‖ :=
    (C.summable_diagSup_mul_weight.le_tsum m fun _ _ ↦
      mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le).trans_eq C.norm_eq_tsum_diagSup.symm
  have hF : Summable F := by
    set r : ℝ := ν (DiscreteConvolution.intVec (k - l)); have hr : 0 < r := hν_pos _
    let e : (Fin d → ℤ) × (Fin d → ℤ) ≃ (Fin d → ℤ) × (Fin d → ℤ) :=
      ⟨fun p ↦ (k - p.1, p.1 - p.2), fun q ↦ (k - q.1, k - q.1 - q.2),
        fun p ↦ by ext <;> simp, fun q ↦ by ext <;> simp⟩
    have hmaj : Summable fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦
        (diagSup A.toMatrix (k - p.1) * ν (DiscreteConvolution.intVec (k - p.1))) *
          (diagSup B.toMatrix (p.1 - p.2) * ν (DiscreteConvolution.intVec (p.1 - p.2))) * ‖C‖ :=
      e.summable_iff.2 ((A.summable_diagSup_mul_weight.mul_of_nonneg B.summable_diagSup_mul_weight
        (fun _ ↦ mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
        (fun _ ↦ mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)).mul_right ‖C‖)
    refine ((Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg hr.le (norm_nonneg _)) (fun p ↦ ?_)
      hmaj).mul_left r⁻¹ |>.congr fun p ↦ by rw [inv_mul_cancel_left₀ hr.ne']).of_norm
    have hwt : r ≤ ν (DiscreteConvolution.intVec (k - p.1)) *
        (ν (DiscreteConvolution.intVec (p.1 - p.2)) *
          ν (DiscreteConvolution.intVec (p.2 - l))) := by
      have h1 : k - l = (k - p.1) + ((p.1 - p.2) + (p.2 - l)) := by abel
      rw [show r = ν (DiscreteConvolution.intVec ((k - p.1) + ((p.1 - p.2) + (p.2 - l)))) by
        rw [← h1], DiscreteConvolution.intVec_add, DiscreteConvolution.intVec_add]
      exact (hsub _ _).trans (mul_le_mul_of_nonneg_left (hsub _ _) (hν_pos _).le)
    have hnormF : ‖F p‖ ≤ diagSup A.toMatrix (k - p.1) *
        (diagSup B.toMatrix (p.1 - p.2) * diagSup C.toMatrix (p.2 - l)) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_le_diagSup_sub (A.baskakovDiagENorm_lt_top (k - p.1)))
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (norm_le_diagSup_sub (B.baskakovDiagENorm_lt_top (p.1 - p.2)))
          (norm_le_diagSup_sub (C.baskakovDiagENorm_lt_top (p.2 - l)))
          (norm_nonneg _) (diagSup_nonneg _ _))) (norm_nonneg _) (diagSup_nonneg _ _))
    calc r * ‖F p‖
        ≤ (ν (DiscreteConvolution.intVec (k - p.1)) * (ν (DiscreteConvolution.intVec (p.1 - p.2)) *
            ν (DiscreteConvolution.intVec (p.2 - l)))) * (diagSup A.toMatrix (k - p.1) *
            (diagSup B.toMatrix (p.1 - p.2) * diagSup C.toMatrix (p.2 - l))) :=
          mul_le_mul hwt hnormF (norm_nonneg _)
            (mul_nonneg (hν_pos _).le (mul_nonneg (hν_pos _).le (hν_pos _).le))
      _ = (diagSup A.toMatrix (k - p.1) * ν (DiscreteConvolution.intVec (k - p.1))) *
            (diagSup B.toMatrix (p.1 - p.2) * ν (DiscreteConvolution.intVec (p.1 - p.2))) *
            (diagSup C.toMatrix (p.2 - l) * ν (DiscreteConvolution.intVec (p.2 - l))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC (p.2 - l)) (mul_nonneg
            (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le)
            (mul_nonneg (diagSup_nonneg _ _) (hν_pos _).le))
  have hlhs : ((A * B) * C).toMatrix k l = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), F p := by
    let e := Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)
    have he : Summable (fun q ↦ F (e q)) := e.summable_iff.2 hF
    rw [toMatrix_mul_apply, ← e.tsum_eq F, he.tsum_prod' fun n ↦ he.prod_factor n]
    refine tsum_congr fun n ↦ ?_; rw [toMatrix_mul_apply]
    let compR : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
      (ContinuousLinearMap.compL ℂ H H H).flip (C.toMatrix n l)
    exact ((summable_opMatrixMul A B k n).hasSum.mapL compR).tsum_eq.symm.trans
      (tsum_congr fun m ↦ ContinuousLinearMap.comp_assoc _ _ _)
  have hrhs : (A * (B * C)).toMatrix k l = ∑' p : (Fin d → ℤ) × (Fin d → ℤ), F p := by
    rw [toMatrix_mul_apply, hF.tsum_prod' fun m ↦ hF.prod_factor m]
    refine tsum_congr fun m ↦ ?_; rw [toMatrix_mul_apply]
    let compL : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) := ContinuousLinearMap.compL ℂ H H H (A.toMatrix k m)
    exact ((summable_opMatrixMul B C m l).hasSum.mapL compL).tsum_eq.symm
  exact hlhs.trans hrhs.symm

/-- Unital Banach ring structure on `BaskakovMatrix ν H` for positive submultiplicative weights. -/
instance instNormedRing : NormedRing (BaskakovMatrix ν H) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  npow := npowRec
  mul_assoc := mul_assoc_aux
  one_mul A := by
    ext k l; rw [toMatrix_mul_apply, tsum_eq_single k fun n hn ↦ by
      rw [toMatrix_one_ne hn.symm, ContinuousLinearMap.zero_comp], toMatrix_one_self]; rfl
  mul_one A := by
    ext k l; rw [toMatrix_mul_apply, tsum_eq_single l fun n hn ↦ by
      rw [toMatrix_one_ne hn, ContinuousLinearMap.comp_zero], toMatrix_one_self]; rfl
  left_distrib A B C := by
    apply toMatrix_injective; ext1 k; ext1 l
    simp only [toMatrix_mul_apply, toMatrix_add, ContinuousLinearMap.comp_add]
    exact (summable_opMatrixMul A B k l).tsum_add (summable_opMatrixMul A C k l)
  right_distrib A B C := by
    apply toMatrix_injective; ext1 k; ext1 l
    simp only [toMatrix_mul_apply, toMatrix_add, ContinuousLinearMap.add_comp]
    exact (summable_opMatrixMul A C k l).tsum_add (summable_opMatrixMul B C k l)
  zero_mul A := by ext k l; simp [toMatrix_mul_apply]
  mul_zero A := by ext k l; simp [toMatrix_mul_apply]
  dist_eq := dist_eq_norm_neg_add; norm_mul_le := norm_mul_le

/-- Unital Banach `ℂ`-algebra structure on `BaskakovMatrix ν H`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (BaskakovMatrix ν H) :=
  { Algebra.ofModule
      (fun c A B ↦ by
        apply toMatrix_injective; ext1 k; ext1 l
        simp only [toMatrix_mul_apply, toMatrix_smul, ContinuousLinearMap.smul_comp]
        exact ((summable_opMatrixMul A B k l).hasSum.const_smul c).tsum_eq)
      (fun c A B ↦ by
        apply toMatrix_injective; ext1 k; ext1 l
        simp only [toMatrix_mul_apply, toMatrix_smul, ContinuousLinearMap.comp_smul]
        exact ((summable_opMatrixMul A B k l).hasSum.const_smul c).tsum_eq) with
    norm_smul_le := norm_smul_le }

end UnitalAndRing

section StarStructure

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fact (WeightSpace.IsSymmWeight ν)]

/-- Adjoint-transpose involution `star A = [A_{l, k}^*]_{k, l}` on `BaskakovMatrix ν H`. -/
instance instStar : Star (BaskakovMatrix ν H) :=
  ⟨fun A ↦ ofMatrix (opMatrixStar A.toMatrix) (by
    rw [baskakovENorm_opMatrixStar Fact.out]; exact A.baskakovENorm_lt_top)⟩
theorem star_def (A : BaskakovMatrix ν H) :
    star A = ofMatrix (opMatrixStar A.toMatrix)
      (by rw [baskakovENorm_opMatrixStar Fact.out]; exact A.baskakovENorm_lt_top) := rfl
@[simp, grind =] theorem toMatrix_star_apply (A : BaskakovMatrix ν H) (k l : Fin d → ℤ) :
    (star A).toMatrix k l = (A.toMatrix l k).adjoint := by
  rw [star_def, toMatrix_ofMatrix, opMatrixStar_apply]
theorem norm_star_eq (A : BaskakovMatrix ν H) : ‖star A‖ = ‖A‖ := by
  rw [norm_def, norm_def, show (star A).toMatrix = opMatrixStar A.toMatrix from rfl,
    baskakovENorm_opMatrixStar Fact.out]

instance instStarAddMonoid : StarAddMonoid (BaskakovMatrix ν H) where
  __ := instStar
  star_involutive A := by ext k l; simp [ContinuousLinearMap.adjoint_adjoint]
  star_add A B := by
    apply toMatrix_injective; ext1 k; ext1 l
    rw [toMatrix_star_apply, toMatrix_add, toMatrix_add, toMatrix_star_apply,
      toMatrix_star_apply, map_add]
instance instNormedStarGroup [Fact (∀ x, 0 < ν x)] : NormedStarGroup (BaskakovMatrix ν H) where
  norm_star_le A := (norm_star_eq A).le
instance instStarModule : StarModule ℂ (BaskakovMatrix ν H) where
  star_smul c A := by
    apply toMatrix_injective; ext1 k; ext1 l
    rw [toMatrix_star_apply, toMatrix_smul, toMatrix_smul, toMatrix_star_apply, map_smulₛₗ,
      RCLike.star_def]

/-- Unital Banach `⋆`-algebra structure on `BaskakovMatrix ν H` (Proposition 5.2). -/
instance instStarRing [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)] :
    StarRing (BaskakovMatrix ν H) where
  __ := instStarAddMonoid
  star_mul A B := by
    apply toMatrix_injective; ext1 k; ext1 l
    rw [toMatrix_star_apply, toMatrix_mul_apply, toMatrix_mul_apply]
    have hsum := (summable_opMatrixMul A B l k).hasSum.map ContinuousLinearMap.adjoint
      (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous
    exact hsum.tsum_eq.symm.trans (tsum_congr fun n ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.adjoint_comp, toMatrix_star_apply])

end StarStructure

section EmbeddingAndSolid

variable {d : ℕ} {ν : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
  [Fact (WeightSpace.IsSymmWeight ν)]

/-- Contractive continuous linear embedding `BaskakovMatrix ν H →L[ℂ] B(ℓ²(ℤ^d; H))` for
positive submultiplicative symmetric weights `ν`. -/
def toOp : BaskakovMatrix ν H →L[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H :=
  toOpOfOneLe fun k ↦ WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight
    (Fact.out : ∀ x, 0 < ν x) Fact.out Fact.out (DiscreteConvolution.intVec k)

theorem toOp_def :
    (toOp : BaskakovMatrix ν H →L[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H) =
      toOpOfOneLe fun k ↦ WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight
        (Fact.out : ∀ x, 0 < ν x) Fact.out Fact.out (DiscreteConvolution.intVec k) := by rw [toOp]
@[simp, grind =] theorem toOp_apply_apply (A : BaskakovMatrix ν H)
    (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    toOp A f k = ∑' l : Fin d → ℤ, A.toMatrix k l (f l) := toOpOfOneLe_apply_apply _ A f k
@[simp, grind =] theorem opMatrix_toOp (A : BaskakovMatrix ν H) :
    InnerProductSpace.opMatrix (toOp A) = A.toMatrix := opMatrix_toOpOfOneLe _ A
theorem norm_toOp_le (A : BaskakovMatrix ν H) : ‖toOp A‖ ≤ ‖A‖ := norm_toOpOfOneLe_le _ A
theorem toOp_injective :
    Function.Injective (toOp : BaskakovMatrix ν H → BoundedHilbertSeqOp (Fin d → ℤ) H) :=
  toOpOfOneLe_injective _

/-- Injective contractive unital `⋆`-algebra embedding `BaskakovMatrix ν H →⋆ₐ[ℂ] B(ℓ²(ℤ^d; H))`
(Proposition 5.2). -/
def toOpStarAlgHom : BaskakovMatrix ν H →⋆ₐ[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H :=
  have hone : (toOp (1 : BaskakovMatrix ν H)) = 1 :=
    InnerProductSpace.eq_of_opMatrix_eq (by ext k l v; simp [opMatrix_toOp, toMatrix_one])
  { toFun := toOp
    map_one' := hone
    map_mul' A B := InnerProductSpace.eq_of_opMatrix_eq (by
      rw [opMatrix_toOp, ContinuousLinearMap.mul_def]; ext k l v
      have hnorm : Summable fun n : Fin d → ℤ ↦
          ‖InnerProductSpace.opMatrix (toOp A) k n‖ *
            ‖InnerProductSpace.opMatrix (toOp B) n l‖ := by
        simpa only [opMatrix_toOp] using summable_norm_opMatrixMul A B k l
      have hmul : InnerProductSpace.opMatrix (toOp A ∘L toOp B) k l =
          ∑' n : Fin d → ℤ, A.toMatrix k n ∘L B.toMatrix n l := by
        simpa only [opMatrix_toOp] using
          (opMatrix_comp_hasSum_norm (toOp A) (toOp B) k l hnorm).tsum_eq.symm
      rw [toMatrix_mul_apply, hmul])
    map_zero' := map_zero toOp
    map_add' := map_add toOp
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hone]
    map_star' A := InnerProductSpace.eq_of_opMatrix_eq (by
      rw [opMatrix_star_eq_opMatrixStar, opMatrix_toOp, opMatrix_toOp]; ext k l v; simp) }

theorem toOpStarAlgHom_def :
    ⇑(toOpStarAlgHom : BaskakovMatrix ν H →⋆ₐ[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H) = toOp := by
  funext A; rw [toOpStarAlgHom]; rfl
@[simp, grind =] theorem toOpStarAlgHom_apply (A : BaskakovMatrix ν H) :
    (toOpStarAlgHom : BaskakovMatrix ν H →⋆ₐ[ℂ] BoundedHilbertSeqOp (Fin d → ℤ) H) A =
      toOp A := by rw [toOpStarAlgHom_def]
theorem toOpStarAlgHom_injective :
    Function.Injective (toOpStarAlgHom (d := d) (ν := ν) (H := H)) := toOp_injective
theorem continuous_toOpStarAlgHom :
    Continuous (toOpStarAlgHom (d := d) (ν := ν) (H := H)) := toOp.continuous

/-- Packaging `BaskakovMatrix ν H` as a `SolidMatrixAlgebra` over `ℤ^d`. -/
def baskakovSolidMatrixAlgebra : SolidMatrixAlgebra (Fin d → ℤ) H where
  Carrier := BaskakovMatrix ν H
  toOp := toOpStarAlgHom
  toOp_injective := toOpStarAlgHom_injective
  toOp_continuous := continuous_toOpStarAlgHom
  solid a M hM := by
    have hM' : ∀ k l, ‖M k l‖ ≤ ‖a.toMatrix k l‖ := fun k l ↦ by
      simpa only [toOpStarAlgHom_apply, opMatrix_toOp] using hM k l
    refine ⟨ofMatrix M ((baskakovENorm_mono ν hM').trans_lt a.baskakovENorm_lt_top),
      by ext1 k; ext1 l; rw [toOpStarAlgHom_apply, opMatrix_toOp, toMatrix_ofMatrix], ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg a), ofReal_norm_eq_baskakovENorm,
      ofReal_norm_eq_baskakovENorm]
    exact baskakovENorm_mono ν hM'

theorem baskakovSolidMatrixAlgebra_carrier :
    (baskakovSolidMatrixAlgebra (d := d) (ν := ν) (H := H)).Carrier = BaskakovMatrix ν H := by
  rw [baskakovSolidMatrixAlgebra]

theorem baskakovSolidMatrixAlgebra_toOp_apply (A : BaskakovMatrix ν H) :
    (baskakovSolidMatrixAlgebra (d := d) (ν := ν) (H := H)).toOp
      (cast (baskakovSolidMatrixAlgebra_carrier (d := d) (ν := ν) (H := H)).symm A) =
      (toOpStarAlgHom (d := d) (ν := ν) (H := H)) A := by
  generalize hC : (baskakovSolidMatrixAlgebra_carrier (d := d) (ν := ν) (H := H)) = eqC
  revert hC
  dsimp only [baskakovSolidMatrixAlgebra]
  intro _; rfl

end EmbeddingAndSolid
end BaskakovMatrix

/-! ### 4. Modulation Operators, Fourier Series, and Baskakov's Theorem (Theorem 5.3) -/

section ModulationAndWienerPair

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Torus modulation unitary `M_ξ = diag[e^{i ⟨k, ξ⟩} I_H]` on `ℓ²(ℤ^d; H)`. -/
def modOp (ξ : EuclideanSpace ℝ (Fin d)) : BoundedHilbertSeqOp (Fin d → ℤ) H :=
  InnerProductSpace.diagLpCLM
    (fun k : Fin d → ℤ ↦ Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)))
    ⟨1, fun k ↦ (DiscreteConvolution.norm_exp_I_inner_intVec k ξ).le⟩

/-- Period-`1` torus modulation unitary `M_t = diag[e^{2πi k · t} I_H]` (`main.tex` L855). -/
def modOpTorus (t : EuclideanSpace ℝ (Fin d)) : BoundedHilbertSeqOp (Fin d → ℤ) H :=
  modOp ((2 * Real.pi) • t)

theorem modOp_def (ξ : EuclideanSpace ℝ (Fin d)) :
    (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H) =
      InnerProductSpace.diagLpCLM
        (fun k : Fin d → ℤ ↦
          Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)))
        ⟨1, fun k ↦ (DiscreteConvolution.norm_exp_I_inner_intVec k ξ).le⟩ := by rw [modOp]
theorem modOpTorus_def (t : EuclideanSpace ℝ (Fin d)) :
    (modOpTorus t : BoundedHilbertSeqOp (Fin d → ℤ) H) = modOp ((2 * Real.pi) • t) := by
  rw [modOpTorus]

@[simp, grind =] theorem modOp_apply_apply (ξ : EuclideanSpace ℝ (Fin d))
    (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H) f k =
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec k, ξ⟫_ℝ : ℂ)) • f k := by
  rw [modOp_def, InnerProductSpace.diagLpCLM_apply_apply]

@[simp, grind =] theorem modOpTorus_apply_apply (t : EuclideanSpace ℝ (Fin d))
    (f : HilbertSeq (Fin d → ℤ) H) (k : Fin d → ℤ) :
    (modOpTorus t : BoundedHilbertSeqOp (Fin d → ℤ) H) f k =
      Complex.exp (Complex.I * ((2 * Real.pi) * ⟪DiscreteConvolution.intVec k, t⟫_ℝ : ℂ)) •
        f k := by
  rw [modOpTorus_def, modOp_apply_apply, inner_smul_right, Complex.ofReal_mul]
  congr 2; push_cast; ring

@[simp] theorem modOp_zero : (modOp (0 : EuclideanSpace ℝ (Fin d)) :
    BoundedHilbertSeqOp (Fin d → ℤ) H) = 1 := by ext f k; simp
theorem modOp_add (ξ η : EuclideanSpace ℝ (Fin d)) :
    (modOp (ξ + η) : BoundedHilbertSeqOp (Fin d → ℤ) H) = modOp ξ ∘L modOp η := by
  ext f k
  simp only [modOp_apply_apply, ContinuousLinearMap.comp_apply, inner_add_right,
    Complex.ofReal_add, mul_add, Complex.exp_add, smul_smul]
@[simp] theorem modOp_comp_neg (ξ : EuclideanSpace ℝ (Fin d)) :
    (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H) ∘L modOp (-ξ) = 1 := by
  rw [← modOp_add, add_neg_cancel, modOp_zero]
@[simp] theorem modOp_neg_comp (ξ : EuclideanSpace ℝ (Fin d)) :
    (modOp (-ξ) : BoundedHilbertSeqOp (Fin d → ℤ) H) ∘L modOp ξ = 1 := by
  rw [← modOp_add, neg_add_cancel, modOp_zero]
theorem isUnit_modOp (ξ : EuclideanSpace ℝ (Fin d)) :
    IsUnit (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H) :=
  ⟨⟨modOp ξ, modOp (-ξ), modOp_comp_neg ξ, modOp_neg_comp ξ⟩, rfl⟩
theorem modOp_mem_unitary [CompleteSpace H] (ξ : EuclideanSpace ℝ (Fin d)) :
    (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H) ∈
      unitary (BoundedHilbertSeqOp (Fin d → ℤ) H) :=
  InnerProductSpace.diagLpCLM_mem_unitary _
    (fun k ↦ DiscreteConvolution.norm_exp_I_inner_intVec k ξ)
@[simp] theorem modOp_adjoint [CompleteSpace H] (ξ : EuclideanSpace ℝ (Fin d)) :
    (modOp ξ : BoundedHilbertSeqOp (Fin d → ℤ) H).adjoint = modOp (-ξ) := by
  ext f k
  rw [modOp_def, InnerProductSpace.diagLpCLM_adjoint, InnerProductSpace.diagLpCLM_apply_apply,
    modOp_apply_apply]
  congr 1; rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    inner_neg_right, Complex.ofReal_neg]; congr 1; ring

/-- Matrix representation of torus modulation conjugation `M_ξ T M_{-ξ}`. -/
@[simp, grind =] theorem opMatrix_modOp_conj (ξ : EuclideanSpace ℝ (Fin d))
    (T : BoundedHilbertSeqOp (Fin d → ℤ) H) (k l : Fin d → ℤ) :
    InnerProductSpace.opMatrix (modOp ξ ∘L T ∘L modOp (-ξ)) k l =
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec (k - l), ξ⟫_ℝ : ℂ)) •
        InnerProductSpace.opMatrix T k l := by
  rw [modOp_def, modOp_def, InnerProductSpace.opMatrix_diagLpCLM_comp,
    InnerProductSpace.opMatrix_comp_diagLpCLM, smul_smul, ← Complex.exp_add]
  congr 2; rw [DiscreteConvolution.intVec_sub, inner_sub_left, inner_neg_right, Complex.ofReal_sub,
    Complex.ofReal_neg]; ring

private def evalEntryCLM (k l : Fin d → ℤ) :
    BoundedHilbertSeqOp (Fin d → ℤ) H →L[ℂ] (H →L[ℂ] H) :=
  { toFun := fun T ↦ InnerProductSpace.opMatrix T k l
    map_add' := fun _ _ ↦ InnerProductSpace.opMatrix_add _ _ k l
    map_smul' := fun _ T ↦ InnerProductSpace.opMatrix_smul _ T k l
    cont := AddMonoidHomClass.continuous_of_bound
      ({ toFun := fun T : BoundedHilbertSeqOp (Fin d → ℤ) H ↦ InnerProductSpace.opMatrix T k l
         map_add' := fun _ _ ↦ InnerProductSpace.opMatrix_add _ _ k l
         map_smul' := fun _ T ↦ InnerProductSpace.opMatrix_smul _ T k l } :
        BoundedHilbertSeqOp (Fin d → ℤ) H →ₗ[ℂ] (H →L[ℂ] H))
      1 fun T ↦ (InnerProductSpace.norm_opMatrix_le T k l).trans_eq (one_mul _).symm }

private lemma evalEntryCLM_apply (k l : Fin d → ℤ) (T : BoundedHilbertSeqOp (Fin d → ℤ) H) :
    evalEntryCLM k l T = InnerProductSpace.opMatrix T k l := rfl

section EmbeddingAndFourier

variable {ν : EuclideanSpace ℝ (Fin d) → ℝ} [CompleteSpace H]
  [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]

private lemma hasSum_ofConv_mul {w : (Fin d → ℤ) → ℝ} [Fact (∀ k, 0 < w k)]
    [Fact (WeightSpace.IsSubmultWeight w)]
    (a b : BanachAlgebra.WeightedConvAlgebra w (BoundedHilbertSeqOp (Fin d → ℤ) H))
    (n : Fin d → ℤ) :
    HasSum (fun m : Fin d → ℤ ↦ a.ofConv m * b.ofConv (n - m)) ((a * b).ofConv n) := by
  rw [BanachAlgebra.WeightedConvAlgebra.ofConv_mul_eq_tsum_sub]
  let e : (Fin d → ℤ) ≃ {p : (Fin d → ℤ) × (Fin d → ℤ) // p.1 + p.2 = n} :=
    ⟨fun m ↦ ⟨(m, n - m), add_sub_cancel m n⟩, fun p ↦ p.1.1, fun _ ↦ rfl,
      fun p ↦ Subtype.ext <| Prod.ext rfl (eq_sub_of_add_eq' p.2).symm⟩
  exact (e.summable_iff.2
    (BanachAlgebra.WeightedConvAlgebra.summable_ofConv_mul_fiber a b n)).hasSum

private def sideDiagSeq [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    (A : BaskakovMatrix ν H) :
    SequenceSpace.WeightedLp 1 (ν ∘ DiscreteConvolution.intVec) Fact.out
      (BoundedHilbertSeqOp (Fin d → ℤ) H) :=
  SequenceSpace.WeightedLp.ofMemℓp (sideDiagOp A) (memℓp_gen <| by
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact A.summable_diagSup_mul_weight.congr fun n ↦ by
      rw [Function.comp_apply, norm_sideDiagOp_eq_diagSup, mul_comm,
        Real.norm_of_nonneg (mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (diagSup_nonneg _ _))])

/-- Isometric Banach-algebra embedding `BaskakovMatrix ν H →ₐ[ℂ] WeightedConvAlgebra` sending
`A` to its sequence of side-diagonal operators `(sideDiagOp A n)_{n ∈ ℤ^d}`. -/
def toWeightedConv
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))] :
    @AlgHom ℂ (BaskakovMatrix ν H)
      (BanachAlgebra.WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec)
        (BoundedHilbertSeqOp (Fin d → ℤ) H))
      _ _ _ _
      (@NormedAlgebra.toAlgebra ℂ _ _ _ BanachAlgebra.WeightedConvAlgebra.instNormedAlgebra) where
  toFun A := BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq A)
  map_one' := BanachAlgebra.WeightedConvAlgebra.ext fun n ↦ InnerProductSpace.eq_of_opMatrix_eq <|
    funext₂ fun k l ↦ by
      rw [BanachAlgebra.WeightedConvAlgebra.ofConv_toConv, sideDiagSeq,
        SequenceSpace.WeightedLp.ofMemℓp_apply, opMatrix_sideDiagOp]
      by_cases hn : n = 0
      · subst hn; rw [BanachAlgebra.WeightedConvAlgebra.ofConv_one_zero, sub_zero]
        by_cases hkl : k = l <;> simp [hkl, eq_comm]
      · rw [BanachAlgebra.WeightedConvAlgebra.ofConv_one_of_ne hn, InnerProductSpace.opMatrix_zero]
        by_cases h : l = k - n
        · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0, BaskakovMatrix.toMatrix_one_ne (fun hkl ↦
            hn (by have h1 : k = k - n := hkl.trans h
                   simpa only [sub_self, sub_sub_cancel] using (congrArg (k - ·) h1).symm))]
        · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]
  map_mul' A B := BanachAlgebra.WeightedConvAlgebra.ext fun n ↦ InnerProductSpace.eq_of_opMatrix_eq
    <| funext₂ fun k l ↦ by
      have hsum := ((hasSum_ofConv_mul (BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq A))
        (BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq B)) n).mapL
        (evalEntryCLM k l)).tsum_eq
      have hterm (m : Fin d → ℤ) :
          evalEntryCLM k l (sideDiagOp A m * sideDiagOp B (n - m)) =
            if l = k - n then A.toMatrix k (k - m) ∘L B.toMatrix (k - m) l else 0 := by
        change InnerProductSpace.opMatrix (sideDiagOp A m ∘L sideDiagOp B (n - m)) k l = _
        have hnorm : Summable fun r : Fin d → ℤ ↦
            ‖InnerProductSpace.opMatrix (sideDiagOp A m) k r‖ *
              ‖InnerProductSpace.opMatrix (sideDiagOp B (n - m)) r l‖ :=
          summable_of_ne_finset_zero (s := {k - m}) fun r hr ↦ by
            rw [Finset.mem_singleton] at hr
            rw [opMatrix_sideDiagOp, ite_eq_right_iff.mpr fun heq ↦ absurd heq hr, norm_zero,
              zero_mul]
        rw [(opMatrix_comp_hasSum_norm (sideDiagOp A m) (sideDiagOp B (n - m)) k l
            hnorm).tsum_eq.symm,
          tsum_eq_single (k - m) fun r hr ↦ by
            rw [opMatrix_sideDiagOp, ite_eq_right_iff.mpr fun heq ↦ absurd heq hr,
              ContinuousLinearMap.zero_comp]]
        by_cases h : l = k - n <;> simp [h, show k - m - (n - m) = k - n by abel]
      rw [BanachAlgebra.WeightedConvAlgebra.ofConv_toConv, sideDiagSeq,
        SequenceSpace.WeightedLp.ofMemℓp_apply, opMatrix_sideDiagOp]
      change _ = evalEntryCLM k l ((BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq A) *
        BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq B)).ofConv n)
      rw [← hsum]; simp only [sideDiagSeq, SequenceSpace.WeightedLp.ofMemℓp_apply] at hterm ⊢
      rw [tsum_congr hterm]
      by_cases h : l = k - n
      · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0, BaskakovMatrix.toMatrix_mul_apply]
        simp_rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0]
        exact ((Equiv.subLeft k).tsum_eq fun r ↦ A.toMatrix k r ∘L B.toMatrix r l).symm
      · simp [h]
  map_zero' := BanachAlgebra.WeightedConvAlgebra.ext fun n ↦ InnerProductSpace.eq_of_opMatrix_eq <|
    funext₂ fun k l ↦ by simp [sideDiagSeq]
  map_add' A B := BanachAlgebra.WeightedConvAlgebra.ext fun n ↦
    InnerProductSpace.eq_of_opMatrix_eq <| funext₂ fun k l ↦ by
      simp only [BanachAlgebra.WeightedConvAlgebra.ofConv_add_apply, sideDiagSeq,
        SequenceSpace.WeightedLp.ofMemℓp_apply, InnerProductSpace.opMatrix_add, opMatrix_sideDiagOp,
        BaskakovMatrix.toMatrix_add]
      split_ifs <;> simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, BanachAlgebra.WeightedConvAlgebra.algebraMap_eq_single]
    refine BanachAlgebra.WeightedConvAlgebra.ext fun n ↦ InnerProductSpace.eq_of_opMatrix_eq <|
      funext₂ fun k l ↦ ?_
    rw [BanachAlgebra.WeightedConvAlgebra.ofConv_toConv, sideDiagSeq,
      SequenceSpace.WeightedLp.ofMemℓp_apply, opMatrix_sideDiagOp]
    by_cases hn : n = 0
    · subst hn
      rw [BanachAlgebra.WeightedConvAlgebra.ofConv_single_self, Algebra.algebraMap_eq_smul_one,
        InnerProductSpace.opMatrix_smul, sub_zero]
      by_cases hkl : k = l <;> simp [hkl, eq_comm]
    · rw [BanachAlgebra.WeightedConvAlgebra.ofConv_single_of_ne _ hn,
        InnerProductSpace.opMatrix_zero]
      by_cases h : l = k - n
      · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd h h0, BaskakovMatrix.toMatrix_smul,
          BaskakovMatrix.toMatrix_one_ne (fun hkl ↦ hn (by
            have h1 : k = k - n := hkl.trans h
            simpa only [sub_self, sub_sub_cancel] using (congrArg (k - ·) h1).symm)), smul_zero]
      · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 h]

@[simp, grind =] theorem ofConv_toWeightedConv_apply
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (A : BaskakovMatrix ν H) (n : Fin d → ℤ) :
    (toWeightedConv A).ofConv n = sideDiagOp A n := by
  change (BanachAlgebra.WeightedConvAlgebra.toConv (sideDiagSeq A)).ofConv n = _
  rw [BanachAlgebra.WeightedConvAlgebra.ofConv_toConv]; rfl

@[simp] theorem norm_toWeightedConv
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (A : BaskakovMatrix ν H) : ‖toWeightedConv A‖ = ‖A‖ :=
  ((BanachAlgebra.WeightedConvAlgebra.hasSum_norm (toWeightedConv A)).congr_fun fun n ↦ by
    rw [ofConv_toWeightedConv_apply, Function.comp_apply, norm_sideDiagOp_eq_diagSup,
      mul_comm]).unique A.hasSum_diagSup_mul_weight

theorem toWeightedConv_injective
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))] :
    Function.Injective (toWeightedConv (d := d) (ν := ν) (H := H)) := by
  intro A B h; apply BaskakovMatrix.ext; intro k l
  simpa only [ofConv_toWeightedConv_apply, opMatrix_sideDiagOp, sub_sub_cancel, ite_true] using
    congrArg (fun x ↦ InnerProductSpace.opMatrix (x.ofConv (k - l)) k l) h

/-- Operator-valued Fourier series `f_A(ξ) = ∑' n, D_A(n) e^{i ⟨n, ξ⟩}`.
-/
theorem evalTorus_toWeightedConv
    [Fact (WeightSpace.IsSymmWeight ν)]
    [Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k)]
    [Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec))]
    (A : BaskakovMatrix ν H) (ξ : EuclideanSpace ℝ (Fin d)) :
    BanachAlgebra.evalTorus (toWeightedConv A) ξ =
      modOp ξ ∘L BaskakovMatrix.toOp A ∘L modOp (-ξ) := by
  have hν1 : ∀ k : Fin d → ℤ, 1 ≤ (ν ∘ DiscreteConvolution.intVec) k := fun k ↦
    WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight (Fact.out : ∀ x, 0 < ν x) Fact.out
      Fact.out (DiscreteConvolution.intVec k)
  apply InnerProductSpace.eq_of_opMatrix_eq; ext1 k; ext1 l
  have hsum := ((BanachAlgebra.summable_evalTorus_term hν1 (toWeightedConv A) ξ).hasSum.mapL
    (evalEntryCLM k l)).tsum_eq
  change evalEntryCLM k l (BanachAlgebra.evalTorus (toWeightedConv A) ξ) = _
  rw [BanachAlgebra.evalTorus_def, ← hsum]
  have hcongr : (∑' n : Fin d → ℤ, evalEntryCLM k l
      (Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec n, ξ⟫_ℝ : ℂ)) •
        (toWeightedConv A).ofConv n)) =
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec (k - l), ξ⟫_ℝ : ℂ)) •
        A.toMatrix k l := by
    rw [tsum_eq_single (k - l) fun n hn ↦ ?_]
    · simp [evalEntryCLM_apply]
    · simp [evalEntryCLM_apply, ite_eq_right_iff.mpr fun (h : l = k - n) ↦ absurd (by
        simpa only [sub_sub_cancel] using congrArg (k - ·) h.symm) hn]
  rw [hcongr]; simp only [opMatrix_modOp_conj, BaskakovMatrix.opMatrix_toOp]

end EmbeddingAndFourier

section FourierUniqueness

private def gridFreq (d N : ℕ) (q : Fin d → Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ 2 * Real.pi * ((q j : ℕ) : ℝ) / (N : ℝ))

private noncomputable def rootKernel {d : ℕ} (N : ℕ) (r : Fin d → ℤ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ * ∑ q : Fin d → Fin N,
    Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec r, gridFreq d N q⟫_ℝ : ℂ))

private lemma norm_rootKernel_le {d : ℕ} {N : ℕ} (hN : 0 < N) (r : Fin d → ℤ) :
    ‖rootKernel N r‖ ≤ 1 := by
  rw [rootKernel, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ q : Fin d → Fin N,
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec r, gridFreq d N q⟫_ℝ : ℂ))‖ ≤
      (N : ℝ) ^ d :=
    (norm_sum_le _ _).trans_eq <| (Finset.sum_congr rfl fun q _ ↦
      DiscreteConvolution.norm_exp_I_inner_intVec r (gridFreq d N q)).trans (by
      simp [Fintype.card_fin])
  have hpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN) d
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel₀ hpos.ne')

private lemma rootKernel_eq_zero_of_lt {d : ℕ} {r : Fin d → ℤ} {j₀ : Fin d} (hj₀ : r j₀ ≠ 0)
    {N : ℕ} (hN_lt : (r j₀).natAbs < N) : rootKernel N r = 0 := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN_lt
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let ζ : Fin d → ℂ := fun j ↦ Complex.exp (Complex.I * (2 * Real.pi * (r j : ℂ) / (N : ℂ)))
  have hexp (q : Fin d → Fin N) :
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec r, gridFreq d N q⟫_ℝ : ℂ)) =
        ∏ j : Fin d, (ζ j) ^ (q j : ℕ) := by
    rw [DiscreteConvolution.inner_intVec, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← Complex.exp_nat_mul]; congr 1
    simp only [gridFreq, PiLp.toLp_apply, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_intCast]; ring
  have hζ_ne : ζ j₀ ≠ 1 := by
    intro h1; rw [Complex.exp_eq_one_iff] at h1; obtain ⟨m, hm⟩ := h1
    have hdiv : (r j₀ : ℂ) / (N : ℂ) = (m : ℂ) := mul_left_cancel₀
      (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 : ℂ) * Real.pi * Complex.I ≠ 0)
      (by calc 2 * (Real.pi : ℂ) * Complex.I * ((r j₀ : ℂ) / (N : ℂ))
            = Complex.I * (2 * Real.pi * (r j₀ : ℂ) / (N : ℂ)) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by ring)
    have hnat : (r j₀).natAbs = m.natAbs * N := by
      have hint : r j₀ = m * (N : ℤ) := Int.cast_injective (α := ℂ) (by
        push_cast; exact (div_eq_iff hN_ne).mp hdiv)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hint
    have hm_pos : 0 < m.natAbs := by
      by_contra h0; have hm0 : m.natAbs = 0 := by omega
      rw [hm0, zero_mul] at hnat; exact hj₀ (Int.natAbs_eq_zero.mp hnat)
    have hle : N ≤ (r j₀).natAbs := hnat ▸ Nat.le_mul_of_pos_left N hm_pos; omega
  have hpowN : (ζ j₀) ^ N = 1 := by
    dsimp only [ζ]; rw [← Complex.exp_nat_mul, show (N : ℂ) * (Complex.I * (2 * Real.pi *
      (r j₀ : ℂ) / (N : ℂ))) = (r j₀ : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne]]
    exact Complex.exp_int_mul_two_pi_mul_I (r j₀)
  have hsum_j₀ : ∑ a : Fin N, (ζ j₀) ^ (a : ℕ) = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul (ζ j₀) N; rw [hpowN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [rootKernel, show ∑ q : Fin d → Fin N,
      Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec r, gridFreq d N q⟫_ℝ : ℂ)) =
      ∏ j : Fin d, ∑ a : Fin N, (ζ j) ^ (a : ℕ) from by
        simp_rw [hexp]; exact (Fintype.prod_sum fun j (a : Fin N) ↦ (ζ j) ^ (a : ℕ)).symm,
    Finset.prod_eq_zero (Finset.mem_univ j₀) hsum_j₀, mul_zero]

/-- Uniqueness of Fourier coefficients for norm-summable vector-valued trigonometric series on
`ℤ^d`, proved via discrete root-of-unity averaging and Tannery's dominated convergence. -/
theorem tsum_exp_I_inner_intVec_smul_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {c : (Fin d → ℤ) → E}
    (hc : Summable fun m : Fin d → ℤ ↦ ‖c m‖)
    (h0 : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ∑' m : Fin d → ℤ,
        Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec m, ξ⟫_ℝ : ℂ)) • c m = 0)
    (n : Fin d → ℤ) : c n = 0 := by
  let f : ℕ → (Fin d → ℤ) → E := fun N m ↦ rootKernel N (m - n) • c m
  let g : (Fin d → ℤ) → E := fun m ↦ if m = n then c n else 0
  have hf_tendsto (m : Fin d → ℤ) : Tendsto (f · m) atTop (𝓝 (g m)) := by
    by_cases hmn : m = n
    · subst hmn; refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have rk0 : rootKernel (d := d) N 0 = 1 := by
        simp only [rootKernel, DiscreteConvolution.intVec_zero, inner_zero_left,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow]
        exact inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega)))
      simp [f, g, rk0]
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, (m - n) j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact sub_ne_zero.mpr hmn (funext hall)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (((m - n) j₀).natAbs + 1)] with N hN
      have hlt : ((m - n) j₀).natAbs < N := by omega
      simp [f, g, ite_eq_right_iff.mpr fun h ↦ absurd h hmn, rootKernel_eq_zero_of_lt hj₀ hlt]
  have hlim := tendsto_tsum_of_dominated_convergence hc hf_tendsto (by
    filter_upwards [eventually_ge_atTop 1] with N hN m
    exact (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (norm_rootKernel_le hN (m - n))))
  have hzero : ∀ᶠ N in atTop, (∑' m : Fin d → ℤ, f N m) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with N _
    have hsum_q (q : Fin d → Fin N) : Summable fun m : Fin d → ℤ ↦
        Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec (m - n), gridFreq d N q⟫_ℝ : ℂ)) •
          c m :=
      (hc.congr fun m ↦ (by
        rw [norm_smul, DiscreteConvolution.norm_exp_I_inner_intVec, one_mul] :
        ‖c m‖ = ‖Complex.exp (Complex.I *
          (⟪DiscreteConvolution.intVec (m - n), gridFreq d N q⟫_ℝ : ℂ)) • c m‖)).of_norm
    have hterm_q (q : Fin d → Fin N) : (∑' m : Fin d → ℤ, Complex.exp (Complex.I *
        (⟪DiscreteConvolution.intVec (m - n), gridFreq d N q⟫_ℝ : ℂ)) • c m) = 0 := by
      have hexp (m : Fin d → ℤ) :
          Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec (m - n), gridFreq d N q⟫_ℝ : ℂ)) •
            c m = Complex.exp (-Complex.I *
              (⟪DiscreteConvolution.intVec n, gridFreq d N q⟫_ℝ : ℂ)) •
              (Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec m, gridFreq d N q⟫_ℝ : ℂ)) •
                c m) := by
        rw [smul_smul, ← Complex.exp_add, DiscreteConvolution.intVec_sub, inner_sub_left,
          Complex.ofReal_sub]; congr 2; ring
      have hsumm : Summable fun m : Fin d → ℤ ↦ Complex.exp (Complex.I *
          (⟪DiscreteConvolution.intVec m, gridFreq d N q⟫_ℝ : ℂ)) • c m :=
        (hc.congr fun m ↦ (by
          rw [norm_smul, DiscreteConvolution.norm_exp_I_inner_intVec, one_mul] :
          ‖c m‖ = ‖Complex.exp (Complex.I *
            (⟪DiscreteConvolution.intVec m, gridFreq d N q⟫_ℝ : ℂ)) • c m‖)).of_norm
      rw [tsum_congr hexp, hsumm.tsum_const_smul, h0 (gridFreq d N q), smul_zero]
    rw [show (∑' m : Fin d → ℤ, f N m) = ∑' m : Fin d → ℤ, ((N : ℂ) ^ d)⁻¹ •
        ∑ q : Fin d → Fin N, Complex.exp (Complex.I *
          (⟪DiscreteConvolution.intVec (m - n), gridFreq d N q⟫_ℝ : ℂ)) • c m from
        tsum_congr fun m ↦ by simp only [f, rootKernel, mul_smul, Finset.sum_smul],
      (summable_sum fun q _ ↦ hsum_q q).tsum_const_smul,
      Summable.tsum_finsetSum fun q _ ↦ hsum_q q,
      Finset.sum_congr rfl (fun q _ ↦ hterm_q q), Finset.sum_const_zero, smul_zero]
  rw [tsum_eq_single n (fun m hm ↦ by simp [g, hm])] at hlim
  simp only [g, ↓reduceIte] at hlim
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

end FourierUniqueness

section WienerPairTheorem

variable {ν : EuclideanSpace ℝ (Fin d) → ℝ} [CompleteSpace H]
  [Fact (∀ x, 0 < ν x)] [Fact (WeightSpace.IsSubmultWeight ν)]
  [Fact (WeightSpace.IsSymmWeight ν)]

/-- **Theorem 5.3 (`\label{Cvinverseclosed}`, Baskakov's Wiener-pair theorem)**: for any positive,
submultiplicative, symmetric weight `ν` on `ℝ^d` satisfying the GRS condition,
`BaskakovMatrix ν H →ₐ[ℂ] B(ℓ²(ℤ^d; H))` forms a Wiener pair. -/
theorem baskakov_isWienerPair (hgrs : WeightSpace.HasGRSCondition ν) :
    IsWienerPair (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)).toAlgHom := by
  rw [isWienerPair_iff]
  refine ⟨BaskakovMatrix.toOpStarAlgHom_injective, fun A hA ↦ ?_⟩
  have : Fact (∀ k : Fin d → ℤ, 0 < (ν ∘ DiscreteConvolution.intVec) k) :=
    ⟨fun _ ↦ (Fact.out : ∀ x, 0 < ν x) _⟩
  have : Fact (WeightSpace.IsSubmultWeight (ν ∘ DiscreteConvolution.intVec)) :=
    ⟨fun _ _ ↦ by
      simp only [Function.comp_apply, DiscreteConvolution.intVec_add]
      exact (Fact.out : WeightSpace.IsSubmultWeight ν) _ _⟩
  have hν1 : ∀ k : Fin d → ℤ, 1 ≤ (ν ∘ DiscreteConvolution.intVec) k := fun k ↦
    WeightSpace.one_le_of_isSubmultWeight_of_isSymmWeight (Fact.out : ∀ x, 0 < ν x) Fact.out
      Fact.out (DiscreteConvolution.intVec k)
  obtain ⟨u, hu⟩ := hA
  change (u : BoundedHilbertSeqOp (Fin d → ℤ) H) =
    (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)) A at hu
  rw [BaskakovMatrix.toOpStarAlgHom_apply] at hu
  set B : BoundedHilbertSeqOp (Fin d → ℤ) H := ((u⁻¹ : (BoundedHilbertSeqOp (Fin d → ℤ) H)ˣ) :
    BoundedHilbertSeqOp (Fin d → ℤ) H)
  have hB_left : B * BaskakovMatrix.toOp A = 1 := by
    rw [← hu, ← Units.val_mul, inv_mul_cancel]; rfl
  have hB_right : BaskakovMatrix.toOp A * B = 1 := by
    rw [← hu, ← Units.val_mul, mul_inv_cancel]; rfl
  obtain ⟨Fu, hFu⟩ := (BanachAlgebra.isUnit_weightedConvAlgebra_comp_intVec_iff
    (a := toWeightedConv A) hgrs).mpr fun ξ ↦ by
      rw [evalTorus_toWeightedConv]
      exact IsUnit.mul (isUnit_modOp ξ) (IsUnit.mul ⟨u, hu⟩ (isUnit_modOp (-ξ)))
  set F : BanachAlgebra.WeightedConvAlgebra (ν ∘ DiscreteConvolution.intVec)
      (BoundedHilbertSeqOp (Fin d → ℤ) H) := ↑Fu⁻¹
  have hF_eval (ξ : EuclideanSpace ℝ (Fin d)) :
      BanachAlgebra.evalTorus F ξ = modOp ξ ∘L B ∘L modOp (-ξ) := by
    have hev := congrArg (BanachAlgebra.evalTorusHom hν1 ξ) (show F * toWeightedConv A = 1 by
      rw [← hFu, ← Units.val_mul, inv_mul_cancel, Units.val_one])
    rw [map_mul, map_one, BanachAlgebra.evalTorusHom_apply, BanachAlgebra.evalTorusHom_apply,
      evalTorus_toWeightedConv] at hev
    have hR : (modOp ξ ∘L BaskakovMatrix.toOp A ∘L modOp (-ξ)) *
        (modOp ξ ∘L B ∘L modOp (-ξ)) = 1 := by
      simp only [ContinuousLinearMap.mul_def]
      calc (modOp ξ ∘L BaskakovMatrix.toOp A ∘L modOp (-ξ)) ∘L (modOp ξ ∘L B ∘L modOp (-ξ))
          = modOp ξ ∘L (BaskakovMatrix.toOp A ∘L (modOp (-ξ) ∘L modOp ξ) ∘L B) ∘L modOp (-ξ) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = 1 := by
            rw [modOp_neg_comp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
              show BaskakovMatrix.toOp A ∘L B = 1 from hB_right, ContinuousLinearMap.one_def,
              ContinuousLinearMap.id_comp, modOp_comp_neg]; rfl
    rw [← mul_one (BanachAlgebra.evalTorus F ξ), ← hR, ← mul_assoc, hev, one_mul]
  have hcoeff (k n : Fin d → ℤ) :
      InnerProductSpace.opMatrix (F.ofConv n) k (k - n) =
        InnerProductSpace.opMatrix B k (k - n) := by
    let G := F - BanachAlgebra.WeightedConvAlgebra.single (ν := ν ∘ DiscreteConvolution.intVec) n B
    have hG_sum : Summable fun m : Fin d → ℤ ↦
        ‖InnerProductSpace.opMatrix (G.ofConv m) k (k - n)‖ :=
      (BanachAlgebra.summable_norm_ofConv_of_one_le hν1 G).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) (fun m ↦ InnerProductSpace.norm_opMatrix_le _ k (k - n))
    have hG_zero (ξ : EuclideanSpace ℝ (Fin d)) :
        ∑' m : Fin d → ℤ, Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec m, ξ⟫_ℝ : ℂ)) •
          InnerProductSpace.opMatrix (G.ofConv m) k (k - n) = 0 := by
      have htsum := ((BanachAlgebra.summable_evalTorus_term hν1 G ξ).hasSum.mapL
        (evalEntryCLM k (k - n))).tsum_eq
      rw [← BanachAlgebra.evalTorus_def] at htsum
      have hlhs : (∑' m : Fin d → ℤ, Complex.exp (Complex.I *
          (⟪DiscreteConvolution.intVec m, ξ⟫_ℝ : ℂ)) •
            InnerProductSpace.opMatrix (G.ofConv m) k (k - n)) =
          evalEntryCLM k (k - n) (BanachAlgebra.evalTorus G ξ) := by
        simpa only [evalEntryCLM_apply,
          InnerProductSpace.opMatrix_smul] using htsum
      have hevG : BanachAlgebra.evalTorus G ξ = (modOp ξ ∘L B ∘L modOp (-ξ)) -
          Complex.exp (Complex.I * (⟪DiscreteConvolution.intVec n, ξ⟫_ℝ : ℂ)) • B := by
        have hsub : G = F + (-1 : ℂ) • BanachAlgebra.WeightedConvAlgebra.single
            (ν := ν ∘ DiscreteConvolution.intVec) n B := by
          dsimp only [G]
          exact (_root_.sub_eq_add_neg F _).trans (by rw [neg_one_smul])
        rw [hsub, BanachAlgebra.evalTorus_add hν1, BanachAlgebra.evalTorus_smul hν1, hF_eval ξ,
          BanachAlgebra.evalTorus_single, neg_one_smul, ← _root_.sub_eq_add_neg]
      rw [hlhs, hevG, map_sub]
      simp [evalEntryCLM_apply, opMatrix_modOp_conj, sub_self]
    simpa [G, sub_eq_zero] using tsum_exp_I_inner_intVec_smul_eq_zero hG_sum hG_zero n
  have hB_lt : baskakovENorm ν (InnerProductSpace.opMatrix B) < ⊤ := by
    have hdiag (n : Fin d → ℤ) :
        baskakovDiagENorm (InnerProductSpace.opMatrix B) n ≤ ENNReal.ofReal ‖F.ofConv n‖ := by
      rw [baskakovDiagENorm_def]
      exact iSup_le fun k ↦ ENNReal.ofReal_le_ofReal
        (by rw [← hcoeff k n]; exact InnerProductSpace.norm_opMatrix_le _ k (k - n))
    have hle : baskakovENorm ν (InnerProductSpace.opMatrix B) ≤ ENNReal.ofReal ‖F‖ := by
      rw [baskakovENorm_def]
      have hcongr : (∑' n : Fin d → ℤ, ENNReal.ofReal ‖F.ofConv n‖ *
          ENNReal.ofReal (ν (DiscreteConvolution.intVec n))) =
          ∑' n : Fin d → ℤ, ENNReal.ofReal ((ν ∘ DiscreteConvolution.intVec) n * ‖F.ofConv n‖) :=
        tsum_congr fun n ↦ by
          rw [Function.comp_apply, mul_comm (ν _), ENNReal.ofReal_mul (norm_nonneg _)]
      have hs := BanachAlgebra.WeightedConvAlgebra.hasSum_norm F
      have hof : (∑' n : Fin d → ℤ,
          ENNReal.ofReal ((ν ∘ DiscreteConvolution.intVec) n * ‖F.ofConv n‖)) =
          ENNReal.ofReal ‖F‖ :=
        (ENNReal.ofReal_tsum_of_nonneg
          (f := fun n ↦ (ν ∘ DiscreteConvolution.intVec) n * ‖F.ofConv n‖)
          (fun n ↦ mul_nonneg ((Fact.out : ∀ x, 0 < ν x) _).le (norm_nonneg _))
          hs.summable).symm.trans (congrArg ENNReal.ofReal hs.tsum_eq)
      exact (tsum_le_tsum fun n ↦ mul_le_mul_left (hdiag n) _).trans_eq (hcongr.trans hof)
    exact hle.trans_lt ENNReal.ofReal_lt_top
  let Ainv : BaskakovMatrix ν H := BaskakovMatrix.ofMatrix (InnerProductSpace.opMatrix B) hB_lt
  have hAinv_op : BaskakovMatrix.toOp Ainv = B :=
    InnerProductSpace.eq_of_opMatrix_eq (BaskakovMatrix.opMatrix_toOp Ainv)
  refine ⟨⟨A, Ainv, ?_, ?_⟩, rfl⟩
  · exact BaskakovMatrix.toOp_injective <| by
      change BaskakovMatrix.toOp (A * Ainv) = BaskakovMatrix.toOp 1
      rw [← BaskakovMatrix.toOpStarAlgHom_apply, map_mul, BaskakovMatrix.toOpStarAlgHom_apply,
        BaskakovMatrix.toOpStarAlgHom_apply, hAinv_op, hB_right,
        ← BaskakovMatrix.toOpStarAlgHom_apply, map_one]
  · exact BaskakovMatrix.toOp_injective <| by
      change BaskakovMatrix.toOp (Ainv * A) = BaskakovMatrix.toOp 1
      rw [← BaskakovMatrix.toOpStarAlgHom_apply, map_mul, BaskakovMatrix.toOpStarAlgHom_apply,
        BaskakovMatrix.toOpStarAlgHom_apply, hAinv_op, hB_left,
        ← BaskakovMatrix.toOpStarAlgHom_apply, map_one]

theorem baskakov_isSymmetricStarAlgebra (hgrs : WeightSpace.HasGRSCondition ν) :
    StarAlgebra.IsSymmetricStarAlgebra (BaskakovMatrix ν H) :=
  have : StarAlgebra.IsSymmetricStarAlgebra (BoundedHilbertSeqOp (Fin d → ℤ) H) :=
    isSymmetricStarAlgebra_boundedOp (Fin d → ℤ) H
  isSymmetricStarAlgebra_of_isWienerPair
    (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)) (baskakov_isWienerPair hgrs)

theorem baskakov_spectrum_eq (hgrs : WeightSpace.HasGRSCondition ν) (A : BaskakovMatrix ν H) :
    spectrum ℂ (BaskakovMatrix.toOp A) = spectrum ℂ A :=
  ((isWienerPair_iff_spectrum_eq
    (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)).toAlgHom).mp
    (baskakov_isWienerPair hgrs)).2 A

theorem baskakov_isWienerPair_of_isAdmissibleWeight
    (hν : WeightSpace.IsAdmissibleWeight ν) :
    IsWienerPair (BaskakovMatrix.toOpStarAlgHom (d := d) (ν := ν) (H := H)).toAlgHom ∧
      StarAlgebra.IsSymmetricStarAlgebra (BaskakovMatrix ν H) :=
  ⟨baskakov_isWienerPair hν.hasGRSCondition, baskakov_isSymmetricStarAlgebra hν.hasGRSCondition⟩

end WienerPairTheorem
end ModulationAndWienerPair
end Papers.arxiv_2407_16416
