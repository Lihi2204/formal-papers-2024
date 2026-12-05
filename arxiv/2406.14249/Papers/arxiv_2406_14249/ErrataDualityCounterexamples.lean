module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monse Guedes-Ayala, Pierre-Louis Poirion,
   Lars Schewe, Akiko Takeda, "Sparse Sub-gaussian Random Projections for Semidefinite
   Programming Relaxations", arXiv:2406.14249v1, https://arxiv.org/abs/2406.14249v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14249.Defs
public import Papers.arxiv_2406_14249.FeasibilityLifting

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.RCLike.Basic

/-!
# Counterexamples for Regularized SDP Primal Equivalence (`arXiv:2406.14249`, Item 6)

Concrete symmetric SDP counterexamples for Item 6 (`\label{prop: equivalence of primal of bounded
dual}`, `main.tex`, Section 4, lines 758–787) documented in
`README.md#formalization-notes`, built strictly on canonical `Matrix` / `SdpData` / `DualBounds`
carriers and proved in Lean with standard axioms:

1. **Dual-optimizer-in-box without strong duality**:
   `exists_sdp_duality_gap_with_optimal_dual_in_box` exhibits a symmetric `3 × 2` SDP where `(P)`
   and `(D)` are both nonempty with finite optimal values (`S.primalOptVal = 1`, `S.dualOptVal =
   0`), the dual feasible set `{(y_0, 0) : y_0 ≤ 0}` is an unbounded ray of dual optimal vectors
   containing `y = (0, 0)` in the strict interior of `B = ⟨![-2, -1], ![2, 1]⟩`, yet Slater's
   condition fails and `S.primalOptVal = 1 ≠ 0 = S.dualOptVal = regPrimalOptVal S B`.
2. **Literal global-box containment without `(D)`-feasibility**:
   `exists_sdp_dual_infeasible_primal_gap` exhibits a symmetric `2 × 1` SDP where `(P)` is nonempty
   and bounded (`S.primalOptVal = 0`), `(D)` is infeasible (`S.dualFeasibleSet = ∅`, so global
   containment `∀ y ∈ S.dualFeasibleSet, ...` holds vacuously for `B = ⟨![-1], ![1]⟩`), yet
   `regPrimalOptVal S B = ⊥ ≠ 0 = S.primalOptVal`.

## Main declarations

- `exists_sdp_duality_gap_with_optimal_dual_in_box`.
- `exists_sdp_dual_infeasible_primal_gap`.

## Formalization notes

See `README.md#formalization-notes` (Item 6) and `OptimalityBounds.lean`
(`prop_equivalence_of_primal_of_optimal_dual`, `prop_equivalence_of_primal_of_bounded_dual`).
-/

@[expose] public section

namespace Papers.arxiv_2406_14249

open scoped BigOperators Matrix

private lemma posSemidef_diagonal_of_nonneg {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_diagonal_of_self_adjoint d (funext fun _ ↦ by simp)) fun x ↦ ?_
  simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_comm (d i) (x i), ← mul_assoc]; exact mul_nonneg (mul_self_nonneg _) (hd i)

/-- Concrete symmetric `3 × 2` SDP counterexample to primal-value equivalence when strong duality
is omitted under the dual-optimizer-in-box reading: `(P)` and `(D)` are both nonempty with finite
optimal values (`S.primalOptVal = 1`, `S.dualOptVal = 0`), `S.dualFeasibleSet = {(y_0, 0) :
y_0 ≤ 0}` is an unbounded ray on which `S.dualObj` is identically `0`, and the dual optimal
vector `y = (0, 0)` lies in the strict interior of `DualBounds`, yet Slater's condition fails and
`S.primalOptVal = 1 ≠ 0 = S.dualOptVal = regPrimalOptVal S B`. -/
theorem exists_sdp_duality_gap_with_optimal_dual_in_box :
    let S : SdpData 3 2 :=
      { C := Matrix.diagonal ![1, 0, 0]
        A := ![diagUnit 3 1, Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]]
        b := ![0, 1] }
    let B : DualBounds 2 := ⟨![-2, -1], ![2, 1]⟩
    S.IsSymmetric ∧
      S.primalFeasibleSet.Nonempty ∧
      S.dualFeasibleSet.Nonempty ∧
      S.IsDualOptimal ![0, 0] ∧
      (∀ i : Fin 2, B.lb i < (![0, 0] : Fin 2 → ℝ) i ∧ (![0, 0] : Fin 2 → ℝ) i < B.ub i) ∧
      S.primalOptVal = 1 ∧
      S.dualOptVal = 0 ∧
      regPrimalOptVal S B = 0 := by
  dsimp only
  let S : SdpData 3 2 :=
    { C := Matrix.diagonal ![1, 0, 0]
      A := ![diagUnit 3 1, Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]]
      b := ![0, 1] }
  let B : DualBounds 2 := ⟨![-2, -1], ![2, 1]⟩
  have hC_entry : ∀ a b : Fin 3, S.C a b = if a = 0 ∧ b = 0 then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hA1_entry : ∀ a b : Fin 3,
      S.A 1 a b = if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1 else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hSymm : S.IsSymmetric :=
    ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [S, Matrix.diagonal],
     fun i ↦ by fin_cases i <;>
       [exact diagUnit_isSymm 3 1; (ext a b; fin_cases a <;> fin_cases b <;> simp [S])]⟩
  have hX0_mem : Matrix.diagonal ![1, 0, 0] ∈ S.primalFeasibleSet := by
    refine ⟨posSemidef_diagonal_of_nonneg fun i ↦ by fin_cases i <;> norm_num, fun i ↦ ?_⟩
    fin_cases i
    · change frobeniusInner (diagUnit 3 1) (Matrix.diagonal ![1, 0, 0]) = 0
      rw [frobeniusInner_diagUnit_left]; simp
    · change frobeniusInner (S.A 1) (Matrix.diagonal ![1, 0, 0]) = 1
      simp [frobeniusInner_eq_sum, Fin.sum_univ_three, hA1_entry]
  have hprimal_val : ∀ X ∈ S.primalFeasibleSet, S.primalObj X = 1 := by
    intro X hX; have hXsym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian
    have hX11 : X 1 1 = 0 := by
      have h0 := hX.2 0; change frobeniusInner (diagUnit 3 1) X = 0 at h0
      rwa [frobeniusInner_diagUnit_left] at h0
    have hX12 : X 1 2 = 0 := by
      by_contra hne
      let t : ℝ := -(X 2 2 + 1) / (2 * X 1 2); let w : Fin 3 → ℝ := ![0, t, 1]
      have hw0 : w 0 = 0 := rfl; have hw1 : w 1 = t := rfl; have hw2 : w 2 = 1 := rfl
      have hnonneg := hX.1.dotProduct_mulVec_nonneg w
      have hquad : star w ⬝ᵥ X *ᵥ w = 2 * t * X 1 2 + X 2 2 := by
        have h21 : X 2 1 = X 1 2 := (congrFun (congrFun hXsym.eq 2) 1).symm
        simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hw0, hw1, hw2,
          zero_mul, mul_zero, zero_add, hX11, h21]; ring
      rw [hquad] at hnonneg
      have hcalc : 2 * t * X 1 2 + X 2 2 = -1 := by dsimp [t]; field_simp [hne]; ring
      linarith
    have hX21 : X 2 1 = 0 := by rw [← hX12]; exact (congrFun (congrFun hXsym.eq 2) 1).symm
    have h1 := hX.2 1; change frobeniusInner (S.A 1) X = 1 at h1
    simp only [frobeniusInner_eq_sum, Fin.sum_univ_three, hA1_entry] at h1
    have hX00 : X 0 0 = 1 := by
      simp only [Fin.reduceEq, and_self, or_self, ↓reduceIte, one_mul, zero_mul,
        zero_add, add_zero, true_and, and_true, true_or, or_true] at h1; linarith
    change frobeniusInner S.C X = 1; simp only [frobeniusInner_eq_sum, Fin.sum_univ_three, hC_entry]
    simpa [Fin.reduceEq] using hX00
  have hprimalOpt : S.primalOptVal = 1 := le_antisymm
    (by have hmem := S.primalOptVal_le_of_mem hX0_mem; rwa [hprimal_val _ hX0_mem] at hmem)
    (S.le_primalOptVal_iff.mpr fun X hX ↦ by rw [hprimal_val X hX]; rfl)
  have hy0_mem : (![0, 0] : Fin 2 → ℝ) ∈ S.dualFeasibleSet := by
    rw [SdpData.mem_dualFeasibleSet_iff, show S.C - ∑ i : Fin 2, (![0, 0] : Fin 2 → ℝ) i • S.A i =
      Matrix.diagonal ![1, 0, 0] by
      ext a b; fin_cases a <;> fin_cases b <;> simp [S, Fin.sum_univ_two, Matrix.diagonal]]
    exact posSemidef_diagonal_of_nonneg fun i ↦ by fin_cases i <;> norm_num
  have hdual_val : ∀ y ∈ S.dualFeasibleSet, S.dualObj y = 0 := by
    intro y hy; rw [SdpData.mem_dualFeasibleSet_iff] at hy
    have hy1 : y 1 = 0 := by
      by_contra hne
      let t : ℝ := (|y 0| + 1) / (2 * y 1); let w : Fin 3 → ℝ := ![0, 1, t]
      have hw0 : w 0 = 0 := rfl; have hw1 : w 1 = 1 := rfl; have hw2 : w 2 = t := rfl
      have hnonneg := hy.dotProduct_mulVec_nonneg w
      have hquad : star w ⬝ᵥ (S.C - ∑ i : Fin 2, y i • S.A i) *ᵥ w = -y 0 - 2 * t * y 1 := by
        have hA0 : S.A 0 = diagUnit 3 1 := rfl
        simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
          Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hw0, hw1, hw2,
          zero_mul, mul_zero, zero_add, one_mul, mul_one,
          hC_entry, hA0, hA1_entry, diagUnit_apply, Fin.reduceEq]
        norm_num; ring
      rw [hquad] at hnonneg
      have hcalc : -y 0 - 2 * t * y 1 = -y 0 - |y 0| - 1 := by dsimp [t]; field_simp [hne]; ring
      linarith [neg_le_abs (y 0)]
    simp [SdpData.dualObj_def, S, Fin.sum_univ_two, hy1]
  have hdualOpt : S.IsDualOptimal ![0, 0] :=
    ⟨hy0_mem, fun y hy ↦ by rw [hdual_val y hy, hdual_val _ hy0_mem]⟩
  have hdualOptVal : S.dualOptVal = 0 := by
    rw [(S.isDualOptimal_iff_dualOptVal_eq.mp hdualOpt).2, hdual_val _ hy0_mem]; rfl
  have hy0_box : ∀ i : Fin 2, B.lb i < (![0, 0] : Fin 2 → ℝ) i ∧
      (![0, 0] : Fin 2 → ℝ) i < B.ub i := fun i ↦ by fin_cases i <;> simp [B]
  have hreg_low : (0 : EReal) ≤ regPrimalOptVal S B := by
    have h0 := le_regDualOptVal_of_mem (S := S) (B := B)
      ⟨hy0_mem, fun i ↦ ⟨(hy0_box i).1.le, (hy0_box i).2.le⟩⟩
    rw [hdual_val _ hy0_mem] at h0; exact h0.trans (regDualOptVal_le_regPrimalOptVal S B)
  have hreg_up_eps : ∀ ε : ℝ, 0 < ε → regPrimalOptVal S B ≤ ((2 * ε ^ 2 : ℝ) : EReal) := by
    intro ε hε; let v : Fin 3 → ℝ := ![0, ε, (2 * ε)⁻¹]
    have hv0 : v 0 = 0 := rfl; have hv1 : v 1 = ε := rfl; have hv2 : v 2 = (2 * ε)⁻¹ := rfl
    let V : RegPrimalVar 3 2 := ⟨Matrix.vecMulVec v v, ![0, 0], ![ε ^ 2, 0]⟩
    have hV_psd : V.X.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [Matrix.isHermitian_iff_isSymm]; ext a b; simp [V, Matrix.vecMulVec_apply, mul_comm])
      fun x ↦ by
        rw [show star x ⬝ᵥ V.X *ᵥ x = (v ⬝ᵥ x) * (v ⬝ᵥ x) by
          simp only [star_trivial, V, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
        exact mul_self_nonneg _
    have hV_mem : V ∈ regPrimalFeasibleSet S := by
      refine ⟨hV_psd, fun i ↦ by fin_cases i <;> simp [V],
        fun i ↦ by fin_cases i <;> simp [V, sq_nonneg], fun i ↦ ?_⟩
      fin_cases i
      · simp [S, V, v, frobeniusInner_diagUnit_left]; ring
      · change frobeniusInner (S.A 1) (Matrix.vecMulVec v v) + 0 - 0 = 1
        simp only [frobeniusInner_eq_sum, Fin.sum_univ_three, hA1_entry, Matrix.vecMulVec_apply,
          hv0, hv1, hv2, Fin.reduceEq, and_self, or_self, ↓reduceIte, one_mul, zero_mul, zero_add,
          add_zero, true_and, and_true, true_or, or_true, sub_zero]
        field_simp [hε.ne']; ring
    have hV_obj : regPrimalObj S B V = 2 * ε ^ 2 := by
      simp only [regPrimalObj_def, V, B, frobeniusInner_eq_sum, Fin.sum_univ_three,
        Fin.sum_univ_two, hC_entry, Matrix.vecMulVec_apply, hv0, Fin.reduceEq, and_self,
        ↓reduceIte, one_mul, zero_mul, add_zero, true_and, and_true,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    exact (regPrimalOptVal_le_of_mem (B := B) hV_mem).trans_eq (by rw [hV_obj])
  have hreg_up : regPrimalOptVal S B ≤ 0 := by
    by_contra hlt; rw [not_le] at hlt
    rcases eq_or_ne (regPrimalOptVal S B) ⊤ with htop | hne_top
    · have h1 := hreg_up_eps 1 one_pos; rw [htop] at h1
      exact not_le_of_gt (EReal.coe_lt_top (2 * (1 : ℝ) ^ 2)) h1
    · have hne_bot : regPrimalOptVal S B ≠ ⊥ := fun hbot ↦ by
        rw [hbot] at hreg_low; exact not_le_of_gt EReal.bot_lt_zero hreg_low
      lift regPrimalOptVal S B to ℝ using ⟨hne_top, hne_bot⟩ with r
      have hr : 0 < r := EReal.coe_lt_coe_iff.mp hlt
      have heps := hreg_up_eps (√(r / 4)) (Real.sqrt_pos.mpr (by linarith))
      rw [EReal.coe_le_coe_iff, Real.sq_sqrt (by linarith)] at heps; linarith
  exact ⟨hSymm, ⟨_, hX0_mem⟩, ⟨_, hy0_mem⟩, hdualOpt, hy0_box, hprimalOpt, hdualOptVal,
    le_antisymm hreg_up hreg_low⟩

/-- Concrete symmetric `2 × 1` SDP counterexample to primal-value equivalence when `(D)`-feasibility
is omitted under the literal global-box reading: `(P)` is nonempty and bounded (`S.primalOptVal
= 0`), `S.dualFeasibleSet = ∅` (so `∀ y ∈ S.dualFeasibleSet, ...` holds vacuously for `B =
⟨![-1], ![1]⟩`), yet `regPrimalOptVal S B = ⊥ ≠ 0 = S.primalOptVal`. -/
theorem exists_sdp_dual_infeasible_primal_gap :
    let S : SdpData 2 1 :=
      { C := Matrix.of ![![0, 1], ![1, 0]]
        A := ![diagUnit 2 1]
        b := ![0] }
    let B : DualBounds 1 := ⟨![-1], ![1]⟩
    S.IsSymmetric ∧
      S.primalFeasibleSet.Nonempty ∧
      S.dualFeasibleSet = ∅ ∧
      S.primalOptVal = 0 ∧
      regPrimalOptVal S B = ⊥ := by
  dsimp only
  let S : SdpData 2 1 :=
    { C := Matrix.of ![![0, 1], ![1, 0]]
      A := ![diagUnit 2 1]
      b := ![0] }
  let B : DualBounds 1 := ⟨![-1], ![1]⟩
  have hSymm : S.IsSymmetric :=
    ⟨by ext a b; fin_cases a <;> fin_cases b <;> simp [S],
     fun i ↦ by fin_cases i; exact diagUnit_isSymm 2 1⟩
  have hX0_mem : (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ S.primalFeasibleSet :=
    ⟨Matrix.PosSemidef.zero, fun i ↦ by fin_cases i; simp [S, frobeniusInner_zero_right]⟩
  have hprimal_val : ∀ X ∈ S.primalFeasibleSet, S.primalObj X = 0 := by
    intro X hX; have hXsym : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX.1.isHermitian
    have hX11 : X 1 1 = 0 := by
      have h0 := hX.2 0; change frobeniusInner (diagUnit 2 1) X = 0 at h0
      rwa [frobeniusInner_diagUnit_left] at h0
    have hX01 : X 0 1 = 0 := by
      by_contra hne
      let t : ℝ := -(X 0 0 + 1) / (2 * X 0 1); let w : Fin 2 → ℝ := ![1, t]
      have hw0 : w 0 = 1 := rfl; have hw1 : w 1 = t := rfl
      have hnonneg := hX.1.dotProduct_mulVec_nonneg w
      have hquad : star w ⬝ᵥ X *ᵥ w = X 0 0 + 2 * t * X 0 1 := by
        have h10 : X 1 0 = X 0 1 := (congrFun (congrFun hXsym.eq 1) 0).symm
        simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw0, hw1,
          one_mul, mul_one, hX11, h10]; ring
      rw [hquad] at hnonneg
      have hcalc : X 0 0 + 2 * t * X 0 1 = -1 := by dsimp [t]; field_simp [hne]; ring
      linarith
    have hX10 : X 1 0 = 0 := by rw [← hX01]; exact (congrFun (congrFun hXsym.eq 1) 0).symm
    change frobeniusInner S.C X = 0
    simp [S, frobeniusInner_eq_sum, Fin.sum_univ_two, hX01, hX10]
  have hprimalOpt : S.primalOptVal = 0 := le_antisymm
    (by have hmem := S.primalOptVal_le_of_mem hX0_mem; rwa [hprimal_val _ hX0_mem] at hmem)
    (S.le_primalOptVal_iff.mpr fun X hX ↦ by rw [hprimal_val X hX]; rfl)
  have hdualEmpty : S.dualFeasibleSet = ∅ := by
    ext y; simp only [Set.mem_empty_iff_false, iff_false]
    intro hy; rw [SdpData.mem_dualFeasibleSet_iff] at hy
    let t : ℝ := (y 0 - 1) / 2; let w : Fin 2 → ℝ := ![t, 1]
    have hw0 : w 0 = t := rfl; have hw1 : w 1 = 1 := rfl
    have hnonneg := hy.dotProduct_mulVec_nonneg w
    have hquad : star w ⬝ᵥ (S.C - ∑ i : Fin 1, y i • S.A i) *ᵥ w = 2 * t - y 0 := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hw0, hw1, S, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, diagUnit_apply]
      norm_num; ring
    rw [hquad] at hnonneg
    dsimp [t] at hnonneg; linarith
  have hle_t (t : ℝ) : regPrimalOptVal S B ≤ ((-2 * t + 1 : ℝ) : EReal) := by
    let v : Fin 2 → ℝ := ![t, -1]
    let V : RegPrimalVar 2 1 := ⟨Matrix.vecMulVec v v, ![0], ![1]⟩
    have hV_psd : V.X.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by rw [Matrix.isHermitian_iff_isSymm]; ext a b; simp [V, Matrix.vecMulVec_apply, mul_comm])
      fun x ↦ by
        rw [show star x ⬝ᵥ V.X *ᵥ x = (v ⬝ᵥ x) * (v ⬝ᵥ x) by
          simp only [star_trivial, V, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring]
        exact mul_self_nonneg _
    have hV_mem : V ∈ regPrimalFeasibleSet S := by
      refine ⟨hV_psd, fun i ↦ by fin_cases i; simp [V],
        fun i ↦ by fin_cases i; simp [V], fun i ↦ ?_⟩
      fin_cases i
      change frobeniusInner (diagUnit 2 1) (Matrix.vecMulVec v v) + 0 - 1 = 0
      rw [frobeniusInner_diagUnit_left]
      simp [Matrix.vecMulVec_apply, v]
    have hV_obj : regPrimalObj S B V = -2 * t + 1 := by
      simp [regPrimalObj_def, S, B, V, frobeniusInner_eq_sum, Fin.sum_univ_two, v]
      ring
    exact (regPrimalOptVal_le_of_mem (B := B) hV_mem).trans_eq (by rw [hV_obj])
  have hregBot : regPrimalOptVal S B = ⊥ := by
    by_contra hne
    rcases eq_or_ne (regPrimalOptVal S B) ⊤ with htop | hne_top
    · have h1 := hle_t 1; rw [htop] at h1
      exact not_le_of_gt (EReal.coe_lt_top _) h1
    · lift regPrimalOptVal S B to ℝ using ⟨hne_top, hne⟩ with r
      have hr := hle_t (max 1 (1 - r))
      rw [EReal.coe_le_coe_iff] at hr
      linarith [le_max_left (1 : ℝ) (1 - r), le_max_right (1 : ℝ) (1 - r)]
  exact ⟨hSymm, ⟨_, hX0_mem⟩, hdualEmpty, hprimalOpt, hregBot⟩

end Papers.arxiv_2406_14249
