module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.ConstraintRegions
public import Papers.arxiv_2409_12630.ObjectiveUncertainty
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane-Counting Procedures and Applications for Constraint Uncertainty

Formalization of Section 4.1 (`main.tex:634-749`) and Section 2.2
models (`main.tex:151-163`) from Jannis Kurtz, *"Bounding the Optimal Number of Policies for Robust
K-Adaptability"*, `arXiv:2409.12630v2`:
- **4-step & row-wise bounds (`main.tex:634-662`)**: `fourStepVBar`, `fourStepVUnder`,
  `hyperplaneSet_ncard_le_prod_Icc`, `fourStep_hyperplaneSet_ncard_le`,
  `fourStep_maxHyperplaneCount_le`, `rowWiseBeta`, `hyperplaneSet_ncard_le_sum_prod_Icc_of_mixed`,
  `rowWise_hyperplaneSet_ncard_le`, `rowWise_maxHyperplaneCount_le`.
- **Box second-stage (`\label{ex:rhs-number-of-values}`, Case 1)**: `intBoxY`,
  `y_dot_sub_y_dot_le_abs`, `rhsBox_*` sharp/paper bounds, and `exRhs_literal_equality_disproof`
  refuting literal equality at `main.tex:668`.
- **Hyperplane exclusion (`main.tex:741-748`)**: `hyperplane_disjoint_of_sSup_lt`,
  `hyperplane_notMem_of_sSup_lt`, `hyperplane_disjoint_of_lt_sInf`, `hyperplane_notMem_of_lt_sInf`,
  `hyperplaneSet_ncard_le_of_compact_interval`.
- **Capital budgeting (`main.tex:683-706`, Case 1)**: `cbConstrLiteralWrong_disproof` (disproving
  omitted `1/2` on `\Phi` at `main.tex:688`), scaled `cbConstrSys`, `cbConstr_isFeasible_iff`,
  `cbConstr_maxHyperplaneCount_le*`, `cbConstr_twoStage_eq_kAdapt`, `cbConstr_isOptimal_iff`,
  `cbConstr_reward_twoStage_eq_kAdapt`, `cbConstr_obj_indep_twoStage_eq_kAdapt`.
- **Capacitated facility location (`main.tex:708-739`)**: `cflX`, `cflY`, `cflTotalDemand`,
  `cflSys`, `cflObj`, `cflSys_isFeasible_iff`, `cflSys_rank_fixedRecourseMatrix_le`,
  `cfl_nondeg_hyperplaneSet_ncard_le`, `cfl_exists_recourseStable_cover`, `cfl_twoStage_eq_kAdapt`,
  `cfl_obj_indep_twoStage_eq_kAdapt`, `cfl_uniformDemand_kAdapt`.
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace

/-! ### 1. 4-Step Integer Procedure and Mixed-Integer Row-Wise Bound (`main.tex:634-662`) -/

section HyperplaneProcedures

/-- Interval form of the 4-step integer procedure (`main.tex:634-656`). -/
theorem hyperplaneSet_ncard_le_prod_Icc {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {A0z : Matrix (Fin m) (Fin n_x) ℤ}
    {Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ} {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} {h0z : Fin m → ℤ}
    {Hiz : Matrix (Fin m) (Fin n_ξ) ℤ} (hA0 : ∀ l j, sys.A0 l j = (A0z l j : ℝ))
    (hAi : ∀ i l j, sys.Ai i l j = (Aiz i l j : ℝ)) (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hh0 : ∀ l, sys.h0 l = (h0z l : ℝ))
    (hHi : ∀ l i, sys.Hi l i = (Hiz l i : ℝ)) (vUnder vBar : Fin (n_ξ + 1) → ℤ) {x : Fin n_x → ℤ}
    (hbound0 : ∀ y ∈ Yset (intToEuclid x), ∀ l : Fin m,
      ({ξ : EuclidVec n_ξ | ⟪sys.normalVec (intToEuclid x) y l, ξ⟫ =
        sys.rhsScalar (intToEuclid x) y l} ∩ U).Nonempty →
      h0z l - ∑ j : Fin n_x, A0z l j * x j - ∑ j : Fin n_y, B0z l j * y j ∈
        Set.Icc (vUnder 0) (vBar 0))
    (hboundi : ∀ y ∈ Yset (intToEuclid x), ∀ l : Fin m,
      ({ξ : EuclidVec n_ξ | ⟪sys.normalVec (intToEuclid x) y l, ξ⟫ =
        sys.rhsScalar (intToEuclid x) y l} ∩ U).Nonempty →
      ∀ i : Fin n_ξ, ∑ j : Fin n_x, Aiz i l j * x j + ∑ j : Fin n_y, Biz i l j * y j - Hiz l i ∈
        Set.Icc (vUnder i.succ) (vBar i.succ)) :
    (hyperplaneSet sys U Yset (intToEuclid x)).ncard ≤
      ∏ i : Fin (n_ξ + 1), (vBar i - vUnder i + 1).toNat := by
  classical
  let box := Fintype.piFinset fun i : Fin (n_ξ + 1) ↦ Finset.Icc (vUnder i) (vBar i)
  let toPair : (Fin (n_ξ + 1) → ℤ) → EuclidVec n_ξ × ℝ := fun t ↦
    (WithLp.toLp 2 (fun i : Fin n_ξ ↦ (t i.succ : ℝ)), (t 0 : ℝ))
  refine (hyperplaneSet_ncard_le_of_pairs sys U Yset (intToEuclid x) (box.image toPair)
    fun y hy l hne ↦ ?_).trans <| Finset.card_image_le.trans_eq <| (Fintype.card_piFinset _).trans
      (Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; congr 1; ring)
  let t : Fin (n_ξ + 1) → ℤ := Fin.cons
    (h0z l - ∑ j : Fin n_x, A0z l j * x j - ∑ j : Fin n_y, B0z l j * y j)
    (fun i ↦ ∑ j : Fin n_x, Aiz i l j * x j + ∑ j : Fin n_y, Biz i l j * y j - Hiz l i)
  refine Finset.mem_image.mpr ⟨t, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <|
    Fin.cases (by simpa [t] using hbound0 y hy l hne)
      (fun r ↦ by simpa [t] using hboundi y hy l hne r) i, ?_⟩
  ext1
  · ext i; rw [AffineConstrSystem.normalVec_apply]
    simp only [toPair, t, Fin.cons_succ, Matrix.mulVec, dotProduct, intToEuclid_apply,
      hAi, hBi, hHi]
    push_cast; rfl
  · rw [AffineConstrSystem.rhsScalar_def]
    simp only [toPair, t, Fin.cons_zero, Matrix.mulVec, dotProduct, intToEuclid_apply,
      hA0, hB0, hh0]
    push_cast; rfl

/-- Upper endpoints `\bar v_0, \bar v_i` of the 4-step integer procedure (`main.tex:642-654`). -/
def fourStepVBar {n_x n_y n_ξ m : ℕ} (A0z : Matrix (Fin m) (Fin n_x) ℤ)
    (Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ) (B0z : Matrix (Fin m) (Fin n_y) ℤ)
    (Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ) (h0z : Fin m → ℤ)
    (Hiz : Matrix (Fin m) (Fin n_ξ) ℤ) (hm : 1 ≤ m) {Xfin : Finset (Fin n_x → ℤ)}
    (hX : Xfin.Nonempty) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) :
    Fin (n_ξ + 1) → ℤ :=
  let hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  Fin.cons (Finset.univ.sup' hm_ne fun l ↦ h0z l + Xfin.sup' hX (fun x ↦ -∑ j, A0z l j * x j) +
      Yfin.sup' hY (fun y ↦ -∑ j, B0z l j * y j))
    fun i ↦ Finset.univ.sup' hm_ne fun l ↦ Xfin.sup' hX (fun x ↦ ∑ j, Aiz i l j * x j) +
      Yfin.sup' hY (fun y ↦ ∑ j, Biz i l j * y j) - Hiz l i

/-- Lower endpoints `\underline v_0, \underline v_i` (`main.tex:642-654`). -/
def fourStepVUnder {n_x n_y n_ξ m : ℕ} (A0z : Matrix (Fin m) (Fin n_x) ℤ)
    (Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ) (B0z : Matrix (Fin m) (Fin n_y) ℤ)
    (Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ) (h0z : Fin m → ℤ)
    (Hiz : Matrix (Fin m) (Fin n_ξ) ℤ) (hm : 1 ≤ m) {Xfin : Finset (Fin n_x → ℤ)}
    (hX : Xfin.Nonempty) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) :
    Fin (n_ξ + 1) → ℤ :=
  let hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  Fin.cons (Finset.univ.inf' hm_ne fun l ↦ h0z l + Xfin.inf' hX (fun x ↦ -∑ j, A0z l j * x j) +
      Yfin.inf' hY (fun y ↦ -∑ j, B0z l j * y j))
    fun i ↦ Finset.univ.inf' hm_ne fun l ↦ Xfin.inf' hX (fun x ↦ ∑ j, Aiz i l j * x j) +
      Yfin.inf' hY (fun y ↦ ∑ j, Biz i l j * y j) - Hiz l i

private lemma fourStepVUnder_le_coeff {n_x n_y n_ξ m : ℕ} (A0z : Matrix (Fin m) (Fin n_x) ℤ)
    (Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ) (B0z : Matrix (Fin m) (Fin n_y) ℤ)
    (Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ) (h0z : Fin m → ℤ)
    (Hiz : Matrix (Fin m) (Fin n_ξ) ℤ) (hm : 1 ≤ m) {Xfin : Finset (Fin n_x → ℤ)}
    (hX : Xfin.Nonempty) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) {x : Fin n_x → ℤ}
    (hx : x ∈ Xfin) {y : Fin n_y → ℤ} (hy : y ∈ Yfin) (l : Fin m) :
    (h0z l - ∑ j : Fin n_x, A0z l j * x j - ∑ j : Fin n_y, B0z l j * y j ∈
      Set.Icc (fourStepVUnder A0z Aiz B0z Biz h0z Hiz hm hX hY 0)
        (fourStepVBar A0z Aiz B0z Biz h0z Hiz hm hX hY 0)) ∧
    (∀ i : Fin n_ξ, ∑ j : Fin n_x, Aiz i l j * x j + ∑ j : Fin n_y, Biz i l j * y j - Hiz l i ∈
      Set.Icc (fourStepVUnder A0z Aiz B0z Biz h0z Hiz hm hX hY i.succ)
        (fourStepVBar A0z Aiz B0z Biz h0z Hiz hm hX hY i.succ)) :=
  ⟨⟨(Finset.inf'_le _ (Finset.mem_univ l)).trans (by
      have := Finset.inf'_le (fun x' ↦ -∑ j, A0z l j * x' j) hx
      have := Finset.inf'_le (fun y' ↦ -∑ j, B0z l j * y' j) hy; linarith),
    le_trans (by
      have := Finset.le_sup' (fun x' ↦ -∑ j, A0z l j * x' j) hx
      have := Finset.le_sup' (fun y' ↦ -∑ j, B0z l j * y' j) hy; linarith)
      (Finset.le_sup' _ (Finset.mem_univ l))⟩,
   fun i ↦ ⟨(Finset.inf'_le _ (Finset.mem_univ l)).trans (by
      have := Finset.inf'_le (fun x' ↦ ∑ j, Aiz i l j * x' j) hx
      have := Finset.inf'_le (fun y' ↦ ∑ j, Biz i l j * y' j) hy; linarith),
    le_trans (by
      have := Finset.le_sup' (fun x' ↦ ∑ j, Aiz i l j * x' j) hx
      have := Finset.le_sup' (fun y' ↦ ∑ j, Biz i l j * y' j) hy; linarith)
      (Finset.le_sup' _ (Finset.mem_univ l))⟩⟩

/-- **4-Step Integer-Coefficient Procedure (`main.tex:634-656`)**: per-`x` bound. -/
theorem fourStep_hyperplaneSet_ncard_le {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {A0z : Matrix (Fin m) (Fin n_x) ℤ}
    {Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ} {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} {h0z : Fin m → ℤ}
    {Hiz : Matrix (Fin m) (Fin n_ξ) ℤ} (hA0 : ∀ l j, sys.A0 l j = (A0z l j : ℝ))
    (hAi : ∀ i l j, sys.Ai i l j = (Aiz i l j : ℝ)) (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hh0 : ∀ l, sys.h0 l = (h0z l : ℝ))
    (hHi : ∀ l i, sys.Hi l i = (Hiz l i : ℝ)) (hm : 1 ≤ m) {Xfin : Finset (Fin n_x → ℤ)}
    (hX : Xfin.Nonempty) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) {x : Fin n_x → ℤ}
    (hx : x ∈ Xfin) (hYx : Yset (intToEuclid x) ⊆ Yfin) :
    (hyperplaneSet sys U Yset (intToEuclid x)).ncard ≤ ∏ i : Fin (n_ξ + 1),
      (fourStepVBar A0z Aiz B0z Biz h0z Hiz hm hX hY i -
        fourStepVUnder A0z Aiz B0z Biz h0z Hiz hm hX hY i + 1).toNat :=
  hyperplaneSet_ncard_le_prod_Icc sys U Yset hA0 hAi hB0 hBi hh0 hHi _ _
    (fun _ hy l _ ↦ (fourStepVUnder_le_coeff A0z Aiz B0z Biz h0z Hiz hm hX hY hx (hYx hy) l).1)
    (fun _ hy l _ i ↦ (fourStepVUnder_le_coeff A0z Aiz B0z Biz h0z Hiz hm hX hY hx (hYx hy) l).2 i)

/-- **4-Step Procedure Bound on `\eta` (`main.tex:654`)**. -/
theorem fourStep_maxHyperplaneCount_le {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {A0z : Matrix (Fin m) (Fin n_x) ℤ}
    {Aiz : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℤ} {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} {h0z : Fin m → ℤ}
    {Hiz : Matrix (Fin m) (Fin n_ξ) ℤ} (hA0 : ∀ l j, sys.A0 l j = (A0z l j : ℝ))
    (hAi : ∀ i l j, sys.Ai i l j = (Aiz i l j : ℝ)) (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hh0 : ∀ l, sys.h0 l = (h0z l : ℝ))
    (hHi : ∀ l i, sys.Hi l i = (Hiz l i : ℝ)) (hm : 1 ≤ m) {Xfin : Finset (Fin n_x → ℤ)}
    (hX : Xfin.Nonempty) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty)
    (hXsub : X ⊆ intToEuclid '' (Xfin : Set (Fin n_x → ℤ))) (hYsub : ∀ x ∈ X, Yset x ⊆ Yfin) :
    maxHyperplaneCount sys X U Yset ≤ ∏ i : Fin (n_ξ + 1),
      (fourStepVBar A0z Aiz B0z Biz h0z Hiz hm hX hY i -
        fourStepVUnder A0z Aiz B0z Biz h0z Hiz hm hX hY i + 1).toNat := by
  have ⟨x₀, hx₀⟩ := hX; have ⟨y₀, hy₀⟩ := hY
  have hpos : 1 ≤ ∏ i : Fin (n_ξ + 1), (fourStepVBar A0z Aiz B0z Biz h0z Hiz hm hX hY i -
      fourStepVUnder A0z Aiz B0z Biz h0z Hiz hm hX hY i + 1).toNat := by
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    have hm0 := fourStepVUnder_le_coeff A0z Aiz B0z Biz h0z Hiz hm hX hY hx₀ hy₀ ⟨0, hm⟩
    refine Fin.cases ?_ ?_ i
    · have := hm0.1.1.trans hm0.1.2; omega
    · intro r; have := (hm0.2 r).1.trans (hm0.2 r).2; omega
  refine maxHyperplaneCount_le_of_forall sys X U Yset hpos fun x hx _ ↦ ?_
  obtain ⟨xz, hxz, rfl⟩ := hXsub hx
  exact fourStep_hyperplaneSet_ncard_le sys U Yset hA0 hAi hB0 hBi hh0 hHi hm hX hY hxz (hYsub _ hx)

/-- Mixed-integer row-wise interval bound (`main.tex:658-662`). -/
theorem hyperplaneSet_ncard_le_sum_prod_Icc_of_mixed {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ}
    (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ)) (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ))
    (wUnder wBar : Fin m → Fin (n_ξ + 1) → ℤ)
    (hbound0 : ∀ y ∈ Yset x, ∀ l : Fin m,
      ({ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∩ U).Nonempty →
      ∑ j : Fin n_y, B0z l j * y j ∈ Set.Icc (wUnder l 0) (wBar l 0))
    (hboundi : ∀ y ∈ Yset x, ∀ l : Fin m,
      ({ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∩ U).Nonempty →
      ∀ i : Fin n_ξ, ∑ j : Fin n_y, Biz i l j * y j ∈ Set.Icc (wUnder l i.succ) (wBar l i.succ)) :
    (hyperplaneSet sys U Yset x).ncard ≤
      ∑ l : Fin m, ∏ i : Fin (n_ξ + 1), (wBar l i - wUnder l i + 1).toNat := by
  classical
  let box : Fin m → Finset (Fin (n_ξ + 1) → ℤ) := fun l ↦
    Fintype.piFinset fun i : Fin (n_ξ + 1) ↦ Finset.Icc (wUnder l i) (wBar l i)
  let toPair : Fin m → (Fin (n_ξ + 1) → ℤ) → EuclidVec n_ξ × ℝ := fun l t ↦
    (WithLp.toLp 2 (fun i : Fin n_ξ ↦ (sys.Ai i *ᵥ x.ofLp) l + (t i.succ : ℝ) - sys.Hi l i),
     sys.h0 l - (sys.A0 *ᵥ x.ofLp) l - (t 0 : ℝ))
  let S := Finset.univ.biUnion fun l ↦ (box l).image (toPair l)
  refine (hyperplaneSet_ncard_le_of_pairs sys U Yset x S fun y hy l hne ↦ ?_).trans <|
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq <|
      Finset.sum_congr rfl fun l _ ↦ (Fintype.card_piFinset _).trans
        (Finset.prod_congr rfl fun i _ ↦ by rw [Int.card_Icc]; congr 1; ring)
  let t : Fin (n_ξ + 1) → ℤ := Fin.cons (∑ j, B0z l j * y j) (fun i ↦ ∑ j, Biz i l j * y j)
  refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Finset.mem_image.mpr ⟨t,
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| Fin.cases
      (by simpa [t] using hbound0 y hy l hne) (fun r ↦ by simpa [t] using hboundi y hy l hne r) i,
    ?_⟩⟩
  ext1
  · ext i; rw [AffineConstrSystem.normalVec_apply]
    simp only [toPair, t, Fin.cons_succ, Matrix.mulVec, dotProduct, intToEuclid_apply, hBi]
    push_cast; rfl
  · rw [AffineConstrSystem.rhsScalar_def]
    simp only [toPair, t, Fin.cons_zero, Matrix.mulVec, dotProduct, intToEuclid_apply, hB0]
    push_cast; rfl

/-- Row-wise range sizes `\beta^i_l` from `\eqref{eq:eta_procedure_betai_definition}`
(`main.tex:660`). -/
def rowWiseBeta {n_y n_ξ m : ℕ} (B0z : Matrix (Fin m) (Fin n_y) ℤ)
    (Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ) {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty)
    (l : Fin m) : Fin (n_ξ + 1) → ℕ :=
  Fin.cons (Yfin.sup' hY (fun y ↦ ∑ j : Fin n_y, B0z l j * y j) -
      Yfin.inf' hY (fun y ↦ ∑ j : Fin n_y, B0z l j * y j) + 1).toNat
    fun i ↦ (Yfin.sup' hY (fun y ↦ ∑ j : Fin n_y, Biz i l j * y j) -
      Yfin.inf' hY (fun y ↦ ∑ j : Fin n_y, Biz i l j * y j) + 1).toNat

private lemma mem_Icc_inf'_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ)
    {a : α} (ha : a ∈ s) : f a ∈ Set.Icc (s.inf' hs f) (s.sup' hs f) :=
  ⟨Finset.inf'_le f ha, Finset.le_sup' f ha⟩

/-- **Mixed-Integer Row-Wise Bound (`main.tex:658-662`)**. -/
theorem rowWise_hyperplaneSet_ncard_le {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ}
    (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ)) (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ))
    {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) (hYx : Yset x ⊆ Yfin) :
    (hyperplaneSet sys U Yset x).ncard ≤
      ∑ l : Fin m, ∏ i : Fin (n_ξ + 1), rowWiseBeta B0z Biz hY l i := by
  have hle := hyperplaneSet_ncard_le_sum_prod_Icc_of_mixed sys U Yset x hB0 hBi
    (fun l ↦ Fin.cons (Yfin.inf' hY fun y ↦ ∑ j, B0z l j * y j)
      fun i ↦ Yfin.inf' hY fun y ↦ ∑ j, Biz i l j * y j)
    (fun l ↦ Fin.cons (Yfin.sup' hY fun y ↦ ∑ j, B0z l j * y j)
      fun i ↦ Yfin.sup' hY fun y ↦ ∑ j, Biz i l j * y j)
    (fun _ hy l _ ↦ by
      rw [Fin.cons_zero, Fin.cons_zero]
      exact mem_Icc_inf'_sup' Yfin hY (fun y ↦ ∑ j, B0z l j * y j) (hYx hy))
    (fun _ hy l _ i ↦ by
      rw [Fin.cons_succ, Fin.cons_succ]
      exact mem_Icc_inf'_sup' Yfin hY (fun y ↦ ∑ j, Biz i l j * y j) (hYx hy))
  refine hle.trans_eq (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp only [rowWiseBeta, Fin.cons_zero, Fin.cons_succ]

/-- Uniform mixed-integer row-wise bound `\eta \le \sum_l \prod_i \beta^i_l` (`1 ≤ m`). -/
theorem rowWise_maxHyperplaneCount_le {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hm : 1 ≤ m) {Yfin : Finset (Fin n_y → ℤ)}
    (hY : Yfin.Nonempty) (hYsub : ∀ x ∈ X, Yset x ⊆ Yfin) :
    maxHyperplaneCount sys X U Yset ≤
      ∑ l : Fin m, ∏ i : Fin (n_ξ + 1), rowWiseBeta B0z Biz hY l i := by
  have ⟨y₀, hy₀⟩ := hY
  have hpos : 1 ≤ ∑ l : Fin m, ∏ i : Fin (n_ξ + 1), rowWiseBeta B0z Biz hY l i := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Fin.cases ?_ ?_ i)
    · have := (Finset.inf'_le (f := fun y ↦ ∑ j : Fin n_y, B0z ⟨0, hm⟩ j * y j) hy₀).trans
        (Finset.le_sup' (f := fun y ↦ ∑ j : Fin n_y, B0z ⟨0, hm⟩ j * y j) hy₀)
      dsimp only [rowWiseBeta]; rw [Fin.cons_zero]; omega
    · intro r
      have := (Finset.inf'_le (f := fun y ↦ ∑ j : Fin n_y, Biz r ⟨0, hm⟩ j * y j) hy₀).trans
        (Finset.le_sup' (f := fun y ↦ ∑ j : Fin n_y, Biz r ⟨0, hm⟩ j * y j) hy₀)
      dsimp only [rowWiseBeta]; rw [Fin.cons_succ]; omega
  exact maxHyperplaneCount_le_of_forall sys X U Yset hpos fun x hx _ ↦
    rowWise_hyperplaneSet_ncard_le sys U Yset x hB0 hBi hY (hYsub x hx)

end HyperplaneProcedures

/-! ### 2. Bounded Integer Second-Stage Example -/

section RhsNumberOfValues

/-- Integer box `{y : Fin n_y → ℤ | ∀ j, 0 ≤ y j ∧ y j ≤ u j}`. -/
def intBoxY {n_y : ℕ} (u : Fin n_y → ℤ) : Set (Fin n_y → ℤ) :=
  {y : Fin n_y → ℤ | ∀ j : Fin n_y, 0 ≤ y j ∧ y j ≤ u j}

lemma intBoxY_def {n_y : ℕ} (u : Fin n_y → ℤ) :
    intBoxY u = {y : Fin n_y → ℤ | ∀ j : Fin n_y, 0 ≤ y j ∧ y j ≤ u j} := by simp only [intBoxY]

@[simp] lemma mem_intBoxY_iff {n_y : ℕ} {u y : Fin n_y → ℤ} :
    y ∈ intBoxY u ↔ ∀ j : Fin n_y, 0 ≤ y j ∧ y j ≤ u j := intBoxY_def u ▸ Iff.rfl

private lemma finite_intBoxY {n_y : ℕ} (u : Fin n_y → ℤ) : (intBoxY u).Finite :=
  (Set.Finite.pi' fun j ↦ Set.finite_Icc 0 (u j)).subset fun _ hy j ↦ mem_intBoxY_iff.mp hy j

/-- Sharp difference bound on `[0, u]`:
`y₁ᵀ b - y₂ᵀ b ≤ ∑ j, u j * |b j|`. -/
theorem y_dot_sub_y_dot_le_abs {n_y : ℕ} {u b y₁ y₂ : Fin n_y → ℤ}
    (hy₁ : ∀ j : Fin n_y, 0 ≤ y₁ j ∧ y₁ j ≤ u j) (hy₂ : ∀ j : Fin n_y, 0 ≤ y₂ j ∧ y₂ j ≤ u j) :
    (∑ j : Fin n_y, y₁ j * b j) - (∑ j : Fin n_y, y₂ j * b j) ≤ ∑ j : Fin n_y, u j * |b j| := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← sub_mul]; have h1 := hy₁ j; have h2 := hy₂ j
  exact (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
    mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega, by omega⟩) (abs_nonneg _)

private lemma beta_sup_sub_inf_add_one_le {n_y : ℕ} {u b : Fin n_y → ℤ} (hu : ∀ j, 0 ≤ u j)
    {Yfin : Finset (Fin n_y → ℤ)} (hY : Yfin.Nonempty) (hYu : ∀ y ∈ Yfin, y ∈ intBoxY u) :
    (Yfin.sup' hY (fun y ↦ ∑ j : Fin n_y, b j * y j) -
      Yfin.inf' hY (fun y ↦ ∑ j : Fin n_y, b j * y j) + 1).toNat ≤
      (∑ j : Fin n_y, u j * |b j|).toNat + 1 := by
  obtain ⟨y₁, hy₁, hsup⟩ := Finset.exists_mem_eq_sup' hY (fun y ↦ ∑ j : Fin n_y, b j * y j)
  obtain ⟨y₂, hy₂, hinf⟩ := Finset.exists_mem_eq_inf' hY (fun y ↦ ∑ j : Fin n_y, b j * y j)
  have hle := y_dot_sub_y_dot_le_abs (b := b) (mem_intBoxY_iff.mp (hYu y₁ hy₁))
    (mem_intBoxY_iff.mp (hYu y₂ hy₂))
  have hc₁ : (∑ j, b j * y₁ j) = ∑ j, y₁ j * b j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc₂ : (∑ j, b j * y₂ j) = ∑ j, y₂ j * b j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hnn : 0 ≤ ∑ j, u j * |b j| := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu j) (abs_nonneg _)
  rw [hsup, hinf, hc₁, hc₂]; omega

/-- Sharp mixed-integer bound in `\label{ex:rhs-number-of-values}` (`main.tex:665-673`). -/
theorem rhsBox_hyperplaneSet_ncard_le_sharp {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ}
    (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ)) (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ))
    {u : Fin n_y → ℤ} (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYx : Yset x ⊆ intBoxY u) :
    (hyperplaneSet sys U Yset x).ncard ≤ ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) *
      ∏ i : Fin n_ξ, ((∑ j : Fin n_y, u j * |Biz i l j|).toNat + 1) := by
  classical
  have hfin := finite_intBoxY u
  have hY_ne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr fun j ↦ ⟨le_rfl, hu j⟩⟩
  refine (rowWise_hyperplaneSet_ncard_le sys U Yset x hB0 hBi hY_ne
    (fun y hy ↦ hfin.mem_toFinset.mpr (hYx hy))).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [Fin.prod_univ_succ]
  have hYu : ∀ y ∈ hfin.toFinset, y ∈ intBoxY u := fun _ hy ↦ hfin.mem_toFinset.mp hy
  exact Nat.mul_le_mul (by simpa [rowWiseBeta] using beta_sup_sub_inf_add_one_le hu hY_ne hYu)
    (Finset.prod_le_prod fun i _ ↦ by
      simpa [rowWiseBeta] using beta_sup_sub_inf_add_one_le hu hY_ne hYu)

/-- Sharp random-recourse `\eta^{rr}` bound in `\label{ex:rhs-number-of-values}` (`1 ≤ m`). -/
theorem rhsBox_maxHyperplaneCount_le_sharp {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hm : 1 ≤ m) {u : Fin n_y → ℤ}
    (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYsub : ∀ x ∈ X, Yset x ⊆ intBoxY u) :
    maxHyperplaneCount sys X U Yset ≤ ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) *
      ∏ i : Fin n_ξ, ((∑ j : Fin n_y, u j * |Biz i l j|).toNat + 1) := by
  have hpos : 1 ≤ ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) *
      ∏ i : Fin n_ξ, ((∑ j : Fin n_y, u j * |Biz i l j|).toNat + 1) := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    exact Nat.mul_pos (Nat.succ_pos _)
      (Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.succ_ne_zero _))
  exact maxHyperplaneCount_le_of_forall sys X U Yset hpos fun x hx _ ↦
    rhsBox_hyperplaneSet_ncard_le_sharp sys U Yset x hB0 hBi hu (hYsub x hx)

/-- Paper's looser `\eta^{rr}` bound from `\label{ex:rhs-number-of-values}` (`main.tex:668-673`).
-/
theorem rhsBox_maxHyperplaneCount_le_paper {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) {B0z : Matrix (Fin m) (Fin n_y) ℤ}
    {Biz : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    (hBi : ∀ i l j, sys.Bi i l j = (Biz i l j : ℝ)) (hm : 1 ≤ m) {u : Fin n_y → ℤ}
    (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYsub : ∀ x ∈ X, Yset x ⊆ intBoxY u) :
    maxHyperplaneCount sys X U Yset ≤
      ∑ l : Fin m, (2 * ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1)) *
        ∏ i : Fin n_ξ, (2 * (∑ j : Fin n_y, u j * |Biz i l j|).toNat + 1) :=
  (rhsBox_maxHyperplaneCount_le_sharp sys X U Yset hB0 hBi hm hu hYsub).trans
    (Finset.sum_le_sum fun _ _ ↦ Nat.mul_le_mul (by omega) (Finset.prod_le_prod fun _ _ ↦ by omega))

/-- Sharp fixed-recourse hyperplane bound in `\label{ex:rhs-number-of-values}`. -/
theorem rhsBox_fixedRecourse_hyperplaneSet_ncard_le_sharp {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (hfr : sys.IsFixedRecourse)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ))
    {u : Fin n_y → ℤ} (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYx : Yset x ⊆ intBoxY u) :
    (hyperplaneSet sys U Yset x).ncard ≤
      ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) := by
  simpa using rhsBox_hyperplaneSet_ncard_le_sharp sys U Yset x hB0 (B0z := B0z) (Biz := fun _ ↦ 0)
    (fun i l j ↦ by simp [AffineConstrSystem.isFixedRecourse_iff.mp hfr i]) hu hYx

/-- Sharp fixed-recourse `\eta^{fr}` bound in `\label{ex:rhs-number-of-values}` (`1 ≤ m`). -/
theorem rhsBox_fixedRecourse_maxHyperplaneCount_le_sharp {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (hfr : sys.IsFixedRecourse)
    (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ)) (hm : 1 ≤ m)
    {u : Fin n_y → ℤ} (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYsub : ∀ x ∈ X, Yset x ⊆ intBoxY u) :
    maxHyperplaneCount sys X U Yset ≤
      ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) := by
  have hpos : 1 ≤ ∑ l : Fin m, ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) := by
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    exact Nat.succ_pos _
  exact maxHyperplaneCount_le_of_forall sys X U Yset hpos fun x hx _ ↦
    rhsBox_fixedRecourse_hyperplaneSet_ncard_le_sharp sys hfr U Yset x hB0 hu (hYsub x hx)

/-- Paper's looser fixed-recourse `\eta^{fr}` bound. -/
theorem rhsBox_fixedRecourse_maxHyperplaneCount_le_paper {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (hfr : sys.IsFixedRecourse)
    (X : Set (EuclidVec n_x)) (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ))
    {B0z : Matrix (Fin m) (Fin n_y) ℤ} (hB0 : ∀ l j, sys.B0 l j = (B0z l j : ℝ)) (hm : 1 ≤ m)
    {u : Fin n_y → ℤ} (hu : ∀ j : Fin n_y, 0 ≤ u j) (hYsub : ∀ x ∈ X, Yset x ⊆ intBoxY u) :
    maxHyperplaneCount sys X U Yset ≤
      ∑ l : Fin m, 2 * ((∑ j : Fin n_y, u j * |B0z l j|).toNat + 1) :=
  (rhsBox_fixedRecourse_maxHyperplaneCount_le_sharp sys hfr X U Yset hB0 hm hu hYsub).trans
    (Finset.sum_le_sum fun _ _ ↦ by omega)

private lemma exRhs_sup_inf_eq_one_zero (B : Matrix (Fin 1) (Fin 1) ℤ) (hB : B 0 0 = 1)
    {u : Fin 1 → ℤ} (hu : u = fun _ ↦ 1) (hfin : (intBoxY u).Finite) (hY : hfin.toFinset.Nonempty)
    (hy0 : (fun _ : Fin 1 ↦ (0 : ℤ)) ∈ hfin.toFinset)
    (hy1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ hfin.toFinset) :
    hfin.toFinset.sup' hY (fun y ↦ ∑ j : Fin 1, B 0 j * y j) = 1 ∧
    hfin.toFinset.inf' hY (fun y ↦ ∑ j : Fin 1, B 0 j * y j) = 0 := by
  let f : (Fin 1 → ℤ) → ℤ := fun y ↦ ∑ j : Fin 1, B 0 j * y j
  refine ⟨le_antisymm (Finset.sup'_le _ _ fun y hy ↦ by
      simpa [f, Fin.sum_univ_one, hB, hu] using (mem_intBoxY_iff.mp (hfin.mem_toFinset.mp hy) 0).2)
      (le_trans (by simp [f, hB]) (Finset.le_sup' f hy1)),
    le_antisymm ((Finset.inf'_le f hy0).trans (by simp [f, hB])) (Finset.le_inf' _ _ fun y hy ↦ by
      simpa [f, Fin.sum_univ_one, hB] using (mem_intBoxY_iff.mp (hfin.mem_toFinset.mp hy) 0).1)⟩

/-- **Case 1 Erratum Disproof (`\label{ex:rhs-number-of-values}`, `main.tex:668`)**:
`\beta^0_0 = \beta^1_0 = 2 < 2(u^\top |b_l| + 1)` and `< 2 u^\top |b_l^i| + 1`. -/
theorem exRhs_literal_equality_disproof :
    let B0 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun _ _ ↦ 1
    let Bi : Fin 1 → Matrix (Fin 1) (Fin 1) ℤ := fun _ ↦ Matrix.of fun _ _ ↦ 1
    let u : Fin 1 → ℤ := fun _ ↦ 1
    ∃ (Yfin : Finset (Fin 1 → ℤ)) (hY : Yfin.Nonempty),
      (∀ y : Fin 1 → ℤ, y ∈ intBoxY u ↔ y ∈ Yfin) ∧ (∀ j : Fin 1, 0 ≤ u j) ∧
      rowWiseBeta B0 Bi hY 0 0 < 2 * ((∑ j : Fin 1, u j * |B0 0 j|).toNat + 1) ∧
      rowWiseBeta B0 Bi hY 0 1 < 2 * (∑ j : Fin 1, u j * |Bi 0 0 j|).toNat + 1 := by
  intro B0 Bi u; have hfin := finite_intBoxY u; let Yfin := hfin.toFinset
  have hy0 : (fun _ : Fin 1 ↦ (0 : ℤ)) ∈ Yfin := hfin.mem_toFinset.mpr fun _ ↦ ⟨le_rfl, by simp [u]⟩
  have hy1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ∈ Yfin :=
    hfin.mem_toFinset.mpr fun _ ↦ ⟨by norm_num, by simp [u]⟩
  have hY : Yfin.Nonempty := ⟨_, hy0⟩
  obtain ⟨hs0, hi0⟩ := exRhs_sup_inf_eq_one_zero B0 rfl rfl hfin hY hy0 hy1
  obtain ⟨hs1, hi1⟩ := exRhs_sup_inf_eq_one_zero (Bi 0) rfl rfl hfin hY hy0 hy1
  refine ⟨Yfin, hY, fun _ ↦ hfin.mem_toFinset.symm, fun _ ↦ by norm_num, ?_, ?_⟩
  · dsimp only [rowWiseBeta]; rw [Fin.cons_zero, hs0, hi0]; simp [u, B0]
  · dsimp only [rowWiseBeta]; rw [show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ, hs1, hi1]
    simp [u, Bi]

end RhsNumberOfValues

/-! ### 3. Hyperplane Exclusion Remark (`main.tex:741-748`) -/

section HyperplaneExclusion

/-- **Hyperplane Exclusion Remark (`main.tex:741-748`, upper exclusion)**. -/
theorem hyperplane_disjoint_of_sSup_lt {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m)
    (hbdd : BddAbove ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U))
    (hlt : sSup ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U) < sys.rhsScalar x y l) :
    {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∩ U = ∅ ∧
    {ξ : EuclidVec n_ξ | sys.rhsScalar x y l ≤ ⟪sys.normalVec x y l, ξ⟫} ∩ U = ∅ :=
  ⟨Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hP, hU⟩ ↦
      (le_csSup hbdd ⟨ξ, hU, rfl⟩).not_gt (by simpa [Set.mem_ofPred_eq] using hP ▸ hlt),
   Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hP, hU⟩ ↦
      (le_csSup hbdd ⟨ξ, hU, rfl⟩).not_gt (lt_of_lt_of_le hlt hP)⟩

/-- Upper exclusion from `hyperplaneSet sys U Yset x` (`main.tex:741-748`). -/
theorem hyperplane_notMem_of_sSup_lt {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (y : Fin n_y → ℤ) (l : Fin m)
    (hbdd : BddAbove ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U))
    (hlt : sSup ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U) < sys.rhsScalar x y l) :
    {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∉
      hyperplaneSet sys U Yset x := fun hmem ↦ by
  obtain ⟨_, _, _, _, hne⟩ := mem_hyperplaneSet_iff.mp hmem
  exact Set.not_nonempty_empty <| (hyperplane_disjoint_of_sSup_lt sys U x y l hbdd hlt).1 ▸ hne

/-- **Hyperplane Exclusion Remark (`main.tex:741-748`, lower exclusion)**. -/
theorem hyperplane_disjoint_of_lt_sInf {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m)
    (hbdd : BddBelow ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U))
    (hlt : sys.rhsScalar x y l < sInf ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U)) :
    {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∩ U = ∅ ∧
    U ⊆ {ξ : EuclidVec n_ξ | sys.rhsScalar x y l ≤ ⟪sys.normalVec x y l, ξ⟫} :=
  ⟨Set.eq_empty_iff_forall_notMem.mpr fun ξ ⟨hP, hU⟩ ↦
      (csInf_le hbdd ⟨ξ, hU, rfl⟩).not_gt (by simpa [Set.mem_ofPred_eq] using hP ▸ hlt),
   fun ξ hU ↦ hlt.le.trans (csInf_le hbdd ⟨ξ, hU, rfl⟩)⟩

/-- Lower exclusion from `hyperplaneSet sys U Yset x` (`main.tex:741-748`). -/
theorem hyperplane_notMem_of_lt_sInf {n_x n_y n_ξ m : ℕ} (sys : AffineConstrSystem n_x n_y n_ξ m)
    (U : Set (EuclidVec n_ξ)) (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (y : Fin n_y → ℤ) (l : Fin m)
    (hbdd : BddBelow ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U))
    (hlt : sys.rhsScalar x y l < sInf ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U)) :
    {ξ : EuclidVec n_ξ | ⟪sys.normalVec x y l, ξ⟫ = sys.rhsScalar x y l} ∉
      hyperplaneSet sys U Yset x := fun hmem ↦ by
  obtain ⟨_, _, _, _, hne⟩ := mem_hyperplaneSet_iff.mp hmem
  exact Set.not_nonempty_empty <| (hyperplane_disjoint_of_lt_sInf sys U x y l hbdd hlt).1 ▸ hne

/-- Over compact `U`, `hyperplaneSet` counts only pairs with `rhsScalar ∈ [sInf, sSup]`. -/
theorem hyperplaneSet_ncard_le_of_compact_interval {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) {U : Set (EuclidVec n_ξ)} (hU_comp : IsCompact U)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x) (S : Finset (EuclidVec n_ξ × ℝ))
    (hS : ∀ y ∈ Yset x, ∀ l : Fin m,
      sInf ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U) ≤ sys.rhsScalar x y l →
      sys.rhsScalar x y l ≤ sSup ((fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) '' U) →
      (sys.normalVec x y l, sys.rhsScalar x y l) ∈ S) :
    (hyperplaneSet sys U Yset x).ncard ≤ S.card := by
  refine hyperplaneSet_ncard_le_of_pairs sys U Yset x S fun y hy l hne ↦ ?_
  have hcont : Continuous (fun ξ : EuclidVec n_ξ ↦ ⟪sys.normalVec x y l, ξ⟫) :=
    continuous_const.inner continuous_id
  refine hS y hy l ?_ ?_ <;> by_contra hlt <;> rw [not_le] at hlt
  · rw [(hyperplane_disjoint_of_lt_sInf sys U x y l (hU_comp.image hcont).bddBelow hlt).1] at hne
    exact Set.not_nonempty_empty hne
  · rw [(hyperplane_disjoint_of_sSup_lt sys U x y l (hU_comp.image hcont).bddAbove hlt).1] at hne
    exact Set.not_nonempty_empty hne

end HyperplaneExclusion

/-! ### 4. Capital Budgeting with Constraint Uncertainty (`main.tex:683-706`, Case 1 Erratum) -/

private lemma continuousOn_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {U : Set X} {f : ι → X → ℝ} (hf : ∀ i, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) U := by
  classical
  suffices h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) U from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma concaveOn_sum_univ {E ι : Type*} [AddCommMonoid E] [Module ℝ E] [Fintype ι]
    {U : Set E} (hU : Convex ℝ U) {f : ι → E → ℝ} (hf : ∀ i, ConcaveOn ℝ U (f i)) :
    ConcaveOn ℝ U (fun x ↦ ∑ i : ι, f i x) := by
  classical
  suffices h : ∀ s : Finset ι, ConcaveOn ℝ U (fun x ↦ ∑ i ∈ s, f i x) from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const 0 hU
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

section CapitalBudgetingConstr

private lemma cbBox_nonempty (ρ : ℕ) : (cbBoxUncertainty ρ).Nonempty :=
  ⟨0, mem_cbBoxUncertainty_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

private lemma cbBox_convex (ρ : ℕ) : Convex ℝ (cbBoxUncertainty ρ) := by
  rw [cbBoxUncertainty_def]
  exact (Optimization.convex_boxUncertaintySet _ _).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin ρ → ℝ)).toLinearMap

private lemma cbBox_isCompact (ρ : ℕ) : IsCompact (cbBoxUncertainty ρ) := by
  have hclosed : IsClosed (cbBoxUncertainty ρ) := by
    rw [show cbBoxUncertainty ρ = ⋂ j : Fin ρ, {ξ : EuclidVec ρ | (-1 : ℝ) ≤ ξ j ∧ ξ j ≤ 1}
      by ext ξ; simp]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclidVec ρ)]
  refine ⟨Real.sqrt ρ, fun ξ hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  exact Real.sqrt_le_sqrt <| (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ by
    have habs : |ξ j| ≤ 1 := abs_le.mpr ((mem_cbBoxUncertainty_iff.mp hξ) j)
    rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|ξ j| - 1), abs_nonneg (ξ j)]).trans_eq (by simp)

/-- **Case 1 Erratum Disproof (`main.tex:688`)**: `\eqref{eq:constraint_capital_budgeting}` omits
`1 / 2` on `\Phi` from `CapBudgetInstance.cost`, yielding a non-equivalent budget inequality. -/
theorem cbConstrLiteralWrong_disproof :
    let cb : CapBudgetInstance 1 1 :=
      { c0 := fun _ ↦ 1, Phi := Matrix.of fun _ _ ↦ 2, r0 := 0, Psi := 0, kappa := 1, budget := 2 }
    let x : Fin 1 → ℤ := fun _ ↦ 1; let y : Fin 1 → ℤ := fun _ ↦ 0
    let ξ : EuclidVec 1 := WithLp.toLp 2 fun _ ↦ 1
    ξ ∈ cbBoxUncertainty 1 ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ (∀ i, y i = 0 ∨ y i = 1) ∧
    (∀ i, x i + y i ≤ 1) ∧ (∑ i : Fin 1, cb.cost ξ i * ((x i : ℝ) + (y i : ℝ)) ≤ cb.budget) ∧
    ¬ (∑ j : Fin 1, (∑ i : Fin 1, cb.c0 i * ((x i : ℝ) + (y i : ℝ)) * cb.Phi i j) * ξ j ≤
      cb.budget - ∑ i : Fin 1, cb.c0 i * ((x i : ℝ) + (y i : ℝ))) := by
  intro cb x y ξ
  refine ⟨mem_cbBoxUncertainty_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num [x, y], ?_, ?_⟩
  · simp [cb, CapBudgetInstance.cost_def, x, y, ξ]; norm_num
  · simp [cb, x, y, ξ]

/-- Scaled-by-2 integer affine constraint system for Capital Budgeting (`main.tex:688`),
restoring equivalence with `CapBudgetInstance.cost`. -/
def cbConstrSys {n ρ : ℕ} (c0z : Fin n → ℤ) (Phiz : Matrix (Fin n) (Fin ρ) ℤ)
    (twoBz : ℤ) : AffineConstrSystem n n ρ 1 where
  A0 := Matrix.of fun _ i ↦ -2 * (c0z i : ℝ)
  Ai := fun j ↦ Matrix.of fun _ i ↦ -((c0z i : ℝ) * (Phiz i j : ℝ))
  B0 := Matrix.of fun _ i ↦ -2 * (c0z i : ℝ)
  Bi := fun j ↦ Matrix.of fun _ i ↦ -((c0z i : ℝ) * (Phiz i j : ℝ))
  h0 := fun _ ↦ -(twoBz : ℝ)
  Hi := 0

/-- First-stage binary decision set `{0, 1}^n` embedded into `EuclidVec n`. -/
noncomputable def cbConstrX (n : ℕ) : Set (EuclidVec n) :=
  intToEuclid '' {x : Fin n → ℤ | ∀ i : Fin n, x i = 0 ∨ x i = 1}

/-- Second-stage Capital Budgeting set `{y ∈ {0, 1}^n | x + y ≤ e}` (`main.tex:156`). -/
def cbConstrY (n : ℕ) (x : EuclidVec n) : Set (Fin n → ℤ) :=
  {y : Fin n → ℤ | (∀ i, y i = 0 ∨ y i = 1) ∧ ∀ i, x i + (y i : ℝ) ≤ 1}

lemma cbConstrY_def (n : ℕ) (x : EuclidVec n) :
    cbConstrY n x = {y : Fin n → ℤ | (∀ i, y i = 0 ∨ y i = 1) ∧ ∀ i, x i + (y i : ℝ) ≤ 1} := by
  simp only [cbConstrY]

@[simp] lemma mem_cbConstrY_iff {n : ℕ} {x : EuclidVec n} {y : Fin n → ℤ} :
    y ∈ cbConstrY n x ↔ (∀ i, y i = 0 ∨ y i = 1) ∧ ∀ i, x i + (y i : ℝ) ≤ 1 :=
  cbConstrY_def n x ▸ Iff.rfl

/-- Negated Capital Budgeting reward objective `-r(ξ)ᵀ (x + κ y)` extended to `x : EuclidVec n`.
-/
noncomputable def cbConstrObjNeg {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x : EuclidVec n) (y : Fin n → ℤ) (ξ : EuclidVec ρ) : ℝ :=
  -∑ i : Fin n, cb.reward ξ i * (x i + cb.kappa * (y i : ℝ))

lemma cbConstrObjNeg_intToEuclid {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x y : Fin n → ℤ) (ξ : EuclidVec ρ) :
    cbConstrObjNeg cb (intToEuclid x) y ξ = -cb.obj x y ξ := by
  simp [cbConstrObjNeg, CapBudgetInstance.obj_def]

/-- Exact equivalence between `(cbConstrSys c0z Phiz twoBz).IsFeasible (intToEuclid x) y ξ`
and the Section 2.2 budget constraint `∑ i, cb.cost ξ i * (x_i + y_i) ≤ cb.budget`. -/
theorem cbConstr_isFeasible_iff {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    {c0z : Fin n → ℤ} {Phiz : Matrix (Fin n) (Fin ρ) ℤ} {twoBz : ℤ}
    (hc0 : ∀ i, cb.c0 i = (c0z i : ℝ)) (hPhi : ∀ i j, cb.Phi i j = (Phiz i j : ℝ))
    (hB : 2 * cb.budget = (twoBz : ℝ)) (x y : Fin n → ℤ) (ξ : EuclidVec ρ) :
    (cbConstrSys c0z Phiz twoBz).IsFeasible (intToEuclid x) y ξ ↔
      ∑ i : Fin n, cb.cost ξ i * ((x i : ℝ) + (y i : ℝ)) ≤ cb.budget := by
  rw [AffineConstrSystem.isFeasible_iff, Fin.forall_fin_one]
  simp only [cbConstrSys, AffineConstrSystem.evalH_def, AffineConstrSystem.evalA_def,
    AffineConstrSystem.evalB_def, Matrix.zero_mulVec, Pi.add_apply, Pi.zero_apply, add_zero,
    Matrix.mulVec, dotProduct, intToEuclid_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hsum : (∑ i : Fin n, (-2 * (c0z i : ℝ) +
        ∑ j : Fin ρ, ξ j * -((c0z i : ℝ) * (Phiz i j : ℝ))) * (x i : ℝ)) +
      ∑ i : Fin n, (-2 * (c0z i : ℝ) +
        ∑ j : Fin ρ, ξ j * -((c0z i : ℝ) * (Phiz i j : ℝ))) * (y i : ℝ) =
      -2 * ∑ i : Fin n, cb.cost ξ i * ((x i : ℝ) + (y i : ℝ)) := by
    simp_rw [CapBudgetInstance.cost_def, hc0, hPhi, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (∑ j : Fin ρ, ξ j * -((c0z i : ℝ) * (Phiz i j : ℝ))) =
        -(c0z i : ℝ) * ∑ j : Fin ρ, (Phiz i j : ℝ) * ξ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, ← mul_add]; ring
  rw [hsum, ← hB]; constructor <;> intro h <;> linarith

private lemma cbConstr_ncard_bound_aux {n ρ : ℕ} (c0z : Fin n → ℤ)
    (Phiz : Matrix (Fin n) (Fin ρ) ℤ) (twoBz : ℤ) (U : Set (EuclidVec ρ))
    (Yset : EuclidVec n → Set (Fin n → ℤ)) {x : Fin n → ℤ} {M : ℤ} (hM : 0 ≤ M)
    (hsum_xy : ∀ y ∈ Yset (intToEuclid x), ∀ i, |x i + y i| ≤ M) :
    (hyperplaneSet (cbConstrSys c0z Phiz twoBz) U Yset (intToEuclid x)).ncard ≤
      (4 * M.toNat * (∑ i : Fin n, |c0z i|).toNat + 1) *
        ∏ j : Fin ρ, (2 * M.toNat * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1) := by
  let A0z : Matrix (Fin 1) (Fin n) ℤ := Matrix.of fun _ i ↦ -2 * c0z i
  let Aiz : Fin ρ → Matrix (Fin 1) (Fin n) ℤ := fun j ↦ Matrix.of fun _ i ↦ -(c0z i * Phiz i j)
  let s0 : ℤ := ∑ i : Fin n, |c0z i|; let sj : Fin ρ → ℤ := fun j ↦ ∑ i : Fin n, |c0z i * Phiz i j|
  let vUnder : Fin (ρ + 1) → ℤ := Fin.cons (-twoBz - 2 * M * s0) (fun j ↦ -(M * sj j))
  let vBar : Fin (ρ + 1) → ℤ := Fin.cons (-twoBz + 2 * M * s0) (fun j ↦ M * sj j)
  have hbd : ∀ (w y : Fin n → ℤ), y ∈ Yset (intToEuclid x) →
      |∑ i : Fin n, w i * (x i + y i)| ≤ M * ∑ i : Fin n, |w i| := fun w y hy ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
      (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hsum_xy y hy i) (abs_nonneg _))).trans_eq
      (by rw [← Finset.sum_mul, mul_comm])
  have hle := hyperplaneSet_ncard_le_prod_Icc (cbConstrSys c0z Phiz twoBz) U Yset
    (A0z := A0z) (Aiz := Aiz) (B0z := A0z) (Biz := Aiz) (h0z := fun _ ↦ -twoBz) (Hiz := 0)
    (fun _ _ ↦ by simp [cbConstrSys, A0z]) (fun _ _ _ ↦ by simp [cbConstrSys, Aiz])
    (fun _ _ ↦ by simp [cbConstrSys, A0z]) (fun _ _ _ ↦ by simp [cbConstrSys, Aiz])
    (fun _ ↦ by simp [cbConstrSys]) (fun _ _ ↦ by simp [cbConstrSys]) vUnder vBar (x := x)
    (fun y hy l _ ↦ by
      rcases (by omega : l = 0) with rfl
      rw [show -twoBz - ∑ i : Fin n, A0z 0 i * x i - ∑ i : Fin n, A0z 0 i * y i =
          -twoBz + 2 * ∑ i : Fin n, c0z i * (x i + y i) by
        simp only [A0z, Matrix.of_apply, Finset.mul_sum]
        rw [sub_sub, ← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      obtain ⟨h1, h2⟩ := abs_le.mp (hbd c0z y hy)
      exact ⟨by dsimp [vUnder]; rw [Fin.cons_zero]; linarith,
        by dsimp [vBar]; rw [Fin.cons_zero]; linarith⟩)
    (fun y hy l _ j ↦ by
      rcases (by omega : l = 0) with rfl
      rw [show ∑ i : Fin n, Aiz j 0 i * x i + ∑ i : Fin n, Aiz j 0 i * y i -
          (0 : Matrix (Fin 1) (Fin ρ) ℤ) 0 j = -∑ i : Fin n, (c0z i * Phiz i j) * (x i + y i) by
        simp only [Aiz, Matrix.of_apply, Matrix.zero_apply, sub_zero, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      obtain ⟨h1, h2⟩ := abs_le.mp (hbd (fun i ↦ c0z i * Phiz i j) y hy)
      exact ⟨by dsimp [vUnder]; rw [Fin.cons_succ]; linarith,
        by dsimp [vBar]; rw [Fin.cons_succ]; linarith⟩)
  have hmul : ∀ (c : ℕ) (s : ℤ), 0 ≤ s →
      ((c : ℤ) * M * s + 1).toNat = c * M.toNat * s.toNat + 1 := fun c s hs ↦ by
    rw [← Int.ofNat_inj]; push_cast
    rw [Int.toNat_of_nonneg (add_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg c) hM) hs)
      zero_le_one), Int.toNat_of_nonneg hM, Int.toNat_of_nonneg hs]
  refine hle.trans_eq ?_; rw [Fin.prod_univ_succ]
  rw [show vBar 0 - vUnder 0 + 1 = (4 : ℕ) * M * s0 + 1 by
      dsimp [vBar, vUnder]; rw [Fin.cons_zero, Fin.cons_zero]; ring,
    hmul 4 s0 (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [show vBar j.succ - vUnder j.succ + 1 = (2 : ℕ) * M * sj j + 1 by
      dsimp [vBar, vUnder]; rw [Fin.cons_succ, Fin.cons_succ]; ring,
    hmul 2 (sj j) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]

/-- Per-`x` hyperplane count bound for Capital Budgeting (`main.tex:691-703`). -/
theorem cbConstr_hyperplaneSet_ncard_le {n ρ : ℕ} (c0z : Fin n → ℤ)
    (Phiz : Matrix (Fin n) (Fin ρ) ℤ) (twoBz : ℤ) (U : Set (EuclidVec ρ)) {x : Fin n → ℤ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    (hyperplaneSet (cbConstrSys c0z Phiz twoBz) U (cbConstrY n) (intToEuclid x)).ncard ≤
      (4 * (∑ i : Fin n, |c0z i|).toNat + 1) *
        ∏ j : Fin ρ, (4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1) := by
  have hxy : ∀ y ∈ cbConstrY n (intToEuclid x), ∀ i : Fin n, |x i + y i| ≤ 1 := fun y hy i ↦ by
    obtain ⟨hybin, hyle⟩ := mem_cbConstrY_iff.mp hy
    have hle1 : x i + y i ≤ 1 := by
      exact_mod_cast (by simpa [intToEuclid_apply] using hyle i : (x i : ℝ) + (y i : ℝ) ≤ 1)
    rw [abs_le]
    rcases hx i with h | h <;> rcases hybin i with h' | h' <;> rw [h, h'] at hle1 ⊢ <;>
      constructor <;> omega
  have hle := cbConstr_ncard_bound_aux c0z Phiz twoBz U (cbConstrY n) (M := 1) (by omega) hxy
  simp only [Int.toNat_one, mul_one] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun _ _ ↦ by omega))

/-- Maximum hyperplane count `\eta` bound for Capital Budgeting (`main.tex:702`). -/
theorem cbConstr_maxHyperplaneCount_le {n ρ : ℕ} (c0z : Fin n → ℤ)
    (Phiz : Matrix (Fin n) (Fin ρ) ℤ) (twoBz : ℤ) (X : Set (EuclidVec n)) (U : Set (EuclidVec ρ))
    (hX : X ⊆ cbConstrX n) {cBar : ℕ}
    (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar) :
    maxHyperplaneCount (cbConstrSys c0z Phiz twoBz) X U (cbConstrY n) ≤
      (4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ := by
  have hpos : 1 ≤ (4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ := by
    rcases Nat.eq_zero_or_pos ρ with rfl | hρ
    · simp
    · exact Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (le_trans (by omega) (hcBar ⟨0, hρ⟩)))
  refine maxHyperplaneCount_le_of_forall _ X U (cbConstrY n) hpos fun x hx _ ↦ ?_
  obtain ⟨xz, hxz, rfl⟩ := hX hx
  exact (cbConstr_hyperplaneSet_ncard_le c0z Phiz twoBz U hxz).trans
    (Nat.mul_le_mul_left _ ((Finset.prod_le_prod fun j _ ↦ hcBar j).trans_eq (by simp)))

/-- Without `x + y ≤ e`, `0 ≤ x_i + y_i ≤ 2` gives `8 ∑ |c_i^0| + 1` and `4 ∑ |c_i^0 Φ_{ij}| + 1`
(`main.tex:692-702`). -/
theorem cbConstr_maxHyperplaneCount_le_without_sum_bound {n ρ : ℕ} (c0z : Fin n → ℤ)
    (Phiz : Matrix (Fin n) (Fin ρ) ℤ) (twoBz : ℤ) (X : Set (EuclidVec n)) (U : Set (EuclidVec ρ))
    (Yset : EuclidVec n → Set (Fin n → ℤ)) (hX : X ⊆ cbConstrX n)
    (hY : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ i : Fin n, y i = 0 ∨ y i = 1) :
    maxHyperplaneCount (cbConstrSys c0z Phiz twoBz) X U Yset ≤
      (8 * (∑ i : Fin n, |c0z i|).toNat + 1) *
        ∏ j : Fin ρ, (4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1) := by
  have hpos : 1 ≤ (8 * (∑ i : Fin n, |c0z i|).toNat + 1) *
      ∏ j : Fin ρ, (4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1) := Nat.mul_pos
    (Nat.succ_pos _) (Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by omega))
  refine maxHyperplaneCount_le_of_forall _ X U Yset hpos fun x hx _ ↦ ?_
  obtain ⟨xz, hxz, rfl⟩ := hX hx
  simpa only [show (2 : ℤ).toNat = 2 from rfl] using
    cbConstr_ncard_bound_aux c0z Phiz twoBz U Yset (M := 2) (by omega) fun y hy i ↦ by
      rcases hxz i with hxi | hxi <;> rcases hY _ hx y hy i with hyi | hyi <;>
        rw [hxi, hyi] <;> norm_num

private lemma cbConstr_hk_le {n ρ cBar k : ℕ} (c0z : Fin n → ℤ) (Phiz : Matrix (Fin n) (Fin ρ) ℤ)
    (twoBz : ℤ) (X : Set (EuclidVec n)) (hX : X ⊆ cbConstrX n)
    (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar)
    (hk : 3 * ((4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ) ^ ρ * (ρ + 1) ≤ k) :
    min (3 * (maxHyperplaneCount (cbConstrSys c0z Phiz twoBz) X
      (cbBoxUncertainty ρ) (cbConstrY n)) ^ ρ * (ρ + 1))
      ({y : Fin n → ℤ | ∀ i, y i = 0 ∨ y i = 1}).ncard ≤ k :=
  (min_le_left _ _).trans (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3
    (Nat.pow_le_pow_left
      (cbConstr_maxHyperplaneCount_le c0z Phiz twoBz X (cbBoxUncertainty ρ) hX hcBar) ρ))) hk)

/-- **Capital Budgeting Policy Bound (`main.tex:704`)**:
`k ≥ 3 * (cBar0 * cBar ^ ρ) ^ ρ * (ρ + 1)` guarantees `(2RO-C) = (k-ARO-C)` over `[-1, 1]^ρ`. -/
theorem cbConstr_twoStage_eq_kAdapt {n ρ : ℕ} (c0z : Fin n → ℤ) (Phiz : Matrix (Fin n) (Fin ρ) ℤ)
    (twoBz : ℤ) (X : Set (EuclidVec n)) (hX : X ⊆ cbConstrX n)
    (g : EuclidVec n → (Fin n → ℤ) → EuclidVec ρ → ℝ)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ cbConstrY n x, ContinuousOn (g x y) (cbBoxUncertainty ρ))
    (hg_conc : ∀ x ∈ X, ∀ y ∈ cbConstrY n x, ConcaveOn ℝ (cbBoxUncertainty ρ) (g x y))
    {cBar : ℕ} (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar)
    {k : ℕ} (hk : 3 * ((4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ) ^ ρ * (ρ + 1) ≤ k) :
    twoStageConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj g (cbConstrSys c0z Phiz twoBz)) =
      kAdaptConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj g (cbConstrSys c0z Phiz twoBz)) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_randomRecourse X (cbConstrSys c0z Phiz twoBz)
    (cbBox_nonempty ρ) (cbBox_isCompact ρ) (cbBox_convex ρ) (isBounded_intToEuclid_binary n)
    g (fun _ _ _ hy ↦ (mem_cbConstrY_iff.mp hy).1) hg_cont hg_conc
    (cbConstr_hk_le c0z Phiz twoBz X hX hcBar hk)

/-- **Capital Budgeting Optimality Equivalence (`main.tex:704`)**. -/
theorem cbConstr_isOptimal_iff {n ρ : ℕ} (c0z : Fin n → ℤ) (Phiz : Matrix (Fin n) (Fin ρ) ℤ)
    (twoBz : ℤ) (X : Set (EuclidVec n)) (hX : X ⊆ cbConstrX n)
    (g : EuclidVec n → (Fin n → ℤ) → EuclidVec ρ → ℝ)
    (hg_cont : ∀ x ∈ X, ∀ y ∈ cbConstrY n x, ContinuousOn (g x y) (cbBoxUncertainty ρ))
    (hg_conc : ∀ x ∈ X, ∀ y ∈ cbConstrY n x, ConcaveOn ℝ (cbBoxUncertainty ρ) (g x y))
    {cBar : ℕ} (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar)
    {k : ℕ} (hk : 3 * ((4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ) ^ ρ * (ρ + 1) ≤ k)
    (x : EuclidVec n) :
    IsTwoStageConstrOptimal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj g (cbConstrSys c0z Phiz twoBz)) x ↔
      IsKAdaptConstrOptimal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj g (cbConstrSys c0z Phiz twoBz)) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_randomRecourse X (cbConstrSys c0z Phiz twoBz)
    (cbBox_nonempty ρ) (cbBox_isCompact ρ) (cbBox_convex ρ) (isBounded_intToEuclid_binary n)
    g (fun _ _ _ hy ↦ (mem_cbConstrY_iff.mp hy).1) hg_cont hg_conc
    (cbConstr_hk_le c0z Phiz twoBz X hX hcBar hk) x

/-- **Capital Budgeting Policy Bound for `cbConstrObjNeg`** (`-r(ξ)ᵀ (x + κ y)`). -/
theorem cbConstr_reward_twoStage_eq_kAdapt {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    {c0z : Fin n → ℤ} {Phiz : Matrix (Fin n) (Fin ρ) ℤ} {twoBz : ℤ} (X : Set (EuclidVec n))
    (hX : X ⊆ cbConstrX n) {cBar : ℕ}
    (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar)
    {k : ℕ} (hk : 3 * ((4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ) ^ ρ * (ρ + 1) ≤ k) :
    twoStageConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj (cbConstrObjNeg cb) (cbConstrSys c0z Phiz twoBz)) =
      kAdaptConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj (cbConstrObjNeg cb) (cbConstrSys c0z Phiz twoBz)) k := by
  refine cbConstr_twoStage_eq_kAdapt c0z Phiz twoBz X hX (cbConstrObjNeg cb)
    (fun x _ y _ ↦ ?_) (fun x _ y _ ↦ ⟨cbBox_convex ρ, fun ξ₁ _ ξ₂ _ a b _ _ hab ↦ ?_⟩)
    hcBar hk
  · rw [show cbConstrObjNeg cb x y = fun ξ ↦ -∑ i : Fin n,
        (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ j) * cb.r0 i *
          (x i + cb.kappa * (y i : ℝ)) from
      funext fun _ ↦ by simp only [cbConstrObjNeg, CapBudgetInstance.reward_def]]
    exact (continuousOn_sum_univ fun i ↦
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_sum_univ fun j ↦
        continuousOn_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).continuousOn))).mul
        continuousOn_const).mul continuousOn_const).neg
  · have hfac : ∀ i : Fin n,
        1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * (a • ξ₁ + b • ξ₂) j =
        a * (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ₁ j) +
        b * (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ₂ j) := fun i ↦ by
      rw [show ∑ j : Fin ρ, cb.Psi i j * (a • ξ₁ + b • ξ₂) j =
          a * (∑ j : Fin ρ, cb.Psi i j * ξ₁ j) + b * (∑ j : Fin ρ, cb.Psi i j * ξ₂ j) by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]; linear_combination hab.symm
    have haff : cbConstrObjNeg cb x y (a • ξ₁ + b • ξ₂) =
        a * cbConstrObjNeg cb x y ξ₁ + b * cbConstrObjNeg cb x y ξ₂ := by
      simp only [cbConstrObjNeg, CapBudgetInstance.reward_def, hfac, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    simp only [smul_eq_mul]; linarith

/-- **Capital Budgeting Uncertainty-Independent Objective Bound (`main.tex:704`)**:
when `g` does not depend on `ξ`, `k ≥ 3 * (cBar0 * cBar ^ ρ) ^ ρ` suffices. -/
theorem cbConstr_obj_indep_twoStage_eq_kAdapt {n ρ : ℕ} (c0z : Fin n → ℤ)
    (Phiz : Matrix (Fin n) (Fin ρ) ℤ) (twoBz : ℤ) (X : Set (EuclidVec n)) (hX : X ⊆ cbConstrX n)
    (gBar : EuclidVec n → (Fin n → ℤ) → ℝ)
    {cBar : ℕ} (hcBar : ∀ j : Fin ρ, 4 * (∑ i : Fin n, |c0z i * Phiz i j|).toNat + 1 ≤ cBar)
    {k : ℕ} (hk : 3 * ((4 * (∑ i : Fin n, |c0z i|).toNat + 1) * cBar ^ ρ) ^ ρ ≤ k) :
    twoStageConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj (fun x y _ ↦ gBar x y) (cbConstrSys c0z Phiz twoBz)) =
      kAdaptConstrOptVal X (cbBoxUncertainty ρ) (cbConstrY n)
        (constrObj (fun x y _ ↦ gBar x y) (cbConstrSys c0z Phiz twoBz)) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_randomRecourse_obj_indep X
    (cbConstrSys c0z Phiz twoBz) (cbBox_nonempty ρ) (cbBox_convex ρ)
    (isBounded_intToEuclid_binary n) gBar (fun _ _ _ hy ↦ (mem_cbConstrY_iff.mp hy).1)
    ((min_le_left _ _).trans (le_trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left
      (cbConstr_maxHyperplaneCount_le c0z Phiz twoBz X (cbBoxUncertainty ρ) hX hcBar) ρ)) hk))

end CapitalBudgetingConstr

/-! ### 5. Capacitated Facility Location (`main.tex:708-739`) -/

section CapacitatedFacilityLocation

/-- First-stage facility-opening set `{x ∈ {0, 1}^I | ∑ x_i ≤ p}` embedded into `EuclidVec |I|`.
-/
noncomputable def cflX {numLoc numCust n_ξ : ℕ} (inst : CapFacilityInstance numLoc numCust n_ξ) :
    Set (EuclidVec numLoc) :=
  intToEuclid '' {x : Fin numLoc → ℤ |
    (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin numLoc, x i ≤ (inst.maxOpen : ℤ)}

/-- Second-stage assignment set `{y ∈ {0, 1}^{I × J} | ∀ j, ∑_i y_{ij} = 1}` (`main.tex:160`).
-/
def cflY (numLoc numCust : ℕ) : Set (Fin (numLoc * numCust) → ℤ) :=
  {y : Fin (numLoc * numCust) → ℤ | (∀ r, y r = 0 ∨ y r = 1) ∧
    ∀ j : Fin numCust, ∑ i : Fin numLoc, y (finProdFinEquiv (i, j)) = 1}

lemma cflY_def (numLoc numCust : ℕ) :
    cflY numLoc numCust = {y : Fin (numLoc * numCust) → ℤ | (∀ r, y r = 0 ∨ y r = 1) ∧
      ∀ j : Fin numCust, ∑ i : Fin numLoc, y (finProdFinEquiv (i, j)) = 1} := by simp only [cflY]

@[simp] lemma mem_cflY_iff {numLoc numCust : ℕ} {y : Fin (numLoc * numCust) → ℤ} :
    y ∈ cflY numLoc numCust ↔ (∀ r, y r = 0 ∨ y r = 1) ∧
      ∀ j : Fin numCust, ∑ i : Fin numLoc, y (finProdFinEquiv (i, j)) = 1 :=
  cflY_def numLoc numCust ▸ Iff.rfl

/-- Total customer demand `D := ∑ j, d_j` (`main.tex:719`). -/
def cflTotalDemand {numLoc numCust n_ξ : ℕ} (inst : CapFacilityInstance numLoc numCust n_ξ) : ℕ :=
  ∑ j : Fin numCust, inst.demand j

/-- Affine constraint system for Capacitated Facility Location (`main.tex:712`):
`∑_r (c_r x_i) ξ_r - ∑_j d_j y_{ij} ≥ 0` for each facility `i : Fin numLoc`. -/
noncomputable def cflSys {numLoc numCust n_ξ : ℕ} (inst : CapFacilityInstance numLoc numCust n_ξ) :
    AffineConstrSystem numLoc (numLoc * numCust) n_ξ numLoc where
  A0 := 0
  Ai := fun r ↦ Matrix.of fun i i' ↦ if i = i' then (inst.capCoeff r : ℝ) else 0
  B0 := Matrix.of fun i idx ↦
    if (finProdFinEquiv.symm idx).1 = i then -((inst.demand (finProdFinEquiv.symm idx).2 : ℤ) : ℝ)
    else 0
  Bi := 0
  h0 := 0
  Hi := 0

/-- CFL transportation cost objective `∑_{i, j} t_{ij}(ξ) y_{ij}` (`main.tex:162`). -/
noncomputable def cflObj {numLoc numCust n_ξ : ℕ} (inst : CapFacilityInstance numLoc numCust n_ξ) :
    EuclidVec numLoc → (Fin (numLoc * numCust) → ℤ) → EuclidVec n_ξ → ℝ := fun _ y ξ ↦
  ∑ i : Fin numLoc, ∑ j : Fin numCust, inst.transCost i j ξ * (y (finProdFinEquiv (i, j)) : ℝ)

/-- `cflSys inst` has fixed recourse (`Bi = 0`). -/
theorem cflSys_isFixedRecourse {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) : (cflSys inst).IsFixedRecourse :=
  AffineConstrSystem.isFixedRecourse_iff.mpr fun _ ↦ rfl

private lemma cfl_demand_sum_ite {numLoc numCust : ℕ} (p : Prop) [Decidable p]
    (demand : Fin numCust → ℕ) (y : Fin (numLoc * numCust) → ℤ) (i : Fin numLoc) :
    (∑ idx : Fin (numLoc * numCust), (if p ∧ (finProdFinEquiv.symm idx).1 = i then
        -((demand (finProdFinEquiv.symm idx).2 : ℤ) : ℝ) else 0) * (y idx : ℝ)) =
      if p then -∑ j : Fin numCust, (demand j : ℝ) * (y (finProdFinEquiv (i, j)) : ℝ) else 0 := by
  rw [← Equiv.sum_comp finProdFinEquiv]; simp only [Equiv.symm_apply_apply]
  split_ifs with hP
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [hi'])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [hP, neg_mul, Finset.sum_neg_distrib]
  · simp [hP]

private lemma cfl_demand_sum_eq {numLoc numCust : ℕ} (demand : Fin numCust → ℕ)
    (y : Fin (numLoc * numCust) → ℤ) (i : Fin numLoc) :
    (∑ idx : Fin (numLoc * numCust), (if (finProdFinEquiv.symm idx).1 = i then
        -((demand (finProdFinEquiv.symm idx).2 : ℤ) : ℝ) else 0) * (y idx : ℝ)) =
      -∑ j : Fin numCust, (demand j : ℝ) * (y (finProdFinEquiv (i, j)) : ℝ) := by
  simpa using cfl_demand_sum_ite True demand y i

/-- Exact feasibility equivalence for `cflSys inst`:
`∑_j d_j y_{ij} ≤ (∑_r c_r ξ_r) x_i` for every facility `i : Fin numLoc`. -/
theorem cflSys_isFeasible_iff {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (x : EuclidVec numLoc)
    (y : Fin (numLoc * numCust) → ℤ) (ξ : EuclidVec n_ξ) :
    (cflSys inst).IsFeasible x y ξ ↔ ∀ i : Fin numLoc,
      ∑ j : Fin numCust, (inst.demand j : ℝ) * (y (finProdFinEquiv (i, j)) : ℝ) ≤
        (∑ r : Fin n_ξ, (inst.capCoeff r : ℝ) * ξ r) * x i := by
  rw [AffineConstrSystem.isFeasible_iff]; refine forall_congr' fun i ↦ ?_
  simp only [cflSys, AffineConstrSystem.evalH_def, AffineConstrSystem.evalA_def,
    AffineConstrSystem.evalB_def, Matrix.zero_mulVec, Pi.zero_apply, zero_add, add_zero, smul_zero,
    Finset.sum_const_zero, Matrix.mulVec, dotProduct, intToEuclid_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  rw [show (∑ i' : Fin numLoc, (∑ r : Fin n_ξ,
      ξ r * (if i = i' then (inst.capCoeff r : ℝ) else 0)) * x.ofLp i') =
      (∑ r : Fin n_ξ, (inst.capCoeff r : ℝ) * ξ r) * x i by
    rw [Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [Ne.symm hi'])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp only [↓reduceIte, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    cfl_demand_sum_eq]
  constructor <;> intro h <;> linarith

/-- Rank bound for CFL (`main.tex:714`): `rank (fixedRecourseMatrix (cflSys inst) x) ≤ 1`
for every `x`, and `≤ min inst.maxOpen n_ξ` when `x ∈ cflX inst`. -/
theorem cflSys_rank_fixedRecourseMatrix_le {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (x : EuclidVec numLoc) :
    (fixedRecourseMatrix (cflSys inst) x).rank ≤ 1 ∧
      (fixedRecourseMatrix (cflSys inst) x).rank ≤ n_ξ ∧
      (x ∈ cflX inst → (fixedRecourseMatrix (cflSys inst) x).rank ≤ min inst.maxOpen n_ξ) := by
  have hle : LinearMap.range (fixedRecourseMatrix (cflSys inst) x).mulVecLin ≤
      Submodule.span ℝ ({x.ofLp} : Set (Fin numLoc → ℝ)) := by
    rintro _ ⟨v, rfl⟩
    rw [show (fixedRecourseMatrix (cflSys inst) x).mulVecLin v =
        (∑ r : Fin n_ξ, (inst.capCoeff r : ℝ) * v r) • x.ofLp by
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        fixedRecourseMatrix_apply, cflSys, Matrix.zero_apply, sub_zero, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single i (fun _ _ hi' ↦ by simp [Ne.symm hi'])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp; ring]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have h1 : (fixedRecourseMatrix (cflSys inst) x).rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
    by_cases hx0 : x.ofLp = 0
    · have h0 := Submodule.finrank_mono (hx0 ▸ hle)
      rw [show Submodule.span ℝ ({(0 : Fin numLoc → ℝ)} : Set _) = ⊥ by simp, finrank_bot] at h0
      omega
    · exact (Submodule.finrank_mono hle).trans_eq (finrank_span_singleton hx0)
  have h2 : (fixedRecourseMatrix (cflSys inst) x).rank ≤ n_ξ :=
    (rank_fixedRecourseMatrix_le_min (cflSys inst) x).trans (min_le_right _ _)
  refine ⟨h1, h2, fun hx ↦ le_min ?_ h2⟩
  rcases Nat.eq_zero_or_pos inst.maxOpen with hp0 | hp
  · obtain ⟨xz, ⟨hbin, hsum⟩, rfl⟩ := hx
    have hxz0 : ∀ i : Fin numLoc, xz i = 0 := fun i ↦ by
      have := (Finset.single_le_sum (fun j _ ↦ by rcases hbin j with h | h <;> omega)
        (Finset.mem_univ i)).trans hsum
      rcases hbin i with h | h <;> omega
    simp [show fixedRecourseMatrix (cflSys inst) (intToEuclid xz) = 0 by
      ext i r; simp [cflSys, Matrix.mulVec, dotProduct, hxz0]]
  · exact h1.trans hp

private lemma cfl_rhs_eq_demand_sum {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (x : EuclidVec numLoc)
    {y : Fin (numLoc * numCust) → ℤ} (hy : y ∈ cflY numLoc numCust) (i : Fin numLoc) :
    (cflSys inst).rhsScalar x y i =
      ((∑ j : Fin numCust, inst.demand j * (y (finProdFinEquiv (i, j))).toNat : ℕ) : ℝ) ∧
    ∑ j : Fin numCust, inst.demand j * (y (finProdFinEquiv (i, j))).toNat ≤
      cflTotalDemand inst := by
  have hybin := (mem_cflY_iff.mp hy).1
  refine ⟨?_, Finset.sum_le_sum fun j _ ↦
    by rcases hybin (finProdFinEquiv (i, j)) with hj | hj <;> simp [hj]⟩
  rw [AffineConstrSystem.rhsScalar_def]
  simp only [cflSys, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, sub_zero, zero_sub, intToEuclid_apply, Matrix.of_apply]
  rw [cfl_demand_sum_eq, neg_neg]; simp_rw [Nat.cast_sum, Nat.cast_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rcases hybin (finProdFinEquiv (i, j)) with hj | hj <;> simp [hj]

/-- Non-degenerate hyperplanes (`P ≠ Set.univ`) in `cflSys inst` have count at most `D + 1`
(`main.tex:721`), while including the degenerate `0 * ξ = 0` plane gives `≤ D + 2`. -/
theorem cfl_nondeg_hyperplaneSet_ncard_le {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (U : Set (EuclidVec n_ξ))
    {x : EuclidVec numLoc} (hx : x ∈ cflX inst) :
    {P ∈ hyperplaneSet (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x | P ≠ Set.univ}.ncard ≤
      cflTotalDemand inst + 1 ∧
    (hyperplaneSet (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x).ncard ≤
      cflTotalDemand inst + 2 := by
  obtain ⟨xz, ⟨hbin, _⟩, rfl⟩ := hx
  let Himg : Set (Set (EuclidVec n_ξ)) :=
    (fun s : ℕ ↦ {ξ : EuclidVec n_ξ | ⟪intToEuclid inst.capCoeff, ξ⟫ = (s : ℝ)}) ''
      (Finset.range (cflTotalDemand inst + 1) : Set ℕ)
  have himg_fin : Himg.Finite := (Finset.finite_toSet _).image _
  have hcase : ∀ P ∈ hyperplaneSet (cflSys inst) U (fun _ ↦ cflY numLoc numCust)
      (intToEuclid xz), P ∈ Himg ∨ P = Set.univ := fun P hP ↦ by
    obtain ⟨y, hy, i, rfl, ξ₀, hξ₀P, -⟩ := mem_hyperplaneSet_iff.mp hP
    have hnorm : (cflSys inst).normalVec (intToEuclid xz) y i =
        WithLp.toLp 2 (fun r ↦ (inst.capCoeff r : ℝ) * (xz i : ℝ)) := by
      ext r; simp [AffineConstrSystem.normalVec_apply, cflSys, Matrix.mulVec, dotProduct,
        intToEuclid_apply, mul_comm]
    rcases cfl_rhs_eq_demand_sum inst (intToEuclid xz) hy i with ⟨hrhs, hs_le⟩
    rcases hbin i with hxi | hxi
    · right
      have hnorm0 : (cflSys inst).normalVec (intToEuclid xz) y i = 0 := by
        rw [hnorm, hxi]; ext; simp
      have h0 : (cflSys inst).rhsScalar (intToEuclid xz) y i = 0 := by
        change ⟪(cflSys inst).normalVec (intToEuclid xz) y i, ξ₀⟫ = _ at hξ₀P
        rw [hnorm0, inner_zero_left] at hξ₀P; exact hξ₀P.symm
      ext ξ; simp [hnorm0, h0]
    · left
      have h1 : (cflSys inst).normalVec (intToEuclid xz) y i = intToEuclid inst.capCoeff := by
        rw [hnorm, hxi]; ext; simp [intToEuclid_apply]
      exact ⟨_, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le)),
        by ext ξ; simp [h1, hrhs]⟩
  have himg_le : Himg.ncard ≤ cflTotalDemand inst + 1 :=
    (Set.ncard_image_le (Finset.finite_toSet _)).trans_eq
      ((Set.ncard_coe_finset _).trans (Finset.card_range _))
  have hsub1 : {P ∈ hyperplaneSet (cflSys inst) U (fun _ ↦ cflY numLoc numCust)
      (intToEuclid xz) | P ≠ Set.univ} ⊆ Himg := fun P ⟨hP, hne⟩ ↦
    (hcase P hP).resolve_right hne
  refine ⟨(Set.ncard_le_ncard hsub1 himg_fin).trans himg_le,
    (Set.ncard_le_ncard (fun P hP ↦ by rcases hcase P hP with h | h <;> tauto)
      (himg_fin.insert Set.univ)).trans ((Set.ncard_insert_le _ _).trans (by omega))⟩

private noncomputable def cflActiveSys {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (xz : Fin numLoc → ℤ) :
    AffineConstrSystem 0 (numLoc * numCust) n_ξ numLoc where
  A0 := 0
  Ai := 0
  B0 := Matrix.of fun i idx ↦
    if xz i = 1 ∧ (finProdFinEquiv.symm idx).1 = i then
      -((inst.demand (finProdFinEquiv.symm idx).2 : ℤ) : ℝ) else 0
  Bi := 0
  h0 := fun i ↦ if xz i = 1 then 0 else -1
  Hi := Matrix.of fun i r ↦ if xz i = 1 then -(inst.capCoeff r : ℝ) else 0

private def cflActiveY (numLoc numCust : ℕ) (xz : Fin numLoc → ℤ) :
    Set (Fin (numLoc * numCust) → ℤ) :=
  {y ∈ cflY numLoc numCust | ∀ i, xz i = 0 → ∀ j, y (finProdFinEquiv (i, j)) = 0}

private lemma cfl_active_feasible_iff {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {xz : Fin numLoc → ℤ}
    (hbin : ∀ i, xz i = 0 ∨ xz i = 1) {y : Fin (numLoc * numCust) → ℤ}
    (hy : y ∈ cflY numLoc numCust) (ξ : EuclidVec n_ξ) :
    (cflSys inst).IsFeasible (intToEuclid xz) y ξ ↔
      y ∈ cflActiveY numLoc numCust xz ∧ (cflActiveSys inst xz).IsFeasible 0 y ξ := by
  rw [cflSys_isFeasible_iff, AffineConstrSystem.isFeasible_iff]
  have hybin := (mem_cflY_iff.mp hy).1
  have hact : ∀ i : Fin numLoc,
      (cflActiveSys inst xz).evalH ξ i ≤
        ((cflActiveSys inst xz).evalA ξ *ᵥ (0 : EuclidVec 0).ofLp) i +
          ((cflActiveSys inst xz).evalB ξ *ᵥ (intToEuclid y).ofLp) i ↔
      (xz i = 1 → ∑ j : Fin numCust, (inst.demand j : ℝ) * (y (finProdFinEquiv (i, j)) : ℝ) ≤
        ∑ r : Fin n_ξ, (inst.capCoeff r : ℝ) * ξ r) := fun i ↦ by
    simp only [cflActiveSys, AffineConstrSystem.evalH_def, AffineConstrSystem.evalA_def,
      AffineConstrSystem.evalB_def, Pi.add_apply, Pi.zero_apply, Matrix.zero_apply, add_zero,
      smul_zero, Finset.sum_const_zero, Matrix.mulVec, dotProduct, zero_mul, intToEuclid_apply,
      Matrix.of_apply]
    rw [show (∑ r : Fin n_ξ, (if xz i = 1 then -(inst.capCoeff r : ℝ) else 0) * ξ r) =
        if xz i = 1 then -∑ r : Fin n_ξ, (inst.capCoeff r : ℝ) * ξ r else 0 by
      split_ifs <;> simp [neg_mul, Finset.sum_neg_distrib], cfl_demand_sum_ite]
    split_ifs with hx1 <;> [exact ⟨fun h _ ↦ by linarith, fun h ↦ by linarith [h hx1]⟩;
      exact ⟨fun _ h ↦ absurd h hx1, fun _ ↦ by norm_num⟩]
  simp_rw [hact, intToEuclid_apply]
  refine ⟨fun h ↦ ⟨⟨hy, fun i hi0 j ↦ ?_⟩, fun i hi1 ↦ by simpa [hi1] using h i⟩, ?_⟩
  · have hsum0 := h i; rw [hi0, Int.cast_zero, mul_zero] at hsum0
    have hnn : ∀ j' ∈ Finset.univ, 0 ≤ (inst.demand j' : ℝ) * (y (finProdFinEquiv (i, j')) : ℝ) :=
      fun j' _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (by rcases hybin (finProdFinEquiv (i, j')) with h | h <;> simp [h])
    have hj0 := le_antisymm ((Finset.single_le_sum hnn (Finset.mem_univ j)).trans hsum0)
      (hnn j (Finset.mem_univ j))
    exact_mod_cast (mul_eq_zero.mp hj0).resolve_left (by exact_mod_cast (inst.demand_pos j).ne')
  · rintro ⟨⟨_, hy0⟩, hfeas⟩ i; rcases hbin i with hi0 | hi1
    · rw [hi0, Int.cast_zero, mul_zero]; exact le_of_eq (Finset.sum_eq_zero fun j _ ↦ by
        simp [hy0 i hi0 j])
    · rw [hi1, Int.cast_one, mul_one]; exact hfeas i hi1

/-- **CFL Recourse-Stable Cover (`main.tex:714-722`)**:
for any `(2RO-C)`-feasible `x ∈ cflX inst`, `U` admits a cover by `1 ≤ R ≤ D + 2` (and
`R ≤ 3 * (D + 1) ^ (min inst.maxOpen n_ξ)`) convex recourse-stable regions. -/
theorem cfl_exists_recourseStable_cover {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {x : EuclidVec numLoc} (hx : x ∈ cflX inst)
    (hfeas : IsConstrFeasible (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x) :
    ∃ R : ℕ, 1 ≤ R ∧ R ≤ cflTotalDemand inst + 2 ∧
      R ≤ 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) ∧
      ∃ D : Fin R → Set (EuclidVec n_ξ),
        (∀ i : Fin R, IsRecourseStable (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x (D i)) ∧
        U ⊆ ⋃ i : Fin R, closure (D i) := by
  classical
  obtain ⟨xz, ⟨hbin, hsum⟩, rfl⟩ := hx
  let H_eff : Finset (EuclidVec n_ξ × ℝ) := if inst.maxOpen = 0 then ∅ else
    (Finset.range (cflTotalDemand inst + 1)).image fun s : ℕ ↦ (intToEuclid inst.capCoeff, (s : ℝ))
  have hH_cov : ∀ P ∈ hyperplaneSet (cflActiveSys inst xz) U (fun _ ↦ cflActiveY numLoc numCust xz)
      0, ∃ h ∈ H_eff, P = {ξ : EuclidVec n_ξ | ⟪h.1, ξ⟫ = h.2} := fun P hP ↦ by
    obtain ⟨y, hy_act, i, rfl, ξ₀, hξ₀P, -⟩ := mem_hyperplaneSet_iff.mp hP
    have hnorm : (cflActiveSys inst xz).normalVec 0 y i =
        if xz i = 1 then intToEuclid inst.capCoeff else 0 := by
      ext r; simp only [AffineConstrSystem.normalVec_apply, cflActiveSys, Matrix.of_apply,
        Matrix.zero_mulVec, Pi.zero_apply, add_zero, zero_sub]
      split_ifs <;> simp [intToEuclid_apply]
    have hrhs : (cflActiveSys inst xz).rhsScalar 0 y i = if xz i = 1 then
          ((∑ j : Fin numCust, inst.demand j * (y (finProdFinEquiv (i, j))).toNat : ℕ) : ℝ)
        else -1 := by
      rw [AffineConstrSystem.rhsScalar_def]
      simp only [cflActiveSys, Matrix.zero_mulVec, Pi.zero_apply, sub_zero]
      simp only [Matrix.mulVec, dotProduct, intToEuclid_apply, Matrix.of_apply]
      rw [cfl_demand_sum_ite]; split_ifs with hx1
      · rw [zero_sub, neg_neg]; simp_rw [Nat.cast_sum, Nat.cast_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rcases (mem_cflY_iff.mp hy_act.1).1 (finProdFinEquiv (i, j)) with hj | hj <;> simp [hj]
      · norm_num
    by_cases hx1 : xz i = 1
    · have hp0 : inst.maxOpen ≠ 0 := fun h0 ↦ by
        have := (Finset.single_le_sum (fun j _ ↦ by rcases hbin j with h | h <;> omega)
          (Finset.mem_univ i)).trans hsum; rw [h0, hx1] at this; omega
      let s : ℕ := ∑ j : Fin numCust, inst.demand j * (y (finProdFinEquiv (i, j))).toNat
      have hs_le := (cfl_rhs_eq_demand_sum inst (intToEuclid xz) hy_act.1 i).2
      refine ⟨(intToEuclid inst.capCoeff, (s : ℝ)), ?_, by ext ξ; simp [hnorm, hrhs, hx1, s]⟩
      dsimp only [H_eff]; simp only [hp0, ↓reduceIte]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hs_le))
    · exfalso; change ⟪(cflActiveSys inst xz).normalVec 0 y i, ξ₀⟫ = _ at hξ₀P
      simp [hnorm, hrhs, hx1] at hξ₀P
  have hrank : Module.finrank ℝ (vectorSpan ℝ U ⧸
      ⨅ h ∈ H_eff, LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤
      min 1 (min inst.maxOpen n_ξ) := by
    rcases Nat.eq_zero_or_pos inst.maxOpen with hp0 | hp
    · rw [show (⨅ h ∈ H_eff, LinearMap.ker
          ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) = ⊤ by simp [H_eff, hp0]]
      have : Subsingleton (vectorSpan ℝ U ⧸ (⊤ : Submodule ℝ (vectorSpan ℝ U))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      simp [Module.finrank_zero_of_subsingleton]
    · rcases Nat.eq_zero_or_pos n_ξ with hn0 | hn
      · have h0 : Module.finrank ℝ (vectorSpan ℝ U ⧸ ⨅ h ∈ H_eff,
            LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp (vectorSpan ℝ U).subtype)) ≤ 0 :=
          ((Submodule.finrank_quotient_le _).trans ((Submodule.finrank_le _).trans_eq
            finrank_euclideanSpace_fin)).trans_eq hn0
        omega
      · rw [show min 1 (min inst.maxOpen n_ξ) = 1 by omega]
        let V₀ := vectorSpan ℝ U
        let φ₀ : V₀ →ₗ[ℝ] ℝ := (innerSL ℝ (intToEuclid inst.capCoeff)).toLinearMap.comp V₀.subtype
        have hker_le : LinearMap.ker φ₀ ≤ ⨅ h ∈ H_eff,
            LinearMap.ker ((innerSL ℝ h.1).toLinearMap.comp V₀.subtype) := le_iInf₂ fun h hh ↦ by
          dsimp only [H_eff] at hh; simp only [hp.ne', ↓reduceIte] at hh
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hh; exact le_rfl
        exact (LinearMap.finrank_le_finrank_of_surjective (f := Submodule.factor hker_le) fun q ↦ by
          obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
          exact ⟨(LinearMap.ker φ₀).mkQ v, rfl⟩).trans
          ((LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange φ₀)) ▸
            ((Submodule.finrank_le _).trans_eq (Module.finrank_self ℝ)))
  obtain ⟨R, hR_pos, hR_le, D, hD_act, hcov⟩ := exists_recourseStable_cover_of_rank_le
    (cflActiveSys inst xz) hU_ne hU_conv (fun _ ↦ cflActiveY numLoc numCust xz) 0 H_eff hH_cov hrank
  obtain ⟨ξ₀, hξ₀U⟩ := hU_ne
  obtain ⟨y₀, hy₀, hy₀_feas⟩ := isConstrFeasible_iff.mp hfeas ξ₀ hξ₀U
  have hy₀_act := ((cfl_active_feasible_iff inst hbin hy₀ ξ₀).mp hy₀_feas).1
  have hD_stab : ∀ i : Fin R, IsRecourseStable (cflSys inst) U
      (fun _ ↦ cflY numLoc numCust) (intToEuclid xz) (D i) := fun i ↦ by
    obtain ⟨hDU, hDconv, hDeq⟩ := isRecourseStable_iff.mp (hD_act i)
    have hD_ne : (D i).Nonempty := by_contra fun hemp ↦ by
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hmem : y₀ ∈ {y ∈ cflActiveY numLoc numCust xz |
          ∀ ξ ∈ D i, (cflActiveSys inst xz).IsFeasible 0 y ξ} := ⟨hy₀_act, by simp [hemp]⟩
      rw [← hDeq] at hmem; simp [hemp] at hmem
    refine isRecourseStable_iff.mpr ⟨hDU, hDconv, Set.Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy, ξ₁, hξ₁, hfeas₁⟩
      have h1 := (cfl_active_feasible_iff inst hbin hy ξ₁).mp hfeas₁
      have hmem : y ∈ {y ∈ cflActiveY numLoc numCust xz |
          ∀ ξ ∈ D i, (cflActiveSys inst xz).IsFeasible 0 y ξ} := hDeq ▸ ⟨h1.1, ξ₁, hξ₁, h1.2⟩
      exact ⟨hy, fun ξ₂ hξ₂ ↦ (cfl_active_feasible_iff inst hbin hy ξ₂).mpr ⟨hmem.1, hmem.2 ξ₂ hξ₂⟩⟩
    · rintro y ⟨hy, hall⟩; obtain ⟨ξ₁, hξ₁⟩ := hD_ne; exact ⟨hy, ξ₁, hξ₁, hall ξ₁ hξ₁⟩
  have hH_card : H_eff.card ≤ cflTotalDemand inst + 1 := by
    dsimp only [H_eff]; split_ifs <;>
      [simp; exact Finset.card_image_le.trans_eq (Finset.card_range _)]
  have hR_bds : R ≤ cflTotalDemand inst + 2 ∧
      R ≤ 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) := by
    rcases Nat.eq_zero_or_pos (min inst.maxOpen n_ξ) with h0 | hpos
    · rw [show min 1 (min inst.maxOpen n_ξ) = 0 by omega, Finset.range_one,
        Finset.sum_singleton, Nat.choose_zero_right] at hR_le
      rw [h0, pow_zero, mul_one]; exact ⟨by omega, by omega⟩
    · rw [show min 1 (min inst.maxOpen n_ξ) = 1 by omega, Finset.sum_range_succ,
        Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
        Nat.choose_one_right] at hR_le
      have hD2 : R ≤ cflTotalDemand inst + 2 := by omega
      exact ⟨hD2, hD2.trans (by have := Nat.le_self_pow hpos.ne' (cflTotalDemand inst + 1); omega)⟩
  exact ⟨R, hR_pos, hR_bds.1, hR_bds.2, D, hD_stab, hcov⟩

private lemma cfl_cover_pow {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) {x : EuclidVec numLoc} (hx : x ∈ cflX inst)
    (hf : IsConstrFeasible (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x) :
    ∃ D : Fin (3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ)) → Set (EuclidVec n_ξ),
      (∀ i, IsRecourseStable (cflSys inst) U (fun _ ↦ cflY numLoc numCust) x (D i)) ∧
      U ⊆ ⋃ i, closure (D i) :=
  let ⟨_, hR_pos, _, hR_pow, D₀, hD₀, hcov₀⟩ :=
    cfl_exists_recourseStable_cover inst hU_ne hU_conv hx hf
  exists_recourseStable_cover_of_le hR_pos hR_pow D₀ hD₀ hcov₀

private lemma continuousOn_cflObj {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)}
    (hcont : ∀ i j, ContinuousOn (inst.transCost i j) U) (x : EuclidVec numLoc)
    (y : Fin (numLoc * numCust) → ℤ) : ContinuousOn (fun ξ ↦ cflObj inst x y ξ) U :=
  continuousOn_sum_univ fun i ↦ continuousOn_sum_univ fun j ↦ (hcont i j).mul continuousOn_const

private lemma concaveOn_cflObj {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)}
    (hU_conv : Convex ℝ U) (hconc : ∀ i j, ConcaveOn ℝ U (inst.transCost i j))
    (x : EuclidVec numLoc) {y : Fin (numLoc * numCust) → ℤ} (hy : y ∈ cflY numLoc numCust) :
    ConcaveOn ℝ U (fun ξ ↦ cflObj inst x y ξ) :=
  concaveOn_sum_univ hU_conv fun i ↦ concaveOn_sum_univ hU_conv fun j ↦ by
    have hy_nn : 0 ≤ (y (finProdFinEquiv (i, j)) : ℝ) := by
      rcases (mem_cflY_iff.mp hy).1 (finProdFinEquiv (i, j)) with h | h <;> simp [h]
    exact ⟨hU_conv, fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ by
      have h := (hconc i j).2 h₁ h₂ ha hb hab; simp only [smul_eq_mul] at h ⊢; nlinarith⟩

/-- **Capacitated Facility Location Policy Bound (`main.tex:722-723`)**:
`k ≥ 3 * (D + 1) ^ (min p n_ξ) * (n_ξ + 1)` guarantees `(2RO-C) = (k-ARO-C)` optimal value. -/
theorem cfl_twoStage_eq_kAdapt {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (ht_cont : ∀ i j, ContinuousOn (inst.transCost i j) U)
    (ht_conc : ∀ i j, ConcaveOn ℝ U (inst.transCost i j))
    {k : ℕ} (hk : 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) * (n_ξ + 1) ≤ k) :
    twoStageConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) =
      kAdaptConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) k :=
  twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_cover_feasible (cflX inst) hU_ne hU_comp
    (isBounded_intToEuclid_binary (numLoc * numCust)) (cflObj inst)
    (fun _ _ _ hy ↦ (mem_cflY_iff.mp hy).1) (fun x _ y _ ↦ continuousOn_cflObj inst ht_cont x y)
    (fun x _ _ hy ↦ concaveOn_cflObj inst hU_conv ht_conc x hy)
    (fun _ hx hf ↦ cfl_cover_pow inst hU_ne hU_conv hx hf) ((min_le_left _ _).trans hk)

/-- **Capacitated Facility Location Optimality Equivalence (`main.tex:722-723`)**. -/
theorem cfl_isOptimal_iff {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (ht_cont : ∀ i j, ContinuousOn (inst.transCost i j) U)
    (ht_conc : ∀ i j, ConcaveOn ℝ U (inst.transCost i j))
    {k : ℕ} (hk : 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) * (n_ξ + 1) ≤ k)
    (x : EuclidVec numLoc) :
    IsTwoStageConstrOptimal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) x ↔
      IsKAdaptConstrOptimal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) k x :=
  isTwoStageConstrOptimal_iff_isKAdaptConstrOptimal_of_cover_feasible (cflX inst) hU_ne
    hU_comp (isBounded_intToEuclid_binary (numLoc * numCust)) (cflObj inst)
    (fun _ _ _ hy ↦ (mem_cflY_iff.mp hy).1) (fun x' _ y _ ↦ continuousOn_cflObj inst ht_cont x' y)
    (fun x' _ _ hy ↦ concaveOn_cflObj inst hU_conv ht_conc x' hy)
    (fun _ hx hf ↦ cfl_cover_pow inst hU_ne hU_conv hx hf) ((min_le_left _ _).trans hk) x

/-- **CFL with `ξ`-Independent Travel Costs (`main.tex:723`)**:
when `inst.transCost i j ξ = tBar i j`, `k ≥ 3 * (D + 1) ^ (min p n_ξ)` suffices. -/
theorem cfl_obj_indep_twoStage_eq_kAdapt {numLoc numCust n_ξ : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (tBar : Fin numLoc → Fin numCust → ℝ)
    (ht : ∀ i j ξ, inst.transCost i j ξ = tBar i j)
    {k : ℕ} (hk : 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) ≤ k) :
    twoStageConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) =
      kAdaptConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) k := by
  rw [show cflObj inst = fun _ y _ ↦ ∑ i : Fin numLoc, ∑ j : Fin numCust,
      tBar i j * (y (finProdFinEquiv (i, j)) : ℝ) by ext x y ξ; simp [cflObj, ht]]
  exact twoStageConstrOptVal_eq_kAdaptConstrOptVal_of_obj_indep_feasible (cflX inst) hU_ne
    (isBounded_intToEuclid_binary (numLoc * numCust)) _ (fun _ _ _ hy ↦ (mem_cflY_iff.mp hy).1)
    (fun _ hx hf ↦ cfl_cover_pow inst hU_ne hU_conv hx hf) ((min_le_left _ _).trans hk)

/-- **Uniform-Demand CFL Specialization (`main.tex:723-724`)**:
when `∀ j, inst.demand j = d` and `1 ≤ |J|`, `D = |J| * d` and
`k ≥ 3 * (2 ^ p * (n_ξ + 1)) * (|J| ^ p * d ^ p)` (`O(|J|^p d^p)`) guarantees exactness. -/
theorem cfl_uniformDemand_kAdapt {numLoc numCust n_ξ d : ℕ}
    (inst : CapFacilityInstance numLoc numCust n_ξ) (hJ : 1 ≤ numCust)
    (hd : ∀ j : Fin numCust, inst.demand j = d) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (ht_cont : ∀ i j, ContinuousOn (inst.transCost i j) U)
    (ht_conc : ∀ i j, ConcaveOn ℝ U (inst.transCost i j)) {k : ℕ}
    (hk : 3 * (2 ^ inst.maxOpen * (n_ξ + 1)) * (numCust ^ inst.maxOpen * d ^ inst.maxOpen) ≤ k) :
    cflTotalDemand inst = numCust * d ∧
    twoStageConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) =
      kAdaptConstrOptVal (cflX inst) U (fun _ ↦ cflY numLoc numCust)
        (constrObj (cflObj inst) (cflSys inst)) k := by
  have hD : cflTotalDemand inst = numCust * d := by simp [cflTotalDemand, hd]
  have hd_pos : 1 ≤ d := hd ⟨0, hJ⟩ ▸ inst.demand_pos ⟨0, hJ⟩
  have hD1 : cflTotalDemand inst + 1 ≤ 2 * (numCust * d) := by rw [hD]; nlinarith
  refine ⟨hD, cfl_twoStage_eq_kAdapt inst hU_ne hU_comp hU_conv ht_cont ht_conc ?_⟩
  calc 3 * (cflTotalDemand inst + 1) ^ (min inst.maxOpen n_ξ) * (n_ξ + 1)
      ≤ 3 * (cflTotalDemand inst + 1) ^ inst.maxOpen * (n_ξ + 1) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (Nat.succ_pos _) (min_le_left _ _)))
    _ ≤ 3 * (2 * (numCust * d)) ^ inst.maxOpen * (n_ξ + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hD1 _))
    _ ≤ k := by simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hk

end CapacitatedFacilityLocation

end Papers.arxiv_2409_12630
