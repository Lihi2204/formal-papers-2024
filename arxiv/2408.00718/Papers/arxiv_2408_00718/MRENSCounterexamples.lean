module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner,
"A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP",
arXiv:2408.00718 (2024-08-01), https://arxiv.org/abs/2408.00718.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_00718.MRENSComparison

/-!
# Counterexamples to Unqualified MRENS Relaxation Claim

Machine-checked counterexamples refuting the unqualified statement in Section 2.1, line 151 of
Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner, *A Multi-Reference Relaxation
Enforced Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`, 2024-08-01) that the MRENS
sub-MILP is always a relaxation of the RENS sub-MILP for general bounded integer variables.

## Main declarations

- `mrensNotRelaxationExample`, `mrensNotRelaxationExample_counterexample`: `Fin 3 × Fin 2`
  mixed-integer linear program where `x₀ = (1/5, 9/5)` is the unique LP optimum and
  `x₁ = (6/5, 4/5)` is the unique minimizer of a valid-cut Lagrangian-perturbed LP objective, yet
  the RENS-optimal solution `(0, 3)` is excluded from `mrensFeasibleSet ![x₀, x₁]`, causing MRENS
  to attain a strictly worse objective `4 > 3`.
- `mrensEmptyWhileRENSNonemptyExample`, `mrensEmptyWhileRENSNonemptyExample_counterexample`:
  `Fin 3 × Fin 2` pure-integer linear program where RENS around the unique LP optimum
  `(1/5, 23/10)` is nonempty, yet MRENS around `![(1/5, 23/10), (6/5, 13/10)]` is empty.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Section 2.1 (`\label{eq:milp-mrens}`, line 151).

## Formalization Notes

Statement discrepancy at `paper.tex`, Section 2.1, line 151
(`arXiv:2408.00718`, 2024-08-01): when some integer coordinate `j ∈ P.intVars` has reference spread
`refMax refs j - refMin refs j ≥ 1`, the MRENS interval `[⌈refMin refs j⌉, ⌊refMax refs j⌋]`
need not contain `[⌊refs i₀ j⌋, ⌈refs i₀ j⌉]`. See `README.md#formalization-notes` §1.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-- A `Fin 3 × Fin 2` mixed-integer linear program (`intVars = {0}`, `0 ≤ x ≤ (2, 3)`) refuting
the unqualified relaxation claim for MRENS: minimize `3 x₀ + x₁` subject to `x₀ + x₁ ≥ 2`,
`6 x₀ + x₁ ≥ 3`, and `-2 x₀ - x₁ ≥ -16/5`. -/
noncomputable def mrensNotRelaxationExample : MILPInstance (Fin 3) (Fin 2) where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 0 => 6
    | 1, 1 => 1
    | 2, 0 => -2
    | 2, 1 => -1
  b := ![2, 3, -16 / 5]
  c := ![3, 1]
  l := 0
  u := ![2, 3]
  intVars := {0}

lemma mrensNotRelaxationExample_def :
    mrensNotRelaxationExample =
      { A := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => 1
          | 0, 1 => 1
          | 1, 0 => 6
          | 1, 1 => 1
          | 2, 0 => -2
          | 2, 1 => -1
        b := ![2, 3, -16 / 5]
        c := ![3, 1]
        l := 0
        u := ![2, 3]
        intVars := {0} } := rfl

private lemma mrensNotRelaxationExample_A_mulVec_zero (x : Fin 2 → ℝ) :
    (mrensNotRelaxationExample.A *ᵥ x) 0 = x 0 + x 1 := by
  simp only [mrensNotRelaxationExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]
  norm_num

private lemma mrensNotRelaxationExample_A_mulVec_one (x : Fin 2 → ℝ) :
    (mrensNotRelaxationExample.A *ᵥ x) 1 = 6 * x 0 + x 1 := by
  simp only [mrensNotRelaxationExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]
  norm_num

private lemma mrensNotRelaxationExample_A_mulVec_two (x : Fin 2 → ℝ) :
    (mrensNotRelaxationExample.A *ᵥ x) 2 = -2 * x 0 - x 1 := by
  simp only [mrensNotRelaxationExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]
  norm_num
  ring

@[simp, grind =]
lemma mrensNotRelaxationExample_intVars : mrensNotRelaxationExample.intVars = {0} :=
  rfl

/-- Objective evaluation for `mrensNotRelaxationExample`. -/
lemma mrensNotRelaxationExample_obj (x : Fin 2 → ℝ) :
    mrensNotRelaxationExample.obj x = 3 * x 0 + x 1 := by
  simp only [mrensNotRelaxationExample, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Characterization of LP feasibility for `mrensNotRelaxationExample`. -/
lemma mrensNotRelaxationExample_isLPFeasible_iff (x : Fin 2 → ℝ) :
    mrensNotRelaxationExample.IsLPFeasible x ↔
      (2 ≤ x 0 + x 1 ∧ 3 ≤ 6 * x 0 + x 1 ∧ -16 / 5 ≤ -2 * x 0 - x 1) ∧
        (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 3) := by
  rw [MILPInstance.isLPFeasible_iff, Pi.le_def, Pi.le_def, Pi.le_def, Fin.forall_fin_succ,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [mrensNotRelaxationExample_A_mulVec_zero, mrensNotRelaxationExample_A_mulVec_one,
    mrensNotRelaxationExample_A_mulVec_two]
  dsimp [mrensNotRelaxationExample]
  norm_num
  tauto

private lemma mrensNotRelaxationExample_isLPOptimal :
    let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
    mrensNotRelaxationExample.IsLPOptimal x₀ ∧
      ∀ y, mrensNotRelaxationExample.IsLPOptimal y → y = x₀ := by
  let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
  have hx0LP : mrensNotRelaxationExample.IsLPFeasible x₀ :=
    (mrensNotRelaxationExample_isLPFeasible_iff x₀).mpr (by dsimp [x₀]; norm_num)
  have hx0Opt : mrensNotRelaxationExample.IsLPOptimal x₀ := by
    refine MILPInstance.isLPOptimal_iff.mpr ⟨hx0LP, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
    rw [mrensNotRelaxationExample_obj, mrensNotRelaxationExample_obj]
    dsimp [x₀]
    linarith [hyLP.1.1, hyLP.1.2.1]
  refine ⟨hx0Opt, fun y hyOpt ↦ ?_⟩
  have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp hyOpt.isLPFeasible
  have hyLe : mrensNotRelaxationExample.obj y ≤ mrensNotRelaxationExample.obj x₀ :=
    hyOpt.obj_le hx0LP
  rw [mrensNotRelaxationExample_obj, mrensNotRelaxationExample_obj] at hyLe
  dsimp [x₀] at hyLe
  have hy0 : y 0 = 1 / 5 := by linarith [hyLP.1.1, hyLP.1.2.1]
  have hy1 : y 1 = 9 / 5 := by linarith [hyLP.1.1, hyLP.1.2.1]
  ext j
  fin_cases j <;> [simpa [x₀] using hy0; simpa [x₀] using hy1]

private lemma mrensNotRelaxationExample_isRENSOptimal :
    let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
    let xRENS : Fin 2 → ℝ := ![0, 3]
    mrensNotRelaxationExample.IsRENSFeasible x₀ xRENS ∧
      mrensNotRelaxationExample.IsRENSOptimal x₀ xRENS := by
  let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
  let xRENS : Fin 2 → ℝ := ![0, 3]
  have hfl0 : ⌊x₀ 0⌋ = 0 := Int.floor_eq_zero_iff.mpr (by dsimp [x₀]; norm_num)
  have hce0 : ⌈x₀ 0⌉ = 1 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hxRENSFeas : mrensNotRelaxationExample.IsRENSFeasible x₀ xRENS := by
    refine MILPInstance.isRENSFeasible_iff.mpr
      ⟨⟨(mrensNotRelaxationExample_isLPFeasible_iff xRENS).mpr (by dsimp [xRENS]; norm_num),
        fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
    · simp only [mrensNotRelaxationExample, Finset.mem_coe, Finset.mem_singleton] at hj
      subst hj
      exact ⟨0, by simp [xRENS]⟩
    · simp only [mrensNotRelaxationExample, Finset.mem_singleton] at hj
      subst hj
      rw [hfl0, hce0]
      dsimp [xRENS]
      norm_num
  refine ⟨hxRENSFeas,
    MILPInstance.isRENSOptimal_iff.mpr ⟨hxRENSFeas, isMinOn_iff.mpr fun y hy ↦ ?_⟩⟩
  have hyR := MILPInstance.mem_rensFeasibleSet_iff.mp hy
  have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp hyR.isLPFeasible
  obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hyR.isFeasible.mem_mixedIntPoints 0
    (by simp [mrensNotRelaxationExample])
  have hzL : 0 ≤ z := by
    have h := hyR.floor_le (j := 0) (by simp [mrensNotRelaxationExample])
    rw [hfl0, ← hz] at h
    exact_mod_cast h
  rw [mrensNotRelaxationExample_obj, mrensNotRelaxationExample_obj]
  dsimp [xRENS]
  rcases eq_or_lt_of_le hzL with rfl | hzPos
  · have hy0 : y 0 = 0 := by simpa using hz.symm
    linarith [hyLP.1.2.1]
  · have hy0 : 1 ≤ y 0 := by rw [← hz]; exact_mod_cast (hzPos : (1 : ℤ) ≤ z)
    linarith [hyLP.1.1]

/-- Counterexample showing that MRENS need not be a relaxation of RENS even when `x₀` is the
unique LP-optimal solution and `x₁` is the unique minimizer of a valid-cut Lagrangian-perturbed LP
objective `![-3, -1]` (the linear part of `cᵀ x + 2 (3 - (3 x₀ + x₁))`):
- `x₀ = (1/5, 9/5)` is the unique LP optimum and is fractional at `0 ∈ intVars`;
- `x₁ = (6/5, 4/5)` is LP-feasible and is the unique minimizer of `![-3, -1] ⬝ᵥ y` over
  `lpFeasibleSet`;
- `xRENS = (0, 3)` is RENS-optimal around `x₀` with objective `3`, yet `xRENS` is excluded from
  `mrensFeasibleSet ![x₀, x₁]`;
- every MRENS-feasible point has objective at least `4`, attained at `xMRENS = (1, 1)`. -/
theorem mrensNotRelaxationExample_counterexample :
    let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
    let x₁ : Fin 2 → ℝ := ![6 / 5, 4 / 5]
    let xRENS : Fin 2 → ℝ := ![0, 3]
    let xMRENS : Fin 2 → ℝ := ![1, 1]
    let refs : Fin 2 → Fin 2 → ℝ := ![x₀, x₁]
    let cLag : Fin 2 → ℝ := ![-3, -1]
    mrensNotRelaxationExample.IsLPOptimal x₀ ∧
      (∀ y, mrensNotRelaxationExample.IsLPOptimal y → y = x₀) ∧
      ¬ IsIntegralAt x₀ 0 ∧
      mrensNotRelaxationExample.IsLPFeasible x₁ ∧
      IsMinOn (fun y ↦ cLag ⬝ᵥ y) mrensNotRelaxationExample.lpFeasibleSet x₁ ∧
      (∀ y ∈ mrensNotRelaxationExample.lpFeasibleSet,
        IsMinOn (fun z ↦ cLag ⬝ᵥ z) mrensNotRelaxationExample.lpFeasibleSet y → y = x₁) ∧
      mrensNotRelaxationExample.IsRENSOptimal x₀ xRENS ∧
      mrensNotRelaxationExample.obj xRENS = 3 ∧
      xRENS ∉ mrensNotRelaxationExample.mrensFeasibleSet refs ∧
      ¬ (mrensNotRelaxationExample.rensFeasibleSet x₀ ⊆
        mrensNotRelaxationExample.mrensFeasibleSet refs) ∧
      (∀ y ∈ mrensNotRelaxationExample.mrensFeasibleSet refs,
        4 ≤ mrensNotRelaxationExample.obj y) ∧
      mrensNotRelaxationExample.IsMRENSOptimal refs xMRENS ∧
      mrensNotRelaxationExample.obj xMRENS = 4 ∧
      mrensNotRelaxationExample.obj xRENS < mrensNotRelaxationExample.obj xMRENS := by
  let x₀ : Fin 2 → ℝ := ![1 / 5, 9 / 5]
  let x₁ : Fin 2 → ℝ := ![6 / 5, 4 / 5]
  let xRENS : Fin 2 → ℝ := ![0, 3]
  let xMRENS : Fin 2 → ℝ := ![1, 1]
  let refs : Fin 2 → Fin 2 → ℝ := ![x₀, x₁]
  let cLag : Fin 2 → ℝ := ![-3, -1]
  obtain ⟨hx0Opt, hx0Unique⟩ := mrensNotRelaxationExample_isLPOptimal
  obtain ⟨hxRENSFeas, hxRENSOpt⟩ := mrensNotRelaxationExample_isRENSOptimal
  have hx0Frac : ¬ IsIntegralAt x₀ 0 := by
    intro ⟨z, hz⟩
    have hz' : (z : ℝ) = 1 / 5 := by simpa [x₀] using hz
    have hmul : ((5 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 5 * z = 1 := Int.cast_injective hmul
    omega
  have hx1LP : mrensNotRelaxationExample.IsLPFeasible x₁ :=
    (mrensNotRelaxationExample_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num)
  have hcLagDot : ∀ y : Fin 2 → ℝ, cLag ⬝ᵥ y = -3 * y 0 - y 1 := fun y ↦ by
    simp only [cLag, dotProduct, Fin.sum_univ_two]
    norm_num
    ring
  have hx1LagMin : IsMinOn (fun y ↦ cLag ⬝ᵥ y) mrensNotRelaxationExample.lpFeasibleSet x₁ := by
    rw [isMinOn_iff]
    intro y hy
    have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
    rw [hcLagDot y, hcLagDot x₁]
    dsimp [x₁]
    linarith [hyLP.1.1, hyLP.1.2.2]
  have hx1LagUnique : ∀ y ∈ mrensNotRelaxationExample.lpFeasibleSet,
      IsMinOn (fun z ↦ cLag ⬝ᵥ z) mrensNotRelaxationExample.lpFeasibleSet y → y = x₁ := by
    intro y hyMem hyMin
    have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hyMem)
    have hyLe : cLag ⬝ᵥ y ≤ cLag ⬝ᵥ x₁ :=
      hyMin (MILPInstance.mem_lpFeasibleSet_iff.mpr hx1LP)
    rw [hcLagDot y, hcLagDot x₁] at hyLe
    dsimp [x₁] at hyLe
    have hy0 : y 0 = 6 / 5 := by linarith [hyLP.1.1, hyLP.1.2.2]
    have hy1 : y 1 = 4 / 5 := by linarith [hyLP.1.1, hyLP.1.2.2]
    ext j
    fin_cases j <;> [simpa [x₁] using hy0; simpa [x₁] using hy1]
  have hxRENSObj : mrensNotRelaxationExample.obj xRENS = 3 := by
    rw [mrensNotRelaxationExample_obj]; dsimp [xRENS]; norm_num
  have hB0 := mrensIntBounds_pair_ge_one (x₀ := x₀) (x₁ := x₁) (j := 0)
    (by dsimp [x₀, x₁]; norm_num)
  have hB0L : mrensIntLower refs 0 = 1 := by
    rw [hB0.1]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB0U : mrensIntUpper refs 0 = 1 := by
    rw [hB0.2]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hxRENSNotMRENS : xRENS ∉ mrensNotRelaxationExample.mrensFeasibleSet refs := by
    intro hy
    have h0 := (MILPInstance.mem_mrensFeasibleSet_iff.mp hy).lower_le (j := 0)
      (by simp [mrensNotRelaxationExample])
    rw [hB0L] at h0
    dsimp [xRENS] at h0
    norm_num at h0
  have hNotSub : ¬ (mrensNotRelaxationExample.rensFeasibleSet x₀ ⊆
      mrensNotRelaxationExample.mrensFeasibleSet refs) :=
    fun hsub ↦ hxRENSNotMRENS (hsub (MILPInstance.mem_rensFeasibleSet_iff.mpr hxRENSFeas))
  have hMRENSObjGe : ∀ y ∈ mrensNotRelaxationExample.mrensFeasibleSet refs,
      4 ≤ mrensNotRelaxationExample.obj y := by
    intro y hy
    have hyM := MILPInstance.mem_mrensFeasibleSet_iff.mp hy
    have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp hyM.isLPFeasible
    have hy0L := hyM.lower_le (j := 0) (by simp [mrensNotRelaxationExample])
    rw [hB0L] at hy0L
    rw [mrensNotRelaxationExample_obj]
    norm_num at hy0L
    linarith [hyLP.1.1]
  have hxMRENSFeas : mrensNotRelaxationExample.IsMRENSFeasible refs xMRENS := by
    refine MILPInstance.isMRENSFeasible_iff.mpr
      ⟨⟨(mrensNotRelaxationExample_isLPFeasible_iff xMRENS).mpr (by dsimp [xMRENS]; norm_num),
        fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
    · simp only [mrensNotRelaxationExample, Finset.mem_coe, Finset.mem_singleton] at hj
      subst hj
      exact ⟨1, by simp [xMRENS]⟩
    · simp only [mrensNotRelaxationExample, Finset.mem_singleton] at hj
      subst hj
      simp [hB0L, hB0U, xMRENS]
  have hxMRENSObj : mrensNotRelaxationExample.obj xMRENS = 4 := by
    rw [mrensNotRelaxationExample_obj]; dsimp [xMRENS]; norm_num
  have hxMRENSOpt : mrensNotRelaxationExample.IsMRENSOptimal refs xMRENS :=
    MILPInstance.isMRENSOptimal_iff.mpr ⟨hxMRENSFeas, isMinOn_iff.mpr fun y hy ↦ by
      linarith [hMRENSObjGe y hy]⟩
  exact ⟨hx0Opt, hx0Unique, hx0Frac, hx1LP, hx1LagMin, hx1LagUnique, hxRENSOpt, hxRENSObj,
    hxRENSNotMRENS, hNotSub, hMRENSObjGe, hxMRENSOpt, hxMRENSObj, by linarith⟩

/-- A `Fin 3 × Fin 2` pure-integer linear program (`0 ≤ x ≤ (2, 3)`) refuting the unqualified
relaxation claim for MRENS in an even stronger form: minimize `5 x₀ + 2 x₁` subject to
`2 x₀ + 2 x₁ ≥ 5`, `7 x₀ + 2 x₁ ≥ 6`, and `-5 x₀ - 2 x₁ ≥ -43/5`. -/
noncomputable def mrensEmptyWhileRENSNonemptyExample : MILPInstance (Fin 3) (Fin 2) where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 2
    | 0, 1 => 2
    | 1, 0 => 7
    | 1, 1 => 2
    | 2, 0 => -5
    | 2, 1 => -2
  b := ![5, 6, -43 / 5]
  c := ![5, 2]
  l := 0
  u := ![2, 3]
  intVars := Finset.univ

lemma mrensEmptyWhileRENSNonemptyExample_def :
    mrensEmptyWhileRENSNonemptyExample =
      { A := Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => 2
          | 0, 1 => 2
          | 1, 0 => 7
          | 1, 1 => 2
          | 2, 0 => -5
          | 2, 1 => -2
        b := ![5, 6, -43 / 5]
        c := ![5, 2]
        l := 0
        u := ![2, 3]
        intVars := Finset.univ } := rfl

private lemma mrensEmptyWhileRENSNonemptyExample_A_mulVec_zero (x : Fin 2 → ℝ) :
    (mrensEmptyWhileRENSNonemptyExample.A *ᵥ x) 0 = 2 * x 0 + 2 * x 1 := by
  simp only [mrensEmptyWhileRENSNonemptyExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]

private lemma mrensEmptyWhileRENSNonemptyExample_A_mulVec_one (x : Fin 2 → ℝ) :
    (mrensEmptyWhileRENSNonemptyExample.A *ᵥ x) 1 = 7 * x 0 + 2 * x 1 := by
  simp only [mrensEmptyWhileRENSNonemptyExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]

private lemma mrensEmptyWhileRENSNonemptyExample_A_mulVec_two (x : Fin 2 → ℝ) :
    (mrensEmptyWhileRENSNonemptyExample.A *ᵥ x) 2 = -5 * x 0 - 2 * x 1 := by
  simp only [mrensEmptyWhileRENSNonemptyExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]
  norm_num
  ring

private lemma mrensEmptyWhileRENSNonemptyExample_obj (x : Fin 2 → ℝ) :
    mrensEmptyWhileRENSNonemptyExample.obj x = 5 * x 0 + 2 * x 1 := by
  simp only [mrensEmptyWhileRENSNonemptyExample, MILPInstance.obj_apply, dotProduct,
    Fin.sum_univ_two]
  norm_num

private lemma mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff (x : Fin 2 → ℝ) :
    mrensEmptyWhileRENSNonemptyExample.IsLPFeasible x ↔
      (5 ≤ 2 * x 0 + 2 * x 1 ∧ 6 ≤ 7 * x 0 + 2 * x 1 ∧ -43 / 5 ≤ -5 * x 0 - 2 * x 1) ∧
        (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 3) := by
  rw [MILPInstance.isLPFeasible_iff, Pi.le_def, Pi.le_def, Pi.le_def, Fin.forall_fin_succ,
    Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  dsimp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [mrensEmptyWhileRENSNonemptyExample_A_mulVec_zero,
    mrensEmptyWhileRENSNonemptyExample_A_mulVec_one,
    mrensEmptyWhileRENSNonemptyExample_A_mulVec_two]
  dsimp [mrensEmptyWhileRENSNonemptyExample]
  norm_num
  tauto

/-- Counterexample showing that MRENS can produce an empty sub-MILP even when RENS is nonempty:
on `mrensEmptyWhileRENSNonemptyExample`, `x₀ = (1/5, 23/10)` is the unique LP-optimal solution,
`x₁ = (6/5, 13/10)` is LP-feasible, `(0, 3)` is RENS-feasible around `x₀` (so RENS is nonempty),
yet `mrensFeasibleSet ![x₀, x₁] = ∅`. -/
theorem mrensEmptyWhileRENSNonemptyExample_counterexample :
    let x₀ : Fin 2 → ℝ := ![1 / 5, 23 / 10]
    let x₁ : Fin 2 → ℝ := ![6 / 5, 13 / 10]
    let xRENS : Fin 2 → ℝ := ![0, 3]
    let refs : Fin 2 → Fin 2 → ℝ := ![x₀, x₁]
    mrensEmptyWhileRENSNonemptyExample.IsLPOptimal x₀ ∧
      (∀ y, mrensEmptyWhileRENSNonemptyExample.IsLPOptimal y → y = x₀) ∧
      mrensEmptyWhileRENSNonemptyExample.IsLPFeasible x₁ ∧
      xRENS ∈ mrensEmptyWhileRENSNonemptyExample.rensFeasibleSet x₀ ∧
      mrensEmptyWhileRENSNonemptyExample.rensFeasibleSet x₀ ≠ ∅ ∧
      mrensEmptyWhileRENSNonemptyExample.mrensFeasibleSet refs = ∅ := by
  let x₀ : Fin 2 → ℝ := ![1 / 5, 23 / 10]
  let x₁ : Fin 2 → ℝ := ![6 / 5, 13 / 10]
  let xRENS : Fin 2 → ℝ := ![0, 3]
  let refs : Fin 2 → Fin 2 → ℝ := ![x₀, x₁]
  have hx0LP : mrensEmptyWhileRENSNonemptyExample.IsLPFeasible x₀ :=
    (mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff x₀).mpr (by dsimp [x₀]; norm_num)
  have hx0Opt : mrensEmptyWhileRENSNonemptyExample.IsLPOptimal x₀ := by
    refine MILPInstance.isLPOptimal_iff.mpr ⟨hx0LP, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hyLP := (mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
    rw [mrensEmptyWhileRENSNonemptyExample_obj, mrensEmptyWhileRENSNonemptyExample_obj]
    dsimp [x₀]
    linarith [hyLP.1.1, hyLP.1.2.1]
  have hx0Unique : ∀ y, mrensEmptyWhileRENSNonemptyExample.IsLPOptimal y → y = x₀ := by
    intro y hyOpt
    have hyLP := (mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff y).mp hyOpt.isLPFeasible
    have hyLe : mrensEmptyWhileRENSNonemptyExample.obj y ≤
        mrensEmptyWhileRENSNonemptyExample.obj x₀ := hyOpt.obj_le hx0LP
    rw [mrensEmptyWhileRENSNonemptyExample_obj, mrensEmptyWhileRENSNonemptyExample_obj] at hyLe
    dsimp [x₀] at hyLe
    have hy0 : y 0 = 1 / 5 := by linarith [hyLP.1.1, hyLP.1.2.1]
    have hy1 : y 1 = 23 / 10 := by linarith [hyLP.1.1, hyLP.1.2.1]
    ext j
    fin_cases j
    · simpa [x₀] using hy0
    · simpa [x₀] using hy1
  have hx1LP : mrensEmptyWhileRENSNonemptyExample.IsLPFeasible x₁ :=
    (mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num)
  have hfl0 : ⌊x₀ 0⌋ = 0 := Int.floor_eq_zero_iff.mpr (by dsimp [x₀]; norm_num)
  have hce0 : ⌈x₀ 0⌉ = 1 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hfl1 : ⌊x₀ 1⌋ = 2 := Int.floor_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hce1 : ⌈x₀ 1⌉ = 3 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hxRENS : xRENS ∈ mrensEmptyWhileRENSNonemptyExample.rensFeasibleSet x₀ := by
    refine MILPInstance.mem_rensFeasibleSet_iff.mpr
      ⟨⟨(mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff xRENS).mpr
        (by dsimp [xRENS]; norm_num), fun j _ ↦ ?_⟩, fun j _ ↦ ?_⟩
    · fin_cases j <;> [exact ⟨0, by simp [xRENS]⟩; exact ⟨3, by simp [xRENS]⟩]
    · fin_cases j
      · change (⌊x₀ 0⌋ : ℝ) ≤ xRENS 0 ∧ xRENS 0 ≤ (⌈x₀ 0⌉ : ℝ)
        rw [hfl0, hce0]; dsimp [xRENS]; norm_num
      · change (⌊x₀ 1⌋ : ℝ) ≤ xRENS 1 ∧ xRENS 1 ≤ (⌈x₀ 1⌉ : ℝ)
        rw [hfl1, hce1]; dsimp [xRENS]; norm_num
  have hRENSNe : mrensEmptyWhileRENSNonemptyExample.rensFeasibleSet x₀ ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨xRENS, hxRENS⟩
  have hB0 := mrensIntBounds_pair_ge_one (x₀ := x₀) (x₁ := x₁) (j := 0)
    (by dsimp [x₀, x₁]; norm_num)
  have hB1 := mrensIntBounds_pair_ge_one (x₀ := x₀) (x₁ := x₁) (j := 1)
    (by dsimp [x₀, x₁]; norm_num)
  have hB0L : mrensIntLower refs 0 = 1 := by
    rw [hB0.1]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB0U : mrensIntUpper refs 0 = 1 := by
    rw [hB0.2]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB1L : mrensIntLower refs 1 = 2 := by
    rw [hB1.1]; exact Int.ceil_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hB1U : mrensIntUpper refs 1 = 2 := by
    rw [hB1.2]; exact Int.floor_eq_iff.mpr (by dsimp [x₀, x₁]; norm_num)
  have hMRENSEmpty : mrensEmptyWhileRENSNonemptyExample.mrensFeasibleSet refs = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hyM := MILPInstance.mem_mrensFeasibleSet_iff.mp hy
    have hy0L := hyM.lower_le (j := 0) (by simp [mrensEmptyWhileRENSNonemptyExample])
    have hy0U := hyM.le_upper (j := 0) (by simp [mrensEmptyWhileRENSNonemptyExample])
    have hy1L := hyM.lower_le (j := 1) (by simp [mrensEmptyWhileRENSNonemptyExample])
    have hy1U := hyM.le_upper (j := 1) (by simp [mrensEmptyWhileRENSNonemptyExample])
    rw [hB0L] at hy0L
    rw [hB0U] at hy0U
    rw [hB1L] at hy1L
    rw [hB1U] at hy1U
    have hyLP := (mrensEmptyWhileRENSNonemptyExample_isLPFeasible_iff y).mp hyM.isLPFeasible
    norm_num at hy0L hy0U hy1L hy1U
    linarith [hyLP.1.2.2]
  exact ⟨hx0Opt, hx0Unique, hx1LP, hxRENS, hRENSNe, hMRENSEmpty⟩

end Papers.arxiv_2408_00718
