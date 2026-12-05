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

public import Papers.arxiv_2408_00718.Lagromory
public import Papers.arxiv_2408_00718.MRENSCounterexamples

/-!
# Concrete Lagromory Runs and GMI-Cut Counterexample Witnesses

Concrete instantiations of `LagromoryRun` and `gmiRowCut` from Subsection 2.2 of Suresh Bolusani,
Gioni Mexi, Mathieu Besançon, and Mark Turner, *A Multi-Reference Relaxation Enforced
Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`, 2024-08-01), including a 2-step run
reaching global optimality on `pureBinaryExample` and exact Lagromory / GMI-cut runs witnessing the
failure of the unqualified general-integer relaxation claim in Section 2.1, line 151.

## Main declarations

- `pureBinaryCut0`, `pureBinaryCut1`, `pureBinaryLagromoryRun`,
  `pureBinaryLagromoryRun_witness`: valid 2-step Lagromory run on `pureBinaryExample` moving from
  `(1, 1/2, 0)` through `(0, 1, 1/2)` to the MILP-optimal integral iterate `(1, 1, 0)`.
- `lagromoryMixedIntCut`, `lagromoryMixedIntRun`,
  `mrensNotRelaxationExample_lagromory_witness`: valid 1-step Lagromory run on
  `mrensNotRelaxationExample` generating `(1/5, 9/5)` and `(6/5, 4/5)` where MRENS fails to relax
  RENS.
- `gmiNotRelaxationExample`, `gmiNotRelaxationCut`, `gmiNotRelaxationRun`,
  `gmiNotRelaxationExample_witness`: valid 1-step Lagromory run using an exact simplex-tableau
  GMI cut on a pure-integer MILP where RENS attains `15` at `(0, 3)` while MRENS excludes `(0, 3)`
  and attains `16 > 15` at `(1, 2)`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Subsection 2.2 (`\label{sec:sol-gen}`, lines 154–169) and Section 2.1 (line 151).

## Formalization Notes

`mrensNotRelaxationExample_lagromory_witness` and `gmiNotRelaxationExample_witness` witness
Section 2.1, line 151 along valid Lagromory runs (see `README.md#formalization-notes` §1).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma lagromoryStep_one_isValid {m n : Type*} [Fintype n] {P : MILPInstance m n}
    {c₀ : LinearCut n} {l₀ : ℝ} {sol : n → ℝ} (hLP : P.IsLPFeasible sol)
    (hCut : c₀.IsValidFor P) (hLam : 0 ≤ l₀)
    (hMin : ∀ y ∈ P.lpFeasibleSet,
      P.obj sol + l₀ * (c₀.rhs - c₀.normal ⬝ᵥ sol) ≤ P.obj y + l₀ * (c₀.rhs - c₀.normal ⬝ᵥ y)) :
    LagromoryStep.IsValid { numCuts := 1, cuts := fun _ ↦ c₀, lam := fun _ ↦ l₀, sol := sol } P :=
  ⟨hLP, fun _ ↦ hCut, fun _ ↦ hLam, isMinOn_iff.mpr fun y hy ↦
    by simpa [lagrangianObj_apply, Fin.sum_univ_one] using hMin y hy⟩

private lemma lagromoryStep_two_isValid {m n : Type*} [Fintype n] {P : MILPInstance m n}
    {c₀ c₁ : LinearCut n} {l₀ l₁ : ℝ} {sol : n → ℝ} (hLP : P.IsLPFeasible sol)
    (hCut₀ : c₀.IsValidFor P) (hCut₁ : c₁.IsValidFor P) (hLam₀ : 0 ≤ l₀) (hLam₁ : 0 ≤ l₁)
    (hMin : ∀ y ∈ P.lpFeasibleSet,
      P.obj sol + (l₀ * (c₀.rhs - c₀.normal ⬝ᵥ sol) + l₁ * (c₁.rhs - c₁.normal ⬝ᵥ sol)) ≤
        P.obj y + (l₀ * (c₀.rhs - c₀.normal ⬝ᵥ y) + l₁ * (c₁.rhs - c₁.normal ⬝ᵥ y))) :
    LagromoryStep.IsValid
      { numCuts := 2, cuts := fun s ↦ if s = 0 then c₀ else c₁,
        lam := fun s ↦ if s = 0 then l₀ else l₁, sol := sol } P := by
  refine ⟨hLP, fun s ↦ ?_, fun s ↦ ?_, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  · fin_cases s <;> [exact hCut₀; exact hCut₁]
  · fin_cases s <;> [exact hLam₀; exact hLam₁]
  · simpa [lagrangianObj_apply, Fin.sum_univ_two] using hMin y hy

private lemma pureBinaryExample_b_val (i : Fin 2) :
    pureBinaryExample.b i = if i = 0 then 3 else -2 := rfl
private lemma pureBinaryExample_obj_val (x : Fin 3 → ℝ) :
    pureBinaryExample.obj x = 3 * x 0 + 4 * x 1 + 5 * x 2 := by
  have hc : pureBinaryExample.c = fun j ↦ match j with | 0 => 3 | 1 => 4 | 2 => 5 := rfl
  rw [MILPInstance.obj_apply, hc]; simp [dotProduct, Fin.sum_univ_three]
private lemma pureBinaryExample_A_mulVec_zero (x : Fin 3 → ℝ) :
    (pureBinaryExample.A *ᵥ x) 0 = 2 * x 0 + 2 * x 1 + 2 * x 2 := by
  have hA : ∀ i j, pureBinaryExample.A i j = if i = 0 then 2 else -1 := fun _ _ ↦ rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA]; norm_num
private lemma pureBinaryExample_A_mulVec_one (x : Fin 3 → ℝ) :
    (pureBinaryExample.A *ᵥ x) 1 = -x 0 - x 1 - x 2 := by
  have hA : ∀ i j, pureBinaryExample.A i j = if i = 0 then 2 else -1 := fun _ _ ↦ rfl
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hA]; norm_num; ring

/-- Valid Chvátal–Gomory / implied cut `x₁ + x₂ ≥ 1` on `pureBinaryExample`. -/
def pureBinaryCut0 : LinearCut (Fin 3) where
  normal := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1; rhs := 1
/-- Valid Chvátal–Gomory cut `x₀ + x₁ + x₂ ≥ 2` on `pureBinaryExample`. -/
def pureBinaryCut1 : LinearCut (Fin 3) where normal := fun _ ↦ 1; rhs := 2

private lemma pureBinaryExample_sum_ge_two {x : Fin 3 → ℝ}
    (hx : x ∈ pureBinaryExample.feasibleSet) : 2 ≤ x 0 + x 1 + x 2 := by
  obtain ⟨hPure, _, _, _, _, _⟩ := pureBinaryExample_nondegenerate
  have hmem := hx; rw [MILPInstance.isPureBinary_feasibleSet_eq hPure] at hmem
  have hcov : 3 ≤ 2 * x 0 + 2 * x 1 + 2 * x 2 := by
    have h0 := (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible.b_le_mulVec 0
    rw [pureBinaryExample_A_mulVec_zero, pureBinaryExample_b_val] at h0; simpa using h0
  have h0 := (Optimization.isBinary_iff (x 0)).mp (hmem.2 0)
  have h1 := (Optimization.isBinary_iff (x 1)).mp (hmem.2 1)
  have h2 := (Optimization.isBinary_iff (x 2)).mp (hmem.2 2)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

private lemma pureBinaryCut0_isValid : pureBinaryCut0.IsValidFor pureBinaryExample := by
  intro x hx; have hsum := pureBinaryExample_sum_ge_two hx
  obtain ⟨hPure, _, _, _, _, _⟩ := pureBinaryExample_nondegenerate
  have hx0 : x 0 ≤ 1 := by
    simpa [hPure.u_eq] using (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible.le_upper 0
  simp only [pureBinaryCut0, dotProduct, Fin.sum_univ_three]; linarith

private lemma pureBinaryCut1_isValid : pureBinaryCut1.IsValidFor pureBinaryExample := fun x hx ↦ by
  simp only [pureBinaryCut1, dotProduct, Fin.sum_univ_three]
  linarith [pureBinaryExample_sum_ge_two hx]

/-- Non-degenerate 2-step Lagromory run on `pureBinaryExample` starting at `(1, 1/2, 0)`, visiting
the fractional intermediate iterate `(0, 1, 1/2)` after cut `x₁ + x₂ ≥ 1`, and reaching the
MILP-optimal integral iterate `(1, 1, 0)` after dualizing `x₀ + x₁ + x₂ ≥ 2`. -/
noncomputable def pureBinaryLagromoryRun : LagromoryRun (Fin 3) 2 where
  baseSol := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 0
  steps := fun t ↦ if t = 0 then
    { numCuts := 1, cuts := fun _ ↦ pureBinaryCut0, lam := fun _ ↦ 4,
      sol := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1 / 2 }
    else
    { numCuts := 2, cuts := fun s ↦ if s = 0 then pureBinaryCut0 else pureBinaryCut1,
      lam := fun s ↦ if s = 0 then 1 else 5,
      sol := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0 }

/-- `pureBinaryLagromoryRun` is a valid 2-step Lagromory run on `pureBinaryExample` whose cuts
separate intermediate fractional iterates and whose terminal iterate `(1, 1, 0)` is globally
MILP-optimal. -/
theorem pureBinaryLagromoryRun_witness :
    pureBinaryLagromoryRun.IsValid pureBinaryExample ∧
      pureBinaryCut0.Separates (pureBinaryLagromoryRun.iterates 0) ∧
      ¬ IsIntegralAt (pureBinaryLagromoryRun.iterates 1) 2 ∧
      pureBinaryCut1.Separates (pureBinaryLagromoryRun.iterates 1) ∧
      pureBinaryLagromoryRun.iterates 2 ∈ pureBinaryExample.feasibleSet ∧
      pureBinaryExample.IsOptimal (pureBinaryLagromoryRun.iterates 2) ∧
      pureBinaryLagromoryRun.iterates 0 ≠ pureBinaryLagromoryRun.iterates 1 ∧
      pureBinaryLagromoryRun.iterates 1 ≠ pureBinaryLagromoryRun.iterates 2 := by
  obtain ⟨hPure, _, hLPOpt, _, hIPOpt, _⟩ := pureBinaryExample_nondegenerate
  let x1 : Fin 3 → ℝ := fun j ↦ match j with | 0 => 0 | 1 => 1 | 2 => 1 / 2
  let x2 : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  have hx1LP : pureBinaryExample.IsLPFeasible x1 := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> dsimp
      · rw [pureBinaryExample_A_mulVec_zero, pureBinaryExample_b_val]; norm_num [x1]
      · rw [pureBinaryExample_A_mulVec_one, pureBinaryExample_b_val]; norm_num [x1]
    · rw [hPure.l_eq]; fin_cases j <;> norm_num [x1]
    · rw [hPure.u_eq]; fin_cases j <;> norm_num [x1]
  have hStep0 : (pureBinaryLagromoryRun.steps 0).IsValid pureBinaryExample :=
    lagromoryStep_one_isValid hx1LP pureBinaryCut0_isValid (by norm_num) fun y hy ↦ by
      have hyLP := MILPInstance.mem_lpFeasibleSet_iff.mp hy
      have h0 := hyLP.b_le_mulVec 0
      rw [pureBinaryExample_A_mulVec_zero, pureBinaryExample_b_val] at h0
      have hy0 : 0 ≤ y 0 := by simpa [hPure.l_eq] using hyLP.lower_le 0
      have hy1 : y 1 ≤ 1 := by simpa [hPure.u_eq] using hyLP.le_upper 1
      simp only [pureBinaryExample_obj_val, pureBinaryCut0, dotProduct, Fin.sum_univ_three]
      norm_num at h0; linarith
  have hStep1 : (pureBinaryLagromoryRun.steps 1).IsValid pureBinaryExample :=
    lagromoryStep_two_isValid hIPOpt.isLPFeasible pureBinaryCut0_isValid pureBinaryCut1_isValid
      (by norm_num) (by norm_num) fun y hy ↦ by
      have hyLP := MILPInstance.mem_lpFeasibleSet_iff.mp hy
      have h1 := hyLP.b_le_mulVec 1
      rw [pureBinaryExample_A_mulVec_one, pureBinaryExample_b_val] at h1
      have hy0 : y 0 ≤ 1 := by simpa [hPure.u_eq] using hyLP.le_upper 0
      have hy1 : y 1 ≤ 1 := by simpa [hPure.u_eq] using hyLP.le_upper 1
      simp only [pureBinaryExample_obj_val, pureBinaryCut0, pureBinaryCut1, dotProduct,
        Fin.sum_univ_three]; norm_num at h1; linarith
  have hIt1 : pureBinaryLagromoryRun.iterates 1 = x1 := LagromoryRun.iterates_succ _ 0
  have hIt2 : pureBinaryLagromoryRun.iterates 2 = x2 := LagromoryRun.iterates_succ _ 1
  have hSep0 : pureBinaryCut0.Separates (pureBinaryLagromoryRun.iterates 0) := by
    rw [LinearCut.separates_iff]; simp only [LagromoryRun.iterates_zero, pureBinaryLagromoryRun,
      pureBinaryCut0, dotProduct, Fin.sum_univ_three]; norm_num
  have hFrac1 : ¬ IsIntegralAt (pureBinaryLagromoryRun.iterates 1) 2 := by
    rw [hIt1]; rintro ⟨z, hz⟩
    have hz' : (z : ℝ) = 1 / 2 := by simpa [x1] using hz
    have hmul : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 2 * z = 1 := Int.cast_injective hmul; omega
  have hSep1 : pureBinaryCut1.Separates (pureBinaryLagromoryRun.iterates 1) := by
    rw [hIt1, LinearCut.separates_iff]; simp only [pureBinaryCut1, dotProduct, Fin.sum_univ_three,
      x1]; norm_num
  have hNe01 : pureBinaryLagromoryRun.iterates 0 ≠ pureBinaryLagromoryRun.iterates 1 := fun hEq ↦
    by have h0 := congrFun hEq 0; rw [LagromoryRun.iterates_zero, hIt1] at h0
       norm_num [pureBinaryLagromoryRun, x1] at h0
  have hNe12 : pureBinaryLagromoryRun.iterates 1 ≠ pureBinaryLagromoryRun.iterates 2 := fun hEq ↦
    by have h0 := congrFun hEq 0; rw [hIt1, hIt2] at h0; norm_num [x1, x2] at h0
  refine ⟨⟨hLPOpt, fun t ↦ by fin_cases t <;> [exact hStep0; exact hStep1]⟩, hSep0, hFrac1,
    hSep1, hIt2 ▸ MILPInstance.mem_feasibleSet_iff.mpr hIPOpt.isFeasible, hIt2 ▸ hIPOpt,
    hNe01, hNe12⟩

/-- The valid mixed-integer cut `3 x₀ + x₁ ≥ 3` on `mrensNotRelaxationExample`. -/
def lagromoryMixedIntCut : LinearCut (Fin 2) where
  normal := fun j ↦ if j = 0 then 3 else 1; rhs := 3

/-- A 1-step Lagromory run on `mrensNotRelaxationExample` moving from `(1/5, 9/5)` to
`(6/5, 4/5)` by dualizing `3 x₀ + x₁ ≥ 3` with multiplier `2`. -/
noncomputable def lagromoryMixedIntRun : LagromoryRun (Fin 2) 1 where
  baseSol := fun j ↦ if j = 0 then 1 / 5 else 9 / 5
  steps := fun _ ↦
    { numCuts := 1, cuts := fun _ ↦ lagromoryMixedIntCut, lam := fun _ ↦ 2,
      sol := fun j ↦ if j = 0 then 6 / 5 else 4 / 5 }

/-- `lagromoryMixedIntCut` (`3 x₀ + x₁ ≥ 3`) is valid on `mrensNotRelaxationExample` and separates
the LP optimum `(1/5, 9/5)`, and `lagromoryMixedIntRun` is a valid 1-step Lagromory run with
Lagrangian objective `-3 x₀ - x₁ + 6` reaching `(6/5, 4/5)`. -/
theorem mrensNotRelaxationExample_lagromory_witness :
    lagromoryMixedIntCut.IsValidFor mrensNotRelaxationExample ∧
      lagromoryMixedIntCut.Separates (lagromoryMixedIntRun.iterates 0) ∧
      lagromoryMixedIntRun.IsValid mrensNotRelaxationExample ∧
      mrensNotRelaxationExample.feasibleSet.Nonempty ∧
      lagromoryMixedIntRun.iterates 0 ≠ lagromoryMixedIntRun.iterates 1 ∧
      ∀ x : Fin 2 → ℝ,
        lagrangianObj mrensNotRelaxationExample (lagromoryMixedIntRun.steps 0).cuts
          (lagromoryMixedIntRun.steps 0).lam x = -3 * x 0 - x 1 + 6 := by
  have hCutValid : lagromoryMixedIntCut.IsValidFor mrensNotRelaxationExample := by
    intro x hx; have hxFeas := MILPInstance.mem_feasibleSet_iff.mp hx
    have hxLP := (mrensNotRelaxationExample_isLPFeasible_iff x).mp hxFeas.isLPFeasible
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hxFeas.mem_mixedIntPoints 0
      (by rw [mrensNotRelaxationExample_intVars]; exact Finset.mem_singleton_self 0)
    simp only [lagromoryMixedIntCut, dotProduct, Fin.sum_univ_two]; norm_num
    rcases le_or_gt z 0 with hzLe | hzPos
    · have h0z : (0 : ℤ) ≤ z := by exact_mod_cast hz.symm ▸ hxLP.2.1.1
      have hx0 : x 0 = 0 := by simpa [show z = 0 by omega] using hz.symm
      linarith [hxLP.1.2.1]
    · have h1x0 : 1 ≤ x 0 := by rw [← hz]; exact_mod_cast (hzPos : 1 ≤ z)
      linarith [hxLP.2.2.1]
  let x1 : Fin 2 → ℝ := fun j ↦ if j = 0 then 6 / 5 else 4 / 5
  have hLPOpt : mrensNotRelaxationExample.IsLPOptimal lagromoryMixedIntRun.baseSol :=
    ⟨(mrensNotRelaxationExample_isLPFeasible_iff _).mpr
        (by dsimp [lagromoryMixedIntRun]; norm_num),
      isMinOn_iff.mpr fun y hy ↦ by
        have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp
          (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
        rw [mrensNotRelaxationExample_obj, mrensNotRelaxationExample_obj]
        dsimp [lagromoryMixedIntRun]; linarith [hyLP.1.1, hyLP.1.2.1]⟩
  have hStep0 : (lagromoryMixedIntRun.steps 0).IsValid mrensNotRelaxationExample :=
    lagromoryStep_one_isValid
      ((mrensNotRelaxationExample_isLPFeasible_iff x1).mpr (by dsimp [x1]; norm_num))
      hCutValid (by norm_num) fun y hy ↦ by
      have hyLP := (mrensNotRelaxationExample_isLPFeasible_iff y).mp
        (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
      simp only [mrensNotRelaxationExample_obj, lagromoryMixedIntCut, dotProduct, Fin.sum_univ_two]
      dsimp [x1]; norm_num; linarith [hyLP.1.1, hyLP.1.2.2]
  have hSep : lagromoryMixedIntCut.Separates (lagromoryMixedIntRun.iterates 0) := by
    rw [LinearCut.separates_iff]; simp only [LagromoryRun.iterates_zero, lagromoryMixedIntRun,
      lagromoryMixedIntCut, dotProduct, Fin.sum_univ_two]; norm_num
  let xFeas : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 3
  have hxFeas : xFeas ∈ mrensNotRelaxationExample.feasibleSet :=
    MILPInstance.mem_feasibleSet_iff.mpr
      ⟨(mrensNotRelaxationExample_isLPFeasible_iff xFeas).mpr (by dsimp [xFeas]; norm_num),
        fun j hj ↦ by
          rw [Finset.mem_coe, mrensNotRelaxationExample_intVars, Finset.mem_singleton] at hj
          subst hj; exact ⟨0, by simp [xFeas]⟩⟩
  have hNe : lagromoryMixedIntRun.iterates 0 ≠ lagromoryMixedIntRun.iterates 1 := fun hEq ↦ by
    have h0 := congrFun hEq 0
    have hIt1 : lagromoryMixedIntRun.iterates 1 = x1 := LagromoryRun.iterates_succ _ 0
    rw [LagromoryRun.iterates_zero, hIt1] at h0; norm_num [lagromoryMixedIntRun, x1] at h0
  have hLagEq : ∀ x : Fin 2 → ℝ, lagrangianObj mrensNotRelaxationExample
      (lagromoryMixedIntRun.steps 0).cuts (lagromoryMixedIntRun.steps 0).lam x =
      -3 * x 0 - x 1 + 6 := fun x ↦ by
    rw [lagrangianObj_apply, mrensNotRelaxationExample_obj]
    change 3 * x 0 + x 1 + ∑ _ : Fin 1, 2 * (3 - lagromoryMixedIntCut.normal ⬝ᵥ x) =
      -3 * x 0 - x 1 + 6
    rw [Fin.sum_univ_one]
    simp only [lagromoryMixedIntCut, dotProduct, Fin.sum_univ_two]
    norm_num; ring
  exact ⟨hCutValid, hSep, ⟨hLPOpt, fun t ↦ by fin_cases t; exact hStep0⟩,
    ⟨xFeas, hxFeas⟩, hNe, hLagEq⟩

/-- A `Fin 3 × Fin 2` pure-integer linear program (`0 ≤ x ≤ (2, 3)`) showing that the unqualified
line 151 relaxation claim already fails on an exact simplex-tableau GMI-cut Lagromory run:
minimize `6 x₀ + 5 x₁` subject to `2 x₀ + 2 x₁ ≥ 5`, `7 x₀ + 2 x₁ ≥ 6`,
`-4 x₀ - x₁ ≥ -61/10`. -/
noncomputable def gmiNotRelaxationExample : MILPInstance (Fin 3) (Fin 2) where
  A := Matrix.of fun i j ↦ match i with
    | 0 => 2 | 1 => if j = 0 then 7 else 2 | 2 => if j = 0 then -4 else -1
  b := fun i ↦ match i with | 0 => 5 | 1 => 6 | 2 => -(61 / 10)
  c := fun j ↦ if j = 0 then 6 else 5; l := 0
  u := fun j ↦ if j = 0 then 2 else 3; intVars := Finset.univ

private lemma gmiNotRelaxationExample_isLPFeasible_iff (x : Fin 2 → ℝ) :
    gmiNotRelaxationExample.IsLPFeasible x ↔
      (5 ≤ 2 * x 0 + 2 * x 1 ∧ 6 ≤ 7 * x 0 + 2 * x 1 ∧ -(61 / 10) ≤ -4 * x 0 - x 1) ∧
        (0 ≤ x 0 ∧ x 0 ≤ 2) ∧ (0 ≤ x 1 ∧ x 1 ≤ 3) := by
  rw [MILPInstance.isLPFeasible_iff, Pi.le_def, Pi.le_def, Pi.le_def, forall_fin_three,
    Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [gmiNotRelaxationExample, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two, Pi.zero_apply]
  norm_num
  constructor <;> rintro ⟨⟨h0, h1, h2⟩, ⟨hl0, hl1⟩, hu0, hu1⟩ <;>
    exact ⟨⟨h0, h1, by linarith⟩, ⟨hl0, hu0⟩, ⟨hl1, hu1⟩⟩

private lemma gmiNotRelaxationExample_obj (x : Fin 2 → ℝ) :
    gmiNotRelaxationExample.obj x = 6 * x 0 + 5 * x 1 := by
  simp only [gmiNotRelaxationExample, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_two]
  norm_num

/-- Exact simplex-tableau GMI cut at `(1/5, 23/10)` from the basic row
`x₀ + (1/5)(2 x₀ + 2 x₁ - 5) - (1/5)(7 x₀ + 2 x₁ - 6) = 1/5`, yielding
`s₀ + (1/4) s₁ ≥ 1` (`(15/4) x₀ + (5/2) x₁ ≥ 15/2`). -/
noncomputable def gmiNotRelaxationCut : LinearCut (Fin 2) :=
  gmiRowCut (fun _ ↦ 2 / 5) (fun j ↦ if j = 0 then 7 / 5 else 2 / 5) 1 (6 / 5) (1 / 5)

/-- A 1-step GMI-cut Lagromory run on `gmiNotRelaxationExample` moving from `(1/5, 23/10)` to
`(6/5, 13/10)` by dualizing `gmiNotRelaxationCut` with multiplier `11 / 5`. -/
noncomputable def gmiNotRelaxationRun : LagromoryRun (Fin 2) 1 where
  baseSol := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
  steps := fun _ ↦
    { numCuts := 1, cuts := fun _ ↦ gmiNotRelaxationCut, lam := fun _ ↦ 11 / 5,
      sol := fun j ↦ if j = 0 then 6 / 5 else 13 / 10 }

private lemma gmiNotRelaxationCut_isValid :
    gmiNotRelaxationCut.IsValidFor gmiNotRelaxationExample := by
  refine gmiRowCut_isValidFor (j := 0) (by simp [gmiNotRelaxationExample]) ?_ ?_ ?_ ?_
  · rintro ⟨z, hz⟩
    have hmul : ((5 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 5 * z = 1 := Int.cast_injective hmul; omega
  · intro x hx
    have hxLP := (gmiNotRelaxationExample_isLPFeasible_iff x).mp
      (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
    simp only [dotProduct, Fin.sum_univ_two]; linarith [hxLP.1.1]
  · intro x hx
    have hxLP := (gmiNotRelaxationExample_isLPFeasible_iff x).mp
      (MILPInstance.mem_feasibleSet_iff.mp hx).isLPFeasible
    simp only [dotProduct, Fin.sum_univ_two]; norm_num; linarith [hxLP.1.2.1]
  · intro x _; simp only [dotProduct, Fin.sum_univ_two]; norm_num; ring

private lemma gmiNotRelaxationExample_isLPOptimal :
    let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
    gmiNotRelaxationExample.IsLPOptimal x₀ ∧
      ∀ y, gmiNotRelaxationExample.IsLPOptimal y → y = x₀ := by
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
  have hLPOpt : gmiNotRelaxationExample.IsLPOptimal x₀ :=
    ⟨(gmiNotRelaxationExample_isLPFeasible_iff x₀).mpr (by dsimp [x₀]; norm_num),
      isMinOn_iff.mpr fun y hy ↦ by
        have hyLP := (gmiNotRelaxationExample_isLPFeasible_iff y).mp
          (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
        rw [gmiNotRelaxationExample_obj, gmiNotRelaxationExample_obj]; dsimp [x₀]
        linarith [hyLP.1.1, hyLP.1.2.1]⟩
  refine ⟨hLPOpt, fun y hyOpt ↦ ?_⟩
  have hyLP := (gmiNotRelaxationExample_isLPFeasible_iff y).mp hyOpt.isLPFeasible
  have hyLe : gmiNotRelaxationExample.obj y ≤ gmiNotRelaxationExample.obj x₀ :=
    hyOpt.obj_le hLPOpt.isLPFeasible
  rw [gmiNotRelaxationExample_obj, gmiNotRelaxationExample_obj] at hyLe; dsimp [x₀] at hyLe
  have hy0 : y 0 = 1 / 5 := by linarith [hyLP.1.1, hyLP.1.2.1]
  have hy1 : y 1 = 23 / 10 := by linarith [hyLP.1.1, hyLP.1.2.1]
  ext j; fin_cases j <;> [simpa [x₀] using hy0; simpa [x₀] using hy1]

private lemma gmiNotRelaxationExample_isRENSOptimal :
    let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
    let xRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 3
    gmiNotRelaxationExample.IsRENSFeasible x₀ xRENS ∧
      gmiNotRelaxationExample.IsRENSOptimal x₀ xRENS := by
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
  let xRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 3
  have hfl0 : ⌊x₀ 0⌋ = 0 := Int.floor_eq_zero_iff.mpr (by dsimp [x₀]; norm_num)
  have hce0 : ⌈x₀ 0⌉ = 1 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hfl1 : ⌊x₀ 1⌋ = 2 := Int.floor_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hce1 : ⌈x₀ 1⌉ = 3 := Int.ceil_eq_iff.mpr (by dsimp [x₀]; norm_num)
  have hRENSFeas : gmiNotRelaxationExample.IsRENSFeasible x₀ xRENS := by
    refine MILPInstance.isRENSFeasible_iff.mpr
      ⟨⟨(gmiNotRelaxationExample_isLPFeasible_iff xRENS).mpr (by dsimp [xRENS]; norm_num),
        fun j _ ↦ by fin_cases j <;> [exact ⟨0, by simp [xRENS]⟩; exact ⟨3, by simp [xRENS]⟩]⟩,
        fun j _ ↦ ?_⟩
    fin_cases j
    · change (⌊x₀ 0⌋ : ℝ) ≤ xRENS 0 ∧ xRENS 0 ≤ (⌈x₀ 0⌉ : ℝ)
      rw [hfl0, hce0]; dsimp [xRENS]; norm_num
    · change (⌊x₀ 1⌋ : ℝ) ≤ xRENS 1 ∧ xRENS 1 ≤ (⌈x₀ 1⌉ : ℝ)
      rw [hfl1, hce1]; dsimp [xRENS]; norm_num
  refine ⟨hRENSFeas, MILPInstance.isRENSOptimal_iff.mpr ⟨hRENSFeas, isMinOn_iff.mpr fun y hy ↦ ?_⟩⟩
  have hyR := MILPInstance.mem_rensFeasibleSet_iff.mp hy
  have hyLP := (gmiNotRelaxationExample_isLPFeasible_iff y).mp hyR.isLPFeasible
  obtain ⟨z0, hz0⟩ := mem_mixedIntPoints_iff.mp hyR.isFeasible.mem_mixedIntPoints 0
    (by simp [gmiNotRelaxationExample])
  obtain ⟨z1, hz1⟩ := mem_mixedIntPoints_iff.mp hyR.isFeasible.mem_mixedIntPoints 1
    (by simp [gmiNotRelaxationExample])
  have hz0L : 0 ≤ z0 := by
    have h := hyR.floor_le (j := 0) (by simp [gmiNotRelaxationExample])
    rw [hfl0, ← hz0] at h; exact_mod_cast h
  rw [gmiNotRelaxationExample_obj, gmiNotRelaxationExample_obj]; dsimp [xRENS]
  rcases eq_or_lt_of_le hz0L with rfl | hz0Pos
  · have hy0 : y 0 = 0 := by simpa using hz0.symm
    linarith [hyLP.1.2.1]
  · have hy0 : 1 ≤ y 0 := by rw [← hz0]; exact_mod_cast (hz0Pos : (1 : ℤ) ≤ z0)
    have hz1Ge : (5 : ℤ) ≤ 2 * z0 + 2 * z1 := by exact_mod_cast hz0 ▸ hz1 ▸ hyLP.1.1
    have hy1 : 2 ≤ y 1 := by
      rcases eq_or_lt_of_le (by omega : (1 : ℤ) ≤ z0) with rfl | _
      · have hz1_2 : 2 ≤ z1 := by omega
        rw [← hz1]; exact_mod_cast hz1_2
      · have hz1L : 2 ≤ z1 := by
          have h := hyR.floor_le (j := 1) (by simp [gmiNotRelaxationExample])
          rw [hfl1, ← hz1] at h; exact_mod_cast h
        rw [← hz1]; exact_mod_cast hz1L
    linarith

private lemma gmiNotRelaxationExample_mrensIntBounds :
    mrensIntLower gmiNotRelaxationRun.iterates 0 = 1 ∧
      mrensIntUpper gmiNotRelaxationRun.iterates 0 = 1 ∧
      mrensIntLower gmiNotRelaxationRun.iterates 1 = 2 ∧
      mrensIntUpper gmiNotRelaxationRun.iterates 1 = 2 := by
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
  let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 6 / 5 else 13 / 10
  have hIt0 : gmiNotRelaxationRun.iterates 0 = x₀ := LagromoryRun.iterates_zero _
  have hIt1 : gmiNotRelaxationRun.iterates 1 = x₁ := LagromoryRun.iterates_succ _ 0
  have hMin0 : refMin gmiNotRelaxationRun.iterates 0 = 1 / 5 := le_antisymm
    ((refMin_le _ 0 0).trans (by rw [hIt0]; dsimp [x₀]; norm_num))
    (le_refMin fun i ↦ by fin_cases i <;>
      [simpa [hIt0] using (by dsimp [x₀]; norm_num : (1/5 : ℝ) ≤ x₀ 0);
       simpa [hIt1] using (by dsimp [x₁]; norm_num : (1/5 : ℝ) ≤ x₁ 0)])
  have hMax0 : refMax gmiNotRelaxationRun.iterates 0 = 6 / 5 := le_antisymm
    (refMax_le fun i ↦ by fin_cases i <;>
      [simpa [hIt0] using (by dsimp [x₀]; norm_num : x₀ 0 ≤ 6/5);
       simpa [hIt1] using (by dsimp [x₁]; norm_num : x₁ 0 ≤ 6/5)])
    ((by rw [hIt1]; dsimp [x₁]; norm_num : (6/5 : ℝ) ≤ gmiNotRelaxationRun.iterates 1 0).trans
      (le_refMax _ 1 0))
  have hMin1 : refMin gmiNotRelaxationRun.iterates 1 = 13 / 10 := le_antisymm
    ((refMin_le _ 1 1).trans (by rw [hIt1]; dsimp [x₁]; norm_num))
    (le_refMin fun i ↦ by fin_cases i <;>
      [simpa [hIt0] using (by dsimp [x₀]; norm_num : (13/10 : ℝ) ≤ x₀ 1);
       simpa [hIt1] using (by dsimp [x₁]; norm_num : (13/10 : ℝ) ≤ x₁ 1)])
  have hMax1 : refMax gmiNotRelaxationRun.iterates 1 = 23 / 10 := le_antisymm
    (refMax_le fun i ↦ by fin_cases i <;>
      [simpa [hIt0] using (by dsimp [x₀]; norm_num : x₀ 1 ≤ 23/10);
       simpa [hIt1] using (by dsimp [x₁]; norm_num : x₁ 1 ≤ 23/10)])
    ((by rw [hIt0]; dsimp [x₀]; norm_num : (23/10 : ℝ) ≤ gmiNotRelaxationRun.iterates 0 1).trans
      (le_refMax _ 0 1))
  have hs0 : 1 ≤ refMax gmiNotRelaxationRun.iterates 0 -
      refMin gmiNotRelaxationRun.iterates 0 := by linarith
  have hs1 : 1 ≤ refMax gmiNotRelaxationRun.iterates 1 -
      refMin gmiNotRelaxationRun.iterates 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mrensIntLower_of_spread_ge_one hs0, hMin0, Int.ceil_eq_iff]; norm_num
  · rw [mrensIntUpper_of_spread_ge_one hs0, hMax0, Int.floor_eq_iff]; norm_num
  · rw [mrensIntLower_of_spread_ge_one hs1, hMin1, Int.ceil_eq_iff]; norm_num
  · rw [mrensIntUpper_of_spread_ge_one hs1, hMax1, Int.floor_eq_iff]; norm_num

/-- Counterexample showing that MRENS need not relax RENS even along a valid Lagromory run using
the exact simplex-tableau GMI cut `gmiNotRelaxationCut`: `x₀ = (1/5, 23/10)` is the unique LP
optimum, `x₁ = (6/5, 13/10)` is the unique Lagromory Lagrangian LP optimum, RENS attains `15` at
`(0, 3)`, and MRENS excludes `(0, 3)` and attains `16 > 15` at `(1, 2)`. -/
theorem gmiNotRelaxationExample_witness :
    let x₀ := gmiNotRelaxationRun.iterates 0
    let x₁ := gmiNotRelaxationRun.iterates 1
    let xRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 3
    let xMRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
    gmiNotRelaxationCut.IsValidFor gmiNotRelaxationExample ∧
      gmiNotRelaxationCut.Separates x₀ ∧
      gmiNotRelaxationRun.IsValid gmiNotRelaxationExample ∧
      (∀ y, gmiNotRelaxationExample.IsLPOptimal y → y = x₀) ∧
      (∀ y ∈ gmiNotRelaxationExample.lpFeasibleSet,
        IsMinOn (lagrangianObj gmiNotRelaxationExample (gmiNotRelaxationRun.steps 0).cuts
          (gmiNotRelaxationRun.steps 0).lam) gmiNotRelaxationExample.lpFeasibleSet y → y = x₁) ∧
      gmiNotRelaxationExample.IsRENSOptimal x₀ xRENS ∧
      xRENS ∉ gmiNotRelaxationExample.mrensFeasibleSet gmiNotRelaxationRun.iterates ∧
      ¬ (gmiNotRelaxationExample.rensFeasibleSet x₀ ⊆
        gmiNotRelaxationExample.mrensFeasibleSet gmiNotRelaxationRun.iterates) ∧
      gmiNotRelaxationExample.IsMRENSOptimal gmiNotRelaxationRun.iterates xMRENS ∧
      gmiNotRelaxationExample.obj xRENS < gmiNotRelaxationExample.obj xMRENS := by
  let x₀ : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 5 else 23 / 10
  let x₁ : Fin 2 → ℝ := fun j ↦ if j = 0 then 6 / 5 else 13 / 10
  let xRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 3
  let xMRENS : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 2
  have hIt0 : gmiNotRelaxationRun.iterates 0 = x₀ := LagromoryRun.iterates_zero _
  have hIt1 : gmiNotRelaxationRun.iterates 1 = x₁ := LagromoryRun.iterates_succ _ 0
  have hFifthFrac : ¬ ∃ z : ℤ, (z : ℝ) = 1 / 5 := by
    rintro ⟨z, hz⟩
    have hmul : ((5 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have hint : 5 * z = 1 := Int.cast_injective hmul; omega
  have hSep : gmiNotRelaxationCut.Separates x₀ := gmiRowCut_separates hFifthFrac
    (by simp only [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
    (by simp only [dotProduct, Fin.sum_univ_two, x₀]; norm_num)
  obtain ⟨hLPOpt, hx0Unique⟩ := gmiNotRelaxationExample_isLPOptimal
  obtain ⟨hRENSFeas, hRENSOpt⟩ := gmiNotRelaxationExample_isRENSOptimal
  obtain ⟨hB0L, hB0U, hB1L, hB1U⟩ := gmiNotRelaxationExample_mrensIntBounds
  have hfl : ⌊(1 / 5 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr (by norm_num)
  have hLagRaw : ∀ y : Fin 2 → ℝ, gmiNotRelaxationExample.obj y +
      (11 / 5 : ℝ) * (gmiNotRelaxationCut.rhs - gmiNotRelaxationCut.normal ⬝ᵥ y) =
      (-9 / 4) * y 0 + (-1 / 2) * y 1 + 33 / 2 := fun y ↦ by
    rw [gmiNotRelaxationExample_obj]
    simp only [gmiNotRelaxationCut, gmiRowCut_normal, gmiRowCut_rhs, dotProduct, Fin.sum_univ_two,
      hfl, Int.cast_zero, sub_zero]; norm_num; ring
  have hLagEval : ∀ y : Fin 2 → ℝ, lagrangianObj gmiNotRelaxationExample
      (gmiNotRelaxationRun.steps 0).cuts (gmiNotRelaxationRun.steps 0).lam y =
      (-9 / 4) * y 0 + (-1 / 2) * y 1 + 33 / 2 := fun y ↦ by
    rw [lagrangianObj_apply]
    change gmiNotRelaxationExample.obj y +
        ∑ _ : Fin 1, (11 / 5 : ℝ) * (gmiNotRelaxationCut.rhs - gmiNotRelaxationCut.normal ⬝ᵥ y) =
      (-9 / 4) * y 0 + (-1 / 2) * y 1 + 33 / 2
    rw [Fin.sum_univ_one]; exact hLagRaw y
  have hStep0 : (gmiNotRelaxationRun.steps 0).IsValid gmiNotRelaxationExample :=
    lagromoryStep_one_isValid
      ((gmiNotRelaxationExample_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num))
      gmiNotRelaxationCut_isValid (by norm_num) fun y hy ↦ by
      have hyLP := (gmiNotRelaxationExample_isLPFeasible_iff y).mp
        (MILPInstance.mem_lpFeasibleSet_iff.mp hy)
      rw [hLagRaw x₁, hLagRaw y]; dsimp [x₁]; linarith [hyLP.1.1, hyLP.1.2.2]
  have hx1Unique : ∀ y ∈ gmiNotRelaxationExample.lpFeasibleSet,
      IsMinOn (lagrangianObj gmiNotRelaxationExample (gmiNotRelaxationRun.steps 0).cuts
        (gmiNotRelaxationRun.steps 0).lam) gmiNotRelaxationExample.lpFeasibleSet y → y = x₁ := by
    intro y hyMem hyMin
    have hyLP := (gmiNotRelaxationExample_isLPFeasible_iff y).mp
      (MILPInstance.mem_lpFeasibleSet_iff.mp hyMem)
    have hyLe : lagrangianObj gmiNotRelaxationExample (gmiNotRelaxationRun.steps 0).cuts
        (gmiNotRelaxationRun.steps 0).lam y ≤
      lagrangianObj gmiNotRelaxationExample (gmiNotRelaxationRun.steps 0).cuts
        (gmiNotRelaxationRun.steps 0).lam x₁ :=
      hyMin (MILPInstance.mem_lpFeasibleSet_iff.mpr
        ((gmiNotRelaxationExample_isLPFeasible_iff x₁).mpr (by dsimp [x₁]; norm_num)))
    rw [hLagEval y, hLagEval x₁] at hyLe; dsimp [x₁] at hyLe
    have hy0 : y 0 = 6 / 5 := by linarith [hyLP.1.1, hyLP.1.2.2]
    have hy1 : y 1 = 13 / 10 := by linarith [hyLP.1.1, hyLP.1.2.2]
    ext j; fin_cases j <;> [simpa [x₁] using hy0; simpa [x₁] using hy1]
  have hNotMRENS :
      xRENS ∉ gmiNotRelaxationExample.mrensFeasibleSet gmiNotRelaxationRun.iterates := by
    intro hmem
    have h0 := (MILPInstance.mem_mrensFeasibleSet_iff.mp hmem).lower_le (j := 0)
      (by simp [gmiNotRelaxationExample])
    rw [hB0L] at h0; dsimp [xRENS] at h0; norm_num at h0
  have hMRENSFeas : gmiNotRelaxationExample.IsMRENSFeasible
      gmiNotRelaxationRun.iterates xMRENS := by
    refine MILPInstance.isMRENSFeasible_iff.mpr
      ⟨⟨(gmiNotRelaxationExample_isLPFeasible_iff xMRENS).mpr (by dsimp [xMRENS]; norm_num),
        fun j _ ↦ by fin_cases j <;> [exact ⟨1, by simp [xMRENS]⟩; exact ⟨2, by simp [xMRENS]⟩]⟩,
        fun j _ ↦ ?_⟩
    fin_cases j <;> simp [hB0L, hB0U, hB1L, hB1U, xMRENS]
  have hMRENSOpt : gmiNotRelaxationExample.IsMRENSOptimal
      gmiNotRelaxationRun.iterates xMRENS := by
    refine MILPInstance.isMRENSOptimal_iff.mpr ⟨hMRENSFeas, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    have hyM := MILPInstance.mem_mrensFeasibleSet_iff.mp hy
    have hy0L := hyM.lower_le (j := 0) (by simp [gmiNotRelaxationExample])
    have hy1L := hyM.lower_le (j := 1) (by simp [gmiNotRelaxationExample])
    rw [hB0L] at hy0L; rw [hB1L] at hy1L
    rw [gmiNotRelaxationExample_obj, gmiNotRelaxationExample_obj]; dsimp [xMRENS]
    norm_num at hy0L hy1L; linarith
  refine ⟨gmiNotRelaxationCut_isValid, ?_, ⟨hLPOpt, fun t ↦ by fin_cases t; exact hStep0⟩,
    ?_, ?_, ?_, hNotMRENS, fun hsub ↦ hNotMRENS (hsub (MILPInstance.mem_rensFeasibleSet_iff.mpr
      hRENSFeas)), hMRENSOpt, ?_⟩
  · simpa [hIt0] using hSep
  · intro y hy; rw [hIt0]; exact hx0Unique y hy
  · intro y hy hyMin; rw [hIt1]; exact hx1Unique y hy hyMin
  · rw [hIt0]; exact hRENSOpt
  · rw [gmiNotRelaxationExample_obj, gmiNotRelaxationExample_obj]; dsimp [xRENS, xMRENS]; norm_num

end Papers.arxiv_2408_00718
