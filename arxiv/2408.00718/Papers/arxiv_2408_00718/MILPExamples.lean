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

public import Papers.arxiv_2408_00718.MILP

/-!
# Concrete Mixed-Integer and Pure-Binary MILP Witnesses

Non-degenerate concrete instantiations of `MILPInstance` from Section 1 of Suresh Bolusani,
Gioni Mexi, Mathieu Besançon, and Mark Turner, *A Multi-Reference Relaxation Enforced
Neighborhood Search Heuristic in SCIP* (`arXiv:2408.00718`, 2024-08-01), witnessing strict
integrality gaps on both mixed-integer and pure-binary instances.

## Main declarations

- `mixedIntExample`: non-degenerate `Fin 2` mixed-integer linear program (`intVars = {0}`).
- `mixedIntExample_nondegenerate`: proves `mixedIntExample` has a fractional LP optimum `(2/3, 2/3)`
  of objective `10/3` and an MILP optimum `(1, 1/2)` of objective `7/2`.
- `pureBinaryExample`: non-degenerate `Fin 3` pure-binary knapsack/covering program.
- `pureBinaryExample_nondegenerate`: proves `pureBinaryExample` satisfies `IsPureBinary` and
  `HasUnitSpanIntBounds`, has fractional LP optimum `(1, 1/2, 0)` of objective `5`, and attains its
  MILP optimum `(1, 1, 0)` of objective `7`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01),
Section 1.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-- A non-degenerate `Fin 2` mixed-integer linear program with one integer variable (`0`) and one
continuous variable (`1`): minimize `2 x₀ + 3 x₁` subject to `2 x₀ + x₁ ≥ 2`, `x₀ + 2 x₁ ≥ 2`,
and `0 ≤ x₀, x₁ ≤ 2`. -/
def mixedIntExample : MILPInstance (Fin 2) (Fin 2) where
  A := Matrix.of fun i j ↦ if i = j then 2 else 1
  b := fun _ ↦ 2
  c := fun j ↦ if j = 0 then 2 else 3
  l := 0
  u := fun _ ↦ 2
  intVars := {0}

private lemma mixedIntExample_A_mulVec_zero (x : Fin 2 → ℝ) :
    (mixedIntExample.A *ᵥ x) 0 = 2 * x 0 + x 1 := by
  simp only [mixedIntExample, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

private lemma mixedIntExample_A_mulVec_one (x : Fin 2 → ℝ) :
    (mixedIntExample.A *ᵥ x) 1 = x 0 + 2 * x 1 := by
  simp only [mixedIntExample, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_two]
  norm_num

private lemma mixedIntExample_obj (x : Fin 2 → ℝ) :
    mixedIntExample.obj x = 2 * x 0 + 3 * x 1 := by
  simp only [mixedIntExample, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_two]
  norm_num

/-- The `Fin 2` mixed-integer instance `mixedIntExample` is genuinely mixed-integer, has a
strictly fractional LP optimum `(2/3, 2/3)` of objective `10/3`, and attains its MILP optimum at
`(1, 1/2)` (with fractional continuous coordinate `x₁ = 1/2`) of strictly larger objective `7/2`. -/
theorem mixedIntExample_nondegenerate :
    mixedIntExample.intVars ≠ ∅ ∧ mixedIntExample.intVars ≠ Finset.univ ∧
      let xLP : Fin 2 → ℝ := fun _ ↦ 2 / 3
      let xIP : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 2
      mixedIntExample.IsLPOptimal xLP ∧ ¬ mixedIntExample.IsFeasible xLP ∧
        mixedIntExample.IsOptimal xIP ∧ xIP ∉ intPoints (Fin 2) ∧
        mixedIntExample.obj xLP < mixedIntExample.obj xIP := by
  refine ⟨by decide, by decide, ?_⟩
  let xLP : Fin 2 → ℝ := fun _ ↦ 2 / 3
  let xIP : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 2
  have hLPFeas : mixedIntExample.IsLPFeasible xLP := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [mixedIntExample, Matrix.mulVec, dotProduct, Fin.sum_univ_two, xLP]
    · dsimp [mixedIntExample, xLP]; norm_num
    · dsimp [mixedIntExample, xLP]; norm_num
  have hLPOpt : mixedIntExample.IsLPOptimal xLP := by
    refine ⟨hLPFeas, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    have hyFeas := (MILPInstance.mem_lpFeasibleSet_iff.mp hy).b_le_mulVec
    have h0 : 2 ≤ 2 * y 0 + y 1 := by
      have h := hyFeas 0
      rw [mixedIntExample_A_mulVec_zero] at h
      exact h
    have h1 : 2 ≤ y 0 + 2 * y 1 := by
      have h := hyFeas 1
      rw [mixedIntExample_A_mulVec_one] at h
      exact h
    rw [mixedIntExample_obj, mixedIntExample_obj]
    dsimp [xLP]
    linarith
  have hLPNotInt : ¬ mixedIntExample.IsFeasible xLP := by
    intro h
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp h.mem_mixedIntPoints 0
      (by simp [mixedIntExample])
    have hz' : (z : ℝ) = 2 / 3 := hz
    have hzMul : ((3 * z : ℤ) : ℝ) = ((2 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hzInt : 3 * z = 2 := Int.cast_injective hzMul
    omega
  have hIPFeas : mixedIntExample.IsFeasible xIP := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun j hj ↦ ?_⟩
    · fin_cases i <;>
        norm_num [mixedIntExample, Matrix.mulVec, dotProduct, Fin.sum_univ_two, xIP]
    · dsimp [mixedIntExample, xIP]; split_ifs <;> norm_num
    · dsimp [mixedIntExample, xIP]; split_ifs <;> norm_num
    · simp only [mixedIntExample, Finset.mem_coe, Finset.mem_singleton] at hj
      subst hj
      exact ⟨1, by simp [xIP]⟩
  have hIPOpt : mixedIntExample.IsOptimal xIP := by
    refine ⟨hIPFeas, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    have hyFeas := MILPInstance.mem_feasibleSet_iff.mp hy
    have hA := hyFeas.isLPFeasible.b_le_mulVec
    have hl := hyFeas.isLPFeasible.lower_le
    have h0 : 2 ≤ 2 * y 0 + y 1 := by
      have h := hA 0
      rw [mixedIntExample_A_mulVec_zero] at h
      exact h
    have h1 : 2 ≤ y 0 + 2 * y 1 := by
      have h := hA 1
      rw [mixedIntExample_A_mulVec_one] at h
      exact h
    have hy1 : 0 ≤ y 1 := hl 1
    obtain ⟨z, hz⟩ := mem_mixedIntPoints_iff.mp hyFeas.mem_mixedIntPoints 0
      (by simp [mixedIntExample])
    rw [mixedIntExample_obj, mixedIntExample_obj]
    dsimp [xIP]
    rcases le_or_gt z 0 with hzLe | hzPos
    · have hy0 : y 0 ≤ 0 := by
        rw [← hz]
        exact_mod_cast hzLe
      linarith
    · have hzGe1 : 1 ≤ z := hzPos
      have hy0Ge1 : 1 ≤ y 0 := by
        rw [← hz]
        exact_mod_cast hzGe1
      rcases eq_or_lt_of_le hzGe1 with rfl | hzGe2
      · have hy0Eq : y 0 = 1 := by simpa using hz.symm
        linarith
      · have hz2 : 2 ≤ z := hzGe2
        have hy0Ge2 : 2 ≤ y 0 := by
          rw [← hz]
          exact_mod_cast hz2
        linarith
  have hIPNotPureInt : xIP ∉ intPoints (Fin 2) := by
    intro h
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp h 1
    have hz' : (z : ℝ) = 1 / 2 := by simpa [xIP] using hz
    have hzMul : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast
      linarith
    have hzInt : 2 * z = 1 := Int.cast_injective hzMul
    omega
  refine ⟨hLPOpt, hLPNotInt, hIPOpt, hIPNotPureInt, ?_⟩
  rw [mixedIntExample_obj, mixedIntExample_obj]
  dsimp [xLP, xIP]
  norm_num

/-- A non-degenerate `Fin 3` pure-binary knapsack/covering instance: minimize `3 x₀ + 4 x₁ + 5 x₂`
subject to covering constraint `2 x₀ + 2 x₁ + 2 x₂ ≥ 3`, cardinality knapsack constraint
`x₀ + x₁ + x₂ ≤ 2` (written `-x₀ - x₁ - x₂ ≥ -2`), and `x ∈ {0, 1}³`. -/
def pureBinaryExample : MILPInstance (Fin 2) (Fin 3) where
  A := Matrix.of fun i _ ↦ if i = 0 then 2 else -1
  b := fun i ↦ if i = 0 then 3 else -2
  c := fun j ↦ match j with | 0 => 3 | 1 => 4 | 2 => 5
  l := 0
  u := 1
  intVars := Finset.univ

private lemma pureBinaryExample_A_mulVec_zero (x : Fin 3 → ℝ) :
    (pureBinaryExample.A *ᵥ x) 0 = 2 * x 0 + 2 * x 1 + 2 * x 2 := by
  simp only [pureBinaryExample, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_three]
  norm_num

private lemma pureBinaryExample_obj (x : Fin 3 → ℝ) :
    pureBinaryExample.obj x = 3 * x 0 + 4 * x 1 + 5 * x 2 := by
  simp only [pureBinaryExample, MILPInstance.obj_apply, dotProduct, Fin.sum_univ_three]

/-- The `Fin 3` pure-binary instance `pureBinaryExample` satisfies `IsPureBinary` and
`HasUnitSpanIntBounds`, has a fractional LP relaxation optimum `(1, 1/2, 0)` of objective `5`,
and attains its pure-binary optimum at `(1, 1, 0)` of strictly larger objective `7`. -/
theorem pureBinaryExample_nondegenerate :
    pureBinaryExample.IsPureBinary ∧ pureBinaryExample.HasUnitSpanIntBounds ∧
      let xLP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 0
      let xIP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
      pureBinaryExample.IsLPOptimal xLP ∧ ¬ pureBinaryExample.IsFeasible xLP ∧
        pureBinaryExample.IsOptimal xIP ∧
        pureBinaryExample.obj xLP < pureBinaryExample.obj xIP := by
  have hPure : pureBinaryExample.IsPureBinary := ⟨rfl, rfl, rfl⟩
  refine ⟨hPure, hPure.hasUnitSpanIntBounds, ?_⟩
  let xLP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 / 2 | 2 => 0
  let xIP : Fin 3 → ℝ := fun j ↦ match j with | 0 => 1 | 1 => 1 | 2 => 0
  have hLPFeas : pureBinaryExample.IsLPFeasible xLP := by
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;>
        norm_num [pureBinaryExample, Matrix.mulVec, dotProduct, Fin.sum_univ_three, xLP]
    · fin_cases j <;> simp [pureBinaryExample, xLP]
    · fin_cases j <;> simp [pureBinaryExample, xLP]; norm_num
  have hLPOpt : pureBinaryExample.IsLPOptimal xLP := by
    refine ⟨hLPFeas, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    have hyFeas := MILPInstance.mem_lpFeasibleSet_iff.mp hy
    have hCov : 3 ≤ 2 * y 0 + 2 * y 1 + 2 * y 2 := by
      have h := hyFeas.b_le_mulVec 0
      rw [pureBinaryExample_A_mulVec_zero] at h
      exact h
    have hy0 : y 0 ≤ 1 := hyFeas.le_upper 0
    have hy2 : 0 ≤ y 2 := hyFeas.lower_le 2
    rw [pureBinaryExample_obj, pureBinaryExample_obj]
    dsimp [xLP]
    linarith
  have hLPNotFeas : ¬ pureBinaryExample.IsFeasible xLP := by
    intro h
    have hxBin : Optimization.IsBinaryVec xLP := by
      have hmem : xLP ∈ pureBinaryExample.feasibleSet := MILPInstance.mem_feasibleSet_iff.mpr h
      rw [MILPInstance.isPureBinary_feasibleSet_eq hPure] at hmem
      exact hmem.2
    have h1 := Optimization.isBinaryVec_iff.mp hxBin 1
    rw [Optimization.isBinary_iff] at h1
    dsimp [xLP] at h1
    norm_num at h1
  have hIPFeas : pureBinaryExample.IsFeasible xIP := by
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun j _ ↦ ?_⟩
    · fin_cases i <;>
        norm_num [pureBinaryExample, Matrix.mulVec, dotProduct, Fin.sum_univ_three, xIP]
    · fin_cases j <;> simp [pureBinaryExample, xIP]
    · fin_cases j <;> simp [pureBinaryExample, xIP]
    · fin_cases j
      · exact ⟨1, by simp [xIP]⟩
      · exact ⟨1, by simp [xIP]⟩
      · exact ⟨0, by simp [xIP]⟩
  have hIPOpt : pureBinaryExample.IsOptimal xIP := by
    refine ⟨hIPFeas, ?_⟩
    rw [isMinOn_iff]
    intro y hy
    have hyFeas := MILPInstance.mem_feasibleSet_iff.mp hy
    have hCov : 3 ≤ 2 * y 0 + 2 * y 1 + 2 * y 2 := by
      have h := hyFeas.isLPFeasible.b_le_mulVec 0
      rw [pureBinaryExample_A_mulVec_zero] at h
      exact h
    have hyBin : Optimization.IsBinaryVec y := by
      have hmem := hy
      rw [MILPInstance.isPureBinary_feasibleSet_eq hPure] at hmem
      exact hmem.2
    have h0 : y 0 = 0 ∨ y 0 = 1 := (Optimization.isBinary_iff (y 0)).mp (hyBin 0)
    have h1 : y 1 = 0 ∨ y 1 = 1 := (Optimization.isBinary_iff (y 1)).mp (hyBin 1)
    have h2 : y 2 = 0 ∨ y 2 = 1 := (Optimization.isBinary_iff (y 2)).mp (hyBin 2)
    rw [pureBinaryExample_obj, pureBinaryExample_obj]
    dsimp [xIP]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  refine ⟨hLPOpt, hLPNotFeas, hIPOpt, ?_⟩
  rw [pureBinaryExample_obj, pureBinaryExample_obj]
  dsimp [xLP, xIP]
  norm_num

end Papers.arxiv_2408_00718
