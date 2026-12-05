module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiping Zuo, Jiajia Guo, Biyun Sheng, Chen
   Dai, Fu Xiao, Shi Jin, "Fluid Antenna for Mobile Edge Computing", arXiv:2403.11806 (v1),
   https://arxiv.org/abs/2403.11806v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11806.ConvexityAnalysis

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Concrete Table-1 Non-Vacuity Witness and Case-2 Refutation of `Theorem:p2-1`

Constructs an explicit Table-1-scale 4-FA, 3-user, 3-path configuration satisfying all standing
and local system hypotheses (including `N ≤ M`, strict positivity, `AoAs ∈ [-π/2, π/2]`, `C1`,
`C4`, `NonzeroChannels`, exact `userRate = 1`, orthogonal matrix zero-forcing `Wᴴ * H = 1`, and
nonempty feasible sets for `P1` and `P2`), and proves concrete Case-2 refutations of
`Theorem:p2-1` (`IsConvexP2_1`) under standard Lean axioms.

## Main declarations

- `tableAntennaPos`, `tableChannels`, `tableServer`, `tableUsers`: concrete 4-FA, 3-user, 3-path
  configuration matching Table 1 scales (`λ = 0.1` m, `A = 1.5 λ`, `d₀ = λ`, `f̄_M = 10`).
- `concreteSystem_nonvacuity`: joint standing-hypothesis non-vacuity witness for `barT ≥ 55/12`.
- `witnessPt1`, `witnessPt2`: two concrete feasible `(β, f^M)` pairs differing on user 0.
- `refute_p2_1_feasibleSet_concrete`: disproves convexity of `feasibleSetP2_1` at `barT = 55/12`.
- `refute_p2_1_objective_concrete`: disproves `ConvexOn` of `objectiveP2_1` on `feasibleSetP2_1`
  at `barT = 5` (where even the midpoint remains feasible).
- `refute_theorem_p2_1_concrete`: complete concrete Case-2 disproof of `Theorem:p2-1`.

## Source correspondence

- `MA_MEC.tex:157-174` (`Theorem:p2-1`, `ProofTheorem:p2-1`, `equ:HessianMatrix`).
- `MA_MEC.tex:246-315` (`SimulationParameters` Table 1 scales).

## Formalization Notes

- Refutes `Theorem:p2-1` (`MA_MEC.tex:158-160`) on concrete positive system parameters matching
  Table 1 scales, proving non-convexity of both `feasibleSetP2_1` and `objectiveP2_1`. Downstream
  convexity-dependent claims (`MA_MEC.tex:175`, `Algorithm_IPPSO` Step 4 at `MA_MEC.tex:223`) are
  omitted without conditional wrappers.
-/

public section

namespace Papers.arxiv_2403_11806

open Matrix
open scoped ComplexConjugate

/-! ### Concrete Table-1-Scale System Configuration -/

/-- Antenna positions for `M = 4` FAs at `{0, λ}²` inside `[-1.5 λ, 1.5 λ]²` (`λ = 0.1` m,
`A = 1.5 λ = 0.15`, `d₀ = λ = 0.1`, matching Table 1 of `MA_MEC.tex`). -/
noncomputable def tableAntennaPos : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  | 1 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 10, 0]
  | 2 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1 / 10]
  | 3 => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 10, 1 / 10]

/-- Multipath channel configuration for `N = 3` users, each with `L = 3` paths and AoAs in
`[-π/2, π/2]`, yielding mutually orthogonal nonzero channel vectors `(3,±3,±3,±3)`. -/
noncomputable def tableChannels : Fin 3 → ChannelPaths 3
  | 0 =>
    { elevAoA := ![0, Real.pi / 2, Real.pi / 2]
      azimAoA := ![0, 0, Real.pi / 2]
      pathResponse := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun _ ↦ 1 }
  | 1 =>
    { elevAoA := ![Real.pi / 2, Real.pi / 2, -(Real.pi / 2)]
      azimAoA := ![Real.pi / 3, -(Real.pi / 3), Real.pi / 3]
      pathResponse := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun _ ↦ 1 }
  | 2 =>
    { elevAoA := ![Real.pi / 3, -(Real.pi / 3), Real.pi / 3]
      azimAoA := ![Real.pi / 2, Real.pi / 2, -(Real.pi / 2)]
      pathResponse := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun _ ↦ 1 }

/-- MEC server configuration with `f̄_M = 10` matching Table 1 of `MA_MEC.tex`. -/
def tableServer : MECServer :=
  { cyclesPerSample := 8
    miniBatchRatio := 1
    sgdIters := 1
    maxCpuFreq := 10
    paramRatio := 1 }

/-- User task family for `N = 3` users parameterized by latency threshold `barT`. -/
noncomputable def tableUsers (barT : ℝ) : Fin 3 → UserTask :=
  fun _ ↦
    { cyclesPerSample := 2
      dataSize := 1
      miniBatchRatio := 1
      sgdIters := 1
      localCpuFreq := 1
      txPower := 1 / 36
      maxLatency := barT }

private lemma exp_two_pi_I : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  push_cast
  simpa [mul_comm] using Complex.exp_two_pi_mul_I

private lemma exp_neg_pi_I : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
  push_cast
  calc Complex.exp (-(Real.pi : ℂ) * Complex.I)
    _ = Complex.exp (-((Real.pi : ℂ) * Complex.I)) := by ring_nf
    _ = (Complex.exp ((Real.pi : ℂ) * Complex.I))⁻¹ := Complex.exp_neg _
    _ = (-1 : ℂ)⁻¹ := by rw [Complex.exp_pi_mul_I]
    _ = -1 := by norm_num

private lemma tableChannels_fieldResp (n : Fin 3) (m : Fin 4) (l : Fin 3) :
    fieldResponseVec (1 / 10) (tableChannels n) (tableAntennaPos m) l =
      match n, m with
      | 0, _ => 1
      | 1, 0 => 1
      | 1, 1 => -1
      | 1, 2 => 1
      | 1, 3 => -1
      | 2, 0 => 1
      | 2, 1 => 1
      | 2, 2 => -1
      | 2, 3 => -1 := by
  rw [fieldResponseVec_apply, phaseDiff_def]
  fin_cases n <;> fin_cases m <;> fin_cases l <;>
    dsimp [tableChannels, tableAntennaPos, WithLp.equiv]
  all_goals
    repeat
      first
      | rw [Real.sin_neg]
      | rw [Real.cos_neg]
      | rw [Real.sin_zero]
      | rw [Real.cos_zero]
      | rw [Real.sin_pi_div_two]
      | rw [Real.cos_pi_div_two]
      | rw [Real.cos_pi_div_three]
    first
    | (refine (congrArg Complex.exp ?_).trans exp_two_pi_I; push_cast; ring1)
    | (refine (congrArg Complex.exp ?_).trans Complex.exp_pi_mul_I; push_cast; ring1)
    | (refine (congrArg Complex.exp ?_).trans exp_neg_pi_I; push_cast; ring1)
    | (refine (congrArg Complex.exp ?_).trans Complex.exp_zero; push_cast; ring1)

private lemma tableChannels_eval (n : Fin 3) :
    channelVector (1 / 10) (tableChannels n) tableAntennaPos =
      (WithLp.equiv 2 (Fin 4 → ℂ)).symm
        (match n with
         | 0 => ![3, 3, 3, 3]
         | 1 => ![3, -3, 3, -3]
         | 2 => ![3, 3, -3, -3]) := by
  ext m
  rw [channelVector_apply, Fin.sum_univ_three,
    tableChannels_fieldResp n m 0, tableChannels_fieldResp n m 1, tableChannels_fieldResp n m 2]
  fin_cases n <;> fin_cases m <;> simp [tableChannels] <;> norm_num

private lemma tableChannels_norm_sq (n : Fin 3) :
    ‖channelVector (1 / 10) (tableChannels n) tableAntennaPos‖ ^ 2 = 36 := by
  rw [tableChannels_eval n, EuclideanSpace.norm_sq_eq]
  fin_cases n <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma tableUsers_rate (barT : ℝ) (n : Fin 3) :
    userRate (1 / 10) (fun _ ↦ 3) tableChannels (tableUsers barT) 1 tableAntennaPos n = 1 := by
  have hne : channelVector (1 / 10) (tableChannels n) tableAntennaPos ≠ 0 := by
    intro h0
    have hsq := tableChannels_norm_sq n
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  rw [userRate_def, zfRate_zfCombinerVec hne, tableUsers, tableChannels_norm_sq n]
  norm_num

private lemma tableServer_isPositive : tableServer.IsPositive := by
  rw [MECServer.isPositive_iff]
  refine ⟨by norm_num [tableServer], by norm_num [tableServer], by norm_num [tableServer],
    by decide, by norm_num [tableServer], by norm_num [tableServer]⟩

private lemma tableUsers_isPositive {barT : ℝ} (hbarT : 0 < barT) (n : Fin 3) :
    (tableUsers barT n).IsPositive := by
  rw [UserTask.isPositive_iff]
  refine ⟨by norm_num [tableUsers], by norm_num [tableUsers], by norm_num [tableUsers],
    by norm_num [tableUsers], by simp [tableUsers], by norm_num [tableUsers],
    by norm_num [tableUsers], hbarT⟩

/-! ### Non-Vacuity and Concrete Refutation Theorems -/

/-- Joint standing-hypothesis non-vacuity for the Table-1-scale witness (`M = 4, N = 3, L = 3`):
confirms strict positivity, `N ≤ M`, `AoAs ∈ [-π/2, π/2]`, `C1` (`A = 1.5 λ`), `C4` (`d₀ = λ`),
`NonzeroChannels`, exact `userRate = 1`, orthogonal matrix ZF condition `Wᴴ * H = 1`, and
nonempty feasible sets for `P1` and `P2` whenever `barT ≥ 55/12`. -/
theorem concreteSystem_nonvacuity {barT : ℝ} (hbarT : 55 / 12 ≤ barT) :
    (3 : ℕ) ≤ 4 ∧
      (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 3 / 20 ∧ (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 1 ∧
      tableServer.IsPositive ∧
      (∀ n : Fin 3, (tableUsers barT n).IsPositive) ∧
      (∀ (n : Fin 3) (l : Fin 3),
        (tableChannels n).elevAoA l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        (tableChannels n).azimAoA l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) ∧
      InAntennaRegion (3 / 20) tableAntennaPos ∧
      AntennaSeparated (1 / 10) tableAntennaPos ∧
      NonzeroChannels (1 / 10) (fun _ ↦ 3) tableChannels tableAntennaPos ∧
      ((combinerMatrix (fun n : Fin 3 ↦
          zfCombinerVec (channelVector (1 / 10) (tableChannels n) tableAntennaPos)))ᴴ *
        channelMatrix (1 / 10) (fun _ ↦ 3) tableChannels tableAntennaPos = 1) ∧
      (feasibleSetP1 4 (1 / 10) (3 / 20) (1 / 10) (fun _ ↦ 3)
        tableChannels tableServer (tableUsers barT) 1).Nonempty ∧
      (feasibleSetP2 4 (1 / 10) (3 / 20) (1 / 10) (fun _ ↦ 3)
        tableChannels tableServer (tableUsers barT) 1).Nonempty := by
  have hbarTpos : 0 < barT := by linarith
  have hC1 : InAntennaRegion (3 / 20) tableAntennaPos := by
    rw [inAntennaRegion_iff]
    intro m
    rw [mem_rectDomain]
    fin_cases m <;> simp [tableAntennaPos] <;> norm_num
  have hC4 : AntennaSeparated (1 / 10) tableAntennaPos := by
    rw [antennaSeparated_iff]
    intro m k hmk
    have hsq : (1 / 10 : ℝ) ^ 2 ≤ ‖tableAntennaPos m - tableAntennaPos k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      fin_cases m <;> fin_cases k <;>
        simp [tableAntennaPos, Fin.sum_univ_two] at hmk ⊢
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hCh : NonzeroChannels (1 / 10) (fun _ ↦ 3) tableChannels tableAntennaPos := by
    rw [nonzeroChannels_iff]
    intro n h0
    have hsq := tableChannels_norm_sq n
    rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
    norm_num at hsq
  have hZF :
      (combinerMatrix (fun n : Fin 3 ↦
          zfCombinerVec (channelVector (1 / 10) (tableChannels n) tableAntennaPos)))ᴴ *
        channelMatrix (1 / 10) (fun _ ↦ 3) tableChannels tableAntennaPos = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, combinerMatrix_apply, channelMatrix_apply,
      zfCombinerVec_apply, tableChannels_norm_sq i]
    rw [tableChannels_eval i, tableChannels_eval j]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, Complex.ext_iff] <;> norm_num
  have hP1 : (tableAntennaPos, (fun _ : Fin 3 ↦ (0 : ℝ)), (fun _ : Fin 3 ↦ (1 : ℝ))) ∈
      feasibleSetP1 4 (1 / 10) (3 / 20) (1 / 10) (fun _ ↦ 3)
        tableChannels tableServer (tableUsers barT) 1 := by
    rw [mem_feasibleSetP1]
    refine ⟨hC1, ?_, ?_, hC4, hCh, ?_⟩
    · rw [isBinaryOffload_iff]
      intro _
      exact Or.inl rfl
    · rw [withinCpuBudget_iff]
      exact ⟨fun _ ↦ by norm_num, by norm_num [tableServer]⟩
    · rw [withinLatencyBound_iff]
      intro n
      rw [tableUsers_rate barT n, userLatency_def, localLatency_def, uploadLatency_def,
        uploadModelSize_def]
      norm_num [tableUsers, tableServer]
      linarith
  have hAoA : ∀ (n l : Fin 3),
      (tableChannels n).elevAoA l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
      (tableChannels n).azimAoA l ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    intro n l
    fin_cases n <;> fin_cases l <;> dsimp [tableChannels] <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  exact ⟨by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    tableServer_isPositive, tableUsers_isPositive hbarTpos, hAoA, hC1, hC4, hCh, hZF,
    ⟨_, hP1⟩, ⟨_, feasibleSetP1_subset_feasibleSetP2 _ _ _ _ _ _ _ _ _ hP1⟩⟩

/-- First counterexample point `(β₁, f₁^M)` for `P2-1` on the Table-1-scale witness. -/
noncomputable def witnessPt1 : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (fun n ↦ if n = 0 then 1 / 4 else 0, fun _ ↦ 1)

/-- Second counterexample point `(β₂, f₂^M)` for `P2-1` on the Table-1-scale witness. -/
noncomputable def witnessPt2 : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (fun n ↦ if n = 0 then 3 / 4 else 0, fun n ↦ if n = 0 then 2 else 1)

private lemma witnessPts_mem_feasible {barT : ℝ} (hbarT : 55 / 12 ≤ barT) :
    witnessPt1 ∈ feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
        (tableUsers barT) 1 tableAntennaPos ∧
      witnessPt2 ∈ feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
        (tableUsers barT) 1 tableAntennaPos := by
  rw [mem_feasibleSetP2_1, mem_feasibleSetP2_1]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [inUnitOffload_iff]
    intro n
    by_cases h : n = 0 <;> simp [witnessPt1, h]; norm_num
  · rw [withinCpuBudget_iff]
    exact ⟨fun _ ↦ by norm_num [witnessPt1], by norm_num [witnessPt1, tableServer]⟩
  · rw [withinLatencyBound_iff]
    intro n
    rw [tableUsers_rate barT n, userLatency_def, localLatency_def, uploadLatency_def,
      uploadModelSize_def, offloadLatency_def, mecExecLatency_def]
    fin_cases n <;> norm_num [witnessPt1, tableUsers, tableServer] <;> linarith
  · rw [inUnitOffload_iff]
    intro n
    by_cases h : n = 0 <;> simp [witnessPt2, h]; norm_num
  · rw [withinCpuBudget_iff]
    refine ⟨fun n ↦ ?_, ?_⟩
    · by_cases h : n = 0 <;> simp [witnessPt2, h]
    · simp [witnessPt2, tableServer, Fin.sum_univ_three]
      norm_num
  · rw [withinLatencyBound_iff]
    intro n
    rw [tableUsers_rate barT n, userLatency_def, localLatency_def, uploadLatency_def,
      uploadModelSize_def, offloadLatency_def, mecExecLatency_def]
    fin_cases n <;> norm_num [witnessPt2, tableUsers, tableServer] <;> linarith

/-- Concrete Case-2 refutation of feasible-set convexity for `P2-1` on the Table-1-scale witness
with `T̄_n = 55/12`: both `witnessPt1` and `witnessPt2` are feasible, whereas their midpoint
violates `C5` (`14/3 > 55/12`). -/
theorem refute_p2_1_feasibleSet_concrete :
    ¬ Convex ℝ (feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
      (tableUsers (55 / 12)) 1 tableAntennaPos) := by
  have ⟨hw1, hw2⟩ := witnessPts_mem_feasible (le_refl (55 / 12))
  refine feasibleSetP2_1_not_convex_of_mid_violates (1 / 10) (fun _ ↦ 3) tableChannels
    tableServer (tableUsers (55 / 12)) 1 tableAntennaPos (0 : Fin 3) hw1 hw2 ?_
  rw [tableUsers_rate (55 / 12) 0, userLatency_def, localLatency_def, uploadLatency_def,
    uploadModelSize_def, offloadLatency_def, mecExecLatency_def]
  norm_num [witnessPt1, witnessPt2, tableUsers, tableServer]

/-- Concrete Case-2 refutation of objective convexity for `P2-1` on the Table-1-scale witness
with generous latency bound `T̄_n = 5`, where `witnessPt1`, `witnessPt2`, and their midpoint all
remain strictly feasible. -/
theorem refute_p2_1_objective_concrete :
    (1 / 2 : ℝ) • witnessPt1 + (1 / 2 : ℝ) • witnessPt2 ∈
        feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
          (tableUsers 5) 1 tableAntennaPos ∧
      ¬ ConvexOn ℝ (feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
          (tableUsers 5) 1 tableAntennaPos)
        (objectiveP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
          (tableUsers 5) 1 tableAntennaPos) := by
  have ⟨hw1, hw2⟩ := witnessPts_mem_feasible (by norm_num : (55 / 12 : ℝ) ≤ 5)
  have hmid_mem : (1 / 2 : ℝ) • witnessPt1 + (1 / 2 : ℝ) • witnessPt2 ∈
      feasibleSetP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
        (tableUsers 5) 1 tableAntennaPos := by
    rw [mem_feasibleSetP2_1]
    refine ⟨?_, ?_, ?_⟩
    · rw [inUnitOffload_iff]
      intro n
      fin_cases n <;> simp [witnessPt1, witnessPt2]; norm_num
    · rw [withinCpuBudget_iff]
      refine ⟨fun n ↦ ?_, ?_⟩
      · fin_cases n <;> simp [witnessPt1, witnessPt2]; norm_num
      · simp [witnessPt1, witnessPt2, tableServer, Fin.sum_univ_three]
        norm_num
    · rw [withinLatencyBound_iff]
      intro n
      rw [tableUsers_rate 5 n, userLatency_def, localLatency_def, uploadLatency_def,
        uploadModelSize_def, offloadLatency_def, mecExecLatency_def]
      fin_cases n <;> norm_num [witnessPt1, witnessPt2, tableUsers, tableServer]
  refine ⟨hmid_mem, ?_⟩
  exact objectiveP2_1_not_convexOn_of_two_feasible (1 / 10) (fun _ ↦ 3) tableChannels
    tableServer (tableUsers 5) 1 tableServer_isPositive
    (tableUsers_isPositive (by norm_num : (0 : ℝ) < 5))
    tableAntennaPos (0 : Fin 3) hw1 hw2
    (by simp [witnessPt1]) (by simp [witnessPt2]) (by simp [witnessPt1, witnessPt2])
    (fun n hn ↦ by simp [witnessPt1, witnessPt2, hn])
    (fun n hn ↦ by simp [witnessPt1, witnessPt2, hn])

/-- Complete Case-2 disproof of `Theorem:p2-1` (`IsConvexP2_1`) on the Table-1-scale witness for
both `T̄_n = 55/12` (failing both feasible-set convexity and objective convexity) and `T̄_n = 5`
(where even the midpoint is feasible yet the objective fails convexity). -/
theorem refute_theorem_p2_1_concrete :
    ¬ IsConvexP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
        (tableUsers (55 / 12)) 1 tableAntennaPos ∧
      ¬ IsConvexP2_1 (1 / 10) (fun _ ↦ 3) tableChannels tableServer
        (tableUsers 5) 1 tableAntennaPos := by
  refine ⟨fun h ↦ refute_p2_1_feasibleSet_concrete ((isConvexP2_1_iff ..).mp h).1,
    fun h ↦ refute_p2_1_objective_concrete.2 ((isConvexP2_1_iff ..).mp h).2⟩

end Papers.arxiv_2403_11806
