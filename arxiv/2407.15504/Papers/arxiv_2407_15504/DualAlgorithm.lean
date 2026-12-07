module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alliot Nagle, Adway Girish, Marco
   Bondaschi, Michael Gastpar, Ashok Vardhan Makkuva, Hyeji Kim, "Fundamental Limits of Prompt
   Compression: A Rate-Distortion Framework for Black-Box Language Models", arXiv:2407.15504
   (v2), https://arxiv.org/abs/2407.15504v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_15504.PrimalDualLP
public import Papers.arxiv_2407_15504.ConvexEnvelope

import Mathlib.Tactic

/-!
# Dual Breakpoint Algorithm and Worked Two-Prompt Example

Exactness of the dual breakpoint algorithm for separable simplex-constrained linear programs and
query-agnostic prompt compression, together with a complete verification of the worked two-prompt
example from `arXiv:2407.15504v2`.

## Main declarations

* **Dual LP breakpoint algorithm**: `dualAlgBranchRate`, `dualAlgBranchRate_def`,
  `dualAlgBranchDist`, `dualAlgBranchDist_def`, `dualAlgLambdaEReal`, `dualAlgLambdaEReal_def`,
  `dualAlgCandEReal`, `dualAlgCandEReal_def`, `dualLPSolverEReal`, `dualLPSolverEReal_def`,
  `dualAlgLambdaReal`, `dualAlgLambdaReal_def`, `dualAlgCandReal`, `dualAlgCandReal_def`,
  `dualLPSolver`, `dualLPSolver_def`, `dualAlgBranchRate_zero_eq_separableMinRate`,
  `dualAlgCandReal_eq_separableDualObj`, `dualLPSolver_eq_separableDualVal`,
  `dualLPSolver_eq_separableLPVal`, `dualLPSolverEReal_eq_coe_dualLPSolver`,
  `dualLPSolverEReal_eq_separableDualValEReal`.
* **Query-agnostic prompt compression wrappers**: `agnosticDualLPSolver`,
  `agnosticDualLPSolver_def`, `agnosticDualLPSolver_eq_agnosticDualLP`,
  `agnosticDualLPSolver_eq_distortionRate`, `agnosticDualLPSolverEReal`,
  `agnosticDualLPSolverEReal_def`, `agnosticDualLPSolverEReal_eq_distortionRateEReal`.
* **Worked two-prompt example**: `ExamplePromptIdx`, `ExampleCand`, `exampleRate`, `exampleDist`,
  `exampleDist_nonneg`, `exampleMinRate_eq`, `exampleDualObj_three_halves`,
  `exampleDualObj_one`, `exampleDualObj_one_half`, `exampleDualObj_zero`, `exampleHull_zero`,
  `exampleHull_one`, `exampleHullSlopes_zero`, `exampleHullSlopes_one`,
  `exampleMergedFinSlopes`, `exampleTable1_minimizers`,
  `example_eq_of_mem_Icc_three_tenths_four_tenths`,
  `example_eq_of_mem_Icc_four_tenths_six_tenths`,
  `example_eq_of_mem_Icc_six_tenths_eight_tenths`, `example_eq_of_le_eight_tenths`,
  `example_val_three_tenths`, `example_val_four_tenths`, `example_val_six_tenths`,
  `example_val_eight_tenths`, `example_val_one`, `example_ereal_eq_top_of_lt`.

## Source correspondence

* Section 3.2 Algorithm 1 (`sections/rate_dist.tex`) and Appendix A.2
  (`sections/app-proofs.tex`): `dualAlgBranchRate`,
  `dualAlgBranchDist`, `dualAlgLambdaEReal`, `dualAlgCandEReal`, `dualLPSolverEReal`,
  `dualAlgLambdaReal`, `dualAlgCandReal`, `dualLPSolver`,
  `dualAlgBranchRate_zero_eq_separableMinRate`, `dualAlgCandReal_eq_separableDualObj`,
  `dualLPSolver_eq_separableDualVal`, `dualLPSolver_eq_separableLPVal`,
  `dualLPSolverEReal_eq_coe_dualLPSolver`, `dualLPSolverEReal_eq_separableDualValEReal`,
  `agnosticDualLPSolver`, `agnosticDualLPSolver_eq_agnosticDualLP`,
  `agnosticDualLPSolver_eq_distortionRate`.
* Appendix A.2 worked example (`sections/app-proofs.tex` lines 102–154, Figure 8
  `\label{fig: algo_example}`, Table 1 `\label{tab: example_vals}`,
  `tikz_figs/algo_example_big.tex`): `ExamplePromptIdx`, `ExampleCand`, `exampleRate`,
  `exampleDist`, `exampleDist_nonneg`, `exampleMinRate_eq`, `exampleDualObj_three_halves`,
  `exampleDualObj_one`, `exampleDualObj_one_half`, `exampleDualObj_zero`, `exampleHull_zero`,
  `exampleHull_one`, `exampleHullSlopes_zero`, `exampleHullSlopes_one`,
  `exampleMergedFinSlopes`, `exampleTable1_minimizers`, `example_val_three_tenths`,
  `example_val_four_tenths`, `example_val_six_tenths`, `example_val_eight_tenths`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2407_15504

/-! ### Dual breakpoint algorithm for separable simplex-constrained LPs -/

section DualAlgorithm

variable {ι : Type*} [Fintype ι]
variable {M : ι → Type*} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

instance instNeZeroLengthMergedFinSlopes (r d : ∀ i, M i → ℝ) :
    NeZero (mergedFinSlopes r d).length :=
  ⟨(List.length_pos_of_ne_nil mergedFinSlopes_ne_nil).ne'⟩

/-- Total rate of the interval-optimal branch across all blocks on merged interval `j`. -/
noncomputable def dualAlgBranchRate (r d : ∀ i, M i → ℝ)
    (j : Fin (mergedFinSlopes r d).length) : ℝ :=
  ∑ i : ι, r i (intervalMinimizer r d i j)

theorem dualAlgBranchRate_def (r d : ∀ i, M i → ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgBranchRate r d j = ∑ i : ι, r i (intervalMinimizer r d i j) :=
  rfl

/-- Total distortion of the interval-optimal branch across all blocks on merged interval `j`. -/
noncomputable def dualAlgBranchDist (r d : ∀ i, M i → ℝ)
    (j : Fin (mergedFinSlopes r d).length) : ℝ :=
  ∑ i : ι, d i (intervalMinimizer r d i j)

theorem dualAlgBranchDist_def (r d : ∀ i, M i → ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgBranchDist r d j = ∑ i : ι, d i (intervalMinimizer r d i j) :=
  rfl

/-- Extended-real optimal dual multiplier selected on merged interval `j`. -/
noncomputable def dualAlgLambdaEReal (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) : EReal :=
  if R < dualAlgBranchRate r d j then
    (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length])
  else
    (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length])

theorem dualAlgLambdaEReal_def (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgLambdaEReal r d R j =
      if R < dualAlgBranchRate r d j then
        (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length])
      else
        (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) :=
  rfl

/-- Extended-real candidate dual objective value on merged interval `j`. -/
noncomputable def dualAlgCandEReal (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) : EReal :=
  (dualAlgBranchDist r d j : EReal) +
    dualAlgLambdaEReal r d R j * ((dualAlgBranchRate r d j - R : ℝ) : EReal)

theorem dualAlgCandEReal_def (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgCandEReal r d R j =
      (dualAlgBranchDist r d j : EReal) +
        dualAlgLambdaEReal r d R j * ((dualAlgBranchRate r d j - R : ℝ) : EReal) :=
  rfl

/-- Extended-real dual breakpoint algorithm output maximizing over all merged intervals. -/
noncomputable def dualLPSolverEReal (r d : ∀ i, M i → ℝ) (R : ℝ) : EReal :=
  (Finset.univ.image fun j : Fin (mergedFinSlopes r d).length ↦
    dualAlgCandEReal r d R j).max' (Finset.univ_nonempty.image _)

theorem dualLPSolverEReal_def (r d : ∀ i, M i → ℝ) (R : ℝ) :
    dualLPSolverEReal r d R =
      (Finset.univ.image fun j : Fin (mergedFinSlopes r d).length ↦
        dualAlgCandEReal r d R j).max' (Finset.univ_nonempty.image _) :=
  rfl

/-- Real-valued optimal dual multiplier selected on merged interval `j`. -/
noncomputable def dualAlgLambdaReal (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) : ℝ :=
  if R < dualAlgBranchRate r d j then
    match hj : j.1 with
    | 0 => 0
    | k + 1 => (mergedFinSlopes r d)[k]'(by omega)
  else
    (mergedFinSlopes r d)[j.1]'j.2

theorem dualAlgLambdaReal_def (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgLambdaReal r d R j =
      if R < dualAlgBranchRate r d j then
        match hj : j.1 with
        | 0 => 0
        | k + 1 => (mergedFinSlopes r d)[k]'(by omega)
      else
        (mergedFinSlopes r d)[j.1]'j.2 :=
  rfl

/-- Real-valued candidate dual objective value on merged interval `j`. -/
noncomputable def dualAlgCandReal (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) : ℝ :=
  - dualAlgLambdaReal r d R j * R +
    ∑ i : ι, (d i (intervalMinimizer r d i j) +
      dualAlgLambdaReal r d R j * r i (intervalMinimizer r d i j))

theorem dualAlgCandReal_def (r d : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) :
    dualAlgCandReal r d R j =
      - dualAlgLambdaReal r d R j * R +
        ∑ i : ι, (d i (intervalMinimizer r d i j) +
          dualAlgLambdaReal r d R j * r i (intervalMinimizer r d i j)) :=
  rfl

/-- Real-valued dual breakpoint algorithm output maximizing over all merged intervals. -/
noncomputable def dualLPSolver (r d : ∀ i, M i → ℝ) (R : ℝ) : ℝ :=
  (Finset.univ.image fun j : Fin (mergedFinSlopes r d).length ↦
    dualAlgCandReal r d R j).max' (Finset.univ_nonempty.image _)

theorem dualLPSolver_def (r d : ∀ i, M i → ℝ) (R : ℝ) :
    dualLPSolver r d R =
      (Finset.univ.image fun j : Fin (mergedFinSlopes r d).length ↦
        dualAlgCandReal r d R j).max' (Finset.univ_nonempty.image _) :=
  rfl

/-- On the top merged interval, the branch rate equals `separableMinRate r`. -/
theorem dualAlgBranchRate_zero_eq_separableMinRate (r d : ∀ i, M i → ℝ) :
    dualAlgBranchRate r d ⟨0, List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil)⟩ =
      separableMinRate r := by
  rw [dualAlgBranchRate_def, separableMinRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun v hv ↦ ?_
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    exact intervalMinimizer_zero_min_rate i m
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private lemma dualAlgLambdaReal_spec (r d : ∀ i, M i → ℝ) {R : ℝ}
    (hR : separableMinRate r ≤ R) (j : Fin (mergedFinSlopes r d).length) :
    0 ≤ dualAlgLambdaReal r d R j ∧
      (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) ≤
        (dualAlgLambdaReal r d R j : EReal) ∧
      (dualAlgLambdaReal r d R j : EReal) ≤
        (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length]) ∧
      (dualAlgLambdaReal r d R j : EReal) = dualAlgLambdaEReal r d R j := by
  have hlen := mergedLambdasEReal_length (r := r) (d := d)
  rw [dualAlgLambdaReal_def, dualAlgLambdaEReal_def]
  split_ifs with hlt
  · have hj0 : j.1 ≠ 0 := by
      intro hj_eq
      have hj_fin : j = ⟨0, List.length_pos_of_ne_nil mergedFinSlopes_ne_nil⟩ := Fin.ext hj_eq
      rw [hj_fin, dualAlgBranchRate_zero_eq_separableMinRate] at hlt
      exact not_lt_of_ge hR hlt
    rcases Nat.exists_eq_succ_of_ne_zero hj0 with ⟨k, hk⟩
    have hk_lt : k < (mergedFinSlopes r d).length := by omega
    have hval : (match hj : j.1 with
        | 0 => (0 : ℝ)
        | k' + 1 => (mergedFinSlopes r d)[k']'(by omega)) = (mergedFinSlopes r d)[k]'hk_lt := by
      split
      · omega
      · rename_i k' _
        have hk' : k' = k := by omega
        subst hk'
        rfl
    rw [hval]
    have hcoe : ((mergedFinSlopes r d)[k]'hk_lt : EReal) =
        (mergedLambdasEReal r d)[j.1]'(by omega) := by
      have h1 : (mergedLambdasEReal r d)[j.1]'(by omega) =
          (mergedLambdasEReal r d)[k + 1]'(by omega) := by
        congr 1
      rw [h1]
      simp [mergedLambdasEReal_def]
    refine ⟨mergedFinSlopes_nonneg ⟨k, hk_lt⟩, ?_, ?_, hcoe⟩
    · rw [hcoe]
      exact le_of_lt (mergedLambdasEReal_strictAnti ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))
    · rw [hcoe]
  · have hcoe : ((mergedFinSlopes r d)[j.1]'j.2 : EReal) =
        (mergedLambdasEReal r d)[j.1 + 1]'(by omega) := by
      simp [mergedLambdasEReal_def]
    refine ⟨mergedFinSlopes_nonneg j, ?_, ?_, hcoe⟩
    · rw [hcoe]
    · rw [hcoe]
      exact le_of_lt (mergedLambdasEReal_strictAnti ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩
        (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1)))

private lemma separableDualObj_eq_on_interval (d r : ∀ i, M i → ℝ) (R : ℝ)
    (j : Fin (mergedFinSlopes r d).length) {lam : ℝ} (h0 : 0 ≤ lam)
    (hlo : (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) ≤
      (lam : EReal))
    (hhi : (lam : EReal) ≤
      (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length])) :
    separableDualObj d r R lam =
      dualAlgBranchDist r d j + lam * (dualAlgBranchRate r d j - R) := by
  rw [separableDualObj_def, dualAlgBranchDist_def, dualAlgBranchRate_def]
  have hsum :
      ∑ i : ι, (Finset.univ.image fun m ↦ d i m + lam * r i m).min'
          (Finset.univ_nonempty.image _) =
        ∑ i : ι, (d i (intervalMinimizer r d i j) + lam * r i (intervalMinimizer r d i j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · refine Finset.le_min' _ _ _ fun v hv ↦ ?_
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact intervalMinimizer_minimizes j h0 hlo hhi i m
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- For every `j`, when `separableMinRate r ≤ R`, the selected multiplier `dualAlgLambdaReal` is
nonnegative and `dualAlgCandReal` equals `separableDualObj` evaluated at `dualAlgLambdaReal`. -/
theorem dualAlgCandReal_eq_separableDualObj (r d : ∀ i, M i → ℝ) {R : ℝ}
    (hR : separableMinRate r ≤ R) (j : Fin (mergedFinSlopes r d).length) :
    0 ≤ dualAlgLambdaReal r d R j ∧
      dualAlgCandReal r d R j = separableDualObj d r R (dualAlgLambdaReal r d R j) := by
  obtain ⟨h0, hlo, hhi, _⟩ := dualAlgLambdaReal_spec r d hR j
  refine ⟨h0, ?_⟩
  rw [separableDualObj_eq_on_interval d r R j h0 hlo hhi, dualAlgCandReal_def,
    dualAlgBranchDist_def, dualAlgBranchRate_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma exists_merged_interval_of_nonneg (r d : ∀ i, M i → ℝ) {lam : ℝ} (h0 : 0 ≤ lam) :
    ∃ j : Fin (mergedFinSlopes r d).length,
      (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) ≤ (lam : EReal) ∧
      (lam : EReal) ≤ (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length]) := by
  have hlen := mergedLambdasEReal_length (r := r) (d := d)
  have hpos := List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil (r := r) (d := d))
  let j0 : Fin (mergedFinSlopes r d).length := ⟨0, hpos⟩
  let S := Finset.univ.filter (fun j : Fin (mergedFinSlopes r d).length ↦
    (lam : EReal) ≤ (mergedLambdasEReal r d)[j.1]'(by omega))
  have hj0_mem : j0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have htop : (mergedLambdasEReal r d)[j0.1]'(by omega) = ⊤ := by
      simp [mergedLambdasEReal_def, j0]
    rw [htop]
    exact le_top
  let j := S.max' ⟨j0, hj0_mem⟩
  have hhi : (lam : EReal) ≤ (mergedLambdasEReal r d)[j.1]'(by omega) :=
    (Finset.mem_filter.mp (S.max'_mem ⟨j0, hj0_mem⟩)).2
  refine ⟨j, ?_, hhi⟩
  rcases eq_or_lt_of_le (by omega : j.1 + 1 ≤ (mergedFinSlopes r d).length) with heq | hlt
  · have hlast : (mergedLambdasEReal r d)[j.1 + 1]'(by omega) = 0 := by
      have hj_eq : j.1 = (mergedFinSlopes r d).length - 1 := by omega
      have h1 : (mergedLambdasEReal r d)[j.1 + 1]'(by omega) =
          ((mergedFinSlopes r d)[j.1]'j.2 : EReal) := by
        simp [mergedLambdasEReal_def]
      have h2 : (mergedFinSlopes r d)[j.1]'j.2 = 0 := by
        have h3 : (mergedFinSlopes r d)[j.1]'j.2 =
            (mergedFinSlopes r d)[(mergedFinSlopes r d).length - 1]'(
              Nat.sub_lt hpos Nat.zero_lt_one) := by
          congr 1
        exact h3.trans mergedFinSlopes_last
      rw [h1, h2, EReal.coe_zero]
    rw [hlast]
    exact EReal.coe_nonneg.mpr h0
  · have hnot : (⟨j.1 + 1, hlt⟩ : Fin (mergedFinSlopes r d).length) ∉ S := by
      intro hmem
      have hle := S.le_max' ⟨j.1 + 1, hlt⟩ hmem
      simp only [Fin.le_def] at hle
      omega
    by_contra hlt_lam
    push Not at hlt_lam
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt hlt_lam⟩)

/-- Exactness of the real-valued dual breakpoint algorithm against `separableDualVal` whenever
`separableMinRate r ≤ R`. -/
theorem dualLPSolver_eq_separableDualVal (r d : ∀ i, M i → ℝ) {R : ℝ}
    (hR : separableMinRate r ≤ R) :
    dualLPSolver r d R = separableDualVal d r R := by
  refine le_antisymm ?_ ?_
  · rw [dualLPSolver_def]
    refine Finset.max'_le _ _ _ fun v hv ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hlam, heq⟩ := dualAlgCandReal_eq_separableDualObj r d hR j
    rw [heq]
    exact separableDualObj_le_separableDualVal hR hlam
  · refine separableDualVal_le_of_forall_le fun lam h0 ↦ ?_
    obtain ⟨j, hlo, hhi⟩ := exists_merged_interval_of_nonneg r d h0
    rw [separableDualObj_eq_on_interval d r R j h0 hlo hhi]
    obtain ⟨_, hlo_j, hhi_j, _⟩ := dualAlgLambdaReal_spec r d hR j
    have hcand_eq : dualAlgCandReal r d R j =
        dualAlgBranchDist r d j + dualAlgLambdaReal r d R j * (dualAlgBranchRate r d j - R) := by
      rw [dualAlgCandReal_def, dualAlgBranchDist_def, dualAlgBranchRate_def,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hmul : lam * (dualAlgBranchRate r d j - R) ≤
        dualAlgLambdaReal r d R j * (dualAlgBranchRate r d j - R) := by
      by_cases hlt : R < dualAlgBranchRate r d j
      · have hle_lam : lam ≤ dualAlgLambdaReal r d R j := by
          rw [← EReal.coe_le_coe_iff]
          have hlam_eq : (dualAlgLambdaReal r d R j : EReal) =
              (mergedLambdasEReal r d)[j.1]'(by simp [mergedLambdasEReal_length]) := by
            have hspec := (dualAlgLambdaReal_spec r d hR j).2.2.2
            rw [dualAlgLambdaEReal_def] at hspec
            split_ifs at hspec
            exact hspec
          rw [hlam_eq]
          exact hhi
        exact mul_le_mul_of_nonneg_right hle_lam (sub_nonneg.mpr (le_of_lt hlt))
      · have hlam_le : dualAlgLambdaReal r d R j ≤ lam := by
          rw [← EReal.coe_le_coe_iff]
          have hlam_eq : (dualAlgLambdaReal r d R j : EReal) =
              (mergedLambdasEReal r d)[j.1 + 1]'(by simp [mergedLambdasEReal_length]) := by
            have hspec := (dualAlgLambdaReal_spec r d hR j).2.2.2
            rw [dualAlgLambdaEReal_def] at hspec
            split_ifs at hspec
            exact hspec
          rw [hlam_eq]
          exact hlo
        exact mul_le_mul_of_nonpos_right hlam_le (sub_nonpos.mpr (not_lt.mp hlt))
    have hle_cand : dualAlgBranchDist r d j + lam * (dualAlgBranchRate r d j - R) ≤
        dualAlgCandReal r d R j := by
      linarith
    rw [dualLPSolver_def]
    exact hle_cand.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- Exactness of the real-valued dual breakpoint algorithm against the primal LP optimal value
`separableLPVal` whenever `d` is nonnegative and `separableMinRate r ≤ R`. -/
theorem dualLPSolver_eq_separableLPVal (r d : ∀ i, M i → ℝ) {R : ℝ}
    (hd : ∀ i m, 0 ≤ d i m) (hR : separableMinRate r ≤ R) :
    dualLPSolver r d R = separableLPVal d r R := by
  rw [dualLPSolver_eq_separableDualVal r d hR, separableLPVal_eq_separableDualVal d r hd hR]

/-- Whenever `separableMinRate r ≤ R`, `dualLPSolverEReal` coincides with the coercion of
`dualLPSolver`. -/
theorem dualLPSolverEReal_eq_coe_dualLPSolver (r d : ∀ i, M i → ℝ) {R : ℝ}
    (hR : separableMinRate r ≤ R) :
    dualLPSolverEReal r d R = (dualLPSolver r d R : EReal) := by
  have hcand : ∀ j : Fin (mergedFinSlopes r d).length,
      dualAlgCandEReal r d R j = (dualAlgCandReal r d R j : EReal) := by
    intro j
    have hlam := (dualAlgLambdaReal_spec r d hR j).2.2.2
    have hreal : dualAlgCandReal r d R j =
        dualAlgBranchDist r d j +
          dualAlgLambdaReal r d R j * (dualAlgBranchRate r d j - R) := by
      rw [dualAlgCandReal_def, dualAlgBranchDist_def, dualAlgBranchRate_def,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [dualAlgCandEReal_def, ← hlam, hreal, EReal.coe_add, EReal.coe_mul]
  refine le_antisymm ?_ ?_
  · rw [dualLPSolverEReal_def]
    refine Finset.max'_le _ _ _ fun v hv ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    rw [hcand j, EReal.coe_le_coe_iff, dualLPSolver_def]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · have hmem := (Finset.univ.image fun j : Fin (mergedFinSlopes r d).length ↦
        dualAlgCandReal r d R j).max'_mem (Finset.univ_nonempty.image _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [dualLPSolver_def, ← hj, ← hcand j, dualLPSolverEReal_def]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Extended real-valued exactness of the dual breakpoint algorithm against `separableDualValEReal`
for all `R : ℝ` (including infeasible `R < separableMinRate r`, where both sides equal `⊤`). -/
theorem dualLPSolverEReal_eq_separableDualValEReal (r d : ∀ i, M i → ℝ) (R : ℝ) :
    dualLPSolverEReal r d R = separableDualValEReal d r R := by
  by_cases hR : separableMinRate r ≤ R
  · rw [dualLPSolverEReal_eq_coe_dualLPSolver r d hR, dualLPSolver_eq_separableDualVal r d hR]
    obtain ⟨z, hz⟩ := exists_separableLPFeasible_of_ge hR
    have hbdd : BddAbove {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ separableDualObj d r R lam = v} :=
      ⟨separableLPObj d z, by rintro _ ⟨lam, hlam, rfl⟩; exact separable_weak_duality hz hlam⟩
    have hne : {v : ℝ | ∃ lam : ℝ, 0 ≤ lam ∧ separableDualObj d r R lam = v}.Nonempty :=
      ⟨separableDualObj d r R 0, 0, le_rfl, rfl⟩
    refine le_antisymm ?_ ?_
    · have htop : separableDualValEReal d r R ≠ ⊤ := by
        have hle_top : separableDualValEReal d r R ≤ (separableLPObj d z : EReal) := by
          rw [separableDualValEReal_def]
          exact iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr (separable_weak_duality hz lam.2)
        exact ne_of_lt (lt_of_le_of_lt hle_top (EReal.coe_lt_top _))
      have hbot : separableDualValEReal d r R ≠ ⊥ := by
        have hge_bot : (separableDualObj d r R 0 : EReal) ≤ separableDualValEReal d r R := by
          rw [separableDualValEReal_def]
          exact le_iSup_of_le ⟨0, le_rfl⟩ le_rfl
        exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hge_bot)
      rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff, separableDualVal_def]
      refine csSup_le hne ?_
      rintro _ ⟨lam, hlam, rfl⟩
      have hle : (separableDualObj d r R lam : EReal) ≤ separableDualValEReal d r R := by
        rw [separableDualValEReal_def]
        exact le_iSup_of_le ⟨lam, hlam⟩ le_rfl
      simpa using EReal.toReal_le_toReal hle (EReal.coe_ne_bot _) htop
    · rw [separableDualValEReal_def]
      refine iSup_le fun lam ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [separableDualVal_def]
      exact le_csSup hbdd ⟨lam.1, lam.2, rfl⟩
  · push Not at hR
    have hpos := List.length_pos_of_ne_nil (mergedFinSlopes_ne_nil (r := r) (d := d))
    let j0 : Fin (mergedFinSlopes r d).length := ⟨0, hpos⟩
    have hrate0 : dualAlgBranchRate r d j0 = separableMinRate r :=
      dualAlgBranchRate_zero_eq_separableMinRate r d
    have hlt0 : R < dualAlgBranchRate r d j0 := hrate0 ▸ hR
    have hlam0 : dualAlgLambdaEReal r d R j0 = ⊤ := by
      rw [dualAlgLambdaEReal_def]
      split_ifs
      simp [mergedLambdasEReal_def, j0]
    have hcand0 : dualAlgCandEReal r d R j0 = ⊤ := by
      rw [dualAlgCandEReal_def, hlam0]
      have hdiff_pos : (0 : EReal) < ((dualAlgBranchRate r d j0 - R : ℝ) : EReal) :=
        EReal.coe_pos.mpr (sub_pos.mpr hlt0)
      rw [EReal.top_mul_of_pos hdiff_pos, EReal.coe_add_top]
    have hLHS : dualLPSolverEReal r d R = ⊤ := by
      rw [eq_top_iff, ← hcand0, dualLPSolverEReal_def]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j0))
    have hRHS : separableDualValEReal d r R = ⊤ := by
      rw [separableDualValEReal_def, eq_top_iff, top_le_iff, iSup_eq_top]
      let lamBase := (mergedFinSlopes r d)[0]'hpos
      have hlamBase0 : 0 ≤ lamBase := mergedFinSlopes_nonneg j0
      have hformula : ∀ lam : ℝ, lamBase ≤ lam →
          separableDualObj d r R lam =
            dualAlgBranchDist r d j0 + lam * (separableMinRate r - R) := by
        intro lam hlam
        have h0 : 0 ≤ lam := hlamBase0.trans hlam
        have hlo : (mergedLambdasEReal r d)[j0.1 + 1]'(by simp [mergedLambdasEReal_length]) ≤
            (lam : EReal) := by
          have h1 : (mergedLambdasEReal r d)[j0.1 + 1]'(by simp [mergedLambdasEReal_length]) =
              (lamBase : EReal) := by
            simp [mergedLambdasEReal_def, j0, lamBase]
          rw [h1, EReal.coe_le_coe_iff]
          exact hlam
        have hhi : (lam : EReal) ≤
            (mergedLambdasEReal r d)[j0.1]'(by simp [mergedLambdasEReal_length]) := by
          have h1 : (mergedLambdasEReal r d)[j0.1]'(by simp [mergedLambdasEReal_length]) = ⊤ := by
            simp [mergedLambdasEReal_def, j0]
          rw [h1]
          exact le_top
        rw [separableDualObj_eq_on_interval d r R j0 h0 hlo hhi, hrate0]
      intro b hb
      induction b using EReal.rec with
      | bot =>
        exact ⟨⟨lamBase, hlamBase0⟩, EReal.bot_lt_coe _⟩
      | coe c =>
        have hdiff_pos : 0 < separableMinRate r - R := sub_pos.mpr hR
        let lamVal : ℝ :=
          max lamBase ((c + 1 - dualAlgBranchDist r d j0) / (separableMinRate r - R))
        have hlam_ge : lamBase ≤ lamVal := le_max_left _ _
        refine ⟨⟨lamVal, hlamBase0.trans hlam_ge⟩, EReal.coe_lt_coe_iff.mpr ?_⟩
        rw [hformula lamVal hlam_ge]
        have hdiv : (c + 1 - dualAlgBranchDist r d j0) / (separableMinRate r - R) ≤ lamVal :=
          le_max_right _ _
        have hmul : c + 1 - dualAlgBranchDist r d j0 ≤ lamVal * (separableMinRate r - R) :=
          (div_le_iff₀ hdiff_pos).mp hdiv
        linarith
      | top => exact absurd hb (lt_irrefl _)
    rw [hLHS, hRHS]

/-- Dual breakpoint algorithm instantiated for query-agnostic prompt compression. -/
noncomputable def agnosticDualLPSolver {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ) (R : ℝ) : ℝ :=
  dualLPSolver (agnosticRateVec len P_XQY) (agnosticDistVec len P_XQY llm d) R

theorem agnosticDualLPSolver_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ) (R : ℝ) :
    agnosticDualLPSolver len P_XQY llm d R =
      dualLPSolver (agnosticRateVec len P_XQY) (agnosticDistVec len P_XQY llm d) R :=
  rfl

/-- Exactness of the dual breakpoint algorithm against `agnosticDualLP` whenever
`minAchievableRate len P_XQY ≤ R`. -/
theorem agnosticDualLPSolver_eq_agnosticDualLP {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y)
    (d : Y → PMF Y → ℝ) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    agnosticDualLPSolver len P_XQY llm d R = agnosticDualLP len P_XQY llm d R := by
  rw [agnosticDualLPSolver_def, agnosticDualLP_def,
    dualLPSolver_eq_separableDualVal _ _ (by rwa [separableMinRate_agnosticRateVec_eq])]

/-- Exactness of the dual breakpoint algorithm for the query-agnostic operational
distortion-rate function whenever `d` is nonnegative and `minAchievableRate len P_XQY ≤ R`. -/
theorem agnosticDualLPSolver_eq_distortionRate {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) {d : Y → PMF Y → ℝ}
    (hd : ∀ y p, 0 ≤ d y p) {R : ℝ} (hR : minAchievableRate len P_XQY ≤ R) :
    agnosticDualLPSolver len P_XQY llm d R = distortionRate len P_XQY llm d R := by
  rw [agnosticDualLPSolver_eq_agnosticDualLP len P_XQY llm d hR,
    (distortionRate_eq_agnosticDualLP len P_XQY llm hd hR).1]

/-- Extended real-valued dual breakpoint algorithm instantiated for query-agnostic prompt
compression. -/
noncomputable def agnosticDualLPSolverEReal {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ) (R : ℝ) : EReal :=
  dualLPSolverEReal (agnosticRateVec len P_XQY) (agnosticDistVec len P_XQY llm d) R

theorem agnosticDualLPSolverEReal_def {X Q Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Q] [Fintype Y] (len : X → ℕ) (P_XQY : PMF (X × Q × Y))
    (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ) (R : ℝ) :
    agnosticDualLPSolverEReal len P_XQY llm d R =
      dualLPSolverEReal (agnosticRateVec len P_XQY) (agnosticDistVec len P_XQY llm d) R :=
  rfl

/-- Extended real-valued exactness of the dual breakpoint algorithm for query-agnostic prompt
compression across all rate budgets `R : ℝ`. -/
theorem agnosticDualLPSolverEReal_eq_distortionRateEReal {X Q Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Q] [Fintype Y]
    (len : X → ℕ) (P_XQY : PMF (X × Q × Y)) (llm : X → Q → PMF Y) (d : Y → PMF Y → ℝ)
    (R : ℝ) :
    agnosticDualLPSolverEReal len P_XQY llm d R = distortionRateEReal len P_XQY llm d R := by
  rw [agnosticDualLPSolverEReal_def, dualLPSolverEReal_eq_separableDualValEReal,
    ← distortionRateEReal_eq_agnosticDualLPEReal len P_XQY llm d R]

end DualAlgorithm

/-! ### Worked two-prompt example -/

section WorkedExample

/-- Prompt index type for the worked two-prompt example. -/
abbrev ExamplePromptIdx : Type := Fin 2

/-- Candidate prompt index family for the worked two-prompt example (`11` candidates for prompt
`0` and `8` candidates for prompt `1`). -/
@[reducible]
def ExampleCand : ExamplePromptIdx → Type
  | ⟨0, _⟩ => Fin 11
  | ⟨1, _⟩ => Fin 8

instance instFintypeExampleCand (i : ExamplePromptIdx) : Fintype (ExampleCand i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 11))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 8))

instance instNonemptyExampleCand (i : ExamplePromptIdx) : Nonempty (ExampleCand i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Nonempty (Fin 11))
  | ⟨1, _⟩ => inferInstanceAs (Nonempty (Fin 8))

instance instDecidableEqExampleCand (i : ExamplePromptIdx) : DecidableEq (ExampleCand i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 11))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 8))

/-- Rate vector `r` for the worked two-prompt example. -/
noncomputable def exampleRate : ∀ i : ExamplePromptIdx, ExampleCand i → ℝ
  | ⟨0, _⟩, m =>
    match m.1 with
    | 0 => 1 / 10
    | 1 => 1 / 10
    | 2 => 2 / 10
    | 3 => 2 / 10
    | 4 => 2 / 10
    | 5 => 3 / 10
    | 6 => 3 / 10
    | 7 => 3 / 10
    | 8 => 4 / 10
    | 9 => 4 / 10
    | _ => 4 / 10
  | ⟨1, _⟩, m =>
    match m.1 with
    | 0 => 2 / 10
    | 1 => 2 / 10
    | 2 => 4 / 10
    | 3 => 4 / 10
    | 4 => 4 / 10
    | 5 => 6 / 10
    | 6 => 6 / 10
    | _ => 6 / 10

/-- Distortion vector `d` for the worked two-prompt example. -/
noncomputable def exampleDist : ∀ i : ExamplePromptIdx, ExampleCand i → ℝ
  | ⟨0, _⟩, m =>
    match m.1 with
    | 0 => 3 / 10
    | 1 => 39 / 100
    | 2 => 15 / 100
    | 3 => 27 / 100
    | 4 => 42 / 100
    | 5 => 125 / 1000
    | 6 => 28 / 100
    | 7 => 35 / 100
    | 8 => 5 / 100
    | 9 => 2 / 10
    | _ => 31 / 100
  | ⟨1, _⟩, m =>
    match m.1 with
    | 0 => 4 / 10
    | 1 => 6 / 10
    | 2 => 2 / 10
    | 3 => 45 / 100
    | 4 => 65 / 100
    | 5 => 25 / 100
    | 6 => 5 / 10
    | _ => 58 / 100

/-- All distortions in the worked two-prompt example are nonnegative. -/
theorem exampleDist_nonneg : ∀ (i : ExamplePromptIdx) (m : ExampleCand i),
    0 ≤ exampleDist i m := by
  intro i m
  fin_cases i <;> fin_cases m <;> norm_num [exampleDist]

/-- The minimum achievable rate in the worked two-prompt example is `3 / 10`. -/
theorem exampleMinRate_eq : separableMinRate exampleRate = 3 / 10 := by
  rw [separableMinRate_def, Fin.sum_univ_two]
  have h0 : (Finset.univ.image fun m : ExampleCand 0 ↦ exampleRate 0 m).min'
      (Finset.univ_nonempty.image _) = 1 / 10 := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · exact Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num [exampleRate]⟩)
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      fin_cases m <;> norm_num [exampleRate]
  have h1 : (Finset.univ.image fun m : ExampleCand 1 ↦ exampleRate 1 m).min'
      (Finset.univ_nonempty.image _) = 2 / 10 := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · exact Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by norm_num [exampleRate]⟩)
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      fin_cases m <;> norm_num [exampleRate]
  rw [h0, h1]
  norm_num

private lemma example_dualObj_eval (R lam v0 v1 : ℝ) (m0 : ExampleCand 0) (m1 : ExampleCand 1)
    (hm0 : exampleDist 0 m0 + lam * exampleRate 0 m0 = v0)
    (hle0 : ∀ m : ExampleCand 0, v0 ≤ exampleDist 0 m + lam * exampleRate 0 m)
    (hm1 : exampleDist 1 m1 + lam * exampleRate 1 m1 = v1)
    (hle1 : ∀ m : ExampleCand 1, v1 ≤ exampleDist 1 m + lam * exampleRate 1 m) :
    separableDualObj exampleDist exampleRate R lam = - lam * R + (v0 + v1) := by
  rw [separableDualObj_def, Fin.sum_univ_two]
  have hmin0 : (Finset.univ.image fun m : ExampleCand 0 ↦
      exampleDist 0 m + lam * exampleRate 0 m).min' (Finset.univ_nonempty.image _) = v0 := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · rw [← hm0]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m0))
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact hle0 m
  have hmin1 : (Finset.univ.image fun m : ExampleCand 1 ↦
      exampleDist 1 m + lam * exampleRate 1 m).min' (Finset.univ_nonempty.image _) = v1 := by
    refine le_antisymm ?_ (Finset.le_min' _ _ _ fun v hv ↦ ?_)
    · rw [← hm1]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m1))
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact hle1 m
  rw [hmin0, hmin1]

/-- Dual objective value in the worked example at breakpoint `λ = 3 / 2`. -/
theorem exampleDualObj_three_halves (R : ℝ) :
    separableDualObj exampleDist exampleRate R (3 / 2) = -(3 / 2) * R + 23 / 20 := by
  rw [example_dualObj_eval R (3 / 2) (9 / 20) (7 / 10) 0 0
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])]
  ring

/-- Dual objective value in the worked example at breakpoint `λ = 1`. -/
theorem exampleDualObj_one (R : ℝ) :
    separableDualObj exampleDist exampleRate R 1 = -R + 19 / 20 := by
  rw [example_dualObj_eval R 1 (7 / 20) (3 / 5) 2 0
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])]
  ring

/-- Dual objective value in the worked example at breakpoint `λ = 1 / 2`. -/
theorem exampleDualObj_one_half (R : ℝ) :
    separableDualObj exampleDist exampleRate R (1 / 2) = -(1 / 2) * R + 13 / 20 := by
  rw [example_dualObj_eval R (1 / 2) (1 / 4) (2 / 5) 2 2
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])]
  ring

/-- Dual objective value in the worked example at breakpoint `λ = 0`. -/
theorem exampleDualObj_zero (R : ℝ) :
    separableDualObj exampleDist exampleRate R 0 = 1 / 4 := by
  rw [example_dualObj_eval R 0 (1 / 20) (1 / 5) 8 2
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])
    (by norm_num [exampleDist, exampleRate])
    (fun m ↦ by fin_cases m <;> norm_num [exampleDist, exampleRate])]
  ring

private lemma hull_start_unique {N : Type*} [Fintype N] [Nonempty N]
    (r d : N → ℝ) (m₀ : N)
    (hr : ∀ m : N, r m₀ ≤ r m)
    (hd : ∀ m : N, r m = r m₀ → m ≠ m₀ → d m₀ < d m) :
    lowerLeftHullStart r d = m₀ := by
  rw [lowerLeftHullStart_def]
  dsimp only
  set m₁ := (Finset.univ.exists_min_image r Finset.univ_nonempty).choose
  have hm₁_spec : ∀ x ∈ (Finset.univ : Finset N), r m₁ ≤ r x :=
    (Finset.univ.exists_min_image r Finset.univ_nonempty).choose_spec.2
  have hm₁_eq : r m₁ = r m₀ := le_antisymm (hm₁_spec m₀ (Finset.mem_univ m₀)) (hr m₁)
  set minRateSet := Finset.univ.filter (fun x ↦ r x = r m₁)
  have hm₁_mem : m₁ ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hm₀_mem : m₀ ∈ minRateSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁_eq.symm⟩
  set mStar := (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose
  have hmStar_mem := (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose_spec.1
  have hmStar_min := (minRateSet.exists_min_image d ⟨m₁, hm₁_mem⟩).choose_spec.2
  by_contra hne
  have hmStar_r : r mStar = r m₀ := (Finset.mem_filter.mp hmStar_mem).2.trans hm₁_eq
  exact not_lt_of_ge (hmStar_min m₀ hm₀_mem) (hd mStar hmStar_r hne)

private lemma hull_step_unique {N : Type*} [Fintype N]
    (r d : N → ℝ) (curr next : N)
    (hr : r curr < r next) (hd : d next < d curr)
    (hmax : ∀ m : N, r curr < r m → d m < d curr → m ≠ next →
      (d curr - d m) / (r m - r curr) < (d curr - d next) / (r next - r curr)) :
    lowerLeftHullStep r d curr = curr :: lowerLeftHullStep r d next := by
  rw [lowerLeftHullStep_def]
  dsimp only
  set cand := Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)
  have hcand : cand.Nonempty := ⟨next, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hd⟩⟩
  rw [dite_eq_left hcand]
  set slopes := cand.image (fun m ↦ (d curr - d m) / (r m - r curr))
  set maxSlope := slopes.max' (cand.image_nonempty.mpr hcand)
  set ties := cand.filter (fun m ↦ (d curr - d m) / (r m - r curr) = maxSlope)
  have hties : ties.Nonempty := by
    obtain ⟨m, hm, hsm⟩ := Finset.mem_image.mp (slopes.max'_mem (cand.image_nonempty.mpr hcand))
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hsm⟩⟩
  have hmax_eq : maxSlope = (d curr - d next) / (r next - r curr) := by
    refine le_antisymm (Finset.max'_le _ _ _ fun v hv ↦ ?_)
      (Finset.le_max' slopes _
        (Finset.mem_image.mpr ⟨next, Finset.mem_filter.mpr ⟨Finset.mem_univ next, hr, hd⟩, rfl⟩))
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_, hrm, hdm⟩ := Finset.mem_filter.mp hm
    rcases eq_or_ne m next with rfl | hne
    · exact le_rfl
    · exact le_of_lt (hmax m hrm hdm hne)
  have hchosen : (ties.exists_max_image r hties).choose = next := by
    have hmem := (ties.exists_max_image r hties).choose_spec.1
    obtain ⟨hm_cand, hm_slope⟩ := Finset.mem_filter.mp hmem
    obtain ⟨_, hrm, hdm⟩ := Finset.mem_filter.mp hm_cand
    by_contra hne
    exact ne_of_lt (hmax _ hrm hdm hne) (hm_slope.trans hmax_eq)
  rw [hchosen]

private lemma hull_step_stop {N : Type*} [Fintype N] (r d : N → ℝ) (curr : N)
    (hstop : ∀ m : N, r curr < r m → d curr ≤ d m) :
    lowerLeftHullStep r d curr = [curr] := by
  rw [lowerLeftHullStep_def]
  dsimp only
  have hnot : ¬ (Finset.univ.filter (fun m ↦ r curr < r m ∧ d m < d curr)).Nonempty := by
    rintro ⟨m, hm⟩
    obtain ⟨_, hrm, hdm⟩ := Finset.mem_filter.mp hm
    exact not_le_of_gt hdm (hstop m hrm)
  rw [dite_eq_right (fun h ↦ False.elim (hnot h))]

private lemma hullSlopes_of_eq {N : Type*} [Fintype N] [Nonempty N]
    (r d : N → ℝ) (l : List N) (hl : lowerLeftHull r d = l) :
    hullSlopes r d =
      (List.finRange (l.length - 1)).map fun a ↦
        (d l[a.1] - d l[a.1 + 1]) / (r l[a.1 + 1] - r l[a.1]) := by
  subst hl
  exact hullSlopes_def r d

/-- Lower-left convex hull vertices for prompt `0` in the worked example. -/
theorem exampleHull_zero : lowerLeftHull (exampleRate 0) (exampleDist 0) = [0, 2, 8] := by
  rw [lowerLeftHull_def]
  have hstart : lowerLeftHullStart (exampleRate 0) (exampleDist 0) = 0 :=
    hull_start_unique (exampleRate 0) (exampleDist 0) 0
      (fun m ↦ by fin_cases m <;> norm_num [exampleRate])
      (fun m hr hne ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  rw [hstart]
  have hs0 : lowerLeftHullStep (exampleRate 0) (exampleDist 0) 0 =
      0 :: lowerLeftHullStep (exampleRate 0) (exampleDist 0) 2 :=
    hull_step_unique (exampleRate 0) (exampleDist 0) 0 2
      (by norm_num [exampleRate]) (by norm_num [exampleDist])
      (fun m hrm hdm hne ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  have hs2 : lowerLeftHullStep (exampleRate 0) (exampleDist 0) 2 =
      2 :: lowerLeftHullStep (exampleRate 0) (exampleDist 0) 8 :=
    hull_step_unique (exampleRate 0) (exampleDist 0) 2 8
      (by norm_num [exampleRate]) (by norm_num [exampleDist])
      (fun m hrm hdm hne ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  have hs8 : lowerLeftHullStep (exampleRate 0) (exampleDist 0) 8 = [8] :=
    hull_step_stop (exampleRate 0) (exampleDist 0) 8
      (fun m hrm ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  rw [hs0, hs2, hs8]

/-- Lower-left convex hull vertices for prompt `1` in the worked example. -/
theorem exampleHull_one : lowerLeftHull (exampleRate 1) (exampleDist 1) = [0, 2] := by
  rw [lowerLeftHull_def]
  have hstart : lowerLeftHullStart (exampleRate 1) (exampleDist 1) = 0 :=
    hull_start_unique (exampleRate 1) (exampleDist 1) 0
      (fun m ↦ by fin_cases m <;> norm_num [exampleRate])
      (fun m hr hne ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  rw [hstart]
  have hs0 : lowerLeftHullStep (exampleRate 1) (exampleDist 1) 0 =
      0 :: lowerLeftHullStep (exampleRate 1) (exampleDist 1) 2 :=
    hull_step_unique (exampleRate 1) (exampleDist 1) 0 2
      (by norm_num [exampleRate]) (by norm_num [exampleDist])
      (fun m hrm hdm hne ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  have hs2 : lowerLeftHullStep (exampleRate 1) (exampleDist 1) 2 = [2] :=
    hull_step_stop (exampleRate 1) (exampleDist 1) 2
      (fun m hrm ↦ by
        fin_cases m
        all_goals dsimp only at *
        all_goals norm_num [exampleRate, exampleDist] at *)
  rw [hs0, hs2]

/-- Segment slope magnitudes for prompt `0` in the worked example: `[3 / 2, 1 / 2]`. -/
theorem exampleHullSlopes_zero :
    hullSlopes (exampleRate 0) (exampleDist 0) = [3 / 2, 1 / 2] := by
  rw [hullSlopes_of_eq (exampleRate 0) (exampleDist 0) [0, 2, 8] exampleHull_zero]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
  norm_num [exampleRate, exampleDist]

/-- Segment slope magnitudes for prompt `1` in the worked example: `[1]`. -/
theorem exampleHullSlopes_one :
    hullSlopes (exampleRate 1) (exampleDist 1) = [1] := by
  rw [hullSlopes_of_eq (exampleRate 1) (exampleDist 1) [0, 2] exampleHull_one]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub]
  norm_num [exampleRate, exampleDist]

/-- Merged finite slope breakpoints in the worked example: `[3 / 2, 1, 1 / 2, 0]`. -/
theorem exampleMergedFinSlopes :
    mergedFinSlopes exampleRate exampleDist = [3 / 2, 1, 1 / 2, 0] := by
  rw [mergedFinSlopes_def]
  set s : Finset ℝ := insert (0 : ℝ)
    (Finset.univ.biUnion fun i ↦ (hullSlopes (exampleRate i) (exampleDist i)).toFinset)
  have hs_mem : ∀ x : ℝ, x ∈ s ↔ x = 3 / 2 ∨ x = 1 ∨ x = 1 / 2 ∨ x = 0 := by
    intro x
    simp only [s, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Fin.exists_fin_two]
    rw [exampleHullSlopes_zero, exampleHullSlopes_one]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hnodup : ([3 / 2, 1, 1 / 2, 0] : List ℝ).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    norm_num
  have hperm : (s.sort (· ≥ ·)).Perm [3 / 2, 1, 1 / 2, 0] := by
    rw [List.perm_iff_count]
    intro x
    rw [(Finset.sort_nodup s (· ≥ ·)).count, hnodup.count]
    simp only [Finset.mem_sort, hs_mem, List.mem_cons, List.not_mem_nil, or_false]
  have hpair : ([3 / 2, 1, 1 / 2, 0] : List ℝ).Pairwise (· ≥ ·) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    norm_num
  exact List.Perm.eq_of_pairwise (fun {a b} _ _ h1 h2 ↦ le_antisymm h2 h1)
    (Finset.pairwise_sort s (· ≥ ·)) hpair hperm

private lemma getElem_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length) :
    l₁[k]'hk₁ = l₂[k]'hk₂ := by
  subst h
  rfl

private lemma example_minimizer_at (i : ExamplePromptIdx)
    (j : Fin (mergedFinSlopes exampleRate exampleDist).length)
    (p : Fin (lowerLeftHull (exampleRate i) (exampleDist i)).length)
    (hlo :
      (hullLambdasEReal (exampleRate i) (exampleDist i))[p.1 + 1]'(by
        simp [hullLambdasEReal_length]) ≤
      (mergedLambdasEReal exampleRate exampleDist)[j.1 + 1]'(by
        simp [mergedLambdasEReal_length]))
    (hhi :
      (mergedLambdasEReal exampleRate exampleDist)[j.1]'(by
        simp [mergedLambdasEReal_length]) ≤
      (hullLambdasEReal (exampleRate i) (exampleDist i))[p.1]'(by
        simp [hullLambdasEReal_length])) :
    intervalMinimizer exampleRate exampleDist i j =
      (lowerLeftHull (exampleRate i) (exampleDist i))[p.1]'p.2 := by
  rw [intervalMinimizer_def]
  congr 1
  exact (existsUnique_hull_interval_superset
    (r := exampleRate) (d := exampleDist) i j).unique
    (existsUnique_hull_interval_superset
      (r := exampleRate) (d := exampleDist) i j).exists.choose_spec
    (y₂ := p) ⟨hlo, hhi⟩

/-- Exact interval-optimal candidate assignments across all four merged intervals in the worked
two-prompt example. -/
theorem exampleTable1_minimizers :
    ∃ hlen : (mergedFinSlopes exampleRate exampleDist).length = 4,
      intervalMinimizer exampleRate exampleDist 0 ⟨0, by omega⟩ = 0 ∧
      intervalMinimizer exampleRate exampleDist 1 ⟨0, by omega⟩ = 0 ∧
      intervalMinimizer exampleRate exampleDist 0 ⟨1, by omega⟩ = 2 ∧
      intervalMinimizer exampleRate exampleDist 1 ⟨1, by omega⟩ = 0 ∧
      intervalMinimizer exampleRate exampleDist 0 ⟨2, by omega⟩ = 2 ∧
      intervalMinimizer exampleRate exampleDist 1 ⟨2, by omega⟩ = 2 ∧
      intervalMinimizer exampleRate exampleDist 0 ⟨3, by omega⟩ = 8 ∧
      intervalMinimizer exampleRate exampleDist 1 ⟨3, by omega⟩ = 2 := by
  have hlen : (mergedFinSlopes exampleRate exampleDist).length = 4 := by
    rw [exampleMergedFinSlopes]
    rfl
  refine ⟨hlen, ?_⟩
  have hM : mergedLambdasEReal exampleRate exampleDist =
      [⊤, ((3 / 2 : ℝ) : EReal), ((1 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal), 0] := by
    rw [mergedLambdasEReal_def, exampleMergedFinSlopes]
    simp
  have hH0 : hullLambdasEReal (exampleRate 0) (exampleDist 0) =
      [⊤, ((3 / 2 : ℝ) : EReal), ((1 / 2 : ℝ) : EReal), 0] := by
    rw [hullLambdasEReal_def, exampleHullSlopes_zero]
    simp
  have hH1 : hullLambdasEReal (exampleRate 1) (exampleDist 1) =
      [⊤, ((1 : ℝ) : EReal), 0] := by
    rw [hullLambdasEReal_def, exampleHullSlopes_one]
    simp
  have hL0 : (lowerLeftHull (exampleRate 0) (exampleDist 0)).length = 3 := by
    rw [exampleHull_zero]
    rfl
  have hL1 : (lowerLeftHull (exampleRate 1) (exampleDist 1)).length = 2 := by
    rw [exampleHull_one]
    rfl
  have h00 : intervalMinimizer exampleRate exampleDist 0 ⟨0, by omega⟩ = 0 :=
    (example_minimizer_at 0 ⟨0, by omega⟩ ⟨0, by omega⟩
      (by simp [hH0, hM]) (by simp [hM, hH0])).trans
      (getElem_of_list_eq exampleHull_zero 0 (by omega) (by decide))
  have h10 : intervalMinimizer exampleRate exampleDist 1 ⟨0, by omega⟩ = 0 :=
    (example_minimizer_at 1 ⟨0, by omega⟩ ⟨0, by omega⟩
      (by simpa [hH1, hM] using EReal.coe_le_coe_iff.mpr (by norm_num : (1 : ℝ) ≤ 3 / 2))
      (by simp [hM, hH1])).trans
      (getElem_of_list_eq exampleHull_one 0 (by omega) (by decide))
  have h01 : intervalMinimizer exampleRate exampleDist 0 ⟨1, by omega⟩ = 2 :=
    (example_minimizer_at 0 ⟨1, by omega⟩ ⟨1, by omega⟩
      (by simpa [hH0, hM] using EReal.coe_le_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (by simp [hM, hH0])).trans
      (getElem_of_list_eq exampleHull_zero 1 (by omega) (by decide))
  have h11 : intervalMinimizer exampleRate exampleDist 1 ⟨1, by omega⟩ = 0 :=
    (example_minimizer_at 1 ⟨1, by omega⟩ ⟨0, by omega⟩
      (by simp [hH1, hM]) (by simp [hM, hH1])).trans
      (getElem_of_list_eq exampleHull_one 0 (by omega) (by decide))
  have h02 : intervalMinimizer exampleRate exampleDist 0 ⟨2, by omega⟩ = 2 :=
    (example_minimizer_at 0 ⟨2, by omega⟩ ⟨1, by omega⟩
      (by simp [hH0, hM])
      (by simpa [hM, hH0] using EReal.coe_le_coe_iff.mpr (by norm_num : (1 : ℝ) ≤ 3 / 2))).trans
      (getElem_of_list_eq exampleHull_zero 1 (by omega) (by decide))
  have h12 : intervalMinimizer exampleRate exampleDist 1 ⟨2, by omega⟩ = 2 :=
    (example_minimizer_at 1 ⟨2, by omega⟩ ⟨1, by omega⟩
      (by simp [hH1, hM]) (by simp [hM, hH1])).trans
      (getElem_of_list_eq exampleHull_one 1 (by omega) (by decide))
  have h03 : intervalMinimizer exampleRate exampleDist 0 ⟨3, by omega⟩ = 8 :=
    (example_minimizer_at 0 ⟨3, by omega⟩ ⟨2, by omega⟩
      (by simp [hH0, hM]) (by simp [hM, hH0])).trans
      (getElem_of_list_eq exampleHull_zero 2 (by omega) (by decide))
  have h13 : intervalMinimizer exampleRate exampleDist 1 ⟨3, by omega⟩ = 2 :=
    (example_minimizer_at 1 ⟨3, by omega⟩ ⟨1, by omega⟩
      (by simp [hH1, hM])
      (by simpa [hM, hH1] using EReal.coe_le_coe_iff.mpr (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans
      (getElem_of_list_eq exampleHull_one 1 (by omega) (by decide))
  exact ⟨h00, h10, h01, h11, h02, h12, h03, h13⟩

private lemma sum_two_point_mix {N : Type*} [Fintype N] [DecidableEq N]
    (f : N → ℝ) (a b : N) (t : ℝ) :
    ∑ m : N, f m * ((if m = a then 1 - t else 0) + (if m = b then t else 0)) =
      (1 - t) * f a + t * f b := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

private lemma example_solve_segment (R lam V : ℝ) (hR : 3 / 10 ≤ R) (hlam : 0 ≤ lam)
    (m0 m0' : ExampleCand 0) (m1 m1' : ExampleCand 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hrate : (1 - t) * exampleRate 0 m0 + t * exampleRate 0 m0' +
      ((1 - t) * exampleRate 1 m1 + t * exampleRate 1 m1') ≤ R)
    (hdist : (1 - t) * exampleDist 0 m0 + t * exampleDist 0 m0' +
      ((1 - t) * exampleDist 1 m1 + t * exampleDist 1 m1') = V)
    (hdual : separableDualObj exampleDist exampleRate R lam = V) :
    dualLPSolver exampleRate exampleDist R = V ∧
      separableLPVal exampleDist exampleRate R = V := by
  classical
  let z : ∀ i : ExamplePromptIdx, ExampleCand i → ℝ
    | ⟨0, _⟩, m => (if m = m0 then 1 - t else 0) + (if m = m0' then t else 0)
    | ⟨1, _⟩, m => (if m = m1 then 1 - t else 0) + (if m = m1' then t else 0)
  have hz : IsSeparableLPFeasible exampleRate R z := by
    rw [isSeparableLPFeasible_iff]
    refine ⟨fun i m ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> dsimp only [z] <;> split_ifs <;> linarith
    · fin_cases i <;> dsimp only [z] <;>
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] <;>
        ring
    · rw [Fin.sum_univ_two]
      change (∑ m : ExampleCand 0, exampleRate 0 m *
          ((if m = m0 then 1 - t else 0) + (if m = m0' then t else 0))) +
        (∑ m : ExampleCand 1, exampleRate 1 m *
          ((if m = m1 then 1 - t else 0) + (if m = m1' then t else 0))) ≤ R
      rw [sum_two_point_mix, sum_two_point_mix]
      exact hrate
  have hz_obj : separableLPObj exampleDist z = V := by
    rw [separableLPObj_def, Fin.sum_univ_two]
    change (∑ m : ExampleCand 0, exampleDist 0 m *
        ((if m = m0 then 1 - t else 0) + (if m = m0' then t else 0))) +
      (∑ m : ExampleCand 1, exampleDist 1 m *
        ((if m = m1 then 1 - t else 0) + (if m = m1' then t else 0))) = V
    rw [sum_two_point_mix, sum_two_point_mix]
    exact hdist
  have hP : IsLeast
      {v : ℝ | ∃ z', IsSeparableLPFeasible exampleRate R z' ∧ separableLPObj exampleDist z' = v}
      V := by
    refine ⟨⟨z, hz, hz_obj⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    rw [← hdual]
    exact separable_weak_duality hz' hlam
  have hLP : separableLPVal exampleDist exampleRate R = V := by
    rw [separableLPVal_def, hP.csInf_eq]
  have hAlg : dualLPSolver exampleRate exampleDist R = V := by
    rw [dualLPSolver_eq_separableLPVal exampleRate exampleDist exampleDist_nonneg
      (by rw [exampleMinRate_eq]; exact hR), hLP]
  exact ⟨hAlg, hLP⟩

/-- Exact distortion-rate formula on `[3 / 10, 4 / 10]` for the worked example. -/
theorem example_eq_of_mem_Icc_three_tenths_four_tenths {R : ℝ}
    (hlo : 3 / 10 ≤ R) (hhi : R ≤ 4 / 10) :
    dualLPSolver exampleRate exampleDist R = -(3 / 2) * R + 23 / 20 ∧
      separableLPVal exampleDist exampleRate R = -(3 / 2) * R + 23 / 20 := by
  have hrate : (1 - 10 * (R - 3 / 10)) * exampleRate 0 0 +
      10 * (R - 3 / 10) * exampleRate 0 2 +
      ((1 - 10 * (R - 3 / 10)) * exampleRate 1 0 +
        10 * (R - 3 / 10) * exampleRate 1 0) ≤ R := by
    norm_num [exampleRate]
    linarith
  have hdist : (1 - 10 * (R - 3 / 10)) * exampleDist 0 0 +
      10 * (R - 3 / 10) * exampleDist 0 2 +
      ((1 - 10 * (R - 3 / 10)) * exampleDist 1 0 +
        10 * (R - 3 / 10) * exampleDist 1 0) = -(3 / 2) * R + 23 / 20 := by
    norm_num [exampleDist]
    linarith
  exact example_solve_segment R (3 / 2) (-(3 / 2) * R + 23 / 20) hlo (by norm_num)
    0 2 0 0 (10 * (R - 3 / 10)) (by linarith) (by linarith) hrate hdist
    (exampleDualObj_three_halves R)

/-- Exact distortion-rate formula on `[4 / 10, 6 / 10]` for the worked example. -/
theorem example_eq_of_mem_Icc_four_tenths_six_tenths {R : ℝ}
    (hlo : 4 / 10 ≤ R) (hhi : R ≤ 6 / 10) :
    dualLPSolver exampleRate exampleDist R = -R + 19 / 20 ∧
      separableLPVal exampleDist exampleRate R = -R + 19 / 20 := by
  have hrate : (1 - 5 * (R - 4 / 10)) * exampleRate 0 2 +
      5 * (R - 4 / 10) * exampleRate 0 2 +
      ((1 - 5 * (R - 4 / 10)) * exampleRate 1 0 +
        5 * (R - 4 / 10) * exampleRate 1 2) ≤ R := by
    norm_num [exampleRate]
    linarith
  have hdist : (1 - 5 * (R - 4 / 10)) * exampleDist 0 2 +
      5 * (R - 4 / 10) * exampleDist 0 2 +
      ((1 - 5 * (R - 4 / 10)) * exampleDist 1 0 +
        5 * (R - 4 / 10) * exampleDist 1 2) = -R + 19 / 20 := by
    norm_num [exampleDist]
    linarith
  exact example_solve_segment R 1 (-R + 19 / 20) (by linarith) (by norm_num)
    2 2 0 2 (5 * (R - 4 / 10)) (by linarith) (by linarith) hrate hdist
    (exampleDualObj_one R)

/-- Exact distortion-rate formula on `[6 / 10, 8 / 10]` for the worked example. -/
theorem example_eq_of_mem_Icc_six_tenths_eight_tenths {R : ℝ}
    (hlo : 6 / 10 ≤ R) (hhi : R ≤ 8 / 10) :
    dualLPSolver exampleRate exampleDist R = -(1 / 2) * R + 13 / 20 ∧
      separableLPVal exampleDist exampleRate R = -(1 / 2) * R + 13 / 20 := by
  have hrate : (1 - 5 * (R - 6 / 10)) * exampleRate 0 2 +
      5 * (R - 6 / 10) * exampleRate 0 8 +
      ((1 - 5 * (R - 6 / 10)) * exampleRate 1 2 +
        5 * (R - 6 / 10) * exampleRate 1 2) ≤ R := by
    norm_num [exampleRate]
    linarith
  have hdist : (1 - 5 * (R - 6 / 10)) * exampleDist 0 2 +
      5 * (R - 6 / 10) * exampleDist 0 8 +
      ((1 - 5 * (R - 6 / 10)) * exampleDist 1 2 +
        5 * (R - 6 / 10) * exampleDist 1 2) = -(1 / 2) * R + 13 / 20 := by
    norm_num [exampleDist]
    linarith
  exact example_solve_segment R (1 / 2) (-(1 / 2) * R + 13 / 20) (by linarith) (by norm_num)
    2 8 2 2 (5 * (R - 6 / 10)) (by linarith) (by linarith) hrate hdist
    (exampleDualObj_one_half R)

/-- Exact distortion-rate formula on `[8 / 10, ∞)` for the worked example. -/
theorem example_eq_of_le_eight_tenths {R : ℝ} (hlo : 8 / 10 ≤ R) :
    dualLPSolver exampleRate exampleDist R = 1 / 4 ∧
      separableLPVal exampleDist exampleRate R = 1 / 4 := by
  have hrate : (1 - (0 : ℝ)) * exampleRate 0 8 + 0 * exampleRate 0 8 +
      ((1 - (0 : ℝ)) * exampleRate 1 2 + 0 * exampleRate 1 2) ≤ R := by
    norm_num [exampleRate]
    linarith
  have hdist : (1 - (0 : ℝ)) * exampleDist 0 8 + 0 * exampleDist 0 8 +
      ((1 - (0 : ℝ)) * exampleDist 1 2 + 0 * exampleDist 1 2) = 1 / 4 := by
    norm_num [exampleDist]
  exact example_solve_segment R 0 (1 / 4) (by linarith) le_rfl
    8 8 2 2 0 le_rfl (by norm_num) hrate hdist (exampleDualObj_zero R)

/-- Numerical evaluation of the worked example at `R = 3 / 10`. -/
theorem example_val_three_tenths :
    dualLPSolver exampleRate exampleDist (3 / 10) = 7 / 10 ∧
      separableLPVal exampleDist exampleRate (3 / 10) = 7 / 10 := by
  have h := example_eq_of_mem_Icc_three_tenths_four_tenths
    (R := 3 / 10) le_rfl (by norm_num)
  refine ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

/-- Numerical evaluation of the worked example at `R = 4 / 10`. -/
theorem example_val_four_tenths :
    dualLPSolver exampleRate exampleDist (4 / 10) = 11 / 20 ∧
      separableLPVal exampleDist exampleRate (4 / 10) = 11 / 20 := by
  have h := example_eq_of_mem_Icc_three_tenths_four_tenths
    (R := 4 / 10) (by norm_num) le_rfl
  refine ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

/-- Numerical evaluation of the worked example at `R = 6 / 10`. -/
theorem example_val_six_tenths :
    dualLPSolver exampleRate exampleDist (6 / 10) = 7 / 20 ∧
      separableLPVal exampleDist exampleRate (6 / 10) = 7 / 20 := by
  have h := example_eq_of_mem_Icc_four_tenths_six_tenths
    (R := 6 / 10) (by norm_num) le_rfl
  refine ⟨h.1.trans (by norm_num), h.2.trans (by norm_num)⟩

/-- Numerical evaluation of the worked example at `R = 8 / 10`. -/
theorem example_val_eight_tenths :
    dualLPSolver exampleRate exampleDist (8 / 10) = 1 / 4 ∧
      separableLPVal exampleDist exampleRate (8 / 10) = 1 / 4 :=
  example_eq_of_le_eight_tenths (R := 8 / 10) le_rfl

/-- Numerical evaluation of the worked example at `R = 1`. -/
theorem example_val_one :
    dualLPSolver exampleRate exampleDist 1 = 1 / 4 ∧
      separableLPVal exampleDist exampleRate 1 = 1 / 4 :=
  example_eq_of_le_eight_tenths (R := 1) (by norm_num)

/-- For infeasible rates `R < 3 / 10` in the worked example, the extended-real solver and dual LP
both evaluate to `⊤`. -/
theorem example_ereal_eq_top_of_lt {R : ℝ} (hR : R < 3 / 10) :
    dualLPSolverEReal exampleRate exampleDist R = ⊤ ∧
      separableDualValEReal exampleDist exampleRate R = ⊤ := by
  have hlt : R < separableMinRate exampleRate := by
    rw [exampleMinRate_eq]
    exact hR
  have h1 : dualLPSolverEReal exampleRate exampleDist R =
      separableDualValEReal exampleDist exampleRate R :=
    dualLPSolverEReal_eq_separableDualValEReal exampleRate exampleDist R
  have hempty : IsEmpty {z // IsSeparableLPFeasible exampleRate R z} :=
    ⟨fun z ↦ absurd (separableMinRate_le_of_feasible z.2) (not_le.mpr hlt)⟩
  have h2 : separableDualValEReal exampleDist exampleRate R = ⊤ := by
    rw [← separableLPValEReal_eq_separableDualValEReal exampleDist exampleRate R,
      separableLPValEReal_def]
    exact iInf_of_empty _
  exact ⟨h1.trans h2, h2⟩

end WorkedExample

end Papers.arxiv_2407_15504
