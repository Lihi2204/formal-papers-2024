module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahram Alidaee, Haibo Wang, Lutfu Sua, Wade
   Liu, "Hybrid Heuristic Algorithms for Adiabatic Quantum Machine Learning Models",
   arXiv:2407.21062, https://arxiv.org/abs/2407.21062. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21062.LocalOptimality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Formalization-Note Counterexamples (`arXiv:2407.21062`)

Provides unconditional non-degenerate joint-hypothesis witnesses for the main theorems and
predicates of `arXiv:2407.21062`, together with compiling counterexamples supporting the two
items documented in `Papers/arxiv_2407_21062/README.md` (`## Formalization Notes`).

## Main results

- `nonvacuity_oneFlipOpt_improving_fourFlip`: a 4-variable symmetric QUBO with a mixed binary
  solution `x = (1, 0, 1, 0)` that is 1-flip, 2-flip, and 3-flip locally optimal while admitting
  a strictly improving 4-flip move `S = Finset.univ` (jointly inhabiting `Q.IsSymm`,
  `IsOneFlipLocalOpt`, `IsRFlipLocalOpt`, `IsImprovingRFlip`, `0 < rFlipThreshold`, and
  `0 < strategy1Cutoff`).
- `eq13_nonstrict_not_strictly_improving`: concrete 2-variable symmetric QUBO with mixed
  solution `x = (1, 0)` showing the non-strict inequality `≤` in Eq. (13) (`paper.md:128`)
  holds with `Δf = 0` and does not imply strict improvement `Δf > 0`.
- `example1_perSubset_threshold_counterexample`: concrete 4-variable symmetric QUBO showing
  that an improving 4-flip `S` need not satisfy `∑_{i ∈ T} |E(x_i)| < M_{|T|}` on any proper
  nonempty subset `T ⊂ S` (`paper.md:162`).
- `nonvacuity_globalOpt_and_pruning`: concrete 3-variable symmetric QUBO with mixed solution
  `x = (1, 0, 1)` certifying `IsGlobalOpt` via Theorem 1, `IsRFlipLocalOpt Q 2 x` via
  Strategy 1 (`K < 2`), and strict containment `|D(n)| < |D(1)|`.
- `improving_rFlip_not_subset_strategy1Set`: concrete 3-variable symmetric QUBO with mixed
  solution `x = (1, 0, 0)` showing an improving 2-flip need not lie inside Strategy 1's `D(n)`
  while necessarily lying inside Strategy 2's `D(1)` (`paper.md:191, 201`).
-/

public section

namespace Papers.arxiv_2407_21062

/-! ### 4-Variable Mixed-Bit Witness and Example 1 Counterexample -/

/-- Symmetric 4-variable witness matrix: diagonal `(0, 1, 0, 1)`, off-diagonals `±1` aligned
with the alternating spin signs of `x = (1, 0, 1, 0)`. -/
private def witnessQ4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i.1 % 2 = 0 then 0 else 1)
    else if i.1 % 2 = j.1 % 2 then 1 else -1

/-- Non-constant mixed binary vector `(1, 0, 1, 0)` on `Fin 4`. -/
private def witnessX4 : Fin 4 → Bool :=
  fun i ↦ i.1 % 2 == 0

private theorem witnessQ4_isSymm : witnessQ4.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessQ4]

private theorem witnessQ4_maxAbsCoeff : maxAbsCoeff witnessQ4 = 1 := by
  apply le_antisymm
  · refine maxAbsCoeff_le (by norm_num) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [witnessQ4]
  · have h := abs_entry_le_maxAbsCoeff witnessQ4 0 1
    simpa [witnessQ4] using h

private theorem witnessQ4_deriv (i : Fin 4) :
    quboDeriv witnessQ4 witnessX4 i = if i.1 % 2 = 0 then 1 else -1 := by
  rw [quboDeriv_eq_sum_erase witnessQ4_isSymm]
  fin_cases i <;>
    simp [witnessQ4, witnessX4, Fin.sum_univ_four]

private theorem witnessQ4_abs_deriv (i : Fin 4) : |quboDeriv witnessQ4 witnessX4 i| = 1 := by
  rw [witnessQ4_deriv]
  fin_cases i <;> norm_num

private theorem witnessQ4_isOneFlipLocalOpt : IsOneFlipLocalOpt witnessQ4 witnessX4 := by
  rw [eq5_isOneFlipLocalOpt_iff_cases witnessQ4_isSymm]
  intro i
  rw [witnessQ4_deriv]
  fin_cases i <;> simp [witnessX4]

private theorem witnessQ4_quadTerm_univ :
    rFlipQuadTerm witnessQ4 witnessX4 Finset.univ = 6 := by
  rw [rFlipQuadTerm_eq,
    sum_orderedPairs_eq_sum_filter_gt Finset.univ
      (fun i j ↦ flipDelta (witnessX4 i) * flipDelta (witnessX4 j) * witnessQ4 i j)]
  simp only [Fin.sum_univ_four, Finset.sum_filter]
  norm_num [witnessQ4, witnessX4]

private theorem witnessQ4_improving_fourFlip :
    IsImprovingRFlip witnessQ4 4 witnessX4 Finset.univ := by
  rw [theorem1_improving_rFlip_iff witnessQ4_isSymm witnessQ4_isOneFlipLocalOpt
    (by simp : (Finset.univ : Finset (Fin 4)).card = 4)]
  rw [witnessQ4_quadTerm_univ]
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 4)), |quboDeriv witnessQ4 witnessX4 i|) = 4 := by
    simp [witnessQ4_abs_deriv]
  linarith

/-- **Unconditional non-degenerate joint-hypothesis witness** for Theorem 1, Proposition 1,
Example 1, Lemma 3, and Corollary 1: on `Fin 4`, `witnessQ4` is symmetric with mixed binary
solution `x = (1, 0, 1, 0)` that is simultaneously 1-flip, 2-flip, and 3-flip locally optimal,
yet admits a strictly improving 4-flip `S = Finset.univ` with positive threshold `M_4 = 6` and
positive Strategy 1 cutoff `K = 4`. -/
theorem nonvacuity_oneFlipOpt_improving_fourFlip :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → Bool) (S : Finset (Fin 4)),
      Q.IsSymm ∧ (∃ i j, x i ≠ x j) ∧
      IsOneFlipLocalOpt Q x ∧ IsRFlipLocalOpt Q 2 x ∧ IsRFlipLocalOpt Q 3 x ∧
      IsImprovingRFlip Q 4 x S ∧ 0 < rFlipThreshold Q 4 ∧
      0 < strategy1Cutoff Q x (derivSortPerm Q x) 4 := by
  have hM4 : rFlipThreshold witnessQ4 4 = 6 := by
    rw [rFlipThreshold_eq, witnessQ4_maxAbsCoeff]
    have hc : Nat.choose 4 2 = 6 := by decide
    rw [hc]
    norm_num
  refine ⟨witnessQ4, witnessX4, Finset.univ, witnessQ4_isSymm,
    ⟨0, 1, by decide⟩, witnessQ4_isOneFlipLocalOpt, ?_, ?_,
    witnessQ4_improving_fourFlip, by linarith, ?_⟩
  · refine isRFlipLocalOpt_of_forall_not_proposition1 witnessQ4_isSymm
      witnessQ4_isOneFlipLocalOpt 2 fun T hT hlt ↦ ?_
    have hsum : (∑ i ∈ T, |quboDeriv witnessQ4 witnessX4 i|) = 2 := by
      simp [witnessQ4_abs_deriv, hT]
    have hM : rFlipThreshold witnessQ4 2 = 1 := by
      rw [rFlipThreshold_eq, witnessQ4_maxAbsCoeff]; norm_num
    linarith
  · refine isRFlipLocalOpt_of_forall_not_proposition1 witnessQ4_isSymm
      witnessQ4_isOneFlipLocalOpt 3 fun T hT hlt ↦ ?_
    have hsum : (∑ i ∈ T, |quboDeriv witnessQ4 witnessX4 i|) = 3 := by
      simp [witnessQ4_abs_deriv, hT]
    have hM : rFlipThreshold witnessQ4 3 = 3 := by
      rw [rFlipThreshold_eq, witnessQ4_maxAbsCoeff]
      have hc : Nat.choose 3 2 = 3 := by decide
      rw [hc]
      norm_num
    linarith
  · have hpref :
        prefixAbsDerivSum witnessQ4 witnessX4 (derivSortPerm witnessQ4 witnessX4) 4 <
          rFlipThreshold witnessQ4 4 := by
      rw [prefixAbsDerivSum_eq, hM4]
      have hfilt : (Finset.univ.filter (fun i : Fin 4 ↦ (i : ℕ) < 4)) = Finset.univ := by
        ext i; simp
      rw [hfilt]
      simp only [witnessQ4_abs_deriv, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      norm_num
    have hle := le_strategy1Cutoff witnessQ4 witnessX4 (derivSortPerm witnessQ4 witnessX4) 4
      (le_refl 4) hpref
    omega

/-- **Formalization-Note Counterexample (Example 1, `paper.md:162`)**:
for an improving 4-flip `S` from a 1-flip local optimum `x`, every nonempty subset `T ⊆ S`
satisfies `∑_{i ∈ T} |E(x_i)| < M_4` (see `example1_fourFlip_all_nonempty_subsets`),
but using per-subset thresholds `M_{|T|} = φ * C(|T|, 2)` fails on **every** proper nonempty
subset `T ⊂ S`. -/
theorem example1_perSubset_threshold_counterexample :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → Bool) (S : Finset (Fin 4)),
      Q.IsSymm ∧ IsOneFlipLocalOpt Q x ∧ IsImprovingRFlip Q 4 x S ∧
      ∀ T ⊂ S, T.Nonempty → ¬ ((∑ i ∈ T, |quboDeriv Q x i|) < rFlipThreshold Q T.card) := by
  refine ⟨witnessQ4, witnessX4, Finset.univ, witnessQ4_isSymm, witnessQ4_isOneFlipLocalOpt,
    witnessQ4_improving_fourFlip, ?_⟩
  intro T hTss hTne hlt
  have hsum : (∑ i ∈ T, |quboDeriv witnessQ4 witnessX4 i|) = (T.card : ℝ) := by
    simp [witnessQ4_abs_deriv]
  have hlt_card : T.card < 4 := by
    simpa using Finset.card_lt_card hTss
  have hpos_card : 0 < T.card := Finset.card_pos.mpr hTne
  rw [hsum, rFlipThreshold_eq, witnessQ4_maxAbsCoeff, one_mul] at hlt
  have hnat : T.card < Nat.choose T.card 2 := by exact_mod_cast hlt
  interval_cases T.card <;> simp at hnat

/-! ### Formalization-Note Counterexample for Theorem 1 Eq. (13) (`≤` vs `<`) -/

/-- Symmetric 2-variable matrix `[[1, -2], [-2, 1]]` for the Eq. (13) equality boundary. -/
private def eq13Q : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -2

/-- Mixed binary solution `(1, 0)` on `Fin 2`. -/
private def eq13X : Fin 2 → Bool :=
  fun i ↦ i.1 == 0

private theorem eq13Q_isSymm : eq13Q.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eq13Q]

private theorem eq13Q_deriv (i : Fin 2) :
    quboDeriv eq13Q eq13X i = if i = 0 then 1 else -1 := by
  rw [quboDeriv_eq_sum_erase eq13Q_isSymm]
  fin_cases i <;> simp [eq13Q, eq13X, Fin.sum_univ_two]; norm_num

/-- **Formalization-Note Counterexample (Theorem 1 / Eq. 13, `paper.md:128`)**:
the non-strict inequality `∑_{i ∈ S} |E(x_i)| ≤ ∑_{i < j} (x'_i - x_i)(x'_j - x_j) q_{i,j}`
printed in Equation (13) can hold with equality (`2 ≤ 2`) at a 1-flip local optimum while
`Δf = 0`, so `S` is **not** a strictly improving `r`-flip. The sharp characterization of
strict improvement `Δf > 0` requires strict `<` (Equation 15, `theorem1_improving_rFlip_iff`). -/
theorem eq13_nonstrict_not_strictly_improving :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → Bool) (S : Finset (Fin 2)),
      Q.IsSymm ∧ (∃ i j, x i ≠ x j) ∧ IsOneFlipLocalOpt Q x ∧ S.card = 2 ∧
      (∑ i ∈ S, |quboDeriv Q x i|) ≤ rFlipQuadTerm Q x S ∧
      quboObj Q (flipSet x S) = quboObj Q x ∧ ¬ IsImprovingRFlip Q 2 x S := by
  have hopt : IsOneFlipLocalOpt eq13Q eq13X := by
    rw [eq5_isOneFlipLocalOpt_iff_cases eq13Q_isSymm]
    intro i
    rw [eq13Q_deriv]
    fin_cases i <;> simp [eq13X]
  have hsum : (∑ i ∈ (Finset.univ : Finset (Fin 2)), |quboDeriv eq13Q eq13X i|) = 2 := by
    simp only [Fin.sum_univ_two, eq13Q_deriv]
    norm_num
  have hquad : rFlipQuadTerm eq13Q eq13X Finset.univ = 2 := by
    rw [rFlipQuadTerm_eq,
      sum_orderedPairs_eq_sum_filter_gt Finset.univ
        (fun i j ↦ flipDelta (eq13X i) * flipDelta (eq13X j) * eq13Q i j)]
    simp only [Fin.sum_univ_two, Finset.sum_filter]
    norm_num [eq13Q, eq13X]
  have hdiff : quboObj eq13Q (flipSet eq13X Finset.univ) = quboObj eq13Q eq13X := by
    have h := rFlip_change_eq_quad_sub_sum_abs eq13Q_isSymm hopt Finset.univ
    linarith
  refine ⟨eq13Q, eq13X, Finset.univ, eq13Q_isSymm, ⟨0, 1, by decide⟩, hopt, by simp,
    by linarith, hdiff, ?_⟩
  rw [isImprovingRFlip_iff]
  intro ⟨_, hlt⟩
  linarith

/-! ### Global-Optimality Witness and Strategy 1 vs Strategy 2 Separation -/

/-- 3-variable symmetric matrix with diagonals `(4, -6, 4)` and unit off-diagonals `1`. -/
private def globalQ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (if i = 1 then -6 else 4) else 1

/-- Mixed binary solution `(1, 0, 1)` on `Fin 3`. -/
private def globalX3 : Fin 3 → Bool :=
  fun i ↦ i != 1

private theorem globalQ3_isSymm : globalQ3.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [globalQ3]

private theorem globalQ3_maxAbsCoeff : maxAbsCoeff globalQ3 = 6 := by
  apply le_antisymm
  · refine maxAbsCoeff_le (by norm_num) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [globalQ3]
  · have h := abs_entry_le_maxAbsCoeff globalQ3 1 1
    simpa [globalQ3] using h

private theorem globalQ3_deriv (i : Fin 3) :
    quboDeriv globalQ3 globalX3 i = if i = 1 then -4 else 5 := by
  rw [quboDeriv_eq_sum_erase globalQ3_isSymm]
  fin_cases i <;> simp [globalQ3, globalX3, Fin.sum_univ_three] <;> norm_num

private theorem globalQ3_isOneFlipLocalOpt : IsOneFlipLocalOpt globalQ3 globalX3 := by
  rw [eq5_isOneFlipLocalOpt_iff_cases globalQ3_isSymm]
  intro i
  rw [globalQ3_deriv]
  fin_cases i <;> simp [globalX3]

/-- **Unconditional non-degenerate witness for global optimality and Strategy 1 pruning**:
on `Fin 3`, `globalQ3` and mixed vector `x = (1, 0, 1)` certify `IsGlobalOpt` via Theorem 1,
`IsRFlipLocalOpt Q 2 x` via `strategy1Cutoff < 2`, positive cutoff `0 < K`, and strict
candidate-set reduction `|D(n)| < |D(1)|`. -/
theorem nonvacuity_globalOpt_and_pruning :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → Bool),
      Q.IsSymm ∧ (∃ i j, x i ≠ x j) ∧ IsOneFlipLocalOpt Q x ∧ IsGlobalOpt Q x ∧
      0 < strategy1Cutoff Q x (derivSortPerm Q x) 2 ∧
      strategy1Cutoff Q x (derivSortPerm Q x) 2 < 2 ∧
      (strategy1Set Q x (derivSortPerm Q x) 2).card < (strategy2Set Q x 2).card := by
  let π := derivSortPerm globalQ3 globalX3
  have hM2 : rFlipThreshold globalQ3 2 = 6 := by
    rw [rFlipThreshold_eq, globalQ3_maxAbsCoeff]; norm_num
  have hglobal : IsGlobalOpt globalQ3 globalX3 := by
    refine isGlobalOpt_of_forall_not_theorem1 globalQ3_isSymm globalQ3_isOneFlipLocalOpt fun S ↦ ?_
    have hquad_le : rFlipQuadTerm globalQ3 globalX3 S ≤ 3 := by
      rw [rFlipQuadTerm_eq]
      have hterm :
          ∀ p ∈ orderedPairs S,
            flipDelta (globalX3 p.1) * flipDelta (globalX3 p.2) * globalQ3 p.1 p.2 ≤ 1 := by
        intro p hp
        have hlt : p.1 < p.2 := (mem_orderedPairs_iff.mp hp).2.2
        have hne : p.1 ≠ p.2 := ne_of_lt hlt
        have hq : globalQ3 p.1 p.2 = 1 := by simp [globalQ3, hne]
        rw [hq, mul_one]
        rcases flipDelta_mul_eq_one_or_neg_one (globalX3 p.1) (globalX3 p.2) with h1 | h1 <;>
          linarith
      calc
        (∑ p ∈ orderedPairs S,
            flipDelta (globalX3 p.1) * flipDelta (globalX3 p.2) * globalQ3 p.1 p.2)
          ≤ ∑ _p ∈ orderedPairs S, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = ((orderedPairs S).card : ℝ) := by simp
        _ = (Nat.choose S.card 2 : ℝ) := by rw [card_orderedPairs]
        _ ≤ (Nat.choose 3 2 : ℝ) := by
            have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
            exact_mod_cast Nat.choose_le_choose 2 hle
        _ = 3 := by
            have hc : Nat.choose 3 2 = 3 := by decide
            rw [hc]
            norm_num
    by_cases hSne : S.Nonempty
    · obtain ⟨i, hi⟩ := hSne
      have hge4 : (4 : ℝ) ≤ |quboDeriv globalQ3 globalX3 i| := by
        rw [globalQ3_deriv]
        fin_cases i <;> norm_num
      have hsum_ge : (4 : ℝ) ≤ ∑ j ∈ S, |quboDeriv globalQ3 globalX3 j| := by
        calc
          (4 : ℝ) ≤ |quboDeriv globalQ3 globalX3 i| := hge4
          _ = ∑ j ∈ ({i} : Finset (Fin 3)), |quboDeriv globalQ3 globalX3 j| := by simp
          _ ≤ ∑ j ∈ S, |quboDeriv globalQ3 globalX3 j| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.singleton_subset_iff.mpr hi)
                (fun _ _ _ ↦ abs_nonneg _)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      subst hSne
      simp [rFlipQuadTerm_eq]
  have hmono : Monotone (fun i ↦ |quboDeriv globalQ3 globalX3 (π i)|) :=
    monotone_abs_deriv_comp_derivSortPerm globalQ3 globalX3
  have hpref1 : prefixAbsDerivSum globalQ3 globalX3 π 1 ≤ 4 := by
    have h := prefixAbsDerivSum_le_sum_of_monotone globalQ3 globalX3 hmono
      (S := {1}) (Finset.card_singleton 1)
    have h1 : |quboDeriv globalQ3 globalX3 1| = 4 := by
      rw [globalQ3_deriv]; norm_num
    simpa [h1] using h
  have hK_ge1 : 1 ≤ strategy1Cutoff globalQ3 globalX3 π 2 :=
    le_strategy1Cutoff globalQ3 globalX3 π 2 (by decide) (by linarith)
  have hpref2 : (8 : ℝ) ≤ prefixAbsDerivSum globalQ3 globalX3 π 2 := by
    rw [prefixAbsDerivSum_eq]
    have hterm :
        ∀ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 2),
          (4 : ℝ) ≤ |quboDeriv globalQ3 globalX3 (π i)| := by
      intro i _
      rw [globalQ3_deriv]
      cases h : π i == 1
      · have hne : π i ≠ 1 := by simpa using h
        simp [hne]; norm_num
      · have heq : π i = 1 := by simpa using h
        simp [heq]
    have hcard : (Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 2)).card = 2 := by decide
    calc
      (8 : ℝ) = ((Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 2)).card : ℝ) * 4 := by
          rw [hcard]; norm_num
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 2), (4 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 2),
            |quboDeriv globalQ3 globalX3 (π i)| := Finset.sum_le_sum hterm
  have hK_lt2 : strategy1Cutoff globalQ3 globalX3 π 2 < 2 := by
    by_contra hge
    have hge2 : 2 ≤ strategy1Cutoff globalQ3 globalX3 π 2 := by omega
    have hlt := prefixAbsDerivSum_strategy1Cutoff_lt globalQ3 globalX3 π 2 (by linarith)
    have hmono2 := prefixAbsDerivSum_mono globalQ3 globalX3 π hge2
    linarith
  have hcard1 : (strategy1Set globalQ3 globalX3 π 2).card ≤ 1 := by
    have hKeq : strategy1Cutoff globalQ3 globalX3 π 2 = 1 := by omega
    have hsub : strategy1Set globalQ3 globalX3 π 2 ⊆ {π 0} := by
      intro j hj
      rw [mem_strategy1Set_iff, hKeq] at hj
      have h0 : π.symm j = 0 := Fin.ext (by omega)
      rw [Finset.mem_singleton, ← π.apply_symm_apply j, h0]
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hcard2 : (strategy2Set globalQ3 globalX3 2).card = 3 := by
    have huniv : strategy2Set globalQ3 globalX3 2 = Finset.univ := by
      ext i
      rw [mem_strategy2Set_iff, hM2, globalQ3_deriv]
      fin_cases i <;> norm_num
    rw [huniv]
    simp
  have hK_pos : 0 < strategy1Cutoff globalQ3 globalX3 π 2 :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one hK_ge1
  have hcard_lt :
      (strategy1Set globalQ3 globalX3 π 2).card < (strategy2Set globalQ3 globalX3 2).card :=
    lt_of_le_of_lt hcard1 (by omega)
  exact ⟨globalQ3, globalX3, globalQ3_isSymm, ⟨0, 1, by decide⟩, globalQ3_isOneFlipLocalOpt,
    hglobal, hK_pos, hK_lt2, hcard_lt⟩

/-- 3-variable symmetric matrix separating Strategy 1 (`D(n)`) from Strategy 2 (`D(1)`):
diagonals `(4, -4, 5)` and off-diagonal `Q 0 2 = Q 2 0 = -10`. -/
private def sepQ3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 4
    else if i = 1 ∧ j = 1 then -4
    else if i = 2 ∧ j = 2 then 5
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -10
    else 0

/-- Mixed binary vector `(1, 0, 0)` on `Fin 3`. -/
private def sepX3 : Fin 3 → Bool :=
  fun i ↦ i == 0

private theorem sepQ3_isSymm : sepQ3.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sepQ3]

private theorem sepQ3_maxAbsCoeff : maxAbsCoeff sepQ3 = 10 := by
  apply le_antisymm
  · refine maxAbsCoeff_le (by norm_num) fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> norm_num [sepQ3]
  · have h := abs_entry_le_maxAbsCoeff sepQ3 0 2
    simpa [sepQ3] using h

private theorem sepQ3_deriv (i : Fin 3) :
    quboDeriv sepQ3 sepX3 i = if i = 0 then 4 else if i = 1 then -4 else -5 := by
  rw [quboDeriv_eq_sum_erase sepQ3_isSymm]
  fin_cases i <;> simp [sepQ3, sepX3, Fin.sum_univ_three]; norm_num

/-- **Separation between Strategy 1 and Strategy 2** (`paper.md:191, 201`):
an improving 2-flip `S = {0, 2}` from a 1-flip local optimum `x = (1, 0, 0)` need not be a
subset of Strategy 1's prefix set `D(n)`, whereas by Corollary 1 it is always contained in
Strategy 2's `D(1)`. -/
theorem improving_rFlip_not_subset_strategy1Set :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → Bool) (S : Finset (Fin 3)),
      Q.IsSymm ∧ (∃ i j, x i ≠ x j) ∧ IsOneFlipLocalOpt Q x ∧
      IsImprovingRFlip Q 2 x S ∧
      ¬ (S ⊆ strategy1Set Q x (derivSortPerm Q x) 2) ∧
      S ⊆ strategy2Set Q x 2 := by
  let π := derivSortPerm sepQ3 sepX3
  have hopt : IsOneFlipLocalOpt sepQ3 sepX3 := by
    rw [eq5_isOneFlipLocalOpt_iff_cases sepQ3_isSymm]
    intro i
    rw [sepQ3_deriv]
    fin_cases i <;> simp [sepX3]
  have hM2 : rFlipThreshold sepQ3 2 = 10 := by
    rw [rFlipThreshold_eq, sepQ3_maxAbsCoeff]; norm_num
  have hS : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have himp : IsImprovingRFlip sepQ3 2 sepX3 {0, 2} := by
    rw [theorem1_improving_rFlip_iff sepQ3_isSymm hopt hS]
    have hsum : (∑ i ∈ ({0, 2} : Finset (Fin 3)), |quboDeriv sepQ3 sepX3 i|) = 9 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), sepQ3_deriv, sepQ3_deriv]
      norm_num
    have hquad : rFlipQuadTerm sepQ3 sepX3 {0, 2} = 10 := by
      rw [rFlipQuadTerm_eq,
        sum_orderedPairs_eq_sum_filter_gt ({0, 2} : Finset (Fin 3))
          (fun i j ↦ flipDelta (sepX3 i) * flipDelta (sepX3 j) * sepQ3 i j)]
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      simp only [Finset.sum_filter, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      norm_num [sepQ3, sepX3]
    linarith
  have hmono : Monotone (fun i ↦ |quboDeriv sepQ3 sepX3 (π i)|) :=
    monotone_abs_deriv_comp_derivSortPerm sepQ3 sepX3
  have hK_lt3 : strategy1Cutoff sepQ3 sepX3 π 2 < 3 := by
    by_contra hge
    have hge3 : 3 ≤ strategy1Cutoff sepQ3 sepX3 π 2 := by omega
    have hlt := prefixAbsDerivSum_strategy1Cutoff_lt sepQ3 sepX3 π 2 (by linarith)
    have hmono3 := prefixAbsDerivSum_mono sepQ3 sepX3 π hge3
    have hsum3 : prefixAbsDerivSum sepQ3 sepX3 π 3 = 13 := by
      rw [prefixAbsDerivSum_eq]
      have hfilt : (Finset.univ.filter (fun i : Fin 3 ↦ (i : ℕ) < 3)) = Finset.univ := by
        ext i; simp
      rw [hfilt, Equiv.sum_comp π (fun i ↦ |quboDeriv sepQ3 sepX3 i|)]
      simp only [Fin.sum_univ_three, sepQ3_deriv]
      norm_num
    linarith
  have h2_last : π.symm 2 = 2 := by
    by_contra hne
    have hlt : π.symm 2 < (2 : Fin 3) := lt_of_le_of_ne (Fin.le_last _) hne
    have hle : |quboDeriv sepQ3 sepX3 (π (π.symm 2))| ≤ |quboDeriv sepQ3 sepX3 (π 2)| :=
      hmono (le_of_lt hlt)
    rw [Equiv.apply_symm_apply] at hle
    have hpi2_ne : π 2 ≠ 2 := fun h ↦ hne (by simpa [h] using Equiv.symm_apply_apply π 2)
    have hval2 : |quboDeriv sepQ3 sepX3 2| = 5 := by rw [sepQ3_deriv]; norm_num
    have hval_pi2 : |quboDeriv sepQ3 sepX3 (π 2)| = 4 := by
      rw [sepQ3_deriv]
      generalize hk : π 2 = k
      rw [hk] at hpi2_ne
      fin_cases k
      · norm_num
      · norm_num
      · exact (hpi2_ne rfl).elim
    linarith
  have hnot_sub : ¬ (({0, 2} : Finset (Fin 3)) ⊆ strategy1Set sepQ3 sepX3 π 2) := by
    intro hsub
    have hmem : (2 : Fin 3) ∈ strategy1Set sepQ3 sepX3 π 2 :=
      hsub (by simp : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
    rw [mem_strategy1Set_iff, h2_last] at hmem
    change 2 < strategy1Cutoff sepQ3 sepX3 π 2 at hmem
    omega
  exact ⟨sepQ3, sepX3, {0, 2}, sepQ3_isSymm, ⟨0, 1, by decide⟩, hopt, himp, hnot_sub,
    corollary1_improving_rFlip_subset_strategy2Set sepQ3_isSymm hopt himp⟩

end Papers.arxiv_2407_21062

end
