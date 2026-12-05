module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15963.Deterministic
public import Papers.arxiv_2405_15963.DetLowerBound
public import Papers.arxiv_2405_15963.RandCliques
public import Papers.arxiv_2405_15963.RandLinesCost
public import Papers.arxiv_2405_15963.LowerBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate (`n = 4`) intended-domain witnesses jointly
inhabiting the problem specifications (`cliqueProblem`, `lineProblem`), deterministic and
randomized algorithm families (`IsDetMinDistClique`, `IsDetMinDistLine`, `randCliqueStrategy`,
`randLineStrategy`), and all headline upper and lower bounds of Julien Dallot, Maciej Pacut,
Marcin Bienkowski, Darya Melnyk, and Stefan Schmid, *Learning Minimum Linear Arrangement of Cliques
and Lines* (`arXiv:2405.15963`).

## Main results

* `witness_n4_instance`: concrete `n = 4` request sequence and static offline schedules for both
  `cliqueProblem 4` and `lineProblem 4` with strictly positive offline cost and a 4-vertex
  connected final path.
* `witness_det_bounds_n4`: jointly instantiates `det_clique_isCompetitive`,
  `det_line_isCompetitive`, `lb_det_clique`, `lb_det_line`, `lb_det_clique_ratio`, and
  `lb_det_line_ratio` on `detCliqueStrategy 4` and `detLineStrategy 4`.
* `witness_rand_bounds_n4`: jointly instantiates `final_comp_ratio_cliques`,
  `final_comp_ratio_lines_sharp`, `final_comp_ratio_lines`, `behavioral_lower_bound_cliques`,
  `behavioral_lower_bound_lines`, `rand_lower_bound_cliques`, and `rand_lower_bound_lines` on
  concrete `n = 4` strategies.
-/

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open scoped ENNReal

/-- Concrete `TreeInput 2` on `4` vertices swapping vertices `0` and `3` at level `0` and using the
identity at level `1`, producing the 4-vertex path `[3, 1, 2, 0]`. -/
private def witnessTreeInput4 : TreeInput 2 := fun ℓ ↦
  match ℓ with
  | ⟨0, _⟩ => Equiv.swap (0 : Fin 4) 3
  | ⟨1, _⟩ => 1

/-- Non-degenerate `n = 4` witness for `cliqueProblem 4`, `lineProblem 4`, valid schedules,
strictly positive offline cost, and `opt_lower_bound_{clique,line}`. -/
theorem witness_n4_instance :
    ∃ (reqs : List (Fin 4 × Fin 4))
      (offC : List (cliqueProblem 4).State) (offL : List (lineProblem 4).State),
      reqs.length = 3 ∧
      (cliqueProblem 4).ValidInit (⊥, 1) ∧
      (lineProblem 4).ValidInit (⊥, 1) ∧
      (cliqueProblem 4).ValidSchedule (⊥, 1) reqs offC ∧
      (lineProblem 4).ValidSchedule (⊥, 1) reqs offL ∧
      0 < (cliqueProblem 4).scheduleCost (⊥, 1) reqs offC ∧
      0 < (lineProblem 4).scheduleCost (⊥, 1) reqs offL ∧
      kendallDist (1 : Equiv.Perm (Fin 4)) ((cliqueProblem 4).finalState (⊥, 1) offC).2 ≤
        (cliqueProblem 4).scheduleCost (⊥, 1) reqs offC ∧
      kendallDist (1 : Equiv.Perm (Fin 4)) ((lineProblem 4).finalState (⊥, 1) offL).2 ≤
        (lineProblem 4).scheduleCost (⊥, 1) reqs offL := by
  have hm : 2 ^ 2 ≤ 4 := by omega
  set reqs := treeReqs hm witnessTreeInput4
  set π := treeFinalPerm hm witnessTreeInput4
  set offC := staticCliqueOffStates ⊥ π reqs
  set offL := staticLineOffStates ⊥ π reqs
  obtain ⟨hvC, hcC⟩ := staticCliqueOffStates_valid_and_cost hm witnessTreeInput4 (by omega)
  obtain ⟨hvL, hcL⟩ := staticLineOffStates_valid_and_cost hm witnessTreeInput4 (by omega)
  have hlen : reqs.length = 3 := by
    rw [show reqs = treeReqs hm witnessTreeInput4 from rfl, treeReqs_length]
    norm_num
  have hpos : 0 < kendallDist (1 : Equiv.Perm (Fin 4)) π := by
    by_contra h0
    have hkd : kendallDist (1 : Equiv.Perm (Fin 4)) π = 0 := by omega
    have hπ1 : π = 1 := (kendallDist_eq_zero_iff.mp hkd).symm
    have h3 : π (3 : Fin 4) = (0 : Fin 4) := by
      have hget := treeFinalPerm_apply_getElem hm witnessTreeInput4 0
        (by rw [treeBlocks_length]; norm_num)
      have h0eq : (treeBlocks hm witnessTreeInput4 2 le_rfl ⟨0, by norm_num⟩)[0]'(by
          rw [treeBlocks_length]; norm_num) = (3 : Fin 4) := by
        simp [treeBlocks_succ, treeBlocks_zero, witnessTreeInput4]
      rw [h0eq] at hget
      simpa [π] using hget
    rw [hπ1] at h3
    have hval := congr_arg Fin.val h3
    simp at hval
  refine ⟨reqs, offC, offL, hlen, rfl, rfl, hvC, hvL, hcC ▸ hpos, hcL ▸ hpos,
    opt_lower_bound_clique hvC, opt_lower_bound_line hvL⟩

/-- Joint intended-domain witness for deterministic upper and lower bounds (`thm:det-linear` and
`thm:lb-det`) on `detCliqueStrategy 4` and `detLineStrategy 4`: both belong to the `DET` family,
are `(2 * 4 - 2) = 6`-competitive, and satisfy the `Ω(n)` ratio lower bound `4 / 4 ≤ 6`. -/
theorem witness_det_bounds_n4 :
    IsDetMinDistClique (detCliqueStrategy 4) ∧
    IsDetMinDistLine (detLineStrategy 4) ∧
    (detCliqueStrategy 4).IsCompetitive 6 0 ∧
    (detLineStrategy 4).IsCompetitive 6 0 ∧
    ((4 : ℝ) / 4 ≤ (6 : ℝ) ∧ ((4 : ℝ) - 4) / 2 ≤ (6 : ℝ)) := by
  have hDC : IsDetMinDistClique (detCliqueStrategy 4) := isDetMinDistClique_detCliqueStrategy 4
  have hDL : IsDetMinDistLine (detLineStrategy 4) := isDetMinDistLine_detLineStrategy 4
  have hcompC : (detCliqueStrategy 4).IsCompetitive 6 0 := det_clique_isCompetitive hDC
  have hcompL : (detLineStrategy 4).IsCompetitive 6 0 := det_line_isCompetitive hDL
  have hlbC := lb_det_clique_ratio (n := 4) (by omega) hDC (c := (6 : ℝ))
    fun s₀ hs₀ reqs off hv ↦ by
      have h := hcompC s₀ hs₀ reqs off hv
      rw [Nat.add_zero] at h
      exact_mod_cast h
  have hlbL := lb_det_line_ratio (n := 4) (by omega) hDL (c := (6 : ℝ))
    fun s₀ hs₀ reqs off hv ↦ by
      have h := hcompL s₀ hs₀ reqs off hv
      rw [Nat.add_zero] at h
      exact_mod_cast h
  exact ⟨hDC, hDL, hcompC, hcompL, hlbC.1, hlbL.2⟩

/-- Joint intended-domain witness for randomized upper and lower bounds
(`thm:final_comp_ratio_cliques`, `thm:final_comp_ratio_lines`, and Section 5.1 lower bounds) on
`randCliqueStrategy 4`, `randLineStrategy 4`, and pure `RandStrategy` embeddings of
`detCliqueStrategy 4` and `detLineStrategy 4`. -/
theorem witness_rand_bounds_n4 :
    (randCliqueStrategy 4).IsCompetitive (ENNReal.ofReal (4 * Real.log ((4 : ℕ) : ℝ))) 0 ∧
    (randLineStrategy 4).IsCompetitive (ENNReal.ofReal (4 * Real.log ((4 : ℕ) : ℝ))) 0 ∧
    (randLineStrategy 4).IsCompetitive (ENNReal.ofReal (8 * Real.log ((4 : ℕ) : ℝ))) 0 ∧
    ((1 / 16 : ℝ) * Real.logb 2 ((4 : ℕ) : ℝ) ≤ 4 * Real.log ((4 : ℕ) : ℝ)) ∧
    ((1 / 16 : ℝ) * Real.logb 2 ((4 : ℕ) : ℝ) ≤ 8 * Real.log ((4 : ℕ) : ℝ)) ∧
    ((1 / 16 : ℝ) * Real.logb 2 ((4 : ℕ) : ℝ) ≤ (6 : ℝ)) ∧
    ((1 / 16 : ℝ) * Real.log ((4 : ℕ) : ℝ) ≤ (6 : ℝ)) := by
  have hRC := final_comp_ratio_cliques (n := 4) (by omega)
  have hRL_sharp := final_comp_ratio_lines_sharp (n := 4) (by omega)
  have hRL := final_comp_ratio_lines (n := 4) (by omega)
  have hlog_nn : 0 ≤ Real.log ((4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have hlb_RC := behavioral_lower_bound_cliques (n := 4) (by omega) (randCliqueStrategy 4)
    (by linarith) hRC
  have hlb_RL := behavioral_lower_bound_lines (n := 4) (by omega) (randLineStrategy 4)
    (by linarith) hRL
  have hpureC :
      RandStrategy.IsCompetitive (PMF.pure (detCliqueStrategy 4)) (ENNReal.ofReal (6 : ℝ)) 0 := by
    have h6 : ENNReal.ofReal (6 : ℝ) = ((6 : ℕ) : ℝ≥0∞) := by norm_num
    rw [h6]
    simpa only [Nat.cast_zero] using
      (RandStrategy.isCompetitive_pure_iff (detCliqueStrategy 4) 6 0).mpr
        (det_clique_isCompetitive (isDetMinDistClique_detCliqueStrategy 4))
  have hpureL :
      RandStrategy.IsCompetitive (PMF.pure (detLineStrategy 4)) (ENNReal.ofReal (6 : ℝ)) 0 := by
    have h6 : ENNReal.ofReal (6 : ℝ) = ((6 : ℕ) : ℝ≥0∞) := by norm_num
    rw [h6]
    simpa only [Nat.cast_zero] using
      (RandStrategy.isCompetitive_pure_iff (detLineStrategy 4) 6 0).mpr
        (det_line_isCompetitive (isDetMinDistLine_detLineStrategy 4))
  have hlb_randC := rand_lower_bound_cliques (n := 4) (by omega)
    (PMF.pure (detCliqueStrategy 4)) (by norm_num) hpureC
  have hlb_randL := rand_lower_bound_lines (n := 4) (by omega)
    (PMF.pure (detLineStrategy 4)) (by norm_num) hpureL
  exact ⟨hRC, hRL_sharp, hRL, hlb_RC.1, hlb_RL.1, hlb_randC.1, hlb_randL.2⟩

end Papers.arxiv_2405_15963
