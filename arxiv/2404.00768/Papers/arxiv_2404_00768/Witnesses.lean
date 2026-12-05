module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.LowerBounds
public import Papers.arxiv_2404_00768.Misspecification
public import Papers.arxiv_2404_00768.SpreadAdversary

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Vacuity and Joint-Hypothesis Witnesses

Verifies non-vacuity of the adversary predicates, misspecified inference, and joint-hypothesis
regimes for the main theorems of `arXiv:2404.00768v1` on non-degenerate `d`-ary broadcast trees:

* Concrete non-identity adversaries for `IsSemirandomAdversary`, `IsCFlipAdversary`,
  `IsSpreadAdversary`, and `IsFractionAdversary` on depth-2 binary trees (`d = 2`, `4` leaves).
* Concrete satisfaction of `SolvesMisspecifiedInference` on `rootLeafBroadcastMeasure (Fin 2)`.
* Joint satisfiability of all parameter regimes for `thm_const_corrupt`,
  `cor_intro_misspecification`, `thm_well_spread`, `thm_c_flip`, `lem_small_eps`,
  `lem_contract_large`, `thm_lower_bound_intro`, `thm_non_spread`, and `thm_semi_random_info`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory

private def toggleAllMarked {d t : ℕ} (σ_L x : LeafVec d t) : LeafVec d t :=
  fun v ↦ if x v then !σ_L v else σ_L v

private def toggleHead (σ_L : LeafVec 2 2) : LeafVec 2 2 :=
  fun v ↦ if v = (fun _ ↦ 0) then !σ_L v else σ_L v

private def toggleEvenSubtrees (σ_L : LeafVec 2 2) : LeafVec 2 2 :=
  fun v ↦ if v 1 = 0 then !σ_L v else σ_L v

private lemma hammingDist_toggleEvenSubtrees (σ_L : LeafVec 2 2) :
    hammingDist σ_L (toggleEvenSubtrees σ_L) = 2 := by
  rw [hammingDist]
  have hset : (Finset.univ.filter fun v : Fin 2 → Fin 2 ↦ σ_L v ≠ toggleEvenSubtrees σ_L v) =
      Finset.univ.filter fun v : Fin 2 → Fin 2 ↦ v 1 = 0 := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, toggleEvenSubtrees]
    by_cases hv : v 1 = 0 <;> simp [hv]
  rw [hset]
  decide

/-- Concrete deterministic/PMF `ρ`-semirandom adversary on `d = 2, t = 2` flipping every marked
coordinate (`x v = true`), strictly non-identity whenever any coin is marked. -/
theorem nonvacuous_semirandomAdversary :
    ∃ A : LeafVec 2 2 → LeafVec 2 2 → PMF (LeafVec 2 2),
      IsSemirandomAdversary A ∧
      ∀ σ_L : LeafVec 2 2, A σ_L (fun _ ↦ true) = PMF.pure (flipConfig σ_L) ∧
        flipConfig σ_L ≠ σ_L := by
  refine ⟨fun σ_L x ↦ PMF.pure (toggleAllMarked σ_L x), ?_, fun σ_L ↦ ⟨?_, ?_⟩⟩
  · rw [isSemirandomAdversary_iff]
    intro σ_L x σ_L' hmem
    rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
    subst hmem
    rw [semirandomAdmissible_iff]
    intro v hv
    simp [toggleAllMarked, hv]
  · exact congrArg PMF.pure (funext fun v ↦ by simp [toggleAllMarked, flipConfig_apply])
  · intro heq
    have h0 := congrFun heq (fun _ ↦ 0)
    cases h : σ_L (fun _ ↦ 0) <;> simp [flipConfig_apply, h] at h0

/-- Concrete non-identity `1`-flip adversary on `d = 2, t = 2` (`4` leaves) flipping coordinate
`fun _ ↦ 0`. -/
theorem nonvacuous_cFlipAdversary :
    ∃ A : LeafVec 2 2 → PMF (LeafVec 2 2),
      IsCFlipAdversary 1 A ∧
      ∀ σ_L : LeafVec 2 2, ∃ σ_L' ∈ (A σ_L).support, hammingDist σ_L σ_L' = 1 := by
  have hham (σ_L : LeafVec 2 2) : hammingDist σ_L (toggleHead σ_L) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨(fun _ ↦ (0 : Fin 2)), ?_⟩
    ext v
    by_cases hv : v = (fun _ ↦ 0) <;> simp [toggleHead, hv]
  refine ⟨fun σ_L ↦ PMF.pure (toggleHead σ_L), ?_, fun σ_L ↦ ⟨toggleHead σ_L, by simp, hham σ_L⟩⟩
  rw [isCFlipAdversary_iff]
  intro σ_L σ_L' hmem
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  subst hmem
  exact (hham σ_L).le

/-- Concrete `(1, 1)`-spread adversary on `d = 2, t = 2` flipping two global leaves (`1` in each
height-`1` subtree), proving `IsSpreadAdversary 1 1` is strictly broader than `1`-flip. -/
theorem nonvacuous_spreadAdversary :
    ∃ A : LeafVec 2 2 → PMF (LeafVec 2 2),
      IsSpreadAdversary 1 1 (by omega) A ∧
      ∀ σ_L : LeafVec 2 2, ∃ σ_L' ∈ (A σ_L).support, hammingDist σ_L σ_L' = 2 := by
  refine ⟨fun σ_L ↦ PMF.pure (toggleEvenSubtrees σ_L), ?_, fun σ_L ↦
    ⟨toggleEvenSubtrees σ_L, by simp, hammingDist_toggleEvenSubtrees σ_L⟩⟩
  rw [isSpreadAdversary_iff]
  intro σ_L σ_L' hmem
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  subst hmem
  rw [spreadAdmissible_iff]
  intro u
  have hsub : hammingDist (subtreeAt (by omega : 1 ≤ 2) σ_L u)
      (subtreeAt (by omega : 1 ≤ 2) (toggleEvenSubtrees σ_L) u) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨(fun _ ↦ 0), ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, subtreeAt_def,
      subtreeLeaves_def, toggleEvenSubtrees]
    have hidx : (Fin.append (u ∘ Fin.cast (rfl : 2 - 1 = 1)) w ∘
        Fin.cast (rfl : 1 + 1 = 2)) 1 = w 0 := by rfl
    have hweq : w = (fun _ ↦ 0) ↔ w 0 = 0 := by
      constructor
      · intro h; rw [h]
      · intro h; ext j; rw [Fin.eq_zero j, h]
    change (σ_L (Fin.append (u ∘ Fin.cast rfl) w ∘ Fin.cast rfl) ≠
      if (Fin.append (u ∘ Fin.cast rfl) w ∘ Fin.cast rfl) 1 = 0 then
        !σ_L (Fin.append (u ∘ Fin.cast rfl) w ∘ Fin.cast rfl)
      else σ_L (Fin.append (u ∘ Fin.cast rfl) w ∘ Fin.cast rfl)) ↔ w = fun _ ↦ 0
    rw [hidx, hweq]
    by_cases h0 : w 0 = 0 <;> simp [h0]
  exact hsub.le

/-- Concrete `(1 / 2)`-fraction adversary on `d = 2, t = 2` flipping `2 = (1 / 2) * 2^2` leaves. -/
theorem nonvacuous_fractionAdversary :
    ∃ A : LeafVec 2 2 → PMF (LeafVec 2 2), IsFractionAdversary (1 / 2) A := by
  refine ⟨fun σ_L ↦ PMF.pure (toggleEvenSubtrees σ_L), ?_⟩
  rw [isFractionAdversary_iff]
  intro σ_L σ_L' hmem
  rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
  subst hmem
  rw [hammingDist_toggleEvenSubtrees σ_L]
  norm_num

/-- Concrete satisfaction of `SolvesMisspecifiedInference` on the depth-`1` binary broadcast tree
(`d = 2, ε = 1 / 2`) for full observation `S_fam = {Set.univ}` and `δ = 0`. -/
theorem nonvacuous_solvesMisspecifiedInference :
    SolvesMisspecifiedInference (rootLeafBroadcastMeasure (Fin 2) (1 / 2) 1) {Set.univ}
      (fun σ_L ↦ biasMeasure (bpBelief (1 / 2) 1 σ_L)) 0 := by
  refine solvesMisspecifiedInference_of_maskAdvTvError_le
    (fun σ_L ↦ instIsProbabilityMeasureBiasMeasure (bpBelief (1 / 2) 1 σ_L)) fun T hT ↦ ?_
  rcases Set.mem_singleton_iff.mp hT with rfl
  rw [maskAdvTvError_def]
  refine (integral_mono .of_finite .of_finite (g := fun _ ↦ (0 : ℝ)) fun p ↦ ?_).trans_eq
    (integral_zero _ _)
  rw [advMax_le_iff]
  intro τ' hadm
  have hEq : τ' = p.2 := funext fun v ↦ by
    have hfalse : complementMask (Set.univ : Set (Fin 1 → Fin 2)) v = false := by
      simp [complementMask_eq_false_iff]
    exact (semirandomAdmissible_iff _ _ _).mp hadm v hfalse
  subst hEq
  rw [← posteriorRootGivenLeaves_eq_biasMeasure (Fin 2) (by norm_num) 1 p.2,
    probTvDist_self]

private lemma exists_nat_log_div_lt {C ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : ℕ, 2 ≤ d ∧ C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ) := by
  have h1m : 0 < 1 - ε := by linarith [hε.2]
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε.1
  obtain ⟨d, hd⟩ := exists_nat_gt (max 2 ((4 * max C 0 / (ε ^ 2 * Real.sqrt (1 - ε))) ^ 2 +
    4 * max C 0 / (1 - ε)))
  have hd2r : (2 : ℝ) < d := lt_of_le_of_lt (le_max_left _ _) hd
  have hd2 : 2 ≤ d := by exact_mod_cast hd2r.le
  have hd_pos : (0 : ℝ) < d := by positivity
  refine ⟨d, hd2, ?_⟩
  have hlog : Real.log ((d : ℝ) / (1 - ε)) ≤ 2 * Real.sqrt ((d : ℝ) / (1 - ε)) := by
    have hx : 0 < (d : ℝ) / (1 - ε) := div_pos hd_pos h1m
    have hlog1 : Real.log (Real.sqrt ((d : ℝ) / (1 - ε))) ≤ Real.sqrt ((d : ℝ) / (1 - ε)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    have hsq : Real.sqrt ((d : ℝ) / (1 - ε)) ^ 2 = (d : ℝ) / (1 - ε) := Real.sq_sqrt hx.le
    calc
      Real.log ((d : ℝ) / (1 - ε))
          = Real.log (Real.sqrt ((d : ℝ) / (1 - ε)) ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt ((d : ℝ) / (1 - ε))) := Real.log_pow _ 2
      _ ≤ 2 * (Real.sqrt ((d : ℝ) / (1 - ε)) - 1) := by linarith
      _ ≤ 2 * Real.sqrt ((d : ℝ) / (1 - ε)) := by linarith
  have hlog_pos : 0 < Real.log ((d : ℝ) / (1 - ε)) :=
    Real.log_pos ((one_lt_div h1m).mpr (by linarith [hε.1]))
  have hC1 : C * Real.log ((d : ℝ) / (1 - ε)) ≤ max C 0 * (2 * Real.sqrt ((d : ℝ) / (1 - ε))) :=
    (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_pos.le).trans
      (mul_le_mul_of_nonneg_left hlog (le_max_right C 0))
  have hsqrt_div : Real.sqrt ((d : ℝ) / (1 - ε)) = Real.sqrt (d : ℝ) / Real.sqrt (1 - ε) :=
    Real.sqrt_div hd_pos.le (1 - ε)
  have hsqrt_lt : 2 * max C 0 / Real.sqrt (1 - ε) < ε ^ 2 * Real.sqrt (d : ℝ) := by
    have hrt_d : 4 * max C 0 / (ε ^ 2 * Real.sqrt (1 - ε)) < Real.sqrt (d : ℝ) := by
      have hsq_lt : (4 * max C 0 / (ε ^ 2 * Real.sqrt (1 - ε))) ^ 2 < (d : ℝ) :=
        lt_of_le_of_lt ((le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)) hd
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * max C 0 / (ε ^ 2 * Real.sqrt (1 - ε)))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    have hmul_lt : 4 * max C 0 < Real.sqrt (d : ℝ) * (ε ^ 2 * Real.sqrt (1 - ε)) :=
      (div_lt_iff₀ (mul_pos hε2 (Real.sqrt_pos.mpr h1m))).mp hrt_d
    have h1 : 4 * max C 0 / Real.sqrt (1 - ε) < ε ^ 2 * Real.sqrt (d : ℝ) := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1m)]
      linarith
    have h24 : 2 * max C 0 / Real.sqrt (1 - ε) ≤ 4 * max C 0 / Real.sqrt (1 - ε) := by
      rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr h1m)]
      linarith [le_max_right C 0]
    linarith
  have hm : 2 * max C 0 / Real.sqrt (1 - ε) * Real.sqrt (d : ℝ) <
      (ε ^ 2 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) :=
    mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hd_pos)
  rw [hsqrt_div] at hC1
  have hr1 : max C 0 * (2 * (Real.sqrt (d : ℝ) / Real.sqrt (1 - ε))) =
      (2 * max C 0 / Real.sqrt (1 - ε)) * Real.sqrt (d : ℝ) := by ring
  have hr2 : (ε ^ 2 * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) = ε ^ 2 * (d : ℝ) := by
    rw [mul_assoc, Real.mul_self_sqrt hd_pos.le]
  linarith

/-- Joint-hypothesis non-vacuity for `thm_const_corrupt`, `cor_intro_misspecification`,
`thm_well_spread`, `thm_c_flip`, `lem_small_eps`, `lem_contract_large`, `thm_lower_bound_intro`,
`thm_non_spread`, and `thm_semi_random_info`: every constant-threshold hypothesis holds jointly on
non-degenerate `d ≥ 2` trees. -/
theorem nonvacuous_main_theorems_hypotheses :
    (∃ (C : ℝ) (d : ℕ) (ε : ℝ), C > 0 ∧ 2 ≤ d ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      C * Real.log ((d : ℝ) / (1 - ε)) < ε ^ 2 * (d : ℝ)) ∧
    (∃ (C : ℝ) (c d : ℕ) (ε : ℝ), C > 0 ∧ 2 ≤ d ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      C * Real.log (d : ℝ) < ε ^ 2 * (d : ℝ) ∧ 1 ≤ c) ∧
    (∃ (C : ℝ) (c d : ℕ) (ε δ : ℝ), C > 0 ∧ 2 ≤ d ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      C < ε ^ 2 * (d : ℝ) ∧ 0 < δ ∧ 1 ≤ c) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C, hC, _⟩ := thm_const_corrupt
    obtain ⟨d, hd2, hd⟩ := exists_nat_log_div_lt (C := C) (ε := 1 / 2) (by norm_num)
    exact ⟨C, d, 1 / 2, hC, hd2, by norm_num, hd⟩
  · obtain ⟨C, hC, _⟩ := thm_well_spread
    obtain ⟨d, hd2, hd⟩ := exists_nat_log_div_lt (C := C) (ε := 1 / 2) (by norm_num)
    have hlog : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) / (1 - (1 / 2 : ℝ))) :=
      Real.log_le_log (by positivity) (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hClog : C * Real.log (d : ℝ) < (1 / 2 : ℝ) ^ 2 * (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog hC.le).trans_lt hd
    exact ⟨C, 1, d, 1 / 2, hC, hd2, by norm_num, hClog, le_rfl⟩
  · obtain ⟨C, hC, _⟩ := thm_c_flip
    obtain ⟨d, hd⟩ := exists_nat_gt (max 2 (4 * C))
    have hd2 : 2 ≤ d := by exact_mod_cast (le_max_left 2 (4 * C)).trans hd.le
    have hCd : C < (1 / 2 : ℝ) ^ 2 * (d : ℝ) := by
      have h4C : 4 * C < (d : ℝ) := (le_max_right 2 (4 * C)).trans_lt hd
      linarith
    exact ⟨C, 1, d, 1 / 2, 1 / 10, hC, hd2, by norm_num, hCd, by norm_num, le_rfl⟩

end Papers.arxiv_2404_00768
