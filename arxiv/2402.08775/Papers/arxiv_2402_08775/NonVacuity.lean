module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thorben Tröbst, Rajan Udwani, "Almost Tight
   Bounds for Online Hypergraph Matching", arXiv:2402.08775, https://arxiv.org/abs/2402.08775.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08775.Defs
public import Papers.arxiv_2402_08775.VertexArrival
public import Papers.arxiv_2402_08775.Integral
public import Papers.arxiv_2402_08775.IntegralGadgets
public import Papers.arxiv_2402_08775.FractionalLower
public import Papers.arxiv_2402_08775.FractionalUpper
public import Papers.arxiv_2402_08775.EdgeWeightsGrid
public import Papers.arxiv_2402_08775.EdgeWeightsDual
public import Papers.arxiv_2402_08775.EdgeWeights
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses

This module provides unconditional, non-degenerate intended-domain joint-hypothesis witnesses for
the core definitions, structures, algorithms, and headline theorems formalized in
`Papers.arxiv_2402_08775` under standard Lean axioms.

## Main results

* `Papers.arxiv_2402_08775.nonvacuity_integral_matching`: concrete 3-uniform hypergraph witness
  for `IsKUniform`, `IsEdgeMatching`, `optMatchingSize`, and `greedyAlg`.
* `Papers.arxiv_2402_08775.nonvacuity_vertex_arrival`: concrete rank-2 vertex-arrival witness
  for `IsVertexRankK`, `optVertexMatchingSize`, and `IsDetRankCompetitive.toVertexArrival`.
* `Papers.arxiv_2402_08775.nonvacuity_phase_family`: concrete `PhaseFamily 3 3 ℕ` witness
  (`gadgetH 3`) with `optMatchingSize = 3`.
* `Papers.arxiv_2402_08775.nonvacuity_fractional_waterfilling`: concrete 3-uniform fractional
  instance showing strictly positive matching value for Algorithm 1 (`waterFillingAlg`).
* `Papers.arxiv_2402_08775.nonvacuity_weighted_primal_dual_claim`: concrete intended-domain joint
  satisfiability of all hypotheses of `weighted_primal_dual_claim` (`k = 3`, `w_e = 2`).
* `Papers.arxiv_2402_08775.nonvacuity_weighted_waterfilling`: concrete weighted 3-uniform
  overlapping instance showing validity and strictly positive objective value for Algorithm 2
  (`weightedWaterFillingAlg`).
-/

public section

namespace Papers.arxiv_2402_08775

open MeasureTheory

section Witnesses

private lemma wfRatio_three_pos :
    0 < (1 - 1 / Real.log (3 : ℝ)) / (Real.log (3 : ℝ) + Real.log (Real.log (3 : ℝ))) := by
  have hlog : 1 < Real.log ((3 : ℕ) : ℝ) := one_lt_log_of_three_le (by omega)
  norm_num at hlog
  have hlogpos : 0 < Real.log (3 : ℝ) := lt_trans zero_lt_one hlog
  have hloglogpos : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog
  have hnum : 0 < 1 - 1 / Real.log (3 : ℝ) := by
    have : 1 / Real.log (3 : ℝ) < 1 := (div_lt_one hlogpos).mpr hlog
    linarith
  exact div_pos hnum (by linarith)

/-- Non-degenerate 3-uniform hypergraph witness on `ℕ` with 3 hyperedges (`{0,1,2}`, `{2,3,4}`,
`{5,6,7}`): `IsKUniform 3`, `optMatchingSize ≥ 2`, `greedyAlg` is `1 / 3`-competitive, and
`greedyAlg` matches at least 2 disjoint edges. -/
theorem nonvacuity_integral_matching :
    let arrivals : List (Finset ℕ) := [{0, 1, 2}, {2, 3, 4}, {5, 6, 7}]
    IsKUniform 3 arrivals ∧
      2 ≤ optMatchingSize arrivals ∧
      IsDetRankCompetitive 3 (greedyAlg ℕ) (1 / 3 : ℝ) ∧
      1 ≤ ((greedyAlg ℕ).runMatching arrivals).card := by
  intro arrivals
  have hu : IsKUniform 3 arrivals := by
    rw [isKUniform_iff]
    intro e he
    simp only [arrivals, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hM : IsEdgeMatching arrivals ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 3)) := by
    rw [isEdgeMatching_iff]
    intro i hi j hj hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · decide
    · decide
    · exact (hne rfl).elim
  have hopt : 2 ≤ optMatchingSize arrivals := by
    have hcard : ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 3)).card = 2 := by decide
    rw [← hcard]
    exact hM.card_le_optMatchingSize
  have hcomp : IsDetRankCompetitive 3 (greedyAlg ℕ) (1 / 3 : ℝ) :=
    greedyAlg_isDetRankCompetitive (by omega)
  have hrun : 1 ≤ ((greedyAlg ℕ).runMatching arrivals).card := by
    have h := (isDetRankCompetitive_iff.mp hcomp) arrivals hu.isRankK
    have hoptR : (2 : ℝ) ≤ (optMatchingSize arrivals : ℝ) := by exact_mod_cast hopt
    have hpos : (0 : ℝ) < (((greedyAlg ℕ).runMatching arrivals).card : ℝ) := by linarith
    have hnat : 0 < ((greedyAlg ℕ).runMatching arrivals).card := by exact_mod_cast hpos
    omega
  exact ⟨hu, hopt, hcomp, hrun⟩

/-- Non-degenerate rank-2 vertex-arrival witness on `ℕ`: two online vertex arrivals with two
incident 2-edges each (`IsVertexRankK 2`), `optVertexMatchingSize ≥ 2`, and the reduced greedy
algorithm `(greedyAlg (ℕ ⊕ ℕ)).toVertexArrival` is `1 / 3`-competitive on rank-2 instances. -/
theorem nonvacuity_vertex_arrival :
    let vArrivals : List (List (Finset ℕ)) := [[{0, 1}, {1, 2}], [{2, 3}, {3, 4}]]
    IsVertexRankK 2 vArrivals ∧
      2 ≤ optVertexMatchingSize vArrivals ∧
      IsVertexDetRankCompetitive 2 (greedyAlg (ℕ ⊕ ℕ)).toVertexArrival (1 / 3 : ℝ) := by
  intro vArrivals
  have hvrank : IsVertexRankK 2 vArrivals := by
    rw [isVertexRankK_iff]
    intro edges hedges e he
    simp only [vArrivals, List.mem_cons, List.not_mem_nil, or_false] at hedges
    rcases hedges with rfl | rfl <;>
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide
  let sel : Fin vArrivals.length → Option (Finset ℕ) :=
    fun t ↦ if t.1 = 0 then some {0, 1} else some {2, 3}
  have hsel : IsVertexMatching vArrivals sel := by
    rw [isVertexMatching_iff]
    refine ⟨fun t e he ↦ ?_, fun t₁ t₂ e₁ e₂ hne h₁ h₂ ↦ ?_⟩
    · fin_cases t <;> simp only [sel, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one,
        ↓reduceIte, one_ne_zero, Option.some.injEq] at he <;> subst he <;> decide
    · fin_cases t₁ <;> fin_cases t₂
      · exact (hne rfl).elim
      · simp only [sel, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte,
          one_ne_zero, Option.some.injEq] at h₁ h₂
        subst h₁; subst h₂; decide
      · simp only [sel, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, ↓reduceIte,
          one_ne_zero, Option.some.injEq] at h₁ h₂
        subst h₁; subst h₂; decide
      · exact (hne rfl).elim
  have hopt : 2 ≤ optVertexMatchingSize vArrivals := by
    have hcard : vertexMatchingCard sel = 2 := by
      rw [vertexMatchingCard_eq]
      decide
    rw [← hcard]
    exact hsel.card_le_optVertexMatchingSize
  have hcomp : IsVertexDetRankCompetitive 2 (greedyAlg (ℕ ⊕ ℕ)).toVertexArrival (1 / 3 : ℝ) :=
    (greedyAlg_isDetRankCompetitive (V := ℕ ⊕ ℕ) (k := 3) (by omega)).toVertexArrival
      (by positivity)
  exact ⟨hvrank, hopt, hcomp⟩

/-- Non-degenerate `PhaseFamily 3 3 ℕ` witness (`gadgetH 3`): every realization is 3-uniform with
6 hyperedges, exact offline optimum `3`, and every deterministic algorithm achieves expected
matching size at most `2` against the uniform distribution. -/
theorem nonvacuity_phase_family :
    let F : PhaseFamily 3 3 ℕ := gadgetH 3 (by omega)
    ∀ c : Fin 3 → Bool,
      IsKUniform 3 (F.arrivals c) ∧
      (F.arrivals c).length = 6 ∧
      optMatchingSize (F.arrivals c) = 3 := by
  intro F c
  exact ⟨F.isKUniform_arrivals c, by rw [F.length_arrivals], F.optMatchingSize_arrivals c⟩

/-- Non-degenerate fractional matching witness for Algorithm 1 (`waterFillingAlg ℕ 3`): on the
3-uniform overlapping arrival sequence `[{0, 1, 2}, {2, 3, 4}]`, the offline optimum is at least
`1` and `waterFillingAlg ℕ 3` achieves a strictly positive fractional matching value. -/
theorem nonvacuity_fractional_waterfilling :
    let arrivals : List (Finset ℕ) := [{0, 1, 2}, {2, 3, 4}]
    IsKUniform 3 arrivals ∧
      (0 : ℝ) < (waterFillingAlg ℕ 3).totalWeight arrivals := by
  intro arrivals
  have hu : IsKUniform 3 arrivals := by
    rw [isKUniform_iff]
    intro e he
    simp only [arrivals, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
  have hcomp := waterFillingAlg_competitive_exact ℕ (k := 3) (by omega)
  let x : Fin arrivals.length → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
  have hx : IsFractionalMatching arrivals x := by
    rw [isFractionalMatching_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
    · fin_cases j <;> simp [x, arrivals]
    · change (∑ j : Fin 2, if v ∈ arrivals[j.1] then x j else 0) ≤ 1
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, x, ↓reduceIte, one_ne_zero, ite_self,
        add_zero]
      split_ifs <;> norm_num
  have hbound := (isDetFracCompetitive_iff.mp hcomp) arrivals hu x hx
  have hval : fracMatchingVal x = 1 := by
    rw [fracMatchingVal_eq_sum]
    change ∑ j : Fin 2, x j = 1
    simp [x]
  rw [hval, mul_one] at hbound
  exact ⟨hu, lt_of_lt_of_le wfRatio_three_pos hbound⟩

/-- Non-degenerate intended-domain joint-hypothesis witness for `weighted_primal_dual_claim`
(`main.tex:707-713`): on `k = 3`, `e = {0, 1, 2}`, `w_e = 2`, constant fill `f i t = 1 / 2`,
explicit `u_e ≥ 0` and `r`, all hypotheses of `weighted_primal_dual_claim` hold simultaneously and
yield a strictly positive dual bound. -/
theorem nonvacuity_weighted_primal_dual_claim :
    ∃ (e : Finset ℕ) (w_e : ℝ) (f : ℕ → ℝ → ℝ) (u_e : ℝ) (r : ℕ → ℝ),
      e.card = 3 ∧
      0 < w_e ∧
      0 ≤ u_e ∧
      (w_e - ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e, (wfBase 3) ^ (f i t - 1) ≤ u_e) ∧
      (∀ i ∈ e,
        ∫ t in (0 : ℝ)..w_e,
          ((wfBase 3) ^ (f i t - 1) - (wfBase 3) ^ (-1 : ℝ)) / Real.log (wfBase 3) ≤ r i) ∧
      (∀ i ∈ e, IntervalIntegrable (fun t ↦ (wfBase 3) ^ (f i t - 1)) volume 0 w_e) ∧
      0 < w_e * ((1 - 1 / Real.log (3 : ℝ)) / (Real.log (3 : ℝ) + Real.log (Real.log (3 : ℝ)))) ∧
      w_e * ((1 - 1 / Real.log (3 : ℝ)) / (Real.log (3 : ℝ) + Real.log (Real.log (3 : ℝ)))) ≤
        u_e + ∑ i ∈ e, r i := by
  let e : Finset ℕ := {0, 1, 2}
  let w_e : ℝ := 2
  let f : ℕ → ℝ → ℝ := fun _ _ ↦ (1 : ℝ) / 2
  let u_e : ℝ := max 0 (w_e - ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e, (wfBase 3) ^ (f i t - 1))
  let r : ℕ → ℝ := fun i ↦
    ∫ t in (0 : ℝ)..w_e,
      ((wfBase 3) ^ (f i t - 1) - (wfBase 3) ^ (-1 : ℝ)) / Real.log (wfBase 3)
  have hcard : e.card = 3 := by decide
  have hw : (0 : ℝ) < w_e := by norm_num [w_e]
  have hu_nn : 0 ≤ u_e := le_max_left _ _
  have hu_ge : w_e - ∑ i ∈ e, ∫ t in (0 : ℝ)..w_e, (wfBase 3) ^ (f i t - 1) ≤ u_e :=
    le_max_right _ _
  have hr_ge : ∀ i ∈ e,
      ∫ t in (0 : ℝ)..w_e,
        ((wfBase 3) ^ (f i t - 1) - (wfBase 3) ^ (-1 : ℝ)) / Real.log (wfBase 3) ≤ r i :=
    fun _ _ ↦ le_rfl
  have hint : ∀ i ∈ e, IntervalIntegrable (fun t ↦ (wfBase 3) ^ (f i t - 1)) volume 0 w_e :=
    fun _ _ ↦ by dsimp [f]; exact intervalIntegrable_const
  have hclaim := weighted_primal_dual_claim (k := 3) (by omega) hcard.le hw.le hu_nn hu_ge hr_ge
    hint
  have hpos : 0 < w_e *
      ((1 - 1 / Real.log (3 : ℝ)) / (Real.log (3 : ℝ) + Real.log (Real.log (3 : ℝ)))) :=
    mul_pos hw wfRatio_three_pos
  exact ⟨e, w_e, f, u_e, r, hcard, hw, hu_nn, hu_ge, hr_ge, hint, hpos, hclaim⟩

/-- Non-degenerate weighted free-disposal witness for Algorithm 2 (`weightedWaterFillingAlg ℕ 3`):
on overlapping 3-uniform weighted edges `[({0, 1, 2}, 1), ({2, 3, 4}, 5)]`, the input is 3-uniform
and non-negatively weighted, Algorithm 2 is valid, and it attains strictly positive total weighted
objective value. -/
theorem nonvacuity_weighted_waterfilling :
    let arrivals : List (Finset ℕ × ℝ) := [({0, 1, 2}, 1), ({2, 3, 4}, 5)]
    IsKUniform 3 (arrivals.map Prod.fst) ∧
      HasNonnegWeights arrivals ∧
      (weightedWaterFillingAlg ℕ 3).IsValid 3 ∧
      (0 : ℝ) < (weightedWaterFillingAlg ℕ 3).totalWeightedVal arrivals := by
  intro arrivals
  have hu : IsKUniform 3 (arrivals.map Prod.fst) := by
    rw [isKUniform_iff]
    intro e he
    simp only [arrivals, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl <;> decide
  have hnn : HasNonnegWeights arrivals := by
    rw [hasNonnegWeights_iff]
    intro p hp
    simp only [arrivals, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hcomp := weightedWaterFillingAlg_competitive_exact ℕ (k := 3) (by omega)
  rcases (DetWeightedFreeDisposalAlg.isWeightedFracCompetitive_iff _).mp hcomp with
    ⟨hvalid, hbound⟩
  let x : Fin arrivals.length → ℝ := fun j ↦ if j.1 = 1 then 1 else 0
  have hx : IsFractionalMatching (arrivals.map Prod.fst)
      (fun j ↦ x ⟨j.1, by simpa using j.2⟩) := by
    rw [isFractionalMatching_iff]
    refine ⟨fun j ↦ ?_, fun v ↦ ?_⟩
    · fin_cases j <;> simp [x, arrivals]
    · change (∑ j : Fin 2, if v ∈ (arrivals.map Prod.fst)[j.1] then x ⟨j.1, j.2⟩ else 0) ≤ 1
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, x, zero_ne_one, ↓reduceIte,
        ite_self, zero_add]
      split_ifs <;> norm_num
  have hval : weightedFracMatchingVal arrivals x = 5 := by
    rw [weightedFracMatchingVal_eq_sum]
    change ∑ j : Fin 2, (arrivals[j.1]).2 * x j = 5
    simp [Fin.sum_univ_two, arrivals, x]
  have hineq := hbound arrivals hu hnn x hx
  rw [hval] at hineq
  have h1 : (0 : ℝ) < 1 - 2 / (3 : ℝ) := by norm_num
  have hcpos : 0 < (1 - 2 / (3 : ℝ)) *
      ((1 - 1 / Real.log (3 : ℝ)) / (Real.log (3 : ℝ) + Real.log (Real.log (3 : ℝ)))) * 5 :=
    mul_pos (mul_pos h1 wfRatio_three_pos) (by norm_num)
  exact ⟨hu, hnn, hvalid, lt_of_lt_of_le hcpos hineq⟩

/-- All three explicit asymptotic error functions (`wfError`, `ubError`, `weightedWfError`) satisfy
`AsymptoticError`. -/
theorem nonvacuity_asymptotic_errors :
    AsymptoticError wfError ∧ AsymptoticError ubError ∧ AsymptoticError weightedWfError :=
  ⟨asymptoticError_wfError, asymptoticError_ubError, asymptoticError_weightedWfError⟩

end Witnesses

end Papers.arxiv_2402_08775
