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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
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
* `Papers.arxiv_2402_08775.nonvacuity_continuous_randomized`: continuous uniform-`[0, 1]`
  probability-space witnesses for both `RandAlg ℕ` and `RandFracAlg ℕ` with non-constant
  sample paths and exact expected value `1 / 2`.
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
`greedyAlg` matches at least 1 edge. -/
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
6 hyperedges and exact offline optimum `3`. -/
theorem nonvacuity_phase_family :
    let F : PhaseFamily 3 3 ℕ := gadgetH 3 (by omega)
    ∀ c : Fin 3 → Bool,
      IsKUniform 3 (F.arrivals c) ∧
      (F.arrivals c).length = 6 ∧
      optMatchingSize (F.arrivals c) = 3 := by
  intro F c
  exact ⟨F.isKUniform_arrivals c, by rw [F.length_arrivals], F.optMatchingSize_arrivals c⟩

/-- Non-degenerate fractional matching witness for Algorithm 1 (`waterFillingAlg ℕ 3`): on the
3-uniform overlapping arrival sequence `[{0, 1, 2}, {2, 3, 4}]`, the instance is 3-uniform and
`waterFillingAlg ℕ 3` achieves a strictly positive fractional matching value. -/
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

private def greedyDetWitness : DetAlg ℕ := ⟨fun _ matched e ↦ decide (Disjoint matched e)⟩
private def emptyDetWitness : DetAlg ℕ := ⟨fun _ _ _ ↦ false⟩

private noncomputable def continuousRandAlgWitness : RandAlg ℕ where
  Ω := ℝ
  instMeas := inferInstance
  prob := volume.restrict (Set.Ioc (0 : ℝ) 1)
  isProb := ⟨by simp⟩
  alg ω := if ω ≤ (1 / 2 : ℝ) then greedyDetWitness else emptyDetWitness
  measurable_card arrivals := by
    have hfun : (fun ω : ℝ ↦
        ((if ω ≤ (1 / 2 : ℝ) then greedyDetWitness else emptyDetWitness).runMatching
          arrivals).card) =
        fun ω ↦ if ω ≤ (1 / 2 : ℝ) then (greedyDetWitness.runMatching arrivals).card else
          (emptyDetWitness.runMatching arrivals).card := by
      ext ω; split_ifs <;> rfl
    rw [hfun]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const measurable_const

private noncomputable def constFracAlgWitness (c : ℝ) : DetFracAlg ℕ where
  choose _ _ _ := c

private lemma measurable_inf' {α : Type*} [MeasurableSpace α]
    (e : Finset ℕ) (he : e.Nonempty) (f : ℕ → α → ℝ)
    (hf : ∀ i ∈ e, Measurable (f i)) :
    Measurable fun ω ↦ e.inf' he fun i ↦ f i ω := by
  induction he using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : ∀ ω, (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) (fun i ↦ f i ω) =
        min (f a ω) (s.inf' hs fun i ↦ f i ω) := fun ω ↦ Finset.inf'_cons hs _
    simp_rw [hcons]
    exact Measurable.min (hf a (Finset.mem_cons_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private noncomputable def continuousRandFracAlgWitness : RandFracAlg ℕ where
  Ω := ℝ
  instMeas := inferInstance
  prob := volume.restrict (Set.Ioc (0 : ℝ) 1)
  isProb := ⟨by simp⟩
  alg ω := constFracAlgWitness (min 1 (max 0 ω))
  measurable_runWeightsVec arrivals := by
    have hω : Measurable fun ω : ℝ ↦ min (1 : ℝ) (max 0 ω) :=
      measurable_const.min (measurable_const.max measurable_id)
    induction arrivals using List.reverseRecOn with
    | nil => intro j; exact j.elim0
    | append_singleton hist e ih =>
      have hprev : ∀ j : Fin hist.length,
          Measurable fun ω : ℝ ↦
            (constFracAlgWitness (min 1 (max 0 ω))).runWeightsVec (hist ++ [e])
              ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩ := by
        intro j
        convert ih j using 1
        ext ω
        rw [DetFracAlg.runWeightsVec_eq_getElem, DetFracAlg.runWeightsVec_eq_getElem]
        simp_rw [DetFracAlg.runWeights_append]
        rw [List.getElem_append_left (by rw [DetFracAlg.length_runWeights]; exact j.2)]
      intro j
      by_cases hj : j.1 < hist.length
      · simpa using hprev ⟨j.1, hj⟩
      · have hlen := j.2
        simp only [List.length_append, List.length_singleton] at hlen
        have hjeq : j.1 = hist.length := by omega
        have hval : (fun ω : ℝ ↦
            (constFracAlgWitness (min 1 (max 0 ω))).runWeightsVec (hist ++ [e]) j) =
            fun ω : ℝ ↦ fracStep ((constFracAlgWitness (min 1 (max 0 ω))).runLoad hist) e
              (min 1 (max 0 ω)) := by
          ext ω
          rw [DetFracAlg.runWeightsVec_eq_getElem]
          simp_rw [DetFracAlg.runWeights_append, DetFracAlg.runWeightsFrom_cons,
            DetFracAlg.runWeightsFrom_nil, hjeq]
          rw [List.getElem_append_right (by rw [DetFracAlg.length_runWeights])]
          simp [DetFracAlg.length_runWeights, constFracAlgWitness]
        rw [hval]
        have hload : ∀ i : ℕ,
            Measurable fun ω : ℝ ↦ (constFracAlgWitness (min 1 (max 0 ω))).runLoad hist i := by
          intro i
          have heq : (fun ω : ℝ ↦ (constFracAlgWitness (min 1 (max 0 ω))).runLoad hist i) =
              fun ω ↦ ∑ k : Fin hist.length,
                if i ∈ hist[k.1] then
                  (constFracAlgWitness (min 1 (max 0 ω))).runWeightsVec hist k
                else 0 := by
            ext ω; exact (constFracAlgWitness _).runLoad_eq_sum hist i
          rw [heq]
          refine Finset.measurable_sum _ fun k _ ↦ ?_
          by_cases hi : i ∈ hist[k.1]
          · simpa [hi] using ih k
          · simp [hi]
        simp_rw [fracStep_eq]
        refine measurable_const.max (hω.min (measurable_const.min ?_))
        by_cases hne : e.Nonempty
        · simp only [hne, ↓reduceDIte]
          exact measurable_inf' e hne
            (fun i ω ↦ 1 - (constFracAlgWitness (min 1 (max 0 ω))).runLoad hist i)
            fun i _ ↦ measurable_const.sub (hload i)
        · simp [hne]

/-- Continuous Lebesgue probability-space (`Unif(0, 1)`) non-vacuity witness showing that
`RandAlg ℕ` and `RandFracAlg ℕ` genuinely support non-constant continuous randomness with exact
expected objective `1 / 2` on the single-edge 3-uniform instance `[{0, 1, 2}]`. -/
theorem nonvacuity_continuous_randomized :
    ∃ (μ : RandAlg ℕ) (ν : RandFracAlg ℕ),
      let arr : List (Finset ℕ) := [{0, 1, 2}]
      IsKUniform 3 arr ∧
      μ.expectedMatchingSize arr = 1 / 2 ∧
      ν.expectedFracVal arr = 1 / 2 := by
  refine ⟨continuousRandAlgWitness, continuousRandFracAlgWitness, ?_, ?_, ?_⟩
  · rw [isKUniform_iff]
    intro e he
    simp only [List.mem_singleton] at he
    subst he; decide
  · have hcard1 : (greedyDetWitness.runMatching [{0, 1, 2}]).card = 1 := by
      have hsub : greedyDetWitness.runMatching [{0, 1, 2}] = {⟨0, by decide⟩} := by
        ext j
        fin_cases j
        simp only [Fin.zero_eta, Finset.mem_singleton, iff_true]
        rw [DetAlg.mem_runMatching_iff, DetAlg.runChoices_getElem _ _ (by simp),
          onlineStep_eq_true_iff]
        simp only [Fin.val_zero, List.take_zero, DetAlg.matchedVerts_nil, List.getElem_cons_zero]
        exact ⟨by simp [greedyDetWitness], Finset.disjoint_empty_left _⟩
      rw [hsub, Finset.card_singleton]
    have hcard0 : (emptyDetWitness.runMatching [{0, 1, 2}]).card = 0 := by
      have hsub : emptyDetWitness.runMatching [{0, 1, 2}] = ∅ := by
        ext j
        fin_cases j
        simp only [Fin.zero_eta, Finset.notMem_empty, iff_false]
        rw [DetAlg.mem_runMatching_iff, DetAlg.runChoices_getElem _ _ (by simp),
          onlineStep_eq_true_iff]
        simp [emptyDetWitness]
      rw [hsub, Finset.card_empty]
    rw [RandAlg.expectedMatchingSize_eq_integral]
    change (∫ ω : ℝ,
      (((if ω ≤ (1 / 2 : ℝ) then greedyDetWitness else emptyDetWitness).runMatching
        [{0, 1, 2}]).card : ℝ) ∂volume.restrict (Set.Ioc (0 : ℝ) 1)) = 1 / 2
    have hfun : (fun ω : ℝ ↦
        (((if ω ≤ (1 / 2 : ℝ) then greedyDetWitness else emptyDetWitness).runMatching
          [{0, 1, 2}]).card : ℝ)) =
        (Set.Iic (1 / 2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      split_ifs with h
      · rw [hcard1, Nat.cast_one, Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      · rw [hcard0, Nat.cast_zero, Set.indicator_of_notMem fun hm ↦ h (Set.mem_Iic.mp hm)]
    rw [hfun, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      integral_const, smul_eq_mul, mul_one]
    have hinter : Set.Iic (1 / 2 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (1 / 2) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun ⟨hx, h0, _⟩ ↦ ⟨h0, hx⟩, fun ⟨h0, hx⟩ ↦ ⟨hx, h0, by linarith⟩⟩
    rw [hinter, Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc]
    norm_num
  · rw [RandFracAlg.expectedFracVal_eq_integral]
    change (∫ ω : ℝ, (constFracAlgWitness (min 1 (max 0 ω))).totalWeight [{0, 1, 2}]
      ∂volume.restrict (Set.Ioc (0 : ℝ) 1)) = 1 / 2
    have heq : Set.EqOn
        (fun ω : ℝ ↦ (constFracAlgWitness (min 1 (max 0 ω))).totalWeight [{0, 1, 2}])
        (fun ω : ℝ ↦ ω) (Set.Ioc (0 : ℝ) 1) := by
      intro ω hω
      dsimp only
      have hmin : min 1 (max 0 ω) = ω := by
        rw [max_eq_right hω.1.le, min_eq_right hω.2]
      rw [hmin, DetFracAlg.totalWeight_eq_list_sum, DetFracAlg.runWeights_eq,
        DetFracAlg.runWeightsFrom_cons]
      dsimp only
      rw [DetFracAlg.runWeightsFrom_nil, List.sum_cons, List.sum_nil, add_zero, constFracAlgWitness,
        fracStep_eq_self hω.1.le hω.2 fun _ _ ↦ by simpa using hω.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hint_x : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hsum : (∫ x in (0 : ℝ)..1, x) + ∫ x in (0 : ℝ)..1, (1 - x) = 1 := by
      rw [← intervalIntegral.integral_add hint_x (intervalIntegrable_const.sub hint_x)]
      simp
    have hflip : (∫ x in (0 : ℝ)..1, (1 - x)) = ∫ x in (0 : ℝ)..1, x := by
      simpa using intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) (1 : ℝ) (a := (0 : ℝ))
        (b := (1 : ℝ))
    linarith

end Witnesses

end Papers.arxiv_2402_08775
