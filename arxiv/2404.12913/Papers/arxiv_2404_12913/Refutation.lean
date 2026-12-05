module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12913.BoundEstimation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 2 Refutation, Illustrative Example (Table 1), and Non-Vacuity Witnesses

Formalizes the remaining claims of Section 3 (`main.tex:225-366`) of Dildar Ali, Suman Banerjee,
and Yamuna Prasad, *Influential Billboard Slot Selection under Zonal Influence Constraint*
(`arXiv:2404.12913`):

* **Illustrative Example (Table 1, `main.tex:344-365`)**: `table1Problem`
  models the four-slot, three-zone example (`bs₁..bs₄`, costs `100, 200, 400, 300`, influences
  `2, 3, 7, 5`, demands `(5, 7, 0)`, budget `1000`), verifying zone-disjointness,
  `optInfluence = 17`, infeasibility of `{bs₄}`, and exact recovery by sound B&B at `θ = 1`.
* **Standing-Hypotheses Non-Vacuity (`standing_hypotheses_nonvacuous`)**: concrete non-degenerate
  witness satisfying all standing and local hypotheses of Theorem 2.
* **Algorithm 3 (`Algo:FastBoundEstimation`) upper-bound refutation**:
  `fastBoundEstimation_upperBound_not_valid`.
* **Refutation of Theorem 2 (`\label{Th: Analysis}`, `main.tex:337-342`)**:
  - `theorem2_literal_infeasible`: on a feasible, zone-disjoint, `{0, 1}`-valued 2-slot, 2-zone
    instance, literal Algorithm 2 invoking literal Algorithm 4 returns an **infeasible** set
    violating Definition 3 for every `θ ∈ (0, 1]`, `ε ∈ (0, 1 - e⁻¹)`, and every permutation of
    the slot list.
  - `boundEstimationCleaned_upperBound_not_valid`, `theorem2_refuted_for_cleaned_boundEstimation`:
    even after repairing every pseudocode typo in Algorithms 2 and 4 (zone-restricted Phase 1,
    correct marginal gains, no premature `break`, no double budget subtraction, and
    feasibility-gated incumbent updates), the paper's defining upper-bound formula
    `U^a = I(P^c) + (B - C(P^c)) · (I(P^c ∪ {b^extra}) - I(P^c)) / C(b^extra)` (`main.tex:324`)
    is not a valid subtree upper bound, and for every `θ ∈ (0, 1]` and `ε ∈ (0, 1 - e⁻¹)` there
    exists a feasible, zone-disjoint, `{0, 1}`-valued instance where the algorithm returns a
    feasible set `S` with `I(S) < (θ / 2) * (1 - e⁻¹ - ε) * I(OPT)`.
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators Cslib.Algorithms.Lean.Submodular

private lemma card_filter_eq_of_iff {α : Type*} [Fintype α]
    {p q : α → Prop} {dp : DecidablePred p} [DecidablePred q]
    (h : ∀ a, p a ↔ q a) :
    (@Finset.filter α p dp Finset.univ).card = (Finset.univ.filter q).card := by
  congr 1; ext a; simp [h]

private lemma card_filter_eq_card_univ {α : Type*} [Fintype α]
    {p : α → Prop} {dp : DecidablePred p} (h : ∀ a, p a) :
    (@Finset.filter α p dp Finset.univ).card = Fintype.card α := by
  rw [show @Finset.filter α p dp Finset.univ = Finset.univ by ext a; simp [h], Finset.card_univ]

private lemma card_filter_le_of_imp {α : Type*} [Fintype α]
    {p q : α → Prop} {dp : DecidablePred p} [DecidablePred q]
    (h : ∀ a, p a → q a) :
    (@Finset.filter α p dp Finset.univ).card ≤ (Finset.univ.filter q).card := by
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
  exact h a ha

/-! ### Illustrative Example (Table 1, `main.tex:344-365`) -/

/-- **Illustrative Example (Table 1, `main.tex:344-365`)**: four billboard slots `bs₁..bs₄` with
influences `(2, 3, 7, 5)`, costs `(100, 200, 400, 300)`, zones `(z₁, z₁, z₂, z₃)`, budget
`B = 1000`, and zonal influence demands `(5, 7, 0)`. -/
def table1Problem : ZonalBillboardProblem (Fin 4) (Fin 17) (Fin 3) where
  prob s u :=
    match s.1 with
    | 0 => if u.1 < 2 then 1 else 0
    | 1 => if 2 ≤ u.1 ∧ u.1 < 5 then 1 else 0
    | 2 => if 5 ≤ u.1 ∧ u.1 < 12 then 1 else 0
    | _ => if 12 ≤ u.1 then 1 else 0
  prob_nonneg s u := by
    fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  prob_le_one s u := by
    fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  cost s :=
    match s.1 with
    | 0 => 100
    | 1 => 200
    | 2 => 400
    | _ => 300
  cost_pos s := by fin_cases s <;> decide
  zone s :=
    match s.1 with
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | 2 => ⟨1, by decide⟩
    | _ => ⟨2, by decide⟩
  budget := 1000
  demand z :=
    match z.1 with
    | 0 => 5
    | 1 => 7
    | _ => 0
  demand_nonneg z := by fin_cases z <;> norm_num

private theorem table1_prob_zero_one (s : Fin 4) (u : Fin 17) :
    table1Problem.prob s u = 0 ∨ table1Problem.prob s u = 1 := by
  fin_cases s <;> dsimp only [table1Problem] <;> split_ifs <;> simp

theorem table1Problem_isZoneDisjoint : table1Problem.IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h1 h2
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [table1Problem, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h1 h2 ⊢ <;>
    omega

theorem table1Problem_univ_feasible : table1Problem.IsFeasible Finset.univ := by
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨?_, ?_⟩
  · rw [table1Problem.totalCost_eq_sum]
    decide
  · intro z
    rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
      ZonalBillboardProblem.zonalInfluence_eq,
      table1Problem.influence_eq_card_covered_of_zero_one table1_prob_zero_one]
    fin_cases z
    · dsimp only
      rw [card_filter_eq_of_iff (q := fun u : Fin 17 ↦ u.1 < 5) (fun u ↦ by
        simp only [ZonalBillboardProblem.mem_zoneSlots]
        constructor
        · rintro ⟨s, ⟨_, hzs⟩, hp⟩
          fin_cases s <;> simp [table1Problem] at hzs hp <;> omega
        · intro hu
          by_cases h2 : u.1 < 2
          · exact ⟨⟨0, by decide⟩, ⟨Finset.mem_univ _, rfl⟩, by simp [table1Problem]; omega⟩
          · exact ⟨⟨1, by decide⟩, ⟨Finset.mem_univ _, rfl⟩, by simp [table1Problem]; omega⟩)]
      have hcard : (Finset.univ.filter fun u : Fin 17 ↦ u.1 < 5).card = 5 := by decide
      rw [hcard]; norm_num [table1Problem]
    · dsimp only
      rw [card_filter_eq_of_iff (q := fun u : Fin 17 ↦ 5 ≤ u.1 ∧ u.1 < 12) (fun u ↦ by
        simp only [ZonalBillboardProblem.mem_zoneSlots]
        constructor
        · rintro ⟨s, ⟨_, hzs⟩, hp⟩
          fin_cases s <;> simp [table1Problem] at hzs hp
          omega
        · intro hu
          exact ⟨⟨2, by decide⟩, ⟨Finset.mem_univ _, rfl⟩, by simp [table1Problem]; omega⟩)]
      have hcard : (Finset.univ.filter fun u : Fin 17 ↦ 5 ≤ u.1 ∧ u.1 < 12).card = 7 := by decide
      rw [hcard]; norm_num [table1Problem]
    · dsimp only
      simp only [table1Problem]
      positivity

theorem table1Problem_hasFeasible : table1Problem.HasFeasible :=
  (ZonalBillboardProblem.hasFeasible_iff _).2 ⟨Finset.univ, table1Problem_univ_feasible⟩

theorem table1Problem_optInfluence : table1Problem.optInfluence = 17 := by
  have hle : table1Problem.optInfluence ≤ 17 := by
    rw [table1Problem.optInfluence_le_iff table1Problem_hasFeasible]
    intro S _
    simpa [Fintype.card_fin] using table1Problem.influence_le_card S
  have huniv : table1Problem.influence Finset.univ = 17 := by
    rw [table1Problem.influence_eq_card_covered_of_zero_one table1_prob_zero_one]
    rw [card_filter_eq_card_univ (fun u ↦ by
      by_cases h1 : u.1 < 2
      · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, by simp [table1Problem]; omega⟩
      · by_cases h2 : u.1 < 5
        · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, by simp [table1Problem]; omega⟩
        · by_cases h3 : u.1 < 12
          · exact ⟨⟨2, by decide⟩, Finset.mem_univ _, by simp [table1Problem]; omega⟩
          · exact ⟨⟨3, by decide⟩, Finset.mem_univ _, by simp [table1Problem]; omega⟩),
      Fintype.card_fin]
    norm_num
  have hge := table1Problem.influence_le_optInfluence table1Problem_univ_feasible
  linarith

/-- Verifying `main.tex:345`: selecting only `bs₄` (`zone = z₃`) violates the zone-`z₁` demand
even though `C(bs₄) = 300 ≤ 1000`. -/
theorem table1Problem_infeasible_bs4 :
    ¬ table1Problem.IsFeasible {⟨3, by decide⟩} := by
  intro hfeas
  have hz0 := (ZonalBillboardProblem.isFeasible_iff _ _).1 hfeas |>.2 ⟨0, by decide⟩
  rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
    ZonalBillboardProblem.zonalInfluence_eq] at hz0
  have hemp : table1Problem.zoneSlots ⟨0, by decide⟩ {⟨3, by decide⟩} = ∅ := by
    ext s
    simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl
    decide
  rw [hemp, table1Problem.influence_empty] at hz0
  norm_num [table1Problem] at hz0

/-- At `θ = 1`, sound Branch-and-Bound recovers the exact optimal influence `17` on Table 1. -/
theorem table1Problem_soundBB_exact :
    let slots : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
    let S := branchAndBound table1Problem true 1 (submodularUpperBound table1Problem) slots
    table1Problem.IsFeasible S ∧ table1Problem.influence S = 17 := by
  let slots : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
  have hall : ∀ s : Fin 4, s ∈ slots := by intro s; fin_cases s <;> simp [slots]
  have hbb := branchAndBound_submodular_approx table1Problem zero_lt_one le_rfl hall
    table1Problem_hasFeasible
  dsimp only at hbb ⊢
  refine ⟨hbb.1, ?_⟩
  have hle := table1Problem.influence_le_optInfluence hbb.1
  rw [table1Problem_optInfluence] at hbb hle
  linarith

/-- **Public non-vacuity witness for the standing hypotheses of Theorem 2 (`Th: Analysis`)**:
there exists a non-degenerate, zone-disjoint, feasible IBSSP instance with non-trivial demands,
full-coverage `Nodup` slot and zone lists, `θ ∈ (0, 1]`, and `ε ∈ (0, 1 - e⁻¹)`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (P : ZonalBillboardProblem (Fin 4) (Fin 17) (Fin 3))
      (slots : List (Fin 4)) (zones : List (Fin 3)) (θ ε : ℝ),
      P.IsZoneDisjoint ∧ P.HasFeasible ∧ 0 < P.optInfluence ∧
      slots.Nodup ∧ (∀ s : Fin 4, s ∈ slots) ∧
      zones.Nodup ∧ (∀ z : Fin 3, z ∈ zones) ∧
      0 < θ ∧ θ ≤ 1 ∧ 0 < ε ∧ ε < 1 - Real.exp (-1) := by
  refine ⟨table1Problem,
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩],
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
    1 / 2, 1 / 10,
    table1Problem_isZoneDisjoint, table1Problem_hasFeasible,
    by rw [table1Problem_optInfluence]; norm_num,
    by decide, by intro s; fin_cases s <;> decide,
    by decide, by intro z; fin_cases z <;> decide,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hneg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hinv : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) (by linarith)
  linarith

/-! ### Algorithm 3 (`Algo:FastBoundEstimation`) Upper-Bound Refutation -/

/-- Minimal 3-slot, 1-zone counterexample showing that Algorithm 3's upper bound (`main.tex:263`)
is not a valid subtree upper bound (`U = 10 < 18 = I({s1, s2})`). -/
def fastTrapProblem : ZonalBillboardProblem (Fin 3) (Fin 28) (Fin 1) where
  prob s u :=
    match s.1 with
    | 0 => if u.1 < 10 then 1 else 0
    | 1 => if 10 ≤ u.1 ∧ u.1 < 19 then 1 else 0
    | _ => if 19 ≤ u.1 then 1 else 0
  prob_nonneg s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  prob_le_one s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  cost s := if s.1 = 0 then 2 else 1
  cost_pos s := by fin_cases s <;> decide
  zone _ := ⟨0, by decide⟩
  budget := 2
  demand _ := 0
  demand_nonneg _ := le_rfl

private theorem fastTrap_prob_zero_one (s : Fin 3) (u : Fin 28) :
    fastTrapProblem.prob s u = 0 ∨ fastTrapProblem.prob s u = 1 := by
  fin_cases s <;> dsimp only [fastTrapProblem] <;> split_ifs <;> simp

private theorem fastTrap_influence_s0 : fastTrapProblem.influence {⟨0, by decide⟩} = 10 := by
  rw [fastTrapProblem.influence_singleton]
  have h : (∑ u : Fin 28, fastTrapProblem.prob ⟨0, by decide⟩ u) =
      ∑ u : Fin 28, if u.1 < 10 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole]
  have hc : (Finset.univ.filter fun u : Fin 28 ↦ u.1 < 10).card = 10 := by decide
  rw [hc]; norm_num

private theorem fastTrap_influence_s1 : fastTrapProblem.influence {⟨1, by decide⟩} = 9 := by
  rw [fastTrapProblem.influence_singleton]
  have h : (∑ u : Fin 28, fastTrapProblem.prob ⟨1, by decide⟩ u) =
      ∑ u : Fin 28, if 10 ≤ u.1 ∧ u.1 < 19 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole]
  have hc : (Finset.univ.filter fun u : Fin 28 ↦ 10 ≤ u.1 ∧ u.1 < 19).card = 9 := by decide
  rw [hc]; norm_num

private theorem fastTrap_influence_s2 : fastTrapProblem.influence {⟨2, by decide⟩} = 9 := by
  rw [fastTrapProblem.influence_singleton]
  have h : (∑ u : Fin 28, fastTrapProblem.prob ⟨2, by decide⟩ u) =
      ∑ u : Fin 28, if 19 ≤ u.1 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole]
  have hc : (Finset.univ.filter fun u : Fin 28 ↦ 19 ≤ u.1).card = 9 := by decide
  rw [hc]; norm_num

private theorem fastTrap_influence_s1s2 :
    fastTrapProblem.influence {⟨1, by decide⟩, ⟨2, by decide⟩} = 18 := by
  classical
  rw [fastTrapProblem.influence_eq_card_covered_of_zero_one fastTrap_prob_zero_one]
  rw [card_filter_eq_of_iff (q := fun u : Fin 28 ↦ 10 ≤ u.1) (fun u ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl | rfl, hp⟩ <;> simp [fastTrapProblem] at hp <;> omega
    · intro hu
      by_cases h19 : u.1 < 19
      · exact ⟨⟨1, by decide⟩, Or.inl rfl, by simp [fastTrapProblem, hu, h19]⟩
      · exact ⟨⟨2, by decide⟩, Or.inr rfl, by simp [fastTrapProblem]; omega⟩)]
  have hc : (Finset.univ.filter fun u : Fin 28 ↦ 10 ≤ u.1).card = 18 := by decide
  rw [hc]; norm_num

/-- **Algorithm 3 (`Algo:FastBoundEstimation`, `main.tex:229-268`) upper-bound refutation**:
the upper bound `U^a` produced by `fastBoundEstimation` fails to be a valid subtree upper bound
on `fastTrapProblem` (`U = 10 < 18 = I({s1, s2})`). -/
theorem fastBoundEstimation_upperBound_not_valid :
    fastTrapProblem.IsZoneDisjoint ∧ fastTrapProblem.HasFeasible ∧
    ¬ IsSoundSubtreeUpperBound fastTrapProblem
      (fastBoundEstimation fastTrapProblem [⟨0, by decide⟩]) := by
  let s0 : Fin 3 := ⟨0, by decide⟩
  let s1 : Fin 3 := ⟨1, by decide⟩
  let s2 : Fin 3 := ⟨2, by decide⟩
  let z0 : Fin 1 := ⟨0, by decide⟩
  have hzd : fastTrapProblem.IsZoneDisjoint := by
    rw [ZonalBillboardProblem.isZoneDisjoint_iff]
    intro _ _ _ _ _
    exact Subsingleton.elim _ _
  have hfeas12 : fastTrapProblem.IsFeasible {s1, s2} := by
    rw [ZonalBillboardProblem.isFeasible_iff]
    refine ⟨?_, fun z ↦ ?_⟩
    · rw [fastTrapProblem.totalCost_insert (by decide : s1 ∉ ({s2} : Finset (Fin 3))),
        fastTrapProblem.totalCost_singleton]
      decide
    · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff]
      exact fastTrapProblem.zonalInfluence_nonneg z {s1, s2}
  refine ⟨hzd, (ZonalBillboardProblem.hasFeasible_iff _).2 ⟨{s1, s2}, hfeas12⟩, ?_⟩
  intro hsound
  rw [isSoundSubtreeUpperBound_iff] at hsound
  have hle := hsound ∅ [s0, s1, s2] {s1, s2} hfeas12 (Finset.empty_subset _) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [s0, s1, s2])
  have harg : argmaxBy (fun s ↦ fastTrapProblem.influence (insert s (∅ ∪ ∅))) s0 [s1, s2] = s0 := by
    apply argmaxBy_eq_of_strict_max _ s0 [s1, s2] (by simp)
    intro y hy hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [Finset.empty_union,
        show insert s1 (∅ : Finset (Fin 3)) = {⟨1, by decide⟩} from rfl,
        show insert s0 (∅ : Finset (Fin 3)) = {⟨0, by decide⟩} from rfl,
        fastTrap_influence_s1, fastTrap_influence_s0]
      norm_num
    · rw [Finset.empty_union,
        show insert s2 (∅ : Finset (Fin 3)) = {⟨2, by decide⟩} from rfl,
        show insert s0 (∅ : Finset (Fin 3)) = {⟨0, by decide⟩} from rfl,
        fastTrap_influence_s2, fastTrap_influence_s0]
      norm_num
  have hest := fastBoundEstimation_singleZone_zeroDemand_full fastTrapProblem z0 s0 [s1, s2] s0
    rfl harg rfl (by rw [fastTrap_influence_s0]; norm_num)
  rw [hest, fastTrap_influence_s0, fastTrap_influence_s1s2] at hle
  linarith

/-! ### Theorem 2 Disproof 1: Literal Algorithm 2 + Algorithm 4 Returns an Infeasible Set -/

/-- Minimal 2-slot, 2-zone, zone-disjoint, `{0, 1}`-valued, feasible instance on which literal
Algorithm 2 (`Algo:BB`) invoking literal Algorithm 4 (`Algo:BoundEstimation`) outputs an
**infeasible** set `{s1}` violating Definition 3 for every slot ordering, every `θ ∈ (0, 1]`,
and every `ε ∈ (0, 1 - e⁻¹)`. -/
def literalInfeasProblem : ZonalBillboardProblem (Fin 2) (Fin 110) (Fin 2) where
  prob s u :=
    if s.1 = 0 then (if u.1 < 10 then 1 else 0)
    else (if 10 ≤ u.1 then 1 else 0)
  prob_nonneg s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  prob_le_one s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  cost s := if s.1 = 0 then 10 else 1
  cost_pos s := by fin_cases s <;> decide
  zone s := s
  budget := 10
  demand z := if z.1 = 0 then 10 else 0
  demand_nonneg z := by fin_cases z <;> norm_num

theorem literalInfeasProblem_isZoneDisjoint : literalInfeasProblem.IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h1 h2
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [literalInfeasProblem, ne_eq, ↓reduceIte,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2 ⊢ <;>
    omega

private theorem literalInfeas_influence_s0 :
    literalInfeasProblem.influence {⟨0, by decide⟩} = 10 := by
  rw [literalInfeasProblem.influence_singleton]
  have h : (∑ u : Fin 110, literalInfeasProblem.prob ⟨0, by decide⟩ u) =
      ∑ u : Fin 110, if u.1 < 10 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole]
  have hc : (Finset.univ.filter fun u : Fin 110 ↦ u.1 < 10).card = 10 := by decide
  rw [hc]; norm_num

private theorem literalInfeas_influence_s1 :
    literalInfeasProblem.influence {⟨1, by decide⟩} = 100 := by
  rw [literalInfeasProblem.influence_singleton]
  have h : (∑ u : Fin 110, literalInfeasProblem.prob ⟨1, by decide⟩ u) =
      ∑ u : Fin 110, if 10 ≤ u.1 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole]
  have hc : (Finset.univ.filter fun u : Fin 110 ↦ 10 ≤ u.1).card = 100 := by decide
  rw [hc]; norm_num

theorem literalInfeasProblem_hasFeasible : literalInfeasProblem.HasFeasible := by
  rw [ZonalBillboardProblem.hasFeasible_iff]
  refine ⟨{⟨0, by decide⟩}, ?_⟩
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨by rw [literalInfeasProblem.totalCost_singleton]; decide, fun z ↦ ?_⟩
  rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff, ZonalBillboardProblem.zonalInfluence_eq]
  fin_cases z
  · have hzs : literalInfeasProblem.zoneSlots ⟨0, by decide⟩ {⟨0, by decide⟩} =
        {⟨0, by decide⟩} := by
      ext s; simp [ZonalBillboardProblem.mem_zoneSlots, literalInfeasProblem]
    rw [hzs, literalInfeas_influence_s0]; norm_num [literalInfeasProblem]
  · simp only [literalInfeasProblem]; exact literalInfeasProblem.influence_nonneg _

theorem literalInfeasProblem_infeasible_s1 :
    ¬ literalInfeasProblem.IsFeasible {⟨1, by decide⟩} := by
  intro hfeas
  have hz0 := (ZonalBillboardProblem.isFeasible_iff _ _).1 hfeas |>.2 ⟨0, by decide⟩
  rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
    ZonalBillboardProblem.zonalInfluence_eq] at hz0
  have hemp : literalInfeasProblem.zoneSlots ⟨0, by decide⟩ {⟨1, by decide⟩} = ∅ := by
    ext s
    simp only [ZonalBillboardProblem.mem_zoneSlots, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro rfl
    decide
  rw [hemp, literalInfeasProblem.influence_empty] at hz0
  norm_num [literalInfeasProblem] at hz0

/-- **Refutation of Theorem 2 (`\label{Th: Analysis}`, `main.tex:337-342`) for Literal Algorithm 2 +
Algorithm 4**: on the feasible, zone-disjoint, `{0, 1}`-valued instance `literalInfeasProblem`,
for every `θ ∈ (0, 1]`, every `ε ∈ (0, 1 - e⁻¹)`, and every permutation of the slot list, literal
Algorithm 2 invoking literal Algorithm 4 terminates with the **infeasible** set `{s1}` violating
Definition 3. -/
theorem theorem2_literal_infeasible
    {θ ε : ℝ} (_hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    (hε0 : 0 < ε) (_hε1 : ε < 1 - Real.exp (-1))
    (slots : List (Fin 2)) (hnodup : slots.Nodup) (hall : ∀ s : Fin 2, s ∈ slots) :
    let zones : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    let S := branchAndBound literalInfeasProblem false θ
      (boundEstimationLiteral literalInfeasProblem ε hε0 zones) slots
    ¬ literalInfeasProblem.IsFeasible S := by
  let s0 : Fin 2 := ⟨0, by decide⟩
  let s1 : Fin 2 := ⟨1, by decide⟩
  let zones : List (Fin 2) := [s0, s1]
  let est := boundEstimationLiteral literalInfeasProblem ε hε0 zones
  have hslots_cases : slots = [s0, s1] ∨ slots = [s1, s0] := by
    have hlen : slots.length = 2 := by
      have h1 : slots.toFinset = Finset.univ := by
        ext x; simp [hall x]
      have h2 := List.toFinset_card_of_nodup hnodup
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2
      exact h2.symm
    match h : slots with
    | [a, b] =>
      have hab : a ≠ b := by
        rw [List.nodup_cons] at hnodup
        exact fun heq ↦ hnodup.1 (by simp [heq])
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hab
    | [] => simp at hlen
    | [_] => simp at hlen
    | _ :: _ :: _ :: _ => simp at hlen
  have hhz : zones ≠ [] := by simp [zones]
  have hest_s0_s1 : est {s0} [s1] = ⟨{s0}, 10, 10⟩ := by
    have hnofit : ∀ b ∈ ([s1] : List (Fin 2)),
        ¬ literalInfeasProblem.totalCost {s0} + literalInfeasProblem.cost b ≤
          literalInfeasProblem.budget := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [literalInfeasProblem.totalCost_singleton]
      decide
    have h := boundEstimationLiteral_of_no_fit literalInfeasProblem ε hε0 zones hhz {s0} [s1] hnofit
    have hU : (est {s0} [s1]).upperBound = 10 := by
      have hfull : literalInfeasProblem.budget ≤
          literalInfeasProblem.totalCost (est {s0} [s1]).lowerSet := by
        rw [h.1, literalInfeasProblem.totalCost_singleton]; decide
      have hEq : (est {s0} [s1]).upperBound =
          literalInfeasProblem.influence (est {s0} [s1]).lowerSet :=
        boundEstimationLiteral_upperBound_of_budget_full literalInfeasProblem ε hε0 zones
          {s0} [s1] hfull
      rw [hEq, h.1, literalInfeas_influence_s0]
    exact BoundEstimate.ext h.1 (by rw [h.2, literalInfeas_influence_s0]) hU
  have hd0 : (0 : ℝ) ≤ literalInfeasProblem.demand s0 := by
    simp [literalInfeasProblem, s0]
  have hest_emp_s1 : est ∅ [s1] = ⟨{s1}, 100, 100⟩ := by
    have h := boundEstimationLiteral_empty_singleton literalInfeasProblem ε hε0 s0 s1 s1
      (by decide) hd0 (by rw [literalInfeas_influence_s1]; norm_num)
    rw [literalInfeas_influence_s1] at h
    exact h
  have hest_emp_s0 : est ∅ [s0] = ⟨{s0}, 10, 10⟩ := by
    have h := boundEstimationLiteral_empty_singleton literalInfeasProblem ε hε0 s0 s1 s0
      (by decide) hd0 (by rw [literalInfeas_influence_s0]; norm_num)
    rw [literalInfeas_influence_s0] at h
    exact h
  have hest_s1_s0 : (est {s1} [s0]).lowerSet = {s1} ∧ (est {s1} [s0]).lowerBound = 100 := by
    have hnofit : ∀ b ∈ ([s0] : List (Fin 2)),
        ¬ literalInfeasProblem.totalCost {s1} + literalInfeasProblem.cost b ≤
          literalInfeasProblem.budget := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      rw [literalInfeasProblem.totalCost_singleton]
      decide
    have h := boundEstimationLiteral_of_no_fit literalInfeasProblem ε hε0 zones hhz {s1} [s0] hnofit
    exact ⟨h.1, by rw [h.2, literalInfeas_influence_s1]⟩
  have hest_s1_nil : est {s1} [] = ⟨{s1}, 100, 100⟩ := by
    have h := boundEstimationLiteral_nil literalInfeasProblem ε hε0 zones hhz {s1}
    rw [literalInfeas_influence_s1] at h
    exact h
  have hest_s0_nil : est {s0} [] = ⟨{s0}, 10, 10⟩ := by
    have h := boundEstimationLiteral_nil literalInfeasProblem ε hε0 zones hhz {s0}
    rw [literalInfeas_influence_s0] at h
    exact h
  have hest_emp_nil : est ∅ [] = ⟨∅, 0, 0⟩ := by
    have h := boundEstimationLiteral_nil literalInfeasProblem ε hε0 zones hhz ∅
    rw [literalInfeasProblem.influence_empty] at h
    exact h
  have hfit_s0 : literalInfeasProblem.totalCost ∅ + literalInfeasProblem.cost s0 ≤
      literalInfeasProblem.budget := by
    rw [literalInfeasProblem.totalCost_empty]; decide
  have hfit_s1 : literalInfeasProblem.totalCost ∅ + literalInfeasProblem.cost s1 ≤
      literalInfeasProblem.budget := by
    rw [literalInfeasProblem.totalCost_empty]; decide
  have hres_eq : branchAndBound literalInfeasProblem false θ est slots = {s1} := by
    rw [branchAndBound_eq]
    let stInit : BBState (Fin 2) :=
      { heap := [⟨∅, slots, (est ∅ slots).upperBound⟩]
        bestSet := ∅, bestLower := 0, globalUpper := none, hasIncumbent := false }
    change (branchAndBoundLoop literalInfeasProblem false θ est stInit).bestSet = {s1}
    rw [branchAndBoundLoop_step literalInfeasProblem false θ est stInit (by simp [stInit])
      (Or.inr (by simp [stInit]))]
    simp only [stInit, popMaxNode_singleton, Bool.false_eq_true, ↓reduceIte]
    rcases hslots_cases with rfl | rfl
    · rw [expandUnexplored_cons, ite_eq_left hfit_s0]
      dsimp only
      rw [show insert s0 (∅ : Finset (Fin 2)) = {s0} from rfl, hest_s0_s1, hest_emp_s1]
      simp only [updateIncumbent_false_eq, pushIfPromising_eq, Bool.false_eq_true, false_and,
        false_or, show (0 : ℝ) < 10 by norm_num, ↓reduceIte,
        show ¬ (10 : ℝ) < 10 by norm_num, show (10 : ℝ) < 100 by norm_num,
        show ¬ (100 : ℝ) < 100 by norm_num]
      rw [expandUnexplored_cons, ite_eq_left hfit_s1]
      dsimp only
      rw [show insert s1 (∅ : Finset (Fin 2)) = {s1} from rfl, hest_s1_nil, hest_emp_nil]
      simp only [updateIncumbent_false_eq, pushIfPromising_eq, Bool.false_eq_true, false_and,
        false_or, show ¬ (100 : ℝ) < 100 by norm_num, show ¬ (100 : ℝ) < 0 by norm_num,
        ↓reduceIte, expandUnexplored_nil]
      rw [branchAndBoundLoop_nil literalInfeasProblem false θ est _ rfl]
    · rw [expandUnexplored_cons, ite_eq_left hfit_s1]
      dsimp only
      rw [show insert s1 (∅ : Finset (Fin 2)) = {s1} from rfl, hest_s1_s0.1, hest_s1_s0.2,
        hest_emp_s0]
      simp only [updateIncumbent_false_eq, pushIfPromising_eq, Bool.false_eq_true, false_and,
        false_or, show (0 : ℝ) < 100 by norm_num, ↓reduceIte]
      by_cases hpush : (100 : ℝ) < (est {s1} [s0]).upperBound
      · rw [ite_eq_left hpush]
        simp only [show ¬ (100 : ℝ) < 10 by norm_num, ↓reduceIte]
        rw [expandUnexplored_cons, ite_eq_left hfit_s0]
        dsimp only
        rw [show insert s0 (∅ : Finset (Fin 2)) = {s0} from rfl, hest_s0_nil, hest_emp_nil]
        simp only [updateIncumbent_false_eq, pushIfPromising_eq, Bool.false_eq_true, false_and,
          false_or, show ¬ (100 : ℝ) < 10 by norm_num, show ¬ (100 : ℝ) < 0 by norm_num,
          ↓reduceIte, expandUnexplored_nil]
        by_cases hcont : (100 : ℝ) < θ * (est ∅ [s1, s0]).upperBound
        · rw [branchAndBoundLoop_step literalInfeasProblem false θ est _ (by simp)
            (Or.inr (by simpa using hcont))]
          simp only [popMaxNode_singleton, Bool.false_eq_true, ↓reduceIte]
          rw [expandUnexplored_cons]
          have hnofit : ¬ literalInfeasProblem.totalCost {s1} + literalInfeasProblem.cost s0 ≤
              literalInfeasProblem.budget := by
            rw [literalInfeasProblem.totalCost_singleton]; decide
          rw [ite_eq_right hnofit, expandUnexplored_nil]
          rw [branchAndBoundLoop_nil literalInfeasProblem false θ est _ rfl]
        · rw [branchAndBoundLoop_stop literalInfeasProblem false θ est _ (by simpa using hcont)]
      · rw [ite_eq_right hpush]
        simp only [show ¬ (100 : ℝ) < 10 by norm_num, ↓reduceIte]
        rw [expandUnexplored_cons, ite_eq_left hfit_s0]
        dsimp only
        rw [show insert s0 (∅ : Finset (Fin 2)) = {s0} from rfl, hest_s0_nil, hest_emp_nil]
        simp only [updateIncumbent_false_eq, pushIfPromising_eq, Bool.false_eq_true, false_and,
          false_or, show ¬ (100 : ℝ) < 10 by norm_num, show ¬ (100 : ℝ) < 0 by norm_num,
          ↓reduceIte, expandUnexplored_nil]
        rw [branchAndBoundLoop_nil literalInfeasProblem false θ est _ rfl]
  dsimp only
  rw [show branchAndBound literalInfeasProblem false θ
      (boundEstimationLiteral literalInfeasProblem ε hε0 zones) slots = {s1} from hres_eq]
  exact literalInfeasProblem_infeasible_s1

/-! ### Theorem 2 Disproof 2: Structural Failure of Charitably Repaired Algorithms 2 & 4 -/

/-- **Structural counterexample family `bbTrapProblem M`**:
4 slots, `20 + M` trajectories, 2 zones, zone-disjoint, `{0, 1}`-valued, budget `B = 21`,
demands `(20, 0)`:
* `s0` (`a₁`, zone 0, cost 10): covers `{0..9}` (10 trajectories, density 1).
* `s1` (`a₂`, zone 0, cost 10): covers `{10..19}` (10 trajectories, density 1).
* `s2` (`d`, zone 0, cost 1): covers `{10, 11, 12}` (3 trajectories, density 3).
* `s3` (`r`, zone 1, cost 1): covers `{20..20+M-1}` (`M` trajectories).

Optimal feasible solution `{s0, s1, s3}` achieves `I(OPT) = 20 + M`, yet even charitably repaired
Algorithm 4 on `Pa = {s0}`, `rem = [s1, s2, s3]` greedily picks decoy `s2` before `s1`, returning
`P^c = {s0, s1, s2}` with `C(P^c) = 21 = B` and invalid upper bound `U^a = 20 < 20 + M`, causing
Algorithm 2 to prune branch `{s0}` and trap the search at influence `20`. -/
def bbTrapProblem (M : ℕ) : ZonalBillboardProblem (Fin 4) (Fin (20 + M)) (Fin 2) where
  prob s u :=
    match s.1 with
    | 0 => if u.1 < 10 then 1 else 0
    | 1 => if 10 ≤ u.1 ∧ u.1 < 20 then 1 else 0
    | 2 => if 10 ≤ u.1 ∧ u.1 < 13 then 1 else 0
    | _ => if 20 ≤ u.1 then 1 else 0
  prob_nonneg s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  prob_le_one s u := by fin_cases s <;> dsimp only <;> split_ifs <;> norm_num
  cost s :=
    match s.1 with
    | 0 => 10
    | 1 => 10
    | 2 => 1
    | _ => 1
  cost_pos s := by fin_cases s <;> decide
  zone s := if s.1 < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩
  budget := 21
  demand z := if z.1 = 0 then 20 else 0
  demand_nonneg z := by fin_cases z <;> norm_num

private theorem bbTrap_prob_zero_one (M : ℕ) (s : Fin 4) (u : Fin (20 + M)) :
    (bbTrapProblem M).prob s u = 0 ∨ (bbTrapProblem M).prob s u = 1 := by
  fin_cases s <;> dsimp only [bbTrapProblem] <;> split_ifs <;> simp

theorem bbTrapProblem_isZoneDisjoint (M : ℕ) : (bbTrapProblem M).IsZoneDisjoint := by
  rw [ZonalBillboardProblem.isZoneDisjoint_iff]
  intro u s₁ s₂ h1 h2
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [bbTrapProblem, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h1 h2 ⊢ <;>
    first | rfl | omega

private theorem bbTrap_card_lt (M k : ℕ) (hk : k ≤ 20) :
    (Finset.univ.filter fun u : Fin (20 + M) ↦ u.1 < k).card = k := by
  let f : Fin k ↪ Fin (20 + M) :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
  have heq : (Finset.univ.filter fun u : Fin (20 + M) ↦ u.1 < k) = Finset.univ.map f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hu; exact ⟨⟨u.1, hu⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.2
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem bbTrap_card_range (M a b : ℕ) (hab : a ≤ b) (hb : b ≤ 20) :
    (Finset.univ.filter fun u : Fin (20 + M) ↦ a ≤ u.1 ∧ u.1 < b).card = b - a := by
  let f : Fin (b - a) ↪ Fin (20 + M) :=
    ⟨fun i ↦ ⟨a + i.1, by omega⟩, fun x y h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have heq : (Finset.univ.filter fun u : Fin (20 + M) ↦ a ≤ u.1 ∧ u.1 < b) =
      Finset.univ.map f := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨u.1 - a, by omega⟩, Fin.ext (by change a + (u.1 - a) = u.1; omega)⟩
    · rintro ⟨i, rfl⟩
      change a ≤ a + i.1 ∧ a + i.1 < b
      have := i.2
      omega
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private theorem bbTrap_influence_s0 (M : ℕ) :
    (bbTrapProblem M).influence {⟨0, by decide⟩} = 10 := by
  rw [(bbTrapProblem M).influence_singleton]
  have h : (∑ u : Fin (20 + M), (bbTrapProblem M).prob ⟨0, by decide⟩ u) =
      ∑ u : Fin (20 + M), if u.1 < 10 then (1 : ℝ) else 0 := rfl
  rw [h, Finset.sum_boole, bbTrap_card_lt M 10 (by omega)]
  norm_num

private theorem bbTrap_influence_s0s2 (M : ℕ) :
    (bbTrapProblem M).influence {⟨0, by decide⟩, ⟨2, by decide⟩} = 13 := by
  rw [(bbTrapProblem M).influence_eq_card_covered_of_zero_one (bbTrap_prob_zero_one M)]
  rw [card_filter_eq_of_iff (q := fun u : Fin (20 + M) ↦ u.1 < 13) (fun u ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl | rfl, hp⟩ <;> simp [bbTrapProblem] at hp <;> omega
    · intro hu
      by_cases h10 : u.1 < 10
      · exact ⟨⟨0, by decide⟩, Or.inl rfl, by simp [bbTrapProblem, h10]⟩
      · exact ⟨⟨2, by decide⟩, Or.inr rfl, by simp [bbTrapProblem]; omega⟩)]
  rw [bbTrap_card_lt M 13 (by omega)]
  norm_num

private theorem bbTrap_influence_s0s1 (M : ℕ) :
    (bbTrapProblem M).influence {⟨0, by decide⟩, ⟨1, by decide⟩} = 20 := by
  rw [(bbTrapProblem M).influence_eq_card_covered_of_zero_one (bbTrap_prob_zero_one M)]
  rw [card_filter_eq_of_iff (q := fun u : Fin (20 + M) ↦ u.1 < 20) (fun u ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl | rfl, hp⟩ <;> simp [bbTrapProblem] at hp <;> omega
    · intro hu
      by_cases h10 : u.1 < 10
      · exact ⟨⟨0, by decide⟩, Or.inl rfl, by simp [bbTrapProblem, h10]⟩
      · exact ⟨⟨1, by decide⟩, Or.inr rfl, by simp [bbTrapProblem]; omega⟩)]
  rw [bbTrap_card_lt M 20 le_rfl]
  norm_num

private theorem bbTrap_influence_s0s1s2 (M : ℕ) :
    (bbTrapProblem M).influence {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} = 20 := by
  rw [(bbTrapProblem M).influence_eq_card_covered_of_zero_one (bbTrap_prob_zero_one M)]
  rw [card_filter_eq_of_iff (q := fun u : Fin (20 + M) ↦ u.1 < 20) (fun u ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨s, rfl | rfl | rfl, hp⟩ <;> simp [bbTrapProblem] at hp <;> omega
    · intro hu
      by_cases h10 : u.1 < 10
      · exact ⟨⟨0, by decide⟩, Or.inl rfl, by simp [bbTrapProblem, h10]⟩
      · exact ⟨⟨1, by decide⟩, Or.inr (Or.inl rfl), by simp [bbTrapProblem]; omega⟩)]
  rw [bbTrap_card_lt M 20 le_rfl]
  norm_num

private theorem bbTrap_influence_s0s1s3 (M : ℕ) :
    (bbTrapProblem M).influence {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} =
      20 + (M : ℝ) := by
  rw [(bbTrapProblem M).influence_eq_card_covered_of_zero_one (bbTrap_prob_zero_one M)]
  rw [card_filter_eq_card_univ (fun u ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h10 : u.1 < 10
    · exact ⟨⟨0, by decide⟩, Or.inl rfl, by simp [bbTrapProblem, h10]⟩
    · by_cases h20 : u.1 < 20
      · exact ⟨⟨1, by decide⟩, Or.inr (Or.inl rfl), by simp [bbTrapProblem]; omega⟩
      · exact ⟨⟨3, by decide⟩, Or.inr (Or.inr rfl), by simp [bbTrapProblem]; omega⟩),
    Fintype.card_fin]
  push_cast
  ring

private theorem bbTrap_feasible_s0s1s3 (M : ℕ) :
    (bbTrapProblem M).IsFeasible {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [(bbTrapProblem M).totalCost_insert (by decide),
      (bbTrapProblem M).totalCost_insert (by decide),
      (bbTrapProblem M).totalCost_singleton]
    simp [bbTrapProblem]
  · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff, ZonalBillboardProblem.zonalInfluence_eq]
    fin_cases z
    · have hzs : (bbTrapProblem M).zoneSlots ⟨0, by decide⟩
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext s; fin_cases s <;> simp [ZonalBillboardProblem.mem_zoneSlots, bbTrapProblem]
      rw [hzs, bbTrap_influence_s0s1]; norm_num [bbTrapProblem]
    · simp only [bbTrapProblem]; exact (bbTrapProblem M).influence_nonneg _

private theorem bbTrap_feasible_s0s1s2 (M : ℕ) :
    (bbTrapProblem M).IsFeasible {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
  rw [ZonalBillboardProblem.isFeasible_iff]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [(bbTrapProblem M).totalCost_insert (by decide),
      (bbTrapProblem M).totalCost_insert (by decide),
      (bbTrapProblem M).totalCost_singleton]
    simp [bbTrapProblem]
  · rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff, ZonalBillboardProblem.zonalInfluence_eq]
    fin_cases z
    · have hzs : (bbTrapProblem M).zoneSlots ⟨0, by decide⟩
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} =
          {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext s; fin_cases s <;> simp [ZonalBillboardProblem.mem_zoneSlots, bbTrapProblem]
      rw [hzs, bbTrap_influence_s0s1s2]; norm_num [bbTrapProblem]
    · simp only [bbTrapProblem]; exact (bbTrapProblem M).influence_nonneg _

theorem bbTrapProblem_hasFeasible (M : ℕ) : (bbTrapProblem M).HasFeasible :=
  (ZonalBillboardProblem.hasFeasible_iff _).2 ⟨_, bbTrap_feasible_s0s1s3 M⟩

theorem bbTrapProblem_optInfluence (M : ℕ) :
    (bbTrapProblem M).optInfluence = 20 + (M : ℝ) := by
  have hle : (bbTrapProblem M).optInfluence ≤ 20 + (M : ℝ) := by
    rw [(bbTrapProblem M).optInfluence_le_iff (bbTrapProblem_hasFeasible M)]
    intro S _
    have hc := (bbTrapProblem M).influence_le_card S
    rw [Fintype.card_fin] at hc
    push_cast at hc
    exact hc
  have hge := (bbTrapProblem M).influence_le_optInfluence (bbTrap_feasible_s0s1s3 M)
  rw [bbTrap_influence_s0s1s3] at hge
  linarith

/-- Any subset of `{s1, s2, s3}` (omitting `s0`) has zone-0 influence at most `10 < 20` and is
therefore infeasible for `bbTrapProblem M`. -/
theorem bbTrapProblem_infeasible_of_subset_tail (M : ℕ)
    {S : Finset (Fin 4)}
    (hsub : S ⊆ {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩}) :
    ¬ (bbTrapProblem M).IsFeasible S := by
  intro hfeas
  have hz0 := (ZonalBillboardProblem.isFeasible_iff _ _).1 hfeas |>.2 ⟨0, by decide⟩
  rw [ZonalBillboardProblem.satisfiesZonalConstraint_iff,
    ZonalBillboardProblem.zonalInfluence_eq,
    (bbTrapProblem M).influence_eq_card_covered_of_zero_one (bbTrap_prob_zero_one M)] at hz0
  have hle : (bbTrapProblem M).demand ⟨0, by decide⟩ ≤ (10 : ℝ) := by
    refine hz0.trans ?_
    exact_mod_cast (card_filter_le_of_imp (q := fun u : Fin (20 + M) ↦ 10 ≤ u.1 ∧ u.1 < 20)
      (fun u hu ↦ by
        obtain ⟨s, hs, hp⟩ := hu
        rw [ZonalBillboardProblem.mem_zoneSlots] at hs
        have hsm := hsub hs.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hsm
        rcases hsm with rfl | rfl | rfl
        · simp [bbTrapProblem] at hp; omega
        · simp [bbTrapProblem] at hp; omega
        · simp [bbTrapProblem] at hs)).trans_eq (bbTrap_card_range M 10 20 (by omega) le_rfl)
  have hdem : (bbTrapProblem M).demand ⟨0, by decide⟩ = 20 := by simp [bbTrapProblem]
  linarith

/-- On `bbTrapProblem M` at node `Pa = {s0}`, `rem = [s1, s2, s3]`, charitably repaired
Algorithm 4 (`boundEstimationCleaned`) outputs `⟨{s0, s1, s2}, 20, 20⟩` for every
`ε ∈ (0, 1 - e⁻¹)`. -/
theorem bbTrapProblem_boundEstimationCleaned_s0 (M : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 - Real.exp (-1)) :
    let s0 : Fin 4 := ⟨0, by decide⟩
    let s1 : Fin 4 := ⟨1, by decide⟩
    let s2 : Fin 4 := ⟨2, by decide⟩
    let s3 : Fin 4 := ⟨3, by decide⟩
    let zones : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
    boundEstimationCleaned (bbTrapProblem M) ε hε0 zones {s0} [s1, s2, s3] =
      ⟨{s0, s1, s2}, 20, 20⟩ := by
  let P := bbTrapProblem M
  let s0 : Fin 4 := ⟨0, by decide⟩
  let s1 : Fin 4 := ⟨1, by decide⟩
  let s2 : Fin 4 := ⟨2, by decide⟩
  let s3 : Fin 4 := ⟨3, by decide⟩
  let z0 : Fin 2 := ⟨0, by decide⟩
  let z1 : Fin 2 := ⟨1, by decide⟩
  have hset_eq : insert s1 (insert s2 ({s0} : Finset (Fin 4))) = {s0, s1, s2} := by
    ext x; fin_cases x <;> decide
  have hs02_eq : insert s2 ({s0} : Finset (Fin 4)) = {s0, s2} := by
    ext x; fin_cases x <;> decide
  have hs01_eq : insert s1 ({s0} : Finset (Fin 4)) = {s0, s1} := by
    ext x; fin_cases x <;> decide
  have hda0 : marginalGain P.influence {s0} s1 / (P.cost s1 : ℝ) = 1 := by
    rw [marginalGain, hs01_eq, bbTrap_influence_s0s1, bbTrap_influence_s0]
    norm_num [P, bbTrapProblem, s1]
  have hdd0 : marginalGain P.influence {s0} s2 / (P.cost s2 : ℝ) = 3 := by
    rw [marginalGain, hs02_eq, bbTrap_influence_s0s2, bbTrap_influence_s0]
    norm_num [P, bbTrapProblem, s2]
  have hda1 : marginalGain P.influence (insert s2 {s0}) s1 / (P.cost s1 : ℝ) = 7 / 10 := by
    rw [marginalGain, hset_eq, hs02_eq, bbTrap_influence_s0s1s2, bbTrap_influence_s0s2]
    norm_num [P, bbTrapProblem, s1]
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_neg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have h1e_lt : 1 + ε < 2 := by linarith
  have h1e_pos : 0 < 1 + ε := by linarith
  have hstop_eq : stopThreshold P {s0} (P.budget - P.totalCost {s0}) (insert s2 {s0}) =
      (3 / 11 : ℝ) * (Real.exp (-1) / (1 - Real.exp (-1))) := by
    have hbr : P.budget - P.totalCost {s0} = 11 := by
      rw [P.totalCost_singleton]; simp [P, bbTrapProblem, s0]
    have hunion : ({s0} : Finset (Fin 4)) ∪ insert s2 {s0} = {s0, s2} := by
      ext x; fin_cases x <;> decide
    rw [stopThreshold_eq, hbr, ite_eq_right (by decide : ¬ (11 : ℕ) = 0), hunion,
      bbTrap_influence_s0s2, bbTrap_influence_s0]
    norm_num
  have hratio_lt : Real.exp (-1) / (1 - Real.exp (-1)) < 3 / 5 := by
    have h1 : 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 := by
      rw [hexp_neg]; field_simp
    have h2 : Real.exp (-1) / (1 - Real.exp (-1)) = 1 / (Real.exp 1 - 1) := by
      rw [h1, hexp_neg]; field_simp
    rw [h2, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hstop_lt : stopThreshold P {s0} (P.budget - P.totalCost {s0}) (insert s2 {s0}) < 2 / 10 := by
    rw [hstop_eq]
    nlinarith
  have hτ0_ge : marginalGain P.influence {s0} s2 / (P.cost s2 : ℝ) ≤
      initThreshold P {s0} [s1, s2, s3] := by
    rw [initThreshold_eq]
    simp only [List.foldl_cons, List.foldl_nil]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have hmain := boundEstimationCleaned_twoStep_budgetFull P hε0 hε1 z0 z1 {s0} s1 s2 [s1, s2, s3]
    (by simp [P, bbTrapProblem, s0, s1, s2, s3, z0])
    (by norm_num [P, bbTrapProblem, z1])
    (by
      rw [ZonalBillboardProblem.zonalInfluence_eq]
      have hzs : P.zoneSlots z0 {s0} = {s0} := by
        ext x; fin_cases x <;> simp [ZonalBillboardProblem.mem_zoneSlots, P, bbTrapProblem, z0, s0]
      rw [hzs, bbTrap_influence_s0]; norm_num [P, bbTrapProblem, z0])
    (by
      rw [ZonalBillboardProblem.zonalInfluence_eq, hs02_eq]
      have hzs : P.zoneSlots z0 {s0, s2} = {s0, s2} := by
        ext x; fin_cases x <;>
          simp [ZonalBillboardProblem.mem_zoneSlots, P, bbTrapProblem, z0, s0, s2]
      rw [hzs, bbTrap_influence_s0s2]; norm_num [P, bbTrapProblem, z0])
    (by
      rw [ZonalBillboardProblem.zonalInfluence_eq, hset_eq]
      have hzs : P.zoneSlots z0 {s0, s1, s2} = {s0, s1, s2} := by
        ext x; fin_cases x <;>
          simp [ZonalBillboardProblem.mem_zoneSlots, P, bbTrapProblem, z0, s0, s1, s2]
      rw [hzs, bbTrap_influence_s0s1s2]; norm_num [P, bbTrapProblem, z0])
    (by rw [P.totalCost_singleton]; simp [P, bbTrapProblem, s0, s1])
    (by rw [P.totalCost_singleton]; simp [P, bbTrapProblem, s0, s2])
    (by rw [hs02_eq, P.totalCost_insert (by decide), P.totalCost_singleton];
        simp [P, bbTrapProblem, s0, s1, s2])
    (by rw [hset_eq, P.totalCost_insert (by decide), P.totalCost_insert (by decide),
      P.totalCost_singleton]; simp [P, bbTrapProblem, s0, s1, s2])
    hτ0_ge
    (by rw [hda0, hdd0, lt_div_iff₀ h1e_pos]; linarith)
    (by rw [hda0]; norm_num)
    (by rw [hda1]; norm_num)
    (by
      rw [hda1]
      have h7 : (7 / 20 : ℝ) < (7 / 10 : ℝ) / (1 + ε) := by
        rw [lt_div_iff₀ h1e_pos]; linarith
      linarith)
    (by
      rw [hdd0]
      have h3 : (3 / 4 : ℝ) < (3 / (1 + ε)) / (1 + ε) := by
        rw [lt_div_iff₀ h1e_pos, lt_div_iff₀ h1e_pos]; nlinarith
      linarith)
  rw [hset_eq, bbTrap_influence_s0s1s2] at hmain
  exact hmain

/-- **Algorithm 4 (`Algo:BoundEstimation`) upper-bound refutation**: even after repairing every
pseudocode defect of Algorithm 4 (`boundEstimationCleaned`), the upper bound `U^a` from
`main.tex:324` is not a valid subtree upper bound (`U^a = 20 < 20 + M = I({s0, s1, s3})`). -/
theorem boundEstimationCleaned_upperBound_not_valid {M : ℕ} (hM : 0 < M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 - Real.exp (-1)) :
    ¬ IsSoundSubtreeUpperBound (bbTrapProblem M)
      (boundEstimationCleaned (bbTrapProblem M) ε hε0 [⟨0, by decide⟩, ⟨1, by decide⟩]) := by
  intro hsound
  rw [isSoundSubtreeUpperBound_iff] at hsound
  let s0 : Fin 4 := ⟨0, by decide⟩
  let s1 : Fin 4 := ⟨1, by decide⟩
  let s2 : Fin 4 := ⟨2, by decide⟩
  let s3 : Fin 4 := ⟨3, by decide⟩
  have hle := hsound {s0} [s1, s2, s3] {s0, s1, s3} (bbTrap_feasible_s0s1s3 M)
    (by intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; simp)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [s0, s1, s2, s3])
  rw [bbTrapProblem_boundEstimationCleaned_s0 M hε0 hε1, bbTrap_influence_s0s1s3] at hle
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  linarith

/-- **Refutation of Theorem 2 (`\label{Th: Analysis}`, `main.tex:337-342`) for Charitably Repaired
Algorithms 2 and 4**: for every `θ ∈ (0, 1]` and every `ε ∈ (0, 1 - e⁻¹)`, there exists a
feasible, zone-disjoint, `{0, 1}`-valued IBSSP instance on which feasibility-gated Algorithm 2
invoking `boundEstimationCleaned` returns a feasible set `S` satisfying
`I(S) < (θ / 2) * (1 - e⁻¹ - ε) * I(OPT)`. -/
theorem theorem2_refuted_for_cleaned_boundEstimation
    {θ ε : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1 - Real.exp (-1)) :
    ∃ (M : ℕ) (P : ZonalBillboardProblem (Fin 4) (Fin (20 + M)) (Fin 2)),
      P.IsZoneDisjoint ∧ P.HasFeasible ∧
      let slots : List (Fin 4) := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]
      let zones : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
      let S := branchAndBound P true θ (boundEstimationCleaned P ε hε0 zones) slots
      P.IsFeasible S ∧ P.influence S < (θ / 2) * (1 - Real.exp (-1) - ε) * P.optInfluence := by
  have hfac_pos : 0 < (θ / 2) * (1 - Real.exp (-1) - ε) := by
    have : 0 < 1 - Real.exp (-1) - ε := by linarith
    positivity
  let M : ℕ := Nat.ceil (20 / ((θ / 2) * (1 - Real.exp (-1) - ε))) + 1
  let P := bbTrapProblem M
  let s0 : Fin 4 := ⟨0, by decide⟩
  let s1 : Fin 4 := ⟨1, by decide⟩
  let s2 : Fin 4 := ⟨2, by decide⟩
  let s3 : Fin 4 := ⟨3, by decide⟩
  let slots : List (Fin 4) := [s0, s1, s2, s3]
  let zones : List (Fin 2) := [⟨0, by decide⟩, ⟨1, by decide⟩]
  let est := boundEstimationCleaned P ε hε0 zones
  let allowed : Finset (Fin 4) := {s1, s2, s3}
  have hinfeas : ∀ T : Finset (Fin 4), T ⊆ allowed → ¬ P.IsFeasible T :=
    fun _ h ↦ bbTrapProblem_infeasible_of_subset_tail M h
  have hest_sub : ∀ incl rem, (est incl rem).lowerSet ⊆ incl ∪ rem.toFinset :=
    fun incl rem ↦ boundEstimationCleaned_lowerSet_subset P ε hε0 zones incl rem
  have hemp_infeas : ¬ P.IsFeasible ∅ := hinfeas ∅ (Finset.empty_subset _)
  have hfit_s0 : P.totalCost ∅ + P.cost s0 ≤ P.budget := by
    rw [P.totalCost_empty]; simp [P, bbTrapProblem, s0]
  have hestA : est {s0} [s1, s2, s3] = ⟨{s0, s1, s2}, 20, 20⟩ :=
    bbTrapProblem_boundEstimationCleaned_s0 M hε0 hε1
  have hres : branchAndBound P true θ est slots = {s0, s1, s2} := by
    rw [branchAndBound_eq]
    let stInit : BBState (Fin 4) :=
      { heap := [⟨∅, slots, (est ∅ slots).upperBound⟩]
        bestSet := ∅, bestLower := 0, globalUpper := none, hasIncumbent := false }
    change (branchAndBoundLoop P true θ est stInit).bestSet = {s0, s1, s2}
    rw [branchAndBoundLoop_step P true θ est stInit (by simp [stInit]) (Or.inl ⟨rfl, rfl⟩)]
    simp only [stInit, popMaxNode_singleton, ↓reduceIte]
    rw [updateIncumbent_true_eq, ite_eq_right hemp_infeas]
    let st0 : BBState (Fin 4) :=
      { heap := [], bestSet := ∅, bestLower := 0,
        globalUpper := some (est ∅ slots).upperBound, hasIncumbent := false }
    let st1 : BBState (Fin 4) :=
      { st0 with bestSet := {s0, s1, s2}, bestLower := 20, hasIncumbent := true }
    have hst1 : updateIncumbent P true st0 {s0, s1, s2} 20 = st1 := by
      rw [updateIncumbent_true_eq, ite_eq_left (bbTrap_feasible_s0s1s2 M),
        ite_eq_left (Or.inl (by simp [st0])), bbTrap_influence_s0s1s2]
    have hst2 : pushIfPromising true st1 ⟨{s0}, [s1, s2, s3], 20⟩ = st1 := by
      rw [pushIfPromising_eq, ite_eq_right (by simp [st1])]
    have hB_infeas : ¬ P.IsFeasible (est ∅ [s1, s2, s3]).lowerSet := by
      apply hinfeas
      refine (hest_sub ∅ [s1, s2, s3]).trans ?_
      intro x hx
      simp only [Finset.empty_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [allowed, s1, s2, s3]
    have hst3 : updateIncumbent P true st1 (est ∅ [s1, s2, s3]).lowerSet
        (est ∅ [s1, s2, s3]).lowerBound = st1 := by
      rw [updateIncumbent_true_eq, ite_eq_right hB_infeas]
    change (branchAndBoundLoop P true θ est
      (expandUnexplored P true est ∅ slots st0)).bestSet = {s0, s1, s2}
    rw [expandUnexplored_cons, ite_eq_left hfit_s0]
    dsimp only
    rw [show insert s0 (∅ : Finset (Fin 4)) = {s0} from rfl, hestA]
    dsimp only
    rw [hst1, hst2, hst3]
    set st4 := pushIfPromising true st1 ⟨∅, [s1, s2, s3], (est ∅ [s1, s2, s3]).upperBound⟩
    have hst4_best : st4.bestSet = {s0, s1, s2} := by
      dsimp only [st4]; rw [pushIfPromising_eq]; split_ifs <;> rfl
    have hst4_heap : ∀ nd ∈ st4.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed := by
      intro nd hnd
      dsimp only [st4] at hnd; rw [pushIfPromising_eq] at hnd
      split_ifs at hnd
      · simp only [st1, st0, List.mem_singleton] at hnd
        subst hnd
        intro x hx
        simp only [Finset.empty_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp [allowed, s1, s2, s3]
      · simp [st1, st0] at hnd
    have htail_sub : (∅ : Finset (Fin 4)) ∪ ([s1, s2, s3] : List (Fin 4)).toFinset ⊆ allowed := by
      intro x hx
      simp only [Finset.empty_union, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [allowed, s1, s2, s3]
    have hexp := expandUnexplored_const_of_infeasible P est allowed hinfeas hest_sub
      ∅ [s1, s2, s3] st4 htail_sub hst4_heap
    rw [branchAndBoundLoop_bestSet_const_of_infeasible_heap P θ est allowed hinfeas hest_sub
      _ hexp.2.2.2, hexp.1, hst4_best]
  refine ⟨M, P, bbTrapProblem_isZoneDisjoint M, bbTrapProblem_hasFeasible M, ?_, ?_⟩
  · rw [show branchAndBound P true θ (boundEstimationCleaned P ε hε0 zones) slots = {s0, s1, s2}
      from hres]
    exact bbTrap_feasible_s0s1s2 M
  · rw [show branchAndBound P true θ (boundEstimationCleaned P ε hε0 zones) slots = {s0, s1, s2}
      from hres, bbTrap_influence_s0s1s2, bbTrapProblem_optInfluence]
    have hM_gt : 20 / ((θ / 2) * (1 - Real.exp (-1) - ε)) < (M : ℝ) := by
      have hceil : 20 / ((θ / 2) * (1 - Real.exp (-1) - ε)) ≤
          (Nat.ceil (20 / ((θ / 2) * (1 - Real.exp (-1) - ε))) : ℝ) := Nat.le_ceil _
      have hcast : (M : ℝ) = (Nat.ceil (20 / ((θ / 2) * (1 - Real.exp (-1) - ε))) : ℝ) + 1 := by
        simp [M]
      linarith
    have hmul : 20 < (θ / 2) * (1 - Real.exp (-1) - ε) * (M : ℝ) := by
      have := (div_lt_iff₀ hfac_pos).1 hM_gt
      linarith
    nlinarith

end Papers.arxiv_2404_12913

end
