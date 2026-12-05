module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Burle Sharma, Rakesh Mohanty, Sucheta
   Panda, "A Note On Lookahead In Real Life And Computing", arXiv:2403.17942,
   https://arxiv.org/abs/2403.17942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.ListUpdate.Basic
public import CslibFrontier.DataStructure.ListUpdate.MoveToFront
public import CslibFrontier.DataStructure.Online.SkiRental
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2403_17942.Taxonomy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card

/-!
# Computing Applications of Lookahead (`arXiv:2403.17942`)

Formalization of the computing problem models and lookahead variants presented in Sections 3.1,
3.2, 3.8, and 4.4 of Burle Sharma, Rakesh Mohanty, and Sucheta Panda, *"A Note On Lookahead In
Real Life And Computing"* (`arXiv:2403.17942`), reusing canonical `CslibFrontier` and `Mathlib`
carriers.

## Main definitions

- `dynamicLookaheadSize`, `dynamicLookahead` (§3.1, §4.4, `main.tex:210-222, 304-306`): dynamic
  lookahead `l_v = i - 1` on `Cslib.DataStructure.ListUpdate.problem α`, where `i = s.idxOf r + 1`
  is the 1-based position of the accessed item `r` in arrangement `s`.
- `skiRentalProblem`, `skiRentalLookahead` (§3.2, `main.tex:224-227`): general `(r, b)` ski-rental
  online problem extending `Cslib.DataStructure.Online.SkiRental.problem` together with a
  weak-lookahead rent-or-buy strategy.
- `revealedGraph`, `OnlineColoringLookahead`, `BufferedOnlineColoring`, `firstFitOnlineColoring`
  (§3.8, `main.tex:269-277`): online graph coloring with lookahead `l` and buffer capacity `b` on
  `SimpleGraph (Fin n)` with `SimpleGraph.chromaticNumber`.

## Main results

- `dynamicLookaheadSize_lt_card`, `dynamicLookahead_recoverableOn_static`,
  `dynamicLookahead_not_constant`, `mtf_zeroLookahead_isCompetitive`: bounds, static-lookahead
  simulation, non-constancy for `|α| ≥ 2`, and Move-to-Front competitiveness on list update.
- `skiRentalProblem_one_eq`, `skiRental_optCost_eq`, `skiRentalLookahead_cost_eq_opt`,
  `skiRentalLookahead_isCompetitive_one`, `skiRental_lookahead_beats_online`: exact offline
  optimality of lookahead ski rental when `b ≤ (l + 1) * r` versus the zero-lookahead lower bound
  for `b ≥ 2`.
- `OnlineColoringLookahead.chromaticNumber_le_numColors`, `buffered_simulates_lookahead`,
  `firstFitOnlineColoring_complete3_witness`: chromatic-number lower bound, exact simulation of
  lookahead `l` by buffer capacity `l`, and non-degenerate `K₃` witness.
-/

public section

namespace Papers.arxiv_2403_17942

open Cslib.DataStructure.Online

/-! ### List update and dynamic lookahead (§3.1, §4.4) -/

section ListUpdateDynamic

open Cslib.DataStructure.ListUpdate

/-- Dynamic lookahead size `l_v = i - 1` for accessing `r` in list arrangement `s`, where
`i = s.idxOf r + 1` is the 1-based position of `r` in `s` (§3.1, §4.4, `main.tex:213, 305`). -/
def dynamicLookaheadSize {α : Type*} [DecidableEq α] (s : List α) (r : α) : ℕ :=
  s.idxOf r

/-- Dynamic lookahead model on `Cslib.DataStructure.ListUpdate.problem α` (§4.4,
`main.tex:304-306`): at arrangement `s` serving request `r`, the algorithm foresees
`l_v = s.idxOf r` future requests. -/
def dynamicLookahead (α : Type) [Fintype α] [DecidableEq α] :
    LookaheadModel (Cslib.DataStructure.ListUpdate.problem α) where
  visible s r fut := weakLookaheadWindow fut (dynamicLookaheadSize s r)
  visible_prefix s r fut := weakLookaheadWindow_prefix fut (dynamicLookaheadSize s r)

/-- Dynamic lookahead reveals `weakLookaheadWindow fut (dynamicLookaheadSize s r)`. -/
@[simp]
theorem dynamicLookahead_visible {α : Type} [Fintype α] [DecidableEq α]
    (s : List α) (r : α) (fut : List α) :
    (dynamicLookahead α).visible s r fut = weakLookaheadWindow fut (dynamicLookaheadSize s r) := by
  rfl

/-- An item at the front of the list (position `i = 1`) yields dynamic lookahead `l_v = 0`. -/
@[simp]
theorem dynamicLookaheadSize_cons_self {α : Type*} [DecidableEq α] (r : α) (rest : List α) :
    dynamicLookaheadSize (r :: rest) r = 0 := by
  unfold dynamicLookaheadSize
  exact List.idxOf_cons_self

/-- In any arrangement `s` of `α`, `dynamicLookaheadSize s r < Fintype.card α`. -/
theorem dynamicLookaheadSize_lt_card {α : Type} [Fintype α] [DecidableEq α]
    {s : List α} (hs : IsArrangement s) (r : α) :
    dynamicLookaheadSize s r < Fintype.card α := by
  unfold dynamicLookaheadSize
  rw [← hs.length_eq]
  exact List.idxOf_lt_length_of_mem (hs.2 r)

/-- In any arrangement `s` of `α`, `dynamicLookaheadSize s r ≤ Fintype.card α - 1`. -/
theorem dynamicLookaheadSize_le_card_sub_one {α : Type} [Fintype α] [DecidableEq α]
    {s : List α} (hs : IsArrangement s) (r : α) :
    dynamicLookaheadSize s r ≤ Fintype.card α - 1 := by
  have hlt := dynamicLookaheadSize_lt_card hs r
  omega

/-- On valid list arrangements, dynamic lookahead is recoverable from static weak lookahead of
size `Fintype.card α - 1` (§4.3–§4.4, `main.tex:299-306`). -/
theorem dynamicLookahead_recoverableOn_static (α : Type) [Fintype α] [DecidableEq α] :
    (dynamicLookahead α).RecoverableOn IsArrangement
      (weakLookahead (Cslib.DataStructure.ListUpdate.problem α) (Fintype.card α - 1)) := by
  refine LookaheadModel.recoverableOn_iff.mpr
    ⟨fun s r w ↦ w.take (dynamicLookaheadSize s r), fun s r fut hs ↦ ?_⟩
  simp only [weakLookahead_visible, dynamicLookahead_visible]
  exact weakLookaheadWindow_take_of_le fut (dynamicLookaheadSize_le_card_sub_one hs r)

/-- Every dynamic-lookahead list-update strategy can be simulated with identical trajectories,
costs, and competitive ratios by a static weak-lookahead strategy of size `Fintype.card α - 1`. -/
theorem dynamicLookahead_lift_static {α : Type} [Fintype α] [DecidableEq α]
    (A : LookaheadStrategy (Cslib.DataStructure.ListUpdate.problem α) (dynamicLookahead α)) :
    ∃ B : LookaheadStrategy (Cslib.DataStructure.ListUpdate.problem α)
        (weakLookahead (Cslib.DataStructure.ListUpdate.problem α) (Fintype.card α - 1)),
      (∀ s₀ reqs, IsArrangement s₀ → B.states s₀ reqs = A.states s₀ reqs) ∧
      (∀ s₀ reqs, IsArrangement s₀ → B.cost s₀ reqs = A.cost s₀ reqs) ∧
      (∀ c b, A.IsCompetitive c b → B.IsCompetitive c b) ∧
      (∀ c b, A.IsRealCompetitive c b → B.IsRealCompetitive c b) :=
  LookaheadModel.RecoverableOn.exists_strategy_cost_eq
    (P := Cslib.DataStructure.ListUpdate.problem α)
    (fun hs₀ ↦ hs₀) (fun _ hstep ↦ hstep.2) (dynamicLookahead_recoverableOn_static α) A

/-- Whenever `|α| ≥ 2`, dynamic lookahead size is genuinely non-constant across requests in any
arrangement `s` (§4.4, `main.tex:305`). -/
theorem dynamicLookahead_not_constant {α : Type} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {s : List α} (hs : IsArrangement s) :
    ∃ r₁ r₂ : α, dynamicLookaheadSize s r₁ ≠ dynamicLookaheadSize s r₂ := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨r₁, r₂, hne⟩ := hnt
  refine ⟨r₁, r₂, fun heq ↦ hne ?_⟩
  exact hs.idxOf_inj.mp heq

/-- Upstream `Cslib.DataStructure.ListUpdate.mtf` embedded as a zero-lookahead strategy is
`(2, 0)`-competitive (§3.1, `main.tex:210-222`). -/
theorem mtf_zeroLookahead_isCompetitive (α : Type) [Fintype α] [DecidableEq α] :
    (ofDetStrategy (mtf α)).IsCompetitive 2 0 :=
  (ofDetStrategy_isCompetitive_iff (mtf α) 2 0).mpr (mtf_isCompetitive (α := α))

/-- Concrete non-degenerate dynamic-lookahead witness on `Fin 3`: in arrangement `[0, 1, 2]`,
items at 1-based positions `1, 2, 3` receive dynamic lookahead sizes `0, 1, 2`. -/
theorem dynamicLookahead_fin3_witness :
    IsArrangement ([0, 1, 2] : List (Fin 3)) ∧
    dynamicLookaheadSize ([0, 1, 2] : List (Fin 3)) 0 = 0 ∧
    dynamicLookaheadSize ([0, 1, 2] : List (Fin 3)) 1 = 1 ∧
    dynamicLookaheadSize ([0, 1, 2] : List (Fin 3)) 2 = 2 := by
  refine ⟨⟨by decide, fun x ↦ by fin_cases x <;> decide⟩, ?_, ?_, ?_⟩ <;>
    · unfold dynamicLookaheadSize
      decide

end ListUpdateDynamic

/-! ### Ski rental with lookahead (§3.2) -/

section SkiRentalLookahead

/-- Single-step cost for general `(r, b)` ski rental (`main.tex:226`): renting costs `r`, buying
costs `b`, and once skis are owned (`bought = true`) subsequent days cost `0`. -/
@[expose]
def skiRentalStepCost (r b : ℕ) (bought : Bool) (_ : Unit) (bought' : Bool) : ℕ :=
  if bought then 0 else if bought' then b else r

/-- General `(r, b)` ski-rental online problem (`main.tex:224-227`), extending
`Cslib.DataStructure.Online.SkiRental.problem b` (recovered at `r = 1`). -/
abbrev skiRentalProblem (r b : ℕ) : Problem where
  State := Bool
  Req := Unit
  ValidInit s := s = false
  ValidStep s _ s' := s = true → s' = true
  stepCost := skiRentalStepCost r b

/-- At unit rental cost `r = 1`, `skiRentalProblem 1 b` coincides with
`Cslib.DataStructure.Online.SkiRental.problem b`. -/
theorem skiRentalProblem_one_eq (b : ℕ) :
    skiRentalProblem 1 b = Cslib.DataStructure.Online.SkiRental.problem b := by
  rfl

/-- Once skis have been purchased, every valid remaining schedule incurs zero cost. -/
theorem skiRental_scheduleCost_true_eq_zero {r b : ℕ} {reqs : List Unit} {states : List Bool}
    (hv : (skiRentalProblem r b).ValidSchedule true reqs states) :
    (skiRentalProblem r b).scheduleCost true reqs states = 0 := by
  induction reqs generalizing states with
  | nil =>
      cases states with
      | nil => exact (skiRentalProblem r b).scheduleCost_nil true
      | cons _ _ => exact False.elim hv
  | cons u rs ih =>
      cases states with
      | nil => exact False.elim hv
      | cons s' ss =>
          rw [Problem.validSchedule_cons] at hv
          have hs' : s' = true := hv.1 rfl
          subst hs'
          rw [Problem.scheduleCost_cons, ih hv.2]
          rfl

/-- Offline lower bound for general `(r, b)` ski rental: every valid schedule costs at least
`min (reqs.length * r) b`. -/
theorem skiRental_min_le_scheduleCost {r b : ℕ} {reqs : List Unit} {states : List Bool}
    (hv : (skiRentalProblem r b).ValidSchedule false reqs states) :
    min (reqs.length * r) b ≤ (skiRentalProblem r b).scheduleCost false reqs states := by
  induction reqs generalizing states with
  | nil =>
      cases states with
      | nil => simp
      | cons _ _ => exact False.elim hv
  | cons u rs ih =>
      cases states with
      | nil => exact False.elim hv
      | cons s' ss =>
          rw [Problem.validSchedule_cons] at hv
          rw [Problem.scheduleCost_cons]
          cases s' with
          | true =>
              have hstep : (skiRentalProblem r b).stepCost false u true = b := rfl
              rw [hstep, skiRental_scheduleCost_true_eq_zero hv.2, Nat.add_zero]
              exact Nat.min_le_right _ _
          | false =>
              have hstep : (skiRentalProblem r b).stepCost false u false = r := rfl
              rw [hstep]
              have hih := ih hv.2
              have hlen : (u :: rs).length * r = r + rs.length * r := by
                rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
              rw [hlen]
              omega

/-- Constant boolean schedules are valid when monotonicity `b₀ = true → b₁ = true` holds. -/
private theorem skiRental_validSchedule_replicate {r b : ℕ} {s₀ s₁ : Bool}
    (h : s₀ = true → s₁ = true) (reqs : List Unit) :
    (skiRentalProblem r b).ValidSchedule s₀ reqs (List.replicate reqs.length s₁) := by
  induction reqs generalizing s₀ with
  | nil => exact (skiRentalProblem r b).validSchedule_nil s₀
  | cons u rs ih =>
      rw [List.length_cons, List.replicate_succ, Problem.validSchedule_cons]
      exact ⟨h, ih fun h1 ↦ h1⟩

/-- Renting on all days incurs total cost `reqs.length * r`. -/
private theorem skiRental_scheduleCost_replicate_false (r b : ℕ) (reqs : List Unit) :
    (skiRentalProblem r b).scheduleCost false reqs (List.replicate reqs.length false) =
      reqs.length * r := by
  induction reqs with
  | nil =>
      simp only [List.length_nil, List.replicate_zero, Nat.zero_mul]
      exact (skiRentalProblem r b).scheduleCost_nil false
  | cons u rs ih =>
      rw [List.length_cons, List.replicate_succ, Problem.scheduleCost_cons, ih]
      have hstep : (skiRentalProblem r b).stepCost false u false = r := rfl
      rw [hstep, Nat.succ_mul, Nat.add_comm]

/-- Buying on day 1 of a nonempty sequence incurs total cost `b`. -/
private theorem skiRental_scheduleCost_replicate_true (r b : ℕ) {reqs : List Unit}
    (hne : reqs ≠ []) :
    (skiRentalProblem r b).scheduleCost false reqs (List.replicate reqs.length true) = b := by
  cases reqs with
  | nil => exact absurd rfl hne
  | cons u rs =>
      rw [List.length_cons, List.replicate_succ, Problem.scheduleCost_cons]
      have hstep : (skiRentalProblem r b).stepCost false u true = b := rfl
      rw [hstep, skiRental_scheduleCost_true_eq_zero
        (skiRental_validSchedule_replicate (fun h ↦ h) rs), Nat.add_zero]

/-- Optimal offline schedules exist for general `(r, b)` ski rental and attain
`min (reqs.length * r) b` (§3.2, `main.tex:226`). -/
theorem skiRental_exists_optimal (r b : ℕ) (reqs : List Unit) :
    ∃ states, (skiRentalProblem r b).ValidSchedule false reqs states ∧
      (skiRentalProblem r b).scheduleCost false reqs states = min (reqs.length * r) b := by
  by_cases hle : reqs.length * r ≤ b
  · refine ⟨List.replicate reqs.length false,
      skiRental_validSchedule_replicate (fun h ↦ Bool.noConfusion h) reqs, ?_⟩
    rw [skiRental_scheduleCost_replicate_false, Nat.min_eq_left hle]
  · have hne : reqs ≠ [] := by
      intro hnil
      subst hnil
      simp at hle
    refine ⟨List.replicate reqs.length true,
      skiRental_validSchedule_replicate (fun _ ↦ rfl) reqs, ?_⟩
    rw [skiRental_scheduleCost_replicate_true r b hne, Nat.min_eq_right (Nat.le_of_not_ge hle)]

/-- The optimal offline cost of `(r, b)` ski rental on `reqs` is `min (reqs.length * r) b`. -/
theorem skiRental_optCost_eq (r b : ℕ) (reqs : List Unit) :
    optCost (skiRentalProblem r b) false reqs = min (reqs.length * r) b := by
  obtain ⟨states, hv, hcost⟩ := skiRental_exists_optimal r b reqs
  have hopt : IsOfflineOptimal (skiRentalProblem r b) false reqs states := by
    rw [isOfflineOptimal_iff]
    refine ⟨hv, fun offStates hoff ↦ ?_⟩
    rw [hcost]
    exact skiRental_min_le_scheduleCost hoff
  rw [← hopt.cost_eq_optCost, hcost]

/-- Weak-lookahead strategy for `(r, b)` ski rental with lookahead `l` (§3.2, `main.tex:226`):
while skis have not been bought, inspect the visible future days `win` and buy immediately iff
`b ≤ (1 + win.length) * r`; otherwise rent. -/
abbrev skiRentalLookahead (r b l : ℕ) :
    LookaheadStrategy (skiRentalProblem r b) (weakLookahead (skiRentalProblem r b) l) where
  Mem := Bool
  ValidMem _ := True
  project := id
  init := id
  step bought _ win := if bought then true else decide (b ≤ (1 + win.length) * r)
  valid_init _ := ⟨trivial, rfl⟩
  valid_step _ _ _ := ⟨trivial, fun hb ↦ by cases hb; simp⟩

/-- Projection of `skiRentalLookahead` is the identity on `Bool`. -/
theorem skiRentalLookahead_project (r b l : ℕ) (m : Bool) :
    (skiRentalLookahead r b l).project m = m := by
  rfl

/-- Once bought, `skiRentalLookahead` stays in state `true`. -/
theorem skiRentalLookahead_step_true (r b l : ℕ) (u : Unit) (win : List Unit) :
    (skiRentalLookahead r b l).step true u win = true := by
  rfl

/-- Before buying, `skiRentalLookahead` buys iff `b ≤ (1 + win.length) * r`. -/
theorem skiRentalLookahead_step_false (r b l : ℕ) (u : Unit) (win : List Unit) :
    (skiRentalLookahead r b l).step false u win = decide (b ≤ (1 + win.length) * r) := by
  rfl

/-- Helper: once `skiRentalLookahead` enters `true`, remaining cost is `0`. -/
private theorem skiRentalLookahead_costFrom_true (r b l : ℕ) (reqs : List Unit) :
    (skiRentalLookahead r b l).costFrom true reqs = 0 := by
  induction reqs with
  | nil => exact (skiRentalLookahead r b l).costFrom_nil true
  | cons u fut ih =>
      rw [LookaheadStrategy.costFrom_cons, skiRentalLookahead_project,
        skiRentalLookahead_step_true, skiRentalLookahead_project, ih]
      rfl

/-- Helper: when renting all days is strictly cheaper than buying (`reqs.length * r < b`),
`skiRentalLookahead` rents every day and incurs cost `reqs.length * r`. -/
private theorem skiRentalLookahead_costFrom_false_of_lt {r b l : ℕ} {reqs : List Unit}
    (hlt : reqs.length * r < b) :
    (skiRentalLookahead r b l).costFrom false reqs = reqs.length * r := by
  induction reqs with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul]
      exact (skiRentalLookahead r b l).costFrom_nil false
  | cons u fut ih =>
      rw [LookaheadStrategy.costFrom_cons, skiRentalLookahead_project,
        skiRentalLookahead_step_false, weakLookahead_visible, weakLookaheadWindow_length]
      have hnot : ¬ b ≤ (1 + min l fut.length) * r := by
        have hmul : (1 + min l fut.length) * r ≤ (u :: fut).length * r := by
          apply Nat.mul_le_mul_right
          rw [List.length_cons]
          omega
        omega
      rw [decide_eq_false hnot, skiRentalLookahead_project]
      have hfut_lt : fut.length * r < b := by
        have hle : fut.length * r ≤ (u :: fut).length * r :=
          Nat.mul_le_mul_right r (Nat.le_succ _)
        omega
      rw [ih hfut_lt]
      have hsc : (skiRentalProblem r b).stepCost false u false = r := rfl
      rw [hsc, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Exact offline optimality of lookahead ski rental (§3.2, `main.tex:226`): whenever the
lookahead `l` satisfies `b ≤ (l + 1) * r`, `skiRentalLookahead r b l` attains the exact offline
optimum `min (reqs.length * r) b` on every request sequence `reqs`. -/
theorem skiRentalLookahead_cost_eq_opt {r b l : ℕ} (hl : b ≤ (l + 1) * r) (reqs : List Unit) :
    (skiRentalLookahead r b l).cost false reqs = min (reqs.length * r) b := by
  rw [(skiRentalLookahead r b l).cost_eq_costFrom rfl]
  cases reqs with
  | nil =>
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_min]
      exact (skiRentalLookahead r b l).costFrom_nil false
  | cons u fut =>
      change (skiRentalLookahead r b l).costFrom false (u :: fut) =
        min ((u :: fut).length * r) b
      by_cases hlt : (u :: fut).length * r < b
      · rw [skiRentalLookahead_costFrom_false_of_lt hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
      · have hge : b ≤ (u :: fut).length * r := Nat.le_of_not_lt hlt
        rw [LookaheadStrategy.costFrom_cons, skiRentalLookahead_project,
          skiRentalLookahead_step_false, weakLookahead_visible, weakLookaheadWindow_length]
        have hbuy : b ≤ (1 + min l fut.length) * r := by
          by_cases hlf : l ≤ fut.length
          · rw [Nat.min_eq_left hlf, Nat.add_comm]
            exact hl
          · rw [Nat.min_eq_right (Nat.le_of_not_ge hlf), Nat.add_comm]
            rwa [List.length_cons] at hge
        rw [decide_eq_true hbuy, skiRentalLookahead_project, skiRentalLookahead_costFrom_true,
          Nat.add_zero]
        have hsc : (skiRentalProblem r b).stepCost false u true = b := rfl
        rw [hsc, Nat.min_eq_right hge]

/-- Whenever `b ≤ (l + 1) * r`, `skiRentalLookahead r b l` is `(1, 0)`-competitive (exact
offline optimum). -/
theorem skiRentalLookahead_isCompetitive_one {r b l : ℕ} (hl : b ≤ (l + 1) * r) :
    (skiRentalLookahead r b l).IsCompetitive 1 0 := by
  rw [LookaheadStrategy.isCompetitive_iff]
  intro s₀ hs₀
  have hs0 : s₀ = false := hs₀
  subst hs0
  rw [LookaheadStrategy.isCompetitiveFrom_iff]
  intro reqs offStates hv
  rw [skiRentalLookahead_cost_eq_opt hl, Nat.one_mul, Nat.add_zero]
  exact skiRental_min_le_scheduleCost hv

/-- Upstream `Cslib.DataStructure.Online.SkiRental.breakEven b` embedded as a zero-lookahead
strategy is `(2, 0)`-competitive. -/
theorem skiRental_breakEven_zeroLookahead_isCompetitive (b : ℕ) :
    (ofDetStrategy (Cslib.DataStructure.Online.SkiRental.breakEven b)).IsCompetitive 2 0 :=
  (ofDetStrategy_isCompetitive_iff _ 2 0).mpr
    (Cslib.DataStructure.Online.SkiRental.breakEven_isCompetitive_two b)

/-- Strict separation of lookahead versus pure online computation on ski rental (§3.2,
`main.tex:226`): for `r = 1` and `b ≥ 2`, no zero-lookahead deterministic strategy is
`(1, 0)`-competitive, whereas weak lookahead of size `b - 1` achieves `(1, 0)`-competitiveness. -/
theorem skiRental_lookahead_beats_online {b : ℕ} (hb : 2 ≤ b) :
    (∀ A : LookaheadStrategy (skiRentalProblem 1 b) (zeroLookahead (skiRentalProblem 1 b)),
      ¬ A.IsCompetitive 1 0) ∧
    (skiRentalLookahead 1 b (b - 1)).IsCompetitive 1 0 := by
  refine ⟨fun A hcomp ↦ ?_, skiRentalLookahead_isCompetitive_one (by omega)⟩
  have hdet : (toDetStrategy A).IsCompetitive 1 0 :=
    (toDetStrategy_isCompetitive_iff A 1 0).mpr hcomp
  exact Cslib.DataStructure.Online.SkiRental.not_isCompetitive_one hb (toDetStrategy A) hdet

end SkiRentalLookahead

/-! ### Online graph coloring with lookahead and buffer (§3.8) -/

section OnlineGraphColoring

/-- Subgraph of `G : SimpleGraph (Fin n)` revealed after the first `m` vertices `{0, ..., m - 1}`
have arrived (§3.8, `main.tex:274, 276`). -/
def revealedGraph {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.val < m ∧ v.val < m ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun v h ↦ G.loopless.irrefl v h.2.2⟩

/-- Adjacency characterization for `revealedGraph`. -/
theorem revealedGraph_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} {m : ℕ} {u v : Fin n} :
    (revealedGraph G m).Adj u v ↔ u.val < m ∧ v.val < m ∧ G.Adj u v :=
  Iff.rfl

/-- Agreement of revealed graphs at step `s` implies agreement at every earlier step `m ≤ s`. -/
theorem revealedGraph_eq_of_le {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {m s : ℕ}
    (hms : m ≤ s) (h : revealedGraph G₁ s = revealedGraph G₂ s) :
    revealedGraph G₁ m = revealedGraph G₂ m := by
  ext u v
  have hs := congrFun (congrFun (congrArg SimpleGraph.Adj h) u) v
  simp only [revealedGraph_adj_iff] at hs ⊢
  constructor
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨hu, hv, ?_⟩
    exact (hs.mp ⟨lt_of_lt_of_le hu hms, lt_of_lt_of_le hv hms, hadj⟩).2.2
  · rintro ⟨hu, hv, hadj⟩
    refine ⟨hu, hv, ?_⟩
    exact (hs.mpr ⟨lt_of_lt_of_le hu hms, lt_of_lt_of_le hv hms, hadj⟩).2.2

/-- Revealing `min m n` vertices gives the same graph as revealing `m` vertices on `Fin n`. -/
theorem revealedGraph_min_eq {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    revealedGraph G (min m n) = revealedGraph G m := by
  ext u v
  simp only [revealedGraph_adj_iff]
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  constructor <;> rintro ⟨h1, h2, hadj⟩ <;> exact ⟨by omega, by omega, hadj⟩

/-- An online graph coloring algorithm with lookahead `l` (§3.8, `main.tex:270-276`):
when vertex `t` arrives, the algorithm assigns it a valid color using only the edges induced on
`{0, ..., min(t + l, n - 1)}`. -/
structure OnlineColoringLookahead (l : ℕ) where
  /-- Color assigned to each vertex `t : Fin n` of graph `G`. -/
  color : ∀ (n : ℕ), SimpleGraph (Fin n) → Fin n → ℕ
  /-- Produces a proper vertex coloring of `G`. -/
  valid : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) {u v : Fin n},
    G.Adj u v → color n G u ≠ color n G v
  /-- Causality with lookahead `l`: the color of vertex `t` depends only on `revealedGraph G
  (t.val + l + 1)`. -/
  causal : ∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) (t : Fin n),
    revealedGraph G₁ (t.val + l + 1) = revealedGraph G₂ (t.val + l + 1) →
      color n G₁ t = color n G₂ t

namespace OnlineColoringLookahead

/-- View the output of `A` on `G` as a Mathlib `SimpleGraph.Coloring ℕ`. -/
def toColoring {l n : ℕ} (A : OnlineColoringLookahead l) (G : SimpleGraph (Fin n)) :
    G.Coloring ℕ :=
  SimpleGraph.Coloring.mk (A.color n G) (fun h ↦ A.valid n G h)

/-- Number of distinct colors `A(G)` used by `A` on `G` (§3.8, `main.tex:274`). -/
def numColors {l n : ℕ} (A : OnlineColoringLookahead l) (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.image (A.color n G)).card

/-- Online graph coloring competitiveness `A(G) ≤ c · χ(G)` (§3.8, `main.tex:274`). -/
def IsCompetitive {l : ℕ} (A : OnlineColoringLookahead l) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (A.numColors G : ℝ) ≤ c * ((G.chromaticNumber.toNat : ℕ) : ℝ)

/-- Characterization of `OnlineColoringLookahead.IsCompetitive`. -/
theorem isCompetitive_iff {l : ℕ} {A : OnlineColoringLookahead l} {c : ℝ} :
    A.IsCompetitive c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (A.numColors G : ℝ) ≤ c * ((G.chromaticNumber.toNat : ℕ) : ℝ) :=
  Iff.rfl

/-- Every online coloring algorithm uses at least `χ(G)` colors on every finite graph `G`. -/
theorem chromaticNumber_le_numColors {l n : ℕ} (A : OnlineColoringLookahead l)
    (G : SimpleGraph (Fin n)) :
    G.chromaticNumber ≤ A.numColors G := by
  let S : Finset ℕ := Finset.univ.image (A.color n G)
  have hcol : G.Coloring S :=
    SimpleGraph.Coloring.mk
      (fun v ↦ ⟨A.color n G v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩)
      (fun {u v} hadj hEq ↦ A.valid n G hadj (congrArg Subtype.val hEq))
  have hcolorable : G.Colorable (A.numColors G) := by
    have hcard : Fintype.card S = A.numColors G := Fintype.card_coe S
    have hequiv : S ≃ Fin (A.numColors G) := Fintype.equivFinOfCardEq hcard
    exact ⟨G.recolorOfEquiv hequiv hcol⟩
  exact hcolorable.chromaticNumber_le

/-- Natural-number version: `G.chromaticNumber.toNat ≤ A.numColors G`. -/
theorem chromaticNumber_toNat_le_numColors {l n : ℕ} (A : OnlineColoringLookahead l)
    (G : SimpleGraph (Fin n)) :
    G.chromaticNumber.toNat ≤ A.numColors G := by
  have hle := A.chromaticNumber_le_numColors G
  have hne : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top (A.numColors G)) hle
  have hcast : (G.chromaticNumber.toNat : ℕ∞) ≤ (A.numColors G : ℕ∞) := by
    rwa [ENat.natCast_toNat hne]
  exact Nat.cast_le.mp hcast

end OnlineColoringLookahead

/-- A buffered online graph coloring algorithm with buffer capacity `b` (§3.8, `main.tex:276`):
each vertex `v : Fin n` is irrevocably colored at some 1-based step `commitStep n G v ∈
[v.val + 1, n]` determined causally from the revealed graph at that step, and by the end of every
1-based step `t ∈ [1, n]`, at least `t - b` vertices have been colored. -/
structure BufferedOnlineColoring (b : ℕ) where
  /-- Final color assigned to each vertex `v : Fin n`. -/
  color : ∀ (n : ℕ), SimpleGraph (Fin n) → Fin n → ℕ
  /-- 1-based step `t ∈ [v.val + 1, n]` at which vertex `v` is permanently colored. -/
  commitStep : ∀ (n : ℕ), SimpleGraph (Fin n) → Fin n → ℕ
  /-- Produces a proper vertex coloring of `G`. -/
  valid : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) {u v : Fin n},
    G.Adj u v → color n G u ≠ color n G v
  /-- A vertex cannot be colored before it arrives. -/
  commit_ge_arrival : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
    v.val + 1 ≤ commitStep n G v
  /-- All vertices are colored by the end of step `n`. -/
  commit_le_n : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n),
    commitStep n G v ≤ n
  /-- Buffer invariant (`main.tex:276`): by the end of 1-based step `t ≤ n`, at least `t - b`
  vertices have been colored. -/
  buffer_bound : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℕ),
    t ≤ n → t - b ≤ (Finset.univ.filter fun v : Fin n ↦ commitStep n G v ≤ t).card
  /-- Causality: if two graphs agree on the first `s` revealed vertices and `v` is committed by
  step `s` in `G₁`, then `v` receives the same commit step and color in `G₂`. -/
  causal : ∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) (v : Fin n) (s : ℕ),
    commitStep n G₁ v ≤ s → revealedGraph G₁ s = revealedGraph G₂ s →
      commitStep n G₁ v = commitStep n G₂ v ∧ color n G₁ v = color n G₂ v

/-- Number of distinct colors used by a buffered online coloring algorithm on `G`. -/
def BufferedOnlineColoring.numColors {b n : ℕ} (B : BufferedOnlineColoring b)
    (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.image (B.color n G)).card

/-- Buffer simulation theorem (§3.8, `main.tex:276`): any online graph coloring algorithm with
lookahead `l` is simulated with identical coloring and color count by a buffered online coloring
algorithm with buffer capacity `l`. -/
theorem buffered_simulates_lookahead (l : ℕ) (A : OnlineColoringLookahead l) :
    ∃ B : BufferedOnlineColoring l,
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), B.color n G = A.color n G) ∧
      (∀ (n : ℕ) (G : SimpleGraph (Fin n)), B.numColors G = A.numColors G) := by
  let B : BufferedOnlineColoring l := {
    color := A.color
    commitStep := fun n _ v ↦ min (v.val + l + 1) n
    valid := A.valid
    commit_ge_arrival := fun n _ v ↦ by
      have hv : v.val < n := v.isLt
      exact le_min (by omega) hv
    commit_le_n := fun n _ v ↦ Nat.min_le_right _ _
    buffer_bound := fun n _ t ht ↦ by
      by_cases htn : t = n
      · rw [htn]
        have hall : (Finset.univ.filter fun v : Fin n ↦ min (v.val + l + 1) n ≤ n) =
            Finset.univ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Nat.min_le_right _ _
        rw [hall, Finset.card_univ, Fintype.card_fin]
        omega
      · have hsub : (Finset.univ.filter fun v : Fin n ↦ v.val < t - l) ⊆
            (Finset.univ.filter fun v : Fin n ↦ min (v.val + l + 1) n ≤ t) := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact le_trans (Nat.min_le_left _ _) (by omega)
        have hcard_lt : (Finset.univ.filter fun v : Fin n ↦ v.val < t - l).card = t - l := by
          let emb : Fin (t - l) ↪ Fin n :=
            ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          have heq : (Finset.univ.filter fun v : Fin n ↦ v.val < t - l) =
              Finset.univ.map emb := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hv
              exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
            · rintro ⟨i, rfl⟩
              exact i.isLt
          rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
        rw [← hcard_lt]
        exact Finset.card_le_card hsub
    causal := fun n G₁ G₂ v s hle hrev ↦ by
      refine ⟨rfl, ?_⟩
      have hmin : revealedGraph G₁ (min (v.val + l + 1) n) =
          revealedGraph G₂ (min (v.val + l + 1) n) :=
        revealedGraph_eq_of_le hle hrev
      rw [revealedGraph_min_eq, revealedGraph_min_eq] at hmin
      exact A.causal n G₁ G₂ v hmin
  }
  exact ⟨B, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Helper: first-fit greedy online color at step `t`, picking the smallest `c ∈ {0, ..., t}` not
used by any earlier adjacent vertex `s < t`. -/
private noncomputable def firstFitColor {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  let used : Finset ℕ :=
    ((Finset.range t).attach.filter fun s : { x // x ∈ Finset.range t } ↦
      if hs : s.val < n then
        if ht : t < n then
          @Decidable.decide (G.Adj ⟨s.val, hs⟩ ⟨t, ht⟩) (Classical.propDecidable _)
        else false
      else false).image fun s : { x // x ∈ Finset.range t } ↦
        have : s.val < t := Finset.mem_range.mp s.property
        firstFitColor G s.val
  let avail : Finset ℕ := Finset.range (t + 1) \ used
  if h : avail.Nonempty then avail.min' h else 0
termination_by t

/-- Helper: `avail` in `firstFitColor` is always nonempty by cardinality. -/
private theorem firstFit_avail_nonempty {t : ℕ} (used : Finset ℕ) (hcard : used.card ≤ t) :
    (Finset.range (t + 1) \ used).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hle := Finset.card_le_card hemp
  rw [Finset.card_range] at hle
  omega

/-- Helper: `firstFitColor G` differs on any two adjacent vertices `u < v`. -/
private theorem firstFitColor_ne_of_adj_lt {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n}
    (hlt : u.val < v.val) (hadj : G.Adj u v) :
    firstFitColor G u.val ≠ firstFitColor G v.val := by
  classical
  conv_rhs => rw [firstFitColor]
  set used : Finset ℕ :=
    ((Finset.range v.val).attach.filter fun s : { x // x ∈ Finset.range v.val } ↦
      if hs : s.val < n then
        if ht : v.val < n then
          @Decidable.decide (G.Adj ⟨s.val, hs⟩ ⟨v.val, ht⟩) (Classical.propDecidable _)
        else false
      else false).image fun s ↦ firstFitColor G s.val
  have hcard : used.card ≤ v.val := by
    calc
      used.card ≤ ((Finset.range v.val).attach.filter _).card := Finset.card_image_le
      _ ≤ (Finset.range v.val).attach.card := Finset.card_filter_le _ _
      _ = v.val := by rw [Finset.card_attach, Finset.card_range]
  have hne : (Finset.range (v.val + 1) \ used).Nonempty :=
    firstFit_avail_nonempty used hcard
  simp only [hne, dite_true]
  have hmem_used : firstFitColor G u.val ∈ used := by
    refine Finset.mem_image.mpr ⟨⟨u.val, Finset.mem_range.mpr hlt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, u.isLt, v.isLt, dite_true]
    exact decide_eq_true hadj
  have hnot_used : (Finset.range (v.val + 1) \ used).min' hne ∉ used :=
    (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
  intro heq
  exact hnot_used (heq ▸ hmem_used)

/-- Helper: `firstFitColor G t` depends only on `revealedGraph G (t + 1)`. -/
private theorem firstFitColor_causal {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (t : ℕ)
    (hrev : revealedGraph G₁ (t + 1) = revealedGraph G₂ (t + 1)) :
    firstFitColor G₁ t = firstFitColor G₂ t := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
      conv_lhs => rw [firstFitColor]
      conv_rhs => rw [firstFitColor]
      have hused :
          (((Finset.range t).attach.filter fun s : { x // x ∈ Finset.range t } ↦
            if hs : s.val < n then
              if ht : t < n then
                @Decidable.decide (G₁.Adj ⟨s.val, hs⟩ ⟨t, ht⟩) (Classical.propDecidable _)
              else false
            else false).image fun s ↦ firstFitColor G₁ s.val) =
          (((Finset.range t).attach.filter fun s : { x // x ∈ Finset.range t } ↦
            if hs : s.val < n then
              if ht : t < n then
                @Decidable.decide (G₂.Adj ⟨s.val, hs⟩ ⟨t, ht⟩) (Classical.propDecidable _)
              else false
            else false).image fun s ↦ firstFitColor G₂ s.val) := by
        have hfilt :
            ((Finset.range t).attach.filter fun s : { x // x ∈ Finset.range t } ↦
              if hs : s.val < n then
                if ht : t < n then
                  @Decidable.decide (G₁.Adj ⟨s.val, hs⟩ ⟨t, ht⟩) (Classical.propDecidable _)
                else false
              else false) =
            ((Finset.range t).attach.filter fun s : { x // x ∈ Finset.range t } ↦
              if hs : s.val < n then
                if ht : t < n then
                  @Decidable.decide (G₂.Adj ⟨s.val, hs⟩ ⟨t, ht⟩) (Classical.propDecidable _)
                else false
              else false) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_attach, true_and]
          by_cases hs : s.val < n
          · by_cases ht : t < n
            · simp only [hs, ht, dite_true]
              have hs_lt : s.val < t := Finset.mem_range.mp s.property
              have hadj_iff : G₁.Adj ⟨s.val, hs⟩ ⟨t, ht⟩ ↔ G₂.Adj ⟨s.val, hs⟩ ⟨t, ht⟩ := by
                have hadj := congrFun (congrFun (congrArg SimpleGraph.Adj hrev) ⟨s.val, hs⟩)
                  ⟨t, ht⟩
                simp only [revealedGraph_adj_iff] at hadj
                constructor
                · intro h1
                  exact (hadj.mp ⟨by omega, by omega, h1⟩).2.2
                · intro h2
                  exact (hadj.mpr ⟨by omega, by omega, h2⟩).2.2
              simp [hadj_iff]
            · simp [hs, ht]
          · simp [hs]
        rw [hfilt]
        refine Finset.image_congr fun s _ ↦ ?_
        have hs_lt : s.val < t := Finset.mem_range.mp s.property
        exact ih s.val hs_lt (revealedGraph_eq_of_le (by omega) hrev)
      simp only [hused]

/-- First-Fit (greedy) pure online graph coloring algorithm (`l = 0`), providing a concrete
non-degenerate inhabitant of `OnlineColoringLookahead 0` (§3.8, `main.tex:270-276`). -/
noncomputable def firstFitOnlineColoring : OnlineColoringLookahead 0 where
  color _ G t := firstFitColor G t.val
  valid _ G {u v} hadj := by
    rcases lt_trichotomy u.val v.val with hlt | heq | hgt
    · exact firstFitColor_ne_of_adj_lt G hlt hadj
    · exact absurd (Fin.ext heq) (G.ne_of_adj hadj)
    · exact Ne.symm (firstFitColor_ne_of_adj_lt G hgt hadj.symm)
  causal _ G₁ G₂ t hrev := by
    have hrev' : revealedGraph G₁ (t.val + 1) = revealedGraph G₂ (t.val + 1) := by
      simpa using hrev
    exact firstFitColor_causal G₁ G₂ t.val hrev'

/-- Concrete non-degenerate intended-domain witness for online graph coloring: on the complete
graph `K₃ = ⊤ : SimpleGraph (Fin 3)`, `firstFitOnlineColoring` uses exactly `3` colors matching
`χ(K₃) = 3`. -/
theorem firstFitOnlineColoring_complete3_witness :
    firstFitOnlineColoring.numColors (⊤ : SimpleGraph (Fin 3)) = 3 ∧
    (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3 := by
  have hchi : (⊤ : SimpleGraph (Fin 3)).chromaticNumber = 3 := by
    rw [SimpleGraph.chromaticNumber_top, Fintype.card_fin]
    rfl
  have htoNat : (⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat = 3 := by
    rw [hchi]
    rfl
  have hge : 3 ≤ firstFitOnlineColoring.numColors (⊤ : SimpleGraph (Fin 3)) := by
    have h := firstFitOnlineColoring.chromaticNumber_toNat_le_numColors (⊤ : SimpleGraph (Fin 3))
    rwa [htoNat] at h
  have hle : firstFitOnlineColoring.numColors (⊤ : SimpleGraph (Fin 3)) ≤ 3 := by
    unfold OnlineColoringLookahead.numColors
    calc
      (Finset.univ.image (firstFitOnlineColoring.color 3 (⊤ : SimpleGraph (Fin 3)))).card ≤
          (Finset.univ : Finset (Fin 3)).card := Finset.card_image_le
      _ = 3 := by rw [Finset.card_univ, Fintype.card_fin]
  exact ⟨le_antisymm hle hge, htoNat⟩

end OnlineGraphColoring

end Papers.arxiv_2403_17942

end
