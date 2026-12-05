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

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Papers.arxiv_2404_12913.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3.2: Branch-and-Bound Framework (Algorithm 2) and Soundness Analysis

Formalizes Algorithm 2 (`\label{Algo:BB}`, `main.tex:180-220`) of Dildar Ali, Suman Banerjee, and
Yamuna Prasad, *Influential Billboard Slot Selection under Zonal Influence Constraint*
(`arXiv:2404.12913`):

* `branchAndBound`: Algorithm 2 (`Algo:BB`, `main.tex:184-220`), parameterized by a bound estimator
  `est`, accuracy parameter `θ`, and `checkFeasible : Bool` (supporting both the literal pseudocode
  `checkFeasible := false` and the feasibility-gated variant `checkFeasible := true`), terminating
  structurally on the exact potential `∑ nd ∈ heap, 3 ^ nd.unexplored.length`.
* `IsSoundSubtreeUpperBound`, `IsMonotoneSubtreeUpperBound`, `submodularUpperBound`,
  `branchAndBound_approx_of_sound`, `branchAndBound_submodular_approx`: positive structural
  soundness theorem proving that whenever the estimator provides a sound monotone subtree upper
  bound (such as `submodularUpperBound`, certified via
  `Cslib.Algorithms.Lean.Submodular.IsSubmodular`), feasibility-gated Algorithm 2 returns a
  feasible solution `S` with `θ * P.optInfluence ≤ P.influence S`.
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators Cslib.Algorithms.Lean.Submodular

/-! ### Branch-and-Bound Data Structures and Heap Potential -/

/-- Output `(P^c, L^a, U^a)` of a branch-and-bound estimator on a search node. -/
@[ext]
structure BoundEstimate (Slot : Type*) where
  /-- Candidate slot allocation `P^c`. -/
  lowerSet : Finset Slot
  /-- Lower bound estimate `L^a`. -/
  lowerBound : ℝ
  /-- Upper bound estimate `U^a`. -/
  upperBound : ℝ

/-- A search-tree node `(P, P_bar, U)` stored in the max-heap `H` of Algorithm 2 (`Algo:BB`). -/
@[ext]
structure BBNode (Slot : Type*) where
  /-- Committed included slots `P`. -/
  included : Finset Slot
  /-- Remaining unexplored slots `P_bar`. -/
  unexplored : List Slot
  /-- Upper bound `U` used as the max-heap priority key. -/
  upperBound : ℝ

/-- Loop state of Algorithm 2 (`Algo:BB`, `main.tex:190-217`). -/
@[ext]
structure BBState (Slot : Type*) where
  /-- Priority queue (max-heap) `H` of active branch-and-bound nodes. -/
  heap : List (BBNode Slot)
  /-- Best candidate slot set `P_hat` found so far. -/
  bestSet : Finset Slot
  /-- Best lower bound `L_G` found so far. -/
  bestLower : ℝ
  /-- Current global upper bound `U_G` (`none` represents `+∞` at initialization). -/
  globalUpper : Option ℝ
  /-- Whether at least one incumbent has been recorded (used for feasibility-gated runs). -/
  hasIncumbent : Bool

/-- Exact termination potential `∑ nd ∈ h, 3 ^ nd.unexplored.length` of a B&B heap. -/
def heapPotential {Slot : Type*} (h : List (BBNode Slot)) : ℕ :=
  (h.map fun nd ↦ 3 ^ nd.unexplored.length).sum

@[simp]
theorem heapPotential_nil {Slot : Type*} : heapPotential ([] : List (BBNode Slot)) = 0 := by rfl

@[simp]
theorem heapPotential_cons {Slot : Type*} (nd : BBNode Slot) (h : List (BBNode Slot)) :
    heapPotential (nd :: h) = 3 ^ nd.unexplored.length + heapPotential h := by rfl

private theorem popMaxAux_spec {Slot : Type*} :
    ∀ (l : List (BBNode Slot)) (cur : BBNode Slot) (acc : List (BBNode Slot)),
      let res := l.foldl
        (fun (p : BBNode Slot × List (BBNode Slot)) nd ↦
          if p.1.upperBound < nd.upperBound then (nd, p.1 :: p.2) else (p.1, nd :: p.2))
        (cur, acc)
      (res.1 = cur ∨ res.1 ∈ l) ∧
      (∀ nd ∈ res.2, nd = cur ∨ nd ∈ acc ∨ nd ∈ l) ∧
      (∀ nd ∈ l, nd.upperBound ≤ res.1.upperBound) ∧
      cur.upperBound ≤ res.1.upperBound ∧
      (∀ nd, (nd = cur ∨ nd ∈ acc ∨ nd ∈ l) → nd = res.1 ∨ nd ∈ res.2) ∧
      3 ^ res.1.unexplored.length + heapPotential res.2 =
        3 ^ cur.unexplored.length + heapPotential acc + heapPotential l
  | [], cur, acc => by
    simp only [List.foldl_nil, List.not_mem_nil, or_false, heapPotential_nil, add_zero]
    exact ⟨trivial, fun _ h ↦ Or.inr h, fun _ h ↦ h.elim, le_rfl, fun _ h ↦ h, trivial⟩
  | x :: xs, cur, acc => by
    simp only [List.foldl_cons]
    split_ifs with hlt
    · have ih := popMaxAux_spec xs x (cur :: acc)
      dsimp only at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases h1 with h1 | hmem
        · rw [h1]; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · intro nd hnd
        rcases h2 nd hnd with rfl | hacc | hxs
        · exact Or.inr (Or.inr (List.mem_cons_self ..))
        · rcases List.mem_cons.1 hacc with rfl | hacc'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hacc')
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hxs))
      · intro nd hnd
        rcases List.mem_cons.1 hnd with rfl | hxs
        · exact h4
        · exact h3 nd hxs
      · exact (le_of_lt hlt).trans h4
      · intro nd hnd
        apply h5
        rcases hnd with rfl | hacc | hxs
        · exact Or.inr (Or.inl (List.mem_cons_self ..))
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hacc))
        · rcases List.mem_cons.1 hxs with rfl | hxs'
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hxs')
      · simp only [heapPotential_cons] at h6 ⊢
        omega
    · have ih := popMaxAux_spec xs cur (x :: acc)
      dsimp only at ih ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases h1 with h1 | hmem
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ hmem)
      · intro nd hnd
        rcases h2 nd hnd with rfl | hacc | hxs
        · exact Or.inl rfl
        · rcases List.mem_cons.1 hacc with rfl | hacc'
          · exact Or.inr (Or.inr (List.mem_cons_self ..))
          · exact Or.inr (Or.inl hacc')
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hxs))
      · intro nd hnd
        rcases List.mem_cons.1 hnd with rfl | hxs
        · exact (le_of_not_gt hlt).trans h4
        · exact h3 nd hxs
      · exact h4
      · intro nd hnd
        apply h5
        rcases hnd with rfl | hacc | hxs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ hacc))
        · rcases List.mem_cons.1 hxs with rfl | hxs'
          · exact Or.inr (Or.inl (List.mem_cons_self ..))
          · exact Or.inr (Or.inr hxs')
      · simp only [heapPotential_cons] at h6 ⊢
        omega

/-- Extract a node with maximum `upperBound` from a nonempty heap `h` (`main.tex:195`). -/
noncomputable def popMaxNode {Slot : Type*} :
    (h : List (BBNode Slot)) → h ≠ [] → BBNode Slot × List (BBNode Slot)
  | [], hne => absurd rfl hne
  | nd :: rest, _ =>
    rest.foldl
      (fun (p : BBNode Slot × List (BBNode Slot)) x ↦
        if p.1.upperBound < x.upperBound then (x, p.1 :: p.2) else (p.1, x :: p.2))
      (nd, [])

theorem popMaxNode_singleton {Slot : Type*} (nd : BBNode Slot) :
    popMaxNode [nd] (by simp) = (nd, []) := by rfl

theorem popMaxNode_mem {Slot : Type*} {h : List (BBNode Slot)} (hne : h ≠ []) :
    (popMaxNode h hne).1 ∈ h := by
  cases h with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have hspec := (popMaxAux_spec rest nd []).1
    rcases hspec with h1 | h2
    · rw [popMaxNode, h1]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h2

theorem popMaxNode_rest_subset {Slot : Type*} {h : List (BBNode Slot)} (hne : h ≠ [])
    {x : BBNode Slot} (hx : x ∈ (popMaxNode h hne).2) : x ∈ h := by
  cases h with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have hspec := (popMaxAux_spec rest nd []).2.1 x hx
    rcases hspec with rfl | hnil | hrest
    · exact List.mem_cons_self ..
    · exact (List.not_mem_nil hnil).elim
    · exact List.mem_cons_of_mem _ hrest

theorem popMaxNode_le {Slot : Type*} {h : List (BBNode Slot)} (hne : h ≠ [])
    {x : BBNode Slot} (hx : x ∈ h) : x.upperBound ≤ (popMaxNode h hne).1.upperBound := by
  cases h with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have hspec := popMaxAux_spec rest nd []
    rcases List.mem_cons.1 hx with rfl | hrest
    · exact hspec.2.2.2.1
    · exact hspec.2.2.1 x hrest

theorem popMaxNode_mem_or_eq {Slot : Type*} {h : List (BBNode Slot)} (hne : h ≠ [])
    {x : BBNode Slot} (hx : x ∈ h) :
    x = (popMaxNode h hne).1 ∨ x ∈ (popMaxNode h hne).2 := by
  cases h with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have hspec := (popMaxAux_spec rest nd []).2.2.2.2.1 x
    rcases List.mem_cons.1 hx with rfl | hrest
    · exact hspec (Or.inl rfl)
    · exact hspec (Or.inr (Or.inr hrest))

theorem popMaxNode_potential {Slot : Type*} {h : List (BBNode Slot)} (hne : h ≠ []) :
    3 ^ (popMaxNode h hne).1.unexplored.length + heapPotential (popMaxNode h hne).2 =
      heapPotential h := by
  cases h with
  | nil => exact absurd rfl hne
  | cons nd rest =>
    have hspec := (popMaxAux_spec rest nd []).2.2.2.2.2
    simpa [popMaxNode, heapPotential_cons] using hspec

/-- Push a child branch node `nd` onto `st.heap` if `nd.upperBound > L_G` (or no incumbent has yet
been recorded when `checkFeasible = true`), matching `main.tex:206-208, 213-215`. -/
noncomputable def pushIfPromising {Slot : Type*} (checkFeasible : Bool) (st : BBState Slot)
    (nd : BBNode Slot) : BBState Slot :=
  if (checkFeasible ∧ ¬ st.hasIncumbent) ∨ st.bestLower < nd.upperBound then
    { st with heap := nd :: st.heap }
  else st

theorem pushIfPromising_eq {Slot : Type*} (checkFeasible : Bool) (st : BBState Slot)
    (nd : BBNode Slot) :
    pushIfPromising checkFeasible st nd =
      if (checkFeasible ∧ ¬ st.hasIncumbent) ∨ st.bestLower < nd.upperBound then
        { st with heap := nd :: st.heap }
      else st := by
  rfl

theorem pushIfPromising_potential_le {Slot : Type*} (checkFeasible : Bool) (st : BBState Slot)
    (nd : BBNode Slot) :
    heapPotential (pushIfPromising checkFeasible st nd).heap ≤
      heapPotential st.heap + 3 ^ nd.unexplored.length := by
  classical
  unfold pushIfPromising
  split_ifs
  · simp [heapPotential_cons]; omega
  · exact Nat.le_add_right _ _

/-! ### Algorithm 2: Branch and Bound (`\label{Algo:BB}`, `main.tex:184-220`) -/

section BranchAndBoundAlg

variable {Slot Traj Zone : Type*} [Fintype Slot] [Fintype Traj] [Fintype Zone]
  [DecidableEq Slot] [DecidableEq Zone]

omit [DecidableEq Slot] in
/-- Update incumbent `(bestSet, bestLower)` with candidate `(candSet, candVal)`
(`main.tex:203-205, 210-212`). When `checkFeasible = true`, only feasible candidates are accepted
and `bestLower` is set to the true influence `P.influence candSet`. -/
noncomputable def updateIncumbent (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (st : BBState Slot) (candSet : Finset Slot) (candVal : ℝ) :
    BBState Slot := by
  classical
  exact if checkFeasible then
    if P.IsFeasible candSet then
      if ¬ st.hasIncumbent ∨ st.bestLower < P.influence candSet then
        { st with
          bestSet := candSet
          bestLower := P.influence candSet
          hasIncumbent := true }
      else st
    else st
  else
    if st.bestLower < candVal then
      { st with
        bestSet := candSet
        bestLower := candVal
        hasIncumbent := true }
    else st

omit [DecidableEq Slot] in
theorem updateIncumbent_false_eq (P : ZonalBillboardProblem Slot Traj Zone)
    (st : BBState Slot) (candSet : Finset Slot) (candVal : ℝ) :
    updateIncumbent P false st candSet candVal =
      if st.bestLower < candVal then
        { st with bestSet := candSet, bestLower := candVal, hasIncumbent := true }
      else st := by
  classical
  simp [updateIncumbent]

omit [DecidableEq Slot] in
theorem updateIncumbent_true_eq (P : ZonalBillboardProblem Slot Traj Zone)
    (st : BBState Slot) (candSet : Finset Slot) (candVal : ℝ) :
    updateIncumbent P true st candSet candVal =
      @ite _ (P.IsFeasible candSet) (Classical.propDecidable _)
        (if ¬ st.hasIncumbent ∨ st.bestLower < P.influence candSet then
          { st with bestSet := candSet, bestLower := P.influence candSet, hasIncumbent := true }
        else st)
        st := by
  classical
  unfold updateIncumbent
  simp only [↓reduceIte]

omit [DecidableEq Slot] in
theorem updateIncumbent_heap (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (st : BBState Slot) (candSet : Finset Slot) (candVal : ℝ) :
    (updateIncumbent P checkFeasible st candSet candVal).heap = st.heap := by
  classical
  unfold updateIncumbent
  split_ifs <;> rfl

/-- Inner `for each b ∈ P_bar` branching loop of Algorithm 2 (`Algo:BB`, `main.tex:197-216`). -/
noncomputable def expandUnexplored (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (incl : Finset Slot) : List Slot → BBState Slot → BBState Slot
  | [], st => st
  | b :: rest, st =>
    if P.totalCost incl + P.cost b ≤ P.budget then
      let Pa := insert b incl
      let estA := est Pa rest
      let st1 := updateIncumbent P checkFeasible st estA.lowerSet estA.lowerBound
      let st2 := pushIfPromising checkFeasible st1 ⟨Pa, rest, estA.upperBound⟩
      let estB := est incl rest
      let st3 := updateIncumbent P checkFeasible st2 estB.lowerSet estB.lowerBound
      let st4 := pushIfPromising checkFeasible st3 ⟨incl, rest, estB.upperBound⟩
      expandUnexplored P checkFeasible est incl rest st4
    else
      expandUnexplored P checkFeasible est incl rest st

@[simp]
theorem expandUnexplored_nil (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (est : Finset Slot → List Slot → BoundEstimate Slot)
    (incl : Finset Slot) (st : BBState Slot) :
    expandUnexplored P checkFeasible est incl [] st = st := by rfl

theorem expandUnexplored_cons (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (est : Finset Slot → List Slot → BoundEstimate Slot)
    (incl : Finset Slot) (b : Slot) (rest : List Slot) (st : BBState Slot) :
    expandUnexplored P checkFeasible est incl (b :: rest) st =
      if P.totalCost incl + P.cost b ≤ P.budget then
        let Pa := insert b incl
        let estA := est Pa rest
        let st1 := updateIncumbent P checkFeasible st estA.lowerSet estA.lowerBound
        let st2 := pushIfPromising checkFeasible st1 ⟨Pa, rest, estA.upperBound⟩
        let estB := est incl rest
        let st3 := updateIncumbent P checkFeasible st2 estB.lowerSet estB.lowerBound
        let st4 := pushIfPromising checkFeasible st3 ⟨incl, rest, estB.upperBound⟩
        expandUnexplored P checkFeasible est incl rest st4
      else
        expandUnexplored P checkFeasible est incl rest st := by rfl

private theorem expandUnexplored_potential_le (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (est : Finset Slot → List Slot → BoundEstimate Slot)
    (incl : Finset Slot) :
    ∀ (rem : List Slot) (st : BBState Slot),
      heapPotential (expandUnexplored P checkFeasible est incl rem st).heap + 1 ≤
        heapPotential st.heap + 3 ^ rem.length
  | [], st => by simp
  | b :: rest, st => by
    rw [expandUnexplored_cons]
    have hpow : 3 ^ (b :: rest).length = 3 * 3 ^ rest.length := by
      simp [List.length_cons, pow_succ]
      ring
    split_ifs
    · dsimp only
      set Pa := insert b incl
      set estA := est Pa rest
      set st1 := updateIncumbent P checkFeasible st estA.lowerSet estA.lowerBound
      set st2 := pushIfPromising checkFeasible st1 ⟨Pa, rest, estA.upperBound⟩
      set estB := est incl rest
      set st3 := updateIncumbent P checkFeasible st2 estB.lowerSet estB.lowerBound
      set st4 := pushIfPromising checkFeasible st3 ⟨incl, rest, estB.upperBound⟩
      have h1 : heapPotential st1.heap = heapPotential st.heap := by
        simp [st1, updateIncumbent_heap]
      have h2 : heapPotential st2.heap ≤ heapPotential st1.heap + 3 ^ rest.length :=
        pushIfPromising_potential_le checkFeasible st1 ⟨Pa, rest, estA.upperBound⟩
      have h3 : heapPotential st3.heap = heapPotential st2.heap := by
        simp [st3, updateIncumbent_heap]
      have h4 : heapPotential st4.heap ≤ heapPotential st3.heap + 3 ^ rest.length :=
        pushIfPromising_potential_le checkFeasible st3 ⟨incl, rest, estB.upperBound⟩
      have ih := expandUnexplored_potential_le P checkFeasible est incl rest st4
      change heapPotential (expandUnexplored P checkFeasible est incl rest st4).heap + 1 ≤ _
      omega
    · have ih := expandUnexplored_potential_le P checkFeasible est incl rest st
      have hpos : 0 ≤ 3 ^ rest.length := Nat.zero_le _
      omega

/-- Main `while` loop of Algorithm 2 (`Algo:BB`, `main.tex:194-216`), terminating structurally on
`heapPotential st.heap`. -/
noncomputable def branchAndBoundLoop (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (st : BBState Slot) : BBState Slot := by
  classical
  exact if hne : st.heap ≠ [] then
    if (checkFeasible = true ∧ st.hasIncumbent = false) ∨
        st.globalUpper.elim True (fun u ↦ st.bestLower < θ * u) then
      let popped := popMaxNode st.heap hne
      let top := popped.1
      let restHeap := popped.2
      let st0 : BBState Slot := { st with heap := restHeap, globalUpper := some top.upperBound }
      let st1 :=
        if checkFeasible then updateIncumbent P true st0 top.included (P.influence top.included)
        else st0
      let stNext := expandUnexplored P checkFeasible est top.included top.unexplored st1
      branchAndBoundLoop P checkFeasible θ est stNext
    else st
  else st
termination_by heapPotential st.heap
decreasing_by
  have hpot := popMaxNode_potential hne
  have hexp := expandUnexplored_potential_le P checkFeasible est top.included top.unexplored st1
  dsimp only [stNext, st1, st0, top, restHeap, popped] at hexp ⊢
  split_ifs at hexp ⊢
  · rw [updateIncumbent_heap] at hexp
    dsimp only at hexp
    omega
  · dsimp only at hexp
    omega

/-- **Algorithm 2 (`Algo:BB`, `main.tex:184-220`)**: Branch-and-Bound allocation algorithm for
IBSSP, initialized with root node `(∅, slots, U_root)`, `L_G = 0`, `U_G = +∞`. -/
noncomputable def branchAndBound (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (slots : List Slot) : Finset Slot :=
  let rootEst := est ∅ slots
  let initState : BBState Slot :=
    { heap := [⟨∅, slots, rootEst.upperBound⟩]
      bestSet := ∅
      bestLower := 0
      globalUpper := none
      hasIncumbent := false }
  (branchAndBoundLoop P checkFeasible θ est initState).bestSet

theorem branchAndBound_eq (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (slots : List Slot) :
    branchAndBound P checkFeasible θ est slots =
      (branchAndBoundLoop P checkFeasible θ est
        { heap := [⟨∅, slots, (est ∅ slots).upperBound⟩]
          bestSet := ∅
          bestLower := 0
          globalUpper := none
          hasIncumbent := false }).bestSet := by rfl

theorem branchAndBoundLoop_nil (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (st : BBState Slot) (hnil : st.heap = []) :
    branchAndBoundLoop P checkFeasible θ est st = st := by
  classical
  rw [branchAndBoundLoop]
  simp [hnil]

theorem branchAndBoundLoop_step (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (st : BBState Slot) (hne : st.heap ≠ [])
    (hcont : (checkFeasible = true ∧ st.hasIncumbent = false) ∨
      st.globalUpper.elim True (fun u ↦ st.bestLower < θ * u)) :
    branchAndBoundLoop P checkFeasible θ est st =
      let popped := popMaxNode st.heap hne
      let top := popped.1
      let st0 : BBState Slot := { st with heap := popped.2, globalUpper := some top.upperBound }
      let st1 :=
        if checkFeasible then updateIncumbent P true st0 top.included (P.influence top.included)
        else st0
      branchAndBoundLoop P checkFeasible θ est
        (expandUnexplored P checkFeasible est top.included top.unexplored st1) := by
  classical
  rw [branchAndBoundLoop, dite_eq_left hne, ite_eq_left hcont]

theorem branchAndBoundLoop_stop (P : ZonalBillboardProblem Slot Traj Zone)
    (checkFeasible : Bool) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (st : BBState Slot)
    (hstop : ¬ ((checkFeasible = true ∧ st.hasIncumbent = false) ∨
      st.globalUpper.elim True (fun u ↦ st.bestLower < θ * u))) :
    branchAndBoundLoop P checkFeasible θ est st = st := by
  classical
  rw [branchAndBoundLoop]
  by_cases hne : st.heap ≠ []
  · rw [dite_eq_left hne, ite_eq_right hstop]
  · rw [dite_eq_right hne]

/-! ### Invariant Lemma: Irrevocable Incumbent When All Remaining Branches Are Infeasible -/

theorem expandUnexplored_const_of_infeasible
    (P : ZonalBillboardProblem Slot Traj Zone)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (allowed : Finset Slot)
    (hinfeas : ∀ S : Finset Slot, S ⊆ allowed → ¬ P.IsFeasible S)
    (hest_sub : ∀ incl rem, (est incl rem).lowerSet ⊆ incl ∪ rem.toFinset)
    (incl : Finset Slot) :
    ∀ (rem : List Slot) (st : BBState Slot),
      incl ∪ rem.toFinset ⊆ allowed →
      (∀ nd ∈ st.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed) →
      let st' := expandUnexplored P true est incl rem st
      st'.bestSet = st.bestSet ∧
      st'.bestLower = st.bestLower ∧
      st'.hasIncumbent = st.hasIncumbent ∧
      (∀ nd ∈ st'.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed)
  | [], st, _, hheap => ⟨rfl, rfl, rfl, hheap⟩
  | b :: rest, st, hsub, hheap => by
    have hrest_sub : incl ∪ rest.toFinset ⊆ allowed := by
      intro x hx
      apply hsub
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢
      rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hPa_sub : insert b incl ∪ rest.toFinset ⊆ allowed := by
      intro x hx
      apply hsub
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
      rcases hx with (rfl | h) | h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [expandUnexplored_cons]
    split_ifs
    · set Pa := insert b incl
      set estA := est Pa rest
      have hnotA : ¬ P.IsFeasible estA.lowerSet :=
        hinfeas _ ((hest_sub Pa rest).trans hPa_sub)
      have hst1 : updateIncumbent P true st estA.lowerSet estA.lowerBound = st := by
        rw [updateIncumbent_true_eq, ite_eq_right hnotA]
      set st2 := pushIfPromising true st ⟨Pa, rest, estA.upperBound⟩
      have hst2_fields : st2.bestSet = st.bestSet ∧ st2.bestLower = st.bestLower ∧
          st2.hasIncumbent = st.hasIncumbent := by
        dsimp only [st2]; rw [pushIfPromising_eq]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
      have hst2_heap : ∀ nd ∈ st2.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed := by
        intro nd hnd
        dsimp only [st2] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hmem
          · exact hPa_sub
          · exact hheap nd hmem
        · exact hheap nd hnd
      set estB := est incl rest
      have hnotB : ¬ P.IsFeasible estB.lowerSet :=
        hinfeas _ ((hest_sub incl rest).trans hrest_sub)
      have hst3 : updateIncumbent P true st2 estB.lowerSet estB.lowerBound = st2 := by
        rw [updateIncumbent_true_eq, ite_eq_right hnotB]
      set st4 := pushIfPromising true st2 ⟨incl, rest, estB.upperBound⟩
      have hst4_fields : st4.bestSet = st.bestSet ∧ st4.bestLower = st.bestLower ∧
          st4.hasIncumbent = st.hasIncumbent := by
        dsimp only [st4]; rw [pushIfPromising_eq]; split_ifs <;> exact hst2_fields
      have hst4_heap : ∀ nd ∈ st4.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed := by
        intro nd hnd
        dsimp only [st4] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hmem
          · exact hrest_sub
          · exact hst2_heap nd hmem
        · exact hst2_heap nd hnd
      dsimp only
      rw [hst1]
      change (let st3 := updateIncumbent P true st2 estB.lowerSet estB.lowerBound;
        let st4' := pushIfPromising true st3 ⟨incl, rest, estB.upperBound⟩;
        let st' := expandUnexplored P true est incl rest st4';
        st'.bestSet = st.bestSet ∧ st'.bestLower = st.bestLower ∧
        st'.hasIncumbent = st.hasIncumbent ∧
        ∀ nd ∈ st'.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed)
      dsimp only
      rw [hst3]
      have ih := expandUnexplored_const_of_infeasible P est allowed hinfeas hest_sub incl rest
        st4 hrest_sub hst4_heap
      exact ⟨ih.1.trans hst4_fields.1, ih.2.1.trans hst4_fields.2.1,
        ih.2.2.1.trans hst4_fields.2.2, ih.2.2.2⟩
    · exact expandUnexplored_const_of_infeasible P est allowed hinfeas hest_sub incl rest
        st hrest_sub hheap

/-- If every node currently in `st.heap` spans only subsets of `allowed` and every subset of
`allowed` is infeasible, then feasibility-gated `branchAndBoundLoop` never changes `st.bestSet`. -/
theorem branchAndBoundLoop_bestSet_const_of_infeasible_heap
    (P : ZonalBillboardProblem Slot Traj Zone) (θ : ℝ)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (allowed : Finset Slot)
    (hinfeas : ∀ S : Finset Slot, S ⊆ allowed → ¬ P.IsFeasible S)
    (hest_sub : ∀ incl rem, (est incl rem).lowerSet ⊆ incl ∪ rem.toFinset)
    (st : BBState Slot)
    (hheap : ∀ nd ∈ st.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed) :
    (branchAndBoundLoop P true θ est st).bestSet = st.bestSet := by
  classical
  have hmain : ∀ n : ℕ, ∀ st : BBState Slot, heapPotential st.heap = n →
      (∀ nd ∈ st.heap, nd.included ∪ nd.unexplored.toFinset ⊆ allowed) →
      (branchAndBoundLoop P true θ est st).bestSet = st.bestSet := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro st hpot hheap
      by_cases hne : st.heap ≠ []
      · by_cases hcont : (true = true ∧ st.hasIncumbent = false) ∨
            st.globalUpper.elim True (fun u ↦ st.bestLower < θ * u)
        · rw [branchAndBoundLoop_step P true θ est st hne hcont]
          dsimp only
          set popped := popMaxNode st.heap hne
          set top := popped.1
          have htop_sub : top.included ∪ top.unexplored.toFinset ⊆ allowed :=
            hheap top (popMaxNode_mem hne)
          have hrest_sub : ∀ nd ∈ popped.2, nd.included ∪ nd.unexplored.toFinset ⊆ allowed :=
            fun nd hnd ↦ hheap nd (popMaxNode_rest_subset hne hnd)
          have hnot_top : ¬ P.IsFeasible top.included :=
            hinfeas _ (Finset.subset_union_left.trans htop_sub)
          set st0 : BBState Slot := { st with heap := popped.2, globalUpper := some top.upperBound }
          have hst1 : updateIncumbent P true st0 top.included (P.influence top.included) = st0 := by
            rw [updateIncumbent_true_eq, ite_eq_right hnot_top]
          simp only [↓reduceIte, hst1]
          set stNext := expandUnexplored P true est top.included top.unexplored st0
          have hexp_inv := expandUnexplored_const_of_infeasible P est allowed hinfeas hest_sub
            top.included top.unexplored st0 htop_sub hrest_sub
          have hlt : heapPotential stNext.heap < n := by
            have hp := popMaxNode_potential hne
            have he := expandUnexplored_potential_le P true est top.included top.unexplored st0
            dsimp only [stNext, st0, top, popped] at he ⊢
            omega
          rw [ih (heapPotential stNext.heap) hlt stNext rfl hexp_inv.2.2.2]
          exact hexp_inv.1
        · rw [branchAndBoundLoop, dite_eq_left hne, ite_eq_right hcont]
      · push Not at hne
        rw [branchAndBoundLoop_nil P true θ est st hne]
  exact hmain (heapPotential st.heap) st rfl hheap

/-! ### Sound Subtree Upper Bounds and Positive B&B Approximation Theorem -/

/-- A bound estimator `est` gives a **sound subtree upper bound** for `P` if for every node
`(incl, rem)` and every feasible subset `S` covered by `(incl, rem)` (`incl ⊆ S ⊆ incl ∪ rem`),
`P.influence S ≤ (est incl rem).upperBound`. -/
def IsSoundSubtreeUpperBound (P : ZonalBillboardProblem Slot Traj Zone)
    (est : Finset Slot → List Slot → BoundEstimate Slot) : Prop :=
  ∀ (incl : Finset Slot) (rem : List Slot) (S : Finset Slot),
    P.IsFeasible S → incl ⊆ S → S ⊆ incl ∪ rem.toFinset →
      P.influence S ≤ (est incl rem).upperBound

theorem isSoundSubtreeUpperBound_iff (P : ZonalBillboardProblem Slot Traj Zone)
    (est : Finset Slot → List Slot → BoundEstimate Slot) :
    IsSoundSubtreeUpperBound P est ↔
      ∀ (incl : Finset Slot) (rem : List Slot) (S : Finset Slot),
        P.IsFeasible S → incl ⊆ S → S ⊆ incl ∪ rem.toFinset →
          P.influence S ≤ (est incl rem).upperBound := by rfl

omit [DecidableEq Zone] in
/-- A bound estimator `est` is **monotone down the search tree** if popping any element `b` from
`rem` never increases the upper bound on either child branch `(insert b incl, rest)` or
`(incl, rest)`. -/
def IsMonotoneSubtreeUpperBound (P : ZonalBillboardProblem Slot Traj Zone)
    (est : Finset Slot → List Slot → BoundEstimate Slot) : Prop :=
  ∀ (incl : Finset Slot) (b : Slot) (rest : List Slot),
    (est incl rest).upperBound ≤ (est incl (b :: rest)).upperBound ∧
    (P.totalCost incl + P.cost b ≤ P.budget →
      (est (insert b incl) rest).upperBound ≤ (est incl (b :: rest)).upperBound)

omit [DecidableEq Zone] in
/-- Maximum marginal-gain-to-cost ratio among unexplored slots not already in `incl`. -/
noncomputable def submodularMaxDensity (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) (rem : List Slot) : ℝ :=
  rem.foldl
    (fun acc s ↦ max acc (if s ∈ incl then 0 else
      marginalGain P.influence incl s / (P.cost s : ℝ)))
    0

omit [DecidableEq Zone] in
private theorem submodularMaxDensity_foldl_ge (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) :
    ∀ (rem : List Slot) (init : ℝ),
      init ≤ rem.foldl
        (fun acc s ↦ max acc (if s ∈ incl then 0 else
          marginalGain P.influence incl s / (P.cost s : ℝ))) init ∧
      ∀ s ∈ rem, s ∉ incl →
        marginalGain P.influence incl s / (P.cost s : ℝ) ≤
          rem.foldl
            (fun acc s ↦ max acc (if s ∈ incl then 0 else
              marginalGain P.influence incl s / (P.cost s : ℝ))) init
  | [], init => ⟨le_rfl, fun _ h _ ↦ by simp at h⟩
  | a :: as, init => by
    simp only [List.foldl_cons]
    have ih := submodularMaxDensity_foldl_ge P incl as
      (max init (if a ∈ incl then 0 else marginalGain P.influence incl a / (P.cost a : ℝ)))
    refine ⟨(le_max_left _ _).trans ih.1, fun s hs hnot ↦ ?_⟩
    rcases List.mem_cons.1 hs with rfl | hmem
    · rw [ite_eq_right hnot] at ih ⊢
      exact (le_max_right _ _).trans ih.1
    · exact ih.2 s hmem hnot

omit [DecidableEq Zone] in
private theorem submodularMaxDensity_foldl_le_of_nonneg (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) {B : ℝ} (hB0 : 0 ≤ B) :
    ∀ (rem : List Slot) (init : ℝ),
      init ≤ B →
      (∀ s ∈ rem, s ∉ incl → marginalGain P.influence incl s / (P.cost s : ℝ) ≤ B) →
      rem.foldl
        (fun acc s ↦ max acc (if s ∈ incl then 0 else
          marginalGain P.influence incl s / (P.cost s : ℝ))) init ≤ B
  | [], init, hinit, _ => hinit
  | a :: as, init, hinit, hrem => by
    simp only [List.foldl_cons]
    apply submodularMaxDensity_foldl_le_of_nonneg P incl hB0 as
    · apply max_le hinit
      split_ifs with ha
      · exact hB0
      · exact hrem a (List.mem_cons_self ..) ha
    · intro s hs hnot
      exact hrem s (List.mem_cons_of_mem _ hs) hnot

omit [DecidableEq Zone] in
theorem submodularMaxDensity_nonneg (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) (rem : List Slot) :
    0 ≤ submodularMaxDensity P incl rem :=
  (submodularMaxDensity_foldl_ge P incl rem 0).1

omit [DecidableEq Zone] in
theorem le_submodularMaxDensity (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) {rem : List Slot} {s : Slot} (hs : s ∈ rem) (hnot : s ∉ incl) :
    marginalGain P.influence incl s / (P.cost s : ℝ) ≤ submodularMaxDensity P incl rem :=
  (submodularMaxDensity_foldl_ge P incl rem 0).2 s hs hnot

omit [DecidableEq Zone] in
/-- **Sound Submodular Subtree Upper Bound**:
`U(incl, rem) = I(incl) + (B - C(incl)) * max_{s ∈ rem \ incl} (I(incl ∪ {s}) - I(incl)) / C(s)`
(or `I(incl)` if `C(incl) > B`). -/
noncomputable def submodularUpperBound (P : ZonalBillboardProblem Slot Traj Zone)
    (incl : Finset Slot) (rem : List Slot) : BoundEstimate Slot where
  lowerSet := incl
  lowerBound := P.influence incl
  upperBound :=
    if P.totalCost incl ≤ P.budget then
      P.influence incl + ((P.budget - P.totalCost incl : ℕ) : ℝ) * submodularMaxDensity P incl rem
    else P.influence incl

/-- `submodularUpperBound` is a sound subtree upper bound (proved via
`Cslib.Algorithms.Lean.Submodular.IsSubmodular.sub_le_sum_marginalGain_of_monotone`). -/
theorem submodularUpperBound_isSound (P : ZonalBillboardProblem Slot Traj Zone) :
    IsSoundSubtreeUpperBound P (submodularUpperBound P) := by
  intro incl rem S hS hincl hsub
  have hcostS : P.totalCost S ≤ P.budget := (ZonalBillboardProblem.isFeasible_iff P S).1 hS |>.1
  have hcostIncl : P.totalCost incl ≤ P.budget := (P.totalCost_mono hincl).trans hcostS
  dsimp only [submodularUpperBound]
  rw [ite_eq_left hcostIncl]
  have hsubmod : P.influence S - P.influence incl ≤
      ∑ s ∈ S \ incl, marginalGain P.influence incl s :=
    P.influence_isSubmodular.sub_le_sum_marginalGain_of_monotone P.influence_monotone incl S
  set D := submodularMaxDensity P incl rem
  have hD0 : 0 ≤ D := submodularMaxDensity_nonneg P incl rem
  have hsum_le : ∑ s ∈ S \ incl, marginalGain P.influence incl s ≤
      D * (P.totalCost (S \ incl) : ℝ) := by
    rw [P.totalCost_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs ↦ ?_
    rw [Finset.mem_sdiff] at hs
    have hs_rem : s ∈ rem := by
      have hm := hsub hs.1
      rw [Finset.mem_union, List.mem_toFinset] at hm
      exact hm.resolve_left hs.2
    have hcost_pos : (0 : ℝ) < (P.cost s : ℝ) := by exact_mod_cast P.cost_pos s
    have hd := le_submodularMaxDensity P incl hs_rem hs.2
    have hmul := (div_le_iff₀ hcost_pos).1 hd
    linarith
  have hcost_sdiff : P.totalCost (S \ incl) ≤ P.budget - P.totalCost incl := by
    have hdisj : Disjoint incl (S \ incl) := Finset.disjoint_sdiff
    have hunion : incl ∪ (S \ incl) = S := Finset.union_sdiff_of_subset hincl
    have hadd : P.totalCost incl + P.totalCost (S \ incl) = P.totalCost S := by
      rw [P.totalCost_eq_sum, P.totalCost_eq_sum, P.totalCost_eq_sum,
        ← Finset.sum_union hdisj, hunion]
    omega
  have hcast_le : (P.totalCost (S \ incl) : ℝ) ≤ ((P.budget - P.totalCost incl : ℕ) : ℝ) := by
    exact_mod_cast hcost_sdiff
  have hprod_le : D * (P.totalCost (S \ incl) : ℝ) ≤
      ((P.budget - P.totalCost incl : ℕ) : ℝ) * D := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hcast_le hD0
  linarith

omit [DecidableEq Zone] in
/-- `submodularUpperBound` is monotone down the search tree (proved via
`Cslib.Algorithms.Lean.Submodular.IsSubmodular.marginalGain_le_of_monotone`). -/
theorem submodularUpperBound_isMonotone (P : ZonalBillboardProblem Slot Traj Zone) :
    IsMonotoneSubtreeUpperBound P (submodularUpperBound P) := by
  intro incl b rest
  set Dpar := submodularMaxDensity P incl (b :: rest)
  have hDpar0 : 0 ≤ Dpar := submodularMaxDensity_nonneg P incl (b :: rest)
  have hD_tail : submodularMaxDensity P incl rest ≤ Dpar :=
    submodularMaxDensity_foldl_le_of_nonneg P incl hDpar0 rest 0 hDpar0 fun s hs hnot ↦
      le_submodularMaxDensity P incl (List.mem_cons_of_mem b hs) hnot
  constructor
  · dsimp only [submodularUpperBound]
    split_ifs
    · have hrem0 : (0 : ℝ) ≤ ((P.budget - P.totalCost incl : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hD_tail hrem0
      linarith
    · exact le_rfl
  · intro hfit
    have hincl_le : P.totalCost incl ≤ P.budget := by omega
    have hPa_le : P.totalCost (insert b incl) ≤ P.budget := by
      by_cases hb : b ∈ incl
      · rw [Finset.insert_eq_of_mem hb]; exact hincl_le
      · rw [P.totalCost_insert hb]; omega
    dsimp only [submodularUpperBound]
    rw [ite_eq_left hPa_le, ite_eq_left hincl_le]
    have hD_child : submodularMaxDensity P (insert b incl) rest ≤ Dpar := by
      apply submodularMaxDensity_foldl_le_of_nonneg P (insert b incl) hDpar0 rest 0 hDpar0
      intro s hs hnot
      have hnot_incl : s ∉ incl := fun h ↦ hnot (Finset.mem_insert_of_mem h)
      have hdim : marginalGain P.influence (insert b incl) s ≤ marginalGain P.influence incl s :=
        P.influence_isSubmodular.marginalGain_le_of_monotone P.influence_monotone s
          (Finset.subset_insert b incl)
      have hcost_pos : (0 : ℝ) < (P.cost s : ℝ) := by exact_mod_cast P.cost_pos s
      exact (div_le_div_of_nonneg_right hdim (le_of_lt hcost_pos)).trans
        (le_submodularMaxDensity P incl (List.mem_cons_of_mem b hs) hnot_incl)
    by_cases hb : b ∈ incl
    · rw [Finset.insert_eq_of_mem hb]
      have hrem0 : (0 : ℝ) ≤ ((P.budget - P.totalCost incl : ℕ) : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hD_tail hrem0
      linarith
    · have hcost_pos : (0 : ℝ) < (P.cost b : ℝ) := by exact_mod_cast P.cost_pos b
      have hb_gain : P.influence (insert b incl) - P.influence incl ≤ (P.cost b : ℝ) * Dpar := by
        have hd := le_submodularMaxDensity P incl (rem := b :: rest) (List.mem_cons_self ..) hb
        have hmul := (div_le_iff₀ hcost_pos).1 hd
        rw [marginalGain] at hmul
        linarith
      have hcost_ins : P.totalCost (insert b incl) = P.cost b + P.totalCost incl :=
        P.totalCost_insert hb
      have hnat_eq : (P.budget - P.totalCost (insert b incl)) + P.cost b =
          P.budget - P.totalCost incl := by omega
      have hcast_eq : ((P.budget - P.totalCost (insert b incl) : ℕ) : ℝ) + (P.cost b : ℝ) =
          ((P.budget - P.totalCost incl : ℕ) : ℝ) := by exact_mod_cast hnat_eq
      have hrem0 : (0 : ℝ) ≤ ((P.budget - P.totalCost (insert b incl) : ℕ) : ℝ) := by positivity
      have h1 : ((P.budget - P.totalCost (insert b incl) : ℕ) : ℝ) *
          submodularMaxDensity P (insert b incl) rest ≤
          ((P.budget - P.totalCost (insert b incl) : ℕ) : ℝ) * Dpar :=
        mul_le_mul_of_nonneg_left hD_child hrem0
      nlinarith

private def BBInv (P : ZonalBillboardProblem Slot Traj Zone)
    (est : Finset Slot → List Slot → BoundEstimate Slot)
    (Sstar : Finset Slot) (st : BBState Slot) : Prop :=
  (st.hasIncumbent = true → P.IsFeasible st.bestSet ∧ st.bestLower = P.influence st.bestSet) ∧
  (∀ u : ℝ, st.globalUpper = some u → ∀ nd ∈ st.heap, nd.upperBound ≤ u) ∧
  (∀ nd ∈ st.heap, nd.upperBound = (est nd.included nd.unexplored).upperBound) ∧
  ((st.hasIncumbent = true ∧ P.influence Sstar ≤ st.bestLower) ∨
    ∃ nd ∈ st.heap, nd.included ⊆ Sstar ∧ Sstar ⊆ nd.included ∪ nd.unexplored.toFinset ∧
      P.influence Sstar ≤ nd.upperBound)

omit [DecidableEq Slot] in
private theorem updateIncumbent_true_preserves_basics
    {P : ZonalBillboardProblem Slot Traj Zone}
    {st : BBState Slot} (hinc : st.hasIncumbent = true →
      P.IsFeasible st.bestSet ∧ st.bestLower = P.influence st.bestSet)
    (candSet : Finset Slot) (candVal : ℝ) :
    let st' := updateIncumbent P true st candSet candVal
    (st'.hasIncumbent = true → P.IsFeasible st'.bestSet ∧ st'.bestLower = P.influence st'.bestSet) ∧
    (st.hasIncumbent = true → st'.hasIncumbent = true ∧ st.bestLower ≤ st'.bestLower) ∧
    (P.IsFeasible candSet → st'.hasIncumbent = true ∧ P.influence candSet ≤ st'.bestLower) ∧
    st'.heap = st.heap ∧ st'.globalUpper = st.globalUpper := by
  classical
  dsimp only
  rw [updateIncumbent_true_eq]
  split_ifs with hfeas hupd
  · refine ⟨fun _ ↦ ⟨hfeas, rfl⟩, fun h ↦ ⟨rfl, ?_⟩, fun _ ↦ ⟨rfl, le_rfl⟩, rfl, rfl⟩
    rcases hupd with hno | hlt
    · exact absurd h hno
    · exact le_of_lt hlt
  · push Not at hupd
    refine ⟨hinc, fun h ↦ ⟨h, le_rfl⟩, fun _ ↦ ⟨hupd.1, hupd.2⟩, rfl, rfl⟩
  · refine ⟨hinc, fun h ↦ ⟨h, le_rfl⟩, fun hc ↦ absurd hc hfeas, rfl, rfl⟩

private theorem expandUnexplored_preserves_inv
    {P : ZonalBillboardProblem Slot Traj Zone}
    {est : Finset Slot → List Slot → BoundEstimate Slot}
    (hsound : IsSoundSubtreeUpperBound P est)
    (hmono : IsMonotoneSubtreeUpperBound P est)
    {Sstar : Finset Slot} (hSstar : P.IsFeasible Sstar)
    (incl : Finset Slot) (u : ℝ) :
    ∀ (rem : List Slot) (st : BBState Slot),
      (est incl rem).upperBound ≤ u →
      st.globalUpper = some u →
      (st.hasIncumbent = true → P.IsFeasible st.bestSet ∧ st.bestLower = P.influence st.bestSet) →
      (∀ nd ∈ st.heap, nd.upperBound ≤ u) →
      (∀ nd ∈ st.heap, nd.upperBound = (est nd.included nd.unexplored).upperBound) →
      ((st.hasIncumbent = true ∧ P.influence Sstar ≤ st.bestLower) ∨
        (∃ nd ∈ st.heap, nd.included ⊆ Sstar ∧ Sstar ⊆ nd.included ∪ nd.unexplored.toFinset ∧
          P.influence Sstar ≤ nd.upperBound) ∨
        (incl ⊆ Sstar ∧ Sstar ⊆ incl ∪ rem.toFinset ∧ incl ≠ Sstar)) →
      BBInv P est Sstar (expandUnexplored P true est incl rem st)
  | [], st, _, hgu, hinc, hub, hnd_eq, hcov => by
    rw [expandUnexplored_nil]
    refine ⟨hinc, fun u' hu' ↦ by rw [hgu] at hu'; cases hu'; exact hub, hnd_eq, ?_⟩
    rcases hcov with h1 | h2 | ⟨hincl, hsub, hne⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso
      apply hne
      apply Finset.Subset.antisymm hincl
      simpa using hsub
  | b :: rest, st, hbound, hgu, hinc, hub, hnd_eq, hcov => by
    have htail_le : (est incl rest).upperBound ≤ u :=
      (hmono incl b rest).1.trans hbound
    rw [expandUnexplored_cons]
    split_ifs with hfit
    · set Pa := insert b incl
      set estA := est Pa rest
      set st1 := updateIncumbent P true st estA.lowerSet estA.lowerBound
      have h1 := updateIncumbent_true_preserves_basics hinc estA.lowerSet estA.lowerBound
      set ndA : BBNode Slot := ⟨Pa, rest, estA.upperBound⟩
      set st2 := pushIfPromising true st1 ndA
      have hndA_le : ndA.upperBound ≤ u := ((hmono incl b rest).2 hfit).trans hbound
      have h2_inc : st2.hasIncumbent = true →
          P.IsFeasible st2.bestSet ∧ st2.bestLower = P.influence st2.bestSet := by
        dsimp only [st2]; rw [pushIfPromising_eq]; split_ifs <;> exact h1.1
      have h2_gu : st2.globalUpper = some u := by
        dsimp only [st2]; rw [pushIfPromising_eq]; split_ifs <;> exact h1.2.2.2.2.trans hgu
      have h2_ub : ∀ nd ∈ st2.heap, nd.upperBound ≤ u := by
        intro nd hnd
        dsimp only [st2] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hm
          · exact hndA_le
          · exact hub nd (h1.2.2.2.1 ▸ hm)
        · exact hub nd (h1.2.2.2.1 ▸ hnd)
      have h2_eq : ∀ nd ∈ st2.heap, nd.upperBound = (est nd.included nd.unexplored).upperBound := by
        intro nd hnd
        dsimp only [st2] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hm
          · rfl
          · exact hnd_eq nd (h1.2.2.2.1 ▸ hm)
        · exact hnd_eq nd (h1.2.2.2.1 ▸ hnd)
      have h2_mono_inc : st1.hasIncumbent = true →
          st2.hasIncumbent = true ∧ st1.bestLower ≤ st2.bestLower := by
        intro h; dsimp only [st2]; rw [pushIfPromising_eq]; split_ifs <;> exact ⟨h, le_rfl⟩
      have h2_heap_sub : ∀ nd ∈ st1.heap, nd ∈ st2.heap := by
        intro nd hnd; dsimp only [st2]; rw [pushIfPromising_eq]
        split_ifs
        · exact List.mem_cons_of_mem _ hnd
        · exact hnd
      set estB := est incl rest
      set st3 := updateIncumbent P true st2 estB.lowerSet estB.lowerBound
      have h3 := updateIncumbent_true_preserves_basics h2_inc estB.lowerSet estB.lowerBound
      set ndB : BBNode Slot := ⟨incl, rest, estB.upperBound⟩
      set st4 := pushIfPromising true st3 ndB
      have h4_inc : st4.hasIncumbent = true →
          P.IsFeasible st4.bestSet ∧ st4.bestLower = P.influence st4.bestSet := by
        dsimp only [st4]; rw [pushIfPromising_eq]; split_ifs <;> exact h3.1
      have h4_gu : st4.globalUpper = some u := by
        dsimp only [st4]; rw [pushIfPromising_eq]; split_ifs <;> exact h3.2.2.2.2.trans h2_gu
      have h4_ub : ∀ nd ∈ st4.heap, nd.upperBound ≤ u := by
        intro nd hnd
        dsimp only [st4] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hm
          · exact htail_le
          · exact h2_ub nd (h3.2.2.2.1 ▸ hm)
        · exact h2_ub nd (h3.2.2.2.1 ▸ hnd)
      have h4_eq : ∀ nd ∈ st4.heap, nd.upperBound = (est nd.included nd.unexplored).upperBound := by
        intro nd hnd
        dsimp only [st4] at hnd; rw [pushIfPromising_eq] at hnd
        split_ifs at hnd
        · rcases List.mem_cons.1 hnd with rfl | hm
          · rfl
          · exact h2_eq nd (h3.2.2.2.1 ▸ hm)
        · exact h2_eq nd (h3.2.2.2.1 ▸ hnd)
      have h4_mono_inc : st2.hasIncumbent = true →
          st4.hasIncumbent = true ∧ st2.bestLower ≤ st4.bestLower := by
        intro h
        obtain ⟨h3a, h3b⟩ := h3.2.1 h
        dsimp only [st4]; rw [pushIfPromising_eq]; split_ifs <;> exact ⟨h3a, h3b⟩
      have h4_heap_sub : ∀ nd ∈ st2.heap, nd ∈ st4.heap := by
        intro nd hnd
        have h3m : nd ∈ st3.heap := h3.2.2.2.1.symm ▸ hnd
        dsimp only [st4]; rw [pushIfPromising_eq]
        split_ifs
        · exact List.mem_cons_of_mem _ h3m
        · exact h3m
      apply expandUnexplored_preserves_inv hsound hmono hSstar incl u rest st4
        htail_le h4_gu h4_inc h4_ub h4_eq
      rcases hcov with ⟨hhi, hle⟩ | ⟨nd, hnd, h1n, h2n, h3n⟩ | ⟨hincl, hsub, hne⟩
      · obtain ⟨h1a, h1b⟩ := h1.2.1 hhi
        obtain ⟨h2a, h2b⟩ := h2_mono_inc h1a
        obtain ⟨h4a, h4b⟩ := h4_mono_inc h2a
        exact Or.inl ⟨h4a, by linarith⟩
      · exact Or.inr (Or.inl ⟨nd, h4_heap_sub nd (h2_heap_sub nd (h1.2.2.2.1.symm ▸ hnd)),
          h1n, h2n, h3n⟩)
      · by_cases hbS : b ∈ Sstar ∧ b ∉ incl
        · have hPa_sub : Pa ⊆ Sstar := Finset.insert_subset hbS.1 hincl
          have hS_sub : Sstar ⊆ Pa ∪ rest.toFinset := by
            intro x hx
            have hm := hsub hx
            simp only [Pa, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
              List.mem_cons] at hm ⊢
            rcases hm with h | rfl | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h
          have hinf_le : P.influence Sstar ≤ ndA.upperBound :=
            hsound Pa rest Sstar hSstar hPa_sub hS_sub
          by_cases hpush : (true = true ∧ ¬ st1.hasIncumbent = true) ∨
              st1.bestLower < ndA.upperBound
          · have hndA_in : ndA ∈ st2.heap := by
              dsimp only [st2]; rw [pushIfPromising_eq, ite_eq_left (by simpa using hpush)]
              exact List.mem_cons_self ..
            exact Or.inr (Or.inl ⟨ndA, h4_heap_sub ndA hndA_in, hPa_sub, hS_sub, hinf_le⟩)
          · push Not at hpush
            have hst1_hi : st1.hasIncumbent = true := by
              have := hpush.1 rfl
              cases h : st1.hasIncumbent <;> simp_all
            obtain ⟨h2a, h2b⟩ := h2_mono_inc hst1_hi
            obtain ⟨h4a, h4b⟩ := h4_mono_inc h2a
            exact Or.inl ⟨h4a, by linarith [hpush.2]⟩
        · have hS_sub : Sstar ⊆ incl ∪ rest.toFinset := by
            intro x hx
            have hm := hsub hx
            simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hm ⊢
            rcases hm with h | rfl | h
            · exact Or.inl h
            · by_cases hbi : x ∈ incl
              · exact Or.inl hbi
              · exact absurd ⟨hx, hbi⟩ hbS
            · exact Or.inr h
          exact Or.inr (Or.inr ⟨hincl, hS_sub, hne⟩)
    · apply expandUnexplored_preserves_inv hsound hmono hSstar incl u rest st
        htail_le hgu hinc hub hnd_eq
      rcases hcov with h1 | h2 | ⟨hincl, hsub, hne⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · have hS_sub : Sstar ⊆ incl ∪ rest.toFinset := by
          intro x hx
          have hm := hsub hx
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hm ⊢
          rcases hm with h | rfl | h
          · exact Or.inl h
          · by_cases hbi : x ∈ incl
            · exact Or.inl hbi
            · exfalso
              have hins_sub : insert x incl ⊆ Sstar := Finset.insert_subset hx hincl
              have hcost_le : P.totalCost (insert x incl) ≤ P.budget :=
                (P.totalCost_mono hins_sub).trans
                  ((ZonalBillboardProblem.isFeasible_iff P Sstar).1 hSstar).1
              rw [P.totalCost_insert hbi] at hcost_le
              omega
          · exact Or.inr h
        exact Or.inr (Or.inr ⟨hincl, hS_sub, hne⟩)

/-- **Positive Soundness Theorem for the Branch-and-Bound Framework (Algorithm 2)**:
if `est` is a sound, monotone subtree upper bound (such as `submodularUpperBound`), `θ ∈ (0, 1]`,
`slots` covers all billboard slots, and `P` is feasible, then feasibility-gated Algorithm 2
returns a feasible allocation `S` achieving `θ * P.optInfluence ≤ P.influence S`. -/
theorem branchAndBound_approx_of_sound (P : ZonalBillboardProblem Slot Traj Zone)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {est : Finset Slot → List Slot → BoundEstimate Slot}
    (hsound : IsSoundSubtreeUpperBound P est)
    (hmono : IsMonotoneSubtreeUpperBound P est)
    {slots : List Slot} (hall : ∀ s : Slot, s ∈ slots)
    (hfeas : P.HasFeasible) :
    let S := branchAndBound P true θ est slots
    P.IsFeasible S ∧ θ * P.optInfluence ≤ P.influence S := by
  classical
  obtain ⟨Sstar, hSstar_feas, hSstar_opt⟩ := P.exists_isFeasible_eq_optInfluence hfeas
  have hloop : ∀ n : ℕ, ∀ st : BBState Slot, heapPotential st.heap = n →
      BBInv P est Sstar st →
      let fin := branchAndBoundLoop P true θ est st
      P.IsFeasible fin.bestSet ∧ θ * P.influence Sstar ≤ P.influence fin.bestSet := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro st hpot hinv
      obtain ⟨hinc, hub, hnd_eq, hcov⟩ := hinv
      by_cases hne : st.heap ≠ []
      · by_cases hcont : (true = true ∧ st.hasIncumbent = false) ∨
            st.globalUpper.elim True (fun u ↦ st.bestLower < θ * u)
        · rw [branchAndBoundLoop_step P true θ est st hne hcont]
          dsimp only
          set popped := popMaxNode st.heap hne
          set top := popped.1
          set st0 : BBState Slot := { st with heap := popped.2, globalUpper := some top.upperBound }
          set st1 := updateIncumbent P true st0 top.included (P.influence top.included)
          have hst1 := updateIncumbent_true_preserves_basics (st := st0) hinc top.included
            (P.influence top.included)
          have hst1_heap : st1.heap = popped.2 := hst1.2.2.2.1
          have hrest_ub : ∀ nd ∈ st1.heap, nd.upperBound ≤ top.upperBound := fun nd hnd ↦
            popMaxNode_le hne (popMaxNode_rest_subset hne (hst1_heap ▸ hnd))
          have hrest_eq : ∀ nd ∈ st1.heap,
              nd.upperBound = (est nd.included nd.unexplored).upperBound := fun nd hnd ↦
            hnd_eq nd (popMaxNode_rest_subset hne (hst1_heap ▸ hnd))
          have htop_eq : (est top.included top.unexplored).upperBound ≤ top.upperBound :=
            le_of_eq (hnd_eq top (popMaxNode_mem hne)).symm
          have hcov1 : (st1.hasIncumbent = true ∧ P.influence Sstar ≤ st1.bestLower) ∨
              (∃ nd ∈ st1.heap, nd.included ⊆ Sstar ∧ Sstar ⊆ nd.included ∪ nd.unexplored.toFinset ∧
                P.influence Sstar ≤ nd.upperBound) ∨
              (top.included ⊆ Sstar ∧ Sstar ⊆ top.included ∪ top.unexplored.toFinset ∧
                top.included ≠ Sstar) := by
            rcases hcov with ⟨hhi, hle⟩ | ⟨nd, hnd, h1n, h2n, h3n⟩
            · obtain ⟨ha, hb⟩ := hst1.2.1 hhi
              exact Or.inl ⟨ha, hle.trans hb⟩
            · rcases popMaxNode_mem_or_eq hne hnd with rfl | hrest
              · by_cases heq : top.included = Sstar
                · obtain ⟨ha, hb⟩ := hst1.2.2.1 (heq.symm ▸ hSstar_feas)
                  exact Or.inl ⟨ha, by rw [← heq]; exact hb⟩
                · exact Or.inr (Or.inr ⟨h1n, h2n, heq⟩)
              · exact Or.inr (Or.inl ⟨nd, hst1_heap.symm ▸ hrest, h1n, h2n, h3n⟩)
          set stNext := expandUnexplored P true est top.included top.unexplored st1
          have hinvNext : BBInv P est Sstar stNext :=
            expandUnexplored_preserves_inv hsound hmono hSstar_feas top.included top.upperBound
              top.unexplored st1 htop_eq hst1.2.2.2.2 hst1.1 hrest_ub hrest_eq hcov1
          have hlt : heapPotential stNext.heap < n := by
            have hp := popMaxNode_potential hne
            have he := expandUnexplored_potential_le P true est top.included top.unexplored st1
            have hst1_pot : heapPotential st1.heap = heapPotential popped.2 :=
              congrArg heapPotential hst1.2.2.2.1
            dsimp only [stNext, top, popped] at hp he hst1_pot ⊢
            omega
          simp only [↓reduceIte]
          exact ih (heapPotential stNext.heap) hlt stNext rfl hinvNext
        · rw [branchAndBoundLoop, dite_eq_left hne, ite_eq_right hcont]
          dsimp only
          push Not at hcont
          have hhi : st.hasIncumbent = true := by
            have := hcont.1 rfl
            cases h : st.hasIncumbent <;> simp_all
          obtain ⟨hbf, hbl⟩ := hinc hhi
          refine ⟨hbf, ?_⟩
          cases hgu : st.globalUpper with
          | none =>
            simp [hgu] at hcont
          | some u =>
            have hge : θ * u ≤ st.bestLower := by
              have h2 := hcont.2
              simp only [hgu, Option.elim_some] at h2
              exact le_of_not_gt h2
            rcases hcov with ⟨-, hle⟩ | ⟨nd, hnd, -, -, hnd_ge⟩
            · have hnonneg : 0 ≤ P.influence Sstar := P.influence_nonneg Sstar
              rw [← hbl]
              nlinarith
            · have hnd_u : nd.upperBound ≤ u := hub u hgu nd hnd
              rw [← hbl]
              nlinarith
      · push Not at hne
        rw [branchAndBoundLoop_nil P true θ est st hne]
        dsimp only
        rcases hcov with ⟨hhi, hle⟩ | ⟨nd, hnd, -⟩
        · obtain ⟨hbf, hbl⟩ := hinc hhi
          have hnonneg : 0 ≤ P.influence Sstar := P.influence_nonneg Sstar
          exact ⟨hbf, by rw [← hbl]; nlinarith⟩
        · simp [hne] at hnd
  let initState : BBState Slot :=
    { heap := [⟨∅, slots, (est ∅ slots).upperBound⟩]
      bestSet := ∅
      bestLower := 0
      globalUpper := none
      hasIncumbent := false }
  have hinit_inv : BBInv P est Sstar initState := by
    refine ⟨fun h ↦ by simp [initState] at h, fun u hu ↦ by simp [initState] at hu, ?_, ?_⟩
    · intro nd hnd
      simp only [initState, List.mem_singleton] at hnd
      subst hnd; rfl
    · right
      refine ⟨⟨∅, slots, (est ∅ slots).upperBound⟩, List.mem_cons_self ..,
        Finset.empty_subset _, ?_, ?_⟩
      · intro s _; simp [hall s]
      · exact hsound ∅ slots Sstar hSstar_feas (Finset.empty_subset _) (fun s _ ↦ by simp [hall s])
  have hres := hloop (heapPotential initState.heap) initState rfl hinit_inv
  rw [branchAndBound_eq, ← hSstar_opt]
  exact hres

/-- Corollary: a sound monotone subtree upper bound also achieves the weaker paper approximation
factor `(θ / 2) * (1 - 1/e - ε)` for all `θ ∈ (0, 1]` and `ε ∈ (0, 1 - 1/e)`. -/
theorem branchAndBound_approx_of_sound_paper_factor (P : ZonalBillboardProblem Slot Traj Zone)
    {θ ε : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hε0 : 0 < ε)
    {est : Finset Slot → List Slot → BoundEstimate Slot}
    (hsound : IsSoundSubtreeUpperBound P est)
    (hmono : IsMonotoneSubtreeUpperBound P est)
    {slots : List Slot} (hall : ∀ s : Slot, s ∈ slots)
    (hfeas : P.HasFeasible) :
    let S := branchAndBound P true θ est slots
    P.IsFeasible S ∧ (θ / 2) * (1 - Real.exp (-1) - ε) * P.optInfluence ≤ P.influence S := by
  have h := branchAndBound_approx_of_sound P hθ0 hθ1 hsound hmono hall hfeas
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  have hopt0 : 0 ≤ P.optInfluence := (P.influence_nonneg _).trans (P.influence_le_optInfluence h.1)
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hfac : (θ / 2) * (1 - Real.exp (-1) - ε) ≤ θ := by nlinarith
  exact (mul_le_mul_of_nonneg_right hfac hopt0).trans h.2

/-- Specialization of `branchAndBound_approx_of_sound` to `submodularUpperBound`. -/
theorem branchAndBound_submodular_approx (P : ZonalBillboardProblem Slot Traj Zone)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {slots : List Slot} (hall : ∀ s : Slot, s ∈ slots)
    (hfeas : P.HasFeasible) :
    let S := branchAndBound P true θ (submodularUpperBound P) slots
    P.IsFeasible S ∧ θ * P.optInfluence ≤ P.influence S :=
  branchAndBound_approx_of_sound P hθ0 hθ1
    (submodularUpperBound_isSound P) (submodularUpperBound_isMonotone P) hall hfeas

end BranchAndBoundAlg

end Papers.arxiv_2404_12913

end
