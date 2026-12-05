module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxiao Li, Charlie Liu, Jonathan Chung,
   Zhengyang Lu, Piyush Jha, Vijay Ganesh, "A Reinforcement Learning based Reset Policy for CDCL
   SAT Solvers", arXiv:2404.03753, https://arxiv.org/abs/2404.03753. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03753.CDCLCore
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CDCL Solver with VSIDS Branching, Restarts, Full Resets, and Partial Resets

Formalizes the VSIDS variable ordering, traditional restarts, full resets (Definition,
`main.tex:139-141`), `k`-partial resets (Definition, `main.tex:143-145, 224`), single-window and
multi-window CDCL execution, soundness, resolution simulation, and the bounded-width clause
learning cap `(2 * N + 1) ^ k`.

## Main definitions

* `Papers.arxiv_2404_03753.SolverState`, `Papers.arxiv_2404_03753.varOrder`,
  `Papers.arxiv_2404_03753.pickBranchVar`: CDCL state and VSIDS branching order.
* `Papers.arxiv_2404_03753.applyRestart`, `Papers.arxiv_2404_03753.applyFullReset`,
  `Papers.arxiv_2404_03753.applyPartialReset`, `Papers.arxiv_2404_03753.ResetPolicy`:
  traditional restart, full reset, and `k`-partial reset policies.
* `Papers.arxiv_2404_03753.runWindow`, `Papers.arxiv_2404_03753.runSolver`,
  `Papers.arxiv_2404_03753.solverTrace`: CDCL execution and step-by-step trace.

## Main results

* `Papers.arxiv_2404_03753.fullReset_eq_zeroActivity_randomTie`: randomized-score full reset
  induces the same branching order as zeroing activities with random tie-breaking (`main.tex:240`).
* `Papers.arxiv_2404_03753.partialReset_preserves_topK`,
  `Papers.arxiv_2404_03753.partialReset_zero`,
  `Papers.arxiv_2404_03753.partialReset_ge_card`: exact properties of `k`-partial resets.
* `Papers.arxiv_2404_03753.runSolver_unsat_refutableInSize`: CDCL resolution simulation theorem.
* `Papers.arxiv_2404_03753.depthLeConflictCount_le`: at most `(2 * N + 1) ^ k` conflicts at
  decision depth `≤ k` along any execution.
-/

public section

namespace Papers.arxiv_2404_03753

open Cslib.Logic.PL

section VSIDSAndResets

variable {N : ℕ}

private theorem idxOf_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  have hj : l.idxOf l[i] < l.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
  have heq : l[l.idxOf l[i]] = l[i] := List.getElem_idxOf hj
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

/-- Lexicographic VSIDS preference relation: `u` precedes `v` iff `act u > act v`, or
`act u = act v` and `tie u ≤ tie v`. -/
def varLe (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) (u v : Fin N) : Prop :=
  act v < act u ∨ (act u = act v ∧ tie u ≤ tie v)

/-- Characterization of `varLe`. -/
theorem varLe_iff {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)} {u v : Fin N} :
    varLe act tie u v ↔ act v < act u ∨ (act u = act v ∧ tie u ≤ tie v) := Iff.rfl

/-- `varLe` is total. -/
theorem varLe_total (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    ∀ u v : Fin N, varLe act tie u v ∨ varLe act tie v u := by
  intro u v
  rcases lt_trichotomy (act v) (act u) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (tie u) (tie v) with hle | hle
    · exact Or.inl (Or.inr ⟨h.symm, hle⟩)
    · exact Or.inr (Or.inr ⟨h, hle⟩)
  · exact Or.inr (Or.inl h)

/-- `varLe` is transitive. -/
theorem varLe_trans (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    ∀ u v w : Fin N, varLe act tie u v → varLe act tie v w → varLe act tie u w := by
  intro u v w huv hvw
  rcases huv with h1 | ⟨heq1, ht1⟩
  · rcases hvw with h2 | ⟨heq2, _⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inl (heq2 ▸ h1)
  · rcases hvw with h2 | ⟨heq2, ht2⟩
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, le_trans ht1 ht2⟩

/-- `varLe` is antisymmetric. -/
theorem varLe_antisymm (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    ∀ u v : Fin N, varLe act tie u v → varLe act tie v u → u = v := by
  intro u v huv hvu
  rcases huv with h1 | ⟨heq1, ht1⟩
  · rcases hvu with h2 | ⟨heq2, _⟩
    · exact absurd (lt_trans h1 h2) (lt_irrefl _)
    · exact absurd (heq2 ▸ h1) (lt_irrefl _)
  · rcases hvu with h2 | ⟨_, ht2⟩
    · exact absurd (heq1 ▸ h2) (lt_irrefl _)
    · exact tie.injective (le_antisymm ht1 ht2)

/-- Complete ranking of all variables `Fin N` by descending VSIDS activity `act`, breaking ties by
ascending `tie`. -/
noncomputable def varOrder (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) : List (Fin N) := by
  classical
  have : IsTrans (Fin N) (varLe act tie) := ⟨varLe_trans act tie⟩
  have : Std.Antisymm (varLe act tie) := ⟨varLe_antisymm act tie⟩
  have : Std.Total (varLe act tie) := ⟨varLe_total act tie⟩
  exact (Finset.univ : Finset (Fin N)).sort (varLe act tie)

/-- `varOrder` has no duplicate variables. -/
theorem varOrder_nodup (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    (varOrder act tie).Nodup := by
  classical
  unfold varOrder
  have : IsTrans (Fin N) (varLe act tie) := ⟨varLe_trans act tie⟩
  have : Std.Antisymm (varLe act tie) := ⟨varLe_antisymm act tie⟩
  have : Std.Total (varLe act tie) := ⟨varLe_total act tie⟩
  exact Finset.sort_nodup (r := varLe act tie) _

/-- Every variable of `Fin N` belongs to `varOrder`. -/
theorem mem_varOrder (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) (v : Fin N) :
    v ∈ varOrder act tie := by
  classical
  unfold varOrder
  have : IsTrans (Fin N) (varLe act tie) := ⟨varLe_trans act tie⟩
  have : Std.Antisymm (varLe act tie) := ⟨varLe_antisymm act tie⟩
  have : Std.Total (varLe act tie) := ⟨varLe_total act tie⟩
  simp [Finset.mem_sort]

/-- Length of `varOrder` is `N`. -/
theorem length_varOrder (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    (varOrder act tie).length = N := by
  classical
  unfold varOrder
  have : IsTrans (Fin N) (varLe act tie) := ⟨varLe_trans act tie⟩
  have : Std.Antisymm (varLe act tie) := ⟨varLe_antisymm act tie⟩
  have : Std.Total (varLe act tie) := ⟨varLe_total act tie⟩
  simp [Finset.length_sort]

/-- `varOrder` is pairwise sorted by `varLe`. -/
theorem pairwise_varOrder (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N)) :
    (varOrder act tie).Pairwise (varLe act tie) := by
  classical
  unfold varOrder
  have : IsTrans (Fin N) (varLe act tie) := ⟨varLe_trans act tie⟩
  have : Std.Antisymm (varLe act tie) := ⟨varLe_antisymm act tie⟩
  have : Std.Total (varLe act tie) := ⟨varLe_total act tie⟩
  exact Finset.pairwise_sort (Finset.univ : Finset (Fin N)) (varLe act tie)

/-- Any duplicate-free list containing all of `Fin N` that is pairwise sorted by `varLe act tie`
equals `varOrder act tie`. -/
theorem varOrder_eq_of_pairwise {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)} {L : List (Fin N)}
    (hnd : L.Nodup) (hmem : ∀ v : Fin N, v ∈ L) (hpw : L.Pairwise (varLe act tie)) :
    varOrder act tie = L := by
  have hperm : (varOrder act tie).Perm L :=
    (List.perm_ext_iff_of_nodup (varOrder_nodup act tie) hnd).mpr
      (fun v => ⟨fun _ => hmem v, fun _ => mem_varOrder act tie v⟩)
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba => varLe_antisymm act tie _ _ hab hba)
    (pairwise_varOrder act tie) hpw

/-- Choose the highest-priority unassigned variable according to `(act, tie)`. -/
noncomputable def pickBranchVar (act : Fin N → ℝ) (tie : Equiv.Perm (Fin N))
    (M : List (TrailEntry N)) : Option (Fin N) :=
  (varOrder act tie).find? fun v => !decide (v ∈ trailVars M)

/-- Specification of `pickBranchVar` when returning `some v`: `v` is unassigned and precedes every
other unassigned variable in `varOrder act tie`. -/
theorem pickBranchVar_some_spec {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)}
    {M : List (TrailEntry N)} {v : Fin N} (h : pickBranchVar act tie M = some v) :
    v ∉ trailVars M ∧
      ∀ w : Fin N, w ∉ trailVars M →
        (varOrder act tie).idxOf v ≤ (varOrder act tie).idxOf w := by
  unfold pickBranchVar at h
  have hv_pred := List.find?_some h
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hv_pred
  refine ⟨hv_pred, fun w hw => ?_⟩
  by_contra hlt
  push Not at hlt
  have hlen : (varOrder act tie).idxOf w < (varOrder act tie).length :=
    List.idxOf_lt_length_of_mem (mem_varOrder act tie w)
  have hget : (varOrder act tie)[(varOrder act tie).idxOf w] = w :=
    List.getElem_idxOf hlen
  rcases List.find?_eq_some_iff_getElem.mp h with ⟨_, i, hi, hget_i, hbefore⟩
  have hiv : i = (varOrder act tie).idxOf v := by
    rw [← hget_i]
    exact (idxOf_getElem_of_nodup (varOrder_nodup act tie) i hi).symm
  subst hiv
  have hwfalse := hbefore ((varOrder act tie).idxOf w) hlt
  rw [hget] at hwfalse
  simp [hw] at hwfalse

/-- If `pickBranchVar act tie M = none`, then every variable of `Fin N` is assigned on `M`. -/
theorem pickBranchVar_none_spec {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)}
    {M : List (TrailEntry N)} (h : pickBranchVar act tie M = none) :
    ∀ v : Fin N, v ∈ trailVars M := by
  intro v
  unfold pickBranchVar at h
  have := List.find?_eq_none.mp h v (mem_varOrder act tie v)
  simpa using this

/-- If the top `k` prefix of `varOrder act tie` contains an unassigned variable, `pickBranchVar`
selects the first unassigned variable in that top `k` prefix. -/
theorem pickBranchVar_eq_of_find_take {k : ℕ} {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)}
    {M : List (TrailEntry N)} {v : Fin N}
    (h : ((varOrder act tie).take k).find? (fun x => !decide (x ∈ trailVars M)) = some v) :
    pickBranchVar act tie M = some v := by
  unfold pickBranchVar
  rw [← List.take_append_drop k (varOrder act tie), List.find?_append, h]
  rfl

/-- State of the CDCL solver with VSIDS activities and tie-breaking order. -/
@[ext]
structure SolverState (N : ℕ) where
  /-- Current clause database (original formula plus learned clauses). -/
  db : CNF (Fin N)
  /-- Current VSIDS activity score for each variable. -/
  act : Fin N → ℝ
  /-- Tie-breaking permutation for equal activities. -/
  tie : Equiv.Perm (Fin N)
  /-- Current VSIDS bump increment (strictly positive). -/
  bumpInc : ℝ
  /-- VSIDS decay factor `γ ∈ (0, 1)` (bump increment scales by `1 / γ`). -/
  decay : ℝ

/-- Initial solver state for formula `φ`, initial tie-breaking permutation `π₀`, and decay factor
`γ` (e.g. `19 / 20`). All activities start at `0` and `bumpInc = 1`. -/
def SolverState.init (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ := 19 / 20) :
    SolverState N :=
  ⟨φ, fun _ => 0, π₀, 1, γ⟩

/-- Clause database of `SolverState.init`. -/
@[simp]
theorem SolverState.init_db (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ) :
    (SolverState.init φ π₀ γ).db = φ := by rfl

/-- Activity map of `SolverState.init`. -/
@[simp]
theorem SolverState.init_act (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ) (v : Fin N) :
    (SolverState.init φ π₀ γ).act v = 0 := by rfl

/-- Tie-breaking permutation of `SolverState.init`. -/
@[simp]
theorem SolverState.init_tie (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ) :
    (SolverState.init φ π₀ γ).tie = π₀ := by rfl

/-- Bump increment of `SolverState.init`. -/
@[simp]
theorem SolverState.init_bumpInc (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ) :
    (SolverState.init φ π₀ γ).bumpInc = 1 := by rfl

/-- Decay factor of `SolverState.init`. -/
@[simp]
theorem SolverState.init_decay (φ : CNF (Fin N)) (π₀ : Equiv.Perm (Fin N)) (γ : ℝ) :
    (SolverState.init φ π₀ γ).decay = γ := by rfl

/-- VSIDS activity bump after a conflict: adds `S.bumpInc` to the activity of every variable in
`bumped` (deduplicated) and scales `bumpInc` by `1 / S.decay`. -/
noncomputable def vsidsBump (S : SolverState N) (bumped : List (Fin N)) : SolverState N :=
  { S with
    act := fun v => if v ∈ bumped then S.act v + S.bumpInc else S.act v
    bumpInc := S.bumpInc / S.decay }

/-- Activity score after `vsidsBump`. -/
theorem vsidsBump_act (S : SolverState N) (bumped : List (Fin N)) (v : Fin N) :
    (vsidsBump S bumped).act v = if v ∈ bumped then S.act v + S.bumpInc else S.act v := by
  rfl

/-- Database is preserved by `vsidsBump`. -/
@[simp]
theorem vsidsBump_db (S : SolverState N) (bumped : List (Fin N)) :
    (vsidsBump S bumped).db = S.db := by
  rfl

/-- Tie-breaking permutation is preserved by `vsidsBump`. -/
@[simp]
theorem vsidsBump_tie (S : SolverState N) (bumped : List (Fin N)) :
    (vsidsBump S bumped).tie = S.tie := by
  rfl

/-- Bump increment after `vsidsBump`. -/
@[simp]
theorem vsidsBump_bumpInc (S : SolverState N) (bumped : List (Fin N)) :
    (vsidsBump S bumped).bumpInc = S.bumpInc / S.decay := by
  rfl

/-- Decay factor is preserved by `vsidsBump`. -/
@[simp]
theorem vsidsBump_decay (S : SolverState N) (bumped : List (Fin N)) :
    (vsidsBump S bumped).decay = S.decay := by
  rfl

/-- **Traditional restart**: preserves clause database, variable activities, and tie-breaking
order (trail is cleared at the boundary of `runWindow`). -/
def applyRestart (S : SolverState N) : SolverState N := S

/-- `applyRestart` leaves the solver state unchanged. -/
@[simp]
theorem applyRestart_eq (S : SolverState N) : applyRestart S = S := by
  rfl

/-- **Definition (Full Reset, `main.tex:139-141`)**: clears the assignment trail (at the window
boundary) and randomizes all variable activity scores according to permutation `π`, assigning
strictly distinct scores in `(0, max 1 S.bumpInc / 2)` decreasing in `π v`. -/
noncomputable def applyFullReset (S : SolverState N) (π : Equiv.Perm (Fin N)) : SolverState N :=
  { S with
    act := fun v => (max 1 S.bumpInc / 2) * ((N - (π v : ℕ) : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
    tie := π }

/-- **Equivalence of randomized-score full reset and zero-activity random-tie-breaking reset
(`main.tex:240`)**: randomizing all activity scores via `π` produces the exact same variable
branching order as zeroing all activities and breaking ties via `π`. -/
theorem fullReset_eq_zeroActivity_randomTie (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    varOrder (applyFullReset S π).act (applyFullReset S π).tie =
      varOrder (fun _ => (0 : ℝ)) π := by
  refine varOrder_eq_of_pairwise (varOrder_nodup _ _) (mem_varOrder _ _) ?_
  have hpw := pairwise_varOrder (fun _ => (0 : ℝ)) π
  refine hpw.imp ?_
  intro u v huv
  rcases huv with hlt | ⟨_, hle⟩
  · exact absurd hlt (lt_irrefl _)
  · rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨by rw [π.injective heq], hle⟩
    · left
      dsimp [applyFullReset]
      have hu : (π u : ℕ) < N := (π u).isLt
      have hv : (π v : ℕ) < N := (π v).isLt
      have hlt' : (π u : ℕ) < (π v : ℕ) := hlt
      have hscale : (0 : ℝ) < max 1 S.bumpInc / 2 := by
        have : (1 : ℝ) ≤ max 1 S.bumpInc := le_max_left _ _
        linarith
      have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hnum : ((N - (π v : ℕ) : ℕ) : ℝ) < ((N - (π u : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N - (π v : ℕ) < N - (π u : ℕ))
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum hscale) hden

/-- Sort a finite subset of `Fin N` according to a permutation `π : Equiv.Perm (Fin N)`. -/
def sortByPerm (s : Finset (Fin N)) (π : Equiv.Perm (Fin N)) : List (Fin N) := by
  have : IsTrans (Fin N) (fun u v => π u ≤ π v) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun u v => π u ≤ π v) := ⟨fun _ _ h1 h2 => π.injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v => π u ≤ π v) := ⟨fun u v => le_total (π u) (π v)⟩
  exact s.sort (fun u v => π u ≤ π v)

private theorem sortByPerm_nodup (s : Finset (Fin N)) (π : Equiv.Perm (Fin N)) :
    (sortByPerm s π).Nodup := by
  unfold sortByPerm
  have : IsTrans (Fin N) (fun u v => π u ≤ π v) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun u v => π u ≤ π v) := ⟨fun _ _ h1 h2 => π.injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v => π u ≤ π v) := ⟨fun u v => le_total (π u) (π v)⟩
  exact Finset.sort_nodup (r := fun u v => π u ≤ π v) s

private theorem mem_sortByPerm {s : Finset (Fin N)} {π : Equiv.Perm (Fin N)} {v : Fin N} :
    v ∈ sortByPerm s π ↔ v ∈ s := by
  unfold sortByPerm
  have : IsTrans (Fin N) (fun u v => π u ≤ π v) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun u v => π u ≤ π v) := ⟨fun _ _ h1 h2 => π.injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v => π u ≤ π v) := ⟨fun u v => le_total (π u) (π v)⟩
  exact Finset.mem_sort (r := fun u v => π u ≤ π v)

private theorem pairwise_sortByPerm (s : Finset (Fin N)) (π : Equiv.Perm (Fin N)) :
    (sortByPerm s π).Pairwise (fun u v => π u ≤ π v) := by
  unfold sortByPerm
  have : IsTrans (Fin N) (fun u v => π u ≤ π v) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun u v => π u ≤ π v) := ⟨fun _ _ h1 h2 => π.injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v => π u ≤ π v) := ⟨fun u v => le_total (π u) (π v)⟩
  exact Finset.pairwise_sort s (fun u v => π u ≤ π v)

private theorem sortByPerm_empty (π : Equiv.Perm (Fin N)) :
    sortByPerm (∅ : Finset (Fin N)) π = [] := by
  unfold sortByPerm
  have : IsTrans (Fin N) (fun u v => π u ≤ π v) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have : Std.Antisymm (fun u v => π u ≤ π v) := ⟨fun _ _ h1 h2 => π.injective (le_antisymm h1 h2)⟩
  have : Std.Total (fun u v => π u ≤ π v) := ⟨fun u v => le_total (π u) (π v)⟩
  exact Finset.sort_empty (r := fun u v => π u ≤ π v)

/-- The reordered variable list produced by a `k`-partial reset (`main.tex:143-145, 224`):
retains the top `k` variables of `varOrder S.act S.tie` in exact order, and orders all remaining
variables by permutation `π`. -/
noncomputable def partialResetOrder (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    List (Fin N) :=
  let ord := varOrder S.act S.tie
  ord.take k ++ sortByPerm (ord.drop k).toFinset π

/-- `partialResetOrder k S π` has no duplicate variables. -/
theorem partialResetOrder_nodup (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (partialResetOrder k S π).Nodup := by
  unfold partialResetOrder
  dsimp only
  have hord : (varOrder S.act S.tie).Nodup := varOrder_nodup S.act S.tie
  have hsplit : (varOrder S.act S.tie).take k ++ (varOrder S.act S.tie).drop k =
      varOrder S.act S.tie := List.take_append_drop k _
  rw [← hsplit, List.nodup_append] at hord
  rw [List.nodup_append]
  refine ⟨hord.1, sortByPerm_nodup _ _, ?_⟩
  intro a ha b hb
  rw [mem_sortByPerm, List.mem_toFinset] at hb
  exact hord.2.2 a ha b hb

/-- Every variable of `Fin N` belongs to `partialResetOrder k S π`. -/
theorem mem_partialResetOrder (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) (v : Fin N) :
    v ∈ partialResetOrder k S π := by
  unfold partialResetOrder
  dsimp only
  have hv : v ∈ (varOrder S.act S.tie).take k ++ (varOrder S.act S.tie).drop k := by
    rw [List.take_append_drop]
    exact mem_varOrder S.act S.tie v
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · exact List.mem_append_right _ (mem_sortByPerm.mpr (List.mem_toFinset.mpr h2))

/-- Length of `partialResetOrder k S π` is `N`. -/
theorem length_partialResetOrder (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (partialResetOrder k S π).length = N := by
  have hperm : (partialResetOrder k S π).Perm (varOrder S.act S.tie) :=
    (List.perm_ext_iff_of_nodup (partialResetOrder_nodup k S π) (varOrder_nodup S.act S.tie)).mpr
      (fun v => ⟨fun _ => mem_varOrder _ _ v, fun _ => mem_partialResetOrder k S π v⟩)
  rw [hperm.length_eq, length_varOrder]

/-- **Definition (`k`-Partial Reset, `main.tex:143-145, 224`)**: clears the assignment trail,
randomizes variable activities for variables outside the top `k` according to `π`, and bumps the
top `k` variables above the randomized scores in their exact pre-reset order, keeping all reset
scores inside `(0, max 1 S.bumpInc / 2)`. -/
noncomputable def applyPartialReset (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    SolverState N :=
  let newOrd := partialResetOrder k S π
  { S with
    act := fun v =>
      (max 1 S.bumpInc / 2) * ((N - newOrd.idxOf v : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
    tie := π }

/-- `applyPartialReset` preserves the clause database `db`. -/
@[simp]
theorem applyPartialReset_db (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (applyPartialReset k S π).db = S.db := by
  rfl

/-- The variable order after `applyPartialReset k S π` equals `partialResetOrder k S π`. -/
theorem varOrder_applyPartialReset (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie =
      partialResetOrder k S π := by
  refine varOrder_eq_of_pairwise (partialResetOrder_nodup k S π)
    (mem_partialResetOrder k S π) ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  left
  dsimp [applyPartialReset]
  have hnd := partialResetOrder_nodup k S π
  rw [idxOf_getElem_of_nodup hnd i hi, idxOf_getElem_of_nodup hnd j hj]
  have hjN : j < N := by rwa [length_partialResetOrder] at hj
  have hscale : (0 : ℝ) < max 1 S.bumpInc / 2 := by
    have : (1 : ℝ) ≤ max 1 S.bumpInc := le_max_left _ _
    linarith
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hnum : ((N - j : ℕ) : ℝ) < ((N - i : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N - j < N - i)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum hscale) hden

/-- Post-reset activity scores lie strictly in `(0, max 1 S.bumpInc / 2)`. -/
theorem applyPartialReset_act_lt (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) (v : Fin N) :
    0 < (applyPartialReset k S π).act v ∧
      (applyPartialReset k S π).act v < max 1 S.bumpInc / 2 := by
  dsimp [applyPartialReset]
  have hscale : (0 : ℝ) < max 1 S.bumpInc / 2 := by
    have : (1 : ℝ) ≤ max 1 S.bumpInc := le_max_left _ _
    linarith
  have hidx : (partialResetOrder k S π).idxOf v < N := by
    have := List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π v)
    rwa [length_partialResetOrder] at this
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have hpos : (0 : ℝ) < ((N - (partialResetOrder k S π).idxOf v : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - (partialResetOrder k S π).idxOf v)
    exact div_pos (mul_pos hscale hpos) hden
  · rw [div_lt_iff₀ hden]
    have hlt : ((N - (partialResetOrder k S π).idxOf v : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N - (partialResetOrder k S π).idxOf v < N + 1)
    exact mul_lt_mul_of_pos_left hlt hscale

/-- Monotonicity of `applyPartialReset` activity scores with respect to `partialResetOrder`. -/
theorem applyPartialReset_act_lt_iff (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N))
    (u v : Fin N) :
    (applyPartialReset k S π).act v < (applyPartialReset k S π).act u ↔
      (partialResetOrder k S π).idxOf u < (partialResetOrder k S π).idxOf v := by
  dsimp [applyPartialReset]
  have hscale : (0 : ℝ) < max 1 S.bumpInc / 2 := by
    have : (1 : ℝ) ≤ max 1 S.bumpInc := le_max_left _ _
    linarith
  have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hu : (partialResetOrder k S π).idxOf u < N := by
    have := List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π u)
    rwa [length_partialResetOrder] at this
  have hv : (partialResetOrder k S π).idxOf v < N := by
    have := List.idxOf_lt_length_of_mem (mem_partialResetOrder k S π v)
    rwa [length_partialResetOrder] at this
  rw [div_lt_div_iff_of_pos_right hden, mul_lt_mul_iff_right₀ hscale]
  constructor
  · intro h
    have hnat : N - (partialResetOrder k S π).idxOf v < N - (partialResetOrder k S π).idxOf u := by
      exact_mod_cast h
    omega
  · intro h
    exact_mod_cast (by omega : N - (partialResetOrder k S π).idxOf v <
      N - (partialResetOrder k S π).idxOf u)

/-- **Top-`k` preservation (`main.tex:143-145`)**: `applyPartialReset k S π` retains the exact top
`k` variables in the exact same order as before the reset. -/
theorem partialReset_preserves_topK (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie).take k =
      (varOrder S.act S.tie).take k := by
  rw [varOrder_applyPartialReset]
  unfold partialResetOrder
  dsimp only
  have hlen : ((varOrder S.act S.tie).take k).length = min k N := by
    rw [List.length_take, length_varOrder]
  by_cases hk : k ≤ N
  · have hlen' : ((varOrder S.act S.tie).take k).length = k := by
      rw [hlen, Nat.min_eq_left hk]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · have hdrop : (varOrder S.act S.tie).drop k = [] :=
      List.drop_eq_nil_of_le (by rw [length_varOrder]; omega)
    rw [hdrop, List.toFinset_nil, sortByPerm_empty, List.append_nil, List.take_take, Nat.min_self]

/-- A `0`-partial reset yields the exact same variable order as a full reset. -/
theorem partialReset_zero (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    varOrder (applyPartialReset 0 S π).act (applyPartialReset 0 S π).tie =
      varOrder (applyFullReset S π).act (applyFullReset S π).tie := by
  rw [varOrder_applyPartialReset, fullReset_eq_zeroActivity_randomTie]
  symm
  refine varOrder_eq_of_pairwise (partialResetOrder_nodup 0 S π)
    (mem_partialResetOrder 0 S π) ?_
  unfold partialResetOrder
  simp only [List.take_zero, List.nil_append]
  have hpw := pairwise_sortByPerm ((varOrder S.act S.tie).drop 0).toFinset π
  exact hpw.imp (fun {_ _} h => Or.inr ⟨rfl, h⟩)

/-- A `0`-partial reset produces the exact same `SolverState` as a full reset. -/
theorem applyPartialReset_zero_eq_applyFullReset (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    applyPartialReset 0 S π = applyFullReset S π := by
  have hidx : ∀ v : Fin N, (partialResetOrder 0 S π).idxOf v = (π v : ℕ) := by
    intro v
    set ord := partialResetOrder 0 S π
    have hnd : ord.Nodup := partialResetOrder_nodup 0 S π
    have hlen : ord.length = N := length_partialResetOrder 0 S π
    have hpw : ord.Pairwise (fun a b => π a ≤ π b) := by
      unfold ord partialResetOrder
      simp only [List.take_zero, List.nil_append]
      exact pairwise_sortByPerm _ π
    have hlt_count : ∀ i (hi : i < ord.length), (π ord[i] : ℕ) = i := by
      have hstrict : ∀ i j (hi : i < ord.length) (hj : j < ord.length),
          i < j → (π ord[i] : ℕ) < (π ord[j] : ℕ) := by
        intro i j hi hj hij
        have hle := List.pairwise_iff_getElem.mp hpw i j hi hj hij
        have hne : ord[i] ≠ ord[j] := fun h => by
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
          exact Nat.ne_of_lt hij (congrArg Fin.val this)
        exact lt_of_le_of_ne hle (fun h => hne (π.injective (Fin.ext h)))
      intro i hi
      have hge : ∀ k (hk : k < ord.length), k ≤ (π ord[k] : ℕ) := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ih =>
          intro hk
          have hprev := ih (by omega)
          have hlt := hstrict k (k + 1) (by omega) hk (by omega)
          omega
      have hle_top : ∀ d (hd : d < ord.length),
          (π ord[ord.length - 1 - d] : ℕ) ≤ ord.length - 1 - d := by
        intro d
        induction d with
        | zero =>
          intro hd
          have := (π ord[ord.length - 1 - 0]).isLt
          omega
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hlt := hstrict (ord.length - 1 - (d + 1)) (ord.length - 1 - d)
            (by omega) (by omega) (by omega)
          omega
      have h1 := hge i hi
      have h2 := hle_top (ord.length - 1 - i) (by omega)
      have heq : ord.length - 1 - (ord.length - 1 - i) = i := by omega
      simp only [heq] at h2
      omega
    have hv_lt : ord.idxOf v < ord.length :=
      List.idxOf_lt_length_of_mem (mem_partialResetOrder 0 S π v)
    have hval := hlt_count (ord.idxOf v) hv_lt
    rw [List.getElem_idxOf hv_lt] at hval
    exact hval.symm
  ext w
  · rfl
  · simp [applyPartialReset, applyFullReset, hidx]
  · rfl
  · rfl
  · rfl

/-- An `N`-partial reset (or any `k ≥ N`) preserves the entire variable order identically to a
traditional restart (`main.tex:269`). -/
theorem partialReset_ge_card {k : ℕ} (hk : N ≤ k) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie =
      varOrder S.act S.tie := by
  rw [varOrder_applyPartialReset]
  unfold partialResetOrder
  dsimp only
  have hdrop : (varOrder S.act S.tie).drop k = [] :=
    List.drop_eq_nil_of_le (by rw [length_varOrder]; omega)
  have htake : (varOrder S.act S.tie).take k = varOrder S.act S.tie :=
    List.take_of_length_le (by rw [length_varOrder]; omega)
  rw [hdrop, List.toFinset_nil, sortByPerm_empty, List.append_nil, htake]

/-- Relative ordering outside the top `k`: for any two variables `u, v` outside the preserved top
`k`, `u` precedes `v` after `applyPartialReset k S π` iff `π u ≤ π v`. -/
theorem partialReset_rest_idxOf_le {k : ℕ} {S : SolverState N} {π : Equiv.Perm (Fin N)}
    {u v : Fin N} (hu : u ∉ (varOrder S.act S.tie).take k)
    (hv : v ∉ (varOrder S.act S.tie).take k) (hπ : π u ≤ π v) :
    (varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie).idxOf u ≤
      (varOrder (applyPartialReset k S π).act (applyPartialReset k S π).tie).idxOf v := by
  rw [varOrder_applyPartialReset]
  unfold partialResetOrder
  dsimp only
  set topK := (varOrder S.act S.tie).take k
  set rest := sortByPerm ((varOrder S.act S.tie).drop k).toFinset π
  have hu_rest : u ∈ rest := by
    have hmem : u ∈ topK ++ (varOrder S.act S.tie).drop k := by
      rw [List.take_append_drop]; exact mem_varOrder _ _ u
    rcases List.mem_append.mp hmem with h | h
    · exact absurd h hu
    · exact mem_sortByPerm.mpr (List.mem_toFinset.mpr h)
  have hv_rest : v ∈ rest := by
    have hmem : v ∈ topK ++ (varOrder S.act S.tie).drop k := by
      rw [List.take_append_drop]; exact mem_varOrder _ _ v
    rcases List.mem_append.mp hmem with h | h
    · exact absurd h hv
    · exact mem_sortByPerm.mpr (List.mem_toFinset.mpr h)
  have hidx_append : ∀ (l : List (Fin N)) (x : Fin N),
      x ∉ l → (l ++ rest).idxOf x = l.length + rest.idxOf x := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a l ih =>
      intro x hx
      have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self)
      have hxl : x ∉ l := fun h => hx (List.mem_cons_of_mem a h)
      simp only [List.cons_append, List.length_cons, List.idxOf_cons_ne _ hxa.symm, ih x hxl]
      omega
  rw [hidx_append topK u hu, hidx_append topK v hv]
  suffices rest.idxOf u ≤ rest.idxOf v by omega
  by_contra hlt
  push Not at hlt
  have hiu : rest.idxOf u < rest.length := List.idxOf_lt_length_of_mem hu_rest
  have hiv : rest.idxOf v < rest.length := List.idxOf_lt_length_of_mem hv_rest
  have hpw := pairwise_sortByPerm ((varOrder S.act S.tie).drop k).toFinset π
  have hvu : π v ≤ π u := by
    have := List.pairwise_iff_getElem.mp hpw (rest.idxOf v) (rest.idxOf u) hiv hiu hlt
    rwa [List.getElem_idxOf hiv, List.getElem_idxOf hiu] at this
  have heq : u = v := π.injective (le_antisymm hπ hvu)
  subst heq
  omega

/-- If every variable in `G : Finset (Fin N)` has strictly higher activity than every variable
outside `G`, then `G` occupies the exact prefix `0 .. G.card - 1` of `varOrder act tie`. -/
theorem idxOf_lt_card_of_act_gt {act : Fin N → ℝ} {tie : Equiv.Perm (Fin N)}
    {G : Finset (Fin N)} (hgt : ∀ u ∈ G, ∀ w ∉ G, act w < act u) :
    ∀ u ∈ G, (varOrder act tie).idxOf u < G.card := by
  intro u hu
  have hnd := varOrder_nodup act tie
  have hpw := pairwise_varOrder act tie
  set ord := varOrder act tie
  have hlt_all : ∀ w ∉ G, ord.idxOf u < ord.idxOf w := by
    intro w hw
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hu_lt : ord.idxOf u < ord.length := List.idxOf_lt_length_of_mem (mem_varOrder _ _ u)
      have hw_lt : ord.idxOf w < ord.length := List.idxOf_lt_length_of_mem (mem_varOrder _ _ w)
      have hwu : w = u := by
        have h1 : ord[ord.idxOf w] = w := List.getElem_idxOf hw_lt
        have h2 : ord[ord.idxOf u] = u := List.getElem_idxOf hu_lt
        rw [← h1, ← h2]
        congr 1
      exact hw (hwu ▸ hu)
    · have hu_lt : ord.idxOf u < ord.length := List.idxOf_lt_length_of_mem (mem_varOrder _ _ u)
      have hw_lt : ord.idxOf w < ord.length := List.idxOf_lt_length_of_mem (mem_varOrder _ _ w)
      have hrel := List.pairwise_iff_getElem.mp hpw (ord.idxOf w) (ord.idxOf u) hw_lt hu_lt hlt
      rw [List.getElem_idxOf hw_lt, List.getElem_idxOf hu_lt] at hrel
      have := hgt u hu w hw
      rcases hrel with h1 | ⟨h2, _⟩ <;> linarith
  have hsub : (ord.take (ord.idxOf u + 1)).toFinset ⊆ G := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    have hj_take : j < min (ord.idxOf u + 1) ord.length := by rwa [List.length_take] at hj
    have hj_ord : j < ord.length := lt_of_lt_of_le hj_take (Nat.min_le_right _ _)
    have hj_le : j ≤ ord.idxOf u := by omega
    rw [List.getElem_take]
    by_contra hxG
    have hidx : ord.idxOf ord[j] = j := idxOf_getElem_of_nodup hnd j hj_ord
    have := hlt_all ord[j] hxG
    omega
  have hcard := Finset.card_le_card hsub
  have hnd_take : (ord.take (ord.idxOf u + 1)).Nodup := hnd.sublist (List.take_sublist _ _)
  rw [List.toFinset_card_of_nodup hnd_take, List.length_take] at hcard
  have hu_lt : ord.idxOf u < ord.length := List.idxOf_lt_length_of_mem (mem_varOrder _ _ u)
  rw [Nat.min_eq_left (by omega)] at hcard
  omega

/-- Reset policy applied at each conflict boundary (`main.tex:139-145`). -/
inductive ResetPolicy where
  /-- Traditional restart: clears trail, preserves variable activities. -/
  | restart
  /-- Full reset: clears trail, randomizes all variable activities. -/
  | fullReset
  /-- `k`-partial reset: clears trail, retains top `k` variables in order, randomizes the rest. -/
  | partialReset (k : ℕ)
  deriving DecidableEq, Repr

/-- Apply a `ResetPolicy` to solver state `S` using random permutation `π`. -/
noncomputable def applyPolicy (pol : ResetPolicy) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    SolverState N :=
  match pol with
  | .restart => applyRestart S
  | .fullReset => applyFullReset S π
  | .partialReset k => applyPartialReset k S π

/-- `applyPolicy` preserves the clause database `db`. -/
@[simp]
theorem applyPolicy_db (pol : ResetPolicy) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (applyPolicy pol S π).db = S.db := by
  cases pol <;> rfl

/-- `applyPolicy` preserves `bumpInc`. -/
@[simp]
theorem applyPolicy_bumpInc (pol : ResetPolicy) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (applyPolicy pol S π).bumpInc = S.bumpInc := by
  cases pol <;> rfl

/-- `applyPolicy` preserves `decay`. -/
@[simp]
theorem applyPolicy_decay (pol : ResetPolicy) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    (applyPolicy pol S π).decay = S.decay := by
  cases pol <;> rfl

/-- `applyPolicy .restart` is `applyRestart`. -/
@[simp]
theorem applyPolicy_restart (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    applyPolicy .restart S π = S := by
  rfl

/-- `applyPolicy .fullReset` is `applyFullReset`. -/
@[simp]
theorem applyPolicy_fullReset (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    applyPolicy .fullReset S π = applyFullReset S π := by
  rfl

/-- `applyPolicy (.partialReset k)` is `applyPartialReset k`. -/
@[simp]
theorem applyPolicy_partialReset (k : ℕ) (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    applyPolicy (.partialReset k) S π = applyPartialReset k S π := by
  rfl

/-- `applyPolicy (.partialReset 0)` equals `applyPolicy .fullReset`. -/
theorem applyPolicy_partialReset_zero (S : SolverState N) (π : Equiv.Perm (Fin N)) :
    applyPolicy (.partialReset 0) S π = applyPolicy .fullReset S π :=
  applyPartialReset_zero_eq_applyFullReset S π

/-! ### Single-window and multi-window CDCL execution -/

/-- Outcome of one conflict window starting from decision level `0`. -/
inductive WindowResult (N : ℕ) where
  /-- Conflict at decision level `0`: formula is unsatisfiable. -/
  | unsat (trail : List (TrailEntry N)) (conflictClause : Clause (Fin N))
  /-- All variables assigned without conflict: formula is satisfiable. -/
  | sat (trail : List (TrailEntry N))
  /-- Conflict at decision level `depth > 0`: clause `learnt` is added and VSIDS bumped. -/
  | conflict (next : SolverState N) (learnt : Clause (Fin N)) (depth : ℕ)

/-- Fuel-bounded execution of one CDCL conflict window from trail `M`.
Decisions use MiniSat's default polarity `false` (`phase_saving = 0`). -/
noncomputable def runWindowFuel :
    ℕ → SolverState N → List (TrailEntry N) → WindowResult N
  | 0, _, M => .sat M
  | fuel + 1, S, M =>
    match unitPropagate S.db M with
    | .conflict M' c =>
      if trailLevel M' = 0 then
        .unsat M' c
      else
        let res := analyzeConflict M' c
        let S' := vsidsBump { S with db := S.db ++ [res.1] } res.2.2
        .conflict S' res.1 (trailLevel M')
    | .quiescent M' =>
      match pickBranchVar S.act S.tie M' with
      | none => .sat M'
      | some v =>
        runWindowFuel fuel S (⟨(v, false), trailLevel M' + 1, none⟩ :: M')

/-- Execute one CDCL conflict window starting from the empty trail (fuel `N + 1` always suffices
on `Fin N`). -/
noncomputable def runWindow (S : SolverState N) : WindowResult N :=
  runWindowFuel (N + 1) S []

/-- Step equation for `runWindowFuel`. -/
theorem runWindowFuel_succ (fuel : ℕ) (S : SolverState N) (M : List (TrailEntry N)) :
    runWindowFuel (fuel + 1) S M =
      match unitPropagate S.db M with
      | .conflict M' c =>
        if trailLevel M' = 0 then
          .unsat M' c
        else
          let res := analyzeConflict M' c
          let S' := vsidsBump { S with db := S.db ++ [res.1] } res.2.2
          .conflict S' res.1 (trailLevel M')
      | .quiescent M' =>
        match pickBranchVar S.act S.tie M' with
        | none => .sat M'
        | some v =>
          runWindowFuel fuel S (⟨(v, false), trailLevel M' + 1, none⟩ :: M') := by
  rfl

/-- Equation relating `runWindow` to `runWindowFuel (N + 1)`. -/
theorem runWindow_eq (S : SolverState N) :
    runWindow S = runWindowFuel (N + 1) S [] := by
  rfl

/-- Core soundness, novelty, and resolution-simulation specification of `runWindowFuel`. -/
theorem runWindowFuel_spec {fuel : ℕ} {S : SolverState N} {M : List (TrailEntry N)}
    (hinv : TrailInv S.db M)
    (hquiesc : M = [] ∨ ∃ d lv M_prev, M = ⟨d, lv, none⟩ :: M_prev ∧ unitStep S.db M_prev = .done)
    (hfuel : N - M.length < fuel) :
    match runWindowFuel fuel S M with
    | .unsat M' c =>
      TrailInv S.db M' ∧ c ∈ S.db ∧ trailFalsifies M' c ∧ trailLevel M' = 0
    | .sat M' =>
      TrailInv S.db M' ∧ (∀ v : Fin N, v ∈ trailVars M') ∧
        (∀ c ∈ S.db, ¬ trailFalsifies M' c)
    | .conflict S' learnt depth =>
      S'.db = S.db ++ [learnt] ∧
      0 < depth ∧
      learnt.width ≤ depth ∧
      (∀ c₀ ∈ S.db, ¬ (c₀.toFinset ⊆ learnt.toFinset)) ∧
      ∃ M' c, TrailInv S.db M' ∧ c ∈ S.db ∧ trailFalsifies M' c ∧
        trailLevel M' = depth ∧
        learnt = (analyzeConflict M' c).1 ∧
        S' = vsidsBump { S with db := S.db ++ [learnt] } (analyzeConflict M' c).2.2 := by
  induction fuel generalizing M with
  | zero => omega
  | succ fuel ih =>
    unfold runWindowFuel
    have hup := unitPropagate_spec hinv
    cases hres : unitPropagate S.db M with
    | conflict M' c =>
      rw [hres] at hup
      dsimp only
      rcases hup with ⟨hinv', hcdb, hfals, pre, hM', hpre⟩
      by_cases hlv : trailLevel M' = 0
      · simp only [hlv, ↓reduceIte]
        exact ⟨hinv', hcdb, hfals, trivial⟩
      · simp only [hlv, ↓reduceIte]
        refine ⟨rfl, Nat.pos_of_ne_zero hlv,
          analyzeConflict_width_le hinv' hcdb hfals, ?_, M', c, hinv', hcdb, hfals, rfl, rfl, rfl⟩
        rcases hquiesc with rfl | ⟨d, lv, M_prev, rfl, hdone⟩
        · have hlv0 : trailLevel M' = 0 := by
            rw [hM', trailLevel_append_of_isSome hpre, trailLevel_nil]
          exact absurd hlv0 hlv
        · exact analyzeConflict_not_subclause hM' hpre hinv' hdone hcdb hfals
    | quiescent M' =>
      rw [hres] at hup
      dsimp only
      rcases hup with ⟨hinv', hdone, pre, hM', _⟩
      cases hpick : pickBranchVar S.act S.tie M' with
      | none =>
        dsimp only
        have hstep := unitStep_spec S.db M'
        rw [hdone] at hstep
        exact ⟨hinv', pickBranchVar_none_spec hpick, fun c hc => (hstep c hc).1⟩
      | some v =>
        dsimp only
        obtain ⟨hv, _⟩ := pickBranchVar_some_spec hpick
        have hinv'' := hinv'.push_decision (l := (v, false)) hv (trailLevel M' + 1)
        have hlen'' : (⟨(v, false), trailLevel M' + 1, none⟩ :: M').length ≤ N :=
          length_le_of_nodup_trailVars hinv''.nodup
        have hfuel'' : N - (⟨(v, false), trailLevel M' + 1, none⟩ :: M').length < fuel := by
          have hlen_le : M.length ≤ M'.length := by simp [hM']
          simp only [List.length_cons] at hlen'' ⊢
          omega
        exact ih hinv'' (Or.inr ⟨(v, false), trailLevel M' + 1, M', rfl, hdone⟩) hfuel''

/-- Specification of `runWindow S`. -/
theorem runWindow_spec (S : SolverState N) :
    match runWindow S with
    | .unsat M' c =>
      TrailInv S.db M' ∧ c ∈ S.db ∧ trailFalsifies M' c ∧ trailLevel M' = 0
    | .sat M' =>
      TrailInv S.db M' ∧ (∀ v : Fin N, v ∈ trailVars M') ∧
        (∀ c ∈ S.db, ¬ trailFalsifies M' c)
    | .conflict S' learnt depth =>
      S'.db = S.db ++ [learnt] ∧
      0 < depth ∧
      learnt.width ≤ depth ∧
      (∀ c₀ ∈ S.db, ¬ (c₀.toFinset ⊆ learnt.toFinset)) ∧
      ∃ M' c, TrailInv S.db M' ∧ c ∈ S.db ∧ trailFalsifies M' c ∧
        trailLevel M' = depth ∧
        learnt = (analyzeConflict M' c).1 ∧
        S' = vsidsBump { S with db := S.db ++ [learnt] } (analyzeConflict M' c).2.2 :=
  runWindowFuel_spec (trailInv_nil S.db) (Or.inl rfl) (by omega)

/-- Outcome of running the CDCL solver for up to `T` conflict windows. -/
inductive SolverResult (N : ℕ) where
  /-- Returned UNSAT after `conflicts` learned conflicts. -/
  | unsat (conflicts : ℕ)
  /-- Returned SAT with complete satisfying trail `trail`. -/
  | sat (trail : List (TrailEntry N))
  /-- Reached the conflict budget without terminating, ending in state `final`. -/
  | timeout (final : SolverState N)

/-- Auxiliary recursion for multi-window CDCL execution tracking elapsed conflicts `elapsed`. -/
noncomputable def runSolverAux (pol : ResetPolicy) (πs : ℕ → Equiv.Perm (Fin N)) :
    ℕ → ℕ → SolverState N → SolverResult N
  | 0, _, S => .timeout S
  | rem + 1, elapsed, S =>
    match runWindow S with
    | .unsat _ _ => .unsat elapsed
    | .sat M => .sat M
    | .conflict S' _ _ =>
      runSolverAux pol πs rem (elapsed + 1) (applyPolicy pol S' (πs elapsed))

/-- Run the CDCL solver for up to `T` conflict windows under reset policy `pol`, starting from
initial state `S₀`, using reset permutation stream `πs : ℕ → Equiv.Perm (Fin N)`. -/
noncomputable def runSolver (pol : ResetPolicy) (T : ℕ) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : SolverResult N :=
  runSolverAux pol πs T 0 S₀

/-- Base equation for `runSolverAux` at `rem = 0`. -/
@[simp]
theorem runSolverAux_zero (pol : ResetPolicy) (πs : ℕ → Equiv.Perm (Fin N))
    (elapsed : ℕ) (S : SolverState N) :
    runSolverAux pol πs 0 elapsed S = .timeout S := by
  rfl

/-- Step equation for `runSolverAux` at `rem + 1`. -/
theorem runSolverAux_succ (pol : ResetPolicy) (πs : ℕ → Equiv.Perm (Fin N))
    (rem elapsed : ℕ) (S : SolverState N) :
    runSolverAux pol πs (rem + 1) elapsed S =
      match runWindow S with
      | .unsat _ _ => .unsat elapsed
      | .sat M => .sat M
      | .conflict S' _ _ =>
        runSolverAux pol πs rem (elapsed + 1) (applyPolicy pol S' (πs elapsed)) := by
  rfl

/-- Equation relating `runSolver` to `runSolverAux`. -/
theorem runSolver_eq (pol : ResetPolicy) (T : ℕ) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) :
    runSolver pol T S₀ πs = runSolverAux pol πs T 0 S₀ := by
  rfl

/-- Running `runSolverAux` with `0`-partial resets equals running it with full resets. -/
theorem runSolverAux_partialReset_zero (πs : ℕ → Equiv.Perm (Fin N)) (rem elapsed : ℕ)
    (S : SolverState N) :
    runSolverAux (.partialReset 0) πs rem elapsed S =
      runSolverAux .fullReset πs rem elapsed S := by
  induction rem generalizing elapsed S with
  | zero => rfl
  | succ rem ih =>
    rw [runSolverAux_succ, runSolverAux_succ]
    cases runWindow S with
    | unsat _ _ => rfl
    | sat _ => rfl
    | conflict S' _ _ =>
      dsimp only
      rw [applyPolicy_partialReset_zero]
      exact ih (elapsed + 1) _

/-- Running `runSolver` with `0`-partial resets equals running it with full resets. -/
theorem runSolver_partialReset_zero (T : ℕ) (S₀ : SolverState N) (πs : ℕ → Equiv.Perm (Fin N)) :
    runSolver (.partialReset 0) T S₀ πs = runSolver .fullReset T S₀ πs :=
  runSolverAux_partialReset_zero πs T 0 S₀

/-- Step-by-step solver state at window `t`, returning `none` once the solver has terminated
(either `.unsat` or `.sat`) before window `t`, and `some S` while still running. -/
noncomputable def solverTrace (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : ℕ → Option (SolverState N)
  | 0 => some S₀
  | t + 1 =>
    match solverTrace pol S₀ πs t with
    | none => none
    | some S =>
      match runWindow S with
      | .unsat _ _ => none
      | .sat _ => none
      | .conflict S' _ _ => some (applyPolicy pol S' (πs t))

/-- Base equation for `solverTrace` at `0`. -/
@[simp]
theorem solverTrace_zero (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) :
    solverTrace pol S₀ πs 0 = some S₀ := by
  rfl

/-- Step equation for `solverTrace` at `t + 1`. -/
theorem solverTrace_succ (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    solverTrace pol S₀ πs (t + 1) =
      match solverTrace pol S₀ πs t with
      | none => none
      | some S =>
        match runWindow S with
        | .unsat _ _ => none
        | .sat _ => none
        | .conflict S' _ _ => some (applyPolicy pol S' (πs t)) := by
  rfl

/-- Predicate characterizing non-termination of `runSolverAux` via `solverTrace`. -/
theorem runSolverAux_is_timeout_iff {pol : ResetPolicy} {πs : ℕ → Equiv.Perm (Fin N)}
    {rem elapsed : ℕ} {S : SolverState N} :
    (∃ S_f, runSolverAux pol πs rem elapsed S = .timeout S_f) ↔
      (solverTrace pol S (fun j => πs (elapsed + j)) rem).isSome = true := by
  induction rem generalizing elapsed S with
  | zero => simp [runSolverAux, solverTrace]
  | succ rem ih =>
    unfold runSolverAux
    have hshift : ∀ t, solverTrace pol S (fun j => πs (elapsed + j)) (t + 1) =
        match runWindow S with
        | .unsat _ _ => none
        | .sat _ => none
        | .conflict S' _ _ =>
          solverTrace pol (applyPolicy pol S' (πs elapsed))
            (fun j => πs (elapsed + 1 + j)) t := by
      intro t
      induction t with
      | zero =>
        simp only [solverTrace, add_zero]
      | succ t iht =>
        rw [solverTrace, iht]
        cases hwin : runWindow S with
        | unsat _ _ => rfl
        | sat _ => rfl
        | conflict S' _ _ =>
          dsimp only
          rw [solverTrace]
          have hidx : elapsed + (t + 1) = elapsed + 1 + t := by omega
          rw [hidx]
    rw [hshift rem]
    cases hwin : runWindow S with
    | unsat _ _ => simp
    | sat _ => simp
    | conflict S' _ _ => exact ih

/-- Soundness for SAT: if `runSolverAux` returns `.sat M` starting from a state whose database
contains `φ`, then `φ` is satisfiable. -/
theorem runSolverAux_sat_satisfiable {pol : ResetPolicy} {πs : ℕ → Equiv.Perm (Fin N)}
    {rem elapsed : ℕ} {φ : CNF (Fin N)} {S : SolverState N} {M : List (TrailEntry N)}
    (hsub : ∀ c ∈ φ, c ∈ S.db) (hres : runSolverAux pol πs rem elapsed S = .sat M) :
    φ.Satisfiable := by
  induction rem generalizing elapsed S with
  | zero => simp [runSolverAux] at hres
  | succ rem ih =>
    unfold runSolverAux at hres
    have hspec := runWindow_spec S
    cases hwin : runWindow S with
    | unsat _ _ => simp [hwin] at hres
    | sat M' =>
      simp only [hwin, SolverResult.sat.injEq] at hres
      subst hres
      rw [hwin] at hspec
      rcases hspec with ⟨hinv, hfull, hnoconf⟩
      refine ⟨trailAssignment M', ?_⟩
      have heval := eval_trailAssignment_of_complete hinv.nodup hfull hnoconf
      rw [CNF.eval_eq_true_iff] at heval ⊢
      exact fun c hc => heval c (hsub c hc)
    | conflict S' learnt depth =>
      simp only [hwin] at hres
      rw [hwin] at hspec
      have hsub' : ∀ c ∈ φ, c ∈ (applyPolicy pol S' (πs elapsed)).db := by
        intro c hc
        rw [applyPolicy_db, hspec.1]
        exact List.mem_append_left _ (hsub c hc)
      exact ih hsub' hres

/-- Soundness for SAT: if `runSolver` returns `.sat M` on `φ`, then `φ` is satisfiable. -/
theorem runSolver_sat_satisfiable {pol : ResetPolicy} {T : ℕ} {φ : CNF (Fin N)}
    {π₀ : Equiv.Perm (Fin N)} {γ : ℝ} {πs : ℕ → Equiv.Perm (Fin N)} {M : List (TrailEntry N)}
    (hres : runSolver pol T (SolverState.init φ π₀ γ) πs = .sat M) :
    φ.Satisfiable :=
  runSolverAux_sat_satisfiable (fun _ h => h) hres

/-- **CDCL Resolution Simulation Theorem (general form)**: if `S.db` is already derived by a
resolution proof `ls` from `ψ`, and `runSolverAux` returns `.unsat k` within `rem` windows, then
`ψ` has a resolution refutation of size at most `ls.length + (k - elapsed + 1) * N`. -/
theorem runSolverAux_unsat_refutableInSize {pol : ResetPolicy} {πs : ℕ → Equiv.Perm (Fin N)}
    {rem elapsed k : ℕ} {ψ : CNF (Fin N)} {S : SolverState N} {ls : List (Clause (Fin N))}
    (hproof : ψ.IsProof ls) (hdb : ∀ c ∈ S.db, c ∈ ls)
    (hres : runSolverAux pol πs rem elapsed S = .unsat k) :
    elapsed ≤ k ∧ ψ.RefutableInSize (ls.length + (k - elapsed + 1) * N) := by
  induction rem generalizing elapsed S ls with
  | zero => simp [runSolverAux] at hres
  | succ rem ih =>
    unfold runSolverAux at hres
    have hspec := runWindow_spec S
    cases hwin : runWindow S with
    | sat _ => simp [hwin] at hres
    | unsat M' c =>
      simp only [hwin, SolverResult.unsat.injEq] at hres
      subst hres
      rw [hwin] at hspec
      rcases hspec with ⟨hinv', hcdb, hfals, hlv0⟩
      have ha := analyzeConflict_spec hproof hinv' hcdb hfals (S := Set.univ)
        (fun _ hr _ => hdb _ hr) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
      have hnil : (analyzeConflict M' c).1 = [] :=
        analyzeConflict_eq_nil_of_level_zero hinv' hcdb hfals hlv0
      refine ⟨le_rfl, (analyzeConflict M' c).2.1 ++ ls, ha.2.1, ?_, ?_⟩
      · rw [← hnil]
        exact ha.2.2.1
      · have hMlen : M'.length ≤ N := length_le_of_nodup_trailVars hinv'.nodup
        have hstep_le : (analyzeConflict M' c).2.1.length ≤ M'.length := ha.2.2.2.1
        simp only [List.length_append, Nat.sub_self, zero_add, one_mul]
        omega
    | conflict S' learnt depth =>
      simp only [hwin] at hres
      rw [hwin] at hspec
      rcases hspec with ⟨hdb', _, _, _, M', c, hinv', hcdb, hfals, _, rfl, _⟩
      have ha := analyzeConflict_spec hproof hinv' hcdb hfals (S := Set.univ)
        (fun _ hr _ => hdb _ hr) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
      set ls' := (analyzeConflict M' c).2.1 ++ ls
      have hdb_ls' : ∀ d ∈ (applyPolicy pol S' (πs elapsed)).db, d ∈ ls' := by
        intro d hd
        rw [applyPolicy_db, hdb'] at hd
        rcases List.mem_append.mp hd with hd1 | hd2
        · exact List.mem_append_right _ (hdb d hd1)
        · simp only [List.mem_singleton] at hd2
          subst hd2
          exact ha.2.2.1
      obtain ⟨hek, href⟩ := ih ha.2.1 hdb_ls' hres
      refine ⟨by omega, href.mono ?_⟩
      have hMlen : M'.length ≤ N := length_le_of_nodup_trailVars hinv'.nodup
      have hstep_le : (analyzeConflict M' c).2.1.length ≤ M'.length := ha.2.2.2.1
      have hls'_len : ls'.length ≤ ls.length + N := by
        simp only [ls', List.length_append]
        omega
      have hksub : k - elapsed = (k - (elapsed + 1)) + 1 := by omega
      rw [hksub]
      calc
        ls'.length + (k - (elapsed + 1) + 1) * N
          ≤ (ls.length + N) + (k - (elapsed + 1) + 1) * N := by omega
        _ = ls.length + (k - (elapsed + 1) + 1 + 1) * N := by ring

/-- **CDCL Resolution Simulation Theorem**: if `runSolver` returns `.unsat k` on `φ`, then `φ` has
a resolution refutation of size at most `φ.length + (k + 1) * N`. -/
theorem runSolver_unsat_refutableInSize {pol : ResetPolicy} {T k : ℕ} {φ : CNF (Fin N)}
    {π₀ : Equiv.Perm (Fin N)} {γ : ℝ} {πs : ℕ → Equiv.Perm (Fin N)}
    (hres : runSolver pol T (SolverState.init φ π₀ γ) πs = .unsat k) :
    φ.RefutableInSize (φ.length + (k + 1) * N) := by
  have ⟨_, href⟩ := runSolverAux_unsat_refutableInSize (isProof_self φ) (fun _ h => h) hres
  simpa using href

/-! ### Bounded-width clause counting cap `(2 * N + 1) ^ k` -/

/-- Decode a function `f : Fin k → Option (Literal (Fin N))` as the finite set of literals in its
range, which has cardinality at most `k`. -/
def decodeWidthLeClause {k : ℕ} (f : Fin k → Option (Literal (Fin N))) :
    Finset (Literal (Fin N)) :=
  Finset.univ.biUnion fun i => (f i).toFinset

/-- Every `s : Finset (Literal (Fin N))` of cardinality at most `k` lies in the image of
`decodeWidthLeClause`. -/
theorem exists_decodeWidthLeClause {k : ℕ} {s : Finset (Literal (Fin N))} (hs : s.card ≤ k) :
    ∃ f : Fin k → Option (Literal (Fin N)), decodeWidthLeClause f = s := by
  classical
  let l := s.toList
  have hlen : l.length = s.card := Finset.length_toList s
  refine ⟨fun i => l[i.1]?, ?_⟩
  ext x
  simp only [decodeWidthLeClause, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Option.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : x ∈ l := List.mem_of_getElem? hi
    exact Finset.mem_toList.mp hmem
  · intro hx
    have hmem : x ∈ l := Finset.mem_toList.mpr hx
    rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, rfl⟩
    refine ⟨⟨idx, by omega⟩, ?_⟩
    simp [List.getElem?_eq_getElem hidx]

/-- **Bounded-width clause counting bound**: the number of distinct literal sets (clauses up to
order and multiplicity) over `Fin N` of width at most `k` is at most `(2 * N + 1) ^ k`. -/
theorem card_width_le_clauses_le (N k : ℕ) :
    ((Finset.univ : Finset (Literal (Fin N))).powerset.filter (fun s => s.card ≤ k)).card ≤
      (2 * N + 1) ^ k := by
  have hsurj : Set.SurjOn (decodeWidthLeClause (N := N) (k := k))
      (Finset.univ : Finset (Fin k → Option (Literal (Fin N))))
      ((Finset.univ : Finset (Literal (Fin N))).powerset.filter (fun s => s.card ≤ k)) := by
    intro s hs
    simp only [Finset.coe_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Set.mem_ofPred_eq] at hs
    rcases exists_decodeWidthLeClause hs with ⟨f, hf⟩
    exact ⟨f, by simp, hf⟩
  have hcard := Finset.card_le_card_of_surjOn _ hsurj
  have hdom : (Finset.univ : Finset (Fin k → Option (Literal (Fin N)))).card = (2 * N + 1) ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]
    ring
  rwa [hdom] at hcard

/-- Number of conflict windows in `0 .. t - 1` along `solverTrace` that ended in a conflict at
decision depth at most `k`. -/
noncomputable def depthLeConflictCount (k : ℕ) (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    depthLeConflictCount k pol S₀ πs t +
      match solverTrace pol S₀ πs t with
      | none => 0
      | some S =>
        match runWindow S with
        | .conflict _ _ depth => if depth ≤ k then 1 else 0
        | _ => 0

/-- Base equation for `depthLeConflictCount` at `0`. -/
@[simp]
theorem depthLeConflictCount_zero (k : ℕ) (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) :
    depthLeConflictCount k pol S₀ πs 0 = 0 := by
  rfl

/-- Step equation for `depthLeConflictCount` at `t + 1`. -/
theorem depthLeConflictCount_succ (k : ℕ) (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    depthLeConflictCount k pol S₀ πs (t + 1) =
      depthLeConflictCount k pol S₀ πs t +
        match solverTrace pol S₀ πs t with
        | none => 0
        | some S =>
          match runWindow S with
          | .conflict _ _ depth => if depth ≤ k then 1 else 0
          | _ => 0 := by
  rfl

/-- The finset of all clauses of width `≤ k` currently present in `db`. -/
def widthLeClausesInDB (k : ℕ) (db : CNF (Fin N)) : Finset (Finset (Literal (Fin N))) :=
  (db.map List.toFinset).toFinset.filter fun s => s.card ≤ k

/-- **Bounded-width learning cap**: along any solver trajectory, while running at step `t` with
state `S`, the number of prior conflicts at depth `≤ k` is bounded by the growth in
`widthLeClausesInDB k`, hence is always at most `(2 * N + 1) ^ k`. -/
theorem depthLeConflictCount_le_card_growth (k : ℕ) (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    match solverTrace pol S₀ πs t with
    | none => depthLeConflictCount k pol S₀ πs t ≤ (2 * N + 1) ^ k
    | some S =>
      depthLeConflictCount k pol S₀ πs t + (widthLeClausesInDB k S₀.db).card ≤
        (widthLeClausesInDB k S.db).card ∧
      depthLeConflictCount k pol S₀ πs t ≤ (2 * N + 1) ^ k := by
  have hbound : ∀ db : CNF (Fin N), (widthLeClausesInDB k db).card ≤ (2 * N + 1) ^ k := fun db =>
    (Finset.card_le_card (fun s hs => by
      simp only [widthLeClausesInDB, Finset.mem_filter] at hs
      simp [hs.2])).trans (card_width_le_clauses_le N k)
  induction t with
  | zero =>
    simp only [solverTrace, depthLeConflictCount, zero_add]
    exact ⟨le_rfl, Nat.zero_le _⟩
  | succ t ih =>
    unfold solverTrace depthLeConflictCount
    cases htr : solverTrace pol S₀ πs t with
    | none =>
      rw [htr] at ih
      dsimp only
      simpa using ih
    | some S =>
      rw [htr] at ih
      dsimp only
      have hspec := runWindow_spec S
      cases hwin : runWindow S with
      | unsat _ _ =>
        dsimp only
        simpa using ih.2
      | sat _ =>
        dsimp only
        simpa using ih.2
      | conflict S' learnt depth =>
        dsimp only
        rw [hwin] at hspec
        rcases hspec with ⟨hdb', _, hwidth, hnotSub, _⟩
        have hdb_pol : (applyPolicy pol S' (πs t)).db = S.db ++ [learnt] := by
          rw [applyPolicy_db, hdb']
        by_cases hdk : depth ≤ k
        · simp only [hdk, ↓reduceIte]
          have hnotMem : learnt.toFinset ∉ widthLeClausesInDB k S.db := by
            intro hmem
            simp only [widthLeClausesInDB, Finset.mem_filter, List.mem_toFinset,
              List.mem_map] at hmem
            rcases hmem.1 with ⟨c₀, hc₀, heq⟩
            exact hnotSub c₀ hc₀ (by rw [heq])
          have hcard_lt : (widthLeClausesInDB k S.db).card + 1 ≤
              (widthLeClausesInDB k (applyPolicy pol S' (πs t)).db).card := by
            have hsub : insert learnt.toFinset (widthLeClausesInDB k S.db) ⊆
                widthLeClausesInDB k (applyPolicy pol S' (πs t)).db := by
              intro s hs
              rcases Finset.mem_insert.mp hs with rfl | hs'
              · simp only [widthLeClausesInDB, hdb_pol, Finset.mem_filter, List.mem_toFinset,
                  List.mem_map]
                exact ⟨⟨learnt, List.mem_append_right _ List.mem_cons_self, rfl⟩,
                  le_trans hwidth hdk⟩
              · simp only [widthLeClausesInDB, hdb_pol, Finset.mem_filter, List.mem_toFinset,
                  List.mem_map] at hs' ⊢
                rcases hs'.1 with ⟨c₀, hc₀, rfl⟩
                exact ⟨⟨c₀, List.mem_append_left _ hc₀, rfl⟩, hs'.2⟩
            have hle := Finset.card_le_card hsub
            rwa [Finset.card_insert_of_notMem hnotMem] at hle
          have h1 : depthLeConflictCount k pol S₀ πs t + 1 +
              (widthLeClausesInDB k S₀.db).card ≤
              (widthLeClausesInDB k (applyPolicy pol S' (πs t)).db).card := by omega
          exact ⟨h1, le_trans (by omega) (hbound (applyPolicy pol S' (πs t)).db)⟩
        · simp only [hdk, ↓reduceIte, add_zero]
          have hsub : widthLeClausesInDB k S.db ⊆
              widthLeClausesInDB k (applyPolicy pol S' (πs t)).db := by
            intro s hs
            simp only [widthLeClausesInDB, hdb_pol, Finset.mem_filter, List.mem_toFinset,
              List.mem_map] at hs ⊢
            rcases hs.1 with ⟨c₀, hc₀, rfl⟩
            exact ⟨⟨c₀, List.mem_append_left _ hc₀, rfl⟩, hs.2⟩
          have hcard_le := Finset.card_le_card hsub
          exact ⟨by omega, ih.2⟩

/-- Global cap: at every time step `t`, `depthLeConflictCount k pol S₀ πs t ≤ (2 * N + 1) ^ k`. -/
theorem depthLeConflictCount_le (k : ℕ) (pol : ResetPolicy) (S₀ : SolverState N)
    (πs : ℕ → Equiv.Perm (Fin N)) (t : ℕ) :
    depthLeConflictCount k pol S₀ πs t ≤ (2 * N + 1) ^ k := by
  have h := depthLeConflictCount_le_card_growth k pol S₀ πs t
  cases htr : solverTrace pol S₀ πs t with
  | none =>
    rw [htr] at h
    exact h
  | some S =>
    rw [htr] at h
    exact h.2

end VSIDSAndResets

end Papers.arxiv_2404_03753
