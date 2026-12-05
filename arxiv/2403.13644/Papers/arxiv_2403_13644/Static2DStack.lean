module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kåre von Geijer, Philippas Tsigas, "How to
   Relax Instantly: Elastic Relaxation of Concurrent Data Structures", arXiv:2403.13644,
   https://arxiv.org/abs/2403.13644. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Papers.arxiv_2403_13644.RelaxationSpec

/-!
# Static 2D Stack: One-Sided Window Bound and Out-of-Order Relaxation Bound

This module formalizes Appendix A (`\label{app:2Dc-stack-bound}`,
`main.tex`, lines 322–365) together with the static 2D stack
specialization in Section 4 (`main.tex`, line 289). Linearizability and bounded window-shift
progress are proved in `Papers.arxiv_2403_13644.Static2DStackLinearizability`.

## Main definitions

- `TaggedStackItem`, `Static2DStackState`, `Static2DStackAction`, `Static2DStackTr`,
  `static2DStackLTS`: operational model of the static 2D stack (`2Dc-Stack`) over `width`
  sub-stacks with window parameters `depth` and `shift` as a `Cslib.LTS`, capturing concurrent
  window-boundary observations (`observeFull`, `observeEmpty`), window shifts (`shiftUp`,
  `shiftDown`), LIFO sub-stack `push`/`pop`, and linearizable empty returns (`popEmpty`).
- `OneSidedBound`: the two-disjunct sub-stack height invariant of Lemma
  `\label{lemma:substack-onesided-bound}` (`main.tex:340-342`).
- `Static2DStackState.rankError`: exact number of live items pushed strictly after a given
  timestamp across all sub-stacks (`main.tex:359`).
- `static2DStackTightBound` and `static2DStackStatedBound`: the tighter proof bound
  `(depth + 2 * shift + ((depth - 1) / shift) * shift) * (width - 1)` (`main.tex:363`) and the
  stated Theorem `\label{thm:original_six}` bound
  `(2 * depth + 2 * shift + ((depth - 1) / shift) * shift) * (width - 1)` (`main.tex:352`).

## Main results

- `substack_onesided_bound` (Lemma `\label{lemma:substack-onesided-bound}`, `main.tex:340-346`):
  every reachable state of `static2DStackLTS` satisfies `OneSidedBound depth shift s`.
- `static2DStack_rankError_le_tight` (`main.tex:363`) and `static2DStack_rankError_le`
  (Theorem `\label{thm:original_six}`, `main.tex:348-354`): upper bounds on the rank error of
  every `pop` step from any reachable state.
- `static2DStackTightBound_half_depth` (`main.tex:289`): when `depth = 2 * shift` (`0 < shift`),
  `2 * static2DStackTightBound width depth shift = 5 * depth * (width - 1)`, i.e.
  `2.5 * depth * (width - 1)`.
-/

public section

namespace Papers.arxiv_2403_13644

open Cslib

universe u

/-! ### Operational Model (`Cslib.LTS`) of the Static 2D Stack -/

/-- A stack entry storing a user payload `val : α` together with its unique linearization push
timestamp `pushTime : ℕ`. -/
@[ext]
structure TaggedStackItem (α : Type u) where
  /-- Payload stored on a sub-stack. -/
  val : α
  /-- Strictly increasing timestamp assigned when the item is pushed. -/
  pushTime : ℕ
  deriving DecidableEq

/-- Global linearized state of a static 2D stack (`2Dc-Stack`, `main.tex:250, 256, 338`) over
`width` LIFO sub-stacks. -/
@[ext]
structure Static2DStackState (α : Type u) (width : ℕ) where
  /-- The `width` LIFO sub-stacks; the head of `subStacks j` is the top item at 1-indexed row
  `(subStacks j).length`. -/
  subStacks : Fin width → List (TaggedStackItem α)
  /-- Upper row boundary `Win^{max}` of the active window. -/
  wMax : ℤ
  /-- Sub-stacks already observed at height `≥ wMax` during the current window. -/
  seenFull : Fin width → Prop
  /-- Sub-stacks already observed at height `≤ wMin` during the current window. -/
  seenEmpty : Fin width → Prop
  /-- Monotone linearization counter assigning strictly increasing push timestamps. -/
  clock : ℕ

namespace Static2DStackState

variable {α : Type u} {width : ℕ}

/-- Lower row boundary `Win^{min} ≡ Win^{max} - depth` (`main.tex:250`). -/
def wMin (s : Static2DStackState α width) (depth : ℕ) : ℤ :=
  s.wMax - (depth : ℤ)

/-- Number of items `N_j` currently on sub-stack `j` (`main.tex:338`). -/
def height (s : Static2DStackState α width) (j : Fin width) : ℕ :=
  (s.subStacks j).length

/-- Initial empty state of the static 2D stack with window `[0, depth]` (`wMax = depth`,
`wMin = 0`, all sub-stacks empty). -/
def init (width depth : ℕ) : Static2DStackState α width where
  subStacks := fun _ ↦ []
  wMax := (depth : ℤ)
  seenFull := fun _ ↦ False
  seenEmpty := fun _ ↦ False
  clock := 0

@[simp]
theorem init_subStacks (width depth : ℕ) (j : Fin width) :
    (init (α := α) width depth).subStacks j = [] := by
  rfl

@[simp]
theorem init_height (width depth : ℕ) (j : Fin width) :
    (init (α := α) width depth).height j = 0 := by
  rfl

@[simp]
theorem init_wMax (width depth : ℕ) :
    (init (α := α) width depth).wMax = (depth : ℤ) := by
  rfl

@[simp]
theorem init_wMin (width depth : ℕ) :
    (init (α := α) width depth).wMin depth = 0 := by
  dsimp [wMin, init]
  omega

/-- Number of live items on sub-stack `j` pushed strictly after timestamp `t`. -/
def subStackRankCount (s : Static2DStackState α width) (j : Fin width) (t : ℕ) : ℕ :=
  ((s.subStacks j).filter (fun e ↦ decide (t < e.pushTime))).length

/-- Total rank error of popping an item pushed at timestamp `t` in state `s`: the number of live
items across all `width` sub-stacks pushed strictly after `t` (`main.tex:359`). -/
def rankError (s : Static2DStackState α width) (t : ℕ) : ℕ :=
  ((List.finRange width).map (fun j ↦ s.subStackRankCount j t)).sum

theorem wMin_eq (s : Static2DStackState α width) (depth : ℕ) :
    s.wMin depth = s.wMax - (depth : ℤ) := by
  rfl

theorem height_eq (s : Static2DStackState α width) (j : Fin width) :
    s.height j = (s.subStacks j).length := by
  rfl

theorem rankError_eq (s : Static2DStackState α width) (t : ℕ) :
    s.rankError t =
      ((List.finRange width).map
        (fun j ↦ ((s.subStacks j).filter (fun e ↦ decide (t < e.pushTime))).length)).sum := by
  rfl

end Static2DStackState

/-- Transition actions of the static 2D stack operational model (`main.tex:250, 256, 289`). -/
inductive Static2DStackAction (α : Type u) (width : ℕ) where
  /-- Push payload `v` onto sub-stack `j` at row `N_j + 1 ≤ Win^{max}`. -/
  | push (j : Fin width) (v : α)
  /-- Pop payload `v` from the top of sub-stack `j` at row `N_j > Win^{min}`. -/
  | pop (j : Fin width) (v : α)
  /-- Linearizable empty pop when all sub-stacks are empty (`main.tex:289`). -/
  | popEmpty
  /-- Concurrent scan step observing sub-stack `j` at height `N_j ≥ Win^{max}`. -/
  | observeFull (j : Fin width)
  /-- Concurrent scan step observing sub-stack `j` at height `N_j ≤ Win^{min}`. -/
  | observeEmpty (j : Fin width)
  /-- Atomic window shift upward by `shift` after all sub-stacks were observed full. -/
  | shiftUp
  /-- Atomic window shift downward by `shift` after all sub-stacks were observed empty. -/
  | shiftDown
  deriving DecidableEq

/-- Transition relation of the static 2D stack (`2Dc-Stack`) with window parameters `depth` and
`shift` (`main.tex:250, 256, 289, 338`). -/
inductive Static2DStackTr {α : Type u} {width : ℕ} (depth shift : ℕ) :
    Static2DStackState α width → Static2DStackAction α width →
      Static2DStackState α width → Prop where
  /-- Push `v` onto sub-stack `j` when `N_j + 1 ≤ Win^{max}` (equivalently `N_j < Win^{max}`). -/
  | push (s : Static2DStackState α width) (j : Fin width) (v : α)
      (hvalid : (s.height j : ℤ) < s.wMax) :
      Static2DStackTr depth shift s (.push j v)
        { s with
          subStacks := Function.update s.subStacks j (⟨v, s.clock⟩ :: s.subStacks j)
          clock := s.clock + 1 }
  /-- Pop the top item `e` (`e.val = v`) of sub-stack `j` when `N_j > Win^{min}`. -/
  | pop (s : Static2DStackState α width) (j : Fin width) (e : TaggedStackItem α)
      (rest : List (TaggedStackItem α))
      (htop : s.subStacks j = e :: rest)
      (hvalid : s.wMin depth < (s.height j : ℤ)) :
      Static2DStackTr depth shift s (.pop j e.val)
        { s with subStacks := Function.update s.subStacks j rest }
  /-- Linearizable empty pop when every sub-stack is empty (`main.tex:289`). -/
  | popEmpty (s : Static2DStackState α width) (hempty : ∀ j, s.subStacks j = []) :
      Static2DStackTr depth shift s .popEmpty s
  /-- Record that sub-stack `j` was observed at height `N_j ≥ Win^{max}` during the current
  window. -/
  | observeFull (s : Static2DStackState α width) (j : Fin width)
      (hfull : s.wMax ≤ (s.height j : ℤ)) :
      Static2DStackTr depth shift s (.observeFull j)
        { s with seenFull := fun i ↦ s.seenFull i ∨ i = j }
  /-- Record that sub-stack `j` was observed at height `N_j ≤ Win^{min}` during the current
  window. -/
  | observeEmpty (s : Static2DStackState α width) (j : Fin width)
      (hempty : (s.height j : ℤ) ≤ s.wMin depth) :
      Static2DStackTr depth shift s (.observeEmpty j)
        { s with seenEmpty := fun i ↦ s.seenEmpty i ∨ i = j }
  /-- Shift the window upward by `shift` once every sub-stack has been observed full. -/
  | shiftUp (s : Static2DStackState α width) (hall : ∀ j, s.seenFull j) :
      Static2DStackTr depth shift s .shiftUp
        { s with
          wMax := s.wMax + (shift : ℤ)
          seenFull := fun _ ↦ False
          seenEmpty := fun _ ↦ False }
  /-- Shift the window downward by `shift` once every sub-stack has been observed empty and
  `Win^{min} ≥ shift`. -/
  | shiftDown (s : Static2DStackState α width)
      (hall : ∀ j, s.seenEmpty j) (hge : (shift : ℤ) ≤ s.wMin depth) :
      Static2DStackTr depth shift s .shiftDown
        { s with
          wMax := s.wMax - (shift : ℤ)
          seenFull := fun _ ↦ False
          seenEmpty := fun _ ↦ False }

/-- The static 2D stack (`2Dc-Stack`) as a canonical `Cslib.LTS`. -/
def static2DStackLTS (α : Type u) (width depth shift : ℕ) :
    LTS (Static2DStackState α width) (Static2DStackAction α width) where
  Tr := Static2DStackTr depth shift

@[simp]
theorem static2DStackLTS_tr_iff {α : Type u} {width depth shift : ℕ}
    {s s' : Static2DStackState α width} {a : Static2DStackAction α width} :
    (static2DStackLTS α width depth shift).Tr s a s' ↔ Static2DStackTr depth shift s a s' := by
  rfl

/-- Reachability of state `s` from the initial empty static 2D stack state. -/
def Static2DStackReachable {α : Type u} (width depth shift : ℕ)
    (s : Static2DStackState α width) : Prop :=
  (static2DStackLTS α width depth shift).CanReach (Static2DStackState.init width depth) s

theorem static2DStackReachable_of_mtr {α : Type u} {width depth shift : ℕ}
    {μs : List (Static2DStackAction α width)} {s : Static2DStackState α width}
    (hmtr : (static2DStackLTS α width depth shift).MTr
      (Static2DStackState.init width depth) μs s) :
    Static2DStackReachable width depth shift s :=
  ⟨μs, hmtr⟩

/-! ### Lemma `\label{lemma:substack-onesided-bound}` (`main.tex:340–346`) -/

/-- **One-sided sub-stack height invariant** (`main.tex:340–342`, Lemma
`\label{lemma:substack-onesided-bound}`): either every sub-stack satisfies
`Win^{min} - shift ≤ N_j ≤ Win^{max}`, or every sub-stack satisfies
`Win^{min} ≤ N_j ≤ Win^{max} + shift`. -/
def OneSidedBound {α : Type u} {width : ℕ} (depth shift : ℕ)
    (s : Static2DStackState α width) : Prop :=
  (∀ j, s.wMin depth - (shift : ℤ) ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax) ∨
  (∀ j, s.wMin depth ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax + (shift : ℤ))

theorem oneSidedBound_iff {α : Type u} {width : ℕ} {depth shift : ℕ}
    {s : Static2DStackState α width} :
    OneSidedBound depth shift s ↔
      (∀ j, s.wMin depth - (shift : ℤ) ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax) ∨
      (∀ j, s.wMin depth ≤ (s.height j : ℤ) ∧ (s.height j : ℤ) ≤ s.wMax + (shift : ℤ)) := by
  rfl

/-- Inductive lifetime invariant connecting the rows of any two simultaneously live items `x` and
`y` pushed with `x.pushTime < y.pushTime` via the window lower bound `m * shift` active when `y`
was pushed. -/
def LifetimeBound {α : Type u} {width : ℕ} (depth shift : ℕ)
    (s : Static2DStackState α width) : Prop :=
  ∀ (jx jy : Fin width) (px : ℕ) (hpx : px < (s.subStacks jx).length)
    (py : ℕ) (hpy : py < (s.subStacks jy).length),
    (s.subStacks jx)[px].pushTime < (s.subStacks jy)[py].pushTime →
    ∃ m : ℤ,
      m * (shift : ℤ) ≤ (((s.subStacks jy).length - py : ℕ) : ℤ) - 1 ∧
      (((s.subStacks jx).length - px : ℕ) : ℤ) ≤ m * (shift : ℤ) + (depth : ℤ) + (shift : ℤ)

/-- Full inductive invariant preserved by every transition of `static2DStackLTS`. -/
structure Static2DStackInv {α : Type u} {width : ℕ} (depth shift : ℕ)
    (s : Static2DStackState α width) : Prop where
  /-- One-sided window height bound (Lemma `\label{lemma:substack-onesided-bound}`). -/
  oneSided : OneSidedBound depth shift s
  /-- Any sub-stack observed full during the current window remains at height `≥ Win^{min}`. -/
  seenFull_bound : ∀ j, s.seenFull j → s.wMin depth ≤ (s.height j : ℤ)
  /-- Any sub-stack observed empty during the current window remains at height `≤ Win^{max}`. -/
  seenEmpty_bound : ∀ j, s.seenEmpty j → (s.height j : ℤ) ≤ s.wMax
  /-- Window boundaries stay aligned to the grid `depth + ℤ * shift`. -/
  wMax_grid : ∃ q : ℤ, s.wMax = (depth : ℤ) + q * (shift : ℤ)
  /-- Each sub-stack maintains strictly decreasing push timestamps from top to bottom. -/
  sorted : ∀ j, (s.subStacks j).Pairwise (fun a b ↦ b.pushTime < a.pushTime)
  /-- All live item timestamps precede `s.clock`. -/
  clock_lt : ∀ j, ∀ e ∈ s.subStacks j, e.pushTime < s.clock
  /-- Distinct sub-stacks hold items with pairwise distinct push timestamps. -/
  disjoint_times : ∀ j₁ j₂, j₁ ≠ j₂ →
    ∀ e₁ ∈ s.subStacks j₁, ∀ e₂ ∈ s.subStacks j₂, e₁.pushTime ≠ e₂.pushTime
  /-- Pairwise lifetime window lower-bound coupling between earlier and later live items. -/
  lifetime : LifetimeBound depth shift s

/-- The initial empty state satisfies `Static2DStackInv`. -/
theorem static2DStackInv_init {α : Type u} (width depth shift : ℕ) :
    Static2DStackInv (α := α) (width := width) depth shift
      (Static2DStackState.init width depth) where
  oneSided := Or.inl fun j ↦ by
    simp only [Static2DStackState.init_wMin, Static2DStackState.init_height,
      Static2DStackState.init_wMax]
    omega
  seenFull_bound := fun _ h ↦ False.elim h
  seenEmpty_bound := fun _ h ↦ False.elim h
  wMax_grid := ⟨0, by simp [Static2DStackState.init_wMax]⟩
  sorted := fun _ ↦ List.Pairwise.nil
  clock_lt := fun _ _ h ↦ by cases h
  disjoint_times := fun _ _ _ _ h ↦ by cases h
  lifetime := fun _ _ _ hpx ↦ by simp [Static2DStackState.init] at hpx

/-- Every transition of `static2DStackLTS` preserves `Static2DStackInv`. -/
theorem static2DStackInv_step {α : Type u} {width : ℕ} {depth shift : ℕ}
    {s s' : Static2DStackState α width} {a : Static2DStackAction α width}
    (htr : (static2DStackLTS α width depth shift).Tr s a s')
    (hinv : Static2DStackInv depth shift s) : Static2DStackInv depth shift s' := by
  rw [static2DStackLTS_tr_iff] at htr
  cases htr with
  | push j v hvalid =>
    have hheight : ∀ i,
        ({ s with
          subStacks := Function.update s.subStacks j (⟨v, s.clock⟩ :: s.subStacks j)
          clock := s.clock + 1 } : Static2DStackState α width).height i =
        if i = j then s.height j + 1 else s.height i := by
      intro i
      dsimp only [Static2DStackState.height]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨?_, ?_, ?_, hinv.wMax_grid, ?_, ?_, ?_, ?_⟩
    · rcases hinv.oneSided with hL | hH
      · refine Or.inl fun i ↦ ?_
        rw [hheight i]
        have hi := hL i
        dsimp only [Static2DStackState.wMin] at hi ⊢
        split_ifs with hij
        · subst hij; omega
        · exact hi
      · refine Or.inr fun i ↦ ?_
        rw [hheight i]
        have hi := hH i
        dsimp only [Static2DStackState.wMin] at hi ⊢
        split_ifs with hij
        · subst hij; omega
        · exact hi
    · intro i hsf
      rw [hheight i]
      have hi := hinv.seenFull_bound i hsf
      dsimp only [Static2DStackState.wMin] at hi ⊢
      split_ifs with hij
      · subst hij; omega
      · exact hi
    · intro i hse
      rw [hheight i]
      have hi := hinv.seenEmpty_bound i hse
      dsimp only
      split_ifs with hij
      · subst hij; omega
      · exact hi
    · intro i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.pairwise_cons]
        exact ⟨fun b hb ↦ hinv.clock_lt i b hb, hinv.sorted i⟩
      · simp only [Function.update_of_ne hij]
        exact hinv.sorted i
    · intro i e he
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, List.mem_cons] at he
        rcases he with rfl | he'
        · dsimp only; omega
        · exact Nat.lt_succ_of_lt (hinv.clock_lt i e he')
      · simp only [Function.update_of_ne hij] at he
        exact Nat.lt_succ_of_lt (hinv.clock_lt i e he)
    · intro j₁ j₂ hne e₁ he₁ e₂ he₂
      by_cases h1 : j₁ = j
      · subst h1
        have h2 : j₂ ≠ j₁ := hne.symm
        simp only [Function.update_self, List.mem_cons] at he₁
        simp only [Function.update_of_ne h2] at he₂
        rcases he₁ with rfl | he₁'
        · have hlt := hinv.clock_lt j₂ e₂ he₂
          dsimp only; omega
        · exact hinv.disjoint_times j₁ j₂ hne e₁ he₁' e₂ he₂
      · by_cases h2 : j₂ = j
        · subst h2
          simp only [Function.update_of_ne h1] at he₁
          simp only [Function.update_self, List.mem_cons] at he₂
          rcases he₂ with rfl | he₂'
          · have hlt := hinv.clock_lt j₁ e₁ he₁
            dsimp only; omega
          · exact hinv.disjoint_times j₁ j₂ hne e₁ he₁ e₂ he₂'
        · simp only [Function.update_of_ne h1] at he₁
          simp only [Function.update_of_ne h2] at he₂
          exact hinv.disjoint_times j₁ j₂ hne e₁ he₁ e₂ he₂
    · intro jx jy px hpx py hpy hlt
      dsimp only at hpx hpy hlt ⊢
      obtain ⟨q, hq⟩ := hinv.wMax_grid
      by_cases hjy : jy = j
      · subst hjy
        cases py with
        | zero =>
          have hrow_y :
              (Function.update s.subStacks jy (⟨v, s.clock⟩ :: s.subStacks jy) jy).length - 0 =
                s.height jy + 1 := by
            simp [Static2DStackState.height]
          have hrow_x_le :
              (Function.update s.subStacks jy (⟨v, s.clock⟩ :: s.subStacks jy) jx).length - px ≤
                s.height jx := by
            by_cases hjx : jx = jy
            · subst hjx
              cases px with
              | zero =>
                simp only [Function.update_self, List.getElem_cons_zero] at hlt
                omega
              | succ px' =>
                simp only [Function.update_self, List.length_cons, Static2DStackState.height]
                omega
            · simp only [Function.update_of_ne hjx, Static2DStackState.height]
              omega
          rcases hinv.oneSided with hL | hH
          · refine ⟨q - 1, ?_, ?_⟩
            · have hy := (hL jy).1
              dsimp only [Static2DStackState.wMin] at hy
              rw [hrow_y]
              have hmul : (q - 1) * (shift : ℤ) = q * (shift : ℤ) - (shift : ℤ) := by
                rw [Int.sub_mul, Int.one_mul]
              omega
            · have hx := (hL jx).2
              have hmul : (q - 1) * (shift : ℤ) = q * (shift : ℤ) - (shift : ℤ) := by
                rw [Int.sub_mul, Int.one_mul]
              omega
          · refine ⟨q, ?_, ?_⟩
            · have hy := (hH jy).1
              dsimp only [Static2DStackState.wMin] at hy
              rw [hrow_y]
              omega
            · have hx := (hH jx).2
              omega
        | succ py' =>
          have hpy' : py' < (s.subStacks jy).length := by
            simp only [Function.update_self, List.length_cons] at hpy; omega
          have hylt : (s.subStacks jy)[py'].pushTime < s.clock :=
            hinv.clock_lt jy _ (List.getElem_mem hpy')
          by_cases hjx : jx = jy
          · subst hjx
            cases px with
            | zero =>
              simp only [Function.update_self, List.getElem_cons_zero,
                List.getElem_cons_succ] at hlt
              omega
            | succ px' =>
              have hpx' : px' < (s.subStacks jx).length := by
                simp only [Function.update_self, List.length_cons] at hpx; omega
              have hlt' : (s.subStacks jx)[px'].pushTime < (s.subStacks jx)[py'].pushTime := by
                simpa using hlt
              obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jx px' hpx' py' hpy' hlt'
              refine ⟨m, ?_, ?_⟩ <;> simp only [Function.update_self, List.length_cons] <;> omega
          · have hpx' : px < (s.subStacks jx).length := by
              simpa [Function.update_of_ne hjx] using hpx
            have hlt' : (s.subStacks jx)[px].pushTime < (s.subStacks jy)[py'].pushTime := by
              simpa [Function.update_of_ne hjx] using hlt
            obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy px hpx' py' hpy' hlt'
            refine ⟨m, ?_, ?_⟩
            · simp only [Function.update_self, List.length_cons]; omega
            · simpa [Function.update_of_ne hjx] using hm2
      · have hpy' : py < (s.subStacks jy).length := by
          simpa [Function.update_of_ne hjy] using hpy
        have hylt : (s.subStacks jy)[py].pushTime < s.clock :=
          hinv.clock_lt jy _ (List.getElem_mem hpy')
        by_cases hjx : jx = j
        · subst hjx
          cases px with
          | zero =>
            simp only [Function.update_self, Function.update_of_ne hjy,
              List.getElem_cons_zero] at hlt
            omega
          | succ px' =>
            have hpx' : px' < (s.subStacks jx).length := by
              simp only [Function.update_self, List.length_cons] at hpx; omega
            have hlt' : (s.subStacks jx)[px'].pushTime < (s.subStacks jy)[py].pushTime := by
              simpa [Function.update_of_ne hjy] using hlt
            obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy px' hpx' py hpy' hlt'
            refine ⟨m, ?_, ?_⟩
            · simpa [Function.update_of_ne hjy] using hm1
            · simp only [Function.update_self, List.length_cons]; omega
        · have hpx' : px < (s.subStacks jx).length := by
            simpa [Function.update_of_ne hjx] using hpx
          have hlt' : (s.subStacks jx)[px].pushTime < (s.subStacks jy)[py].pushTime := by
            simpa [Function.update_of_ne hjx, Function.update_of_ne hjy] using hlt
          obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy px hpx' py hpy' hlt'
          refine ⟨m, ?_, ?_⟩
          · simpa [Function.update_of_ne hjy] using hm1
          · simpa [Function.update_of_ne hjx] using hm2
  | pop j e rest htop hvalid =>
    have hheight_j : s.height j = rest.length + 1 := by
      dsimp only [Static2DStackState.height]
      rw [htop, List.length_cons]
    have hheight : ∀ i,
        ({ s with subStacks := Function.update s.subStacks j rest } :
          Static2DStackState α width).height i =
        if i = j then rest.length else s.height i := by
      intro i
      dsimp only [Static2DStackState.height]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    refine ⟨?_, ?_, ?_, hinv.wMax_grid, ?_, ?_, ?_, ?_⟩
    · rcases hinv.oneSided with hL | hH
      · refine Or.inl fun i ↦ ?_
        rw [hheight i]
        have hi := hL i
        dsimp only [Static2DStackState.wMin] at hi hvalid ⊢
        split_ifs with hij
        · subst hij; omega
        · exact hi
      · refine Or.inr fun i ↦ ?_
        rw [hheight i]
        have hi := hH i
        dsimp only [Static2DStackState.wMin] at hi hvalid ⊢
        split_ifs with hij
        · subst hij; omega
        · exact hi
    · intro i hsf
      rw [hheight i]
      have hi := hinv.seenFull_bound i hsf
      dsimp only [Static2DStackState.wMin] at hi hvalid ⊢
      split_ifs with hij
      · subst hij; omega
      · exact hi
    · intro i hse
      rw [hheight i]
      have hi := hinv.seenEmpty_bound i hse
      dsimp only
      split_ifs with hij
      · subst hij; omega
      · exact hi
    · intro i
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        have hs := hinv.sorted i
        rw [htop, List.pairwise_cons] at hs
        exact hs.2
      · simp only [Function.update_of_ne hij]
        exact hinv.sorted i
    · intro i x hx
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self] at hx
        exact hinv.clock_lt i x (htop ▸ List.mem_cons_of_mem e hx)
      · simp only [Function.update_of_ne hij] at hx
        exact hinv.clock_lt i x hx
    · intro j₁ j₂ hne e₁ he₁ e₂ he₂
      have hmem : ∀ i x, x ∈ Function.update s.subStacks j rest i → x ∈ s.subStacks i := by
        intro i x hx
        by_cases hij : i = j
        · subst hij
          simp only [Function.update_self] at hx
          exact htop ▸ List.mem_cons_of_mem e hx
        · simpa [Function.update_of_ne hij] using hx
      exact hinv.disjoint_times j₁ j₂ hne e₁ (hmem j₁ e₁ he₁) e₂ (hmem j₂ e₂ he₂)
    · intro jx jy px hpx py hpy hlt
      dsimp only at hpx hpy hlt ⊢
      by_cases hjx : jx = j
      · subst hjx
        have hpx_rest : px < rest.length := by simpa [Function.update_self] using hpx
        have hpx' : px + 1 < (s.subStacks jx).length := by rw [htop, List.length_cons]; omega
        by_cases hjy : jy = jx
        · subst hjy
          have hpy_rest : py < rest.length := by simpa [Function.update_self] using hpy
          have hpy' : py + 1 < (s.subStacks jy).length := by rw [htop, List.length_cons]; omega
          have hlt' : (s.subStacks jy)[px + 1].pushTime < (s.subStacks jy)[py + 1].pushTime := by
            have hx_eq : (s.subStacks jy)[px + 1] = rest[px] := by
              have h1 : (s.subStacks jy)[px + 1] = (e :: rest)[px + 1] := by simp [htop]
              simpa using h1
            have hy_eq : (s.subStacks jy)[py + 1] = rest[py] := by
              have h1 : (s.subStacks jy)[py + 1] = (e :: rest)[py + 1] := by simp [htop]
              simpa using h1
            simpa [hx_eq, hy_eq] using hlt
          obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jy jy (px + 1) hpx' (py + 1) hpy' hlt'
          rw [htop, List.length_cons] at hm1 hm2
          refine ⟨m, ?_, ?_⟩ <;> simp only [Function.update_self] <;> omega
        · have hpy' : py < (s.subStacks jy).length := by
            simpa [Function.update_of_ne hjy] using hpy
          have hlt' : (s.subStacks jx)[px + 1].pushTime < (s.subStacks jy)[py].pushTime := by
            have hx_eq : (s.subStacks jx)[px + 1] = rest[px] := by
              have h1 : (s.subStacks jx)[px + 1] = (e :: rest)[px + 1] := by simp [htop]
              simpa using h1
            simpa [Function.update_of_ne hjy, hx_eq] using hlt
          obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy (px + 1) hpx' py hpy' hlt'
          rw [htop, List.length_cons] at hm2
          refine ⟨m, ?_, ?_⟩
          · simpa [Function.update_of_ne hjy] using hm1
          · simp only [Function.update_self]; omega
      · have hpx' : px < (s.subStacks jx).length := by
          simpa [Function.update_of_ne hjx] using hpx
        by_cases hjy : jy = j
        · subst hjy
          have hpy_rest : py < rest.length := by simpa [Function.update_self] using hpy
          have hpy' : py + 1 < (s.subStacks jy).length := by rw [htop, List.length_cons]; omega
          have hlt' : (s.subStacks jx)[px].pushTime < (s.subStacks jy)[py + 1].pushTime := by
            have hy_eq : (s.subStacks jy)[py + 1] = rest[py] := by
              have h1 : (s.subStacks jy)[py + 1] = (e :: rest)[py + 1] := by simp [htop]
              simpa using h1
            simpa [Function.update_of_ne hjx, hy_eq] using hlt
          obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy px hpx' (py + 1) hpy' hlt'
          rw [htop, List.length_cons] at hm1
          refine ⟨m, ?_, ?_⟩
          · simp only [Function.update_self]; omega
          · simpa [Function.update_of_ne hjx] using hm2
        · have hpy' : py < (s.subStacks jy).length := by
            simpa [Function.update_of_ne hjy] using hpy
          have hlt' : (s.subStacks jx)[px].pushTime < (s.subStacks jy)[py].pushTime := by
            simpa [Function.update_of_ne hjx, Function.update_of_ne hjy] using hlt
          obtain ⟨m, hm1, hm2⟩ := hinv.lifetime jx jy px hpx' py hpy' hlt'
          refine ⟨m, ?_, ?_⟩
          · simpa [Function.update_of_ne hjy] using hm1
          · simpa [Function.update_of_ne hjx] using hm2
  | popEmpty _ =>
    exact hinv
  | observeFull j hfull =>
    refine ⟨hinv.oneSided, ?_, hinv.seenEmpty_bound, hinv.wMax_grid, hinv.sorted,
      hinv.clock_lt, hinv.disjoint_times, hinv.lifetime⟩
    intro i hi
    rcases hi with hsf | rfl
    · exact hinv.seenFull_bound i hsf
    · dsimp only [Static2DStackState.wMin, Static2DStackState.height] at hfull ⊢; omega
  | observeEmpty j hempty =>
    refine ⟨hinv.oneSided, hinv.seenFull_bound, ?_, hinv.wMax_grid, hinv.sorted,
      hinv.clock_lt, hinv.disjoint_times, hinv.lifetime⟩
    intro i hi
    rcases hi with hse | rfl
    · exact hinv.seenEmpty_bound i hse
    · dsimp only [Static2DStackState.wMin, Static2DStackState.height] at hempty ⊢; omega
  | shiftUp hall =>
    obtain ⟨q, hq⟩ := hinv.wMax_grid
    refine ⟨?_, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, ?_, hinv.sorted,
      hinv.clock_lt, hinv.disjoint_times, hinv.lifetime⟩
    · refine Or.inl fun i ↦ ?_
      have hlo := hinv.seenFull_bound i (hall i)
      have hhi : (s.height i : ℤ) ≤ s.wMax + (shift : ℤ) := by
        rcases hinv.oneSided with hL | hH
        · have := (hL i).2; omega
        · exact (hH i).2
      dsimp only [Static2DStackState.wMin, Static2DStackState.height] at hlo hhi ⊢
      omega
    · refine ⟨q + 1, ?_⟩
      dsimp only
      rw [hq, Int.add_mul, Int.one_mul]
      omega
  | shiftDown hall _ =>
    obtain ⟨q, hq⟩ := hinv.wMax_grid
    refine ⟨?_, fun _ h ↦ False.elim h, fun _ h ↦ False.elim h, ?_, hinv.sorted,
      hinv.clock_lt, hinv.disjoint_times, hinv.lifetime⟩
    · refine Or.inr fun i ↦ ?_
      have hhi := hinv.seenEmpty_bound i (hall i)
      have hlo : s.wMin depth - (shift : ℤ) ≤ (s.height i : ℤ) := by
        rcases hinv.oneSided with hL | hH
        · exact (hL i).1
        · have := (hH i).1; omega
      dsimp only [Static2DStackState.wMin, Static2DStackState.height] at hlo hhi ⊢
      omega
    · refine ⟨q - 1, ?_⟩
      dsimp only
      rw [hq, Int.sub_mul, Int.one_mul]
      omega

/-- Every reachable state of `static2DStackLTS` satisfies `Static2DStackInv`. -/
theorem static2DStackInv_of_reachable {α : Type u} {width depth shift : ℕ}
    {s : Static2DStackState α width} (hs : Static2DStackReachable width depth shift s) :
    Static2DStackInv depth shift s := by
  obtain ⟨μs, hmtr⟩ := hs
  exact LTS.mtrInv_of_trInv (fun _ _ _ htr hinv ↦ static2DStackInv_step htr hinv) _ μs s hmtr
    (static2DStackInv_init width depth shift)

/-- **Lemma `\label{lemma:substack-onesided-bound}`** (`main.tex:340–346`, equivalent to Lemma 4
in Rukundo et al.): in every reachable state of the static 2D stack, either
`∀ j, Win^{min} - shift ≤ N_j ≤ Win^{max}` or `∀ j, Win^{min} ≤ N_j ≤ Win^{max} + shift`. -/
theorem substack_onesided_bound {α : Type u} {width depth shift : ℕ}
    {s : Static2DStackState α width} (hs : Static2DStackReachable width depth shift s) :
    OneSidedBound depth shift s :=
  (static2DStackInv_of_reachable hs).oneSided

/-! ### Theorem `\label{thm:original_six}` (`main.tex:348–365`) and Section 4 Specialization -/

/-- Tighter out-of-order bound established by the proof in Appendix A (`main.tex:363`):
`(depth + 2 * shift + ⌊(depth - 1) / shift⌋ * shift) * (width - 1)`. -/
def static2DStackTightBound (width depth shift : ℕ) : ℕ :=
  (depth + 2 * shift + ((depth - 1) / shift) * shift) * (width - 1)

/-- Exact out-of-order bound printed in Theorem `\label{thm:original_six}` (`main.tex:352`):
`(2 * depth + 2 * shift + ⌊(depth - 1) / shift⌋ * shift) * (width - 1)`. -/
def static2DStackStatedBound (width depth shift : ℕ) : ℕ :=
  (2 * depth + 2 * shift + ((depth - 1) / shift) * shift) * (width - 1)

/-- The tighter bound proved in `main.tex:363` is at most the stated bound in `main.tex:352`. -/
theorem static2DStackTightBound_le_stated (width depth shift : ℕ) :
    static2DStackTightBound width depth shift ≤ static2DStackStatedBound width depth shift := by
  dsimp only [static2DStackTightBound, static2DStackStatedBound]
  exact Nat.mul_le_mul_right (width - 1) (by omega)

/-- **Section 4 specialization (`main.tex:289`)**: when `depth = 2 * shift` (`0 < shift`),
`static2DStackTightBound width depth shift` equals `2.5 * depth * (width - 1)` (written without
division as `2 * static2DStackTightBound width depth shift = 5 * depth * (width - 1)`). -/
theorem static2DStackTightBound_half_depth {width depth shift : ℕ}
    (hshift : 0 < shift) (hd : depth = 2 * shift) :
    2 * static2DStackTightBound width depth shift = 5 * depth * (width - 1) := by
  have hdiv : (depth - 1) / shift = 1 := by
    have h1 : depth - 1 = (shift - 1) + shift * 1 := by omega
    rw [h1, Nat.add_mul_div_left _ _ hshift]
    have hlt : shift - 1 < shift := by omega
    rw [Nat.div_eq_of_lt hlt]
  dsimp only [static2DStackTightBound]
  rw [hdiv, hd, ← Nat.mul_assoc]
  congr 1
  omega

private theorem filter_length_le_of_pos_lt {β : Type*} (p : β → Bool) :
    ∀ (B : ℕ) (l : List β),
      (∀ (i : ℕ) (hi : i < l.length), p l[i] = true → i < B) →
      (l.filter p).length ≤ B
  | _, [], _ => Nat.zero_le _
  | 0, a :: rest, h => by
    have ha : p a = false := by
      cases hpa : p a with
      | false => rfl
      | true =>
        have h0 := h 0 (Nat.zero_lt_succ _) (by simpa using hpa)
        omega
    have hrest : (rest.filter p).length ≤ 0 :=
      filter_length_le_of_pos_lt p 0 rest fun i hi hpi ↦ by
        have h1 := h (i + 1) (Nat.succ_lt_succ hi) (by simpa using hpi)
        omega
    simp [ha, hrest]
  | B + 1, a :: rest, h => by
    have hrest : (rest.filter p).length ≤ B :=
      filter_length_le_of_pos_lt p B rest fun i hi hpi ↦ by
        have hlt := h (i + 1) (Nat.succ_lt_succ hi) (by simpa using hpi)
        omega
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte, List.length_cons]
      omega

private theorem filter_eq_nil_of_forall_false {β : Type*} (p : β → Bool) :
    ∀ (l : List β), (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | a :: rest, h => by
    have ha : p a = false := h a List.mem_cons_self
    have hrest := filter_eq_nil_of_forall_false p rest fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    simp [ha, hrest]

private theorem sum_map_le_of_zero_at {β : Type*}
    (l : List β) (hl : l.Nodup) (x : β) (hx : x ∈ l) (f : β → ℕ) (B : ℕ)
    (hzero : f x = 0) (hle : ∀ y ∈ l, y ≠ x → f y ≤ B) :
    (l.map f).sum ≤ B * (l.length - 1) := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hsum_rest : (rest.map f).sum ≤ B * rest.length := by
        clear ih hx hzero
        induction rest with
        | nil => simp
        | cons b bs ihr =>
          have hb : f b ≤ B :=
            hle b (List.mem_cons_of_mem x List.mem_cons_self)
              (fun h ↦ hl.1 (h ▸ List.mem_cons_self))
          have hbs : (bs.map f).sum ≤ B * bs.length :=
            ihr ⟨fun h ↦ hl.1 (List.mem_cons_of_mem b h), (List.nodup_cons.mp hl.2).2⟩
              (fun y hy hne ↦ by
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact absurd rfl hne
                · exact hle y (List.mem_cons_of_mem x (List.mem_cons_of_mem b hy')) hne)
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hmul : B * (bs.length + 1) = B * bs.length + B := by rw [Nat.mul_add, Nat.mul_one]
          omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, hzero, Nat.zero_add,
        Nat.add_sub_cancel]
      exact hsum_rest
    · have hne : a ≠ x := fun h ↦ hl.1 (h ▸ hmem)
      have ha : f a ≤ B := hle a List.mem_cons_self hne
      have hrest := ih hl.2 hmem (fun y hy hny ↦ hle y (List.mem_cons_of_mem a hy) hny)
      have hpos : 1 ≤ rest.length := List.length_pos_of_mem hmem
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel]
      have hmul : B * rest.length = B * (rest.length - 1) + B := by
        have h1 : rest.length = (rest.length - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.mul_add, Nat.mul_one]
      omega

private theorem int_div_bound {shift depth : ℕ} (hshift : 0 < shift)
    (m : ℤ) (hm : m * (shift : ℤ) ≤ ((depth - 1 : ℕ) : ℤ)) :
    m * (shift : ℤ) ≤ (((depth - 1) / shift : ℕ) : ℤ) * (shift : ℤ) := by
  by_cases hneg : m ≤ 0
  · have h1 : m * (shift : ℤ) ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hneg (Int.natCast_nonneg shift)
    have h2 : (0 : ℤ) ≤ (((depth - 1) / shift : ℕ) : ℤ) * (shift : ℤ) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    omega
  · have hm_pos : 0 ≤ m := by omega
    lift m to ℕ using hm_pos
    have hnat : m * shift ≤ depth - 1 := by exact_mod_cast hm
    have hq : m ≤ (depth - 1) / shift := (Nat.le_div_iff_mul_le hshift).mpr hnat
    have hmul : m * shift ≤ ((depth - 1) / shift) * shift := Nat.mul_le_mul_right shift hq
    exact_mod_cast hmul

/-- Core rank-error bound from `Static2DStackInv` (`main.tex:356–365`). -/
theorem rankError_le_tight_of_inv {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift)
    {s : Static2DStackState α width} (hinv : Static2DStackInv depth shift s)
    {j : Fin width} {e : TaggedStackItem α} {rest : List (TaggedStackItem α)}
    (htop : s.subStacks j = e :: rest) (hvalid : s.wMin depth < (s.height j : ℤ)) :
    s.rankError e.pushTime ≤ static2DStackTightBound width depth shift := by
  obtain ⟨q, hq⟩ := hinv.wMax_grid
  let B := depth + 2 * shift + ((depth - 1) / shift) * shift
  have hzero : s.subStackRankCount j e.pushTime = 0 := by
    dsimp only [Static2DStackState.subStackRankCount]
    have hsort := hinv.sorted j
    rw [htop, List.pairwise_cons] at hsort
    have hnil :
        (e :: rest).filter (fun y ↦ decide (e.pushTime < y.pushTime)) = [] := by
      apply filter_eq_nil_of_forall_false
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · simp
      · have hlt := hsort.1 y hy'
        simp only [decide_eq_false_iff_not]
        omega
    rw [htop, hnil]
    rfl
  have hother : ∀ k : Fin width, k ≠ j → s.subStackRankCount k e.pushTime ≤ B := by
    intro k _
    dsimp only [Static2DStackState.subStackRankCount]
    apply filter_length_le_of_pos_lt
    intro py hpy hgt
    simp only [decide_eq_true_eq] at hgt
    have hpx : 0 < (s.subStacks j).length := by rw [htop, List.length_cons]; omega
    have hgt' : (s.subStacks j)[0].pushTime < (s.subStacks k)[py].pushTime := by
      simpa [htop] using hgt
    obtain ⟨m, hm1, hm2⟩ := hinv.lifetime j k 0 hpx py hpy hgt'
    have hrow_x : ((s.subStacks j).length - 0 : ℕ) = s.height j := by
      simp [Static2DStackState.height]
    rw [hrow_x] at hm2
    have hupper : (s.height k : ℤ) ≤ s.wMax + (shift : ℤ) := by
      rcases hinv.oneSided with hL | hH
      · have := (hL k).2; omega
      · exact (hH k).2
    have hwMin_eq : s.wMin depth = q * (shift : ℤ) := by
      dsimp only [Static2DStackState.wMin]
      omega
    have hmul1 : (q - m - 1) * (shift : ℤ) =
        q * (shift : ℤ) - m * (shift : ℤ) - (shift : ℤ) := by
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul]
    have hd_bound : (q - m - 1) * (shift : ℤ) ≤ ((depth - 1 : ℕ) : ℤ) := by
      omega
    have hdiv := int_div_bound hshift (q - m - 1) hd_bound
    have hpy_cast : (((s.subStacks k).length - py : ℕ) : ℤ) = (s.height k : ℤ) - (py : ℤ) := by
      have : py ≤ (s.subStacks k).length := Nat.le_of_lt hpy
      dsimp only [Static2DStackState.height]
      omega
    rw [hpy_cast] at hm1
    have hpy_lt_z : (py : ℤ) < (B : ℤ) := by
      have hB_cast : (B : ℤ) = (depth : ℤ) + 2 * (shift : ℤ) +
          (((depth - 1) / shift : ℕ) : ℤ) * (shift : ℤ) := by
        dsimp only [B]
        simp only [Int.natCast_add, Int.natCast_mul]
        rfl
      rw [hB_cast]
      omega
    exact_mod_cast hpy_lt_z
  dsimp only [Static2DStackState.rankError, static2DStackTightBound]
  have hsum := sum_map_le_of_zero_at (List.finRange width) (List.nodup_finRange width) j
    (List.mem_finRange j) (fun k ↦ s.subStackRankCount k e.pushTime) B hzero
    (fun k _ hne ↦ hother k hne)
  simpa only [List.length_finRange] using hsum

/-- **Tighter out-of-order rank error bound** (proved in Appendix A, `main.tex:356–365`): for any
reachable state of the static 2D stack (`0 < depth`, `0 < shift`), every valid `pop` of top item
`e` on sub-stack `j` has rank error at most
`(depth + 2 * shift + ⌊(depth - 1) / shift⌋ * shift) * (width - 1)`. -/
theorem static2DStack_rankError_le_tight {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift)
    {s : Static2DStackState α width} (hs : Static2DStackReachable width depth shift s)
    {j : Fin width} {e : TaggedStackItem α} {rest : List (TaggedStackItem α)}
    (htop : s.subStacks j = e :: rest) (hvalid : s.wMin depth < (s.height j : ℤ)) :
    s.rankError e.pushTime ≤ static2DStackTightBound width depth shift :=
  rankError_le_tight_of_inv hdepth hshift (static2DStackInv_of_reachable hs) htop hvalid

/-- **Theorem `\label{thm:original_six}`** (`main.tex:348–354`): for any reachable state of the
static 2D stack (`0 < depth`, `0 < shift`), every valid `pop` of top item `e` on sub-stack `j`
has rank error at most `(2 * depth + 2 * shift + ⌊(depth - 1) / shift⌋ * shift) * (width - 1)`. -/
theorem static2DStack_rankError_le {α : Type u} {width depth shift : ℕ}
    (hdepth : 0 < depth) (hshift : 0 < shift)
    {s : Static2DStackState α width} (hs : Static2DStackReachable width depth shift s)
    {j : Fin width} {e : TaggedStackItem α} {rest : List (TaggedStackItem α)}
    (htop : s.subStacks j = e :: rest) (hvalid : s.wMin depth < (s.height j : ℤ)) :
    s.rankError e.pushTime ≤ static2DStackStatedBound width depth shift :=
  Nat.le_trans
    (static2DStack_rankError_le_tight hdepth hshift hs htop hvalid)
    (static2DStackTightBound_le_stated width depth shift)

end Papers.arxiv_2403_13644

end
