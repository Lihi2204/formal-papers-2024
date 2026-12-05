module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v1), https://arxiv.org/abs/2403.19667v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Camel-Banana Problem: Desert Itinerary Definitions and Walk Projections

Formalizes the desert itinerary transition rules of Michiel de Bondt's *The Camel-Banana Problem*
(`arXiv:2403.19667v1`, compiled source `cbt.tex` lines 15–42 and 366–390). A camel starts at the
origin `0` of `[0, ∞)` with `N` bananas, can carry at most one banana on its back, and can have at
most one banana in its stomach (providing at most `1` mile of travel per banana eaten).

## Main declarations

- `Papers.arxiv_2403_19667.CamelStage`: configuration of the camel's position, remaining stomach
  fuel, carried banana, and positions/status of all `N` bananas.
- `Papers.arxiv_2403_19667.Action`: elementary valid moves (`eat`, `pickUp`, `putDown`, `walk`).
- `Papers.arxiv_2403_19667.ValidExec` and `Papers.arxiv_2403_19667.StrictValidExec`: permissive
  and strict-diet multi-step executions from an initial stage to a final stage.
- `Papers.arxiv_2403_19667.sortedEatPos`: non-increasing rearrangement `e'_1 ≥ ... ≥ e'_k` of a
  tuple of eating positions.
- `Papers.arxiv_2403_19667.weightedPartialSum`: weighted partial sum
  `s'_n = e'_1 + 2 ∑_{k=2}^n e'_k`.
- `Papers.arxiv_2403_19667.walkVar` and `Papers.arxiv_2403_19667.walkFwd`: total and forward
  travel distances in `[β, ∞)` along an execution.

## Source correspondence

- `cbt.tex` lines 15–42 (problem rules and real coordinate along the desert line)
- `cbt.tex` lines 366–390 (arbitrary strategy eating positions `e'_i` and partial sums `s'_n`)
- `cbt.tex` lines 655–680 (walk decomposition and forward-distance bounds in `[β, ∞)`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

/-- Instantaneous desert itinerary stage of the camel and `N` bananas along `[0, ∞)`. -/
@[ext]
structure CamelStage (N : ℕ) where
  /-- Current coordinate of the camel along the desert line. -/
  camelPos : ℝ
  /-- Remaining distance (in miles) the camel can walk before needing another banana. -/
  fuel : ℝ
  /-- Index of the banana currently on the camel's back, if any. -/
  carrying : Option (Fin N)
  /-- Current coordinate of each of the `N` bananas. -/
  bananaPos : Fin N → ℝ
  /-- Whether each banana has already been eaten. -/
  eaten : Fin N → Bool
  /-- Coordinate where each banana was eaten (`0` if not yet eaten). -/
  eatPos : Fin N → ℝ

/-- Initial stage with the camel at `0`, empty stomach (`fuel = 0`), empty back, and all `N`
bananas uneaten at `0`. -/
def initStage (N : ℕ) : CamelStage N where
  camelPos := 0
  fuel := 0
  carrying := none
  bananaPos := fun _ ↦ 0
  eaten := fun _ ↦ false
  eatPos := fun _ ↦ 0

@[simp] theorem initStage_camelPos (N : ℕ) : (initStage N).camelPos = 0 := by rfl
@[simp] theorem initStage_fuel (N : ℕ) : (initStage N).fuel = 0 := by rfl
@[simp] theorem initStage_carrying (N : ℕ) : (initStage N).carrying = none := by rfl
@[simp] theorem initStage_bananaPos (N : ℕ) (b : Fin N) : (initStage N).bananaPos b = 0 := by rfl
@[simp] theorem initStage_eaten (N : ℕ) (b : Fin N) : (initStage N).eaten b = false := by rfl
@[simp] theorem initStage_eatPos (N : ℕ) (b : Fin N) : (initStage N).eatPos b = 0 := by rfl

/-- Elementary actions available to the camel: eating a banana at its current position, picking up
or putting down a banana, or walking along `[0, ∞)` within its remaining stomach fuel. -/
inductive Action (N : ℕ) where
  | eat (b : Fin N)
  | pickUp (b : Fin N)
  | putDown
  | walk (dest : ℝ)

/-- Precondition for an elementary action `a` to be physically valid in stage `s` (allowing eating
even before remaining stomach capacity reaches `0`, resetting capacity to `1`). -/
def validStep {N : ℕ} (s : CamelStage N) : Action N → Prop
  | .eat b => s.eaten b = false ∧ s.carrying ≠ some b ∧ s.bananaPos b = s.camelPos
  | .pickUp b => s.carrying = none ∧ s.eaten b = false ∧ s.bananaPos b = s.camelPos
  | .putDown => s.carrying.isSome
  | .walk dest => 0 ≤ dest ∧ |dest - s.camelPos| ≤ s.fuel

/-- Strict precondition requiring the camel's stomach and back to be empty (`s.fuel = 0` and
`s.carrying = none`) whenever it eats a banana. -/
def strictValidStep {N : ℕ} (s : CamelStage N) : Action N → Prop
  | .eat b => s.fuel = 0 ∧ s.carrying = none ∧ s.eaten b = false ∧ s.bananaPos b = s.camelPos
  | a => validStep s a

@[simp]
theorem validStep_eat_iff {N : ℕ} (s : CamelStage N) (b : Fin N) :
    validStep s (.eat b) ↔
      s.eaten b = false ∧ s.carrying ≠ some b ∧ s.bananaPos b = s.camelPos := by
  rfl

@[simp]
theorem strictValidStep_eat_iff {N : ℕ} (s : CamelStage N) (b : Fin N) :
    strictValidStep s (.eat b) ↔
      s.fuel = 0 ∧ s.carrying = none ∧ s.eaten b = false ∧ s.bananaPos b = s.camelPos := by
  rfl

@[simp]
theorem strictValidStep_pickUp_iff {N : ℕ} (s : CamelStage N) (b : Fin N) :
    strictValidStep s (.pickUp b) ↔
      s.carrying = none ∧ s.eaten b = false ∧ s.bananaPos b = s.camelPos := by
  rfl

@[simp]
theorem strictValidStep_putDown_iff {N : ℕ} (s : CamelStage N) :
    strictValidStep s .putDown ↔ s.carrying.isSome := by
  rfl

@[simp]
theorem strictValidStep_walk_iff {N : ℕ} (s : CamelStage N) (dest : ℝ) :
    strictValidStep s (.walk dest) ↔ 0 ≤ dest ∧ |dest - s.camelPos| ≤ s.fuel := by
  rfl

/-- Every `strictValidStep` is also a `validStep`. -/
theorem strictValidStep.toValidStep {N : ℕ} {s : CamelStage N} {a : Action N}
    (h : strictValidStep s a) : validStep s a := by
  cases a with
  | eat b =>
      rcases h with ⟨_, hc, he, hp⟩
      exact ⟨he, by simp [hc], hp⟩
  | pickUp _ | putDown | walk _ => exact h

@[simp]
theorem validStep_pickUp_iff {N : ℕ} (s : CamelStage N) (b : Fin N) :
    validStep s (.pickUp b) ↔
      s.carrying = none ∧ s.eaten b = false ∧ s.bananaPos b = s.camelPos := by
  rfl

@[simp]
theorem validStep_putDown_iff {N : ℕ} (s : CamelStage N) :
    validStep s .putDown ↔ s.carrying.isSome := by
  rfl

@[simp]
theorem validStep_walk_iff {N : ℕ} (s : CamelStage N) (dest : ℝ) :
    validStep s (.walk dest) ↔ 0 ≤ dest ∧ |dest - s.camelPos| ≤ s.fuel := by
  rfl

/-- Stage transition resulting from performing action `a` in stage `s`. -/
def applyAction {N : ℕ} (s : CamelStage N) : Action N → CamelStage N
  | .eat b =>
      { s with
        fuel := 1
        eaten := Function.update s.eaten b true
        eatPos := Function.update s.eatPos b s.camelPos }
  | .pickUp b => { s with carrying := some b }
  | .putDown => { s with carrying := none }
  | .walk dest =>
      { s with
        camelPos := dest
        fuel := s.fuel - |dest - s.camelPos|
        bananaPos := match s.carrying with
          | none => s.bananaPos
          | some b => Function.update s.bananaPos b dest }

@[simp]
theorem applyAction_eat {N : ℕ} (s : CamelStage N) (b : Fin N) :
    applyAction s (.eat b) =
      { s with
        fuel := 1
        eaten := Function.update s.eaten b true
        eatPos := Function.update s.eatPos b s.camelPos } := by
  rfl

@[simp]
theorem applyAction_pickUp {N : ℕ} (s : CamelStage N) (b : Fin N) :
    applyAction s (.pickUp b) = { s with carrying := some b } := by
  rfl

@[simp]
theorem applyAction_putDown {N : ℕ} (s : CamelStage N) :
    applyAction s .putDown = { s with carrying := none } := by
  rfl

@[simp]
theorem applyAction_walk {N : ℕ} (s : CamelStage N) (dest : ℝ) :
    applyAction s (.walk dest) =
      { s with
        camelPos := dest
        fuel := s.fuel - |dest - s.camelPos|
        bananaPos := match s.carrying with
          | none => s.bananaPos
          | some b => Function.update s.bananaPos b dest } := by
  rfl

/-- Valid multi-step execution of a sequence of elementary actions from `s₁` to `s₂`. -/
inductive ValidExec {N : ℕ} : CamelStage N → List (Action N) → CamelStage N → Prop
  | nil (s : CamelStage N) : ValidExec s [] s
  | cons {s₁ s₂ s₃ : CamelStage N} {a : Action N} {as : List (Action N)} :
      validStep s₁ a → applyAction s₁ a = s₂ → ValidExec s₂ as s₃ → ValidExec s₁ (a :: as) s₃

/-- Strict multi-step execution requiring `s.fuel = 0` and `s.carrying = none` at every `.eat`
step. -/
inductive StrictValidExec {N : ℕ} : CamelStage N → List (Action N) → CamelStage N → Prop
  | nil (s : CamelStage N) : StrictValidExec s [] s
  | cons {s₁ s₂ s₃ : CamelStage N} {a : Action N} {as : List (Action N)} :
      strictValidStep s₁ a → applyAction s₁ a = s₂ → StrictValidExec s₂ as s₃ →
        StrictValidExec s₁ (a :: as) s₃

/-- Every `StrictValidExec` is also a `ValidExec`. -/
theorem StrictValidExec.toValidExec {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (h : StrictValidExec s₁ as s₂) : ValidExec s₁ as s₂ := by
  induction h with
  | nil s => exact .nil s
  | cons hv ha _ ih => exact .cons hv.toValidStep ha ih

/-- Concatenation of two strict valid executions. -/
theorem StrictValidExec.append {N : ℕ} {s₁ s₂ s₃ : CamelStage N} {as bs : List (Action N)}
    (h₁ : StrictValidExec s₁ as s₂) (h₂ : StrictValidExec s₂ bs s₃) :
    StrictValidExec s₁ (as ++ bs) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hv ha _ ih => exact .cons hv ha (ih h₂)

/-- Concatenation of two valid executions. -/
theorem ValidExec.append {N : ℕ} {s₁ s₂ s₃ : CamelStage N} {as bs : List (Action N)}
    (h₁ : ValidExec s₁ as s₂) (h₂ : ValidExec s₂ bs s₃) :
    ValidExec s₁ (as ++ bs) s₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hv ha _ ih => exact .cons hv ha (ih h₂)

/-- Structural invariant maintained by every valid step starting from `initStage N`. -/
structure StageInv {N : ℕ} (s : CamelStage N) : Prop where
  /-- The camel stays on `[0, ∞)`. -/
  camelPos_nonneg : 0 ≤ s.camelPos
  /-- Remaining stomach fuel is nonnegative. -/
  fuel_nonneg : 0 ≤ s.fuel
  /-- Remaining stomach fuel never exceeds `1` mile. -/
  fuel_le_one : s.fuel ≤ 1
  /-- Every banana lies on `[0, ∞)`. -/
  bananaPos_nonneg : ∀ b, 0 ≤ s.bananaPos b
  /-- Recorded eating coordinates lie on `[0, ∞)`. -/
  eatPos_nonneg : ∀ b, 0 ≤ s.eatPos b
  /-- A carried banana is uneaten and shares the camel's coordinate. -/
  carrying_spec : ∀ b, s.carrying = some b → s.eaten b = false ∧ s.bananaPos b = s.camelPos
  /-- Uneaten bananas have default `eatPos = 0`. -/
  uneaten_eatPos : ∀ b, s.eaten b = false → s.eatPos b = 0
  /-- Eaten bananas remain recorded at their eating coordinate. -/
  eaten_bananaPos : ∀ b, s.eaten b = true → s.bananaPos b = s.eatPos b

/-- The initial stage satisfies `StageInv`. -/
theorem stageInv_initStage (N : ℕ) : StageInv (initStage N) where
  camelPos_nonneg := by simp
  fuel_nonneg := by simp
  fuel_le_one := by simp
  bananaPos_nonneg _ := by simp
  eatPos_nonneg _ := by simp
  carrying_spec _ h := by simp at h
  uneaten_eatPos _ _ := by simp
  eaten_bananaPos _ h := by simp at h

/-- Every valid single step preserves `StageInv`. -/
theorem stageInv_applyAction {N : ℕ} {s : CamelStage N} {a : Action N}
    (hs : StageInv s) (ha : validStep s a) :
    StageInv (applyAction s a) := by
  cases a with
  | eat b =>
      simp only [validStep_eat_iff] at ha
      rcases ha with ⟨he, hc, hp⟩
      refine
        { camelPos_nonneg := hs.camelPos_nonneg
          fuel_nonneg := zero_le_one
          fuel_le_one := le_rfl
          bananaPos_nonneg := hs.bananaPos_nonneg
          eatPos_nonneg := fun c ↦ ?_
          carrying_spec := fun c hcc ↦ ?_
          uneaten_eatPos := fun c hce ↦ ?_
          eaten_bananaPos := fun c hce ↦ ?_ }
      · simp only [applyAction_eat]
        by_cases hcb : c = b
        · subst hcb; simp [hs.camelPos_nonneg]
        · simp [hcb, hs.eatPos_nonneg c]
      · simp only [applyAction_eat] at hcc
        rcases hs.carrying_spec c hcc with ⟨hce, hcp⟩
        refine ⟨?_, hcp⟩
        have hcb : c ≠ b := fun h ↦ hc (h ▸ hcc)
        simp [hcb, hce]
      · simp only [applyAction_eat] at hce ⊢
        by_cases hcb : c = b
        · subst hcb; simp at hce
        · simp only [Function.update_of_ne hcb] at hce ⊢
          exact hs.uneaten_eatPos c hce
      · simp only [applyAction_eat] at hce ⊢
        by_cases hcb : c = b
        · subst hcb; simp [hp]
        · simp only [Function.update_of_ne hcb] at hce ⊢
          exact hs.eaten_bananaPos c hce
  | pickUp b =>
      simp only [validStep_pickUp_iff] at ha
      rcases ha with ⟨_, he, hp⟩
      refine
        { camelPos_nonneg := hs.camelPos_nonneg
          fuel_nonneg := hs.fuel_nonneg
          fuel_le_one := hs.fuel_le_one
          bananaPos_nonneg := hs.bananaPos_nonneg
          eatPos_nonneg := hs.eatPos_nonneg
          carrying_spec := fun c hcc ↦ ?_
          uneaten_eatPos := hs.uneaten_eatPos
          eaten_bananaPos := hs.eaten_bananaPos }
      simp only [applyAction_pickUp, Option.some.injEq] at hcc
      subst hcc
      exact ⟨he, hp⟩
  | putDown =>
      refine
        { camelPos_nonneg := hs.camelPos_nonneg
          fuel_nonneg := hs.fuel_nonneg
          fuel_le_one := hs.fuel_le_one
          bananaPos_nonneg := hs.bananaPos_nonneg
          eatPos_nonneg := hs.eatPos_nonneg
          carrying_spec := fun _ hcc ↦ by simp at hcc
          uneaten_eatPos := hs.uneaten_eatPos
          eaten_bananaPos := hs.eaten_bananaPos }
  | walk dest =>
      simp only [validStep_walk_iff] at ha
      rcases ha with ⟨hdest, hdist⟩
      refine
        { camelPos_nonneg := hdest
          fuel_nonneg := sub_nonneg.mpr hdist
          fuel_le_one := ?_
          bananaPos_nonneg := fun c ↦ ?_
          eatPos_nonneg := hs.eatPos_nonneg
          carrying_spec := fun c hcc ↦ ?_
          uneaten_eatPos := hs.uneaten_eatPos
          eaten_bananaPos := fun c hce ↦ ?_ }
      · simp only [applyAction_walk]
        have h0 : 0 ≤ |dest - s.camelPos| := abs_nonneg _
        linarith [hs.fuel_le_one]
      · simp only [applyAction_walk]
        cases hcar : s.carrying with
        | none => exact hs.bananaPos_nonneg c
        | some b =>
            by_cases hcb : c = b
            · subst hcb; simp [hdest]
            · simp [hcb, hs.bananaPos_nonneg c]
      · simp only [applyAction_walk] at hcc
        rcases hs.carrying_spec c hcc with ⟨hce, _⟩
        refine ⟨hce, ?_⟩
        simp [hcc]
      · simp only [applyAction_walk] at hce ⊢
        cases hcar : s.carrying with
        | none => exact hs.eaten_bananaPos c hce
        | some b =>
            have hcb : c ≠ b := by
              intro h; subst h
              exact Bool.false_ne_true ((hs.carrying_spec c hcar).1.symm.trans hce)
            simp [hcb, hs.eaten_bananaPos c hce]

/-- Every stage reachable by a valid execution from a valid stage satisfies `StageInv`. -/
theorem validExec_stageInv_from {N : ℕ} {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (h : ValidExec s₁ as s₂) : StageInv s₂ := by
  induction h with
  | nil _ => exact hs₁
  | cons hv ha _ ih =>
      subst ha
      exact ih (stageInv_applyAction hs₁ hv)

/-- Every stage reachable by a valid execution from `initStage N` satisfies `StageInv`. -/
theorem validExec_stageInv {N : ℕ} {as : List (Action N)} {s : CamelStage N}
    (h : ValidExec (initStage N) as s) : StageInv s :=
  validExec_stageInv_from (stageInv_initStage N) h

/-- Non-increasing rearrangement `e'_0 ≥ e'_1 ≥ ... ≥ e'_{k-1}` of a `k`-tuple of eating
positions (corresponding to `e'_1 ≥ e'_2 ≥ ... ≥ e'_k` in 1-based indexing). -/
noncomputable def sortedEatPos {k : ℕ} (pos : Fin k → ℝ) : Fin k → ℝ :=
  pos ∘ Tuple.sortDesc pos

/-- Definitional equation for `sortedEatPos`. -/
theorem sortedEatPos_def {k : ℕ} (pos : Fin k → ℝ) :
    sortedEatPos pos = pos ∘ Tuple.sortDesc pos := by
  rfl

/-- `sortedEatPos pos` is antitone (`i ≤ j → sortedEatPos pos j ≤ sortedEatPos pos i`). -/
theorem antitone_sortedEatPos {k : ℕ} (pos : Fin k → ℝ) :
    Antitone (sortedEatPos pos) :=
  Tuple.antitone_sortDesc pos

/-- Summing `sortedEatPos pos` over all indices equals summing `pos`. -/
theorem sum_sortedEatPos {k : ℕ} (pos : Fin k → ℝ) :
    ∑ i : Fin k, sortedEatPos pos i = ∑ i : Fin k, pos i :=
  Equiv.sum_comp (Tuple.sortDesc pos) pos

/-- Nonnegativity is preserved by `sortedEatPos`. -/
theorem nonneg_sortedEatPos {k : ℕ} {pos : Fin k → ℝ} (h : ∀ i, 0 ≤ pos i) (i : Fin k) :
    0 ≤ sortedEatPos pos i :=
  h _

/-- Weighted partial sum `e 0 + 2 ∑_{0 < i < n} e i` (1-based `e_1 + 2 ∑_{i=2}^n e_i`). -/
def weightedPartialSum {k : ℕ} (hk : 0 < k) (e : Fin k → ℝ) (n : ℕ) : ℝ :=
  e ⟨0, hk⟩ + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n), e i

/-- Definitional equation for `weightedPartialSum`. -/
theorem weightedPartialSum_def {k : ℕ} (hk : 0 < k) (e : Fin k → ℝ) (n : ℕ) :
    weightedPartialSum hk e n =
      e ⟨0, hk⟩ + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n), e i := by
  rfl

@[simp]
theorem weightedPartialSum_one {k : ℕ} (hk : 0 < k) (e : Fin k → ℝ) :
    weightedPartialSum hk e 1 = e ⟨0, hk⟩ := by
  have hempty : Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < 1) = ∅ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [weightedPartialSum, hempty, Finset.sum_empty]
  ring

/-- Step difference `s_{n+1} - s_n = 2 e_{n+1}` (0-based index `n` with `0 < n < k`). -/
theorem weightedPartialSum_succ {k : ℕ} (hk : 0 < k) (e : Fin k → ℝ) {n : ℕ}
    (hn0 : 0 < n) (hnk : n < k) :
    weightedPartialSum hk e (n + 1) = weightedPartialSum hk e n + 2 * e ⟨n, hnk⟩ := by
  unfold weightedPartialSum
  have hsplit :
      Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n + 1) =
        insert ⟨n, hnk⟩ (Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem :
      (⟨n, hnk⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- For `k ≤ n`, `s_n = 2 ∑_{i=0}^{k-1} e_i - e_0`. -/
theorem weightedPartialSum_of_le {k : ℕ} (hk : 0 < k) (e : Fin k → ℝ) {n : ℕ} (hkn : k ≤ n) :
    weightedPartialSum hk e n = 2 * (∑ i : Fin k, e i) - e ⟨0, hk⟩ := by
  unfold weightedPartialSum
  have hfilt :
      Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n) =
        Finset.univ.filter (fun i : Fin k ↦ i ≠ ⟨0, hk⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff]
    have hi := i.isLt
    omega
  rw [hfilt]
  have hsum :
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i ≠ ⟨0, hk⟩), e i) + e ⟨0, hk⟩ =
        ∑ i : Fin k, e i := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ i ≠ ⟨0, hk⟩)]
    congr 1
    have hzero : Finset.univ.filter (fun i : Fin k ↦ ¬(i ≠ ⟨0, hk⟩)) = {⟨0, hk⟩} := by
      ext i
      simp
    rw [hzero, Finset.sum_singleton]
  linarith

/-- Monotonicity of `weightedPartialSum` when all entries are nonnegative. -/
theorem monotone_weightedPartialSum {k : ℕ} (hk : 0 < k) {e : Fin k → ℝ}
    (he : ∀ i, 0 ≤ e i) : Monotone (weightedPartialSum hk e) := by
  intro m n hmn
  unfold weightedPartialSum
  have hsub :
      Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < m) ⊆
        Finset.univ.filter (fun i : Fin k ↦ 0 < i.val ∧ i.val < n) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ he i)
  linarith

/-- Total distance walked along `[β, ∞)` (via `max · β`) during an action sequence starting at
stage `s`. -/
def walkVar {N : ℕ} (β : ℝ) : CamelStage N → List (Action N) → ℝ
  | _, [] => 0
  | s, .walk dest :: rest =>
      |max dest β - max s.camelPos β| + walkVar β (applyAction s (.walk dest)) rest
  | s, a :: rest => walkVar β (applyAction s a) rest

/-- Total forward distance walked along `[β, ∞)` (via `max · β`) during an action sequence
starting at stage `s`. -/
def walkFwd {N : ℕ} (β : ℝ) : CamelStage N → List (Action N) → ℝ
  | _, [] => 0
  | s, .walk dest :: rest =>
      max (max dest β - max s.camelPos β) 0 + walkFwd β (applyAction s (.walk dest)) rest
  | s, a :: rest => walkFwd β (applyAction s a) rest

@[simp]
theorem walkVar_nil {N : ℕ} (β : ℝ) (s : CamelStage N) : walkVar β s [] = 0 := by rfl

@[simp]
theorem walkVar_eat {N : ℕ} (β : ℝ) (s : CamelStage N) (b : Fin N) (rest : List (Action N)) :
    walkVar β s (.eat b :: rest) = walkVar β (applyAction s (.eat b)) rest := by rfl

@[simp]
theorem walkVar_pickUp {N : ℕ} (β : ℝ) (s : CamelStage N) (b : Fin N) (rest : List (Action N)) :
    walkVar β s (.pickUp b :: rest) = walkVar β (applyAction s (.pickUp b)) rest := by rfl

@[simp]
theorem walkVar_putDown {N : ℕ} (β : ℝ) (s : CamelStage N) (rest : List (Action N)) :
    walkVar β s (.putDown :: rest) = walkVar β (applyAction s .putDown) rest := by rfl

@[simp]
theorem walkVar_walk {N : ℕ} (β : ℝ) (s : CamelStage N) (dest : ℝ) (rest : List (Action N)) :
    walkVar β s (.walk dest :: rest) =
      |max dest β - max s.camelPos β| + walkVar β (applyAction s (.walk dest)) rest := by rfl

@[simp]
theorem walkFwd_nil {N : ℕ} (β : ℝ) (s : CamelStage N) : walkFwd β s [] = 0 := by rfl

@[simp]
theorem walkFwd_eat {N : ℕ} (β : ℝ) (s : CamelStage N) (b : Fin N) (rest : List (Action N)) :
    walkFwd β s (.eat b :: rest) = walkFwd β (applyAction s (.eat b)) rest := by rfl

@[simp]
theorem walkFwd_pickUp {N : ℕ} (β : ℝ) (s : CamelStage N) (b : Fin N) (rest : List (Action N)) :
    walkFwd β s (.pickUp b :: rest) = walkFwd β (applyAction s (.pickUp b)) rest := by rfl

@[simp]
theorem walkFwd_putDown {N : ℕ} (β : ℝ) (s : CamelStage N) (rest : List (Action N)) :
    walkFwd β s (.putDown :: rest) = walkFwd β (applyAction s .putDown) rest := by rfl

@[simp]
theorem walkFwd_walk {N : ℕ} (β : ℝ) (s : CamelStage N) (dest : ℝ) (rest : List (Action N)) :
    walkFwd β s (.walk dest :: rest) =
      max (max dest β - max s.camelPos β) 0 + walkFwd β (applyAction s (.walk dest)) rest := by rfl

/-- Net displacement identity along `[β, ∞)`: `2 * walkFwd - walkVar = max end β - max start β`. -/
theorem two_mul_walkFwd_sub_walkVar {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (h : ValidExec s₁ as s₂) :
    2 * walkFwd β s₁ as - walkVar β s₁ as = max s₂.camelPos β - max s₁.camelPos β := by
  induction h with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      cases a with
      | eat b =>
          simp only [walkFwd, walkVar, applyAction_eat]
          exact ih
      | pickUp b =>
          simp only [walkFwd, walkVar, applyAction_pickUp]
          exact ih
      | putDown =>
          simp only [walkFwd, walkVar, applyAction_putDown]
          exact ih
      | walk dest =>
          simp only [walkFwd, walkVar, applyAction_walk] at ih ⊢
          have hstep :
              2 * max (max dest β - max s.camelPos β) 0 - |max dest β - max s.camelPos β| =
                max dest β - max s.camelPos β := by
            rcases le_total (max dest β) (max s.camelPos β) with hle | hge
            · rw [max_eq_right (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hle)]
              ring
            · rw [max_eq_left (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hge)]
              ring
          linarith

/-- Total forward walk in `[β, ∞)` upper-bounds the sum of `max (bananaPos b) β - max start β`
over all bananas `b : Fin N`. -/
theorem sum_banana_proj_le_walkFwd {N : ℕ} (β : ℝ) {s₁ s₂ : CamelStage N} {as : List (Action N)}
    (hs₁ : StageInv s₁) (h : ValidExec s₁ as s₂) :
    (∑ b : Fin N, (max (s₂.bananaPos b) β - max (s₁.bananaPos b) β)) ≤ walkFwd β s₁ as := by
  induction h with
  | nil _ => simp
  | @cons s s' s₃ a rest hv ha _ ih =>
      subst ha
      have hs' := stageInv_applyAction hs₁ hv
      have ih' := ih hs'
      cases a with
      | eat b => simpa [walkFwd] using ih'
      | pickUp b => simpa [walkFwd] using ih'
      | putDown => simpa [walkFwd] using ih'
      | walk dest =>
          simp only [walkFwd, applyAction_walk] at ih' ⊢
          have hstep :
              (∑ b : Fin N,
                (max ((match s.carrying with
                  | none => s.bananaPos
                  | some c => Function.update s.bananaPos c dest) b) β -
                max (s.bananaPos b) β)) ≤ max (max dest β - max s.camelPos β) 0 := by
            cases hcar : s.carrying with
            | none => simp
            | some c =>
                have hpos : s.bananaPos c = s.camelPos := (hs₁.carrying_spec c hcar).2
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c)]
                have hrest :
                    ∑ b ∈ Finset.univ.erase c,
                      (max (Function.update s.bananaPos c dest b) β -
                        max (s.bananaPos b) β) = 0 := by
                  refine Finset.sum_eq_zero (fun b hb ↦ ?_)
                  have hbc : b ≠ c := (Finset.mem_erase.mp hb).1
                  simp [hbc]
                simp only [Function.update_self, hrest, add_zero, hpos]
                exact le_max_left _ _
          have hsum_eq :
              (∑ b : Fin N, (max (s₃.bananaPos b) β - max (s.bananaPos b) β)) =
              (∑ b : Fin N,
                (max (s₃.bananaPos b) β -
                  max ((match s.carrying with
                    | none => s.bananaPos
                    | some c => Function.update s.bananaPos c dest) b) β)) +
              (∑ b : Fin N,
                (max ((match s.carrying with
                  | none => s.bananaPos
                  | some c => Function.update s.bananaPos c dest) b) β -
                max (s.bananaPos b) β)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun b _ ↦ ?_)
            ring
          rw [hsum_eq, add_comm]
          exact add_le_add hstep ih'

end

end Papers.arxiv_2403_19667
