module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Dima, Mariem Hammami, Youssouf
   Oualhadj, Régine Laleau, "Deciding the synthesis problem for hybrid games through
   bisimulation", arXiv:2409.05498, https://arxiv.org/abs/2409.05498. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Turn-Based Initialized Singular Hybrid Games

Formalizes the core definitions of Section 2 (and the subclass predicates of Sections 3–5) of
Catalin Dima, Mariem Hammami, Youssouf Oualhadj, and Régine Laleau,
"Deciding the synthesis problem for hybrid games through bisimulation" (`arXiv:2409.05498`):

- Simple compact rational interval constraints (`RatInterval`, `main.tex:190-195`).
- Initialized singular games (`InitializedSingularGame`, `main.tex:205-240`) and their subclasses:
  initialized stopwatch games (`IsStopwatchGame`, `main.tex:367-371`),
  updatable timed games (`IsUpdatableTimedGame`, `main.tex:705-709`),
  and timed turn-based games (`IsTimedGame`, `main.tex:847-850`).
- Transition-system semantics `lts` as a `Cslib.LTS` (`main.tex:241-262`), runs and traces via
  `Cslib.LTS.OmegaExecution` and `Cslib.ωSequence`, strategies and outcomes (`main.tex:263-285`).
- Alternating simulation and bisimulation (`IsAlternatingSimulation`, `WitnessesSim`, `Simulates`,
  `WitnessesBisim`, `Bisimilar`, `main.tex:296-320`).
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

universe u v w z o

/-- A compact interval `[lower, upper]` with rational endpoints, representing a single conjunct
`x ∈ [a, b]` in a simple compact constraint (`main.tex:190-195`). -/
@[ext]
public structure RatInterval where
  /-- Lower rational endpoint. -/
  lower : ℚ
  /-- Upper rational endpoint. -/
  upper : ℚ
  /-- Nonemptiness of the compact interval. -/
  le : lower ≤ upper
deriving DecidableEq

namespace RatInterval

/-- The underlying compact real interval `[lower, upper] ⊆ ℝ`. -/
@[expose]
public def toSet (I : RatInterval) : Set ℝ :=
  Set.Icc (I.lower : ℝ) (I.upper : ℝ)

/-- Exact membership characterization in `I.toSet`. -/
public theorem mem_toSet_iff (I : RatInterval) (r : ℝ) :
    r ∈ I.toSet ↔ (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) :=
  Iff.rfl

/-- Point interval `[q, q]`. -/
public def singleton (q : ℚ) : RatInterval :=
  ⟨q, q, le_refl q⟩

/-- Membership in a point interval. -/
@[simp]
public theorem mem_singleton_iff (q : ℚ) (r : ℝ) :
    r ∈ (singleton q).toSet ↔ r = (q : ℝ) := by
  simp only [toSet, singleton, Set.mem_Icc]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩⟩

/-- Scaling a compact interval by `1 / c` for rational `c`, preserving endpoint ordering even when
`c < 0`. When `c = 0`, returns `I` unchanged (matching `main.tex:397-401`). -/
public def scaleInv (I : RatInterval) (c : ℚ) : RatInterval :=
  if c = 0 then I
  else ⟨min (I.lower / c) (I.upper / c), max (I.lower / c) (I.upper / c), min_le_max⟩

/-- For `c = 0`, `scaleInv` leaves the interval unchanged. -/
@[simp]
public theorem scaleInv_zero (I : RatInterval) : I.scaleInv 0 = I := by
  simp [scaleInv]

/-- Dividing by any nonzero rational `c` (positive or negative) preserves membership:
`r / c ∈ (I.scaleInv c).toSet ↔ r ∈ I.toSet`. -/
public theorem div_mem_scaleInv_iff (I : RatInterval) {c : ℚ} (hc : c ≠ 0) (r : ℝ) :
    r / (c : ℝ) ∈ (I.scaleInv c).toSet ↔ r ∈ I.toSet := by
  have hcR : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
  simp only [scaleInv, hc, ↓reduceIte, toSet, Set.mem_Icc]
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have hnegR : (c : ℝ) < 0 := Rat.cast_lt_zero.mpr hneg
    have hdiv : I.upper / c ≤ I.lower / c := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right I.le (inv_lt_zero.mpr hneg).le
    rw [min_eq_right hdiv, max_eq_left hdiv]
    push_cast
    have hinv : ((c : ℝ)⁻¹) < 0 := inv_lt_zero.mpr hnegR
    constructor
    · rintro ⟨h₁, h₂⟩
      have hc_le : (c : ℝ) ≤ 0 := hnegR.le
      constructor
      · have := mul_le_mul_of_nonpos_right h₂ hc_le
        simpa [div_mul_cancel₀ _ hcR] using this
      · have := mul_le_mul_of_nonpos_right h₁ hc_le
        simpa [div_mul_cancel₀ _ hcR] using this
    · rintro ⟨h₁, h₂⟩
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      exact ⟨mul_le_mul_of_nonpos_right h₂ hinv.le, mul_le_mul_of_nonpos_right h₁ hinv.le⟩
  · have hposR : (0 : ℝ) < (c : ℝ) := Rat.cast_pos.mpr hpos
    have hdiv : I.lower / c ≤ I.upper / c := div_le_div_of_nonneg_right I.le hpos.le
    rw [min_eq_left hdiv, max_eq_right hdiv]
    push_cast
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨(div_le_div_iff_of_pos_right hposR).mp h₁,
        (div_le_div_iff_of_pos_right hposR).mp h₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨div_le_div_of_nonneg_right h₁ hposR.le,
        div_le_div_of_nonneg_right h₂ hposR.le⟩⟩

/-- Translating a compact interval by subtracting a rational constant `g`:
`[a, b] - g = [a - g, b - g]` (`main.tex:870`). -/
public def shiftSub (I : RatInterval) (g : ℚ) : RatInterval :=
  ⟨I.lower - g, I.upper - g, sub_le_sub_right I.le g⟩

/-- Subtracting `g` translates interval membership identically. -/
public theorem sub_mem_shiftSub_iff (I : RatInterval) (g : ℚ) (r : ℝ) :
    r - (g : ℝ) ∈ (I.shiftSub g).toSet ↔ r ∈ I.toSet := by
  simp only [shiftSub, toSet, Set.mem_Icc]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Equivalent additive form of `sub_mem_shiftSub_iff`. -/
public theorem mem_shiftSub_iff (I : RatInterval) (g : ℚ) (r : ℝ) :
    r ∈ (I.shiftSub g).toSet ↔ r + (g : ℝ) ∈ I.toSet := by
  have h := I.sub_mem_shiftSub_iff g (r + (g : ℝ))
  simpa using h

end RatInterval

/-- An edge `e = (l, a, φ_e, rst_e, l')` of a hybrid game (`main.tex:216-238`). -/
@[ext]
public structure HybridEdge (L : Type u) (X : Type v) (Act : Type w) where
  /-- Source location `l`. -/
  src : L
  /-- Action label `a`. -/
  act : Act
  /-- Simple compact constraint `φ_e : X → RatInterval`. -/
  guard : X → RatInterval
  /-- Reset function `rst_e : X → Option ℚ` (`none` represents `⊥`, no reset). -/
  rst : X → Option ℚ
  /-- Target location `l'`. -/
  dst : L

/-- Applying a reset function `rst : X → Option ℚ` to a variable valuation `v : X → ℝ`
(`main.tex:227-233`). -/
@[expose]
public def resetApply {X : Type v} (rst : X → Option ℚ) (v : X → ℝ) : X → ℝ :=
  fun x ↦ match rst x with
    | none => v x
    | some q => (q : ℝ)

/-- Pointwise evaluation of `resetApply` when `rst x = none`. -/
@[simp]
public theorem resetApply_none {X : Type v} {rst : X → Option ℚ} {v : X → ℝ} {x : X}
    (h : rst x = none) : resetApply rst v x = v x := by
  simp [resetApply, h]

/-- Pointwise evaluation of `resetApply` when `rst x = some q`. -/
@[simp]
public theorem resetApply_some {X : Type v} {rst : X → Option ℚ} {v : X → ℝ} {x : X} {q : ℚ}
    (h : rst x = some q) : resetApply rst v x = (q : ℝ) := by
  simp [resetApply, h]

/-- An initialized singular game (ISR game) `𝒢_S = (L₁, L₂, l₀, X, Act, Obs, flow, E, lbl)`
(`main.tex:205-240`).

Disjointness `L₁ ∩ L₂ = ∅` is represented structurally by taking the combined location space
to be the sum type `L₁ ⊕ L₂`, with `Sum.inl` controlled by Player 1 (`Pl₁`) and `Sum.inr`
controlled by Player 2 (`Pl₂`). -/
public structure InitializedSingularGame (L₁ : Type u) (L₂ : Type v) (X : Type w)
    (Act : Type z) (Obs : Type o) where
  /-- Initial location `l₀ ∈ L₁`, belonging to Player 1. -/
  initLoc : L₁
  /-- Observation labeling function `lbl : L₁ ⊕ L₂ → Obs`. -/
  lbl : L₁ ⊕ L₂ → Obs
  /-- Rational derivative `flow : (L₁ ⊕ L₂) → X → ℚ` of each variable in each location. -/
  flow : L₁ ⊕ L₂ → X → ℚ
  /-- Set of edges `E`. -/
  edges : Set (HybridEdge (L₁ ⊕ L₂) X Act)
  /-- Finiteness of the edge set `E`. -/
  edges_finite : edges.Finite
  /-- Initialization condition: whenever the flow of `x` changes across an edge, `x` is reset
  (`main.tex:235-237`). -/
  initialized : ∀ e ∈ edges, ∀ x, flow e.src x ≠ flow e.dst x → e.rst x ≠ none

/-- A configuration `(l, v) ∈ (L₁ ⊕ L₂) × (X → ℝ)` of a turn-based hybrid game
(`main.tex:243-244`). -/
public abbrev Config (L₁ : Type u) (L₂ : Type v) (X : Type w) : Type (max u v w) :=
  (L₁ ⊕ L₂) × (X → ℝ)

/-- A move `(a, t) ∈ Act × ℝ≥0` consisting of an action and a nonnegative time delay
(`main.tex:245`). -/
public abbrev Move (Act : Type z) : Type z :=
  Act × NNReal

namespace InitializedSingularGame

variable {L₁ : Type u} {L₂ : Type v} {X : Type w} {Act : Type z} {Obs : Type o}

/-- Initial configuration `q₀ = (l₀, 0)` (`main.tex:244`). -/
@[expose]
public def initConfig (G : InitializedSingularGame L₁ L₂ X Act Obs) : Config L₁ L₂ X :=
  (Sum.inl G.initLoc, fun _ ↦ 0)

/-- Location component of `initConfig`. -/
@[simp]
public theorem initConfig_fst (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.initConfig.1 = Sum.inl G.initLoc := by
  rfl

/-- Valuation component of `initConfig`. -/
@[simp]
public theorem initConfig_snd (G : InitializedSingularGame L₁ L₂ X Act Obs) (x : X) :
    G.initConfig.2 x = 0 := by
  rfl

/-- Observation label of a configuration, extending `lbl` (`main.tex:257`). -/
@[expose]
public def configLbl (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) : Obs :=
  G.lbl q.1

/-- Evaluation of `configLbl` on a configuration. -/
@[simp]
public theorem configLbl_eq (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) : G.configLbl q = G.lbl q.1 := by
  rfl

/-- Predicate stating that a configuration belongs to Player 1 (`q ∈ Q₁`, `main.tex:256`). -/
@[expose]
public def isPlayerOne (q : Config L₁ L₂ X) : Prop :=
  q.1.isLeft = true

/-- Predicate stating that a configuration belongs to Player 2 (`q ∈ Q₂`, `main.tex:256`). -/
@[expose]
public def isPlayerTwo (q : Config L₁ L₂ X) : Prop :=
  q.1.isRight = true

/-- A `Sum.inl` configuration belongs to Player 1. -/
@[simp]
public theorem isPlayerOne_inl (l : L₁) (v : X → ℝ) :
    isPlayerOne (L₂ := L₂) (Sum.inl l, v) := by
  rfl

/-- A `Sum.inr` configuration does not belong to Player 1. -/
@[simp]
public theorem not_isPlayerOne_inr (l : L₂) (v : X → ℝ) :
    ¬ isPlayerOne (L₁ := L₁) (Sum.inr l, v) := by
  simp [isPlayerOne]

/-- Every configuration belongs to either Player 1 or Player 2. -/
public theorem isPlayerOne_or_isPlayerTwo (q : Config L₁ L₂ X) :
    isPlayerOne q ∨ isPlayerTwo q := by
  cases h : q.1 <;> simp [isPlayerOne, isPlayerTwo, h]

/-- Player 1 and Player 2 configurations are disjoint. -/
public theorem not_isPlayerOne_and_isPlayerTwo (q : Config L₁ L₂ X) :
    ¬ (isPlayerOne q ∧ isPlayerTwo q) := by
  cases h : q.1 <;> simp [isPlayerOne, isPlayerTwo, h]

/-- The initial configuration always belongs to Player 1 (`main.tex:210`). -/
public theorem initConfig_isPlayerOne (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    isPlayerOne G.initConfig := by
  simp [initConfig, isPlayerOne]

/-- Valuation after delaying `t` time units in location `l` (`v + t · flow(l, ·)`,
`main.tex:249-251`). -/
@[expose]
public def delayVal (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (v : X → ℝ) (t : NNReal) : X → ℝ :=
  fun x ↦ v x + (t : ℝ) * (G.flow l x : ℝ)

/-- Pointwise evaluation of `delayVal`. -/
public theorem delayVal_apply (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (v : X → ℝ) (t : NNReal) (x : X) :
    G.delayVal l v t x = v x + (t : ℝ) * (G.flow l x : ℝ) := by
  rfl

/-- Edge-level transition relation: taking edge `e ∈ G.edges` from `q` with move `m = (a, t)`
produces `q'` (`main.tex:245-255`). -/
public def StepWithEdge (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (q : Config L₁ L₂ X) (m : Move Act)
    (q' : Config L₁ L₂ X) : Prop :=
  e ∈ G.edges ∧
  e.src = q.1 ∧
  e.act = m.1 ∧
  e.dst = q'.1 ∧
  (∀ x, G.delayVal q.1 q.2 m.2 x ∈ (e.guard x).toSet) ∧
  q'.2 = resetApply e.rst (G.delayVal q.1 q.2 m.2)

/-- Characterization of `StepWithEdge`. -/
public theorem stepWithEdge_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {e : HybridEdge (L₁ ⊕ L₂) X Act} {q q' : Config L₁ L₂ X} {m : Move Act} :
    G.StepWithEdge e q m q' ↔
      e ∈ G.edges ∧ e.src = q.1 ∧ e.act = m.1 ∧ e.dst = q'.1 ∧
      (∀ x, G.delayVal q.1 q.2 m.2 x ∈ (e.guard x).toSet) ∧
      q'.2 = resetApply e.rst (G.delayVal q.1 q.2 m.2) :=
  Iff.rfl

/-- Transition-system semantics `T(𝒢_S)` represented directly as a `Cslib.LTS`
(`main.tex:241-255`). -/
public def lts (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    LTS (Config L₁ L₂ X) (Move Act) where
  Tr q m q' := ∃ e, G.StepWithEdge e q m q'

/-- Characterization of transitions in `G.lts`. -/
public theorem lts_tr_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {q q' : Config L₁ L₂ X} {m : Move Act} :
    G.lts.Tr q m q' ↔ ∃ e, G.StepWithEdge e q m q' := by
  rfl

/-- An initialized stopwatch game: an initialized singular game whose flows take values in
`{0, 1}` (`main.tex:367-371`). -/
public def IsStopwatchGame (G : InitializedSingularGame L₁ L₂ X Act Obs) : Prop :=
  ∀ l x, G.flow l x = 0 ∨ G.flow l x = 1

/-- Characterization of `IsStopwatchGame`. -/
public theorem isStopwatchGame_iff (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.IsStopwatchGame ↔ ∀ l x, G.flow l x = 0 ∨ G.flow l x = 1 :=
  Iff.rfl

/-- An updatable timed game: an initialized singular game in which all variables are clocks
with flow `1` (`main.tex:705-709`). -/
public def IsUpdatableTimedGame (G : InitializedSingularGame L₁ L₂ X Act Obs) : Prop :=
  ∀ l x, G.flow l x = 1

/-- Characterization of `IsUpdatableTimedGame`. -/
public theorem isUpdatableTimedGame_iff (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.IsUpdatableTimedGame ↔ ∀ l x, G.flow l x = 1 :=
  Iff.rfl

/-- A timed turn-based game: an updatable timed game in which clocks can only be reset to `0`
(`main.tex:847-850`). -/
public def IsTimedGame (G : InitializedSingularGame L₁ L₂ X Act Obs) : Prop :=
  G.IsUpdatableTimedGame ∧ ∀ e ∈ G.edges, ∀ x q, e.rst x = some q → q = 0

/-- Characterization of `IsTimedGame`. -/
public theorem isTimedGame_iff (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.IsTimedGame ↔
      G.IsUpdatableTimedGame ∧ ∀ e ∈ G.edges, ∀ x q, e.rst x = some q → q = 0 :=
  Iff.rfl

/-- Every updatable timed game is an initialized stopwatch game. -/
public theorem IsUpdatableTimedGame.isStopwatchGame
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (h : G.IsUpdatableTimedGame) :
    G.IsStopwatchGame :=
  fun l x ↦ Or.inr (h l x)

/-- Every timed turn-based game is an updatable timed game. -/
public theorem IsTimedGame.isUpdatableTimedGame
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (h : G.IsTimedGame) :
    G.IsUpdatableTimedGame :=
  h.1

/-- Syntactic edge determinism: any two edges from the same location with the same action whose
guards overlap agree on target location and reset function. -/
public def EdgeDeterministic (G : InitializedSingularGame L₁ L₂ X Act Obs) : Prop :=
  ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
    e₁.src = e₂.src → e₁.act = e₂.act →
    (∃ v : X → ℝ, (∀ x, v x ∈ (e₁.guard x).toSet) ∧ (∀ x, v x ∈ (e₂.guard x).toSet)) →
    e₁.dst = e₂.dst ∧ e₁.rst = e₂.rst

/-- Characterization of `EdgeDeterministic`. -/
public theorem edgeDeterministic_iff (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.EdgeDeterministic ↔
      ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges,
        e₁.src = e₂.src → e₁.act = e₂.act →
        (∃ v : X → ℝ, (∀ x, v x ∈ (e₁.guard x).toSet) ∧ (∀ x, v x ∈ (e₂.guard x).toSet)) →
        e₁.dst = e₂.dst ∧ e₁.rst = e₂.rst :=
  Iff.rfl

/-- Syntactic edge determinism implies determinism of the induced `Cslib.LTS`. -/
public theorem EdgeDeterministic.lts_deterministic
    {G : InitializedSingularGame L₁ L₂ X Act Obs} (hdet : G.EdgeDeterministic) :
    G.lts.Deterministic := by
  refine ⟨fun q m q₁ q₂ h₁ h₂ ↦ ?_⟩
  rcases h₁ with ⟨e₁, he₁, hsrc₁, hact₁, hdst₁, hgrd₁, hv₁⟩
  rcases h₂ with ⟨e₂, he₂, hsrc₂, hact₂, hdst₂, hgrd₂, hv₂⟩
  have ⟨hdst, hrst⟩ := hdet e₁ he₁ e₂ he₂ (hsrc₁.trans hsrc₂.symm) (hact₁.trans hact₂.symm)
    ⟨G.delayVal q.1 q.2 m.2, hgrd₁, hgrd₂⟩
  ext
  · exact hdst₁.symm.trans (hdst.trans hdst₂)
  · rw [hv₁, hv₂, hrst]

/-- The set of rational constants used in `G`: `0` (initial valuation), all reset values, and all
guard endpoints (`main.tex:730`, `main.tex:864`). -/
public def usedConstants (G : InitializedSingularGame L₁ L₂ X Act Obs) : Set ℚ :=
  {0} ∪
  {q : ℚ | ∃ e ∈ G.edges, ∃ x : X,
    e.rst x = some q ∨ (e.guard x).lower = q ∨ (e.guard x).upper = q}

/-- `0` always belongs to `usedConstants G`. -/
public theorem zero_mem_usedConstants (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    (0 : ℚ) ∈ G.usedConstants :=
  Or.inl rfl

/-- Every reset value on an edge of `G` belongs to `usedConstants G`. -/
public theorem rst_mem_usedConstants {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges) {x : X} {q : ℚ}
    (hq : e.rst x = some q) : q ∈ G.usedConstants :=
  Or.inr ⟨e, he, x, Or.inl hq⟩

/-- Every guard lower endpoint on an edge of `G` belongs to `usedConstants G`. -/
public theorem lower_mem_usedConstants {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges) (x : X) :
    (e.guard x).lower ∈ G.usedConstants :=
  Or.inr ⟨e, he, x, Or.inr (Or.inl rfl)⟩

/-- Every guard upper endpoint on an edge of `G` belongs to `usedConstants G`. -/
public theorem upper_mem_usedConstants {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges) (x : X) :
    (e.guard x).upper ∈ G.usedConstants :=
  Or.inr ⟨e, he, x, Or.inr (Or.inr rfl)⟩

/-- `usedConstants G` is nonempty (it always contains `0`). -/
public theorem usedConstants_nonempty (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.usedConstants.Nonempty :=
  ⟨0, G.zero_mem_usedConstants⟩

/-- When `X` is finite, `usedConstants G` is finite. -/
public theorem usedConstants_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    G.usedConstants.Finite := by
  have hprod : (G.edges ×ˢ (Set.univ : Set X)).Finite :=
    G.edges_finite.prod Set.finite_univ
  have h1 : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), p.1.rst p.2 = some q}.Finite := by
    have hsub : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), p.1.rst p.2 = some q} ⊆
        (fun p : HybridEdge (L₁ ⊕ L₂) X Act × X ↦ (p.1.rst p.2).getD 0) ''
          (G.edges ×ˢ (Set.univ : Set X)) := by
      rintro q ⟨p, hp, hq⟩
      exact ⟨p, hp, by simp [hq]⟩
    exact (hprod.image _).subset hsub
  have h2 : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), (p.1.guard p.2).lower = q}.Finite := by
    have hsub : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), (p.1.guard p.2).lower = q} ⊆
        (fun p : HybridEdge (L₁ ⊕ L₂) X Act × X ↦ (p.1.guard p.2).lower) ''
          (G.edges ×ˢ (Set.univ : Set X)) := by
      rintro q ⟨p, hp, hq⟩
      exact ⟨p, hp, hq⟩
    exact (hprod.image _).subset hsub
  have h3 : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), (p.1.guard p.2).upper = q}.Finite := by
    have hsub : {q : ℚ | ∃ p ∈ G.edges ×ˢ (Set.univ : Set X), (p.1.guard p.2).upper = q} ⊆
        (fun p : HybridEdge (L₁ ⊕ L₂) X Act × X ↦ (p.1.guard p.2).upper) ''
          (G.edges ×ˢ (Set.univ : Set X)) := by
      rintro q ⟨p, hp, hq⟩
      exact ⟨p, hp, hq⟩
    exact (hprod.image _).subset hsub
  refine (Set.finite_singleton (0 : ℚ)).union (((h1.union h2).union h3).subset ?_)
  rintro q ⟨e, he, x, h | h | h⟩
  · exact Or.inl (Or.inl ⟨(e, x), ⟨he, trivial⟩, h⟩)
  · exact Or.inl (Or.inr ⟨(e, x), ⟨he, trivial⟩, h⟩)
  · exact Or.inr ⟨(e, x), ⟨he, trivial⟩, h⟩

/-- Subtype of rational constants used in `G` (`K` in `main.tex:730`, `K_U` in `main.tex:864`). -/
public abbrev UsedConst (G : InitializedSingularGame L₁ L₂ X Act Obs) : Type :=
  {q : ℚ // q ∈ G.usedConstants}

/-- `UsedConst G` is finite whenever `X` is finite. -/
public theorem usedConst_finite [Finite X] (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Finite G.UsedConst :=
  G.usedConstants_finite.to_subtype

/-- An infinite run in `T(𝒢_S)` (`main.tex:259-261`): an infinite configuration sequence `qs`
and move sequence `ms` starting at `G.initConfig` and forming a `Cslib.LTS.OmegaExecution`. -/
public structure InfiniteRun (G : InitializedSingularGame L₁ L₂ X Act Obs) where
  /-- Sequence of configurations `q₀, q₁, q₂, ...`. -/
  configs : ωSequence (Config L₁ L₂ X)
  /-- Sequence of moves `m₁, m₂, ...` (`moves i` transitions `configs i` to `configs (i + 1)`). -/
  moves : ωSequence (Move Act)
  /-- The run starts at the initial configuration `q₀`. -/
  init_eq : configs 0 = G.initConfig
  /-- Every step is a valid transition in `G.lts`. -/
  exec : G.lts.OmegaExecution configs moves

/-- The infinite trace `tr(ρ) = lbl(q₀) · lbl(q₁) · ...` induced by an infinite run
(`main.tex:262`). -/
public def InfiniteRun.trace {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (ρ : G.InfiniteRun) : ωSequence Obs :=
  ρ.configs.map G.configLbl

/-- Pointwise evaluation of `InfiniteRun.trace`. -/
@[simp]
public theorem InfiniteRun.trace_apply {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (ρ : G.InfiniteRun) (i : ℕ) : ρ.trace i = G.configLbl (ρ.configs i) := by
  rfl

/-- A strategy of Player 1 (or Player 2) maps finite configuration sequences to moves
(`main.tex:263-266`). -/
public abbrev Strategy (L₁ : Type u) (L₂ : Type v) (X : Type w) (Act : Type z) :
    Type (max u v w z) :=
  List (Config L₁ L₂ X) → Move Act

/-- A finite prefix `hs` of configurations is a valid history consistent with Player 1 strategy
`σ₁`: it starts at `initConfig`, follows `G.lts`, and at every Player 1 step uses `σ₁`. -/
public def IsP1ConsistentHistory (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) (hs : List (Config L₁ L₂ X)) : Prop :=
  ∃ (ms : List (Move Act)) (q : Config L₁ L₂ X) (hexec : G.lts.Execution G.initConfig ms q hs),
    ∀ k (hk : k < ms.length),
      isPlayerOne (hs[k]'(by have := hexec.length; omega)) →
      ms[k] = σ₁ (hs.take (k + 1))

/-- Characterization of `IsP1ConsistentHistory`. -/
public theorem isP1ConsistentHistory_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ : Strategy L₁ L₂ X Act} {hs : List (Config L₁ L₂ X)} :
    G.IsP1ConsistentHistory σ₁ hs ↔
      ∃ (ms : List (Move Act)) (q : Config L₁ L₂ X)
        (hexec : G.lts.Execution G.initConfig ms q hs),
        ∀ k (hk : k < ms.length),
          isPlayerOne (hs[k]'(by have := hexec.length; omega)) →
          ms[k] = σ₁ (hs.take (k + 1)) := by
  rfl

/-- The singleton history `[G.initConfig]` is consistent with every Player 1 strategy. -/
public theorem isP1ConsistentHistory_singleton (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) :
    G.IsP1ConsistentHistory σ₁ [G.initConfig] :=
  ⟨[], G.initConfig, .refl G.initConfig, fun _ hk ↦ by simp at hk⟩

/-- Extending a `σ₁`-consistent history by one valid step preserves consistency. -/
public theorem isP1ConsistentHistory_append_singleton
    {G : InitializedSingularGame L₁ L₂ X Act Obs}
    {σ₁ : Strategy L₁ L₂ X Act} {hs : List (Config L₁ L₂ X)}
    (hcons : G.IsP1ConsistentHistory σ₁ hs) {hne : hs ≠ []}
    {m : Move Act} {q' : Config L₁ L₂ X}
    (htr : G.lts.Tr (hs.getLast hne) m q')
    (hp1 : isPlayerOne (hs.getLast hne) → m = σ₁ hs) :
    G.IsP1ConsistentHistory σ₁ (hs ++ [q']) := by
  rcases hcons with ⟨ms, q, hexec, hσ⟩
  have hq : hs.getLast hne = q := hexec.getLast
  rw [hq] at htr hp1
  have hexec' : G.lts.Execution G.initConfig (ms ++ [m]) q' (hs ++ [q']) :=
    hexec.comp (.of_tr htr)
  refine ⟨ms ++ [m], q', hexec', ?_⟩
  intro k hk hkP1
  have hlen : hs.length = ms.length + 1 := hexec.length
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · have hlt' : k < hs.length := by omega
    have hidx : (hs ++ [q'])[k]'(by have := hexec'.length; omega) = hs[k] :=
      List.getElem_append_left hlt'
    rw [hidx] at hkP1
    rw [List.getElem_append_left hlt, List.take_append_of_le_length (by omega)]
    exact hσ k hlt hkP1
  · have hlast : (hs ++ [q'])[ms.length]'(by have := hexec'.length; omega) = q := by
      have hlt' : ms.length < hs.length := by omega
      rw [List.getElem_append_left hlt']
      simpa [hlen] using hexec.last
    rw [hlast] at hkP1
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    rw [List.take_append_of_le_length (by omega), show ms.length + 1 = hs.length by omega,
      List.take_length]
    exact hp1 hkP1

/-- Admissibility (legality) of a Player 1 strategy `σ₁`: at every finite history consistent with
`σ₁` ending in a Player 1 configuration `q`, the proposed move `σ₁ hs` is enabled in `G.lts`
(matching the partial-function semantics `q_{i+1} = δ_S(q_i, σ₁(q₀...q_i))` of
`main.tex:267-277`). -/
public def IsAdmissibleP1Strategy (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) : Prop :=
  ∀ hs, G.IsP1ConsistentHistory σ₁ hs →
    ∀ (hne : hs ≠ []), isPlayerOne (hs.getLast hne) →
    ∃ q', G.lts.Tr (hs.getLast hne) (σ₁ hs) q'

/-- Characterization of `IsAdmissibleP1Strategy`. -/
public theorem isAdmissibleP1Strategy_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ : Strategy L₁ L₂ X Act} :
    G.IsAdmissibleP1Strategy σ₁ ↔
      ∀ hs, G.IsP1ConsistentHistory σ₁ hs →
        ∀ (hne : hs ≠ []), isPlayerOne (hs.getLast hne) →
        ∃ q', G.lts.Tr (hs.getLast hne) (σ₁ hs) q' := by
  rfl

/-- An infinite run `ρ` is induced by a pair of strategies `(σ₁, σ₂)` (`main.tex:267-277`). -/
public def IsOutcomeOfPair (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ σ₂ : Strategy L₁ L₂ X Act) (ρ : G.InfiniteRun) : Prop :=
  ∀ i : ℕ,
    (isPlayerOne (ρ.configs i) → ρ.moves i = σ₁ (ρ.configs.take (i + 1))) ∧
    (isPlayerTwo (ρ.configs i) → ρ.moves i = σ₂ (ρ.configs.take (i + 1)))

/-- Characterization of `IsOutcomeOfPair`. -/
public theorem isOutcomeOfPair_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ σ₂ : Strategy L₁ L₂ X Act} {ρ : G.InfiniteRun} :
    G.IsOutcomeOfPair σ₁ σ₂ ρ ↔
      ∀ i : ℕ,
        (isPlayerOne (ρ.configs i) → ρ.moves i = σ₁ (ρ.configs.take (i + 1))) ∧
        (isPlayerTwo (ρ.configs i) → ρ.moves i = σ₂ (ρ.configs.take (i + 1))) := by
  rfl

/-- Outcome set `Out(σ₁)` of a Player 1 strategy: all infinite runs induced by `σ₁` together with
some Player 2 strategy `σ₂` (`main.tex:278-279`). -/
public def OutcomeRuns (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) : Set G.InfiniteRun :=
  {ρ | ∃ σ₂, G.IsOutcomeOfPair σ₁ σ₂ ρ}

/-- Membership characterization for `OutcomeRuns`. -/
public theorem mem_outcomeRuns_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ : Strategy L₁ L₂ X Act} {ρ : G.InfiniteRun} :
    ρ ∈ G.OutcomeRuns σ₁ ↔ ∃ σ₂, G.IsOutcomeOfPair σ₁ σ₂ ρ := by
  rfl

/-- Set of infinite traces `{ tr(ρ) | ρ ∈ Out(σ₁) }` induced by a Player 1 strategy `σ₁`
(`main.tex:284`, `main.tex:348-349`). -/
public def OutcomeTraces (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) : Set (ωSequence Obs) :=
  InfiniteRun.trace '' G.OutcomeRuns σ₁

/-- Membership characterization for `OutcomeTraces`. -/
public theorem mem_outcomeTraces_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ : Strategy L₁ L₂ X Act} {t : ωSequence Obs} :
    t ∈ G.OutcomeTraces σ₁ ↔ ∃ ρ ∈ G.OutcomeRuns σ₁, ρ.trace = t := by
  rfl

/-- A Player 1 strategy `σ₁` satisfies a trace property `P ⊆ Obs^ω` if every trace of an outcome
of `σ₁` lies in `P` (`main.tex:284`). -/
public def SatisfiesProperty (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (σ₁ : Strategy L₁ L₂ X Act) (P : Set (ωSequence Obs)) : Prop :=
  G.OutcomeTraces σ₁ ⊆ P

/-- Characterization of `SatisfiesProperty`. -/
public theorem satisfiesProperty_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {σ₁ : Strategy L₁ L₂ X Act} {P : Set (ωSequence Obs)} :
    G.SatisfiesProperty σ₁ P ↔ G.OutcomeTraces σ₁ ⊆ P := by
  rfl

end InitializedSingularGame

section AlternatingSimulation

variable {L₁ : Type*} {L₂ : Type*} {X₁ : Type*} {Act₁ : Type*}
variable {M₁ : Type*} {M₂ : Type*} {X₂ : Type*} {Act₂ : Type*}
variable {Obs : Type*}

/-- Alternating simulation relation between two initialized singular games sharing the same
observation alphabet `Obs` (`main.tex:296-314`). -/
public structure IsAlternatingSimulation
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs)
    (R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop) : Prop where
  /-- `R ⊆ (Q₁(G₁) × Q₁(G₂)) ∪ (Q₂(G₁) × Q₂(G₂))` (`main.tex:301`). -/
  same_player : ∀ p q, R p q → p.1.isLeft = q.1.isLeft
  /-- Condition 1: related configurations carry equal observations (`main.tex:309`). -/
  lbl_eq : ∀ p q, R p q → G₁.configLbl p = G₂.configLbl q
  /-- Condition 2: Player 1 moves in `G₁` are matched by Player 1 moves in `G₂`
  (`main.tex:310`). -/
  p1_step : ∀ p q, R p q → InitializedSingularGame.isPlayerOne p →
    ∀ m p', G₁.lts.Tr p m p' → ∃ m' q', G₂.lts.Tr q m' q' ∧ R p' q'
  /-- Condition 3: Player 2 moves in `G₂` are matched by Player 2 moves in `G₁`
  (`main.tex:311-312`). -/
  p2_step : ∀ p q, R p q → InitializedSingularGame.isPlayerTwo p →
    ∀ m' q', G₂.lts.Tr q m' q' → ∃ m p', G₁.lts.Tr p m p' ∧ R p' q'

/-- `R` witnesses `T(G₁) ⪯_s T(G₂)` when `R` is an alternating simulation relating the initial
configurations (`main.tex:315-318`). -/
public structure WitnessesSim
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs)
    (R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop) : Prop where
  /-- `R` is an alternating simulation. -/
  sim : IsAlternatingSimulation G₁ G₂ R
  /-- `(q₀¹, q₀²) ∈ R`. -/
  init_rel : R G₁.initConfig G₂.initConfig

/-- Alternating simulation preorder `T(G₁) ⪯_s T(G₂)` (`main.tex:315-318`). -/
public def Simulates
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs) : Prop :=
  ∃ R, WitnessesSim G₁ G₂ R

/-- Characterization of `Simulates`. -/
public theorem simulates_iff
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs} :
    Simulates G₁ G₂ ↔ ∃ R, WitnessesSim G₁ G₂ R := by
  rfl

/-- `R` witnesses alternating bisimilarity between `T(G₁)` and `T(G₂)` when `R` witnesses
`T(G₁) ⪯_s T(G₂)` and `R⁻¹` (`flip R`) witnesses `T(G₂) ⪯_s T(G₁)` (`main.tex:320`). -/
public structure WitnessesBisim
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs)
    (R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop) : Prop where
  /-- Forward alternating simulation `R`. -/
  forward : WitnessesSim G₁ G₂ R
  /-- Reverse alternating simulation `R⁻¹`. -/
  backward : WitnessesSim G₂ G₁ (flip R)

/-- Alternating bisimilarity between `T(G₁)` and `T(G₂)` (`main.tex:320`). -/
public def Bisimilar
    (G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs)
    (G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs) : Prop :=
  ∃ R, WitnessesBisim G₁ G₂ R

/-- Characterization of `Bisimilar`. -/
public theorem bisimilar_iff
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs} :
    Bisimilar G₁ G₂ ↔ ∃ R, WitnessesBisim G₁ G₂ R := by
  rfl

/-- Helper lemma: if `R` preserves player ownership and `R p q`, then `isPlayerOne` agrees. -/
public theorem IsAlternatingSimulation.isPlayerOne_iff
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    (hR : IsAlternatingSimulation G₁ G₂ R) {p q} (hpq : R p q) :
    InitializedSingularGame.isPlayerOne p ↔ InitializedSingularGame.isPlayerOne q := by
  simp only [InitializedSingularGame.isPlayerOne, hR.same_player p q hpq]

/-- Helper lemma: if `R` preserves player ownership and `R p q`, then `isPlayerTwo` agrees. -/
public theorem IsAlternatingSimulation.isPlayerTwo_iff
    {G₁ : InitializedSingularGame L₁ L₂ X₁ Act₁ Obs}
    {G₂ : InitializedSingularGame M₁ M₂ X₂ Act₂ Obs}
    {R : Config L₁ L₂ X₁ → Config M₁ M₂ X₂ → Prop}
    (hR : IsAlternatingSimulation G₁ G₂ R) {p q} (hpq : R p q) :
    InitializedSingularGame.isPlayerTwo p ↔ InitializedSingularGame.isPlayerTwo q := by
  have h := hR.same_player p q hpq
  cases hp : p.1 <;> cases hq : q.1 <;>
    simp_all [InitializedSingularGame.isPlayerTwo]

end AlternatingSimulation

end Papers.arxiv_2409_05498
