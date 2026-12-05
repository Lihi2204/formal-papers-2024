module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim K. Weinstein, Tamara Alshammari,
   Kalle G. Timperi, Mehdi Bennis, Steven M. LaValle, "An Internal Model Principle For Robots",
   arXiv:2406.11237 (v1), https://arxiv.org/abs/2406.11237. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11237.InternalModel
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.FinCases

/-!
# Examples from Section 4 and Errata Counterexamples

This module formalizes Section 4 (*Examples*, `MAth.tex:873-994`) of
Weinstein--Alshammari--Timperi--Bennis--LaValle, *An Internal Model Principle For Robots*
(`arXiv:2406.11237v1`), and provides compiling Lean counterexamples for every recorded source
erratum:

1. **Four-state semicircle obstacle environment (`ex:Simple`, Fig. 1,
   `obstacleSemicircleEnv`)**:
   four states `Fin 4` (`0` = leftmost green state, `1, 2, 3` = white states), with actions
   `Bool` (`false` = counter-clockwise/left clamped at `0`, `true` = clockwise/right clamped at
   `3`). We prove strong connectedness, minimal distinguishability, pointedness of the green
   sensor output, and apply `pointed_minimallyDistinguishing_internal_model_iso` (`cor:Main1`).
2. **Four-state circular environment (`ex:Simple`, Fig. 2, `circularFourEnv`)**:
   state space `ZMod 4` acted on transitively by the finite group `Multiplicative (ZMod 4)`
   with symmetric generator set `{ofAdd 1, ofAdd (-1)}`, green at state `0` and white elsewhere.
   We apply both `pointed_minimallyDistinguishing_internal_model_iso` (`cor:Main1`) and
   `groupAction_internal_model_of_isTorsion` (`cor:GroupAction`).
3. **Three-joint discrete robot arm with obstacles (`ex:RobotArm`, Fig. 3,
   `robotArmExternal`, `robotArm_internal_model_iso`)**:
   modeled on an arbitrary reachable sub-configuration space `X := { x : Config N // P x }` of
   the discrete 3-torus `(ZMod N)^3` where each joint rotation `u : JointAction` acts by `±1`
   coordinatewise unless blocked by an obstacle (in which case the state stays fixed, matching
   `MAth.tex:965-987`), and a single proprioceptive click output distinguishes one home state
   `x₀`. We prove minimal distinguishability directly from `x + δ = x' + δ → x = x'` in
   `(ZMod N)^3` together with obstacle-clamping, and derive the internal model isomorphism under
   strong connectedness on the reachable workspace.
4. **Errata counterexamples (`README.md#formalization-notes`)**:
   - `suffWD_literal_counterexample`: `lem:SuffWD` (`MAth.tex:339-344`) fails as stated for
     "$E$ is $h$-closed" (`M.outputKer ≤ E`): the total relation `⊤` is sufficient and `h`-closed
     on `Bool`, yet no quotient map `q : Quotient ⊤ → Bool` satisfies `q ⟦s⟧ = s`.
   - `groupAction_nonMonoidGen_counterexample`: `cor:GroupAction` (`MAth.tex:855-864`) fails when
     `U ⊆ G` generates `G` as a group (`Subgroup.closure U = ⊤`) but not as a monoid: for
     `G = Multiplicative ℤ` and `U = {Multiplicative.ofAdd 1}` acting transitively on `ℤ`,
     `groupActionExternal U act 0 h` is not strongly connected (`0` cannot reach `-1` using
     only forward steps `+1`), and its exploratory quotient does not recover `E`.

## Main declarations

- `Papers.arxiv_2406_11237.obstacleSemicircleEnv`,
  `Papers.arxiv_2406_11237.obstacleSemicircle_internal_model_iso`
- `Papers.arxiv_2406_11237.circularFourEnv`,
  `Papers.arxiv_2406_11237.circularFour_internal_model_iso`
- `Papers.arxiv_2406_11237.JointAction`,
  `Papers.arxiv_2406_11237.robotArmExternal`,
  `Papers.arxiv_2406_11237.robotArm_internal_model_iso`
- `Papers.arxiv_2406_11237.suffWD_literal_counterexample`,
  `Papers.arxiv_2406_11237.groupAction_nonMonoidGen_counterexample`

## Source correspondence

Corresponds to `MAth.tex`, Section 4 (L873–L994):
- `MAth.tex:904-913`, `950-958` (`ex:Simple`, Fig. 1): `obstacleSemicircleEnv`,
  `obstacleSemicircle_internal_model_iso`
- `MAth.tex:943-958` (`ex:Simple`, Fig. 2): `circularFourEnv`, `circularFour_internal_model_iso`
- `MAth.tex:965-994` (`ex:RobotArm`, Fig. 3): `JointAction`, `robotArmExternal`,
  `robotArmExternal_isMinimallyDistinguishing`, `robotArm_internal_model_iso`
-/

@[expose] public section

namespace Papers.arxiv_2406_11237

open TauCeti

section SectionFourExamples

/-- Binary sensor color (`green` or `white`) for the four-state environments. -/
inductive SimpleColor : Type
  | green
  | white
  deriving DecidableEq

/-- Motor actions for the 1D 4-state environments (`left` or `right`). -/
inductive LRMove : Type
  | left
  | right
  deriving DecidableEq

/-- Four-state semicircle obstacle environment on `Fin 4` where state `0` (green) clamps
`LRMove.left` at `0` and state `3` clamps `LRMove.right` at `3`. -/
def obstacleSemicircleEnv : DFAO LRMove (Fin 4) SimpleColor where
  step s a := match a with
    | .left => if s = 0 then 0 else s - 1
    | .right => if s = 3 then 3 else s + 1
  start := 0
  output s := if s = 0 then .green else .white

/-- `obstacleSemicircleEnv` is strongly connected. -/
theorem obstacleSemicircleEnv_isStronglyConnected :
    obstacleSemicircleEnv.IsStronglyConnected := by
  intro s₁ s₂
  have h0 : ∀ s : Fin 4, ∃ w : List LRMove, obstacleSemicircleEnv.evalFrom s w = 0 := by
    intro s
    fin_cases s
    · exact ⟨[], by simp⟩
    · exact ⟨[.left], by simp [obstacleSemicircleEnv]⟩
    · exact ⟨[.left, .left], by simp [obstacleSemicircleEnv]⟩
    · exact ⟨[.left, .left, .left], by simp [obstacleSemicircleEnv]⟩
  have hr : ∀ s : Fin 4, ∃ w : List LRMove, obstacleSemicircleEnv.evalFrom 0 w = s := by
    intro s
    fin_cases s
    · exact ⟨[], by simp⟩
    · exact ⟨[.right], by simp [obstacleSemicircleEnv]⟩
    · exact ⟨[.right, .right], by simp [obstacleSemicircleEnv]⟩
    · exact ⟨[.right, .right, .right], by simp [obstacleSemicircleEnv]⟩
  obtain ⟨w₁, hw₁⟩ := h0 s₁
  obtain ⟨w₂, hw₂⟩ := hr s₂
  exact ⟨w₁ ++ w₂, by rw [DFAO.evalFrom_append, hw₁, hw₂]⟩

/-- `obstacleSemicircleEnv` is minimally distinguishing. -/
theorem obstacleSemicircleEnv_isMinimallyDistinguishing :
    IsMinimallyDistinguishing obstacleSemicircleEnv := by
  intro s₀ s₁ s₂ a h₁ h₂
  cases a <;> fin_cases s₀ <;> fin_cases s₁ <;> fin_cases s₂ <;>
    simp_all [obstacleSemicircleEnv]

/-- The sensor output of `obstacleSemicircleEnv` is pointed at state `0` (`SimpleColor.green`). -/
theorem obstacleSemicircleEnv_isPointedLabel :
    IsPointedLabel obstacleSemicircleEnv.output := by
  refine ⟨0, fun s hs ↦ ?_⟩
  fin_cases s <;> simp_all [obstacleSemicircleEnv]

/-- Internal model recovery isomorphism for `obstacleSemicircleEnv` starting at any `x₀ : Fin 4`. -/
noncomputable def obstacleSemicircle_internal_model_iso (x₀ : Fin 4) :
    DFAO.Iso
      ((DFAO.free LRMove).quotient
        ((DFAO.free LRMove).msr (sensoryIndistinguishability obstacleSemicircleEnv x₀))
        ((DFAO.free LRMove).isSufficient_msr _))
      obstacleSemicircleEnv :=
  pointed_minimallyDistinguishing_internal_model_iso obstacleSemicircleEnv
    obstacleSemicircleEnv_isStronglyConnected
    obstacleSemicircleEnv_isMinimallyDistinguishing
    obstacleSemicircleEnv_isPointedLabel
    x₀

/-- Two-element generator subset `{+1, -1}` of the cyclic group `Multiplicative (ZMod 4)`
corresponding to clockwise and counter-clockwise steps on a 4-cycle. -/
def circularGenerators : Set (Multiplicative (ZMod 4)) :=
  {Multiplicative.ofAdd (1 : ZMod 4), Multiplicative.ofAdd (-1 : ZMod 4)}

/-- Transitive right group action of `Multiplicative (ZMod 4)` on `ZMod 4`. -/
def zmod4RightAct (x : ZMod 4) (g : Multiplicative (ZMod 4)) : ZMod 4 :=
  x + g.toAdd

/-- Pointed green/white sensor map on `ZMod 4` (`0` is green, `1, 2, 3` are white). -/
def circularColor (x : ZMod 4) : SimpleColor :=
  if x = 0 then .green else .white

/-- Four-state circular environment modeled via `groupActionExternal` on `ZMod 4` with generator
set `circularGenerators` and initial state `0`. -/
def circularFourEnv :
    DFAO circularGenerators (ZMod 4) SimpleColor :=
  groupActionExternal circularGenerators zmod4RightAct 0 circularColor

/-- `circularGenerators` generates `Multiplicative (ZMod 4)` as a group. -/
theorem subgroup_closure_circularGenerators :
    Subgroup.closure circularGenerators = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈ Subgroup.closure circularGenerators :=
    Subgroup.subset_closure (Or.inl rfl)
  have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ Subgroup.closure circularGenerators := by
    have hmul :
        Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) ∈
          Subgroup.closure circularGenerators :=
      mul_mem h1 h1
    have heq :
        Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) =
          Multiplicative.ofAdd (2 : ZMod 4) := by
      change Multiplicative.ofAdd ((1 : ZMod 4) + 1) = Multiplicative.ofAdd (2 : ZMod 4)
      decide
    rwa [heq] at hmul
  have h3 : Multiplicative.ofAdd (3 : ZMod 4) ∈ Subgroup.closure circularGenerators := by
    have hmul :
        Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) ∈
          Subgroup.closure circularGenerators :=
      mul_mem h2 h1
    have heq :
        Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) =
          Multiplicative.ofAdd (3 : ZMod 4) := by
      change Multiplicative.ofAdd ((2 : ZMod 4) + 1) = Multiplicative.ofAdd (3 : ZMod 4)
      decide
    rwa [heq] at hmul
  have hmem : ∀ a : ZMod 4, Multiplicative.ofAdd a ∈ Subgroup.closure circularGenerators := by
    intro a
    fin_cases a
    · exact one_mem _
    · exact h1
    · exact h2
    · exact h3
  exact hmem g.toAdd

/-- Every element of `Multiplicative (ZMod 4)` has finite order dividing `4`. -/
theorem multiplicative_zmod4_isOfFinOrder (g : Multiplicative (ZMod 4)) :
    IsOfFinOrder g := by
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, ?_⟩
  have hpow : ∀ a : ZMod 4, (Multiplicative.ofAdd a) ^ (4 : ℕ) = 1 := by
    intro a
    fin_cases a <;> decide
  exact hpow g.toAdd

/-- `circularColor` is pointed at `0`. -/
theorem circularColor_isPointedLabel : IsPointedLabel circularColor := by
  refine ⟨0, fun x hx ↦ ?_⟩
  change circularColor 0 = circularColor x at hx
  fin_cases x <;> simp_all [circularColor]

/-- Internal model recovery isomorphism for the four-state circular environment with finite group
`Multiplicative (ZMod 4)`. -/
noncomputable def circularFour_internal_model_iso (x₀ : ZMod 4) :
    DFAO.Iso
      ((DFAO.free circularGenerators).quotient
        ((DFAO.free circularGenerators).msr
          (sensoryIndistinguishability
            (groupActionExternal circularGenerators zmod4RightAct x₀ circularColor) x₀))
        ((DFAO.free circularGenerators).isSufficient_msr _))
      (groupActionExternal circularGenerators zmod4RightAct x₀ circularColor) :=
  groupAction_internal_model_of_isTorsion
    multiplicative_zmod4_isOfFinOrder
    circularGenerators
    subgroup_closure_circularGenerators
    zmod4RightAct
    (fun x ↦ add_zero x)
    (fun x g₁ g₂ ↦ by simp [zmod4RightAct, add_assoc])
    (fun x₁ x₂ ↦ ⟨Multiplicative.ofAdd (x₂ - x₁), by simp [zmod4RightAct]⟩)
    circularColor
    circularColor_isPointedLabel
    x₀

/-- Discrete 3-torus joint configuration `(ZMod N) × (ZMod N) × (ZMod N)` for a three-joint robot
arm (each joint angle takes values in `ℤ/Nℤ`). -/
abbrev JointConfig (N : ℕ) : Type := ZMod N × ZMod N × ZMod N

/-- Single-joint incremental motor commands `±1` on one of the three joints (`Fin 3 × Bool`). -/
structure JointAction : Type where
  /-- Index of the actuated joint (`0`, `1`, or `2`). -/
  joint : Fin 3
  /-- Rotation direction (`true` for `+1`, `false` for `-1`). -/
  dir : Bool
  deriving DecidableEq

/-- Coordinate step `δ : JointConfig N` corresponding to a motor action `JointAction`. -/
def jointStep (N : ℕ) (u : JointAction) : JointConfig N :=
  let s : ZMod N := if u.dir then 1 else -1
  match u.joint with
  | 0 => (s, 0, 0)
  | 1 => (0, s, 0)
  | 2 => (0, 0, s)

/-- Translating two distinct 3-torus joint configurations by the same `jointStep N u` leaves them
distinct (`JointConfig N` is cancellative). -/
theorem add_jointStep_injective (N : ℕ) (u : JointAction) :
    Function.Injective (fun x : JointConfig N ↦ x + jointStep N u) := by
  intro x₁ x₂ h
  exact add_right_cancel h

/-- Proprioceptive feedback alphabet for the robot arm: a click at the designated home state `x₀`
and silence elsewhere. -/
inductive ProprioClick : Type
  | click
  | silent
  deriving DecidableEq

/-- Obstacle-clamped external system for the three-joint discrete robot arm: states are
collision-free joint configurations `{x : JointConfig N // free x}` on the discrete 3-torus; an
action `u` translates `x` by `jointStep N u` when the target configuration is obstacle-free, and
keeps `x` stationary when pushing against an obstacle; the sensor emits `ProprioClick.click`
solely at `x₀`. -/
noncomputable def robotArmExternal {N : ℕ} (free : JointConfig N → Prop)
    [DecidablePred free] (x₀ : {x : JointConfig N // free x}) :
    DFAO JointAction {x : JointConfig N // free x} ProprioClick where
  step x u :=
    if h : free (x.1 + jointStep N u) then ⟨x.1 + jointStep N u, h⟩ else x
  start := x₀
  output x := by
    classical
    exact if x = x₀ then .click else .silent

/-- Transition step of `robotArmExternal`. -/
theorem robotArmExternal_step {N : ℕ} (free : JointConfig N → Prop) [DecidablePred free]
    (x₀ x : {x : JointConfig N // free x}) (u : JointAction) :
    (robotArmExternal free x₀).step x u =
      if h : free (x.1 + jointStep N u) then ⟨x.1 + jointStep N u, h⟩ else x := rfl

/-- When target `x.1 + jointStep N u` is obstacle-free, `robotArmExternal` moves to it. -/
theorem robotArmExternal_step_pos {N : ℕ} {free : JointConfig N → Prop} [DecidablePred free]
    {x₀ x : {x : JointConfig N // free x}} {u : JointAction} (h : free (x.1 + jointStep N u)) :
    ((robotArmExternal free x₀).step x u).1 = x.1 + jointStep N u := by
  rw [robotArmExternal_step, dite_eq_left_of_eq_true (eq_true h)]

/-- When target `x.1 + jointStep N u` hits an obstacle, `robotArmExternal` stays at `x`. -/
theorem robotArmExternal_step_neg {N : ℕ} {free : JointConfig N → Prop} [DecidablePred free]
    {x₀ x : {x : JointConfig N // free x}} {u : JointAction} (h : ¬ free (x.1 + jointStep N u)) :
    (robotArmExternal free x₀).step x u = x := by
  rw [robotArmExternal_step, dite_eq_right_of_eq_false (eq_false h)]

/-- For `robotArmExternal`, if either state hits an obstacle it stays fixed, and if neither hits
an obstacle then `x₁ + δ = x₂ + δ` implies `x₁ = x₂`; hence `robotArmExternal` is minimally
distinguishing. -/
theorem robotArmExternal_isMinimallyDistinguishing {N : ℕ} (free : JointConfig N → Prop)
    [DecidablePred free] (x₀ : {x : JointConfig N // free x}) :
    IsMinimallyDistinguishing (robotArmExternal free x₀) := by
  intro s₀ s₁ s₂ u hs₁ hs₂
  rw [robotArmExternal_step] at hs₁ hs₂
  split_ifs at hs₁ hs₂ with h₁ h₂
  · right; left
    exact Subtype.ext (add_jointStep_injective N u (congrArg Subtype.val (hs₁.trans hs₂.symm)))
  · right; right
    exact hs₂.symm
  · left
    exact hs₁.symm
  · left
    exact hs₁.symm

/-- The proprioceptive click output of `robotArmExternal` is pointed at `x₀`. -/
theorem robotArmExternal_isPointedLabel {N : ℕ} (free : JointConfig N → Prop)
    [DecidablePred free] (x₀ : {x : JointConfig N // free x}) :
    IsPointedLabel (robotArmExternal free x₀).output := by
  refine ⟨x₀, fun x hx ↦ ?_⟩
  change (robotArmExternal free x₀).output x₀ = (robotArmExternal free x₀).output x at hx
  by_cases heq : x = x₀
  · exact heq
  · exfalso
    have h0 : (robotArmExternal free x₀).output x₀ = .click := by
      simp [robotArmExternal]
    have hx' : (robotArmExternal free x₀).output x = .silent := by
      simp [robotArmExternal, heq]
    rw [h0, hx'] at hx
    exact absurd hx (by decide)

/-- Whenever the collision-free configuration space `{x : JointConfig N // free x}` is strongly
connected under joint increments, minimal sufficient refinement of sensory indistinguishability
recovers `robotArmExternal` up to transition isomorphism from the single proprioceptive click. -/
noncomputable def robotArm_internal_model_iso {N : ℕ} (free : JointConfig N → Prop)
    [DecidablePred free] (x₀ : {x : JointConfig N // free x})
    (hconn : (robotArmExternal free x₀).IsStronglyConnected) :
    DFAO.Iso
      ((DFAO.free JointAction).quotient
        ((DFAO.free JointAction).msr (sensoryIndistinguishability (robotArmExternal free x₀) x₀))
        ((DFAO.free JointAction).isSufficient_msr _))
      (robotArmExternal free x₀) :=
  pointed_minimallyDistinguishing_internal_model_iso
    (robotArmExternal free x₀)
    hconn
    (robotArmExternal_isMinimallyDistinguishing free x₀)
    (robotArmExternal_isPointedLabel free x₀)
    x₀

/-- Non-vacuity witness for `robotArm_internal_model_iso` with a concrete obstacle `(1, 1, 1)`
excluded from `(ZMod 2)^3`: every pair of obstacle-free configurations is mutually reachable and
an obstructed transition clamps in place. -/
theorem robotArm_joint_nonvacuous :
    ∃ (free : JointConfig 2 → Prop) (_ : DecidablePred free)
      (x₀ : {x : JointConfig 2 // free x}),
      ¬ free (1, 1, 1) ∧
      (robotArmExternal free x₀).IsStronglyConnected ∧
      IsMinimallyDistinguishing (robotArmExternal free x₀) ∧
      IsPointedLabel (robotArmExternal free x₀).output := by
  let free : JointConfig 2 → Prop := fun x ↦ x ≠ (1, 1, 1)
  let x₀ : {x : JointConfig 2 // free x} := ⟨(0, 0, 0), by decide⟩
  refine ⟨free, inferInstance, x₀, by decide, fun s₁ s₂ ↦ ?_,
    robotArmExternal_isMinimallyDistinguishing free x₀,
    robotArmExternal_isPointedLabel free x₀⟩
  let u0 : JointAction := ⟨0, true⟩
  let u1 : JointAction := ⟨1, true⟩
  let u2 : JointAction := ⟨2, true⟩
  have step1 : ∀ (a : JointConfig 2) (ha : free a) (u : JointAction)
      (hb : free (a + jointStep 2 u)),
      (robotArmExternal free x₀).step ⟨a, ha⟩ u = ⟨a + jointStep 2 u, hb⟩ :=
    fun a ha u hb ↦ Subtype.ext (robotArmExternal_step_pos (x := ⟨a, ha⟩) hb)
  have hreach0 : ∀ s : {x : JointConfig 2 // free x},
      ∃ w : List JointAction, (robotArmExternal free x₀).evalFrom s w = x₀ := by
    rintro ⟨⟨a, b, c⟩, hs⟩
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact ⟨[], by simp; rfl⟩
    · exact ⟨[u2], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact ⟨[u1], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u1 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact ⟨[u1, u2], by
        rw [DFAO.evalFrom_cons, step1 _ _ u1 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact ⟨[u0], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u0 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact ⟨[u0, u2], by
        rw [DFAO.evalFrom_cons, step1 _ _ u0 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact ⟨[u0, u1], by
        rw [DFAO.evalFrom_cons, step1 _ _ u0 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u1 (by decide)]
        exact Subtype.ext (by dsimp [jointStep]; decide)⟩
    · exact False.elim (hs rfl)
  have hfrom0 : ∀ s : {x : JointConfig 2 // free x},
      ∃ w : List JointAction, (robotArmExternal free x₀).evalFrom x₀ w = s := by
    rintro ⟨⟨a, b, c⟩, hs⟩
    fin_cases a <;> fin_cases b <;> fin_cases c
    · exact ⟨[], by simp; rfl⟩
    · exact ⟨[u2], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u2]; decide)⟩
    · exact ⟨[u1], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u1 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u1]; decide)⟩
    · exact ⟨[u1, u2], by
        rw [DFAO.evalFrom_cons, step1 _ _ u1 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u1, u2]; decide)⟩
    · exact ⟨[u0], by
        rw [DFAO.evalFrom_singleton, step1 _ _ u0 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u0]; decide)⟩
    · exact ⟨[u0, u2], by
        rw [DFAO.evalFrom_cons, step1 _ _ u0 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u2 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u0, u2]; decide)⟩
    · exact ⟨[u0, u1], by
        rw [DFAO.evalFrom_cons, step1 _ _ u0 (by decide), DFAO.evalFrom_singleton,
          step1 _ _ u1 (by decide)]
        exact Subtype.ext (by dsimp [jointStep, u0, u1]; decide)⟩
    · exact False.elim (hs rfl)
  obtain ⟨w₁, hw₁⟩ := hreach0 s₁
  obtain ⟨w₂, hw₂⟩ := hfrom0 s₂
  exact ⟨w₁ ++ w₂, by rw [DFAO.evalFrom_append, hw₁, hw₂]⟩

end SectionFourExamples

section ErrataCounterexamples

/-- Counterexample showing that output-closedness (`M.outputKer ≤ E`) and `M`-sufficiency do
not guarantee well-defined descent of `M.output` to `Quotient E`: on `M : DFAO Unit Bool Bool`
with identity output `output s = s`, the total relation `E = ⊤` is both `M`-sufficient and
`M.output`-closed, yet no function `q : Quotient (⊤ : Setoid Bool) → Bool` satisfies
`∀ s, q ⟦s⟧ = s`. -/
theorem suffWD_literal_counterexample :
    ∃ (M : DFAO Unit Bool Bool) (E : Setoid Bool),
      M.IsSufficient E ∧ M.IsOutputClosed E ∧
      ¬ ∃ q : Quotient E → Bool, ∀ s : Bool, q (Quotient.mk E s) = M.output s := by
  let M : DFAO Unit Bool Bool := ⟨fun s _ ↦ s, false, id⟩
  refine ⟨M, ⊤, M.isSufficient_top, fun _ _ _ ↦ trivial, ?_⟩
  rintro ⟨q, hq⟩
  have hmk : (Quotient.mk (⊤ : Setoid Bool) false) = Quotient.mk (⊤ : Setoid Bool) true :=
    Quotient.sound trivial
  have hf := hq false
  have ht := hq true
  rw [hmk, ht] at hf
  exact absurd hf (by decide)

/-- Counterexample showing that group generation (`Subgroup.closure U = ⊤`) alone does not imply
strong connectedness or internal model recovery for `groupActionExternal`: let
`G = Multiplicative ℤ` acting transitively on `ℤ` by `x + g.toAdd`, and let
`U = {Multiplicative.ofAdd 1}` with pointed output `h x = (x == 0)`. Then
`Subgroup.closure U = ⊤`, `act` is transitive, and `h` is pointed, yet:
1. the restricted system `E := groupActionExternal U act 0 h` is **not** strongly connected
   (no word over `U` reaches `-1` from `0`, since every step adds `+1`); and
2. `(DFAO.free U) / msr (sensoryIndistinguishability E 0)` is **not** transition-isomorphic to
   `E`, because every non-empty word evaluates to a strictly positive integer where `h` outputs
   `false`, so `[u₀]` and `[u₀, u₀]` are equivalent in `msr (sensoryIndistinguishability E 0)`
   and have a self-loop under `u₀`, whereas `act x 1 = x + 1 ≠ x` on `ℤ`. -/
theorem groupAction_nonMonoidGen_counterexample :
    let G := Multiplicative ℤ
    let U : Set G := {Multiplicative.ofAdd (1 : ℤ)}
    let act : ℤ → G → ℤ := fun x g ↦ x + g.toAdd
    let h : ℤ → Bool := fun x ↦ decide (x = 0)
    let E := groupActionExternal U act 0 h
    Subgroup.closure U = ⊤ ∧
    (∀ x₁ x₂ : ℤ, ∃ g : G, act x₁ g = x₂) ∧
    IsPointedLabel h ∧
    ¬ E.IsStronglyConnected ∧
    IsEmpty
      (DFAO.Iso
        ((DFAO.free U).quotient
          ((DFAO.free U).msr (sensoryIndistinguishability E 0))
          ((DFAO.free U).isSufficient_msr _))
        E) := by
  intro G U act h E
  have hgen : Subgroup.closure U = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure U :=
      Subgroup.subset_closure rfl
    have hz : ∀ n : ℤ, Multiplicative.ofAdd n ∈ Subgroup.closure U := by
      intro n
      have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd n := by
        change Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd n
        simp
      rw [← hpow]
      exact zpow_mem h1 n
    exact hz g.toAdd
  have htrans : ∀ x₁ x₂ : ℤ, ∃ g : G, act x₁ g = x₂ := fun x₁ x₂ ↦
    ⟨Multiplicative.ofAdd (x₂ - x₁), by simp [act]⟩
  have hpt : IsPointedLabel h := by
    refine ⟨0, fun x hx ↦ ?_⟩
    change h 0 = h x at hx
    simp only [h] at hx
    by_cases h0 : x = 0
    · exact h0
    · simp [h0] at hx
  have heval : ∀ (x : ℤ) (w : List U), E.evalFrom x w = x + w.length := by
    intro x w
    induction w generalizing x with
    | nil => simp
    | cons u w ih =>
      have hu : u.1 = Multiplicative.ofAdd (1 : ℤ) := u.2
      rw [DFAO.evalFrom_cons, groupActionExternal_step, hu, ih]
      simp [act]
      omega
  have hnotconn : ¬ E.IsStronglyConnected := by
    intro hconn
    obtain ⟨w, hw⟩ := hconn 0 (-1)
    rw [heval] at hw
    omega
  refine ⟨hgen, htrans, hpt, hnotconn, ⟨fun iso ↦ ?_⟩⟩
  let u₀ : U := ⟨Multiplicative.ofAdd (1 : ℤ), rfl⟩
  let q1 := Quotient.mk ((DFAO.free U).msr (sensoryIndistinguishability E 0)) [u₀]
  let q2 := Quotient.mk ((DFAO.free U).msr (sensoryIndistinguishability E 0)) [u₀, u₀]
  have hqeq : q1 = q2 := by
    apply Quotient.sound
    intro v
    change h (E.evalFrom 0 ((DFAO.free U).evalFrom [u₀] v)) =
      h (E.evalFrom 0 ((DFAO.free U).evalFrom [u₀, u₀] v))
    rw [DFAO.evalFrom_free, DFAO.evalFrom_free, heval, heval]
    have h1 : (0 : ℤ) + ↑([u₀] ++ v).length ≠ 0 := by simp; omega
    have h2 : (0 : ℤ) + ↑([u₀, u₀] ++ v).length ≠ 0 := by simp; omega
    have hf1 : h ((0 : ℤ) + ↑([u₀] ++ v).length) = false := decide_eq_false h1
    have hf2 : h ((0 : ℤ) + ↑([u₀, u₀] ++ v).length) = false := decide_eq_false h2
    exact hf1.trans hf2.symm
  have hiso_step : E.step (iso q1) u₀ = iso q1 := by
    have hstep1 :
        ((DFAO.free U).quotient ((DFAO.free U).msr (sensoryIndistinguishability E 0))
          ((DFAO.free U).isSufficient_msr _)).step q1 u₀ = q2 :=
      rfl
    have hmap := iso.map_step q1 u₀
    rw [hstep1, ← hqeq] at hmap
    exact hmap.symm
  change act (iso q1) u₀.1 = iso q1 at hiso_step
  have hu : u₀.1 = Multiplicative.ofAdd (1 : ℤ) := rfl
  rw [hu] at hiso_step
  dsimp [act] at hiso_step
  omega

end ErrataCounterexamples

end Papers.arxiv_2406_11237
