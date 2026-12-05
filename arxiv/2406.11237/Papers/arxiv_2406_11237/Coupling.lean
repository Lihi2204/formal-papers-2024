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

public import PaperLib.Computability.Automata.MooreCongruence
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Couplings, Surpriselessness, and Bisimulation Equivalence

This module formalizes Section 1 (*Surpriseless couplings and bisimulation*) of
Weinstein--Alshammari--Timperi--Bennis--LaValle, *An Internal Model Principle For Robots*
(`arXiv:2406.11237v1`), stated directly on the canonical `TauCeti.DFAO` carrier and the
transition-system infrastructure in `PaperLib.Computability.Automata.MooreCongruence`:

- **Sensorimotor, internal, exploratory, and external systems**: represented via `TauCeti.DFAO`
  with input alphabets `U × Y` (sensorimotor/internal) and `U` (exploratory/external), including
  the universal internal system `universalInternalSystem U Y := TauCeti.DFAO.free (U × Y)` and
  the universal exploratory system `universalExploratorySystem U := TauCeti.DFAO.free U`.
- **Exploratory internal systems**: systems `I : TauCeti.DFAO (U × Y) ι Δ` whose transition step
  is independent of sensor observations `y : Y` (`IsExploratory`), together with the canonical
  forgetting conversion `ofExploratory` from `TauCeti.DFAO U ι Δ` to `TauCeti.DFAO (U × Y) ι Δ`.
- **Coupled system `coupledSystem E I`**: synchronous product transition system on `X × ι` over
  motor commands `U`, evolving by `(x, ι) ↦ (E.step x u, I.step ι (u, E.output x))`, with
  projected state action `E.evalFrom` and coupled internal trajectory `intDiamond`, plus the
  induced `FreeMonoid U` monoid action.
- **Restricted internal system `restrictedInternalSystem E I x₀ ι₀`** and **surpriselessness
  (`IsSurpriseless`)**: a pair `(x₀, ι₀)` is surpriseless when identical coupled internal states
  guarantee identical external observations (`E.output`).
- **Universal surpriselessness (`isSurpriseless_universalInternal`)**: coupling
  `universalInternalSystem U Y` to any environment `E` at any `(x₀, s₀)` is surpriseless.
- **Bisimulation equivalence (`IsBisimulationEquiv`)**, **induced labeling
  (`exists_unique_label_of_surpriseless`)**, and **surpriselessness-bisimulation equivalence
  (`surpriseless_iff_bisimulation_iff`)**: under strong connectedness of `coupledSystem E I`,
  `(x₀, ι₀)` is surpriseless iff the sensor reconstruction map `hHat : ι → Y` is well-defined
  iff `(x₀, ι₀)` are bisimulation-equivalent over `hHat`.

## Main declarations

- `Papers.arxiv_2406_11237.IsExploratory`, `Papers.arxiv_2406_11237.ofExploratory`
- `Papers.arxiv_2406_11237.universalInternalSystem`,
  `Papers.arxiv_2406_11237.universalExploratorySystem`
- `Papers.arxiv_2406_11237.coupledSystem`, `Papers.arxiv_2406_11237.intDiamond`,
  `Papers.arxiv_2406_11237.restrictedInternalSystem`
- `Papers.arxiv_2406_11237.IsSurpriseless`,
  `Papers.arxiv_2406_11237.isSurpriseless_universalInternal`
- `Papers.arxiv_2406_11237.IsBisimulationEquiv`,
  `Papers.arxiv_2406_11237.exists_unique_label_of_surpriseless`,
  `Papers.arxiv_2406_11237.surpriseless_iff_bisimulation_iff`

## Source correspondence

Corresponds to `MAth.tex`, Section 1 (L1–L255):
- `MAth.tex:21-35` (DTS, sensorimotor, internal, external systems): `TauCeti.DFAO`
- `MAth.tex:47-59` (`def:Exploratory`): `IsExploratory`, `ofExploratory`,
  `isExploratory_ofExploratory`
- `MAth.tex:72-92` (`def:FreeDTS`, `def:specialcases`): `universalInternalSystem`,
  `universalExploratorySystem`
- `MAth.tex:95-114` (`def:star_op`, `def:Coupling`): `TauCeti.DFAO.evalFrom`, `coupledSystem`
- `MAth.tex:119-140` (coupled trajectories and monoid action remark): `intDiamond`,
  `coupledFreeMonoidAction`
- `MAth.tex:145-162` (`def:Restr`, Surpriseless): `restrictedInternalSystem`, `IsSurpriseless`
- `MAth.tex:170-183` (Universal coupling theorem): `isSurpriseless_universalInternal`
- `MAth.tex:186-230` (Bisimulation, `def:StronglyConnected`, `lem:Surpriseless`,
  `thm:SurpriselessIsBisim`): `IsBisimulationEquiv`, `exists_unique_label_of_surpriseless`,
  `surpriseless_iff_bisimulation_iff`
-/

@[expose] public section

namespace Papers.arxiv_2406_11237

open TauCeti

section Systems

universe u v w z

variable {U : Type u} {Y : Type v} {X : Type w} {ι : Type z}

/-- An internal system `I : DFAO (U × Y) ι Δ` is *exploratory* if its transition function does not
depend on the sensory input `y : Y`. -/
def IsExploratory {Δ : Type*} (I : DFAO (U × Y) ι Δ) : Prop :=
  ∀ (s : ι) (u : U) (y y' : Y), I.step s (u, y) = I.step s (u, y')

/-- Definitional expansion of `IsExploratory`. -/
lemma isExploratory_def {Δ : Type*} (I : DFAO (U × Y) ι Δ) :
    IsExploratory I = ∀ (s : ι) (u : U) (y y' : Y), I.step s (u, y) = I.step s (u, y') := rfl

/-- Characterization of `IsExploratory`. -/
@[simp]
theorem isExploratory_iff {Δ : Type*} (I : DFAO (U × Y) ι Δ) :
    IsExploratory I ↔ ∀ (s : ι) (u : U) (y y' : Y), I.step s (u, y) = I.step s (u, y') :=
  Iff.rfl

/-- Lift an exploratory system `(ι, U, φ)` (modeled as `DFAO U ι Δ`) to a sensorimotor internal
system `DFAO (U × Y) ι Δ` ignoring the sensor coordinate. -/
def ofExploratory {Δ : Type*} (I : DFAO U ι Δ) : DFAO (U × Y) ι Δ :=
  I.comap Prod.fst

/-- Transition step of `ofExploratory I`. -/
@[simp]
theorem ofExploratory_step {Δ : Type*} (I : DFAO U ι Δ) (s : ι) (u : U) (y : Y) :
    (ofExploratory (Y := Y) I).step s (u, y) = I.step s u := by
  simp [ofExploratory]

/-- Every system of the form `ofExploratory I` is exploratory. -/
theorem isExploratory_ofExploratory {Δ : Type*} (I : DFAO U ι Δ) :
    IsExploratory (ofExploratory (Y := Y) I) := by
  intro s u y y'
  simp

/-- The universal information transition system on motor-sensor pairs `U × Y`. -/
def universalInternalSystem (U : Type u) (Y : Type v) :
    DFAO (U × Y) (List (U × Y)) (List (U × Y)) :=
  DFAO.free (U × Y)

/-- Transition step of `universalInternalSystem`. -/
@[simp]
theorem universalInternalSystem_step (w : List (U × Y)) (a : U × Y) :
    (universalInternalSystem U Y).step w a = w ++ [a] := rfl

/-- The universal exploratory system generated by motor commands `U`. -/
def universalExploratorySystem (U : Type u) : DFAO U (List U) (List U) :=
  DFAO.free U

/-- Transition step of `universalExploratorySystem`. -/
@[simp]
theorem universalExploratorySystem_step (w : List U) (u : U) :
    (universalExploratorySystem U).step w u = w ++ [u] := rfl

end Systems

section CouplingAndSurpriseless

universe u v w z z'

variable {U : Type u} {Y : Type v} {X : Type w} {ι : Type z} {Δ : Type z'}

/-- The coupled system of an external environment `E : DFAO U X Y` and a sensorimotor internal
system `I : DFAO (U × Y) ι Δ`, evolving on `X × ι` under motor inputs `U` via
`(x, s) ↦ (E.step x u, I.step s (u, E.output x))`. -/
def coupledSystem (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) : DFAO U (X × ι) Y where
  step p u := (E.step p.1 u, I.step p.2 (u, E.output p.1))
  start := (E.start, I.start)
  output p := E.output p.1

/-- Single transition step of `coupledSystem E I`. -/
@[simp]
theorem coupledSystem_step (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x : X) (s : ι) (u : U) :
    (coupledSystem E I).step (x, s) u = (E.step x u, I.step s (u, E.output x)) := rfl

/-- Initial state of `coupledSystem E I`. -/
@[simp]
theorem coupledSystem_start (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) :
    (coupledSystem E I).start = (E.start, I.start) := rfl

/-- Output of `coupledSystem E I` at `(x, s)` equals `E.output x`. -/
@[simp]
theorem coupledSystem_output (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (p : X × ι) :
    (coupledSystem E I).output p = E.output p.1 := rfl

/-- The first component of `(coupledSystem E I).evalFrom (x, s) w` equals `E.evalFrom x w`. -/
@[simp]
theorem coupledSystem_evalFrom_fst (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (w : List U) :
    ((coupledSystem E I).evalFrom (x, s) w).1 = E.evalFrom x w := by
  induction w generalizing x s with
  | nil => simp
  | cons u w ih => simp [ih]

/-- The coupled internal state transition obtained as the second component of
`(coupledSystem E I).evalFrom (x, s) w`. -/
def intDiamond (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x : X) (s : ι) (w : List U) : ι :=
  ((coupledSystem E I).evalFrom (x, s) w).2

/-- Definitional expansion of `intDiamond`. -/
lemma intDiamond_def (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x : X) (s : ι) (w : List U) :
    intDiamond E I x s w = ((coupledSystem E I).evalFrom (x, s) w).2 := rfl

/-- Evaluating `coupledSystem E I` on `w` yields `(E.evalFrom x w, intDiamond E I x s w)`. -/
theorem coupledSystem_evalFrom_eq (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (w : List U) :
    (coupledSystem E I).evalFrom (x, s) w = (E.evalFrom x w, intDiamond E I x s w) :=
  Prod.ext (coupledSystem_evalFrom_fst E I x s w) rfl

/-- `intDiamond` on the empty sequence returns `s`. -/
@[simp]
theorem intDiamond_nil (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x : X) (s : ι) :
    intDiamond E I x s [] = s := by
  simp [intDiamond]

/-- `intDiamond` on `u :: w` steps `s` using `E.output x`. -/
@[simp]
theorem intDiamond_cons (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (u : U) (w : List U) :
    intDiamond E I x s (u :: w) =
      intDiamond E I (E.step x u) (I.step s (u, E.output x)) w := by
  simp [intDiamond]

/-- `intDiamond` on a singleton `[u]` steps once. -/
theorem intDiamond_singleton (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (u : U) :
    intDiamond E I x s [u] = I.step s (u, E.output x) := by
  simp [intDiamond]

/-- Action composition law for `intDiamond`: running `u ++ v` runs `u` and then continues with
`v` from the updated external state `E.evalFrom x u` and internal state `intDiamond E I x s u`. -/
@[simp]
theorem intDiamond_append (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (u v : List U) :
    intDiamond E I x s (u ++ v) =
      intDiamond E I (E.evalFrom x u) (intDiamond E I x s u) v := by
  unfold intDiamond
  rw [DFAO.evalFrom_append, coupledSystem_evalFrom_eq]
  simp [intDiamond]

/-- Appending a single command `u` to `w` under `intDiamond`. -/
theorem intDiamond_append_singleton (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x : X) (s : ι) (w : List U) (u : U) :
    intDiamond E I x s (w ++ [u]) =
      I.step (intDiamond E I x s w) (u, E.output (E.evalFrom x w)) := by
  rw [intDiamond_append, intDiamond_singleton]

/-- When `I` comes from an exploratory system `I₀`, `intDiamond` reduces directly to
`I₀.evalFrom s w` independently of `x`. -/
@[simp]
theorem intDiamond_ofExploratory (E : DFAO U X Y) {Δ₀ : Type*} (I₀ : DFAO U ι Δ₀)
    (x : X) (s : ι) (w : List U) :
    intDiamond E (ofExploratory (Y := Y) I₀) x s w = I₀.evalFrom s w := by
  induction w generalizing x s with
  | nil => simp
  | cons u w ih => simp [ih]

/-- Right action of `(FreeMonoid U)ᵐᵒᵖ` on the coupled state space `X × ι`. -/
@[instance_reducible]
def coupledFreeMonoidAction (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) :
    MulAction (FreeMonoid U)ᵐᵒᵖ (X × ι) :=
  (coupledSystem E I).freeMonoidAction

/-- The restricted internal system on `ι` whose transitions track `I.step s (u, E.output x₀)`
with start state `s₀`. -/
def restrictedInternalSystem (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x₀ : X) (s₀ : ι) : DFAO U ι Δ where
  step s u := I.step s (u, E.output x₀)
  start := s₀
  output := I.output

/-- Single step of `restrictedInternalSystem`. -/
@[simp]
theorem restrictedInternalSystem_step (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x₀ : X) (s₀ s : ι) (u : U) :
    (restrictedInternalSystem E I x₀ s₀).step s u = I.step s (u, E.output x₀) := rfl

/-- A coupled initial pair `(x₀, s₀)` is *surpriseless* (`IsSurpriseless`) if no two motor
command sequences `w, w' : List U` produce the same internal state `intDiamond E I x₀ s₀` while
producing distinct external sensor outputs `E.output (E.evalFrom x₀ _)`. -/
def IsSurpriseless (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x₀ : X) (s₀ : ι) : Prop :=
  ∀ w w' : List U,
    intDiamond E I x₀ s₀ w = intDiamond E I x₀ s₀ w' →
      E.output (E.evalFrom x₀ w) = E.output (E.evalFrom x₀ w')

/-- Definitional expansion of `IsSurpriseless`. -/
lemma isSurpriseless_def (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x₀ : X) (s₀ : ι) :
    IsSurpriseless E I x₀ s₀ =
      ∀ w w' : List U,
        intDiamond E I x₀ s₀ w = intDiamond E I x₀ s₀ w' →
          E.output (E.evalFrom x₀ w) = E.output (E.evalFrom x₀ w') := rfl

/-- Characterization of `IsSurpriseless`. -/
@[simp]
theorem isSurpriseless_iff (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ) (x₀ : X) (s₀ : ι) :
    IsSurpriseless E I x₀ s₀ ↔
      ∀ w w' : List U,
        intDiamond E I x₀ s₀ w = intDiamond E I x₀ s₀ w' →
          E.output (E.evalFrom x₀ w) = E.output (E.evalFrom x₀ w') :=
  Iff.rfl

/-- Starting from any initial internal history `s₀ : List (U × Y)`, the motor-command projection
of `intDiamond E (universalInternalSystem U Y) x s₀ w` equals `s₀.map Prod.fst ++ w`. -/
theorem map_fst_intDiamond_universalInternal (E : DFAO U X Y)
    (x : X) (s₀ : List (U × Y)) (w : List U) :
    (intDiamond E (universalInternalSystem U Y) x s₀ w).map Prod.fst =
      s₀.map Prod.fst ++ w := by
  induction w generalizing x s₀ with
  | nil => simp
  | cons u w ih =>
    rw [intDiamond_cons, universalInternalSystem_step, ih]
    simp [List.append_assoc]

/-- The coupling of the universal internal system `universalInternalSystem U Y` to any
environment `E` starting at any `(x₀, s₀)` is surpriseless. -/
theorem isSurpriseless_universalInternal (E : DFAO U X Y) (x₀ : X) (s₀ : List (U × Y)) :
    IsSurpriseless E (universalInternalSystem U Y) x₀ s₀ := by
  intro w w' heq
  have h1 := map_fst_intDiamond_universalInternal E x₀ s₀ w
  have h2 := map_fst_intDiamond_universalInternal E x₀ s₀ w'
  rw [heq] at h1
  have hw : w = w' := List.append_cancel_left (h1.symm.trans h2)
  rw [hw]

/-- Two states `x₀ : X` and `s₀ : ι` are *bisimulation equivalent* (`IsBisimulationEquiv`) in
`coupledSystem E I` with respect to an internal labeling `h' : ι → Y` if there is a binary
relation `R : SetRel X ι` containing `(x₀, s₀)`, preserved by coupled steps `(x ↦ E.step x u,
s ↦ I.step s (u, E.output x))`, and equating `E.output x = h' s` for all `(x, s) ∈ R`. -/
def IsBisimulationEquiv (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (h' : ι → Y) (x₀ : X) (s₀ : ι) : Prop :=
  ∃ R : SetRel X ι,
    (x₀, s₀) ∈ R ∧
    (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → ∀ u : U,
      (E.step x u, I.step s (u, E.output x)) ∈ R) ∧
    (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → E.output x = h' s)

/-- Definitional expansion of `IsBisimulationEquiv`. -/
lemma isBisimulationEquiv_def (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (h' : ι → Y) (x₀ : X) (s₀ : ι) :
    IsBisimulationEquiv E I h' x₀ s₀ =
      (∃ R : SetRel X ι,
        (x₀, s₀) ∈ R ∧
        (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → ∀ u : U,
          (E.step x u, I.step s (u, E.output x)) ∈ R) ∧
        (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → E.output x = h' s)) := rfl

/-- Characterization of `IsBisimulationEquiv`. -/
@[simp]
theorem isBisimulationEquiv_iff (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (h' : ι → Y) (x₀ : X) (s₀ : ι) :
    IsBisimulationEquiv E I h' x₀ s₀ ↔
      ∃ R : SetRel X ι,
        (x₀, s₀) ∈ R ∧
        (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → ∀ u : U,
          (E.step x u, I.step s (u, E.output x)) ∈ R) ∧
        (∀ ⦃x : X⦄ ⦃s : ι⦄, (x, s) ∈ R → E.output x = h' s) :=
  Iff.rfl

/-- Compatibility condition defining the induced internal labeling `h' : ι → Y`
(`IsInducedLabel`): `h' (intDiamond E I x₀ s₀ w) = E.output (E.evalFrom x₀ w)` for every
`w : List U`. -/
def IsInducedLabel (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x₀ : X) (s₀ : ι) (h' : ι → Y) : Prop :=
  ∀ w : List U, h' (intDiamond E I x₀ s₀ w) = E.output (E.evalFrom x₀ w)

/-- Definitional expansion of `IsInducedLabel`. -/
lemma isInducedLabel_def (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x₀ : X) (s₀ : ι) (h' : ι → Y) :
    IsInducedLabel E I x₀ s₀ h' =
      ∀ w : List U, h' (intDiamond E I x₀ s₀ w) = E.output (E.evalFrom x₀ w) := rfl

/-- Characterization of `IsInducedLabel`. -/
@[simp]
theorem isInducedLabel_iff (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (x₀ : X) (s₀ : ι) (h' : ι → Y) :
    IsInducedLabel E I x₀ s₀ h' ↔
      ∀ w : List U, h' (intDiamond E I x₀ s₀ w) = E.output (E.evalFrom x₀ w) :=
  Iff.rfl

/-- If `coupledSystem E I` is strongly connected and `(x₀, s₀)` is surpriseless, then there
exists a unique map `hHat : ι → Y` satisfying `IsInducedLabel E I x₀ s₀ hHat` (i.e.,
`hHat s = E.output (E.evalFrom x₀ w)` whenever `intDiamond E I x₀ s₀ w = s`). -/
theorem exists_unique_label_of_surpriseless (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (hconn : (coupledSystem E I).IsStronglyConnected)
    {x₀ : X} {s₀ : ι} (hsurp : IsSurpriseless E I x₀ s₀) :
    ∃! hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat := by
  classical
  have hreach : ∀ s : ι, ∃ w : List U, intDiamond E I x₀ s₀ w = s := by
    intro s
    obtain ⟨w, hw⟩ := hconn (x₀, s₀) (x₀, s)
    exact ⟨w, congrArg Prod.snd hw⟩
  let hHat : ι → Y := fun s ↦ E.output (E.evalFrom x₀ (hreach s).choose)
  refine ⟨hHat, ?_, ?_⟩
  · intro w
    exact hsurp _ w (hreach (intDiamond E I x₀ s₀ w)).choose_spec
  · intro h' hh'
    funext s
    obtain ⟨w, rfl⟩ := hreach s
    rw [hh' w]
    exact (hsurp _ w (hreach (intDiamond E I x₀ s₀ w)).choose_spec).symm

/-- When `coupledSystem E I` is strongly connected, the following are equivalent for
`(x₀, s₀) : X × ι`:
1. `(x₀, s₀)` is surpriseless in `coupledSystem E I`;
2. there exists a map `hHat : ι → Y` satisfying `IsInducedLabel E I x₀ s₀ hHat`;
3. there exists `hHat : ι → Y` satisfying `IsInducedLabel E I x₀ s₀ hHat` such that `x₀` is
   bisimulation-equivalent to `s₀` in `coupledSystem E I` over `hHat`. -/
theorem surpriseless_iff_bisimulation_iff (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    (hconn : (coupledSystem E I).IsStronglyConnected) (x₀ : X) (s₀ : ι) :
    (IsSurpriseless E I x₀ s₀ ↔ ∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat) ∧
      ((∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat) ↔
        ∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat ∧ IsBisimulationEquiv E I hHat x₀ s₀) := by
  have h12 : IsSurpriseless E I x₀ s₀ ↔ ∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat := by
    constructor
    · intro hsurp
      obtain ⟨hHat, hspec, _⟩ := exists_unique_label_of_surpriseless E I hconn hsurp
      exact ⟨hHat, hspec⟩
    · rintro ⟨hHat, hh⟩ w w' heq
      rw [← hh w, ← hh w', heq]
  have h23 : (∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat) ↔
      ∃ hHat : ι → Y, IsInducedLabel E I x₀ s₀ hHat ∧ IsBisimulationEquiv E I hHat x₀ s₀ := by
    constructor
    · rintro ⟨hHat, hh⟩
      refine ⟨hHat, hh, ?_⟩
      let R : SetRel X ι :=
        {p : X × ι | ∃ w : List U, p.1 = E.evalFrom x₀ w ∧ p.2 = intDiamond E I x₀ s₀ w}
      refine ⟨R, ⟨[], by simp, by simp⟩, ?_, ?_⟩
      · rintro x s ⟨w, rfl, rfl⟩ u
        exact ⟨w ++ [u], by simp, by simp⟩
      · rintro x s ⟨w, rfl, rfl⟩
        exact (hh w).symm
    · rintro ⟨hHat, hh, _⟩
      exact ⟨hHat, hh⟩
  exact ⟨h12, h23⟩

/-- Bisimulation equivalence over a labeling `h'` in a strongly connected coupled system already
implies `IsInducedLabel E I x₀ s₀ h'` and hence surpriselessness. -/
theorem isSurpriseless_of_isBisimulationEquiv (E : DFAO U X Y) (I : DFAO (U × Y) ι Δ)
    {h' : ι → Y} {x₀ : X} {s₀ : ι} (hbis : IsBisimulationEquiv E I h' x₀ s₀) :
    IsInducedLabel E I x₀ s₀ h' ∧ IsSurpriseless E I x₀ s₀ := by
  obtain ⟨R, h0, hstep, hlab⟩ := hbis
  have hreach : ∀ w : List U, (E.evalFrom x₀ w, intDiamond E I x₀ s₀ w) ∈ R := by
    intro w
    induction w using List.reverseRecOn with
    | nil => simpa using h0
    | append_singleton w u ih =>
      rw [DFAO.evalFrom_append_singleton, intDiamond_append_singleton]
      exact hstep ih u
  have hinduced : IsInducedLabel E I x₀ s₀ h' := fun w ↦ (hlab (hreach w)).symm
  refine ⟨hinduced, fun w w' heq ↦ ?_⟩
  rw [← hinduced w, ← hinduced w', heq]

end CouplingAndSurpriseless

end Papers.arxiv_2406_11237
