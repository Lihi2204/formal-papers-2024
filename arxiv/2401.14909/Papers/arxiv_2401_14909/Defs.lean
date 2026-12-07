module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v2),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Basic

/-!
# Systems, Signals, Solutions, Behaviors, and Specifications

Formalizes Section 1 (notation for set-valued maps, discrete intervals, and finite/infinite
signals) and Section 2 (discrete-time set-valued control systems, solutions, maximal solutions,
open-loop and closed-loop behaviors, specifications, and specification satisfaction) of Antoine
Aspeel and Necmiye Ozay, *A Simulation Preorder for Koopman-like Lifted Control Systems*
(`arXiv:2401.14909v2`).

## Main declarations

- `Papers.arxiv_2401_14909.discreteIco`, `Papers.arxiv_2401_14909.setValuedImage`,
  `Papers.arxiv_2401_14909.setValuedImage2`, `Papers.arxiv_2401_14909.FiniteSignal`,
  `Papers.arxiv_2401_14909.SignalPair`, `Papers.arxiv_2401_14909.signalPairDomain`,
  `Papers.arxiv_2401_14909.prefixSignal`, `Papers.arxiv_2401_14909.policySignalSet`
- `Papers.arxiv_2401_14909.System`, `Papers.arxiv_2401_14909.System.IsSolutionOn`,
  `Papers.arxiv_2401_14909.System.IsMaximalConditionOn`,
  `Papers.arxiv_2401_14909.System.IsMaximalOn`, `Papers.arxiv_2401_14909.System.behavior`,
  `Papers.arxiv_2401_14909.System.closedLoopBehavior`,
  `Papers.arxiv_2401_14909.IsSpecification`, `Papers.arxiv_2401_14909.System.Satisfies`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v2`):
- Section 1, *Notation* (line 41): `discreteIco`, `setValuedImage`, `setValuedImage2`,
  `FiniteSignal`, `SignalPair`, `signalPairDomain`, `prefixSignal`.
- `\label{def:system}` and `\label{eq:originalDynamics}` (lines 46–54): `System`,
  `System.IsSolutionOn`, `System.IsMaximalConditionOn`, `System.IsMaximalOn`.
- `\label{def:sys:behavior}` (lines 57–67): `System.behavior`, `System.closedLoopBehavior`.
- Unlabeled Definition of specification (lines 70–72): `IsSpecification`.
- `\label{def:sys:satisfaction}` (lines 76–78): `System.Satisfies`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function

/-! ### Section 1: Notation, Set-Valued Maps, Discrete Intervals, and Signals -/

section Notation

variable {α β γ : Type*}

/-- The discrete interval `[0; T[ = {t ∈ ℕ | (t : ℕ∞) < T}` for a horizon `T ∈ ℕ∞`. -/
def discreteIco (T : ℕ∞) : Set ℕ :=
  {t : ℕ | (t : ℕ∞) < T}

theorem discreteIco_def (T : ℕ∞) :
    discreteIco T = {t : ℕ | (t : ℕ∞) < T} := rfl

@[simp, grind =]
theorem mem_discreteIco_iff {T : ℕ∞} {t : ℕ} :
    t ∈ discreteIco T ↔ (t : ℕ∞) < T := Iff.rfl

/-- If `0 < T`, then `0` belongs to the discrete interval `[0; T[`. -/
theorem zero_mem_discreteIco {T : ℕ∞} (hT : 0 < T) :
    0 ∈ discreteIco T := hT

/-- If `t + 1 ∈ [0; T[`, then `t ∈ [0; T[`. -/
theorem mem_discreteIco_of_succ {T : ℕ∞} {t : ℕ} (ht1 : ((t + 1 : ℕ) : ℕ∞) < T) :
    (t : ℕ∞) < T :=
  lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)) ht1

/-- If `t ∈ [0; T[` and `s < t + 1`, then `s ∈ [0; T[`. -/
theorem mem_discreteIco_of_lt_succ {T : ℕ∞} (t : discreteIco T) {s : ℕ} (hs : s < t.1 + 1) :
    s ∈ discreteIco T :=
  lt_of_le_of_lt (WithTop.coe_le_coe.mpr (Nat.lt_succ_iff.mp hs)) t.2

/-- The image `ρ(S) = ⋃ z ∈ S, ρ(z)` of a subset `S ⊆ α` under a set-valued map `ρ : α → Set β`. -/
def setValuedImage (ρ : α → Set β) (S : Set α) : Set β :=
  ⋃ z ∈ S, ρ z

theorem setValuedImage_def (ρ : α → Set β) (S : Set α) :
    setValuedImage ρ S = ⋃ z ∈ S, ρ z := rfl

@[simp, grind =]
theorem mem_setValuedImage_iff {ρ : α → Set β} {S : Set α} {y : β} :
    y ∈ setValuedImage ρ S ↔ ∃ z ∈ S, y ∈ ρ z := by
  simp [setValuedImage]

/-- Monotonicity of `setValuedImage` with respect to subset inclusion. -/
theorem setValuedImage_mono (ρ : α → Set β) {S₁ S₂ : Set α} (hS : S₁ ⊆ S₂) :
    setValuedImage ρ S₁ ⊆ setValuedImage ρ S₂ := by
  intro y hy
  rw [mem_setValuedImage_iff] at hy ⊢
  rcases hy with ⟨z, hz, hyz⟩
  exact ⟨z, hS hz, hyz⟩

@[simp]
theorem setValuedImage_singleton (ρ : α → Set β) (z : α) :
    setValuedImage ρ {z} = ρ z := by
  ext y
  simp

@[simp]
theorem setValuedImage_empty (ρ : α → Set β) :
    setValuedImage ρ ∅ = ∅ := by
  ext y
  simp

/-- The image `f(S, u) = ⋃ y ∈ S, f(y, u)` of a state set `S ⊆ α` and input `u : β` under a
set-valued dynamics `f : α → β → Set γ`. -/
def setValuedImage2 (f : α → β → Set γ) (S : Set α) (u : β) : Set γ :=
  ⋃ y ∈ S, f y u

theorem setValuedImage2_def (f : α → β → Set γ) (S : Set α) (u : β) :
    setValuedImage2 f S u = ⋃ y ∈ S, f y u := rfl

@[simp, grind =]
theorem mem_setValuedImage2_iff {f : α → β → Set γ} {S : Set α} {u : β} {z : γ} :
    z ∈ setValuedImage2 f S u ↔ ∃ y ∈ S, z ∈ f y u := by
  simp [setValuedImage2]

/-- Monotonicity of `setValuedImage2` in its state-set argument. -/
theorem setValuedImage2_mono (f : α → β → Set γ) {S₁ S₂ : Set α} (hS : S₁ ⊆ S₂) (u : β) :
    setValuedImage2 f S₁ u ⊆ setValuedImage2 f S₂ u := by
  intro z hz
  rw [mem_setValuedImage2_iff] at hz ⊢
  rcases hz with ⟨y, hy, hzy⟩
  exact ⟨y, hS hy, hzy⟩

@[simp]
theorem setValuedImage2_singleton (f : α → β → Set γ) (y : α) (u : β) :
    setValuedImage2 f {y} u = f y u := by
  ext z
  simp

/-- A finite signal in `A^* = ⋃_{T ∈ ℤ_+} A^{[0; T[}` of positive integer length `T ≥ 1` with
values in `A ⊆ α`. -/
@[ext]
structure FiniteSignal (A : Set α) where
  /-- The positive integer horizon `T ∈ ℤ_+`. -/
  length : ℕ
  /-- Strict positivity `0 < T`. -/
  length_pos : 0 < length
  /-- The signal values on `[0; T[`. -/
  toFun : Fin length → α
  /-- Every value of the signal lies in `A`. -/
  mem_set : ∀ t : Fin length, toFun t ∈ A

/-- The finite prefix `(x(0), ..., x(t))` of length `t + 1` extracted from a signal
`x : discreteIco T → α` taking values in `A`. -/
def prefixSignal {A : Set α} {T : ℕ∞}
    (x : discreteIco T → α) (hx : ∀ t : discreteIco T, x t ∈ A)
    (t : discreteIco T) : FiniteSignal A where
  length := t.1 + 1
  length_pos := Nat.succ_pos t.1
  toFun := fun s ↦ x ⟨s.1, mem_discreteIco_of_lt_succ t s.2⟩
  mem_set := fun s ↦ hx ⟨s.1, mem_discreteIco_of_lt_succ t s.2⟩

@[simp]
theorem prefixSignal_length {A : Set α} {T : ℕ∞}
    (x : discreteIco T → α) (hx : ∀ t : discreteIco T, x t ∈ A) (t : discreteIco T) :
    (prefixSignal x hx t).length = t.1 + 1 := rfl

@[simp]
theorem prefixSignal_toFun {A : Set α} {T : ℕ∞}
    (x : discreteIco T → α) (hx : ∀ t : discreteIco T, x t ∈ A)
    (t : discreteIco T) (s : Fin (t.1 + 1)) :
    (prefixSignal x hx t).toFun s = x ⟨s.1, mem_discreteIco_of_lt_succ t s.2⟩ := rfl

/-- A finite or infinite input-output signal pair `(x, u)` on `[0; T[` for a positive horizon
`T ∈ ℤ_+ ∪ {∞}`, representing an element of
`⋃_{T ∈ ℤ_+ ∪ {∞}} ((ℝ^{n_X})^{[0; T[} × U_{amb}^{[0; T[})`. -/
@[ext]
structure SignalPair (nX : ℕ) (U_amb : Type*) where
  /-- The horizon `T ∈ ℤ_+ ∪ {∞}`. -/
  horizon : ℕ∞
  /-- Strict positivity `0 < T`. -/
  horizon_pos : 0 < horizon
  /-- The output/state signal `x : [0; T[ → ℝ^{n_X}`. -/
  x : discreteIco horizon → (Fin nX → ℝ)
  /-- The input signal `u : [0; T[ → U_amb`. -/
  u : discreteIco horizon → U_amb

/-- The set `(X × U)^∞ = ⋃_{T ∈ ℤ_+ ∪ {∞}} (X^{[0; T[} × U^{[0; T[})` of signal pairs taking
values in `X ⊆ ℝ^{n_X}` and `U ⊆ U_amb`. -/
def signalPairDomain {nX : ℕ} {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb) : Set (SignalPair nX U_amb) :=
  {w | (∀ t : discreteIco w.horizon, w.x t ∈ X) ∧ (∀ t : discreteIco w.horizon, w.u t ∈ U)}

theorem signalPairDomain_def {nX : ℕ} {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb) :
    signalPairDomain X U =
      {w | (∀ t : discreteIco w.horizon, w.x t ∈ X) ∧
        (∀ t : discreteIco w.horizon, w.u t ∈ U)} := rfl

@[simp, grind =]
theorem mem_signalPairDomain_iff {nX : ℕ} {U_amb : Type*}
    {X : Set (Fin nX → ℝ)} {U : Set U_amb} {w : SignalPair nX U_amb} :
    w ∈ signalPairDomain X U ↔
      (∀ t : discreteIco w.horizon, w.x t ∈ X) ∧
        (∀ t : discreteIco w.horizon, w.u t ∈ U) := Iff.rfl

/-- The set `Π` of input-output signal pairs `(x, u) ∈ X^{[0; T[} × U^{[0; T[}` consistent with a
causal output-feedback policy `π : X^* → U_amb`, i.e., satisfying `u(t) = π(x(0), ..., x(t))` for
all `t ∈ [0; T[`. -/
def policySignalSet {nX : ℕ} {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb) (π : FiniteSignal X → U_amb) :
    Set (SignalPair nX U_amb) :=
  {w | ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
    (∀ t : discreteIco w.horizon, w.u t ∈ U) ∧
      ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t)}

theorem policySignalSet_def {nX : ℕ} {U_amb : Type*}
    (X : Set (Fin nX → ℝ)) (U : Set U_amb) (π : FiniteSignal X → U_amb) :
    policySignalSet X U π =
      {w | ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
        (∀ t : discreteIco w.horizon, w.u t ∈ U) ∧
          ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t)} := rfl

@[simp, grind =]
theorem mem_policySignalSet_iff {nX : ℕ} {U_amb : Type*}
    {X : Set (Fin nX → ℝ)} {U : Set U_amb} {π : FiniteSignal X → U_amb}
    {w : SignalPair nX U_amb} :
    w ∈ policySignalSet X U π ↔
      ∃ (hx : ∀ t : discreteIco w.horizon, w.x t ∈ X),
        (∀ t : discreteIco w.horizon, w.u t ∈ U) ∧
          ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hx t) := Iff.rfl

end Notation

/-! ### Section 2: Background on Systems, Behaviors, and Specifications -/

section SystemsAndBehaviors

variable {nX : ℕ} {U_amb : Type*}

/-- A discrete-time set-valued control system `Sys_X = (X, U, f_X)` with domain `X ⊆ ℝ^{n_X}`,
input set `U ⊆ U_amb`, and set-valued dynamics `f_X : ℝ^{n_X} × U_amb ⇉ ℝ^{n_X}`. -/
@[ext]
structure System (X : Set (Fin nX → ℝ)) (U : Set U_amb) where
  /-- The set-valued transition dynamics `f_X(x, u) ⊆ ℝ^{n_X}`. -/
  f : (Fin nX → ℝ) → U_amb → Set (Fin nX → ℝ)

/-- The state domain `X ⊆ ℝ^{n_X}` of a system `Sys_X`. -/
def System.domainSet {X : Set (Fin nX → ℝ)} {U : Set U_amb} (_sys : System X U) :
    Set (Fin nX → ℝ) := X

/-- The input set `U ⊆ U_amb` of a system `Sys_X`. -/
def System.inputSet {X : Set (Fin nX → ℝ)} {U : Set U_amb} (_sys : System X U) :
    Set U_amb := U

/-- A pair of signals `(x, u) ∈ X^{[0; T[} × U^{[0; T[}` is a solution of `Sys_X` on `[0; T[`
if `x(t) ∈ X` and `u(t) ∈ U` for all `t ∈ [0; T[` and `x(t + 1) ∈ f_X(x(t), u(t))` for all
`t ∈ [0; T - 1[`. -/
def System.IsSolutionOn {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (T : ℕ∞) (_hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb) : Prop :=
  (∀ t : discreteIco T, x t ∈ X) ∧
    (∀ t : discreteIco T, u t ∈ U) ∧
    ∀ (t : ℕ) (ht1 : ((t + 1 : ℕ) : ℕ∞) < T),
      x ⟨t + 1, ht1⟩ ∈
        sys.f (x ⟨t, mem_discreteIco_of_succ ht1⟩) (u ⟨t, mem_discreteIco_of_succ ht1⟩)

theorem System.isSolutionOn_def {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb) :
    sys.IsSolutionOn T hT x u =
      ((∀ t : discreteIco T, x t ∈ X) ∧
        (∀ t : discreteIco T, u t ∈ U) ∧
        ∀ (t : ℕ) (ht1 : ((t + 1 : ℕ) : ℕ∞) < T),
          x ⟨t + 1, ht1⟩ ∈
            sys.f (x ⟨t, mem_discreteIco_of_succ ht1⟩) (u ⟨t, mem_discreteIco_of_succ ht1⟩)) :=
  rfl

/-- The stopping condition making a solution `(x, u)` of `Sys_X` on `[0; T[` maximal:
either (i) `T = ∞`, (ii) `T < ∞` and `f_X(x(T - 1), u(T - 1)) = ∅`, or (iii) `T < ∞` and
`f_X(x(T - 1), u(T - 1)) ⊄ X`. -/
def System.IsMaximalConditionOn {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (T : ℕ∞) (_hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb) : Prop :=
  T = ⊤ ∨
    (∃ (N : ℕ) (_hN : T = ((N + 1 : ℕ) : ℕ∞)) (hlast : (N : ℕ∞) < T),
      sys.f (x ⟨N, hlast⟩) (u ⟨N, hlast⟩) = ∅) ∨
    (∃ (N : ℕ) (_hN : T = ((N + 1 : ℕ) : ℕ∞)) (hlast : (N : ℕ∞) < T),
      ¬ (sys.f (x ⟨N, hlast⟩) (u ⟨N, hlast⟩) ⊆ X))

/-- A pair `(x, u)` is a maximal solution of `Sys_X` on `[0; T[` if it is a solution on `[0; T[`
and satisfies the maximality stopping condition. -/
def System.IsMaximalOn {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb) : Prop :=
  sys.IsSolutionOn T hT x u ∧ sys.IsMaximalConditionOn T hT x u

theorem System.isMaximalOn_def {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (T : ℕ∞) (hT : 0 < T)
    (x : discreteIco T → (Fin nX → ℝ)) (u : discreteIco T → U_amb) :
    sys.IsMaximalOn T hT x u =
      (sys.IsSolutionOn T hT x u ∧ sys.IsMaximalConditionOn T hT x u) := rfl

/-- The open-loop behavior `B[Sys_X]` of a system `Sys_X`: the set of all maximal solutions
`(x, u)` on `[0; T[` for `T ∈ ℤ_+ ∪ {∞}`. -/
def System.behavior {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) : Set (SignalPair nX U_amb) :=
  {w | sys.IsMaximalOn w.horizon w.horizon_pos w.x w.u}

theorem System.behavior_def {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) :
    sys.behavior = {w | sys.IsMaximalOn w.horizon w.horizon_pos w.x w.u} := rfl

@[simp, grind =]
theorem System.mem_behavior_iff {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    {sys : System X U} {w : SignalPair nX U_amb} :
    w ∈ sys.behavior ↔ sys.IsMaximalOn w.horizon w.horizon_pos w.x w.u := Iff.rfl

/-- Every signal pair in `B[Sys_X]` takes values in `X` and `U`. -/
theorem System.behavior_subset_signalPairDomain {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) :
    sys.behavior ⊆ signalPairDomain X U := by
  intro w hw
  exact ⟨hw.1.1, hw.1.2.1⟩

/-- The closed-loop behavior `B_π[Sys_X]` of a system `Sys_X` under a policy `π : X^* → U_amb`:
the set of maximal solutions `(x, u) ∈ B[Sys_X]` satisfying `u(t) = π(x(0), ..., x(t))` for all
`t ∈ [0; T[`. -/
def System.closedLoopBehavior {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (π : FiniteSignal X → U_amb) : Set (SignalPair nX U_amb) :=
  {w | ∃ hw : w ∈ sys.behavior,
    ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hw.1.1 t)}

theorem System.closedLoopBehavior_def {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (π : FiniteSignal X → U_amb) :
    sys.closedLoopBehavior π =
      {w | ∃ hw : w ∈ sys.behavior,
        ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hw.1.1 t)} := rfl

@[simp, grind =]
theorem System.mem_closedLoopBehavior_iff {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    {sys : System X U} {π : FiniteSignal X → U_amb} {w : SignalPair nX U_amb} :
    w ∈ sys.closedLoopBehavior π ↔
      ∃ hw : w ∈ sys.behavior,
        ∀ t : discreteIco w.horizon, w.u t = π (prefixSignal w.x hw.1.1 t) := Iff.rfl

/-- The closed-loop behavior `B_π[Sys_X]` equals `B[Sys_X] ∩ Π`, where `Π` is the policy-consistent
signal set `policySignalSet X U π`. -/
theorem System.closedLoopBehavior_eq_inter_policySignalSet
    {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (π : FiniteSignal X → U_amb) :
    sys.closedLoopBehavior π = sys.behavior ∩ policySignalSet X U π := by
  ext w
  constructor
  · rintro ⟨hw, hπ⟩
    exact ⟨hw, hw.1.1, hw.1.2.1, hπ⟩
  · rintro ⟨hw, _hx, _hu, hπ⟩
    exact ⟨hw, hπ⟩

/-- A specification over `X × U` is a subset `S ⊆ (X × U)^∞`. -/
def IsSpecification (X : Set (Fin nX → ℝ)) (U : Set U_amb)
    (S : Set (SignalPair nX U_amb)) : Prop :=
  S ⊆ signalPairDomain X U

theorem isSpecification_def (X : Set (Fin nX → ℝ)) (U : Set U_amb)
    (S : Set (SignalPair nX U_amb)) :
    IsSpecification X U S = (S ⊆ signalPairDomain X U) := rfl

@[simp, grind =]
theorem isSpecification_iff {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    {S : Set (SignalPair nX U_amb)} :
    IsSpecification X U S ↔ S ⊆ signalPairDomain X U := Iff.rfl

/-- A system `Sys_X` under a policy `π : X^* → U_amb` satisfies a specification `S`
(written `Sys_X ⊨_π S`) if `B_π[Sys_X] ⊆ S`. -/
def System.Satisfies {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (π : FiniteSignal X → U_amb)
    (S : Set (SignalPair nX U_amb)) : Prop :=
  sys.closedLoopBehavior π ⊆ S

theorem System.satisfies_def {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    (sys : System X U) (π : FiniteSignal X → U_amb)
    (S : Set (SignalPair nX U_amb)) :
    sys.Satisfies π S = (sys.closedLoopBehavior π ⊆ S) := rfl

@[simp, grind =]
theorem System.satisfies_iff {X : Set (Fin nX → ℝ)} {U : Set U_amb}
    {sys : System X U} {π : FiniteSignal X → U_amb}
    {S : Set (SignalPair nX U_amb)} :
    sys.Satisfies π S ↔ sys.closedLoopBehavior π ⊆ S := Iff.rfl

end SystemsAndBehaviors

end Papers.arxiv_2401_14909
