module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jesús Lopez-Herrero, Diana Taipe,
   "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", arXiv:2410.14883 (v3),
   https://arxiv.org/abs/2410.14883. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic SVIRS Model: State Space, Generator, Absorbing Set, and Level Partitions

Formalization of the compartmental continuous-time Markov chain (CTMC) model for a
vaccine-preventable infectious disease in an isolated constant-size population of `N` individuals
with imperfect vaccine protection (`h ∈ [0, 1]`) and waning vaccine and post-infection immunity,
following María Jesús Lopez-Herrero and Diana Taipe, *Disease Incidence in a Stochastic SVIRS
Model with Waning Immunity* (`arXiv:2410.14883v3`).

## Main declarations

* `Papers.«arxiv-2410.14883».SVIRSState`, `Papers.«arxiv-2410.14883».SVIRSState.r`,
  `Papers.«arxiv-2410.14883».SVIRSState.sum_add_r`,
  `Papers.«arxiv-2410.14883».card_svirsState`: three-dimensional CTMC state space
  `{(i, s, v) : i + s + v ≤ N}`, recovered compartment `r = N - (i + s + v)`, canonical
  instances (`DecidableEq`, `Inhabited`, `Fintype`, `MeasurableSpace`, `DiscreteMeasurableSpace`),
  and exact cardinality `Nat.choose (N + 3) 3`.
* `Papers.«arxiv-2410.14883».SVIRSRates`: transition rate parameters `(β, h, γ, ε, ρ, θ)` with
  positivity and probability bounds.
* `Papers.«arxiv-2410.14883».SVIRSEvent`, `Papers.«arxiv-2410.14883».eventTarget`,
  `Papers.«arxiv-2410.14883».eventRate`, `Papers.«arxiv-2410.14883».sojournRate`,
  `Papers.«arxiv-2410.14883».sojournRate_pos`, `Papers.«arxiv-2410.14883».svirsRate`,
  `Papers.«arxiv-2410.14883».sum_svirsRate_row`, `Papers.«arxiv-2410.14883».svirsGenerator`,
  `Papers.«arxiv-2410.14883».isMarkovGenerator_svirsGenerator`,
  `Papers.«arxiv-2410.14883».departureRate_svirsGenerator`: elementary jump events `a₁`–`a₆`,
  state sojourn rates, conservative transition rate matrix `Q`, and verification of
  `Matrix.IsMarkovGenerator`.
* `Papers.«arxiv-2410.14883».absorbingSet`, `Papers.«arxiv-2410.14883».transientSet`,
  `Papers.«arxiv-2410.14883».absorbingStateOfSusceptible`,
  `Papers.«arxiv-2410.14883».svirsRate_eq_zero_of_mem_absorbingSet`,
  `Papers.«arxiv-2410.14883».card_absorbingSet`: pathogen-free absorbing set
  `{(0, s, N - s) : 0 ≤ s ≤ N}` of size `N + 1`, its closedness under `svirsGenerator`, and the
  complementary transient set.
* `Papers.«arxiv-2410.14883».SVIRSLevel`, `Papers.«arxiv-2410.14883».SVIRSSubLevel`,
  `Papers.«arxiv-2410.14883».card_svirsLevel`,
  `Papers.«arxiv-2410.14883».stateSigmaLevelEquiv`,
  `Papers.«arxiv-2410.14883».levelSigmaSubLevelEquiv`: stratification of `SVIRSState N` into
  infectious-count levels `S(i)` of size `Nat.choose (N - i + 2) 2` and sub-levels `l(i, s)` of
  size `N - i - s + 1`, together with block-tridiagonal transition-vanishing properties.

## Source correspondence

* `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`):
  - Section 1 & Figure 1 (`\label{fgtr}`, `diagrama_SVIRS.png`): four compartments `(S, V, I, R)`
    and six inter-compartmental flows (`SVIRSEvent`).
  - Section 2: state space `S` (`SVIRSState`), population conservation `N = S + V + I + R`
    (`SVIRSState.sum_add_r`), cardinality `(N + 1)(N + 2)(N + 3) / 6` (`card_svirsState`),
    rate parameters (`SVIRSRates`), Table 1 (`\label{tab1}`, `eventTarget`, `eventRate`,
    `svirsRate`), eq. `(\ref{sr})` (`sojournRate`, `sojournRate_pos`), absorbing set `S_A`
    (`absorbingSet`, `absorbingStateOfSusceptible`, `svirsRate_eq_zero_of_mem_absorbingSet`,
    `card_absorbingSet`), and transient set `S_T` (`transientSet`).
  - Section 3 & Appendix: level partition `S = ⋃_{i=0}^N S(i)` (`SVIRSLevel`,
    `stateSigmaLevelEquiv`, `card_svirsLevel`), sub-level partition `S(i) = ⋃_{s=0}^{N-i} l(i, s)`
    (`SVIRSSubLevel`, `levelSigmaSubLevelEquiv`), and block-tridiagonal structure of `Q`
    (`svirsGenerator`, `svirsRate_eq_zero_of_succ_lt_i`, `svirsRate_eq_zero_of_i_lt_succ`).
-/

@[expose] public section

namespace Papers.arxiv_2410_14883

/-! ### 1. State Space and Population Conservation -/

/-- State `(i, s, v)` of the SVIRS continuous-time Markov chain on an isolated population of
constant size `N`, recording infectious (`i`), susceptible (`s`), and vaccine-protected (`v`)
individuals with `i + s + v ≤ N`. -/
@[ext]
structure SVIRSState (N : ℕ) where
  /-- Number of infectious individuals `I(t)`. -/ i : ℕ
  /-- Number of unprotected susceptible individuals `S(t)`. -/ s : ℕ
  /-- Number of vaccine-protected individuals `V(t)`. -/ v : ℕ
  /-- Population bound `i + s + v ≤ N`. -/ sum_le : i + s + v ≤ N
  deriving DecidableEq

namespace SVIRSState

/-- Number of recovered, temporarily immune individuals `R(t) = N - (I(t) + S(t) + V(t))`. -/
def r {N : ℕ} (x : SVIRSState N) : ℕ := N - (x.i + x.s + x.v)
/-- Definitional expansion of `SVIRSState.r`. -/
theorem r_def {N : ℕ} (x : SVIRSState N) : x.r = N - (x.i + x.s + x.v) := rfl
/-- Constant-population conservation law `I(t) + S(t) + V(t) + R(t) = N`. -/
theorem sum_add_r {N : ℕ} (x : SVIRSState N) : x.i + x.s + x.v + x.r = N := by
  have h := x.sum_le; rw [r_def]; omega
/-- Upper bound `x.i ≤ N`. -/
theorem i_le {N : ℕ} (x : SVIRSState N) : x.i ≤ N := by have := x.sum_le; omega
/-- Upper bound `x.s ≤ N`. -/
theorem s_le {N : ℕ} (x : SVIRSState N) : x.s ≤ N := by have := x.sum_le; omega
/-- Upper bound `x.v ≤ N`. -/
theorem v_le {N : ℕ} (x : SVIRSState N) : x.v ≤ N := by have := x.sum_le; omega
/-- Upper bound `x.r ≤ N`. -/
theorem r_le {N : ℕ} (x : SVIRSState N) : x.r ≤ N := Nat.sub_le N (x.i + x.s + x.v)
/-- Real-valued identity `(x.r : ℝ) = (N : ℝ) - x.i - x.s - x.v`. -/
theorem cast_r {N : ℕ} (x : SVIRSState N) : (x.r : ℝ) = (N : ℝ) - x.i - x.s - x.v := by
  rw [r_def, Nat.cast_sub x.sum_le]; push_cast; ring

end SVIRSState

/-- Default state `(0, 0, 0)` in `SVIRSState N`. -/
instance (N : ℕ) : Inhabited (SVIRSState N) := ⟨⟨0, 0, 0, Nat.zero_le N⟩⟩
/-- Discrete measurable space (`⊤`) on `SVIRSState N`. -/
instance (N : ℕ) : MeasurableSpace (SVIRSState N) := ⊤
/-- Every subset of `SVIRSState N` is measurable. -/
instance (N : ℕ) : DiscreteMeasurableSpace (SVIRSState N) := ⟨fun _ ↦ trivial⟩

/-! ### 2. Transition Rate Parameters -/

/-- Rate parameters `(β, h, γ, ε, ρ, θ)` for the stochastic SVIRS epidemic model. -/
@[ext]
structure SVIRSRates where
  /-- Effective disease contact rate `β ≥ 0`. -/ β : ℝ
  /-- Vaccine failure probability `h ∈ [0, 1]`. -/ h : ℝ
  /-- Recovery rate `γ > 0` of infectious individuals. -/ γ : ℝ
  /-- Rate `ε > 0` of loss of temporary post-infection immunity. -/ ε : ℝ
  /-- Vaccination rate `ρ > 0` of susceptible individuals. -/ ρ : ℝ
  /-- Waning rate `θ > 0` of vaccine-induced protection. -/ θ : ℝ
  /-- Nonnegativity of the contact rate `β`. -/ β_nonneg : 0 ≤ β
  /-- Nonnegativity of the vaccine failure probability `h`. -/ h_nonneg : 0 ≤ h
  /-- Upper bound `h ≤ 1` on the vaccine failure probability. -/ h_le_one : h ≤ 1
  /-- Strict positivity of the recovery rate `γ`. -/ γ_pos : 0 < γ
  /-- Strict positivity of the immunity-loss rate `ε`. -/ ε_pos : 0 < ε
  /-- Strict positivity of the vaccination rate `ρ`. -/ ρ_pos : 0 < ρ
  /-- Strict positivity of the vaccine waning rate `θ`. -/ θ_pos : 0 < θ

namespace SVIRSRates

/-- Nonnegativity of the recovery rate `γ`. -/
theorem γ_nonneg (rates : SVIRSRates) : 0 ≤ rates.γ := rates.γ_pos.le
/-- Nonnegativity of the immunity-loss rate `ε`. -/
theorem ε_nonneg (rates : SVIRSRates) : 0 ≤ rates.ε := rates.ε_pos.le
/-- Nonnegativity of the vaccination rate `ρ`. -/
theorem ρ_nonneg (rates : SVIRSRates) : 0 ≤ rates.ρ := rates.ρ_pos.le
/-- Nonnegativity of the vaccine waning rate `θ`. -/
theorem θ_nonneg (rates : SVIRSRates) : 0 ≤ rates.θ := rates.θ_pos.le
/-- Nonnegativity of the vaccine efficacy `1 - h`. -/
theorem one_sub_h_nonneg (rates : SVIRSRates) : 0 ≤ 1 - rates.h := sub_nonneg.mpr rates.h_le_one

end SVIRSRates

/-- Canonical unit-rate inhabitant of `SVIRSRates`. -/
instance : Inhabited SVIRSRates :=
  ⟨⟨1, 0, 1, 1, 1, 1, zero_le_one, le_rfl, zero_le_one,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one⟩⟩

/-! ### 3. Elementary Transition Events, Sojourn Rates, and Infinitesimal Generator -/

/-- Six elementary compartmental transition events `a₁`–`a₆` of the SVIRS CTMC. -/
inductive SVIRSEvent : Type
  /-- `a₁`: new infection of a susceptible individual `(i, s, v) ↦ (i + 1, s - 1, v)`. -/ | a1
  /-- `a₂`: new infection of a vaccinated individual `(i, s, v) ↦ (i + 1, s, v - 1)`. -/ | a2
  /-- `a₃`: recovery of an infectious individual `(i, s, v) ↦ (i - 1, s, v)`. -/ | a3
  /-- `a₄`: vaccination of a susceptible individual `(i, s, v) ↦ (i, s - 1, v + 1)`. -/ | a4
  /-- `a₅`: waning of vaccine protection `(i, s, v) ↦ (i, s + 1, v - 1)`. -/ | a5
  /-- `a₆`: loss of temporary immunity `(i, s, v) ↦ (i, s + 1, v)`. -/ | a6
  deriving DecidableEq, Inhabited

/-- Canonical finite enumeration of the six transition events `a₁`–`a₆`. -/
instance : Fintype SVIRSEvent where
  elems := {.a1, .a2, .a3, .a4, .a5, .a6}
  complete e := by cases e <;> simp

/-- Expansion of a finite sum over `SVIRSEvent` into its six event contributions. -/
theorem sum_svirsEvent {M : Type*} [AddCommMonoid M] (f : SVIRSEvent → M) :
    ∑ e : SVIRSEvent, f e = f .a1 + f .a2 + f .a3 + f .a4 + f .a5 + f .a6 := by
  change ∑ e ∈ ({.a1, .a2, .a3, .a4, .a5, .a6} : Finset SVIRSEvent), f e = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ac_rfl

/-- Destination state in `SVIRSState N` for event `e : SVIRSEvent` starting from `x`, or
`none` when the compartment losing an individual is empty. -/
def eventTarget {N : ℕ} (e : SVIRSEvent) (x : SVIRSState N) : Option (SVIRSState N) :=
  match e with
  | .a1 => if h : 0 < x.s then some ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else none
  | .a2 => if h : 0 < x.v then some ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else none
  | .a3 => if h : 0 < x.i then some ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ else none
  | .a4 => if h : 0 < x.s then some ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else none
  | .a5 => if h : 0 < x.v then some ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else none
  | .a6 => if h : x.i + x.s + x.v < N then some ⟨x.i, x.s + 1, x.v, by omega⟩ else none

@[simp] theorem eventTarget_a1 {N : ℕ} (x : SVIRSState N) : eventTarget .a1 x =
    if h : 0 < x.s then some ⟨x.i + 1, x.s - 1, x.v, by have := x.sum_le; omega⟩ else none := rfl
@[simp] theorem eventTarget_a2 {N : ℕ} (x : SVIRSState N) : eventTarget .a2 x =
    if h : 0 < x.v then some ⟨x.i + 1, x.s, x.v - 1, by have := x.sum_le; omega⟩ else none := rfl
@[simp] theorem eventTarget_a3 {N : ℕ} (x : SVIRSState N) : eventTarget .a3 x =
    if h : 0 < x.i then some ⟨x.i - 1, x.s, x.v, by have := x.sum_le; omega⟩ else none := rfl
@[simp] theorem eventTarget_a4 {N : ℕ} (x : SVIRSState N) : eventTarget .a4 x =
    if h : 0 < x.s then some ⟨x.i, x.s - 1, x.v + 1, by have := x.sum_le; omega⟩ else none := rfl
@[simp] theorem eventTarget_a5 {N : ℕ} (x : SVIRSState N) : eventTarget .a5 x =
    if h : 0 < x.v then some ⟨x.i, x.s + 1, x.v - 1, by have := x.sum_le; omega⟩ else none := rfl
@[simp] theorem eventTarget_a6 {N : ℕ} (x : SVIRSState N) : eventTarget .a6 x =
    if h : x.i + x.s + x.v < N then some ⟨x.i, x.s + 1, x.v, by omega⟩ else none := rfl

private lemma svirsState_ext_iff {N : ℕ} {x y : SVIRSState N} :
    x = y ↔ x.i = y.i ∧ x.s = y.s ∧ x.v = y.v :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨hi, hs, hv⟩ ↦ SVIRSState.ext hi hs hv⟩

/-- Coordinate characterization of `eventTarget .a1 x = some y`. -/
theorem eventTarget_a1_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a1 x = some y ↔ y.i = x.i + 1 ∧ y.s + 1 = x.s ∧ y.v = x.v := by
  simp only [eventTarget_a1]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨_, hs, _⟩; omega

/-- Coordinate characterization of `eventTarget .a2 x = some y`. -/
theorem eventTarget_a2_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a2 x = some y ↔ y.i = x.i + 1 ∧ y.s = x.s ∧ y.v + 1 = x.v := by
  simp only [eventTarget_a2]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨_, _, hv⟩; omega

/-- Coordinate characterization of `eventTarget .a3 x = some y`. -/
theorem eventTarget_a3_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a3 x = some y ↔ y.i + 1 = x.i ∧ y.s = x.s ∧ y.v = x.v := by
  simp only [eventTarget_a3]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨hi, _, _⟩; omega

/-- Coordinate characterization of `eventTarget .a4 x = some y`. -/
theorem eventTarget_a4_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a4 x = some y ↔ y.i = x.i ∧ y.s + 1 = x.s ∧ y.v = x.v + 1 := by
  simp only [eventTarget_a4]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨_, hs, _⟩; omega

/-- Coordinate characterization of `eventTarget .a5 x = some y`. -/
theorem eventTarget_a5_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a5 x = some y ↔ y.i = x.i ∧ y.s = x.s + 1 ∧ y.v + 1 = x.v := by
  simp only [eventTarget_a5]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨_, _, hv⟩; omega

/-- Coordinate characterization of `eventTarget .a6 x = some y`. -/
theorem eventTarget_a6_eq_some_iff {N : ℕ} {x y : SVIRSState N} :
    eventTarget .a6 x = some y ↔ y.i = x.i ∧ y.s = x.s + 1 ∧ y.v = x.v := by
  simp only [eventTarget_a6]; split_ifs with h
  · simp [svirsState_ext_iff]; omega
  · simp only [false_iff]; rintro ⟨hi, hs, hv⟩; have := y.sum_le; omega

/-- Every enabled event transitions to a strictly distinct state `y ≠ x`. -/
theorem ne_of_eventTarget_eq_some {N : ℕ} {e : SVIRSEvent} {x y : SVIRSState N}
    (h : eventTarget e x = some y) : x ≠ y := by
  intro hxy; subst hxy
  cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
    eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
    eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at h <;> omega

/-- At most one elementary event `e : SVIRSEvent` can carry `x` to `y`. -/
theorem eventTarget_inj_event {N : ℕ} {e₁ e₂ : SVIRSEvent} {x y : SVIRSState N}
    (h₁ : eventTarget e₁ x = some y) (h₂ : eventTarget e₂ x = some y) : e₁ = e₂ := by
  cases e₁ <;> cases e₂
  all_goals try rfl
  all_goals
    simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
      eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
      eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at h₁ h₂
    omega

/-- Instantaneous transition rate of event `e : SVIRSEvent` from state `x : SVIRSState N`. -/
noncomputable def eventRate {N : ℕ} (rates : SVIRSRates) (e : SVIRSEvent)
    (x : SVIRSState N) : ℝ :=
  match e with
  | .a1 => rates.β * x.i * x.s
  | .a2 => rates.h * rates.β * x.i * x.v
  | .a3 => rates.γ * x.i
  | .a4 => rates.ρ * x.s
  | .a5 => rates.θ * x.v
  | .a6 => rates.ε * x.r

@[simp] theorem eventRate_a1 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a1 x = rates.β * x.i * x.s := rfl
@[simp] theorem eventRate_a2 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a2 x = rates.h * rates.β * x.i * x.v := rfl
@[simp] theorem eventRate_a3 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a3 x = rates.γ * x.i := rfl
@[simp] theorem eventRate_a4 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a4 x = rates.ρ * x.s := rfl
@[simp] theorem eventRate_a5 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a5 x = rates.θ * x.v := rfl
@[simp] theorem eventRate_a6 {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    eventRate rates .a6 x = rates.ε * x.r := rfl

/-- Every event transition rate `eventRate rates e x` is nonnegative. -/
theorem eventRate_nonneg {N : ℕ} (rates : SVIRSRates) (e : SVIRSEvent) (x : SVIRSState N) :
    0 ≤ eventRate rates e x := by
  cases e
  · exact mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact mul_nonneg (mul_nonneg (mul_nonneg rates.h_nonneg rates.β_nonneg) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  · exact mul_nonneg rates.γ_nonneg (Nat.cast_nonneg _)
  · exact mul_nonneg rates.ρ_nonneg (Nat.cast_nonneg _)
  · exact mul_nonneg rates.θ_nonneg (Nat.cast_nonneg _)
  · exact mul_nonneg rates.ε_nonneg (Nat.cast_nonneg _)

/-- Whenever event `e` is disabled at state `x`, its transition rate vanishes. -/
theorem eventRate_eq_zero_of_eventTarget_eq_none {N : ℕ} (rates : SVIRSRates)
    {e : SVIRSEvent} {x : SVIRSState N} (h : eventTarget e x = none) :
    eventRate rates e x = 0 := by
  cases e <;> simp only [eventTarget_a1, eventTarget_a2, eventTarget_a3, eventTarget_a4,
    eventTarget_a5, eventTarget_a6, dite_eq_right_iff, Option.some_ne_none, imp_false, not_lt] at h
  · simp [show x.s = 0 by omega]
  · simp [show x.v = 0 by omega]
  · simp [show x.i = 0 by omega]
  · simp [show x.s = 0 by omega]
  · simp [show x.v = 0 by omega]
  · simp [show x.r = 0 by rw [SVIRSState.r_def]; have := x.sum_le; omega]

/-- Exponential sojourn-time rate `q_{(i,s,v)}` at state `x : SVIRSState N`. -/
noncomputable def sojournRate {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) : ℝ :=
  rates.β * x.i * (x.s + rates.h * x.v) + rates.γ * x.i + rates.ρ * x.s +
    rates.θ * x.v + rates.ε * x.r

/-- Definitional expansion of `sojournRate`. -/
theorem sojournRate_def {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    sojournRate rates x =
      rates.β * x.i * (x.s + rates.h * x.v) + rates.γ * x.i + rates.ρ * x.s +
        rates.θ * x.v + rates.ε * x.r := rfl

/-- Explicit form of `sojournRate` writing `x.r` as `(N : ℝ) - x.i - x.s - x.v`. -/
theorem sojournRate_eq_sub {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    sojournRate rates x =
      rates.β * x.i * (x.s + rates.h * x.v) + rates.γ * x.i + rates.ρ * x.s +
        rates.θ * x.v + rates.ε * ((N : ℝ) - x.i - x.s - x.v) := by
  rw [sojournRate_def, x.cast_r]

/-- The sojourn rate equals the sum of all six elementary event rates out of `x`. -/
theorem sojournRate_eq_sum_eventRate {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    sojournRate rates x = ∑ e : SVIRSEvent, eventRate rates e x := by
  rw [sum_svirsEvent, sojournRate_def]
  simp only [eventRate_a1, eventRate_a2, eventRate_a3, eventRate_a4, eventRate_a5, eventRate_a6]
  ring

/-- Nonnegativity of `sojournRate rates x` for every population size `N`. -/
theorem sojournRate_nonneg {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    0 ≤ sojournRate rates x := by
  rw [sojournRate_eq_sum_eventRate]
  exact Finset.sum_nonneg fun e _ ↦ eventRate_nonneg rates e x

/-- Strict positivity of `sojournRate rates x` whenever the population is nonempty (`0 < N`). -/
theorem sojournRate_pos {N : ℕ} (rates : SVIRSRates) (hN : 0 < N) (x : SVIRSState N) :
    0 < sojournRate rates x := by
  rw [sojournRate_def]
  have hinf : 0 ≤ rates.β * x.i * (x.s + rates.h * x.v) :=
    mul_nonneg (mul_nonneg rates.β_nonneg (Nat.cast_nonneg _))
      (add_nonneg (Nat.cast_nonneg _) (mul_nonneg rates.h_nonneg (Nat.cast_nonneg _)))
  have hlin : 0 ≤ rates.γ * x.i ∧ 0 ≤ rates.ρ * x.s ∧ 0 ≤ rates.θ * x.v ∧ 0 ≤ rates.ε * x.r :=
    ⟨mul_nonneg rates.γ_nonneg (Nat.cast_nonneg _), mul_nonneg rates.ρ_nonneg (Nat.cast_nonneg _),
     mul_nonneg rates.θ_nonneg (Nat.cast_nonneg _), mul_nonneg rates.ε_nonneg (Nat.cast_nonneg _)⟩
  have hsum := x.sum_add_r
  rcases (by omega : 0 < x.i ∨ 0 < x.s ∨ 0 < x.v ∨ 0 < x.r) with hi | hs | hv | hr <;>
    first
      | (have := mul_pos rates.γ_pos (Nat.cast_pos.mpr hi); linarith)
      | (have := mul_pos rates.ρ_pos (Nat.cast_pos.mpr hs); linarith)
      | (have := mul_pos rates.θ_pos (Nat.cast_pos.mpr hv); linarith)
      | (have := mul_pos rates.ε_pos (Nat.cast_pos.mpr hr); linarith)

/-- Characterization of strict positivity of the sojourn rate: `0 < sojournRate rates x ↔ 0 < N`. -/
theorem sojournRate_pos_iff {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    0 < sojournRate rates x ↔ 0 < N := by
  refine ⟨fun hpos ↦ ?_, fun hN ↦ sojournRate_pos rates hN x⟩
  by_contra hle; obtain rfl : N = 0 := by omega
  have hsum := x.sum_add_r
  have h0 : x.i = 0 ∧ x.s = 0 ∧ x.v = 0 ∧ x.r = 0 := by omega
  simp [sojournRate_def, h0] at hpos

/-- Infinitesimal transition rate `q(x, y)` of the SVIRS CTMC from `x` to `y`: equals
`-sojournRate rates x` on the diagonal `x = y` and the rate of the unique elementary transition
from `x` to `y` off the diagonal `x ≠ y`. -/
noncomputable def svirsRate {N : ℕ} (rates : SVIRSRates) (x y : SVIRSState N) : ℝ :=
  if x = y then -sojournRate rates x
  else ∑ e : SVIRSEvent, if eventTarget e x = some y then eventRate rates e x else 0

/-- Definitional expansion of `svirsRate`. -/
theorem svirsRate_def {N : ℕ} (rates : SVIRSRates) (x y : SVIRSState N) :
    svirsRate rates x y =
      if x = y then -sojournRate rates x
      else ∑ e : SVIRSEvent, if eventTarget e x = some y then eventRate rates e x else 0 := rfl

/-- Off-diagonal evaluation of `svirsRate`. -/
theorem svirsRate_of_ne {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N} (hxy : x ≠ y) :
    svirsRate rates x y =
      ∑ e : SVIRSEvent, if eventTarget e x = some y then eventRate rates e x else 0 := by
  simp [svirsRate_def, hxy]

/-- Diagonal evaluation of `svirsRate`: `svirsRate rates x x = -sojournRate rates x`. -/
@[simp, grind =]
theorem svirsRate_diag {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    svirsRate rates x x = -sojournRate rates x := by
  simp [svirsRate_def]

/-- Nonnegativity of off-diagonal transition rates `svirsRate rates x y` (`x ≠ y`). -/
theorem svirsRate_nonneg_of_ne {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hxy : x ≠ y) : 0 ≤ svirsRate rates x y := by
  rw [svirsRate_of_ne rates hxy]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  split_ifs
  · exact eventRate_nonneg rates e x
  · exact le_rfl

/-- When `eventTarget e x = some y`, `svirsRate rates x y` equals `eventRate rates e x`. -/
theorem svirsRate_eq_eventRate_of_eventTarget_eq_some {N : ℕ} (rates : SVIRSRates)
    {e : SVIRSEvent} {x y : SVIRSState N} (h : eventTarget e x = some y) :
    svirsRate rates x y = eventRate rates e x := by
  rw [svirsRate_of_ne rates (ne_of_eventTarget_eq_some h)]
  refine (Finset.sum_eq_single e (fun e' _ he' ↦ ?_) (by simp)).trans (by simp [h])
  have hne : eventTarget e' x ≠ some y := fun h' ↦ he' (eventTarget_inj_event h' h)
  simp [hne]

/-- When no event carries `x` to `y` and `x ≠ y`, the transition rate `svirsRate rates x y`
vanishes. -/
theorem svirsRate_eq_zero_of_forall_eventTarget_ne {N : ℕ} (rates : SVIRSRates)
    {x y : SVIRSState N} (hxy : x ≠ y) (hnone : ∀ e : SVIRSEvent, eventTarget e x ≠ some y) :
    svirsRate rates x y = 0 := by
  rw [svirsRate_of_ne rates hxy]
  exact Finset.sum_eq_zero fun e _ ↦ by simp [hnone e]

/-- Transition rate for event `a₁`: `(i, s, v) ↦ (i + 1, s - 1, v)` has rate `β i s`. -/
theorem svirsRate_a1 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i = x.i + 1) (hs : y.s + 1 = x.s) (hv : y.v = x.v) :
    svirsRate rates x y = rates.β * x.i * x.s :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a1_eq_some_iff.mpr ⟨hi, hs, hv⟩)
/-- Transition rate for event `a₂`: `(i, s, v) ↦ (i + 1, s, v - 1)` has rate `h β i v`. -/
theorem svirsRate_a2 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i = x.i + 1) (hs : y.s = x.s) (hv : y.v + 1 = x.v) :
    svirsRate rates x y = rates.h * rates.β * x.i * x.v :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a2_eq_some_iff.mpr ⟨hi, hs, hv⟩)
/-- Transition rate for event `a₃`: `(i, s, v) ↦ (i - 1, s, v)` has rate `γ i`. -/
theorem svirsRate_a3 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i + 1 = x.i) (hs : y.s = x.s) (hv : y.v = x.v) :
    svirsRate rates x y = rates.γ * x.i :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a3_eq_some_iff.mpr ⟨hi, hs, hv⟩)
/-- Transition rate for event `a₄`: `(i, s, v) ↦ (i, s - 1, v + 1)` has rate `ρ s`. -/
theorem svirsRate_a4 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i = x.i) (hs : y.s + 1 = x.s) (hv : y.v = x.v + 1) :
    svirsRate rates x y = rates.ρ * x.s :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a4_eq_some_iff.mpr ⟨hi, hs, hv⟩)
/-- Transition rate for event `a₅`: `(i, s, v) ↦ (i, s + 1, v - 1)` has rate `θ v`. -/
theorem svirsRate_a5 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i = x.i) (hs : y.s = x.s + 1) (hv : y.v + 1 = x.v) :
    svirsRate rates x y = rates.θ * x.v :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a5_eq_some_iff.mpr ⟨hi, hs, hv⟩)
/-- Transition rate for event `a₆`: `(i, s, v) ↦ (i, s + 1, v)` has rate `ε (N - i - s - v)`. -/
theorem svirsRate_a6 {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hi : y.i = x.i) (hs : y.s = x.s + 1) (hv : y.v = x.v) :
    svirsRate rates x y = rates.ε * x.r :=
  svirsRate_eq_eventRate_of_eventTarget_eq_some rates (eventTarget_a6_eq_some_iff.mpr ⟨hi, hs, hv⟩)

/-- Off-diagonal nonnegativity of `svirsRate` in `ProbabilityTheory.HasNonnegOffDiag` form. -/
theorem hasNonnegOffDiag_svirsRate {N : ℕ} (rates : SVIRSRates) :
    ProbabilityTheory.HasNonnegOffDiag (svirsRate (N := N) rates) :=
  fun _ _ hxy ↦ svirsRate_nonneg_of_ne rates hxy

/-- Infinitesimal generator matrix `Q` of the SVIRS continuous-time Markov chain on
`SVIRSState N`. -/
noncomputable def svirsGenerator (N : ℕ) (rates : SVIRSRates) :
    Matrix (SVIRSState N) (SVIRSState N) ℝ :=
  Matrix.of (svirsRate rates)

/-- Entrywise evaluation of `svirsGenerator`. -/
@[simp, grind =]
theorem svirsGenerator_apply (N : ℕ) (rates : SVIRSRates) (x y : SVIRSState N) :
    svirsGenerator N rates x y = svirsRate rates x y := rfl

/-! ### 4. Absorbing and Transient States -/

/-- Irreducible set of pathogen-free absorbing states `S_A = {(0, s, N - s) : 0 ≤ s ≤ N}`. -/
def absorbingSet (N : ℕ) : Set (SVIRSState N) := {x | x.i = 0 ∧ x.s + x.v = N}

/-- Set of transient states `S_T = S \ S_A`. -/
def transientSet (N : ℕ) : Set (SVIRSState N) := (absorbingSet N)ᶜ

/-- Decidable membership in `absorbingSet N`. -/
instance (N : ℕ) : DecidablePred (· ∈ absorbingSet N) :=
  fun x ↦ inferInstanceAs (Decidable (x.i = 0 ∧ x.s + x.v = N))

/-- Decidable membership in `transientSet N`. -/
instance (N : ℕ) : DecidablePred (· ∈ transientSet N) :=
  fun x ↦ inferInstanceAs (Decidable (x ∉ absorbingSet N))

/-- Membership characterization of `absorbingSet N`. -/
@[simp, grind =]
theorem mem_absorbingSet_iff {N : ℕ} (x : SVIRSState N) :
    x ∈ absorbingSet N ↔ x.i = 0 ∧ x.s + x.v = N := Iff.rfl
/-- Characterization of `absorbingSet N` as states with zero infectious and zero recovered
individuals. -/
theorem mem_absorbingSet_iff_r_eq_zero {N : ℕ} (x : SVIRSState N) :
    x ∈ absorbingSet N ↔ x.i = 0 ∧ x.r = 0 := by
  have hsum := x.sum_add_r; rw [mem_absorbingSet_iff]; omega
/-- Membership characterization of `transientSet N`. -/
@[simp, grind =]
theorem mem_transientSet_iff {N : ℕ} (x : SVIRSState N) :
    x ∈ transientSet N ↔ ¬ (x.i = 0 ∧ x.s + x.v = N) := Iff.rfl
/-- Characterization of `transientSet N` as states with at least one infectious or recovered
individual. -/
theorem mem_transientSet_iff_pos {N : ℕ} (x : SVIRSState N) :
    x ∈ transientSet N ↔ 0 < x.i ∨ 0 < x.r := by
  rw [mem_transientSet_iff, ← mem_absorbingSet_iff, mem_absorbingSet_iff_r_eq_zero]; omega

/-- Canonical absorbing state `(0, s, N - s)` parameterized by the susceptible count
`s : Fin (N + 1)`. -/
def absorbingStateOfSusceptible (N : ℕ) (s : Fin (N + 1)) : SVIRSState N :=
  ⟨0, s.1, N - s.1, by omega⟩

@[simp] theorem absorbingStateOfSusceptible_i (N : ℕ) (s : Fin (N + 1)) :
    (absorbingStateOfSusceptible N s).i = 0 := rfl
@[simp] theorem absorbingStateOfSusceptible_s (N : ℕ) (s : Fin (N + 1)) :
    (absorbingStateOfSusceptible N s).s = s.1 := rfl
@[simp] theorem absorbingStateOfSusceptible_v (N : ℕ) (s : Fin (N + 1)) :
    (absorbingStateOfSusceptible N s).v = N - s.1 := rfl
@[simp] theorem absorbingStateOfSusceptible_r (N : ℕ) (s : Fin (N + 1)) :
    (absorbingStateOfSusceptible N s).r = 0 := by
  rw [SVIRSState.r_def, absorbingStateOfSusceptible_i, absorbingStateOfSusceptible_s,
    absorbingStateOfSusceptible_v]; omega

/-- Every state `absorbingStateOfSusceptible N s` belongs to `absorbingSet N`. -/
theorem absorbingStateOfSusceptible_mem (N : ℕ) (s : Fin (N + 1)) :
    absorbingStateOfSusceptible N s ∈ absorbingSet N := by
  rw [mem_absorbingSet_iff]; exact ⟨rfl, by simp; omega⟩

/-- Injectivity of `absorbingStateOfSusceptible N`. -/
theorem absorbingStateOfSusceptible_injective (N : ℕ) :
    Function.Injective (absorbingStateOfSusceptible N) := by
  intro s₁ s₂ h; ext; exact congrArg SVIRSState.s h

/-- The image of `absorbingStateOfSusceptible N` is `absorbingSet N`. -/
theorem range_absorbingStateOfSusceptible (N : ℕ) :
    Set.range (absorbingStateOfSusceptible N) = absorbingSet N := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x.s, by have := x.sum_le; omega⟩, ?_⟩⟩
  · rintro ⟨s, rfl⟩; exact absorbingStateOfSusceptible_mem N s
  · rw [mem_absorbingSet_iff] at hx
    exact SVIRSState.ext hx.1.symm rfl (by simp; omega)

/-- Canonical equivalence between `Fin (N + 1)` and `absorbingSet N`. -/
def absorbingSetEquivFin (N : ℕ) : Fin (N + 1) ≃ absorbingSet N where
  toFun s := ⟨absorbingStateOfSusceptible N s, absorbingStateOfSusceptible_mem N s⟩
  invFun x := ⟨x.1.s, by have := x.1.sum_le; omega⟩
  left_inv s := by ext; rfl
  right_inv x := by
    have hx := (mem_absorbingSet_iff x.1).mp x.2
    exact Subtype.ext (SVIRSState.ext hx.1.symm rfl (by simp; omega))

@[simp] theorem absorbingSetEquivFin_apply (N : ℕ) (s : Fin (N + 1)) :
    (absorbingSetEquivFin N s : SVIRSState N) = absorbingStateOfSusceptible N s := rfl
@[simp] theorem absorbingSetEquivFin_symm_apply (N : ℕ) (x : absorbingSet N) :
    ((absorbingSetEquivFin N).symm x : ℕ) = x.1.s := rfl

/-- Closedness of `absorbingSet N`: no transition leaves `absorbingSet N` with nonzero rate. -/
theorem svirsRate_eq_zero_of_mem_absorbingSet {N : ℕ} (rates : SVIRSRates)
    {x y : SVIRSState N} (hx : x ∈ absorbingSet N) (hy : y ∉ absorbingSet N) :
    svirsRate rates x y = 0 := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  rw [svirsRate_of_ne rates hxy]
  rw [mem_absorbingSet_iff] at hx hy
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with he
  · cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
      eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
      eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at he
    · simp [hx.1]
    · simp [hx.1]
    · simp [hx.1]
    · exact False.elim (hy (by omega))
    · exact False.elim (hy (by omega))
    · have := y.sum_le; omega
  · rfl

/-- Closedness of `absorbingSet N` in matrix form for `svirsGenerator N rates`. -/
theorem svirsGenerator_eq_zero_of_mem_absorbingSet (N : ℕ) (rates : SVIRSRates)
    {x y : SVIRSState N} (hx : x ∈ absorbingSet N) (hy : y ∉ absorbingSet N) :
    svirsGenerator N rates x y = 0 :=
  svirsRate_eq_zero_of_mem_absorbingSet rates hx hy

/-! ### 5. Level and Sub-Level Partitions, Cardinalities, and Generator Verification -/

/-- Level `S(i)` of states with exactly `i` infectious individuals, parameterized by `(s, v)`
with `s + v ≤ N - i`. -/
@[ext]
structure SVIRSLevel (N : ℕ) (i : Fin (N + 1)) where
  /-- Number of susceptible individuals. -/ s : ℕ
  /-- Number of vaccine-protected individuals. -/ v : ℕ
  /-- Remaining population bound `s + v ≤ N - i`. -/ sum_le : s + v ≤ N - i.1
  deriving DecidableEq

/-- Default level element `(0, 0)` in `SVIRSLevel N i`. -/
instance (N : ℕ) (i : Fin (N + 1)) : Inhabited (SVIRSLevel N i) := ⟨⟨0, 0, Nat.zero_le _⟩⟩

/-- Sub-level `l(i, s)` of states with `i` infectious and `s` susceptible individuals,
parameterized by `v ∈ {0, ..., N - i - s}`. -/
abbrev SVIRSSubLevel (N : ℕ) (i : Fin (N + 1)) (s : Fin (N - i.1 + 1)) : Type :=
  Fin (N - i.1 - s.1 + 1)

/-- Canonical equivalence partitioning `SVIRSState N` into infectious-count levels
`SVIRSLevel N i` for `i : Fin (N + 1)`. -/
def stateSigmaLevelEquiv (N : ℕ) :
    SVIRSState N ≃ Σ i : Fin (N + 1), SVIRSLevel N i where
  toFun x :=
    let i' : Fin (N + 1) := ⟨x.i, by have := x.sum_le; omega⟩
    ⟨i', ⟨x.s, x.v, by have := x.sum_le; change x.s + x.v ≤ N - x.i; omega⟩⟩
  invFun p := ⟨p.1.1, p.2.s, p.2.v, by have h1 := p.1.2; have h2 := p.2.sum_le; omega⟩
  left_inv x := by ext <;> rfl
  right_inv p := by rcases p with ⟨⟨i, hi⟩, ⟨s, v, hsv⟩⟩; rfl

@[simp] theorem stateSigmaLevelEquiv_apply (N : ℕ) (x : SVIRSState N) :
    stateSigmaLevelEquiv N x =
      ⟨⟨x.i, by have := x.sum_le; omega⟩,
        ⟨x.s, x.v, by have := x.sum_le; change x.s + x.v ≤ N - x.i; omega⟩⟩ := rfl
@[simp] theorem stateSigmaLevelEquiv_symm_apply (N : ℕ)
    (p : Σ i : Fin (N + 1), SVIRSLevel N i) :
    (stateSigmaLevelEquiv N).symm p =
      ⟨p.1.1, p.2.s, p.2.v, by have h1 := p.1.2; have h2 := p.2.sum_le; omega⟩ := rfl

/-- Canonical equivalence partitioning level `SVIRSLevel N i` into susceptible-count sub-levels
`SVIRSSubLevel N i s` for `s : Fin (N - i.1 + 1)`. -/
def levelSigmaSubLevelEquiv (N : ℕ) (i : Fin (N + 1)) :
    SVIRSLevel N i ≃ Σ s : Fin (N - i.1 + 1), SVIRSSubLevel N i s where
  toFun y :=
    let s' : Fin (N - i.1 + 1) := ⟨y.s, by have := y.sum_le; omega⟩
    ⟨s', ⟨y.v, by have hi := i.2; have hy := y.sum_le; change y.v < N - i.1 - y.s + 1; omega⟩⟩
  invFun p := ⟨p.1.1, p.2.1, by have h1 := p.1.2; have h2 := p.2.2; omega⟩
  left_inv y := by ext <;> rfl
  right_inv p := by rcases p with ⟨⟨s, hs⟩, ⟨v, hv⟩⟩; rfl

@[simp] theorem levelSigmaSubLevelEquiv_apply (N : ℕ) (i : Fin (N + 1)) (y : SVIRSLevel N i) :
    levelSigmaSubLevelEquiv N i y =
      ⟨⟨y.s, by have := y.sum_le; omega⟩,
        ⟨y.v, by have hi := i.2; have hy := y.sum_le; change y.v < N - i.1 - y.s + 1; omega⟩⟩ := rfl
@[simp] theorem levelSigmaSubLevelEquiv_symm_apply (N : ℕ) (i : Fin (N + 1))
    (p : Σ s : Fin (N - i.1 + 1), SVIRSSubLevel N i s) :
    (levelSigmaSubLevelEquiv N i).symm p =
      ⟨p.1.1, p.2.1, by have h1 := p.1.2; have h2 := p.2.2; omega⟩ := rfl

/-- Canonical `Fintype` instance on `SVIRSLevel N i` induced by `levelSigmaSubLevelEquiv`. -/
instance (N : ℕ) (i : Fin (N + 1)) : Fintype (SVIRSLevel N i) :=
  Fintype.ofEquiv _ (levelSigmaSubLevelEquiv N i).symm

/-- Canonical `Fintype` instance on `SVIRSState N` induced by `stateSigmaLevelEquiv`. -/
instance (N : ℕ) : Fintype (SVIRSState N) :=
  Fintype.ofEquiv _ (stateSigmaLevelEquiv N).symm

private lemma sum_range_choose_succ (k N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), Nat.choose (j + k) k = Nat.choose (N + k + 1) (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + k = n + k + 1 by omega,
      Nat.choose_succ_succ (n + k + 1) k, add_comm]

/-- Each level `SVIRSLevel N i` has cardinality `Nat.choose (N - i.1 + 2) 2`. -/
theorem card_svirsLevel (N : ℕ) (i : Fin (N + 1)) :
    Fintype.card (SVIRSLevel N i) = Nat.choose (N - i.1 + 2) 2 := by
  rw [Fintype.card_congr (levelSigmaSubLevelEquiv N i), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hsum := sum_range_choose_succ 1 (N - i.1)
  rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (j + 1) 1) (N - i.1 + 1)] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ N - i.1 - k + 1), ← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [Nat.choose_one_right]; omega

/-- Each sub-level `SVIRSSubLevel N i s` has cardinality `N - i.1 - s.1 + 1`. -/
theorem card_svirsSubLevel (N : ℕ) (i : Fin (N + 1)) (s : Fin (N - i.1 + 1)) :
    Fintype.card (SVIRSSubLevel N i s) = N - i.1 - s.1 + 1 := Fintype.card_fin _

/-- The full state space `SVIRSState N` has cardinality `Nat.choose (N + 3) 3`. -/
theorem card_svirsState (N : ℕ) :
    Fintype.card (SVIRSState N) = Nat.choose (N + 3) 3 := by
  rw [Fintype.card_congr (stateSigmaLevelEquiv N), Fintype.card_sigma]
  simp only [card_svirsLevel]
  have hsum := sum_range_choose_succ 2 N
  rw [← Finset.sum_range_reflect (fun j ↦ Nat.choose (j + 2) 2) (N + 1)] at hsum
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ Nat.choose (N - k + 2) 2), ← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [show N + 1 - 1 - k + 2 = N - k + 2 by omega]

/-- Polynomial form of the state-space cardinality: `(N + 1) * (N + 2) * (N + 3) / 6`. -/
theorem card_svirsState_eq_mul_div (N : ℕ) :
    Fintype.card (SVIRSState N) = (N + 1) * (N + 2) * (N + 3) / 6 := by
  rw [card_svirsState]
  have h2 : ∀ m : ℕ, Nat.choose (m + 2) 2 * 2 = (m + 1) * (m + 2) := fun m ↦ by
    induction m with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, Nat.choose_succ_succ, add_mul, ih,
        Nat.choose_one_right]; ring
  have h3 : Nat.choose (N + 3) 3 * 6 = (N + 1) * (N + 2) * (N + 3) := by
    induction N with
    | zero => decide
    | succ k ih =>
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ, add_mul, ih,
        show Nat.choose (k + 3) 2 * 6 = 3 * (Nat.choose ((k + 1) + 2) 2 * 2) by ring, h2]; ring
  rw [← h3, Nat.mul_div_cancel _ (by decide)]

/-- The absorbing set `absorbingSet N` has `Fintype` cardinality `N + 1`. -/
theorem card_absorbingSet (N : ℕ) : Fintype.card (absorbingSet N) = N + 1 := by
  rw [← Fintype.card_congr (absorbingSetEquivFin N), Fintype.card_fin]
/-- Set-cardinality form of `card_absorbingSet`: `(absorbingSet N).ncard = N + 1`. -/
theorem ncard_absorbingSet (N : ℕ) : (absorbingSet N).ncard = N + 1 := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_absorbingSet]
/-- The transient set `transientSet N` has cardinality `Nat.choose (N + 3) 3 - (N + 1)`. -/
theorem card_transientSet (N : ℕ) :
    Fintype.card (transientSet N) = Nat.choose (N + 3) 3 - (N + 1) := by
  have hcompl : Fintype.card (transientSet N) =
      Fintype.card {x : SVIRSState N // ¬ (x ∈ absorbingSet N)} := Fintype.card_congr (Equiv.refl _)
  rw [hcompl, Fintype.card_subtype_compl, card_svirsState, card_absorbingSet]

/-- Conservative row-sum identity: `∑ y, svirsRate rates x y = 0` for every state `x`. -/
theorem sum_svirsRate_row {N : ℕ} (rates : SVIRSRates) (x : SVIRSState N) :
    ∑ y : SVIRSState N, svirsRate rates x y = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ svirsRate rates x y) (Finset.mem_univ x),
    svirsRate_diag]
  have hdiag0 : (∑ e : SVIRSEvent,
      if eventTarget e x = some x then eventRate rates e x else 0) = 0 :=
    Finset.sum_eq_zero fun e _ ↦ by
      have hne : eventTarget e x ≠ some x := fun h ↦ ne_of_eventTarget_eq_some h rfl
      simp [hne]
  have herase : ∑ y ∈ Finset.univ.erase x, svirsRate rates x y =
      ∑ y : SVIRSState N, ∑ e : SVIRSEvent,
        if eventTarget e x = some y then eventRate rates e x else 0 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun y ↦ ∑ e : SVIRSEvent, if eventTarget e x = some y then eventRate rates e x else 0)
      (Finset.mem_univ x), hdiag0, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ svirsRate_of_ne rates (Finset.ne_of_mem_erase hy).symm
  rw [herase, Finset.sum_comm]
  have hinner : ∑ e : SVIRSEvent, ∑ y : SVIRSState N,
      (if eventTarget e x = some y then eventRate rates e x else 0) =
      ∑ e : SVIRSEvent, eventRate rates e x := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    cases h : eventTarget e x with
    | none => simp [eventRate_eq_zero_of_eventTarget_eq_none rates h]
    | some z => simp
  rw [hinner, ← sojournRate_eq_sum_eventRate, neg_add_cancel]

/-- The SVIRS generator `svirsGenerator N rates` is a conservative Markov generator
(`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_svirsGenerator (N : ℕ) (rates : SVIRSRates) :
    (svirsGenerator N rates).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun x y hxy ↦ svirsRate_nonneg_of_ne rates hxy, fun x ↦ sum_svirsRate_row rates x⟩

/-- The total departure rate `Matrix.departureRate (svirsGenerator N rates) x` out of state `x`
equals `sojournRate rates x`. -/
@[simp, grind =]
theorem departureRate_svirsGenerator (N : ℕ) (rates : SVIRSRates) (x : SVIRSState N) :
    Matrix.departureRate (svirsGenerator N rates) x = sojournRate rates x := by
  rw [(isMarkovGenerator_svirsGenerator N rates).departureRate_eq_neg_diag x,
    svirsGenerator_apply, svirsRate_diag, neg_neg]

private lemma eventTarget_i_diff_le {N : ℕ} {e : SVIRSEvent} {x y : SVIRSState N}
    (h : eventTarget e x = some y) : y.i ≤ x.i + 1 ∧ x.i ≤ y.i + 1 := by
  cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
    eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
    eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at h <;> omega

/-- Block upper-bidiagonal bound: transitions cannot increase `i` by more than `1`. -/
theorem svirsRate_eq_zero_of_succ_lt_i {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (h : x.i + 1 < y.i) : svirsRate rates x y = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates (fun hxy ↦ by subst hxy; omega)
    fun _ he ↦ by have := (eventTarget_i_diff_le he).1; omega

/-- Block lower-bidiagonal bound: transitions cannot decrease `i` by more than `1`. -/
theorem svirsRate_eq_zero_of_i_lt_succ {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (h : y.i + 1 < x.i) : svirsRate rates x y = 0 :=
  svirsRate_eq_zero_of_forall_eventTarget_ne rates (fun hxy ↦ by subst hxy; omega)
    fun _ he ↦ by have := (eventTarget_i_diff_le he).2; omega

/-- Disease-free level `S(0)` has zero outward rate to higher infectious levels `y.i ≠ 0`. -/
theorem svirsRate_eq_zero_of_i_eq_zero {N : ℕ} (rates : SVIRSRates) {x y : SVIRSState N}
    (hx : x.i = 0) (hy : y.i ≠ 0) : svirsRate rates x y = 0 := by
  have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
  rw [svirsRate_of_ne rates hxy]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with he
  · cases e <;> simp only [eventTarget_a1_eq_some_iff, eventTarget_a2_eq_some_iff,
      eventTarget_a3_eq_some_iff, eventTarget_a4_eq_some_iff,
      eventTarget_a5_eq_some_iff, eventTarget_a6_eq_some_iff] at he
    · simp [hx]
    · simp [hx]
    all_goals omega
  · rfl

/-! ### 6. Concrete Benchmark Witnesses -/

/-- Benchmark parameter configuration (`β = 0.04`, `h = 0.1`, `γ = 1.0`, `ε = 0.04`, `ρ = 1.0`,
`θ = 0.5`). -/
noncomputable def benchmarkRates : SVIRSRates :=
  ⟨1 / 25, 1 / 10, 1, 1 / 25, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Non-vacuity witness on the benchmark `N = 100` outbreak configuration `(1, 66, 33)` and
absorbing configuration `(0, 50, 50)`. -/
theorem benchmark_svirs_witness :
    let x₀ : SVIRSState 100 := ⟨1, 66, 33, by omega⟩
    let xAbs : SVIRSState 100 := absorbingStateOfSusceptible 100 ⟨50, by omega⟩
    x₀ ∈ transientSet 100 ∧ xAbs ∈ absorbingSet 100 ∧ 0 < sojournRate benchmarkRates x₀ ∧
      (svirsGenerator 100 benchmarkRates).IsMarkovGenerator ∧
      Fintype.card (SVIRSState 100) = 176851 ∧ Fintype.card (absorbingSet 100) = 101 :=
  ⟨by simp [mem_transientSet_iff], absorbingStateOfSusceptible_mem 100 ⟨50, by omega⟩,
    sojournRate_pos benchmarkRates (by omega) _,
    isMarkovGenerator_svirsGenerator 100 benchmarkRates,
    by rw [card_svirsState_eq_mul_div], by rw [card_absorbingSet]⟩

end Papers.arxiv_2410_14883
