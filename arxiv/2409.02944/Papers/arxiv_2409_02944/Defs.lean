module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Kiskinov, Milena Petkova, Andrey
   Zahariev, "Why and How the Definition of the Conformable Derivative in the Lower Terminal
   Should be Changed", arXiv:2409.02944 (v1), https://arxiv.org/abs/2409.02944. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Conformable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Definitions of Left-Sided Conformable Derivatives and Integrals

Formalizes the core definitions from Section 2 and Section 4 of Kiskinov, Petkova, and Zahariev
(`arXiv:2409.02944v1`):

* Interior left-sided conformable difference quotient and derivative at $t \in (a, \infty)$
  (`Definition 2.1`, Eq. (1)).
* Classical Khalil--Abdeljawad lower-terminal conformable derivative at $t = a$ via continuous
  prolongation $T_a^\alpha f(a) = \lim_{t \to a+} T_a^\alpha f(t)$ (`Definition 2.2`).
* Left-sided conformable improper integral
  $I_a^\alpha f(t) = \int_a^t (s - a)^{\alpha - 1} f(s)\,ds$
  (`Definition 2.3`, Eq. (2)).
* Modified lower-terminal conformable derivative at $t = a$ via the right first derivative
  $f'_+(a)$ (`Definition 4.1`).

## Main declarations

* `conformableDiffQuotAt`, `HasInteriorConformableDerivAt`, `InteriorConformableDifferentiableAt`,
  `interiorConformableDeriv`: interior conformable derivative at $t \in (a, \infty)$.
* `HasKhalilTerminalConformableDeriv`, `HasKhalilConformableDerivAt`,
  `KhalilConformableDifferentiableAt`, `KhalilConformableDifferentiableOn`,
  `khalilConformableDeriv`: classical conformable derivative on $[a, \infty)$.
* `HasConformableIntegral`, `ConformableIntegrableOn`, `conformableIntegral`:
  improper left-sided conformable integral on $(a, \infty)$.
* `HasNewTerminalConformableDeriv`, `HasNewConformableDerivAt`,
  `NewConformableDifferentiableAt`, `NewConformableDifferentiableOn`, `newConformableDeriv`:
  modified conformable derivative on $[a, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2409.02944v1`):
  * `Definition 2.1` (Eq. (1)): `conformableDiffQuotAt`,
    `HasInteriorConformableDerivAt`, `InteriorConformableDifferentiableAt`,
    `interiorConformableDeriv`.
  * `Definition 2.2`: `HasKhalilTerminalConformableDeriv`,
    `HasKhalilConformableDerivAt`, `KhalilConformableDifferentiableAt`,
    `KhalilConformableDifferentiableOn`, `khalilConformableDeriv`.
  * `Definition 2.3` (Eq. (2)): `HasConformableIntegral`,
    `ConformableIntegrableOn`, `conformableIntegral`.
  * `Definition 4.1`: `HasNewTerminalConformableDeriv`,
    `HasNewConformableDerivAt`, `NewConformableDifferentiableAt`,
    `NewConformableDifferentiableOn`, `newConformableDeriv`.
-/

@[expose] public section

open Filter Set MeasureTheory intervalIntegral
open scoped Topology

namespace Papers.arxiv_2409_02944

/-! ### 1. Interior Left-Sided Conformable Derivative (`Definition 2.1`) -/

section Interior

/-- The left-sided conformable difference quotient `(f (t + θ * (t - a) ^ (1 - α)) - f t) / θ`
of order `α` with lower terminal `a` at `t` with step `θ`. -/
noncomputable def conformableDiffQuotAt (a α : ℝ) (f : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  (f (t + θ * (t - a) ^ (1 - α)) - f t) / θ

/-- Definitional unfolding of `conformableDiffQuotAt`. -/
theorem conformableDiffQuotAt_def (a α : ℝ) (f : ℝ → ℝ) (t θ : ℝ) :
    conformableDiffQuotAt a α f t θ = (f (t + θ * (t - a) ^ (1 - α)) - f t) / θ := rfl

/-- Pointwise evaluation formula for `conformableDiffQuotAt`. -/
@[simp, grind =]
theorem conformableDiffQuotAt_apply (a α : ℝ) (f : ℝ → ℝ) (t θ : ℝ) :
    conformableDiffQuotAt a α f t θ = (f (t + θ * (t - a) ^ (1 - α)) - f t) / θ := rfl

/-- Translation invariance relating `conformableDiffQuotAt a α f t θ` to the zero-terminal
`conformableDiffQuot α (fun s ↦ f (a + s)) (t - a) θ`. -/
theorem conformableDiffQuotAt_eq_shift (a α : ℝ) (f : ℝ → ℝ) (t θ : ℝ) :
    conformableDiffQuotAt a α f t θ = conformableDiffQuot α (fun s ↦ f (a + s)) (t - a) θ := by
  rw [conformableDiffQuotAt_apply, conformableDiffQuot_real_apply]
  congr 2
  · congr 1
    ring
  · congr 1
    ring

/-- `f : ℝ → ℝ` has interior left-sided conformable derivative `f'` of order `α` with lower
terminal `a` at `t` if `conformableDiffQuotAt a α f t θ` tends to `f'` as `θ → 0` (`θ ≠ 0`). -/
def HasInteriorConformableDerivAt (a α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  Filter.Tendsto (conformableDiffQuotAt a α f t) (𝓝[≠] 0) (𝓝 f')

/-- Definitional characterization of `HasInteriorConformableDerivAt`. -/
theorem hasInteriorConformableDerivAt_def {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasInteriorConformableDerivAt a α f f' t ↔
      Filter.Tendsto (conformableDiffQuotAt a α f t) (𝓝[≠] 0) (𝓝 f') := Iff.rfl

/-- Translation equivalence between `HasInteriorConformableDerivAt a α f f' t` and
`HasConformableDerivAt α (fun s ↦ f (a + s)) f' (t - a)`. -/
theorem hasInteriorConformableDerivAt_iff_shift {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} :
    HasInteriorConformableDerivAt a α f f' t ↔
      HasConformableDerivAt α (fun s ↦ f (a + s)) f' (t - a) := by
  simp only [hasInteriorConformableDerivAt_def, hasConformableDerivAt_iff]
  refine ⟨fun h ↦ h.congr fun θ ↦ conformableDiffQuotAt_eq_shift a α f t θ,
    fun h ↦ h.congr fun θ ↦ (conformableDiffQuotAt_eq_shift a α f t θ).symm⟩

/-- Uniqueness of the interior conformable derivative at `t`. -/
theorem HasInteriorConformableDerivAt.unique {a α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasInteriorConformableDerivAt a α f f₁' t)
    (h₂ : HasInteriorConformableDerivAt a α f f₂' t) : f₁' = f₂' :=
  tendsto_nhds_unique h₁ h₂

/-- `f` is `α`-conformably differentiable at an interior point `t` with lower terminal `a`. -/
def InteriorConformableDifferentiableAt (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasInteriorConformableDerivAt a α f f' t

/-- Definitional characterization of `InteriorConformableDifferentiableAt`. -/
theorem interiorConformableDifferentiableAt_iff {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    InteriorConformableDifferentiableAt a α f t ↔
      ∃ f' : ℝ, HasInteriorConformableDerivAt a α f f' t := Iff.rfl

/-- Translation equivalence for `InteriorConformableDifferentiableAt`. -/
theorem interiorConformableDifferentiableAt_iff_shift {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} :
    InteriorConformableDifferentiableAt a α f t ↔
      ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) := by
  simp only [InteriorConformableDifferentiableAt, conformableDifferentiableAt_def,
    hasInteriorConformableDerivAt_iff_shift]

/-- Witness projection from `HasInteriorConformableDerivAt`. -/
theorem HasInteriorConformableDerivAt.interiorConformableDifferentiableAt {a α : ℝ} {f : ℝ → ℝ}
    {f' t : ℝ} (h : HasInteriorConformableDerivAt a α f f' t) :
    InteriorConformableDifferentiableAt a α f t :=
  ⟨f', h⟩

/-- The interior left-sided conformable derivative of order `α` with lower terminal `a` at `t`,
totalized to `0` when `f` is not `α`-conformably differentiable at `t`. -/
noncomputable def interiorConformableDeriv (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : InteriorConformableDifferentiableAt a α f t then h.choose else 0

/-- Unfolding formula for `interiorConformableDeriv`. -/
theorem interiorConformableDeriv_def (a α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (InteriorConformableDifferentiableAt a α f t)] :
    interiorConformableDeriv a α f t =
      if h : InteriorConformableDifferentiableAt a α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `interiorConformableDeriv a α f t` is a valid interior conformable derivative whenever
`InteriorConformableDifferentiableAt a α f t` holds. -/
theorem InteriorConformableDifferentiableAt.hasInteriorConformableDerivAt {a α : ℝ} {f : ℝ → ℝ}
    {t : ℝ} (h : InteriorConformableDifferentiableAt a α f t) :
    HasInteriorConformableDerivAt a α f (interiorConformableDeriv a α f t) t := by
  classical
  rw [interiorConformableDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any interior conformable derivative `f'` equals `interiorConformableDeriv a α f t`. -/
theorem HasInteriorConformableDerivAt.interiorConformableDeriv {a α : ℝ} {f : ℝ → ℝ}
    {f' t : ℝ} (h : HasInteriorConformableDerivAt a α f f' t) :
    interiorConformableDeriv a α f t = f' :=
  h.interiorConformableDifferentiableAt.hasInteriorConformableDerivAt.unique h

/-- Totalized fallback when `f` is not interior `α`-conformably differentiable at `t`. -/
theorem interiorConformableDeriv_zero_of_not_differentiableAt {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ InteriorConformableDifferentiableAt a α f t) :
    interiorConformableDeriv a α f t = 0 := by
  classical
  rw [interiorConformableDeriv_def, dite_eq_right h]

/-- Translation identity
`interiorConformableDeriv a α f t = conformableDeriv α (f (a + ·)) (t - a)`. -/
theorem interiorConformableDeriv_eq_shift (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    interiorConformableDeriv a α f t = conformableDeriv α (fun s ↦ f (a + s)) (t - a) := by
  by_cases h : InteriorConformableDifferentiableAt a α f t
  · have h' : ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) :=
      interiorConformableDifferentiableAt_iff_shift.mp h
    rw [h.hasInteriorConformableDerivAt.interiorConformableDeriv,
      (hasInteriorConformableDerivAt_iff_shift.mp
        h.hasInteriorConformableDerivAt).conformableDeriv]
  · have h' : ¬ ConformableDifferentiableAt α (fun s ↦ f (a + s)) (t - a) :=
      fun hc ↦ h (interiorConformableDifferentiableAt_iff_shift.mpr hc)
    rw [interiorConformableDeriv_zero_of_not_differentiableAt h,
      conformableDeriv_zero_of_not_conformableDifferentiableAt h']

end Interior

/-! ### 2. Classical Lower-Terminal Conformable Derivative (`Definition 2.2`) -/

section Khalil

/-- Classical Khalil--Abdeljawad lower-terminal condition at `a`: `f` is interior
`α`-differentiable on `(a, a + ε)` for some `ε > 0`, and `interiorConformableDeriv a α f t`
converges to `f'` as `t → a+`. -/
def HasKhalilTerminalConformableDeriv (a α : ℝ) (f : ℝ → ℝ) (f' : ℝ) : Prop :=
  (∃ ε > 0, ∀ t ∈ Set.Ioo a (a + ε), InteriorConformableDifferentiableAt a α f t) ∧
    Filter.Tendsto (interiorConformableDeriv a α f) (𝓝[>] a) (𝓝 f')

/-- Uniqueness of the classical lower-terminal conformable derivative. -/
theorem HasKhalilTerminalConformableDeriv.unique {a α : ℝ} {f : ℝ → ℝ} {f₁' f₂' : ℝ}
    (h₁ : HasKhalilTerminalConformableDeriv a α f f₁')
    (h₂ : HasKhalilTerminalConformableDeriv a α f f₂') : f₁' = f₂' :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Classical conformable derivative predicate on `[a, ∞)`: uses
`HasKhalilTerminalConformableDeriv` at `t = a` and `HasInteriorConformableDerivAt` for `t ≠ a`. -/
def HasKhalilConformableDerivAt (a α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  if t = a then HasKhalilTerminalConformableDeriv a α f f'
  else HasInteriorConformableDerivAt a α f f' t

/-- At `t = a`, `HasKhalilConformableDerivAt` reduces to `HasKhalilTerminalConformableDeriv`. -/
@[simp]
theorem hasKhalilConformableDerivAt_at_terminal {a α : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasKhalilConformableDerivAt a α f f' a ↔ HasKhalilTerminalConformableDeriv a α f f' := by
  simp [HasKhalilConformableDerivAt]

/-- For `t ≠ a`, `HasKhalilConformableDerivAt` reduces to `HasInteriorConformableDerivAt`. -/
@[simp]
theorem hasKhalilConformableDerivAt_of_ne {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : t ≠ a) :
    HasKhalilConformableDerivAt a α f f' t ↔ HasInteriorConformableDerivAt a α f f' t := by
  simp [HasKhalilConformableDerivAt, ht]

/-- Uniqueness of `HasKhalilConformableDerivAt`. -/
theorem HasKhalilConformableDerivAt.unique {a α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasKhalilConformableDerivAt a α f f₁' t)
    (h₂ : HasKhalilConformableDerivAt a α f f₂' t) : f₁' = f₂' := by
  by_cases ht : t = a
  · subst ht
    exact (hasKhalilConformableDerivAt_at_terminal.mp h₁).unique
      (hasKhalilConformableDerivAt_at_terminal.mp h₂)
  · exact ((hasKhalilConformableDerivAt_of_ne ht).mp h₁).unique
      ((hasKhalilConformableDerivAt_of_ne ht).mp h₂)

/-- Classical `α`-conformable differentiability at `t`. -/
def KhalilConformableDifferentiableAt (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasKhalilConformableDerivAt a α f f' t

/-- Classical `α`-conformable differentiability on a set `J`, corresponding to
$f \in C_a^\alpha(J, \mathbb{R})$. -/
def KhalilConformableDifferentiableOn (a α : ℝ) (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, KhalilConformableDifferentiableAt a α f t

/-- For `t ≠ a`, `KhalilConformableDifferentiableAt` coincides with
`InteriorConformableDifferentiableAt`. -/
@[simp]
theorem khalilConformableDifferentiableAt_of_ne {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    KhalilConformableDifferentiableAt a α f t ↔ InteriorConformableDifferentiableAt a α f t := by
  simp [KhalilConformableDifferentiableAt, InteriorConformableDifferentiableAt, ht]

/-- Classical Khalil--Abdeljawad conformable derivative operator on `[a, ∞)`, totalized to `0`
where `f` is not classically `α`-differentiable. -/
noncomputable def khalilConformableDeriv (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : KhalilConformableDifferentiableAt a α f t then h.choose else 0

/-- Unfolding formula for `khalilConformableDeriv`. -/
theorem khalilConformableDeriv_def (a α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (KhalilConformableDifferentiableAt a α f t)] :
    khalilConformableDeriv a α f t =
      if h : KhalilConformableDifferentiableAt a α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `khalilConformableDeriv a α f t` realizes `HasKhalilConformableDerivAt` when differentiable. -/
theorem KhalilConformableDifferentiableAt.hasKhalilConformableDerivAt {a α : ℝ} {f : ℝ → ℝ}
    {t : ℝ} (h : KhalilConformableDifferentiableAt a α f t) :
    HasKhalilConformableDerivAt a α f (khalilConformableDeriv a α f t) t := by
  classical
  rw [khalilConformableDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any classical conformable derivative `f'` equals `khalilConformableDeriv a α f t`. -/
theorem HasKhalilConformableDerivAt.khalilConformableDeriv {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasKhalilConformableDerivAt a α f f' t) : khalilConformableDeriv a α f t = f' :=
  (KhalilConformableDifferentiableAt.hasKhalilConformableDerivAt ⟨f', h⟩).unique h

/-- Totalized fallback when `f` is not classically `α`-conformably differentiable at `t`. -/
theorem khalilConformableDeriv_zero_of_not_differentiableAt {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ KhalilConformableDifferentiableAt a α f t) : khalilConformableDeriv a α f t = 0 := by
  classical
  rw [khalilConformableDeriv_def, dite_eq_right h]

/-- Away from the lower terminal (`t ≠ a`), `khalilConformableDeriv` coincides with
`interiorConformableDeriv`. -/
theorem khalilConformableDeriv_eq_interior {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    khalilConformableDeriv a α f t = interiorConformableDeriv a α f t := by
  by_cases h : InteriorConformableDifferentiableAt a α f t
  · exact ((hasKhalilConformableDerivAt_of_ne ht).mpr
      h.hasInteriorConformableDerivAt).khalilConformableDeriv
  · have h' : ¬ KhalilConformableDifferentiableAt a α f t :=
      fun hc ↦ h ((khalilConformableDifferentiableAt_of_ne ht).mp hc)
    rw [khalilConformableDeriv_zero_of_not_differentiableAt h',
      interiorConformableDeriv_zero_of_not_differentiableAt h]

end Khalil

/-! ### 3. Left-Sided Conformable Integral (`Definition 2.3`) -/

section Integral

/-- Improper left-sided conformable integral predicate: `s ↦ (s - a) ^ (α - 1) * f s` is
interval-integrable on `[u, t]` for every `u ∈ (a, t]` and its integral tends to `val` as
`u → a+`. -/
def HasConformableIntegral (a α : ℝ) (f : ℝ → ℝ) (val t : ℝ) : Prop :=
  (∀ u ∈ Set.Ioc a t,
    IntervalIntegrable (fun s ↦ (s - a) ^ (α - 1) * f s) MeasureTheory.volume u t) ∧
    Filter.Tendsto (fun u ↦ ∫ s in u..t, (s - a) ^ (α - 1) * f s) (𝓝[>] a) (𝓝 val)

/-- Uniqueness of the improper conformable integral value at `t`. -/
theorem HasConformableIntegral.unique {a α : ℝ} {f : ℝ → ℝ} {v₁ v₂ t : ℝ}
    (h₁ : HasConformableIntegral a α f v₁ t) (h₂ : HasConformableIntegral a α f v₂ t) :
    v₁ = v₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- Existence of the improper left-sided conformable integral of order `α` at `t`. -/
def ConformableIntegrableOn (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ val : ℝ, HasConformableIntegral a α f val t

/-- The left-sided conformable integral $I_a^\alpha f(t) = \int_a^t (s - a)^{\alpha - 1} f(s)\,ds$,
totalized to `0` when the improper integral does not exist. -/
noncomputable def conformableIntegral (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : ConformableIntegrableOn a α f t then h.choose else 0

/-- Unfolding formula for `conformableIntegral`. -/
theorem conformableIntegral_def (a α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (ConformableIntegrableOn a α f t)] :
    conformableIntegral a α f t = if h : ConformableIntegrableOn a α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `conformableIntegral a α f t` realizes `HasConformableIntegral` when integrable. -/
theorem ConformableIntegrableOn.hasConformableIntegral {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ConformableIntegrableOn a α f t) :
    HasConformableIntegral a α f (conformableIntegral a α f t) t := by
  classical
  rw [conformableIntegral_def, dite_eq_left h]
  exact h.choose_spec

/-- Any valid improper conformable integral value `val` equals `conformableIntegral a α f t`. -/
theorem HasConformableIntegral.conformableIntegral {a α : ℝ} {f : ℝ → ℝ} {val t : ℝ}
    (h : HasConformableIntegral a α f val t) : conformableIntegral a α f t = val :=
  (ConformableIntegrableOn.hasConformableIntegral ⟨val, h⟩).unique h

end Integral

/-! ### 4. Modified Lower-Terminal Conformable Derivative (`Definition 4.1`) -/

section ModifiedTerminal

/-- Proposed lower-terminal conformable derivative at `a` (`Definition 4.1`):
exists iff `f` has a right first derivative at `a`, taking value `f'_+(a)` when `α = 1` and `0`
when `α ≠ 1` (for `α ∈ (0, 1)`). -/
def HasNewTerminalConformableDeriv (a α : ℝ) (f : ℝ → ℝ) (f' : ℝ) : Prop :=
  DifferentiableWithinAt ℝ f (Set.Ici a) a ∧
    f' = if α = 1 then derivWithin f (Set.Ici a) a else 0

/-- Definitional characterization of `HasNewTerminalConformableDeriv`. -/
theorem hasNewTerminalConformableDeriv_iff {a α : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasNewTerminalConformableDeriv a α f f' ↔
      DifferentiableWithinAt ℝ f (Set.Ici a) a ∧
        f' = if α = 1 then derivWithin f (Set.Ici a) a else 0 := Iff.rfl

/-- Uniqueness of `HasNewTerminalConformableDeriv`. -/
theorem HasNewTerminalConformableDeriv.unique {a α : ℝ} {f : ℝ → ℝ} {f₁' f₂' : ℝ}
    (h₁ : HasNewTerminalConformableDeriv a α f f₁')
    (h₂ : HasNewTerminalConformableDeriv a α f f₂') : f₁' = f₂' :=
  h₁.2.trans h₂.2.symm

/-- Modified conformable derivative predicate on `[a, ∞)`: uses
`HasNewTerminalConformableDeriv` at `t = a` and `HasInteriorConformableDerivAt` for `t ≠ a`. -/
def HasNewConformableDerivAt (a α : ℝ) (f : ℝ → ℝ) (f' t : ℝ) : Prop :=
  if t = a then HasNewTerminalConformableDeriv a α f f'
  else HasInteriorConformableDerivAt a α f f' t

/-- At `t = a`, `HasNewConformableDerivAt` reduces to `HasNewTerminalConformableDeriv`. -/
@[simp]
theorem hasNewConformableDerivAt_at_terminal {a α : ℝ} {f : ℝ → ℝ} {f' : ℝ} :
    HasNewConformableDerivAt a α f f' a ↔ HasNewTerminalConformableDeriv a α f f' := by
  simp [HasNewConformableDerivAt]

/-- For `t ≠ a`, `HasNewConformableDerivAt` reduces to `HasInteriorConformableDerivAt`. -/
@[simp]
theorem hasNewConformableDerivAt_of_ne {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ} (ht : t ≠ a) :
    HasNewConformableDerivAt a α f f' t ↔ HasInteriorConformableDerivAt a α f f' t := by
  simp [HasNewConformableDerivAt, ht]

/-- Uniqueness of `HasNewConformableDerivAt`. -/
theorem HasNewConformableDerivAt.unique {a α : ℝ} {f : ℝ → ℝ} {f₁' f₂' t : ℝ}
    (h₁ : HasNewConformableDerivAt a α f f₁' t)
    (h₂ : HasNewConformableDerivAt a α f f₂' t) : f₁' = f₂' := by
  by_cases ht : t = a
  · subst ht
    exact (hasNewConformableDerivAt_at_terminal.mp h₁).unique
      (hasNewConformableDerivAt_at_terminal.mp h₂)
  · exact ((hasNewConformableDerivAt_of_ne ht).mp h₁).unique
      ((hasNewConformableDerivAt_of_ne ht).mp h₂)

/-- Modified `α`-conformable differentiability at `t`. -/
def NewConformableDifferentiableAt (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ f' : ℝ, HasNewConformableDerivAt a α f f' t

/-- Modified `α`-conformable differentiability on a set `J`, corresponding to
$f \in C_a^\alpha(J, \mathbb{R})$ under `Definition 4.1`. -/
def NewConformableDifferentiableOn (a α : ℝ) (f : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, NewConformableDifferentiableAt a α f t

/-- At `t = a`, `NewConformableDifferentiableAt` is equivalent to right differentiability at `a`.
-/
@[simp]
theorem newConformableDifferentiableAt_at_terminal {a α : ℝ} {f : ℝ → ℝ} :
    NewConformableDifferentiableAt a α f a ↔ DifferentiableWithinAt ℝ f (Set.Ici a) a := by
  simp [NewConformableDifferentiableAt, HasNewTerminalConformableDeriv]

/-- For `t ≠ a`, `NewConformableDifferentiableAt` coincides with
`InteriorConformableDifferentiableAt`. -/
@[simp]
theorem newConformableDifferentiableAt_of_ne {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    NewConformableDifferentiableAt a α f t ↔ InteriorConformableDifferentiableAt a α f t := by
  simp [NewConformableDifferentiableAt, InteriorConformableDifferentiableAt, ht]

/-- Modified conformable derivative operator on `[a, ∞)`, totalized to `0` where `f` is not
`α`-conformably differentiable. -/
noncomputable def newConformableDeriv (a α : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical exact if h : NewConformableDifferentiableAt a α f t then h.choose else 0

/-- Unfolding formula for `newConformableDeriv`. -/
theorem newConformableDeriv_def (a α : ℝ) (f : ℝ → ℝ) (t : ℝ)
    [Decidable (NewConformableDifferentiableAt a α f t)] :
    newConformableDeriv a α f t =
      if h : NewConformableDifferentiableAt a α f t then h.choose else 0 :=
  dite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `newConformableDeriv a α f t` realizes `HasNewConformableDerivAt` when differentiable. -/
theorem NewConformableDifferentiableAt.hasNewConformableDerivAt {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : NewConformableDifferentiableAt a α f t) :
    HasNewConformableDerivAt a α f (newConformableDeriv a α f t) t := by
  classical
  rw [newConformableDeriv_def, dite_eq_left h]
  exact h.choose_spec

/-- Any modified conformable derivative `f'` equals `newConformableDeriv a α f t`. -/
theorem HasNewConformableDerivAt.newConformableDeriv {a α : ℝ} {f : ℝ → ℝ} {f' t : ℝ}
    (h : HasNewConformableDerivAt a α f f' t) : newConformableDeriv a α f t = f' :=
  (NewConformableDifferentiableAt.hasNewConformableDerivAt ⟨f', h⟩).unique h

/-- Totalized fallback when `f` is not `α`-conformably differentiable at `t`. -/
theorem newConformableDeriv_zero_of_not_differentiableAt {a α : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (h : ¬ NewConformableDifferentiableAt a α f t) : newConformableDeriv a α f t = 0 := by
  classical
  rw [newConformableDeriv_def, dite_eq_right h]

/-- At the lower terminal `t = a`, `newConformableDeriv a 1 f a = derivWithin f (Set.Ici a) a`
(even when `f` is not right differentiable at $a$, since both totalize to `0`). -/
@[simp]
theorem newConformableDeriv_one_at_terminal (a : ℝ) (f : ℝ → ℝ) :
    newConformableDeriv a 1 f a = derivWithin f (Set.Ici a) a := by
  by_cases h : DifferentiableWithinAt ℝ f (Set.Ici a) a
  · have hn : NewConformableDifferentiableAt a 1 f a :=
      newConformableDifferentiableAt_at_terminal.mpr h
    have hd := hasNewConformableDerivAt_at_terminal.mp hn.hasNewConformableDerivAt
    simpa using hd.2
  · have hn : ¬ NewConformableDifferentiableAt a 1 f a :=
      fun hc ↦ h (newConformableDifferentiableAt_at_terminal.mp hc)
    rw [newConformableDeriv_zero_of_not_differentiableAt hn,
      derivWithin_zero_of_not_differentiableWithinAt h]

/-- At the lower terminal `t = a`, for `α ≠ 1`, `newConformableDeriv a α f a = 0`. -/
@[simp]
theorem newConformableDeriv_at_terminal_of_ne_one {a α : ℝ} (f : ℝ → ℝ) (hα : α ≠ 1) :
    newConformableDeriv a α f a = 0 := by
  by_cases h : DifferentiableWithinAt ℝ f (Set.Ici a) a
  · have hn : NewConformableDifferentiableAt a α f a :=
      newConformableDifferentiableAt_at_terminal.mpr h
    have hd := hasNewConformableDerivAt_at_terminal.mp hn.hasNewConformableDerivAt
    simpa [hα] using hd.2
  · have hn : ¬ NewConformableDifferentiableAt a α f a :=
      fun hc ↦ h (newConformableDifferentiableAt_at_terminal.mp hc)
    exact newConformableDeriv_zero_of_not_differentiableAt hn

/-- Away from the lower terminal (`t ≠ a`), `newConformableDeriv` coincides with
`interiorConformableDeriv`. -/
theorem newConformableDeriv_eq_interior {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    newConformableDeriv a α f t = interiorConformableDeriv a α f t := by
  by_cases h : InteriorConformableDifferentiableAt a α f t
  · exact ((hasNewConformableDerivAt_of_ne ht).mpr
      h.hasInteriorConformableDerivAt).newConformableDeriv
  · have h' : ¬ NewConformableDifferentiableAt a α f t :=
      fun hc ↦ h ((newConformableDifferentiableAt_of_ne ht).mp hc)
    rw [newConformableDeriv_zero_of_not_differentiableAt h',
      interiorConformableDeriv_zero_of_not_differentiableAt h]

/-- Away from the lower terminal (`t ≠ a`), `newConformableDeriv` and `khalilConformableDeriv`
coincide identically. -/
theorem newConformableDeriv_eq_khalil {a α : ℝ} {f : ℝ → ℝ} {t : ℝ} (ht : t ≠ a) :
    newConformableDeriv a α f t = khalilConformableDeriv a α f t := by
  rw [newConformableDeriv_eq_interior ht, khalilConformableDeriv_eq_interior ht]

end ModifiedTerminal

end Papers.arxiv_2409_02944
