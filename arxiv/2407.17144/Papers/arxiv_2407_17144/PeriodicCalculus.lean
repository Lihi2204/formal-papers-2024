module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Benson, Justin T. Webster, "Resonance
   and Periodic Solutions for Harmonic Oscillators with General Forcing", arXiv:2407.17144 (v1),
   https://arxiv.org/abs/2407.17144v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.Quasiperiodic
public import TauCeti.Analysis.Calculus.PeriodicDeriv

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Calculus of Periodic Functions, Minimal Periods, Commensurability, and Trigonometric Sums

Foundational infrastructure for periodic and piecewise-continuous forcing on `[0, ∞)` and `ℝ`
supporting the analysis of forced harmonic oscillators in `arXiv:2407.17144 (v1)`:
1. **Half-line and full-line periodicity and minimal periods**: `IsPeriodicOnIci`,
   `IsPosPeriodicOnIci`, `HasMinimalPeriod`, `HasMinimalPeriodOnIci`, `IsAePeriodicOnIci`,
   `HasAeMinimalPeriodOnIci`, right-continuity upgrades from almost-everywhere periodicity to
   pointwise periodicity on `[0, ∞)`, existence and uniqueness of minimal positive periods for
   non-constant continuous positively periodic functions, and minimal periods of scaled sinusoids.
2. **Multiples of minimal periods**: Euclidean-division proofs that every positive period (and every
   almost-everywhere period) on `[0, ∞)` or `ℝ` is a positive integer multiple of the minimal
   period.
3. **Commensurability and sums/products of continuous periodic functions**: `AreCommensurate`
   and the Mirotin–Mirotin / Mortola–Peirone criteria characterizing when non-trivial linear
   combinations or products of continuous periodic functions admit a positive period.
4. **Calculus of periodic functions, Dirichlet sums, and $L^2(0, T)$ orthogonality**: derivative and
   zero-mean antiderivative periodicity on `[0, ∞)`, shifted-window integral identities, closed-form
   Dirichlet sine and cosine sums with uniform bounds and rational-multiple vanishing, and
   $L^2(0, T)$ orthogonality of harmonic modes.

## Main declarations

All declarations live in `namespace Papers.arxiv_2407_17144`:

* `IsPeriodicOnIci`, `IsPosPeriodicOnIci`, `HasMinimalPeriod`, `HasMinimalPeriodOnIci`,
  `IsAePeriodicOnIci`, `HasAeMinimalPeriodOnIci`
* `isPeriodicOnIci_of_periodic`, `isPosPeriodicOnIci_of_isPosPeriodic`,
  `periodic_iff_isPeriodicOnIci`, `isPosPeriodic_iff_isPosPeriodicOnIci`,
  `hasMinimalPeriod_iff_hasMinimalPeriodOnIci`
* `IsPeriodicOnIci.iff_isAePeriodicOnIci_of_rightContinuous`,
  `HasMinimalPeriodOnIci.hasAeMinimalPeriodOnIci_of_rightContinuous`,
  `existsUnique_hasMinimalPeriod_of_continuous`
* `HasMinimalPeriodOnIci.exists_pos_nat_mul_eq`, `HasMinimalPeriod.exists_pos_nat_mul_eq`,
  `HasAeMinimalPeriodOnIci.exists_pos_nat_mul_eq`
* `AreCommensurate`, `areCommensurate_iff_exists_pos_nat_mul`,
  `areCommensurate_iff_not_irrational_div`
* `HasMinimalPeriod.isPosPeriodic_linear_combination_iff`,
  `HasMinimalPeriod.isPosPeriodicOnIci_linear_combination_iff`,
  `HasMinimalPeriod.isPosPeriodic_mul_iff`,
  `HasMinimalPeriod.isPosPeriodicOnIci_mul_iff`
* `IsPeriodicOnIci.derivWithin_Ici`, `periodic_derivWithin_of_differentiableAt`,
  `IsPeriodicOnIci.antideriv_isPeriodicOnIci`, `periodic_antideriv_of_periodic`,
  `IsPeriodicOnIci.intervalIntegral_add_eq`, `IsPeriodicOnIci.intervalIntegral_nat_mul_eq`
* `sum_range_sin_mul`, `sum_range_cos_mul`, `abs_sum_range_sin_two_pi_mul_le`,
  `abs_sum_range_cos_two_pi_mul_le`, `sum_range_sin_two_pi_div_mul_eq_zero`,
  `sum_range_cos_two_pi_div_mul_eq_zero`, `sum_range_sin_two_pi_div_mul_eq_zero_of_coprime`,
  `sum_range_cos_two_pi_div_mul_eq_zero_of_coprime`
* `integral_cos_two_pi_div_mul_cos_eq_zero`, `integral_sin_two_pi_div_mul_sin_eq_zero`,
  `integral_sin_two_pi_div_mul_cos_eq_zero`, `integral_exp_two_pi_I_div_mul_conj_eq_zero`,
  `hasMinimalPeriod_sin_mul`, `hasMinimalPeriod_cos_mul`

## Source correspondence

Correspondence with Benson & Webster, *Resonance and Periodic Solutions for Harmonic Oscillators
with General Forcing*, `arXiv:2407.17144 (v1)`:

* Section 2.1: `AreCommensurate`,
  `HasMinimalPeriod.isPosPeriodic_linear_combination_iff`,
  `HasMinimalPeriod.isPosPeriodicOnIci_linear_combination_iff`,
  `HasMinimalPeriod.isPosPeriodic_mul_iff`,
  `HasMinimalPeriod.isPosPeriodicOnIci_mul_iff`.
* Section 3.1 (eigenfunction orthogonality on $L^2(0, T)$):
  `integral_cos_two_pi_div_mul_cos_eq_zero`,
  `integral_sin_two_pi_div_mul_sin_eq_zero`,
  `integral_sin_two_pi_div_mul_cos_eq_zero`,
  `integral_exp_two_pi_I_div_mul_conj_eq_zero`.
* Section 5.1 (derivative periodicity on `[0, ∞)`): `IsPeriodicOnIci.derivWithin_Ici`,
  `periodic_derivWithin_of_differentiableAt`.
* Section 5.1: `IsPeriodicOnIci.antideriv_isPeriodicOnIci`,
  `IsPeriodicOnIci.antideriv_zero_isPeriodicOnIci`,
  `periodic_antideriv_of_periodic`.
* Section 5.1: `HasMinimalPeriodOnIci.exists_pos_nat_mul_eq`,
  `HasMinimalPeriod.exists_pos_nat_mul_eq`,
  `HasAeMinimalPeriodOnIci.exists_pos_nat_mul_eq`.
* Section 5.1: `sum_range_sin_mul`, `sum_range_cos_mul`,
  `abs_sum_range_sin_two_pi_mul_le`, `abs_sum_range_cos_two_pi_mul_le`,
  `sum_range_sin_two_pi_div_mul_eq_zero`, `sum_range_cos_two_pi_div_mul_eq_zero`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_17144
public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: Periodicity and minimal positive periods on `ℝ` and `[0, ∞)` -/

/-- A map `f : ℝ → α` is periodic with period `T` on the half-line `[0, ∞)` if `f (t + T) = f t`
for every `t ≥ 0`. -/
@[nolint defsWithUnderscore]
def IsPeriodicOnIci {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → f (t + T) = f t

lemma isPeriodicOnIci_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    IsPeriodicOnIci f T = ∀ t : ℝ, 0 ≤ t → f (t + T) = f t := by
  unfold IsPeriodicOnIci; rfl

@[grind =]
lemma isPeriodicOnIci_iff {α : Type*} {f : ℝ → α} {T : ℝ} :
    IsPeriodicOnIci f T ↔ ∀ t : ℝ, 0 ≤ t → f (t + T) = f t := Iff.rfl

@[simp]
lemma isPeriodicOnIci_zero {α : Type*} (f : ℝ → α) : IsPeriodicOnIci f 0 := fun t _ ↦ by
  rw [add_zero]

@[simp]
lemma isPeriodicOnIci_const {α : Type*} (c : α) (T : ℝ) :
    IsPeriodicOnIci (fun _ : ℝ ↦ c) T := fun _ _ ↦ rfl

/-- Full-line periodicity `Function.Periodic f T` implies half-line periodicity on `[0, ∞)`. -/
theorem isPeriodicOnIci_of_periodic {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : Function.Periodic f T) : IsPeriodicOnIci f T := fun t _ ↦ hf t

theorem IsPeriodicOnIci.congr {α : Type*} {f g : ℝ → α} {T : ℝ} (hT : 0 ≤ T)
    (hfg : ∀ t : ℝ, 0 ≤ t → f t = g t) (hf : IsPeriodicOnIci f T) :
    IsPeriodicOnIci g T := fun t ht ↦ by
  rw [← hfg (t + T) (add_nonneg ht hT), ← hfg t ht, hf t ht]

theorem IsPeriodicOnIci.comp {α β : Type*} {f : ℝ → α} {T : ℝ} (hf : IsPeriodicOnIci f T)
    (g : α → β) : IsPeriodicOnIci (fun t ↦ g (f t)) T := fun t ht ↦ congrArg g (hf t ht)

theorem IsPeriodicOnIci.add_period {α : Type*} {f : ℝ → α} {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (hf₁ : IsPeriodicOnIci f T₁) (hf₂ : IsPeriodicOnIci f T₂) :
    IsPeriodicOnIci f (T₁ + T₂) := fun t ht ↦ by
  rw [← add_assoc, hf₂ (t + T₁) (add_nonneg ht hT₁), hf₁ t ht]

/-- Iterating a nonnegative half-line period `T ≥ 0` yields `f (t + n * T) = f t` for all `n : ℕ`
and `t ≥ 0`. -/
theorem IsPeriodicOnIci.nat_mul {α : Type*} {f : ℝ → α} {T : ℝ} (hf : IsPeriodicOnIci f T)
    (hT : 0 ≤ T) (n : ℕ) : IsPeriodicOnIci f ((n : ℝ) * T) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro t ht
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
      hf (t + (n : ℝ) * T) (add_nonneg ht (mul_nonneg (Nat.cast_nonneg n) hT)), ih t ht]

theorem IsPeriodicOnIci.nat_mul_eq {α : Type*} {f : ℝ → α} {T : ℝ} (hf : IsPeriodicOnIci f T)
    (hT : 0 ≤ T) (n : ℕ) : f ((n : ℝ) * T) = f 0 := by
  simpa using hf.nat_mul hT n 0 le_rfl

theorem IsPeriodicOnIci.add {α : Type*} [Add α] {f g : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) (hg : IsPeriodicOnIci g T) :
    IsPeriodicOnIci (fun t ↦ f t + g t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht, hg t ht]

theorem IsPeriodicOnIci.sub {α : Type*} [Sub α] {f g : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) (hg : IsPeriodicOnIci g T) :
    IsPeriodicOnIci (fun t ↦ f t - g t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht, hg t ht]

theorem IsPeriodicOnIci.neg {α : Type*} [Neg α] {f : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) :
    IsPeriodicOnIci (fun t ↦ -f t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht]

theorem IsPeriodicOnIci.mul {α : Type*} [Mul α] {f g : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) (hg : IsPeriodicOnIci g T) :
    IsPeriodicOnIci (fun t ↦ f t * g t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht, hg t ht]

theorem IsPeriodicOnIci.smul {α β : Type*} [SMul β α] {f : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) (c : β) :
    IsPeriodicOnIci (fun t ↦ c • f t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht]

theorem IsPeriodicOnIci.const_mul {α : Type*} [Mul α] {f : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) (c : α) :
    IsPeriodicOnIci (fun t ↦ c * f t) T := fun t ht ↦ by
  dsimp only; rw [hf t ht]

/-- A map `f : ℝ → α` is positively periodic on `[0, ∞)` if it admits some period `T > 0` on
`[0, ∞)`. -/
@[nolint defsWithUnderscore]
def IsPosPeriodicOnIci {α : Type*} (f : ℝ → α) : Prop :=
  ∃ T : ℝ, 0 < T ∧ IsPeriodicOnIci f T

lemma isPosPeriodicOnIci_def {α : Type*} (f : ℝ → α) :
    IsPosPeriodicOnIci f = ∃ T : ℝ, 0 < T ∧ IsPeriodicOnIci f T := by
  unfold IsPosPeriodicOnIci; rfl

@[grind =]
lemma isPosPeriodicOnIci_iff {α : Type*} {f : ℝ → α} :
    IsPosPeriodicOnIci f ↔ ∃ T : ℝ, 0 < T ∧ IsPeriodicOnIci f T := Iff.rfl

theorem IsPeriodicOnIci.isPosPeriodicOnIci {α : Type*} {f : ℝ → α} {T : ℝ} (hT : 0 < T)
    (hf : IsPeriodicOnIci f T) : IsPosPeriodicOnIci f := ⟨T, hT, hf⟩

/-- Positive periodicity on `ℝ` implies positive periodicity on `[0, ∞)`. -/
theorem isPosPeriodicOnIci_of_isPosPeriodic {f : ℝ → ℝ} (hf : Function.IsPosPeriodic f) :
    IsPosPeriodicOnIci f := by
  rw [Function.isPosPeriodic_iff] at hf
  obtain ⟨P, hP, hfP⟩ := hf
  exact ⟨P, hP, isPeriodicOnIci_of_periodic hfP⟩

/-- If `f` already has a strictly positive full-line period `T₀ > 0`, then for any `S : ℝ`,
full-line periodicity with period `S` is equivalent to half-line periodicity on `[0, ∞)`. -/
theorem periodic_iff_isPeriodicOnIci {α : Type*} {f : ℝ → α} {T₀ S : ℝ}
    (hf₀ : Function.Periodic f T₀) (hT₀ : 0 < T₀) :
    Function.Periodic f S ↔ IsPeriodicOnIci f S := by
  refine ⟨isPeriodicOnIci_of_periodic, fun h x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-x / T₀)
  have hx : 0 ≤ x + (n : ℝ) * T₀ := by
    have := (div_le_iff₀ hT₀).mp hn
    linarith
  calc f (x + S) = f (x + S + (n : ℝ) * T₀) := (hf₀.nat_mul n (x + S)).symm
    _ = f ((x + (n : ℝ) * T₀) + S) := by ring_nf
    _ = f (x + (n : ℝ) * T₀) := h _ hx
    _ = f x := hf₀.nat_mul n x

/-- If `f : ℝ → ℝ` has a full-line period `T₀ > 0`, then `Function.IsPosPeriodic f` is equivalent
to `IsPosPeriodicOnIci f`. -/
theorem isPosPeriodic_iff_isPosPeriodicOnIci {f : ℝ → ℝ} {T₀ : ℝ}
    (hf₀ : Function.Periodic f T₀) (hT₀ : 0 < T₀) :
    Function.IsPosPeriodic f ↔ IsPosPeriodicOnIci f :=
  ⟨isPosPeriodicOnIci_of_isPosPeriodic, fun ⟨S, hS, hS_per⟩ ↦
    ((periodic_iff_isPeriodicOnIci (S := S) hf₀ hT₀).mpr hS_per).isPosPeriodic hS⟩

/-- `HasMinimalPeriod f T` means `T > 0` is a period of `f` on `ℝ` and no `0 < S < T` is a period
of `f` on `ℝ`. -/
@[nolint defsWithUnderscore]
def HasMinimalPeriod {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  0 < T ∧ Function.Periodic f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ Function.Periodic f S

lemma hasMinimalPeriod_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    HasMinimalPeriod f T =
      (0 < T ∧ Function.Periodic f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ Function.Periodic f S) := by
  unfold HasMinimalPeriod; rfl

@[grind =]
lemma hasMinimalPeriod_iff {α : Type*} {f : ℝ → α} {T : ℝ} :
    HasMinimalPeriod f T ↔
      0 < T ∧ Function.Periodic f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ Function.Periodic f S :=
  Iff.rfl

lemma HasMinimalPeriod.pos {α : Type*} {f : ℝ → α} {T : ℝ} (h : HasMinimalPeriod f T) : 0 < T :=
  h.1

lemma HasMinimalPeriod.periodic {α : Type*} {f : ℝ → α} {T : ℝ} (h : HasMinimalPeriod f T) :
    Function.Periodic f T := h.2.1

lemma HasMinimalPeriod.not_periodic_of_lt {α : Type*} {f : ℝ → α} {T S : ℝ}
    (h : HasMinimalPeriod f T) (hS₀ : 0 < S) (hST : S < T) : ¬ Function.Periodic f S :=
  h.2.2 S hS₀ hST

lemma HasMinimalPeriod.le_of_periodic {α : Type*} {f : ℝ → α} {T S : ℝ}
    (h : HasMinimalPeriod f T) (hS₀ : 0 < S) (hS : Function.Periodic f S) : T ≤ S := by
  by_contra hlt
  exact h.not_periodic_of_lt hS₀ (lt_of_not_ge hlt) hS

/-- Uniqueness of the minimal positive period on `ℝ`. -/
theorem HasMinimalPeriod.unique {α : Type*} {f : ℝ → α} {T₁ T₂ : ℝ}
    (h₁ : HasMinimalPeriod f T₁) (h₂ : HasMinimalPeriod f T₂) : T₁ = T₂ :=
  le_antisymm (h₁.le_of_periodic h₂.pos h₂.periodic) (h₂.le_of_periodic h₁.pos h₁.periodic)

/-- Any function admitting a minimal positive period on `ℝ` is non-constant. -/
theorem HasMinimalPeriod.exists_ne {α : Type*} {f : ℝ → α} {T : ℝ} (h : HasMinimalPeriod f T) :
    ∃ x y : ℝ, f x ≠ f y := by
  by_contra hconst
  push Not at hconst
  exact h.not_periodic_of_lt (half_pos h.pos) (half_lt_self h.pos) fun x ↦ hconst (x + T / 2) x

/-- Scaling time by `c > 0` divides the minimal positive period by `c`. -/
theorem HasMinimalPeriod.comp_mul_left {α : Type*} {f : ℝ → α} {T c : ℝ}
    (hf : HasMinimalPeriod f T) (hc : 0 < c) :
    HasMinimalPeriod (fun t ↦ f (c * t)) (T / c) := by
  refine ⟨div_pos hf.pos hc, fun t ↦ ?_, fun S hS₀ hST hper ↦ ?_⟩
  · dsimp only
    rw [mul_add, mul_div_cancel₀ _ hc.ne', hf.periodic (c * t)]
  · have hlt : c * S < T := (lt_div_iff₀' hc).mp hST
    refine hf.not_periodic_of_lt (mul_pos hc hS₀) hlt fun u ↦ ?_
    have h1 : f (c * (u / c + S)) = f (c * (u / c)) := hper (u / c)
    rwa [mul_add, mul_div_cancel₀ _ hc.ne'] at h1

/-- `HasMinimalPeriodOnIci f T` means `T > 0` is a period of `f` on `[0, ∞)` and no `0 < S < T` is
a period of `f` on `[0, ∞)`. -/
@[nolint defsWithUnderscore]
def HasMinimalPeriodOnIci {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsPeriodicOnIci f S

lemma hasMinimalPeriodOnIci_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    HasMinimalPeriodOnIci f T =
      (0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsPeriodicOnIci f S) := by
  unfold HasMinimalPeriodOnIci; rfl

@[grind =]
lemma hasMinimalPeriodOnIci_iff {α : Type*} {f : ℝ → α} {T : ℝ} :
    HasMinimalPeriodOnIci f T ↔
      0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsPeriodicOnIci f S := Iff.rfl

lemma HasMinimalPeriodOnIci.pos {α : Type*} {f : ℝ → α} {T : ℝ}
    (h : HasMinimalPeriodOnIci f T) : 0 < T := h.1

lemma HasMinimalPeriodOnIci.isPeriodicOnIci {α : Type*} {f : ℝ → α} {T : ℝ}
    (h : HasMinimalPeriodOnIci f T) : IsPeriodicOnIci f T := h.2.1

lemma HasMinimalPeriodOnIci.not_isPeriodicOnIci_of_lt {α : Type*} {f : ℝ → α} {T S : ℝ}
    (h : HasMinimalPeriodOnIci f T) (hS₀ : 0 < S) (hST : S < T) : ¬ IsPeriodicOnIci f S :=
  h.2.2 S hS₀ hST

lemma HasMinimalPeriodOnIci.le_of_isPeriodicOnIci {α : Type*} {f : ℝ → α} {T S : ℝ}
    (h : HasMinimalPeriodOnIci f T) (hS₀ : 0 < S) (hS : IsPeriodicOnIci f S) : T ≤ S := by
  by_contra hlt
  exact h.not_isPeriodicOnIci_of_lt hS₀ (lt_of_not_ge hlt) hS

/-- Uniqueness of the minimal positive period on `[0, ∞)`. -/
theorem HasMinimalPeriodOnIci.unique {α : Type*} {f : ℝ → α} {T₁ T₂ : ℝ}
    (h₁ : HasMinimalPeriodOnIci f T₁) (h₂ : HasMinimalPeriodOnIci f T₂) : T₁ = T₂ :=
  le_antisymm (h₁.le_of_isPeriodicOnIci h₂.pos h₂.isPeriodicOnIci)
    (h₂.le_of_isPeriodicOnIci h₁.pos h₁.isPeriodicOnIci)

/-- Any function admitting a minimal positive period on `[0, ∞)` is non-constant on `[0, ∞)`. -/
theorem HasMinimalPeriodOnIci.exists_ne_on_Ici {α : Type*} {f : ℝ → α} {T : ℝ}
    (h : HasMinimalPeriodOnIci f T) :
    ∃ x ≥ 0, ∃ y ≥ 0, f x ≠ f y := by
  by_contra hconst
  push Not at hconst
  exact h.not_isPeriodicOnIci_of_lt (half_pos h.pos) (half_lt_self h.pos) fun t ht ↦
    hconst (t + T / 2) (by linarith [h.pos]) t ht

/-- For a full-line `T`-periodic function with `T > 0`, `T` is the minimal period on `ℝ` if and
only if `T` is the minimal period on `[0, ∞)`. -/
theorem hasMinimalPeriod_iff_hasMinimalPeriodOnIci {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : Function.Periodic f T) (hT : 0 < T) :
    HasMinimalPeriod f T ↔ HasMinimalPeriodOnIci f T := by
  simp only [hasMinimalPeriod_iff, hasMinimalPeriodOnIci_iff, hT, hf,
    isPeriodicOnIci_of_periodic hf, true_and]
  refine forall_congr' fun S ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ not_congr ?_
  exact periodic_iff_isPeriodicOnIci (S := S) hf hT

theorem HasMinimalPeriod.hasMinimalPeriodOnIci {α : Type*} {f : ℝ → α} {T : ℝ}
    (h : HasMinimalPeriod f T) : HasMinimalPeriodOnIci f T :=
  (hasMinimalPeriod_iff_hasMinimalPeriodOnIci h.periodic h.pos).mp h

/-- `IsAePeriodicOnIci f T` means `f (t + T) = f t` for Lebesgue-almost-every `t ∈ [0, ∞)`. -/
@[nolint defsWithUnderscore]
def IsAePeriodicOnIci {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), f (t + T) = f t

lemma isAePeriodicOnIci_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    IsAePeriodicOnIci f T = ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), f (t + T) = f t := by
  unfold IsAePeriodicOnIci; rfl

@[grind =]
lemma isAePeriodicOnIci_iff {α : Type*} {f : ℝ → α} {T : ℝ} :
    IsAePeriodicOnIci f T ↔ ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), f (t + T) = f t := Iff.rfl

theorem IsPeriodicOnIci.isAePeriodicOnIci {α : Type*} {f : ℝ → α} {T : ℝ}
    (hf : IsPeriodicOnIci f T) : IsAePeriodicOnIci f T := by
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht using hf t ht

/-- `HasAeMinimalPeriodOnIci f T` means `T > 0` is a pointwise period of `f` on `[0, ∞)` and no
`0 < S < T` is even an almost-everywhere period of `f` on `[0, ∞)`. -/
@[nolint defsWithUnderscore]
def HasAeMinimalPeriodOnIci {α : Type*} (f : ℝ → α) (T : ℝ) : Prop :=
  0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsAePeriodicOnIci f S

lemma hasAeMinimalPeriodOnIci_def {α : Type*} (f : ℝ → α) (T : ℝ) :
    HasAeMinimalPeriodOnIci f T =
      (0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsAePeriodicOnIci f S) := by
  unfold HasAeMinimalPeriodOnIci; rfl

@[grind =]
lemma hasAeMinimalPeriodOnIci_iff {α : Type*} {f : ℝ → α} {T : ℝ} :
    HasAeMinimalPeriodOnIci f T ↔
      0 < T ∧ IsPeriodicOnIci f T ∧ ∀ S : ℝ, 0 < S → S < T → ¬ IsAePeriodicOnIci f S := Iff.rfl

theorem HasAeMinimalPeriodOnIci.hasMinimalPeriodOnIci {α : Type*} {f : ℝ → α} {T : ℝ}
    (h : HasAeMinimalPeriodOnIci f T) : HasMinimalPeriodOnIci f T :=
  ⟨h.1, h.2.1, fun S hS₀ hST hper ↦ h.2.2 S hS₀ hST hper.isAePeriodicOnIci⟩

/-- **Right-continuity upgrade on `[0, ∞)`**: if `f` is right-continuous at every `t ≥ 0` into a
Hausdorff space and `S ≥ 0`, then almost-everywhere periodicity on `[0, ∞)` is equivalent to
pointwise periodicity on `[0, ∞)`. -/
theorem IsPeriodicOnIci.iff_isAePeriodicOnIci_of_rightContinuous {α : Type*}
    [TopologicalSpace α] [T2Space α] {f : ℝ → α}
    (hrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ici t) t) {S : ℝ} (hS : 0 ≤ S) :
    IsAePeriodicOnIci f S ↔ IsPeriodicOnIci f S := by
  refine ⟨fun hae t₀ ht₀ ↦ ?_, IsPeriodicOnIci.isAePeriodicOnIci⟩
  rw [isAePeriodicOnIci_iff, ae_restrict_iff' measurableSet_Ici] at hae
  have hex : ∀ k : ℕ, ∃ u ∈ Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1)), f (u + S) = f u := fun k ↦ by
    have hvol : volume (Ioo t₀ (t₀ + 1 / ((k : ℝ) + 1))) ≠ 0 := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    by_contra! hbad
    refine hvol (measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hae))
    intro hgood
    exact hbad u hu (hgood (ht₀.trans hu.1.le))
  classical
  choose u hu_mem hu_eq using hex
  have hu_lim : Tendsto u atTop (𝓝 t₀) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun k ↦ (hu_mem k).1.le) (fun k ↦ (hu_mem k).2.le)
  have hu_Ici : Tendsto u atTop (𝓝[Ici t₀] t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
      (Eventually.of_forall fun k ↦ (hu_mem k).1.le)
  have huS_Ici : Tendsto (fun k ↦ u k + S) atTop (𝓝[Ici (t₀ + S)] (t₀ + S)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu_lim.add_const S)
      (Eventually.of_forall fun k ↦ add_le_add_left (hu_mem k).1.le S)
  exact tendsto_nhds_unique ((hrc (t₀ + S) (add_nonneg ht₀ hS)).tendsto.comp huS_Ici)
    (((hrc t₀ ht₀).tendsto.comp hu_Ici).congr fun k ↦ (hu_eq k).symm)

/-- **Right-continuity upgrade for minimal periods on `[0, ∞)`**: if `f` is right-continuous at
every `t ≥ 0` into a Hausdorff space, then `HasMinimalPeriodOnIci f T` upgrades to
`HasAeMinimalPeriodOnIci f T`. -/
theorem HasMinimalPeriodOnIci.hasAeMinimalPeriodOnIci_of_rightContinuous {α : Type*}
    [TopologicalSpace α] [T2Space α] {f : ℝ → α} {T : ℝ}
    (hf : HasMinimalPeriodOnIci f T)
    (hrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Ici t) t) :
    HasAeMinimalPeriodOnIci f T :=
  ⟨hf.pos, hf.isPeriodicOnIci, fun S hS₀ hST hae ↦
    hf.not_isPeriodicOnIci_of_lt (S := S) hS₀ hST
      ((IsPeriodicOnIci.iff_isAePeriodicOnIci_of_rightContinuous hrc hS₀.le).mp hae)⟩

/-- **Existence and uniqueness of minimal positive period**: every non-constant continuous
positively periodic real function `f : ℝ → ℝ` admits a unique minimal positive period. -/
theorem existsUnique_hasMinimalPeriod_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.IsPosPeriodic f) (hnc : ∃ x y : ℝ, f x ≠ f y) :
    ∃! T : ℝ, HasMinimalPeriod f T := by
  let S : Set ℝ := {P : ℝ | 0 < P ∧ Function.Periodic f P}
  have hne : S.Nonempty := by rwa [Function.isPosPeriodic_iff] at hper
  have hbdd : BddBelow S := ⟨0, fun P hP ↦ hP.1.le⟩
  let T : ℝ := sInf S
  have happrox : ∀ k : ℕ, ∃ P ∈ S, P < T + 1 / ((k : ℝ) + 1) := fun k ↦
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right T (by positivity))
  classical
  choose P hP_mem hP_lt using happrox
  have hP_lim : Tendsto P atTop (𝓝 T) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun k ↦ csInf_le hbdd (hP_mem k)) (fun k ↦ (hP_lt k).le)
  have hT_per : Function.Periodic f T := fun x ↦
    tendsto_nhds_unique (hf.continuousAt.tendsto.comp (tendsto_const_nhds.add hP_lim))
      (tendsto_const_nhds.congr fun k ↦ ((hP_mem k).2 x).symm)
  have hT_nonneg : 0 ≤ T := Real.sInf_nonneg fun x hx ↦ hx.1.le
  have hT_pos : 0 < T := by
    refine lt_of_le_of_ne hT_nonneg fun h0 ↦ ?_
    obtain ⟨x₁, x₂, hx₁₂⟩ := hnc
    have hconst : ∀ x : ℝ, f x = f 0 := fun x ↦ by
      let r : ℕ → ℝ := fun k ↦ x - (⌊x / P k⌋ : ℝ) * P k
      have hr_nonneg : ∀ k : ℕ, 0 ≤ r k := fun k ↦ by
        have := (le_div_iff₀ (hP_mem k).1).mp (Int.floor_le (x / P k))
        dsimp [r]; linarith
      have hr_le : ∀ k : ℕ, r k ≤ P k := fun k ↦ by
        have := (div_lt_iff₀ (hP_mem k).1).mp (Int.lt_floor_add_one (x / P k))
        dsimp [r]; linarith
      have hr_lim : Tendsto r atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h0 ▸ hP_lim) hr_nonneg hr_le
      exact tendsto_nhds_unique
        (tendsto_const_nhds.congr fun k ↦ (((hP_mem k).2.sub_int_mul_eq ⌊x / P k⌋).symm))
        (hf.continuousAt.tendsto.comp hr_lim)
    exact hx₁₂ ((hconst x₁).trans (hconst x₂).symm)
  have hmin : HasMinimalPeriod f T :=
    ⟨hT_pos, hT_per, fun Q hQ₀ hQT hQ_per ↦ not_le_of_gt hQT (csInf_le hbdd ⟨hQ₀, hQ_per⟩)⟩
  exact ⟨T, hmin, fun T' hT' ↦ hT'.unique hmin⟩

/-- `Real.cos` has minimal positive period `2 * π`. -/
theorem hasMinimalPeriod_cos : HasMinimalPeriod Real.cos (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, Real.cos_periodic, fun S hS₀ hST hper ↦ ?_⟩
  have h1 : Real.cos S = 1 := by simpa using hper 0
  linarith [(Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hST).mp h1]

/-- `Real.sin` has minimal positive period `2 * π`. -/
theorem hasMinimalPeriod_sin : HasMinimalPeriod Real.sin (2 * Real.pi) := by
  refine ⟨Real.two_pi_pos, Real.sin_periodic, fun S hS₀ hST hper ↦ ?_⟩
  have hcos : Function.Periodic Real.cos S := by simpa [Real.deriv_sin] using hper.deriv
  exact hasMinimalPeriod_cos.not_periodic_of_lt (S := S) hS₀ hST hcos

/-- For `ω > 0`, `t ↦ Real.sin (ω * t)` has minimal positive period `2 * π / ω`. -/
theorem hasMinimalPeriod_sin_mul {ω : ℝ} (hω : 0 < ω) :
    HasMinimalPeriod (fun t ↦ Real.sin (ω * t)) (2 * Real.pi / ω) :=
  hasMinimalPeriod_sin.comp_mul_left hω

/-- For `ω > 0`, `t ↦ Real.cos (ω * t)` has minimal positive period `2 * π / ω`. -/
theorem hasMinimalPeriod_cos_mul {ω : ℝ} (hω : 0 < ω) :
    HasMinimalPeriod (fun t ↦ Real.cos (ω * t)) (2 * Real.pi / ω) :=
  hasMinimalPeriod_cos.comp_mul_left hω

/-! ### Section 2: Positive periods as natural multiples of the minimal period -/

/-- Every positive period `T₁ > 0` on `[0, ∞)` of a function with minimal half-line period `T₀` is
a positive natural multiple of `T₀`. -/
theorem HasMinimalPeriodOnIci.exists_pos_nat_mul_eq {α : Type*} {g : ℝ → α} {T₀ T₁ : ℝ}
    (hg : HasMinimalPeriodOnIci g T₀) (hT₁ : 0 < T₁) (hper : IsPeriodicOnIci g T₁) :
    ∃ n : ℕ, 0 < n ∧ T₁ = (n : ℝ) * T₀ := by
  have hle : T₀ ≤ T₁ := hg.le_of_isPeriodicOnIci hT₁ hper
  let n : ℕ := ⌊T₁ / T₀⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr ((one_le_div hg.pos).mpr hle)
  let r : ℝ := T₁ - (n : ℝ) * T₀
  have hr_nonneg : 0 ≤ r := by
    have := (le_div_iff₀ hg.pos).mp (Nat.floor_le (div_nonneg hT₁.le hg.pos.le))
    dsimp [r]; linarith
  have hr_lt : r < T₀ := by
    have := (div_lt_iff₀ hg.pos).mp (Nat.lt_floor_add_one (T₁ / T₀))
    dsimp [r]; linarith
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · exact ⟨n, hn_pos, by dsimp [r] at hr0; linarith⟩
  · exfalso
    refine hg.not_isPeriodicOnIci_of_lt hr_pos hr_lt fun t ht ↦ ?_
    calc g (t + r) = g ((t + r) + (n : ℝ) * T₀) :=
          (hg.isPeriodicOnIci.nat_mul hg.pos.le n (t + r) (add_nonneg ht hr_pos.le)).symm
      _ = g (t + T₁) := by dsimp [r]; ring_nf
      _ = g t := hper t ht

/-- Every positive period `T₁ > 0` on `ℝ` of a function with minimal period `T₀` is a positive
natural multiple of `T₀`. -/
theorem HasMinimalPeriod.exists_pos_nat_mul_eq {α : Type*} {g : ℝ → α} {T₀ T₁ : ℝ}
    (hg : HasMinimalPeriod g T₀) (hT₁ : 0 < T₁) (hper : Function.Periodic g T₁) :
    ∃ n : ℕ, 0 < n ∧ T₁ = (n : ℝ) * T₀ :=
  hg.hasMinimalPeriodOnIci.exists_pos_nat_mul_eq hT₁ (isPeriodicOnIci_of_periodic hper)

/-- Every positive almost-everywhere period `T₁ > 0` on `[0, ∞)` of a function satisfying
`HasAeMinimalPeriodOnIci g T₀` is a positive natural multiple of `T₀`. -/
theorem HasAeMinimalPeriodOnIci.exists_pos_nat_mul_eq {α : Type*} {g : ℝ → α} {T₀ T₁ : ℝ}
    (hg : HasAeMinimalPeriodOnIci g T₀) (hT₁ : 0 < T₁) (hper : IsAePeriodicOnIci g T₁) :
    ∃ n : ℕ, 0 < n ∧ T₁ = (n : ℝ) * T₀ := by
  have hle : T₀ ≤ T₁ := by
    by_contra hlt
    exact hg.2.2 T₁ hT₁ (lt_of_not_ge hlt) hper
  let n : ℕ := ⌊T₁ / T₀⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr ((one_le_div hg.1).mpr hle)
  let r : ℝ := T₁ - (n : ℝ) * T₀
  have hr_nonneg : 0 ≤ r := by
    have := (le_div_iff₀ hg.1).mp (Nat.floor_le (div_nonneg hT₁.le hg.1.le))
    dsimp [r]; linarith
  have hr_lt : r < T₀ := by
    have := (div_lt_iff₀ hg.1).mp (Nat.lt_floor_add_one (T₁ / T₀))
    dsimp [r]; linarith
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · exact ⟨n, hn_pos, by dsimp [r] at hr0; linarith⟩
  · exfalso
    refine hg.2.2 r hr_pos hr_lt ?_
    rw [isAePeriodicOnIci_iff] at hper ⊢
    filter_upwards [ae_restrict_mem measurableSet_Ici, hper] with t ht ht_per
    calc g (t + r) = g ((t + r) + (n : ℝ) * T₀) :=
          (hg.2.1.nat_mul hg.1.le n (t + r) (add_nonneg ht hr_pos.le)).symm
      _ = g (t + T₁) := by dsimp [r]; ring_nf
      _ = g t := ht_per

/-! ### Section 3: Commensurability and sums/products of continuous periodic functions -/

/-- Two real numbers `T₁` and `T₂` are commensurate if `T₁` is a nonzero rational multiple of
`T₂`. -/
@[nolint defsWithUnderscore]
def AreCommensurate (T₁ T₂ : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ T₁ = (q : ℝ) * T₂

lemma areCommensurate_def (T₁ T₂ : ℝ) :
    AreCommensurate T₁ T₂ = ∃ q : ℚ, q ≠ 0 ∧ T₁ = (q : ℝ) * T₂ := by
  unfold AreCommensurate; rfl

@[grind =]
lemma areCommensurate_iff {T₁ T₂ : ℝ} :
    AreCommensurate T₁ T₂ ↔ ∃ q : ℚ, q ≠ 0 ∧ T₁ = (q : ℝ) * T₂ := Iff.rfl

theorem AreCommensurate.refl {T : ℝ} : AreCommensurate T T :=
  ⟨1, one_ne_zero, by simp⟩

theorem AreCommensurate.symm {T₁ T₂ : ℝ} (h : AreCommensurate T₁ T₂) : AreCommensurate T₂ T₁ := by
  obtain ⟨q, hq, hEq⟩ := h
  exact ⟨q⁻¹, inv_ne_zero hq,
    by rw [Rat.cast_inv, hEq, inv_mul_cancel_left₀ (by exact_mod_cast hq)]⟩

theorem AreCommensurate.trans {T₁ T₂ T₃ : ℝ} (h₁ : AreCommensurate T₁ T₂)
    (h₂ : AreCommensurate T₂ T₃) : AreCommensurate T₁ T₃ := by
  obtain ⟨q₁, hq₁, hEq₁⟩ := h₁
  obtain ⟨q₂, hq₂, hEq₂⟩ := h₂
  exact ⟨q₁ * q₂, mul_ne_zero hq₁ hq₂, by rw [hEq₁, hEq₂, Rat.cast_mul, mul_assoc]⟩

/-- For positive real numbers `T₁, T₂ > 0`, commensurability is equivalent to the existence of
positive naturals `m, n > 0` with `n * T₁ = m * T₂`. -/
theorem areCommensurate_iff_exists_pos_nat_mul {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    AreCommensurate T₁ T₂ ↔ ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (n : ℝ) * T₁ = (m : ℝ) * T₂ := by
  constructor
  · rintro ⟨q, -, hEq⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := pos_of_mul_pos_left (hEq ▸ hT₁) hT₂.le
    have hq0 : 0 < q := by exact_mod_cast hq_pos
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
    refine ⟨q.num.natAbs, q.den, Int.natAbs_pos.mpr hnum_pos.ne', q.den_pos, ?_⟩
    have hcast : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hnum_pos]
    rw [hEq, Rat.cast_def, hcast]
    have hden0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp [hden0]
  · rintro ⟨m, n, hm, hn, hEq⟩
    refine ⟨(m : ℚ) / (n : ℚ),
      div_ne_zero (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne'), ?_⟩
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hnR, mul_comm]
    exact hEq

/-- For positive real numbers `T₁, T₂ > 0`, `AreCommensurate T₁ T₂` holds if and only if the ratio
`T₂ / T₁` is not irrational. -/
theorem areCommensurate_iff_not_irrational_div {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    AreCommensurate T₁ T₂ ↔ ¬ Irrational (T₂ / T₁) := by
  constructor
  · rintro ⟨q, hq, hEq⟩ hirr
    refine hirr ⟨q⁻¹, ?_⟩
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
    rw [Rat.cast_inv, hEq]
    field_simp [hqR, hT₂.ne']
  · intro hnot
    rw [Irrational, not_not] at hnot
    obtain ⟨r, hr⟩ := hnot
    have hr_pos : (0 : ℝ) < (r : ℝ) := hr ▸ div_pos hT₂ hT₁
    have hr0 : r ≠ 0 := by
      intro h0; subst h0; simp at hr_pos
    refine ⟨r⁻¹, inv_ne_zero hr0, ?_⟩
    have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
    rw [Rat.cast_inv]
    have h1 := congrArg (· * T₁) hr
    rw [div_mul_cancel₀ _ hT₁.ne'] at h1
    field_simp [hrR]
    linarith

private lemma continuous_periodic_lift {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hper : Function.Periodic f P) : Continuous hper.lift :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr hf

private lemma continuous_periodic_bounded_abs {f : ℝ → ℝ} {P : ℝ} (hf : Continuous f)
    (hP : 0 < P) (hfP : Function.Periodic f P) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |f t| ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / P⌋
  let u : ℝ := t - (k : ℝ) * P
  have hu : f u = f t := by simpa [u] using hfP.sub_int_mul_eq k
  rw [← hu]
  have hu_mem : u ∈ Icc 0 P := ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (t / P))],
    by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (t / P))]⟩
  exact (Real.norm_eq_abs (f u) ▸ hM u hu_mem).trans (le_max_left M 0)

/-- Along a non-commensurate pair of periods `T₁, T₂ > 0`, any pair `(x, y) ∈ ℝ²` can be
simultaneously approximated modulo `(T₁, T₂)` along a sequence of nonnegative times `t_k ≥ 0`. -/
private lemma exists_seq_nonneg_tendsto_periodic_pair {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hfP : Function.Periodic f T₁) (hgP : Function.Periodic g T₂)
    (hinc : ¬ AreCommensurate T₁ T₂) (T x y : ℝ) :
    ∃ t : ℕ → ℝ, (∀ k : ℕ, 0 ≤ t k) ∧
      Tendsto (fun k ↦ f (t k)) atTop (𝓝 (f x)) ∧
      Tendsto (fun k ↦ g (t k)) atTop (𝓝 (g y)) ∧
      Tendsto (fun k ↦ f (t k + T)) atTop (𝓝 (f (x + T))) ∧
      Tendsto (fun k ↦ g (t k + T)) atTop (𝓝 (g (y + T))) := by
  let ν : Bool → ℝ := fun b ↦ if b then 1 / T₁ else 1 / T₂
  let γ : ℝ → Bool → AddCircle (1 : ℝ) := fun t b ↦ ((0 + ν b * t : ℝ) : AddCircle (1 : ℝ))
  have hγ_add : ∀ a b : ℝ, γ (a + b) = γ a + γ b := fun a b ↦ by
    funext i
    simp only [γ, zero_add, mul_add, Pi.add_apply]
    exact QuotientAddGroup.mk_add _ _ _
  have hdense : DenseRange γ := by
    rw [TauCeti.AddCircle.denseRange_coe_add_mul_iff one_ne_zero]
    intro k hk
    rw [Fintype.sum_bool] at hk
    simp only [ν, ↓reduceIte, Bool.false_eq_true] at hk
    by_contra hk0
    have hk0_or : k true ≠ 0 ∨ k false ≠ 0 := by
      by_contra! hboth
      exact hk0 (funext fun b ↦ by cases b <;> simp [hboth])
    have hk1_ne : k false ≠ 0 := by
      intro hk1
      rcases hk0_or with hk0' | hk1'
      · simp [hk1, hT₁.ne', hk0'] at hk
      · exact hk1' hk1
    have hk0_ne : k true ≠ 0 := by
      intro hk0'
      simp [hk0', hT₂.ne', hk1_ne] at hk
    refine hinc ⟨(-k true : ℚ) / (k false : ℚ),
      div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hk0_ne)) (by exact_mod_cast hk1_ne), ?_⟩
    have h1 : (k true : ℝ) * T₂ + (k false : ℝ) * T₁ = 0 := by
      have hmul := congrArg (fun z ↦ z * (T₁ * T₂)) hk
      field_simp [hT₁.ne', hT₂.ne'] at hmul
      linarith
    have hk1R : (k false : ℝ) ≠ 0 := by exact_mod_cast hk1_ne
    push_cast
    field_simp [hk1R]
    linarith
  let z : Bool → AddCircle (1 : ℝ) :=
    fun b ↦ if b then (x / T₁ : AddCircle (1 : ℝ)) else (y / T₂ : AddCircle (1 : ℝ))
  have hex : ∀ k : ℕ, ∃ t ≥ (0 : ℝ), dist (γ t) z < 1 / ((k : ℝ) + 1) := fun k ↦ by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := Metric.mem_closure_iff.mp (hdense z) (ε / 2) (half_pos hε)
    rw [dist_comm] at ht₀
    let M : ℕ := ⌈max (0 : ℝ) (-t₀)⌉₊ + 1
    have hM_gt : -t₀ < (M : ℝ) := by
      have hle : -t₀ ≤ (⌈max (0 : ℝ) (-t₀)⌉₊ : ℝ) :=
        (le_max_right (0 : ℝ) (-t₀)).trans (Nat.le_ceil _)
      push_cast [M]; linarith
    obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun w : Bool → AddCircle (1 : ℝ) ↦
      Metric.ball w (ε / 4)) (fun w _ ↦ Metric.ball_mem_nhds w (by positivity))
    have hmem : ∀ n : ℕ, ∃ w ∈ s, γ (((n * M : ℕ) : ℝ)) ∈ Metric.ball w (ε / 4) := fun n ↦ by
      simpa using hs (mem_univ _)
    classical
    choose c hc_s hc_ball using hmem
    let c' : ℕ → s := fun n ↦ ⟨c n, hc_s n⟩
    obtain ⟨n₁, n₂, hn_ne, hceq⟩ := Finite.exists_ne_map_eq_of_infinite c'
    wlog hn_lt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hn_ne.symm hceq.symm (lt_of_le_of_ne (not_lt.mp hn_lt) hn_ne.symm)
    have hceqv : c n₁ = c n₂ := congrArg Subtype.val hceq
    let d : ℕ := (n₂ - n₁) * M
    have hd_ge : M ≤ d := Nat.le_mul_of_pos_left M (Nat.sub_pos_of_lt hn_lt)
    have hsum_d : ((n₁ * M : ℕ) : ℝ) + (d : ℝ) = ((n₂ * M : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [d]; rw [← Nat.add_mul, Nat.add_sub_of_le hn_lt.le])
    have hγd : γ (d : ℝ) = γ ((n₂ * M : ℕ) : ℝ) - γ ((n₁ * M : ℕ) : ℝ) := by
      rw [← hsum_d, hγ_add, add_sub_cancel_left]
    have hnorm_d : ‖γ (d : ℝ)‖ < ε / 2 := by
      have hdist₁ : dist (c n₂) (γ ((n₁ * M : ℕ) : ℝ)) < ε / 4 := by
        rw [← hceqv, dist_comm]
        exact Metric.mem_ball.mp (hc_ball n₁)
      rw [hγd, ← dist_eq_norm]
      calc dist (γ ((n₂ * M : ℕ) : ℝ)) (γ ((n₁ * M : ℕ) : ℝ))
          ≤ dist (γ ((n₂ * M : ℕ) : ℝ)) (c n₂) + dist (c n₂) (γ ((n₁ * M : ℕ) : ℝ)) :=
            dist_triangle _ _ _
        _ < ε / 4 + ε / 4 := add_lt_add (Metric.mem_ball.mp (hc_ball n₂)) hdist₁
        _ = ε / 2 := by ring
    refine ⟨t₀ + (d : ℝ), ?_, ?_⟩
    · have hdR : (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge
      linarith
    · rw [hγ_add, dist_eq_norm, show γ t₀ + γ (d : ℝ) - z = (γ t₀ - z) + γ (d : ℝ) by abel]
      calc ‖(γ t₀ - z) + γ (d : ℝ)‖ ≤ ‖γ t₀ - z‖ + ‖γ (d : ℝ)‖ := norm_add_le _ _
        _ = dist (γ t₀) z + ‖γ (d : ℝ)‖ := by rw [dist_eq_norm]
        _ < ε / 2 + ε / 2 := add_lt_add ht₀ hnorm_d
        _ = ε := by ring
  classical
  choose t ht_nonneg ht_dist using hex
  have hlim : Tendsto (fun k ↦ γ (t k)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (ht_dist k).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [tendsto_pi_nhds] at hlim
  let hemb₁ := AddCircle.homeomorphAddCircle 1 T₁ one_ne_zero hT₁.ne'
  let hemb₂ := AddCircle.homeomorphAddCircle 1 T₂ one_ne_zero hT₂.ne'
  have hz0 : hemb₁ (z true) = (x : AddCircle T₁) := by
    simp only [hemb₁, z, ↓reduceIte, AddCircle.homeomorphAddCircle_apply_mk]
    congr 1; field_simp [hT₁.ne']
  have hz1 : hemb₂ (z false) = (y : AddCircle T₂) := by
    simp only [hemb₂, z, Bool.false_eq_true, ↓reduceIte, AddCircle.homeomorphAddCircle_apply_mk]
    congr 1; field_simp [hT₂.ne']
  have ht₁ : Tendsto (fun k ↦ ((t k : ℝ) : AddCircle T₁)) atTop (𝓝 (x : AddCircle T₁)) := by
    rw [← hz0]
    refine ((hemb₁.continuous.tendsto (z true)).comp (hlim true)).congr fun k ↦ ?_
    simp only [Function.comp_apply, hemb₁, γ, ν, ↓reduceIte, zero_add,
      AddCircle.homeomorphAddCircle_apply_mk]
    congr 1; field_simp [hT₁.ne']
  have ht₂ : Tendsto (fun k ↦ ((t k : ℝ) : AddCircle T₂)) atTop (𝓝 (y : AddCircle T₂)) := by
    rw [← hz1]
    refine ((hemb₂.continuous.tendsto (z false)).comp (hlim false)).congr fun k ↦ ?_
    simp only [Function.comp_apply, hemb₂, γ, ν, Bool.false_eq_true, ↓reduceIte,
      zero_add, AddCircle.homeomorphAddCircle_apply_mk]
    congr 1; field_simp [hT₂.ne']
  have hF := continuous_periodic_lift hf hfP
  have hG := continuous_periodic_lift hg hgP
  have ht₁T : Tendsto (fun k ↦ ((t k + T : ℝ) : AddCircle T₁)) atTop
      (𝓝 ((x + T : ℝ) : AddCircle T₁)) := by
    simpa only [QuotientAddGroup.mk_add] using ht₁.add_const (T : AddCircle T₁)
  have ht₂T : Tendsto (fun k ↦ ((t k + T : ℝ) : AddCircle T₂)) atTop
      (𝓝 ((y + T : ℝ) : AddCircle T₂)) := by
    simpa only [QuotientAddGroup.mk_add] using ht₂.add_const (T : AddCircle T₂)
  exact ⟨t, ht_nonneg, (hF.tendsto (x : AddCircle T₁)).comp ht₁,
    (hG.tendsto (y : AddCircle T₂)).comp ht₂,
    (hF.tendsto ((x + T : ℝ) : AddCircle T₁)).comp ht₁T,
    (hG.tendsto ((y + T : ℝ) : AddCircle T₂)).comp ht₂T⟩

private lemma exists_common_pos_period_of_areCommensurate {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hTf : HasMinimalPeriod f T₁) (hTg : HasMinimalPeriod g T₂)
    (hcomm : AreCommensurate T₁ T₂) :
    ∃ P : ℝ, 0 < P ∧ Function.Periodic f P ∧ Function.Periodic g P := by
  obtain ⟨m, n, -, hn, hEq⟩ :=
    (areCommensurate_iff_exists_pos_nat_mul hTf.pos hTg.pos).mp hcomm
  exact ⟨(n : ℝ) * T₁, mul_pos (by exact_mod_cast hn) hTf.pos,
    hTf.periodic.nat_mul n, hEq ▸ hTg.periodic.nat_mul m⟩

/-- **Half-line Mirotin–Mirotin / Mortola–Peirone theorem for linear combinations**: for
continuous functions `f, g : ℝ → ℝ` with minimal positive periods `T₁` and `T₂` and nonzero
coefficients `a, b ≠ 0`, `t ↦ a * f t + b * g t` is positively periodic on `[0, ∞)` if and only if
`T₁` and `T₂` are commensurate. -/
theorem HasMinimalPeriod.isPosPeriodicOnIci_linear_combination_iff {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hTf : HasMinimalPeriod f T₁) (hTg : HasMinimalPeriod g T₂)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPosPeriodicOnIci (fun t ↦ a * f t + b * g t) ↔ AreCommensurate T₁ T₂ := by
  constructor
  · rintro ⟨T, hT, hper⟩
    by_contra hinc
    have hsep : ∀ x y : ℝ, a * f (x + T) + b * g (y + T) = a * f x + b * g y := fun x y ↦ by
      obtain ⟨t, ht_nonneg, hf_lim, hg_lim, hfT_lim, hgT_lim⟩ :=
        exists_seq_nonneg_tendsto_periodic_pair hf hg hTf.pos hTg.pos hTf.periodic hTg.periodic
          hinc T x y
      exact tendsto_nhds_unique ((hfT_lim.const_mul a).add (hgT_lim.const_mul b))
        (((hf_lim.const_mul a).add (hg_lim.const_mul b)).congr fun k ↦
          (hper (t k) (ht_nonneg k)).symm)
    let d : ℝ := (b / a) * (g 0 - g T)
    have hshift : ∀ x : ℝ, f (x + T) = f x + d := fun x ↦ by
      have h0 := hsep x 0
      rw [zero_add] at h0
      dsimp [d]; field_simp [ha]; linarith
    have hiter : ∀ m : ℕ, f ((m : ℝ) * T) = f 0 + (m : ℝ) * d := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hshift, ih]
        ring
    obtain ⟨M, -, hM⟩ := continuous_periodic_bounded_abs hf hTf.pos hTf.periodic
    have hd0 : d = 0 := by
      by_contra hd_ne
      have hpos : 0 < |d| := abs_pos.mpr hd_ne
      obtain ⟨m, hm⟩ := exists_nat_gt ((M + |f 0|) / |d|)
      have hgt : M + |f 0| < (m : ℝ) * |d| := (div_lt_iff₀ hpos).mp hm
      have hle := hM ((m : ℝ) * T)
      rw [hiter m] at hle
      have htri : (m : ℝ) * |d| - |f 0| ≤ |f 0 + (m : ℝ) * d| := by
        have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * d) (-f 0)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_neg, sub_neg_eq_add, add_comm] at h1
        exact h1
      linarith
    have hfT : Function.Periodic f T := fun x ↦ by rw [hshift x, hd0, add_zero]
    have hgT : Function.Periodic g T := fun y ↦ by
      have h0 := hsep 0 y
      rw [hfT 0] at h0
      have hsub : b * (g (y + T) - g y) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hb)
    obtain ⟨m₁, hm₁, hEq₁⟩ := hTf.exists_pos_nat_mul_eq hT hfT
    obtain ⟨m₂, hm₂, hEq₂⟩ := hTg.exists_pos_nat_mul_eq hT hgT
    exact hinc ((areCommensurate_iff_exists_pos_nat_mul hTf.pos hTg.pos).mpr
      ⟨m₂, m₁, hm₂, hm₁, hEq₁.symm.trans hEq₂⟩)
  · intro hcomm
    obtain ⟨P, hP, hper_f, hper_g⟩ := exists_common_pos_period_of_areCommensurate hTf hTg hcomm
    exact ⟨P, hP, isPeriodicOnIci_of_periodic ((hper_f.smul a).add (hper_g.smul b))⟩

/-- **Mirotin–Mirotin / Mortola–Peirone theorem for linear combinations**: for continuous
functions `f, g : ℝ → ℝ` with minimal positive periods `T₁` and `T₂` and nonzero coefficients
`a, b ≠ 0`, `t ↦ a * f t + b * g t` is positively periodic on `ℝ` if and only if `T₁` and `T₂`
are commensurate. -/
theorem HasMinimalPeriod.isPosPeriodic_linear_combination_iff {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hTf : HasMinimalPeriod f T₁) (hTg : HasMinimalPeriod g T₂)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.IsPosPeriodic (fun t ↦ a * f t + b * g t) ↔ AreCommensurate T₁ T₂ := by
  refine ⟨fun h ↦ (hTf.isPosPeriodicOnIci_linear_combination_iff hf hg hTg ha hb).mp
    (isPosPeriodicOnIci_of_isPosPeriodic h), fun hcomm ↦ ?_⟩
  obtain ⟨P, hP, hper_f, hper_g⟩ := exists_common_pos_period_of_areCommensurate hTf hTg hcomm
  exact ((hper_f.smul a).add (hper_g.smul b)).isPosPeriodic hP

/-- **Half-line Mirotin–Mirotin theorem for products**: for continuous functions `f, g : ℝ → ℝ`
with minimal positive periods `T₁` and `T₂`, `t ↦ f t * g t` is positively periodic on `[0, ∞)`
if and only if `T₁` and `T₂` are commensurate. -/
theorem HasMinimalPeriod.isPosPeriodicOnIci_mul_iff {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hTf : HasMinimalPeriod f T₁) (hTg : HasMinimalPeriod g T₂) :
    IsPosPeriodicOnIci (fun t ↦ f t * g t) ↔ AreCommensurate T₁ T₂ := by
  constructor
  · rintro ⟨T, hT, hper⟩
    by_contra hinc
    have hsep : ∀ x y : ℝ, f (x + T) * g (y + T) = f x * g y := fun x y ↦ by
      obtain ⟨t, ht_nonneg, hf_lim, hg_lim, hfT_lim, hgT_lim⟩ :=
        exists_seq_nonneg_tendsto_periodic_pair hf hg hTf.pos hTg.pos hTf.periodic hTg.periodic
          hinc T x y
      exact tendsto_nhds_unique (hfT_lim.mul hgT_lim)
        ((hf_lim.mul hg_lim).congr fun k ↦ (hper (t k) (ht_nonneg k)).symm)
    have hex_f : ∃ x₀ : ℝ, f x₀ ≠ 0 := by
      obtain ⟨x₁, x₂, hne⟩ := hTf.exists_ne
      exact if hx₁ : f x₁ = 0 then ⟨x₂, fun hx₂ ↦ hne (hx₁.trans hx₂.symm)⟩ else ⟨x₁, hx₁⟩
    have hex_g : ∃ y₀ : ℝ, g y₀ ≠ 0 := by
      obtain ⟨y₁, y₂, hne⟩ := hTg.exists_ne
      exact if hy₁ : g y₁ = 0 then ⟨y₂, fun hy₂ ↦ hne (hy₁.trans hy₂.symm)⟩ else ⟨y₁, hy₁⟩
    obtain ⟨x₀, hx₀⟩ := hex_f
    obtain ⟨y₀, hy₀⟩ := hex_g
    have hy₀T : g (y₀ + T) ≠ 0 := fun h0 ↦ by
      have h1 := hsep x₀ y₀
      rw [h0, mul_zero] at h1
      exact mul_ne_zero hx₀ hy₀ h1.symm
    let c : ℝ := g y₀ / g (y₀ + T)
    have hc_ne : c ≠ 0 := div_ne_zero hy₀ hy₀T
    have hf_scale : ∀ x : ℝ, f (x + T) = c * f x := fun x ↦ by
      have h1 := hsep x y₀
      dsimp [c]; field_simp [hy₀T]; linarith
    obtain ⟨M, -, hM⟩ := continuous_periodic_bounded_abs hf hTf.pos hTf.periodic
    have hc_abs : |c| = 1 := by
      rcases lt_trichotomy |c| 1 with hlt | heq | hgt
      · exfalso
        have hback : ∀ m : ℕ, f (x₀ - (m : ℝ) * T) = (c⁻¹) ^ m * f x₀ := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            have hstep : f ((x₀ - ((m + 1 : ℕ) : ℝ) * T) + T) = f (x₀ - (m : ℝ) * T) := by
              congr 1; push_cast; ring
            rw [hf_scale] at hstep
            rw [pow_succ, mul_comm (c⁻¹ ^ m) c⁻¹, mul_assoc, ← ih, ← hstep]
            field_simp [hc_ne]
        have hinv_gt : 1 < |c|⁻¹ := (one_lt_inv₀ (abs_pos.mpr hc_ne)).mpr hlt
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / |f x₀|) hinv_gt
        have h1 : M < |c|⁻¹ ^ m * |f x₀| := (div_lt_iff₀ (abs_pos.mpr hx₀)).mp hm
        have h2 := hM (x₀ - (m : ℝ) * T)
        rw [hback m, abs_mul, abs_pow, abs_inv] at h2
        linarith
      · exact heq
      · exfalso
        have hfwd : ∀ m : ℕ, f (x₀ + (m : ℝ) * T) = c ^ m * f x₀ := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [show x₀ + ((m + 1 : ℕ) : ℝ) * T = (x₀ + (m : ℝ) * T) + T by push_cast; ring,
              hf_scale, ih, pow_succ, mul_comm (c ^ m) c, mul_assoc]
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (M / |f x₀|) hgt
        have h1 : M < |c| ^ m * |f x₀| := (div_lt_iff₀ (abs_pos.mpr hx₀)).mp hm
        have h2 := hM (x₀ + (m : ℝ) * T)
        rw [hfwd m, abs_mul, abs_pow] at h2
        linarith
    have hc_sq : c ^ 2 = 1 := by rw [← sq_abs, hc_abs, one_pow]
    have hf2T : Function.Periodic f (2 * T) := fun x ↦ by
      rw [show x + 2 * T = (x + T) + T by ring, hf_scale, hf_scale, ← mul_assoc, ← sq, hc_sq,
        one_mul]
    have hg_scale : ∀ y : ℝ, g (y + T) = c⁻¹ * g y := fun y ↦ by
      have h1 := hsep x₀ y
      rw [hf_scale x₀] at h1
      field_simp [hc_ne, hx₀] at h1 ⊢
      linarith
    have hg2T : Function.Periodic g (2 * T) := fun y ↦ by
      rw [show y + 2 * T = (y + T) + T by ring, hg_scale, hg_scale, ← mul_assoc, ← sq, inv_pow,
        hc_sq, inv_one, one_mul]
    obtain ⟨m₁, hm₁, hEq₁⟩ := hTf.exists_pos_nat_mul_eq (by linarith) hf2T
    obtain ⟨m₂, hm₂, hEq₂⟩ := hTg.exists_pos_nat_mul_eq (by linarith) hg2T
    exact hinc ((areCommensurate_iff_exists_pos_nat_mul hTf.pos hTg.pos).mpr
      ⟨m₂, m₁, hm₂, hm₁, hEq₁.symm.trans hEq₂⟩)
  · intro hcomm
    obtain ⟨P, hP, hper_f, hper_g⟩ := exists_common_pos_period_of_areCommensurate hTf hTg hcomm
    exact ⟨P, hP, isPeriodicOnIci_of_periodic (hper_f.mul hper_g)⟩

/-- **Mirotin–Mirotin theorem for products**: for continuous functions `f, g : ℝ → ℝ` with
minimal positive periods `T₁` and `T₂`, `t ↦ f t * g t` is positively periodic on `ℝ` if and
only if `T₁` and `T₂` are commensurate. -/
theorem HasMinimalPeriod.isPosPeriodic_mul_iff {f g : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hTf : HasMinimalPeriod f T₁) (hTg : HasMinimalPeriod g T₂) :
    Function.IsPosPeriodic (fun t ↦ f t * g t) ↔ AreCommensurate T₁ T₂ := by
  refine ⟨fun h ↦ (hTf.isPosPeriodicOnIci_mul_iff hf hg hTg).mp
    (isPosPeriodicOnIci_of_isPosPeriodic h), fun hcomm ↦ ?_⟩
  obtain ⟨P, hP, hper_f, hper_g⟩ := exists_common_pos_period_of_areCommensurate hTf hTg hcomm
  exact (hper_f.mul hper_g).isPosPeriodic hP

/-! ### Section 4: Calculus of periodic functions, Dirichlet sums, and $L^2(0, T)$ orthogonality -/

/-- **Derivative periodicity on `[0, ∞)`**: if `f : ℝ → E` is differentiable on `[0, ∞)` and
periodic with period `T > 0` on `[0, ∞)`, then `derivWithin f (Ici 0)` is also periodic with
period `T` on `[0, ∞)`. -/
theorem IsPeriodicOnIci.derivWithin_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (hT : 0 < T) (hdf : DifferentiableOn ℝ f (Ici 0))
    (hf : IsPeriodicOnIci f T) :
    IsPeriodicOnIci (derivWithin f (Ici 0)) T := fun t ht ↦ by
  have hnhds : Ici (0 : ℝ) ∈ 𝓝 (t + T) := Ici_mem_nhds (by linarith)
  have hdf_shift : DifferentiableAt ℝ f (t + T) :=
    (hdf (t + T) (show (0 : ℝ) ≤ t + T by linarith)).differentiableAt hnhds
  have h1 : HasDerivWithinAt (fun u ↦ f (u + T)) (deriv f (t + T)) (Ici t) t := by
    have hcomp : HasDerivAt (fun u ↦ f (u + T)) (deriv f (t + T)) t := by
      simpa using hdf_shift.hasDerivAt.comp_add_const t T
    exact hcomp.hasDerivWithinAt
  have h2 : HasDerivWithinAt (fun u ↦ f (u + T)) (derivWithin f (Ici 0) t) (Ici t) t :=
    ((hdf t ht).hasDerivWithinAt.mono (Ici_subset_Ici.mpr ht)).congr
      (fun u hu ↦ hf u (ht.trans hu)) (hf t ht)
  rw [derivWithin_of_mem_nhds hnhds]
  exact (h1.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (h2.derivWithin (uniqueDiffWithinAt_Ici t))

/-- At any point `x` where `f` is differentiable and both `x` and `x + T` have unique
within-derivatives on `s`, a full-line period `T` preserves `derivWithin f s`. -/
theorem periodic_derivWithin_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {T x : ℝ} {s : Set ℝ}
    (hf : Function.Periodic f T) (hdf : DifferentiableAt ℝ f x)
    (hsx : UniqueDiffWithinAt ℝ s x) (hsxT : UniqueDiffWithinAt ℝ s (x + T)) :
    derivWithin f s (x + T) = derivWithin f s x := by
  have hdf' : HasDerivAt f (deriv f x) ((x + T) + -T) := by
    simpa only [add_neg_cancel_right] using hdf.hasDerivAt
  have hshift : HasDerivAt f (deriv f x) (x + T) := by
    refine (hdf'.comp_add_const (x + T) (-T)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ ?_)
    simpa only [sub_eq_add_neg] using (hf.sub_eq u).symm
  rw [hshift.hasDerivWithinAt.derivWithin hsxT, hdf.derivWithin hsx]

private lemma intervalIntegrable_of_nonneg {E : Type*} [NormedAddCommGroup E] {h : ℝ → E}
    (hint : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable h volume a b :=
  (hint a ha).symm.trans (hint b hb)

/-- **Shifted-window integral identity on `[0, ∞)`**: if `h` is `P`-periodic on `[0, ∞)` (`P ≥ 0`)
and locally integrable on `[0, ∞)`, then `∫ τ in t..(t + P), h τ = ∫ τ in 0..P, h τ` for all
`t ≥ 0`. -/
theorem IsPeriodicOnIci.intervalIntegral_add_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : ℝ → E} {P : ℝ} (hh : IsPeriodicOnIci h P) (hP : 0 ≤ P)
    (hint : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) {t : ℝ} (ht : 0 ≤ t) :
    (∫ τ in t..(t + P), h τ) = ∫ τ in (0 : ℝ)..P, h τ := by
  have hsplit₁ := intervalIntegral.integral_add_adjacent_intervals
    (hint t ht) (intervalIntegrable_of_nonneg hint ht (add_nonneg ht hP))
  have hsplit₂ := intervalIntegral.integral_add_adjacent_intervals
    (hint P hP) (intervalIntegrable_of_nonneg hint hP (add_nonneg ht hP))
  have hshift : (∫ τ in P..(t + P), h τ) = ∫ u in (0 : ℝ)..t, h u := by
    nth_rw 1 [← zero_add P]
    rw [← intervalIntegral.integral_comp_add_right]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le ht] at hu
    exact hh u hu.1.le
  rw [hshift] at hsplit₂
  exact add_left_cancel (hsplit₁.trans (hsplit₂.symm.trans (add_comm _ _)))

/-- **Multi-period integral identity on `[0, ∞)`**: for `h : ℝ → ℝ` `P`-periodic on `[0, ∞)`
(`P ≥ 0`) and locally integrable on `[0, ∞)`, integrating over `[0, n * P]` multiplies the
single-period integral by `n`. -/
theorem IsPeriodicOnIci.intervalIntegral_nat_mul_eq {h : ℝ → ℝ} {P : ℝ}
    (hh : IsPeriodicOnIci h P) (hP : 0 ≤ P)
    (hint : ∀ t ≥ 0, IntervalIntegrable h volume 0 t) (n : ℕ) :
    (∫ τ in (0 : ℝ)..((n : ℝ) * P), h τ) = (n : ℝ) * ∫ τ in (0 : ℝ)..P, h τ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnP : 0 ≤ (n : ℝ) * P := mul_nonneg (Nat.cast_nonneg n) hP
    have hnext : (((n + 1 : ℕ) : ℝ) * P) = (n : ℝ) * P + P := by push_cast; ring
    rw [hnext, ← intervalIntegral.integral_add_adjacent_intervals (hint _ hnP)
      (intervalIntegrable_of_nonneg hint hnP (add_nonneg hnP hP)),
      ih, hh.intervalIntegral_add_eq hP hint hnP]
    push_cast; ring

/-- **Zero-mean antiderivative periodicity on `[0, ∞)`**: if `g` is `T`-periodic on `[0, ∞)`
(`T > 0`), locally integrable on `[0, ∞)`, and has zero mean over `[0, T]`, then every
antiderivative `t ↦ c + ∫ τ in 0..t, g τ` is `T`-periodic on `[0, ∞)`. -/
theorem IsPeriodicOnIci.antideriv_isPeriodicOnIci {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ} (hT : 0 < T) (hg : IsPeriodicOnIci g T)
    (hint : ∀ t ≥ 0, IntervalIntegrable g volume 0 t)
    (hmean : ∫ t in (0 : ℝ)..T, g t = 0) (c : E) :
    IsPeriodicOnIci (fun t ↦ c + ∫ τ in (0 : ℝ)..t, g τ) T := fun t ht ↦ by
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint t ht)
    (intervalIntegrable_of_nonneg hint ht (add_nonneg ht hT.le)),
    hg.intervalIntegral_add_eq hT.le hint ht, hmean, add_zero]

/-- Zero-initial-value specialization of `IsPeriodicOnIci.antideriv_isPeriodicOnIci`. -/
theorem IsPeriodicOnIci.antideriv_zero_isPeriodicOnIci {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {T : ℝ} (hT : 0 < T) (hg : IsPeriodicOnIci g T)
    (hint : ∀ t ≥ 0, IntervalIntegrable g volume 0 t)
    (hmean : ∫ t in (0 : ℝ)..T, g t = 0) :
    IsPeriodicOnIci (fun t ↦ ∫ τ in (0 : ℝ)..t, g τ) T := by
  simpa using hg.antideriv_isPeriodicOnIci hT hint hmean 0

/-- **Full-line zero-mean antiderivative periodicity**: if `g` is `T`-periodic on `ℝ` (`T > 0`),
integrable over `[0, T]`, and has zero mean over `[0, T]`, then `t ↦ c + ∫ τ in 0..t, g τ` is
`T`-periodic on `ℝ`. -/
theorem periodic_antideriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {T : ℝ} (hT : 0 < T) (hg : Function.Periodic g T)
    (hint : IntervalIntegrable g volume 0 T)
    (hmean : ∫ t in (0 : ℝ)..T, g t = 0) (c : E) :
    Function.Periodic (fun t ↦ c + ∫ τ in (0 : ℝ)..t, g τ) T := fun t ↦ by
  have hall := hg.intervalIntegrable₀ hT.ne' hint
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals (hall 0 t) (hall t (t + T)),
    hg.intervalIntegral_add_eq t 0, zero_add, hmean, add_zero]

/-- **Dirichlet sine summation identity**: for `n : ℕ` and `w ∉ 2π ℤ`,
`∑ k ∈ range (n + 1), sin (k * w) = sin (w * n / 2) * sin (w * (n + 1) / 2) / sin (w / 2)`. -/
theorem sum_range_sin_mul (n : ℕ) {w : ℝ} (hw : ∀ k : ℤ, w ≠ 2 * Real.pi * k) :
    (∑ k ∈ Finset.range (n + 1), Real.sin ((k : ℝ) * w)) =
      Real.sin (w * (n : ℝ) / 2) * Real.sin (w * ((n : ℝ) + 1) / 2) / Real.sin (w / 2) := by
  have hw' : ∀ k : ℤ, w ≠ (k : ℝ) * (2 * Real.pi) := fun k hk ↦ hw k (by linarith)
  have h := Real.sum_sin (n + 1) hw' 0
  simp only [add_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  calc (∑ k ∈ Finset.range (n + 1), Real.sin ((k : ℝ) * w))
      = ∑ k ∈ Finset.range (n + 1), Real.sin (w * (k : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    _ = Real.sin (((n : ℝ) + 1) * w / 2) * Real.sin ((n : ℝ) * w / 2) / Real.sin (w / 2) := h
    _ = Real.sin (w * (n : ℝ) / 2) * Real.sin (w * ((n : ℝ) + 1) / 2) / Real.sin (w / 2) := by
          ring_nf

/-- **Dirichlet cosine summation identity**: for `n : ℕ` and `w ∉ 2π ℤ`,
`∑ k ∈ range (n + 1), cos (k * w) = cos (w * n / 2) * sin (w * (n + 1) / 2) / sin (w / 2)`. -/
theorem sum_range_cos_mul (n : ℕ) {w : ℝ} (hw : ∀ k : ℤ, w ≠ 2 * Real.pi * k) :
    (∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * w)) =
      Real.cos (w * (n : ℝ) / 2) * Real.sin (w * ((n : ℝ) + 1) / 2) / Real.sin (w / 2) := by
  have hw' : ∀ k : ℤ, w ≠ (k : ℝ) * (2 * Real.pi) := fun k hk ↦ hw k (by linarith)
  have h := Real.sum_cos (n + 1) hw' 0
  simp only [add_zero, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
  calc (∑ k ∈ Finset.range (n + 1), Real.cos ((k : ℝ) * w))
      = ∑ k ∈ Finset.range (n + 1), Real.cos (w * (k : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
    _ = Real.sin (((n : ℝ) + 1) * w / 2) * Real.cos ((n : ℝ) * w / 2) / Real.sin (w / 2) := h
    _ = Real.cos (w * (n : ℝ) / 2) * Real.sin (w * ((n : ℝ) + 1) / 2) / Real.sin (w / 2) := by
          ring_nf

/-- **Uniform bound on partial sine sums**: for `α ∉ ℤ`,
`|∑ k ∈ range n, sin (2π * k * α)| ≤ 1 / |sin (π * α)|`. -/
theorem abs_sum_range_sin_two_pi_mul_le (n : ℕ) {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    |∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * (k : ℝ) * α)| ≤
      1 / |Real.sin (Real.pi * α)| := by
  rcases n with _ | m
  · simp
  · have hw : ∀ k : ℤ, 2 * Real.pi * α ≠ 2 * Real.pi * k := fun k hk ↦
      hα k (mul_left_cancel₀ Real.two_pi_pos.ne' hk)
    have hrew : (∑ k ∈ Finset.range (m + 1), Real.sin (2 * Real.pi * (k : ℝ) * α)) =
        ∑ k ∈ Finset.range (m + 1), Real.sin ((k : ℝ) * (2 * Real.pi * α)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hrew, sum_range_sin_mul m hw, show (2 * Real.pi * α) / 2 = Real.pi * α by ring,
      abs_div, abs_mul]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    simpa using mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
      zero_le_one

/-- **Uniform bound on partial cosine sums**: for `α ∉ ℤ`,
`|∑ k ∈ range n, cos (2π * k * α)| ≤ 1 / |sin (π * α)|`. -/
theorem abs_sum_range_cos_two_pi_mul_le (n : ℕ) {α : ℝ} (hα : ∀ k : ℤ, α ≠ k) :
    |∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * (k : ℝ) * α)| ≤
      1 / |Real.sin (Real.pi * α)| := by
  rcases n with _ | m
  · simp
  · have hw : ∀ k : ℤ, 2 * Real.pi * α ≠ 2 * Real.pi * k := fun k hk ↦
      hα k (mul_left_cancel₀ Real.two_pi_pos.ne' hk)
    have hrew : (∑ k ∈ Finset.range (m + 1), Real.cos (2 * Real.pi * (k : ℝ) * α)) =
        ∑ k ∈ Finset.range (m + 1), Real.cos ((k : ℝ) * (2 * Real.pi * α)) :=
      Finset.sum_congr rfl fun k _ ↦ by ring_nf
    rw [hrew, sum_range_cos_mul m hw, show (2 * Real.pi * α) / 2 = Real.pi * α by ring,
      abs_div, abs_mul]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
    simpa using mul_le_mul (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) (abs_nonneg _)
      zero_le_one

private lemma two_pi_div_ne_two_pi_mul_int {m n : ℕ} (hn : 2 ≤ n) (hdvd : ¬ (n ∣ m)) (k : ℤ) :
    2 * Real.pi * ((m : ℝ) / (n : ℝ)) ≠ 2 * Real.pi * (k : ℝ) := fun hk ↦ by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1 := mul_left_cancel₀ Real.two_pi_pos.ne' hk
  have h2 : (m : ℝ) = (k : ℝ) * (n : ℝ) := (div_eq_iff hn0.ne').mp h1
  have hk_nonneg : 0 ≤ k := by
    have : (0 : ℝ) ≤ (k : ℝ) * (n : ℝ) := h2 ▸ Nat.cast_nonneg m
    exact_mod_cast nonneg_of_mul_nonneg_left this hn0
  lift k to ℕ using hk_nonneg
  have hmn : m = n * k := by exact_mod_cast (h2.trans (mul_comm _ _))
  exact hdvd ⟨k, hmn⟩

/-- **Rational non-integer sine sum vanishing**: for `n ≥ 2` and `¬ (n ∣ m)`,
`∑ k ∈ range n, sin (2π * (m / n) * k) = 0`. -/
theorem sum_range_sin_two_pi_div_mul_eq_zero {m n : ℕ} (hn : 2 ≤ n) (hdvd : ¬ (n ∣ m)) :
    (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ))) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hrew : (∑ k ∈ Finset.range (r + 1),
      Real.sin (2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (k : ℝ))) =
      ∑ k ∈ Finset.range (r + 1),
        Real.sin ((k : ℝ) * (2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)))) :=
    Finset.sum_congr rfl fun k _ ↦ by ring_nf
  rw [hrew, sum_range_sin_mul r (two_pi_div_ne_two_pi_mul_int hn hdvd)]
  have htop : 2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((r : ℝ) + 1) / 2 =
      (m : ℝ) * Real.pi := by
    push_cast at hn0 ⊢
    field_simp [hn0]
  rw [htop, Real.sin_nat_mul_pi, mul_zero, zero_div]

/-- **Rational non-integer cosine sum vanishing**: for `n ≥ 2` and `¬ (n ∣ m)`,
`∑ k ∈ range n, cos (2π * (m / n) * k) = 0`. -/
theorem sum_range_cos_two_pi_div_mul_eq_zero {m n : ℕ} (hn : 2 ≤ n) (hdvd : ¬ (n ∣ m)) :
    (∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ))) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hrew : (∑ k ∈ Finset.range (r + 1),
      Real.cos (2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * (k : ℝ))) =
      ∑ k ∈ Finset.range (r + 1),
        Real.cos ((k : ℝ) * (2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)))) :=
    Finset.sum_congr rfl fun k _ ↦ by ring_nf
  rw [hrew, sum_range_cos_mul r (two_pi_div_ne_two_pi_mul_int hn hdvd)]
  have htop : 2 * Real.pi * ((m : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((r : ℝ) + 1) / 2 =
      (m : ℝ) * Real.pi := by
    push_cast at hn0 ⊢
    field_simp [hn0]
  rw [htop, Real.sin_nat_mul_pi, mul_zero, zero_div]

/-- Coprime specialization of `sum_range_sin_two_pi_div_mul_eq_zero`: for coprime `m, n` with
`n ≥ 2`, `∑ k ∈ range n, sin (2π * (m / n) * k) = 0`. -/
theorem sum_range_sin_two_pi_div_mul_eq_zero_of_coprime {m n : ℕ} (hn : 2 ≤ n)
    (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.range n, Real.sin (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ))) = 0 :=
  sum_range_sin_two_pi_div_mul_eq_zero hn fun hdvd ↦
    absurd (Nat.le_of_dvd zero_lt_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd)))
      (by omega)

/-- Coprime specialization of `sum_range_cos_two_pi_div_mul_eq_zero`: for coprime `m, n` with
`n ≥ 2`, `∑ k ∈ range n, cos (2π * (m / n) * k) = 0`. -/
theorem sum_range_cos_two_pi_div_mul_eq_zero_of_coprime {m n : ℕ} (hn : 2 ≤ n)
    (hcop : Nat.Coprime m n) :
    (∑ k ∈ Finset.range n, Real.cos (2 * Real.pi * ((m : ℝ) / (n : ℝ)) * (k : ℝ))) = 0 :=
  sum_range_cos_two_pi_div_mul_eq_zero hn fun hdvd ↦
    absurd (Nat.le_of_dvd zero_lt_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd)))
      (by omega)

private lemma integral_cos_two_pi_int_div_eq_zero {T : ℝ} (hT : 0 < T) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (2 * Real.pi / T * (k : ℝ) * t) = 0 := by
  have hc : 2 * Real.pi / T * (k : ℝ) ≠ 0 :=
    mul_ne_zero (div_ne_zero Real.two_pi_pos.ne' hT.ne') (Int.cast_ne_zero.mpr hk)
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, mul_zero,
    show 2 * Real.pi / T * (k : ℝ) * T = ((2 * k : ℤ) : ℝ) * Real.pi by
      push_cast; field_simp [hT.ne'],
    integral_cos, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero]

private lemma integral_sin_two_pi_int_div_eq_zero {T : ℝ} (hT : 0 < T) (k : ℤ) :
    ∫ t in (0 : ℝ)..T, Real.sin (2 * Real.pi / T * (k : ℝ) * t) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hc : 2 * Real.pi / T * (k : ℝ) ≠ 0 :=
      mul_ne_zero (div_ne_zero Real.two_pi_pos.ne' hT.ne') (Int.cast_ne_zero.mpr hk)
    rw [intervalIntegral.integral_comp_mul_left Real.sin hc, mul_zero,
      show 2 * Real.pi / T * (k : ℝ) * T = (k : ℝ) * (2 * Real.pi) by field_simp [hT.ne'],
      integral_sin, Real.cos_zero, Real.cos_int_mul_two_pi, sub_self, smul_zero]

private lemma harmonic_angle_add (T : ℝ) (m n : ℕ) (t : ℝ) :
    2 * Real.pi / T * (((n : ℤ) + m : ℤ) : ℝ) * t =
      2 * Real.pi / T * (n : ℝ) * t + 2 * Real.pi / T * (m : ℝ) * t := by
  push_cast; ring

private lemma harmonic_angle_sub (T : ℝ) (m n : ℕ) (t : ℝ) :
    2 * Real.pi / T * (((n : ℤ) - m : ℤ) : ℝ) * t =
      2 * Real.pi / T * (n : ℝ) * t - 2 * Real.pi / T * (m : ℝ) * t := by
  push_cast; ring

/-- **$L^2(0, T)$ orthogonality of distinct cosine harmonics**: for `T > 0` and `m ≠ n` in `ℕ`,
`∫ t in 0..T, cos (2π / T * n * t) * cos (2π / T * m * t) = 0`. -/
theorem integral_cos_two_pi_div_mul_cos_eq_zero {T : ℝ} (hT : 0 < T) {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..T,
      Real.cos (2 * Real.pi / T * (n : ℝ) * t) * Real.cos (2 * Real.pi / T * (m : ℝ) * t) = 0 := by
  have htrig : ∀ t : ℝ,
      Real.cos (2 * Real.pi / T * (n : ℝ) * t) * Real.cos (2 * Real.pi / T * (m : ℝ) * t) =
        (Real.cos (2 * Real.pi / T * (((n : ℤ) + m : ℤ) : ℝ) * t) +
          Real.cos (2 * Real.pi / T * (((n : ℤ) - m : ℤ) : ℝ) * t)) / 2 := fun t ↦ by
    rw [harmonic_angle_add, harmonic_angle_sub, Real.cos_add, Real.cos_sub]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cos_two_pi_int_div_eq_zero hT (by omega),
    integral_cos_two_pi_int_div_eq_zero hT (by omega), add_zero, zero_div]

/-- **$L^2(0, T)$ orthogonality of distinct sine harmonics**: for `T > 0` and `m ≠ n` in `ℕ`,
`∫ t in 0..T, sin (2π / T * n * t) * sin (2π / T * m * t) = 0`. -/
theorem integral_sin_two_pi_div_mul_sin_eq_zero {T : ℝ} (hT : 0 < T) {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..T,
      Real.sin (2 * Real.pi / T * (n : ℝ) * t) * Real.sin (2 * Real.pi / T * (m : ℝ) * t) = 0 := by
  have htrig : ∀ t : ℝ,
      Real.sin (2 * Real.pi / T * (n : ℝ) * t) * Real.sin (2 * Real.pi / T * (m : ℝ) * t) =
        (Real.cos (2 * Real.pi / T * (((n : ℤ) - m : ℤ) : ℝ) * t) -
          Real.cos (2 * Real.pi / T * (((n : ℤ) + m : ℤ) : ℝ) * t)) / 2 := fun t ↦ by
    rw [harmonic_angle_add, harmonic_angle_sub, Real.cos_add, Real.cos_sub]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_cos_two_pi_int_div_eq_zero hT (by omega),
    integral_cos_two_pi_int_div_eq_zero hT (by omega), sub_zero, zero_div]

/-- **$L^2(0, T)$ cross-orthogonality of sine and cosine harmonics**: for `T > 0` and all
`m, n : ℕ`, `∫ t in 0..T, sin (2π / T * n * t) * cos (2π / T * m * t) = 0`. -/
theorem integral_sin_two_pi_div_mul_cos_eq_zero {T : ℝ} (hT : 0 < T) (m n : ℕ) :
    ∫ t in (0 : ℝ)..T,
      Real.sin (2 * Real.pi / T * (n : ℝ) * t) * Real.cos (2 * Real.pi / T * (m : ℝ) * t) = 0 := by
  have htrig : ∀ t : ℝ,
      Real.sin (2 * Real.pi / T * (n : ℝ) * t) * Real.cos (2 * Real.pi / T * (m : ℝ) * t) =
        (Real.sin (2 * Real.pi / T * (((n : ℤ) + m : ℤ) : ℝ) * t) +
          Real.sin (2 * Real.pi / T * (((n : ℤ) - m : ℤ) : ℝ) * t)) / 2 := fun t ↦ by
    rw [harmonic_angle_add, harmonic_angle_sub, Real.sin_add, Real.sin_sub]; ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    integral_sin_two_pi_int_div_eq_zero hT _,
    integral_sin_two_pi_int_div_eq_zero hT _, add_zero, zero_div]

/-- **$L^2(0, T)$ orthogonality of complex exponential modes**: for `T > 0` and `m ≠ n` in `ℤ`,
`∫ t in 0..T, exp (2πi / T * n * t) * conj (exp (2πi / T * m * t)) = 0`. -/
theorem integral_exp_two_pi_I_div_mul_conj_eq_zero {T : ℝ} (hT : 0 < T) {m n : ℤ}
    (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..T,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) * (n : ℂ) * (t : ℂ)) *
        (starRingEnd ℂ)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) * (m : ℂ) * (t : ℂ))) = 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) * (((n - m : ℤ) : ℂ))
  have hc : c ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) ?_) ?_
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · exact Complex.ofReal_ne_zero.mpr hT.ne'
    · exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hmn.symm)
  have hrew : ∀ t : ℝ,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) * (n : ℂ) * (t : ℂ)) *
        (starRingEnd ℂ)
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (T : ℂ) * (m : ℂ) * (t : ℂ))) =
        Complex.exp (c * (t : ℂ)) := fun t ↦ by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [c, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast, Int.cast_sub]
    ring
  simp_rw [hrew]
  rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    show Complex.exp (c * (T : ℂ)) = 1 from Complex.exp_eq_one_iff.mpr ⟨n - m, by
      dsimp [c]
      have hTC : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
      field_simp [hTC]⟩,
    sub_self, zero_div]

end
end Papers.arxiv_2407_17144
