module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Computability.ComputableAnalysis.LeftComputableReal
public import PaperLib.Computability.ComputableAnalysis.SolovayReducibility
public import Mathlib.Order.LiminfLimsup

import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# Solovay Reducibility, Translation Functions, and Approximations

This module formalizes the core definitions and basic approximation infrastructure from Section 1
of Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals"
(`arXiv:2407.14445`):

- Computable approximations (`IsComputableApprox`), bridged to the canonical carrier
  `Computability.IsComputablyApproximableReal`, left-c.e. approximations (`IsLeftCEApprox`), and
  strict unit-interval left-c.e. approximations (`IsStrictUnitLeftCEApprox`), together with left
  cuts (`leftCut`, `unitLeftCut`) and the rational left-limit filter `ratLeftFilter`.
- Partial computable translation functions (`IsTranslationFn`, `IsMonotoneTranslationFn`) and
  Solovay reducibility (`SolovayRedVia`, `SolovayRedWithConst`, `SolovayRed`,
  `MonotoneSolovayRedWithConst`, `MonotoneSolovayRed`), including automatic left-limit convergence
  from the Solovay condition (`solovayRedVia_of_solovay_cond`).
- Existence of strictly increasing unit-interval left-c.e. approximations and computable bounded
  index-search primitives used in downstream characterizations.

## Main declarations

- `IsComputableApprox`, `isComputablyApproximableReal_iff_exists_isComputableApprox`,
  `IsLeftCEApprox`, `isLeftComputableReal_iff_exists_isLeftCEApprox`, `IsStrictUnitLeftCEApprox`,
  `leftCut`, `unitLeftCut`, `ratLeftFilter`, `ratLeftFilter_neBot`, `eventually_ratLeftFilter_iff`,
  `tendsto_ratLeftFilter_iff`, `tendsto_ratLeftFilter_of_strictApprox`, `partRatVal`.
- `IsTranslationFn`, `IsMonotoneTranslationFn`, `SolovayRedVia`, `SolovayRedWithConst`,
  `SolovayRed`, `MonotoneSolovayRedWithConst`, `MonotoneSolovayRed`,
  `solovayRedVia_of_solovay_cond`, `exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal`,
  `exists_strictMono_isStrictUnitLeftCEApprox`.
- `runningIndexMax`, `searchIndex`, `strictSearchIndex` and their computability/specification
  lemmas.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - Section 1 Preliminaries: `IsComputableApprox`,
    `isComputablyApproximableReal_iff_exists_isComputableApprox`, `IsLeftCEApprox`,
    `IsStrictUnitLeftCEApprox`, `leftCut`, `unitLeftCut`, `ratLeftFilter`, `partRatVal`,
    `IsTranslationFn`, `IsMonotoneTranslationFn`, `SolovayRedVia`, `SolovayRedWithConst`,
    `SolovayRed`, `MonotoneSolovayRedWithConst`, `MonotoneSolovayRed`,
    `solovayRedVia_of_solovay_cond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability

/-! ### Approximations, left cuts, and the rational left-limit filter -/

section BasicDefs

/-- A rational sequence $a : \mathbb{N} \to \mathbb{Q}$ is a computable approximation to
$\alpha \in \mathbb{R}$ if $a$ is computable and converges to $\alpha$. -/
def IsComputableApprox (a : ℕ → ℚ) (α : ℝ) : Prop :=
  Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)

/-- Unfolding identity for `IsComputableApprox`. -/
theorem isComputableApprox_def (a : ℕ → ℚ) (α : ℝ) :
    IsComputableApprox a α =
      (Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)) := by rfl

@[simp, grind =]
theorem isComputableApprox_iff {a : ℕ → ℚ} {α : ℝ} :
    IsComputableApprox a α ↔
      Computable a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α) := Iff.rfl

/-- A real number is computably approximable if and only if it admits a computable approximation. -/
theorem isComputablyApproximableReal_iff_exists_isComputableApprox {α : ℝ} :
    IsComputablyApproximableReal α ↔ ∃ a : ℕ → ℚ, IsComputableApprox a α :=
  isComputablyApproximableReal_iff

/-- A rational sequence $a : \mathbb{N} \to \mathbb{Q}$ is a left-c.e. approximation to
$\alpha \in \mathbb{R}$ if it is computable, nondecreasing, and converges to $\alpha$. -/
def IsLeftCEApprox (a : ℕ → ℚ) (α : ℝ) : Prop :=
  Computable a ∧ Monotone a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)

/-- Unfolding identity for `IsLeftCEApprox`. -/
theorem isLeftCEApprox_def (a : ℕ → ℚ) (α : ℝ) :
    IsLeftCEApprox a α =
      (Computable a ∧ Monotone a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)) := by rfl

@[simp, grind =]
theorem isLeftCEApprox_iff {a : ℕ → ℚ} {α : ℝ} :
    IsLeftCEApprox a α ↔
      Computable a ∧ Monotone a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α) := Iff.rfl

/-- A real number is left-computable if and only if it admits a left-c.e. approximation. -/
theorem isLeftComputableReal_iff_exists_isLeftCEApprox {α : ℝ} :
    IsLeftComputableReal α ↔ ∃ a : ℕ → ℚ, IsLeftCEApprox a α :=
  isLeftComputableReal_iff

/-- A rational sequence $a : \mathbb{N} \to \mathbb{Q}$ is a strict unit-interval left-c.e.
approximation to $\alpha \in \mathbb{R}$ if it is computable, nondecreasing, satisfies
$0 \le a_n < \alpha$ for every $n$, and converges to $\alpha$. -/
def IsStrictUnitLeftCEApprox (a : ℕ → ℚ) (α : ℝ) : Prop :=
  Computable a ∧ Monotone a ∧ (∀ n : ℕ, 0 ≤ a n ∧ (a n : ℝ) < α) ∧
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)

/-- Unfolding identity for `IsStrictUnitLeftCEApprox`. -/
theorem isStrictUnitLeftCEApprox_def (a : ℕ → ℚ) (α : ℝ) :
    IsStrictUnitLeftCEApprox a α =
      (Computable a ∧ Monotone a ∧ (∀ n : ℕ, 0 ≤ a n ∧ (a n : ℝ) < α) ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α)) := by rfl

@[simp, grind =]
theorem isStrictUnitLeftCEApprox_iff {a : ℕ → ℚ} {α : ℝ} :
    IsStrictUnitLeftCEApprox a α ↔
      Computable a ∧ Monotone a ∧ (∀ n : ℕ, 0 ≤ a n ∧ (a n : ℝ) < α) ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (nhds α) := Iff.rfl

/-- The left cut of $\alpha \in \mathbb{R}$: all rational numbers strictly smaller than $\alpha$. -/
def leftCut (α : ℝ) : Set ℚ := {q : ℚ | (q : ℝ) < α}

/-- Unfolding identity for `leftCut`. -/
theorem leftCut_def (α : ℝ) : leftCut α = {q : ℚ | (q : ℝ) < α} := by rfl

@[simp, grind =]
theorem mem_leftCut_iff {α : ℝ} {q : ℚ} : q ∈ leftCut α ↔ (q : ℝ) < α := Iff.rfl

/-- The nonnegative left cut of $\alpha \in \mathbb{R}$: all rational numbers in $[0, \alpha)$. -/
def unitLeftCut (α : ℝ) : Set ℚ := {q : ℚ | 0 ≤ q ∧ (q : ℝ) < α}

/-- Unfolding identity for `unitLeftCut`. -/
theorem unitLeftCut_def (α : ℝ) : unitLeftCut α = {q : ℚ | 0 ≤ q ∧ (q : ℝ) < α} := by rfl

@[simp, grind =]
theorem mem_unitLeftCut_iff {α : ℝ} {q : ℚ} : q ∈ unitLeftCut α ↔ 0 ≤ q ∧ (q : ℝ) < α := Iff.rfl

/-- The filter of rational numbers approaching $\beta \in \mathbb{R}$ strictly from the left,
obtained by pulling back `nhdsWithin β (Set.Iio β)` along `Rat.cast : ℚ → ℝ`. -/
def ratLeftFilter (β : ℝ) : Filter ℚ :=
  Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β))

/-- Unfolding identity for `ratLeftFilter`. -/
theorem ratLeftFilter_def (β : ℝ) :
    ratLeftFilter β = Filter.comap (Rat.cast : ℚ → ℝ) (nhdsWithin β (Set.Iio β)) := by rfl

/-- For every real number $\beta$, `ratLeftFilter β` is nontrivial (`NeBot`). -/
theorem ratLeftFilter_neBot (β : ℝ) : Filter.NeBot (ratLeftFilter β) := by
  rw [ratLeftFilter_def, Filter.comap_neBot_iff]
  intro t ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show β - ε < β by linarith)
  refine ⟨q, hsub ⟨?_, hq₂⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Eventuality along `ratLeftFilter β` means holding on all rationals in some open left
neighborhood $(\delta, \beta)$ with $\delta < \beta$. -/
theorem eventually_ratLeftFilter_iff {β : ℝ} {P : ℚ → Prop} :
    (∀ᶠ q : ℚ in ratLeftFilter β, P q) ↔
      ∃ δ : ℝ, δ < β ∧ ∀ q : ℚ, δ < (q : ℝ) → (q : ℝ) < β → P q := by
  rw [ratLeftFilter_def, Filter.eventually_comap]
  constructor
  · intro h
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp h
    refine ⟨β - ε, by linarith, fun q hq₁ hq₂ ↦ hsub ⟨?_, hq₂⟩ q rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨δ, hδ, hP⟩
    refine Metric.mem_nhdsWithin_iff.mpr ⟨β - δ, by linarith, fun x ⟨hx1, hx2⟩ q hqx ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx1
    exact hP q (by linarith) (hqx.symm ▸ hx2)

/-- Epsilon-delta characterization of convergence to $L \in \mathbb{R}$ along `ratLeftFilter β`. -/
theorem tendsto_ratLeftFilter_iff {f : ℚ → ℝ} {β L : ℝ} :
    Filter.Tendsto f (ratLeftFilter β) (nhds L) ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, δ < β ∧ ∀ q : ℚ, δ < (q : ℝ) → (q : ℝ) < β → |f q - L| < ε := by
  rw [Metric.tendsto_nhds]
  refine forall₂_congr fun ε _ ↦ ?_
  simpa only [Real.dist_eq] using
    (eventually_ratLeftFilter_iff (β := β) (P := fun q : ℚ ↦ |f q - L| < ε))

/-- Any rational sequence strictly below $\beta$ and converging to $\beta$ tends to
`ratLeftFilter β`. -/
theorem tendsto_ratLeftFilter_of_strictApprox {b : ℕ → ℚ} {β : ℝ}
    (hlt : ∀ n : ℕ, (b n : ℝ) < β)
    (htend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (nhds β)) :
    Filter.Tendsto b Filter.atTop (ratLeftFilter β) :=
  Filter.tendsto_comap_iff.mpr <|
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Filter.Eventually.of_forall hlt)

/-- Classical totalization of a partial rational function $g : \mathbb{Q} \rightharpoonup
\mathbb{Q}$ evaluating to $(g(q)).\mathrm{get}$ on the domain of $g$ and to $0$ outside it. -/
noncomputable def partRatVal (g : ℚ →. ℚ) (q : ℚ) : ℚ :=
  @dite ℚ (g q).Dom (Classical.propDecidable (g q).Dom) (fun h ↦ (g q).get h) (fun _ ↦ 0)

/-- Unfolding identity for `partRatVal`. -/
theorem partRatVal_def (g : ℚ →. ℚ) (q : ℚ) :
    partRatVal g q =
      @dite ℚ (g q).Dom (Classical.propDecidable (g q).Dom)
        (fun h ↦ (g q).get h) (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem partRatVal_eq_get {g : ℚ →. ℚ} {q : ℚ} (h : (g q).Dom) :
    partRatVal g q = (g q).get h := by
  rw [partRatVal_def]
  exact dite_eq_left_of_eq_true (eq_true h)

@[simp, grind =]
theorem partRatVal_of_not_dom {g : ℚ →. ℚ} {q : ℚ} (h : ¬ (g q).Dom) :
    partRatVal g q = 0 := by
  rw [partRatVal_def]
  exact dite_eq_right_of_eq_false (eq_false h)

/-- Whenever $q$ lies in the domain of $g$, `partRatVal g q` is a value of `g q`. -/
theorem partRatVal_mem {g : ℚ →. ℚ} {q : ℚ} (h : (g q).Dom) : partRatVal g q ∈ g q := by
  rw [partRatVal_eq_get h]
  exact Part.get_mem h

/-- A partial computable function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ is a translation
function from $\beta$ to $\alpha$ if $\beta > 0$ (so the nonnegative left cut $[0, \beta) \cap
\mathbb{Q}$ is nonempty and `g` is defined on all rationals in `[0, β)`), its domain and range lie
in $\mathbb{Q} \cap [0, 1)$, it maps $[0, \beta) \cap \mathbb{Q}$ into $(-\infty, \alpha)$, and
$\lim_{q \nearrow \beta} g(q) = \alpha$. -/
def IsTranslationFn (g : ℚ →. ℚ) (β α : ℝ) : Prop :=
  0 < β ∧
  Partrec g ∧
  (∀ q : ℚ, ∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ 0 ≤ (g q).get h ∧ (g q).get h < 1) ∧
  (∀ q : ℚ, 0 ≤ q → (q : ℝ) < β → ∃ h : (g q).Dom, ((g q).get h : ℝ) < α) ∧
  Filter.Tendsto (fun q : ℚ ↦ (partRatVal g q : ℝ)) (ratLeftFilter β) (nhds α)

/-- Unfolding identity for `IsTranslationFn`. -/
theorem isTranslationFn_def (g : ℚ →. ℚ) (β α : ℝ) :
    IsTranslationFn g β α =
      (0 < β ∧
        Partrec g ∧
        (∀ q : ℚ, ∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ 0 ≤ (g q).get h ∧ (g q).get h < 1) ∧
        (∀ q : ℚ, 0 ≤ q → (q : ℝ) < β → ∃ h : (g q).Dom, ((g q).get h : ℝ) < α) ∧
        Filter.Tendsto (fun q : ℚ ↦ (partRatVal g q : ℝ)) (ratLeftFilter β) (nhds α)) := by rfl

@[simp, grind =]
theorem isTranslationFn_iff {g : ℚ →. ℚ} {β α : ℝ} :
    IsTranslationFn g β α ↔
      0 < β ∧
      Partrec g ∧
      (∀ q : ℚ, ∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ 0 ≤ (g q).get h ∧ (g q).get h < 1) ∧
      (∀ q : ℚ, 0 ≤ q → (q : ℝ) < β → ∃ h : (g q).Dom, ((g q).get h : ℝ) < α) ∧
      Filter.Tendsto (fun q : ℚ ↦ (partRatVal g q : ℝ)) (ratLeftFilter β) (nhds α) := Iff.rfl

/-- Every translation function from `β` to `α` satisfies `0 < β` (and `0 < α`). -/
theorem IsTranslationFn.pos_left {g : ℚ →. ℚ} {β α : ℝ} (hg : IsTranslationFn g β α) :
    0 < β :=
  hg.1

/-- Every translation function from `β` to `α` satisfies `0 < α` (since `0 ≤ g(0) < α`). -/
theorem IsTranslationFn.pos_right {g : ℚ →. ℚ} {β α : ℝ} (hg : IsTranslationFn g β α) :
    0 < α := by
  obtain ⟨hβ, _, hunit, hdom, _⟩ := isTranslationFn_iff.mp hg
  obtain ⟨h0, h0α⟩ := hdom 0 le_rfl (by simpa using hβ)
  exact lt_of_le_of_lt (Rat.cast_nonneg.mpr (hunit 0 h0).2.2.1) h0α

/-- Every translation function from `β` to `α` halts eventually along `ratLeftFilter β`. -/
theorem IsTranslationFn.eventually_dom {g : ℚ →. ℚ} {β α : ℝ} (hg : IsTranslationFn g β α) :
    ∀ᶠ q : ℚ in ratLeftFilter β, (g q).Dom := by
  obtain ⟨hβ, _, _, hdom, _⟩ := isTranslationFn_iff.mp hg
  exact eventually_ratLeftFilter_iff.mpr
    ⟨0, hβ, fun q hq0 hqβ ↦ (hdom q (Rat.cast_nonneg.mp hq0.le) hqβ).1⟩

/-- A translation function $g$ from $\beta$ to $\alpha$ is monotone (nondecreasing) if
$p \le q$ implies $g(p) \le g(q)$ whenever both $g(p)$ and $g(q)$ are defined. -/
def IsMonotoneTranslationFn (g : ℚ →. ℚ) (β α : ℝ) : Prop :=
  IsTranslationFn g β α ∧
  ∀ ⦃p q : ℚ⦄ (hp : (g p).Dom) (hq : (g q).Dom), p ≤ q → (g p).get hp ≤ (g q).get hq

/-- Unfolding identity for `IsMonotoneTranslationFn`. -/
theorem isMonotoneTranslationFn_def (g : ℚ →. ℚ) (β α : ℝ) :
    IsMonotoneTranslationFn g β α =
      (IsTranslationFn g β α ∧
        ∀ ⦃p q : ℚ⦄ (hp : (g p).Dom) (hq : (g q).Dom),
          p ≤ q → (g p).get hp ≤ (g q).get hq) := by rfl

@[simp, grind =]
theorem isMonotoneTranslationFn_iff {g : ℚ →. ℚ} {β α : ℝ} :
    IsMonotoneTranslationFn g β α ↔
      IsTranslationFn g β α ∧
      ∀ ⦃p q : ℚ⦄ (hp : (g p).Dom) (hq : (g q).Dom),
        p ≤ q → (g p).get hp ≤ (g q).get hq := Iff.rfl

/-- A real $\alpha$ is Solovay reducible to $\beta$ with Solovay constant $c$ via $g$ if $g$ is a
translation function from $\beta$ to $\alpha$ satisfying $0 < \alpha - g(q) < c(\beta - q)$ for all
rationals $q \in [0, \beta)$. -/
def SolovayRedVia (α β c : ℝ) (g : ℚ →. ℚ) : Prop :=
  IsTranslationFn g β α ∧
  ∀ q : ℚ, 0 ≤ q → (q : ℝ) < β →
    ∃ h : (g q).Dom, 0 < α - ((g q).get h : ℝ) ∧ α - ((g q).get h : ℝ) < c * (β - (q : ℝ))

/-- Unfolding identity for `SolovayRedVia`. -/
theorem solovayRedVia_def (α β c : ℝ) (g : ℚ →. ℚ) :
    SolovayRedVia α β c g =
      (IsTranslationFn g β α ∧
        ∀ q : ℚ, 0 ≤ q → (q : ℝ) < β →
          ∃ h : (g q).Dom,
            0 < α - ((g q).get h : ℝ) ∧ α - ((g q).get h : ℝ) < c * (β - (q : ℝ))) := by rfl

@[simp, grind =]
theorem solovayRedVia_iff {α β c : ℝ} {g : ℚ →. ℚ} :
    SolovayRedVia α β c g ↔
      IsTranslationFn g β α ∧
      ∀ q : ℚ, 0 ≤ q → (q : ℝ) < β →
        ∃ h : (g q).Dom,
          0 < α - ((g q).get h : ℝ) ∧ α - ((g q).get h : ℝ) < c * (β - (q : ℝ)) := Iff.rfl

/-- A real $\alpha$ is Solovay reducible to $\beta$ with Solovay constant $c$ if some translation
function witnesses `SolovayRedVia α β c`. -/
def SolovayRedWithConst (α β c : ℝ) : Prop :=
  ∃ g : ℚ →. ℚ, SolovayRedVia α β c g

/-- Unfolding identity for `SolovayRedWithConst`. -/
theorem solovayRedWithConst_def (α β c : ℝ) :
    SolovayRedWithConst α β c = (∃ g : ℚ →. ℚ, SolovayRedVia α β c g) := by rfl

@[simp, grind =]
theorem solovayRedWithConst_iff {α β c : ℝ} :
    SolovayRedWithConst α β c ↔ ∃ g : ℚ →. ℚ, SolovayRedVia α β c g := Iff.rfl

/-- A real $\alpha$ is Solovay reducible to $\beta$ if there exists a real Solovay constant $c$
witnessing `SolovayRedWithConst α β c`. -/
def SolovayRed (α β : ℝ) : Prop :=
  ∃ c : ℝ, SolovayRedWithConst α β c

/-- Unfolding identity for `SolovayRed`. -/
theorem solovayRed_def (α β : ℝ) :
    SolovayRed α β = (∃ c : ℝ, SolovayRedWithConst α β c) := by rfl

@[simp, grind =]
theorem solovayRed_iff {α β : ℝ} :
    SolovayRed α β ↔ ∃ c : ℝ, SolovayRedWithConst α β c := Iff.rfl

/-- A real $\alpha$ is monotonically Solovay reducible to $\beta$ with constant $c$ if some
monotone translation function witnesses `SolovayRedVia α β c`. -/
def MonotoneSolovayRedWithConst (α β c : ℝ) : Prop :=
  ∃ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α ∧ SolovayRedVia α β c g

/-- Unfolding identity for `MonotoneSolovayRedWithConst`. -/
theorem monotoneSolovayRedWithConst_def (α β c : ℝ) :
    MonotoneSolovayRedWithConst α β c =
      (∃ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α ∧ SolovayRedVia α β c g) := by rfl

@[simp, grind =]
theorem monotoneSolovayRedWithConst_iff {α β c : ℝ} :
    MonotoneSolovayRedWithConst α β c ↔
      ∃ g : ℚ →. ℚ, IsMonotoneTranslationFn g β α ∧ SolovayRedVia α β c g := Iff.rfl

/-- A real $\alpha$ is monotonically Solovay reducible to $\beta$ if there exists a real constant
$c$ witnessing `MonotoneSolovayRedWithConst α β c`. -/
def MonotoneSolovayRed (α β : ℝ) : Prop :=
  ∃ c : ℝ, MonotoneSolovayRedWithConst α β c

/-- Unfolding identity for `MonotoneSolovayRed`. -/
theorem monotoneSolovayRed_def (α β : ℝ) :
    MonotoneSolovayRed α β = (∃ c : ℝ, MonotoneSolovayRedWithConst α β c) := by rfl

@[simp, grind =]
theorem monotoneSolovayRed_iff {α β : ℝ} :
    MonotoneSolovayRed α β ↔ ∃ c : ℝ, MonotoneSolovayRedWithConst α β c := Iff.rfl

/-- Any partial computable function $g : \mathbb{Q} \rightharpoonup \mathbb{Q}$ restricted to
$[0, 1)$ that satisfies the Solovay condition $0 < \alpha - g(q) < c(\beta - q)$ for all
$q \in [0, \beta) \cap \mathbb{Q}$ (with $\beta > 0$) automatically satisfies
$\lim_{q \nearrow \beta} g(q) = \alpha$ and therefore witnesses `SolovayRedVia α β c g`. -/
theorem solovayRedVia_of_solovay_cond {α β c : ℝ} {g : ℚ →. ℚ}
    (hβ : 0 < β) (hg : Partrec g)
    (hunit : ∀ q : ℚ, ∀ h : (g q).Dom, 0 ≤ q ∧ q < 1 ∧ 0 ≤ (g q).get h ∧ (g q).get h < 1)
    (hsol : ∀ q : ℚ, 0 ≤ q → (q : ℝ) < β →
      ∃ h : (g q).Dom, 0 < α - ((g q).get h : ℝ) ∧ α - ((g q).get h : ℝ) < c * (β - (q : ℝ))) :
    SolovayRedVia α β c g := by
  refine ⟨⟨hβ, hg, hunit, fun q hq0 hqβ ↦ ?_, ?_⟩, hsol⟩
  · obtain ⟨h, hpos, _⟩ := hsol q hq0 hqβ
    exact ⟨h, by linarith⟩
  · have hcast : Filter.Tendsto (fun q : ℚ ↦ (q : ℝ)) (ratLeftFilter β) (nhds β) :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mono_left
        (Filter.tendsto_comap (f := (Rat.cast : ℚ → ℝ)))
    have hlow : Filter.Tendsto (fun q : ℚ ↦ α - c * (β - (q : ℝ))) (ratLeftFilter β) (nhds α) := by
      have h : Filter.Tendsto (fun q : ℚ ↦ α - c * (β - (q : ℝ))) (ratLeftFilter β)
          (nhds (α - c * (β - β))) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hcast))
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · rw [eventually_ratLeftFilter_iff]
      refine ⟨0, hβ, fun q hq0 hqβ ↦ ?_⟩
      obtain ⟨h, _, hlt⟩ := hsol q (Rat.cast_nonneg.mp hq0.le) hqβ
      rw [partRatVal_eq_get h]
      linarith
    · rw [eventually_ratLeftFilter_iff]
      refine ⟨0, hβ, fun q hq0 hqβ ↦ ?_⟩
      obtain ⟨h, hpos, _⟩ := hsol q (Rat.cast_nonneg.mp hq0.le) hqβ
      rw [partRatVal_eq_get h]
      linarith

/-- Every left-computable real $\alpha \in (0, 1)$ admits a strictly increasing strict
unit-interval left-c.e. approximation. -/
theorem exists_strictMono_isStrictUnitLeftCEApprox {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlce : IsLeftComputableReal α) :
    ∃ a : ℕ → ℚ, StrictMono a ∧ IsStrictUnitLeftCEApprox a α := by
  obtain ⟨a₀, ha₀_comp, ha₀_strict, ha₀_tend⟩ := isLeftComputableReal_iff_strictMono.mp hlce
  have ha₀_lt : ∀ n : ℕ, (a₀ n : ℝ) < α := fun n ↦ by
    have hle : (a₀ (n + 1) : ℝ) ≤ α :=
      ge_of_tendsto ha₀_tend
        ((Filter.eventually_ge_atTop (n + 1)).mono fun m hm ↦ by
          exact_mod_cast ha₀_strict.monotone hm)
    exact lt_of_lt_of_le (Rat.cast_lt.mpr (ha₀_strict (Nat.lt_succ_self n))) hle
  obtain ⟨N, hN⟩ := (ha₀_tend.eventually (lt_mem_nhds hα.1)).exists
  refine ⟨fun n ↦ a₀ (n + N), fun m n hmn ↦ ha₀_strict (by omega),
    ha₀_comp.comp (Primrec.nat_add.to_comp.comp Computable.id (Computable.const N)),
    fun m n hmn ↦ ha₀_strict.monotone (by omega), fun n ↦ ⟨?_, ha₀_lt (n + N)⟩,
    ha₀_tend.comp (Filter.tendsto_add_atTop_nat N)⟩
  have h0N : (0 : ℚ) ≤ a₀ N := Rat.cast_nonneg.mp hN.le
  exact h0N.trans (ha₀_strict.monotone (Nat.le_add_left N n))

/-- Every left-computable real $\alpha \in (0, 1)$ admits a strict unit-interval left-c.e.
approximation. -/
theorem exists_isStrictUnitLeftCEApprox_of_isLeftComputableReal {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hlce : IsLeftComputableReal α) :
    ∃ a : ℕ → ℚ, IsStrictUnitLeftCEApprox a α :=
  let ⟨a, _, ha⟩ := exists_strictMono_isStrictUnitLeftCEApprox hα hlce
  ⟨a, ha⟩

end BasicDefs

/-! ### Shared computable helpers and index-search primitives -/

section Helpers

/-- Decidable rational inequality `f x ≤ g x` is computable when `f` and `g` are computable. -/
theorem computable_decide_rat_le {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable fun x ↦ decide (f x ≤ g x) := by
  have hpred : ComputablePred fun x : α ↦ f x ≤ g x :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  exact hpred.decide.of_eq fun x ↦ by
    classical
    by_cases h : f x ≤ g x <;> simp [h]

/-- Decidable strict rational inequality `f x < g x` is computable when `f` and `g` are
computable. -/
theorem computable_decide_rat_lt {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) :
    Computable fun x ↦ decide (f x < g x) := by
  have hpred : ComputablePred fun x : α ↦ f x < g x :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
  exact hpred.decide.of_eq fun x ↦ by
    classical
    by_cases h : f x < g x <;> simp [h]

/-- Pointwise Boolean conjunction of two computable `Bool`-valued functions is computable. -/
theorem computable_bool_and {α : Type*} [Primcodable α] {p q : α → Bool}
    (hp : Computable p) (hq : Computable q) :
    Computable fun x ↦ p x && q x :=
  (Computable.cond hp hq (Computable.const false)).of_eq fun x ↦ by cases p x <;> rfl

/-- Composition of a total computable rational sequence with a partial computable `g` that halts on
its range yields a total computable sequence `fun n ↦ partRatVal g (b n)`. -/
theorem computable_partRatVal_comp {g : ℚ →. ℚ} {b : ℕ → ℚ}
    (hg : Partrec g) (hb : Computable b) (hdom : ∀ n : ℕ, (g (b n)).Dom) :
    Computable fun n ↦ partRatVal g (b n) :=
  (hg.comp hb.partrec).of_eq_tot fun n ↦ partRatVal_mem (hdom n)

/-- Nondecreasing envelope `n ↦ max (runningIndexMax f (n - 1)) (max (f n) n)` majorizing both
`f` and `id`. -/
def runningIndexMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n + 1 => Max.max (runningIndexMax f n) (Max.max (f (n + 1)) (n + 1))

/-- Base equation for `runningIndexMax`. -/
@[simp]
theorem runningIndexMax_zero (f : ℕ → ℕ) : runningIndexMax f 0 = f 0 := by rfl

/-- Step equation for `runningIndexMax`. -/
@[simp]
theorem runningIndexMax_succ (f : ℕ → ℕ) (n : ℕ) :
    runningIndexMax f (n + 1) =
      Max.max (runningIndexMax f n) (Max.max (f (n + 1)) (n + 1)) := by rfl

/-- `runningIndexMax f` is computable whenever `f` is computable. -/
theorem computable_runningIndexMax {f : ℕ → ℕ} (hf : Computable f) :
    Computable (runningIndexMax f) := by
  have hstep : Computable fun p : ℕ × (ℕ × ℕ) ↦
      Max.max p.2.2 (Max.max (f (p.2.1 + 1)) (p.2.1 + 1)) :=
    Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.nat_max.to_comp.comp
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
        (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.id (Computable.const (f 0)) hstep.to₂).of_eq fun n ↦ ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun v ↦ Max.max v (Max.max (f (n + 1)) (n + 1))) ih

/-- `runningIndexMax f` is monotone. -/
theorem monotone_runningIndexMax (f : ℕ → ℕ) : Monotone (runningIndexMax f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- `runningIndexMax f` majorizes `f`. -/
theorem le_runningIndexMax_apply (f : ℕ → ℕ) : ∀ n : ℕ, f n ≤ runningIndexMax f n
  | 0 => le_rfl
  | _ + 1 => (le_max_left _ _).trans (le_max_right _ _)

/-- `runningIndexMax f` majorizes the identity on `ℕ`. -/
theorem self_le_runningIndexMax (f : ℕ → ℕ) : ∀ n : ℕ, n ≤ runningIndexMax f n
  | 0 => Nat.zero_le _
  | _ + 1 => (le_max_right _ _).trans (le_max_right _ _)

/-- Generic total-predicate rational search on $[0, 1) \cap \mathbb{Q}$: returns the least index
$m$ satisfying `P q m` when $0 \le q < 1$, and diverges otherwise. -/
def searchIndex (P : ℚ → ℕ → Bool) (q : ℚ) : Part ℕ :=
  Nat.rfind (fun m : ℕ ↦ Part.some (decide (0 ≤ q) && decide (q < 1) && P q m) : ℕ →. Bool)

/-- Unfolding identity for `searchIndex`. -/
theorem searchIndex_def (P : ℚ → ℕ → Bool) (q : ℚ) :
    searchIndex P q =
      Nat.rfind
        (fun m : ℕ ↦ Part.some (decide (0 ≤ q) && decide (q < 1) && P q m) : ℕ →. Bool) := by
  rfl

/-- `searchIndex P` is partial computable whenever `P` is computable. -/
theorem partrec_searchIndex {P : ℚ → ℕ → Bool} (hP : Computable₂ P) :
    Partrec (searchIndex P) := by
  have hpred : Computable₂ fun (q : ℚ) (m : ℕ) ↦
      decide (0 ≤ q) && decide (q < 1) && P q m :=
    Computable₂.mk <| computable_bool_and
      (computable_bool_and
        (computable_decide_rat_le (Computable.const 0) Computable.fst)
        (computable_decide_rat_lt Computable.fst (Computable.const 1)))
      hP
  exact Partrec.rfind hpred.partrec₂

/-- Domain characterization for `searchIndex`. -/
theorem searchIndex_dom_iff {P : ℚ → ℕ → Bool} {q : ℚ} :
    (searchIndex P q).Dom ↔ 0 ≤ q ∧ q < 1 ∧ ∃ m : ℕ, P q m = true := by
  rw [searchIndex_def]
  rw [Nat.rfind_dom (p := fun m : ℕ ↦ Part.some (decide (0 ≤ q) && decide (q < 1) && P q m))]
  constructor
  · rintro ⟨m, hm, _⟩
    have htrue : (decide (0 ≤ q) && decide (q < 1) && P q m) = true :=
      (Part.mem_some_iff.mp hm).symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    exact ⟨htrue.1.1, htrue.1.2, m, htrue.2⟩
  · rintro ⟨h0, h1, m, hm⟩
    refine ⟨m, ?_, fun {k} _ ↦ ?_⟩
    · simp [h0, h1, hm]
    · simp

/-- Specification of the witness index returned by `searchIndex P q`. -/
theorem searchIndex_spec {P : ℚ → ℕ → Bool} {q : ℚ} (h : (searchIndex P q).Dom) :
    0 ≤ q ∧ q < 1 ∧ P q ((searchIndex P q).get h) = true ∧
      ∀ k : ℕ, k < (searchIndex P q).get h → P q k = false := by
  have hmem : (searchIndex P q).get h ∈ searchIndex P q := Part.get_mem h
  dsimp only [searchIndex] at hmem
  have htrue : (decide (0 ≤ q) && decide (q < 1) && P q ((searchIndex P q).get h)) = true :=
    (Part.mem_some_iff.mp (Nat.rfind_spec hmem)).symm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
  refine ⟨htrue.1.1, htrue.1.2, htrue.2, fun k hk ↦ ?_⟩
  have hfalse : (decide (0 ≤ q) && decide (q < 1) && P q k) = false :=
    (Part.mem_some_iff.mp (Nat.rfind_min hmem hk)).symm
  simp only [htrue.1.1, decide_true, htrue.1.2, Bool.true_and] at hfalse
  exact hfalse

/-- Strict index search along a rational sequence `b`: finds the least `m` with `q < b m`
on `0 ≤ q < 1`. -/
def strictSearchIndex (b : ℕ → ℚ) : ℚ →. ℕ :=
  searchIndex fun q m ↦ decide (q < b m)

/-- Unfolding identity for `strictSearchIndex`. -/
theorem strictSearchIndex_def (b : ℕ → ℚ) (q : ℚ) :
    strictSearchIndex b q = searchIndex (fun q m ↦ decide (q < b m)) q := by rfl

/-- `strictSearchIndex b` is partial computable whenever `b` is computable. -/
theorem partrec_strictSearchIndex {b : ℕ → ℚ} (hb : Computable b) :
    Partrec (strictSearchIndex b) :=
  partrec_searchIndex <| Computable₂.mk <|
    computable_decide_rat_lt Computable.fst (hb.comp Computable.snd)

/-- Domain characterization for `strictSearchIndex`. -/
theorem strictSearchIndex_dom_iff {b : ℕ → ℚ} {q : ℚ} :
    (strictSearchIndex b q).Dom ↔ 0 ≤ q ∧ q < 1 ∧ ∃ m : ℕ, q < b m := by
  rw [strictSearchIndex_def]
  simpa only [decide_eq_true_eq] using
    (searchIndex_dom_iff (P := fun q m ↦ decide (q < b m)) (q := q))

/-- Specification of the witness index returned by `strictSearchIndex b q`. -/
theorem strictSearchIndex_spec {b : ℕ → ℚ} {q : ℚ} (h : (strictSearchIndex b q).Dom) :
    0 ≤ q ∧ q < 1 ∧ q < b ((strictSearchIndex b q).get h) ∧
      ∀ k : ℕ, k < (strictSearchIndex b q).get h → b k ≤ q := by
  have h' : (searchIndex (fun q m ↦ decide (q < b m)) q).Dom := h
  obtain ⟨h0, h1, hlt, hmin⟩ := searchIndex_spec h'
  exact ⟨h0, h1, of_decide_eq_true hlt, fun k hk ↦ not_lt.mp (of_decide_eq_false (hmin k hk))⟩

end Helpers

end Papers.arxiv_2407_14445
