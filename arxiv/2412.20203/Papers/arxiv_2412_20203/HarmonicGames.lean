module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Legacci, Panayotis Mertikopoulos,
   Christos H. Papadimitriou, Georgios Piliouras, Bary S. R. Pradelski, "No-regret learning in
   harmonic games: Extrapolation in the face of conflicting interests", arXiv:2412.20203 (v1),
   https://arxiv.org/abs/2412.20203. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20203.Defs
public import PaperLib.Optimization.GameTheory.ZeroSum
public import PaperLib.Optimization.GameTheory.PotentialGame
public import Mathlib.Basic.Real.Sign

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Harmonic Games for `arXiv:2412.20203v1`

This module formalizes the game-theoretic characterizations, equivalences, examples, and
zero-sum bridges for harmonic games from `Body/Prelims.tex` and `Appendix/App-Harmonic.tex` of
Legacci, Mertikopoulos, Papadimitriou, Piliouras, and Pradelski (2024), *"No-regret learning in
harmonic games: Extrapolation in the face of conflicting interests"* (`arXiv:2412.20203v1`).

## Main declarations

- **Measures, comeasures, and `(μ, γ)`-harmonic games**: `IsProbabilityMeasure`,
  `IsUniformMeasure`, `uniformComeasure`, `IsUniformComeasure`, `IsHarmonicWithComeasure`,
  `isHarmonicWithComeasure_of_isUniformComeasure`, `isHarmonicWith_iff_uniformComeasure`.
- **Preference and strategic equivalence**: `IsPreferenceEquivalent`,
  `isPreferenceEquivalent_iff_sub_order`, `isPreferenceEquivalent_iff_order`,
  `IsStrategicallyEquivalent`, `IsStrategicallyEquivalent.isPreferenceEquivalent`,
  `isHarmonicWithComeasure_preference_equivalent`,
  `exists_isHarmonicWith_not_isPreferenceEquivalent_mul_measure`.
- **Mixed characterization and strategic centers**: `harmonic_mixed_iff`,
  `isHarmonic_iff_exists_strategicCenter`, `IsStrategicCenter.isStrategyMixedNE`,
  `IsHarmonicWith.normalizedMeasureVec_isStrategyMixedNE`, and the pure-coordination
  non-converse witness (`coordPayoff`, `coordCenter`, `isStrategyMixedNE_coordPayoff_coordCenter`,
  `not_isHarmonic_coordPayoff`, `not_exists_isStrategicCenter_coordPayoff`).
- **Siege harmonic game example**: parametric (`siegePayoff`, `siegeMeasure`, `siegeWeights`,
  `siegeCenter`, `isHarmonicWith_siege`, `isStrategicCenter_siege`, `isStrategyMixedNE_siege`)
  and numerical `(1, 3, 2, 2, 4)` (`siegeNumericPayoff`, `siegeNumericMeasure`,
  `siegeNumericWeights`, `siegeNumericCenter`, `isHarmonicWith_siegeNumeric`,
  `isStrategicCenter_siegeNumeric`, `siegeNumeric_orthogonal`).
- **Non-strategic games, potential separation, and zero-sum bridges**: `IsNonStrategicGame`,
  `isStrategicallyEquivalent_iff_sub_isNonStrategicGame`,
  `isNonStrategicGame_of_isHarmonic_of_isExactPotential`,
  `exists_isStrategicallyEquivalent_zeroSum_of_measureMass_eq`,
  `exists_isStrategicallyEquivalent_zeroSum_of_isProbabilityMeasure`, `strategyIntMeasure`,
  `isHarmonicWith_of_equiv_finTwo_zeroSum_isStrategyMixedNE`,
  `isHarmonicWith_of_card_two_zeroSum_isStrategyMixedNE`,
  `isHarmonicWith_of_twoPlayer_zeroSum_isStrategyMixedNE`,
  `isHarmonicWith_zeroSumPayoff_isStrategyMixedNE`.

## Source correspondence

- `Appendix/App-Harmonic.tex:28-44` (`def:meas-comeas`, `eq:harmonic-measure-comeasure`):
  `IsProbabilityMeasure`, `IsUniformMeasure`, `uniformComeasure`, `IsUniformComeasure`,
  `IsHarmonicWithComeasure`, `isHarmonicWith_iff_uniformComeasure`.
- `Appendix/App-Harmonic.tex:50-103` (`eq:ordinal-strat-equiv`, `eq:strat-equiv`,
  `lemma:harmonic-preference-equivalence`): `IsPreferenceEquivalent`, `IsStrategicallyEquivalent`,
  `IsStrategicallyEquivalent.isPreferenceEquivalent`,
  `isHarmonicWithComeasure_preference_equivalent`,
  `exists_isHarmonicWith_not_isPreferenceEquivalent_mul_measure`.
- `Appendix/App-Harmonic.tex:120-197` (`lemma:harmonic-mixed`, `eq:harmonic-mixed`,
  `prop:harmonic-center`, `eq:harmonic-center`): `harmonic_mixed_iff`,
  `isHarmonic_iff_exists_strategicCenter`, `IsStrategicCenter.isStrategyMixedNE`,
  `coordPayoff`, `isStrategyMixedNE_coordPayoff_coordCenter`, `not_isHarmonic_coordPayoff`.
- `Appendix/App-Harmonic.tex:199-300` (`ex:harmonic-game`, `eq:example-harmonic-payoff`,
  `HarmonicGame-22-Siege.pdf`): `siegePayoff`, `siegeMeasure`, `siegeWeights`, `siegeCenter`,
  `isHarmonicWith_siege`, `isStrategicCenter_siege`, `siegeNumericPayoff`,
  `isHarmonicWith_siegeNumeric`, `siegeNumeric_orthogonal`.
- `Body/Prelims.tex:104-110, 145`, `Appendix/App-Harmonic.tex:316-374` (`def:non-strategic-game`,
  `lemma:strat-equiv-iff-difference-non-strategic`, `eq:2zs-is-harmonic`): `IsNonStrategicGame`,
  `isStrategicallyEquivalent_iff_sub_isNonStrategicGame`,
  `isNonStrategicGame_of_isHarmonic_of_isExactPotential`,
  `exists_isStrategicallyEquivalent_zeroSum_of_measureMass_eq`,
  `exists_isStrategicallyEquivalent_zeroSum_of_isProbabilityMeasure`,
  `isHarmonicWith_of_twoPlayer_zeroSum_isStrategyMixedNE`,
  `isHarmonicWith_zeroSumPayoff_isStrategyMixedNE`.
-/

public section

noncomputable section

open Finset Function Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_20203

private lemma fin_two_eq (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

section MeasureAndComeasure

variable {ι : Type*} {A : ι → Type*}

/-- A game measure $\mu$ is a **uniform measure** (`def:meas-comeas`) if
$\mu_{i \alpha_i} = 1$ for all players $i$ and pure actions $\alpha_i$. -/
@[expose] def IsUniformMeasure (μ : GameMeasure A) : Prop :=
  ∀ i a, μ.weights i a = 1

/-- Unfolding formula for `IsUniformMeasure`. -/
theorem isUniformMeasure_def (μ : GameMeasure A) :
    IsUniformMeasure μ = (∀ i a, μ.weights i a = 1) :=
  rfl

/-- Logical characterization of `IsUniformMeasure`. -/
@[simp, grind =]
theorem isUniformMeasure_iff {μ : GameMeasure A} :
    IsUniformMeasure μ ↔ ∀ i a, μ.weights i a = 1 :=
  Iff.rfl

/-- `uniformMeasure A` satisfies `IsUniformMeasure`. -/
theorem isUniformMeasure_uniformMeasure : IsUniformMeasure (uniformMeasure A) :=
  fun _ _ ↦ rfl

/-- The uniform comeasure $\gamma_{i, \alpha_{-i}} = 1$ (`def:meas-comeas`). -/
@[expose] def uniformComeasure (A : ι → Type*) : GameComeasure A where
  weights _ _ := 1
  pos _ _ := one_pos
  indep _ _ _ := rfl

/-- A game comeasure $\gamma$ is a **uniform comeasure** (`def:meas-comeas`) if
$\gamma_{i, \alpha_{-i}} = 1$ for all players $i$ and pure action profiles $\alpha$. -/
@[expose] def IsUniformComeasure (γ : GameComeasure A) : Prop :=
  ∀ i a, γ.weights i a = 1

/-- Unfolding formula for `IsUniformComeasure`. -/
theorem isUniformComeasure_def (γ : GameComeasure A) :
    IsUniformComeasure γ = (∀ i a, γ.weights i a = 1) :=
  rfl

/-- Logical characterization of `IsUniformComeasure`. -/
@[simp, grind =]
theorem isUniformComeasure_iff {γ : GameComeasure A} :
    IsUniformComeasure γ ↔ ∀ i a, γ.weights i a = 1 :=
  Iff.rfl

/-- `uniformComeasure A` satisfies `IsUniformComeasure`. -/
theorem isUniformComeasure_uniformComeasure : IsUniformComeasure (uniformComeasure A) :=
  fun _ _ ↦ rfl

section FintypeMeasures

variable [∀ i, Fintype (A i)]

/-- A game measure $\mu$ is a **probability measure** (`def:meas-comeas`) if each player's
measure has total mass $m_i = 1$. -/
@[expose] def IsProbabilityMeasure (μ : GameMeasure A) : Prop :=
  ∀ i, measureMass μ i = 1

/-- Unfolding formula for `IsProbabilityMeasure`. -/
theorem isProbabilityMeasure_def (μ : GameMeasure A) :
    IsProbabilityMeasure μ = (∀ i, measureMass μ i = 1) :=
  rfl

/-- Logical characterization of `IsProbabilityMeasure`. -/
@[simp, grind =]
theorem isProbabilityMeasure_iff {μ : GameMeasure A} :
    IsProbabilityMeasure μ ↔ ∀ i, measureMass μ i = 1 :=
  Iff.rfl

/-- Any game measure satisfying `IsUniformMeasure` yields the same harmonicity predicate as
`IsUniformHarmonic`. -/
theorem isHarmonicWith_of_isUniformMeasure [Fintype ι] [DecidableEq ι]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} (hμ : IsUniformMeasure μ) :
    IsHarmonicWith u μ ↔ IsUniformHarmonic u := by
  simp only [isHarmonicWith_def, isUniformHarmonic_iff, isUniformMeasure_iff.mp hμ, one_mul]

/-- A finite game $u$ is **$(\\mu, \\gamma)$-harmonic** (`eq:harmonic-measure-comeasure`) if
`∑ i, ∑ b, μ.weights i b * γ.weights i a * (u i a - u i (Function.update a i b)) = 0`
for all pure action profiles `a`. -/
@[expose] def IsHarmonicWithComeasure [Fintype ι] [DecidableEq ι]
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) (γ : GameComeasure A) : Prop :=
  ∀ a : ∀ j, A j,
    ∑ i : ι, ∑ b : A i,
      μ.weights i b * γ.weights i a * (u i a - u i (Function.update a i b)) = 0

/-- Unfolding formula for `IsHarmonicWithComeasure`. -/
theorem isHarmonicWithComeasure_def [Fintype ι] [DecidableEq ι]
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) (γ : GameComeasure A) :
    IsHarmonicWithComeasure u μ γ =
      (∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i,
        μ.weights i b * γ.weights i a * (u i a - u i (Function.update a i b)) = 0) :=
  rfl

/-- Logical characterization of `IsHarmonicWithComeasure`. -/
theorem isHarmonicWithComeasure_iff [Fintype ι] [DecidableEq ι]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {γ : GameComeasure A} :
    IsHarmonicWithComeasure u μ γ ↔
      ∀ a : ∀ j, A j, ∑ i : ι, ∑ b : A i,
        μ.weights i b * γ.weights i a * (u i a - u i (Function.update a i b)) = 0 :=
  Iff.rfl

/-- With any uniform comeasure $\gamma$, `IsHarmonicWithComeasure u μ γ` reduces to
`IsHarmonicWith u μ`. -/
theorem isHarmonicWithComeasure_of_isUniformComeasure [Fintype ι] [DecidableEq ι]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {γ : GameComeasure A}
    (hγ : IsUniformComeasure γ) :
    IsHarmonicWithComeasure u μ γ ↔ IsHarmonicWith u μ := by
  simp only [isHarmonicWithComeasure_iff, isHarmonicWith_def, isUniformComeasure_iff.mp hγ, mul_one]

/-- `IsHarmonicWith u μ` holds if and only if $u$ is $(\mu, \gamma)$-harmonic for a uniform
comeasure $\gamma$. -/
theorem isHarmonicWith_iff_uniformComeasure [Fintype ι] [DecidableEq ι]
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) :
    IsHarmonicWith u μ ↔
      ∃ γ : GameComeasure A, IsUniformComeasure γ ∧ IsHarmonicWithComeasure u μ γ :=
  ⟨fun h ↦ ⟨uniformComeasure A, isUniformComeasure_uniformComeasure,
      (isHarmonicWithComeasure_of_isUniformComeasure isUniformComeasure_uniformComeasure).mpr h⟩,
   fun ⟨_, hγ, h⟩ ↦ (isHarmonicWithComeasure_of_isUniformComeasure hγ).mp h⟩

end FintypeMeasures

end MeasureAndComeasure

section PreferenceAndStrategicEquivalence

variable {ι : Type*} {A : ι → Type*}

/-- Two games $u, u'$ are **preference-equivalent** (`eq:ordinal-strat-equiv`) if all unilateral
payoff differences have identical sign:
`Real.sign (u' i (update a i b) - u' i a) = Real.sign (u i (update a i b) - u i a)`. -/
@[expose] def IsPreferenceEquivalent [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j) (b : A i),
    Real.sign (u' i (Function.update a i b) - u' i a) =
      Real.sign (u i (Function.update a i b) - u i a)

/-- Unfolding formula for `IsPreferenceEquivalent`. -/
theorem isPreferenceEquivalent_def [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) :
    IsPreferenceEquivalent u u' =
      (∀ i (a : ∀ j, A j) (b : A i),
        Real.sign (u' i (Function.update a i b) - u' i a) =
          Real.sign (u i (Function.update a i b) - u i a)) :=
  rfl

/-- Logical characterization of `IsPreferenceEquivalent`. -/
theorem isPreferenceEquivalent_iff [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ} :
    IsPreferenceEquivalent u u' ↔
      ∀ i (a : ∀ j, A j) (b : A i),
        Real.sign (u' i (Function.update a i b) - u' i a) =
          Real.sign (u i (Function.update a i b) - u i a) :=
  Iff.rfl

private lemma sign_eq_sign_iff {x y : ℝ} :
    Real.sign x = Real.sign y ↔ (x < 0 ↔ y < 0) ∧ (x = 0 ↔ y = 0) ∧ (0 < x ↔ 0 < y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    constructor <;> intro h
  · exact ⟨⟨fun _ ↦ hy, fun _ ↦ hx⟩, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
      ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy]
  · rw [Real.sign_of_neg hx, Real.sign_zero] at h; linarith
  · linarith [h.1.mp hx]
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy] at h; linarith
  · linarith [h.1.mp hx]
  · rw [Real.sign_zero, Real.sign_of_neg hy] at h; linarith
  · linarith [h.1.mpr hy]
  · exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩,
      ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  · rfl
  · rw [Real.sign_zero, Real.sign_of_pos hy] at h; linarith
  · linarith [h.2.2.mpr hy]
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy] at h; linarith
  · linarith [h.2.2.mp hx]
  · rw [Real.sign_of_pos hx, Real.sign_zero] at h; linarith
  · linarith [h.2.2.mp hx]
  · exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
      ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩, ⟨fun _ ↦ hy, fun _ ↦ hx⟩⟩
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy]

/-- Preference equivalence holds if and only if unilateral payoff differences share the exact same
sign relation (`< 0`, `= 0`, `> 0`). -/
theorem isPreferenceEquivalent_iff_sub_order [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ} :
    IsPreferenceEquivalent u u' ↔
      ∀ i (a : ∀ j, A j) (b : A i),
        (u' i (Function.update a i b) - u' i a < 0 ↔
          u i (Function.update a i b) - u i a < 0) ∧
        (u' i (Function.update a i b) - u' i a = 0 ↔
          u i (Function.update a i b) - u i a = 0) ∧
        (0 < u' i (Function.update a i b) - u' i a ↔
          0 < u i (Function.update a i b) - u i a) :=
  forall₃_congr fun _ _ _ ↦ sign_eq_sign_iff

/-- Preference equivalence holds if and only if unilateral payoff comparisons (`<`, `=`, `>`)
between `u' i (update a i b)` and `u' i a` agree with those of `u`. -/
theorem isPreferenceEquivalent_iff_order [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ} :
    IsPreferenceEquivalent u u' ↔
      ∀ i (a : ∀ j, A j) (b : A i),
        (u' i (Function.update a i b) < u' i a ↔ u i (Function.update a i b) < u i a) ∧
        (u' i (Function.update a i b) = u' i a ↔ u i (Function.update a i b) = u i a) ∧
        (u' i a < u' i (Function.update a i b) ↔ u i a < u i (Function.update a i b)) := by
  rw [isPreferenceEquivalent_iff_sub_order]
  refine forall₃_congr fun i a b ↦ ?_
  simp only [sub_lt_zero, sub_eq_zero, sub_pos]

/-- Reflexivity of `IsPreferenceEquivalent`. -/
theorem IsPreferenceEquivalent.refl [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) :
    IsPreferenceEquivalent u u :=
  fun _ _ _ ↦ rfl

/-- Symmetry of `IsPreferenceEquivalent`. -/
theorem IsPreferenceEquivalent.symm [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsPreferenceEquivalent u u') : IsPreferenceEquivalent u' u :=
  fun i a b ↦ (h i a b).symm

/-- Transitivity of `IsPreferenceEquivalent`. -/
theorem IsPreferenceEquivalent.trans [DecidableEq ι] {u u' u'' : ι → (∀ j, A j) → ℝ}
    (h₁ : IsPreferenceEquivalent u u') (h₂ : IsPreferenceEquivalent u' u'') :
    IsPreferenceEquivalent u u'' :=
  fun i a b ↦ (h₂ i a b).trans (h₁ i a b)

/-- Two games $u, u'$ are **strategically equivalent** (`eq:strat-equiv`) if they have identical
unilateral payoff differences:
`u' i (update a i b) - u' i a = u i (update a i b) - u i a`. -/
@[expose] def IsStrategicallyEquivalent [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j) (b : A i),
    u' i (Function.update a i b) - u' i a = u i (Function.update a i b) - u i a

/-- Unfolding formula for `IsStrategicallyEquivalent`. -/
theorem isStrategicallyEquivalent_def [DecidableEq ι] (u u' : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u' =
      (∀ i (a : ∀ j, A j) (b : A i),
        u' i (Function.update a i b) - u' i a = u i (Function.update a i b) - u i a) :=
  rfl

/-- Logical characterization of `IsStrategicallyEquivalent`. -/
theorem isStrategicallyEquivalent_iff [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ} :
    IsStrategicallyEquivalent u u' ↔
      ∀ i (a : ∀ j, A j) (b : A i),
        u' i (Function.update a i b) - u' i a = u i (Function.update a i b) - u i a :=
  Iff.rfl

/-- Reflexivity of `IsStrategicallyEquivalent`. -/
theorem IsStrategicallyEquivalent.refl [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u :=
  fun _ _ _ ↦ rfl

/-- Symmetry of `IsStrategicallyEquivalent`. -/
theorem IsStrategicallyEquivalent.symm [DecidableEq ι] {u u' : ι → (∀ j, A j) → ℝ}
    (h : IsStrategicallyEquivalent u u') : IsStrategicallyEquivalent u' u :=
  fun i a b ↦ (h i a b).symm

/-- Transitivity of `IsStrategicallyEquivalent`. -/
theorem IsStrategicallyEquivalent.trans [DecidableEq ι] {u u' u'' : ι → (∀ j, A j) → ℝ}
    (h₁ : IsStrategicallyEquivalent u u') (h₂ : IsStrategicallyEquivalent u' u'') :
    IsStrategicallyEquivalent u u'' :=
  fun i a b ↦ (h₂ i a b).trans (h₁ i a b)

/-- Strategically equivalent games are preference-equivalent (`Appendix/App-Harmonic.tex:66`). -/
theorem IsStrategicallyEquivalent.isPreferenceEquivalent [DecidableEq ι]
    {u u' : ι → (∀ j, A j) → ℝ} (h : IsStrategicallyEquivalent u u') :
    IsPreferenceEquivalent u u' :=
  fun i a b ↦ congrArg Real.sign (h i a b)

/-- Rescaling payoffs by a comeasure $\gamma$ absorbs comeasures into uniform comeasure
(`lemma:harmonic-preference-equivalence`, `Appendix/App-Harmonic.tex:71-102`):
if $u$ is $(\mu, \gamma)$-harmonic, then $u'_i(\alpha) = \gamma_{i, \alpha_{-i}} u_i(\alpha)$ is
preference-equivalent to $u$ and is $\mu$-harmonic (equivalently, $(\mu, 1)$-harmonic). -/
theorem isHarmonicWithComeasure_preference_equivalent [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {γ : GameComeasure A}
    (h : IsHarmonicWithComeasure u μ γ) :
    IsPreferenceEquivalent u (fun i a ↦ γ.weights i a * u i a) ∧
      IsHarmonicWith (fun i a ↦ γ.weights i a * u i a) μ := by
  let u'' : ι → (∀ j, A j) → ℝ := fun i a ↦ μ.weights i (a i) * γ.weights i a * u i a
  let u' : ι → (∀ j, A j) → ℝ := fun i a ↦ u'' i a / μ.weights i (a i)
  have hu'_eq : ∀ i a, u' i a = γ.weights i a * u i a := by
    intro i a
    dsimp [u', u'']
    field_simp [(μ.pos i (a i)).ne']
  have hfun : u' = fun i a ↦ γ.weights i a * u i a := funext fun i ↦ funext fun a ↦ hu'_eq i a
  have hpe : IsPreferenceEquivalent u u' := by
    rw [isPreferenceEquivalent_iff_sub_order]
    intro i a b
    rw [hu'_eq, hu'_eq, γ.indep i a b, ← mul_sub]
    have hg : 0 < γ.weights i a := γ.pos i a
    refine ⟨⟨fun h' ↦ ?_, fun h' ↦ mul_neg_of_pos_of_neg hg h'⟩,
      ⟨fun h' ↦ (mul_eq_zero.mp h').resolve_left hg.ne', fun h' ↦ by rw [h', mul_zero]⟩,
      mul_pos_iff_of_pos_left hg⟩
    by_contra hge
    have hmul : 0 ≤ γ.weights i a * (u i (Function.update a i b) - u i a) :=
      mul_nonneg hg.le (not_lt.mp hge)
    linarith
  have hharm : IsHarmonicWith u' μ := by
    intro a
    have ha := h a
    have hrewrite :
        ∑ i : ι, ∑ b : A i,
          μ.weights i b * γ.weights i a * (u i a - u i (Function.update a i b)) =
        ∑ i : ι, ∑ b : A i,
          μ.weights i b * (u'' i a / μ.weights i (a i) -
            u'' i (Function.update a i b) / μ.weights i b) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hma : μ.weights i (a i) ≠ 0 := (μ.pos i (a i)).ne'
      have hmb : μ.weights i b ≠ 0 := (μ.pos i b).ne'
      have hga : γ.weights i a ≠ 0 := (γ.pos i a).ne'
      dsimp [u'']
      rw [Function.update_self, γ.indep i a b]
      field_simp [hma, hmb, hga]
    rw [hrewrite] at ha
    simpa only [u', Function.update_self] using ha
  rw [← hfun]
  exact ⟨hpe, hharm⟩

/-- Companion of `isHarmonicWithComeasure_preference_equivalent` stating harmonicity with
`uniformComeasure A`. -/
theorem isHarmonicWithComeasure_uniform_of_comeasure [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} {γ : GameComeasure A}
    (h : IsHarmonicWithComeasure u μ γ) :
    IsHarmonicWithComeasure (fun i a ↦ γ.weights i a * u i a) μ (uniformComeasure A) :=
  (isHarmonicWithComeasure_of_isUniformComeasure isUniformComeasure_uniformComeasure).mpr
    (isHarmonicWithComeasure_preference_equivalent h).2

/-- Counterexample showing that rescaling a harmonic game's payoffs by its measure $\mu$
($u''_i(\alpha) = \mu_{i \alpha_i} u_i(\alpha)$) need not preserve preference equivalence
(`Appendix/App-Harmonic.tex:103`). -/
theorem exists_isHarmonicWith_not_isPreferenceEquivalent_mul_measure :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (μ : GameMeasure (fun _ : Fin 2 ↦ Fin 2)),
      IsHarmonicWith u μ ∧
        ¬ IsPreferenceEquivalent u (fun i a ↦ μ.weights i (a i) * u i a) := by
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
    ![fun a ↦ if a 1 = 0 then (if a 0 = 0 then 1 else 2) else (if a 0 = 0 then 1 else 0),
      fun a ↦ if a 0 = 0 then (if a 1 = 0 then 1 else 0) else (if a 1 = 0 then 0 else 3)]
  let μ : GameMeasure (fun _ : Fin 2 ↦ Fin 2) :=
    { weights := ![fun b ↦ if b = 0 then 3 else 1, fun _ ↦ 1]
      pos := fun i b ↦ by fin_cases i <;> fin_cases b <;> norm_num }
  refine ⟨u, μ, ?_, ?_⟩
  · intro a
    rcases fin_two_eq (a 0) with h0 | h0 <;>
      rcases fin_two_eq (a 1) with h1 | h1 <;>
      dsimp only [u, μ] <;>
      simp [Fin.sum_univ_two, h0, h1, Function.update] <;>
      norm_num
  · intro hpe
    have h0 := (isPreferenceEquivalent_iff_order.mp hpe 0 ![0, 0] 1).2.2
    have hlt : u 0 ![0, 0] < u 0 (Function.update (![0, 0] : Fin 2 → Fin 2) 0 1) := by
      simp [u]
    have hlt' := h0.mpr hlt
    simp [u, μ] at hlt'
    norm_num at hlt'

end PreferenceAndStrategicEquivalence

section MixedCharacterizationAndCenter

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma nonempty_of_mem_simplexInt {α : Type*} [Fintype α] {p : EuclideanSpace ℝ α}
    (hp : p ∈ simplexInt α) : Nonempty α := by
  by_contra h
  have hem : (Finset.univ : Finset α) = ∅ := Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  have hsum : ∑ a : α, p a = 1 := hp.1.2
  simp [hem] at hsum

private lemma sum_finTwo_fun (f : (Fin 2 → Fin 2) → ℝ) :
    ∑ a : Fin 2 → Fin 2, f a = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun a ↦ (a 0, a 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun a ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_symm_mk]
  ring

private lemma sum_prod_mul_update_eq_playerPayoffField [∀ i, DecidableEq (A i)]
    (u : ι → (∀ j, A j) → ℝ) {x : StrategyAmbient A} (hx : x ∈ strategySpace A)
    (i : ι) (b : A i) :
    ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i (Function.update a i b) =
      playerPayoffField u i x b := by
  have hsum_x : ∑ c : A i, x i c = 1 := (hx i).2
  have hfib :
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i (Function.update a i b) =
        ∑ c : A i, ∑ a ∈ Finset.univ.filter (fun a : (∀ j, A j) ↦ a i = c),
          (∏ j, x j (a j)) * u i (Function.update a i b) := by
    simpa only [Finset.mem_univ, forall_true_left] using
      (Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (∀ j, A j)))
        (t := (Finset.univ : Finset (A i))) (g := fun a ↦ a i) (fun _ _ ↦ Finset.mem_univ _)
        (fun a ↦ (∏ j, x j (a j)) * u i (Function.update a i b))).symm
  rw [hfib, playerPayoffField_apply_eq_sum]
  calc
    ∑ c : A i, ∑ a ∈ Finset.univ.filter (fun a : (∀ j, A j) ↦ a i = c),
        (∏ j, x j (a j)) * u i (Function.update a i b)
      = ∑ c : A i, x i c *
          ∑ a' : (∀ j, A j) with a' i = b,
            (∏ j ∈ Finset.univ.erase i, x j (a' j)) * u i a' := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun a _ ↦ Function.update a i b)
          (fun a' _ ↦ Function.update a' i c) ?_ ?_ ?_ ?_ ?_
        · intro a _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        · intro a' _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
        · intro a ha
          have hai : a i = c := (Finset.mem_filter.mp ha).2
          ext k
          by_cases hk : k = i
          · subst hk; simp [hai]
          · simp [hk]
        · intro a' ha'
          have ha'i : a' i = b := (Finset.mem_filter.mp ha').2
          ext k
          by_cases hk : k = i
          · subst hk; simp [ha'i]
          · simp [hk]
        · intro a ha
          have hai : a i = c := (Finset.mem_filter.mp ha).2
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ x j (a j)) (Finset.mem_univ i), hai]
          have hprod : ∏ j ∈ Finset.univ.erase i, x j (a j) =
              ∏ j ∈ Finset.univ.erase i, x j (Function.update a i b j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hprod]
          ring
    _ = (∑ c : A i, x i c) *
          ∑ a' : (∀ j, A j) with a' i = b,
            (∏ j ∈ Finset.univ.erase i, x j (a' j)) * u i a' := by
        rw [← Finset.sum_mul]
    _ = ∑ a' : (∀ j, A j) with a' i = b,
          (∏ j ∈ Finset.univ.erase i, x j (a' j)) * u i a' := by
        rw [hsum_x, one_mul]

private lemma sum_weighted_inner_payoffField [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) {x : StrategyAmbient A}
    (hx : x ∈ strategySpace A) :
    ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i x, x i - normalizedMeasureVec μ i⟫_ℝ =
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
        ∑ i : ι, ∑ b : A i, μ.weights i b * (u i a - u i (Function.update a i b)) := by
  have hlhs :
      ∑ i : ι, measureMass μ i * ⟪playerPayoffField u i x, x i - normalizedMeasureVec μ i⟫_ℝ =
        ∑ i : ι, ∑ b : A i, μ.weights i b * (mixedPayoffVec u i x - playerPayoffField u i x b) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, mul_sub, ← mixedPayoffVec_eq_inner_payoffField,
      PiLp.inner_apply, Finset.mul_sum]
    have h1 : measureMass μ i * mixedPayoffVec u i x =
        ∑ b : A i, μ.weights i b * mixedPayoffVec u i x := by
      rw [measureMass_def, Finset.sum_mul]
    have h2 :
        ∑ b : A i, measureMass μ i * ⟪playerPayoffField u i x b, normalizedMeasureVec μ i b⟫_ℝ =
          ∑ b : A i, μ.weights i b * playerPayoffField u i x b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, normalizedMeasureVec_apply,
        ← mul_assoc, mul_div_cancel₀ _ (measureMass_pos μ i).ne']
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_sub]
  rw [hlhs]
  have hrhs :
      ∑ a : (∀ j, A j), (∏ j, x j (a j)) *
          ∑ i : ι, ∑ b : A i, μ.weights i b * (u i a - u i (Function.update a i b)) =
        ∑ i : ι, ∑ b : A i, μ.weights i b *
          (∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i a -
            ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i (Function.update a i b)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (∏ j, x j _) (μ.weights i b),
      ← Finset.mul_sum]
  rw [hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_prod_mul_update_eq_playerPayoffField u hx i b]
  have hmix : ∑ a : (∀ j, A j), (∏ j, x j (a j)) * u i a = mixedPayoffVec u i x := by
    rw [mixedPayoffVec_def, GameTheory.multilinearPayoff_apply]
  rw [hmix]

/-- Mixed characterization of harmonic games (`lemma:harmonic-mixed`, `eq:harmonic-mixed`):
when every player has a nonempty finite action set, `u` is `μ`-harmonic if and only if
`∑ i, measureMass μ i * ⟪playerPayoffField u i x, x i - normalizedMeasureVec μ i⟫_ℝ = 0`
for all `x ∈ strategySpace A`. -/
theorem harmonic_mixed_iff [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (μ : GameMeasure A) :
    IsHarmonicWith u μ ↔
      ∀ x ∈ strategySpace A,
        ∑ i : ι,
          measureMass μ i * ⟪playerPayoffField u i x, x i - normalizedMeasureVec μ i⟫_ℝ = 0 := by
  constructor
  · intro hμ x hx
    rw [sum_weighted_inner_payoffField u μ hx]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hμ a]
  · intro hmix a
    let x : StrategyAmbient A := WithLp.toLp 2 fun j ↦ pureVec (a j)
    have hx : x ∈ strategySpace A := fun j ↦ pureVec_mem_simplexSet (a j)
    have h0 := hmix x hx
    rw [sum_weighted_inner_payoffField u μ hx, Finset.sum_eq_single a] at h0
    · have hprod : ∏ j : ι, x j (a j) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [x, pureVec_apply]
      simpa only [hprod, one_mul] using h0
    · intro a' _ ha'
      have hne : ∃ j : ι, a' j ≠ a j := by
        by_contra hall
        push Not at hall
        exact ha' (funext hall)
      obtain ⟨j, hj⟩ := hne
      have hprod : ∏ k : ι, x k (a' k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [x, pureVec_apply, hj])
      rw [hprod, zero_mul]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim

/-- A finite game with nonempty action sets is harmonic if and only if it admits a strategic
center `(m, q)` (`prop:harmonic-center`, `eq:harmonic-center`). -/
theorem isHarmonic_iff_exists_strategicCenter [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) :
    IsHarmonic u ↔ ∃ m q, IsStrategicCenter u m q := by
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨fun i ↦ measureMass μ i, normalizedMeasureVec μ,
      fun i ↦ measureMass_pos μ i, normalizedMeasureVec_mem_strategySpaceInt μ,
      (harmonic_mixed_iff u μ).mp hμ⟩
  · rintro ⟨m, q, hm, hq, hcenter⟩
    let μ : GameMeasure A :=
      { weights := fun i a ↦ m i * q i a
        pos := fun i a ↦ mul_pos (hm i) ((hq i).2 a) }
    have hmass : ∀ i, measureMass μ i = m i := by
      intro i
      rw [measureMass_def]
      simp only [μ, ← Finset.mul_sum, (hq i).1.2, mul_one]
    have hnorm : normalizedMeasureVec μ = q := by
      ext i a
      rw [normalizedMeasureVec_apply, hmass i]
      exact mul_div_cancel_left₀ (q i a) (hm i).ne'
    refine ⟨μ, (harmonic_mixed_iff u μ).mpr fun x hx ↦ ?_⟩
    simpa only [hmass, hnorm] using hcenter x hx

/-- Every strategic center `(m, q)` of a finite game `u` has `q` as a mixed Nash equilibrium
(`Appendix/App-Harmonic.tex:186-191`). -/
theorem IsStrategicCenter.isStrategyMixedNE [∀ i, DecidableEq (A i)]
    {u : ι → (∀ j, A j) → ℝ} {m : ι → ℝ} {q : StrategyAmbient A}
    (hc : IsStrategicCenter u m q) :
    IsStrategyMixedNE u q := by
  refine ⟨strategySpaceInt_subset_strategySpace A hc.2.1, fun i p hp ↦ ?_⟩
  let x : StrategyAmbient A := WithLp.toLp 2 (Function.update q.ofLp i p)
  have hx : x ∈ strategySpace A :=
    update_mem_strategySpace (strategySpaceInt_subset_strategySpace A hc.2.1) hp
  have hsum := hc.2.2 x hx
  rw [Finset.sum_eq_single i] at hsum
  · have hinner : ⟪playerPayoffField u i q, p - q i⟫_ℝ = 0 := by
      have hmi : m i ≠ 0 := (hc.1 i).ne'
      have hx_eq : playerPayoffField u i x = playerPayoffField u i q :=
        playerPayoffField_update_self u i q p
      have hxi : x i = p := by simp [x]
      rw [hx_eq, hxi] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hmi
    rw [mixedPayoffVec_update_eq_inner, mixedPayoffVec_eq_inner_payoffField]
    rw [inner_sub_right, sub_eq_zero] at hinner
    exact hinner.le
  · intro j _ hj
    have hxj : x j = q j := by simp [x, hj]
    simp [hxj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- In any `μ`-harmonic game with nonempty action sets, `normalizedMeasureVec μ` is a mixed Nash
equilibrium (`Appendix/App-Harmonic.tex:190`). -/
theorem IsHarmonicWith.normalizedMeasureVec_isStrategyMixedNE [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A} (hμ : IsHarmonicWith u μ) :
    IsStrategyMixedNE u (normalizedMeasureVec μ) := by
  classical
  exact IsStrategicCenter.isStrategyMixedNE
    ⟨fun i ↦ measureMass_pos μ i, normalizedMeasureVec_mem_strategySpaceInt μ,
      (harmonic_mixed_iff u μ).mp hμ⟩

/-- Pure `2 × 2` coordination game used to show that an interior mixed Nash equilibrium need not
be a strategic center (`Appendix/App-Harmonic.tex:193-197`). -/
@[expose] def coordPayoff (_ : Fin 2) (a : Fin 2 → Fin 2) : ℝ :=
  if a 0 = a 1 then 1 else 0

/-- Uniform interior mixed profile `((1/2, 1/2), (1/2, 1/2))` for `coordPayoff`. -/
@[expose] def coordCenter : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

/-- `coordCenter` is fully mixed. -/
theorem coordCenter_mem_strategySpaceInt :
    coordCenter ∈ strategySpaceInt (fun _ : Fin 2 ↦ Fin 2) := by
  intro i
  refine ⟨⟨fun _ ↦ by simp [coordCenter], ?_⟩, fun _ ↦ by simp [coordCenter]⟩
  rw [Fin.sum_univ_two]
  simp only [coordCenter, PiLp.toLp_apply]
  norm_num

/-- `coordCenter` is a fully mixed Nash equilibrium of `coordPayoff`. -/
theorem isStrategyMixedNE_coordPayoff_coordCenter :
    IsStrategyMixedNE coordPayoff coordCenter := by
  rw [isStrategyMixedNE_iff_support coordPayoff
    (strategySpaceInt_subset_strategySpace _ coordCenter_mem_strategySpaceInt)]
  intro i a b _
  have hval : ∀ j c, playerPayoffField coordPayoff j coordCenter c = 1 / 2 := by
    intro j c
    rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_finTwo_fun]
    fin_cases j <;> fin_cases c <;>
      simp [coordPayoff, coordCenter, Fin.prod_univ_two]
  rw [hval, hval]

/-- `coordPayoff` is an exact potential game. -/
theorem isExactPotential_coordPayoff :
    GameTheory.IsExactPotential coordPayoff (fun a : Fin 2 → Fin 2 ↦ if a 0 = a 1 then 1 else 0) :=
  fun _ _ _ ↦ rfl

/-- `coordPayoff` is not harmonic (`Appendix/App-Harmonic.tex:193-197`). -/
theorem not_isHarmonic_coordPayoff : ¬ IsHarmonic coordPayoff := by
  rintro ⟨μ, hμ⟩
  have ha := hμ (fun _ ↦ 0)
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at ha
  simp [coordPayoff, Function.update] at ha
  linarith [μ.pos 0 1, μ.pos 1 1]

/-- `coordPayoff` admits no strategic center (`Appendix/App-Harmonic.tex:193-197`). -/
theorem not_exists_isStrategicCenter_coordPayoff :
    ¬ ∃ m q, IsStrategicCenter coordPayoff m q :=
  mt (isHarmonic_iff_exists_strategicCenter coordPayoff).mpr not_isHarmonic_coordPayoff

end MixedCharacterizationAndCenter

section SiegeExample

/-- Parametric `2 × 2` Siege harmonic game (`ex:harmonic-game`, `eq:example-harmonic-payoff`):
player `0` chooses Attack (`0`) or Not attack (`1`), and player `1` chooses Defend (`0`) or Not
defend (`1`). -/
@[expose] def siegePayoff (c a_s a_f d_s d_f : ℝ) : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => if a 0 = 0 then (if a 1 = 0 then -a_f - c else a_s - c) else 0
  | 1, a => if a 0 = 0 then (if a 1 = 0 then d_s - c else -d_f) else (if a 1 = 0 then -c else 0)

/-- Harmonic measure $\mu$ for the parametric Siege game (`Appendix/App-Harmonic.tex:254-266`). -/
@[expose] def siegeMeasure (c a_s a_f d_s d_f lam : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) (hlam : 0 < lam) :
    GameMeasure (fun _ : Fin 2 ↦ Fin 2) where
  weights
    | 0, 0 => lam * (c / (a_f + c))
    | 0, 1 => lam * ((-c + d_f + d_s) / (a_f + c))
    | 1, 0 => lam * ((a_s - c) / (a_f + c))
    | 1, 1 => lam
  pos i a := by
    have hafc : 0 < a_f + c := by linarith
    fin_cases i <;> fin_cases a
    · exact mul_pos hlam (div_pos hc hafc)
    · exact mul_pos hlam (div_pos (by linarith) hafc)
    · exact mul_pos hlam (div_pos (by linarith) hafc)
    · exact hlam

/-- Strategic center weights $m = \lambda \big(\frac{d_f + d_s}{a_f + c},
\frac{a_f + a_s}{a_f + c}\big)$ for the Siege game (`Appendix/App-Harmonic.tex:270-274`). -/
@[expose] def siegeWeights (c a_s a_f d_s d_f lam : ℝ) : Fin 2 → ℝ :=
  ![lam * ((d_f + d_s) / (a_f + c)), lam * ((a_f + a_s) / (a_f + c))]

/-- Strategic center equilibrium $\hat{q}$ for the Siege game
(`Appendix/App-Harmonic.tex:276-286`). -/
@[expose] def siegeCenter (c a_s a_f d_s d_f : ℝ) : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![c / (d_f + d_s), (-c + d_f + d_s) / (d_f + d_s)],
    WithLp.toLp 2 ![(a_s - c) / (a_f + a_s), (a_f + c) / (a_f + a_s)]]

/-- Total masses of `siegeMeasure` match `siegeWeights`. -/
theorem measureMass_siegeMeasure (c a_s a_f d_s d_f lam : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) (hlam : 0 < lam)
    (i : Fin 2) :
    measureMass (siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam) i =
      siegeWeights c a_s a_f d_s d_f lam i := by
  have hafc : a_f + c ≠ 0 := by linarith
  fin_cases i <;>
    simp [measureMass_def, siegeMeasure, siegeWeights, Fin.sum_univ_two] <;>
    field_simp [hafc] <;>
    ring

/-- Normalized measure vector of `siegeMeasure` equals `siegeCenter`. -/
theorem normalizedMeasureVec_siegeMeasure (c a_s a_f d_s d_f lam : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) (hlam : 0 < lam) :
    normalizedMeasureVec (siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam) =
      siegeCenter c a_s a_f d_s d_f := by
  have hafc : a_f + c ≠ 0 := by linarith
  have hdsf : d_f + d_s ≠ 0 := by linarith
  have hafs : a_f + a_s ≠ 0 := by linarith
  ext i a
  rw [normalizedMeasureVec_apply, measureMass_siegeMeasure]
  fin_cases i <;> fin_cases a <;>
    simp [siegeMeasure, siegeWeights, siegeCenter] <;>
    field_simp [hafc, hdsf, hafs, hlam.ne']

/-- The parametric Siege game is harmonic with `siegeMeasure` (`ex:harmonic-game`). -/
theorem isHarmonicWith_siege (c a_s a_f d_s d_f lam : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) (hlam : 0 < lam) :
    IsHarmonicWith (siegePayoff c a_s a_f d_s d_f)
      (siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam) := by
  have hafc : a_f + c ≠ 0 := by linarith
  intro a
  rcases fin_two_eq (a 0) with h0 | h0 <;>
    rcases fin_two_eq (a 1) with h1 | h1 <;>
    simp [siegePayoff, siegeMeasure, Fin.sum_univ_two, h0, h1, Function.update] <;>
    field_simp [hafc] <;>
    ring

/-- `(siegeWeights, siegeCenter)` is a strategic center for `siegePayoff` (`ex:harmonic-game`). -/
theorem isStrategicCenter_siege (c a_s a_f d_s d_f lam : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) (hlam : 0 < lam) :
    IsStrategicCenter (siegePayoff c a_s a_f d_s d_f)
      (siegeWeights c a_s a_f d_s d_f lam) (siegeCenter c a_s a_f d_s d_f) := by
  let μ := siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam
  have hnorm : normalizedMeasureVec μ = siegeCenter c a_s a_f d_s d_f :=
    normalizedMeasureVec_siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam
  have hmass : ∀ i, measureMass μ i = siegeWeights c a_s a_f d_s d_f lam i :=
    measureMass_siegeMeasure c a_s a_f d_s d_f lam hc hcs haf hds hlam
  refine ⟨fun i ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rw [← hmass i]; exact measureMass_pos μ i
  · rw [← hnorm]; exact normalizedMeasureVec_mem_strategySpaceInt μ
  · have hmix := (harmonic_mixed_iff (siegePayoff c a_s a_f d_s d_f) μ).mp
      (isHarmonicWith_siege c a_s a_f d_s d_f lam hc hcs haf hds hlam) x hx
    simp_rw [hmass, hnorm] at hmix
    exact hmix

/-- `siegeCenter` is a mixed Nash equilibrium of `siegePayoff`. -/
theorem isStrategyMixedNE_siege (c a_s a_f d_s d_f : ℝ)
    (hc : 0 < c) (hcs : c < a_s) (haf : 0 < a_f) (hds : -d_f < d_s - c) :
    IsStrategyMixedNE (siegePayoff c a_s a_f d_s d_f) (siegeCenter c a_s a_f d_s d_f) :=
  (isStrategicCenter_siege c a_s a_f d_s d_f 1 hc hcs haf hds one_pos).isStrategyMixedNE

/-- Numerical Siege payoff matrix for `(c, a_s, a_f, d_s, d_f) = (1, 3, 2, 2, 4)`
(`eq:example-harmonic-payoff` right, `HarmonicGame-22-Siege.pdf`). -/
@[expose] def siegeNumericPayoff : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
  siegePayoff 1 3 2 2 4

/-- Harmonic measure `((1, 5), (2, 3))` (`λ = 3`) for `siegeNumericPayoff`. -/
@[expose] def siegeNumericMeasure : GameMeasure (fun _ : Fin 2 ↦ Fin 2) :=
  siegeMeasure 1 3 2 2 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strategic center weights `(6, 5)` for `siegeNumericPayoff` (`λ = 3`). -/
@[expose] def siegeNumericWeights : Fin 2 → ℝ :=
  ![6, 5]

/-- Strategic center `((1/6, 5/6), (2/5, 3/5))` for `siegeNumericPayoff`. -/
@[expose] def siegeNumericCenter : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2) :=
  WithLp.toLp 2 ![WithLp.toLp 2 ![1 / 6, 5 / 6], WithLp.toLp 2 ![2 / 5, 3 / 5]]

/-- `siegeNumericPayoff` is harmonic with `siegeNumericMeasure`. -/
theorem isHarmonicWith_siegeNumeric :
    IsHarmonicWith siegeNumericPayoff siegeNumericMeasure :=
  isHarmonicWith_siege 1 3 2 2 4 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Explicit payoff field `v₁(x, y) = (-3 y_D + 2 y_N, 0)` for `siegeNumericPayoff`
(`Appendix/App-Harmonic.tex:290`). -/
theorem siegeNumeric_payoffField_zero (x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    playerPayoffField siegeNumericPayoff 0 x = WithLp.toLp 2 ![-3 * x 1 0 + 2 * x 1 1, 0] := by
  ext b
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_finTwo_fun]
  fin_cases b
  · simp [siegeNumericPayoff, siegePayoff, Fin.prod_univ_two]; ring
  · simp [siegeNumericPayoff, siegePayoff, Fin.prod_univ_two]

/-- Explicit payoff field `v₂(x, y) = (x_A - x_N, -4 x_A)` for `siegeNumericPayoff`
(`Appendix/App-Harmonic.tex:292`). -/
theorem siegeNumeric_payoffField_one (x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2)) :
    playerPayoffField siegeNumericPayoff 1 x = WithLp.toLp 2 ![x 0 0 - x 0 1, -4 * x 0 0] := by
  ext b
  rw [playerPayoffField_apply, GameTheory.multilinearPayoff_apply, sum_finTwo_fun]
  fin_cases b <;>
    simp [siegeNumericPayoff, siegePayoff, Fin.prod_univ_two] <;>
    ring

/-- `(siegeNumericWeights, siegeNumericCenter)` is a strategic center for `siegeNumericPayoff`. -/
theorem isStrategicCenter_siegeNumeric :
    IsStrategicCenter siegeNumericPayoff siegeNumericWeights siegeNumericCenter := by
  have hc := isStrategicCenter_siege 1 3 2 2 4 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw : siegeWeights 1 3 2 2 4 3 = siegeNumericWeights := by
    ext i; fin_cases i <;> simp [siegeWeights, siegeNumericWeights] <;> norm_num
  have hq : siegeCenter 1 3 2 2 4 = siegeNumericCenter := by
    ext i a; fin_cases i <;> fin_cases a <;> simp [siegeCenter, siegeNumericCenter] <;> norm_num
  rwa [← hw, ← hq]

/-- `siegeNumericCenter` is a mixed Nash equilibrium of `siegeNumericPayoff`. -/
theorem isStrategyMixedNE_siegeNumeric :
    IsStrategyMixedNE siegeNumericPayoff siegeNumericCenter :=
  isStrategicCenter_siegeNumeric.isStrategyMixedNE

/-- Orthogonality relation `6 * ⟪v₁(x), x₁ - q₁⟫ + 5 * ⟪v₂(x), x₂ - q₂⟫ = 0` on
`strategySpace` for `siegeNumericPayoff` (`Appendix/App-Harmonic.tex:296-297`). -/
theorem siegeNumeric_orthogonal (x : StrategyAmbient (fun _ : Fin 2 ↦ Fin 2))
    (hx : x ∈ strategySpace (fun _ : Fin 2 ↦ Fin 2)) :
    6 * ⟪playerPayoffField siegeNumericPayoff 0 x, x 0 - siegeNumericCenter 0⟫_ℝ +
      5 * ⟪playerPayoffField siegeNumericPayoff 1 x, x 1 - siegeNumericCenter 1⟫_ℝ = 0 := by
  have h0 := isStrategicCenter_siegeNumeric.2.2 x hx
  simpa only [Fin.sum_univ_two, siegeNumericWeights, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h0

end SiegeExample

section NonStrategicAndZeroSum

variable {ι : Type*} {A : ι → Type*}

/-- A finite game $u$ is **non-strategic** (`def:non-strategic-game`) if each player's payoff does
not depend on their own action: `u i a = u i (Function.update a i b)`. -/
@[expose] def IsNonStrategicGame [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) : Prop :=
  ∀ i (a : ∀ j, A j) (b : A i), u i a = u i (Function.update a i b)

/-- Unfolding formula for `IsNonStrategicGame`. -/
theorem isNonStrategicGame_def [DecidableEq ι] (u : ι → (∀ j, A j) → ℝ) :
    IsNonStrategicGame u = (∀ i (a : ∀ j, A j) (b : A i), u i a = u i (Function.update a i b)) :=
  rfl

/-- Logical characterization of `IsNonStrategicGame`. -/
@[simp, grind =]
theorem isNonStrategicGame_iff [DecidableEq ι] {u : ι → (∀ j, A j) → ℝ} :
    IsNonStrategicGame u ↔ ∀ i (a : ∀ j, A j) (b : A i), u i a = u i (Function.update a i b) :=
  Iff.rfl

/-- Two games $u, u'$ are strategically equivalent if and only if their difference $u' - u$ is a
non-strategic game (`lemma:strat-equiv-iff-difference-non-strategic`). -/
theorem isStrategicallyEquivalent_iff_sub_isNonStrategicGame [DecidableEq ι]
    (u u' : ι → (∀ j, A j) → ℝ) :
    IsStrategicallyEquivalent u u' ↔ IsNonStrategicGame (fun i a ↦ u' i a - u i a) := by
  refine forall₃_congr fun i a b ↦ ?_
  constructor <;> intro h <;> linarith

/-- Any finite game with nonempty action sets that is both harmonic and an exact potential game
must be non-strategic (`Body/Prelims.tex:145`, `Body/Introduction.tex:33`). -/
theorem isNonStrategicGame_of_isHarmonic_of_isExactPotential [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {u : ι → (∀ j, A j) → ℝ}
    {Φ : (∀ j, A j) → ℝ} (hH : IsHarmonic u) (hP : GameTheory.IsExactPotential u Φ) :
    IsNonStrategicGame u := by
  obtain ⟨μ, hμ⟩ := hH
  have hpi : Nonempty (∀ j, A j) := ⟨fun j ↦ Classical.arbitrary (A j)⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max Φ
  have hstep : ∀ a : (∀ j, A j), Φ a = Φ a₀ → ∀ i (b : A i), Φ (Function.update a i b) = Φ a₀ := by
    intro a ha i b
    have hsum := hμ a
    have hle : ∀ j (c : A j), 0 ≤ μ.weights j c * (u j a - u j (Function.update a j c)) := by
      intro j c
      refine mul_nonneg (μ.pos j c).le ?_
      have hdiff := hP a j c
      have hmax := ha₀ (Function.update a j c)
      linarith
    have hall : ∀ j ∈ Finset.univ, ∀ c ∈ Finset.univ,
        μ.weights j c * (u j a - u j (Function.update a j c)) = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        Finset.sum_nonneg fun c _ ↦ hle j c).mp hsum
      intro j hj
      exact (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hle j c).mp (h1 j hj)
    have hzero := hall i (Finset.mem_univ i) b (Finset.mem_univ b)
    have hdiff := (mul_eq_zero.mp hzero).resolve_left (μ.pos i b).ne'
    linarith [hP a i b]
  have hconst : ∀ a : (∀ j, A j), Φ a = Φ a₀ := by
    let e := Fintype.equivFin ι
    have hind : ∀ k : ℕ, k ≤ Fintype.card ι → ∀ a : (∀ j, A j),
        (∀ j : ι, k ≤ (e j : ℕ) → a j = a₀ j) → Φ a = Φ a₀ := by
      intro k
      induction k with
      | zero =>
        intro _ a ha
        have heq : a = a₀ := funext fun j ↦ ha j (Nat.zero_le _)
        rw [heq]
      | succ k ih =>
        intro hk a ha
        let j₀ : ι := e.symm ⟨k, hk⟩
        let a' : ∀ j, A j := Function.update a j₀ (a₀ j₀)
        have ha' : Φ a' = Φ a₀ := ih (Nat.le_of_succ_le hk) a' fun j hj ↦ by
          by_cases hjj : j = j₀
          · subst hjj; simp [a']
          · have hne : (e j : ℕ) ≠ k := fun heq ↦
              hjj (e.symm_apply_eq.mpr (Fin.ext heq.symm)).symm
            have hge : k + 1 ≤ (e j : ℕ) := by omega
            simpa [a', Function.update_of_ne hjj] using ha j hge
        have heq_a : a = Function.update a' j₀ (a j₀) := by
          ext j
          by_cases hjj : j = j₀
          · subst hjj; simp
          · simp [a', Function.update_of_ne hjj]
        rw [heq_a]
        exact hstep a' ha' j₀ (a j₀)
    intro a
    exact hind (Fintype.card ι) le_rfl a fun j hj ↦ absurd (e j).isLt (not_lt_of_ge hj)
  intro i a b
  have h1 := hP a i b
  rw [hconst a, hconst (Function.update a i b), sub_self] at h1
  linarith

/-- Any harmonic game whose player measures have equal total masses $m_i = m_j$ is strategically
equivalent to a zero-sum game (`Appendix/App-Harmonic.tex:336-347`). -/
theorem exists_isStrategicallyEquivalent_zeroSum_of_measureMass_eq [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A}
    (hμ : IsHarmonicWith u μ) (hmass : ∀ i j, measureMass μ i = measureMass μ j) :
    ∃ u' : ι → (∀ j, A j) → ℝ, IsStrategicallyEquivalent u u' ∧ ∀ a, ∑ i, u' i a = 0 := by
  let k : ι → (∀ j, A j) → ℝ :=
    fun i a ↦ (measureMass μ i)⁻¹ * ∑ b : A i, μ.weights i b * u i (Function.update a i b)
  let u' : ι → (∀ j, A j) → ℝ := fun i a ↦ u i a - k i a
  refine ⟨u', ?_, fun a ↦ ?_⟩
  · rw [isStrategicallyEquivalent_iff_sub_isNonStrategicGame]
    intro i a b
    have hk : k i (Function.update a i b) = k i a := by
      dsimp [k]
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Function.update_idem]
    dsimp [u']
    rw [hk]
    ring
  · by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hterm : ∀ i : ι,
          u' i a = (measureMass μ i₀)⁻¹ *
            ∑ b : A i, μ.weights i b * (u i a - u i (Function.update a i b)) := by
        intro i
        have hm : measureMass μ i = measureMass μ i₀ := hmass i i₀
        have hm0 : measureMass μ i₀ ≠ 0 := (measureMass_pos μ i₀).ne'
        dsimp [u', k]
        rw [hm]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← measureMass_def, hm]
        field_simp [hm0]
      simp_rw [hterm, ← Finset.mul_sum, hμ a, mul_zero]
    · have hem : (Finset.univ : Finset ι) = ∅ :=
        Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hι)
      simp [hem]

/-- Corollary: any harmonic game with a probability measure (`IsProbabilityMeasure μ`) is
strategically equivalent to a zero-sum game (`Appendix/App-Harmonic.tex:349-351`). -/
theorem exists_isStrategicallyEquivalent_zeroSum_of_isProbabilityMeasure [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {u : ι → (∀ j, A j) → ℝ} {μ : GameMeasure A}
    (hμ : IsHarmonicWith u μ) (hprob : IsProbabilityMeasure μ) :
    ∃ u' : ι → (∀ j, A j) → ℝ, IsStrategicallyEquivalent u u' ∧ ∀ a, ∑ i, u' i a = 0 :=
  exists_isStrategicallyEquivalent_zeroSum_of_measureMass_eq hμ
    fun i j ↦ (hprob i).trans (hprob j).symm

/-- Canonical `GameMeasure` induced by an interior mixed strategy profile
`q ∈ strategySpaceInt A` (`Appendix/App-Harmonic.tex:309, 355`). -/
@[expose] def strategyIntMeasure [∀ i, Fintype (A i)] {q : StrategyAmbient A}
    (hq : q ∈ strategySpaceInt A) : GameMeasure A where
  weights i a := q i a
  pos i a := (hq i).2 a

/-- Coordinate weights of `strategyIntMeasure`. -/
@[simp]
theorem strategyIntMeasure_weights [∀ i, Fintype (A i)] {q : StrategyAmbient A}
    (hq : q ∈ strategySpaceInt A) (i : ι) (a : A i) :
    (strategyIntMeasure hq).weights i a = q i a :=
  rfl

/-- `strategyIntMeasure hq` is a probability measure. -/
theorem isProbabilityMeasure_strategyIntMeasure [∀ i, Fintype (A i)] {q : StrategyAmbient A}
    (hq : q ∈ strategySpaceInt A) :
    IsProbabilityMeasure (strategyIntMeasure hq) :=
  fun i ↦ (hq i).1.2

/-- The normalized measure vector of `strategyIntMeasure hq` recovers `q`. -/
@[simp]
theorem normalizedMeasureVec_strategyIntMeasure [∀ i, Fintype (A i)] {q : StrategyAmbient A}
    (hq : q ∈ strategySpaceInt A) :
    normalizedMeasureVec (strategyIntMeasure hq) = q := by
  ext i a
  rw [normalizedMeasureVec_apply, strategyIntMeasure_weights,
    isProbabilityMeasure_strategyIntMeasure hq i, div_one]

/-- Every two-player zero-sum game (for any player index type `ι` equipped with `e : ι ≃ Fin 2`)
admitting a fully mixed Nash equilibrium `q ∈ strategySpaceInt A` is harmonic with probability
measure `strategyIntMeasure hq` (`Appendix/App-Harmonic.tex:354-374`, `eq:2zs-is-harmonic`). -/
theorem isHarmonicWith_of_equiv_finTwo_zeroSum_isStrategyMixedNE [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (e : ι ≃ Fin 2)
    {u : ι → (∀ j, A j) → ℝ} (hzs : ∀ a : (∀ j, A j), ∑ i : ι, u i a = 0)
    {q : StrategyAmbient A} (hq : q ∈ strategySpaceInt A) (hne : IsStrategyMixedNE u q) :
    IsHarmonicWith u (strategyIntMeasure hq) := by
  classical
  have hneA : ∀ i, Nonempty (A i) := fun i ↦ nonempty_of_mem_simplexInt (hq i)
  rw [harmonic_mixed_iff]
  intro x hx
  let i₀ : ι := e.symm 0
  let i₁ : ι := e.symm 1
  have hi_ne : i₀ ≠ i₁ := e.symm.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have hi_cov : ∀ j : ι, j = i₀ ∨ j = i₁ := by
    intro j
    rcases fin_two_eq (e j) with h | h
    · left; exact (e.symm_apply_eq.mpr h.symm).symm
    · right; exact (e.symm_apply_eq.mpr h.symm).symm
  have hsum_two : ∀ f : ι → ℝ, ∑ i : ι, f i = f i₀ + f i₁ := by
    intro f
    rw [← Equiv.sum_comp e.symm f, Fin.sum_univ_two]
  have hmix_zs : ∀ z : StrategyAmbient A, mixedPayoffVec u i₀ z + mixedPayoffVec u i₁ z = 0 := by
    intro z
    simp only [mixedPayoffVec_def, GameTheory.multilinearPayoff_apply, ← Finset.sum_add_distrib,
      ← mul_add]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have ha := hzs a
    rw [hsum_two fun i ↦ u i a] at ha
    rw [ha, mul_zero]
  have hq_indiff : ∀ i : ι,
      ⟪playerPayoffField u i q, x i⟫_ℝ = ⟪playerPayoffField u i q, q i⟫_ℝ := by
    intro i
    have hsupp := (isStrategyMixedNE_iff_support u
      (strategySpaceInt_subset_strategySpace A hq)).mp hne i
    obtain ⟨a₀⟩ := hneA i
    have hconst : ∀ b : A i, playerPayoffField u i q b = playerPayoffField u i q a₀ := fun b ↦
      le_antisymm (hsupp a₀ b ((hq i).2 a₀)) (hsupp b a₀ ((hq i).2 b))
    have h1 : ⟪playerPayoffField u i q, x i⟫_ℝ = playerPayoffField u i q a₀ := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hconst, ← Finset.sum_mul, (hx i).2, one_mul]
    have h2 : ⟪playerPayoffField u i q, q i⟫_ℝ = playerPayoffField u i q a₀ := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, hconst, ← Finset.sum_mul, (hq i).1.2, one_mul]
    exact h1.trans h2.symm
  have hupd01 :
      (WithLp.toLp 2 (Function.update x.ofLp i₀ (q i₀)) : StrategyAmbient A) =
        WithLp.toLp 2 (Function.update q.ofLp i₁ (x i₁)) := by
    ext j c
    rcases hi_cov j with rfl | rfl
    · simp [hi_ne]
    · simp [hi_ne.symm]
  have hupd10 :
      (WithLp.toLp 2 (Function.update x.ofLp i₁ (q i₁)) : StrategyAmbient A) =
        WithLp.toLp 2 (Function.update q.ofLp i₀ (x i₀)) := by
    ext j c
    rcases hi_cov j with rfl | rfl
    · simp [hi_ne]
    · simp [hi_ne.symm]
  have hq0 : ⟪playerPayoffField u i₀ x, q i₀⟫_ℝ = -mixedPayoffVec u i₁ q := by
    rw [← mixedPayoffVec_update_eq_inner, hupd01]
    have h0 := hmix_zs (WithLp.toLp 2 (Function.update q.ofLp i₁ (x i₁)))
    rw [mixedPayoffVec_update_eq_inner, hq_indiff i₁, ← mixedPayoffVec_eq_inner_payoffField] at h0
    linarith
  have hq1 : ⟪playerPayoffField u i₁ x, q i₁⟫_ℝ = -mixedPayoffVec u i₀ q := by
    rw [← mixedPayoffVec_update_eq_inner, hupd10]
    have h1 := hmix_zs (WithLp.toLp 2 (Function.update q.ofLp i₀ (x i₀)))
    rw [mixedPayoffVec_update_eq_inner, hq_indiff i₀, ← mixedPayoffVec_eq_inner_payoffField] at h1
    linarith
  have hprob : ∀ i, measureMass (strategyIntMeasure hq) i = 1 :=
    isProbabilityMeasure_iff.mp (isProbabilityMeasure_strategyIntMeasure hq)
  simp_rw [hprob, one_mul, normalizedMeasureVec_strategyIntMeasure]
  rw [hsum_two]
  simp_rw [inner_sub_right, ← mixedPayoffVec_eq_inner_payoffField]
  rw [hq0, hq1]
  linarith [hmix_zs x, hmix_zs q]

/-- Specialization of `isHarmonicWith_of_equiv_finTwo_zeroSum_isStrategyMixedNE` under
`Fintype.card ι = 2`. -/
theorem isHarmonicWith_of_card_two_zeroSum_isStrategyMixedNE [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] (hcard : Fintype.card ι = 2)
    {u : ι → (∀ j, A j) → ℝ} (hzs : ∀ a : (∀ j, A j), ∑ i : ι, u i a = 0)
    {q : StrategyAmbient A} (hq : q ∈ strategySpaceInt A) (hne : IsStrategyMixedNE u q) :
    IsHarmonicWith u (strategyIntMeasure hq) :=
  isHarmonicWith_of_equiv_finTwo_zeroSum_isStrategyMixedNE
    (Fintype.equivFinOfCardEq hcard) hzs hq hne

/-- Two-player `Fin 2` specialization: if `∀ a, u 0 a + u 1 a = 0` and `q ∈ strategySpaceInt A`
is a mixed Nash equilibrium, then `u` is harmonic with probability measure `strategyIntMeasure hq`
(`Appendix/App-Harmonic.tex:354-374`). -/
theorem isHarmonicWith_of_twoPlayer_zeroSum_isStrategyMixedNE {A : Fin 2 → Type*}
    [∀ i, Fintype (A i)]
    {u : Fin 2 → (∀ j, A j) → ℝ} (hzs : ∀ a : (∀ j, A j), u 0 a + u 1 a = 0)
    {q : StrategyAmbient A} (hq : q ∈ strategySpaceInt A) (hne : IsStrategyMixedNE u q) :
    IsHarmonicWith u (strategyIntMeasure hq) :=
  isHarmonicWith_of_equiv_finTwo_zeroSum_isStrategyMixedNE (Equiv.refl (Fin 2))
    (fun a ↦ by simpa only [Fin.sum_univ_two] using hzs a) hq hne

/-- Convenience specialization for canonical `GameTheory.zeroSumPayoff f` on
`GameTheory.twoPlayerSpace E₁ E₂`: any interior mixed Nash equilibrium `q` makes
`GameTheory.zeroSumPayoff f` harmonic with probability measure `strategyIntMeasure hq`. -/
theorem isHarmonicWith_zeroSumPayoff_isStrategyMixedNE.{u} {E₁ E₂ : Type u}
    (f : E₁ → E₂ → ℝ) [∀ i, Fintype (GameTheory.twoPlayerSpace E₁ E₂ i)]
    {q : StrategyAmbient (GameTheory.twoPlayerSpace E₁ E₂)}
    (hq : q ∈ strategySpaceInt (GameTheory.twoPlayerSpace E₁ E₂))
    (hne : IsStrategyMixedNE (GameTheory.zeroSumPayoff f) q) :
    IsHarmonicWith (GameTheory.zeroSumPayoff f) (strategyIntMeasure hq) :=
  isHarmonicWith_of_twoPlayer_zeroSum_isStrategyMixedNE
    (fun a ↦ by simp [GameTheory.zeroSumPayoff_zero, GameTheory.zeroSumPayoff_one]) hq hne

end NonStrategicAndZeroSum

end Papers.arxiv_2412_20203

end
