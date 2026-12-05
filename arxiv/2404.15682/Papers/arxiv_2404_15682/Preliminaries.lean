module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Maria Pacurar, Ovidiu Popescu,
   "Fixed points for three point generalized orbital triangular contractions", arXiv:2404.15682,
   https://arxiv.org/abs/2404.15682. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import PaperLib.Topology.FixedPoint.TrianglePerimeter

import Mathlib.Topology.Order.LiminfLimsup

/-!
# Preliminaries for Three-Point Generalized Orbital Triangular Contractions

Foundational definitions and orbit helpers for Păcurar and Popescu, *Fixed points for three point
generalized orbital triangular contractions* (`arXiv:2404.15682`), building on `PaperLib`
definitions for Kannan contractions (`IsKannanContraction`), Chatterjea contractions
(`IsChatterjeaContraction`), triangle-perimeter contractions (`IsTrianglePerimeterContraction`),
and prime period (`Function.minimalPeriod`).

## Main declarations

- `Papers.arxiv_2404_15682.IsBanachContractionWith`,
  `Papers.arxiv_2404_15682.IsBanachContraction`: Banach contraction predicates on pseudometric
  spaces and bridges to `ContractingWith` and `Continuous`.
- `Papers.arxiv_2404_15682.IsGeneralizedKannanWith`,
  `Papers.arxiv_2404_15682.IsGeneralizedKannan`: Petrov–Bisht generalized Kannan mappings.
- `Papers.arxiv_2404_15682.no_prime_period_two_iff`,
  `Papers.arxiv_2404_15682.eventually_iterate_ne_and_ne_apply`,
  `Papers.arxiv_2404_15682.injective_iterate_of_step_dist_le`: prime period-two and Picard
  orbit injectivity helpers.

## Source correspondence

- Source preprint: `arXiv:2404.15682`, Section 2 (Preliminaries).
- Definition 2.1(i) (Banach contraction): `IsBanachContractionWith`, `IsBanachContraction`.
- Definition 2.1(ii)–(iv): `IsKannanContraction`, `IsChatterjeaContraction`,
  `IsTrianglePerimeterContraction` (imported from `PaperLib.Topology.FixedPoint`).
- Definition 2.2 (periodic point and prime period): `Function.IsPeriodicPt`,
  `Function.minimalPeriod`, `no_prime_period_two_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_15682

open Filter Function
open scoped Topology NNReal

section BanachContraction

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Banach contraction* with constant
$C \in [0, 1)$ if $d(Tx, Ty) \le C \, d(x, y)$ for all $x, y \in X$. -/
def IsBanachContractionWith {X : Type*} [PseudoMetricSpace X] (C : ℝ) (T : X → X) : Prop :=
  0 ≤ C ∧ C < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y

/-- Unfolding characterization of `IsBanachContractionWith C T`. -/
@[grind =]
lemma isBanachContractionWith_iff {X : Type*} [PseudoMetricSpace X] {C : ℝ} {T : X → X} :
    IsBanachContractionWith C T ↔
      0 ≤ C ∧ C < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤ C * dist x y :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Banach contraction* if it satisfies
`IsBanachContractionWith C T` for some $C \in [0, 1)$. -/
def IsBanachContraction {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ C : ℝ, IsBanachContractionWith C T

/-- Unfolding characterization of `IsBanachContraction T`. -/
@[grind =]
lemma isBanachContraction_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsBanachContraction T ↔ ∃ C : ℝ, IsBanachContractionWith C T :=
  Iff.rfl

/-- Equivalence between `IsBanachContractionWith C T` and `ContractingWith` on a metric space. -/
theorem isBanachContractionWith_iff_contractingWith {X : Type*} [MetricSpace X] {C : ℝ}
    {T : X → X} :
    IsBanachContractionWith C T ↔ ∃ hC : 0 ≤ C, ContractingWith ⟨C, hC⟩ T := by
  rw [isBanachContractionWith_iff]
  constructor
  · rintro ⟨hC₀, hC₁, hdist⟩
    exact ⟨hC₀, ⟨NNReal.coe_lt_one.mp hC₁, LipschitzWith.of_dist_le_mul hdist⟩⟩
  · rintro ⟨hC₀, hK⟩
    exact ⟨hC₀, NNReal.coe_lt_one.mpr hK.1, hK.dist_le_mul⟩

/-- Equivalence between `IsBanachContraction T` and existence of `K : ℝ≥0` with
`ContractingWith K T` on a metric space. -/
theorem isBanachContraction_iff_exists_contractingWith {X : Type*} [MetricSpace X] {T : X → X} :
    IsBanachContraction T ↔ ∃ K : ℝ≥0, ContractingWith K T := by
  rw [isBanachContraction_iff]
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨hC₀, hK⟩ := isBanachContractionWith_iff_contractingWith.mp hC
    exact ⟨⟨C, hC₀⟩, hK⟩
  · rintro ⟨K, hK⟩
    exact ⟨(K : ℝ), isBanachContractionWith_iff_contractingWith.mpr ⟨K.coe_nonneg, hK⟩⟩

/-- Every Banach contraction on a metric space is continuous. -/
theorem IsBanachContraction.continuous {X : Type*} [MetricSpace X] {T : X → X}
    (hT : IsBanachContraction T) : Continuous T := by
  obtain ⟨_, hK⟩ := isBanachContraction_iff_exists_contractingWith.mp hT
  exact hK.2.continuous

end BanachContraction

section GeneralizedKannan

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan mapping* with
constant $C \in [0, 2/3)$ if
$d(Tx, Ty) + d(Ty, Tz) + d(Tz, Tx) \le C \bigl(d(x, Tx) + d(y, Ty) + d(z, Tz)\bigr)$
for all pairwise distinct points $x, y, z \in X$. -/
def IsGeneralizedKannanWith {X : Type*} [PseudoMetricSpace X] (C : ℝ) (T : X → X) : Prop :=
  0 ≤ C ∧ C < 2 / 3 ∧
    ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
      dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
        C * (dist x (T x) + dist y (T y) + dist z (T z))

/-- Unfolding characterization of `IsGeneralizedKannanWith C T`. -/
@[grind =]
lemma isGeneralizedKannanWith_iff {X : Type*} [PseudoMetricSpace X] {C : ℝ} {T : X → X} :
    IsGeneralizedKannanWith C T ↔
      0 ≤ C ∧ C < 2 / 3 ∧
        ∀ ⦃x y z : X⦄, x ≠ y → y ≠ z → x ≠ z →
          dist (T x) (T y) + dist (T y) (T z) + dist (T z) (T x) ≤
            C * (dist x (T x) + dist y (T y) + dist z (T z)) :=
  Iff.rfl

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *generalized Kannan mapping* if it
satisfies `IsGeneralizedKannanWith C T` for some $C \in [0, 2/3)$. -/
def IsGeneralizedKannan {X : Type*} [PseudoMetricSpace X] (T : X → X) : Prop :=
  ∃ C : ℝ, IsGeneralizedKannanWith C T

/-- Unfolding characterization of `IsGeneralizedKannan T`. -/
@[grind =]
lemma isGeneralizedKannan_iff {X : Type*} [PseudoMetricSpace X] {T : X → X} :
    IsGeneralizedKannan T ↔ ∃ C : ℝ, IsGeneralizedKannanWith C T :=
  Iff.rfl

end GeneralizedKannan

section OrbitHelpers

/-- A self-mapping $T : X \to X$ has no periodic points of prime period $2$ if and only if
every point satisfying $T^{[2]}(z) = z$ is already a fixed point of $T$. -/
theorem no_prime_period_two_iff {X : Type*} {T : X → X} :
    (∀ z : X, Function.minimalPeriod T z ≠ 2) ↔ ∀ z : X, T^[2] z = z → T z = z := by
  simp only [Function.minimalPeriod_ne_two_iff, Function.iterate_succ_apply',
    Function.iterate_zero_apply]

/-- If the Picard orbit $n \mapsto T^{[n]}(x_0)$ is injective, then for any point $p$, eventually
$T^{[n]}(x_0) \ne p$, $p \ne T(T^{[n]}(x_0))$, and $T^{[n]}(x_0) \ne T(T^{[n]}(x_0))$. -/
theorem eventually_iterate_ne_and_ne_apply {X : Type*} {T : X → X} {x₀ p : X}
    (hinj : Function.Injective (fun n ↦ T^[n] x₀)) :
    ∀ᶠ n in Filter.atTop,
      T^[n] x₀ ≠ p ∧ p ≠ T (T^[n] x₀) ∧ T^[n] x₀ ≠ T (T^[n] x₀) := by
  have h1 : ∀ᶠ n in Filter.atTop, T^[n] x₀ ≠ p := by
    by_cases hex : ∃ m : ℕ, T^[m] x₀ = p
    · obtain ⟨m, rfl⟩ := hex
      exact Filter.eventually_atTop.mpr ⟨m + 1, fun n hn h ↦ absurd (hinj h) (by omega)⟩
    · push Not at hex
      exact Filter.Eventually.of_forall hex
  have h2 : ∀ᶠ n in Filter.atTop, p ≠ T (T^[n] x₀) := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h1
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn h ↦
      hN (n + 1) (by omega) (by simpa only [Function.iterate_succ_apply'] using h.symm)⟩
  have h3 : ∀ n : ℕ, T^[n] x₀ ≠ T (T^[n] x₀) := fun n h ↦
    absurd (hinj (h.trans (Function.iterate_succ_apply' T n x₀).symm)) (by omega)
  exact h1.and (h2.and (Filter.Eventually.of_forall h3))

/-- If the Picard orbit of $x_0$ avoids fixed points and consecutive step distances contract by
a factor $r < 1$, then $n \mapsto T^{[n]}(x_0)$ is injective. -/
theorem injective_iterate_of_step_dist_le {X : Type*} [MetricSpace X] {T : X → X} {x₀ : X}
    {r : ℝ} (hr₁ : r < 1) (hfix : ∀ n : ℕ, ¬ IsFixedPt T (T^[n] x₀))
    (hstep : ∀ n : ℕ,
      dist (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ r * dist (T^[n] x₀) (T^[n + 1] x₀)) :
    Function.Injective (fun n ↦ T^[n] x₀) := by
  have hanti : StrictAnti (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) := by
    refine strictAnti_nat_of_succ_lt fun n ↦ ?_
    have hne : T^[n] x₀ ≠ T^[n + 1] x₀ := iterate_ne_iterate_succ_of_not_isFixedPt (hfix n)
    have hpos : 0 < dist (T^[n] x₀) (T^[n + 1] x₀) := dist_pos.mpr hne
    exact (hstep n).trans_lt (by nlinarith)
  intro i j hij
  have hij1 : T^[i + 1] x₀ = T^[j + 1] x₀ := by
    simp only [Function.iterate_succ_apply', hij]
  exact hanti.injective (by simp only [hij, hij1])

end OrbitHelpers

end Papers.arxiv_2404_15682
