module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Probability.Density

/-!
# Two-Sided Spatial Markov Density Families and Marginals

This module formalizes the foundational definitions from Section 2 of Frank Redig and Berend van
Tol, *"Non-equilibrium steady states with a spatial Markov structure"* (`arXiv:2411.11425v1`),
under standard Lean axioms.

Given positive boundary reservoir parameters $a, b \in \mathbb{R}^+$ with $a \neq b$ and the
open interval $I_{a,b} = (a \wedge b, a \vee b)$ (`Set.uIoo a b`), we model:

* the ordered open simplex `orderedSimplex n a b` of strictly monotone (when $a < b$) or strictly
  antitone (when $b < a$) $n$-tuples in $I_{a,b}^n$;
* one-site density kernels `IsOneSiteDensity` and $n$-site probability density families
  `IsSiteDensityFamily`, together with the associated absolutely continuous probability measures
  `siteMeasure`;
* single- and two-coordinate slicing (`updateCoord`, `updateTwoCoords`), prefix and suffix tuple
  projections (`prefixTuple`, `suffixTuple`), marginal densities `siteMarginal`, and conditional
  densities `condDensity`;
* the two-sided spatial Markov property (`HasTwoSidedMarkovEq`, `IsTwoSidedMarkov`) and reversal
  symmetry (`IsSymmetricFamily`).

## Main declarations

* `Papers.arxiv_2411_11425.orderedSimplex`: the open simplex of strictly ordered $n$-tuples
  between $a$ and $b$.
* `Papers.arxiv_2411_11425.IsOneSiteDensity`: joint measurability, nonnegativity, interval
  support confinement, and unit normalization for a single-site density kernel $\Lambda^1_{a,b}$.
* `Papers.arxiv_2411_11425.IsSiteDensityFamily`: standing axioms for a family
  $\{\Lambda^n_{a,b}\}_{n \ge 0}$ of $n$-site probability densities with $\Lambda^0_{a,b} = 1$.
* `Papers.arxiv_2411_11425.siteMeasure`: the measure on $\mathbb{R}^n$ with Lebesgue density
  $\Lambda^n_{a,b}$.
* `Papers.arxiv_2411_11425.updateCoord`, `Papers.arxiv_2411_11425.updateTwoCoords`: coordinate
  insertion maps for single- and two-site marginal integration.
* `Papers.arxiv_2411_11425.siteMarginal`, `Papers.arxiv_2411_11425.condDensity`: the $j$-th
  marginal density $\Lambda^{n,j}_{a,b}$ and conditional density
  $\Lambda^n_{a,b}(\cdot \mid \Theta_j = \theta_j)$.
* `Papers.arxiv_2411_11425.prefixTuple`, `Papers.arxiv_2411_11425.suffixTuple`: the sub-tuples
  $(\theta_1, \dots, \theta_{j-1})$ and $(\theta_{j+1}, \dots, \theta_n)$ around site $j$.
* `Papers.arxiv_2411_11425.HasTwoSidedMarkovEq`, `Papers.arxiv_2411_11425.IsTwoSidedMarkov`,
  `Papers.arxiv_2411_11425.IsSymmetricFamily`: the two-sided spatial Markov property, full
  one-site support condition, and boundary-reversal symmetry.

## Source correspondence

* Section 2 preamble, eq. (2) (`main.tex`, lines 169–177):
  `Papers.arxiv_2411_11425.IsSiteDensityFamily`, `Papers.arxiv_2411_11425.siteMeasure`,
  `Papers.arxiv_2411_11425.IsSiteDensityFamily.siteMeasure_real_apply`.
* Section 2 preamble, eqs. (3)–(4) (`main.tex`, lines 180–192):
  `Papers.arxiv_2411_11425.siteMarginal`, `Papers.arxiv_2411_11425.condDensity`.
* Definition 2.1 (`\label{def:sym_two_sided}`, `main.tex`, lines 200–229):
  `Papers.arxiv_2411_11425.HasTwoSidedMarkovEq`,
  `Papers.arxiv_2411_11425.HasTwoSidedMarkovEq.condDensity_eq`,
  `Papers.arxiv_2411_11425.IsTwoSidedMarkov`, `Papers.arxiv_2411_11425.IsSymmetricFamily`.
* Remark 2.2 (`main.tex`, lines 231–233): `Papers.arxiv_2411_11425.orderedSimplex`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Ordered open simplex -/

/-- The open simplex of $n$-tuples in `Set.uIoo a b` that are strictly increasing when `a < b` and
strictly decreasing when `b < a` (empty when `a = b`). -/
def orderedSimplex (n : ℕ) (a b : ℝ) : Set (Fin n → ℝ) :=
  {θ | (∀ i, θ i ∈ Set.uIoo a b) ∧ ((a < b ∧ StrictMono θ) ∨ (b < a ∧ StrictAnti θ))}

theorem orderedSimplex_def (n : ℕ) (a b : ℝ) :
    orderedSimplex n a b =
      {θ | (∀ i, θ i ∈ Set.uIoo a b) ∧ ((a < b ∧ StrictMono θ) ∨ (b < a ∧ StrictAnti θ))} := by
  rfl

@[simp, grind =]
theorem mem_orderedSimplex {n : ℕ} {a b : ℝ} {θ : Fin n → ℝ} :
    θ ∈ orderedSimplex n a b ↔
      (∀ i, θ i ∈ Set.uIoo a b) ∧ ((a < b ∧ StrictMono θ) ∨ (b < a ∧ StrictAnti θ)) :=
  Iff.rfl

/-- When `a < b`, membership in `orderedSimplex n a b` means every coordinate lies in `Set.Ioo a b`
and `θ` is strictly monotone. -/
theorem mem_orderedSimplex_of_lt {n : ℕ} {a b : ℝ} (hab : a < b) {θ : Fin n → ℝ} :
    θ ∈ orderedSimplex n a b ↔ (∀ i, θ i ∈ Set.Ioo a b) ∧ StrictMono θ := by
  have hnot : ¬ b < a := not_lt_of_gt hab
  simp [orderedSimplex, Set.uIoo_of_lt hab, hab, hnot]

/-- When `b < a`, membership in `orderedSimplex n a b` means every coordinate lies in `Set.Ioo b a`
and `θ` is strictly antitone. -/
theorem mem_orderedSimplex_of_gt {n : ℕ} {a b : ℝ} (hba : b < a) {θ : Fin n → ℝ} :
    θ ∈ orderedSimplex n a b ↔ (∀ i, θ i ∈ Set.Ioo b a) ∧ StrictAnti θ := by
  have hnot : ¬ a < b := not_lt_of_gt hba
  simp [orderedSimplex, Set.uIoo_of_gt hba, hba, hnot]

/-- When the boundary parameters coincide, `orderedSimplex n a a` is empty. -/
@[simp]
theorem orderedSimplex_self (n : ℕ) (a : ℝ) : orderedSimplex n a a = ∅ := by
  ext θ
  simp

private lemma strictMono_comp_rev_iff {n : ℕ} {θ : Fin n → ℝ} :
    StrictMono (θ ∘ Fin.rev) ↔ StrictAnti θ := by
  constructor
  · intro h i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    simpa [Function.comp_def] using h hrev
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)

private lemma strictAnti_comp_rev_iff {n : ℕ} {θ : Fin n → ℝ} :
    StrictAnti (θ ∘ Fin.rev) ↔ StrictMono θ := by
  constructor
  · intro h i j hij
    have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    simpa [Function.comp_def] using h hrev
  · intro h i j hij
    exact h (Fin.rev_lt_rev.mpr hij)

/-- Reversing the tuple coordinates and swapping `(a, b)` preserves membership in
`orderedSimplex`. -/
theorem orderedSimplex_comm_rev {n : ℕ} {a b : ℝ} {θ : Fin n → ℝ} :
    θ ∘ Fin.rev ∈ orderedSimplex n b a ↔ θ ∈ orderedSimplex n a b := by
  simp only [mem_orderedSimplex, Set.uIoo_comm b a, strictMono_comp_rev_iff,
    strictAnti_comp_rev_iff]
  refine and_congr ?_ or_comm
  constructor
  · intro h i
    simpa using h i.rev
  · intro h i
    exact h i.rev

/-- The ordered open simplex `orderedSimplex n a b` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_orderedSimplex (n : ℕ) (a b : ℝ) : IsOpen (orderedSimplex n a b) := by
  have hbox : IsOpen {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.uIoo a b} := by
    have : {θ : Fin n → ℝ | ∀ i, θ i ∈ Set.uIoo a b} =
        ⋂ i : Fin n, (fun θ : Fin n → ℝ ↦ θ i) ⁻¹' Set.uIoo a b := by
      ext θ; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hmono : IsOpen {θ : Fin n → ℝ | StrictMono θ} := by
    have : {θ : Fin n → ℝ | StrictMono θ} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {θ : Fin n → ℝ | θ i < θ j} := by
      ext θ; simp [StrictMono]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply i) (continuous_apply j)
  have hanti : IsOpen {θ : Fin n → ℝ | StrictAnti θ} := by
    have : {θ : Fin n → ℝ | StrictAnti θ} =
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {θ : Fin n → ℝ | θ j < θ i} := by
      ext θ; simp [StrictAnti]
    rw [this]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_apply j) (continuous_apply i)
  rcases lt_trichotomy a b with hab | rfl | hba
  · have : orderedSimplex n a b =
        {θ | ∀ i, θ i ∈ Set.uIoo a b} ∩ {θ | StrictMono θ} := by
      ext θ; simp [orderedSimplex, hab, not_lt_of_gt hab]
    rw [this]
    exact hbox.inter hmono
  · simp
  · have : orderedSimplex n a b =
        {θ | ∀ i, θ i ∈ Set.uIoo a b} ∩ {θ | StrictAnti θ} := by
      ext θ; simp [orderedSimplex, hba, not_lt_of_gt hba]
    rw [this]
    exact hbox.inter hanti

/-- The ordered open simplex `orderedSimplex n a b` is Borel measurable. -/
theorem measurableSet_orderedSimplex (n : ℕ) (a b : ℝ) : MeasurableSet (orderedSimplex n a b) :=
  (isOpen_orderedSimplex n a b).measurableSet

/-! ### One-site and $n$-site density families -/

/-- A kernel `Λ₁ : ℝ → ℝ → ℝ → ℝ` is a valid one-site probability density family if it is jointly
measurable and, for all distinct positive boundary parameters `a, b > 0`, `Λ₁ a b` is nonnegative,
vanishes outside `Set.uIoo a b`, is Lebesgue integrable, and integrates to `1`. -/
def IsOneSiteDensity (Λ₁ : ℝ → ℝ → ℝ → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ × ℝ ↦ Λ₁ p.1 p.2.1 p.2.2) ∧
    ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      (∀ x, 0 ≤ Λ₁ a b x) ∧
      (∀ x, x ∉ Set.uIoo a b → Λ₁ a b x = 0) ∧
      Integrable (Λ₁ a b) volume ∧
      ∫ x, Λ₁ a b x = 1

theorem isOneSiteDensity_def (Λ₁ : ℝ → ℝ → ℝ → ℝ) :
    IsOneSiteDensity Λ₁ =
      (Measurable (fun p : ℝ × ℝ × ℝ ↦ Λ₁ p.1 p.2.1 p.2.2) ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          (∀ x, 0 ≤ Λ₁ a b x) ∧
          (∀ x, x ∉ Set.uIoo a b → Λ₁ a b x = 0) ∧
          Integrable (Λ₁ a b) volume ∧
          ∫ x, Λ₁ a b x = 1) := by
  rfl

theorem isOneSiteDensity_iff {Λ₁ : ℝ → ℝ → ℝ → ℝ} :
    IsOneSiteDensity Λ₁ ↔
      Measurable (fun p : ℝ × ℝ × ℝ ↦ Λ₁ p.1 p.2.1 p.2.2) ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          (∀ x, 0 ≤ Λ₁ a b x) ∧
          (∀ x, x ∉ Set.uIoo a b → Λ₁ a b x = 0) ∧
          Integrable (Λ₁ a b) volume ∧
          ∫ x, Λ₁ a b x = 1 :=
  Iff.rfl

/-- Joint measurability of a one-site density kernel `Λ₁` on `ℝ × ℝ × ℝ`. -/
theorem IsOneSiteDensity.measurable {Λ₁ : ℝ → ℝ → ℝ → ℝ} (h : IsOneSiteDensity Λ₁) :
    Measurable (fun p : ℝ × ℝ × ℝ ↦ Λ₁ p.1 p.2.1 p.2.2) :=
  h.1

/-- Measurability of `Λ₁ a b` for fixed boundary parameters `a` and `b`. -/
theorem IsOneSiteDensity.measurable_apply {Λ₁ : ℝ → ℝ → ℝ → ℝ} (h : IsOneSiteDensity Λ₁)
    (a b : ℝ) : Measurable (Λ₁ a b) :=
  h.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Pointwise nonnegativity of `Λ₁ a b` for distinct `a, b > 0`. -/
theorem IsOneSiteDensity.apply_nonneg {Λ₁ : ℝ → ℝ → ℝ → ℝ} (h : IsOneSiteDensity Λ₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (x : ℝ) : 0 ≤ Λ₁ a b x :=
  (h.2 ha hb hab).1 x

/-- `Λ₁ a b` vanishes outside `Set.uIoo a b` for distinct `a, b > 0`. -/
theorem IsOneSiteDensity.apply_eq_zero_of_notMem_uIoo {Λ₁ : ℝ → ℝ → ℝ → ℝ}
    (h : IsOneSiteDensity Λ₁) {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hx : x ∉ Set.uIoo a b) : Λ₁ a b x = 0 :=
  (h.2 ha hb hab).2.1 x hx

/-- Lebesgue integrability of `Λ₁ a b` for distinct `a, b > 0`. -/
theorem IsOneSiteDensity.integrable {Λ₁ : ℝ → ℝ → ℝ → ℝ} (h : IsOneSiteDensity Λ₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : Integrable (Λ₁ a b) volume :=
  (h.2 ha hb hab).2.2.1

/-- Unit normalization `∫ x, Λ₁ a b x = 1` for distinct `a, b > 0`. -/
theorem IsOneSiteDensity.integral_eq_one {Λ₁ : ℝ → ℝ → ℝ → ℝ} (h : IsOneSiteDensity Λ₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) : ∫ x, Λ₁ a b x = 1 :=
  (h.2 ha hb hab).2.2.2

/-- A family `Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ` is an $n$-site probability density family if
`Λ 0 a b = 1`, each `Λ n` is jointly measurable in `(a, b, θ)`, and for every `n ≥ 1` and distinct
`a, b > 0`, `Λ n a b` is nonnegative, vanishes off `(Set.uIoo a b)^n`, is Lebesgue integrable on
`Fin n → ℝ`, and integrates to `1`. -/
def IsSiteDensityFamily (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ a b θ, Λ 0 a b θ = 1) ∧
    (∀ n, Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ Λ n p.1 p.2.1 p.2.2)) ∧
    ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      (∀ θ, 0 ≤ Λ n a b θ) ∧
      (∀ θ, (∃ i, θ i ∉ Set.uIoo a b) → Λ n a b θ = 0) ∧
      Integrable (Λ n a b) volume ∧
      ∫ θ, Λ n a b θ = 1

theorem isSiteDensityFamily_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    IsSiteDensityFamily Λ =
      ((∀ a b θ, Λ 0 a b θ = 1) ∧
        (∀ n, Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ Λ n p.1 p.2.1 p.2.2)) ∧
        ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          (∀ θ, 0 ≤ Λ n a b θ) ∧
          (∀ θ, (∃ i, θ i ∉ Set.uIoo a b) → Λ n a b θ = 0) ∧
          Integrable (Λ n a b) volume ∧
          ∫ θ, Λ n a b θ = 1) := by
  rfl

theorem isSiteDensityFamily_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    IsSiteDensityFamily Λ ↔
      (∀ a b θ, Λ 0 a b θ = 1) ∧
        (∀ n, Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ Λ n p.1 p.2.1 p.2.2)) ∧
        ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          (∀ θ, 0 ≤ Λ n a b θ) ∧
          (∀ θ, (∃ i, θ i ∉ Set.uIoo a b) → Λ n a b θ = 0) ∧
          Integrable (Λ n a b) volume ∧
          ∫ θ, Λ n a b θ = 1 :=
  Iff.rfl

/-- The measure on `Fin n → ℝ` with Lebesgue density `Λ n a b`. -/
noncomputable def siteMeasure (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (a b : ℝ) :
    Measure (Fin n → ℝ) :=
  volume.withDensity (fun θ ↦ ENNReal.ofReal (Λ n a b θ))

theorem siteMeasure_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (a b : ℝ) :
    siteMeasure Λ n a b = volume.withDensity (fun θ ↦ ENNReal.ofReal (Λ n a b θ)) := by
  rfl

/-- Zero-site boundary convention `Λ 0 a b θ = 1`. -/
theorem IsSiteDensityFamily.zero_apply {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (a b : ℝ) (θ : Fin 0 → ℝ) : Λ 0 a b θ = 1 :=
  hΛ.1 a b θ

/-- Joint measurability of `Λ n` on `ℝ × ℝ × (Fin n → ℝ)`. -/
theorem IsSiteDensityFamily.measurable {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ Λ n p.1 p.2.1 p.2.2) :=
  hΛ.2.1 n

/-- Measurability of `Λ n a b` on `Fin n → ℝ` for fixed boundary parameters `a` and `b`. -/
theorem IsSiteDensityFamily.measurable_apply {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (n : ℕ) (a b : ℝ) : Measurable (Λ n a b) :=
  (hΛ.measurable n).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Pointwise nonnegativity of `Λ n a b θ` for all `n : ℕ` (including `n = 0`) and distinct
`a, b > 0`. -/
theorem IsSiteDensityFamily.apply_nonneg {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (θ : Fin n → ℝ) : 0 ≤ Λ n a b θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hΛ.zero_apply]
    exact zero_le_one
  · exact (hΛ.2.2 n hn ha hb hab).1 θ

/-- `Λ n a b θ = 0` whenever some coordinate `θ i` lies outside `Set.uIoo a b`. -/
theorem IsSiteDensityFamily.apply_eq_zero_of_notMem_uIoo {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {θ : Fin n → ℝ} (hθ : ∃ i, θ i ∉ Set.uIoo a b) : Λ n a b θ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨i, _⟩ := hθ
    exact i.elim0
  · exact (hΛ.2.2 n hn ha hb hab).2.1 θ hθ

/-- Lebesgue integrability of `Λ n a b` on `Fin n → ℝ` for all `n : ℕ` and distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.integrable {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Integrable (Λ n a b) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Λ 0 a b = fun _ ↦ (1 : ℝ) := funext (hΛ.zero_apply a b)
    rw [this]
    exact integrable_const 1
  · exact (hΛ.2.2 n hn ha hb hab).2.2.1

/-- Unit normalization `∫ θ, Λ n a b θ = 1` for `1 ≤ n` and distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.integral_eq_one {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) : ∫ θ, Λ n a b θ = 1 :=
  (hΛ.2.2 n hn ha hb hab).2.2.2

/-- Unit normalization `∫ θ, Λ n a b θ = 1` for every `n : ℕ` (including `n = 0`, since volume on
`Fin 0 → ℝ` has total mass `1` and `Λ 0 a b = 1`) and distinct `a, b > 0`. -/
theorem IsSiteDensityFamily.integral_eq_one_all {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∫ θ, Λ n a b θ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hΛ.zero_apply, measureReal_def, volume_pi, Measure.pi_empty_univ]
  · exact hΛ.integral_eq_one hn ha hb hab

/-- Evaluating the `1`-site member `Λ 1` of a site density family on constant `Fin 1 → ℝ` tuples
yields a valid `IsOneSiteDensity` kernel. -/
theorem IsSiteDensityFamily.isOneSiteDensity {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) :
    IsOneSiteDensity (fun a b x ↦ Λ 1 a b (fun _ ↦ x)) := by
  refine ⟨?_, ?_⟩
  · exact (hΛ.measurable 1).comp
      (measurable_fst.prodMk (measurable_snd.fst.prodMk
        (Measurable.of_eval fun _ ↦ measurable_snd.snd)))
  · intro a b ha hb hab
    have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
    have heval : ∀ x : ℝ, (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x = (fun _ : Fin 1 ↦ x) :=
      fun x ↦ funext fun _ ↦ rfl
    refine ⟨fun x ↦ hΛ.apply_nonneg ha hb hab (fun _ ↦ x), ?_, ?_, ?_⟩
    · intro x hx
      exact hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨0, hx⟩
    · exact (hmp.integrable_comp_emb
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr
        (hΛ.integrable ha hb hab)
    · have hint := (hmp.integral_comp' (Λ 1 a b)).trans (hΛ.integral_eq_one le_rfl ha hb hab)
      simpa only [heval] using hint

/-- For `1 ≤ n` and distinct `a, b > 0`, `siteMeasure Λ n a b` is a probability measure on
`Fin n → ℝ`. -/
theorem IsSiteDensityFamily.isProbabilityMeasure_siteMeasure
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    IsProbabilityMeasure (siteMeasure Λ n a b) := by
  refine ⟨?_⟩
  rw [siteMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hΛ.integrable ha hb hab)
      (Filter.Eventually.of_forall (hΛ.apply_nonneg ha hb hab)),
    hΛ.integral_eq_one hn ha hb hab, ENNReal.ofReal_one]

/-- For distinct `a, b > 0` and any Borel set `A`, the real mass `(siteMeasure Λ n a b).real A`
equals the Lebesgue set integral `∫ θ in A, Λ n a b θ`. -/
theorem IsSiteDensityFamily.siteMeasure_real_apply
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} (hΛ : IsSiteDensityFamily Λ)
    {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) :
    (siteMeasure Λ n a b).real A = ∫ θ in A, Λ n a b θ :=
  TauCeti.Probability.measureReal_withDensity_ofReal
    (Filter.Eventually.of_forall (hΛ.apply_nonneg ha hb hab)) hA
    (hΛ.measurable_apply n a b).aemeasurable

/-! ### Coordinate slicing, marginals, and conditional densities -/

/-- Insert value `x` at coordinate `j : Fin n` and fill all remaining coordinates `k ≠ j` from
`rest`. -/
def updateCoord {n : ℕ} (j : Fin n) (x : ℝ) (rest : {k : Fin n // k ≠ j} → ℝ) : Fin n → ℝ :=
  fun k ↦ if h : k = j then x else rest ⟨k, h⟩

theorem updateCoord_def {n : ℕ} (j : Fin n) (x : ℝ) (rest : {k : Fin n // k ≠ j} → ℝ) :
    updateCoord j x rest = fun k ↦ if h : k = j then x else rest ⟨k, h⟩ := by
  rfl

@[simp, grind =]
theorem updateCoord_same {n : ℕ} (j : Fin n) (x : ℝ) (rest : {k : Fin n // k ≠ j} → ℝ) :
    updateCoord j x rest j = x := by
  simp [updateCoord]

@[simp, grind =]
theorem updateCoord_of_ne {n : ℕ} (j : Fin n) (x : ℝ) (rest : {k : Fin n // k ≠ j} → ℝ)
    {k : Fin n} (hk : k ≠ j) : updateCoord j x rest k = rest ⟨k, hk⟩ := by
  simp [updateCoord, hk]

/-- Joint measurability of `updateCoord j` on `ℝ × ({k : Fin n // k ≠ j} → ℝ)`. -/
theorem measurable_updateCoord {n : ℕ} (j : Fin n) :
    Measurable (fun p : ℝ × ({k : Fin n // k ≠ j} → ℝ) ↦ updateCoord j p.1 p.2) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k = j
  · subst hk
    simpa [updateCoord] using measurable_fst
  · simp_rw [updateCoord_of_ne j _ _ hk]
    exact (measurable_pi_apply (⟨k, hk⟩ : {r : Fin n // r ≠ j})).comp measurable_snd

/-- Insert `x` at coordinate `j`, `y` at coordinate `k` (when `k ≠ j`), and fill all remaining
coordinates `r ∉ {j, k}` from `rest2`. -/
def updateTwoCoords {n : ℕ} (j k : Fin n) (x y : ℝ)
    (rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) : Fin n → ℝ :=
  fun r ↦ if hj : r = j then x else if hk : r = k then y else rest2 ⟨r, hj, hk⟩

theorem updateTwoCoords_def {n : ℕ} (j k : Fin n) (x y : ℝ)
    (rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) :
    updateTwoCoords j k x y rest2 =
      fun r ↦ if hj : r = j then x else if hk : r = k then y else rest2 ⟨r, hj, hk⟩ := by
  rfl

@[simp, grind =]
theorem updateTwoCoords_first {n : ℕ} (j k : Fin n) (x y : ℝ)
    (rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) :
    updateTwoCoords j k x y rest2 j = x := by
  simp [updateTwoCoords]

@[simp, grind =]
theorem updateTwoCoords_second {n : ℕ} {j k : Fin n} (hjk : j ≠ k) (x y : ℝ)
    (rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) :
    updateTwoCoords j k x y rest2 k = y := by
  simp [updateTwoCoords, hjk.symm]

@[simp, grind =]
theorem updateTwoCoords_other {n : ℕ} {j k : Fin n} (x y : ℝ)
    (rest2 : {r : Fin n // r ≠ j ∧ r ≠ k} → ℝ) {r : Fin n} (hrj : r ≠ j) (hrk : r ≠ k) :
    updateTwoCoords j k x y rest2 r = rest2 ⟨r, hrj, hrk⟩ := by
  simp [updateTwoCoords, hrj, hrk]

/-- The $j$-th marginal density $\Lambda^{n,j}_{a,b}(x)$, obtained by integrating `Λ n a b` over all
coordinates other than `j`. -/
noncomputable def siteMarginal (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (j : Fin n)
    (a b x : ℝ) : ℝ :=
  ∫ rest : {k : Fin n // k ≠ j} → ℝ, Λ n a b (updateCoord j x rest)

theorem siteMarginal_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (j : Fin n)
    (a b x : ℝ) :
    siteMarginal Λ n j a b x =
      ∫ rest : {k : Fin n // k ≠ j} → ℝ, Λ n a b (updateCoord j x rest) := by
  rfl

/-- The conditional density $\Lambda^n_{a,b}(\theta \mid \Theta_j = \theta_j) =
\Lambda^n_{a,b}(\theta) / \Lambda^{n,j}_{a,b}(\theta_j)$. -/
noncomputable def condDensity (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (j : Fin n)
    (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  Λ n a b θ / siteMarginal Λ n j a b (θ j)

theorem condDensity_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (n : ℕ) (j : Fin n)
    (a b : ℝ) (θ : Fin n → ℝ) :
    condDensity Λ n j a b θ = Λ n a b θ / siteMarginal Λ n j a b (θ j) := by
  rfl

/-- Prefix sub-tuple $(\theta_0, \dots, \theta_{j-1})$ of coordinates strictly preceding `j`. -/
def prefixTuple {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) : Fin j.val → ℝ :=
  fun i ↦ θ ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩

theorem prefixTuple_def {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    prefixTuple j θ = fun i ↦ θ ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ := by
  rfl

@[simp, grind =]
theorem prefixTuple_apply {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) (i : Fin j.val) :
    prefixTuple j θ i = θ ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩ := by
  rfl

/-- Suffix sub-tuple $(\theta_{j+1}, \dots, \theta_{n-1})$ of coordinates strictly following `j`. -/
def suffixTuple {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) : Fin (n - 1 - j.val) → ℝ :=
  fun i ↦ θ ⟨j.val + 1 + i.val, by omega⟩

theorem suffixTuple_def {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) :
    suffixTuple j θ = fun i ↦ θ ⟨j.val + 1 + i.val, by omega⟩ := by
  rfl

@[simp, grind =]
theorem suffixTuple_apply {n : ℕ} (j : Fin n) (θ : Fin n → ℝ) (i : Fin (n - 1 - j.val)) :
    suffixTuple j θ i = θ ⟨j.val + 1 + i.val, by omega⟩ := by
  rfl

/-- For `n = 1`, the unique marginal `siteMarginal Λ 1 0 a b x` coincides with
`Λ 1 a b (fun _ ↦ x)`. -/
@[simp]
theorem siteMarginal_one (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) (a b x : ℝ) :
    siteMarginal Λ 1 0 a b x = Λ 1 a b (fun _ ↦ x) := by
  have hconst : ∀ rest : {k : Fin 1 // k ≠ 0} → ℝ,
      updateCoord (0 : Fin 1) x rest = fun _ ↦ x := by
    intro rest
    ext k
    rw [Subsingleton.elim k 0, updateCoord_same]
  have hempty : IsEmpty {k : Fin 1 // k ≠ 0} := ⟨fun ⟨k, hk⟩ ↦ hk (Subsingleton.elim k 0)⟩
  simp [siteMarginal, hconst, measureReal_def, volume_pi, Measure.pi_empty_univ]

/-! ### Two-sided spatial Markov property and symmetry -/

/-- Multiplicative form of the two-sided spatial Markov identity: for all distinct `a, b > 0`,
site index `j : Fin n`, and `θ ∈ (Set.uIoo a b)^n`, `Λ n a b θ` factors as the $j$-th marginal at
`θ j` times the prefix $(j - 1)$-site density on $(a, \theta_j)$ and the suffix $(n - j)$-site
density on $(\theta_j, b)$. -/
def HasTwoSidedMarkovEq (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n (j : Fin n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
    (∀ i, θ i ∈ Set.uIoo a b) →
      Λ n a b θ =
        siteMarginal Λ n j a b (θ j) *
          Λ j.val a (θ j) (prefixTuple j θ) *
          Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ)

theorem hasTwoSidedMarkovEq_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    HasTwoSidedMarkovEq Λ =
      (∀ n (j : Fin n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
        (∀ i, θ i ∈ Set.uIoo a b) →
          Λ n a b θ =
            siteMarginal Λ n j a b (θ j) *
              Λ j.val a (θ j) (prefixTuple j θ) *
              Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ)) := by
  rfl

theorem hasTwoSidedMarkovEq_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    HasTwoSidedMarkovEq Λ ↔
      ∀ n (j : Fin n) {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
        (∀ i, θ i ∈ Set.uIoo a b) →
          Λ n a b θ =
            siteMarginal Λ n j a b (θ j) *
              Λ j.val a (θ j) (prefixTuple j θ) *
              Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) :=
  Iff.rfl

/-- Direct application of `HasTwoSidedMarkovEq` at a tuple `θ ∈ (Set.uIoo a b)^n`. -/
theorem HasTwoSidedMarkovEq.apply {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {θ : Fin n → ℝ}
    (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ =
      siteMarginal Λ n j a b (θ j) *
        Λ j.val a (θ j) (prefixTuple j θ) *
        Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) :=
  hM n j ha hb hab θ hθ

/-- Conditional-density form of the two-sided spatial Markov property: when `θ ∈ (Set.uIoo a b)^n`
and `θ j ∈ Function.support (siteMarginal Λ n j a b)`, conditioning on `Θ_j = θ j` factors the
joint density into prefix and suffix densities. -/
theorem HasTwoSidedMarkovEq.condDensity_eq {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hM : HasTwoSidedMarkovEq Λ) {n : ℕ} (j : Fin n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {θ : Fin n → ℝ}
    (hθ : ∀ i, θ i ∈ Set.uIoo a b)
    (hsupp : θ j ∈ Function.support (siteMarginal Λ n j a b)) :
    condDensity Λ n j a b θ =
      Λ j.val a (θ j) (prefixTuple j θ) * Λ (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  have hne : siteMarginal Λ n j a b (θ j) ≠ 0 := Function.mem_support.mp hsupp
  rw [condDensity, hM.apply j ha hb hab hθ, mul_assoc]
  exact mul_div_cancel_left₀ _ hne

/-- A family `Λ` is **two-sided Markov** if it is a valid site density family satisfying the
two-sided Markov factorization identity and its `1`-site density has exact support `Set.uIoo a b`
for all distinct `a, b > 0`. -/
def IsTwoSidedMarkov (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  IsSiteDensityFamily Λ ∧
    HasTwoSidedMarkovEq Λ ∧
    ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b

theorem isTwoSidedMarkov_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    IsTwoSidedMarkov Λ =
      (IsSiteDensityFamily Λ ∧
        HasTwoSidedMarkovEq Λ ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b) := by
  rfl

theorem isTwoSidedMarkov_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    IsTwoSidedMarkov Λ ↔
      IsSiteDensityFamily Λ ∧
        HasTwoSidedMarkovEq Λ ∧
        ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
          Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b :=
  Iff.rfl

/-- Extract `IsSiteDensityFamily Λ` from `IsTwoSidedMarkov Λ`. -/
theorem IsTwoSidedMarkov.isSiteDensityFamily {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (h : IsTwoSidedMarkov Λ) : IsSiteDensityFamily Λ :=
  h.1

/-- Extract `HasTwoSidedMarkovEq Λ` from `IsTwoSidedMarkov Λ`. -/
theorem IsTwoSidedMarkov.hasTwoSidedMarkovEq {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (h : IsTwoSidedMarkov Λ) : HasTwoSidedMarkovEq Λ :=
  h.2.1

/-- Full support of the `1`-site density on `Set.uIoo a b` for a two-sided Markov family. -/
theorem IsTwoSidedMarkov.support_one_eq_uIoo {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (h : IsTwoSidedMarkov Λ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (fun x ↦ Λ 1 a b (fun _ ↦ x)) = Set.uIoo a b :=
  h.2.2 ha hb hab

/-- Full support of the `1`-site marginal `siteMarginal Λ 1 0 a b` on `Set.uIoo a b` for a
two-sided Markov family. -/
theorem IsTwoSidedMarkov.support_siteMarginal_one_eq_uIoo
    {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (h : IsTwoSidedMarkov Λ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Function.support (siteMarginal Λ 1 0 a b) = Set.uIoo a b := by
  have : siteMarginal Λ 1 0 a b = fun x ↦ Λ 1 a b (fun _ ↦ x) := funext (siteMarginal_one Λ a b)
  rw [this]
  exact h.support_one_eq_uIoo ha hb hab

/-- A family `Λ` is **symmetric** if reversing the tuple coordinates and swapping the boundary
parameters `(a, b)` leaves `Λ n a b θ` invariant on `(Set.uIoo a b)^n` for all `n ≥ 1` and distinct
`a, b > 0`. -/
def IsSymmetricFamily (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
    (∀ i, θ i ∈ Set.uIoo a b) → Λ n a b θ = Λ n b a (θ ∘ Fin.rev)

theorem isSymmetricFamily_def (Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ) :
    IsSymmetricFamily Λ =
      (∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
        (∀ i, θ i ∈ Set.uIoo a b) → Λ n a b θ = Λ n b a (θ ∘ Fin.rev)) := by
  rfl

theorem isSymmetricFamily_iff {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ} :
    IsSymmetricFamily Λ ↔
      ∀ n, 1 ≤ n → ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b → ∀ θ : Fin n → ℝ,
        (∀ i, θ i ∈ Set.uIoo a b) → Λ n a b θ = Λ n b a (θ ∘ Fin.rev) :=
  Iff.rfl

/-- Direct application of `IsSymmetricFamily` at `θ ∈ (Set.uIoo a b)^n` for `1 ≤ n`. -/
theorem IsSymmetricFamily.apply {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hSym : IsSymmetricFamily Λ) {n : ℕ} (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {θ : Fin n → ℝ}
    (hθ : ∀ i, θ i ∈ Set.uIoo a b) :
    Λ n a b θ = Λ n b a (θ ∘ Fin.rev) :=
  hSym n hn ha hb hab θ hθ

/-- Under `IsSiteDensityFamily Λ` and `IsSymmetricFamily Λ`, reversal symmetry
`Λ n a b θ = Λ n b a (θ ∘ Fin.rev)` holds for **every** `n : ℕ` and **every** tuple
`θ : Fin n → ℝ` when `a, b > 0` are distinct. -/
theorem IsSiteDensityFamily.symm_apply_all {Λ : (n : ℕ) → ℝ → ℝ → (Fin n → ℝ) → ℝ}
    (hΛ : IsSiteDensityFamily Λ) (hSym : IsSymmetricFamily Λ)
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (θ : Fin n → ℝ) :
    Λ n a b θ = Λ n b a (θ ∘ Fin.rev) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hΛ.zero_apply, hΛ.zero_apply]
  · by_cases hθ : ∀ i, θ i ∈ Set.uIoo a b
    · exact hSym.apply hn ha hb hab hθ
    · push Not at hθ
      obtain ⟨i, hi⟩ := hθ
      rw [hΛ.apply_eq_zero_of_notMem_uIoo ha hb hab ⟨i, hi⟩,
        hΛ.apply_eq_zero_of_notMem_uIoo hb ha hab.symm
          ⟨i.rev, by simpa [Set.uIoo_comm b a] using hi⟩]

end Papers.arxiv_2411_11425

end
