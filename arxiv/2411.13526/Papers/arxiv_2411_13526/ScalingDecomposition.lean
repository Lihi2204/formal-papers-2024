module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jimmy Calvo-Monge,
   "The density and distribution of CM elliptic curves over Q", arXiv:2411.13526,
   https://arxiv.org/abs/2411.13526, DOI: https://doi.org/10.1016/j.jmaa.2024.129192. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_13526.Defs

import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.RingTheory.UniqueFactorizationDomain.WeightedPrimitivePair

/-!
# Short-Curve Scaling Decompositions and Singular Minimal-Pair Bound

Formalizes the auxiliary bounded short-curve families $\mathcal{D}(X)$, $\mathcal{D}'(X)$,
$\mathcal{M}(X)$, and $\mathcal{S}(X)$, the weighted scaling action $d * E_{A,B} = E_{d^4 A, d^6 B}$
and disjoint-union decompositions (`\label{eqn:curve-families-decomposition}`), and the integral
parametrization and $O(X^{1/6})$ bound for singular minimal-pair curves
(`\label{eq:singular-curves-bound}`) for Adrian Barquero-Sanchez and Jimmy Calvo-Monge, *The density
and distribution of CM elliptic curves over $\mathbb{Q}$* (`arXiv:2411.13526`,
`Densities.tex`, Section 2, lines 562–590).

## Main declarations

- **Bounded integral short-curve families $\mathcal{D}(X)$, $\mathcal{D}'(X)$, $\mathcal{M}(X)$,
  and $\mathcal{S}(X)$**:
  - `Papers.arxiv_2411_13526.shortCurvesLe`,
    `Papers.arxiv_2411_13526.nonzeroShortCurvesLe`,
    `Papers.arxiv_2411_13526.minimalPairShortCurvesLe`,
    `Papers.arxiv_2411_13526.singularMinimalPairShortCurvesLe`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_eq_setOf_mem_minimalPairShortCurvesLe`.
- **Weighted scaling $d * E_{A,B}$ and curve-family decompositions**:
  - `Papers.arxiv_2411_13526.scaleShortCurve`,
    `Papers.arxiv_2411_13526.shortEquationHeight_scaleShortCurve`,
    `Papers.arxiv_2411_13526.existsUnique_minimalPairShortCurvesLe_scaleShortCurve`,
    `Papers.arxiv_2411_13526.nonzeroShortCurvesLe_eq_biUnion_scaleShortCurve`,
    `Papers.arxiv_2411_13526.ncard_nonzeroShortCurvesLe_eq_sum`,
    `Papers.arxiv_2411_13526.minimalPairShortCurvesLe_eq_union`,
    `Papers.arxiv_2411_13526.ncard_minimalShortCurvesLe_eq_sub`,
    `Papers.arxiv_2411_13526.cast_ncard_minimalShortCurvesLe_eq_sub`.
- **Singular minimal-pair curve parametrization and $O(X^{1/6})$ bound**:
  - `Papers.arxiv_2411_13526.singular_shortCurve_iff_exists_int`,
    `Papers.arxiv_2411_13526.ncard_singularMinimalPairShortCurvesLe_le`,
    `Papers.arxiv_2411_13526.isBigO_singularMinimalPairShortCurvesLe_ncard`,
    `Papers.arxiv_2411_13526.shortCurve_neg_three_two_mem_singularMinimalPairShortCurvesLe`.

## Source correspondence

Coverage of `Densities.tex` (`arXiv:2411.13526`), Section 2
(`lines 562–590, 691–693`):
- Auxiliary curve families $\mathcal{D}(X)$, $\mathcal{D}'(X)$, $\mathcal{M}(X)$, $\mathcal{S}(X)$,
  inclusions, and $\mathcal{E}(X) = \{E_{A,B} \in \mathcal{M}(X) \mid \Delta_{E_{A,B}} \ne 0\}$
  (`lines 562–572`): `Papers.arxiv_2411_13526.shortCurvesLe`,
  `Papers.arxiv_2411_13526.nonzeroShortCurvesLe`,
  `Papers.arxiv_2411_13526.minimalPairShortCurvesLe`,
  `Papers.arxiv_2411_13526.singularMinimalPairShortCurvesLe`,
  `Papers.arxiv_2411_13526.minimalShortCurvesLe_eq_setOf_mem_minimalPairShortCurvesLe`.
- Weighted scaling $d * E_{A,B} = E_{d^4 A, d^6 B}$, height homogeneity, unique extraction, and
  decompositions `\label{eqn:curve-families-decomposition}` (`lines 573–580, 691–693`):
  `Papers.arxiv_2411_13526.scaleShortCurve`,
  `Papers.arxiv_2411_13526.shortEquationHeight_scaleShortCurve`,
  `Papers.arxiv_2411_13526.existsUnique_minimalPairShortCurvesLe_scaleShortCurve`,
  `Papers.arxiv_2411_13526.nonzeroShortCurvesLe_eq_biUnion_scaleShortCurve`,
  `Papers.arxiv_2411_13526.ncard_nonzeroShortCurvesLe_eq_sum`,
  `Papers.arxiv_2411_13526.minimalPairShortCurvesLe_eq_union`,
  `Papers.arxiv_2411_13526.ncard_minimalShortCurvesLe_eq_sub`,
  `Papers.arxiv_2411_13526.cast_ncard_minimalShortCurvesLe_eq_sub`.
- Singular curve parametrization and `\label{eq:singular-curves-bound}` (`lines 585–590`):
  `Papers.arxiv_2411_13526.singular_shortCurve_iff_exists_int`,
  `Papers.arxiv_2411_13526.ncard_singularMinimalPairShortCurvesLe_le`,
  `Papers.arxiv_2411_13526.isBigO_singularMinimalPairShortCurvesLe_ncard`.

## Formalization notes

None in lines 562–590 (note that in line 589, when $\Delta_{E_{A,B}} = 0$ on $\mathcal{S}(X)
\subseteq \mathcal{D}'(X)$, $(A, B) \ne (0, 0)$ gives $w \ne 0$, so $A = -3 w^2 < 0$ holds strictly
and the count of nonzero $w \in \mathbb{Z} \setminus \{0\}$ with $|w| \le R$ is at most $2 R$).
-/

public section

namespace Papers.arxiv_2411_13526

open WeierstrassCurve
open scoped Asymptotics

/-! ### Bounded short-curve families $\mathcal{D}$, $\mathcal{D}'$, $\mathcal{M}$, $\mathcal{S}$ -/

/-- The bounded family $\mathcal{D}(X)$ of all integral short Weierstrass equations
$y^2 = x^3 + A x + B$ ($A, B \in \mathbb{Z}$) with naive equation height at most $X$. -/
def shortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W : WeierstrassCurve ℤ | W.IsShortNF ∧ (W.shortEquationHeight : ℝ) ≤ X}

theorem shortCurvesLe_def (X : ℝ) :
    shortCurvesLe X = {W : WeierstrassCurve ℤ | W.IsShortNF ∧ (W.shortEquationHeight : ℝ) ≤ X} := by
  rfl

@[simp, grind =]
theorem mem_shortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ shortCurvesLe X ↔ W.IsShortNF ∧ (W.shortEquationHeight : ℝ) ≤ X := by
  rfl

/-- Explicit height characterization of $E_{A,B} \in \mathcal{D}(X)$. -/
theorem shortCurve_mem_shortCurvesLe_iff {A B : ℤ} {X : ℝ} :
    shortCurve A B ∈ shortCurvesLe X ↔ ((shortCurve A B).shortEquationHeight : ℝ) ≤ X := by
  rw [mem_shortCurvesLe_iff]
  exact and_iff_right inferInstance

/-- Monotonicity of $\mathcal{D}(X)$ in the height bound $X$. -/
theorem shortCurvesLe_mono {X Y : ℝ} (hXY : X ≤ Y) :
    shortCurvesLe X ⊆ shortCurvesLe Y := by
  intro W hW
  rw [mem_shortCurvesLe_iff] at hW ⊢
  exact ⟨hW.1, hW.2.trans hXY⟩

/-- For $X < 0$, the bounded short-curve family $\mathcal{D}(X)$ is empty. -/
theorem shortCurvesLe_eq_empty_of_lt_zero {X : ℝ} (hX : X < 0) :
    shortCurvesLe X = ∅ := by
  ext W
  simp only [mem_shortCurvesLe_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle
  linarith [Nat.cast_nonneg (α := ℝ) W.shortEquationHeight]

/-- For every real bound $X$, there are only finitely many curves in $\mathcal{D}(X)$. -/
theorem finite_shortCurvesLe (X : ℝ) : (shortCurvesLe X).Finite := by
  refine (finite_shortEquations_bounded_height ⌊max X 0⌋₊).subset ?_
  intro W hW
  rw [mem_shortCurvesLe_iff] at hW
  refine ⟨hW.1, ?_⟩
  rw [← shortEquationHeight_def]
  exact Nat.le_floor (hW.2.trans (le_max_left X 0))

/-- The bounded family $\mathcal{D}'(X)$ of nonzero integral short Weierstrass equations
$y^2 = x^3 + A x + B$ ($(A, B) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$) with naive equation height
at most $X$. -/
def nonzeroShortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W ∈ shortCurvesLe X | W.a₄ ≠ 0 ∨ W.a₆ ≠ 0}

theorem nonzeroShortCurvesLe_def (X : ℝ) :
    nonzeroShortCurvesLe X = {W ∈ shortCurvesLe X | W.a₄ ≠ 0 ∨ W.a₆ ≠ 0} := by
  rfl

@[simp, grind =]
theorem mem_nonzeroShortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ nonzeroShortCurvesLe X ↔ W ∈ shortCurvesLe X ∧ (W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) := by
  rfl

/-- Explicit coefficient and height characterization of $E_{A,B} \in \mathcal{D}'(X)$. -/
theorem shortCurve_mem_nonzeroShortCurvesLe_iff {A B : ℤ} {X : ℝ} :
    shortCurve A B ∈ nonzeroShortCurvesLe X ↔
      ((shortCurve A B).shortEquationHeight : ℝ) ≤ X ∧ (A ≠ 0 ∨ B ≠ 0) := by
  simp only [mem_nonzeroShortCurvesLe_iff, shortCurve_mem_shortCurvesLe_iff, shortCurve_a₄,
    shortCurve_a₆]

/-- Every curve in $\mathcal{D}'(X)$ belongs to $\mathcal{D}(X)$. -/
theorem nonzeroShortCurvesLe_subset_shortCurvesLe (X : ℝ) :
    nonzeroShortCurvesLe X ⊆ shortCurvesLe X :=
  fun _ hW ↦ (mem_nonzeroShortCurvesLe_iff.mp hW).1

/-- Membership in $\mathcal{D}'(X)$ is equivalent to membership in $\mathcal{D}(X)$ with
$W \ne \mathrm{shortCurve}\,0\,0$. -/
theorem mem_nonzeroShortCurvesLe_iff_ne_shortCurve_zero {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ nonzeroShortCurvesLe X ↔ W ∈ shortCurvesLe X ∧ W ≠ shortCurve 0 0 := by
  rw [mem_nonzeroShortCurvesLe_iff]
  refine and_congr_right fun hW ↦ ?_
  have hS : W.IsShortNF := (mem_shortCurvesLe_iff.mp hW).1
  have hEq : shortCurve W.a₄ W.a₆ = W := W.shortCurve_a₄_a₆
  rw [← not_and_or, ← shortCurve_int_inj (A₁ := W.a₄) (B₁ := W.a₆) (A₂ := 0) (B₂ := 0), hEq]

/-- Set-difference characterization $\mathcal{D}'(X) = \mathcal{D}(X) \setminus \{E_{0,0}\}$. -/
theorem nonzeroShortCurvesLe_eq_diff_singleton (X : ℝ) :
    nonzeroShortCurvesLe X = shortCurvesLe X \ {shortCurve 0 0} := by
  ext W
  rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_nonzeroShortCurvesLe_iff_ne_shortCurve_zero]

/-- Monotonicity of $\mathcal{D}'(X)$ in the height bound $X$. -/
theorem nonzeroShortCurvesLe_mono {X Y : ℝ} (hXY : X ≤ Y) :
    nonzeroShortCurvesLe X ⊆ nonzeroShortCurvesLe Y := by
  intro W hW
  rw [mem_nonzeroShortCurvesLe_iff] at hW ⊢
  exact ⟨shortCurvesLe_mono hXY hW.1, hW.2⟩

/-- Every integral Weierstrass equation with $a_4 \ne 0$ or $a_6 \ne 0$ has
`shortEquationHeight` at least $4$. -/
theorem four_le_shortEquationHeight_of_a₄_ne_zero_or_a₆_ne_zero {W : WeierstrassCurve ℤ}
    (hne : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) : 4 ≤ W.shortEquationHeight := by
  rw [shortEquationHeight_def]
  rcases hne with ha₄ | ha₆
  · have h1 : 1 ≤ W.a₄.natAbs := Int.natAbs_pos.mpr ha₄
    have hpow : 1 ≤ W.a₄.natAbs ^ 3 := one_le_pow₀ h1
    omega
  · have h1 : 1 ≤ W.a₆.natAbs := Int.natAbs_pos.mpr ha₆
    have hpow : 1 ≤ W.a₆.natAbs ^ 2 := one_le_pow₀ h1
    omega

/-- For $X < 4$, the nonzero short-curve family $\mathcal{D}'(X)$ is empty. -/
theorem nonzeroShortCurvesLe_eq_empty_of_lt_four {X : ℝ} (hX : X < 4) :
    nonzeroShortCurvesLe X = ∅ := by
  ext W
  simp only [mem_nonzeroShortCurvesLe_iff, mem_shortCurvesLe_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨_, hle⟩ hne
  have h4 : (4 : ℝ) ≤ (W.shortEquationHeight : ℝ) := by
    exact_mod_cast four_le_shortEquationHeight_of_a₄_ne_zero_or_a₆_ne_zero hne
  linarith

/-- For every real bound $X$, there are only finitely many curves in $\mathcal{D}'(X)$. -/
theorem finite_nonzeroShortCurvesLe (X : ℝ) : (nonzeroShortCurvesLe X).Finite :=
  (finite_shortCurvesLe X).subset (nonzeroShortCurvesLe_subset_shortCurvesLe X)

/-- Every minimal-pair integral short equation has at least one nonzero coefficient among $a_4$
and $a_6$, since $2^4 \mid 0$ and $2^6 \mid 0$ would violate the minimal-pair condition at $2$. -/
theorem isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero {W : WeierstrassCurve ℤ}
    (h : IsMinimalPairNF W) : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
  by_contra h0
  push Not at h0
  exact h.not_dvd_and_dvd Nat.prime_two ⟨by simp [h0.1], by simp [h0.2]⟩

/-- The bounded minimal-pair short-curve family $\mathcal{M}(X)$ consisting of all nonzero
minimal-pair integral short equations (singular or smooth) with naive equation height at most
$X$. -/
def minimalPairShortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W : WeierstrassCurve ℤ |
    IsMinimalPairNF W ∧ (W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) ∧ (W.shortEquationHeight : ℝ) ≤ X}

theorem minimalPairShortCurvesLe_def (X : ℝ) :
    minimalPairShortCurvesLe X =
      {W : WeierstrassCurve ℤ |
        IsMinimalPairNF W ∧ (W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) ∧ (W.shortEquationHeight : ℝ) ≤ X} := by
  rfl

@[simp, grind =]
theorem mem_minimalPairShortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ minimalPairShortCurvesLe X ↔
      IsMinimalPairNF W ∧ (W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) ∧ (W.shortEquationHeight : ℝ) ≤ X := by
  rfl

/-- Since `IsMinimalPairNF W` already excludes $a_4 = a_6 = 0$, membership in $\mathcal{M}(X)$ is
equivalent to `IsMinimalPairNF W` and `(W.shortEquationHeight : ℝ) ≤ X`. -/
theorem minimalPairShortCurvesLe_eq_setOf_isMinimalPairNF (X : ℝ) :
    minimalPairShortCurvesLe X =
      {W : WeierstrassCurve ℤ | IsMinimalPairNF W ∧ (W.shortEquationHeight : ℝ) ≤ X} := by
  ext W
  simp only [mem_minimalPairShortCurvesLe_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hM, _, hle⟩ ↦ ⟨hM, hle⟩,
    fun ⟨hM, hle⟩ ↦ ⟨hM, isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hM, hle⟩⟩

/-- Description of $\mathcal{M}(X)$ as the minimal-pair curves inside $\mathcal{D}'(X)$. -/
theorem minimalPairShortCurvesLe_eq_setOf_mem_nonzeroShortCurvesLe (X : ℝ) :
    minimalPairShortCurvesLe X = {W ∈ nonzeroShortCurvesLe X | IsMinimalPairNF W} := by
  ext W
  simp only [mem_minimalPairShortCurvesLe_iff, Set.mem_ofPred_eq, mem_nonzeroShortCurvesLe_iff,
    mem_shortCurvesLe_iff]
  exact ⟨fun ⟨hM, hne, hle⟩ ↦ ⟨⟨⟨hM.isShortNF, hle⟩, hne⟩, hM⟩,
    fun ⟨⟨⟨_, hle⟩, hne⟩, hM⟩ ↦ ⟨hM, hne, hle⟩⟩

/-- Inclusion $\mathcal{M}(X) \subseteq \mathcal{D}'(X)$. -/
theorem minimalPairShortCurvesLe_subset_nonzeroShortCurvesLe (X : ℝ) :
    minimalPairShortCurvesLe X ⊆ nonzeroShortCurvesLe X := by
  intro W hW
  rw [mem_minimalPairShortCurvesLe_iff] at hW
  rw [mem_nonzeroShortCurvesLe_iff, mem_shortCurvesLe_iff]
  exact ⟨⟨hW.1.isShortNF, hW.2.2⟩, hW.2.1⟩

/-- Monotonicity of $\mathcal{M}(X)$ in the height bound $X$. -/
theorem minimalPairShortCurvesLe_mono {X Y : ℝ} (hXY : X ≤ Y) :
    minimalPairShortCurvesLe X ⊆ minimalPairShortCurvesLe Y := by
  intro W hW
  rw [mem_minimalPairShortCurvesLe_iff] at hW ⊢
  exact ⟨hW.1, hW.2.1, hW.2.2.trans hXY⟩

/-- For $X < 4$, the minimal-pair short-curve family $\mathcal{M}(X)$ is empty. -/
theorem minimalPairShortCurvesLe_eq_empty_of_lt_four {X : ℝ} (hX : X < 4) :
    minimalPairShortCurvesLe X = ∅ :=
  Set.eq_empty_of_subset (minimalPairShortCurvesLe_subset_nonzeroShortCurvesLe X)
    (nonzeroShortCurvesLe_eq_empty_of_lt_four hX)

/-- For every real bound $X$, there are only finitely many curves in $\mathcal{M}(X)$. -/
theorem finite_minimalPairShortCurvesLe (X : ℝ) : (minimalPairShortCurvesLe X).Finite :=
  (finite_nonzeroShortCurvesLe X).subset (minimalPairShortCurvesLe_subset_nonzeroShortCurvesLe X)

/-- The bounded family $\mathcal{S}(X)$ of singular minimal-pair integral short Weierstrass
equations with naive equation height at most $X$. -/
def singularMinimalPairShortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W ∈ minimalPairShortCurvesLe X | ¬ (W.baseChange ℚ).IsElliptic}

theorem singularMinimalPairShortCurvesLe_def (X : ℝ) :
    singularMinimalPairShortCurvesLe X =
      {W ∈ minimalPairShortCurvesLe X | ¬ (W.baseChange ℚ).IsElliptic} := by
  rfl

@[simp, grind =]
theorem mem_singularMinimalPairShortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ singularMinimalPairShortCurvesLe X ↔
      W ∈ minimalPairShortCurvesLe X ∧ ¬ (W.baseChange ℚ).IsElliptic := by
  rfl

/-- Characterization of $\mathcal{S}(X)$ via vanishing integral discriminant $W.\Delta = 0$. -/
theorem mem_singularMinimalPairShortCurvesLe_iff_Δ_eq_zero {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ singularMinimalPairShortCurvesLe X ↔ W ∈ minimalPairShortCurvesLe X ∧ W.Δ = 0 := by
  rw [mem_singularMinimalPairShortCurvesLe_iff, isElliptic_baseChange_rat_iff_Δ_ne_zero,
    not_ne_iff]

/-- Set characterization $\mathcal{S}(X) = \{W \in \mathcal{M}(X) \mid W.\Delta = 0\}$. -/
theorem singularMinimalPairShortCurvesLe_eq_setOf_Δ_eq_zero (X : ℝ) :
    singularMinimalPairShortCurvesLe X = {W ∈ minimalPairShortCurvesLe X | W.Δ = 0} := by
  ext W
  exact mem_singularMinimalPairShortCurvesLe_iff_Δ_eq_zero

/-- Inclusion $\mathcal{S}(X) \subseteq \mathcal{M}(X)$. -/
theorem singularMinimalPairShortCurvesLe_subset_minimalPairShortCurvesLe (X : ℝ) :
    singularMinimalPairShortCurvesLe X ⊆ minimalPairShortCurvesLe X :=
  fun _ hW ↦ (mem_singularMinimalPairShortCurvesLe_iff.mp hW).1

/-- Monotonicity of $\mathcal{S}(X)$ in the height bound $X$. -/
theorem singularMinimalPairShortCurvesLe_mono {X Y : ℝ} (hXY : X ≤ Y) :
    singularMinimalPairShortCurvesLe X ⊆ singularMinimalPairShortCurvesLe Y := by
  intro W hW
  rw [mem_singularMinimalPairShortCurvesLe_iff] at hW ⊢
  exact ⟨minimalPairShortCurvesLe_mono hXY hW.1, hW.2⟩

/-- For every real bound $X$, there are only finitely many singular minimal-pair curves in
$\mathcal{S}(X)$. -/
theorem finite_singularMinimalPairShortCurvesLe (X : ℝ) :
    (singularMinimalPairShortCurvesLe X).Finite :=
  (finite_minimalPairShortCurvesLe X).subset
    (singularMinimalPairShortCurvesLe_subset_minimalPairShortCurvesLe X)

/-- Inclusion $\mathcal{E}(X) \subseteq \mathcal{M}(X)$. -/
theorem minimalShortCurvesLe_subset_minimalPairShortCurvesLe (X : ℝ) :
    minimalShortCurvesLe X ⊆ minimalPairShortCurvesLe X := by
  intro W hW
  rw [mem_minimalShortCurvesLe_iff, mem_minimalShortCurves_iff] at hW
  rw [mem_minimalPairShortCurvesLe_iff]
  exact ⟨hW.1.1, isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hW.1.1, hW.2⟩

/-- Characterization $\mathcal{E}(X) = \{W \in \mathcal{M}(X) \mid W.\Delta \ne 0\}$ cutting out
elliptic minimal-pair curves inside $\mathcal{M}(X)$ by nonvanishing discriminant. -/
theorem minimalShortCurvesLe_eq_setOf_mem_minimalPairShortCurvesLe (X : ℝ) :
    minimalShortCurvesLe X = {W ∈ minimalPairShortCurvesLe X | W.Δ ≠ 0} := by
  ext W
  simp only [mem_minimalShortCurvesLe_iff, mem_minimalShortCurves_iff, Set.mem_ofPred_eq,
    mem_minimalPairShortCurvesLe_iff, isElliptic_baseChange_rat_iff_Δ_ne_zero]
  exact ⟨fun ⟨⟨hM, hΔ⟩, hle⟩ ↦ ⟨⟨hM, isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hM, hle⟩, hΔ⟩,
    fun ⟨⟨hM, _, hle⟩, hΔ⟩ ↦ ⟨⟨hM, hΔ⟩, hle⟩⟩

/-! ### Weighted curve scaling $d * E_{A,B}$ and curve-family decompositions -/

/-- Weighted scaling $d * E_{A,B} := E_{d^4 A, d^6 B}$ of an integral Weierstrass curve into short
normal form with coefficients $(d^4 a_4, d^6 a_6)$. -/
def scaleShortCurve (d : ℤ) (W : WeierstrassCurve ℤ) : WeierstrassCurve ℤ :=
  shortCurve (d ^ 4 * W.a₄) (d ^ 6 * W.a₆)

theorem scaleShortCurve_def (d : ℤ) (W : WeierstrassCurve ℤ) :
    scaleShortCurve d W = shortCurve (d ^ 4 * W.a₄) (d ^ 6 * W.a₆) := by
  rfl

/-- Every scaled curve `scaleShortCurve d W` is in short normal form. -/
scoped instance instIsShortNFScaleShortCurve (d : ℤ) (W : WeierstrassCurve ℤ) :
    (scaleShortCurve d W).IsShortNF := by
  rw [scaleShortCurve_def]
  infer_instance

@[simp, grind =]
theorem scaleShortCurve_a₄ (d : ℤ) (W : WeierstrassCurve ℤ) :
    (scaleShortCurve d W).a₄ = d ^ 4 * W.a₄ := by
  rw [scaleShortCurve_def, shortCurve_a₄]

@[simp, grind =]
theorem scaleShortCurve_a₆ (d : ℤ) (W : WeierstrassCurve ℤ) :
    (scaleShortCurve d W).a₆ = d ^ 6 * W.a₆ := by
  rw [scaleShortCurve_def, shortCurve_a₆]

@[simp, grind =]
theorem scaleShortCurve_shortCurve (d A B : ℤ) :
    scaleShortCurve d (shortCurve A B) = shortCurve (d ^ 4 * A) (d ^ 6 * B) := by
  rw [scaleShortCurve_def, shortCurve_a₄, shortCurve_a₆]

@[simp, grind =]
theorem scaleShortCurve_one (W : WeierstrassCurve ℤ) [W.IsShortNF] :
    scaleShortCurve 1 W = W := by
  rw [scaleShortCurve_def, one_pow, one_pow, one_mul, one_mul, W.shortCurve_a₄_a₆]

@[simp, grind =]
theorem scaleShortCurve_neg (d : ℤ) (W : WeierstrassCurve ℤ) :
    scaleShortCurve (-d) W = scaleShortCurve d W := by
  rw [scaleShortCurve_def, scaleShortCurve_def, shortCurve_int_inj]
  exact ⟨by ring, by ring⟩

@[simp, grind =]
theorem scaleShortCurve_zero (W : WeierstrassCurve ℤ) :
    scaleShortCurve 0 W = shortCurve 0 0 := by
  rw [scaleShortCurve_def]
  simp

/-- Multiplicativity $(c d) * W = c * (d * W)$ of weighted short-curve scaling. -/
theorem scaleShortCurve_mul (c d : ℤ) (W : WeierstrassCurve ℤ) :
    scaleShortCurve (c * d) W = scaleShortCurve c (scaleShortCurve d W) := by
  rw [scaleShortCurve_def, scaleShortCurve_def, scaleShortCurve_a₄, scaleShortCurve_a₆,
    shortCurve_int_inj]
  exact ⟨by ring, by ring⟩

/-- For $d \ne 0$, weighted scaling `scaleShortCurve d` is injective on integral curves in short
normal form. -/
theorem scaleShortCurve_inj_of_isShortNF {d : ℤ} (hd : d ≠ 0) {W₁ W₂ : WeierstrassCurve ℤ}
    [W₁.IsShortNF] [W₂.IsShortNF] :
    scaleShortCurve d W₁ = scaleShortCurve d W₂ ↔ W₁ = W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [scaleShortCurve_def, scaleShortCurve_def, shortCurve_int_inj] at h
  have h₄ : W₁.a₄ = W₂.a₄ := mul_left_cancel₀ (pow_ne_zero 4 hd) h.1
  have h₆ : W₁.a₆ = W₂.a₆ := mul_left_cancel₀ (pow_ne_zero 6 hd) h.2
  rw [← W₁.shortCurve_a₄_a₆, ← W₂.shortCurve_a₄_a₆, h₄, h₆]

/-- For $d \ne 0$, `scaleShortCurve d` is injective on the set of integral curves in short normal
form. -/
theorem injOn_scaleShortCurve {d : ℤ} (hd : d ≠ 0) :
    Set.InjOn (scaleShortCurve d) {W : WeierstrassCurve ℤ | W.IsShortNF} := by
  intro W₁ hW₁ W₂ hW₂ h
  have : W₁.IsShortNF := hW₁
  have : W₂.IsShortNF := hW₂
  exact (scaleShortCurve_inj_of_isShortNF hd).mp h

/-- Degree-$12$ homogeneity of `shortEquationHeight` under weighted scaling:
$h^{\mathrm{naive}}(d * W) = |d|^{12} \cdot h^{\mathrm{naive}}(W)$. -/
theorem shortEquationHeight_scaleShortCurve (d : ℤ) (W : WeierstrassCurve ℤ) :
    (scaleShortCurve d W).shortEquationHeight = d.natAbs ^ 12 * W.shortEquationHeight := by
  rw [shortEquationHeight_def, shortEquationHeight_def, scaleShortCurve_a₄, scaleShortCurve_a₆,
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  have h₄ : 4 * (d.natAbs ^ 4 * W.a₄.natAbs) ^ 3 = d.natAbs ^ 12 * (4 * W.a₄.natAbs ^ 3) := by
    ring
  have h₆ : 27 * (d.natAbs ^ 6 * W.a₆.natAbs) ^ 2 = d.natAbs ^ 12 * (27 * W.a₆.natAbs ^ 2) := by
    ring
  rw [h₄, h₆, ← Nat.mul_max_mul_left]

private lemma cast_natAbs_pow_twelve_real (d : ℤ) :
    ((d.natAbs : ℝ) ^ 12) = (d : ℝ) ^ 12 := by
  rcases Int.natAbs_eq d with h | h
  · have hd : (d : ℝ) = (d.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    rw [hd]
  · have hd : (d : ℝ) = -(d.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    rw [hd]
    ring

/-- For $d \ne 0$, the scaled curve $d * W$ has naive equation height at most $X$ if and only if
$W$ has naive equation height at most $X / d^{12}$. -/
theorem shortEquationHeight_scaleShortCurve_le_iff {d : ℤ} (hd : d ≠ 0) (W : WeierstrassCurve ℤ)
    (X : ℝ) :
    ((scaleShortCurve d W).shortEquationHeight : ℝ) ≤ X ↔
      (W.shortEquationHeight : ℝ) ≤ X / (d : ℝ) ^ 12 := by
  have hd_real : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hd12_pos : (0 : ℝ) < (d : ℝ) ^ 12 := Even.pow_pos (by decide) hd_real
  rw [shortEquationHeight_scaleShortCurve, Nat.cast_mul, Nat.cast_pow,
    cast_natAbs_pow_twelve_real, mul_comm, le_div_iff₀ hd12_pos]

/-- Every nonzero integral short Weierstrass equation $W$ decomposes uniquely as
`scaleShortCurve (d : ℤ) W₀` with $d \ge 1$ and $W_0$ in minimal-pair normal form. -/
theorem existsUnique_isMinimalPairNF_scaleShortCurve {W : WeierstrassCurve ℤ} [W.IsShortNF]
    (hne : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0) :
    ∃! p : ℕ × WeierstrassCurve ℤ,
      1 ≤ p.1 ∧ IsMinimalPairNF p.2 ∧ scaleShortCurve (p.1 : ℤ) p.2 = W := by
  obtain ⟨e, A₀, B₀, he, hA₀, hB₀, hprim⟩ :=
    TauCeti.exists_eq_pow_mul_and_forall_isUnit_of_pow_dvd (m := 4) (n := 6) (by decide)
      (by decide) hne
  let d : ℕ := e.natAbs
  have hd1 : 1 ≤ d := Int.natAbs_pos.mpr he
  have he4 : ((d : ℤ) ^ 4) = e ^ 4 := by
    rcases Int.natAbs_eq e with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      ring
  have he6 : ((d : ℤ) ^ 6) = e ^ 6 := by
    rcases Int.natAbs_eq e with h | h
    · rw [← h]
    · conv_rhs => rw [h]
      ring
  have hmin₀ : IsMinimalPairNF (shortCurve A₀ B₀) := by
    refine IsMinimalPairNF.of_forall_not_dvd fun ℓ hℓ hdvd ↦ ?_
    simp only [shortCurve_a₄, shortCurve_a₆] at hdvd
    exact (Nat.prime_iff_prime_int.mp hℓ).not_isUnit (hprim (ℓ : ℤ) hdvd.1 hdvd.2)
  have hscale₀ : scaleShortCurve (d : ℤ) (shortCurve A₀ B₀) = W := by
    rw [scaleShortCurve_shortCurve, he4, he6, ← hA₀, ← hB₀, W.shortCurve_a₄_a₆]
  refine ⟨(d, shortCurve A₀ B₀), ⟨hd1, hmin₀, hscale₀⟩, ?_⟩
  rintro ⟨d₁, W₁⟩ ⟨hd₁, hmin₁, hscale₁⟩
  have heq : scaleShortCurve (d₁ : ℤ) W₁ = scaleShortCurve (d : ℤ) (shortCurve A₀ B₀) :=
    hscale₁.trans hscale₀.symm
  rw [scaleShortCurve_def, scaleShortCurve_shortCurve, shortCurve_int_inj] at heq
  have hd_pos_rat : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd₁_pos_rat : (d₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℚ := (d₁ : ℚ) / (d : ℚ)
  have heq1_rat : (d₁ : ℚ) ^ 4 * (W₁.a₄ : ℚ) = (d : ℚ) ^ 4 * (A₀ : ℚ) := by exact_mod_cast heq.1
  have heq2_rat : (d₁ : ℚ) ^ 6 * (W₁.a₆ : ℚ) = (d : ℚ) ^ 6 * (B₀ : ℚ) := by exact_mod_cast heq.2
  have hq4 : ((shortCurve A₀ B₀).a₄ : ℚ) = q ^ 4 * (W₁.a₄ : ℚ) := by
    dsimp only [q]
    rw [shortCurve_a₄, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 4 hd_pos_rat)]
    linarith
  have hq6 : ((shortCurve A₀ B₀).a₆ : ℚ) = q ^ 6 * (W₁.a₆ : ℚ) := by
    dsimp only [q]
    rw [shortCurve_a₆, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 6 hd_pos_rat)]
    linarith
  have hW_eq : shortCurve A₀ B₀ = W₁ := hmin₁.eq_of_intCast_eq_pow_mul hmin₀ hq4 hq6
  subst hW_eq
  simp only [shortCurve_a₄, shortCurve_a₆] at heq
  have hd_eq : d₁ = d := by
    rcases isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hmin₁ with hA | hB
    · simp only [shortCurve_a₄] at hA
      have hpow_int : (d₁ : ℤ) ^ 4 = (d : ℤ) ^ 4 := mul_right_cancel₀ hA heq.1
      have hpow_nat : d₁ ^ 4 = d ^ 4 := by exact_mod_cast hpow_int
      exact Nat.pow_left_injective (by decide : 4 ≠ 0) hpow_nat
    · simp only [shortCurve_a₆] at hB
      have hpow_int : (d₁ : ℤ) ^ 6 = (d : ℤ) ^ 6 := mul_right_cancel₀ hB heq.2
      have hpow_nat : d₁ ^ 6 = d ^ 6 := by exact_mod_cast hpow_int
      exact Nat.pow_left_injective (by decide : 6 ≠ 0) hpow_nat
  exact Prod.ext hd_eq rfl

/-- Unique weighted extraction on $\mathcal{D}'(X)$: every curve $W \in \mathcal{D}'(X)$ decomposes
uniquely as $d * W_0$ for a positive integer $d \ge 1$ and a minimal-pair curve
$W_0 \in \mathcal{M}(X / d^{12})$. -/
theorem existsUnique_minimalPairShortCurvesLe_scaleShortCurve {X : ℝ} {W : WeierstrassCurve ℤ}
    (hW : W ∈ nonzeroShortCurvesLe X) :
    ∃! p : ℕ × WeierstrassCurve ℤ,
      1 ≤ p.1 ∧ p.2 ∈ minimalPairShortCurvesLe (X / (p.1 : ℝ) ^ 12) ∧
        scaleShortCurve (p.1 : ℤ) p.2 = W := by
  rw [mem_nonzeroShortCurvesLe_iff, mem_shortCurvesLe_iff] at hW
  rcases hW with ⟨⟨hS, hle⟩, hne⟩
  obtain ⟨⟨d, W₀⟩, ⟨hd1, hmin₀, hscale₀⟩, huniq⟩ := existsUnique_isMinimalPairNF_scaleShortCurve hne
  have hd_int_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hle₀ : (W₀.shortEquationHeight : ℝ) ≤ X / (d : ℝ) ^ 12 := by
    have hle' : ((scaleShortCurve (d : ℤ) W₀).shortEquationHeight : ℝ) ≤ X := by
      rwa [hscale₀]
    simpa only [Int.cast_natCast] using
      (shortEquationHeight_scaleShortCurve_le_iff hd_int_ne W₀ X).mp hle'
  refine ⟨(d, W₀), ⟨hd1, ?_, hscale₀⟩, ?_⟩
  · rw [mem_minimalPairShortCurvesLe_iff]
    exact ⟨hmin₀, isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hmin₀, hle₀⟩
  · rintro ⟨d₁, W₁⟩ ⟨hd₁, hW₁, hscale₁⟩
    rw [mem_minimalPairShortCurvesLe_iff] at hW₁
    exact huniq (d₁, W₁) ⟨hd₁, hW₁.1, hscale₁⟩

/-- Any scaling factor $d \ge 1$ admitting a minimal-pair curve in $\mathcal{M}(X / d^{12})$
satisfies $d \le \lfloor X^{1/12} \rfloor$. -/
theorem le_floor_rpow_one_twelfth_of_mem_minimalPairShortCurvesLe {X : ℝ} {d : ℕ}
    {W₀ : WeierstrassCurve ℤ} (hd : 1 ≤ d)
    (hW₀ : W₀ ∈ minimalPairShortCurvesLe (X / (d : ℝ) ^ 12)) :
    d ≤ ⌊X ^ (1 / 12 : ℝ)⌋₊ := by
  rw [mem_minimalPairShortCurvesLe_iff] at hW₀
  rcases hW₀ with ⟨_, hne₀, hle₀⟩
  have h4 : (4 : ℝ) ≤ (W₀.shortEquationHeight : ℝ) := by
    exact_mod_cast four_le_shortEquationHeight_of_a₄_ne_zero_or_a₆_ne_zero hne₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd12_pos : (0 : ℝ) < (d : ℝ) ^ 12 := pow_pos hd_pos 12
  have hd12_le_X : (d : ℝ) ^ 12 ≤ X := by
    have h4X : 4 * (d : ℝ) ^ 12 ≤ X := (le_div_iff₀ hd12_pos).mp (h4.trans hle₀)
    linarith
  have hd_rpow : (((d : ℝ) ^ (12 : ℕ)) ^ (1 / 12 : ℝ)) = (d : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    norm_num
  have hd_le : (d : ℝ) ≤ X ^ (1 / 12 : ℝ) := by
    rw [← hd_rpow]
    exact Real.rpow_le_rpow hd12_pos.le hd12_le_X (by positivity)
  exact Nat.le_floor hd_le

/-- The scaled minimal-pair strata
$(d * \mathcal{M}(X / d^{12}))_{1 \le d \le \lfloor X^{1/12} \rfloor}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_image_scaleShortCurve_minimalPairShortCurvesLe (X : ℝ) :
    ((Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun d : ℕ ↦ scaleShortCurve (d : ℤ) '' minimalPairShortCurvesLe (X / (d : ℝ) ^ 12)) := by
  intro d₁ hd₁ d₂ hd₂ hne
  simp only [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro W ⟨W₁, hW₁, rfl⟩ ⟨W₂, hW₂, h₂⟩
  rw [mem_minimalPairShortCurvesLe_iff] at hW₁ hW₂
  rcases hW₁ with ⟨hmin₁, hne₁, _⟩
  rcases hW₂ with ⟨hmin₂, _, _⟩
  have hW_ne : (scaleShortCurve (d₁ : ℤ) W₁).a₄ ≠ 0 ∨ (scaleShortCurve (d₁ : ℤ) W₁).a₆ ≠ 0 := by
    rw [scaleShortCurve_a₄, scaleShortCurve_a₆]
    have hd₁_ne : (d₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    rcases hne₁ with h₄ | h₆
    · exact Or.inl (mul_ne_zero (pow_ne_zero 4 hd₁_ne) h₄)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 6 hd₁_ne) h₆)
  obtain ⟨p, _, huniq⟩ := existsUnique_isMinimalPairNF_scaleShortCurve hW_ne
  have hp₁ : (d₁, W₁) = p := huniq (d₁, W₁) ⟨hd₁.1, hmin₁, rfl⟩
  have hp₂ : (d₂, W₂) = p := huniq (d₂, W₂) ⟨hd₂.1, hmin₂, h₂⟩
  exact hne (congrArg Prod.fst (hp₁.trans hp₂.symm))

/-- Disjoint-union scaling decomposition of $\mathcal{D}'(X)$: for every $X \in \mathbb{R}$,
$\mathcal{D}'(X) = \bigsqcup_{d=1}^{\lfloor X^{1/12} \rfloor} d * \mathcal{M}(X / d^{12})$. -/
theorem nonzeroShortCurvesLe_eq_biUnion_scaleShortCurve (X : ℝ) :
    nonzeroShortCurvesLe X =
      ⋃ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        scaleShortCurve (d : ℤ) '' minimalPairShortCurvesLe (X / (d : ℝ) ^ 12) := by
  ext W
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_Icc]
  constructor
  · intro hW
    obtain ⟨⟨d, W₀⟩, ⟨hd1, hW₀, hscale⟩, -⟩ :=
      existsUnique_minimalPairShortCurvesLe_scaleShortCurve hW
    exact ⟨d, ⟨hd1, le_floor_rpow_one_twelfth_of_mem_minimalPairShortCurvesLe hd1 hW₀⟩,
      W₀, hW₀, hscale⟩
  · rintro ⟨d, ⟨hd1, _⟩, W₀, hW₀, rfl⟩
    rw [mem_minimalPairShortCurvesLe_iff] at hW₀
    rcases hW₀ with ⟨_, hne₀, hle₀⟩
    have hd_int_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    have hle : ((scaleShortCurve (d : ℤ) W₀).shortEquationHeight : ℝ) ≤ X := by
      rw [shortEquationHeight_scaleShortCurve_le_iff hd_int_ne]
      simpa only [Int.cast_natCast] using hle₀
    rw [mem_nonzeroShortCurvesLe_iff, mem_shortCurvesLe_iff]
    refine ⟨⟨inferInstance, hle⟩, ?_⟩
    rw [scaleShortCurve_a₄, scaleShortCurve_a₆]
    rcases hne₀ with h₄ | h₆
    · exact Or.inl (mul_ne_zero (pow_ne_zero 4 hd_int_ne) h₄)
    · exact Or.inr (mul_ne_zero (pow_ne_zero 6 hd_int_ne) h₆)

/-- Finite disjoint-union cardinality identity for `Set.ncard` indexed by a `Finset`. -/
theorem ncard_biUnion_finset {α β : Type*} (s : Finset α) (t : α → Set β)
    (hdisj : (s : Set α).PairwiseDisjoint t) (hfin : ∀ i ∈ s, (t i).Finite) :
    (⋃ i ∈ s, t i).ncard = ∑ i ∈ s, (t i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s' ha ih =>
    have hdisj_sub : (s' : Set α).PairwiseDisjoint t := hdisj.subset (by simp)
    have hfin_sub : ∀ i ∈ s', (t i).Finite :=
      fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (t a) (⋃ i ∈ s', t i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (by simp) (by simp [hi]) (fun h ↦ ha (h ▸ hi))
    have hfin_u : (⋃ i ∈ s', t i).Finite := s'.finite_toSet.biUnion hfin_sub
    have h_ins : (⋃ i ∈ insert a s', t i) = t a ∪ ⋃ i ∈ s', t i := by simp
    rw [h_ins, Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s')) hfin_u,
      Finset.sum_insert ha, ih hdisj_sub hfin_sub]

/-- Exact cardinality stratification `#\mathcal{D}'(X) = \sum_{d=1}^{\lfloor X^{1/12} \rfloor}
#\mathcal{M}(X / d^{12})` for $X \in \mathbb{R}$. -/
theorem ncard_nonzeroShortCurvesLe_eq_sum (X : ℝ) :
    (nonzeroShortCurvesLe X).ncard =
      ∑ d ∈ Finset.Icc 1 ⌊X ^ (1 / 12 : ℝ)⌋₊,
        (minimalPairShortCurvesLe (X / (d : ℝ) ^ 12)).ncard := by
  rw [nonzeroShortCurvesLe_eq_biUnion_scaleShortCurve X,
    ncard_biUnion_finset _ _ (pairwiseDisjoint_image_scaleShortCurve_minimalPairShortCurvesLe X)
      (fun d _ ↦ (finite_minimalPairShortCurvesLe _).image _)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [Finset.mem_Icc] at hd
  have hd_int_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hinj : Set.InjOn (scaleShortCurve (d : ℤ)) (minimalPairShortCurvesLe (X / (d : ℝ) ^ 12)) :=
    (injOn_scaleShortCurve hd_int_ne).mono fun W hW ↦
      (mem_minimalPairShortCurvesLe_iff.mp hW).1.isShortNF
  exact hinj.ncard_image

/-- Disjointness of elliptic and singular minimal-pair curves:
$\mathcal{E}(X) \cap \mathcal{S}(X) = \emptyset$. -/
theorem disjoint_minimalShortCurvesLe_singularMinimalPairShortCurvesLe (X : ℝ) :
    Disjoint (minimalShortCurvesLe X) (singularMinimalPairShortCurvesLe X) := by
  rw [Set.disjoint_left]
  intro W hW₁ hW₂
  rw [mem_minimalShortCurvesLe_iff, mem_minimalShortCurves_iff] at hW₁
  rw [mem_singularMinimalPairShortCurvesLe_iff] at hW₂
  exact hW₂.2 hW₁.1.2

/-- Partition of minimal-pair short curves into elliptic and singular curves:
$\mathcal{M}(X) = \mathcal{E}(X) \sqcup \mathcal{S}(X)$. -/
theorem minimalPairShortCurvesLe_eq_union (X : ℝ) :
    minimalPairShortCurvesLe X =
      minimalShortCurvesLe X ∪ singularMinimalPairShortCurvesLe X := by
  ext W
  simp only [mem_minimalPairShortCurvesLe_iff, Set.mem_union, mem_minimalShortCurvesLe_iff,
    mem_minimalShortCurves_iff, mem_singularMinimalPairShortCurvesLe_iff]
  by_cases hell : (W.baseChange ℚ).IsElliptic
  · simp only [hell, not_true_eq_false, and_true, and_false, or_false]
    exact ⟨fun ⟨hM, _, hle⟩ ↦ ⟨hM, hle⟩,
      fun ⟨hM, hle⟩ ↦ ⟨hM, isMinimalPairNF_a₄_ne_zero_or_a₆_ne_zero hM, hle⟩⟩
  · simp [hell]

/-- Additive cardinality decomposition `#\mathcal{M}(X) = #\mathcal{E}(X) + #\mathcal{S}(X)`. -/
theorem ncard_minimalPairShortCurvesLe_eq_add (X : ℝ) :
    (minimalPairShortCurvesLe X).ncard =
      (minimalShortCurvesLe X).ncard + (singularMinimalPairShortCurvesLe X).ncard := by
  rw [minimalPairShortCurvesLe_eq_union,
    Set.ncard_union_eq (disjoint_minimalShortCurvesLe_singularMinimalPairShortCurvesLe X)
      (finite_minimalShortCurvesLe X) (finite_singularMinimalPairShortCurvesLe X)]

/-- Exact natural-number subtraction formula `#\mathcal{E}(X) = #\mathcal{M}(X) - #\mathcal{S}(X)`.
-/
theorem ncard_minimalShortCurvesLe_eq_sub (X : ℝ) :
    (minimalShortCurvesLe X).ncard =
      (minimalPairShortCurvesLe X).ncard - (singularMinimalPairShortCurvesLe X).ncard := by
  rw [ncard_minimalPairShortCurvesLe_eq_add, Nat.add_sub_cancel]

/-- Real-cast cardinality identity `(#\mathcal{E}(X) : ℝ) = (#\mathcal{M}(X) : ℝ) -
(#\mathcal{S}(X) : ℝ)`. -/
theorem cast_ncard_minimalShortCurvesLe_eq_sub (X : ℝ) :
    ((minimalShortCurvesLe X).ncard : ℝ) =
      ((minimalPairShortCurvesLe X).ncard : ℝ) -
        ((singularMinimalPairShortCurvesLe X).ncard : ℝ) := by
  rw [ncard_minimalPairShortCurvesLe_eq_add, Nat.cast_add, add_sub_cancel_right]

/-! ### Singular minimal-pair curves and the $O(X^{1/6})$ bound -/

/-- Integral parametrization of singular nonzero short Weierstrass equations: for
$(A, B) \in \mathbb{Z}^2 \setminus \{(0, 0)\}$, $-16(4 A^3 + 27 B^2) = 0$ holds if and only if
there exists $w \in \mathbb{Z} \setminus \{0\}$ such that $A = -3 w^2$ and $B = 2 w^3$. -/
theorem singular_shortCurve_iff_exists_int {A B : ℤ} (hne : A ≠ 0 ∨ B ≠ 0) :
    -16 * (4 * A ^ 3 + 27 * B ^ 2) = 0 ↔
      ∃ w : ℤ, w ≠ 0 ∧ A = -3 * w ^ 2 ∧ B = 2 * w ^ 3 := by
  refine ⟨fun hΔ ↦ ?_, ?_⟩
  · have hcub : 4 * A ^ 3 + 27 * B ^ 2 = 0 := (mul_eq_zero.mp hΔ).resolve_left (by decide)
    have hA0 : A ≠ 0 := by
      rintro rfl
      have hB0 : B = 0 := by nlinarith
      exact (hne.resolve_left (not_not.mpr rfl)) hB0
    have hcub_rat : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hcub
    have hA0_rat : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA0
    let r : ℚ := -(3 * (B : ℚ)) / (2 * (A : ℚ))
    have hr2 : -3 * r ^ 2 = (A : ℚ) := by
      dsimp only [r]
      field_simp [hA0_rat]
      linear_combination -hcub_rat
    have hr3 : 2 * r ^ 3 = (B : ℚ) := by
      have hcalc : 2 * r ^ 3 = (-3 * r ^ 2) * (-2 * r / 3) := by ring
      rw [hcalc, hr2]
      dsimp only [r]
      field_simp [hA0_rat]
    have hden_pos : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.pos.ne'
    have hclear_rat : (-3 * (r.num : ℚ) ^ 2) = (A : ℚ) * (r.den : ℚ) ^ 2 := by
      have hr2' := hr2
      have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hr_eq, div_pow] at hr2'
      field_simp [hden_pos] at hr2'
      linarith
    have hclear_int : -3 * r.num ^ 2 = A * (r.den : ℤ) ^ 2 := by exact_mod_cast hclear_rat
    have hclear_nat : 3 * r.num.natAbs ^ 2 = A.natAbs * r.den ^ 2 := by
      have h := congrArg Int.natAbs hclear_int
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
        show (-3 : ℤ).natAbs = 3 by decide] using h
    have hdvd_mul : r.den ^ 2 ∣ 3 * r.num.natAbs ^ 2 := ⟨A.natAbs, by linarith⟩
    have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
      (r.reduced.symm.pow_left 2).pow_right 2
    have hdvd3 : r.den ^ 2 ∣ 3 := hcop.dvd_of_dvd_mul_right hdvd_mul
    have hle3 : r.den ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    have hden_eq_one : r.den = 1 := by
      have hpos := r.pos
      by_contra hne1
      have hge2 : 2 ≤ r.den := by omega
      have hge4 : 4 ≤ r.den ^ 2 := Nat.pow_le_pow_left hge2 2
      omega
    have hr_int : r = (r.num : ℚ) := (Rat.intCast_num_of_den_eq_one hden_eq_one).symm
    rw [hr_int] at hr2 hr3
    have hA_eq : A = -3 * r.num ^ 2 := by exact_mod_cast hr2.symm
    have hB_eq : B = 2 * r.num ^ 3 := by exact_mod_cast hr3.symm
    have hw_ne : r.num ≠ 0 := by
      rintro hw0
      rw [hw0] at hA_eq
      exact hA0 (by simpa using hA_eq)
    exact ⟨r.num, hw_ne, hA_eq, hB_eq⟩
  · rintro ⟨w, _, rfl, rfl⟩
    ring

/-- Explicit non-asymptotic bound on singular minimal-pair curves: for every $X \ge 0$,
`#\mathcal{S}(X) ≤ (2^{2/3} / 3^{1/2}) * X^{1/6}`. -/
theorem ncard_singularMinimalPairShortCurvesLe_le {X : ℝ} (hX : 0 ≤ X) :
    ((singularMinimalPairShortCurvesLe X).ncard : ℝ) ≤
      (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (1 / 6 : ℝ) := by
  let R : ℝ := X ^ (1 / 6 : ℝ) / (2 ^ (1 / 3 : ℝ) * 3 ^ (1 / 2 : ℝ))
  have hR0 : 0 ≤ R := by positivity
  let N : ℕ := ⌊R⌋₊
  let S_param : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0
  let φ : ℤ → WeierstrassCurve ℤ := fun w ↦ shortCurve (-3 * w ^ 2) (2 * w ^ 3)
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ hw
    dsimp only [φ] at hw
    rw [shortCurve_int_inj] at hw
    have hw3 : w₁ ^ 3 = w₂ ^ 3 := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hw.2
    exact (Odd.pow_injective (by decide : Odd 3)) hw3
  have hsub : singularMinimalPairShortCurvesLe X ⊆
      ((S_param.map ⟨φ, hφ_inj⟩ : Finset (WeierstrassCurve ℤ)) : Set (WeierstrassCurve ℤ)) := by
    intro W hW
    rw [mem_singularMinimalPairShortCurvesLe_iff, mem_minimalPairShortCurvesLe_iff] at hW
    rcases hW with ⟨⟨hmin, hne, hle⟩, hsing⟩
    have hS : W.IsShortNF := hmin.isShortNF
    have hΔ0 : -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) = 0 := by
      rwa [isElliptic_baseChange_rat_iff_of_isShortNF, not_ne_iff] at hsing
    obtain ⟨w, hw0, hA, hB⟩ := (singular_shortCurve_iff_exists_int hne).mp hΔ0
    have hW_eq : φ w = W := by
      dsimp only [φ]
      rw [← hA, ← hB, W.shortCurve_a₄_a₆]
    have hw_height : 108 * w.natAbs ^ 6 ≤ W.shortEquationHeight := by
      rw [shortEquationHeight_def, hA, hB, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
        Int.natAbs_pow]
      have h1 : 4 * ((-3 : ℤ).natAbs * w.natAbs ^ 2) ^ 3 = 108 * w.natAbs ^ 6 := by
        rw [show (-3 : ℤ).natAbs = 3 by decide]
        ring
      rw [h1]
      exact le_max_left _ _
    have hw_real6 : (108 : ℝ) * (w.natAbs : ℝ) ^ (6 : ℕ) ≤ X :=
      (by exact_mod_cast hw_height : (108 : ℝ) * (w.natAbs : ℝ) ^ (6 : ℕ) ≤
        (W.shortEquationHeight : ℝ)).trans hle
    have h108 : (((2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) ^ (6 : ℕ)) = 108 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    have hX6 : (X ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
      norm_num
    have hw_le_R : (w.natAbs : ℝ) ≤ R := by
      rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg w.natAbs) hR0 (by decide : (6 : ℕ) ≠ 0)]
      dsimp only [R]
      rw [div_pow, hX6, h108, le_div_iff₀ (by positivity), mul_comm]
      exact hw_real6
    have hw_le_N : w.natAbs ≤ N := Nat.le_floor hw_le_R
    have hw_Icc : w ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.coe_map, Set.mem_image]
    exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hw0, hw_Icc⟩), hW_eq⟩
  have hcard_S : S_param.card = 2 * N := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.card_erase_of_mem h0_mem, Int.card_Icc]
    omega
  have hncard_le_nat : (singularMinimalPairShortCurvesLe X).ncard ≤ 2 * N := by
    calc (singularMinimalPairShortCurvesLe X).ncard
      _ ≤ ((S_param.map ⟨φ, hφ_inj⟩ : Finset (WeierstrassCurve ℤ)) :
            Set (WeierstrassCurve ℤ)).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (S_param.map ⟨φ, hφ_inj⟩).card := Set.ncard_coe_finset _
      _ = S_param.card := Finset.card_map _
      _ = 2 * N := hcard_S
  have h2_ident : (2 : ℝ) * R = (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (1 / 6 : ℝ) := by
    dsimp only [R]
    have h2 : (2 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [div_eq_iff (by positivity : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc (2 : ℝ) * (X ^ (1 / 6 : ℝ) / ((2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)))
      _ = ((2 : ℝ) / (2 : ℝ) ^ (1 / 3 : ℝ)) / (3 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 6 : ℝ) := by ring
      _ = (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (1 / 6 : ℝ) := by rw [h2]
  calc ((singularMinimalPairShortCurvesLe X).ncard : ℝ)
    _ ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hncard_le_nat
    _ = 2 * (N : ℝ) := by push_cast; rfl
    _ ≤ 2 * R := mul_le_mul_of_nonneg_left (Nat.floor_le hR0) (by positivity)
    _ = (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) * X ^ (1 / 6 : ℝ) := h2_ident

/-- Asymptotic bound `#\mathcal{S}(X) = O(X^{1/6})` on singular minimal-pair curves as
$X \to \infty$. -/
theorem isBigO_singularMinimalPairShortCurvesLe_ncard :
    (fun X : ℝ ↦ ((singularMinimalPairShortCurvesLe X).ncard : ℝ))
      =O[Filter.atTop] (fun X : ℝ ↦ X ^ (1 / 6 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 ^ (2 / 3 : ℝ) / 3 ^ (1 / 2 : ℝ)) ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with X hX
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact ncard_singularMinimalPairShortCurvesLe_le hX

/-- Concrete witness: the nodal curve $y^2 = x^3 - 3 x + 2$ of height $108$ belongs to
$\mathcal{S}(108)$ (showing that $\mathcal{S}(X)$ is genuinely inhabited and that
`ncard_singularMinimalPairShortCurvesLe_le` achieves equality at $X = 108$). -/
theorem shortCurve_neg_three_two_mem_singularMinimalPairShortCurvesLe :
    shortCurve (-3) 2 ∈ singularMinimalPairShortCurvesLe 108 := by
  rw [mem_singularMinimalPairShortCurvesLe_iff, mem_minimalPairShortCurvesLe_iff]
  refine ⟨⟨?_, Or.inl (by rw [shortCurve_a₄]; decide), ?_⟩, ?_⟩
  · refine IsMinimalPairNF.of_forall_le 1
      (by rw [shortCurve_a₄, shortCurve_a₆]; decide)
      (by rw [shortCurve_a₄, shortCurve_a₆]; decide) ?_
    intro ℓ hℓ hp
    exact absurd (hp.two_le.trans hℓ) (by decide)
  · rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
    norm_num
  · rw [isElliptic_baseChange_rat_shortCurve_iff]
    norm_num

end Papers.arxiv_2411_13526
