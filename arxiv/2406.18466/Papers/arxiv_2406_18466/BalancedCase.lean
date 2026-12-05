module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2406_18466.VoronoiGame

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Balanced Case ($w_i^0 = 1/2$): Majority Subcube and Three Examples

This module formalizes Section 4 ("The Balanced $w_i^0 = \frac{1}{2}$ case") of
A. Nicholas Day and J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model*
(`arXiv:2406.18466v1`), together with exact resolutions of the normalization, parity, and
5-dimensional counting discrepancies in Examples 2 and 3.

## Main declarations

- **Majority subcube**: `majoritySubcube`, `mem_majoritySubcube_iff`,
  `cubePayoff₁_eq_one_half_of_isCubeEquilibrium`, `cubePayoff₁_update_zero`,
  `cubePayoff₁_update_one`, `mem_majoritySubcube_of_isCubeEquilibrium`,
  `eq_zero_of_isCubeEquilibrium_of_half_lt`,
  `eq_majorityPoint_of_isCubeEquilibrium_of_majoritySubcube`.
- **Example 1 (all pairs are equilibria)**: `balanced_and_isCubeEquilibrium_uniformCubeDist`.
- **Example 2 (parity-even distribution; some pairs are equilibria)**: `parityEvenDist`,
  `isProbDist_parityEvenDist`, `marginalZeroWeight_parityEvenDist`,
  `marginalZeroWeight_parityEvenDist_one`, `cubePayoff₁_parityEvenDist_of_ne_compl`,
  `sum_neg_one_pow_mul_choose`, `cubePayoff₁_parityEvenDist_compl`,
  `half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_three`,
  `half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_one`,
  `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three`,
  `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one`,
  `isCubeEquilibrium_parityEvenDist_one_iff`.
- **Example 3 (balanced $d = 5$ distribution with no equilibria)**: `balancedNoEquilibWeight`,
  `balancedNoEquilibDist`, `isProbDist_balancedNoEquilibDist`,
  `marginalZeroWeight_balancedNoEquilibDist`, exact payoff identities for all Hamming weight
  layers (`0, 1, 2, 3, 4, 5`), `cubePayoff₁_balancedNoEquilibDist_compl_lt_half_of_odd`,
  `not_exists_isCubeEquilibrium_balancedNoEquilibDist`, and `exists_balanced_no_isCubeEquilibrium`.

## Source correspondence

- **Section 4 (majority subcube, lines 318–320)**: `majoritySubcube`,
  `mem_majoritySubcube_of_isCubeEquilibrium`, `eq_zero_of_isCubeEquilibrium_of_half_lt`.
- **Section 4, Example 1 (lines 324–326)**: `balanced_and_isCubeEquilibrium_uniformCubeDist`.
- **Section 4, Example 2 (lines 328–337)**: `parityEvenDist`, `isProbDist_parityEvenDist`,
  `marginalZeroWeight_parityEvenDist`, `cubePayoff₁_parityEvenDist_of_ne_compl`,
  `cubePayoff₁_parityEvenDist_compl`, `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three`,
  `isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one`,
  `isCubeEquilibrium_parityEvenDist_one_iff`.
- **Section 4, Example 3 (lines 339–364)**: `balancedNoEquilibWeight`, `balancedNoEquilibDist`,
  `isProbDist_balancedNoEquilibDist`, `marginalZeroWeight_balancedNoEquilibDist`,
  layer-by-layer payoff bounds, `not_exists_isCubeEquilibrium_balancedNoEquilibDist`.

## Formalization Notes

- **Example 2 normalization (`main.tex` line 332)**: The source writes $\mu(X) = 2^{-d-1}$ for
  $|X|$ even, which sums to $2^{d-1} \cdot 2^{-d-1} = 1/4 \ne 1$. The normalized probability
  weight is $2^{-(d-1)}$ (`parityEvenDist`). In addition, `parityEvenDist 1` puts mass $1$ at
  `0` and has $w_0^0 = 1 \ne 1/2$, so $w_i^0 = 1/2$ holds for $d \ge 2$.
- **Example 2 parity condition (`main.tex` line 336)**: For odd $d$, the source claims
  $P_1(A^c, A) > 1/2$ whenever $|A|$ is even, concluding that $(A, B)$ is an equilibrium iff
  both $|A|$ and $|B|$ are odd. Exact evaluation gives
  $P_1(A^c, A) = \frac{1}{2} + 2^{-d}(-1)^{|A| + (d-1)/2 + 1} \binom{d-1}{(d-1)/2}$:
  for $d \equiv 3 \pmod 4$, $(A, B)$ is an equilibrium iff both $|A|$ and $|B|$ are odd,
  whereas for $d \equiv 1 \pmod 4$ (e.g. $d = 5$), the sign reverses and $(A, B)$ is an
  equilibrium iff both $|A|$ and $|B|$ are even (for $d = 1$, uniquely $A = B = 0$).
- **Example 3, $|X| = 2$ payoff (`main.tex` line 358)**: The source states
  $P_1(X, 11111) = w(0) + 6w(2) = \frac{7}{16} - \frac{1}{16}\epsilon$. Counting vertices of
  weight $2$ closer to $X$ than to $\mathbf{1}$ gives $1$ vertex at distance $0$ and $6$ at
  distance $2$, totaling $7$ vertices, so the exact payoff is
  $w(0) + 7w(2) = \frac{1}{2} - \frac{\epsilon}{8}$.
- **Example 3, $|X| = 4$ payoff (`main.tex` line 360)**: The source omits $\epsilon$ in writing
  $3w(4) + 5w(2) = \frac{1}{2} - \frac{1}{8}$ and writes "$|X| = 2$" instead of "$|X| = 4$". The
  exact payoff is $3w(4) + 5w(2) = \frac{1}{2} - \frac{\epsilon}{8}$.
-/

@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section MajoritySubcube

/-- The majority subcube of a weight function `μ` on $Q_d$, consisting of all vertices `X` that
agree with `majorityPoint μ` at every coordinate `i` whose marginal zero weight differs from
`1 / 2`. -/
def majoritySubcube {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) : Set (Fin d → Fin 2) :=
  {X | ∀ i, marginalZeroWeight μ i ≠ 1 / 2 → X i = majorityPoint μ i}

/-- Definitional expansion of `majoritySubcube`. -/
theorem majoritySubcube_def {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) :
    majoritySubcube μ =
      {X : Fin d → Fin 2 | ∀ i, marginalZeroWeight μ i ≠ 1 / 2 → X i = majorityPoint μ i} :=
  rfl

/-- Membership characterization for `majoritySubcube`. -/
@[simp, grind =]
theorem mem_majoritySubcube_iff {d : ℕ} {μ : (Fin d → Fin 2) → ℝ} {X : Fin d → Fin 2} :
    X ∈ majoritySubcube μ ↔ ∀ i, marginalZeroWeight μ i ≠ 1 / 2 → X i = majorityPoint μ i :=
  Iff.rfl

/-- When `1 / 2 ≤ marginalZeroWeight μ i` for every coordinate `i`, membership in
`majoritySubcube μ` simplifies to `X i = 0` at every strict-majority coordinate `i`. -/
theorem mem_majoritySubcube_iff_of_half_le {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hle : ∀ i, 1 / 2 ≤ marginalZeroWeight μ i) {X : Fin d → Fin 2} :
    X ∈ majoritySubcube μ ↔ ∀ i, 1 / 2 < marginalZeroWeight μ i → X i = 0 := by
  simp only [mem_majoritySubcube_iff]
  constructor
  · intro h i hi
    have hmaj : majorityPoint μ i = 0 := (majorityPoint_eq_zero_iff μ i).mpr hi
    have hi_eq := h i (ne_of_gt hi)
    rw [hmaj] at hi_eq
    exact hi_eq
  · intro h i hne
    have hgt : 1 / 2 < marginalZeroWeight μ i := lt_of_le_of_ne (hle i) hne.symm
    have hmaj : majorityPoint μ i = 0 := (majorityPoint_eq_zero_iff μ i).mpr hgt
    rw [hmaj]
    exact h i hgt

/-- When every coordinate is balanced (`marginalZeroWeight μ i = 1 / 2`), the majority subcube
is the whole hypercube `Set.univ`. -/
theorem majoritySubcube_eq_univ_of_balanced {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hbal : ∀ i, marginalZeroWeight μ i = 1 / 2) :
    majoritySubcube μ = Set.univ := by
  ext X
  simp [hbal]

/-- When no coordinate is tied at `1 / 2`, the majority subcube reduces to the singleton
`{majorityPoint μ}`. -/
theorem majoritySubcube_eq_singleton_of_ne_half {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hne : ∀ i, marginalZeroWeight μ i ≠ 1 / 2) :
    majoritySubcube μ = {majorityPoint μ} := by
  ext X
  simp only [mem_majoritySubcube_iff, Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h i ↦ h i (hne i), fun h i _ ↦ h i⟩

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, Player 1's payoff is
`1 / 2`. -/
theorem cubePayoff₁_eq_one_half_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2}
    (hEq : IsCubeEquilibrium μ A B) :
    cubePayoff₁ μ A B = 1 / 2 := by
  have h1 : cubePayoff₁ μ B B ≤ cubePayoff₁ μ A B := hEq.1 B
  have h2 : cubePayoff₂ μ A A ≤ cubePayoff₂ μ A B := hEq.2 A
  rw [cubePayoff₁_self hμ] at h1
  rw [cubePayoff₂_self hμ] at h2
  linarith [cubePayoff₁_add_cubePayoff₂ hμ A B]

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, Player 2's payoff is
`1 / 2`. -/
theorem cubePayoff₂_eq_one_half_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2}
    (hEq : IsCubeEquilibrium μ A B) :
    cubePayoff₂ μ A B = 1 / 2 := by
  linarith [cubePayoff₁_eq_one_half_of_isCubeEquilibrium hμ hEq,
    cubePayoff₁_add_cubePayoff₂ hμ A B]

private lemma hammingDist_update_add_ite {d : ℕ} (X B : Fin d → Fin 2) (i : Fin d) (c : Fin 2) :
    hammingDist X (Function.update B i c) + (if X i ≠ B i then 1 else 0) =
      hammingDist X B + (if X i ≠ c then 1 else 0) := by
  have hcard : ∀ Y : Fin d → Fin 2,
      hammingDist X Y = (if X i ≠ Y i then 1 else 0) +
        ∑ j ∈ Finset.univ.erase i, if X j ≠ Y j then 1 else 0 := by
    intro Y
    rw [hammingDist, Finset.card_filter,
      ← Finset.add_sum_erase _ (fun j ↦ if X j ≠ Y j then 1 else 0) (Finset.mem_univ i)]
  have herase :
      ∑ j ∈ Finset.univ.erase i, (if X j ≠ Function.update B i c j then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i, (if X j ≠ B j then 1 else 0) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hcard (Function.update B i c), hcard B, Function.update_self, herase]
  omega

/-- Modifying one coordinate `i` of `B` to `c ≠ B i` yields a Voronoi cell consisting of all
vertices `X` with `X i = c`. -/
theorem cubeVoronoiCell_update_of_ne {d : ℕ} (B : Fin d → Fin 2) (i : Fin d) {c : Fin 2}
    (hc : B i ≠ c) :
    cubeVoronoiCell (Function.update B i c) B = Finset.univ.filter fun X ↦ X i = c := by
  ext X
  simp only [mem_cubeVoronoiCell, Finset.mem_filter, Finset.mem_univ, true_and]
  have hid := hammingDist_update_add_ite X B i c
  have hfin2 : ∀ x b y : Fin 2, b ≠ y →
      ((if x ≠ b then (1 : ℕ) else 0) = (if x = y then 1 else 0) ∧
        (if x ≠ y then (1 : ℕ) else 0) = (if x = y then 0 else 1)) := by
    intro x b y hby
    fin_cases x <;> fin_cases b <;> fin_cases y <;> simp_all
  obtain ⟨h1, h2⟩ := hfin2 (X i) (B i) c hc
  rw [h1, h2] at hid
  by_cases hxc : X i = c <;> simp [hxc] at hid ⊢ <;> omega

/-- Modifying one coordinate `i` of `B` to `c ≠ B i` leaves no ties (`cubeVoronoiTie` is
empty). -/
theorem cubeVoronoiTie_update_of_ne {d : ℕ} (B : Fin d → Fin 2) (i : Fin d) {c : Fin 2}
    (hc : B i ≠ c) :
    cubeVoronoiTie (Function.update B i c) B = ∅ := by
  ext X
  simp only [mem_cubeVoronoiTie, Finset.notMem_empty, iff_false]
  have hid := hammingDist_update_add_ite X B i c
  have hfin2 : ∀ x b y : Fin 2, b ≠ y →
      (if x ≠ b then (1 : ℕ) else 0) ≠ (if x ≠ y then (1 : ℕ) else 0) := by
    intro x b y hby
    fin_cases x <;> fin_cases b <;> fin_cases y <;> simp_all
  have hne := hfin2 (X i) (B i) c hc
  omega

/-- Changing coordinate `i` of `B` to `0` when `B i ≠ 0` gives Player 1 payoff
`marginalZeroWeight μ i`. -/
theorem cubePayoff₁_update_zero {d : ℕ} (μ : (Fin d → Fin 2) → ℝ) {B : Fin d → Fin 2}
    {i : Fin d} (hBi : B i ≠ 0) :
    cubePayoff₁ μ (Function.update B i 0) B = marginalZeroWeight μ i := by
  rw [cubePayoff₁_def, cubeVoronoiCell_update_of_ne B i hBi,
    cubeVoronoiTie_update_of_ne B i hBi, Finset.sum_empty, mul_zero, add_zero,
    marginalZeroWeight_def]

/-- Changing coordinate `i` of `B` to `1` when `B i ≠ 1` gives Player 1 payoff
`1 - marginalZeroWeight μ i` under a probability distribution `μ`. -/
theorem cubePayoff₁_update_one {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {B : Fin d → Fin 2} {i : Fin d} (hBi : B i ≠ 1) :
    cubePayoff₁ μ (Function.update B i 1) B = 1 - marginalZeroWeight μ i := by
  rw [cubePayoff₁_def, cubeVoronoiCell_update_of_ne B i hBi,
    cubeVoronoiTie_update_of_ne B i hBi, Finset.sum_empty, mul_zero, add_zero,
    sum_filter_eq_one_eq_one_sub_marginalZeroWeight hμ i]

/-- If `(A, B)` is an equilibrium under a probability distribution `μ`, then both `A` and `B`
lie in the majority subcube `majoritySubcube μ`. -/
theorem mem_majoritySubcube_of_isCubeEquilibrium {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2}
    (hEq : IsCubeEquilibrium μ A B) :
    A ∈ majoritySubcube μ ∧ B ∈ majoritySubcube μ := by
  have hmem : ∀ {P Q : Fin d → Fin 2}, IsCubeEquilibrium μ P Q → Q ∈ majoritySubcube μ := by
    intro P Q hPQ i hne
    by_contra hQ
    have hpay : cubePayoff₁ μ P Q = 1 / 2 :=
      cubePayoff₁_eq_one_half_of_isCubeEquilibrium hμ hPQ
    have hbest := hPQ.1 (Function.update Q i (majorityPoint μ i))
    rw [hpay] at hbest
    by_cases hgt : 1 / 2 < marginalZeroWeight μ i
    · have hmaj : majorityPoint μ i = 0 := (majorityPoint_eq_zero_iff μ i).mpr hgt
      rw [hmaj] at hQ hbest
      rw [cubePayoff₁_update_zero μ hQ] at hbest
      linarith
    · have hlt : marginalZeroWeight μ i < 1 / 2 := lt_of_le_of_ne (not_lt.mp hgt) hne
      have hmaj : majorityPoint μ i = 1 := (majorityPoint_eq_one_iff μ i).mpr hlt.le
      rw [hmaj] at hQ hbest
      rw [cubePayoff₁_update_one hμ hQ] at hbest
      linarith
  have hEq_swap : IsCubeEquilibrium μ B A :=
    isCubeEquilibrium_iff_forall_le.mpr
      ((isCubeEquilibrium_iff_forall_le.mp hEq).symm)
  exact ⟨hmem hEq_swap, hmem hEq⟩

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, both `A` and `B` must take
value `0` on every coordinate `i` with `1 / 2 < marginalZeroWeight μ i`. -/
theorem eq_zero_of_isCubeEquilibrium_of_half_lt {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2}
    (hEq : IsCubeEquilibrium μ A B) {i : Fin d} (hi : 1 / 2 < marginalZeroWeight μ i) :
    A i = 0 ∧ B i = 0 := by
  obtain ⟨hA, hB⟩ := mem_majoritySubcube_of_isCubeEquilibrium hμ hEq
  have hmaj : majorityPoint μ i = 0 := (majorityPoint_eq_zero_iff μ i).mpr hi
  have hAi := hA i (ne_of_gt hi)
  have hBi := hB i (ne_of_gt hi)
  rw [hmaj] at hAi hBi
  exact ⟨hAi, hBi⟩

/-- In any equilibrium `(A, B)` under a probability distribution `μ`, both `A` and `B` must take
value `1` on every coordinate `i` with `marginalZeroWeight μ i < 1 / 2`. -/
theorem eq_one_of_isCubeEquilibrium_of_lt_half {d : ℕ} {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {A B : Fin d → Fin 2}
    (hEq : IsCubeEquilibrium μ A B) {i : Fin d} (hi : marginalZeroWeight μ i < 1 / 2) :
    A i = 1 ∧ B i = 1 := by
  obtain ⟨hA, hB⟩ := mem_majoritySubcube_of_isCubeEquilibrium hμ hEq
  have hmaj : majorityPoint μ i = 1 := (majorityPoint_eq_one_iff μ i).mpr hi.le
  have hAi := hA i (ne_of_lt hi)
  have hBi := hB i (ne_of_lt hi)
  rw [hmaj] at hAi hBi
  exact ⟨hAi, hBi⟩

/-- When no coordinate has marginal zero weight equal to `1 / 2`, any equilibrium `(A, B)`
must co-locate at `majorityPoint μ`. -/
theorem eq_majorityPoint_of_isCubeEquilibrium_of_majoritySubcube {d : ℕ}
    {μ : (Fin d → Fin 2) → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) (hneq : ∀ i, marginalZeroWeight μ i ≠ 1 / 2)
    {A B : Fin d → Fin 2} (hEq : IsCubeEquilibrium μ A B) :
    A = majorityPoint μ ∧ B = majorityPoint μ := by
  obtain ⟨hA, hB⟩ := mem_majoritySubcube_of_isCubeEquilibrium hμ hEq
  rw [majoritySubcube_eq_singleton_of_ne_half hneq, Set.mem_singleton_iff] at hA hB
  exact ⟨hA, hB⟩

end MajoritySubcube

section UniformBalanced

/-- Under `uniformCubeDist d`, every coordinate marginal zero weight equals `1 / 2` and every pair
`(A, B)` of hypercube vertices is an equilibrium. -/
theorem balanced_and_isCubeEquilibrium_uniformCubeDist (d : ℕ) :
    (∀ i : Fin d, marginalZeroWeight (uniformCubeDist d) i = 1 / 2) ∧
      (∀ A B : Fin d → Fin 2, IsCubeEquilibrium (uniformCubeDist d) A B) :=
  ⟨fun i ↦ marginalZeroWeight_uniformCubeDist i, isCubeEquilibrium_uniformCubeDist d⟩

end UniformBalanced

section ParityEvenDistribution

/-- The normalized parity-even distribution on $Q_d$, assigning weight $2^{-(d-1)}$ to every
vertex of even Hamming weight and $0$ to every vertex of odd Hamming weight. -/
noncomputable def parityEvenDist (d : ℕ) : (Fin d → Fin 2) → ℝ :=
  fun X ↦ if Even (hammingNorm X) then (2 : ℝ)⁻¹ ^ (d - 1) else 0

/-- Definitional expansion of `parityEvenDist`. -/
theorem parityEvenDist_def (d : ℕ) :
    parityEvenDist d = fun X ↦ if Even (hammingNorm X) then (2 : ℝ)⁻¹ ^ (d - 1) else 0 :=
  rfl

/-- Evaluation of `parityEvenDist`. -/
@[simp, grind =]
theorem parityEvenDist_apply (d : ℕ) (X : Fin d → Fin 2) :
    parityEvenDist d X = if Even (hammingNorm X) then (2 : ℝ)⁻¹ ^ (d - 1) else 0 :=
  rfl

/-- Value of `parityEvenDist` on a vertex of even Hamming weight. -/
theorem parityEvenDist_of_even {d : ℕ} {X : Fin d → Fin 2} (hX : Even (hammingNorm X)) :
    parityEvenDist d X = (2 : ℝ)⁻¹ ^ (d - 1) := by
  rw [parityEvenDist_apply, ite_eq_left_iff]
  intro h
  exact False.elim (h hX)

/-- Value of `parityEvenDist` on a vertex of odd Hamming weight. -/
theorem parityEvenDist_of_odd {d : ℕ} {X : Fin d → Fin 2} (hX : Odd (hammingNorm X)) :
    parityEvenDist d X = 0 := by
  rw [parityEvenDist_apply, ite_eq_right_iff]
  intro hev
  exact False.elim ((Nat.not_even_iff_odd.mpr hX) hev)

private lemma even_hammingNorm_cubeFlip_singleton {d : ℕ} (j : Fin d) (X : Fin d → Fin 2) :
    Even (hammingNorm (cubeFlip {j} X)) ↔ ¬ Even (hammingNorm X) := by
  have hcard : ∀ Y : Fin d → Fin 2,
      hammingNorm Y = (if Y j ≠ 0 then 1 else 0) +
        ∑ k ∈ Finset.univ.erase j, if Y k ≠ 0 then 1 else 0 := by
    intro Y
    rw [hammingNorm, Finset.card_filter,
      ← Finset.add_sum_erase _ (fun k ↦ if Y k ≠ 0 then 1 else 0) (Finset.mem_univ j)]
  have herase :
      ∑ k ∈ Finset.univ.erase j, (if cubeFlip {j} X k ≠ 0 then 1 else 0) =
        ∑ k ∈ Finset.univ.erase j, (if X k ≠ 0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ∉ ({j} : Finset (Fin d)) := by simpa using Finset.ne_of_mem_erase hk
    simp [cubeFlip_apply, hkj]
  have hsum :
      hammingNorm (cubeFlip {j} X) + (if X j ≠ 0 then 1 else 0) =
        hammingNorm X + (if 1 - X j ≠ 0 then 1 else 0) := by
    rw [hcard (cubeFlip {j} X), hcard X, herase, cubeFlip_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_singleton_self j)))]
    omega
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
  rcases hfin2 (X j) with hx0 | hx1
  · have h0 : (if (0 : Fin 2) ≠ 0 then (1 : ℕ) else 0) = 0 := by decide
    have h1 : (if 1 - (0 : Fin 2) ≠ 0 then (1 : ℕ) else 0) = 1 := by decide
    have hsucc : hammingNorm (cubeFlip {j} X) = hammingNorm X + 1 := by
      rw [hx0, h0, h1] at hsum
      omega
    rw [hsucc, Nat.even_add_one]
  · have h0 : (if (1 : Fin 2) ≠ 0 then (1 : ℕ) else 0) = 1 := by decide
    have h1 : (if 1 - (1 : Fin 2) ≠ 0 then (1 : ℕ) else 0) = 0 := by decide
    have hsucc : hammingNorm X = hammingNorm (cubeFlip {j} X) + 1 := by
      rw [hx1, h0, h1] at hsum
      omega
    rw [hsucc, Nat.even_add_one, not_not]

private lemma parityEvenDist_add_cubeFlip_singleton {d : ℕ} (j : Fin d) (X : Fin d → Fin 2) :
    parityEvenDist d X + parityEvenDist d (cubeFlip {j} X) = (2 : ℝ)⁻¹ ^ (d - 1) := by
  have hpar := even_hammingNorm_cubeFlip_singleton j X
  by_cases hX : Even (hammingNorm X)
  · have hflip : ¬ Even (hammingNorm (cubeFlip {j} X)) := by simpa [hX] using hpar
    simp [parityEvenDist_apply, hX, hflip]
  · have hflip : Even (hammingNorm (cubeFlip {j} X)) := hpar.mpr hX
    simp [parityEvenDist_apply, hX, hflip]

/-- `parityEvenDist d` is a finite probability distribution on $Q_d$ for every `d : ℕ`. -/
theorem isProbDist_parityEvenDist (d : ℕ) :
    ProbabilityTheory.IsProbDist (parityEvenDist d) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ ?_, ?_⟩
  · rw [parityEvenDist_apply]
    split_ifs <;> positivity
  · cases d with
    | zero =>
      rw [Fintype.sum_unique]
      simp [parityEvenDist_apply, hammingNorm]
    | succ k =>
      let j : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
      have hflip_sum : ∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) X =
          ∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) (cubeFlip {j} X) := by
        refine (Finset.sum_equiv (cubeFlipEquiv {j}) (fun _ ↦ by simp) (fun _ _ ↦ rfl)).symm
      have hdouble : 2 * ∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) X =
          ∑ X : Fin (k + 1) → Fin 2, (2 : ℝ)⁻¹ ^ k := by
        calc
          2 * ∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) X
              = (∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) X) +
                  ∑ X : Fin (k + 1) → Fin 2, parityEvenDist (k + 1) (cubeFlip {j} X) := by
                linarith [hflip_sum]
          _ = ∑ X : Fin (k + 1) → Fin 2,
                (parityEvenDist (k + 1) X + parityEvenDist (k + 1) (cubeFlip {j} X)) := by
                rw [← Finset.sum_add_distrib]
          _ = ∑ X : Fin (k + 1) → Fin 2, (2 : ℝ)⁻¹ ^ k := by
                refine Finset.sum_congr rfl fun X _ ↦ ?_
                simpa [Nat.succ_sub_one] using parityEvenDist_add_cubeFlip_singleton j X
      have hconst : (∑ X : Fin (k + 1) → Fin 2, (2 : ℝ)⁻¹ ^ k) = 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_succ', mul_assoc, ← mul_pow]
        norm_num
      linarith

/-- For `2 ≤ d`, every coordinate marginal zero weight of `parityEvenDist d` is `1 / 2`. -/
theorem marginalZeroWeight_parityEvenDist {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    marginalZeroWeight (parityEvenDist d) i = 1 / 2 := by
  have hpos : 0 < d := lt_of_lt_of_le (by decide) hd
  let j : Fin d := ⟨(i.1 + 1) % d, Nat.mod_lt _ hpos⟩
  have hji : j ≠ i := by
    intro hij
    have hval : (i.1 + 1) % d = i.1 := congrArg Fin.val hij
    by_cases hlt : i.1 + 1 < d
    · rw [Nat.mod_eq_of_lt hlt] at hval
      omega
    · have heq : i.1 + 1 = d := by omega
      rw [heq, Nat.mod_self] at hval
      omega
  have hmem : ∀ X : Fin d → Fin 2, cubeFlip {j} X i = 0 ↔ X i = 0 := by
    intro X
    have hij : i ∉ ({j} : Finset (Fin d)) := by simpa using hji.symm
    rw [cubeFlip_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
  have hflip_sum :
      ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0), parityEvenDist d X =
        ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
          parityEvenDist d (cubeFlip {j} X) := by
    refine (Finset.sum_equiv (cubeFlipEquiv {j}) (fun X ↦ ?_) (fun _ _ ↦ rfl)).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubeFlipEquiv_apply]
    exact (hmem X).symm
  have hpow : (2 : ℝ)⁻¹ ^ (d - 1) = 2 * (2 : ℝ)⁻¹ ^ d := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel (le_trans (by decide) hd)).symm
    conv_rhs => rw [hd1, pow_succ']
    ring
  have hdouble :
      2 * marginalZeroWeight (parityEvenDist d) i =
        2 * marginalZeroWeight (uniformCubeDist d) i := by
    rw [marginalZeroWeight_def, marginalZeroWeight_def]
    calc
      2 * ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0), parityEvenDist d X
          = (∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0), parityEvenDist d X) +
              ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
                parityEvenDist d (cubeFlip {j} X) := by
            linarith [hflip_sum]
      _ = ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
            (parityEvenDist d X + parityEvenDist d (cubeFlip {j} X)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
            2 * uniformCubeDist d X := by
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [parityEvenDist_add_cubeFlip_singleton j X, uniformCubeDist_apply, hpow]
      _ = 2 * ∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ X i = 0),
            uniformCubeDist d X := by
            rw [Finset.mul_sum]
  rw [marginalZeroWeight_uniformCubeDist i] at hdouble
  linarith

/-- For `d = 1`, `parityEvenDist 1` puts all mass at `0`, so
`marginalZeroWeight (parityEvenDist 1) 0 = 1`. -/
theorem marginalZeroWeight_parityEvenDist_one :
    marginalZeroWeight (parityEvenDist 1) 0 = 1 := by
  rw [marginalZeroWeight_def]
  have hfilt : (Finset.univ.filter fun X : Fin 1 → Fin 2 ↦ X 0 = 0) = {0} := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hX
      ext i
      fin_cases i
      exact congrArg Fin.val hX
    · intro hX
      rw [hX]
      rfl
  rw [hfilt, Finset.sum_singleton, parityEvenDist_apply]
  simp [hammingNorm]

private lemma hammingDist_cubeFlip_singleton_eq {d : ℕ} (j : Fin d) (X Y : Fin d → Fin 2) :
    hammingDist (cubeFlip {j} X) Y + (if X j ≠ Y j then 1 else 0) =
      hammingDist X Y + (if 1 - X j ≠ Y j then 1 else 0) := by
  have hcard : ∀ Z : Fin d → Fin 2,
      hammingDist Z Y = (if Z j ≠ Y j then 1 else 0) +
        ∑ k ∈ Finset.univ.erase j, if Z k ≠ Y k then 1 else 0 := by
    intro Z
    rw [hammingDist, Finset.card_filter,
      ← Finset.add_sum_erase _ (fun k ↦ if Z k ≠ Y k then 1 else 0) (Finset.mem_univ j)]
  have herase :
      ∑ k ∈ Finset.univ.erase j, (if cubeFlip {j} X k ≠ Y k then 1 else 0) =
        ∑ k ∈ Finset.univ.erase j, (if X k ≠ Y k then 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ∉ ({j} : Finset (Fin d)) := by simpa using Finset.ne_of_mem_erase hk
    simp [cubeFlip_apply, hkj]
  rw [hcard (cubeFlip {j} X), hcard X, herase, cubeFlip_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_singleton_self j)))]
  omega

/-- Whenever `A` and `B` are not antipodal (`A ≠ cubeCompl B`), both players receive payoff
`1 / 2` under `parityEvenDist d`. -/
theorem cubePayoff₁_parityEvenDist_of_ne_compl {d : ℕ} {A B : Fin d → Fin 2}
    (hne : A ≠ cubeCompl B) :
    cubePayoff₁ (parityEvenDist d) A B = 1 / 2 := by
  have hfin2 : ∀ a b : Fin 2, a ≠ b → a = 1 - b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  have hex : ∃ j : Fin d, A j = B j := by
    by_contra! hall
    apply hne
    ext j
    rw [cubeCompl_apply]
    exact congrArg Fin.val (hfin2 (A j) (B j) (hall j))
  rcases hex with ⟨j, hj⟩
  have hd1 : 1 ≤ d := Fin.pos j
  have hsum_eq : ∀ S : Finset (Fin d → Fin 2),
      (∀ X, cubeFlip {j} X ∈ S ↔ X ∈ S) →
      ∑ X ∈ S, parityEvenDist d X = ∑ X ∈ S, uniformCubeDist d X := by
    intro S hS
    have hflip : ∑ X ∈ S, parityEvenDist d X = ∑ X ∈ S, parityEvenDist d (cubeFlip {j} X) :=
      (Finset.sum_equiv (cubeFlipEquiv {j}) (fun X ↦ by simpa using (hS X).symm)
        (fun _ _ ↦ rfl)).symm
    have hpow : (2 : ℝ)⁻¹ ^ (d - 1) = 2 * (2 : ℝ)⁻¹ ^ d := by
      have hd' : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
      conv_rhs => rw [hd', pow_succ']
      ring
    have hdouble : 2 * ∑ X ∈ S, parityEvenDist d X = 2 * ∑ X ∈ S, uniformCubeDist d X := by
      calc
        2 * ∑ X ∈ S, parityEvenDist d X
            = (∑ X ∈ S, parityEvenDist d X) + ∑ X ∈ S, parityEvenDist d (cubeFlip {j} X) := by
              linarith [hflip]
        _ = ∑ X ∈ S, (parityEvenDist d X + parityEvenDist d (cubeFlip {j} X)) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ X ∈ S, 2 * uniformCubeDist d X := by
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              rw [parityEvenDist_add_cubeFlip_singleton j X, uniformCubeDist_apply, hpow]
        _ = 2 * ∑ X ∈ S, uniformCubeDist d X := by
              rw [Finset.mul_sum]
    linarith
  have hdist_bal : ∀ X : Fin d → Fin 2,
      hammingDist (cubeFlip {j} X) A + hammingDist X B =
        hammingDist X A + hammingDist (cubeFlip {j} X) B := by
    intro X
    have hA := hammingDist_cubeFlip_singleton_eq j X A
    have hB := hammingDist_cubeFlip_singleton_eq j X B
    rw [hj] at hA
    omega
  have hcell : ∀ X : Fin d → Fin 2,
      cubeFlip {j} X ∈ cubeVoronoiCell A B ↔ X ∈ cubeVoronoiCell A B := by
    intro X
    simp only [mem_cubeVoronoiCell]
    have hbal := hdist_bal X
    omega
  have htie : ∀ X : Fin d → Fin 2,
      cubeFlip {j} X ∈ cubeVoronoiTie A B ↔ X ∈ cubeVoronoiTie A B := by
    intro X
    simp only [mem_cubeVoronoiTie]
    have hbal := hdist_bal X
    omega
  rw [cubePayoff₁_def, hsum_eq (cubeVoronoiCell A B) hcell,
    hsum_eq (cubeVoronoiTie A B) htie, ← cubePayoff₁_def, cubePayoff₁_uniformCubeDist]

/-- Whenever `A ≠ cubeCompl B`, Player 2 also receives payoff `1 / 2` under
`parityEvenDist d`. -/
theorem cubePayoff₂_parityEvenDist_of_ne_compl {d : ℕ} {A B : Fin d → Fin 2}
    (hne : A ≠ cubeCompl B) :
    cubePayoff₂ (parityEvenDist d) A B = 1 / 2 := by
  have hne' : B ≠ cubeCompl A := by
    intro h
    apply hne
    rw [h, cubeCompl_cubeCompl]
  rw [cubePayoff₂_eq_swap, cubePayoff₁_parityEvenDist_of_ne_compl hne']

/-- Alternating binomial sum identity: for `1 ≤ d` and any `m : ℕ`,
`∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ)` equals
`(-1 : ℝ) ^ m * ((d - 1).choose m : ℝ)`. -/
theorem sum_neg_one_pow_mul_choose {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) =
      (-1 : ℝ) ^ m * ((d - 1).choose m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
    push_cast
    rw [pow_succ (-1 : ℝ) m]
    ring

private lemma hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul {d : ℕ}
    (X B : Fin d → Fin 2) :
    hammingNorm X + hammingNorm B =
      hammingDist X B + 2 * (Finset.univ.filter fun i : Fin d ↦ X i = 1 ∧ B i = 1).card := by
  have hX : hammingNorm X = ∑ i : Fin d, if X i = 1 then 1 else 0 := by
    rw [hammingNorm_eq_card_filter_eq_one, Finset.card_filter]
  have hB : hammingNorm B = ∑ i : Fin d, if B i = 1 then 1 else 0 := by
    rw [hammingNorm_eq_card_filter_eq_one, Finset.card_filter]
  have hD : hammingDist X B = ∑ i : Fin d, if X i ≠ B i then 1 else 0 := by
    rw [hammingDist, Finset.card_filter]
  have hI : (Finset.univ.filter fun i : Fin d ↦ X i = 1 ∧ B i = 1).card =
      ∑ i : Fin d, if X i = 1 ∧ B i = 1 then 1 else 0 :=
    Finset.card_filter _ _
  rw [hX, hB, hD, hI, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfin2 : ∀ a b : Fin 2,
      (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) =
        (if a ≠ b then 1 else 0) + 2 * (if a = 1 ∧ b = 1 then 1 else 0) := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  exact hfin2 (X i) (B i)

private lemma neg_one_pow_hammingNorm {d : ℕ} (X B : Fin d → Fin 2) :
    (-1 : ℝ) ^ hammingNorm X = (-1 : ℝ) ^ hammingNorm B * (-1 : ℝ) ^ hammingDist X B := by
  have h := hammingNorm_add_hammingNorm_eq_hammingDist_add_two_mul X B
  set k := (Finset.univ.filter fun i : Fin d ↦ X i = 1 ∧ B i = 1).card
  have hpow : (-1 : ℝ) ^ (hammingNorm X + hammingNorm B) =
      (-1 : ℝ) ^ (hammingDist X B + 2 * k) := by rw [h]
  rw [pow_add, pow_add, pow_mul] at hpow
  norm_num at hpow
  calc
    (-1 : ℝ) ^ hammingNorm X
        = ((-1 : ℝ) ^ hammingNorm X * (-1 : ℝ) ^ hammingNorm B) * (-1 : ℝ) ^ hammingNorm B := by
          rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]
          norm_num
    _ = (-1 : ℝ) ^ hammingDist X B * (-1 : ℝ) ^ hammingNorm B := by rw [hpow]
    _ = (-1 : ℝ) ^ hammingNorm B * (-1 : ℝ) ^ hammingDist X B := mul_comm _ _

private def cubeEquivFinset (d : ℕ) : (Fin d → Fin 2) ≃ Finset (Fin d) where
  toFun X := Finset.univ.filter fun i ↦ X i = 1
  invFun S := fun i ↦ if i ∈ S then 1 else 0
  left_inv X := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hfin2 : ∀ a : Fin 2, (if a = 1 then (1 : Fin 2) else 0) = a :=
      fun a ↦ by fin_cases a <;> decide
    exact congrArg Fin.val (hfin2 (X i))
  right_inv S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ S <;> simp [hi]

private lemma card_filter_hammingNorm_eq (d j : ℕ) :
    (Finset.univ.filter fun Z : Fin d → Fin 2 ↦ hammingNorm Z = j).card = d.choose j := by
  have hcard :
      (Finset.univ.filter fun Z : Fin d → Fin 2 ↦ hammingNorm Z = j).card =
        ((Finset.univ : Finset (Fin d)).powersetCard j).card := by
    refine Finset.card_equiv (cubeEquivFinset d) fun Z ↦ ?_
    simp [cubeEquivFinset, hammingNorm_eq_card_filter_eq_one]
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact payoff of an antipodal response `cubeCompl B` against `B` under
`parityEvenDist (2 * m + 1)`:
`1 / 2 + 2⁻¹ ^ (2 * m + 1) * (-1) ^ (hammingNorm B + m + 1) * ((2 * m).choose m)`. -/
theorem cubePayoff₁_parityEvenDist_compl (m : ℕ) (B : Fin (2 * m + 1) → Fin 2) :
    cubePayoff₁ (parityEvenDist (2 * m + 1)) (cubeCompl B) B =
      1 / 2 + (2 : ℝ)⁻¹ ^ (2 * m + 1) * (-1 : ℝ) ^ (hammingNorm B + m + 1) *
        ((2 * m).choose m : ℝ) := by
  let d : ℕ := 2 * m + 1
  have htie_empty : cubeVoronoiTie (cubeCompl B) B = ∅ := by
    ext X
    simp only [mem_cubeVoronoiTie, hammingDist_cubeCompl_right, Finset.notMem_empty, iff_false]
    have hle : hammingDist X B ≤ d := by
      simpa [d, Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := B)
    dsimp [d] at hle ⊢
    omega
  have hcell_mem : ∀ X : Fin d → Fin 2,
      X ∈ cubeVoronoiCell (cubeCompl B) B ↔ m + 1 ≤ hammingDist X B := by
    intro X
    rw [mem_cubeVoronoiCell, hammingDist_cubeCompl_right]
    have hle : hammingDist X B ≤ d := by
      simpa [d, Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := B)
    dsimp [d] at hle ⊢
    omega
  have hcell_compl : ∀ X : Fin d → Fin 2,
      cubeCompl X ∈ cubeVoronoiCell (cubeCompl B) B ↔ X ∉ cubeVoronoiCell (cubeCompl B) B := by
    intro X
    rw [hcell_mem, hcell_mem, hammingDist_cubeCompl_left]
    have hle : hammingDist X B ≤ d := by
      simpa [d, Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := B)
    dsimp [d] at hle ⊢
    omega
  have hcell_card_double :
      2 * ((cubeVoronoiCell (cubeCompl B) B).card : ℝ) = (2 : ℝ) ^ d := by
    have hdisj :
        Disjoint (cubeVoronoiCell (cubeCompl B) B)
          (Finset.univ.filter fun X ↦ X ∉ cubeVoronoiCell (cubeCompl B) B) := by
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact (Finset.mem_filter.mp h2).2 h1
    have hunion :
        cubeVoronoiCell (cubeCompl B) B ∪
            (Finset.univ.filter fun X ↦ X ∉ cubeVoronoiCell (cubeCompl B) B) =
          Finset.univ := by
      ext X
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (iff_true _).mpr (em _)
    have hcard_compl :
        (Finset.univ.filter fun X ↦ X ∉ cubeVoronoiCell (cubeCompl B) B).card =
          (cubeVoronoiCell (cubeCompl B) B).card := by
      refine Finset.card_equiv (cubeFlipEquiv Finset.univ) fun X ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cubeFlipEquiv_apply, cubeFlip_univ]
      exact (hcell_compl X).symm
    have hcard_univ : 2 * (cubeVoronoiCell (cubeCompl B) B).card = 2 ^ d := by
      have hsum := Finset.card_union_of_disjoint hdisj
      have hfin_card : (Finset.univ : Finset (Fin d → Fin 2)).card = 2 ^ d := by
        simp [Fintype.card_fin]
      rw [hunion, hfin_card, hcard_compl] at hsum
      omega
    exact_mod_cast hcard_univ
  have hpoint : ∀ X : Fin d → Fin 2,
      parityEvenDist d X = (2 : ℝ)⁻¹ ^ d * (1 + (-1 : ℝ) ^ hammingNorm X) := by
    intro X
    by_cases hX : Even (hammingNorm X)
    · rw [parityEvenDist_of_even hX, hX.neg_one_pow]
      have hd1 : 1 ≤ d := by dsimp [d]; omega
      have hd' : d = (d - 1) + 1 := (Nat.sub_add_cancel hd1).symm
      conv_rhs => rw [hd', pow_succ']
      ring
    · rw [parityEvenDist_of_odd (Nat.not_even_iff_odd.mp hX),
        (Nat.not_even_iff_odd.mp hX).neg_one_pow]
      ring
  let S_B : Finset (Fin d) := Finset.univ.filter fun i : Fin d ↦ B i = 1
  have hB0 : cubeFlip S_B B = 0 := by
    ext i
    by_cases hi : B i = 1
    · have hmem : i ∈ S_B := by simp [S_B, hi]
      simp [cubeFlip_apply, hmem, hi]
    · have hnot : i ∉ S_B := by simp [S_B, hi]
      have hfin2 : ∀ a : Fin 2, a ≠ 1 → a = 0 := fun a ha ↦ by fin_cases a <;> simp_all
      have h0 : B i = 0 := hfin2 (B i) hi
      simp [cubeFlip_apply, hnot, h0]
  let e : (Fin d → Fin 2) ≃ (Fin d → Fin 2) :=
    (cubeFlipEquiv S_B).trans (cubeFlipEquiv Finset.univ)
  have he_norm : ∀ X : Fin d → Fin 2, hammingNorm (e X) = d - hammingDist X B := by
    intro X
    have hdist : hammingNorm (cubeFlip S_B X) = hammingDist X B := by
      rw [← hammingDist_zero_right, ← hB0, hammingDist_cubeFlip]
    change hammingNorm (cubeFlip Finset.univ (cubeFlip S_B X)) = d - hammingDist X B
    rw [cubeFlip_univ, hammingNorm_cubeCompl, hdist]
  have he_mem : ∀ X : Fin d → Fin 2,
      e X ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 ↦ hammingNorm Z ≤ m) ↔
        X ∈ cubeVoronoiCell (cubeCompl B) B := by
    intro X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_norm, hcell_mem]
    have hle : hammingDist X B ≤ d := by
      simpa [d, Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := B)
    dsimp [d] at hle ⊢
    omega
  have hsum_neg :
      ∑ X ∈ cubeVoronoiCell (cubeCompl B) B, (-1 : ℝ) ^ hammingDist X B =
        - ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 ↦ hammingNorm Z ≤ m),
            (-1 : ℝ) ^ hammingNorm Z := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_equiv e (fun X ↦ (he_mem X).symm) fun X _ ↦ ?_
    have hdist_le : hammingDist X B ≤ d := by
      simpa [d, Fintype.card_fin] using hammingDist_le_card_fintype (x := X) (y := B)
    have hpow : (-1 : ℝ) ^ hammingDist X B * (-1 : ℝ) ^ hammingNorm (e X) = -1 := by
      rw [he_norm X, ← pow_add, Nat.add_sub_of_le hdist_le]
      change (-1 : ℝ) ^ (2 * m + 1) = -1
      rw [pow_add, pow_mul]
      norm_num
    have hsq : (-1 : ℝ) ^ hammingNorm (e X) * (-1 : ℝ) ^ hammingNorm (e X) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    calc
      (-1 : ℝ) ^ hammingDist X B
          = ((-1 : ℝ) ^ hammingDist X B * (-1 : ℝ) ^ hammingNorm (e X)) *
              (-1 : ℝ) ^ hammingNorm (e X) := by rw [mul_assoc, hsq, mul_one]
      _ = - (-1 : ℝ) ^ hammingNorm (e X) := by rw [hpow]; ring
  have hsum_range :
      ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 ↦ hammingNorm Z ≤ m),
          (-1 : ℝ) ^ hammingNorm Z =
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (d.choose j : ℝ) := by
    have hpart :
        (Finset.univ.filter fun Z : Fin d → Fin 2 ↦ hammingNorm Z ≤ m) =
          (Finset.range (m + 1)).biUnion
            (fun j ↦ Finset.univ.filter fun Z : Fin d → Fin 2 ↦ hammingNorm Z = j) := by
      ext Z
      simp
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc
        ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 ↦ hammingNorm Z = j),
            (-1 : ℝ) ^ hammingNorm Z
            = ∑ Z ∈ Finset.univ.filter (fun Z : Fin d → Fin 2 ↦ hammingNorm Z = j),
                (-1 : ℝ) ^ j := by
              refine Finset.sum_congr rfl fun Z hZ ↦ ?_
              rw [(Finset.mem_filter.mp hZ).2]
        _ = (d.choose j : ℝ) * (-1 : ℝ) ^ j := by
              rw [Finset.sum_const, card_filter_hammingNorm_eq, nsmul_eq_mul]
        _ = (-1 : ℝ) ^ j * (d.choose j : ℝ) := mul_comm _ _
    · intro a _ b _ hab
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro Z ha hb
      exact hab (by rw [← (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
  have halt := sum_neg_one_pow_mul_choose (d := d) (by dsimp [d]; omega) m
  have hd_sub : d - 1 = 2 * m := rfl
  rw [hd_sub] at halt
  have hhalf : (2 : ℝ)⁻¹ ^ d * ((cubeVoronoiCell (cubeCompl B) B).card : ℝ) = 1 / 2 := by
    have hdiv : ((cubeVoronoiCell (cubeCompl B) B).card : ℝ) = (2 : ℝ) ^ d / 2 := by
      linarith [hcell_card_double]
    rw [hdiv]
    have hpow : (2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d / 2) = ((2 : ℝ)⁻¹ ^ d * (2 : ℝ) ^ d) / 2 := by ring
      _ = 1 / 2 := by rw [hpow]
  have hsign :
      -((-1 : ℝ) ^ hammingNorm B * ((-1 : ℝ) ^ m * ((2 * m).choose m : ℝ))) =
        (-1 : ℝ) ^ (hammingNorm B + m + 1) * ((2 * m).choose m : ℝ) := by
    rw [pow_add, pow_add, pow_one]
    ring
  rw [cubePayoff₁_def, htie_empty, Finset.sum_empty, mul_zero, add_zero]
  calc
    ∑ X ∈ cubeVoronoiCell (cubeCompl B) B, parityEvenDist d X
        = ∑ X ∈ cubeVoronoiCell (cubeCompl B) B,
            ((2 : ℝ)⁻¹ ^ d * (1 + (-1 : ℝ) ^ hammingNorm X)) := by
          refine Finset.sum_congr rfl fun X _ ↦ hpoint X
    _ = (2 : ℝ)⁻¹ ^ d * ∑ X ∈ cubeVoronoiCell (cubeCompl B) B,
          (1 + (-1 : ℝ) ^ hammingNorm X) := by
          rw [Finset.mul_sum]
    _ = (2 : ℝ)⁻¹ ^ d * ((cubeVoronoiCell (cubeCompl B) B).card : ℝ) +
          (2 : ℝ)⁻¹ ^ d *
            ∑ X ∈ cubeVoronoiCell (cubeCompl B) B, (-1 : ℝ) ^ hammingNorm X := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_add]
    _ = 1 / 2 + (2 : ℝ)⁻¹ ^ d *
          ((-1 : ℝ) ^ hammingNorm B *
            ∑ X ∈ cubeVoronoiCell (cubeCompl B) B, (-1 : ℝ) ^ hammingDist X B) := by
          rw [hhalf]
          congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ ↦ neg_one_pow_hammingNorm X B
    _ = 1 / 2 + (2 : ℝ)⁻¹ ^ d *
          (-((-1 : ℝ) ^ hammingNorm B * ((-1 : ℝ) ^ m * ((2 * m).choose m : ℝ)))) := by
          rw [hsum_neg, hsum_range, halt]
          ring
    _ = 1 / 2 + (2 : ℝ)⁻¹ ^ (2 * m + 1) * (-1 : ℝ) ^ (hammingNorm B + m + 1) *
          ((2 * m).choose m : ℝ) := by
          rw [hsign]
          dsimp [d]
          ring

private lemma half_lt_cubePayoff₁_parityEvenDist_compl_iff {m : ℕ}
    (B : Fin (2 * m + 1) → Fin 2) :
    1 / 2 < cubePayoff₁ (parityEvenDist (2 * m + 1)) (cubeCompl B) B ↔
      Even (hammingNorm B + m + 1) := by
  rw [cubePayoff₁_parityEvenDist_compl m B, lt_add_iff_pos_right]
  have hpos_coeff : 0 < (2 : ℝ)⁻¹ ^ (2 * m + 1) * ((2 * m).choose m : ℝ) := by
    have hch : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
    positivity
  have hrew :
      (2 : ℝ)⁻¹ ^ (2 * m + 1) * (-1 : ℝ) ^ (hammingNorm B + m + 1) * ((2 * m).choose m : ℝ) =
        ((2 : ℝ)⁻¹ ^ (2 * m + 1) * ((2 * m).choose m : ℝ)) *
          (-1 : ℝ) ^ (hammingNorm B + m + 1) := by ring
  rw [hrew, mul_pos_iff_of_pos_left hpos_coeff]
  by_cases hev : Even (hammingNorm B + m + 1)
  · simp [hev.neg_one_pow, hev]
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
    exact iff_of_false (by norm_num) hev

private lemma half_lt_cubePayoff₁_parityEvenDist_compl_cast {d m : ℕ} (hd : d = 2 * m + 1)
    (B : Fin d → Fin 2) :
    1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl B) B ↔
      Even (hammingNorm B + m + 1) := by
  subst hd
  exact half_lt_cubePayoff₁_parityEvenDist_compl_iff B

/-- When `d % 4 = 3`, the antipodal response `cubeCompl B` strictly improves on `1 / 2` under
`parityEvenDist d` if and only if `hammingNorm B` is even. -/
theorem half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3)
    (B : Fin d → Fin 2) :
    1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl B) B ↔ Even (hammingNorm B) := by
  let k : ℕ := d / 4
  let m : ℕ := 2 * k + 1
  have hm : d = 2 * m + 1 := by dsimp [m, k]; omega
  rw [half_lt_cubePayoff₁_parityEvenDist_compl_cast hm B]
  have hm1 : m + 1 = 2 * (k + 1) := by dsimp [m]; omega
  rw [add_assoc, hm1, Nat.even_add]
  simp

/-- When `d % 4 = 1`, the antipodal response `cubeCompl B` strictly improves on `1 / 2` under
`parityEvenDist d` if and only if `hammingNorm B` is odd. -/
theorem half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_one {d : ℕ} (hd : d % 4 = 1)
    (B : Fin d → Fin 2) :
    1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl B) B ↔ Odd (hammingNorm B) := by
  let k : ℕ := d / 4
  let m : ℕ := 2 * k
  have hm : d = 2 * m + 1 := by dsimp [m, k]; omega
  rw [half_lt_cubePayoff₁_parityEvenDist_compl_cast hm B]
  rw [add_assoc, Nat.even_add, Nat.even_add_one]
  have hm_even : Even m := ⟨k, by dsimp [m]; omega⟩
  simp [hm_even, Nat.not_even_iff_odd]

private lemma isCubeEquilibrium_parityEvenDist_iff_of_odd {d : ℕ}
    {P : (Fin d → Fin 2) → Prop}
    (hP : ∀ X : Fin d → Fin 2, 1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl X) X ↔ ¬ P X)
    (hcompl : ∀ X : Fin d → Fin 2, P (cubeCompl X) ↔ ¬ P X)
    (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (parityEvenDist d) A B ↔ P A ∧ P B := by
  have hμ := isProbDist_parityEvenDist d
  constructor
  · intro hEq
    have hhalf := cubePayoff₁_eq_one_half_of_isCubeEquilibrium hμ hEq
    refine ⟨?_, ?_⟩
    · by_contra hA
      have hgt : 1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl A) A := (hP A).mpr hA
      have hle : cubePayoff₁ (parityEvenDist d) (cubeCompl A) A ≤
          cubePayoff₁ (parityEvenDist d) B A :=
        (isCubeEquilibrium_iff_forall_le.mp hEq).2 (cubeCompl A)
      have hswap : cubePayoff₁ (parityEvenDist d) B A = 1 / 2 := by
        linarith [cubePayoff₁_add_cubePayoff₂ hμ A B, cubePayoff₂_eq_swap (parityEvenDist d) A B]
      linarith
    · by_contra hB
      have hgt : 1 / 2 < cubePayoff₁ (parityEvenDist d) (cubeCompl B) B := (hP B).mpr hB
      have hle : cubePayoff₁ (parityEvenDist d) (cubeCompl B) B ≤
          cubePayoff₁ (parityEvenDist d) A B :=
        hEq.1 (cubeCompl B)
      linarith
  · rintro ⟨hA, hB⟩
    have hne : A ≠ cubeCompl B := by
      intro h
      rw [h, hcompl B] at hA
      exact hA hB
    have hmain₁ : cubePayoff₁ (parityEvenDist d) A B = 1 / 2 :=
      cubePayoff₁_parityEvenDist_of_ne_compl hne
    have hmain₂ : cubePayoff₂ (parityEvenDist d) A B = 1 / 2 :=
      cubePayoff₂_parityEvenDist_of_ne_compl hne
    rw [isCubeEquilibrium_iff]
    refine ⟨fun A' ↦ ?_, fun B' ↦ ?_⟩
    · rw [hmain₁]
      by_cases hA' : A' = cubeCompl B
      · rw [hA']
        exact not_lt.mp (fun hlt ↦ ((hP B).mp hlt) hB)
      · rw [cubePayoff₁_parityEvenDist_of_ne_compl hA']
    · rw [hmain₂, cubePayoff₂_eq_swap]
      by_cases hB' : B' = cubeCompl A
      · rw [hB']
        exact not_lt.mp (fun hlt ↦ ((hP A).mp hlt) hA)
      · rw [cubePayoff₁_parityEvenDist_of_ne_compl hB']

/-- For `d % 4 = 3`, a pair `(A, B)` is an equilibrium under `parityEvenDist d` if and only if
both `hammingNorm A` and `hammingNorm B` are odd. -/
theorem isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_three {d : ℕ} (hd : d % 4 = 3)
    (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (parityEvenDist d) A B ↔ Odd (hammingNorm A) ∧ Odd (hammingNorm B) := by
  have hd_odd : Odd d := ⟨2 * (d / 4) + 1, by omega⟩
  refine isCubeEquilibrium_parityEvenDist_iff_of_odd
    (fun X ↦ by
      rw [half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_three hd X,
        Nat.not_odd_iff_even])
    (fun X ↦ ?_) A B
  rw [hammingNorm_cubeCompl]
  have hle : hammingNorm X ≤ d := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  rcases hd_odd with ⟨t, ht⟩
  rcases Nat.even_or_odd (hammingNorm X) with hx | hx
  · have hodd : Odd (d - hammingNorm X) := by
      obtain ⟨s, hs⟩ := hx
      refine ⟨t - s, by omega⟩
    exact iff_of_true hodd (Nat.not_odd_iff_even.mpr hx)
  · have hnot : ¬ Odd (d - hammingNorm X) := by
      rw [Nat.not_odd_iff_even]
      obtain ⟨s, hs⟩ := hx
      refine ⟨t - s, by omega⟩
    exact iff_of_false hnot (by simp [hx])

/-- For `d % 4 = 1`, a pair `(A, B)` is an equilibrium under `parityEvenDist d` if and only if
both `hammingNorm A` and `hammingNorm B` are even. -/
theorem isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one {d : ℕ} (hd : d % 4 = 1)
    (A B : Fin d → Fin 2) :
    IsCubeEquilibrium (parityEvenDist d) A B ↔ Even (hammingNorm A) ∧ Even (hammingNorm B) := by
  have hd_odd : Odd d := ⟨2 * (d / 4), by omega⟩
  refine isCubeEquilibrium_parityEvenDist_iff_of_odd
    (fun X ↦ by
      rw [half_lt_cubePayoff₁_parityEvenDist_compl_iff_mod_four_eq_one hd X,
        Nat.not_even_iff_odd])
    (fun X ↦ ?_) A B
  rw [hammingNorm_cubeCompl]
  have hle : hammingNorm X ≤ d := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  rcases hd_odd with ⟨t, ht⟩
  rcases Nat.even_or_odd (hammingNorm X) with hx | hx
  · have hnot : ¬ Even (d - hammingNorm X) := by
      rw [Nat.not_even_iff_odd]
      obtain ⟨s, hs⟩ := hx
      refine ⟨t - s, by omega⟩
    exact iff_of_false hnot (by simp [hx])
  · have hev : Even (d - hammingNorm X) := by
      obtain ⟨s, hs⟩ := hx
      refine ⟨t - s, by omega⟩
    exact iff_of_true hev (Nat.not_even_iff_odd.mpr hx)

/-- For `d = 1`, the unique equilibrium under `parityEvenDist 1` is `(0, 0)`. -/
theorem isCubeEquilibrium_parityEvenDist_one_iff (A B : Fin 1 → Fin 2) :
    IsCubeEquilibrium (parityEvenDist 1) A B ↔ A = 0 ∧ B = 0 := by
  rw [isCubeEquilibrium_parityEvenDist_iff_mod_four_eq_one (d := 1) rfl A B]
  have h0 : ∀ X : Fin 1 → Fin 2, Even (hammingNorm X) ↔ X = 0 := by
    intro X
    have hnorm : hammingNorm X = if X 0 = 0 then 0 else 1 := by
      rw [hammingNorm, Finset.card_filter, Fin.sum_univ_one]
      have hfin2 : ∀ a : Fin 2, (if a ≠ 0 then 1 else 0) = if a = 0 then 0 else 1 :=
        fun a ↦ by fin_cases a <;> decide
      exact hfin2 (X 0)
    have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by fin_cases a <;> simp
    rcases hfin2 (X 0) with hx0 | hx1
    · have hX : X = 0 := funext fun i ↦ by fin_cases i; exact hx0
      simp [hX]
    · have hX : X ≠ 0 := fun h ↦ by
        have := congrFun h 0
        rw [hx1] at this
        contradiction
      simp [hnorm, hx1, hX]
  rw [h0 A, h0 B]

end ParityEvenDistribution

section BalancedNoEquilibria

/-- Layer weight function $w(k)$ for the balanced $5$-dimensional distribution on $Q_5$ having no
equilibria for $0 < \varepsilon < 3 / 5$, parametrized by $\varepsilon \in \mathbb{R}$. -/
noncomputable def balancedNoEquilibWeight (ε : ℝ) : ℕ → ℝ
  | 0 => (1 / 16 : ℝ) * (1 - ε) + (3 / 8 : ℝ) * ε
  | 2 => (1 / 16 : ℝ) * (1 - ε)
  | 4 => (1 / 16 : ℝ) * (1 - ε) + (1 / 8 : ℝ) * ε
  | _ => 0

/-- Definitional expansion of `balancedNoEquilibWeight` at `0`. -/
@[simp, grind =]
theorem balancedNoEquilibWeight_zero (ε : ℝ) :
    balancedNoEquilibWeight ε 0 = (1 / 16 : ℝ) * (1 - ε) + (3 / 8 : ℝ) * ε :=
  rfl

/-- Definitional expansion of `balancedNoEquilibWeight` at `2`. -/
@[simp, grind =]
theorem balancedNoEquilibWeight_two (ε : ℝ) :
    balancedNoEquilibWeight ε 2 = (1 / 16 : ℝ) * (1 - ε) :=
  rfl

/-- Definitional expansion of `balancedNoEquilibWeight` at `4`. -/
@[simp, grind =]
theorem balancedNoEquilibWeight_four (ε : ℝ) :
    balancedNoEquilibWeight ε 4 = (1 / 16 : ℝ) * (1 - ε) + (1 / 8 : ℝ) * ε :=
  rfl

/-- `balancedNoEquilibWeight ε k` vanishes whenever `k ∉ ({0, 2, 4} : Set ℕ)`. -/
theorem balancedNoEquilibWeight_eq_zero {ε : ℝ} {k : ℕ} (hk0 : k ≠ 0) (hk2 : k ≠ 2)
    (hk4 : k ≠ 4) : balancedNoEquilibWeight ε k = 0 := by
  rcases k with _ | _ | _ | _ | _ | n
  · exact absurd rfl hk0
  · rfl
  · exact absurd rfl hk2
  · rfl
  · exact absurd rfl hk4
  · rfl

/-- Pointwise evaluation of `balancedNoEquilibWeight`. -/
theorem balancedNoEquilibWeight_apply (ε : ℝ) (k : ℕ) :
    balancedNoEquilibWeight ε k =
      if k = 0 then (1 / 16 : ℝ) * (1 - ε) + (3 / 8 : ℝ) * ε
      else if k = 2 then (1 / 16 : ℝ) * (1 - ε)
      else if k = 4 then (1 / 16 : ℝ) * (1 - ε) + (1 / 8 : ℝ) * ε
      else 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk2 : k = 2
    · subst hk2; simp
    · by_cases hk4 : k = 4
      · subst hk4; simp
      · simp [balancedNoEquilibWeight_eq_zero hk0 hk2 hk4, hk0, hk2, hk4]

/-- Definitional expansion of `balancedNoEquilibWeight`. -/
theorem balancedNoEquilibWeight_def (ε : ℝ) :
    balancedNoEquilibWeight ε = fun k ↦
      if k = 0 then (1 / 16 : ℝ) * (1 - ε) + (3 / 8 : ℝ) * ε
      else if k = 2 then (1 / 16 : ℝ) * (1 - ε)
      else if k = 4 then (1 / 16 : ℝ) * (1 - ε) + (1 / 8 : ℝ) * ε
      else 0 :=
  funext (balancedNoEquilibWeight_apply ε)

/-- The balanced $5$-dimensional distribution `balancedNoEquilibDist ε` assigning weight
`balancedNoEquilibWeight ε (hammingNorm X)` to each vertex $X \in Q_5$. -/
noncomputable def balancedNoEquilibDist (ε : ℝ) : (Fin 5 → Fin 2) → ℝ :=
  fun X ↦ balancedNoEquilibWeight ε (hammingNorm X)

/-- Definitional expansion of `balancedNoEquilibDist`. -/
theorem balancedNoEquilibDist_def (ε : ℝ) :
    balancedNoEquilibDist ε = fun X ↦ balancedNoEquilibWeight ε (hammingNorm X) :=
  rfl

/-- Evaluation of `balancedNoEquilibDist`. -/
@[simp, grind =]
theorem balancedNoEquilibDist_apply (ε : ℝ) (X : Fin 5 → Fin 2) :
    balancedNoEquilibDist ε X = balancedNoEquilibWeight ε (hammingNorm X) :=
  rfl

/-- `balancedNoEquilibDist ε` is invariant under coordinate permutations. -/
@[simp]
theorem balancedNoEquilibDist_comp_cubePerm (ε : ℝ) (σ : Equiv.Perm (Fin 5)) :
    balancedNoEquilibDist ε ∘ cubePerm σ = balancedNoEquilibDist ε := by
  ext X
  simp [hammingNorm_cubePerm]

private lemma sum_balancedNoEquilibDist_eq (ε : ℝ) (S : Finset (Fin 5 → Fin 2)) :
    ∑ X ∈ S, balancedNoEquilibDist ε X =
      ((S.filter fun X ↦ hammingNorm X = 0).card : ℝ) * balancedNoEquilibWeight ε 0 +
        ((S.filter fun X ↦ hammingNorm X = 2).card : ℝ) * balancedNoEquilibWeight ε 2 +
        ((S.filter fun X ↦ hammingNorm X = 4).card : ℝ) * balancedNoEquilibWeight ε 4 := by
  let S0 := S.filter fun X ↦ hammingNorm X = 0
  let S2 := S.filter fun X ↦ hammingNorm X = 2
  let S4 := S.filter fun X ↦ hammingNorm X = 4
  let S02 := S0 ∪ S2
  let S024 := S02 ∪ S4
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro X h0 h2
    have e0 := (Finset.mem_filter.mp h0).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hd024 : Disjoint S02 S4 := by
    rw [Finset.disjoint_left]
    intro X h02 h4
    have e4 := (Finset.mem_filter.mp h4).2
    rcases Finset.mem_union.mp h02 with h0 | h2
    · have e0 := (Finset.mem_filter.mp h0).2; omega
    · have e2 := (Finset.mem_filter.mp h2).2; omega
  have hdrest : Disjoint S024 (S \ S024) := disjoint_sdiff_self_right
  have hunion : S024 ∪ (S \ S024) = S := by
    refine Finset.union_sdiff_of_subset ?_
    intro X hX
    rcases Finset.mem_union.mp hX with h02 | h4
    · rcases Finset.mem_union.mp h02 with h0 | h2
      · exact (Finset.mem_filter.mp h0).1
      · exact (Finset.mem_filter.mp h2).1
    · exact (Finset.mem_filter.mp h4).1
  have hzero : ∑ X ∈ S \ S024, balancedNoEquilibDist ε X = 0 := by
    refine Finset.sum_eq_zero fun X hX ↦ ?_
    rw [Finset.mem_sdiff] at hX
    have hnot : X ∉ S024 := hX.2
    have h0 : hammingNorm X ≠ 0 := fun h ↦ hnot (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hX.1, h⟩)))
    have h2 : hammingNorm X ≠ 2 := fun h ↦ hnot (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hX.1, h⟩)))
    have h4 : hammingNorm X ≠ 4 := fun h ↦ hnot (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hX.1, h⟩))
    exact balancedNoEquilibWeight_eq_zero h0 h2 h4
  have hsum0 : ∑ X ∈ S0, balancedNoEquilibDist ε X =
      (S0.card : ℝ) * balancedNoEquilibWeight ε 0 := by
    calc
      ∑ X ∈ S0, balancedNoEquilibDist ε X
          = ∑ _X ∈ S0, balancedNoEquilibWeight ε 0 :=
            Finset.sum_congr rfl fun X hX ↦ by simp [(Finset.mem_filter.mp hX).2]
      _ = (S0.card : ℝ) * balancedNoEquilibWeight ε 0 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ X ∈ S2, balancedNoEquilibDist ε X =
      (S2.card : ℝ) * balancedNoEquilibWeight ε 2 := by
    calc
      ∑ X ∈ S2, balancedNoEquilibDist ε X
          = ∑ _X ∈ S2, balancedNoEquilibWeight ε 2 :=
            Finset.sum_congr rfl fun X hX ↦ by simp [(Finset.mem_filter.mp hX).2]
      _ = (S2.card : ℝ) * balancedNoEquilibWeight ε 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsum4 : ∑ X ∈ S4, balancedNoEquilibDist ε X =
      (S4.card : ℝ) * balancedNoEquilibWeight ε 4 := by
    calc
      ∑ X ∈ S4, balancedNoEquilibDist ε X
          = ∑ _X ∈ S4, balancedNoEquilibWeight ε 4 :=
            Finset.sum_congr rfl fun X hX ↦ by simp [(Finset.mem_filter.mp hX).2]
      _ = (S4.card : ℝ) * balancedNoEquilibWeight ε 4 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ∑ X ∈ S, balancedNoEquilibDist ε X
        = ∑ X ∈ S024 ∪ (S \ S024), balancedNoEquilibDist ε X := by rw [hunion]
    _ = (∑ X ∈ S024, balancedNoEquilibDist ε X) +
          ∑ X ∈ S \ S024, balancedNoEquilibDist ε X := Finset.sum_union hdrest
    _ = (∑ X ∈ S0 ∪ S2, balancedNoEquilibDist ε X) +
          ∑ X ∈ S4, balancedNoEquilibDist ε X := by
          rw [hzero, add_zero]
          exact Finset.sum_union hd024
    _ = (S0.card : ℝ) * balancedNoEquilibWeight ε 0 +
          (S2.card : ℝ) * balancedNoEquilibWeight ε 2 +
          (S4.card : ℝ) * balancedNoEquilibWeight ε 4 := by
          rw [Finset.sum_union hd02, hsum0, hsum2, hsum4]

private lemma cubePayoff₁_balancedNoEquilibDist_eq (ε : ℝ) (A B : Fin 5 → Fin 2) :
    cubePayoff₁ (balancedNoEquilibDist ε) A B =
      (((cubeVoronoiCell A B).filter fun X ↦ hammingNorm X = 0).card : ℝ) *
          balancedNoEquilibWeight ε 0 +
        (((cubeVoronoiCell A B).filter fun X ↦ hammingNorm X = 2).card : ℝ) *
          balancedNoEquilibWeight ε 2 +
        (((cubeVoronoiCell A B).filter fun X ↦ hammingNorm X = 4).card : ℝ) *
          balancedNoEquilibWeight ε 4 +
        (1 / 2 : ℝ) *
          ((((cubeVoronoiTie A B).filter fun X ↦ hammingNorm X = 0).card : ℝ) *
              balancedNoEquilibWeight ε 0 +
            (((cubeVoronoiTie A B).filter fun X ↦ hammingNorm X = 2).card : ℝ) *
              balancedNoEquilibWeight ε 2 +
            (((cubeVoronoiTie A B).filter fun X ↦ hammingNorm X = 4).card : ℝ) *
              balancedNoEquilibWeight ε 4) := by
  rw [cubePayoff₁_def, sum_balancedNoEquilibDist_eq, sum_balancedNoEquilibDist_eq]

/-- For `0 ≤ ε ≤ 1`, `balancedNoEquilibDist ε` is a finite probability distribution on $Q_5$. -/
theorem isProbDist_balancedNoEquilibDist {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ProbabilityTheory.IsProbDist (balancedNoEquilibDist ε) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ ?_, ?_⟩
  · rw [balancedNoEquilibDist_apply]
    by_cases hk0 : hammingNorm X = 0
    · rw [hk0, balancedNoEquilibWeight_zero]; linarith
    · by_cases hk2 : hammingNorm X = 2
      · rw [hk2, balancedNoEquilibWeight_two]; linarith
      · by_cases hk4 : hammingNorm X = 4
        · rw [hk4, balancedNoEquilibWeight_four]; linarith
        · exact le_of_eq (balancedNoEquilibWeight_eq_zero hk0 hk2 hk4).symm
  · rw [sum_balancedNoEquilibDist_eq]
    have hcard0 : ((Finset.univ : Finset (Fin 5 → Fin 2)).filter
        fun X ↦ hammingNorm X = 0).card = 1 := by
      rw [card_filter_hammingNorm_eq]; decide
    have hcard2 : ((Finset.univ : Finset (Fin 5 → Fin 2)).filter
        fun X ↦ hammingNorm X = 2).card = 10 := by
      rw [card_filter_hammingNorm_eq]; decide
    have hcard4 : ((Finset.univ : Finset (Fin 5 → Fin 2)).filter
        fun X ↦ hammingNorm X = 4).card = 5 := by
      rw [card_filter_hammingNorm_eq]; decide
    rw [hcard0, hcard2, hcard4]
    simp only [balancedNoEquilibWeight_zero, balancedNoEquilibWeight_two,
      balancedNoEquilibWeight_four]
    ring

/-- Every coordinate marginal zero weight of `balancedNoEquilibDist ε` equals `1 / 2`. -/
theorem marginalZeroWeight_balancedNoEquilibDist (ε : ℝ) (i : Fin 5) :
    marginalZeroWeight (balancedNoEquilibDist ε) i = 1 / 2 := by
  have hperm := marginalZeroWeight_comp_cubePerm (balancedNoEquilibDist ε) (Equiv.swap 0 i) i
  rw [balancedNoEquilibDist_comp_cubePerm, Equiv.swap_inv, Equiv.swap_apply_right] at hperm
  rw [hperm, marginalZeroWeight_def, sum_balancedNoEquilibDist_eq]
  have h0 : (((Finset.univ.filter fun X : Fin 5 → Fin 2 ↦ X 0 = 0).filter
      fun X ↦ hammingNorm X = 0).card) = 1 := by decide
  have h2 : (((Finset.univ.filter fun X : Fin 5 → Fin 2 ↦ X 0 = 0).filter
      fun X ↦ hammingNorm X = 2).card) = 6 := by decide
  have h4 : (((Finset.univ.filter fun X : Fin 5 → Fin 2 ↦ X 0 = 0).filter
      fun X ↦ hammingNorm X = 4).card) = 1 := by decide
  rw [h0, h2, h4]
  simp only [balancedNoEquilibWeight_zero, balancedNoEquilibWeight_two,
    balancedNoEquilibWeight_four]
  ring

private lemma balancedNoEquilibDist_payoff_eq_of_cubePerm {ε : ℝ} {X Y X₀ Y₀ : Fin 5 → Fin 2}
    (σ : Equiv.Perm (Fin 5)) (hX : cubePerm σ X = X₀) (hY : cubePerm σ Y = Y₀) :
    cubePayoff₁ (balancedNoEquilibDist ε) X Y =
      cubePayoff₁ (balancedNoEquilibDist ε) X₀ Y₀ := by
  calc
    cubePayoff₁ (balancedNoEquilibDist ε) X Y
        = cubePayoff₁ (balancedNoEquilibDist ε ∘ cubePerm σ) X Y := by
          rw [balancedNoEquilibDist_comp_cubePerm]
    _ = cubePayoff₁ (balancedNoEquilibDist ε) (cubePerm σ X) (cubePerm σ Y) :=
          cubePayoff₁_comp_cubePerm _ σ X Y
    _ = cubePayoff₁ (balancedNoEquilibDist ε) X₀ Y₀ := by rw [hX, hY]

private lemma cubeCompl_cubePerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (X : Fin d → Fin 2) :
    cubeCompl (cubePerm σ X) = cubePerm σ (cubeCompl X) :=
  rfl

private lemma exists_cubePerm_eq_of_hammingNorm_eq {d : ℕ} {X X₀ : Fin d → Fin 2}
    (h : hammingNorm X = hammingNorm X₀) :
    ∃ σ : Equiv.Perm (Fin d), cubePerm σ X = X₀ := by
  obtain ⟨σ₁, hσ₁⟩ := exists_cubePerm_eq_cubePrefix X
  obtain ⟨σ₂, hσ₂⟩ := exists_cubePerm_eq_cubePrefix X₀
  refine ⟨σ₁ * σ₂⁻¹, ?_⟩
  rw [cubePerm_mul, hσ₁, h, ← hσ₂, cubePerm_inv_cubePerm]

private lemma cubePayoff₁_balancedNoEquilibDist_eval (ε : ℝ) {A B : Fin 5 → Fin 2}
    (c0 c2 c4 t0 t2 t4 : ℕ)
    (hc0 : ((cubeVoronoiCell A B).filter fun V ↦ hammingNorm V = 0).card = c0)
    (hc2 : ((cubeVoronoiCell A B).filter fun V ↦ hammingNorm V = 2).card = c2)
    (hc4 : ((cubeVoronoiCell A B).filter fun V ↦ hammingNorm V = 4).card = c4)
    (ht0 : ((cubeVoronoiTie A B).filter fun V ↦ hammingNorm V = 0).card = t0)
    (ht2 : ((cubeVoronoiTie A B).filter fun V ↦ hammingNorm V = 2).card = t2)
    (ht4 : ((cubeVoronoiTie A B).filter fun V ↦ hammingNorm V = 4).card = t4) :
    cubePayoff₁ (balancedNoEquilibDist ε) A B =
      ((c0 : ℝ) + (t0 : ℝ) / 2) * ((1 / 16 : ℝ) * (1 - ε) + (3 / 8 : ℝ) * ε) +
        ((c2 : ℝ) + (t2 : ℝ) / 2) * ((1 / 16 : ℝ) * (1 - ε)) +
        ((c4 : ℝ) + (t4 : ℝ) / 2) * ((1 / 16 : ℝ) * (1 - ε) + (1 / 8 : ℝ) * ε) := by
  rw [cubePayoff₁_balancedNoEquilibDist_eq, hc0, hc2, hc4, ht0, ht2, ht4]
  simp only [balancedNoEquilibWeight_zero, balancedNoEquilibWeight_two,
    balancedNoEquilibWeight_four]
  ring

/-- Exact payoff for `0` against `![1, 1, 1, 1, 0]` under `balancedNoEquilibDist ε`:
`1 / 2 - ε / 8`. -/
theorem cubePayoff₁_balancedNoEquilibDist_zero (ε : ℝ) :
    cubePayoff₁ (balancedNoEquilibDist ε) (0 : Fin 5 → Fin 2) ![1, 1, 1, 1, 0] =
      1 / 2 - ε / 8 := by
  rw [cubePayoff₁_balancedNoEquilibDist_eval ε 1 4 0 0 6 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- Exact payoff for `|X| = 0` against `![1, 1, 1, 1, 0]` under `balancedNoEquilibDist ε`:
`1 / 2 - ε / 8`. -/
theorem cubePayoff₁_balancedNoEquilibDist_norm_zero (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 0) :
    cubePayoff₁ (balancedNoEquilibDist ε) X ![1, 1, 1, 1, 0] = 1 / 2 - ε / 8 := by
  rw [hammingNorm_eq_zero.mp hX, cubePayoff₁_balancedNoEquilibDist_zero]

/-- Exact payoff for `|X| = 1` against its antipode under `balancedNoEquilibDist ε`:
`(5 + ε) / 16`. -/
theorem cubePayoff₁_balancedNoEquilibDist_norm_one (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 1) :
    cubePayoff₁ (balancedNoEquilibDist ε) X (cubeCompl X) = (5 + ε) / 16 := by
  have hcanon : hammingNorm (![1, 0, 0, 0, 0] : Fin 5 → Fin 2) = 1 := by decide
  obtain ⟨σ, hσ⟩ := exists_cubePerm_eq_of_hammingNorm_eq (hX.trans hcanon.symm)
  have hσc : cubePerm σ (cubeCompl X) = cubeCompl ![1, 0, 0, 0, 0] := by
    rw [← cubeCompl_cubePerm, hσ]
  rw [balancedNoEquilibDist_payoff_eq_of_cubePerm σ hσ hσc,
    cubePayoff₁_balancedNoEquilibDist_eval ε 1 4 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- Exact payoff for `|X| = 2` against `cubeOne 5` under `balancedNoEquilibDist ε`:
`1 / 2 - ε / 8` (correcting the source's `7 / 16 - ε / 16`). -/
theorem cubePayoff₁_balancedNoEquilibDist_norm_two (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 2) :
    cubePayoff₁ (balancedNoEquilibDist ε) X (cubeOne 5) = 1 / 2 - ε / 8 := by
  have hcanon : hammingNorm (![1, 1, 0, 0, 0] : Fin 5 → Fin 2) = 2 := by decide
  obtain ⟨σ, hσ⟩ := exists_cubePerm_eq_of_hammingNorm_eq (hX.trans hcanon.symm)
  have hσone : cubePerm σ (cubeOne 5) = cubeOne 5 := rfl
  rw [balancedNoEquilibDist_payoff_eq_of_cubePerm σ hσ hσone,
    cubePayoff₁_balancedNoEquilibDist_eval ε 1 7 0 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- Exact payoff for `|X| = 3` against its antipode under `balancedNoEquilibDist ε`:
`(5 - ε) / 16`. -/
theorem cubePayoff₁_balancedNoEquilibDist_norm_three (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 3) :
    cubePayoff₁ (balancedNoEquilibDist ε) X (cubeCompl X) = (5 - ε) / 16 := by
  have hcanon : hammingNorm (![1, 1, 1, 0, 0] : Fin 5 → Fin 2) = 3 := by decide
  obtain ⟨σ, hσ⟩ := exists_cubePerm_eq_of_hammingNorm_eq (hX.trans hcanon.symm)
  have hσc : cubePerm σ (cubeCompl X) = cubeCompl ![1, 1, 1, 0, 0] := by
    rw [← cubeCompl_cubePerm, hσ]
  rw [balancedNoEquilibDist_payoff_eq_of_cubePerm σ hσ hσc,
    cubePayoff₁_balancedNoEquilibDist_eval ε 0 3 2 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- Exact payoff for `![0, 1, 1, 1, 1]` against `![1, 1, 1, 0, 0]` under
`balancedNoEquilibDist ε`: `1 / 2 - ε / 8` (correcting the source's omitted `ε`). -/
theorem cubePayoff₁_balancedNoEquilibDist_four_canonical (ε : ℝ) :
    cubePayoff₁ (balancedNoEquilibDist ε) ![0, 1, 1, 1, 1] ![1, 1, 1, 0, 0] =
      1 / 2 - ε / 8 := by
  rw [cubePayoff₁_balancedNoEquilibDist_eval ε 0 5 3 0 0 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- For every `X : Fin 5 → Fin 2` with `hammingNorm X = 4`, there exists `Y : Fin 5 → Fin 2`
such that `cubePayoff₁ (balancedNoEquilibDist ε) X Y = 1 / 2 - ε / 8`. -/
theorem exists_cubePayoff₁_balancedNoEquilibDist_norm_four (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 4) :
    ∃ Y : Fin 5 → Fin 2, cubePayoff₁ (balancedNoEquilibDist ε) X Y = 1 / 2 - ε / 8 := by
  have hcanon : hammingNorm (![0, 1, 1, 1, 1] : Fin 5 → Fin 2) = 4 := by decide
  obtain ⟨σ, hσ⟩ := exists_cubePerm_eq_of_hammingNorm_eq (hX.trans hcanon.symm)
  refine ⟨cubePerm σ⁻¹ ![1, 1, 1, 0, 0], ?_⟩
  rw [balancedNoEquilibDist_payoff_eq_of_cubePerm σ hσ (cubePerm_cubePerm_inv σ _)]
  exact cubePayoff₁_balancedNoEquilibDist_four_canonical ε

/-- Exact payoff for `|X| = 5` (`cubeOne 5`) against its antipode (`0`) under
`balancedNoEquilibDist ε`: `(5 + 5 * ε) / 16`. -/
theorem cubePayoff₁_balancedNoEquilibDist_norm_five (ε : ℝ) {X : Fin 5 → Fin 2}
    (hX : hammingNorm X = 5) :
    cubePayoff₁ (balancedNoEquilibDist ε) X (cubeCompl X) = (5 + 5 * ε) / 16 := by
  have hXone : X = cubeOne 5 := by
    ext i
    by_contra hne
    have hX1 : X i ≠ 1 := fun h1 ↦ hne (congrArg Fin.val (h1.trans (cubeOne_apply 5 i).symm))
    have hlt : hammingNorm X < 5 := by
      rw [hammingNorm_eq_card_filter_eq_one]
      have hsub : (Finset.univ.filter fun j : Fin 5 ↦ X j = 1) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ hX1 ?_⟩
        have hi : i ∈ Finset.univ.filter fun j : Fin 5 ↦ X j = 1 := by
          rw [heq]
          exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      exact lt_of_lt_of_le (Finset.card_lt_card hsub) (by simp)
    omega
  rw [hXone, cubeCompl_cubeOne,
    cubePayoff₁_balancedNoEquilibDist_eval ε 0 0 5 0 0 0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

/-- For `0 < ε < 3 / 5`, every odd-weight vertex `X ∈ Q_5` receives payoff strictly less than
`1 / 2` against its antipode `cubeCompl X` under `balancedNoEquilibDist ε`. -/
theorem cubePayoff₁_balancedNoEquilibDist_compl_lt_half_of_odd {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 3 / 5) {X : Fin 5 → Fin 2} (hX : Odd (hammingNorm X)) :
    cubePayoff₁ (balancedNoEquilibDist ε) X (cubeCompl X) < 1 / 2 := by
  have hle : hammingNorm X ≤ 5 := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  interval_cases hnorm : hammingNorm X
  · exact absurd hX (by decide)
  · rw [cubePayoff₁_balancedNoEquilibDist_norm_one ε hnorm]; linarith
  · exact absurd hX (by decide)
  · rw [cubePayoff₁_balancedNoEquilibDist_norm_three ε hnorm]; linarith
  · exact absurd hX (by decide)
  · rw [cubePayoff₁_balancedNoEquilibDist_norm_five ε hnorm]; linarith

/-- For `0 < ε < 3 / 5`, every vertex `X ∈ Q_5` admits a counter-position `Y ∈ Q_5` giving
Player 1 payoff strictly less than `1 / 2` under `balancedNoEquilibDist ε`. -/
theorem exists_cubePayoff₁_lt_half_balancedNoEquilibDist {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 5)
    (X : Fin 5 → Fin 2) :
    ∃ Y : Fin 5 → Fin 2, cubePayoff₁ (balancedNoEquilibDist ε) X Y < 1 / 2 := by
  have hle : hammingNorm X ≤ 5 := by
    simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)
  interval_cases hnorm : hammingNorm X
  · refine ⟨![1, 1, 1, 1, 0], ?_⟩
    rw [cubePayoff₁_balancedNoEquilibDist_norm_zero ε hnorm]
    linarith
  · exact ⟨cubeCompl X, cubePayoff₁_balancedNoEquilibDist_compl_lt_half_of_odd h0 h1
      (by rw [hnorm]; decide)⟩
  · refine ⟨cubeOne 5, ?_⟩
    rw [cubePayoff₁_balancedNoEquilibDist_norm_two ε hnorm]
    linarith
  · exact ⟨cubeCompl X, cubePayoff₁_balancedNoEquilibDist_compl_lt_half_of_odd h0 h1
      (by rw [hnorm]; decide)⟩
  · obtain ⟨Y, hY⟩ := exists_cubePayoff₁_balancedNoEquilibDist_norm_four ε hnorm
    refine ⟨Y, ?_⟩
    linarith
  · exact ⟨cubeCompl X, cubePayoff₁_balancedNoEquilibDist_compl_lt_half_of_odd h0 h1
      (by rw [hnorm]; decide)⟩

/-- For `0 < ε < 3 / 5`, `balancedNoEquilibDist ε` has no equilibria on $Q_5$. -/
theorem not_exists_isCubeEquilibrium_balancedNoEquilibDist {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 3 / 5) :
    ¬ ∃ A B : Fin 5 → Fin 2, IsCubeEquilibrium (balancedNoEquilibDist ε) A B := by
  rintro ⟨A, B, hEq⟩
  have hμ := isProbDist_balancedNoEquilibDist h0.le (by linarith)
  have hhalf := cubePayoff₁_eq_one_half_of_isCubeEquilibrium hμ hEq
  obtain ⟨Y, hY⟩ := exists_cubePayoff₁_lt_half_balancedNoEquilibDist h0 h1 B
  have hsum := cubePayoff₁_add_cubePayoff₂ hμ B Y
  rw [cubePayoff₂_eq_swap] at hsum
  have hbest := hEq.1 Y
  linarith

/-- There exists a balanced probability distribution on $Q_5$ (`w_i^0 = 1 / 2` for every
coordinate `i`) that admits no pure equilibrium. -/
theorem exists_balanced_no_isCubeEquilibrium :
    ∃ μ : (Fin 5 → Fin 2) → ℝ,
      ProbabilityTheory.IsProbDist μ ∧
        (∀ i : Fin 5, marginalZeroWeight μ i = 1 / 2) ∧
        ¬ ∃ A B : Fin 5 → Fin 2, IsCubeEquilibrium μ A B :=
  ⟨balancedNoEquilibDist (1 / 4),
    isProbDist_balancedNoEquilibDist (by norm_num) (by norm_num),
    marginalZeroWeight_balancedNoEquilibDist (1 / 4),
    not_exists_isCubeEquilibrium_balancedNoEquilibDist (by norm_num) (by norm_num)⟩

end BalancedNoEquilibria

end Papers.arxiv_2406_18466
