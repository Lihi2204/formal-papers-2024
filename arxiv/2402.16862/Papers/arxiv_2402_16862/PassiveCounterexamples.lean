module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Apurva Dhingra, Ankur A. Kulkarni,
"Revisiting Common Randomness, No-signaling and Information Structure in Decentralized Control",
arXiv:2402.16862 (v1), https://arxiv.org/abs/2402.16862v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2402_16862/README.md.
-/

public import Papers.arxiv_2402_16862.Posterior

import Mathlib.Analysis.Convex.Combination

/-!
# Passive Common Randomness Counterexamples and CHSH Inequality

This module formalizes Section 3.1 ("Anantharam and Borkar's conjecture and counterexample") and
Section 7 ("Appendix") of Dhingra and Kulkarni, *Revisiting Common Randomness, No-signaling and
Information Structure in Decentralized Control* (`arXiv:2402.16862v1`), proved under standard Lean
axioms. (The Section 3.1.1 binary no-signaling polytope geometry and Figure 1 are formalized in
`Papers.arxiv_2402_16862.NoSignalingPolytope`.)

We formalize:
- **Anantharam–Borkar passive common randomness conjecture** (`AnantharamBorkarPassiveConjecture`):
  whether every no-signaling bipartite strategy is a local strategy ($\mathscr{NS} \subseteq
  \mathscr{L}$).
- **Anantharam–Borkar ternary counterexample** (`anantharamBorkarStrategy` with uniform binary
  prior `uniformBinaryPrior`): a $3 \times 3$ action strategy under binary observations that lies
  in $\mathscr{NS} \setminus \mathscr{L}$, refuting the conjecture on `Fin 2` observations and
  `Fin 3` actions.
- **Binary counterexample and CHSH inequality** (`binaryCounterexampleStrategy`,
  `binaryCorrelation`, `chshValue`): a binary-action, binary-observation strategy in
  $\mathscr{NS} \setminus \mathscr{L}$ violating the CHSH bound `chshValue P ≤ 2` satisfied by all
  local strategies (`2 + 2 / 3 > 2`), refuting the conjecture even on `Fin 2`.

## Main declarations
- `Papers.arxiv_2402_16862.AnantharamBorkarPassiveConjecture`,
  `Papers.arxiv_2402_16862.anantharamBorkarPassiveConjecture_iff_subset`,
  `Papers.arxiv_2402_16862.anantharamBorkarPassiveConjecture_iff_eq`.
- `Papers.arxiv_2402_16862.uniformBinaryPrior`,
  `Papers.arxiv_2402_16862.isObservationPrior_uniformBinaryPrior`,
  `Papers.arxiv_2402_16862.isStrictlyPositivePrior_uniformBinaryPrior`.
- `Papers.arxiv_2402_16862.anantharamBorkarSupport`,
  `Papers.arxiv_2402_16862.anantharamBorkarStrategy`,
  `Papers.arxiv_2402_16862.isNoSignalingStrategy_anantharamBorkarStrategy`,
  `Papers.arxiv_2402_16862.not_isLocalStrategy_anantharamBorkarStrategy`,
  `Papers.arxiv_2402_16862.anantharamBorkarStrategy_mem_noSignaling_diff_local`,
  `Papers.arxiv_2402_16862.not_anantharamBorkarPassiveConjecture_fin2_fin3`.
- `Papers.arxiv_2402_16862.binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.isNoSignalingStrategy_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.paritySign`, `Papers.arxiv_2402_16862.binaryCorrelation`,
  `Papers.arxiv_2402_16862.chshValue`,
  `Papers.arxiv_2402_16862.chshValue_le_two_of_isBehaviouralStrategy`,
  `Papers.arxiv_2402_16862.chshValue_le_two_of_isLocalStrategy`,
  `Papers.arxiv_2402_16862.chshValue_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.not_isLocalStrategy_binaryCounterexampleStrategy`,
  `Papers.arxiv_2402_16862.binaryCounterexampleStrategy_mem_noSignaling_diff_local`,
  `Papers.arxiv_2402_16862.not_anantharamBorkarPassiveConjecture_fin2`.

## Source correspondence
In `Section3n4_version2.tex` (Section 3.1, lines 1–123) and
`proof_ccex3.tex` (Section 7 Appendix, lines 1–65) of
`arXiv:2402.16862v1`:
- Section 3.1, Conjecture 3.1: `AnantharamBorkarPassiveConjecture`,
  `anantharamBorkarPassiveConjecture_iff_subset`, `anantharamBorkarPassiveConjecture_iff_eq`.
- Section 3.1, Example 3.1: `uniformBinaryPrior`,
  `anantharamBorkarSupport`, `anantharamBorkarStrategy`,
  `isBipartiteStrategy_anantharamBorkarStrategy`, `marginalX_anantharamBorkarStrategy`,
  `marginalY_anantharamBorkarStrategy`, `isNoSignalingStrategy_anantharamBorkarStrategy`,
  `not_isLocalStrategy_anantharamBorkarStrategy`,
  `anantharamBorkarStrategy_mem_noSignaling_diff_local`,
  `not_anantharamBorkarPassiveConjecture_fin2_fin3`.
- Section 3.1, Example 3.2:
  `binaryCounterexampleStrategy`, `isBipartiteStrategy_binaryCounterexampleStrategy`,
  `marginalX_binaryCounterexampleStrategy`, `marginalY_binaryCounterexampleStrategy_one`,
  `marginalY_binaryCounterexampleStrategy_zero_one`,
  `marginalY_binaryCounterexampleStrategy_zero_zero`,
  `marginalY_binaryCounterexampleStrategy_pos`,
  `isNoSignalingStrategy_binaryCounterexampleStrategy`.
- Section 7, Appendix (`\label{sec: appendix}`,
  Lemma 7.1 & Lemma 7.2): `paritySign`, `binaryCorrelation`, `chshValue`,
  `chshValue_le_two_of_isBehaviouralStrategy`, `chshValue_le_two_of_isLocalStrategy`,
  `binaryCorrelation_binaryCounterexampleStrategy_zero_zero`,
  `binaryCorrelation_binaryCounterexampleStrategy_one_zero`,
  `binaryCorrelation_binaryCounterexampleStrategy_one_one`,
  `binaryCorrelation_binaryCounterexampleStrategy_zero_one`,
  `chshValue_binaryCounterexampleStrategy`, `two_lt_chshValue_binaryCounterexampleStrategy`,
  `not_isLocalStrategy_binaryCounterexampleStrategy`,
  `binaryCounterexampleStrategy_mem_noSignaling_diff_local`,
  `not_anantharamBorkarPassiveConjecture_fin2`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_16862

open scoped BigOperators
open Set

private lemma fin2_eq_zero_or_one (z : Fin 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> simp

/-! ### Section 3.1: Anantharam and Borkar's Conjecture -/

/-- The conjecture of Anantharam and Borkar asserting that every no-signaling bipartite strategy on
`(A, B, X, Y)` is a local strategy achievable via passive common randomness. -/
def AnantharamBorkarPassiveConjecture (A B X Y : Type*) [Fintype X] [Fintype Y] : Prop :=
  ∀ P : BipartiteStrategy A B X Y, IsNoSignalingStrategy P → IsLocalStrategy P

/-- Definitional unfolding of `AnantharamBorkarPassiveConjecture`. -/
lemma anantharamBorkarPassiveConjecture_def (A B X Y : Type*) [Fintype X] [Fintype Y] :
    AnantharamBorkarPassiveConjecture A B X Y =
      (∀ P : BipartiteStrategy A B X Y, IsNoSignalingStrategy P → IsLocalStrategy P) := by rfl

/-- Characterization of `AnantharamBorkarPassiveConjecture`. -/
@[simp, grind =]
theorem anantharamBorkarPassiveConjecture_iff (A B X Y : Type*) [Fintype X] [Fintype Y] :
    AnantharamBorkarPassiveConjecture A B X Y ↔
      ∀ P : BipartiteStrategy A B X Y, IsNoSignalingStrategy P → IsLocalStrategy P := by
  rfl

/-- `AnantharamBorkarPassiveConjecture A B X Y` holds if and only if
`NoSignalingStrategies A B X Y ⊆ LocalStrategies A B X Y`. -/
theorem anantharamBorkarPassiveConjecture_iff_subset (A B X Y : Type*) [Fintype X] [Fintype Y] :
    AnantharamBorkarPassiveConjecture A B X Y ↔
      NoSignalingStrategies A B X Y ⊆ LocalStrategies A B X Y := by
  simp [Set.subset_def]

/-- `AnantharamBorkarPassiveConjecture A B X Y` holds if and only if the local and no-signaling
strategy sets coincide (`LocalStrategies A B X Y = NoSignalingStrategies A B X Y`). -/
theorem anantharamBorkarPassiveConjecture_iff_eq (A B X Y : Type*) [Fintype X] [Fintype Y] :
    AnantharamBorkarPassiveConjecture A B X Y ↔
      LocalStrategies A B X Y = NoSignalingStrategies A B X Y := by
  rw [anantharamBorkarPassiveConjecture_iff_subset, Set.Subset.antisymm_iff,
    and_iff_right (localStrategies_subset_noSignalingStrategies A B X Y)]

/-! ### Section 3.1: Anantharam–Borkar Counterexample on Binary Observations and Ternary Actions -/

/-- The uniform observation prior $P(a, b) = 1 / 4$ on `Fin 2 × Fin 2`. -/
def uniformBinaryPrior : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 4

/-- Definitional unfolding of `uniformBinaryPrior`. -/
lemma uniformBinaryPrior_def : uniformBinaryPrior = fun (_ _ : Fin 2) ↦ (1 / 4 : ℝ) := by rfl

/-- Pointwise evaluation of `uniformBinaryPrior`. -/
@[simp, grind =]
theorem uniformBinaryPrior_apply (a b : Fin 2) : uniformBinaryPrior a b = 1 / 4 := by rfl

/-- `uniformBinaryPrior` is a valid observation prior. -/
theorem isObservationPrior_uniformBinaryPrior : IsObservationPrior uniformBinaryPrior := by
  refine isObservationPrior_iff.mpr ⟨fun _ _ ↦ by norm_num, ?_⟩
  simp
  norm_num

/-- `uniformBinaryPrior` is a strictly positive observation prior. -/
theorem isStrictlyPositivePrior_uniformBinaryPrior :
    IsStrictlyPositivePrior uniformBinaryPrior :=
  isStrictlyPositivePrior_iff.mpr ⟨isObservationPrior_uniformBinaryPrior, fun _ _ ↦ by norm_num⟩

/-- Support indicator of the Anantharam–Borkar counterexample strategy on `Fin 2 × Fin 2`
observations and `Fin 3 × Fin 3` actions. -/
def anantharamBorkarSupport (a b : Fin 2) (x y : Fin 3) : Bool :=
  if a == 1 then
    if b == 1 then x == y
    else (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 2 && y == 2)
  else
    if b == 1 then (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 0)
    else (x == 0 && y == 2) || (x == 1 && y == 1) || (x == 2 && y == 0)

/-- Definitional unfolding of `anantharamBorkarSupport`. -/
lemma anantharamBorkarSupport_def :
    anantharamBorkarSupport = fun a b x y ↦
      if a == 1 then
        if b == 1 then x == y
        else (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 2 && y == 2)
      else
        if b == 1 then (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 0)
        else (x == 0 && y == 2) || (x == 1 && y == 1) || (x == 2 && y == 0) := by rfl

/-- Evaluation of `anantharamBorkarSupport`. -/
@[simp, grind =]
theorem anantharamBorkarSupport_apply (a b : Fin 2) (x y : Fin 3) :
    anantharamBorkarSupport a b x y =
      if a == 1 then
        if b == 1 then x == y
        else (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 2 && y == 2)
      else
        if b == 1 then (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 0)
        else (x == 0 && y == 2) || (x == 1 && y == 1) || (x == 2 && y == 0) := by rfl

/-- The Anantharam–Borkar counterexample strategy `BipartiteStrategy (Fin 2) (Fin 2) (Fin 3)
(Fin 3)`, assigning `1 / 3` on `anantharamBorkarSupport` and `0` elsewhere. -/
def anantharamBorkarStrategy : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3) :=
  fun a b x y ↦ if anantharamBorkarSupport a b x y then 1 / 3 else 0

/-- Definitional unfolding of `anantharamBorkarStrategy`. -/
lemma anantharamBorkarStrategy_def :
    anantharamBorkarStrategy =
      fun a b x y ↦ if anantharamBorkarSupport a b x y then (1 / 3 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `anantharamBorkarStrategy`. -/
@[simp, grind =]
theorem anantharamBorkarStrategy_apply (a b : Fin 2) (x y : Fin 3) :
    anantharamBorkarStrategy a b x y = if anantharamBorkarSupport a b x y then 1 / 3 else 0 := by
  rfl

/-- Every first-agent conditional marginal of `anantharamBorkarStrategy` equals `1 / 3`. -/
theorem marginalX_anantharamBorkarStrategy (a b : Fin 2) (x : Fin 3) :
    marginalX anantharamBorkarStrategy a b x = 1 / 3 := by
  rw [marginalX_apply]
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp

/-- Every second-agent conditional marginal of `anantharamBorkarStrategy` equals `1 / 3`. -/
theorem marginalY_anantharamBorkarStrategy (a b : Fin 2) (y : Fin 3) :
    marginalY anantharamBorkarStrategy a b y = 1 / 3 := by
  rw [marginalY_apply]
  fin_cases a <;> fin_cases b <;> fin_cases y <;> simp

/-- `anantharamBorkarStrategy` is a valid bipartite strategy. -/
theorem isBipartiteStrategy_anantharamBorkarStrategy :
    IsBipartiteStrategy anantharamBorkarStrategy := by
  refine isBipartiteStrategy_iff.mpr ⟨fun a b x y ↦ ?_, fun a b ↦ ?_⟩
  · simp only [anantharamBorkarStrategy_apply]
    split_ifs <;> norm_num
  · rw [Finset.sum_congr rfl fun x _ ↦ (marginalX_apply _ a b x).symm]
    simp_rw [marginalX_anantharamBorkarStrategy]
    rw [Fin.sum_univ_three]
    norm_num

/-- `anantharamBorkarStrategy` satisfies the no-signaling conditions. -/
theorem isNoSignalingStrategy_anantharamBorkarStrategy :
    IsNoSignalingStrategy anantharamBorkarStrategy := by
  refine isNoSignalingStrategy_iff.mpr ⟨isBipartiteStrategy_anantharamBorkarStrategy,
    fun a b b' x ↦ ?_, fun a a' b y ↦ ?_⟩
  · rw [marginalX_anantharamBorkarStrategy, marginalX_anantharamBorkarStrategy]
  · rw [marginalY_anantharamBorkarStrategy, marginalY_anantharamBorkarStrategy]

/-- Linear support functional summing the entries of a ternary-action bipartite strategy over the
support `anantharamBorkarSupport`. -/
def anantharamBorkarSupportSum (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)) : ℝ :=
  ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 3, ∑ y : Fin 3,
    if anantharamBorkarSupport a b x y then P a b x y else 0

/-- Definitional unfolding of `anantharamBorkarSupportSum`. -/
lemma anantharamBorkarSupportSum_def
    (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :
    anantharamBorkarSupportSum P =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 3, ∑ y : Fin 3,
        if anantharamBorkarSupport a b x y then P a b x y else 0 := by rfl

/-- Evaluation of `anantharamBorkarSupportSum`. -/
@[simp, grind =]
theorem anantharamBorkarSupportSum_apply
    (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :
    anantharamBorkarSupportSum P =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ x : Fin 3, ∑ y : Fin 3,
        if anantharamBorkarSupport a b x y then P a b x y else 0 := by rfl

private lemma anantharamBorkarSupport_quad_le_three_nat (x₀ x₁ y₀ y₁ : Fin 3) :
    (if anantharamBorkarSupport 0 0 x₀ y₀ then 1 else 0) +
      (if anantharamBorkarSupport 0 1 x₀ y₁ then 1 else 0) +
      (if anantharamBorkarSupport 1 0 x₁ y₀ then 1 else 0) +
      (if anantharamBorkarSupport 1 1 x₁ y₁ then 1 else 0) ≤ 3 := by
  have h : ∀ x₀ x₁ y₀ y₁ : Fin 3,
      (if anantharamBorkarSupport 0 0 x₀ y₀ then 1 else 0) +
        (if anantharamBorkarSupport 0 1 x₀ y₁ then 1 else 0) +
        (if anantharamBorkarSupport 1 0 x₁ y₀ then 1 else 0) +
        (if anantharamBorkarSupport 1 1 x₁ y₁ then 1 else 0) ≤ 3 := by
    decide
  exact h x₀ x₁ y₀ y₁

private lemma anantharamBorkarSupport_quad_le_three (x₀ x₁ y₀ y₁ : Fin 3) :
    (if anantharamBorkarSupport 0 0 x₀ y₀ then (1 : ℝ) else 0) +
      (if anantharamBorkarSupport 0 1 x₀ y₁ then 1 else 0) +
      (if anantharamBorkarSupport 1 0 x₁ y₀ then 1 else 0) +
      (if anantharamBorkarSupport 1 1 x₁ y₁ then 1 else 0) ≤ 3 := by
  have h : (((if anantharamBorkarSupport 0 0 x₀ y₀ then 1 else 0) +
      (if anantharamBorkarSupport 0 1 x₀ y₁ then 1 else 0) +
      (if anantharamBorkarSupport 1 0 x₁ y₀ then 1 else 0) +
      (if anantharamBorkarSupport 1 1 x₁ y₁ then 1 else 0) : ℕ) : ℝ) ≤ (3 : ℕ) :=
    Nat.cast_le.mpr (anantharamBorkarSupport_quad_le_three_nat x₀ x₁ y₀ y₁)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at h
  exact h

private lemma mul_sum_eq_one_right {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∑ i : ι, f i = 1)
    (c : ℝ) : (∑ i : ι, c * f i) = c := by
  rw [← Finset.mul_sum, hf, mul_one]

private lemma sum_fin3_collapse_13 {f₀ f₁ g₀ g₁ : Fin 3 → ℝ}
    (hf₁ : ∑ x : Fin 3, f₁ x = 1) (hg₁ : ∑ y : Fin 3, g₁ y = 1) (u : Fin 3 → Fin 3 → ℝ) :
    (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
      f₀ x₀ * f₁ x₁ * g₀ y₀ * g₁ y₁ * u x₀ y₀) =
      ∑ x₀ : Fin 3, ∑ y₀ : Fin 3, f₀ x₀ * g₀ y₀ * u x₀ y₀ := by
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
  calc
    (∑ x₁ : Fin 3, ∑ y₁ : Fin 3, f₀ x₀ * f₁ x₁ * g₀ y₀ * g₁ y₁ * u x₀ y₀)
        = ∑ x₁ : Fin 3, ∑ y₁ : Fin 3, (f₀ x₀ * g₀ y₀ * u x₀ y₀ * f₁ x₁) * g₁ y₁ :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x₁ : Fin 3, (f₀ x₀ * g₀ y₀ * u x₀ y₀) * f₁ x₁ :=
          Finset.sum_congr rfl fun _ _ ↦ mul_sum_eq_one_right _ hg₁ _
    _ = f₀ x₀ * g₀ y₀ * u x₀ y₀ := mul_sum_eq_one_right _ hf₁ _

private lemma sum_fin3_collapse_12 {f₀ f₁ g₀ g₁ : Fin 3 → ℝ}
    (hf₁ : ∑ x : Fin 3, f₁ x = 1) (hg₀ : ∑ y : Fin 3, g₀ y = 1) (u : Fin 3 → Fin 3 → ℝ) :
    (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
      f₀ x₀ * f₁ x₁ * g₀ y₀ * g₁ y₁ * u x₀ y₁) =
      ∑ x₀ : Fin 3, ∑ y₁ : Fin 3, f₀ x₀ * g₁ y₁ * u x₀ y₁ := by
  have hswap : ∀ x₀ x₁ : Fin 3,
      (∑ y₀ : Fin 3, ∑ y₁ : Fin 3, f₀ x₀ * f₁ x₁ * g₀ y₀ * g₁ y₁ * u x₀ y₁) =
        ∑ y₁ : Fin 3, ∑ y₀ : Fin 3, f₀ x₀ * f₁ x₁ * g₁ y₁ * g₀ y₀ * u x₀ y₁ := fun x₀ x₁ ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hswap]
  exact sum_fin3_collapse_13 hf₁ hg₀ u

private lemma anantharamBorkarSupportSum_le_three_of_behavioural
    {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)} (hP : IsBehaviouralStrategy P) :
    anantharamBorkarSupportSum P ≤ 3 := by
  rcases isBehaviouralStrategy_iff.mp hP with ⟨pX, pY, hpX, hpY, hfac⟩
  let w : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℝ :=
    fun a b x y ↦ if anantharamBorkarSupport a b x y then 1 else 0
  have hx0 := hpX.sum_eq_one 0
  have hx1 := hpX.sum_eq_one 1
  have hy0 := hpY.sum_eq_one 0
  have hy1 := hpY.sum_eq_one 1
  have hcollapse : ∀ (a b : Fin 2) (x y : Fin 3),
      pX a x * pY b y * w a b x y =
        if anantharamBorkarSupport a b x y then P a b x y else 0 := fun a b x y ↦ by
    rw [hfac]
    dsimp only [w]
    split_ifs <;> ring
  have ht00 :
      (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 0 0 x₀ y₀) =
        ∑ x₀ : Fin 3, ∑ y₀ : Fin 3,
          if anantharamBorkarSupport 0 0 x₀ y₀ then P 0 0 x₀ y₀ else 0 := by
    rw [sum_fin3_collapse_13 hx1 hy1]
    simp_rw [hcollapse]
  have ht01 :
      (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 0 1 x₀ y₁) =
        ∑ x₀ : Fin 3, ∑ y₁ : Fin 3,
          if anantharamBorkarSupport 0 1 x₀ y₁ then P 0 1 x₀ y₁ else 0 := by
    rw [sum_fin3_collapse_12 hx1 hy0]
    simp_rw [hcollapse]
  have ht10 :
      (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 1 0 x₁ y₀) =
        ∑ x₁ : Fin 3, ∑ y₀ : Fin 3,
          if anantharamBorkarSupport 1 0 x₁ y₀ then P 1 0 x₁ y₀ else 0 := by
    rw [Finset.sum_comm]
    have hmul : ∀ x₁ x₀ y₀ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 1 0 x₁ y₀ =
          pX 1 x₁ * pX 0 x₀ * pY 0 y₀ * pY 1 y₁ * w 1 0 x₁ y₀ := fun _ _ _ _ ↦ by ring
    simp_rw [hmul, sum_fin3_collapse_13 hx0 hy1, hcollapse]
  have ht11 :
      (∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 1 1 x₁ y₁) =
        ∑ x₁ : Fin 3, ∑ y₁ : Fin 3,
          if anantharamBorkarSupport 1 1 x₁ y₁ then P 1 1 x₁ y₁ else 0 := by
    rw [Finset.sum_comm]
    have hmul : ∀ x₁ x₀ y₀ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * w 1 1 x₁ y₁ =
          pX 1 x₁ * pX 0 x₀ * pY 0 y₀ * pY 1 y₁ * w 1 1 x₁ y₁ := fun _ _ _ _ ↦ by ring
    simp_rw [hmul, sum_fin3_collapse_12 hx0 hy0, hcollapse]
  have hsum_eq :
      anantharamBorkarSupportSum P =
        ∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
          pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ *
            (w 0 0 x₀ y₀ + w 0 1 x₀ y₁ + w 1 0 x₁ y₀ + w 1 1 x₁ y₁) := by
    rw [anantharamBorkarSupportSum_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.isValue]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [ht00, ht01, ht10, ht11]
    ring
  rw [hsum_eq]
  calc
    ∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
        pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ *
          (w 0 0 x₀ y₀ + w 0 1 x₀ y₁ + w 1 0 x₁ y₀ + w 1 1 x₁ y₁)
        ≤ ∑ x₀ : Fin 3, ∑ x₁ : Fin 3, ∑ y₀ : Fin 3, ∑ y₁ : Fin 3,
            pX 0 x₀ * pX 1 x₁ * pY 0 y₀ * pY 1 y₁ * 3 := by
          refine Finset.sum_le_sum fun x₀ _ ↦ Finset.sum_le_sum fun x₁ _ ↦
            Finset.sum_le_sum fun y₀ _ ↦ Finset.sum_le_sum fun y₁ _ ↦ ?_
          refine mul_le_mul_of_nonneg_left (anantharamBorkarSupport_quad_le_three x₀ x₁ y₀ y₁) ?_
          exact mul_nonneg (mul_nonneg (mul_nonneg (hpX.nonneg 0 x₀) (hpX.nonneg 1 x₁))
            (hpY.nonneg 0 y₀)) (hpY.nonneg 1 y₁)
    _ = 3 := by
          simp_rw [← Finset.sum_mul]
          simp_rw [← Finset.mul_sum, hy1, mul_one]
          simp_rw [← Finset.mul_sum, hy0, mul_one]
          simp_rw [← Finset.mul_sum, hx1, mul_one]
          rw [hx0, one_mul]

private lemma anantharamBorkarSupportSum_convexCombo {W : Type*} [Fintype W] (c : W → ℝ)
    (B : W → BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)) :
    anantharamBorkarSupportSum (∑ w : W, c w • B w) =
      ∑ w : W, c w * anantharamBorkarSupportSum (B w) := by
  simp only [anantharamBorkarSupportSum_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hite : ∀ (a b : Fin 2) (x y : Fin 3),
      (if anantharamBorkarSupport a b x y then ∑ w : W, c w * B w a b x y else 0) =
        ∑ w : W, c w * (if anantharamBorkarSupport a b x y then B w a b x y else 0) := by
    intro a b x y
    split_ifs <;> simp
  simp_rw [hite]
  have hsw1 : ∀ a b x, (∑ y : Fin 3, ∑ w : W, c w *
      (if anantharamBorkarSupport a b x y then B w a b x y else 0)) =
      ∑ w : W, ∑ y : Fin 3, c w *
        (if anantharamBorkarSupport a b x y then B w a b x y else 0) := fun _ _ _ ↦
    Finset.sum_comm
  have hsw2 : ∀ a b, (∑ x : Fin 3, ∑ w : W, ∑ y : Fin 3, c w *
      (if anantharamBorkarSupport a b x y then B w a b x y else 0)) =
      ∑ w : W, ∑ x : Fin 3, ∑ y : Fin 3, c w *
        (if anantharamBorkarSupport a b x y then B w a b x y else 0) := fun _ _ ↦
    Finset.sum_comm
  have hsw3 : ∀ a, (∑ b : Fin 2, ∑ w : W, ∑ x : Fin 3, ∑ y : Fin 3, c w *
      (if anantharamBorkarSupport a b x y then B w a b x y else 0)) =
      ∑ w : W, ∑ b : Fin 2, ∑ x : Fin 3, ∑ y : Fin 3, c w *
        (if anantharamBorkarSupport a b x y then B w a b x y else 0) := fun _ ↦
    Finset.sum_comm
  simp_rw [hsw1, hsw2, hsw3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [Finset.mul_sum]

private lemma anantharamBorkarSupportSum_le_three_of_local
    {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 3) (Fin 3)} (hP : IsLocalStrategy P) :
    anantharamBorkarSupportSum P ≤ 3 := by
  have hmem : P ∈ convexHull ℝ (BehaviouralStrategies (Fin 2) (Fin 2) (Fin 3) (Fin 3)) := by
    rw [← localStrategies_eq_convexHull_behaviouralStrategies]
    exact mem_localStrategies_iff.mpr hP
  rcases mem_convexHull_iff_exists_fintype.mp hmem with ⟨W, _, c, B, hc0, hc1, hB, rfl⟩
  rw [anantharamBorkarSupportSum_convexCombo]
  calc
    ∑ w : W, c w * anantharamBorkarSupportSum (B w)
        ≤ ∑ w : W, c w * 3 := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hc0 w)
          exact anantharamBorkarSupportSum_le_three_of_behavioural
            (mem_behaviouralStrategies_iff.mp (hB w))
    _ = 3 := by rw [← Finset.sum_mul, hc1, one_mul]

private lemma anantharamBorkarSupportSum_anantharamBorkarStrategy :
    anantharamBorkarSupportSum anantharamBorkarStrategy = 4 := by
  simp only [anantharamBorkarSupportSum_apply, anantharamBorkarStrategy_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue]
  norm_num [anantharamBorkarSupport]

/-- `anantharamBorkarStrategy` is not a local strategy (it cannot be generated with passive common
randomness). -/
theorem not_isLocalStrategy_anantharamBorkarStrategy :
    ¬ IsLocalStrategy anantharamBorkarStrategy := by
  intro hloc
  have hle := anantharamBorkarSupportSum_le_three_of_local hloc
  rw [anantharamBorkarSupportSum_anantharamBorkarStrategy] at hle
  linarith

/-- `anantharamBorkarStrategy` belongs to `NoSignalingStrategies \ LocalStrategies`. -/
theorem anantharamBorkarStrategy_mem_noSignaling_diff_local :
    anantharamBorkarStrategy ∈
      NoSignalingStrategies (Fin 2) (Fin 2) (Fin 3) (Fin 3) \
        LocalStrategies (Fin 2) (Fin 2) (Fin 3) (Fin 3) :=
  ⟨mem_noSignalingStrategies_iff.mpr isNoSignalingStrategy_anantharamBorkarStrategy,
    fun hL ↦ not_isLocalStrategy_anantharamBorkarStrategy (mem_localStrategies_iff.mp hL)⟩

/-- Anantharam and Borkar's conjecture is false for binary observations and ternary actions. -/
theorem not_anantharamBorkarPassiveConjecture_fin2_fin3 :
    ¬ AnantharamBorkarPassiveConjecture (Fin 2) (Fin 2) (Fin 3) (Fin 3) := by
  intro h
  exact not_isLocalStrategy_anantharamBorkarStrategy
    ((anantharamBorkarPassiveConjecture_iff _ _ _ _).mp h
      anantharamBorkarStrategy isNoSignalingStrategy_anantharamBorkarStrategy)

/-! ### Section 3.1 & Section 7 (Appendix): Binary Counterexample and CHSH Inequality -/

/-- Binary-observation, binary-action counterexample strategy in $\mathscr{NS} \setminus
\mathscr{L}$:
- for $b = 0$: $(0, 0) \mapsto 1/2$, $(0, 1) \mapsto 0$, $(1, 0) \mapsto 1/3$, $(1, 1) \mapsto 1/6$;
- for $(a, b) = (0, 1)$: $(0, 0) \mapsto 1/2$, $(0, 1) \mapsto 0$, $(1, 0) \mapsto 0$,
  $(1, 1) \mapsto 1/2$;
- for $(a, b) = (1, 1)$: $(0, 0) \mapsto 0$, $(0, 1) \mapsto 1/2$, $(1, 0) \mapsto 1/2$,
  $(1, 1) \mapsto 0$. -/
def binaryCounterexampleStrategy : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun a b x y ↦
    if b = 0 then
      if x = 0 then (if y = 0 then 1 / 2 else 0)
      else (if y = 0 then 1 / 3 else 1 / 6)
    else if a = 0 then
      if x = y then 1 / 2 else 0
    else
      if x = y then 0 else 1 / 2

/-- Definitional unfolding of `binaryCounterexampleStrategy`. -/
lemma binaryCounterexampleStrategy_def :
    binaryCounterexampleStrategy = fun a b x y ↦
      if b = 0 then
        if x = 0 then (if y = 0 then (1 / 2 : ℝ) else 0)
        else (if y = 0 then 1 / 3 else 1 / 6)
      else if a = 0 then
        if x = y then 1 / 2 else 0
      else
        if x = y then 0 else 1 / 2 := by rfl

/-- Pointwise evaluation of `binaryCounterexampleStrategy`. -/
@[simp, grind =]
theorem binaryCounterexampleStrategy_apply (a b x y : Fin 2) :
    binaryCounterexampleStrategy a b x y =
      if b = 0 then
        if x = 0 then (if y = 0 then 1 / 2 else 0)
        else (if y = 0 then 1 / 3 else 1 / 6)
      else if a = 0 then
        if x = y then 1 / 2 else 0
      else
        if x = y then 0 else 1 / 2 := by rfl

/-- `binaryCounterexampleStrategy` is a valid bipartite strategy. -/
theorem isBipartiteStrategy_binaryCounterexampleStrategy :
    IsBipartiteStrategy binaryCounterexampleStrategy := by
  refine isBipartiteStrategy_iff.mpr ⟨fun a b x y ↦ ?_, fun a b ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> norm_num
  · fin_cases a <;> fin_cases b
    all_goals simp
    all_goals norm_num

/-- Every first-agent conditional marginal of `binaryCounterexampleStrategy` equals `1 / 2`. -/
theorem marginalX_binaryCounterexampleStrategy (a b x : Fin 2) :
    marginalX binaryCounterexampleStrategy a b x = 1 / 2 := by
  rw [marginalX_apply]
  fin_cases a <;> fin_cases b <;> fin_cases x
  all_goals simp
  all_goals norm_num

/-- When $b = 1$, the second-agent conditional marginal of `binaryCounterexampleStrategy` is
`1 / 2` for every $a$ and $y$. -/
theorem marginalY_binaryCounterexampleStrategy_one (a y : Fin 2) :
    marginalY binaryCounterexampleStrategy a 1 y = 1 / 2 := by
  rw [marginalY_apply]
  fin_cases a <;> fin_cases y <;> simp

/-- When $b = 0$ and $y = 1$, the second-agent conditional marginal of
`binaryCounterexampleStrategy` is `1 / 6` for every $a$. -/
theorem marginalY_binaryCounterexampleStrategy_zero_one (a : Fin 2) :
    marginalY binaryCounterexampleStrategy a 0 1 = 1 / 6 := by
  rw [marginalY_apply]
  fin_cases a <;> simp

/-- When $b = 0$ and $y = 0$, the second-agent conditional marginal of
`binaryCounterexampleStrategy` is `5 / 6` for every $a$. -/
theorem marginalY_binaryCounterexampleStrategy_zero_zero (a : Fin 2) :
    marginalY binaryCounterexampleStrategy a 0 0 = 5 / 6 := by
  rw [marginalY_apply]
  fin_cases a <;> simp <;> norm_num

/-- Every second-agent conditional marginal of `binaryCounterexampleStrategy` is strictly
positive. -/
theorem marginalY_binaryCounterexampleStrategy_pos (a b y : Fin 2) :
    0 < marginalY binaryCounterexampleStrategy a b y := by
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · rcases fin2_eq_zero_or_one y with rfl | rfl
    · rw [marginalY_binaryCounterexampleStrategy_zero_zero]; norm_num
    · rw [marginalY_binaryCounterexampleStrategy_zero_one]; norm_num
  · rw [marginalY_binaryCounterexampleStrategy_one]; norm_num

/-- `binaryCounterexampleStrategy` satisfies the no-signaling conditions. -/
theorem isNoSignalingStrategy_binaryCounterexampleStrategy :
    IsNoSignalingStrategy binaryCounterexampleStrategy := by
  refine isNoSignalingStrategy_iff.mpr ⟨isBipartiteStrategy_binaryCounterexampleStrategy,
    fun a b b' x ↦ ?_, fun a a' b y ↦ ?_⟩
  · rw [marginalX_binaryCounterexampleStrategy, marginalX_binaryCounterexampleStrategy]
  · rcases fin2_eq_zero_or_one b with rfl | rfl
    · rcases fin2_eq_zero_or_one y with rfl | rfl
      · rw [marginalY_binaryCounterexampleStrategy_zero_zero,
          marginalY_binaryCounterexampleStrategy_zero_zero]
      · rw [marginalY_binaryCounterexampleStrategy_zero_one,
          marginalY_binaryCounterexampleStrategy_zero_one]
    · rw [marginalY_binaryCounterexampleStrategy_one,
        marginalY_binaryCounterexampleStrategy_one]

/-- Binary parity sign $(-1)^z \in \{-1, +1\}$ for $z \in \mathrm{Fin}\ 2$. -/
def paritySign (z : Fin 2) : ℝ := (-1 : ℝ) ^ (z : ℕ)

/-- Definitional unfolding of `paritySign`. -/
lemma paritySign_def (z : Fin 2) : paritySign z = (-1 : ℝ) ^ (z : ℕ) := by rfl

/-- Evaluation of `paritySign` at `0`. -/
@[simp, grind =]
theorem paritySign_zero : paritySign 0 = 1 := by simp [paritySign]

/-- Evaluation of `paritySign` at `1`. -/
@[simp, grind =]
theorem paritySign_one : paritySign 1 = -1 := by simp [paritySign]

/-- The parity sign has unit absolute value. -/
theorem abs_paritySign (z : Fin 2) : |paritySign z| = 1 := by
  fin_cases z <;> norm_num

/-- Expectation value $\langle (-1)^x (-1)^y \rangle_{a, b} =
\sum_{y, x} P(x, y \mid a, b) (-1)^x (-1)^y$ for a binary bipartite strategy. -/
def binaryCorrelation (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (a b : Fin 2) : ℝ :=
  ∑ y : Fin 2, ∑ x : Fin 2, P a b x y * paritySign x * paritySign y

/-- Definitional unfolding of `binaryCorrelation`. -/
lemma binaryCorrelation_def (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (a b : Fin 2) :
    binaryCorrelation P a b =
      ∑ y : Fin 2, ∑ x : Fin 2, P a b x y * paritySign x * paritySign y := by
  rfl

/-- Evaluation of `binaryCorrelation`. -/
@[simp, grind =]
theorem binaryCorrelation_apply (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2))
    (a b : Fin 2) :
    binaryCorrelation P a b =
      ∑ y : Fin 2, ∑ x : Fin 2, P a b x y * paritySign x * paritySign y := by
  rfl

/-- The CHSH correlation combination
$\langle (-1)^x (-1)^y \rangle_{0,0} + \langle (-1)^x (-1)^y \rangle_{0,1} +
\langle (-1)^x (-1)^y \rangle_{1,0} - \langle (-1)^x (-1)^y \rangle_{1,1}$. -/
def chshValue (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) : ℝ :=
  binaryCorrelation P 0 0 + binaryCorrelation P 0 1 + binaryCorrelation P 1 0 -
    binaryCorrelation P 1 1

/-- Definitional unfolding of `chshValue`. -/
lemma chshValue_def (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :
    chshValue P =
      binaryCorrelation P 0 0 + binaryCorrelation P 0 1 + binaryCorrelation P 1 0 -
        binaryCorrelation P 1 1 := by rfl

/-- Evaluation of `chshValue`. -/
@[simp, grind =]
theorem chshValue_apply (P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :
    chshValue P =
      binaryCorrelation P 0 0 + binaryCorrelation P 0 1 + binaryCorrelation P 1 0 -
        binaryCorrelation P 1 1 := by rfl

/-- Every behavioural binary bipartite strategy satisfies the CHSH inequality `chshValue P ≤ 2`. -/
theorem chshValue_le_two_of_isBehaviouralStrategy
    {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (hP : IsBehaviouralStrategy P) :
    chshValue P ≤ 2 := by
  rcases isBehaviouralStrategy_iff.mp hP with ⟨pX, pY, hpX, hpY, hfac⟩
  let e : Fin 2 → ℝ := fun a ↦ pX a 0 - pX a 1
  let f : Fin 2 → ℝ := fun b ↦ pY b 0 - pY b 1
  have hcorr : ∀ a b : Fin 2, binaryCorrelation P a b = e a * f b := fun a b ↦ by
    simp only [binaryCorrelation_apply, hfac, Fin.sum_univ_two, paritySign_zero, paritySign_one,
      e, f]
    ring
  have he_bounds : ∀ a : Fin 2, -1 ≤ e a ∧ e a ≤ 1 := fun a ↦ by
    have h0 := hpX.nonneg a 0
    have h1 := hpX.nonneg a 1
    have hs : pX a 0 + pX a 1 = 1 := by simpa [Fin.sum_univ_two] using hpX.sum_eq_one a
    dsimp [e]
    constructor <;> linarith
  have hf_bounds : ∀ b : Fin 2, -1 ≤ f b ∧ f b ≤ 1 := fun b ↦ by
    have h0 := hpY.nonneg b 0
    have h1 := hpY.nonneg b 1
    have hs : pY b 0 + pY b 1 = 1 := by simpa [Fin.sum_univ_two] using hpY.sum_eq_one b
    dsimp [f]
    constructor <;> linarith
  have hchsh : chshValue P = e 0 * (f 0 + f 1) + e 1 * (f 0 - f 1) := by
    simp only [chshValue_apply, hcorr]
    ring
  rw [hchsh]
  obtain ⟨he0_lo, he0_hi⟩ := he_bounds 0
  obtain ⟨he1_lo, he1_hi⟩ := he_bounds 1
  obtain ⟨hf0_lo, hf0_hi⟩ := hf_bounds 0
  obtain ⟨hf1_lo, hf1_hi⟩ := hf_bounds 1
  by_cases hsum : 0 ≤ f 0 + f 1 <;> by_cases hdiff : 0 ≤ f 0 - f 1 <;> nlinarith

private lemma chshValue_convexCombo {W : Type*} [Fintype W] (c : W → ℝ)
    (B : W → BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)) :
    chshValue (∑ w : W, c w • B w) = ∑ w : W, c w * chshValue (B w) := by
  have hcorr : ∀ (a b : Fin 2),
      binaryCorrelation (∑ w : W, c w • B w) a b = ∑ w : W, c w * binaryCorrelation (B w) a b := by
    intro a b
    simp only [binaryCorrelation_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hmul : ∀ (y x : Fin 2),
        (∑ w : W, c w * B w a b x y) * paritySign x * paritySign y =
          ∑ w : W, c w * (B w a b x y * paritySign x * paritySign y) := fun y x ↦ by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    simp_rw [hmul]
    have hswap : ∀ y : Fin 2,
        (∑ x : Fin 2, ∑ w : W, c w * (B w a b x y * paritySign x * paritySign y)) =
          ∑ w : W, ∑ x : Fin 2, c w * (B w a b x y * paritySign x * paritySign y) := fun _ ↦
      Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [Finset.mul_sum]
  simp only [chshValue_apply, hcorr]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ by ring

/-- Every local binary bipartite strategy satisfies the CHSH inequality `chshValue P ≤ 2`. -/
theorem chshValue_le_two_of_isLocalStrategy
    {P : BipartiteStrategy (Fin 2) (Fin 2) (Fin 2) (Fin 2)} (hP : IsLocalStrategy P) :
    chshValue P ≤ 2 := by
  have hmem : P ∈ convexHull ℝ (BehaviouralStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2)) := by
    rw [← localStrategies_eq_convexHull_behaviouralStrategies]
    exact mem_localStrategies_iff.mpr hP
  rcases mem_convexHull_iff_exists_fintype.mp hmem with ⟨W, _, c, B, hc0, hc1, hB, rfl⟩
  rw [chshValue_convexCombo]
  calc
    ∑ w : W, c w * chshValue (B w) ≤ ∑ w : W, c w * 2 := by
      refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_ (hc0 w)
      exact chshValue_le_two_of_isBehaviouralStrategy (mem_behaviouralStrategies_iff.mp (hB w))
    _ = 2 := by rw [← Finset.sum_mul, hc1, one_mul]

/-- The correlation of `binaryCounterexampleStrategy` at `(a, b) = (0, 0)` equals `1 / 3`. -/
theorem binaryCorrelation_binaryCounterexampleStrategy_zero_zero :
    binaryCorrelation binaryCounterexampleStrategy 0 0 = 1 / 3 := by
  simp
  norm_num

/-- The correlation of `binaryCounterexampleStrategy` at `(a, b) = (1, 0)` equals `1 / 3`. -/
theorem binaryCorrelation_binaryCounterexampleStrategy_one_zero :
    binaryCorrelation binaryCounterexampleStrategy 1 0 = 1 / 3 := by
  simp
  norm_num

/-- The correlation of `binaryCounterexampleStrategy` at `(a, b) = (1, 1)` equals `-1`. -/
theorem binaryCorrelation_binaryCounterexampleStrategy_one_one :
    binaryCorrelation binaryCounterexampleStrategy 1 1 = -1 := by
  simp
  norm_num

/-- The correlation of `binaryCounterexampleStrategy` at `(a, b) = (0, 1)` equals `1`. -/
theorem binaryCorrelation_binaryCounterexampleStrategy_zero_one :
    binaryCorrelation binaryCounterexampleStrategy 0 1 = 1 := by
  simp
  norm_num

/-- The CHSH value of `binaryCounterexampleStrategy` equals `2 + 2 / 3`. -/
theorem chshValue_binaryCounterexampleStrategy :
    chshValue binaryCounterexampleStrategy = 2 + 2 / 3 := by
  rw [chshValue_apply,
    binaryCorrelation_binaryCounterexampleStrategy_zero_zero,
    binaryCorrelation_binaryCounterexampleStrategy_zero_one,
    binaryCorrelation_binaryCounterexampleStrategy_one_zero,
    binaryCorrelation_binaryCounterexampleStrategy_one_one]
  norm_num

/-- `binaryCounterexampleStrategy` strictly violates the CHSH bound `2`. -/
theorem two_lt_chshValue_binaryCounterexampleStrategy :
    2 < chshValue binaryCounterexampleStrategy := by
  rw [chshValue_binaryCounterexampleStrategy]
  norm_num

/-- `binaryCounterexampleStrategy` is not a local strategy. -/
theorem not_isLocalStrategy_binaryCounterexampleStrategy :
    ¬ IsLocalStrategy binaryCounterexampleStrategy := by
  intro hloc
  exact not_lt_of_ge (chshValue_le_two_of_isLocalStrategy hloc)
    two_lt_chshValue_binaryCounterexampleStrategy

/-- `binaryCounterexampleStrategy` belongs to `NoSignalingStrategies \ LocalStrategies`. -/
theorem binaryCounterexampleStrategy_mem_noSignaling_diff_local :
    binaryCounterexampleStrategy ∈
      NoSignalingStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) \
        LocalStrategies (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  ⟨mem_noSignalingStrategies_iff.mpr isNoSignalingStrategy_binaryCounterexampleStrategy,
    fun hL ↦ not_isLocalStrategy_binaryCounterexampleStrategy (mem_localStrategies_iff.mp hL)⟩

/-- Anantharam and Borkar's conjecture is false even for binary observations and binary actions. -/
theorem not_anantharamBorkarPassiveConjecture_fin2 :
    ¬ AnantharamBorkarPassiveConjecture (Fin 2) (Fin 2) (Fin 2) (Fin 2) := by
  intro h
  exact not_isLocalStrategy_binaryCounterexampleStrategy
    ((anantharamBorkarPassiveConjecture_iff _ _ _ _).mp h
      binaryCounterexampleStrategy isNoSignalingStrategy_binaryCounterexampleStrategy)

end Papers.arxiv_2402_16862
