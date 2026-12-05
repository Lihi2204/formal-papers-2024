module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Two classes of
   Hadamard matrices of Goethals-Seidel type", arXiv:2404.14375,
   https://arxiv.org/abs/2404.14375v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14375.Defs

import Mathlib.Tactic.FinCases

/-!
# Source Discrepancies and Machine-Checked Counterexamples (`arXiv:2404.14375v1`)

This module provides machine-checked counterexamples and structural obstructions on canonical
`ZMod v` and `Matrix` carriers for every discrepancy documented in
`README.md#formalization-notes`:

1. **Degenerate spin structure without an order-`3` unit** (`main.tex`, lines 151–152):
   `X = ![∅, {1}, {1}, {1}]` on `ZMod 3` with `μ = 1` satisfies `HasSpinStructure 0 1 0 X 1`
   (with odd `v = 3`, `2 * k_i ≤ v`, and an associated `12 × 12` Hadamard matrix), whereas
   `(ZMod 3)ˣ` has no element of order `3`.
2. **Mutual exclusivity of spin and slide multipliers & the `v = 631`, `μ = 4` remark**
   (`main.tex`, lines 156–160 and 544–545): commutativity of `(ZMod v)ˣ` forbids any fixed `X`
   (even up to arbitrary permutation of `(X 1, X 2, X 3)`) from admitting both a spin multiplier
   `μ₁` and a slide multiplier `μ₂`; moreover, replacing `μ = 2` by `μ = 4` in all five `v = 631`
   families retains `HasSpinStructure` (since `4 ^ 3 = 64 ∈ H`) rather than acquiring slide
   structure.
3. **Two omitted spin-type parameter sets with `v < 100`** (`main.tex`, lines 193, 319–320, 369):
   `(49; 18, 23, 23, 23; 38)` and `(79; 31, 38, 38, 38; 66)`.
4. **Eight table multiplier/orbit discrepancies in Sections 2 and 4**:
   the `v = 79, H = [1, 23, 55]` spin-stabilizer obstruction (`μ ^ 3 X₁ = X₁ → μ X₁ = X₁`) together
   with `79_1` (`g = 2` sum `61 ≠ 62`) and `79_2` (slide, not spin), `91a` (`#X₀ = 33, #X₁ = 28`),
   `91d` (slide, not spin), `27_2` (`g = 1` sum `19 ≠ 18`), `43a` (`g = 1` sum `31 ≠ 30`), `49a`
   (`g = 1` sum `31 ≠ 35`), `67` (`#X₀ = 25, #X₁ = 27` from orbit collisions), and `211_2`
   (`#X₀ = 90 ≠ 91`).

Every declaration in this module is proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_14375

open scoped BigOperators Pointwise Matrix Finset

private lemma unitMulFinset_pow_eq_self {v : ℕ} {ν : (ZMod v)ˣ} {A : Finset (ZMod v)}
    (hν : unitMulFinset ν A = A) (n : ℕ) : unitMulFinset (ν ^ n) A = A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', unitMulFinset_mul, ih, hν]

private lemma unitMulFinset_inv_eq_self {v : ℕ} {ν : (ZMod v)ˣ} {A : Finset (ZMod v)}
    (hν : unitMulFinset ν A = A) : unitMulFinset ν⁻¹ A = A := by
  calc unitMulFinset ν⁻¹ A = unitMulFinset ν⁻¹ (unitMulFinset ν A) := congrArg _ hν.symm
    _ = A := unitMulFinset_inv_cancel_left ν A

/-! ### 1. Degenerate Spin Structure on `ZMod 3` Without an Order-`3` Unit -/

/-- Degenerate `(3; 0, 1, 1, 1; 0)` Goethals–Seidel difference family `![∅, {1}, {1}, {1}]`
on `ZMod 3`. -/
def degenerateSpin3Family : Fin 4 → Finset (ZMod 3) := ![∅, {1}, {1}, {1}]
theorem degenerateSpin3Family_def :
    degenerateSpin3Family = (![∅, {1}, {1}, {1}] : Fin 4 → Finset (ZMod 3)) := by rfl
@[simp, grind =] theorem degenerateSpin3Family_zero : degenerateSpin3Family 0 = ∅ := by rfl
@[simp, grind =] theorem degenerateSpin3Family_one : degenerateSpin3Family 1 = {1} := by rfl
@[simp, grind =] theorem degenerateSpin3Family_two : degenerateSpin3Family 2 = {1} := by rfl
@[simp, grind =] theorem degenerateSpin3Family_three : degenerateSpin3Family 3 = {1} := by rfl

theorem hasSpinStructure_degenerateSpin3Family :
    HasSpinStructure 0 1 0 degenerateSpin3Family (1 : (ZMod 3)ˣ) := by
  rw [hasSpinStructure_iff, isMultiplierPair_iff, Finset.isGoethalsSeidelDifferenceFamily_iff,
    Finset.isDifferenceFamily_iff, Finset.differenceFamilyOrder_eq_natCast_iff,
    degenerateSpin3Family_def]
  exact ⟨⟨⟨⟨ZMod.card 3, by decide, by decide⟩, by decide⟩,
    unitMulFinset_one _, unitMulFinset_one _⟩, unitMulFinset_one _⟩

theorem isHadamard_degenerateSpin3Family :
    (cyclicGSMatrix degenerateSpin3Family).IsHadamard :=
  hasSpinStructure_degenerateSpin3Family.isHadamard_cyclicGSMatrix

theorem exists_isHadamard_fin_twelve : ∃ H : Matrix (Fin 12) (Fin 12) ℤ, H.IsHadamard :=
  ⟨cyclicGSMatrix degenerateSpin3Family, isHadamard_degenerateSpin3Family⟩

theorem not_exists_orderOf_eq_three_zmod3_units : ¬ ∃ u : (ZMod 3)ˣ, orderOf u = 3 := by
  intro h
  have hc : hasOrder3UnitBool 3 = true := hasOrder3UnitBool_eq_true_iff.mpr h
  exact Bool.noConfusion ((show hasOrder3UnitBool 3 = false from rfl).symm.trans hc)

/-- Counterexample showing that `HasSpinStructure` under odd `v` and normalized block sizes
`2 * k_i ≤ v` does not force `(ZMod v)ˣ` to contain an element of order `3` when `X 1 = X 2`. -/
theorem exists_hasSpinStructure_without_order_three_unit :
    ∃ (X : Fin 4 → Finset (ZMod 3)) (μ : (ZMod 3)ˣ),
      Odd 3 ∧ 2 * 0 ≤ 3 ∧ 2 * 1 ≤ 3 ∧ HasSpinStructure 0 1 0 X μ ∧
        (cyclicGSMatrix X).IsHadamard ∧ ¬ ∃ u : (ZMod 3)ˣ, orderOf u = 3 :=
  ⟨degenerateSpin3Family, 1, ⟨1, rfl⟩, by omega, by omega,
    hasSpinStructure_degenerateSpin3Family, isHadamard_degenerateSpin3Family,
    not_exists_orderOf_eq_three_zmod3_units⟩

/-! ### 2. Mutual Exclusivity of Spin and Slide Multipliers & `v = 631, μ = 4` -/

private lemma exists_cube_fixer_between_spin_blocks {v : ℕ} [NeZero v] {k₀ k lam : ℕ}
    {X : Fin 4 → Finset (ZMod v)} {μ₁ : (ZMod v)ˣ}
    (hspin : HasSpinStructure k₀ k lam X μ₁) {A B : Finset (ZMod v)}
    (hA : A = X 1 ∨ A = X 2 ∨ A = X 3) (hB : B = X 1 ∨ B = X 2 ∨ B = X 3) :
    ∃ ν : (ZMod v)ˣ, unitMulFinset ν A = B ∧ unitMulFinset (ν ^ 3) A = A := by
  have hc1 : unitMulFinset (μ₁ ^ 3) (X 1) = X 1 := hspin.cube_mul_block_one
  have h13 : unitMulFinset (μ₁ ^ 2) (X 1) = X 3 := hspin.isMultiplierPair.sq_mul_block_one
  rw [hasSpinStructure_iff, isMultiplierPair_iff] at hspin
  rcases hspin with ⟨⟨_, h12, h23⟩, h31⟩
  have h21 : unitMulFinset (μ₁ ^ 2) (X 2) = X 1 := by rw [sq, unitMulFinset_mul, h23, h31]
  have h32 : unitMulFinset (μ₁ ^ 2) (X 3) = X 2 := by rw [sq, unitMulFinset_mul, h31, h12]
  have hc2 : unitMulFinset (μ₁ ^ 3) (X 2) = X 2 := by
    rw [← h12, ← unitMulFinset_mul, mul_comm (μ₁ ^ 3) μ₁, unitMulFinset_mul, hc1]
  have hc3 : unitMulFinset (μ₁ ^ 3) (X 3) = X 3 := by
    rw [← h23, ← unitMulFinset_mul, mul_comm (μ₁ ^ 3) μ₁, unitMulFinset_mul, hc2]
  have hsq3 : ∀ {C : Finset (ZMod v)}, unitMulFinset (μ₁ ^ 3) C = C →
      unitMulFinset ((μ₁ ^ 2) ^ 3) C = C := fun hC ↦ by
    rw [show (μ₁ ^ 2) ^ 3 = (μ₁ ^ 3) ^ 2 by rw [← pow_mul, ← pow_mul, mul_comm 2 3]]
    exact unitMulFinset_pow_eq_self hC 2
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨μ₁, h12, hc1⟩
  · exact ⟨μ₁ ^ 2, h13, hsq3 hc1⟩
  · exact ⟨μ₁ ^ 2, h21, hsq3 hc2⟩
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨μ₁, h23, hc2⟩
  · exact ⟨μ₁, h31, hc3⟩
  · exact ⟨μ₁ ^ 2, h32, hsq3 hc3⟩
  · exact ⟨1, by simp, by simp⟩

/-- If `(X, μ₁)` has spin structure and `Y 1, Y 2 ∈ {X 1, X 2, X 3}`, then `(Y, μ₂)` cannot have
slide structure for any multiplier `μ₂ ∈ (ZMod v)ˣ`. -/
theorem not_hasSlideStructure_of_hasSpinStructure_blocks {v : ℕ} [NeZero v]
    {k₀ k lam k₀' k' lam' : ℕ} {X Y : Fin 4 → Finset (ZMod v)} {μ₁ μ₂ : (ZMod v)ˣ}
    (hspin : HasSpinStructure k₀ k lam X μ₁)
    (hY1 : Y 1 = X 1 ∨ Y 1 = X 2 ∨ Y 1 = X 3)
    (hY2 : Y 2 = X 1 ∨ Y 2 = X 2 ∨ Y 2 = X 3) :
    ¬ HasSlideStructure k₀' k' lam' Y μ₂ := by
  intro hslide
  have hsqY : unitMulFinset (μ₂ ^ 2) (Y 1) = Y 3 := hslide.isMultiplierPair.sq_mul_block_one
  rw [hasSlideStructure_iff, isMultiplierPair_iff] at hslide
  rcases hslide with ⟨⟨_, hY12, _⟩, hYne⟩
  obtain ⟨ν, hν12, hν3⟩ := exists_cube_fixer_between_spin_blocks hspin hY1 hY2
  let u : (ZMod v)ˣ := ν⁻¹ * μ₂
  have hu : unitMulFinset u (Y 1) = Y 1 := by
    rw [unitMulFinset_mul, hY12, ← hν12, unitMulFinset_inv_cancel_left]
  have hu3 : unitMulFinset (u ^ 3) (Y 1) = Y 1 := unitMulFinset_pow_eq_self hu 3
  have hμ₂ : μ₂ = ν * u := by simp [u]
  have hcube : unitMulFinset μ₂ (Y 3) = Y 1 := by
    rw [← hsqY, ← unitMulFinset_mul, (pow_succ' μ₂ 2).symm, hμ₂, mul_pow, unitMulFinset_mul,
      hu3, hν3]
  exact hYne hcube

/-- Universal commutativity obstruction: no fixed 4-block family `X` over `ZMod v` can admit
spin structure with multiplier `μ₁` and slide structure with multiplier `μ₂`. -/
theorem not_hasSlideStructure_of_hasSpinStructure {v : ℕ} [NeZero v]
    {k₀ k lam k₀' k' lam' : ℕ} {X : Fin 4 → Finset (ZMod v)} {μ₁ μ₂ : (ZMod v)ˣ}
    (hspin : HasSpinStructure k₀ k lam X μ₁) :
    ¬ HasSlideStructure k₀' k' lam' X μ₂ :=
  not_hasSlideStructure_of_hasSpinStructure_blocks hspin (Or.inl rfl) (Or.inr (Or.inl rfl))

/-- Even after permuting `(X 1, X 2, X 3)` by any `σ : Equiv.Perm (Fin 4)` fixing `0`, a family
with spin structure under `μ₁` cannot have slide structure under any `μ₂`. -/
theorem not_hasSlideStructure_comp_perm_of_hasSpinStructure {v : ℕ} [NeZero v]
    {k₀ k lam k₀' k' lam' : ℕ} {X : Fin 4 → Finset (ZMod v)} {μ₁ μ₂ : (ZMod v)ˣ}
    (σ : Equiv.Perm (Fin 4)) (hσ0 : σ 0 = 0)
    (hspin : HasSpinStructure k₀ k lam X μ₁) :
    ¬ HasSlideStructure k₀' k' lam' (X ∘ σ) μ₂ := by
  have hmem : ∀ i : Fin 4, i ≠ 0 → X (σ i) = X 1 ∨ X (σ i) = X 2 ∨ X (σ i) = X 3 := by
    intro i hi
    have hne : σ i ≠ 0 := fun h0 ↦ hi (σ.injective (h0.trans hσ0.symm))
    generalize σ i = j at hne
    fin_cases j
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact not_hasSlideStructure_of_hasSpinStructure_blocks hspin
    (hmem 1 (by decide)) (hmem 2 (by decide))

/-- Order-`15` subgroup `H` of `(ZMod 631)ˣ` used by the five `v = 631` families. -/
@[expose] def errata631H : List ℕ :=
  [1, 8, 43, 64, 79, 188, 228, 242, 279, 310, 339, 344, 512, 562, 587]

theorem cube_four_mem_errata631H : (4 ^ 3) % 631 = 64 ∧ 64 ∈ errata631H := by decide

/-- Regenerated `v = 631` family `1)` with multiplier `μ = 4`. -/
def errata631Mu4Family1 : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 4 rfl)
    (orbitFinset 631 errata631H
      [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
    (orbitFinset 631 errata631H
      [0, 11, 13, 14, 18, 19, 21, 22, 29, 35, 39, 46, 62, 63, 65, 66, 67, 92, 117, 124, 187])
theorem errata631Mu4Family1_def : errata631Mu4Family1 =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
      (orbitFinset 631 errata631H
        [0, 11, 13, 14, 18, 19, 21, 22, 29, 35, 39, 46, 62, 63, 65, 66, 67, 92, 117, 124,
          187]) := by rfl
@[simp, grind =] theorem errata631Mu4Family1_apply (i : Fin 4) : errata631Mu4Family1 i =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
      (orbitFinset 631 errata631H
        [0, 11, 13, 14, 18, 19, 21, 22, 29, 35, 39, 46, 62, 63, 65, 66, 67, 92, 117, 124,
          187]) i := by rfl

/-- Regenerated `v = 631` family `2)` with multiplier `μ = 4`. -/
def errata631Mu4Family2 : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 4 rfl)
    (orbitFinset 631 errata631H
      [11, 13, 19, 22, 26, 29, 31, 33, 38, 39, 44, 52, 62, 65, 66, 67, 76, 78, 117, 124, 187])
    (orbitFinset 631 errata631H
      [0, 2, 6, 7, 12, 13, 19, 21, 27, 31, 35, 44, 52, 63, 66, 76, 78, 92, 124, 126, 187])
theorem errata631Mu4Family2_def : errata631Mu4Family2 =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [11, 13, 19, 22, 26, 29, 31, 33, 38, 39, 44, 52, 62, 65, 66, 67, 76, 78, 117, 124, 187])
      (orbitFinset 631 errata631H
        [0, 2, 6, 7, 12, 13, 19, 21, 27, 31, 35, 44, 52, 63, 66, 76, 78, 92, 124, 126, 187]) := by
  rfl
@[simp, grind =] theorem errata631Mu4Family2_apply (i : Fin 4) : errata631Mu4Family2 i =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [11, 13, 19, 22, 26, 29, 31, 33, 38, 39, 44, 52, 62, 65, 66, 67, 76, 78, 117, 124, 187])
      (orbitFinset 631 errata631H
        [0, 2, 6, 7, 12, 13, 19, 21, 27, 31, 35, 44, 52, 63, 66, 76, 78, 92, 124, 126,
          187]) i := by rfl

/-- Regenerated `v = 631` family `3)` with multiplier `μ = 4`. -/
def errata631Mu4Family3 : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 4 rfl)
    (orbitFinset 631 errata631H
      [1, 2, 4, 5, 7, 9, 14, 17, 18, 21, 23, 27, 31, 33, 42, 46, 62, 66, 67, 92, 124])
    (orbitFinset 631 errata631H
      [0, 4, 5, 9, 13, 14, 19, 21, 22, 27, 29, 31, 33, 35, 44, 63, 76, 92, 124, 126, 187])
theorem errata631Mu4Family3_def : errata631Mu4Family3 =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 4, 5, 7, 9, 14, 17, 18, 21, 23, 27, 31, 33, 42, 46, 62, 66, 67, 92, 124])
      (orbitFinset 631 errata631H
        [0, 4, 5, 9, 13, 14, 19, 21, 22, 27, 29, 31, 33, 35, 44, 63, 76, 92, 124, 126, 187]) := by
  rfl
@[simp, grind =] theorem errata631Mu4Family3_apply (i : Fin 4) : errata631Mu4Family3 i =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 4, 5, 7, 9, 14, 17, 18, 21, 23, 27, 31, 33, 42, 46, 62, 66, 67, 92, 124])
      (orbitFinset 631 errata631H
        [0, 4, 5, 9, 13, 14, 19, 21, 22, 27, 29, 31, 33, 35, 44, 63, 76, 92, 124, 126,
          187]) i := by rfl

/-- Regenerated `v = 631` family `4)` with multiplier `μ = 4`. -/
def errata631Mu4Family4 : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 4 rfl)
    (orbitFinset 631 errata631H
      [1, 2, 4, 7, 13, 14, 23, 26, 27, 31, 33, 46, 52, 62, 65, 66, 67, 92, 117, 124, 187])
    (orbitFinset 631 errata631H
      [0, 3, 4, 6, 12, 13, 17, 18, 19, 23, 26, 27, 29, 31, 35, 46, 62, 65, 67, 76, 92])
theorem errata631Mu4Family4_def : errata631Mu4Family4 =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 4, 7, 13, 14, 23, 26, 27, 31, 33, 46, 52, 62, 65, 66, 67, 92, 117, 124, 187])
      (orbitFinset 631 errata631H
        [0, 3, 4, 6, 12, 13, 17, 18, 19, 23, 26, 27, 29, 31, 35, 46, 62, 65, 67, 76, 92]) := by
  rfl
@[simp, grind =] theorem errata631Mu4Family4_apply (i : Fin 4) : errata631Mu4Family4 i =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 4, 7, 13, 14, 23, 26, 27, 31, 33, 46, 52, 62, 65, 66, 67, 92, 117, 124, 187])
      (orbitFinset 631 errata631H
        [0, 3, 4, 6, 12, 13, 17, 18, 19, 23, 26, 27, 29, 31, 35, 46, 62, 65, 67, 76, 92]) i := by
  rfl

/-- Regenerated `v = 631` family `5)` with multiplier `μ = 4`. -/
def errata631Mu4Family5 : Fin 4 → Finset (ZMod 631) :=
  generatedFamily 631 (zmodUnit 631 4 rfl)
    (orbitFinset 631 errata631H
      [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
    (orbitFinset 631 errata631H
      [0, 2, 5, 6, 7, 13, 18, 19, 21, 27, 33, 39, 44, 52, 62, 63, 76, 78, 92, 117, 126])
theorem errata631Mu4Family5_def : errata631Mu4Family5 =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
      (orbitFinset 631 errata631H
        [0, 2, 5, 6, 7, 13, 18, 19, 21, 27, 33, 39, 44, 52, 62, 63, 76, 78, 92, 117, 126]) := by
  rfl
@[simp, grind =] theorem errata631Mu4Family5_apply (i : Fin 4) : errata631Mu4Family5 i =
    generatedFamily 631 (zmodUnit 631 4 rfl)
      (orbitFinset 631 errata631H
        [1, 2, 3, 4, 6, 7, 12, 13, 14, 17, 19, 21, 26, 27, 31, 38, 42, 52, 62, 76, 124])
      (orbitFinset 631 errata631H
        [0, 2, 5, 6, 7, 13, 18, 19, 21, 27, 33, 39, 44, 52, 62, 63, 76, 78, 92, 117, 126]) i := by
  rfl

/-- Replacing `μ = 2` with `μ = 4` in all five `v = 631` families retains `HasSpinStructure` and
does not acquire `HasSlideStructure`. -/
theorem errata631_mu4_retains_spin_not_slide :
    (let μ4 := zmodUnit 631 4 rfl
     (HasSpinStructure 315 301 587 errata631Mu4Family1 μ4 ∧
        ¬ HasSlideStructure 315 301 587 errata631Mu4Family1 μ4) ∧
     (HasSpinStructure 315 301 587 errata631Mu4Family2 μ4 ∧
        ¬ HasSlideStructure 315 301 587 errata631Mu4Family2 μ4) ∧
     (HasSpinStructure 315 301 587 errata631Mu4Family3 μ4 ∧
        ¬ HasSlideStructure 315 301 587 errata631Mu4Family3 μ4) ∧
     (HasSpinStructure 315 301 587 errata631Mu4Family4 μ4 ∧
        ¬ HasSlideStructure 315 301 587 errata631Mu4Family4 μ4) ∧
     (HasSpinStructure 315 301 587 errata631Mu4Family5 μ4 ∧
        ¬ HasSlideStructure 315 301 587 errata631Mu4Family5 μ4)) := by
  have h1 : HasSpinStructure 315 301 587 errata631Mu4Family1
      (zmodUnit 631 4 rfl) := by
    rw [errata631Mu4Family1_def]; exact hasSpinStructure_of_checkSpinGenerated _ rfl
  have h2 : HasSpinStructure 315 301 587 errata631Mu4Family2
      (zmodUnit 631 4 rfl) := by
    rw [errata631Mu4Family2_def]; exact hasSpinStructure_of_checkSpinGenerated _ rfl
  have h3 : HasSpinStructure 315 301 587 errata631Mu4Family3
      (zmodUnit 631 4 rfl) := by
    rw [errata631Mu4Family3_def]; exact hasSpinStructure_of_checkSpinGenerated _ rfl
  have h4 : HasSpinStructure 315 301 587 errata631Mu4Family4
      (zmodUnit 631 4 rfl) := by
    rw [errata631Mu4Family4_def]; exact hasSpinStructure_of_checkSpinGenerated _ rfl
  have h5 : HasSpinStructure 315 301 587 errata631Mu4Family5
      (zmodUnit 631 4 rfl) := by
    rw [errata631Mu4Family5_def]; exact hasSpinStructure_of_checkSpinGenerated _ rfl
  exact ⟨⟨h1, not_hasSlideStructure_of_hasSpinStructure h1⟩,
    ⟨h2, not_hasSlideStructure_of_hasSpinStructure h2⟩,
    ⟨h3, not_hasSlideStructure_of_hasSpinStructure h3⟩,
    ⟨h4, not_hasSlideStructure_of_hasSpinStructure h4⟩,
    ⟨h5, not_hasSlideStructure_of_hasSpinStructure h5⟩⟩

/-! ### 3. Two Omitted Spin-Type Parameter Sets for `v < 100` -/

/-- The omitted parameter set `(49; 18, 23, 23, 23; 38)` satisfies `IsSpinTypeParamSet` with
`49 < 100` and is distinct from both listed `v = 49` parameter sets. -/
theorem isSpinTypeParamSet_omitted_49_18_23_38 :
    49 < 100 ∧ IsSpinTypeParamSet 49 18 23 38 ∧
      (49, 18, 23, 38) ≠ (49, 21, 21, 35) ∧ (49, 18, 23, 38) ≠ (49, 19, 22, 36) :=
  ⟨by omega, checkSpinTypeParamSet_eq_true_iff.mp rfl, by decide, by decide⟩

/-- The omitted parameter set `(79; 31, 38, 38, 38; 66)` satisfies `IsSpinTypeParamSet` with
`79 < 100` and is distinct from the listed `(79; 33, 36, 36, 36; 62)` parameter set. -/
theorem isSpinTypeParamSet_omitted_79_31_38_66 :
    79 < 100 ∧ IsSpinTypeParamSet 79 31 38 66 ∧ (79, 31, 38, 66) ≠ (79, 33, 36, 62) :=
  ⟨by omega, checkSpinTypeParamSet_eq_true_iff.mp rfl, by decide⟩

/-! ### 4. Table Parameter and Orbit-Representative Discrepancies in Sections 2 and 4 -/

/-! #### 4.1 `v = 79`, `H = [1, 23, 55]` Obstruction, `79_1` (`μ = 12`), and `79_2` (`μ = 12`) -/

private def pow26Mod79 (u : ℕ) : ℕ :=
  let u2 := (u * u) % 79
  let u4 := (u2 * u2) % 79
  let u8 := (u4 * u4) % 79
  let u16 := (u8 * u8) % 79
  (((u16 * u8) % 79) * u2) % 79

private lemma pow26_zmod79_units_mem_H (μ : (ZMod 79)ˣ) :
    μ ^ 26 = 1 ∨ μ ^ 26 = zmodUnit 79 23 rfl ∨
      μ ^ 26 = zmodUnit 79 55 rfl := by
  have hcert : ((List.range 79).all fun u ↦ (Nat.gcd u 79 != 1) ||
      (pow26Mod79 u == 1) || (pow26Mod79 u == 23) || (pow26Mod79 u == 55)) = true := rfl
  let u := (μ : ZMod 79).val
  have hall := List.all_eq_true.mp hcert u (List.mem_range.mpr (ZMod.val_lt _))
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at hall
  rcases hall with ((hncop | h1) | h23) | h55
  · exact absurd (Nat.coprime_iff_gcd_eq_one.mp (ZMod.val_coe_unit_coprime μ)) hncop
  all_goals
    have hcast : ((pow26Mod79 u : ℕ) : ZMod 79) = ((μ ^ 26 : (ZMod 79)ˣ) : ZMod 79) := by
      calc ((pow26Mod79 u : ℕ) : ZMod 79) = (u : ZMod 79) ^ 26 := by
            dsimp only [pow26Mod79]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring
        _ = (μ : ZMod 79) ^ 26 := by rw [ZMod.natCast_zmod_val]
        _ = ((μ ^ 26 : (ZMod 79)ˣ) : ZMod 79) := (Units.val_pow_eq_pow_val μ 26).symm
  · left; apply Units.ext; rw [← hcast, h1, Nat.cast_one, Units.val_one]
  · right; left; apply Units.ext; rw [← hcast, h23, val_zmodUnit]
  · right; right; apply Units.ext; rw [← hcast, h55, val_zmodUnit]

/-- Group-theoretic obstruction on `ZMod 79`: for any subset `X₁` invariant under
`23 ∈ (ZMod 79)ˣ` (`H = [1, 23, 55]`), if `μ ^ 3` fixes `X₁` then `μ` already fixes `X₁`. -/
theorem unitMulFinset_eq_of_cube_eq_zmod79 {X₁ : Finset (ZMod 79)} {μ : (ZMod 79)ˣ}
    (hH : unitMulFinset (zmodUnit 79 23 rfl) X₁ = X₁)
    (hcube : unitMulFinset (μ ^ 3) X₁ = X₁) :
    unitMulFinset μ X₁ = X₁ := by
  have h55 : zmodUnit 79 55 rfl =
      zmodUnit 79 23 rfl ^ 2 := Units.ext (by decide)
  have h26 : unitMulFinset (μ ^ 26) X₁ = X₁ := by
    rcases pow26_zmod79_units_mem_H μ with h1 | h23 | h55'
    · rw [h1, unitMulFinset_one]
    · rwa [h23]
    · rw [h55', h55]; exact unitMulFinset_pow_eq_self hH 2
  have h27 : unitMulFinset (μ ^ 27) X₁ = X₁ := by
    rw [show (27 : ℕ) = 3 * 9 from rfl, pow_mul]
    exact unitMulFinset_pow_eq_self hcube 9
  have hμ_eq : μ = (μ ^ 26)⁻¹ * μ ^ 27 :=
    calc μ = (μ ^ 26)⁻¹ * (μ ^ 26 * μ) := (inv_mul_cancel_left (μ ^ 26) μ).symm
      _ = (μ ^ 26)⁻¹ * μ ^ 27 := by rw [← pow_succ]
  rw [hμ_eq, unitMulFinset_mul, h27, unitMulFinset_inv_eq_self h26]

/-- Corollary for `orbitFinset 79 [1, 23, 55] reps₁`: no multiplier `μ ∈ (ZMod 79)ˣ` can generate
a non-degenerate (`X 1 ≠ X 2`) spin-structure family from an `H`-invariant block `X₁`. -/
theorem not_hasSpinStructure_zmod79_orbit_nondegen {k₀ k lam : ℕ}
    {X₀ : Finset (ZMod 79)} (reps₁ : List ℕ) (μ : (ZMod 79)ˣ)
    (h : HasSpinStructure k₀ k lam
      (generatedFamily 79 μ X₀ (orbitFinset 79 [1, 23, 55] reps₁)) μ) :
    generatedFamily 79 μ X₀ (orbitFinset 79 [1, 23, 55] reps₁) 1 =
      generatedFamily 79 μ X₀ (orbitFinset 79 [1, 23, 55] reps₁) 2 := by
  have hH : unitMulFinset (zmodUnit 79 23 rfl)
      (orbitFinset 79 [1, 23, 55] reps₁) = orbitFinset 79 [1, 23, 55] reps₁ := by
    refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) (card_unitMulFinset _ _).ge
    rw [mem_unitMulFinset] at hy; rcases hy with ⟨_, hx, rfl⟩
    rw [mem_orbitFinset] at hx ⊢; rcases hx with ⟨h₀, hh₀, r, hr, rfl⟩
    rw [val_zmodUnit]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hh₀
    rcases hh₀ with rfl | rfl | rfl
    · exact ⟨23, by decide, r, hr, by push_cast; ring⟩
    · refine ⟨55, by decide, r, hr, ?_⟩
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      exact congrArg (· * (r : ZMod 79)) (by decide)
    · refine ⟨1, by decide, r, hr, ?_⟩
      rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
      exact congrArg (· * (r : ZMod 79)) (by decide)
  have hcube : unitMulFinset (μ ^ 3) (orbitFinset 79 [1, 23, 55] reps₁) =
      orbitFinset 79 [1, 23, 55] reps₁ := by simpa using h.cube_mul_block_one
  have hfix := unitMulFinset_eq_of_cube_eq_zmod79 hH hcube
  simp [hfix]

/-- Printed `v = 79` entry `1)` with `μ = 12` and `H = [1, 23, 55]`. -/
def errata79Printed1Family : Fin 4 → Finset (ZMod 79) :=
  generatedFamily 79 (zmodUnit 79 12 rfl)
    (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
    (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47])
theorem errata79Printed1Family_def : errata79Printed1Family =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47]) := by rfl
@[simp, grind =] theorem errata79Printed1Family_apply (i : Fin 4) : errata79Printed1Family i =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47]) i := by rfl

theorem errata79Printed1_diffSum_two_eq_61_and_not_GS :
    (∑ i : Fin 4, Finset.addDiffCount (errata79Printed1Family i) (errata79Printed1Family i)
        (2 : ZMod 79)) = 61 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 79 ![33, 36, 36, 36] 62 errata79Printed1Family ∧
      ¬ HasSpinStructure 33 36 62 errata79Printed1Family
          (zmodUnit 79 12 rfl) := by
  have hsum : (∑ i : Fin 4, Finset.addDiffCount (errata79Printed1Family i)
      (errata79Printed1Family i) ((2 : ℕ) : ZMod 79)) = 61 := by
    simp only [errata79Printed1Family_apply]
    rw [sum_addDiffCount_generatedFamily_eq 79 12 rfl _ _ _ (by omega) (by omega)]
    rfl
  have hsum' : (∑ i : Fin 4, Finset.addDiffCount (errata79Printed1Family i)
      (errata79Printed1Family i) (2 : ZMod 79)) = 61 := by simpa using hsum
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 79 ![33, 36, 36, 36] 62
      errata79Printed1Family := by
    intro hGS
    have h62 := hGS.isDifferenceFamily.sum_addDiffCount_eq (by decide : (2 : ZMod 79) ≠ 0)
    omega
  exact ⟨hsum', hnotGS, fun hsp ↦ hnotGS hsp.isGoethalsSeidelDifferenceFamily⟩

/-- Printed `v = 79` entry `2)` with `μ = 12` and `H = [1, 23, 55]`. -/
def errata79Printed2Family : Fin 4 → Finset (ZMod 79) :=
  generatedFamily 79 (zmodUnit 79 12 rfl)
    (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
    (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47])
theorem errata79Printed2Family_def : errata79Printed2Family =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
      (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47]) := by rfl
@[simp, grind =] theorem errata79Printed2Family_apply (i : Fin 4) : errata79Printed2Family i =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
      (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47]) i := by rfl

theorem errata79Printed2_slide_not_spin :
    HasSlideStructure 33 36 62 errata79Printed2Family (zmodUnit 79 12 rfl) ∧
      ¬ HasSpinStructure 33 36 62 errata79Printed2Family
          (zmodUnit 79 12 rfl) := by
  have hsl : HasSlideStructure 33 36 62 errata79Printed2Family
      (zmodUnit 79 12 rfl) := by
    rw [errata79Printed2Family_def]; exact hasSlideStructure_of_checkSlideGenerated _ rfl
  exact ⟨hsl, fun hsp ↦ not_hasSlideStructure_of_hasSpinStructure hsp hsl⟩

/-! #### 4.2 `v = 91`: Printed `91a` (`μ = 9, H = [1, 16, 74]`) and Printed `91d` (`μ = 12`) -/

/-- Printed `(91; 45, 40, 40, 40; 74)` family with swapped `μ = 9` and `H = [1, 16, 74]`. -/
def errata91aPrintedFamily : Fin 4 → Finset (ZMod 91) :=
  generatedFamily 91 (zmodUnit 91 9 rfl)
    (orbitFinset 91 [1, 16, 74] [1, 5, 6, 7, 13, 14, 16, 19, 20, 24, 28, 29, 39, 47, 49])
    (orbitFinset 91 [1, 16, 74] [0, 3, 8, 13, 16, 23, 24, 38, 40, 46, 47, 48, 49, 57])
theorem errata91aPrintedFamily_def : errata91aPrintedFamily =
    generatedFamily 91 (zmodUnit 91 9 rfl)
      (orbitFinset 91 [1, 16, 74] [1, 5, 6, 7, 13, 14, 16, 19, 20, 24, 28, 29, 39, 47, 49])
      (orbitFinset 91 [1, 16, 74] [0, 3, 8, 13, 16, 23, 24, 38, 40, 46, 47, 48, 49, 57]) := by rfl
@[simp, grind =] theorem errata91aPrintedFamily_apply (i : Fin 4) : errata91aPrintedFamily i =
    generatedFamily 91 (zmodUnit 91 9 rfl)
      (orbitFinset 91 [1, 16, 74] [1, 5, 6, 7, 13, 14, 16, 19, 20, 24, 28, 29, 39, 47, 49])
      (orbitFinset 91 [1, 16, 74] [0, 3, 8, 13, 16, 23, 24, 38, 40, 46, 47, 48, 49, 57]) i := by
  rfl

theorem errata91aPrinted_cards_and_not_spin :
    #(errata91aPrintedFamily 0) = 33 ∧ #(errata91aPrintedFamily 1) = 28 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 91 ![45, 40, 40, 40] 74 errata91aPrintedFamily ∧
      ¬ HasSpinStructure 45 40 74 errata91aPrintedFamily
          (zmodUnit 91 9 rfl) := by
  have hc0 : #(errata91aPrintedFamily 0) = 33 := by
    simp only [errata91aPrintedFamily_apply, generatedFamily_zero, card_orbitFinset_eq_popCount]
    rfl
  have hc1 : #(errata91aPrintedFamily 1) = 28 := by
    simp only [errata91aPrintedFamily_apply, generatedFamily_one, card_orbitFinset_eq_popCount]
    rfl
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 91 ![45, 40, 40, 40] 74
      errata91aPrintedFamily := by
    intro hGS
    have h45 := hGS.isDifferenceFamily.card_block 0
    simp only [Matrix.cons_val_zero] at h45
    omega
  exact ⟨hc0, hc1, hnotGS, fun hsp ↦ hnotGS hsp.isGoethalsSeidelDifferenceFamily⟩

/-- Printed `(91; 36, 45, 45, 45; 80)` family (`μ = 12, H = [1, 9, 81]`). -/
def errata91dPrintedFamily : Fin 4 → Finset (ZMod 91) :=
  generatedFamily 91 (zmodUnit 91 12 rfl)
    (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
    (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57])
theorem errata91dPrintedFamily_def : errata91dPrintedFamily =
    generatedFamily 91 (zmodUnit 91 12 rfl)
      (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
      (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57]) := by
  rfl
@[simp, grind =] theorem errata91dPrintedFamily_apply (i : Fin 4) : errata91dPrintedFamily i =
    generatedFamily 91 (zmodUnit 91 12 rfl)
      (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
      (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49,
        57]) i := by rfl

theorem errata91dPrinted_slide_not_spin :
    (12 : ZMod 91) ^ 3 = -1 ∧
      HasSlideStructure 36 45 80 errata91dPrintedFamily (zmodUnit 91 12 rfl) ∧
      ¬ HasSpinStructure 36 45 80 errata91dPrintedFamily
          (zmodUnit 91 12 rfl) := by
  have hsl : HasSlideStructure 36 45 80 errata91dPrintedFamily
      (zmodUnit 91 12 rfl) := by
    rw [errata91dPrintedFamily_def]; exact hasSlideStructure_of_checkSlideGenerated _ rfl
  exact ⟨by decide, hsl, fun hsp ↦ not_hasSlideStructure_of_hasSpinStructure hsp hsl⟩

/-! #### 4.3 `v = 27` (`2)`, `μ = 7`), `v = 43` (`μ = 3`), and `v = 49` (`μ = 9`) -/

/-- Printed `v = 27` entry `2)` using the header multiplier `μ = 7`. -/
def errata27Printed2Family : Fin 4 → Finset (ZMod 27) :=
  generatedFamily 27 (zmodUnit 27 7 rfl)
    (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
    (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25])
theorem errata27Printed2Family_def : errata27Printed2Family =
    generatedFamily 27 (zmodUnit 27 7 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
      (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25]) := by rfl
@[simp, grind =] theorem errata27Printed2Family_apply (i : Fin 4) : errata27Printed2Family i =
    generatedFamily 27 (zmodUnit 27 7 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
      (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25]) i := by rfl

theorem errata27Printed2_diffSum_one_eq_19_and_not_slide :
    (∑ i : Fin 4, Finset.addDiffCount (errata27Printed2Family i) (errata27Printed2Family i)
        (1 : ZMod 27)) = 19 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 27 ![9, 12, 12, 12] 18 errata27Printed2Family ∧
      ¬ HasSlideStructure 9 12 18 errata27Printed2Family
          (zmodUnit 27 7 rfl) := by
  have hsum : (∑ i : Fin 4, Finset.addDiffCount (errata27Printed2Family i)
      (errata27Printed2Family i) ((1 : ℕ) : ZMod 27)) = 19 := by
    simp only [errata27Printed2Family_apply]
    rw [sum_addDiffCount_generatedFamily_eq 27 7 rfl _ _ _ (by omega) (by omega)]
    rfl
  have hsum' : (∑ i : Fin 4, Finset.addDiffCount (errata27Printed2Family i)
      (errata27Printed2Family i) (1 : ZMod 27)) = 19 := by simpa using hsum
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 27 ![9, 12, 12, 12] 18
      errata27Printed2Family := by
    intro hGS
    have h18 := hGS.isDifferenceFamily.sum_addDiffCount_eq (by decide : (1 : ZMod 27) ≠ 0)
    omega
  exact ⟨hsum', hnotGS, fun hsl ↦ hnotGS hsl.isGoethalsSeidelDifferenceFamily⟩

/-- Printed `(43; 19, 18, 18, 18; 30)` family with `μ = 3` and `H = [1, 6, 36]`. -/
def errata43aPrintedFamily : Fin 4 → Finset (ZMod 43) :=
  generatedFamily 43 (zmodUnit 43 3 rfl)
    (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
    (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26])
theorem errata43aPrintedFamily_def : errata43aPrintedFamily =
    generatedFamily 43 (zmodUnit 43 3 rfl)
      (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
      (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26]) := by rfl
@[simp, grind =] theorem errata43aPrintedFamily_apply (i : Fin 4) : errata43aPrintedFamily i =
    generatedFamily 43 (zmodUnit 43 3 rfl)
      (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
      (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26]) i := by rfl

theorem errata43aPrinted_diffSum_one_eq_31_and_not_slide :
    (∑ i : Fin 4, Finset.addDiffCount (errata43aPrintedFamily i) (errata43aPrintedFamily i)
        (1 : ZMod 43)) = 31 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 43 ![19, 18, 18, 18] 30 errata43aPrintedFamily ∧
      ¬ HasSlideStructure 19 18 30 errata43aPrintedFamily
          (zmodUnit 43 3 rfl) := by
  have hsum : (∑ i : Fin 4, Finset.addDiffCount (errata43aPrintedFamily i)
      (errata43aPrintedFamily i) ((1 : ℕ) : ZMod 43)) = 31 := by
    simp only [errata43aPrintedFamily_apply]
    rw [sum_addDiffCount_generatedFamily_eq 43 3 rfl _ _ _ (by omega) (by omega)]
    rfl
  have hsum' : (∑ i : Fin 4, Finset.addDiffCount (errata43aPrintedFamily i)
      (errata43aPrintedFamily i) (1 : ZMod 43)) = 31 := by simpa using hsum
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 43 ![19, 18, 18, 18] 30
      errata43aPrintedFamily := by
    intro hGS
    have h30 := hGS.isDifferenceFamily.sum_addDiffCount_eq (by decide : (1 : ZMod 43) ≠ 0)
    omega
  exact ⟨hsum', hnotGS, fun hsl ↦ hnotGS hsl.isGoethalsSeidelDifferenceFamily⟩

/-- Printed `(49; 21, 21, 21, 21; 35)` family (`μ = 9, H = [1, 18, 30]`). -/
def errata49aPrintedFamily : Fin 4 → Finset (ZMod 49) :=
  generatedFamily 49 (zmodUnit 49 9 rfl)
    (orbitFinset 49 [1, 18, 30] [1, 2, 8, 9, 21, 24, 29])
    (orbitFinset 49 [1, 18, 30] [2, 6, 12, 19, 24, 26, 29])
theorem errata49aPrintedFamily_def : errata49aPrintedFamily =
    generatedFamily 49 (zmodUnit 49 9 rfl)
      (orbitFinset 49 [1, 18, 30] [1, 2, 8, 9, 21, 24, 29])
      (orbitFinset 49 [1, 18, 30] [2, 6, 12, 19, 24, 26, 29]) := by rfl
@[simp, grind =] theorem errata49aPrintedFamily_apply (i : Fin 4) : errata49aPrintedFamily i =
    generatedFamily 49 (zmodUnit 49 9 rfl)
      (orbitFinset 49 [1, 18, 30] [1, 2, 8, 9, 21, 24, 29])
      (orbitFinset 49 [1, 18, 30] [2, 6, 12, 19, 24, 26, 29]) i := by rfl

theorem errata49aPrinted_diffSum_one_eq_31_and_not_slide :
    (∑ i : Fin 4, Finset.addDiffCount (errata49aPrintedFamily i) (errata49aPrintedFamily i)
        (1 : ZMod 49)) = 31 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 49 ![21, 21, 21, 21] 35 errata49aPrintedFamily ∧
      ¬ HasSlideStructure 21 21 35 errata49aPrintedFamily
          (zmodUnit 49 9 rfl) := by
  have hsum : (∑ i : Fin 4, Finset.addDiffCount (errata49aPrintedFamily i)
      (errata49aPrintedFamily i) ((1 : ℕ) : ZMod 49)) = 31 := by
    simp only [errata49aPrintedFamily_apply]
    rw [sum_addDiffCount_generatedFamily_eq 49 9 rfl _ _ _ (by omega) (by omega)]
    rfl
  have hsum' : (∑ i : Fin 4, Finset.addDiffCount (errata49aPrintedFamily i)
      (errata49aPrintedFamily i) (1 : ZMod 49)) = 31 := by simpa using hsum
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 49 ![21, 21, 21, 21] 35
      errata49aPrintedFamily := by
    intro hGS
    have h35 := hGS.isDifferenceFamily.sum_addDiffCount_eq (by decide : (1 : ZMod 49) ≠ 0)
    omega
  exact ⟨hsum', hnotGS, fun hsl ↦ hnotGS hsl.isGoethalsSeidelDifferenceFamily⟩

/-! #### 4.4 `v = 67` Orbit Collisions and `v = 211` (`2)`) Missing `0` Representative -/

/-- Printed `(67; 28, 30, 30, 30; 51)` family (`μ = 15, H = [1, 29, 37]`). -/
def errata67PrintedFamily : Fin 4 → Finset (ZMod 67) :=
  generatedFamily 67 (zmodUnit 67 15 rfl)
    (orbitFinset 67 [1, 29, 37] [0, 1, 4, 5, 7, 11, 12, 16, 17, 19])
    (orbitFinset 67 [1, 29, 37] [2, 3, 4, 9, 12, 15, 16, 17, 19, 21])
theorem errata67PrintedFamily_def : errata67PrintedFamily =
    generatedFamily 67 (zmodUnit 67 15 rfl)
      (orbitFinset 67 [1, 29, 37] [0, 1, 4, 5, 7, 11, 12, 16, 17, 19])
      (orbitFinset 67 [1, 29, 37] [2, 3, 4, 9, 12, 15, 16, 17, 19, 21]) := by rfl
@[simp, grind =] theorem errata67PrintedFamily_apply (i : Fin 4) : errata67PrintedFamily i =
    generatedFamily 67 (zmodUnit 67 15 rfl)
      (orbitFinset 67 [1, 29, 37] [0, 1, 4, 5, 7, 11, 12, 16, 17, 19])
      (orbitFinset 67 [1, 29, 37] [2, 3, 4, 9, 12, 15, 16, 17, 19, 21]) i := by rfl

theorem errata67Printed_orbit_collisions_and_not_slide :
    (29 : ZMod 67) * 5 = 11 ∧ (29 : ZMod 67) * 19 = 15 ∧
      #(errata67PrintedFamily 0) = 25 ∧ #(errata67PrintedFamily 1) = 27 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 67 ![28, 30, 30, 30] 51 errata67PrintedFamily ∧
      ¬ HasSlideStructure 28 30 51 errata67PrintedFamily
          (zmodUnit 67 15 rfl) := by
  have hc0 : #(errata67PrintedFamily 0) = 25 := by
    simp only [errata67PrintedFamily_apply, generatedFamily_zero, card_orbitFinset_eq_popCount]
    rfl
  have hc1 : #(errata67PrintedFamily 1) = 27 := by
    simp only [errata67PrintedFamily_apply, generatedFamily_one, card_orbitFinset_eq_popCount]
    rfl
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 67 ![28, 30, 30, 30] 51
      errata67PrintedFamily := by
    intro hGS
    have h28 := hGS.isDifferenceFamily.card_block 0
    simp only [Matrix.cons_val_zero] at h28
    omega
  exact ⟨by decide, by decide, hc0, hc1, hnotGS,
    fun hsl ↦ hnotGS hsl.isGoethalsSeidelDifferenceFamily⟩

/-- Order-`15` subgroup `H = ⟨19⟩` of `(ZMod 211)ˣ` for the printed `211_2` check. -/
@[expose] def errata211H : List ℕ :=
  [1, 19, 150, 107, 134, 14, 55, 201, 21, 188, 196, 137, 71, 83, 100]

/-- Printed `v = 211` entry `2)` (`rep. 0 = [5, 10, 11, 22, 26, 29]` omitting `0`). -/
def errata211Printed2Family : Fin 4 → Finset (ZMod 211) :=
  generatedFamily 211 (zmodUnit 211 13 rfl)
    (orbitFinset 211 errata211H [5, 10, 11, 22, 26, 29])
    (orbitFinset 211 errata211H [2, 5, 7, 10, 22, 29, 43])
theorem errata211Printed2Family_def : errata211Printed2Family =
    generatedFamily 211 (zmodUnit 211 13 rfl)
      (orbitFinset 211 errata211H [5, 10, 11, 22, 26, 29])
      (orbitFinset 211 errata211H [2, 5, 7, 10, 22, 29, 43]) := by rfl
@[simp, grind =] theorem errata211Printed2Family_apply (i : Fin 4) : errata211Printed2Family i =
    generatedFamily 211 (zmodUnit 211 13 rfl)
      (orbitFinset 211 errata211H [5, 10, 11, 22, 26, 29])
      (orbitFinset 211 errata211H [2, 5, 7, 10, 22, 29, 43]) i := by rfl

theorem errata211Printed2_card_eq_90_and_not_slide :
    (0 : ZMod 211) ∉ errata211Printed2Family 0 ∧
      #(errata211Printed2Family 0) = 90 ∧
      ¬ Finset.IsGoethalsSeidelDifferenceFamily 211 ![91, 105, 105, 105] 195
          errata211Printed2Family ∧
      ¬ HasSlideStructure 91 105 195 errata211Printed2Family
          (zmodUnit 211 13 rfl) := by
  have h0 : (0 : ZMod 211) ∉ errata211Printed2Family 0 := by
    have hcert : (errata211H.all fun h ↦ [5, 10, 11, 22, 26, 29].all fun r ↦
        (h * r) % 211 != 0) = true := rfl
    rw [errata211Printed2Family_apply, generatedFamily_zero, mem_orbitFinset]
    rintro ⟨h, hh, r, hr, hzero⟩
    have hne := bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hcert h hh) r hr)
    have hval := congrArg ZMod.val hzero
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact hne hval
  have hc0 : #(errata211Printed2Family 0) = 90 := by
    simp only [errata211Printed2Family_apply, generatedFamily_zero, card_orbitFinset_eq_popCount]
    rfl
  have hnotGS : ¬ Finset.IsGoethalsSeidelDifferenceFamily 211 ![91, 105, 105, 105] 195
      errata211Printed2Family := by
    intro hGS
    have h91 := hGS.isDifferenceFamily.card_block 0
    simp only [Matrix.cons_val_zero] at h91
    omega
  exact ⟨h0, hc0, hnotGS, fun hsl ↦ hnotGS hsl.isGoethalsSeidelDifferenceFamily⟩

end Papers.arxiv_2404_14375
