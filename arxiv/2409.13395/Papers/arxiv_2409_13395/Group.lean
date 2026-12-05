module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Corentin Bodart, "A virtually nilpotent
   group whose Green series is not D-finite", arXiv:2409.13395,
   https://arxiv.org/abs/2409.13395v1, DOI: https://doi.org/10.1142/S0218196726500074. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.GreenSeries
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Bodart's Virtually Nilpotent Group `vH = H_3(ℤ) ⋊ C_2` and Generating Multiset

This module constructs the group-theoretic foundation for Corentin Bodart's counterexample
to D-finiteness of Green (cogrowth) series on virtually nilpotent groups (`arXiv:2409.13395`):

1. **The group `vH = H_3(ℤ) ⋊ C_2` (`Papers.arxiv_2409_13395.VirtHeisenberg`)**: constructed as
the
   semidirect product `TauCeti.HeisenbergGroup ℤ ⋊[swapAct] Multiplicative (ZMod 2)` via the
   coordinate-swap involution `(x, y, z) ↦ (y, x, x * y - z)`, with standard generators
   `genX`, `genY`, `genT`, defining relations, `2`- and `3`-generator presentation universal
   properties, virtual `2`-step nilpotency (`heisSubgroup`), non-nilpotency, and
   non-virtual-abelianness.
2. **Bodart's generating multiset `S = {x, x⁻¹, 8 · t}`
(`Papers.arxiv_2409_13395.bodartMultiset`)**:
   cardinality `10`, group generation predicates, and identification of the Green series of
   `{x, x⁻¹}` with `Group.multisetGreenSeries Group.intSymmetricMultiset` (hence algebraic and
   D-finite over `ℚ`).

## Main declarations

* `Papers.arxiv_2409_13395.swapAut`, `Papers.arxiv_2409_13395.swapAct`,
  `Papers.arxiv_2409_13395.VirtHeisenberg`:
  coordinate-swap automorphism on `TauCeti.HeisenbergGroup ℤ`, `Multiplicative (ZMod 2)` action,
  and semidirect product `vH = H_3(ℤ) ⋊ C_2`.
* `Papers.arxiv_2409_13395.genX`, `Papers.arxiv_2409_13395.genY`,
  `Papers.arxiv_2409_13395.genT`,
  `Papers.arxiv_2409_13395.genT_sq`, `Papers.arxiv_2409_13395.genT_inv`,
  `Papers.arxiv_2409_13395.genT_mul_genX_mul_genT`,
  `Papers.arxiv_2409_13395.commutator_genX_commutator`,
  `Papers.arxiv_2409_13395.commutator_genY_commutator`, `Papers.arxiv_2409_13395.heisLift`,
  `Papers.arxiv_2409_13395.virtHeisenbergLift`,
  `Papers.arxiv_2409_13395.virtHeisenbergLiftThree`: generators,
  presentation relations, and universal properties.
* `Papers.arxiv_2409_13395.heisSubgroup`,
  `Papers.arxiv_2409_13395.isVirtuallyTwoStepNilpotent_virtHeisenberg`,
  `Papers.arxiv_2409_13395.not_isNilpotent_virtHeisenberg`,
  `Papers.arxiv_2409_13395.not_exists_commutative_finiteIndex_virtHeisenberg`: index-`2` `2`-step
  nilpotent
  Heisenberg normal subgroup, virtual nilpotency, non-nilpotency, and non-virtual-abelianness.
* `Papers.arxiv_2409_13395.bodartMultiset`, `Papers.arxiv_2409_13395.bodartSubMultiset`,
  `Papers.arxiv_2409_13395.bodartMultiset_card`,
  `Papers.arxiv_2409_13395.isGeneratingMultiset_bodartMultiset`,
  `Papers.arxiv_2409_13395.greenSeries_bodartSubMultiset`: Bodart's generating multiset `{x, x⁻¹,
  8 · t}`
  and its cyclic sub-multiset `{x, x⁻¹}`.

## Source correspondence

* `Source_files/sec0_intro.tex`:
  * Lines 36–41 (definition, `3`- and `2`-generator presentations, and virtual `2`-step nilpotency
    of `vH = H_3(ℤ) ⋊ C_2`): `Papers.arxiv_2409_13395.VirtHeisenberg`,
    `Papers.arxiv_2409_13395.genX`,
    `Papers.arxiv_2409_13395.genY`, `Papers.arxiv_2409_13395.genT`,
    `Papers.arxiv_2409_13395.genT_sq`,
    `Papers.arxiv_2409_13395.genT_mul_genX_mul_genT`,
    `Papers.arxiv_2409_13395.commutator_genX_commutator`,
    `Papers.arxiv_2409_13395.commutator_genY_commutator`,
    `Papers.arxiv_2409_13395.virtHeisenbergLift`,
    `Papers.arxiv_2409_13395.virtHeisenbergLiftThree`,
    `Papers.arxiv_2409_13395.isVirtuallyTwoStepNilpotent_virtHeisenberg`,
    `Papers.arxiv_2409_13395.not_isNilpotent_virtHeisenberg`,
    `Papers.arxiv_2409_13395.not_exists_commutative_finiteIndex_virtHeisenberg`.
  * Lines 42–50 (`\label{thm:main}` generating multiset `S = {x, x⁻¹, 8 · t}` and Remark on
    `⟨x⟩` with `{x, x⁻¹}`): `Papers.arxiv_2409_13395.bodartMultiset`,
    `Papers.arxiv_2409_13395.bodartSubMultiset`,
    `Papers.arxiv_2409_13395.bodartMultiset_card`,
    `Papers.arxiv_2409_13395.isGeneratingMultiset_bodartMultiset`,
    `Papers.arxiv_2409_13395.greenSeries_bodartSubMultiset`,
    `Papers.arxiv_2409_13395.isAlgebraic_multisetGreenSeries_bodartSubMultiset`.
-/

@[expose] public section

open scoped commutatorElement Polynomial PowerSeries

namespace Papers.arxiv_2409_13395

/-! ### 1. The Group `vH = H_3(ℤ) ⋊ C_2` (`VirtHeisenberg`) -/

section HeisenbergGenerators

/-- First standard generator `x = (1, 0, 0)` of the integer Heisenberg group
`TauCeti.HeisenbergGroup ℤ`. -/
def heisX : TauCeti.HeisenbergGroup ℤ := ⟨1, 0, 0⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisX`. -/
theorem heisX_def : heisX = ⟨1, 0, 0⟩ := rfl

@[simp] theorem heisX_x : heisX.x = 1 := rfl
@[simp] theorem heisX_y : heisX.y = 0 := rfl
@[simp] theorem heisX_z : heisX.z = 0 := rfl

/-- Second standard generator `y = (0, 1, 0)` of `TauCeti.HeisenbergGroup ℤ`. -/
def heisY : TauCeti.HeisenbergGroup ℤ := ⟨0, 1, 0⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisY`. -/
theorem heisY_def : heisY = ⟨0, 1, 0⟩ := rfl

@[simp] theorem heisY_x : heisY.x = 0 := rfl
@[simp] theorem heisY_y : heisY.y = 1 := rfl
@[simp] theorem heisY_z : heisY.z = 0 := rfl

/-- Central commutator generator `z = (0, 0, 1) = ⁅heisX, heisY⁆` of
`TauCeti.HeisenbergGroup ℤ`. -/
def heisZ : TauCeti.HeisenbergGroup ℤ := ⟨0, 0, 1⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisZ`. -/
theorem heisZ_def : heisZ = ⟨0, 0, 1⟩ := rfl

@[simp] theorem heisZ_x : heisZ.x = 0 := rfl
@[simp] theorem heisZ_y : heisZ.y = 0 := rfl
@[simp] theorem heisZ_z : heisZ.z = 1 := rfl

private def heisXHom : Multiplicative ℤ →* TauCeti.HeisenbergGroup ℤ where
  toFun k := ⟨Multiplicative.toAdd k, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

private def heisYHom : Multiplicative ℤ →* TauCeti.HeisenbergGroup ℤ where
  toFun k := ⟨0, Multiplicative.toAdd k, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

private def heisZHom : Multiplicative ℤ →* TauCeti.HeisenbergGroup ℤ where
  toFun k := ⟨0, 0, Multiplicative.toAdd k⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

/-- Integer powers of `heisX` lie along the `x`-axis: `heisX ^ n = ⟨n, 0, 0⟩`. -/
theorem heisX_zpow (n : ℤ) : heisX ^ n = ⟨n, 0, 0⟩ := by
  have h1 : heisX = heisXHom (Multiplicative.ofAdd 1) := rfl
  rw [h1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  rfl

/-- Integer powers of `heisY` lie along the `y`-axis: `heisY ^ n = ⟨0, n, 0⟩`. -/
theorem heisY_zpow (n : ℤ) : heisY ^ n = ⟨0, n, 0⟩ := by
  have h1 : heisY = heisYHom (Multiplicative.ofAdd 1) := rfl
  rw [h1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  rfl

/-- Integer powers of `heisZ` lie along the central `z`-axis: `heisZ ^ n = ⟨0, 0, n⟩`. -/
theorem heisZ_zpow (n : ℤ) : heisZ ^ n = ⟨0, 0, n⟩ := by
  have h1 : heisZ = heisZHom (Multiplicative.ofAdd 1) := rfl
  rw [h1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  rfl

/-- The commutator of `heisX` and `heisY` is `heisZ`. -/
@[simp]
theorem commutator_heisX_heisY : ⁅heisX, heisY⁆ = heisZ := by
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq]
  ext <;> simp

/-- Every element `⟨a, b, c⟩` of `TauCeti.HeisenbergGroup ℤ` factors uniquely as
`heisZ ^ c * heisY ^ b * heisX ^ a`. -/
theorem heis_eq_zpow_mul (g : TauCeti.HeisenbergGroup ℤ) :
    heisZ ^ g.z * heisY ^ g.y * heisX ^ g.x = g := by
  rw [heisZ_zpow, heisY_zpow, heisX_zpow]
  ext <;> simp

end HeisenbergGenerators

section SemidirectConstruction

private lemma mult_zmod2_cases (p : Multiplicative (ZMod 2)) :
    p = 1 ∨ p = Multiplicative.ofAdd (1 : ZMod 2) := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a ↦ by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h (Multiplicative.toAdd p) with ha | ha
  · exact Or.inl (Multiplicative.toAdd.injective ha)
  · exact Or.inr (Multiplicative.toAdd.injective ha)

private lemma ofAdd_one_mul_self_zmod2 :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  decide

/-- The involutive automorphism `(x, y, z) ↦ (y, x, x * y - z)` of `TauCeti.HeisenbergGroup ℤ`
swapping the two non-central generators and inverting the central commutator. -/
def swapAut : MulAut (TauCeti.HeisenbergGroup ℤ) where
  toFun g := ⟨g.y, g.x, g.x * g.y - g.z⟩
  invFun g := ⟨g.y, g.x, g.x * g.y - g.z⟩
  left_inv g := by ext <;> simp; ring
  right_inv g := by ext <;> simp; ring
  map_mul' a b := by ext <;> simp; ring

/-- Evaluation formula for `Papers.arxiv_2409_13395.swapAut`. -/
theorem swapAut_apply (g : TauCeti.HeisenbergGroup ℤ) :
    swapAut g = ⟨g.y, g.x, g.x * g.y - g.z⟩ := rfl

@[simp] theorem swapAut_x (g : TauCeti.HeisenbergGroup ℤ) : (swapAut g).x = g.y := rfl
@[simp] theorem swapAut_y (g : TauCeti.HeisenbergGroup ℤ) : (swapAut g).y = g.x := rfl
@[simp] theorem swapAut_z (g : TauCeti.HeisenbergGroup ℤ) :
    (swapAut g).z = g.x * g.y - g.z := rfl

/-- `Papers.arxiv_2409_13395.swapAut` is equal to its own inverse in `MulAut`. -/
@[simp]
theorem swapAut_symm : swapAut.symm = swapAut := rfl

/-- `Papers.arxiv_2409_13395.swapAut` is an involution on `TauCeti.HeisenbergGroup ℤ`. -/
theorem swapAut_involutive : Function.Involutive swapAut := fun g ↦ by
  ext <;> simp; ring

@[simp]
theorem swapAut_swapAut (g : TauCeti.HeisenbergGroup ℤ) : swapAut (swapAut g) = g :=
  swapAut_involutive g

@[simp]
theorem swapAut_mul_self : swapAut * swapAut = 1 := by
  ext g <;> simp

@[simp]
theorem swapAut_heisX : swapAut heisX = heisY := by
  ext <;> simp

@[simp]
theorem swapAut_heisY : swapAut heisY = heisX := by
  ext <;> simp

@[simp]
theorem swapAut_heisZ : swapAut heisZ = heisZ⁻¹ := by
  ext <;> simp

/-- Action homomorphism `Multiplicative (ZMod 2) →* MulAut (TauCeti.HeisenbergGroup ℤ)` mapping
`0 ↦ 1` and `1 ↦ swapAut`. -/
def swapAct : Multiplicative (ZMod 2) →* MulAut (TauCeti.HeisenbergGroup ℤ) where
  toFun p := if Multiplicative.toAdd p = 0 then 1 else swapAut
  map_one' := rfl
  map_mul' p q := by
    rcases mult_zmod2_cases p with rfl | rfl <;>
      rcases mult_zmod2_cases q with rfl | rfl
    · simp
    · simp
    · simp
    · rw [ofAdd_one_mul_self_zmod2]
      simp [(by decide : (1 : ZMod 2) ≠ 0)]

/-- Definitional unfolding of `Papers.arxiv_2409_13395.swapAct`. -/
theorem swapAct_apply (p : Multiplicative (ZMod 2)) :
    swapAct p = if Multiplicative.toAdd p = 0 then 1 else swapAut := rfl

theorem swapAct_ofAdd_zero : swapAct (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := rfl

@[simp]
theorem swapAct_ofAdd_one : swapAct (Multiplicative.ofAdd (1 : ZMod 2)) = swapAut := rfl

/-- Bodart's virtually `2`-step nilpotent group `vH = H_3(ℤ) ⋊ C_2`, defined as the semidirect
product of `TauCeti.HeisenbergGroup ℤ` by `Multiplicative (ZMod 2)` via `swapAct`. -/
abbrev VirtHeisenberg : Type :=
  TauCeti.HeisenbergGroup ℤ ⋊[swapAct] Multiplicative (ZMod 2)

/-- Canonical injective group homomorphism `TauCeti.HeisenbergGroup ℤ →* VirtHeisenberg`. -/
def fromHeis : TauCeti.HeisenbergGroup ℤ →* VirtHeisenberg :=
  SemidirectProduct.inl

/-- Definitional unfolding of `Papers.arxiv_2409_13395.fromHeis`. -/
theorem fromHeis_def : fromHeis = SemidirectProduct.inl := rfl

@[simp]
theorem fromHeis_left (g : TauCeti.HeisenbergGroup ℤ) : (fromHeis g).left = g := rfl

@[simp]
theorem fromHeis_right (g : TauCeti.HeisenbergGroup ℤ) : (fromHeis g).right = 1 := rfl

/-- `Papers.arxiv_2409_13395.fromHeis` is injective. -/
theorem fromHeis_injective : Function.Injective fromHeis :=
  SemidirectProduct.inl_injective

/-- Generator `x = ((1, 0, 0), 1)` of `VirtHeisenberg`. -/
def genX : VirtHeisenberg := ⟨⟨1, 0, 0⟩, 1⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.genX`. -/
theorem genX_def : genX = ⟨⟨1, 0, 0⟩, 1⟩ := rfl

@[simp] theorem genX_left : genX.left = heisX := rfl
@[simp] theorem genX_right : genX.right = 1 := rfl

/-- `genX` is the image of `heisX` under `fromHeis`. -/
theorem fromHeis_heisX : fromHeis heisX = genX := rfl

/-- Generator `y = ((0, 1, 0), 1)` of `VirtHeisenberg`. -/
def genY : VirtHeisenberg := ⟨⟨0, 1, 0⟩, 1⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.genY`. -/
theorem genY_def : genY = ⟨⟨0, 1, 0⟩, 1⟩ := rfl

@[simp] theorem genY_left : genY.left = heisY := rfl
@[simp] theorem genY_right : genY.right = 1 := rfl

/-- `genY` is the image of `heisY` under `fromHeis`. -/
theorem fromHeis_heisY : fromHeis heisY = genY := rfl

/-- Involution generator `t = (1, ofAdd 1)` of `VirtHeisenberg`. -/
def genT : VirtHeisenberg := ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩

/-- Definitional unfolding of `Papers.arxiv_2409_13395.genT`. -/
theorem genT_def : genT = ⟨1, Multiplicative.ofAdd (1 : ZMod 2)⟩ := rfl

@[simp] theorem genT_left : genT.left = 1 := rfl
@[simp] theorem genT_right : genT.right = Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- Integer powers of `genX` in `VirtHeisenberg`: `genX ^ n = ⟨⟨n, 0, 0⟩, 1⟩`. -/
theorem genX_zpow (n : ℤ) : genX ^ n = ⟨⟨n, 0, 0⟩, 1⟩ := by
  rw [← fromHeis_heisX, ← map_zpow, heisX_zpow]
  rfl

/-- Integer powers of `genY` in `VirtHeisenberg`: `genY ^ n = ⟨⟨0, n, 0⟩, 1⟩`. -/
theorem genY_zpow (n : ℤ) : genY ^ n = ⟨⟨0, n, 0⟩, 1⟩ := by
  rw [← fromHeis_heisY, ← map_zpow, heisY_zpow]
  rfl

/-- Product identity `genT * genT = 1` in `VirtHeisenberg`. -/
@[simp]
theorem genT_mul_self : genT * genT = 1 :=
  SemidirectProduct.ext (by simp) ofAdd_one_mul_self_zmod2

/-- Defining involution relation `genT ^ 2 = 1` in `VirtHeisenberg`. -/
theorem genT_sq : genT ^ 2 = 1 := by
  rw [sq, genT_mul_self]

/-- Inverse of `genT` equals `genT`. -/
@[simp]
theorem genT_inv : genT⁻¹ = genT :=
  inv_eq_of_mul_eq_one_right genT_mul_self

/-- Defining conjugation relation `genT * genX * genT = genY` in `VirtHeisenberg`. -/
theorem genT_mul_genX_mul_genT : genT * genX * genT = genY :=
  SemidirectProduct.ext (by simp) (by simpa using ofAdd_one_mul_self_zmod2)

/-- Symmetric conjugation relation `genT * genY * genT = genX` in `VirtHeisenberg`. -/
theorem genT_mul_genY_mul_genT : genT * genY * genT = genX := by
  calc genT * genY * genT = genT * (genT * genX * genT) * genT := by rw [genT_mul_genX_mul_genT]
    _ = (genT * genT) * genX * (genT * genT) := by group
    _ = genX := by simp

/-- Conjugating `genX ^ n` by `genT` yields `genY ^ n` for every `n : ℤ`. -/
theorem genT_mul_genX_zpow_mul_genT (n : ℤ) : genT * genX ^ n * genT = genY ^ n := by
  have hconj : MulAut.conj genT genX = genY := by
    rw [MulAut.conj_apply, genT_inv, genT_mul_genX_mul_genT]
  calc genT * genX ^ n * genT = MulAut.conj genT (genX ^ n) := by
        rw [MulAut.conj_apply, genT_inv]
    _ = (MulAut.conj genT genX) ^ n := map_zpow (MulAut.conj genT) genX n
    _ = genY ^ n := by rw [hconj]

/-- Centrality relation `⁅genX, ⁅genX, genY⁆⁆ = 1` in `VirtHeisenberg`. -/
theorem commutator_genX_commutator : ⁅genX, ⁅genX, genY⁆⁆ = 1 := by
  rw [← fromHeis_heisX, ← fromHeis_heisY, ← map_commutatorElement, ← map_commutatorElement]
  have hz : ⁅heisX, heisY⁆ ∈ TauCeti.HeisenbergGroup.zAxis :=
    TauCeti.HeisenbergGroup.commutatorElement_mem_zAxis heisX heisY
  have h1 : ⁅heisX, ⁅heisX, heisY⁆⁆ = 1 := by
    rw [← inv_eq_one, ← commutatorElement_inv]
    exact TauCeti.HeisenbergGroup.commutatorElement_eq_one_of_mem_zAxis hz heisX
  rw [h1, map_one]

/-- Centrality relation `⁅genY, ⁅genX, genY⁆⁆ = 1` in `VirtHeisenberg`. -/
theorem commutator_genY_commutator : ⁅genY, ⁅genX, genY⁆⁆ = 1 := by
  rw [← fromHeis_heisX, ← fromHeis_heisY, ← map_commutatorElement, ← map_commutatorElement]
  have hz : ⁅heisX, heisY⁆ ∈ TauCeti.HeisenbergGroup.zAxis :=
    TauCeti.HeisenbergGroup.commutatorElement_mem_zAxis heisX heisY
  have h1 : ⁅heisY, ⁅heisX, heisY⁆⁆ = 1 := by
    rw [← inv_eq_one, ← commutatorElement_inv]
    exact TauCeti.HeisenbergGroup.commutatorElement_eq_one_of_mem_zAxis hz heisY
  rw [h1, map_one]

/-- Two-generator presentation relation `⁅genX, ⁅genX, genT * genX * genT⁻¹⁆⁆ = 1` in
`VirtHeisenberg`. -/
theorem commutator_genX_conj_genT : ⁅genX, ⁅genX, genT * genX * genT⁻¹⁆⁆ = 1 := by
  rw [genT_inv, genT_mul_genX_mul_genT]
  exact commutator_genX_commutator

end SemidirectConstruction

/-! ### Presentation Universal Properties for `H_3(ℤ)` and `vH` -/

section PresentationUniversalProperty

private lemma zpow_commutator_exchange {G : Type*} [Group G] {x y : G}
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) (a b : ℤ) :
    x ^ a * y ^ b = ⁅x, y⁆ ^ (a * b) * y ^ b * x ^ a := by
  set z : G := ⁅x, y⁆
  have hxz : Commute x z := commutatorElement_eq_one_iff_mul_comm.mp hx
  have hyz : Commute y z := commutatorElement_eq_one_iff_mul_comm.mp hy
  have hconj1 : MulAut.conj x y = z * y := by
    rw [MulAut.conj_apply]
    dsimp only [z]
    rw [commutatorElement_def]
    group
  have hconjz : ∀ k : ℕ, MulAut.conj (x ^ k) z = z := fun k ↦ by
    rw [MulAut.conj_apply, (hxz.pow_left k).eq, mul_inv_cancel_right]
  have hconj_nat : ∀ n : ℕ, MulAut.conj (x ^ n) y = z ^ n * y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, ih, map_mul, map_pow,
        show MulAut.conj x z = z from by simpa using hconjz 1, hconj1,
        ← mul_assoc, ← pow_succ]
  have hconj_int : ∀ m : ℤ, MulAut.conj (x ^ m) y = z ^ m * y := by
    intro m
    rcases m with n | n
    · simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hconj_nat n
    · rw [Int.negSucc_eq, show -(↑n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, map_inv]
      apply (MulAut.conj (x ^ (n + 1))).injective
      simp only [MulAut.apply_inv_self, map_mul, map_inv, hconj_nat (n + 1)]
      rw [map_pow, hconjz (n + 1), inv_mul_cancel_left]
  have hpow : MulAut.conj (x ^ a) (y ^ b) = z ^ (a * b) * y ^ b := by
    rw [map_zpow, hconj_int a, ((hyz.zpow_right a).symm).mul_zpow, ← zpow_mul]
  rw [MulAut.conj_apply] at hpow
  calc x ^ a * y ^ b = (x ^ a * y ^ b * (x ^ a)⁻¹) * x ^ a := by group
    _ = z ^ (a * b) * y ^ b * x ^ a := by rw [hpow]

/-- **Universal property of the integer Heisenberg presentation**
`⟨x, y | [x, [x, y]] = [y, [x, y]] = 1⟩`: for any group `G` and elements `x, y : G` commuting with
their commutator `⁅x, y⁆`, there is a canonical group homomorphism `TauCeti.HeisenbergGroup ℤ →* G`
sending `heisX ↦ x` and `heisY ↦ y`. -/
def heisLift {G : Type*} [Group G] (x y : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) :
    TauCeti.HeisenbergGroup ℤ →* G where
  toFun g := ⁅x, y⁆ ^ g.z * y ^ g.y * x ^ g.x
  map_one' := by simp
  map_mul' g₁ g₂ := by
    set z : G := ⁅x, y⁆
    have hxz : Commute x z := commutatorElement_eq_one_iff_mul_comm.mp hx
    have hyz : Commute y z := commutatorElement_eq_one_iff_mul_comm.mp hy
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z]
    symm
    calc z ^ g₁.z * y ^ g₁.y * x ^ g₁.x * (z ^ g₂.z * y ^ g₂.y * x ^ g₂.x)
        = z ^ g₁.z * y ^ g₁.y * (x ^ g₁.x * z ^ g₂.z) * y ^ g₂.y * x ^ g₂.x := by group
      _ = z ^ g₁.z * (y ^ g₁.y * z ^ g₂.z) * (x ^ g₁.x * y ^ g₂.y) * x ^ g₂.x := by
        rw [((hxz.zpow_left g₁.x).zpow_right g₂.z).eq]; group
      _ = (z ^ g₁.z * z ^ g₂.z) * y ^ g₁.y * (z ^ (g₁.x * g₂.y) * y ^ g₂.y * x ^ g₁.x) *
            x ^ g₂.x := by
        rw [((hyz.zpow_left g₁.y).zpow_right g₂.z).eq, zpow_commutator_exchange hx hy g₁.x g₂.y,
          show ⁅x, y⁆ = z from rfl]
        group
      _ = (z ^ g₁.z * z ^ g₂.z) * (y ^ g₁.y * z ^ (g₁.x * g₂.y)) *
            (y ^ g₂.y * (x ^ g₁.x * x ^ g₂.x)) := by group
      _ = (z ^ g₁.z * z ^ g₂.z * z ^ (g₁.x * g₂.y)) * (y ^ g₁.y * y ^ g₂.y) *
            (x ^ g₁.x * x ^ g₂.x) := by
        rw [((hyz.zpow_left g₁.y).zpow_right (g₁.x * g₂.y)).eq]; group
      _ = z ^ (g₁.z + g₂.z + g₁.x * g₂.y) * y ^ (g₁.y + g₂.y) * x ^ (g₁.x + g₂.x) := by
        rw [← zpow_add, ← zpow_add, ← zpow_add, ← zpow_add]

/-- Evaluation formula for `Papers.arxiv_2409_13395.heisLift`. -/
theorem heisLift_apply {G : Type*} [Group G] (x y : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) (g : TauCeti.HeisenbergGroup ℤ) :
    heisLift x y hx hy g = ⁅x, y⁆ ^ g.z * y ^ g.y * x ^ g.x := rfl

@[simp]
theorem heisLift_heisX {G : Type*} [Group G] (x y : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) :
    heisLift x y hx hy heisX = x := by
  simp [heisLift_apply]

@[simp]
theorem heisLift_heisY {G : Type*} [Group G] (x y : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) :
    heisLift x y hx hy heisY = y := by
  simp [heisLift_apply]

@[simp]
theorem heisLift_heisZ {G : Type*} [Group G] (x y : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1) :
    heisLift x y hx hy heisZ = ⁅x, y⁆ := by
  simp [heisLift_apply]

/-- Uniqueness in the universal property of `TauCeti.HeisenbergGroup ℤ`: any group homomorphism
mapping `heisX ↦ x` and `heisY ↦ y` equals `heisLift`. -/
theorem heisLift_unique {G : Type*} [Group G] {x y : G}
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1)
    {f : TauCeti.HeisenbergGroup ℤ →* G} (hfx : f heisX = x) (hfy : f heisY = y) :
    f = heisLift x y hx hy := by
  ext g
  have hfz : f heisZ = ⁅x, y⁆ := by
    rw [← commutator_heisX_heisY, map_commutatorElement, hfx, hfy]
  calc f g = f (heisZ ^ g.z * heisY ^ g.y * heisX ^ g.x) := by rw [heis_eq_zpow_mul]
    _ = ⁅x, y⁆ ^ g.z * y ^ g.y * x ^ g.x := by simp [map_mul, map_zpow, hfx, hfy, hfz]
    _ = heisLift x y hx hy g := rfl

/-- In any group `G`, if `t ^ 2 = 1` and `⁅x, ⁅x, t * x * t⁆⁆ = 1`, then `y = t * x * t`
automatically satisfies `⁅y, ⁅x, y⁆⁆ = 1` (equivalence of Bodart's `3`-generator and `2`-generator
presentations of `vH`). -/
theorem commutator_conj_of_two_gen_rel {G : Type*} [Group G] {x t : G}
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1) :
    ⁅t * x * t, ⁅x, t * x * t⁆⁆ = 1 := by
  have htt : t * t = 1 := by rwa [sq] at ht
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
  set y : G := t * x * t
  have htyt : MulAut.conj t y = x := by
    dsimp only [y]
    rw [MulAut.conj_apply, htinv]
    calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
      _ = x := by rw [htt, one_mul, mul_one]
  have htx : MulAut.conj t x = y := by
    dsimp only [y]
    rw [MulAut.conj_apply, htinv]
  have hconj_rel : MulAut.conj t ⁅x, ⁅x, y⁆⁆ = 1 := by rw [hxt, map_one]
  rw [map_commutatorElement, map_commutatorElement, htx, htyt] at hconj_rel
  have hyx_inv : ⁅y, x⁆ = ⁅x, y⁆⁻¹ := by rw [← commutatorElement_inv]
  rw [hyx_inv] at hconj_rel
  have hcomm_inv : Commute y ⁅x, y⁆⁻¹ := commutatorElement_eq_one_iff_mul_comm.mp hconj_rel
  exact commutatorElement_eq_one_iff_mul_comm.mpr (inv_inv ⁅x, y⁆ ▸ hcomm_inv.inv_right)

/-- **Universal property of the `2`-generator presentation of `VirtHeisenberg`**
`⟨x, t | [x, [x, x^t]] = t^2 = 1⟩`: for any group `G` and `x, t : G` with `t ^ 2 = 1` and
`⁅x, ⁅x, t * x * t⁆⁆ = 1`, there is a canonical group homomorphism `VirtHeisenberg →* G` mapping
`genX ↦ x`, `genY ↦ t * x * t`, and `genT ↦ t`. -/
def virtHeisenbergLift {G : Type*} [Group G] (x t : G)
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1) :
    VirtHeisenberg →* G :=
  SemidirectProduct.lift
    (heisLift x (t * x * t) hxt (commutator_conj_of_two_gen_rel ht hxt))
    { toFun := fun p ↦ if Multiplicative.toAdd p = 0 then 1 else t
      map_one' := rfl
      map_mul' := fun p q ↦ by
        have htt : t * t = 1 := by rwa [sq] at ht
        rcases mult_zmod2_cases p with rfl | rfl <;>
          rcases mult_zmod2_cases q with rfl | rfl
        · simp
        · simp
        · simp
        · rw [ofAdd_one_mul_self_zmod2]
          simp [(by decide : (1 : ZMod 2) ≠ 0), htt] }
    fun p ↦ by
      have htt : t * t = 1 := by rwa [sq] at ht
      have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right htt
      rcases mult_zmod2_cases p with rfl | rfl
      · ext g
        simp
      · have hcomm_yx : ⁅t * x * t, ⁅t * x * t, x⁆⁆ = 1 := by
          rw [← commutatorElement_inv x (t * x * t)]
          have h1 : Commute (t * x * t) ⁅x, t * x * t⁆ :=
            commutatorElement_eq_one_iff_mul_comm.mp (commutator_conj_of_two_gen_rel ht hxt)
          exact commutatorElement_eq_one_iff_mul_comm.mpr h1.inv_right
        have hcomm_xx : ⁅x, ⁅t * x * t, x⁆⁆ = 1 := by
          rw [← commutatorElement_inv x (t * x * t)]
          have h1 : Commute x ⁅x, t * x * t⁆ := commutatorElement_eq_one_iff_mul_comm.mp hxt
          exact commutatorElement_eq_one_iff_mul_comm.mpr h1.inv_right
        refine (heisLift_unique hcomm_yx hcomm_xx ?_ ?_).trans
          (heisLift_unique hcomm_yx hcomm_xx ?_ ?_).symm
        · simp
        · simp
        · simp [(by decide : (1 : ZMod 2) ≠ 0), htinv]
        · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            MonoidHom.coe_mk, heisLift_heisY]
          change ((if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1 else t) *
            (t * x * t) *
            (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0 then 1 else t)⁻¹) = x
          simp only [toAdd_ofAdd, (by decide : (1 : ZMod 2) ≠ 0), ↓reduceIte, htinv]
          calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
            _ = x := by rw [htt, one_mul, mul_one]

@[simp]
theorem virtHeisenbergLift_genX {G : Type*} [Group G] (x t : G)
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1) :
    virtHeisenbergLift x t ht hxt genX = x := by
  change virtHeisenbergLift x t ht hxt (SemidirectProduct.inl heisX) = x
  simp [virtHeisenbergLift]

@[simp]
theorem virtHeisenbergLift_genY {G : Type*} [Group G] (x t : G)
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1) :
    virtHeisenbergLift x t ht hxt genY = t * x * t := by
  change virtHeisenbergLift x t ht hxt (SemidirectProduct.inl heisY) = t * x * t
  simp [virtHeisenbergLift]

@[simp]
theorem virtHeisenbergLift_genT {G : Type*} [Group G] (x t : G)
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1) :
    virtHeisenbergLift x t ht hxt genT = t := by
  change virtHeisenbergLift x t ht hxt
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 2))) = t
  rw [virtHeisenbergLift, SemidirectProduct.lift_inr]
  simp [(by decide : (1 : ZMod 2) ≠ 0)]

/-- Uniqueness in the universal property of `VirtHeisenberg`: any group homomorphism mapping
`genX ↦ x` and `genT ↦ t` equals `virtHeisenbergLift`. -/
theorem virtHeisenbergLift_unique {G : Type*} [Group G] {x t : G}
    (ht : t ^ 2 = 1) (hxt : ⁅x, ⁅x, t * x * t⁆⁆ = 1)
    {F : VirtHeisenberg →* G} (hFx : F genX = x) (hFt : F genT = t) :
    F = virtHeisenbergLift x t ht hxt := by
  apply SemidirectProduct.hom_ext
  · rw [virtHeisenbergLift, SemidirectProduct.lift_comp_inl]
    apply heisLift_unique hxt (commutator_conj_of_two_gen_rel ht hxt)
    · exact hFx
    · change F genY = t * x * t
      rw [← genT_mul_genX_mul_genT, map_mul, map_mul, hFt, hFx]
  · refine MonoidHom.ext fun p ↦ ?_
    rcases mult_zmod2_cases p with rfl | rfl
    · simp
    · change F genT = virtHeisenbergLift x t ht hxt genT
      rw [hFt, virtHeisenbergLift_genT]

/-- **Universal property of the `3`-generator presentation of `VirtHeisenberg`**
`⟨x, y, t | [x, [x, y]] = [y, [x, y]] = t ^ 2 = 1, t * x * t = y⟩`: for any group `G` and
`x, y, t : G` satisfying the defining relations, there is a canonical group homomorphism
`VirtHeisenberg →* G` mapping `genX ↦ x`, `genY ↦ y`, and `genT ↦ t`. -/
def virtHeisenbergLiftThree {G : Type*} [Group G] (x y t : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (_hy : ⁅y, ⁅x, y⁆⁆ = 1)
    (ht : t ^ 2 = 1) (htx : t * x * t = y) : VirtHeisenberg →* G :=
  virtHeisenbergLift x t ht (htx.symm ▸ hx)

@[simp]
theorem virtHeisenbergLiftThree_genX {G : Type*} [Group G] (x y t : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1)
    (ht : t ^ 2 = 1) (htx : t * x * t = y) :
    virtHeisenbergLiftThree x y t hx hy ht htx genX = x :=
  virtHeisenbergLift_genX x t ht (htx.symm ▸ hx)

@[simp]
theorem virtHeisenbergLiftThree_genY {G : Type*} [Group G] (x y t : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1)
    (ht : t ^ 2 = 1) (htx : t * x * t = y) :
    virtHeisenbergLiftThree x y t hx hy ht htx genY = y :=
  (virtHeisenbergLift_genY x t ht (htx.symm ▸ hx)).trans htx

@[simp]
theorem virtHeisenbergLiftThree_genT {G : Type*} [Group G] (x y t : G)
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1)
    (ht : t ^ 2 = 1) (htx : t * x * t = y) :
    virtHeisenbergLiftThree x y t hx hy ht htx genT = t :=
  virtHeisenbergLift_genT x t ht (htx.symm ▸ hx)

/-- Uniqueness in the `3`-generator presentation universal property of `VirtHeisenberg`. -/
theorem virtHeisenbergLiftThree_unique {G : Type*} [Group G] {x y t : G}
    (hx : ⁅x, ⁅x, y⁆⁆ = 1) (hy : ⁅y, ⁅x, y⁆⁆ = 1)
    (ht : t ^ 2 = 1) (htx : t * x * t = y)
    {F : VirtHeisenberg →* G} (hFx : F genX = x) (hFt : F genT = t) :
    F = virtHeisenbergLiftThree x y t hx hy ht htx :=
  virtHeisenbergLift_unique ht (htx.symm ▸ hx) hFx hFt

end PresentationUniversalProperty

/-! ### Virtual `2`-Step Nilpotency, Non-Nilpotency, and Non-Virtual-Abelianness -/

section NilpotencyStructure

/-- The second term of the lower central series of `TauCeti.HeisenbergGroup ℤ` is trivial. -/
theorem lowerCentralSeries_two_heisenbergInt :
    (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).lowerCentralSeries 2 = ⊥ := by
  have h1 : (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).lowerCentralSeries 1 ≤
      Subgroup.center (TauCeti.HeisenbergGroup ℤ) := by
    rw [Subgroup.top_lowerCentralSeries_one, TauCeti.HeisenbergGroup.commutator_eq_zAxis]
    exact TauCeti.HeisenbergGroup.zAxis_le_center
  exact Subgroup.lowerCentralSeries_succ_eq_bot _ h1

/-- `TauCeti.HeisenbergGroup ℤ` is a nilpotent group. -/
instance instIsNilpotentHeisenbergInt : Group.IsNilpotent (TauCeti.HeisenbergGroup ℤ) :=
  Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨2, lowerCentralSeries_two_heisenbergInt⟩

/-- The nilpotency class of `TauCeti.HeisenbergGroup ℤ` is exactly `2`. -/
theorem nilpotencyClass_heisenbergInt :
    Group.nilpotencyClass (TauCeti.HeisenbergGroup ℤ) = 2 := by
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
      lowerCentralSeries_two_heisenbergInt
  · by_contra! hlt
    have hle1 : Group.nilpotencyClass (TauCeti.HeisenbergGroup ℤ) ≤ 1 := by omega
    have hbot : (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).lowerCentralSeries 1 = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle1
    rw [Subgroup.top_lowerCentralSeries_one, TauCeti.HeisenbergGroup.commutator_eq_zAxis] at hbot
    have hmem : heisZ ∈ (⊥ : Subgroup (TauCeti.HeisenbergGroup ℤ)) :=
      hbot ▸ (by simp : heisZ ∈ TauCeti.HeisenbergGroup.zAxis)
    rw [Subgroup.mem_bot] at hmem
    have hz := congrArg TauCeti.HeisenbergGroup.z hmem
    simp at hz

/-- The index-`2` normal Heisenberg subgroup `ker rightHom` inside `VirtHeisenberg`. -/
def heisSubgroup : Subgroup VirtHeisenberg :=
  SemidirectProduct.rightHom.ker

/-- Definitional unfolding of `Papers.arxiv_2409_13395.heisSubgroup`. -/
theorem heisSubgroup_def : heisSubgroup = SemidirectProduct.rightHom.ker := rfl

@[simp]
theorem mem_heisSubgroup_iff {g : VirtHeisenberg} :
    g ∈ heisSubgroup ↔ g.right = 1 :=
  Iff.rfl

/-- `heisSubgroup` equals the range of `fromHeis`. -/
theorem range_fromHeis_eq_heisSubgroup :
    fromHeis.range = heisSubgroup :=
  SemidirectProduct.range_inl_eq_ker_rightHom

/-- `heisSubgroup` is a normal subgroup of `VirtHeisenberg`. -/
instance instNormalHeisSubgroup : heisSubgroup.Normal := by
  rw [heisSubgroup_def]
  infer_instance

/-- `heisSubgroup` has index `2` in `VirtHeisenberg`. -/
theorem heisSubgroup_index : heisSubgroup.index = 2 := by
  rw [heisSubgroup_def, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ SemidirectProduct.rightHom_surjective,
    Nat.card_congr (Subgroup.topEquiv.toEquiv.trans Multiplicative.toAdd), Nat.card_zmod]

/-- `heisSubgroup` has finite index in `VirtHeisenberg`. -/
instance instFiniteIndexHeisSubgroup : heisSubgroup.FiniteIndex :=
  ⟨by rw [heisSubgroup_index]; decide⟩

/-- Explicit group isomorphism `TauCeti.HeisenbergGroup ℤ ≃* heisSubgroup`. -/
noncomputable def heisSubgroupMulEquiv : TauCeti.HeisenbergGroup ℤ ≃* heisSubgroup :=
  MulEquiv.ofBijective (fromHeis.codRestrict heisSubgroup fun g ↦ by simp)
    ⟨fun a b h ↦ fromHeis_injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ ↦ ⟨y.left, Subtype.ext (SemidirectProduct.ext rfl hy.symm)⟩⟩

/-- The second term of the lower central series of `heisSubgroup` vanishes. -/
theorem lowerCentralSeries_two_heisSubgroup :
    heisSubgroup.lowerCentralSeries 2 = ⊥ := by
  have hmap : (⊤ : Subgroup (TauCeti.HeisenbergGroup ℤ)).map fromHeis = heisSubgroup := by
    rw [Subgroup.map_top, range_fromHeis_eq_heisSubgroup]
  rw [← hmap, ← Subgroup.map_lowerCentralSeries, lowerCentralSeries_two_heisenbergInt,
    Subgroup.map_bot]

/-- `heisSubgroup` is nilpotent (of class `2`). -/
instance instIsNilpotentHeisSubgroup : Group.IsNilpotent heisSubgroup :=
  Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot lowerCentralSeries_two_heisSubgroup

/-- The nilpotency class of `heisSubgroup` is `2`. -/
theorem nilpotencyClass_heisSubgroup : Group.nilpotencyClass heisSubgroup = 2 := by
  have htop : (⊤ : Subgroup heisSubgroup).lowerCentralSeries 2 = ⊥ := by
    rw [← Subgroup.map_subtype_inj, Subgroup.map_bot, Subgroup.top_subtype_lowerCentralSeries]
    exact lowerCentralSeries_two_heisSubgroup
  apply le_antisymm
  · exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp htop
  · by_contra! hlt
    have hle1 : Group.nilpotencyClass heisSubgroup ≤ 1 := by omega
    have hbot : heisSubgroup.lowerCentralSeries 1 = ⊥ :=
      Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le hle1
    have hcomm_mem : ⁅genX, genY⁆ ∈ heisSubgroup.lowerCentralSeries 1 := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
      exact Subgroup.commutator_mem_commutator (by simp) (by simp)
    rw [hbot, Subgroup.mem_bot] at hcomm_mem
    have hz : (fromHeis heisZ).left.z = (1 : VirtHeisenberg).left.z := by
      rw [← commutator_heisX_heisY, map_commutatorElement, fromHeis_heisX, fromHeis_heisY,
        hcomm_mem]
    simp at hz

/-- `VirtHeisenberg` is virtually nilpotent. -/
theorem isVirtuallyNilpotent_virtHeisenberg : Group.IsVirtuallyNilpotent VirtHeisenberg :=
  ⟨heisSubgroup, inferInstance, inferInstance⟩

private def iterCommGenT : ℕ → VirtHeisenberg
  | 0 => genX
  | n + 1 => ⁅genT, iterCommGenT n⁆

private lemma iterCommGenT_mem_lowerCentralSeries (n : ℕ) :
    iterCommGenT n ∈ (⊤ : Subgroup VirtHeisenberg).lowerCentralSeries n := by
  induction n with
  | zero => simp [iterCommGenT]
  | succ n ih =>
    simp only [iterCommGenT, Subgroup.lowerCentralSeries_succ]
    rw [← commutatorElement_inv]
    exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator ih (Subgroup.mem_top genT))

private lemma iterCommGenT_right_and_diff (n : ℕ) :
    (iterCommGenT n).right = 1 ∧
      (iterCommGenT n).left.x - (iterCommGenT n).left.y = (-2 : ℤ) ^ n := by
  induction n with
  | zero => simp [iterCommGenT]
  | succ n ih =>
    obtain ⟨hr, hdiff⟩ := ih
    set a := iterCommGenT n
    have ha_eq : a = ⟨a.left, 1⟩ := SemidirectProduct.ext rfl hr
    have hcomm : ⁅genT, a⁆ = ⟨swapAut a.left * a.left⁻¹, 1⟩ := by
      rw [commutatorElement_def, genT_inv]
      refine SemidirectProduct.ext ?_ ?_
      · conv_lhs => rw [ha_eq]
        simp
      · conv_lhs => rw [ha_eq]
        simpa using ofAdd_one_mul_self_zmod2
    change (⁅genT, a⁆).right = 1 ∧
      (⁅genT, a⁆).left.x - (⁅genT, a⁆).left.y = (-2 : ℤ) ^ (n + 1)
    rw [hcomm]
    refine ⟨rfl, ?_⟩
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y, swapAut_x, swapAut_y]
    rw [pow_succ, ← hdiff]
    ring

/-- `VirtHeisenberg` is **not** nilpotent: iterated commutators `⁅genT, ⁅genT, …, genX⁆⁆` have
`x - y = (-2) ^ n ≠ 0` and therefore never reach `1`. -/
theorem not_isNilpotent_virtHeisenberg : ¬ Group.IsNilpotent VirtHeisenberg := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  rintro ⟨n, hn⟩
  have hmem : iterCommGenT n ∈ (⊥ : Subgroup VirtHeisenberg) :=
    hn ▸ iterCommGenT_mem_lowerCentralSeries n
  rw [Subgroup.mem_bot] at hmem
  have hdiff := (iterCommGenT_right_and_diff n).2
  rw [hmem] at hdiff
  simp only [SemidirectProduct.one_left, TauCeti.HeisenbergGroup.one_x,
    TauCeti.HeisenbergGroup.one_y, sub_self] at hdiff
  exact pow_ne_zero n (by decide : (-2 : ℤ) ≠ 0) hdiff.symm

private lemma exists_pos_pow_mem_of_finiteIndex {G : Type*} [Group G] (A : Subgroup G)
    [A.FiniteIndex] (g : G) : ∃ m : ℕ, 1 ≤ m ∧ g ^ m ∈ A := by
  have hfin : Finite (G ⧸ A) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ ↦ (QuotientGroup.mk (g ^ k) : G ⧸ A))
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  refine ⟨j - i, by omega, ?_⟩
  have hdiv : (g ^ i)⁻¹ * g ^ j ∈ A := QuotientGroup.eq.mp heq
  have hpow : (g ^ i)⁻¹ * g ^ j = g ^ (j - i) := by
    calc (g ^ i)⁻¹ * g ^ j = (g ^ i)⁻¹ * (g ^ i * g ^ (j - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hij.le]
      _ = g ^ (j - i) := inv_mul_cancel_left _ _
  rwa [hpow] at hdiv

/-- `VirtHeisenberg` is **not** virtually abelian: no finite-index subgroup of `VirtHeisenberg`
is commutative. -/
theorem not_exists_commutative_finiteIndex_virtHeisenberg :
    ¬ ∃ A : Subgroup VirtHeisenberg, IsMulCommutative A ∧ A.FiniteIndex := by
  rintro ⟨A, hcomm, hfi⟩
  obtain ⟨m, hm, hxm⟩ := @exists_pos_pow_mem_of_finiteIndex _ _ A hfi genX
  obtain ⟨k, hk, hyk⟩ := @exists_pos_pow_mem_of_finiteIndex _ _ A hfi genY
  let xm : A := ⟨genX ^ m, hxm⟩
  let yk : A := ⟨genY ^ k, hyk⟩
  have hmul : xm * yk = yk * xm := mul_comm' xm yk
  have hval : genX ^ (m : ℤ) * genY ^ (k : ℤ) = genY ^ (k : ℤ) * genX ^ (m : ℤ) := by
    simpa [xm, yk, zpow_natCast] using congrArg Subtype.val hmul
  rw [genX_zpow, genY_zpow] at hval
  have hz := congrArg (fun u : VirtHeisenberg ↦ u.left.z) hval
  simp only [SemidirectProduct.mul_left, map_one, MulAut.one_apply,
    TauCeti.HeisenbergGroup.mul_z, zero_add, mul_zero] at hz
  have hpos : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos (by exact_mod_cast hm) (by exact_mod_cast hk)
  omega

/-- Complete structural summary for `VirtHeisenberg`: it is virtually nilpotent via an index-`2`
normal subgroup isomorphic to `TauCeti.HeisenbergGroup ℤ` of nilpotency class `2`, while
`VirtHeisenberg` itself is neither nilpotent nor virtually abelian. -/
theorem isVirtuallyTwoStepNilpotent_virtHeisenberg :
    Group.IsVirtuallyNilpotent VirtHeisenberg ∧
      ¬ Group.IsNilpotent VirtHeisenberg ∧
      (∃ N : Subgroup VirtHeisenberg,
        N.Normal ∧ N.index = 2 ∧ Nonempty (TauCeti.HeisenbergGroup ℤ ≃* N) ∧
          N.lowerCentralSeries 2 = ⊥) :=
  ⟨isVirtuallyNilpotent_virtHeisenberg, not_isNilpotent_virtHeisenberg,
    ⟨heisSubgroup, inferInstance, heisSubgroup_index, ⟨heisSubgroupMulEquiv⟩,
      lowerCentralSeries_two_heisSubgroup⟩⟩

end NilpotencyStructure

/-! ### 2. Bodart's Generating Multiset `S = {x, x⁻¹, t, t, t, t, t, t, t, t}` -/

section BodartMultiset

/-- The cyclic sub-multiset `{genX, genX⁻¹}` of `VirtHeisenberg`. -/
def bodartSubMultiset : Multiset VirtHeisenberg :=
  {genX, genX⁻¹}

/-- Definitional unfolding of `Papers.arxiv_2409_13395.bodartSubMultiset`. -/
theorem bodartSubMultiset_def : bodartSubMultiset = {genX, genX⁻¹} := rfl

/-- Bodart's `10`-element generating multiset `S = {genX, genX⁻¹} + 8 • {genT}` of
`VirtHeisenberg`. -/
def bodartMultiset : Multiset VirtHeisenberg :=
  {genX, genX⁻¹} + 8 • {genT}

/-- Definitional unfolding of `Papers.arxiv_2409_13395.bodartMultiset`. -/
theorem bodartMultiset_def : bodartMultiset = {genX, genX⁻¹} + 8 • {genT} := rfl

/-- Decomposition `bodartMultiset = bodartSubMultiset + 8 • {genT}`. -/
theorem bodartMultiset_eq_add_nsmul :
    bodartMultiset = bodartSubMultiset + 8 • {genT} := rfl

/-- `bodartSubMultiset` has cardinality `2`. -/
@[simp]
theorem bodartSubMultiset_card : bodartSubMultiset.card = 2 := by
  simp [bodartSubMultiset_def]

/-- `bodartMultiset` has cardinality `10`. -/
@[simp]
theorem bodartMultiset_card : bodartMultiset.card = 10 := by
  simp [bodartMultiset_def]

/-- `bodartSubMultiset = {genX, genX⁻¹}` has no duplicate elements (`genX ≠ genX⁻¹`). -/
theorem nodup_bodartSubMultiset : bodartSubMultiset.Nodup := by
  rw [bodartSubMultiset_def, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton]
  refine ⟨fun h ↦ ?_, Multiset.nodup_singleton _⟩
  have hx := congrArg (fun g : VirtHeisenberg ↦ g.left.x) h
  simp at hx

/-- `bodartSubMultiset` is disjoint from `{genT}`. -/
theorem disjoint_bodartSubMultiset_genT :
    ∀ g ∈ bodartSubMultiset, g ∉ ({genT} : Multiset VirtHeisenberg) := by
  intro g hg hgt
  rw [Multiset.mem_singleton] at hgt
  subst hgt
  rw [bodartSubMultiset_def, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hg
  rcases hg with h | h <;>
    { have hr := congrArg SemidirectProduct.right h
      simp [(by decide : (1 : ZMod 2) ≠ 0)] at hr }

/-- `{genX, genX⁻¹} + {genT}` generates `VirtHeisenberg` as a group. -/
theorem isGeneratingMultiset_bodartSubMultiset_add_genT :
    Group.IsGeneratingMultiset (bodartSubMultiset + {genT}) := by
  rw [Group.isGeneratingMultiset_iff, eq_top_iff]
  set H := Subgroup.closure {g : VirtHeisenberg | g ∈ bodartSubMultiset + {genT}}
  have hX : genX ∈ H := Subgroup.subset_closure (by simp [bodartSubMultiset_def])
  have hT : genT ∈ H := Subgroup.subset_closure (by simp [bodartSubMultiset_def])
  have hY : genY ∈ H := by
    rw [← genT_mul_genX_mul_genT]
    exact H.mul_mem (H.mul_mem hT hX) hT
  have hZ : fromHeis heisZ ∈ H := by
    rw [← commutator_heisX_heisY, map_commutatorElement, fromHeis_heisX, fromHeis_heisY,
      commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hX hY) (H.inv_mem hX)) (H.inv_mem hY)
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  refine H.mul_mem ?_ ?_
  · change fromHeis g.left ∈ H
    rw [← heis_eq_zpow_mul g.left, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
      fromHeis_heisX, fromHeis_heisY]
    exact H.mul_mem (H.mul_mem (H.zpow_mem hZ _) (H.zpow_mem hY _)) (H.zpow_mem hX _)
  · rcases mult_zmod2_cases g.right with hr | hr
    · rw [hr, map_one]
      exact H.one_mem
    · rw [hr]
      exact hT

/-- Bodart's `10`-element multiset `bodartMultiset = {genX, genX⁻¹} + 8 • {genT}` generates
`VirtHeisenberg`. -/
theorem isGeneratingMultiset_bodartMultiset :
    Group.IsGeneratingMultiset bodartMultiset := by
  rw [Group.isGeneratingMultiset_iff]
  have hgen := Group.isGeneratingMultiset_iff.mp isGeneratingMultiset_bodartSubMultiset_add_genT
  refine eq_top_iff.mpr (hgen ▸ Subgroup.closure_mono fun g hg ↦ ?_)
  rw [Set.mem_ofPred_eq] at hg ⊢
  rw [bodartMultiset_eq_add_nsmul]
  rcases Multiset.mem_add.mp hg with hsub | ht
  · exact Multiset.mem_add.mpr (Or.inl hsub)
  · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_nsmul.mpr ⟨by decide, ht⟩))

/-- Canonical injective homomorphism `Multiplicative ℤ →* VirtHeisenberg` sending `ofAdd k` to
`genX ^ k = ⟨⟨k, 0, 0⟩, 1⟩`. -/
def intToVirtHeisenberg : Multiplicative ℤ →* VirtHeisenberg where
  toFun k := ⟨⟨Multiplicative.toAdd k, 0, 0⟩, 1⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

/-- Definitional unfolding of `Papers.arxiv_2409_13395.intToVirtHeisenberg`. -/
theorem intToVirtHeisenberg_apply (k : Multiplicative ℤ) :
    intToVirtHeisenberg k = ⟨⟨Multiplicative.toAdd k, 0, 0⟩, 1⟩ := rfl

/-- `Papers.arxiv_2409_13395.intToVirtHeisenberg` is injective. -/
theorem intToVirtHeisenberg_injective : Function.Injective intToVirtHeisenberg := by
  intro a b h
  exact Multiplicative.toAdd.injective (congrArg (fun g : VirtHeisenberg ↦ g.left.x) h)

/-- The Green series of `VirtHeisenberg` with respect to `{genX, genX⁻¹}` equals the Green series
of `Multiplicative ℤ` with respect to `Group.intSymmetricMultiset`. -/
theorem greenSeries_bodartSubMultiset :
    Group.multisetGreenSeries bodartSubMultiset =
      Group.multisetGreenSeries Group.intSymmetricMultiset := by
  have hinv : intToVirtHeisenberg (Multiplicative.ofAdd (-1 : ℤ)) = genX⁻¹ := by
    refine SemidirectProduct.ext ?_ rfl
    ext <;> simp [intToVirtHeisenberg_apply]
  have hmap : Group.intSymmetricMultiset.map intToVirtHeisenberg = bodartSubMultiset := by
    rw [Group.intSymmetricMultiset_def, bodartSubMultiset_def, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, hinv]
    rfl
  rw [← hmap]
  exact Group.multisetGreenSeries_map_of_injective intToVirtHeisenberg_injective _

/-- The rational Green series of `bodartSubMultiset = {genX, genX⁻¹}` is algebraic over `ℚ[X]`. -/
theorem isAlgebraic_multisetGreenSeries_bodartSubMultiset :
    IsAlgebraic (Polynomial ℚ)
      ((Group.multisetGreenSeries bodartSubMultiset).map (Int.castRingHom ℚ)) := by
  rw [greenSeries_bodartSubMultiset]
  exact Group.isAlgebraic_multisetGreenSeries_intSymmetric

/-- The rational Green series of `bodartSubMultiset = {genX, genX⁻¹}` is D-finite over `ℚ`. -/
theorem isDFinite_multisetGreenSeries_bodartSubMultiset :
    PowerSeries.IsDFinite ℚ
      ((Group.multisetGreenSeries bodartSubMultiset).map (Int.castRingHom ℚ)) := by
  rw [greenSeries_bodartSubMultiset]
  exact Group.isDFinite_multisetGreenSeries_intSymmetric

end BodartMultiset

end Papers.arxiv_2409_13395
