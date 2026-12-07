module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Đoković, "Two classes of
   Hadamard matrices of Goethals-Seidel type", arXiv:2404.14375,
   https://arxiv.org/abs/2404.14375v3. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14375.Defs

import Mathlib.Tactic.FinCases

/-!
# Section 4: Goethals–Seidel Difference Families and Hadamard Matrices with Slide Structure

This module formalizes Section 4 ("Hadamard matrices with slide structure", `main.tex`,
lines 549–637) of Dragomir Ž. Đoković, *"Two classes of Hadamard matrices of Goethals-Seidel
type"* (`arXiv:2404.14375v3`), together with the slide-structure classification of the two
`v = 79` families (`main.tex`, lines 369–374) and the printed `μ = 12` family for
`(91; 36, 45, 45, 45; 80)` (`main.tex`, lines 410–412):

1. **Repeated-block replacement theorem** (`main.tex`, lines 553–555): over any finite abelian
   additive group `G`, if `X : Fin 4 → Finset G` is a Goethals–Seidel difference family with
   `X 3 = -(X 1)`, replacing block `3` by `X 1` yields a Goethals–Seidel difference family
   `![X 0, X 1, X 2, X 1]` with repeated blocks `1` and `3`.
2. **Slide-structure difference families and Hadamard matrices of order `4 * v`**:
   kernel-certified verification of all slide-structure difference families for
   `v ∈ {25, 27, 31, 43, 49, 61, 67, 73, 79, 91, 129, 211}`, including subgroup orders
   `#⟨2⟩ = 9` in `(ZMod 73)ˣ` and `#⟨19⟩ = 15` in `(ZMod 211)ˣ`, block symmetries `(s*)` and
   `(*s)`, and the three `X 3 = -(X 1)` repeated-block Goethals–Seidel families (`v = 25, 61, 73`).

Every declaration in this module is proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_14375

open scoped BigOperators Pointwise Matrix Finset

/-! ### 1. Repeated-Block Replacement When `X 3 = -X 1` (`main.tex`, lines 553–555) -/

private lemma addDiffCount_neg_self {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (g : G) :
    Finset.addDiffCount (-A) (-A) g = Finset.addDiffCount A A g := by
  let e : G ≃+ G := AddEquiv.neg G
  have hmap : A.map e.toEmbedding = -A := by ext x; simp [e]
  calc Finset.addDiffCount (-A) (-A) g
      = Finset.addDiffCount (A.map e.toEmbedding) (A.map e.toEmbedding) (e (-g)) := by
          rw [hmap]; exact congrArg _ (neg_neg g).symm
    _ = Finset.addDiffCount A A (-g) := Finset.addDiffCount_map_addEquiv e A A (-g)
    _ = Finset.addDiffCount A A g := Finset.addDiffCount_neg A g

/-- Over any finite abelian group `G`, if `X` is a Goethals–Seidel difference family with
`X 3 = -(X 1)`, replacing `X 3` by `X 1` produces a Goethals–Seidel difference family with
updated parameter tuple `Function.update k 3 (k 1)` and repeated blocks `1` and `3`. -/
theorem isGoethalsSeidelDifferenceFamily_replace_block_three_update
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) (hneg : X 3 = -(X 1)) :
    Finset.IsGoethalsSeidelDifferenceFamily v (Function.update k 3 (k 1)) lam
        ![X 0, X 1, X 2, X 1] ∧
      (![X 0, X 1, X 2, X 1] : Fin 4 → Finset G) 1 =
        (![X 0, X 1, X 2, X 1] : Fin 4 → Finset G) 3 := by
  have hdf := hX.isDifferenceFamily
  have hk31 : k 3 = k 1 := by
    rw [← hdf.card_block 3, ← hdf.card_block 1, hneg, Finset.card_neg]
  have hupd : Function.update k 3 (k 1) = k := by
    ext i; fin_cases i <;> simp [hk31]
  refine ⟨?_, rfl⟩
  rw [hupd, Finset.isGoethalsSeidelDifferenceFamily_iff, Finset.isDifferenceFamily_iff]
  refine ⟨⟨hdf.card_group, fun i ↦ ?_, fun g hg ↦ ?_⟩, hX.order_eq⟩
  · fin_cases i
    · exact hdf.card_block 0
    · exact hdf.card_block 1
    · exact hdf.card_block 2
    · simpa [hk31] using hdf.card_block 1
  · have hs := hdf.sum_addDiffCount_eq hg
    rw [Fin.sum_univ_four] at hs ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rwa [hneg, addDiffCount_neg_self] at hs

/-- Over any finite abelian group `G`, if `X` is a Goethals–Seidel difference family with
`X 3 = -(X 1)`, then `k 3 = k 1` automatically and `![X 0, X 1, X 2, X 1]` is a Goethals–Seidel
difference family with the same parameter tuple `k` and repeated blocks `1` and `3`. -/
theorem isGoethalsSeidelDifferenceFamily_replace_block_three
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ} {X : Fin 4 → Finset G}
    (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) (hneg : X 3 = -(X 1)) :
    Finset.IsGoethalsSeidelDifferenceFamily v k lam ![X 0, X 1, X 2, X 1] ∧
      (![X 0, X 1, X 2, X 1] : Fin 4 → Finset G) 1 =
        (![X 0, X 1, X 2, X 1] : Fin 4 → Finset G) 3 := by
  have hdf := hX.isDifferenceFamily
  have hk31 : k 3 = k 1 := by
    rw [← hdf.card_block 3, ← hdf.card_block 1, hneg, Finset.card_neg]
  have hupd : Function.update k 3 (k 1) = k := by
    ext i; fin_cases i <;> simp [hk31]
  simpa only [hupd] using isGoethalsSeidelDifferenceFamily_replace_block_three_update hX hneg

/-- Cyclic `ZMod v` specialization: a slide-structure pair `(X, μ)` satisfying `X 3 = -(X 1)`
induces a repeated-block Goethals–Seidel difference family `![X 0, X 1, X 2, X 1]` and an
associated Hadamard matrix of order `4 * v`. -/
theorem HasSlideStructure.repeated_block_goethalsSeidel {v : ℕ} [NeZero v] {k₀ k lam : ℕ}
    {X : Fin 4 → Finset (ZMod v)} {μ : (ZMod v)ˣ}
    (h : HasSlideStructure k₀ k lam X μ) (hneg : X 3 = -(X 1)) :
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam ![X 0, X 1, X 2, X 1] ∧
      (![X 0, X 1, X 2, X 1] : Fin 4 → Finset (ZMod v)) 1 =
        (![X 0, X 1, X 2, X 1] : Fin 4 → Finset (ZMod v)) 3 ∧
      (cyclicGSMatrix ![X 0, X 1, X 2, X 1]).IsHadamard := by
  obtain ⟨hGS, hrep⟩ :=
    isGoethalsSeidelDifferenceFamily_replace_block_three h.isGoethalsSeidelDifferenceFamily hneg
  exact ⟨hGS, hrep, Papers.arxiv_2404_14375.isHadamard_cyclicGSMatrix hGS⟩

private lemma orderOf_zmodUnit_eq {v u n : ℕ} (hv : 1 < v) (hu : Nat.Coprime u v) (hn : 0 < n)
    (hpow : (u ^ n) % v = 1)
    (hdiv : ((List.range n).all fun d ↦ (n % d != 0) || ((u ^ d) % v != 1)) = true) :
    orderOf (zmodUnit v u hu) = n := by
  let _ : Fact (1 < v) := ⟨hv⟩
  let _ : NeZero v := ⟨by omega⟩
  let μ := zmodUnit v u hu
  have hμn : μ ^ n = 1 := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, val_zmodUnit, ← Nat.cast_pow, ← ZMod.natCast_mod, hpow,
      Nat.cast_one, Units.val_one]
  have hdvd : orderOf μ ∣ n := orderOf_dvd_of_pow_eq_one hμn
  have hle : orderOf μ ≤ n := Nat.le_of_dvd hn hdvd
  by_contra hne
  have hlt : orderOf μ < n := Nat.lt_of_le_of_ne hle hne
  have hall := List.all_eq_true.mp hdiv (orderOf μ) (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, bne_iff_ne] at hall
  rcases hall with hndvd | hmod_ne
  · exact hndvd (Nat.mod_eq_zero_of_dvd hdvd)
  · have hval : (((u ^ orderOf μ : ℕ) : ZMod v)).val = (1 : ZMod v).val :=
      congrArg ZMod.val <| by
        rw [Nat.cast_pow, ← val_zmodUnit v u hu, ← Units.val_pow_eq_pow_val,
          pow_orderOf_eq_one, Units.val_one]
    rw [ZMod.val_natCast, ZMod.val_one] at hval
    exact hmod_ne hval

/-! ### 2. Slide-Structure Families for `v = 25, 27, 31, 43, 49` (`main.tex`, lines 557–596) -/

/-- Slide-structure difference family for `(25; 10, 10, 10, 10; 15)` with `μ = 7` and
`X 3 = -(X 1)`. -/
def slide25Family : Fin 4 → Finset (ZMod 25) :=
  generatedFamily 25 (zmodUnit 25 7 rfl)
    (orbitFinset 25 [1] [1, 5, 7, 9, 12, 13, 15, 16, 19, 21])
    (orbitFinset 25 [1] [2, 4, 5, 6, 7, 11, 19, 20, 21, 24])
theorem slide25Family_def : slide25Family =
    generatedFamily 25 (zmodUnit 25 7 rfl)
      (orbitFinset 25 [1] [1, 5, 7, 9, 12, 13, 15, 16, 19, 21])
      (orbitFinset 25 [1] [2, 4, 5, 6, 7, 11, 19, 20, 21, 24]) := by rfl
@[simp, grind =] theorem slide25Family_apply (i : Fin 4) : slide25Family i =
    generatedFamily 25 (zmodUnit 25 7 rfl)
      (orbitFinset 25 [1] [1, 5, 7, 9, 12, 13, 15, 16, 19, 21])
      (orbitFinset 25 [1] [2, 4, 5, 6, 7, 11, 19, 20, 21, 24]) i := by rfl

theorem hasSlideStructure_slide25Family :
    HasSlideStructure 10 10 15 slide25Family (zmodUnit 25 7 rfl) := by
  rw [slide25Family_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem slide25Family_three_eq_neg_one : slide25Family 3 = -(slide25Family 1) := by
  rw [slide25Family_def]
  exact generatedFamily_three_eq_neg_one_of_check rfl _ rfl

theorem isGoethalsSeidel_slide25Repeated :
    Finset.IsGoethalsSeidelDifferenceFamily 25 ![10, 10, 10, 10] 15
        ![slide25Family 0, slide25Family 1, slide25Family 2, slide25Family 1] ∧
      (cyclicGSMatrix
        ![slide25Family 0, slide25Family 1, slide25Family 2, slide25Family 1]).IsHadamard := by
  obtain ⟨hGS, _, hH⟩ :=
    hasSlideStructure_slide25Family.repeated_block_goethalsSeidel slide25Family_three_eq_neg_one
  exact ⟨hGS, hH⟩

theorem isHadamard_slide25Family : (cyclicGSMatrix slide25Family).IsHadamard :=
  hasSlideStructure_slide25Family.isHadamard_cyclicGSMatrix

/-- First slide-structure difference family for `(27; 9, 12, 12, 12; 18)` (`μ = 7`). -/
def slide27Family1 : Fin 4 → Finset (ZMod 27) :=
  generatedFamily 27 (zmodUnit 27 7 rfl)
    (orbitFinset 27 [1] [2, 6, 8, 10, 13, 14, 16, 18, 21])
    (orbitFinset 27 [1] [2, 3, 8, 11, 12, 13, 14, 15, 16, 17, 22, 26])
theorem slide27Family1_def : slide27Family1 =
    generatedFamily 27 (zmodUnit 27 7 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 10, 13, 14, 16, 18, 21])
      (orbitFinset 27 [1] [2, 3, 8, 11, 12, 13, 14, 15, 16, 17, 22, 26]) := by rfl
@[simp, grind =] theorem slide27Family1_apply (i : Fin 4) : slide27Family1 i =
    generatedFamily 27 (zmodUnit 27 7 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 10, 13, 14, 16, 18, 21])
      (orbitFinset 27 [1] [2, 3, 8, 11, 12, 13, 14, 15, 16, 17, 22, 26]) i := by rfl

theorem hasSlideStructure_slide27Family1 :
    HasSlideStructure 9 12 18 slide27Family1 (zmodUnit 27 7 rfl) := by
  rw [slide27Family1_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide27Family1 : (cyclicGSMatrix slide27Family1).IsHadamard :=
  hasSlideStructure_slide27Family1.isHadamard_cyclicGSMatrix

/-- Second slide-structure difference family for `(27; 9, 12, 12, 12; 18)` (repaired multiplier
`μ = 16`). -/
def slide27Family2 : Fin 4 → Finset (ZMod 27) :=
  generatedFamily 27 (zmodUnit 27 16 rfl)
    (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
    (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25])
theorem slide27Family2_def : slide27Family2 =
    generatedFamily 27 (zmodUnit 27 16 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
      (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25]) := by rfl
@[simp, grind =] theorem slide27Family2_apply (i : Fin 4) : slide27Family2 i =
    generatedFamily 27 (zmodUnit 27 16 rfl)
      (orbitFinset 27 [1] [2, 6, 8, 9, 13, 14, 16, 19, 21])
      (orbitFinset 27 [1] [1, 5, 7, 10, 12, 13, 14, 15, 16, 17, 21, 25]) i := by rfl

theorem hasSlideStructure_slide27Family2 :
    HasSlideStructure 9 12 18 slide27Family2 (zmodUnit 27 16 rfl) := by
  rw [slide27Family2_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide27Family2 : (cyclicGSMatrix slide27Family2).IsHadamard :=
  hasSlideStructure_slide27Family2.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(31; 10, 15, 15, 15; 24)` (`μ = 4`, `H = [1, 5, 25]`). -/
def slide31Family : Fin 4 → Finset (ZMod 31) :=
  generatedFamily 31 (zmodUnit 31 4 rfl)
    (orbitFinset 31 [1, 5, 25] [0, 3, 11, 12])
    (orbitFinset 31 [1, 5, 25] [1, 3, 8, 16, 17])
theorem slide31Family_def : slide31Family =
    generatedFamily 31 (zmodUnit 31 4 rfl)
      (orbitFinset 31 [1, 5, 25] [0, 3, 11, 12])
      (orbitFinset 31 [1, 5, 25] [1, 3, 8, 16, 17]) := by rfl
@[simp, grind =] theorem slide31Family_apply (i : Fin 4) : slide31Family i =
    generatedFamily 31 (zmodUnit 31 4 rfl)
      (orbitFinset 31 [1, 5, 25] [0, 3, 11, 12])
      (orbitFinset 31 [1, 5, 25] [1, 3, 8, 16, 17]) i := by rfl

theorem hasSlideStructure_slide31Family :
    HasSlideStructure 10 15 24 slide31Family (zmodUnit 31 4 rfl) := by
  rw [slide31Family_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide31Family : (cyclicGSMatrix slide31Family).IsHadamard :=
  hasSlideStructure_slide31Family.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(43; 19, 18, 18, 18; 30)` (repaired multiplier `μ = 4`,
`H = [1, 6, 36]`). -/
def slide43aFamily : Fin 4 → Finset (ZMod 43) :=
  generatedFamily 43 (zmodUnit 43 4 rfl)
    (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
    (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26])
theorem slide43aFamily_def : slide43aFamily =
    generatedFamily 43 (zmodUnit 43 4 rfl)
      (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
      (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26]) := by rfl
@[simp, grind =] theorem slide43aFamily_apply (i : Fin 4) : slide43aFamily i =
    generatedFamily 43 (zmodUnit 43 4 rfl)
      (orbitFinset 43 [1, 6, 36] [0, 1, 3, 9, 19, 20, 21])
      (orbitFinset 43 [1, 6, 36] [1, 5, 13, 19, 20, 26]) i := by rfl

theorem hasSlideStructure_slide43aFamily :
    HasSlideStructure 19 18 30 slide43aFamily (zmodUnit 43 4 rfl) := by
  rw [slide43aFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide43aFamily : (cyclicGSMatrix slide43aFamily).IsHadamard :=
  hasSlideStructure_slide43aFamily.isHadamard_cyclicGSMatrix

/-- First slide-structure difference family for `(43; 15, 21, 21, 21; 35)` (`μ = 3`,
`H = [1, 6, 36]`). -/
def slide43bFamily1 : Fin 4 → Finset (ZMod 43) :=
  generatedFamily 43 (zmodUnit 43 3 rfl)
    (orbitFinset 43 [1, 6, 36] [1, 4, 9, 20, 26])
    (orbitFinset 43 [1, 6, 36] [1, 9, 10, 13, 20, 21, 26])
theorem slide43bFamily1_def : slide43bFamily1 =
    generatedFamily 43 (zmodUnit 43 3 rfl)
      (orbitFinset 43 [1, 6, 36] [1, 4, 9, 20, 26])
      (orbitFinset 43 [1, 6, 36] [1, 9, 10, 13, 20, 21, 26]) := by rfl
@[simp, grind =] theorem slide43bFamily1_apply (i : Fin 4) : slide43bFamily1 i =
    generatedFamily 43 (zmodUnit 43 3 rfl)
      (orbitFinset 43 [1, 6, 36] [1, 4, 9, 20, 26])
      (orbitFinset 43 [1, 6, 36] [1, 9, 10, 13, 20, 21, 26]) i := by rfl

theorem hasSlideStructure_slide43bFamily1 :
    HasSlideStructure 15 21 35 slide43bFamily1 (zmodUnit 43 3 rfl) := by
  rw [slide43bFamily1_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide43bFamily1 : (cyclicGSMatrix slide43bFamily1).IsHadamard :=
  hasSlideStructure_slide43bFamily1.isHadamard_cyclicGSMatrix

/-- Second slide-structure difference family for `(43; 15, 21, 21, 21; 35)` (`μ = 9`,
`H = [1, 6, 36]`). -/
def slide43bFamily2 : Fin 4 → Finset (ZMod 43) :=
  generatedFamily 43 (zmodUnit 43 9 rfl)
    (orbitFinset 43 [1, 6, 36] [1, 2, 3, 20, 21])
    (orbitFinset 43 [1, 6, 36] [3, 4, 5, 10, 20, 21, 26])
theorem slide43bFamily2_def : slide43bFamily2 =
    generatedFamily 43 (zmodUnit 43 9 rfl)
      (orbitFinset 43 [1, 6, 36] [1, 2, 3, 20, 21])
      (orbitFinset 43 [1, 6, 36] [3, 4, 5, 10, 20, 21, 26]) := by rfl
@[simp, grind =] theorem slide43bFamily2_apply (i : Fin 4) : slide43bFamily2 i =
    generatedFamily 43 (zmodUnit 43 9 rfl)
      (orbitFinset 43 [1, 6, 36] [1, 2, 3, 20, 21])
      (orbitFinset 43 [1, 6, 36] [3, 4, 5, 10, 20, 21, 26]) i := by rfl

theorem hasSlideStructure_slide43bFamily2 :
    HasSlideStructure 15 21 35 slide43bFamily2 (zmodUnit 43 9 rfl) := by
  rw [slide43bFamily2_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide43bFamily2 : (cyclicGSMatrix slide43bFamily2).IsHadamard :=
  hasSlideStructure_slide43bFamily2.isHadamard_cyclicGSMatrix

/-- Repaired slide-structure difference family for `(49; 21, 21, 21, 21; 35)` (`μ = 9`,
`H = [1, 18, 30]`). -/
def slide49aFamily : Fin 4 → Finset (ZMod 49) :=
  generatedFamily 49 (zmodUnit 49 9 rfl)
    (orbitFinset 49 [1, 18, 30] [1, 2, 4, 6, 9, 21, 24])
    (orbitFinset 49 [1, 18, 30] [2, 4, 6, 12, 19, 26, 29])
theorem slide49aFamily_def : slide49aFamily =
    generatedFamily 49 (zmodUnit 49 9 rfl)
      (orbitFinset 49 [1, 18, 30] [1, 2, 4, 6, 9, 21, 24])
      (orbitFinset 49 [1, 18, 30] [2, 4, 6, 12, 19, 26, 29]) := by rfl
@[simp, grind =] theorem slide49aFamily_apply (i : Fin 4) : slide49aFamily i =
    generatedFamily 49 (zmodUnit 49 9 rfl)
      (orbitFinset 49 [1, 18, 30] [1, 2, 4, 6, 9, 21, 24])
      (orbitFinset 49 [1, 18, 30] [2, 4, 6, 12, 19, 26, 29]) i := by rfl

theorem hasSlideStructure_slide49aFamily :
    HasSlideStructure 21 21 35 slide49aFamily (zmodUnit 49 9 rfl) := by
  rw [slide49aFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide49aFamily : (cyclicGSMatrix slide49aFamily).IsHadamard :=
  hasSlideStructure_slide49aFamily.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(49; 19, 22, 22, 22; 36)` (`μ = 4`,
`H = [1, 18, 30]`). -/
def slide49bFamily : Fin 4 → Finset (ZMod 49) :=
  generatedFamily 49 (zmodUnit 49 4 rfl)
    (orbitFinset 49 [1, 18, 30] [0, 2, 4, 7, 8, 16, 29])
    (orbitFinset 49 [1, 18, 30] [0, 2, 7, 8, 12, 13, 26, 29])
theorem slide49bFamily_def : slide49bFamily =
    generatedFamily 49 (zmodUnit 49 4 rfl)
      (orbitFinset 49 [1, 18, 30] [0, 2, 4, 7, 8, 16, 29])
      (orbitFinset 49 [1, 18, 30] [0, 2, 7, 8, 12, 13, 26, 29]) := by rfl
@[simp, grind =] theorem slide49bFamily_apply (i : Fin 4) : slide49bFamily i =
    generatedFamily 49 (zmodUnit 49 4 rfl)
      (orbitFinset 49 [1, 18, 30] [0, 2, 4, 7, 8, 16, 29])
      (orbitFinset 49 [1, 18, 30] [0, 2, 7, 8, 12, 13, 26, 29]) i := by rfl

theorem hasSlideStructure_slide49bFamily :
    HasSlideStructure 19 22 36 slide49bFamily (zmodUnit 49 4 rfl) := by
  rw [slide49bFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide49bFamily : (cyclicGSMatrix slide49bFamily).IsHadamard :=
  hasSlideStructure_slide49bFamily.isHadamard_cyclicGSMatrix

/-! ### 3. Slide-Structure Families for `v = 61, 67, 73, 79, 91, 129, 211` -/

/-- Slide-structure difference family for `(61; 30, 26, 26, 26; 47)` with `(s*)` symmetry (`μ = 2`,
`H = [1, 9, 20, 34, 58]`). -/
def slide61aFamily : Fin 4 → Finset (ZMod 61) :=
  generatedFamily 61 (zmodUnit 61 2 rfl)
    (orbitFinset 61 [1, 9, 20, 34, 58] [1, 3, 4, 5, 12, 13])
    (orbitFinset 61 [1, 9, 20, 34, 58] [0, 8, 12, 13, 23, 26])
theorem slide61aFamily_def : slide61aFamily =
    generatedFamily 61 (zmodUnit 61 2 rfl)
      (orbitFinset 61 [1, 9, 20, 34, 58] [1, 3, 4, 5, 12, 13])
      (orbitFinset 61 [1, 9, 20, 34, 58] [0, 8, 12, 13, 23, 26]) := by rfl
@[simp, grind =] theorem slide61aFamily_apply (i : Fin 4) : slide61aFamily i =
    generatedFamily 61 (zmodUnit 61 2 rfl)
      (orbitFinset 61 [1, 9, 20, 34, 58] [1, 3, 4, 5, 12, 13])
      (orbitFinset 61 [1, 9, 20, 34, 58] [0, 8, 12, 13, 23, 26]) i := by rfl

theorem hasSlideStructure_slide61aFamily :
    HasSlideStructure 30 26 47 slide61aFamily (zmodUnit 61 2 rfl) := by
  rw [slide61aFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isNegClosed_slide61aFamily_zero : (slide61aFamily 0).IsNegClosed := by
  simpa using isNegClosed_orbitFinset_of_check
    (v := 61) (H := [1, 9, 20, 34, 58]) (reps := [1, 3, 4, 5, 12, 13]) rfl

theorem isHadamard_slide61aFamily : (cyclicGSMatrix slide61aFamily).IsHadamard :=
  hasSlideStructure_slide61aFamily.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(61; 24, 28, 28, 28; 47)` (`μ = 11`, `H = [1, 13, 47]`)
satisfying `X 3 = -(X 1)`. -/
def slide61bFamily : Fin 4 → Finset (ZMod 61) :=
  generatedFamily 61 (zmodUnit 61 11 rfl)
    (orbitFinset 61 [1, 13, 47] [1, 8, 9, 11, 12, 18, 27, 36])
    (orbitFinset 61 [1, 13, 47] [0, 1, 7, 8, 9, 18, 22, 27, 31, 32])
theorem slide61bFamily_def : slide61bFamily =
    generatedFamily 61 (zmodUnit 61 11 rfl)
      (orbitFinset 61 [1, 13, 47] [1, 8, 9, 11, 12, 18, 27, 36])
      (orbitFinset 61 [1, 13, 47] [0, 1, 7, 8, 9, 18, 22, 27, 31, 32]) := by rfl
@[simp, grind =] theorem slide61bFamily_apply (i : Fin 4) : slide61bFamily i =
    generatedFamily 61 (zmodUnit 61 11 rfl)
      (orbitFinset 61 [1, 13, 47] [1, 8, 9, 11, 12, 18, 27, 36])
      (orbitFinset 61 [1, 13, 47] [0, 1, 7, 8, 9, 18, 22, 27, 31, 32]) i := by rfl

theorem hasSlideStructure_slide61bFamily :
    HasSlideStructure 24 28 47 slide61bFamily (zmodUnit 61 11 rfl) := by
  rw [slide61bFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem slide61bFamily_three_eq_neg_one : slide61bFamily 3 = -(slide61bFamily 1) := by
  rw [slide61bFamily_def]
  exact generatedFamily_three_eq_neg_one_of_check rfl _ rfl

theorem isGoethalsSeidel_slide61bRepeated :
    Finset.IsGoethalsSeidelDifferenceFamily 61 ![24, 28, 28, 28] 47
        ![slide61bFamily 0, slide61bFamily 1, slide61bFamily 2, slide61bFamily 1] ∧
      (cyclicGSMatrix
        ![slide61bFamily 0, slide61bFamily 1, slide61bFamily 2, slide61bFamily 1]).IsHadamard := by
  obtain ⟨hGS, _, hH⟩ :=
    hasSlideStructure_slide61bFamily.repeated_block_goethalsSeidel slide61bFamily_three_eq_neg_one
  exact ⟨hGS, hH⟩

theorem isHadamard_slide61bFamily : (cyclicGSMatrix slide61bFamily).IsHadamard :=
  hasSlideStructure_slide61bFamily.isHadamard_cyclicGSMatrix

/-- Repaired slide-structure difference family for `(67; 28, 30, 30, 30; 51)` (`μ = 15`,
`H = [1, 29, 37]`). -/
def slide67Family : Fin 4 → Finset (ZMod 67) :=
  generatedFamily 67 (zmodUnit 67 15 rfl)
    (orbitFinset 67 [1, 29, 37] [0, 9, 16, 17, 18, 27, 30, 32, 34, 41])
    (orbitFinset 67 [1, 29, 37] [1, 2, 3, 4, 5, 6, 15, 16, 27, 34])
theorem slide67Family_def : slide67Family =
    generatedFamily 67 (zmodUnit 67 15 rfl)
      (orbitFinset 67 [1, 29, 37] [0, 9, 16, 17, 18, 27, 30, 32, 34, 41])
      (orbitFinset 67 [1, 29, 37] [1, 2, 3, 4, 5, 6, 15, 16, 27, 34]) := by rfl
@[simp, grind =] theorem slide67Family_apply (i : Fin 4) : slide67Family i =
    generatedFamily 67 (zmodUnit 67 15 rfl)
      (orbitFinset 67 [1, 29, 37] [0, 9, 16, 17, 18, 27, 30, 32, 34, 41])
      (orbitFinset 67 [1, 29, 37] [1, 2, 3, 4, 5, 6, 15, 16, 27, 34]) i := by rfl

theorem hasSlideStructure_slide67Family :
    HasSlideStructure 28 30 51 slide67Family (zmodUnit 67 15 rfl) := by
  rw [slide67Family_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide67Family : (cyclicGSMatrix slide67Family).IsHadamard :=
  hasSlideStructure_slide67Family.isHadamard_cyclicGSMatrix

/-- Subgroup `H = ⟨2⟩` of order `9` in `(ZMod 73)ˣ`. -/
@[expose] def slide73H : List ℕ := [1, 2, 4, 8, 16, 32, 64, 55, 37]

theorem slide73H_eq_powers : (List.range 9).map (fun j ↦ (2 ^ j) % 73) = slide73H := by rfl

theorem orderOf_generator_slide73H : orderOf (zmodUnit 73 2 rfl) = 9 :=
  orderOf_zmodUnit_eq (by omega) rfl (by omega) rfl rfl

/-- Slide-structure difference family for `(73; 28, 36, 36, 36; 63)` (`μ = 3`, `H = ⟨2⟩` of order
`9`) satisfying `X 3 = -(X 1)`. -/
def slide73Family : Fin 4 → Finset (ZMod 73) :=
  generatedFamily 73 (zmodUnit 73 3 rfl)
    (orbitFinset 73 slide73H [0, 1, 3, 13])
    (orbitFinset 73 slide73H [3, 11, 13, 17])
theorem slide73Family_def : slide73Family =
    generatedFamily 73 (zmodUnit 73 3 rfl)
      (orbitFinset 73 slide73H [0, 1, 3, 13])
      (orbitFinset 73 slide73H [3, 11, 13, 17]) := by rfl
@[simp, grind =] theorem slide73Family_apply (i : Fin 4) : slide73Family i =
    generatedFamily 73 (zmodUnit 73 3 rfl)
      (orbitFinset 73 slide73H [0, 1, 3, 13])
      (orbitFinset 73 slide73H [3, 11, 13, 17]) i := by rfl

theorem hasSlideStructure_slide73Family :
    HasSlideStructure 28 36 63 slide73Family (zmodUnit 73 3 rfl) := by
  rw [slide73Family_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem slide73Family_three_eq_neg_one : slide73Family 3 = -(slide73Family 1) := by
  rw [slide73Family_def]
  exact generatedFamily_three_eq_neg_one_of_check rfl _ rfl

theorem isGoethalsSeidel_slide73Repeated :
    Finset.IsGoethalsSeidelDifferenceFamily 73 ![28, 36, 36, 36] 63
        ![slide73Family 0, slide73Family 1, slide73Family 2, slide73Family 1] ∧
      (cyclicGSMatrix
        ![slide73Family 0, slide73Family 1, slide73Family 2, slide73Family 1]).IsHadamard := by
  obtain ⟨hGS, _, hH⟩ :=
    hasSlideStructure_slide73Family.repeated_block_goethalsSeidel slide73Family_three_eq_neg_one
  exact ⟨hGS, hH⟩

theorem isHadamard_slide73Family : (cyclicGSMatrix slide73Family).IsHadamard :=
  hasSlideStructure_slide73Family.isHadamard_cyclicGSMatrix

/-- First slide-structure difference family for `(79; 33, 36, 36, 36; 62)` with `(*s)` symmetry
(repaired multiplier `μ = 15`, `H = [1, 23, 55]`). -/
def slide79Family1 : Fin 4 → Finset (ZMod 79) :=
  generatedFamily 79 (zmodUnit 79 15 rfl)
    (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
    (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47])
theorem slide79Family1_def : slide79Family1 =
    generatedFamily 79 (zmodUnit 79 15 rfl)
      (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47]) := by rfl
@[simp, grind =] theorem slide79Family1_apply (i : Fin 4) : slide79Family1 i =
    generatedFamily 79 (zmodUnit 79 15 rfl)
      (orbitFinset 79 [1, 23, 55] [2, 9, 12, 15, 20, 22, 24, 34, 37, 40, 47])
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47]) i := by rfl

theorem hasSlideStructure_slide79Family1 :
    HasSlideStructure 33 36 62 slide79Family1 (zmodUnit 79 15 rfl) := by
  rw [slide79Family1_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isNegClosed_slide79Family1_blocks {i : Fin 4} (hi : i ≠ 0) :
    (slide79Family1 i).IsNegClosed := by
  have h1 : (slide79Family1 1).IsNegClosed := by
    simpa using isNegClosed_orbitFinset_of_check
      (v := 79) (H := [1, 23, 55]) (reps := [4, 5, 6, 12, 17, 18, 20, 22, 37, 40, 41, 47]) rfl
  have hs := hasSlideStructure_slide79Family1.isMultiplierPair.blocks_same_size_and_symmetry
  fin_cases i
  · exact absurd rfl hi
  · exact h1
  · exact hs.2.1.mpr h1
  · exact hs.2.2.1.mpr h1

theorem isHadamard_slide79Family1 : (cyclicGSMatrix slide79Family1).IsHadamard :=
  hasSlideStructure_slide79Family1.isHadamard_cyclicGSMatrix

/-- Second slide-structure difference family for `(79; 33, 36, 36, 36; 62)` (`μ = 12`,
`H = [1, 23, 55]`). -/
def slide79Family2 : Fin 4 → Finset (ZMod 79) :=
  generatedFamily 79 (zmodUnit 79 12 rfl)
    (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
    (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47])
theorem slide79Family2_def : slide79Family2 =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
      (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47]) := by rfl
@[simp, grind =] theorem slide79Family2_apply (i : Fin 4) : slide79Family2 i =
    generatedFamily 79 (zmodUnit 79 12 rfl)
      (orbitFinset 79 [1, 23, 55] [4, 5, 6, 10, 17, 22, 27, 30, 33, 44, 47])
      (orbitFinset 79 [1, 23, 55] [1, 5, 8, 17, 18, 20, 22, 34, 37, 40, 44, 47]) i := by rfl

theorem hasSlideStructure_slide79Family2 :
    HasSlideStructure 33 36 62 slide79Family2 (zmodUnit 79 12 rfl) := by
  rw [slide79Family2_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide79Family2 : (cyclicGSMatrix slide79Family2).IsHadamard :=
  hasSlideStructure_slide79Family2.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(91; 36, 45, 45, 45; 80)` (`μ = 12`,
`H = [1, 9, 81]`). -/
def slide91dFamily : Fin 4 → Finset (ZMod 91) :=
  generatedFamily 91 (zmodUnit 91 12 rfl)
    (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
    (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57])
theorem slide91dFamily_def : slide91dFamily =
    generatedFamily 91 (zmodUnit 91 12 rfl)
      (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
      (orbitFinset 91 [1, 9, 81] [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57]) := by
  rfl
@[simp, grind =] theorem slide91dFamily_apply (i : Fin 4) : slide91dFamily i =
    generatedFamily 91 (zmodUnit 91 12 rfl)
      (orbitFinset 91 [1, 9, 81] [2, 7, 10, 12, 13, 14, 15, 28, 38, 39, 49, 57])
      (orbitFinset 91 [1, 9, 81]
        [4, 14, 15, 16, 19, 20, 23, 24, 28, 38, 46, 47, 48, 49, 57]) i := by
  rfl

theorem hasSlideStructure_slide91dFamily :
    HasSlideStructure 36 45 80 slide91dFamily (zmodUnit 91 12 rfl) := by
  rw [slide91dFamily_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide91dFamily : (cyclicGSMatrix slide91dFamily).IsHadamard :=
  hasSlideStructure_slide91dFamily.isHadamard_cyclicGSMatrix

/-- Slide-structure difference family for `(129; 63, 58, 58, 58; 108)` (`μ = 19`,
`H = [1, 4, 16, 64, 97, 121, 127]`). -/
def slide129Family : Fin 4 → Finset (ZMod 129) :=
  generatedFamily 129 (zmodUnit 129 19 rfl)
    (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [1, 6, 9, 11, 13, 19, 23, 26, 27])
    (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [2, 7, 9, 14, 21, 22, 23, 27, 43, 86])
theorem slide129Family_def : slide129Family =
    generatedFamily 129 (zmodUnit 129 19 rfl)
      (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [1, 6, 9, 11, 13, 19, 23, 26, 27])
      (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [2, 7, 9, 14, 21, 22, 23, 27, 43, 86]) := by
  rfl
@[simp, grind =] theorem slide129Family_apply (i : Fin 4) : slide129Family i =
    generatedFamily 129 (zmodUnit 129 19 rfl)
      (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [1, 6, 9, 11, 13, 19, 23, 26, 27])
      (orbitFinset 129 [1, 4, 16, 64, 97, 121, 127] [2, 7, 9, 14, 21, 22, 23, 27, 43, 86]) i := by
  rfl

theorem hasSlideStructure_slide129Family :
    HasSlideStructure 63 58 108 slide129Family (zmodUnit 129 19 rfl) := by
  rw [slide129Family_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide129Family : (cyclicGSMatrix slide129Family).IsHadamard :=
  hasSlideStructure_slide129Family.isHadamard_cyclicGSMatrix

/-- Subgroup `H = ⟨19⟩` of order `15` in `(ZMod 211)ˣ`. -/
@[expose] def slide211H : List ℕ :=
  [1, 19, 150, 107, 134, 14, 55, 201, 21, 188, 196, 137, 71, 83, 100]

theorem slide211H_eq_powers : (List.range 15).map (fun j ↦ (19 ^ j) % 211) = slide211H := by rfl

theorem orderOf_generator_slide211H : orderOf (zmodUnit 211 19 rfl) = 15 :=
  orderOf_zmodUnit_eq (by omega) rfl (by omega) rfl rfl

/-- First slide-structure difference family for `(211; 91, 105, 105, 105; 195)` (`μ = 25`,
`H = ⟨19⟩` of order `15`). -/
def slide211Family1 : Fin 4 → Finset (ZMod 211) :=
  generatedFamily 211 (zmodUnit 211 25 rfl)
    (orbitFinset 211 slide211H [0, 1, 2, 10, 22, 26, 43])
    (orbitFinset 211 slide211H [1, 4, 10, 11, 22, 29, 43])
theorem slide211Family1_def : slide211Family1 =
    generatedFamily 211 (zmodUnit 211 25 rfl)
      (orbitFinset 211 slide211H [0, 1, 2, 10, 22, 26, 43])
      (orbitFinset 211 slide211H [1, 4, 10, 11, 22, 29, 43]) := by rfl
@[simp, grind =] theorem slide211Family1_apply (i : Fin 4) : slide211Family1 i =
    generatedFamily 211 (zmodUnit 211 25 rfl)
      (orbitFinset 211 slide211H [0, 1, 2, 10, 22, 26, 43])
      (orbitFinset 211 slide211H [1, 4, 10, 11, 22, 29, 43]) i := by rfl

theorem hasSlideStructure_slide211Family1 :
    HasSlideStructure 91 105 195 slide211Family1 (zmodUnit 211 25 rfl) := by
  rw [slide211Family1_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide211Family1 : (cyclicGSMatrix slide211Family1).IsHadamard :=
  hasSlideStructure_slide211Family1.isHadamard_cyclicGSMatrix

/-- Second slide-structure difference family for `(211; 91, 105, 105, 105; 195)` (`μ = 13`,
`H = ⟨19⟩` of order `15`, with the fixed element `0` restored in `rep. 0`). -/
def slide211Family2 : Fin 4 → Finset (ZMod 211) :=
  generatedFamily 211 (zmodUnit 211 13 rfl)
    (orbitFinset 211 slide211H [0, 5, 10, 11, 22, 26, 29])
    (orbitFinset 211 slide211H [2, 5, 7, 10, 22, 29, 43])
theorem slide211Family2_def : slide211Family2 =
    generatedFamily 211 (zmodUnit 211 13 rfl)
      (orbitFinset 211 slide211H [0, 5, 10, 11, 22, 26, 29])
      (orbitFinset 211 slide211H [2, 5, 7, 10, 22, 29, 43]) := by rfl
@[simp, grind =] theorem slide211Family2_apply (i : Fin 4) : slide211Family2 i =
    generatedFamily 211 (zmodUnit 211 13 rfl)
      (orbitFinset 211 slide211H [0, 5, 10, 11, 22, 26, 29])
      (orbitFinset 211 slide211H [2, 5, 7, 10, 22, 29, 43]) i := by rfl

theorem hasSlideStructure_slide211Family2 :
    HasSlideStructure 91 105 195 slide211Family2 (zmodUnit 211 13 rfl) := by
  rw [slide211Family2_def]; exact hasSlideStructure_of_checkSlideGenerated rfl rfl

theorem isHadamard_slide211Family2 : (cyclicGSMatrix slide211Family2).IsHadamard :=
  hasSlideStructure_slide211Family2.isHadamard_cyclicGSMatrix

/-! ### 4. Concrete Hadamard Matrix Existence Corollaries (`4 * v` Orders) -/

theorem exists_isHadamard_slide_orders :
    (∃ H : Matrix (Fin 100) (Fin 100) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 108) (Fin 108) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 124) (Fin 124) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 172) (Fin 172) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 196) (Fin 196) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 244) (Fin 244) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 268) (Fin 268) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 292) (Fin 292) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 316) (Fin 316) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 364) (Fin 364) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 516) (Fin 516) ℤ, H.IsHadamard) ∧
      (∃ H : Matrix (Fin 844) (Fin 844) ℤ, H.IsHadamard) :=
  ⟨⟨cyclicGSMatrix slide25Family, isHadamard_slide25Family⟩,
   ⟨cyclicGSMatrix slide27Family1, isHadamard_slide27Family1⟩,
   ⟨cyclicGSMatrix slide31Family, isHadamard_slide31Family⟩,
   ⟨cyclicGSMatrix slide43aFamily, isHadamard_slide43aFamily⟩,
   ⟨cyclicGSMatrix slide49aFamily, isHadamard_slide49aFamily⟩,
   ⟨cyclicGSMatrix slide61aFamily, isHadamard_slide61aFamily⟩,
   ⟨cyclicGSMatrix slide67Family, isHadamard_slide67Family⟩,
   ⟨cyclicGSMatrix slide73Family, isHadamard_slide73Family⟩,
   ⟨cyclicGSMatrix slide79Family1, isHadamard_slide79Family1⟩,
   ⟨cyclicGSMatrix slide91dFamily, isHadamard_slide91dFamily⟩,
   ⟨cyclicGSMatrix slide129Family, isHadamard_slide129Family⟩,
   ⟨cyclicGSMatrix slide211Family1, isHadamard_slide211Family1⟩⟩

end Papers.arxiv_2404_14375
