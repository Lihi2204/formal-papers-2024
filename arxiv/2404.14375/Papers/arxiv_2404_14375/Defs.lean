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

public import PaperLib.Combinatorics.HadamardMatrix.GoethalsSeidel

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1 Definitions, Spin/Slide Multiplier Theory, and Orbit-Bitmask Verifier

This module formalizes Section 1 ("Introduction", lines 67–190) of Dragomir Ž. Đoković,
*"Two classes of Hadamard matrices of Goethals-Seidel type"* (`arXiv:2404.14375v1`), together
with a kernel-certified `H`-orbit and bitwise autocorrelation verifier over `ZMod v` for the
difference-family constructions in Sections 2–4:

1. **Goethals–Seidel matrices, folklore conjectures, complementation, and order doubling**
   (`main.tex`, lines 69–128): `cyclicGSMatrix`, `isHadamard_cyclicGSMatrix`,
   `isSkewHadamard_cyclicGSMatrix`, conjecture implications to `Matrix.HadamardConjecture`,
   block complementation, reduction to `2 * k i ≤ v`, and Hadamard/skew-Hadamard order doubling.
2. **Special Goethals–Seidel parameter sets and square discriminant** (`main.tex`, lines 130–138):
   `IsSpecialGSParamSet`, `IsSpecialGSParamSet.discriminant_eq_sq`, and
   `IsSpecialGSParamSet.isSquare_discriminant`.
3. **Multiplier action, spin/slide structures, swap duality, and order-`3` units**
   (`main.tex`, lines 139–161): `zmodUnit`, `unitMulFinset`, `IsMultiplierPair`,
   `HasSpinStructure`, `HasSlideStructure`, `swapBlocks13` dualities,
   `HasSpinStructure.exists_orderOf_eq_three`, and `IsSpinTypeParamSet`.
4. **Symmetry classes (`(ks)` good, `(sk)` best, `(ss)` Williamson)** (`main.tex`, lines 163–188):
   `IsGoodGSFamily`, `IsBestGSFamily`, `IsWilliamsonGSFamily`, and
   `IsWilliamsonGSFamily.isWilliamsonType_cyclicGSBlock`.
5. **Fast kernel-certified `H`-orbit and bitmask verifier** (`main.tex`, lines 339–342):
   `orbitFinset`, `generatedFamily`, 64-bit word popcount, `rotAnd`, `±H`-orbit shift reduction,
   and soundness theorems certifying spin/slide families, symmetries, and Hadamard matrices.

Every declaration in this module is proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_14375

open scoped BigOperators Pointwise Matrix Finset

/-! ### 1. Cyclic Goethals–Seidel Matrices, Conjectures, Complementation & Order Doubling -/

/-- The integer Goethals–Seidel matrix of order `4 * v` on `Fin (4 * v)` associated to a
4-block family `X : Fin 4 → Finset (ZMod v)` via `Finset.cyclicGSBlock`. -/
def cyclicGSMatrix {v : ℕ} [NeZero v] (X : Fin 4 → Finset (ZMod v)) :
    Matrix (Fin (4 * v)) (Fin (4 * v)) ℤ :=
  Matrix.goethalsSeidelMatrix (Finset.cyclicGSBlock (X 0)) (Finset.cyclicGSBlock (X 1))
    (Finset.cyclicGSBlock (X 2)) (Finset.cyclicGSBlock (X 3))
theorem cyclicGSMatrix_def {v : ℕ} [NeZero v] (X : Fin 4 → Finset (ZMod v)) :
    cyclicGSMatrix X = Matrix.goethalsSeidelMatrix (Finset.cyclicGSBlock (X 0))
      (Finset.cyclicGSBlock (X 1)) (Finset.cyclicGSBlock (X 2))
      (Finset.cyclicGSBlock (X 3)) := by rfl
@[simp, grind =] theorem cyclicGSMatrix_apply {v : ℕ} [NeZero v]
    (X : Fin 4 → Finset (ZMod v)) (i j : Fin (4 * v)) :
    cyclicGSMatrix X i j = Matrix.goethalsSeidelMatrix (Finset.cyclicGSBlock (X 0))
      (Finset.cyclicGSBlock (X 1)) (Finset.cyclicGSBlock (X 2))
      (Finset.cyclicGSBlock (X 3)) i j := by rfl

theorem isHadamard_cyclicGSMatrix {v : ℕ} [NeZero v] {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset (ZMod v)} (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) :
    (cyclicGSMatrix X).IsHadamard := by
  rw [cyclicGSMatrix_def]; exact hX.isHadamard_goethalsSeidelMatrix

theorem isSkewHadamard_cyclicGSMatrix {v : ℕ} [NeZero v] {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset (ZMod v)} (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X)
    (hskew : (X 0).IsSkewSubset) : (cyclicGSMatrix X).IsSkewHadamard := by
  rw [cyclicGSMatrix_def]; exact hX.isSkewHadamard_goethalsSeidelMatrix hskew

theorem goethalsSeidelConjecture_imp_hadamardConjecture
    (h : Finset.GoethalsSeidelConjecture) : Matrix.HadamardConjecture := h.hadamardConjecture
theorem cyclicGoethalsSeidelConjecture_imp_goethalsSeidelConjecture
    (h : Finset.CyclicGoethalsSeidelConjecture) : Finset.GoethalsSeidelConjecture :=
  h.goethalsSeidelConjecture
theorem cyclicGoethalsSeidelConjecture_imp_hadamardConjecture
    (h : Finset.CyclicGoethalsSeidelConjecture) : Matrix.HadamardConjecture :=
  h.hadamardConjecture

theorem compl_isGoethalsSeidelDifferenceFamily {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Nontrivial G] {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) (i₀ : Fin 4) :
    Finset.IsGoethalsSeidelDifferenceFamily v (Function.update k i₀ (v - k i₀))
      (lam + v - 2 * k i₀) (Function.update X i₀ (Finset.univ \ X i₀)) := hX.compl_update i₀

theorem exists_le_half_isGoethalsSeidelDifferenceFamily {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Nontrivial G] {v : ℕ} {k : Fin 4 → ℕ} {lam : ℕ}
    {X : Fin 4 → Finset G} (hX : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) :
    ∃ (k' : Fin 4 → ℕ) (lam' : ℕ) (X' : Fin 4 → Finset G),
      (∀ i, 2 * k' i ≤ v) ∧ Finset.IsGoethalsSeidelDifferenceFamily v k' lam' X' :=
  hX.exists_le_half

theorem hadamard_order_double {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    (Matrix.sylvesterDouble H).IsHadamard := hH.sylvesterDouble
theorem skewHadamardDouble_isSkewHadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsSkewHadamard) : (Matrix.skewHadamardDouble H).IsSkewHadamard :=
  hH.skewHadamardDouble

theorem exists_skewHadamard_order_double {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ}
    (hH : H.IsSkewHadamard) : ∃ H' : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ, H'.IsSkewHadamard := by
  let e : Bool × Fin n ≃ Fin (2 * n) :=
    ({ toFun := fun b : Bool ↦ if b then (1 : Fin 2) else 0
       invFun := fun i : Fin 2 ↦ decide (i = 1)
       left_inv := fun b ↦ by cases b <;> rfl
       right_inv := fun i ↦ by fin_cases i <;> rfl } : Bool ≃ Fin 2).prodCongr
      (Equiv.refl (Fin n)) |>.trans finProdFinEquiv
  have hd := hH.skewHadamardDouble
  refine ⟨(Matrix.skewHadamardDouble H).reindex e e, ?_⟩
  rw [Matrix.isSkewHadamard_iff] at hd ⊢
  refine ⟨hd.1.reindex e e, Matrix.ext fun i j ↦ ?_⟩
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congr($(hd.2) (e.symm i) (e.symm j))

/-! ### 2. Special Goethals–Seidel Parameter Sets & Square Discriminant -/

/-- A Goethals–Seidel parameter set `(v; k₀, k₁, k₂, k₃; lam)` is special if `k₁ = k₂ = k₃ = k`. -/
def IsSpecialGSParamSet (v k₀ k lam : ℕ) : Prop :=
  Finset.IsGoethalsSeidelParamSet v ![k₀, k, k, k] lam
theorem isSpecialGSParamSet_def (v k₀ k lam : ℕ) :
    IsSpecialGSParamSet v k₀ k lam = Finset.IsGoethalsSeidelParamSet v ![k₀, k, k, k] lam := by rfl
@[simp, grind =] theorem isSpecialGSParamSet_iff {v k₀ k lam : ℕ} :
    IsSpecialGSParamSet v k₀ k lam ↔ Finset.IsGoethalsSeidelParamSet v ![k₀, k, k, k] lam := by rfl

theorem isSpecialGSParamSet_iff_arith {v k₀ k lam : ℕ} :
    IsSpecialGSParamSet v k₀ k lam ↔ 0 < v ∧ k₀ ≤ v ∧ k ≤ v ∧
      k₀ * (k₀ - 1) + 3 * (k * (k - 1)) = lam * (v - 1) ∧ k₀ + 3 * k = v + lam := by
  rw [isSpecialGSParamSet_iff, Finset.isGoethalsSeidelParamSet_iff,
    Finset.differenceFamilyOrder_eq_natCast_iff, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hle, _, _⟩ ↦ ⟨hle 0, hle 1, by omega, by omega⟩,
    fun ⟨hk₀, hk, _, _⟩ ↦ ⟨fun i ↦ by fin_cases i <;> simpa, by omega, by omega⟩⟩

theorem IsSpecialGSParamSet.discriminant_eq_sq {v k₀ k lam : ℕ}
    (h : IsSpecialGSParamSet v k₀ k lam) :
    1 + 2 * ((k₀ : ℤ) + 3 * (k : ℤ)) - 3 * ((k₀ : ℤ) - (k : ℤ)) ^ 2 =
      (2 * (v : ℤ) - ((k₀ : ℤ) + 3 * (k : ℤ) + 1)) ^ 2 := by
  have hsq := (isSpecialGSParamSet_iff.mp h).sum_sub_two_mul_sq_eq
  rw [Fin.sum_univ_four] at hsq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq
  linarith [show (2 * (v : ℤ) - ((k₀ : ℤ) + 3 * (k : ℤ) + 1)) ^ 2 -
      (1 + 2 * ((k₀ : ℤ) + 3 * (k : ℤ)) - 3 * ((k₀ : ℤ) - (k : ℤ)) ^ 2) =
      ((v : ℤ) - 2 * (k₀ : ℤ)) ^ 2 + 3 * ((v : ℤ) - 2 * (k : ℤ)) ^ 2 - 4 * (v : ℤ) by ring]

theorem IsSpecialGSParamSet.isSquare_discriminant {v k₀ k lam : ℕ}
    (h : IsSpecialGSParamSet v k₀ k lam) :
    IsSquare (1 + 2 * ((k₀ : ℤ) + 3 * (k : ℤ)) - 3 * ((k₀ : ℤ) - (k : ℤ)) ^ 2) := by
  rw [h.discriminant_eq_sq]; exact ⟨2 * (v : ℤ) - ((k₀ : ℤ) + 3 * (k : ℤ) + 1), by ring⟩

/-! ### 3. Multiplier Action, Spin & Slide Structures, Swap Duality & Order-`3` Units -/

/-- Construct a unit `(ZMod v)ˣ` from a natural number `u` coprime to `v`. -/
@[expose] def zmodUnit (v u : ℕ) (h : Nat.Coprime u v := by decide) : (ZMod v)ˣ :=
  ZMod.unitOfCoprime u h
theorem zmodUnit_def (v u : ℕ) (h : Nat.Coprime u v) :
    zmodUnit v u h = ZMod.unitOfCoprime u h := by rfl
@[simp, grind =] theorem val_zmodUnit (v u : ℕ) (h : Nat.Coprime u v) :
    ((zmodUnit v u h : (ZMod v)ˣ) : ZMod v) = (u : ZMod v) := ZMod.coe_unitOfCoprime u h

/-- Action of a unit `μ ∈ (ZMod v)ˣ` on `A ⊆ ZMod v` by `μ A = {μ * x | x ∈ A}`. -/
def unitMulFinset {v : ℕ} (μ : (ZMod v)ˣ) (A : Finset (ZMod v)) : Finset (ZMod v) :=
  A.image fun x ↦ (μ : ZMod v) * x
theorem unitMulFinset_def {v : ℕ} (μ : (ZMod v)ˣ) (A : Finset (ZMod v)) :
    unitMulFinset μ A = A.image fun x ↦ (μ : ZMod v) * x := by rfl
theorem mem_unitMulFinset {v : ℕ} {μ : (ZMod v)ˣ} {A : Finset (ZMod v)} {y : ZMod v} :
    y ∈ unitMulFinset μ A ↔ ∃ x ∈ A, (μ : ZMod v) * x = y := by
  rw [unitMulFinset_def, Finset.mem_image]
@[simp, grind =] theorem mem_unitMulFinset_iff_inv_mul {v : ℕ} {μ : (ZMod v)ˣ}
    {A : Finset (ZMod v)} {y : ZMod v} :
    y ∈ unitMulFinset μ A ↔ ((μ⁻¹ : (ZMod v)ˣ) : ZMod v) * y ∈ A := by
  rw [mem_unitMulFinset]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, ← mul_assoc, Units.inv_mul, one_mul],
    fun hy ↦ ⟨_, hy, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩⟩
theorem mul_mem_unitMulFinset_iff {v : ℕ} (μ : (ZMod v)ˣ)
    (A : Finset (ZMod v)) (x : ZMod v) :
    (μ : ZMod v) * x ∈ unitMulFinset μ A ↔ x ∈ A := by
  rw [mem_unitMulFinset_iff_inv_mul, ← mul_assoc, Units.inv_mul, one_mul]
@[simp, grind =] theorem unitMulFinset_one {v : ℕ} (A : Finset (ZMod v)) :
    unitMulFinset 1 A = A := by ext y; simp
theorem unitMulFinset_mul {v : ℕ} (μ₁ μ₂ : (ZMod v)ˣ) (A : Finset (ZMod v)) :
    unitMulFinset (μ₁ * μ₂) A = unitMulFinset μ₁ (unitMulFinset μ₂ A) := by
  ext y; simp only [mem_unitMulFinset_iff_inv_mul, mul_inv_rev, Units.val_mul, mul_assoc]
@[simp, grind =] theorem unitMulFinset_inv_cancel_left {v : ℕ} (μ : (ZMod v)ˣ)
    (A : Finset (ZMod v)) : unitMulFinset μ⁻¹ (unitMulFinset μ A) = A := by
  rw [← unitMulFinset_mul, inv_mul_cancel, unitMulFinset_one]
@[simp, grind =] theorem unitMulFinset_inv_cancel_right {v : ℕ} (μ : (ZMod v)ˣ)
    (A : Finset (ZMod v)) : unitMulFinset μ (unitMulFinset μ⁻¹ A) = A := by
  rw [← unitMulFinset_mul, mul_inv_cancel, unitMulFinset_one]
theorem unitMulFinset_injective {v : ℕ} (μ : (ZMod v)ˣ) :
    Function.Injective (unitMulFinset μ) := fun A _ h ↦ by
  rw [← unitMulFinset_inv_cancel_left μ A, h, unitMulFinset_inv_cancel_left]
@[simp, grind =] theorem unitMulFinset_empty {v : ℕ} (μ : (ZMod v)ˣ) :
    unitMulFinset μ ∅ = ∅ := by ext x; simp
@[simp, grind =] theorem card_unitMulFinset {v : ℕ} (μ : (ZMod v)ˣ) (A : Finset (ZMod v)) :
    #(unitMulFinset μ A) = #A := by
  rw [unitMulFinset_def, Finset.card_image_of_injective]; exact fun _ _ h ↦ μ.mul_right_inj.mp h
theorem unitMulFinset_neg {v : ℕ} (μ : (ZMod v)ˣ) (A : Finset (ZMod v)) :
    unitMulFinset μ (-A) = -(unitMulFinset μ A) := by
  ext y; simp only [Finset.mem_neg, mem_unitMulFinset]; constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨(μ : ZMod v) * z, ⟨z, hz, rfl⟩, (mul_neg _ _).symm⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨-z, ⟨z, hz, rfl⟩, mul_neg _ _⟩
theorem unitMulFinset_neg_one {v : ℕ} (A : Finset (ZMod v)) : unitMulFinset (-1) A = -A := by
  ext y; simp
theorem unitMulFinset_sdiff_univ {v : ℕ} [NeZero v] (μ : (ZMod v)ˣ) (A : Finset (ZMod v)) :
    unitMulFinset μ (Finset.univ \ A) = Finset.univ \ unitMulFinset μ A := by ext y; simp

private def unitMulAddEquiv {v : ℕ} (μ : (ZMod v)ˣ) : ZMod v ≃+ ZMod v where
  toFun x := (μ : ZMod v) * x
  invFun x := ((μ⁻¹ : (ZMod v)ˣ) : ZMod v) * x
  left_inv x := by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' x y := mul_add (μ : ZMod v) x y

theorem addDiffCount_unitMulFinset {v : ℕ} (μ : (ZMod v)ˣ) (A B : Finset (ZMod v)) (g : ZMod v) :
    Finset.addDiffCount (unitMulFinset μ A) (unitMulFinset μ B) ((μ : ZMod v) * g) =
      Finset.addDiffCount A B g := by
  have hm : ∀ S : Finset (ZMod v), unitMulFinset μ S = S.map (unitMulAddEquiv μ).toEmbedding :=
    fun S ↦ by ext y; simp [unitMulAddEquiv]
  rw [hm A, hm B]; exact Finset.addDiffCount_map_addEquiv (unitMulAddEquiv μ) A B g

theorem isNegClosed_unitMulFinset_iff {v : ℕ} (μ : (ZMod v)ˣ)
    (A : Finset (ZMod v)) : (unitMulFinset μ A).IsNegClosed ↔ A.IsNegClosed := by
  rw [Finset.isNegClosed_iff_neg_eq, Finset.isNegClosed_iff_neg_eq, ← unitMulFinset_neg]
  exact (unitMulFinset_injective μ).eq_iff

theorem isSkewSubset_unitMulFinset_iff {v : ℕ} [NeZero v] (μ : (ZMod v)ˣ)
    (A : Finset (ZMod v)) : (unitMulFinset μ A).IsSkewSubset ↔ A.IsSkewSubset := by
  have hmul0 : ∀ (u : (ZMod v)ˣ) (z : ZMod v), (u : ZMod v) * z = 0 ↔ z = 0 := fun u z ↦
    ⟨fun h ↦ by simpa [← mul_assoc] using congrArg (((u⁻¹ : (ZMod v)ˣ) : ZMod v) * ·) h,
     fun h ↦ by rw [h, mul_zero]⟩
  have h0 : (0 : ZMod v) ∈ unitMulFinset μ A ↔ (0 : ZMod v) ∈ A := by simp
  have hd : Disjoint (unitMulFinset μ A) (-(unitMulFinset μ A)) ↔ Disjoint A (-A) := by
    rw [← unitMulFinset_neg, Finset.disjoint_left, Finset.disjoint_left]
    exact ⟨fun h x hx hnx ↦ h ((mul_mem_unitMulFinset_iff μ A x).mpr hx)
        ((mul_mem_unitMulFinset_iff μ (-A) x).mpr hnx),
      fun h _ hy hny ↦ h (mem_unitMulFinset_iff_inv_mul.mp hy)
        (mem_unitMulFinset_iff_inv_mul.mp hny)⟩
  have hu : unitMulFinset μ A ∪ -(unitMulFinset μ A) ∪ {0} = Finset.univ ↔
      A ∪ -A ∪ {0} = Finset.univ := by
    rw [Finset.eq_univ_iff_forall, Finset.eq_univ_iff_forall, ← unitMulFinset_neg]
    exact ⟨fun h x ↦ by simpa only [Finset.mem_union, Finset.mem_singleton,
        mul_mem_unitMulFinset_iff, hmul0] using h ((μ : ZMod v) * x),
      fun h y ↦ by simpa only [Finset.mem_union, Finset.mem_singleton,
        mem_unitMulFinset_iff_inv_mul, hmul0] using h (((μ⁻¹ : (ZMod v)ˣ) : ZMod v) * y)⟩
  rw [Finset.isSkewSubset_iff, Finset.isSkewSubset_iff, h0, hd, hu]

/-- A pair `(X, μ)` over `ZMod v` is a special Goethals–Seidel multiplier pair if `X` is a
`(v; k₀, k, k, k; lam)` Goethals–Seidel difference family and `μ X₁ = X₂`, `μ X₂ = X₃`. -/
def IsMultiplierPair {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : Prop :=
  Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X ∧
    unitMulFinset μ (X 1) = X 2 ∧ unitMulFinset μ (X 2) = X 3
theorem isMultiplierPair_def {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : IsMultiplierPair k₀ k lam X μ =
      (Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X ∧
        unitMulFinset μ (X 1) = X 2 ∧ unitMulFinset μ (X 2) = X 3) := by rfl

/-- A pair `(X, μ)` has spin structure if `(X, μ)` is a multiplier pair and `μ X₃ = X₁`. -/
def HasSpinStructure {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : Prop :=
  IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) = X 1
theorem hasSpinStructure_def {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : HasSpinStructure k₀ k lam X μ =
      (IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) = X 1) := by rfl

/-- A pair `(X, μ)` has slide structure if `(X, μ)` is a multiplier pair and `μ X₃ ≠ X₁`. -/
def HasSlideStructure {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : Prop :=
  IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) ≠ X 1
theorem hasSlideStructure_def {v : ℕ} [NeZero v] (k₀ k lam : ℕ) (X : Fin 4 → Finset (ZMod v))
    (μ : (ZMod v)ˣ) : HasSlideStructure k₀ k lam X μ =
      (IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) ≠ X 1) := by rfl

section MultiplierAPI
variable {v : ℕ} [NeZero v] {k₀ k lam : ℕ} {X : Fin 4 → Finset (ZMod v)} {μ : (ZMod v)ˣ}

@[simp, grind =] theorem isMultiplierPair_iff : IsMultiplierPair k₀ k lam X μ ↔
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X ∧
      unitMulFinset μ (X 1) = X 2 ∧ unitMulFinset μ (X 2) = X 3 := by rfl
theorem IsMultiplierPair.isGoethalsSeidelDifferenceFamily (h : IsMultiplierPair k₀ k lam X μ) :
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X := h.1
theorem IsMultiplierPair.isSpecialGSParamSet (h : IsMultiplierPair k₀ k lam X μ) :
    IsSpecialGSParamSet v k₀ k lam := isSpecialGSParamSet_iff.mpr h.1.isGoethalsSeidelParamSet
theorem IsMultiplierPair.sq_mul_block_one (h : IsMultiplierPair k₀ k lam X μ) :
    unitMulFinset (μ ^ 2) (X 1) = X 3 := by rw [sq, unitMulFinset_mul, h.2.1, h.2.2]
theorem IsMultiplierPair.blocks_same_size_and_symmetry (h : IsMultiplierPair k₀ k lam X μ) :
    (#(X 1) = k ∧ #(X 2) = k ∧ #(X 3) = k) ∧
      ((X 2).IsNegClosed ↔ (X 1).IsNegClosed) ∧ ((X 3).IsNegClosed ↔ (X 1).IsNegClosed) ∧
      ((X 2).IsSkewSubset ↔ (X 1).IsSkewSubset) ∧ ((X 3).IsSkewSubset ↔ (X 1).IsSkewSubset) := by
  have hdf := h.1.isDifferenceFamily
  exact ⟨⟨hdf.card_block 1, hdf.card_block 2, hdf.card_block 3⟩,
    by rw [← h.2.1, isNegClosed_unitMulFinset_iff],
    by rw [← h.sq_mul_block_one, isNegClosed_unitMulFinset_iff],
    by rw [← h.2.1, isSkewSubset_unitMulFinset_iff],
    by rw [← h.sq_mul_block_one, isSkewSubset_unitMulFinset_iff]⟩

@[simp, grind =] theorem hasSpinStructure_iff : HasSpinStructure k₀ k lam X μ ↔
    IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) = X 1 := by rfl
theorem HasSpinStructure.isMultiplierPair (h : HasSpinStructure k₀ k lam X μ) :
    IsMultiplierPair k₀ k lam X μ := h.1
theorem HasSpinStructure.isGoethalsSeidelDifferenceFamily (h : HasSpinStructure k₀ k lam X μ) :
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X := h.1.1
theorem HasSpinStructure.cube_mul_block_one (h : HasSpinStructure k₀ k lam X μ) :
    unitMulFinset (μ ^ 3) (X 1) = X 1 := by
  rw [show μ ^ 3 = μ * μ ^ 2 by rw [pow_succ', sq], unitMulFinset_mul, h.1.sq_mul_block_one, h.2]
theorem HasSpinStructure.isHadamard_cyclicGSMatrix (h : HasSpinStructure k₀ k lam X μ) :
    (cyclicGSMatrix X).IsHadamard :=
  Papers.arxiv_2404_14375.isHadamard_cyclicGSMatrix h.isGoethalsSeidelDifferenceFamily

@[simp, grind =] theorem hasSlideStructure_iff : HasSlideStructure k₀ k lam X μ ↔
    IsMultiplierPair k₀ k lam X μ ∧ unitMulFinset μ (X 3) ≠ X 1 := by rfl
theorem HasSlideStructure.isMultiplierPair (h : HasSlideStructure k₀ k lam X μ) :
    IsMultiplierPair k₀ k lam X μ := h.1
theorem HasSlideStructure.isGoethalsSeidelDifferenceFamily (h : HasSlideStructure k₀ k lam X μ) :
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X := h.1.1
theorem HasSlideStructure.isHadamard_cyclicGSMatrix (h : HasSlideStructure k₀ k lam X μ) :
    (cyclicGSMatrix X).IsHadamard :=
  Papers.arxiv_2404_14375.isHadamard_cyclicGSMatrix h.isGoethalsSeidelDifferenceFamily

theorem isMultiplierPair_iff_spin_or_slide :
    IsMultiplierPair k₀ k lam X μ ↔
      HasSpinStructure k₀ k lam X μ ∨ HasSlideStructure k₀ k lam X μ := by
  by_cases h3 : unitMulFinset μ (X 3) = X 1 <;> simp [h3]

theorem HasSpinStructure.compl_blocks123 (hv : 1 < v) (h : HasSpinStructure k₀ k lam X μ) :
    HasSpinStructure k₀ (v - k) (k₀ + 3 * (v - k) - v)
      ![X 0, Finset.univ \ X 1, Finset.univ \ X 2, Finset.univ \ X 3] μ := by
  let _ : Fact (1 < v) := ⟨hv⟩
  have hdf := h.isGoethalsSeidelDifferenceFamily.isDifferenceFamily
  have hkv : k ≤ v := hdf.card_block_le 1
  have hord := Finset.differenceFamilyOrder_eq_natCast_iff.mp
    h.isGoethalsSeidelDifferenceFamily.order_eq
  rw [Fin.sum_univ_four] at hord
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hord
  obtain ⟨g₀, hg₀⟩ := exists_ne (0 : ZMod v)
  have hsum_pos : ∀ g : ZMod v, g ≠ 0 →
      (Finset.addDiffCount (X 0) (X 0) g +
        Finset.addDiffCount (Finset.univ \ X 1) (Finset.univ \ X 1) g +
        Finset.addDiffCount (Finset.univ \ X 2) (Finset.univ \ X 2) g +
        Finset.addDiffCount (Finset.univ \ X 3) (Finset.univ \ X 3) g) + 6 * k = lam + 3 * v := by
    intro g hg
    have hc1 := Finset.addDiffCount_sdiff_univ (X 1) g
    have hc2 := Finset.addDiffCount_sdiff_univ (X 2) g
    have hc3 := Finset.addDiffCount_sdiff_univ (X 3) g
    rw [hdf.card_block 1, ZMod.card] at hc1; rw [hdf.card_block 2, ZMod.card] at hc2
    rw [hdf.card_block 3, ZMod.card] at hc3; dsimp at hc1 hc2 hc3
    have hs := hdf.sum_addDiffCount_eq hg; rw [Fin.sum_univ_four] at hs; omega
  have hge := hsum_pos g₀ hg₀
  refine ⟨⟨Finset.isGoethalsSeidelDifferenceFamily_iff.mpr
    ⟨Finset.isDifferenceFamily_iff.mpr ⟨ZMod.card v, fun i ↦ ?_, fun g hg ↦ ?_⟩, ?_⟩,
    by simp [unitMulFinset_sdiff_univ, h.1.2.1],
    by simp [unitMulFinset_sdiff_univ, h.1.2.2]⟩, by simp [unitMulFinset_sdiff_univ, h.2]⟩
  · fin_cases i
    · exact hdf.card_block 0
    · simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hdf.card_block 1, ZMod.card]
    · simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hdf.card_block 2, ZMod.card]
    · simp [Finset.card_sdiff_of_subset (Finset.subset_univ _), hdf.card_block 3, ZMod.card]
  · rw [Fin.sum_univ_four]; have hg_eq := hsum_pos g hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  · rw [Finset.differenceFamilyOrder_eq_natCast_iff, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
end MultiplierAPI

/-- Interchange blocks `X 1` and `X 3` of a 4-tuple `X : Fin 4 → α`. -/
def swapBlocks13 {α : Type*} (X : Fin 4 → α) : Fin 4 → α := ![X 0, X 3, X 2, X 1]
theorem swapBlocks13_def {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 X = ![X 0, X 3, X 2, X 1] := by rfl
@[simp, grind =] theorem swapBlocks13_zero {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 X 0 = X 0 := by rfl
@[simp, grind =] theorem swapBlocks13_one {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 X 1 = X 3 := by rfl
@[simp, grind =] theorem swapBlocks13_two {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 X 2 = X 2 := by rfl
@[simp, grind =] theorem swapBlocks13_three {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 X 3 = X 1 := by rfl
@[simp, grind =] theorem swapBlocks13_swapBlocks13 {α : Type*} (X : Fin 4 → α) :
    swapBlocks13 (swapBlocks13 X) = X := by ext i; fin_cases i <;> simp

theorem isGoethalsSeidelDifferenceFamily_swapBlocks13_iff {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] {v k₀ k lam : ℕ} {X : Fin 4 → Finset G} :
    Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam (swapBlocks13 X) ↔
      Finset.IsGoethalsSeidelDifferenceFamily v ![k₀, k, k, k] lam X := by
  have hX : swapBlocks13 X = X ∘ Equiv.swap (1 : Fin 4) 3 := by
    rw [swapBlocks13_def]; ext i x; fin_cases i <;> rfl
  have hk : (![k₀, k, k, k] : Fin 4 → ℕ) ∘ Equiv.swap (1 : Fin 4) 3 = ![k₀, k, k, k] := by
    ext i; fin_cases i <;> rfl
  rw [Finset.isGoethalsSeidelDifferenceFamily_iff, Finset.isGoethalsSeidelDifferenceFamily_iff, hX]
  refine and_congr_left fun _ ↦ ?_; conv_lhs => rw [← hk]
  exact Equiv.isDifferenceFamily_comp_iff (Equiv.swap (1 : Fin 4) 3)

section SwapAndOrder3
variable {v : ℕ} [NeZero v] {k₀ k lam : ℕ} {X : Fin 4 → Finset (ZMod v)} {μ : (ZMod v)ˣ}

theorem isMultiplierPair_swapBlocks13_inv_iff :
    IsMultiplierPair k₀ k lam (swapBlocks13 X) μ⁻¹ ↔ IsMultiplierPair k₀ k lam X μ := by
  simp only [isMultiplierPair_iff, isGoethalsSeidelDifferenceFamily_swapBlocks13_iff,
    swapBlocks13_one, swapBlocks13_two, swapBlocks13_three]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨h32, h21⟩ ↦ ⟨by rw [← h21, unitMulFinset_inv_cancel_right],
      by rw [← h32, unitMulFinset_inv_cancel_right]⟩,
     fun ⟨h12, h23⟩ ↦ ⟨by rw [← h23, unitMulFinset_inv_cancel_left],
      by rw [← h12, unitMulFinset_inv_cancel_left]⟩⟩

theorem hasSpinStructure_swapBlocks13_inv_iff :
    HasSpinStructure k₀ k lam (swapBlocks13 X) μ⁻¹ ↔ HasSpinStructure k₀ k lam X μ := by
  simp only [hasSpinStructure_iff, isMultiplierPair_swapBlocks13_inv_iff,
    swapBlocks13_one, swapBlocks13_three]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by rw [← h, unitMulFinset_inv_cancel_right],
    fun h ↦ by rw [← h, unitMulFinset_inv_cancel_left]⟩

theorem hasSlideStructure_swapBlocks13_inv_iff :
    HasSlideStructure k₀ k lam (swapBlocks13 X) μ⁻¹ ↔ HasSlideStructure k₀ k lam X μ := by
  simp only [hasSlideStructure_iff, isMultiplierPair_swapBlocks13_inv_iff,
    swapBlocks13_one, swapBlocks13_three]
  exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ by rw [← h, unitMulFinset_inv_cancel_right],
    fun h ↦ by rw [← h, unitMulFinset_inv_cancel_left]⟩

private def blockStabilizer (A : Finset (ZMod v)) : Subgroup (ZMod v)ˣ where
  carrier := {u | unitMulFinset u A = A}
  one_mem' := unitMulFinset_one A
  mul_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [unitMulFinset_mul, hb, ha]
  inv_mem' {a} ha := by
    dsimp at ha ⊢
    calc unitMulFinset a⁻¹ A = unitMulFinset a⁻¹ (unitMulFinset a A) := congrArg _ ha.symm
      _ = A := unitMulFinset_inv_cancel_left a A

theorem HasSpinStructure.exists_orderOf_eq_three (h : HasSpinStructure k₀ k lam X μ)
    (hne : X 1 ≠ X 2) : ∃ u : (ZMod v)ˣ, orderOf u = 3 := by
  let S : Subgroup (ZMod v)ˣ := blockStabilizer (X 1)
  let q : (ZMod v)ˣ ⧸ S := QuotientGroup.mk μ
  have hq_ne : q ≠ 1 := fun hq1 ↦ hne (((QuotientGroup.eq_one_iff μ).mp hq1).symm.trans h.1.2.1)
  have hq_cube : q ^ 3 = 1 := (QuotientGroup.eq_one_iff (μ ^ 3)).mpr h.cube_mul_block_one
  have hord3 : orderOf q = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hq_cube)
      with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hq_ne
    · exact h3
  have hdvd_units : 3 ∣ Fintype.card (ZMod v)ˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact dvd_trans (hord3 ▸ orderOf_dvd_natCard q) (S.index_eq_card ▸ S.index_dvd_card)
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact exists_prime_orderOf_dvd_card 3 hdvd_units
end SwapAndOrder3

/-- A normalized odd-order special parameter set `(v; k₀, k, k, k; lam)` (`2 * k₀ ≤ v`,
`2 * k ≤ v`) is of spin type if `(ZMod v)ˣ` has an element of order `3`. -/
def IsSpinTypeParamSet (v k₀ k lam : ℕ) : Prop :=
  Odd v ∧ 2 * k₀ ≤ v ∧ 2 * k ≤ v ∧ IsSpecialGSParamSet v k₀ k lam ∧ ∃ u : (ZMod v)ˣ, orderOf u = 3
theorem isSpinTypeParamSet_def (v k₀ k lam : ℕ) :
    IsSpinTypeParamSet v k₀ k lam = (Odd v ∧ 2 * k₀ ≤ v ∧ 2 * k ≤ v ∧
      IsSpecialGSParamSet v k₀ k lam ∧ ∃ u : (ZMod v)ˣ, orderOf u = 3) := by rfl
@[simp, grind =] theorem isSpinTypeParamSet_iff {v k₀ k lam : ℕ} :
    IsSpinTypeParamSet v k₀ k lam ↔ Odd v ∧ 2 * k₀ ≤ v ∧ 2 * k ≤ v ∧
      IsSpecialGSParamSet v k₀ k lam ∧ ∃ u : (ZMod v)ˣ, orderOf u = 3 := by rfl

theorem HasSpinStructure.isSpinTypeParamSet {v : ℕ} [NeZero v] {k₀ k lam : ℕ}
    {X : Fin 4 → Finset (ZMod v)} {μ : (ZMod v)ˣ} (hodd : Odd v) (hk₀ : 2 * k₀ ≤ v)
    (hk : 2 * k ≤ v) (h : HasSpinStructure k₀ k lam X μ) (hne : X 1 ≠ X 2) :
    IsSpinTypeParamSet v k₀ k lam :=
  ⟨hodd, hk₀, hk, h.1.isSpecialGSParamSet, h.exists_orderOf_eq_three hne⟩

/-- Kernel-decidable Boolean test for `IsSpecialGSParamSet v k₀ k lam`. -/
@[expose] def checkSpecialGSParamSet (v k₀ k lam : ℕ) : Bool :=
  (0 < v) && (k₀ ≤ v) && (k ≤ v) &&
    (k₀ * (k₀ - 1) + 3 * (k * (k - 1)) == lam * (v - 1)) && (k₀ + 3 * k == v + lam)
@[simp, grind =] theorem checkSpecialGSParamSet_eq_true_iff {v k₀ k lam : ℕ} :
    checkSpecialGSParamSet v k₀ k lam = true ↔ IsSpecialGSParamSet v k₀ k lam := by
  rw [isSpecialGSParamSet_iff_arith]; simp [checkSpecialGSParamSet, and_assoc]

/-- 32-step chunked Boolean existential check over `[base, base + n)`. -/
@[expose] def rangeAnyChunk (p : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => p (base + j) || rangeAnyChunk p base j
/-- 2-level 32-step Boolean existential check over `[0, 32 * nb)`. -/
@[expose] def rangeAny32 (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | b + 1 => rangeAnyChunk p (32 * b) 32 || rangeAny32 p b

private lemma rangeAny32_eq_true_iff (p : ℕ → Bool) (nb : ℕ) :
    rangeAny32 p nb = true ↔ ∃ x < 32 * nb, p x = true := by
  have hchunk : ∀ base n : ℕ, rangeAnyChunk p base n = true ↔ ∃ j < n, p (base + j) = true := by
    intro base n; induction n with
    | zero => simp [rangeAnyChunk]
    | succ j ih =>
      simp only [rangeAnyChunk, Bool.or_eq_true, ih]
      refine ⟨fun h ↦ h.elim (fun hj ↦ ⟨j, by omega, hj⟩) fun ⟨i, hi, hp⟩ ↦ ⟨i, by omega, hp⟩,
        fun ⟨i, hi, hp⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le (by omega : i ≤ j) with rfl | hlt
      · exact Or.inl hp
      · exact Or.inr ⟨i, hlt, hp⟩
  induction nb with
  | zero => simp [rangeAny32]
  | succ b ih =>
    simp only [rangeAny32, Bool.or_eq_true, hchunk, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨j, hj, hp⟩ ↦ ⟨32 * b + j, by omega, hp⟩)
      fun ⟨x, hx, hp⟩ ↦ ⟨x, by omega, hp⟩, fun ⟨x, hx, hpx⟩ ↦ ?_⟩
    by_cases hxb : x < 32 * b
    · exact Or.inr ⟨x, hxb, hpx⟩
    · exact Or.inl ⟨x - 32 * b, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩

/-- Kernel-decidable Boolean test for `∃ u : (ZMod v)ˣ, orderOf u = 3`. -/
@[expose] def hasOrder3UnitBool (v : ℕ) : Bool :=
  rangeAny32 (fun x ↦ (x < v) && (2 ≤ x) && (Nat.gcd x v == 1) && ((x ^ 3) % v == 1))
    ((v + 31) / 32)

@[simp, grind =] theorem hasOrder3UnitBool_eq_true_iff {v : ℕ} :
    hasOrder3UnitBool v = true ↔ ∃ u : (ZMod v)ˣ, orderOf u = 3 := by
  rcases v with _ | _ | m
  · rw [show hasOrder3UnitBool 0 = false from rfl]; simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, hu⟩
    have hsq : u ^ 2 = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hsq); omega
  · rw [show hasOrder3UnitBool 1 = false from rfl]; simp only [Bool.false_eq_true, false_iff]
    rintro ⟨u, hu⟩; change (ZMod 1)ˣ at u
    have hu1 : u = 1 := Units.ext (Subsingleton.elim (u : ZMod 1) 1)
    rw [hu1, orderOf_one] at hu; omega
  · set n := m + 2; let _ : Fact (1 < n) := ⟨by omega⟩; let _ : NeZero n := ⟨by omega⟩
    rw [hasOrder3UnitBool, rangeAny32_eq_true_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; constructor
    · rintro ⟨x, _, ⟨⟨hxv, hx2⟩, hcop⟩, hcube⟩
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime x hcop
      have hu_ne : u ≠ 1 := fun h1 ↦ by
        have hval := congrArg (fun z : (ZMod n)ˣ ↦ (z : ZMod n).val) h1
        dsimp [u] at hval; rw [ZMod.val_natCast_of_lt hxv, ZMod.val_one] at hval; omega
      have hu_cube : u ^ 3 = 1 := Units.ext <| by
        rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ← Nat.cast_pow,
          ← ZMod.natCast_mod, hcube, Nat.cast_one, Units.val_one]
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hu_cube)
        with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne
      · exact ⟨u, h3⟩
    · rintro ⟨u, hu⟩
      have hu_ne : u ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hu; omega
      have hu_cube : u ^ 3 = 1 := hu ▸ pow_orderOf_eq_one u
      set x := (u : ZMod n).val with hx_def
      have hx0 : x ≠ 0 := fun h0 ↦ Units.ne_zero u <| by
        rw [← ZMod.natCast_zmod_val (u : ZMod n), ← hx_def, h0, Nat.cast_zero]
      have hx1 : x ≠ 1 := fun h1 ↦ hu_ne <| Units.ext <| by
        rw [← ZMod.natCast_zmod_val (u : ZMod n), ← hx_def, h1, Nat.cast_one, Units.val_one]
      have hc : (((x ^ 3 : ℕ) : ZMod n)).val = ((1 : ZMod n)).val := congrArg ZMod.val <| by
        rw [Nat.cast_pow, hx_def, ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu_cube,
          Units.val_one]
      rw [ZMod.val_natCast, ZMod.val_one] at hc
      have hlt : x < n := ZMod.val_lt _
      exact ⟨x, by omega, ⟨⟨hlt, by omega⟩, ZMod.val_coe_unit_coprime u⟩, hc⟩

/-- Kernel-decidable Boolean test for `IsSpinTypeParamSet v k₀ k lam`. -/
@[expose] def checkSpinTypeParamSet (v k₀ k lam : ℕ) : Bool :=
  (v % 2 == 1) && (2 * k₀ ≤ v) && (2 * k ≤ v) &&
    checkSpecialGSParamSet v k₀ k lam && hasOrder3UnitBool v
@[simp, grind =] theorem checkSpinTypeParamSet_eq_true_iff {v k₀ k lam : ℕ} :
    checkSpinTypeParamSet v k₀ k lam = true ↔ IsSpinTypeParamSet v k₀ k lam := by
  rw [isSpinTypeParamSet_iff, ← checkSpecialGSParamSet_eq_true_iff,
    ← hasOrder3UnitBool_eq_true_iff, Nat.odd_iff]
  simp [checkSpinTypeParamSet, and_assoc]

/-! ### 4. Symmetry Classes: Good `(ks)`, Best `(sk)` & Williamson `(ss)` -/

/-- A 4-block family `X` has good symmetry `(ks)` if `X 0` is skew and `X 1..X 3` are symmetric. -/
def IsGoodGSFamily {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X : Fin 4 → Finset G) : Prop :=
  (X 0).IsSkewSubset ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsNegClosed
theorem isGoodGSFamily_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X : Fin 4 → Finset G) :
    IsGoodGSFamily X = ((X 0).IsSkewSubset ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsNegClosed) := by rfl
@[simp, grind =] theorem isGoodGSFamily_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {X : Fin 4 → Finset G} :
    IsGoodGSFamily X ↔ (X 0).IsSkewSubset ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsNegClosed := by rfl

/-- A 4-block family `X` has best symmetry `(sk)` if `X 0` is symmetric and `X 1..X 3` are skew. -/
def IsBestGSFamily {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X : Fin 4 → Finset G) : Prop :=
  (X 0).IsNegClosed ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsSkewSubset
theorem isBestGSFamily_def {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (X : Fin 4 → Finset G) :
    IsBestGSFamily X = ((X 0).IsNegClosed ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsSkewSubset) := by rfl
@[simp, grind =] theorem isBestGSFamily_iff {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {X : Fin 4 → Finset G} :
    IsBestGSFamily X ↔ (X 0).IsNegClosed ∧ ∀ i : Fin 4, i ≠ 0 → (X i).IsSkewSubset := by rfl

/-- A 4-block family `X` has Williamson symmetry `(ss)` if all four blocks are symmetric. -/
def IsWilliamsonGSFamily {G : Type*} [Neg G] (X : Fin 4 → Finset G) : Prop :=
  ∀ i : Fin 4, (X i).IsNegClosed
theorem isWilliamsonGSFamily_def {G : Type*} [Neg G] (X : Fin 4 → Finset G) :
    IsWilliamsonGSFamily X = ∀ i : Fin 4, (X i).IsNegClosed := by rfl
@[simp, grind =] theorem isWilliamsonGSFamily_iff {G : Type*} [Neg G] {X : Fin 4 → Finset G} :
    IsWilliamsonGSFamily X ↔ ∀ i : Fin 4, (X i).IsNegClosed := by rfl

section SymmetryAPI
variable {v : ℕ} [NeZero v] {k₀ k lam : ℕ} {X : Fin 4 → Finset (ZMod v)} {μ : (ZMod v)ˣ}

theorem IsMultiplierPair.isGoodGSFamily_iff (h : IsMultiplierPair k₀ k lam X μ) :
    IsGoodGSFamily X ↔ (X 0).IsSkewSubset ∧ (X 1).IsNegClosed := by
  have hs := h.blocks_same_size_and_symmetry
  rw [Papers.arxiv_2404_14375.isGoodGSFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ hall 1 (by decide), fun h1 i hi ↦ ?_⟩
  fin_cases i; exacts [absurd rfl hi, h1, hs.2.1.mpr h1, hs.2.2.1.mpr h1]

theorem IsMultiplierPair.isBestGSFamily_iff (h : IsMultiplierPair k₀ k lam X μ) :
    IsBestGSFamily X ↔ (X 0).IsNegClosed ∧ (X 1).IsSkewSubset := by
  have hs := h.blocks_same_size_and_symmetry
  rw [Papers.arxiv_2404_14375.isBestGSFamily_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall ↦ hall 1 (by decide), fun h1 i hi ↦ ?_⟩
  fin_cases i; exacts [absurd rfl hi, h1, hs.2.2.2.1.mpr h1, hs.2.2.2.2.mpr h1]

theorem IsMultiplierPair.isWilliamsonGSFamily_iff (h : IsMultiplierPair k₀ k lam X μ) :
    IsWilliamsonGSFamily X ↔ (X 0).IsNegClosed ∧ (X 1).IsNegClosed := by
  have hs := h.blocks_same_size_and_symmetry
  rw [Papers.arxiv_2404_14375.isWilliamsonGSFamily_iff]
  refine ⟨fun hall ↦ ⟨hall 0, hall 1⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  fin_cases i; exacts [h0, h1, hs.2.1.mpr h1, hs.2.2.1.mpr h1]
end SymmetryAPI

theorem IsGoodGSFamily.isSkewHadamard_cyclicGSMatrix {v : ℕ} [NeZero v] {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    (hGS : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) (hG : IsGoodGSFamily X) :
    (cyclicGSMatrix X).IsSkewHadamard :=
  Papers.arxiv_2404_14375.isSkewHadamard_cyclicGSMatrix hGS hG.1

theorem isSymm_cyclicGSBlock {v : ℕ} [NeZero v] {D : Finset (ZMod v)} (hD : D.IsNegClosed) :
    (Finset.cyclicGSBlock D).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Finset.cyclicGSBlock_apply, map_sub]
  have hiff : ZMod.finEquiv v i - ZMod.finEquiv v j ∈ D ↔
      ZMod.finEquiv v j - ZMod.finEquiv v i ∈ D := by
    rw [show ZMod.finEquiv v i - ZMod.finEquiv v j =
      -(ZMod.finEquiv v j - ZMod.finEquiv v i) by abel]
    exact ⟨fun h ↦ neg_neg (ZMod.finEquiv v j - ZMod.finEquiv v i) ▸ hD h, fun h ↦ hD h⟩
  simp [hiff]

theorem IsWilliamsonGSFamily.isWilliamsonType_cyclicGSBlock {v : ℕ} [NeZero v] {k : Fin 4 → ℕ}
    {lam : ℕ} {X : Fin 4 → Finset (ZMod v)}
    (hGS : Finset.IsGoethalsSeidelDifferenceFamily v k lam X) (hW : IsWilliamsonGSFamily X) :
    Matrix.IsWilliamsonType (Finset.cyclicGSBlock (X 0)) (Finset.cyclicGSBlock (X 1))
      (Finset.cyclicGSBlock (X 2)) (Finset.cyclicGSBlock (X 3)) := by
  have hamic : ∀ i j : Fin 4,
      Matrix.AreAmicable (Finset.cyclicGSBlock (X i)) (Finset.cyclicGSBlock (X j)) := fun i j ↦
    Matrix.AreAmicable.of_commute_of_isSymm
      ((Finset.isRowCirculant_cyclicGSBlock (X i)).mul_comm
        (Finset.isRowCirculant_cyclicGSBlock (X j)))
      (isSymm_cyclicGSBlock (hW i)) (isSymm_cyclicGSBlock (hW j))
  have hsub : ∀ D : Finset (ZMod v), Finset.cyclicGSBlock D * (Finset.cyclicGSBlock D)ᵀ =
      (Finset.gsIncidenceMatrix D * (Finset.gsIncidenceMatrix D)ᵀ).submatrix
        (ZMod.finEquiv v) (ZMod.finEquiv v) := fun D ↦ by
    have heq : Finset.cyclicGSBlock D =
        (Finset.gsIncidenceMatrix D).submatrix (ZMod.finEquiv v) (ZMod.finEquiv v) := by
      ext i j; simp [Finset.cyclicGSBlock_apply, Finset.gsIncidenceMatrix_apply, map_sub]
    rw [heq]; exact Matrix.submatrix_mul_equiv (Finset.gsIncidenceMatrix D)
      (Finset.gsIncidenceMatrix D)ᵀ (ZMod.finEquiv v) (ZMod.finEquiv v).toEquiv (ZMod.finEquiv v)
  refine ⟨Finset.isPmOne_cyclicGSBlock _, Finset.isPmOne_cyclicGSBlock _,
    Finset.isPmOne_cyclicGSBlock _, Finset.isPmOne_cyclicGSBlock _, ?_,
    hamic 0 1, hamic 0 2, hamic 0 3, hamic 1 2, hamic 1 3, hamic 2 3⟩
  simp_rw [hsub]; ext i j; have hdf := hGS.isDifferenceFamily
  have hsum : (∑ t : Fin 4, (Finset.gsIncidenceMatrix (X t) * (Finset.gsIncidenceMatrix (X t))ᵀ)
      (ZMod.finEquiv v i) (ZMod.finEquiv v j)) =
      ((4 * Fintype.card (Fin v) : ℤ) • (1 : Matrix (Fin v) (Fin v) ℤ)) i j := by
    simp_rw [Finset.gsIncidenceMatrix_mul_transpose_eq_ite, ZMod.card, Fintype.card_fin,
      (ZMod.finEquiv v).injective.eq_iff]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_zero]
      have hne := sub_ne_zero.mpr ((ZMod.finEquiv v).injective.ne (Ne.symm hij))
      have hcast : ∑ t : Fin 4,
          (Finset.addDiffCount (X t) (X t) (ZMod.finEquiv v j - ZMod.finEquiv v i) : ℤ) = lam :=
        mod_cast hdf.sum_addDiffCount_eq hne
      have hord := hGS.order_eq; rw [Finset.differenceFamilyOrder_apply] at hord
      simp_rw [hdf.card_block]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat, hcast]; linarith
  rw [Fin.sum_univ_four] at hsum; simpa only [Matrix.add_apply, Matrix.submatrix_apply] using hsum

/-! ### 5. Fast Kernel-Certified `H`-Orbit & Bitmask Autocorrelation Verifier -/

/-- Union of `H`-orbits `{(h * r : ZMod v) | h ∈ H, r ∈ reps}` in `ZMod v`. -/
def orbitFinset (v : ℕ) (H reps : List ℕ) : Finset (ZMod v) :=
  (H.flatMap fun h ↦ reps.map fun r ↦ ((h * r : ℕ) : ZMod v)).toFinset
theorem orbitFinset_def (v : ℕ) (H reps : List ℕ) :
    orbitFinset v H reps =
      (H.flatMap fun h ↦ reps.map fun r ↦ ((h * r : ℕ) : ZMod v)).toFinset := by rfl
@[simp, grind =] theorem mem_orbitFinset {v : ℕ} {H reps : List ℕ} {x : ZMod v} :
    x ∈ orbitFinset v H reps ↔ ∃ h ∈ H, ∃ r ∈ reps, ((h * r : ℕ) : ZMod v) = x := by
  simp [orbitFinset_def]

/-- The 4-block family `![X₀, X₁, μ X₁, μ² X₁]` generated from `(X₀, X₁)` and multiplier `μ`. -/
def generatedFamily (v : ℕ) (μ : (ZMod v)ˣ) (X₀ X₁ : Finset (ZMod v)) :
    Fin 4 → Finset (ZMod v) := ![X₀, X₁, unitMulFinset μ X₁, unitMulFinset (μ ^ 2) X₁]
theorem generatedFamily_def (v : ℕ) (μ : (ZMod v)ˣ) (X₀ X₁ : Finset (ZMod v)) :
    generatedFamily v μ X₀ X₁ = ![X₀, X₁, unitMulFinset μ X₁, unitMulFinset (μ ^ 2) X₁] := by rfl
@[simp, grind =] theorem generatedFamily_zero (v : ℕ) (μ : (ZMod v)ˣ)
    (X₀ X₁ : Finset (ZMod v)) : generatedFamily v μ X₀ X₁ 0 = X₀ := by rfl
@[simp, grind =] theorem generatedFamily_one (v : ℕ) (μ : (ZMod v)ˣ)
    (X₀ X₁ : Finset (ZMod v)) : generatedFamily v μ X₀ X₁ 1 = X₁ := by rfl
@[simp, grind =] theorem generatedFamily_two (v : ℕ) (μ : (ZMod v)ˣ)
    (X₀ X₁ : Finset (ZMod v)) : generatedFamily v μ X₀ X₁ 2 = unitMulFinset μ X₁ := by rfl
@[simp, grind =] theorem generatedFamily_three (v : ℕ) (μ : (ZMod v)ˣ)
    (X₀ X₁ : Finset (ZMod v)) : generatedFamily v μ X₀ X₁ 3 = unitMulFinset (μ ^ 2) X₁ := by rfl

/-- Multiply orbit representatives by `u` modulo `v`. -/
@[expose] def mulReps (v u : ℕ) (reps : List ℕ) : List ℕ := reps.map fun r ↦ (u * r) % v
/-- Negate orbit representatives modulo `v`. -/
@[expose] def negReps (v : ℕ) (reps : List ℕ) : List ℕ := reps.map fun r ↦ (v - r % v) % v

theorem unitMulFinset_orbitFinset {v u : ℕ} {μ : (ZMod v)ˣ}
    (hμ : (μ : ZMod v) = (u : ZMod v)) (H reps : List ℕ) :
    unitMulFinset μ (orbitFinset v H reps) = orbitFinset v H (mulReps v u reps) := by
  ext y; simp only [mem_unitMulFinset, mem_orbitFinset, mulReps, List.mem_map]; constructor
  · rintro ⟨_, ⟨h, hh, r, hr, rfl⟩, rfl⟩; refine ⟨h, hh, (u * r) % v, ⟨r, hr, rfl⟩, ?_⟩
    rw [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hμ]; ring
  · rintro ⟨h, hh, _, ⟨r, hr, rfl⟩, rfl⟩; refine ⟨((h * r : ℕ) : ZMod v), ⟨h, hh, r, hr, rfl⟩, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hμ]; ring

theorem neg_orbitFinset {v : ℕ} [NeZero v] (H reps : List ℕ) :
    -(orbitFinset v H reps) = orbitFinset v H (negReps v reps) := by
  have hv : 0 < v := NeZero.pos v
  have hneg : ∀ r : ℕ, (((v - r % v) % v : ℕ) : ZMod v) = -(r : ZMod v) := fun r ↦ by
    rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt r hv)), ZMod.natCast_self,
      zero_sub, ZMod.natCast_mod]
  ext y; simp only [Finset.mem_neg, mem_orbitFinset, negReps, List.mem_map]; constructor
  · rintro ⟨_, ⟨h, hh, r, hr, rfl⟩, rfl⟩; refine ⟨h, hh, (v - r % v) % v, ⟨r, hr, rfl⟩, ?_⟩
    rw [Nat.cast_mul, hneg, Nat.cast_mul, mul_neg]
  · rintro ⟨h, hh, _, ⟨r, hr, rfl⟩, rfl⟩; refine ⟨((h * r : ℕ) : ZMod v), ⟨h, hh, r, hr, rfl⟩, ?_⟩
    rw [Nat.cast_mul, Nat.cast_mul, hneg, mul_neg]

/-- 4-bit nibble popcount on `Nat`. -/
@[expose] def pop4 (x : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.land x 1) (Nat.land (Nat.shiftRight x 1) 1))
    (Nat.add (Nat.land (Nat.shiftRight x 2) 1) (Nat.land (Nat.shiftRight x 3) 1))
/-- 16-bit balanced popcount on `Nat`. -/
@[expose] def pop16 (x : ℕ) : ℕ :=
  Nat.add (Nat.add (pop4 x) (pop4 (Nat.shiftRight x 4)))
    (Nat.add (pop4 (Nat.shiftRight x 8)) (pop4 (Nat.shiftRight x 12)))
/-- 64-bit balanced popcount on `Nat`. -/
@[expose] def pop64 (x : ℕ) : ℕ :=
  Nat.add (Nat.add (pop16 x) (pop16 (Nat.shiftRight x 16)))
    (Nat.add (pop16 (Nat.shiftRight x 32)) (pop16 (Nat.shiftRight x 48)))
/-- Word-level popcount over `w` 64-bit limbs. -/
@[expose] def popWords : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, m => Nat.add (pop64 m) (popWords w (Nat.shiftRight m 64))
/-- Bitmask popcount for subsets of `{0, ..., v - 1}` (`(v + 63) / 64` 64-bit limbs). -/
@[expose] def popCount (v mask : ℕ) : ℕ := popWords ((v + 63) / 64) mask
/-- Cyclic shift-and-mask `((mask >>> g) ||| (mask <<< (v - g))) &&& mask` for `1 ≤ g < v`. -/
@[expose] def rotAnd (v mask g : ℕ) : ℕ := (((mask >>> g) ||| (mask <<< (v - g))) &&& mask)
/-- 2-level bitmask of `orbitFinset v H reps` in `{0, ..., v - 1}`. -/
@[expose] def orbitMask (v : ℕ) (H reps : List ℕ) : ℕ :=
  H.foldr (fun h acc ↦ Nat.lor
    (reps.foldr (fun r acc' ↦ Nat.lor (Nat.shiftLeft 1 (Nat.mod (Nat.mul h r) v)) acc') 0) acc) 0
/-- Total 4-block self-difference count at shift `g` (`1 ≤ g < v`) from bitmasks `m₀..m₃`. -/
@[expose] def fourBlockDiffCount (v m₀ m₁ m₂ m₃ g : ℕ) : ℕ :=
  (popCount v (rotAnd v m₀ g) + popCount v (rotAnd v m₁ g)) +
    (popCount v (rotAnd v m₂ g) + popCount v (rotAnd v m₃ g))
/-- Verify that every `h ∈ H` is coprime to `v` and `H` is closed under multiplication mod `v`. -/
@[expose] def checkHSubgroup (v : ℕ) (H : List ℕ) : Bool :=
  H.all fun h₁ ↦ (Nat.gcd h₁ v == 1) && H.all fun h₂ ↦ H.any fun h₃ ↦ (h₃ % v == (h₁ * h₂) % v)
/-- Bitmask of the signed `H`-orbit `{± h * r mod v | h ∈ H}`. -/
@[expose] def pmOrbitMask (v r : ℕ) (H : List ℕ) : ℕ :=
  H.foldr (fun h acc ↦ (let x := (h * r) % v; (1 <<< x) ||| (1 <<< ((v - x) % v))) ||| acc) 0

/-- 32-step chunk of the `±H`-orbit-reduced autocorrelation check over `[base, base + n)`. -/
@[expose] def diffChunk (v lam m₀ m₁ m₂ m₃ : ℕ) (H : List ℕ) (base : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, cov => (true, cov)
  | j + 1, cov =>
    let r := base + j
    if (r == 0) || !(r < v) || cov.testBit r then diffChunk v lam m₀ m₁ m₂ m₃ H base j cov
    else if fourBlockDiffCount v m₀ m₁ m₂ m₃ r == lam then
      diffChunk v lam m₀ m₁ m₂ m₃ H base j (cov ||| pmOrbitMask v r H)
    else (false, cov)

/-- 2-level outer loop of the `±H`-orbit-reduced autocorrelation check over `b` 32-step blocks. -/
@[expose] def diffOuter (v lam m₀ m₁ m₂ m₃ : ℕ) (H : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | b + 1, base, cov =>
    match diffChunk v lam m₀ m₁ m₂ m₃ H base 32 cov with
    | (true, cov') => diffOuter v lam m₀ m₁ m₂ m₃ H b (base + 32) cov'
    | (false, _) => false

/-- `±H`-orbit-reduced check that `fourBlockDiffCount = lam` for all `1 ≤ r < v`. -/
@[expose] def checkDiffSum (v lam m₀ m₁ m₂ m₃ : ℕ) (H : List ℕ) : Bool :=
  diffOuter v lam m₀ m₁ m₂ m₃ H ((v + 31) / 32) 0 0

/-- Fast kernel-reducible certificate that `generatedFamily` from `(H, reps₀, reps₁, u)` is a
special Goethals–Seidel multiplier pair with parameters `(v; k₀, k, k, k; lam)`. -/
@[expose] def checkGSGenerated (v k₀ k lam u : ℕ) (H reps₀ reps₁ : List ℕ) : Bool :=
  (0 < v) && (Nat.gcd u v == 1) && (k₀ + 3 * k == v + lam) && checkHSubgroup v H &&
    (let m₀ := orbitMask v H reps₀; let m₁ := orbitMask v H reps₁
     let r₂ := mulReps v u reps₁; let m₂ := orbitMask v H r₂
     let m₃ := orbitMask v H (mulReps v u r₂)
     (popCount v m₀ == k₀) && (popCount v m₁ == k) && checkDiffSum v lam m₀ m₁ m₂ m₃ H)

/-- Fast kernel-reducible certificate for `HasSpinStructure` on `generatedFamily`. -/
@[expose] def checkSpinGenerated (v k₀ k lam u : ℕ) (H reps₀ reps₁ : List ℕ) : Bool :=
  checkGSGenerated v k₀ k lam u H reps₀ reps₁ &&
    (orbitMask v H (mulReps v u (mulReps v u (mulReps v u reps₁))) == orbitMask v H reps₁)
/-- Fast kernel-reducible certificate for `HasSlideStructure` on `generatedFamily`. -/
@[expose] def checkSlideGenerated (v k₀ k lam u : ℕ) (H reps₀ reps₁ : List ℕ) : Bool :=
  checkGSGenerated v k₀ k lam u H reps₀ reps₁ &&
    (orbitMask v H (mulReps v u (mulReps v u (mulReps v u reps₁))) != orbitMask v H reps₁)
/-- Fast kernel-reducible skewness check for `orbitFinset v H reps`. -/
@[expose] def checkOrbitSkew (v : ℕ) (H reps : List ℕ) : Bool :=
  (0 < v) && (let m := orbitMask v H reps; let nm := orbitMask v H (negReps v reps)
    (!m.testBit 0) && ((m &&& nm) == 0) && ((m ||| nm ||| 1) == (1 <<< v) - 1))
/-- Fast kernel-reducible symmetry (`IsNegClosed`) check for `orbitFinset v H reps`. -/
@[expose] def checkOrbitSymm (v : ℕ) (H reps : List ℕ) : Bool :=
  (0 < v) && (orbitMask v H (negReps v reps) == orbitMask v H reps)
/-- Fast kernel-reducible check that `orbitFinset v H reps₀` is fixed by `u`. -/
@[expose] def checkOrbitFixed (v u : ℕ) (H reps₀ : List ℕ) : Bool :=
  (0 < v) && (orbitMask v H (mulReps v u reps₀) == orbitMask v H reps₀)
/-- Fast kernel-reducible check that `X 3 = -X 1` in `generatedFamily`. -/
@[expose] def checkBlock3EqNegBlock1 (v u : ℕ) (H reps₁ : List ℕ) : Bool :=
  (0 < v) && (orbitMask v H (mulReps v u (mulReps v u reps₁)) == orbitMask v H (negReps v reps₁))
/-- Fast kernel-reducible check that `X 1 ≠ X 2` in `generatedFamily`. -/
@[expose] def checkNondegenOrbit (v u : ℕ) (H reps₁ : List ℕ) : Bool :=
  (0 < v) && (orbitMask v H (mulReps v u reps₁) != orbitMask v H reps₁)

private def RepresentsMask (v mask : ℕ) (A : Finset (ZMod v)) : Prop :=
  ∀ y : ℕ, mask.testBit y = true ↔ y < v ∧ (y : ZMod v) ∈ A

private lemma representsMask_eq_iff {v m₁ m₂ : ℕ} [NeZero v] {A₁ A₂ : Finset (ZMod v)}
    (h₁ : RepresentsMask v m₁ A₁) (h₂ : RepresentsMask v m₂ A₂) : A₁ = A₂ ↔ m₁ = m₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact Nat.eq_of_testBit_eq fun y ↦ Bool.eq_iff_iff.mpr ((h₁ y).trans (h₂ y).symm)
  · subst h; ext x; simpa only [ZMod.val_lt x, true_and, ZMod.natCast_zmod_val] using
      (h₁ x.val).symm.trans (h₂ x.val)

private lemma testBit_one_shiftLeft (k y : ℕ) : (1 <<< k).testBit y = decide (k = y) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_foldr_or {α : Type*} (f : α → ℕ) (l : List α) (y : ℕ) :
    (l.foldr (fun a acc ↦ f a ||| acc) 0).testBit y = l.any fun a ↦ (f a).testBit y := by
  induction l with | nil => simp | cons a tl ih => simp [Nat.testBit_or, ih]

private lemma representsMask_orbitMask (v : ℕ) [NeZero v] (H reps : List ℕ) :
    RepresentsMask v (orbitMask v H reps) (orbitFinset v H reps) := by
  have hv : 0 < v := NeZero.pos v; intro y
  change (H.foldr (fun h acc ↦
    reps.foldr (fun r acc' ↦ (1 <<< ((h * r) % v)) ||| acc') 0 ||| acc) 0).testBit y = true ↔ _
  rw [testBit_foldr_or]
  simp only [testBit_foldr_or, testBit_one_shiftLeft, List.any_eq_true, decide_eq_true_eq,
    mem_orbitFinset]
  refine ⟨fun ⟨h, hh, r, hr, heq⟩ ↦ ⟨heq ▸ Nat.mod_lt _ hv, h, hh, r, hr,
    heq ▸ (ZMod.natCast_mod (h * r) v).symm⟩, fun ⟨hy, h, hh, r, hr, hc⟩ ↦ ⟨h, hh, r, hr, ?_⟩⟩
  have hval := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hy] at hval

private lemma checkHSubgroup_stabilizes {v : ℕ} {H : List ℕ}
    (hc : checkHSubgroup v H = true) (h₁ : ℕ) (hh₁ : h₁ ∈ H) :
    ∃ uh : (ZMod v)ˣ, (uh : ZMod v) = (h₁ : ZMod v) ∧
      ∀ reps : List ℕ, unitMulFinset uh (orbitFinset v H reps) = orbitFinset v H reps := by
  simp only [checkHSubgroup, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hcop, hcl⟩ := hc h₁ hh₁
  let uh : (ZMod v)ˣ := ZMod.unitOfCoprime h₁ hcop
  have huh : (uh : ZMod v) = (h₁ : ZMod v) := ZMod.coe_unitOfCoprime h₁ hcop
  refine ⟨uh, huh, fun reps ↦ Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (card_unitMulFinset uh _).ge⟩
  rw [mem_unitMulFinset] at hy; rcases hy with ⟨_, hx, rfl⟩
  rw [mem_orbitFinset] at hx ⊢; rcases hx with ⟨h₂, hh₂, r, hr, rfl⟩
  obtain ⟨h₃, hh₃, hmod⟩ := hcl h₂ hh₂; refine ⟨h₃, hh₃, r, hr, ?_⟩
  have hc3 : (h₃ : ZMod v) = (h₁ : ZMod v) * (h₂ : ZMod v) := by
    rw [← ZMod.natCast_mod h₃ v, hmod, ZMod.natCast_mod, Nat.cast_mul]
  rw [Nat.cast_mul, hc3, huh, Nat.cast_mul, mul_assoc]

private lemma popWords_eq_card_filter (w m : ℕ) :
    popWords w m = #((Finset.range (64 * w)).filter fun y ↦ m.testBit y) := by
  have hand1 : ∀ x : ℕ, x &&& 1 = if x.testBit 0 then 1 else 0 := fun x ↦ by
    rw [Nat.and_one_is_mod, Nat.testBit_zero]
    by_cases h : x % 2 = 1
    · simp [h]
    · simp [h]; omega
  have hpop4 : ∀ x : ℕ, pop4 x = #((Finset.range 4).filter fun i ↦ x.testBit i) := fun x ↦ by
    change ((x &&& 1) + ((x >>> 1) &&& 1)) + (((x >>> 2) &&& 1) + ((x >>> 3) &&& 1)) = _
    rw [show Finset.range 4 = {0, 1, 2, 3} by decide]
    simp only [hand1, Nat.testBit_shiftRight, Finset.filter_insert, Finset.filter_singleton]
    cases x.testBit 0 <;> cases x.testBit 1 <;> cases x.testBit 2 <;> cases x.testBit 3 <;> decide
  have hsh : ∀ (x a b : ℕ), (x >>> a) >>> b = x >>> (a + b) := fun x a b ↦
    Nat.eq_of_testBit_eq fun i ↦ by simp [Nat.testBit_shiftRight, add_assoc, add_comm a]
  have hsplit : ∀ a b x : ℕ, #((Finset.range (a + b)).filter fun y ↦ x.testBit y) =
      #((Finset.range a).filter fun y ↦ x.testBit y) +
        #((Finset.range b).filter fun y ↦ (x >>> a).testBit y) := fun a b x ↦ by
    let S₁ := (Finset.range a).filter fun y ↦ x.testBit y
    let S₂ := ((Finset.range b).filter fun y ↦ (x >>> a).testBit y).map (addLeftEmbedding a)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      rcases Finset.mem_map.mp hy2 with ⟨z, _, rfl⟩
      have hya := Finset.mem_range.mp (Finset.mem_filter.mp hy1).1
      change a + z < a at hya; omega
    have hcard2 : #S₂ = #((Finset.range b).filter fun y ↦ (x >>> a).testBit y) := Finset.card_map _
    rw [← hcard2, ← Finset.card_union_of_disjoint hdisj]; congr 1; ext y
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_map,
      addLeftEmbedding_apply, Nat.testBit_shiftRight]
    by_cases hya : y < a
    · exact ⟨fun h ↦ Or.inl ⟨hya, h.2⟩, fun h ↦ by
        rcases h with h1 | ⟨z, _, hzy⟩; exacts [⟨by omega, h1.2⟩, by omega]⟩
    · refine ⟨fun ⟨hy, hmy⟩ ↦ Or.inr ⟨y - a, ⟨by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩,
        Nat.add_sub_cancel' (by omega)⟩, fun h ↦ ?_⟩
      rcases h with ⟨hlt, _⟩ | ⟨z, ⟨hz, hmz⟩, rfl⟩
      · exact absurd hlt hya
      · exact ⟨by omega, hmz⟩
  have hpop16 : ∀ x : ℕ, pop16 x = #((Finset.range 16).filter fun y ↦ x.testBit y) := fun x ↦ by
    change (pop4 x + pop4 (x >>> 4)) + (pop4 (x >>> 8) + pop4 (x >>> 12)) = _
    rw [show (16 : ℕ) = (4 + 4) + (4 + 4) from rfl, hsplit (4 + 4) (4 + 4), hsplit 4 4,
      hsplit 4 4, hsh]; simp only [hpop4]
  have hpop64 : ∀ x : ℕ, pop64 x = #((Finset.range 64).filter fun y ↦ x.testBit y) := fun x ↦ by
    change (pop16 x + pop16 (x >>> 16)) + (pop16 (x >>> 32) + pop16 (x >>> 48)) = _
    rw [show (64 : ℕ) = (16 + 16) + (16 + 16) from rfl, hsplit (16 + 16) (16 + 16), hsplit 16 16,
      hsplit 16 16, hsh]; simp only [hpop16]
  induction w generalizing m with
  | zero => simp [popWords]
  | succ w ih =>
    change pop64 m + popWords w (m >>> 64) = _
    rw [hpop64, ih, ← hsplit, show 64 + 64 * w = 64 * (w + 1) by omega]

private lemma popCount_eq_card_of_representsMask {v mask : ℕ} [NeZero v]
    {A : Finset (ZMod v)} (hA : RepresentsMask v mask A) : popCount v mask = #A := by
  rw [popCount, popWords_eq_card_filter]
  have hfilt : ((Finset.range (64 * ((v + 63) / 64))).filter fun y ↦ mask.testBit y) =
      ((Finset.range v).filter fun y ↦ mask.testBit y) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨_, hmy⟩ ↦ ⟨((hA y).mp hmy).1, hmy⟩, fun ⟨hyv, hmy⟩ ↦ ⟨by omega, hmy⟩⟩
  rw [hfilt]; refine Finset.card_bij (fun y _ ↦ (y : ZMod v))
    (fun y hy ↦ ((hA y).mp (Finset.mem_filter.mp hy).2).2) (fun y₁ hy₁ y₂ hy₂ h ↦ ?_)
    fun x hx ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x),
      (hA x.val).mpr ⟨ZMod.val_lt x, by simpa using hx⟩⟩, ZMod.natCast_zmod_val x⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1)] at hval

private lemma addDiffCount_eq_popCount_rotAnd {v mask g : ℕ} [NeZero v] {A : Finset (ZMod v)}
    (hA : RepresentsMask v mask A) (hg0 : 0 < g) (hgv : g < v) :
    Finset.addDiffCount A A (g : ZMod v) = popCount v (rotAnd v mask g) := by
  have hrot : RepresentsMask v (rotAnd v mask g) (A.filter fun b ↦ b + (g : ZMod v) ∈ A) := by
    intro y; rw [rotAnd, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft]
    by_cases hyv : y < v
    · have hshift : (mask.testBit (g + y) || (decide (y ≥ v - g) && mask.testBit (y - (v - g)))) =
          mask.testBit ((y + g) % v) := by
        by_cases hy : y < v - g
        · rw [decide_eq_false (by omega : ¬ y ≥ v - g), Bool.false_and, Bool.or_false,
            Nat.mod_eq_of_lt (by omega), add_comm g y]
        · have hfalse : mask.testBit (g + y) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ absurd ((hA (g + y)).mp ht).1 (by omega)
          have hmod : (y + g) % v = y - (v - g) := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
          rw [hfalse, Bool.false_or, decide_eq_true (by omega : y ≥ v - g), Bool.true_and, hmod]
      rw [hshift, Bool.and_eq_true, Finset.mem_filter, hA y, hA ((y + g) % v)]
      have hmod_lt : (y + g) % v < v := Nat.mod_lt _ (by omega)
      have hcast : (((y + g) % v : ℕ) : ZMod v) = (y : ZMod v) + (g : ZMod v) := by
        rw [ZMod.natCast_mod, Nat.cast_add]
      simp only [hyv, hmod_lt, true_and, hcast, and_comm]
    · simp [Bool.eq_false_iff.mpr fun ht ↦ hyv ((hA y).mp ht).1, hyv]
  rw [popCount_eq_card_of_representsMask hrot, Finset.addDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp; rw [Finset.mem_filter, Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨hp.1.2, (show b + (g : ZMod v) = a by rw [← hp.2]; abel) ▸ hp.1.1⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂); rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext ((eq_add_of_add_neg_eq hp₁.2).trans (eq_add_of_add_neg_eq hp₂.2).symm) rfl
  · intro b hb; rw [Finset.mem_filter] at hb
    exact ⟨(b + (g : ZMod v), b),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb.2, hb.1⟩, by dsimp; abel⟩, rfl⟩

private def CovInv {v : ℕ} (lam : ℕ) (X : Fin 4 → Finset (ZMod v)) (cov : ℕ) : Prop :=
  ∀ y : ℕ, cov.testBit y = true → y < v → y ≠ 0 →
    ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) (y : ZMod v) = lam

private lemma covInv_or_pmOrbitMask {v lam r : ℕ} [NeZero v] {H : List ℕ}
    {X : Fin 4 → Finset (ZMod v)} {cov : ℕ}
    (hH : ∀ h ∈ H, ∃ uh : (ZMod v)ˣ, (uh : ZMod v) = (h : ZMod v) ∧
      ∀ i : Fin 4, unitMulFinset uh (X i) = X i)
    (hcov : CovInv lam X cov)
    (hr : ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) (r : ZMod v) = lam) :
    CovInv lam X (cov ||| pmOrbitMask v r H) := by
  intro y hy hyv hy0; rw [Nat.testBit_or, Bool.or_eq_true] at hy
  rcases hy with hprev | hnew
  · exact hcov y hprev hyv hy0
  · rw [pmOrbitMask, testBit_foldr_or] at hnew
    simp only [Nat.testBit_or, testBit_one_shiftLeft, List.any_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hnew
    rcases hnew with ⟨h, hh, hpos | hneg⟩
    · obtain ⟨uh, huh, hstab⟩ := hH h hh
      rw [show (y : ZMod v) = (uh : ZMod v) * (r : ZMod v) by
        rw [← hpos, ZMod.natCast_mod, Nat.cast_mul, huh], ← hr]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simpa only [hstab i] using addDiffCount_unitMulFinset uh (X i) (X i) (r : ZMod v)
    · obtain ⟨uh, huh, hstab⟩ := hH h hh
      have hxv : (h * r) % v < v := Nat.mod_lt _ (NeZero.pos v)
      rw [show (y : ZMod v) = -((uh : ZMod v) * (r : ZMod v)) by
        rw [← hneg, ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt hxv),
          ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul, huh], ← hr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.addDiffCount_neg]
      simpa only [hstab i] using addDiffCount_unitMulFinset uh (X i) (X i) (r : ZMod v)

private lemma checkDiffSum_sound {v lam m₀ m₁ m₂ m₃ : ℕ} [NeZero v] {H : List ℕ}
    {X : Fin 4 → Finset (ZMod v)}
    (hm₀ : RepresentsMask v m₀ (X 0)) (hm₁ : RepresentsMask v m₁ (X 1))
    (hm₂ : RepresentsMask v m₂ (X 2)) (hm₃ : RepresentsMask v m₃ (X 3))
    (hH : ∀ h ∈ H, ∃ uh : (ZMod v)ˣ, (uh : ZMod v) = (h : ZMod v) ∧
      ∀ i : Fin 4, unitMulFinset uh (X i) = X i)
    (hok : checkDiffSum v lam m₀ m₁ m₂ m₃ H = true) :
    ∀ r : ℕ, r < v → r ≠ 0 → ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) (r : ZMod v) = lam := by
  have hfour : ∀ g : ℕ, 0 < g → g < v → fourBlockDiffCount v m₀ m₁ m₂ m₃ g =
      ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) (g : ZMod v) := fun g hg0 hgv ↦ by
    rw [fourBlockDiffCount, Fin.sum_univ_four, addDiffCount_eq_popCount_rotAnd hm₀ hg0 hgv,
      addDiffCount_eq_popCount_rotAnd hm₁ hg0 hgv, addDiffCount_eq_popCount_rotAnd hm₂ hg0 hgv,
      addDiffCount_eq_popCount_rotAnd hm₃ hg0 hgv]; omega
  have hchunk_s : ∀ base n cov : ℕ, CovInv lam X cov →
      (diffChunk v lam m₀ m₁ m₂ m₃ H base n cov).1 = true →
      CovInv lam X (diffChunk v lam m₀ m₁ m₂ m₃ H base n cov).2 ∧
        ∀ j < n, base + j < v → base + j ≠ 0 →
          ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) ((base + j : ℕ) : ZMod v) = lam := by
    intro base n; induction n with
    | zero => intro cov hcov _; exact ⟨hcov, fun _ hj ↦ by omega⟩
    | succ j ih =>
      intro cov hcov hokc; rw [diffChunk] at hokc ⊢
      by_cases hskip : (((base + j) == 0) || !(base + j < v) || cov.testBit (base + j)) = true
      · simp only [hskip, ↓reduceIte] at hokc ⊢
        obtain ⟨hcov', hall⟩ := ih cov hcov hokc; refine ⟨hcov', fun i hi hiv hi0 ↦ ?_⟩
        rcases eq_or_lt_of_le (by omega : i ≤ j) with rfl | hlt
        · simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
            decide_eq_false_iff_not] at hskip
          rcases hskip with (hr0 | hnotlt) | hcovr
          · exact absurd hr0 hi0
          · exact absurd hiv hnotlt
          · exact hcov (base + i) hcovr hiv hi0
        · exact hall i hlt hiv hi0
      · simp only [Bool.eq_false_iff.mpr hskip, Bool.false_eq_true, ↓reduceIte] at hokc ⊢
        simp only [Bool.or_eq_true, not_or, beq_iff_eq, Bool.not_eq_true',
          decide_eq_false_iff_not, not_not] at hskip
        rcases hskip with ⟨⟨hr0, hrv⟩, _⟩
        by_cases hlam : fourBlockDiffCount v m₀ m₁ m₂ m₃ (base + j) == lam
        · simp only [hlam, ↓reduceIte] at hokc ⊢
          have hr_sum : ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) ((base + j : ℕ) : ZMod v) =
              lam := by rw [← hfour (base + j) (by omega) hrv, beq_iff_eq.mp hlam]
          obtain ⟨hcov', hall⟩ := ih _ (covInv_or_pmOrbitMask hH hcov hr_sum) hokc
          refine ⟨hcov', fun i hi hiv hi0 ↦ ?_⟩
          rcases eq_or_lt_of_le (by omega : i ≤ j) with rfl | hlt
          · exact hr_sum
          · exact hall i hlt hiv hi0
        · simp [Bool.eq_false_iff.mpr hlam] at hokc
  have houter : ∀ nb base cov : ℕ, CovInv lam X cov →
      diffOuter v lam m₀ m₁ m₂ m₃ H nb base cov = true →
      ∀ k < 32 * nb, base + k < v → base + k ≠ 0 →
        ∑ i : Fin 4, Finset.addDiffCount (X i) (X i) ((base + k : ℕ) : ZMod v) = lam := by
    intro nb; induction nb with
    | zero => intro _ _ _ _ _ hk; omega
    | succ b ih =>
      intro base cov hcov hb; rw [diffOuter] at hb
      rcases hchunk : diffChunk v lam m₀ m₁ m₂ m₃ H base 32 cov with ⟨ok, cov'⟩
      rw [hchunk] at hb; cases ok
      · simp at hb
      · obtain ⟨hcov', hall_chunk⟩ := hchunk_s base 32 cov hcov (by rw [hchunk])
        rw [hchunk] at hcov'; intro k hk hkv hk0
        by_cases hlt : k < 32
        · exact hall_chunk k hlt hkv hk0
        · have hk_eq : (base + 32) + (k - 32) = base + k := by omega
          simpa only [hk_eq] using ih (base + 32) cov' hcov' hb (k - 32) (by omega)
            (hk_eq.symm ▸ hkv) (hk_eq.symm ▸ hk0)
  intro r hrv hr0
  simpa only [zero_add] using houter ((v + 31) / 32) 0 0 (fun _ hy ↦ by simp at hy) hok
    r (by omega) (by omega) (by omega)

/-! #### Public Soundness API for Wave 3 Modules -/

theorem card_orbitFinset_eq_popCount (v : ℕ) [NeZero v] (H reps : List ℕ) :
    #(orbitFinset v H reps) = popCount v (orbitMask v H reps) :=
  (popCount_eq_card_of_representsMask (representsMask_orbitMask v H reps)).symm

theorem orbitFinset_eq_iff_orbitMask_eq (v : ℕ) [NeZero v] (H₁ reps₁ H₂ reps₂ : List ℕ) :
    orbitFinset v H₁ reps₁ = orbitFinset v H₂ reps₂ ↔
      orbitMask v H₁ reps₁ = orbitMask v H₂ reps₂ :=
  representsMask_eq_iff (representsMask_orbitMask v H₁ reps₁) (representsMask_orbitMask v H₂ reps₂)

theorem addDiffCount_orbitFinset_eq (v : ℕ) [NeZero v] (H reps : List ℕ) {g : ℕ}
    (hg0 : 0 < g) (hgv : g < v) :
    Finset.addDiffCount (orbitFinset v H reps) (orbitFinset v H reps) (g : ZMod v) =
      popCount v (rotAnd v (orbitMask v H reps) g) :=
  addDiffCount_eq_popCount_rotAnd (representsMask_orbitMask v H reps) hg0 hgv

theorem sum_addDiffCount_generatedFamily_eq (v u : ℕ) [NeZero v] (hu : Nat.Coprime u v)
    (H reps₀ reps₁ : List ℕ) {g : ℕ} (hg0 : 0 < g) (hgv : g < v) :
    (∑ i : Fin 4, Finset.addDiffCount
        (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁) i)
        (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁) i)
        (g : ZMod v)) =
      fourBlockDiffCount v (orbitMask v H reps₀) (orbitMask v H reps₁)
        (orbitMask v H (mulReps v u reps₁))
        (orbitMask v H (mulReps v u (mulReps v u reps₁))) g := by
  have hm₀ := representsMask_orbitMask v H reps₀
  have hm₁ := representsMask_orbitMask v H reps₁
  have hm₂ : RepresentsMask v (orbitMask v H (mulReps v u reps₁))
      (unitMulFinset (zmodUnit v u hu) (orbitFinset v H reps₁)) := by
    rw [unitMulFinset_orbitFinset (val_zmodUnit v u hu)]; exact representsMask_orbitMask _ _ _
  have hm₃ : RepresentsMask v (orbitMask v H (mulReps v u (mulReps v u reps₁)))
      (unitMulFinset (zmodUnit v u hu ^ 2) (orbitFinset v H reps₁)) := by
    rw [sq, unitMulFinset_mul, unitMulFinset_orbitFinset (val_zmodUnit v u hu),
      unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
    exact representsMask_orbitMask _ _ _
  rw [Fin.sum_univ_four, fourBlockDiffCount, generatedFamily_zero, generatedFamily_one,
    generatedFamily_two, generatedFamily_three, addDiffCount_eq_popCount_rotAnd hm₀ hg0 hgv,
    addDiffCount_eq_popCount_rotAnd hm₁ hg0 hgv, addDiffCount_eq_popCount_rotAnd hm₂ hg0 hgv,
    addDiffCount_eq_popCount_rotAnd hm₃ hg0 hgv]; omega

theorem isMultiplierPair_of_checkGSGenerated {v k₀ k lam u : ℕ} [NeZero v]
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hcert : checkGSGenerated v k₀ k lam u H reps₀ reps₁ = true) :
    IsMultiplierPair k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu) := by
  let μ := zmodUnit v u hu
  let X₀ := orbitFinset v H reps₀; let X₁ := orbitFinset v H reps₁
  let X := generatedFamily v μ X₀ X₁
  have hm₀ : RepresentsMask v (orbitMask v H reps₀) (X 0) := representsMask_orbitMask v H reps₀
  have hm₁ : RepresentsMask v (orbitMask v H reps₁) (X 1) := representsMask_orbitMask v H reps₁
  have hm₂ : RepresentsMask v (orbitMask v H (mulReps v u reps₁)) (X 2) := by
    change RepresentsMask _ _ (unitMulFinset μ X₁)
    rw [unitMulFinset_orbitFinset (val_zmodUnit v u hu)]; exact representsMask_orbitMask _ _ _
  have hm₃ : RepresentsMask v (orbitMask v H (mulReps v u (mulReps v u reps₁))) (X 3) := by
    change RepresentsMask _ _ (unitMulFinset (μ ^ 2) X₁)
    rw [sq, unitMulFinset_mul, unitMulFinset_orbitFinset (val_zmodUnit v u hu),
      unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
    exact representsMask_orbitMask _ _ _
  simp only [checkGSGenerated, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨_, _⟩, hord⟩, hHsub⟩, ⟨⟨hc₀, hc₁⟩, hloop⟩⟩
  have hk0 : #X₀ = k₀ := (popCount_eq_card_of_representsMask hm₀).symm.trans hc₀
  have hk1 : #X₁ = k := (popCount_eq_card_of_representsMask hm₁).symm.trans hc₁
  have hH_stab : ∀ h ∈ H, ∃ uh : (ZMod v)ˣ, (uh : ZMod v) = (h : ZMod v) ∧
      ∀ i : Fin 4, unitMulFinset uh (X i) = X i := fun h hh ↦ by
    obtain ⟨uh, huh, hst⟩ := checkHSubgroup_stabilizes hHsub h hh
    refine ⟨uh, huh, fun i ↦ ?_⟩; fin_cases i
    · exact hst reps₀
    · exact hst reps₁
    · change unitMulFinset uh (unitMulFinset μ X₁) = unitMulFinset μ X₁
      rw [← unitMulFinset_mul, mul_comm uh μ, unitMulFinset_mul, hst reps₁]
    · change unitMulFinset uh (unitMulFinset (μ ^ 2) X₁) = unitMulFinset (μ ^ 2) X₁
      rw [← unitMulFinset_mul, mul_comm uh (μ ^ 2), unitMulFinset_mul, hst reps₁]
  have hdiff_all := checkDiffSum_sound hm₀ hm₁ hm₂ hm₃ hH_stab hloop
  refine ⟨Finset.isGoethalsSeidelDifferenceFamily_iff.mpr
    ⟨Finset.isDifferenceFamily_iff.mpr ⟨ZMod.card v, fun i ↦ ?_, fun g hg ↦ ?_⟩, ?_⟩,
    rfl, by change unitMulFinset μ (unitMulFinset μ X₁) = _; rw [← unitMulFinset_mul, ← sq]; rfl⟩
  · fin_cases i
    · exact hk0
    · exact hk1
    · change #(unitMulFinset μ X₁) = k; rw [card_unitMulFinset, hk1]
    · change #(unitMulFinset (μ ^ 2) X₁) = k; rw [card_unitMulFinset, hk1]
  · have hg0 : g.val ≠ 0 := fun h0 ↦ hg (by rw [← ZMod.natCast_zmod_val g, h0, Nat.cast_zero])
    simpa only [ZMod.natCast_zmod_val] using hdiff_all g.val (ZMod.val_lt g) hg0
  · rw [Finset.differenceFamilyOrder_eq_natCast_iff, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega

theorem hasSpinStructure_of_checkSpinGenerated {v k₀ k lam u : ℕ} [NeZero v]
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hcert : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true) :
    HasSpinStructure k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu) := by
  simp only [checkSpinGenerated, Bool.and_eq_true, beq_iff_eq] at hcert
  refine ⟨isMultiplierPair_of_checkGSGenerated hu hcert.1, ?_⟩
  rw [generatedFamily_three, generatedFamily_one, sq, unitMulFinset_mul,
    unitMulFinset_orbitFinset (val_zmodUnit v u hu),
    unitMulFinset_orbitFinset (val_zmodUnit v u hu),
    unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
  exact (orbitFinset_eq_iff_orbitMask_eq v H _ H reps₁).mpr hcert.2

theorem hasSlideStructure_of_checkSlideGenerated {v k₀ k lam u : ℕ} [NeZero v]
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hcert : checkSlideGenerated v k₀ k lam u H reps₀ reps₁ = true) :
    HasSlideStructure k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu) := by
  simp only [checkSlideGenerated, Bool.and_eq_true, bne_iff_ne] at hcert
  refine ⟨isMultiplierPair_of_checkGSGenerated hu hcert.1, ?_⟩
  rw [generatedFamily_three, generatedFamily_one, sq, unitMulFinset_mul,
    unitMulFinset_orbitFinset (val_zmodUnit v u hu),
    unitMulFinset_orbitFinset (val_zmodUnit v u hu),
    unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
  exact fun heq ↦ hcert.2 ((orbitFinset_eq_iff_orbitMask_eq v H _ H reps₁).mp heq)

theorem isSkewSubset_orbitFinset_of_check {v : ℕ} [NeZero v] {H reps : List ℕ}
    (hcert : checkOrbitSkew v H reps = true) : (orbitFinset v H reps).IsSkewSubset := by
  have hm := representsMask_orbitMask v H reps
  have hnm : RepresentsMask v (orbitMask v H (negReps v reps)) (-(orbitFinset v H reps)) := by
    rw [neg_orbitFinset]; exact representsMask_orbitMask _ _ _
  simp only [checkOrbitSkew, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcert
  rcases hcert with ⟨_, ⟨⟨h0, hdisj⟩, huniv⟩⟩; rw [Finset.isSkewSubset_iff]
  refine ⟨fun hm0 ↦ Bool.noConfusion (h0 ▸ (hm 0).mpr ⟨NeZero.pos v, by simpa using hm0⟩),
    Finset.disjoint_left.mpr fun x hx hnx ↦ ?_, Finset.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  · have hand : (orbitMask v H reps &&& orbitMask v H (negReps v reps)).testBit x.val = true := by
      rw [Nat.testBit_and, (hm x.val).mpr ⟨ZMod.val_lt x, by simpa using hx⟩,
        (hnm x.val).mpr ⟨ZMod.val_lt x, by simpa using hnx⟩]; rfl
    rw [hdisj, Nat.zero_testBit] at hand; exact Bool.noConfusion hand
  · have hbit : ((orbitMask v H reps ||| orbitMask v H (negReps v reps)) ||| 1).testBit x.val =
        true := by
      rw [huniv, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (ZMod.val_lt x)
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hbit
    simp only [Finset.mem_union, Finset.mem_singleton]
    rcases hbit with (h1 | h2) | h3
    · exact Or.inl (Or.inl (by simpa using ((hm x.val).mp h1).2))
    · exact Or.inl (Or.inr (by simpa using ((hnm x.val).mp h2).2))
    · change (1 <<< 0).testBit x.val = true at h3; rw [testBit_one_shiftLeft] at h3
      have hx0 : 0 = x.val := of_decide_eq_true h3
      exact Or.inr (by rw [← ZMod.natCast_zmod_val x, ← hx0, Nat.cast_zero])

theorem isNegClosed_orbitFinset_of_check {v : ℕ} [NeZero v] {H reps : List ℕ}
    (hcert : checkOrbitSymm v H reps = true) : (orbitFinset v H reps).IsNegClosed := by
  simp only [checkOrbitSymm, Bool.and_eq_true, beq_iff_eq] at hcert
  rw [Finset.isNegClosed_iff_neg_eq, neg_orbitFinset]
  exact (orbitFinset_eq_iff_orbitMask_eq v H _ H reps).mpr hcert.2

theorem unitMulFinset_orbitFinset_eq_of_check {v u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ : List ℕ} (hcert : checkOrbitFixed v u H reps₀ = true) :
    unitMulFinset (zmodUnit v u hu) (orbitFinset v H reps₀) = orbitFinset v H reps₀ := by
  simp only [checkOrbitFixed, Bool.and_eq_true, beq_iff_eq] at hcert
  rw [unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
  exact (orbitFinset_eq_iff_orbitMask_eq v H _ H reps₀).mpr hcert.2

theorem generatedFamily_three_eq_neg_one_of_check {v u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    (X₀ : Finset (ZMod v)) {H reps₁ : List ℕ}
    (hcert : checkBlock3EqNegBlock1 v u H reps₁ = true) :
    generatedFamily v (zmodUnit v u hu) X₀ (orbitFinset v H reps₁) 3 =
      -generatedFamily v (zmodUnit v u hu) X₀ (orbitFinset v H reps₁) 1 := by
  simp only [checkBlock3EqNegBlock1, Bool.and_eq_true, beq_iff_eq] at hcert
  rw [generatedFamily_three, generatedFamily_one, sq, unitMulFinset_mul,
    unitMulFinset_orbitFinset (val_zmodUnit v u hu),
    unitMulFinset_orbitFinset (val_zmodUnit v u hu), neg_orbitFinset]
  exact (orbitFinset_eq_iff_orbitMask_eq v H _ H _).mpr hcert.2

theorem generatedFamily_one_ne_two_of_check {v u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    (X₀ : Finset (ZMod v)) {H reps₁ : List ℕ}
    (hcert : checkNondegenOrbit v u H reps₁ = true) :
    generatedFamily v (zmodUnit v u hu) X₀ (orbitFinset v H reps₁) 1 ≠
      generatedFamily v (zmodUnit v u hu) X₀ (orbitFinset v H reps₁) 2 := by
  simp only [checkNondegenOrbit, Bool.and_eq_true, bne_iff_ne] at hcert
  rw [generatedFamily_one, generatedFamily_two, unitMulFinset_orbitFinset (val_zmodUnit v u hu)]
  exact fun heq ↦ hcert.2 ((orbitFinset_eq_iff_orbitMask_eq v H reps₁ H _).mp heq).symm

theorem isGoodGSFamily_of_check {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ}
    (hmp : IsMultiplierPair k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu))
    (hk0 : checkOrbitSkew v H reps₀ = true) (hs1 : checkOrbitSymm v H reps₁ = true) :
    IsGoodGSFamily
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)) :=
  hmp.isGoodGSFamily_iff.mpr ⟨by simpa using isSkewSubset_orbitFinset_of_check hk0,
    by simpa using isNegClosed_orbitFinset_of_check hs1⟩

theorem isBestGSFamily_of_check {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ}
    (hmp : IsMultiplierPair k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu))
    (hs0 : checkOrbitSymm v H reps₀ = true) (hk1 : checkOrbitSkew v H reps₁ = true) :
    IsBestGSFamily
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)) :=
  hmp.isBestGSFamily_iff.mpr ⟨by simpa using isNegClosed_orbitFinset_of_check hs0,
    by simpa using isSkewSubset_orbitFinset_of_check hk1⟩

theorem isWilliamsonGSFamily_of_check {v k₀ k lam u : ℕ} [NeZero v] (hu : Nat.Coprime u v)
    {H reps₀ reps₁ : List ℕ}
    (hmp : IsMultiplierPair k₀ k lam
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁))
      (zmodUnit v u hu))
    (hs0 : checkOrbitSymm v H reps₀ = true) (hs1 : checkOrbitSymm v H reps₁ = true) :
    IsWilliamsonGSFamily
      (generatedFamily v (zmodUnit v u hu) (orbitFinset v H reps₀) (orbitFinset v H reps₁)) :=
  hmp.isWilliamsonGSFamily_iff.mpr ⟨by simpa using isNegClosed_orbitFinset_of_check hs0,
    by simpa using isNegClosed_orbitFinset_of_check hs1⟩

theorem isHadamard_of_checkSpinGenerated {v u : ℕ} [NeZero v] (k₀ k lam : ℕ)
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true) :
    (cyclicGSMatrix (generatedFamily v (zmodUnit v u hu)
      (orbitFinset v H reps₀) (orbitFinset v H reps₁))).IsHadamard :=
  (hasSpinStructure_of_checkSpinGenerated hu hspin).isHadamard_cyclicGSMatrix

theorem isSkewHadamard_of_checkSpinGenerated {v u : ℕ} [NeZero v] (k₀ k lam : ℕ)
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hspin : checkSpinGenerated v k₀ k lam u H reps₀ reps₁ = true)
    (hskew : checkOrbitSkew v H reps₀ = true) :
    (cyclicGSMatrix (generatedFamily v (zmodUnit v u hu)
      (orbitFinset v H reps₀) (orbitFinset v H reps₁))).IsSkewHadamard :=
  isSkewHadamard_cyclicGSMatrix
    (hasSpinStructure_of_checkSpinGenerated hu hspin).isGoethalsSeidelDifferenceFamily
    (by simpa using isSkewSubset_orbitFinset_of_check hskew)

theorem isHadamard_of_checkSlideGenerated {v u : ℕ} [NeZero v] (k₀ k lam : ℕ)
    (hu : Nat.Coprime u v) {H reps₀ reps₁ : List ℕ}
    (hslide : checkSlideGenerated v k₀ k lam u H reps₀ reps₁ = true) :
    (cyclicGSMatrix (generatedFamily v (zmodUnit v u hu)
      (orbitFinset v H reps₀) (orbitFinset v H reps₁))).IsHadamard :=
  (hasSlideStructure_of_checkSlideGenerated hu hslide).isHadamard_cyclicGSMatrix

end Papers.arxiv_2404_14375
