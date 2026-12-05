module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Inductive description
   of quadratic Hom-Lie algebras with twist maps in the centroid", arXiv:2409.04546,
   https://arxiv.org/abs/2409.04546. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04546.DoubleExtension
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Killing

import PaperLib.Algebra.Lie.OrthogonalDecomposition.ClassicalKilling
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Killing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Section 3 Example (`sl₃ ⊕ sl₃*`) and Remark (`sl₂ ⊕ sl₂*`)

Formalizes Section 3 (`main.tex:789-825`) under standard Lean
axioms: explicit `sl₃` basis (`sl3Basis`), `sl₃ ⊕ sl₃*` double extension (`sl3DoubleExt`),
Jacobiator computation (`sl3DoubleExt_jacobi_x4`, `sl3DoubleExt_jacobi_term1`..`_sum`,
necessity theorems `*_imp_mu*`, `sl3DoubleExt_literal_hypotheses_counterexample`,
`sl3ExampleAlgebra`), and the Remark (`sl3DoubleExt_copy_not_closed`,
`derSubmodule_sl3_ne_skewEndSubmodule`, `isSimple_sl_fin_two_field`,
`derSubmodule_sl_fin_two_eq_skewEndSubmodule`, `sl2_cyclic_alt_eq_smul_killingForm`,
`sl2DoubleExt_isLieJacobi`, `sl2DoubleExt_exists_shifted_lieSubalgebra_equiv`).

Errata: `main.tex:812` omits `μ₁₃₄ = 0` (`μ₃ 0 2 3 = 0`) and `μ₁₂₄ = μ₁₂₈ = 0`
(`μ₃ 0 1 3 = μ₃ 0 1 7 = 0`) for `main.tex:815-819`; `main.tex:816` omits `α₄` in `-2 μ₂₃₄ α₄`.
-/

public section

namespace Papers.arxiv_2409_04546

open LieAlgebra Matrix
open scoped LinearMap

private lemma fin8_cases {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  fin_cases i <;> first
    | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

private def fin8Vec {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 : α) (i : Fin 8) : α :=
  if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3
  else if i = 4 then a4 else if i = 5 then a5 else if i = 6 then a6 else a7

/-! ### 1. Explicit Basis of `sl (Fin 3) K` (`main.tex:792-797`) -/

section Sl3Basis

/-- Coordinate equivalence identifying `sl (Fin 3) K` with `Fin 8 → K` via `x₁, …, x₈`. -/
def sl3EquivFun (K : Type*) [CommRing K] : SpecialLinear.sl (Fin 3) K ≃ₗ[K] (Fin 8 → K) where
  toFun A := ![A.val 0 0, A.val 0 0 + A.val 1 1, A.val 0 1, A.val 0 2,
      A.val 1 0, A.val 1 2, A.val 2 0, A.val 2 1]
  map_add' A B := by ext k; fin_cases k <;> simp [add_add_add_comm]
  map_smul' c A := by ext k; fin_cases k <;> simp [mul_add]
  invFun v := ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => v 0 | 0, 1 => v 2 | 0, 2 => v 3 | 1, 0 => v 4 | 1, 1 => v 1 - v 0
    | 1, 2 => v 5 | 2, 0 => v 6 | 2, 1 => v 7 | 2, 2 => -v 1, by
      rw [SpecialLinear.mem_sl_iff, Matrix.trace_fin_three]; simp [Matrix.of_apply]⟩
  left_inv A := by
    apply Subtype.ext; ext i j
    have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
      simpa [Matrix.trace_fin_three] using SpecialLinear.mem_sl_iff.mp A.2
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]; linear_combination -htr
  right_inv v := by ext k; fin_cases k <;> simp [Matrix.of_apply]

/-- Explicit 8-element `K`-basis `(x₁, …, x₈)` of `sl (Fin 3) K`. -/
noncomputable def sl3Basis (K : Type*) [CommRing K] :
    Module.Basis (Fin 8) K (SpecialLinear.sl (Fin 3) K) :=
  Module.Basis.ofEquivFun (sl3EquivFun K)

private lemma sl3Basis_val_eq (K : Type*) [CommRing K] (k : Fin 8) :
    (sl3Basis K k).val = fin8Vec
      (Matrix.single 0 0 1 - Matrix.single 1 1 1) (Matrix.single 1 1 1 - Matrix.single 2 2 1)
      (Matrix.single 0 1 1) (Matrix.single 0 2 1) (Matrix.single 1 0 1)
      (Matrix.single 1 2 1) (Matrix.single 2 0 1) (Matrix.single 2 1 1) k := by
  rw [sl3Basis, Module.Basis.coe_ofEquivFun]; revert k
  refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · ext a b; fin_cases a <;> fin_cases b <;> simp [sl3EquivFun, fin8Vec]

theorem sl3Basis_zero (K : Type*) [CommRing K] :
    sl3Basis K 0 = SpecialLinear.singleSubSingle 0 1 1 := Subtype.ext (sl3Basis_val_eq K 0)
theorem sl3Basis_one (K : Type*) [CommRing K] :
    sl3Basis K 1 = SpecialLinear.singleSubSingle 1 2 1 := Subtype.ext (sl3Basis_val_eq K 1)
theorem sl3Basis_two (K : Type*) [CommRing K] :
    sl3Basis K 2 = SpecialLinear.single 0 1 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 2)
theorem sl3Basis_three (K : Type*) [CommRing K] :
    sl3Basis K 3 = SpecialLinear.single 0 2 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 3)
theorem sl3Basis_four (K : Type*) [CommRing K] :
    sl3Basis K 4 = SpecialLinear.single 1 0 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 4)
theorem sl3Basis_five (K : Type*) [CommRing K] :
    sl3Basis K 5 = SpecialLinear.single 1 2 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 5)
theorem sl3Basis_six (K : Type*) [CommRing K] :
    sl3Basis K 6 = SpecialLinear.single 2 0 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 6)
theorem sl3Basis_seven (K : Type*) [CommRing K] :
    sl3Basis K 7 = SpecialLinear.single 2 1 (by decide) 1 := Subtype.ext (sl3Basis_val_eq K 7)

private lemma sl3_single_mul_single {K : Type*} [CommRing K] (a b c d : Fin 3) :
    Matrix.single a b (1 : K) * Matrix.single c d (1 : K) =
      if b = c then Matrix.single a d (1 : K) else 0 := by
  by_cases h : b = c <;> simp [h]

private lemma sl3Basis_lie_012 (K : Type*) [CommRing K] :
    (∀ i, ⁅sl3Basis K 0, sl3Basis K i⁆ = fin8Vec 0 0 ((2 : K) • sl3Basis K 2) (sl3Basis K 3)
      (-((2 : K) • sl3Basis K 4)) (-sl3Basis K 5) (-sl3Basis K 6) (sl3Basis K 7) i) ∧
    (∀ i, ⁅sl3Basis K 1, sl3Basis K i⁆ = fin8Vec 0 0 (-sl3Basis K 2) (sl3Basis K 3) (sl3Basis K 4)
      ((2 : K) • sl3Basis K 5) (-sl3Basis K 6) (-((2 : K) • sl3Basis K 7)) i) ∧
    (∀ i, ⁅sl3Basis K 2, sl3Basis K i⁆ = fin8Vec (-((2 : K) • sl3Basis K 2)) (sl3Basis K 2)
      0 0 (sl3Basis K 0) (sl3Basis K 3) (-sl3Basis K 7) 0 i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
  · apply Subtype.ext; rw [SpecialLinear.sl_bracket]; revert i
    refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    · ext a b; rw [← sub_eq_zero]
      simp only [sl3Basis_val_eq, fin8Vec, SetLike.val_smul, ZeroMemClass.coe_zero,
        NegMemClass.coe_neg, sub_mul, mul_sub, sl3_single_mul_single, ite_true, ite_false,
        Fin.reduceEq, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply, Matrix.smul_apply,
        smul_eq_mul]; ring

private lemma sl3_lie_01 (K : Type*) [CommRing K] : ⁅sl3Basis K 0, sl3Basis K 1⁆ = 0 := by
  rw [(sl3Basis_lie_012 K).1]; simp [fin8Vec]
private lemma sl3_lie_02 (K : Type*) [CommRing K] :
    ⁅sl3Basis K 0, sl3Basis K 2⁆ = (2 : K) • sl3Basis K 2 := by
  rw [(sl3Basis_lie_012 K).1]; simp [fin8Vec]
private lemma sl3_lie_12 (K : Type*) [CommRing K] :
    ⁅sl3Basis K 1, sl3Basis K 2⁆ = -sl3Basis K 2 := by
  rw [(sl3Basis_lie_012 K).2.1]; simp [fin8Vec]
private lemma sl3_lie_20 (K : Type*) [CommRing K] :
    ⁅sl3Basis K 2, sl3Basis K 0⁆ = (-2 : K) • sl3Basis K 2 := by
  rw [(sl3Basis_lie_012 K).2.2]; simp [fin8Vec, neg_smul]

end Sl3Basis

/-! ### 2. Cyclic Alternating Map `μ` and `sl₃ ⊕ sl₃*` Double Extension (`main.tex:800-809`) -/

section Sl3DoubleExtension

/-- The `K`-bilinear map `μ : sl₃ →ₗ[K] sl₃ →ₗ[K] (sl₃)*` with `μ(x_j, x_k)(x_i) = μ₃ i j k`. -/
noncomputable def sl3Mu (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K) :
    SpecialLinear.sl (Fin 3) K →ₗ[K] SpecialLinear.sl (Fin 3) K →ₗ[K]
      Module.Dual K (SpecialLinear.sl (Fin 3) K) :=
  (sl3Basis K).constr K fun j ↦
    (sl3Basis K).constr K fun k ↦ ∑ i : Fin 8, μ₃ i j k • (sl3Basis K).dualBasis i

theorem sl3Mu_basis_eq_sum (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (j k : Fin 8) : sl3Mu K μ₃ (sl3Basis K j) (sl3Basis K k) =
      ∑ i : Fin 8, μ₃ i j k • (sl3Basis K).dualBasis i := by simp [sl3Mu]

@[simp] theorem sl3Mu_basis (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (j k i : Fin 8) : sl3Mu K μ₃ (sl3Basis K j) (sl3Basis K k) (sl3Basis K i) = μ₃ i j k := by
  simp [sl3Mu_basis_eq_sum, Finsupp.single_apply]

private lemma sl3Mu_apply_eq (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (x y z : SpecialLinear.sl (Fin 3) K) :
    sl3Mu K μ₃ x y z = ∑ j : Fin 8, ∑ k : Fin 8, ∑ i : Fin 8,
      (sl3Basis K).repr z j * (sl3Basis K).repr y k * (sl3Basis K).repr x i * μ₃ j i k := by
  conv_lhs => rw [← (sl3Basis K).sum_repr x, ← (sl3Basis K).sum_repr y, ← (sl3Basis K).sum_repr z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    sl3Mu_basis, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun i _ ↦ by ring

/-- Cyclic invariance `μ(x, y)(z) = μ(y, z)(x)` from cyclic invariance of `μ₃`. -/
theorem sl3Mu_cyclic (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i) (x y z : SpecialLinear.sl (Fin 3) K) :
    sl3Mu K μ₃ x y z = sl3Mu K μ₃ y z x := by
  rw [sl3Mu_apply_eq, sl3Mu_apply_eq]
  conv_lhs => rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [hcyc j i k]; ring

/-- Skew-symmetry `μ(x, y)(z) = -μ(y, x)(z)` from cyclic and skew-symmetric `μ₃`. -/
theorem sl3Mu_skew (K : Type*) [CommRing K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i)
    (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k) (x y z : SpecialLinear.sl (Fin 3) K) :
    sl3Mu K μ₃ x y z = -sl3Mu K μ₃ y x z := by
  rw [sl3Mu_apply_eq, sl3Mu_apply_eq]
  conv_lhs => rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [hcyc j i k, hskew i k j, ← hcyc j k i]; ring

/-- Alternating property `μ(x, x) = 0` from cyclic and skew-symmetric `μ₃` in char zero. -/
theorem sl3Mu_self (K : Type*) [Field K] [CharZero K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
    (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i)
    (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k) (x : SpecialLinear.sl (Fin 3) K) :
    sl3Mu K μ₃ x x = 0 := by
  ext z; exact (mul_eq_zero.mp (show (2 : K) * sl3Mu K μ₃ x x z = 0 by
    linear_combination sl3Mu_skew K μ₃ hcyc hskew x x z)).resolve_left two_ne_zero

/-- The Killing form map `φ : sl₃ →ₗ[K] (sl₃)*`, `x ↦ K_s(x, ·)`. -/
noncomputable def sl3KillingPhi (K : Type*) [CommRing K] :
    SpecialLinear.sl (Fin 3) K →ₗ[K] Module.Dual K (SpecialLinear.sl (Fin 3) K) :=
  killingForm K (SpecialLinear.sl (Fin 3) K)

@[simp] theorem sl3KillingPhi_apply (K : Type*) [CommRing K] (x y : SpecialLinear.sl (Fin 3) K) :
    sl3KillingPhi K x y = killingForm K (SpecialLinear.sl (Fin 3) K) x y := by rfl

/-- Symmetry condition `(A)` for `sl3KillingPhi`: `φ(x)(y) = φ(y)(x)`. -/
theorem sl3KillingPhi_symm (K : Type*) [CommRing K] (x y : SpecialLinear.sl (Fin 3) K) :
    sl3KillingPhi K x y = sl3KillingPhi K y x := LieModule.traceForm_comm K _ _ x y

/-- Equivariance condition `(D)` for `sl3KillingPhi`: `φ([x, y])(z) = -φ(y)([x, z])`. -/
theorem sl3KillingPhi_coadjoint (K : Type*) [CommRing K] (x y z : SpecialLinear.sl (Fin 3) K) :
    sl3KillingPhi K ⁅x, y⁆ z = -sl3KillingPhi K y ⁅x, z⁆ :=
  LieModule.traceForm_apply_lie_apply' K _ _ x y z

/-- Trivial quadratic Hom-Lie algebra structure on `PUnit`. -/
def trivialQuadraticPUnit (K : Type*) [CommRing K] : HomLie.QuadraticAlgebra K PUnit where
  bracket := 0; twist := 0; bracket_self' _ := rfl; hom_jacobi' _ _ _ := rfl; metric := 0
  metric_isSymm' := ⟨fun _ _ ↦ rfl⟩; metric_nondegenerate' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  metric_invariant' _ _ _ := rfl; twist_isSelfAdjoint' _ _ := rfl

instance instIsCentroidTwist_trivialQuadraticPUnit (K : Type*) [CommRing K] :
    HomLie.IsCentroidTwist (trivialQuadraticPUnit K).toAlgebra where
  twist_bracket _ _ := rfl

/-- The double extension quadratic Hom-Lie algebra `g = sl₃ ⊕ PUnit ⊕ sl₃*` (`sl₃ ⊕ sl₃*`)
associated with a cyclic alternating tensor `μ₃` and `φ(x) = K_s(x, ·)`. -/
noncomputable def sl3DoubleExt (K : Type*) [Field K] [CharZero K]
    (μ₃ : Fin 8 → Fin 8 → Fin 8 → K) (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i)
    (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k) :
    HomLie.QuadraticAlgebra K
      (SpecialLinear.sl (Fin 3) K × PUnit × Module.Dual K (SpecialLinear.sl (Fin 3) K)) :=
  doubleExtAlgebra (trivialQuadraticPUnit K) 0 (sl3KillingPhi K) 0 0 (sl3Mu K μ₃)
    (fun _ ↦ zero_mem _) (sl3Mu_self K μ₃ hcyc hskew) (sl3KillingPhi_symm K)
    (fun _ ↦ by ext) (fun _ ↦ by ext) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    (sl3KillingPhi_coadjoint K) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (sl3Mu_cyclic K μ₃ hcyc)

section Sl3DoubleExtProps

variable (K : Type*) [Field K] [CharZero K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
  (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i) (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k)

instance sl3DoubleExt_isCentroidTwist :
    HomLie.IsCentroidTwist (sl3DoubleExt K μ₃ hcyc hskew).toAlgebra := doubleExt_isCentroidTwist

@[simp] theorem sl3DoubleExt_bracket_apply (x y : SpecialLinear.sl (Fin 3) K) (u v : PUnit)
    (α β : Module.Dual K (SpecialLinear.sl (Fin 3) K)) :
    (sl3DoubleExt K μ₃ hcyc hskew).bracket (x, u, α) (y, v, β) =
      (⁅x, y⁆, PUnit.unit, sl3Mu K μ₃ x y + coadjoint x β - coadjoint y α) := by
  rw [sl3DoubleExt, doubleExtAlgebra_bracket, doubleExtBracket_apply]
  exact Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [trivialQuadraticPUnit]))

@[simp] theorem sl3DoubleExt_twist_apply (x : SpecialLinear.sl (Fin 3) K) (u : PUnit)
    (α : Module.Dual K (SpecialLinear.sl (Fin 3) K)) :
    (sl3DoubleExt K μ₃ hcyc hskew).twist (x, u, α) = (0, PUnit.unit, sl3KillingPhi K x) := by
  rw [sl3DoubleExt, doubleExtAlgebra_twist, doubleExtTwist_apply]
  exact Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [trivialQuadraticPUnit]))

@[simp] theorem sl3DoubleExt_metric_apply (x y : SpecialLinear.sl (Fin 3) K) (u v : PUnit)
    (α β : Module.Dual K (SpecialLinear.sl (Fin 3) K)) :
    (sl3DoubleExt K μ₃ hcyc hskew).metric (x, u, α) (y, v, β) = α y + β x := by
  rw [sl3DoubleExt, doubleExtAlgebra_metric, doubleExtMetric_apply]; simp [trivialQuadraticPUnit]

/-- The twist map of `sl3DoubleExt` squares to zero. -/
theorem sl3DoubleExt_twist_sq : (sl3DoubleExt K μ₃ hcyc hskew).twist ^ 2 = 0 :=
  LinearMap.ext fun ⟨x, u, α⟩ ↦ by simp [pow_two, mul_apply_eq_comp]

/-- The twist map of `sl3DoubleExt` is nilpotent. -/
theorem sl3DoubleExt_twist_isNilpotent : IsNilpotent (sl3DoubleExt K μ₃ hcyc hskew).twist :=
  ⟨2, sl3DoubleExt_twist_sq K μ₃ hcyc hskew⟩

/-- The twist map of `sl3DoubleExt` is nonzero since `K_s(x₁, x₁) = 12 ≠ 0`. -/
theorem sl3DoubleExt_twist_ne_zero : (sl3DoubleExt K μ₃ hcyc hskew).twist ≠ 0 := by
  intro h0
  have ht := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 0))
    (LinearMap.congr_fun h0 (sl3Basis K 0, PUnit.unit, 0))
  simp only [sl3DoubleExt_twist_apply, LinearMap.zero_apply, Prod.snd_zero] at ht
  have hk : sl3KillingPhi K (sl3Basis K 0) (sl3Basis K 0) = 12 := by
    rw [sl3KillingPhi_apply, PaperLib.LieAlgebra.SpecialLinear.killingForm_apply,
      sl3Basis_zero, Fintype.card_fin]
    simp [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; ring
  exact (OfNat.ofNat_ne_zero 12) (hk ▸ ht)

end Sl3DoubleExtProps

end Sl3DoubleExtension

/-! ### 3. Jacobi Failure and Exact Bracket Formulas (`main.tex:812-819`) -/

section Sl3Jacobi

/-- The `i`-th embedded basis element `(x_{i+1}, (), 0)` of `sl₃` inside `sl₃ ⊕ PUnit ⊕ sl₃*`. -/
noncomputable def sl3Bx (K : Type*) [CommRing K] (i : Fin 8) :
    SpecialLinear.sl (Fin 3) K × PUnit × Module.Dual K (SpecialLinear.sl (Fin 3) K) :=
  (sl3Basis K i, PUnit.unit, 0)

/-- The `i`-th embedded dual basis element `(0, (), α_{i+1})` inside `sl₃ ⊕ PUnit ⊕ sl₃*`. -/
noncomputable def sl3DualElem (K : Type*) [CommRing K] (i : Fin 8) :
    SpecialLinear.sl (Fin 3) K × PUnit × Module.Dual K (SpecialLinear.sl (Fin 3) K) :=
  (0, PUnit.unit, (sl3Basis K).dualBasis i)

private lemma mu3_diag_zero {K : Type*} [Field K] [CharZero K]
    {μ₃ : Fin 8 → Fin 8 → Fin 8 → K} (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k)
    (i k : Fin 8) : μ₃ i i k = 0 :=
  (mul_eq_zero.mp (by linear_combination hskew i i k : (2 : K) * μ₃ i i k = 0)).resolve_left
    two_ne_zero

section Sl3JacobiProps

variable (K : Type*) [Field K] [CharZero K] (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
  (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i) (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k)

private lemma sl3DoubleExt_term1_dual (ℓ : Fin 8) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    (br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2))).2.2 (sl3Basis K ℓ) =
      -μ₃ ℓ 0 2 - (sl3Mu K μ₃ (sl3Basis K 1) (sl3Basis K 2)) ⁅sl3Basis K 0, sl3Basis K ℓ⁆ := by
  simp [sl3Bx, sl3_lie_12, coadjoint_apply]; ring

private lemma sl3DoubleExt_term2_dual (ℓ : Fin 8) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    (br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0))).2.2 (sl3Basis K ℓ) =
      -2 * μ₃ ℓ 1 2 - (sl3Mu K μ₃ (sl3Basis K 2) (sl3Basis K 0)) ⁅sl3Basis K 1, sl3Basis K ℓ⁆ := by
  simp [sl3Bx, sl3_lie_20, coadjoint_apply]; ring

private lemma sl3DoubleExt_term3_dual (ℓ : Fin 8) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    (br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1))).2.2 (sl3Basis K ℓ) =
      -(sl3Mu K μ₃ (sl3Basis K 0) (sl3Basis K 1)) ⁅sl3Basis K 2, sl3Basis K ℓ⁆ := by
  simp [sl3Bx, sl3_lie_01, coadjoint_apply]

/-- Unconditionally, the `α₄`-coefficient of the Jacobiator on `(x₁, x₂, x₃)` equals `-3 μ₂₃₄`
(`-3 * μ₃ 1 2 3`). -/
theorem sl3DoubleExt_jacobi_x4 :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    (br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) +
      br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) +
      br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1))).2.2 (sl3Basis K 3) = -3 * μ₃ 1 2 3 := by
  have h1 := sl3DoubleExt_term1_dual K μ₃ hcyc hskew 3
  have h2 := sl3DoubleExt_term2_dual K μ₃ hcyc hskew 3
  have h3 := sl3DoubleExt_term3_dual K μ₃ hcyc hskew 3
  simp only [(sl3Basis_lie_012 K).1, (sl3Basis_lie_012 K).2.1, (sl3Basis_lie_012 K).2.2,
    fin8Vec, Fin.reduceEq, ite_true, ite_false] at h1 h2 h3
  simp only [sl3Mu_basis] at h1 h2; simp only [map_zero, neg_zero] at h3
  have hc2 : μ₃ 3 2 0 = -μ₃ 3 0 2 := by rw [hcyc 3 2 0, hskew 2 0 3, ← hcyc 3 0 2]
  simp only [Prod.snd_add, LinearMap.add_apply]; rw [h1, h2, h3, hcyc 3 1 2, hc2]; ring

/-- Whenever `μ₂₃₄ ≠ 0` (`μ₃ 1 2 3 ≠ 0`), `sl3DoubleExt` is not a Lie algebra. -/
theorem not_isLieJacobi_sl3DoubleExt (h234 : μ₃ 1 2 3 ≠ 0) :
    ¬ IsLieJacobi (sl3DoubleExt K μ₃ hcyc hskew).toAlgebra := by
  intro hJ; rw [isLieJacobi_iff] at hJ
  have hx4 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 3))
    (hJ (sl3Bx K 0) (sl3Bx K 1) (sl3Bx K 2))
  have hval := sl3DoubleExt_jacobi_x4 K μ₃ hcyc hskew
  dsimp only at hval; simp only [Prod.snd_zero, LinearMap.zero_apply] at hx4; rw [hx4] at hval
  exact h234 ((mul_eq_zero.mp hval.symm).resolve_left (neg_ne_zero.mpr (OfNat.ofNat_ne_zero 3)))

/-- Under `main.tex:812` together with the repaired condition `μ₁₃₄ = 0` (`μ₃ 0 2 3 = 0`),
`[x₁, [x₂, x₃]] = -2 x₃ - μ₂₃₄ α₄`. -/
theorem sl3DoubleExt_jacobi_term1 (h012 : μ₃ 0 1 2 = 0)
    (hge4 : ∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0) (h023 : μ₃ 0 2 3 = 0) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) =
      (-2 : K) • sl3Bx K 2 - μ₃ 1 2 3 • sl3DualElem K 3 := by
  intro br; refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp [br, sl3Bx, sl3DualElem, sl3_lie_12, sl3_lie_02, neg_smul]
  · apply (sl3Basis K).ext; intro ℓ
    have hd := sl3DoubleExt_term1_dual K μ₃ hcyc hskew ℓ; dsimp only [br] at hd ⊢; rw [hd]
    simp only [Prod.snd_sub, Prod.smul_snd, sl3Bx, sl3DualElem, smul_zero, zero_sub,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.dualBasis_apply_self]
    revert ℓ; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [(sl3Basis_lie_012 K).1]; simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false])
    · simp [mu3_diag_zero hskew 0 2]
    · simp [hskew 1 0 2, h012]
    · simp [← hcyc 2 2 0, mu3_diag_zero hskew 2 0, ← hcyc 2 2 1, mu3_diag_zero hskew 2 1]
    · simp [← hcyc 2 3 0, ← hcyc 0 2 3, h023, hcyc 3 1 2]
    all_goals simp [hge4 4 (by decide), hge4 5 (by decide), hge4 6 (by decide), hge4 7 (by decide)]

/-- Under `main.tex:812` together with `μ₁₃₄ = 0` (`μ₃ 0 2 3 = 0`),
`[x₂, [x₃, x₁]] = 2 x₃ - 2 μ₂₃₄ α₄` (with the missing `α₄` term from `main.tex:816` restored). -/
theorem sl3DoubleExt_jacobi_term2 (h012 : μ₃ 0 1 2 = 0)
    (hge4 : ∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0) (h023 : μ₃ 0 2 3 = 0) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) =
      (2 : K) • sl3Bx K 2 - (2 * μ₃ 1 2 3) • sl3DualElem K 3 := by
  intro br; refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [br, sl3Bx, sl3DualElem, sl3DoubleExt_bracket_apply, Prod.fst_sub, Prod.smul_fst,
      smul_zero, sub_zero]
    rw [sl3_lie_20, lie_smul, sl3_lie_12, smul_neg, neg_smul, neg_neg]
  · apply (sl3Basis K).ext; intro ℓ
    have hd := sl3DoubleExt_term2_dual K μ₃ hcyc hskew ℓ; dsimp only [br] at hd ⊢; rw [hd]
    simp only [Prod.snd_sub, Prod.smul_snd, sl3Bx, sl3DualElem, smul_zero, zero_sub,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, Module.Basis.dualBasis_apply_self]
    have hswap (m) : μ₃ m 2 0 = -μ₃ m 0 2 := by rw [hcyc m 2 0, hskew 2 0 m, ← hcyc m 0 2]
    revert ℓ; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [(sl3Basis_lie_012 K).2.1]; simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false])
    · simp [h012]
    · simp [mu3_diag_zero hskew 1 2]
    · simp [← hcyc 2 2 1, mu3_diag_zero hskew 2 1, mu3_diag_zero hskew 2 0]
    · simp [hswap, ← hcyc 2 3 0, ← hcyc 0 2 3, h023, hcyc 3 1 2]
    all_goals simp [hswap, hge4 4 (by decide), hge4 5 (by decide), hge4 6 (by decide),
      hge4 7 (by decide)]

/-- Under `μ₁₂₃ = 0` together with the repaired conditions `μ₁₂₄ = 0` (`μ₃ 0 1 3 = 0`) and
`μ₁₂₈ = 0` (`μ₃ 0 1 7 = 0`), `[x₃, [x₁, x₂]] = 0`. -/
theorem sl3DoubleExt_jacobi_term3 (h012 : μ₃ 0 1 2 = 0) (h013 : μ₃ 0 1 3 = 0)
    (h017 : μ₃ 0 1 7 = 0) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1)) = 0 := by
  intro br; refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [br, sl3Bx, sl3DoubleExt_bracket_apply, Prod.fst_zero]; rw [sl3_lie_01, lie_zero]
  · apply (sl3Basis K).ext; intro ℓ
    have hd := sl3DoubleExt_term3_dual K μ₃ hcyc hskew ℓ; dsimp only [br] at hd ⊢; rw [hd]
    revert ℓ; refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (rw [(sl3Basis_lie_012 K).2.2]; simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false])
    all_goals first | (simp; done) | (simp [mu3_diag_zero hskew 0 1]; done) |
      (simp [← hcyc 1 2 0, ← hcyc 0 1 2, h012]; done) |
      (simp [← hcyc 1 3 0, ← hcyc 0 1 3, h013]; done) | simp [← hcyc 1 7 0, ← hcyc 0 1 7, h017]

/-- Under the repaired vanishing hypotheses of `main.tex:812`, the full Jacobiator on
`(x₁, x₂, x₃)` equals `-3 μ₂₃₄ α₄`. -/
theorem sl3DoubleExt_jacobi_sum (h012 : μ₃ 0 1 2 = 0)
    (hge4 : ∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0)
    (h023 : μ₃ 0 2 3 = 0) (h013 : μ₃ 0 1 3 = 0) (h017 : μ₃ 0 1 7 = 0) :
    let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
    br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) +
      br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) +
      br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1)) = (-3 * μ₃ 1 2 3) • sl3DualElem K 3 := by
  intro br
  rw [sl3DoubleExt_jacobi_term1 K μ₃ hcyc hskew h012 hge4 h023,
    sl3DoubleExt_jacobi_term2 K μ₃ hcyc hskew h012 hge4 h023,
    sl3DoubleExt_jacobi_term3 K μ₃ hcyc hskew h012 h013 h017, add_zero]
  exact Prod.ext (by simp [sl3Bx, sl3DualElem])
    (Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [sl3Bx, sl3DualElem]; ring))

/-- Necessity of `μ₁₃₄ = 0` (`μ₃ 0 2 3 = 0`) for the `main.tex:815` formula
`[x₁, [x₂, x₃]] = -2 x₃ - μ₂₃₄ α₄`. -/
theorem sl3DoubleExt_jacobi_term1_imp_mu023
    (h : (sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 0)
      ((sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 1) (sl3Bx K 2)) =
        (-2 : K) • sl3Bx K 2 - μ₃ 1 2 3 • sl3DualElem K 3) :
    μ₃ 0 2 3 = 0 := by
  have h3 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 3)) h
  have hd := sl3DoubleExt_term1_dual K μ₃ hcyc hskew 3
  rw [(sl3Basis_lie_012 K).1] at hd
  simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false, sl3Mu_basis] at hd
  rw [hd] at h3
  simp only [Prod.snd_sub, Prod.smul_snd, sl3Bx, sl3DualElem, smul_zero, zero_sub,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.dualBasis_apply_self, ite_true, mul_one] at h3
  rw [hcyc 3 1 2, hcyc 3 0 2] at h3
  linear_combination -h3

/-- Necessity of `μ₁₃₄ = 0` (`μ₃ 0 2 3 = 0`) for the repaired `main.tex:816` formula
`[x₂, [x₃, x₁]] = 2 x₃ - 2 μ₂₃₄ α₄`. -/
theorem sl3DoubleExt_jacobi_term2_imp_mu023
    (h : (sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 1)
      ((sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 2) (sl3Bx K 0)) =
        (2 : K) • sl3Bx K 2 - (2 * μ₃ 1 2 3) • sl3DualElem K 3) :
    μ₃ 0 2 3 = 0 := by
  have h3 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 3)) h
  have hd := sl3DoubleExt_term2_dual K μ₃ hcyc hskew 3
  rw [(sl3Basis_lie_012 K).2.1] at hd
  simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false, sl3Mu_basis] at hd
  rw [hd] at h3
  simp only [Prod.snd_sub, Prod.smul_snd, sl3Bx, sl3DualElem, smul_zero, zero_sub,
    LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.dualBasis_apply_self, ite_true, mul_one] at h3
  have hswap : μ₃ 3 2 0 = -μ₃ 0 2 3 := by
    rw [hcyc 3 2 0, hskew 2 0 3, ← hcyc 3 0 2, hcyc 3 0 2]
  rw [hcyc 3 1 2, hswap] at h3
  linear_combination h3

/-- Necessity of `μ₁₂₄ = 0` and `μ₁₂₈ = 0` (`μ₃ 0 1 3 = 0 ∧ μ₃ 0 1 7 = 0`) for the
`main.tex:816` formula `[x₃, [x₁, x₂]] = 0`. -/
theorem sl3DoubleExt_jacobi_term3_imp_mu013_mu017
    (h : (sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 2)
      ((sl3DoubleExt K μ₃ hcyc hskew).bracket (sl3Bx K 0) (sl3Bx K 1)) = 0) :
    μ₃ 0 1 3 = 0 ∧ μ₃ 0 1 7 = 0 := by
  have h5 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 5)) h
  have h6 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 6)) h
  have hd5 := sl3DoubleExt_term3_dual K μ₃ hcyc hskew 5
  have hd6 := sl3DoubleExt_term3_dual K μ₃ hcyc hskew 6
  rw [(sl3Basis_lie_012 K).2.2] at hd5 hd6
  simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false, map_neg, sl3Mu_basis,
    neg_neg] at hd5 hd6
  simp only [Prod.snd_zero, LinearMap.zero_apply] at h5 h6
  rw [hd5, hcyc 3 0 1] at h5
  rw [hd6, hcyc 7 0 1] at h6
  exact ⟨neg_eq_zero.mp h5, h6⟩

/-- Under `main.tex:812`'s vanishing conditions for `5 ≤ ℓ ≤ 8`, the full Jacobiator sum
formula (`main.tex:819`) forces `μ₁₂₄ = 0` and `μ₁₂₈ = 0`. -/
theorem sl3DoubleExt_jacobi_sum_imp_mu013_mu017
    (hge4 : ∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0)
    (h : let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
      br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) +
        br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) +
        br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1)) = (-3 * μ₃ 1 2 3) • sl3DualElem K 3) :
    μ₃ 0 1 3 = 0 ∧ μ₃ 0 1 7 = 0 := by
  have h5 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 5)) h
  have h6 := congrArg (fun p : _ × PUnit × Module.Dual K _ ↦ p.2.2 (sl3Basis K 6)) h
  have h15 := sl3DoubleExt_term1_dual K μ₃ hcyc hskew 5
  have h25 := sl3DoubleExt_term2_dual K μ₃ hcyc hskew 5
  have h35 := sl3DoubleExt_term3_dual K μ₃ hcyc hskew 5
  have h16 := sl3DoubleExt_term1_dual K μ₃ hcyc hskew 6
  have h26 := sl3DoubleExt_term2_dual K μ₃ hcyc hskew 6
  have h36 := sl3DoubleExt_term3_dual K μ₃ hcyc hskew 6
  rw [(sl3Basis_lie_012 K).1] at h15 h16
  rw [(sl3Basis_lie_012 K).2.1] at h25 h26
  rw [(sl3Basis_lie_012 K).2.2] at h35 h36
  have hswap5 : μ₃ 5 2 0 = -μ₃ 5 0 2 := by rw [hcyc 5 2 0, hskew 2 0 5, ← hcyc 5 0 2]
  have hswap6 : μ₃ 6 2 0 = -μ₃ 6 0 2 := by rw [hcyc 6 2 0, hskew 2 0 6, ← hcyc 6 0 2]
  obtain ⟨hz5a, hz5b⟩ := hge4 5 (by decide)
  obtain ⟨hz6a, hz6b⟩ := hge4 6 (by decide)
  simp only [fin8Vec, Fin.reduceEq, ite_true, ite_false, map_neg, map_smul,
    smul_eq_mul, sl3Mu_basis, hz5a, hz5b, hz6a, hz6b, hswap5, hswap6, neg_zero,
    mul_zero, sub_zero, neg_neg] at h15 h25 h35 h16 h26 h36
  simp only [Prod.snd_add, Prod.smul_snd, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, sl3DualElem, Module.Basis.dualBasis_apply_self, Fin.reduceEq,
    ite_false, mul_zero] at h5 h6
  rw [h15, h25, h35, hcyc 3 0 1, zero_add, zero_add] at h5
  rw [h16, h26, h36, hcyc 7 0 1, zero_add, zero_add] at h6
  exact ⟨neg_eq_zero.mp h5, h6⟩

end Sl3JacobiProps

private def alt3Tensor (K : Type*) [CommRing K] (a b c i j k : Fin 8) : K :=
  if (i, j, k) = (a, b, c) ∨ (i, j, k) = (b, c, a) ∨ (i, j, k) = (c, a, b) then 1
  else if (i, j, k) = (b, a, c) ∨ (i, j, k) = (a, c, b) ∨ (i, j, k) = (c, b, a) then -1
  else 0

private lemma alt3_iff (a b c i j k : Fin 8) :
    (((i, j, k) = (a, b, c) ∨ (i, j, k) = (b, c, a) ∨ (i, j, k) = (c, a, b)) ↔
      ((j, k, i) = (a, b, c) ∨ (j, k, i) = (b, c, a) ∨ (j, k, i) = (c, a, b))) ∧
    (((i, j, k) = (b, a, c) ∨ (i, j, k) = (a, c, b) ∨ (i, j, k) = (c, b, a)) ↔
      ((j, k, i) = (b, a, c) ∨ (j, k, i) = (a, c, b) ∨ (j, k, i) = (c, b, a))) ∧
    (((i, j, k) = (a, b, c) ∨ (i, j, k) = (b, c, a) ∨ (i, j, k) = (c, a, b)) ↔
      ((j, i, k) = (b, a, c) ∨ (j, i, k) = (a, c, b) ∨ (j, i, k) = (c, b, a))) := by
  simp only [Prod.mk.injEq]; refine ⟨by tauto, by tauto, by tauto⟩

private lemma alt3Tensor_cyclic (K : Type*) [CommRing K] (a b c i j k : Fin 8) :
    alt3Tensor K a b c i j k = alt3Tensor K a b c j k i := by
  simp only [alt3Tensor, (alt3_iff a b c i j k).1, (alt3_iff a b c i j k).2.1]

private lemma alt3Tensor_skew (K : Type*) [CommRing K] {a b c : Fin 8} (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (i j k : Fin 8) :
    alt3Tensor K a b c i j k = -alt3Tensor K a b c j i k := by
  simp only [alt3Tensor, (alt3_iff a b c i j k).2.2, (alt3_iff a b c j i k).2.2.symm]
  split_ifs with ha hb
  · rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [Prod.mk.injEq] at hb <;> tauto
  all_goals simp

/-- Explicit cyclic alternating tensor `μ₃` on `Fin 8` supported on permutations of `(1, 2, 3)`
(`μ₂₃₄ = 1`), giving a concrete non-vacuous `sl₃ ⊕ sl₃*` non-Lie quadratic Hom-Lie algebra. -/
def exSl3Mu3 (K : Type*) [CommRing K] (i j k : Fin 8) : K :=
  alt3Tensor K 1 2 3 i j k

theorem exSl3Mu3_cyclic (K : Type*) [CommRing K] (i j k : Fin 8) : exSl3Mu3 K i j k =
    exSl3Mu3 K j k i := alt3Tensor_cyclic K 1 2 3 i j k

theorem exSl3Mu3_skew (K : Type*) [CommRing K] (i j k : Fin 8) :
    exSl3Mu3 K i j k = -exSl3Mu3 K j i k :=
  alt3Tensor_skew K (by decide) (by decide) (by decide) i j k

/-- Concrete non-vacuous instance of `sl3DoubleExt` with `μ₂₃₄ = 1` failing `IsLieJacobi`. -/
noncomputable def sl3ExampleAlgebra (K : Type*) [Field K] [CharZero K] :
    HomLie.QuadraticAlgebra K
      (SpecialLinear.sl (Fin 3) K × PUnit × Module.Dual K (SpecialLinear.sl (Fin 3) K)) :=
  sl3DoubleExt K (exSl3Mu3 K) (exSl3Mu3_cyclic K) (exSl3Mu3_skew K)

theorem not_isLieJacobi_sl3ExampleAlgebra (K : Type*) [Field K] [CharZero K] :
    ¬ IsLieJacobi (sl3ExampleAlgebra K).toAlgebra :=
  not_isLieJacobi_sl3DoubleExt K (exSl3Mu3 K) (exSl3Mu3_cyclic K) (exSl3Mu3_skew K)
    (by simp [exSl3Mu3, alt3Tensor])

/-- Counterexample (`main.tex:812-819`): under only the literal vanishing conditions stated in
`main.tex:812` (`μ₁₂₃ = 0`, `μ_{ℓ,1,3} = μ_{ℓ,2,3} = 0` for `5 ≤ ℓ ≤ 8`, `μ₂₃₄ ≠ 0`), all four
identities `[x₁, [x₂, x₃]] = -2 x₃ - μ₂₃₄ α₄`, `[x₂, [x₃, x₁]] = 2 x₃ - 2 μ₂₃₄ α₄`,
`[x₃, [x₁, x₂]] = 0`, and their sum `-3 μ₂₃₄ α₄` can fail. -/
theorem sl3DoubleExt_literal_hypotheses_counterexample (K : Type*) [Field K] [CharZero K] :
    ∃ (μ₃ : Fin 8 → Fin 8 → Fin 8 → K)
      (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i)
      (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k),
      let br := (sl3DoubleExt K μ₃ hcyc hskew).bracket
      μ₃ 0 1 2 = 0 ∧
      (∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0) ∧
      μ₃ 1 2 3 ≠ 0 ∧
      br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) ≠
        (-2 : K) • sl3Bx K 2 - μ₃ 1 2 3 • sl3DualElem K 3 ∧
      br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) ≠
        (2 : K) • sl3Bx K 2 - (2 * μ₃ 1 2 3) • sl3DualElem K 3 ∧
      br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1)) ≠ 0 ∧
      br (sl3Bx K 0) (br (sl3Bx K 1) (sl3Bx K 2)) +
        br (sl3Bx K 1) (br (sl3Bx K 2) (sl3Bx K 0)) +
        br (sl3Bx K 2) (br (sl3Bx K 0) (sl3Bx K 1)) ≠
        (-3 * μ₃ 1 2 3) • sl3DualElem K 3 := by
  let μ₃ : Fin 8 → Fin 8 → Fin 8 → K := fun i j k ↦
    alt3Tensor K 1 2 3 i j k + alt3Tensor K 0 2 3 i j k +
      alt3Tensor K 0 1 3 i j k + alt3Tensor K 0 1 7 i j k
  have hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i := fun i j k ↦ by
    dsimp only [μ₃]; rw [alt3Tensor_cyclic K 1 2 3, alt3Tensor_cyclic K 0 2 3,
      alt3Tensor_cyclic K 0 1 3, alt3Tensor_cyclic K 0 1 7]
  have hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k := fun i j k ↦ by
    dsimp only [μ₃]
    rw [alt3Tensor_skew K (by decide) (by decide) (by decide) i j k,
      alt3Tensor_skew K (by decide) (by decide) (by decide) i j k,
      alt3Tensor_skew K (by decide) (by decide) (by decide) i j k,
      alt3Tensor_skew K (by decide) (by decide) (by decide) i j k]
    ring
  have h012 : μ₃ 0 1 2 = 0 := by simp [μ₃, alt3Tensor]
  have hge4 : ∀ ℓ : Fin 8, 4 ≤ ℓ.1 → μ₃ ℓ 0 2 = 0 ∧ μ₃ ℓ 1 2 = 0 := fun ℓ hℓ ↦ by
    fin_cases ℓ <;> first | exact absurd hℓ (by decide) | simp [μ₃, alt3Tensor]
  have h123 : μ₃ 1 2 3 ≠ 0 := by simp [μ₃, alt3Tensor]
  have h023 : μ₃ 0 2 3 ≠ 0 := by simp [μ₃, alt3Tensor]
  have h013 : μ₃ 0 1 3 ≠ 0 := by simp [μ₃, alt3Tensor]
  refine ⟨μ₃, hcyc, hskew, h012, hge4, h123,
    fun h ↦ h023 (sl3DoubleExt_jacobi_term1_imp_mu023 K μ₃ hcyc hskew h),
    fun h ↦ h023 (sl3DoubleExt_jacobi_term2_imp_mu023 K μ₃ hcyc hskew h),
    fun h ↦ h013 (sl3DoubleExt_jacobi_term3_imp_mu013_mu017 K μ₃ hcyc hskew h).1,
    fun h ↦ h013 (sl3DoubleExt_jacobi_sum_imp_mu013_mu017 K μ₃ hcyc hskew hge4 h).1⟩

end Sl3Jacobi

/-! ### 4. Remark (`main.tex:822-824`): `sl₃`, `Der(sl₂) = o(K_{sl₂})`, and `sl₂ ⊕ sl₂*` -/

section Remark

/-- Whenever `μ₃ ≠ 0`, the copy `sl₃ × {0} × {0}` is not closed under `sl3DoubleExt.bracket`. -/
theorem sl3DoubleExt_copy_not_closed (K : Type*) [Field K] [CharZero K]
    (μ₃ : Fin 8 → Fin 8 → Fin 8 → K) (hcyc : ∀ i j k : Fin 8, μ₃ i j k = μ₃ j k i)
    (hskew : ∀ i j k : Fin 8, μ₃ i j k = -μ₃ j i k) (hμ : μ₃ ≠ 0) :
    ∃ x y : SpecialLinear.sl (Fin 3) K,
      ((sl3DoubleExt K μ₃ hcyc hskew).bracket (x, PUnit.unit, 0) (y, PUnit.unit, 0)).2.2 ≠ 0 := by
  obtain ⟨i, j, k, hijk⟩ : ∃ i j k : Fin 8, μ₃ i j k ≠ 0 := by
    by_contra! hall; exact hμ (funext fun i ↦ funext fun j ↦ funext fun k ↦ hall i j k)
  refine ⟨sl3Basis K j, sl3Basis K k, fun h0 ↦ hijk ?_⟩
  simpa using LinearMap.congr_fun h0 (sl3Basis K i)

/-- Contrast witness: on `sl (Fin 3) K`, `Der(sl₃) ≠ o(K_{sl₃})`. -/
theorem derSubmodule_sl3_ne_skewEndSubmodule (K : Type*) [Field K] :
    derSubmodule (HomLie.Algebra.ofLieAlgebra K (SpecialLinear.sl (Fin 3) K)) ≠
      skewEndSubmodule (killingForm K (SpecialLinear.sl (Fin 3) K)) := by
  let f : SpecialLinear.sl (Fin 3) K →ₗ[K] SpecialLinear.sl (Fin 3) K :=
    ((sl3Basis K).coord 4).smulRight (sl3Basis K 5) -
      ((sl3Basis K).coord 7).smulRight (sl3Basis K 2)
  have hf_skew : f ∈ skewEndSubmodule (killingForm K (SpecialLinear.sl (Fin 3) K)) := by
    rw [mem_skewEndSubmodule]; intro x y
    rw [PaperLib.LieAlgebra.SpecialLinear.killingForm_apply,
      PaperLib.LieAlgebra.SpecialLinear.killingForm_apply]
    have htr (a b : SpecialLinear.sl (Fin 3) K) :
        ((f a : Matrix (Fin 3) (Fin 3) K) * b.val).trace =
          a.val 1 0 * b.val 2 1 - a.val 2 1 * b.val 1 0 := by
      have ha4 : (sl3Basis K).coord 4 a = a.val 1 0 := by simp [sl3Basis, sl3EquivFun]
      have ha7 : (sl3Basis K).coord 7 a = a.val 2 1 := by simp [sl3Basis, sl3EquivFun]
      simp [f, ha4, ha7, AddSubgroupClass.coe_sub, SetLike.val_smul, sub_mul,
        sl3Basis_val_eq, fin8Vec, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    have hyx := htr y x; rw [Matrix.trace_mul_comm] at hyx; rw [htr x y, hyx]; ring
  intro heq
  have h42 := (mem_derSubmodule.mp (heq ▸ hf_skew)) (sl3Basis K 4) (sl3Basis K 2)
  have hbr : ⁅sl3Basis K 4, sl3Basis K 2⁆ = -sl3Basis K 0 := by
    rw [← lie_skew, (sl3Basis_lie_012 K).2.2]; simp [fin8Vec]
  have h52 : ⁅sl3Basis K 5, sl3Basis K 2⁆ = -sl3Basis K 3 := by
    rw [← lie_skew, (sl3Basis_lie_012 K).2.2]; simp [fin8Vec]
  simp only [HomLie.Algebra.ofLieAlgebra_bracket_apply] at h42
  rw [hbr, map_neg, show f (sl3Basis K 0) = 0 by simp [f], neg_zero, show f (sl3Basis K 4) =
    sl3Basis K 5 by simp [f], show f (sl3Basis K 2) = 0 by simp [f], lie_zero, add_zero, h52] at h42
  exact (sl3Basis K).ne_zero 3 (neg_eq_zero.mp h42.symm)

/-- Over any field of characteristic zero, `sl (Fin 2) K` is a simple Lie algebra. -/
theorem isSimple_sl_fin_two_field (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin 2) K) where
  eq_bot_or_eq_top J := by
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    · right
      obtain ⟨x, hxJ, hx0⟩ : ∃ x : SpecialLinear.sl (Fin 2) K, x ∈ J ∧ x ≠ 0 := by
        by_contra! hall; exact hJ ((LieSubmodule.eq_bot_iff J).mpr hall)
      let _ : LieRing (Matrix (Fin 2) (Fin 2) K) := LieRing.ofAssociativeRing
      let f : J →ₗ⁅K⁆ Matrix (Fin 2) (Fin 2) K := (SpecialLinear.sl (Fin 2) K).incl.comp J.incl
      have hIde : f.IsIdealMorphism := (LieHom.isIdealMorphism_iff f).2 fun A y ↦ by
        obtain ⟨X, r, rfl⟩ := TauCeti.exists_sl_add_smul_one_eq (R := K) (n := Fin 2)
          (fun _ ↦ isUnit_iff_ne_zero.mpr (by norm_num)) A
        exact ⟨⟨⁅X, (y : SpecialLinear.sl (Fin 2) K)⁆, J.lie_mem y.2⟩,
          by simp [f, LieRing.of_associative_ring_bracket, add_mul, mul_add]⟩
      have hx_nc : (x : Matrix (Fin 2) (Fin 2) K) ∉ center K (Matrix (Fin 2) (Fin 2) K) := by
        intro hc
        let _ : Invertible (Fintype.card (Fin 2) : K) := invertibleOfNonzero (by norm_num)
        have hder : (x : Matrix (Fin 2) (Fin 2) K) ∈
            (derivedSeries K (Matrix (Fin 2) (Fin 2) K) 1).toSubmodule := by
          rw [TauCeti.derivedSeries_one_eq_slIdeal K (Fin 2), LieSubmodule.mem_toSubmodule,
            TauCeti.mem_slIdeal_iff]; exact x.2
        exact hx0 (Subtype.ext ((TauCeti.isCompl_center_derivedSeries_one_matrix K
          (Fin 2)).disjoint.le_bot ⟨hc, hder⟩))
      have hsl := TauCeti.slIdeal_le_of_notMem_center f.idealRange two_ne_zero
        (f.mem_idealRange ⟨x, hxJ⟩) hx_nc
      rw [eq_top_iff]; intro y _
      have hy : (y : Matrix (Fin 2) (Fin 2) K) ∈ f.idealRange :=
        hsl ((TauCeti.mem_slIdeal_iff (R := K) (n := Fin 2)).mpr y.2)
      rw [← LieIdeal.mem_toLieSubalgebra, hIde.eq] at hy
      obtain ⟨z, hz⟩ := hy; exact (Subtype.ext hz : (z.1 : SpecialLinear.sl (Fin 2) K) = y) ▸ z.2
  non_abelian h := by
    have ht := TauCeti.isSl2Triple_single (R := K) (n := Fin 2) (i := (0 : Fin 2)) (j := 1)
      (by decide)
    exact ht.h_ne_zero (ht.lie_e_f.symm.trans (h.trivial
      ⟨Matrix.single (0 : Fin 2) 1 1, by simp⟩ ⟨Matrix.single (1 : Fin 2) 0 1, by simp⟩))

/-- Every derivation of `sl (Fin 2) K` is skew-symmetric for the Killing form, and conversely
every Killing-skew endomorphism is an inner derivation: `Der(sl₂) = o(K_{sl₂})`. -/
theorem derSubmodule_sl_fin_two_eq_skewEndSubmodule (K : Type*) [Field K] [CharZero K] :
    derSubmodule (HomLie.Algebra.ofLieAlgebra K (SpecialLinear.sl (Fin 2) K)) =
      skewEndSubmodule (killingForm K (SpecialLinear.sl (Fin 2) K)) := by
  have _ : LieAlgebra.IsKilling K (SpecialLinear.sl (Fin 2) K) := inferInstance
  refine le_antisymm ?_ ?_
  · intro D hD
    let D' : LieDerivation K (SpecialLinear.sl (Fin 2) K) (SpecialLinear.sl (Fin 2) K) :=
      { toLinearMap := D, leibniz' := fun a b ↦ by
          have h := (mem_derSubmodule.mp hD) a b
          simp only [HomLie.Algebra.ofLieAlgebra_bracket_apply] at h
          rw [h, ← lie_skew (D a) b]; abel }
    obtain ⟨x, hx⟩ := LieDerivation.IsKilling.exists_eq_ad D'
    rw [show D = LieAlgebra.ad K _ x from LinearMap.ext fun y ↦ by
      rw [← LieDerivation.coe_ad_apply_eq_ad_apply, hx], mem_skewEndSubmodule]
    intro y z; simp only [LieAlgebra.ad_apply]
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply,
      ← lie_skew x z, map_neg, neg_neg]
  · intro T hT; rw [mem_skewEndSubmodule] at hT
    let b := TauCeti.slFinTwoBasis K; let M : Fin 3 → Fin 3 → K := fun i j ↦ b.repr (T (b i)) j
    have hTb (i : Fin 3) : T (b i) = M i 0 • b 0 + M i 1 • b 1 + M i 2 • b 2 := by
      simpa only [M, Fin.sum_univ_three] using (b.sum_repr (T (b i))).symm
    have hKT (i : Fin 3) :
        killingForm K (SpecialLinear.sl (Fin 2) K) (T (b i)) (b 0) = 4 * M i 1 ∧
        killingForm K (SpecialLinear.sl (Fin 2) K) (T (b i)) (b 1) = 4 * M i 0 ∧
        killingForm K (SpecialLinear.sl (Fin 2) K) (T (b i)) (b 2) = 8 * M i 2 := by
      rw [hTb i]; simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, b, TauCeti.killingForm_slFinTwoBasis]
      norm_num; refine ⟨by ring, by ring, by ring⟩
    have hskew (i j) : killingForm K _ (T (b i)) (b j) = -killingForm K _ (T (b j)) (b i) := by
      rw [hT (b i) (b j), LieModule.traceForm_comm]
    have nz {n : ℕ} (hn : n ≠ 0) {a : K} (h : (n : K) * a = 0) : a = 0 :=
      (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn)
    have hm01 : M 0 1 = 0 := nz (n := 8) (by decide)
      (by have h := hskew 0 0; rw [(hKT 0).1] at h; linear_combination h)
    have hm10 : M 1 0 = 0 := nz (n := 8) (by decide)
      (by have h := hskew 1 1; rw [(hKT 1).2.1] at h; linear_combination h)
    have hm22 : M 2 2 = 0 := nz (n := 16) (by decide)
      (by have h := hskew 2 2; rw [(hKT 2).2.2] at h; linear_combination h)
    have hm11 : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right <| nz (n := 4) (by decide)
      (by have := hskew 0 1; rw [(hKT 0).2.1, (hKT 1).1] at this; linear_combination this)
    have hm21 : M 2 1 = -2 * M 0 2 := by
      have := nz (n := 4) (by decide) (a := 2 * M 0 2 + M 2 1)
        (by have e := hskew 0 2; rw [(hKT 0).2.2, (hKT 2).1] at e; linear_combination e)
      linear_combination this
    have hm20 : M 2 0 = -2 * M 1 2 := by
      have := nz (n := 4) (by decide) (a := 2 * M 1 2 + M 2 0)
        (by have e := hskew 1 2; rw [(hKT 1).2.2, (hKT 2).2.1] at e; linear_combination e)
      linear_combination this
    let x : SpecialLinear.sl (Fin 2) K := M 1 2 • b 0 - M 0 2 • b 1 + (M 0 0 / 2) • b 2
    have hTeq : T = LieAlgebra.ad K (SpecialLinear.sl (Fin 2) K) x := by
      apply b.ext; intro i
      have h01 : ⁅b 0, b 1⁆ = b 2 := TauCeti.lie_slFinTwoBasis_zero_one K
      have h20 : ⁅b 2, b 0⁆ = (2 : K) • b 0 := TauCeti.lie_slFinTwoBasis_two_zero K
      have h21 : ⁅b 2, b 1⁆ = -((2 : K) • b 1) := TauCeti.lie_slFinTwoBasis_two_one K
      have h2d : (M 0 0 / 2) * (2 : K) = M 0 0 := by field_simp
      rw [hTb i]; dsimp only [x]
      rw [LieAlgebra.ad_apply, add_lie, sub_lie, smul_lie, smul_lie, smul_lie]
      revert i; refine fin3_cases ?_ ?_ ?_
      · rw [hm01, lie_self, smul_zero, zero_sub, ← lie_skew (b 1) (b 0), h01, h20, smul_neg,
          smul_smul, h2d, zero_smul]; abel
      · rw [hm10, hm11, lie_self, smul_zero, sub_zero, h01, h21, smul_neg, smul_smul, h2d,
          neg_smul, zero_smul]; abel
      · rw [hm20, hm21, hm22, lie_self, smul_zero, add_zero, ← lie_skew (b 0) (b 2), h20,
          ← lie_skew (b 1) (b 2), h21, neg_neg, smul_neg, smul_smul, smul_smul,
          mul_comm (M 1 2) 2, mul_comm (M 0 2) 2, neg_mul, neg_mul, neg_smul, neg_smul,
          zero_smul]; abel
    rw [hTeq, mem_derSubmodule]; intro y z
    simp only [HomLie.Algebra.ofLieAlgebra_bracket_apply, LieAlgebra.ad_apply]
    exact leibniz_lie x y z

/-- Every cyclic alternating bilinear map `μ : sl₂ →ₗ[K] sl₂ →ₗ[K] (sl₂)*` is a scalar multiple
of `(x, y, z) ↦ K_{sl₂}([x, y], z)`. -/
theorem sl2_cyclic_alt_eq_smul_killingForm (K : Type*) [Field K] [CharZero K]
    (μ : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K]
      Module.Dual K (SpecialLinear.sl (Fin 2) K))
    (hμ_alt : ∀ x, μ x x = 0) (hμ_cyc : ∀ x y z, μ x y z = μ y z x) :
    ∃ c : K, ∀ x y z : SpecialLinear.sl (Fin 2) K,
      μ x y z = c * killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ z := by
  let b := TauCeti.slFinTwoBasis K; let c : K := μ (b 0) (b 1) (b 2) / 8
  let Δ (u v w : SpecialLinear.sl (Fin 2) K) : K :=
    μ u v w - c * killingForm K (SpecialLinear.sl (Fin 2) K) ⁅u, v⁆ w
  have hΔ_cyc (u v w) : Δ u v w = Δ v w u := by
    dsimp [Δ]; rw [hμ_cyc u v w, LieModule.traceForm_apply_lie_apply' K _ _ v w u, ← lie_skew v u,
      map_neg, neg_neg, LieModule.traceForm_comm]
  have hΔ_al (u w) : Δ u u w = 0 := by simp [Δ, hμ_alt]
  have hΔ_sk (u v w) : Δ u v w = -Δ v u w := by
    dsimp [Δ]; rw [mu_swap μ hμ_alt u v, ← lie_skew v u, map_neg]
    simp only [LinearMap.neg_apply]; ring
  have hΔ_012 : Δ (b 0) (b 1) (b 2) = 0 := by
    dsimp [Δ]; rw [TauCeti.lie_slFinTwoBasis_zero_one, TauCeti.killingForm_slFinTwoBasis 2 2]
    dsimp [c]; norm_num
  have hΔ_basis (i j k : Fin 3) : Δ (b i) (b j) (b k) = 0 := by
    revert i j k; refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      refine fin3_cases ?_ ?_ ?_ <;> first
      | exact hΔ_al _ _ | (rw [hΔ_cyc]; exact hΔ_al _ _) | (rw [← hΔ_cyc]; exact hΔ_al _ _)
      | exact hΔ_012 | (rw [hΔ_cyc]; exact hΔ_012) | (rw [← hΔ_cyc]; exact hΔ_012)
      | (rw [hΔ_sk, hΔ_012, neg_zero]) | (rw [hΔ_sk, hΔ_cyc, hΔ_012, neg_zero])
      | (rw [hΔ_sk, ← hΔ_cyc, hΔ_012, neg_zero])
  refine ⟨c, fun x y z ↦ sub_eq_zero.mp ?_⟩
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, ← b.sum_repr z]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sum_lie,
    lie_sum, smul_lie, lie_smul, Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun k _ ↦ by have hijk := sub_eq_zero.mp (hΔ_basis k j i); rw [hijk]; ring

/-- The double extension quadratic Hom-Lie algebra `sl₂ ⊕ sl₂*` built from any cyclic alternating
bilinear map `μ : sl₂ →ₗ[K] sl₂ →ₗ[K] (sl₂)*` and `φ(x) = K_{sl₂}(x, ·)`. -/
noncomputable def sl2DoubleExt (K : Type*) [Field K] [CharZero K]
    (μ : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K]
      Module.Dual K (SpecialLinear.sl (Fin 2) K))
    (hμ_alt : ∀ x, μ x x = 0) (hμ_cyc : ∀ x y z, μ x y z = μ y z x) :
    HomLie.QuadraticAlgebra K
      (SpecialLinear.sl (Fin 2) K × PUnit × Module.Dual K (SpecialLinear.sl (Fin 2) K)) :=
  doubleExtAlgebra (trivialQuadraticPUnit K) 0 (killingForm K (SpecialLinear.sl (Fin 2) K)) 0 0 μ
    (fun _ ↦ zero_mem _) hμ_alt (fun x y ↦ LieModule.traceForm_comm K _ _ x y)
    (fun _ ↦ by ext) (fun _ ↦ by ext) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
    (fun x y z ↦ LieModule.traceForm_apply_lie_apply' K _ _ x y z)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hμ_cyc

private lemma coadjoint_killingForm {K S : Type*} [CommRing K] [LieRing S] [LieAlgebra K S]
    (x y : S) : coadjoint x (killingForm K S y) =
    killingForm K S ⁅x, y⁆ := by ext z; rw [coadjoint_apply, LieModule.traceForm_apply_lie_apply']

private lemma coadjoint_lie {K S : Type*} [CommRing K] [LieRing S] [LieAlgebra K S]
    (x y : S) (α : Module.Dual K S) :
    coadjoint ⁅x, y⁆ α = coadjoint x (coadjoint y α) - coadjoint y (coadjoint x α) := by
  ext z; simp only [coadjoint_apply, LinearMap.sub_apply]
  rw [show ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ by rw [leibniz_lie x y z]; abel, map_sub]; ring

private lemma sl2_shifted_dual_eq {K : Type*} [Field K]
    (μ : SpecialLinear.sl (Fin 2) K →ₗ[K] SpecialLinear.sl (Fin 2) K →ₗ[K]
      Module.Dual K (SpecialLinear.sl (Fin 2) K)) (c : K)
    (hc : ∀ x y z : SpecialLinear.sl (Fin 2) K,
      μ x y z = c * killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ z)
    (x y : SpecialLinear.sl (Fin 2) K) :
    μ x y + coadjoint x (-c • killingForm K (SpecialLinear.sl (Fin 2) K) y) -
        coadjoint y (-c • killingForm K (SpecialLinear.sl (Fin 2) K) x) =
      -c • killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ := by
  ext z; simp only [hc x y z, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    coadjoint_apply, smul_eq_mul]
  rw [LieModule.traceForm_apply_lie_apply' K _ _ x y z,
    ← LieModule.traceForm_apply_lie_apply K _ _ x y z,
    LieModule.traceForm_apply_lie_apply' K _ _ x y z]; ring

section Sl2DoubleExtProps

variable (K : Type*) [Field K] [CharZero K] (μ : SpecialLinear.sl (Fin 2) K →ₗ[K]
  SpecialLinear.sl (Fin 2) K →ₗ[K] Module.Dual K (SpecialLinear.sl (Fin 2) K))
  (hμ_alt : ∀ x, μ x x = 0) (hμ_cyc : ∀ x y z, μ x y z = μ y z x)

@[simp] theorem sl2DoubleExt_bracket_apply (x y : SpecialLinear.sl (Fin 2) K) (u v : PUnit)
    (α β : Module.Dual K (SpecialLinear.sl (Fin 2) K)) :
    (sl2DoubleExt K μ hμ_alt hμ_cyc).bracket (x, u, α) (y, v, β) =
      (⁅x, y⁆, PUnit.unit, μ x y + coadjoint x β - coadjoint y α) := by
  rw [sl2DoubleExt, doubleExtAlgebra_bracket, doubleExtBracket_apply]
  exact Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [trivialQuadraticPUnit]))

@[simp] theorem sl2DoubleExt_twist_apply (x : SpecialLinear.sl (Fin 2) K) (u : PUnit)
    (α : Module.Dual K (SpecialLinear.sl (Fin 2) K)) :
    (sl2DoubleExt K μ hμ_alt hμ_cyc).twist (x, u, α) =
      (0, PUnit.unit, killingForm K (SpecialLinear.sl (Fin 2) K) x) := by
  rw [sl2DoubleExt, doubleExtAlgebra_twist, doubleExtTwist_apply]
  exact Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun _ ↦ by simp [trivialQuadraticPUnit]))

/-- The double extension `sl₂ ⊕ sl₂*` associated with any cyclic alternating `μ` always satisfies
the classical Jacobi identity. -/
theorem sl2DoubleExt_isLieJacobi : IsLieJacobi (sl2DoubleExt K μ hμ_alt hμ_cyc).toAlgebra := by
  obtain ⟨c, hc⟩ := sl2_cyclic_alt_eq_smul_killingForm K μ hμ_alt hμ_cyc
  have hμ_eq (x y) : μ x y = c • killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ :=
    LinearMap.ext (hc x y)
  rw [isLieJacobi_iff]; rintro ⟨x₁, u₁, α₁⟩ ⟨x₂, u₂, α₂⟩ ⟨x₃, u₃, α₃⟩
  refine Prod.ext (by simp [lie_jacobi]) (Prod.ext rfl (LinearMap.ext fun z ↦ ?_))
  simp only [sl2DoubleExt_bracket_apply, Prod.snd_add, Prod.snd_zero, LinearMap.add_apply,
    LinearMap.zero_apply, hμ_eq, map_add, map_sub, map_smul, coadjoint_killingForm,
    coadjoint_lie, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  have hk : killingForm K (SpecialLinear.sl (Fin 2) K)
      (⁅x₁, ⁅x₂, x₃⁆⁆ + ⁅x₂, ⁅x₃, x₁⁆⁆ + ⁅x₃, ⁅x₁, x₂⁆⁆) z = 0 := by
    rw [lie_jacobi, map_zero, LinearMap.zero_apply]
  simp only [map_add, LinearMap.add_apply] at hk; linear_combination (2 * c) * hk

/-- The shifted copy `{ (x, (), -c • K_{sl₂}(x, ·)) | x ∈ sl₂ }` as a Lie subalgebra of
`LieOfJacobi (sl2DoubleExt ...)`, when `μ(x, y)(z) = c * K_{sl₂}([x, y], z)`. -/
noncomputable def sl2ShiftedSubalgebra (c : K)
    (hc : ∀ x y z : SpecialLinear.sl (Fin 2) K,
      μ x y z = c * killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ z) :
    LieSubalgebra K (LieOfJacobi (sl2DoubleExt K μ hμ_alt hμ_cyc).toAlgebra
      (sl2DoubleExt_isLieJacobi K μ hμ_alt hμ_cyc)) where
  carrier := {p | p.val.2.2 = -c • killingForm K (SpecialLinear.sl (Fin 2) K) p.val.1}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    simp only [Set.mem_ofPred_eq, LieOfJacobi.val_add, Prod.snd_add, Prod.fst_add, map_add,
      smul_add] at hp hq ⊢; rw [hp, hq]
  smul_mem' r {p} hp := by
    simp only [Set.mem_ofPred_eq, LieOfJacobi.val_smul, Prod.smul_snd, Prod.smul_fst,
      map_smul] at hp ⊢; rw [hp, smul_smul, smul_smul, mul_comm]
  lie_mem' {p q} hp hq := by
    rcases p with ⟨⟨x, u, α⟩⟩; rcases q with ⟨⟨y, v, β⟩⟩
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    rw [LieOfJacobi.val_lie]; dsimp only; rw [sl2DoubleExt_bracket_apply, hp, hq]
    exact sl2_shifted_dual_eq μ c hc x y

/-- Canonical Lie algebra isomorphism between `sl (Fin 2) K` and `sl2ShiftedSubalgebra`. -/
noncomputable def sl2ShiftedEquiv (c : K)
    (hc : ∀ x y z : SpecialLinear.sl (Fin 2) K,
      μ x y z = c * killingForm K (SpecialLinear.sl (Fin 2) K) ⁅x, y⁆ z) :
    SpecialLinear.sl (Fin 2) K ≃ₗ⁅K⁆ sl2ShiftedSubalgebra K μ hμ_alt hμ_cyc c hc where
  toFun x := ⟨⟨(x, PUnit.unit, -c • killingForm K (SpecialLinear.sl (Fin 2) K) x)⟩, rfl⟩
  invFun p := p.1.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (LieOfJacobi.ext (Prod.ext rfl (Prod.ext rfl p.2.symm)))
  map_add' x y := Subtype.ext <| LieOfJacobi.ext <| Prod.ext rfl <| Prod.ext rfl <| by
    simp [map_add, smul_add]
  map_smul' r x := Subtype.ext <| LieOfJacobi.ext <| Prod.ext rfl <| Prod.ext rfl <| by
    simp [map_smul, smul_smul, mul_comm]
  map_lie' {x y} := Subtype.ext <| LieOfJacobi.ext <| by
    simp only [LieSubalgebra.coe_bracket, LieOfJacobi.val_lie, sl2DoubleExt_bracket_apply]
    exact Prod.ext rfl (Prod.ext rfl (sl2_shifted_dual_eq μ c hc x y).symm)

/-- Existence of a shifted Lie subalgebra of `sl₂ ⊕ sl₂*` isomorphic to `sl (Fin 2) K`. -/
theorem sl2DoubleExt_exists_shifted_lieSubalgebra_equiv :
    ∃ S : LieSubalgebra K (LieOfJacobi (sl2DoubleExt K μ hμ_alt hμ_cyc).toAlgebra
      (sl2DoubleExt_isLieJacobi K μ hμ_alt hμ_cyc)),
      Nonempty (SpecialLinear.sl (Fin 2) K ≃ₗ⁅K⁆ S) := by
  obtain ⟨c, hc⟩ := sl2_cyclic_alt_eq_smul_killingForm K μ hμ_alt hμ_cyc
  exact ⟨sl2ShiftedSubalgebra K μ hμ_alt hμ_cyc c hc, ⟨sl2ShiftedEquiv K μ hμ_alt hμ_cyc c hc⟩⟩

end Sl2DoubleExtProps

end Remark

end Papers.arxiv_2409_04546
