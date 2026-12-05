module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v1,
   https://arxiv.org/abs/2409.00390v1, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.OperatorForm
public import Papers.arxiv_2409_00390.NALAlgebras

/-!
# Proposition 7.21 Operator-Form Errata Counterexamples

Compiling counterexamples on genuine carriers under standard Lean axioms for Proposition 7.21
Conditions `(1)` and `(4)` source discrepancies in E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v1`, `main.tex`). For Proposition 7.1
(`CommCubeAlg`) and Corollary 7.16 (`M6bAlg`), see `Papers/arxiv_2409_00390/Section7Errata.lean`.

1. **Proposition 7.21 Condition `(1)` (`main.tex:2125–2127, 2204–2209`)**: `StepTwoThreeAlg`
   is a `3`-dimensional nilpotent (`A³ = 0`) `NAL`-algebra with skew-symmetric `stepTwoThree_r01`
   inducing an `LR`-coalgebra and satisfying the repaired Condition `(1)` (`R_x^*`), yet failing
   the printed Condition `(1)` (`L_x^*`) at `(e₀, e₁^*, e₂^*, e₂^*)` (`-1 ≠ 0`)
   (`erratum_prop721_cond1_printed_Lstar_false`).
2. **Proposition 7.21 Condition `(4)` (`main.tex:2139`)**: on `NonAssocNAL` with
   `nonAssocNAL_r05`, `IsLRYBESolution`, `IsNearlyCoassociative`, `IsLRCoalgebra`, repaired
   Conditions `(1)`, `(2)`, `(3)`, `(5)`, `(6)`, and the printed Condition `(4)` (`-`) all hold,
   yet the repaired Condition `(4)` (`+`) fails (`2 ≠ 0`) and `coboundaryComul nonAssocNAL_r05`
   is not a nearly associative bialgebra (`erratum_prop721_cond4_printed_minus_false`).
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

section Helpers

private lemma tmul_sub_skew {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (a b : A) :
    (a ⊗ₜ[R] b - b ⊗ₜ[R] a) + TensorProduct.comm R A A (a ⊗ₜ[R] b - b ⊗ₜ[R] a) = 0 := by
  simp only [map_sub, TensorProduct.comm_tmul]; abel

end Helpers

/-! ### 1. Proposition 7.21 Condition `(1)` (`L_x^*` vs `R_x^*`): `StepTwoThreeAlg` -/

/-- Three-dimensional nilpotent (`A³ = 0`) `NAL`-algebra over `ℚ` (`e₀² = e₂`, `e₀ e₁ = e₂`,
all other products `0`). -/
@[expose] def StepTwoThreeAlg : Type := Fin 3 → ℚ

namespace StepTwoThreeAlg

instance instAddCommGroup : AddCommGroup StepTwoThreeAlg :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
instance instModule : Module ℚ StepTwoThreeAlg := inferInstanceAs (Module ℚ (Fin 3 → ℚ))
instance instNontrivial : Nontrivial StepTwoThreeAlg := inferInstanceAs (Nontrivial (Fin 3 → ℚ))

/-- Bilinear multiplication on `StepTwoThreeAlg`. -/
@[expose] def mulOp (x y : StepTwoThreeAlg) : StepTwoThreeAlg
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 0 + x 0 * y 1

instance instMul : Mul StepTwoThreeAlg := ⟨mulOp⟩

@[simp, grind =] theorem mul_apply (x y : StepTwoThreeAlg) (i : Fin 3) :
    (x * y) i = mulOp x y i := by rfl
@[simp, grind =] theorem zero_apply (i : Fin 3) : (0 : StepTwoThreeAlg) i = 0 := by rfl
@[simp, grind =] theorem add_apply (x y : StepTwoThreeAlg) (i : Fin 3) :
    (x + y) i = x i + y i := by rfl
@[simp, grind =] theorem sub_apply (x y : StepTwoThreeAlg) (i : Fin 3) :
    (x - y) i = x i - y i := by rfl
@[simp, grind =] theorem neg_apply (x : StepTwoThreeAlg) (i : Fin 3) : (-x) i = -x i := by rfl
@[simp, grind =] theorem smul_apply (r : ℚ) (x : StepTwoThreeAlg) (i : Fin 3) :
    (r • x) i = r * x i := by rfl

/-- Explicit coordinate formulas for multiplication in `StepTwoThreeAlg`. -/
theorem mul_coords (x y : StepTwoThreeAlg) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = x 0 * y 0 + x 0 * y 1 :=
  ⟨rfl, rfl, rfl⟩

instance instNonUnitalRing : NonUnitalRing StepTwoThreeAlg where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring
  right_distrib _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring
  mul_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]

instance instIsScalarTower : IsScalarTower ℚ StepTwoThreeAlg StepTwoThreeAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring⟩
instance instSMulCommClass : SMulCommClass ℚ StepTwoThreeAlg StepTwoThreeAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring⟩

instance instIsNALAlgebra : IsNALAlgebra StepTwoThreeAlg where
  nearly_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_comm_mul _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]

private def equivFun : StepTwoThreeAlg ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

instance instModuleFree : Module.Free ℚ StepTwoThreeAlg := Module.Free.of_equiv equivFun.symm
instance instModuleFinite : Module.Finite ℚ StepTwoThreeAlg := Module.Finite.equiv equivFun.symm

/-- Standard basis vector `e_k` in `StepTwoThreeAlg`. -/
def basis (k : Fin 3) : StepTwoThreeAlg := fun i ↦ if i = k then 1 else 0
@[simp, grind =] theorem basis_apply (k i : Fin 3) :
    basis k i = if i = k then 1 else 0 := by rfl

/-- Standard dual coordinate functional `e_k^*` on `StepTwoThreeAlg`. -/
def coord (k : Fin 3) : Module.Dual ℚ StepTwoThreeAlg where
  toFun x := x k; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem coord_apply (k : Fin 3) (x : StepTwoThreeAlg) :
    coord k x = x k := by rfl

end StepTwoThreeAlg

/-- Skew-symmetric tensor `r = e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `StepTwoThreeAlg`. -/
def stepTwoThree_r01 : StepTwoThreeAlg ⊗[ℚ] StepTwoThreeAlg :=
  StepTwoThreeAlg.basis 0 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 1 -
    StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 0

theorem stepTwoThree_r01_def :
    stepTwoThree_r01 =
      StepTwoThreeAlg.basis 0 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 1 -
        StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 0 := by rfl

theorem stepTwoThree_r01_skew :
    stepTwoThree_r01 + TensorProduct.comm ℚ StepTwoThreeAlg StepTwoThreeAlg stepTwoThree_r01 = 0 :=
  tmul_sub_skew _ _

/-- **Proposition 7.21 Condition `(1)` Erratum** (`main.tex:2125–2127, 2204–2209`, `L_x^*` vs
`R_x^*`): on the `3`-dimensional nilpotent `NAL`-algebra `StepTwoThreeAlg` with
`stepTwoThree_r01`, `coboundaryComul stepTwoThree_r01` forms an `LR`-coalgebra and satisfies
the repaired Condition `(1)` (`R_x^*`), yet the printed Condition `(1)` (`L_x^*`) fails at
`x = e₀`, `f₁ = coord 1`, `f₂ = coord 2`, `f₃ = coord 2` (`-1 ≠ 0`). -/
theorem erratum_prop721_cond1_printed_Lstar_false :
    IsNALAlgebra StepTwoThreeAlg ∧
      stepTwoThree_r01 +
        TensorProduct.comm ℚ StepTwoThreeAlg StepTwoThreeAlg stepTwoThree_r01 = 0 ∧
      IsLCoalgebra (coboundaryComul stepTwoThree_r01) ∧
      IsRCoalgebra (coboundaryComul stepTwoThree_r01) ∧
      IsLRCoalgebra (coboundaryComul stepTwoThree_r01) ∧
      (∀ (x : StepTwoThreeAlg) (f₁ f₂ f₃ : Module.Dual ℚ StepTwoThreeAlg),
        let f : Fin 2 → Module.Dual ℚ StepTwoThreeAlg := fun i ↦ if i = 0 then f₁ else f₂
        ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
          (f (σ 0) (rTensorToLinear stepTwoThree_r01
              (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))) *
                rTensorToLinear stepTwoThree_r01 f₃) +
            dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))
              (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 (f (σ 0))) +
            f₃ (rTensorToLinear stepTwoThree_r01 (f (σ 0)) *
              rTensorToLinear stepTwoThree_r01
                (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))))) = 0) ∧
      ¬ (∀ (x : StepTwoThreeAlg) (f₁ f₂ f₃ : Module.Dual ℚ StepTwoThreeAlg),
        let f : Fin 2 → Module.Dual ℚ StepTwoThreeAlg := fun i ↦ if i = 0 then f₁ else f₂
        ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
          (f (σ 0) (rTensorToLinear stepTwoThree_r01
              (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))) *
                rTensorToLinear stepTwoThree_r01 f₃) +
            dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))
              (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 (f (σ 0))) +
            f₃ (rTensorToLinear stepTwoThree_r01 (f (σ 0)) *
              rTensorToLinear stepTwoThree_r01
                (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))))) = 0) := by
  have hm : ∀ a b : StepTwoThreeAlg,
      a * b = (a 0 * b 0 + a 0 * b 1) • StepTwoThreeAlg.basis 2 := fun a b ↦ by
    funext i; fin_cases i <;>
      simp [-StepTwoThreeAlg.mul_apply, StepTwoThreeAlg.mul_coords, StepTwoThreeAlg.basis_apply]
  have hm2 : ∀ a : StepTwoThreeAlg,
      a * StepTwoThreeAlg.basis 2 = 0 ∧ StepTwoThreeAlg.basis 2 * a = 0 := fun a ↦
    ⟨funext fun i ↦ by fin_cases i <;> simp [-StepTwoThreeAlg.mul_apply,
        StepTwoThreeAlg.mul_coords, StepTwoThreeAlg.basis_apply],
      funext fun i ↦ by fin_cases i <;> simp [-StepTwoThreeAlg.mul_apply,
        StepTwoThreeAlg.mul_coords, StepTwoThreeAlg.basis_apply]⟩
  have hΔ : ∀ x : StepTwoThreeAlg, coboundaryComul stepTwoThree_r01 x =
      x 0 • (StepTwoThreeAlg.basis 2 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 1 -
          StepTwoThreeAlg.basis 2 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 0 +
          StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 2) +
        x 1 • (StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 2) := fun x ↦ by
    have hx0 : x * StepTwoThreeAlg.basis 0 = x 0 • StepTwoThreeAlg.basis 2 := by
      rw [hm]; simp [StepTwoThreeAlg.basis_apply]
    have hx1 : x * StepTwoThreeAlg.basis 1 = x 0 • StepTwoThreeAlg.basis 2 := by
      rw [hm]; simp [StepTwoThreeAlg.basis_apply]
    have h0x : StepTwoThreeAlg.basis 0 * x = (x 0 + x 1) • StepTwoThreeAlg.basis 2 := by
      rw [hm]; simp [StepTwoThreeAlg.basis_apply]
    have h1x : StepTwoThreeAlg.basis 1 * x = 0 := by
      rw [hm]; simp [StepTwoThreeAlg.basis_apply]
    rw [stepTwoThree_r01_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul, hx0, hx1, h0x, h1x]
    simp only [TensorProduct.tmul_zero, sub_zero, add_smul, TensorProduct.tmul_add,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    module
  have hΔ0 : coboundaryComul stepTwoThree_r01 (StepTwoThreeAlg.basis 0) =
      StepTwoThreeAlg.basis 2 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 1 -
        StepTwoThreeAlg.basis 2 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 0 +
        StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 2 := by
    rw [hΔ]; simp [StepTwoThreeAlg.basis_apply]
  have hΔ1 : coboundaryComul stepTwoThree_r01 (StepTwoThreeAlg.basis 1) =
      StepTwoThreeAlg.basis 1 ⊗ₜ[ℚ] StepTwoThreeAlg.basis 2 := by
    rw [hΔ]; simp [StepTwoThreeAlg.basis_apply]
  have hΔ2 : coboundaryComul stepTwoThree_r01 (StepTwoThreeAlg.basis 2) = 0 := by
    rw [hΔ]; simp [StepTwoThreeAlg.basis_apply]
  have hL : IsLCoalgebra (coboundaryComul stepTwoThree_r01) := by
    rw [isLCoalgebra_iff]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hΔ x]
    simp only [map_add, map_sub, map_smul, LinearMap.lTensor_tmul, hΔ0, hΔ1, hΔ2,
      TensorProduct.tmul_zero, TensorProduct.tmul_add, TensorProduct.tmul_sub, add_zero,
      smul_zero, TensorProduct.leftComm_tmul]
    module
  have hR : IsRCoalgebra (coboundaryComul stepTwoThree_r01) := by
    rw [isRCoalgebra_iff]; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [hΔ x]
    simp only [map_add, map_sub, map_smul, LinearMap.rTensor_tmul, hΔ1, hΔ2,
      TensorProduct.zero_tmul, sub_self, zero_add, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul]
  have hR_eval (g : Module.Dual ℚ StepTwoThreeAlg) :
      rTensorToLinear stepTwoThree_r01 g =
        g (StepTwoThreeAlg.basis 0) • StepTwoThreeAlg.basis 1 -
          g (StepTwoThreeAlg.basis 1) • StepTwoThreeAlg.basis 0 := by
    rw [stepTwoThree_r01_def, rTensorToLinear_sub, LinearMap.sub_apply, rTensorToLinear_tmul,
      rTensorToLinear_tmul]
  have hperm_pair (F : Equiv.Perm (Fin 2) → ℚ) :
      ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) • F σ = F 1 - F (Equiv.swap 0 1) := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      rcases hfin2 (σ 0) with h0 | h0
      · left; ext i; fin_cases i
        · simp [h0]
        · have h1ne : σ 1 ≠ 0 := by
            simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          rcases hfin2 (σ 1) with h1 | h1
          · exact absurd h1 h1ne
          · simp [h1]
      · right; ext i; fin_cases i
        · simp [h0]
        · have h1ne : σ 1 ≠ 1 := by
            simpa [h0] using σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
          rcases hfin2 (σ 1) with h1 | h1
          · simp [h1]
          · exact absurd h1 h1ne
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
      intro h; have h0 := congrArg (fun σ ↦ σ 0) h; simp at h0
    rw [huniv, Finset.sum_pair hne, Equiv.Perm.sign_one, Units.val_one, one_zsmul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Units.val_one,
      neg_one_zsmul, sub_eq_add_neg]
  have hrep1 : ∀ (x : StepTwoThreeAlg) (f₁ f₂ f₃ : Module.Dual ℚ StepTwoThreeAlg),
      let f : Fin 2 → Module.Dual ℚ StepTwoThreeAlg := fun i ↦ if i = 0 then f₁ else f₂
      ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
        (f (σ 0) (rTensorToLinear stepTwoThree_r01
            (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))) *
              rTensorToLinear stepTwoThree_r01 f₃) +
          dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))
            (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 (f (σ 0))) +
          f₃ (rTensorToLinear stepTwoThree_r01 (f (σ 0)) *
            rTensorToLinear stepTwoThree_r01
              (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x (f (σ 1))))) = 0 := by
    intro x f₁ f₂ f₃ f
    rw [hperm_pair]
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, f,
      ↓reduceIte, Fin.isValue, Fin.reduceEq]
    have hterm (u v : Module.Dual ℚ StepTwoThreeAlg) :
        u (rTensorToLinear stepTwoThree_r01
            (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x v) *
              rTensorToLinear stepTwoThree_r01 f₃) +
          dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x v
            (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 u) +
          f₃ (rTensorToLinear stepTwoThree_r01 u *
            rTensorToLinear stepTwoThree_r01
              (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x v)) =
        -(x 0 * (f₃ (StepTwoThreeAlg.basis 0) - f₃ (StepTwoThreeAlg.basis 1)) *
          u (StepTwoThreeAlg.basis 2) * v (StepTwoThreeAlg.basis 2)) := by
      have hRxv : rTensorToLinear stepTwoThree_r01
          (dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x v) =
          (x 0 * v (StepTwoThreeAlg.basis 2)) •
            (StepTwoThreeAlg.basis 1 - StepTwoThreeAlg.basis 0) := by
        rw [hR_eval]
        simp only [dualRightMap_apply, LinearMap.mul_apply', hm, map_smul, smul_eq_mul,
          StepTwoThreeAlg.basis_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_one, mul_zero,
          add_zero]
        module
      have hRxv_prod1 :
          (StepTwoThreeAlg.basis 1 - StepTwoThreeAlg.basis 0) *
            rTensorToLinear stepTwoThree_r01 f₃ =
          -(f₃ (StepTwoThreeAlg.basis 0) - f₃ (StepTwoThreeAlg.basis 1)) •
            StepTwoThreeAlg.basis 2 := by
        rw [hR_eval, hm]; simp [StepTwoThreeAlg.basis_apply]; ring_nf
      have hRxv_prod2 :
          rTensorToLinear stepTwoThree_r01 u *
            (StepTwoThreeAlg.basis 1 - StepTwoThreeAlg.basis 0) = 0 := by
        rw [hR_eval, hm]; simp [StepTwoThreeAlg.basis_apply]
      have hRxv_dual :
          dualRightMap (LinearMap.mul ℚ StepTwoThreeAlg) x v
            (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 u) = 0 := by
        rw [dualRightMap_apply, LinearMap.mul_apply', hm (rTensorToLinear _ f₃),
          mul_smul_comm, (hm2 x).1, smul_zero, map_zero]
      rw [hRxv, smul_mul_assoc, hRxv_prod1, hRxv_dual, mul_smul_comm, hRxv_prod2, smul_zero,
        map_zero, add_zero, add_zero, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hterm f₁ f₂, hterm f₂ f₁]; ring
  have hnot_pr1 : ¬ (∀ (x : StepTwoThreeAlg) (f₁ f₂ f₃ : Module.Dual ℚ StepTwoThreeAlg),
      let f : Fin 2 → Module.Dual ℚ StepTwoThreeAlg := fun i ↦ if i = 0 then f₁ else f₂
      ∑ σ : Equiv.Perm (Fin 2), (Equiv.Perm.sign σ : ℤ) •
        (f (σ 0) (rTensorToLinear stepTwoThree_r01
            (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))) *
              rTensorToLinear stepTwoThree_r01 f₃) +
          dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))
            (rTensorToLinear stepTwoThree_r01 f₃ * rTensorToLinear stepTwoThree_r01 (f (σ 0))) +
          f₃ (rTensorToLinear stepTwoThree_r01 (f (σ 0)) *
            rTensorToLinear stepTwoThree_r01
              (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip x (f (σ 1))))) = 0) := by
    intro hp
    have hspec := hp (StepTwoThreeAlg.basis 0) (StepTwoThreeAlg.coord 1)
      (StepTwoThreeAlg.coord 2) (StepTwoThreeAlg.coord 2)
    dsimp only at hspec
    rw [hperm_pair] at hspec
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ↓reduceIte, Fin.isValue, Fin.reduceEq] at hspec
    have hL2 : rTensorToLinear stepTwoThree_r01
        (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip (StepTwoThreeAlg.basis 0)
          (StepTwoThreeAlg.coord 2)) = StepTwoThreeAlg.basis 1 := by
      rw [hR_eval]
      simp [dualLeftMap_apply, hm, StepTwoThreeAlg.basis_apply]
    have hL1 : rTensorToLinear stepTwoThree_r01
        (dualLeftMap (LinearMap.mul ℚ StepTwoThreeAlg).flip (StepTwoThreeAlg.basis 0)
          (StepTwoThreeAlg.coord 1)) = 0 := by
      rw [hR_eval]
      simp [dualLeftMap_apply, hm, StepTwoThreeAlg.basis_apply]
    have hRf1 : rTensorToLinear stepTwoThree_r01 (StepTwoThreeAlg.coord 1) =
        -StepTwoThreeAlg.basis 0 := by
      rw [hR_eval]; simp [StepTwoThreeAlg.basis_apply]
    have hRf2 : rTensorToLinear stepTwoThree_r01 (StepTwoThreeAlg.coord 2) = 0 := by
      rw [hR_eval]; simp [StepTwoThreeAlg.basis_apply]
    rw [hL2, hL1, hRf1, hRf2] at hspec
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hspec
    have h01 : -StepTwoThreeAlg.basis 0 * StepTwoThreeAlg.basis 1 =
        -StepTwoThreeAlg.basis 2 := by
      rw [neg_mul, hm]; simp [StepTwoThreeAlg.basis_apply]
    rw [h01, map_neg, StepTwoThreeAlg.coord_apply, StepTwoThreeAlg.basis_apply] at hspec
    norm_num at hspec
  exact ⟨inferInstance, stepTwoThree_r01_skew, hL, hR,
    (isLRCoalgebra_iff _).mpr ⟨hL, hR⟩, hrep1, hnot_pr1⟩

/-! ### 2. Proposition 7.21 Condition `(4)` (`-` vs `+`): `NonAssocNAL` with `r₀₅` -/

/-- Skew-symmetric tensor `r₀₅ = e₀ ⊗ₜ e₅ - e₅ ⊗ₜ e₀` on `NonAssocNAL`. -/
def nonAssocNAL_r05 : NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 5 - NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 0

theorem nonAssocNAL_r05_def :
    nonAssocNAL_r05 =
      NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 5 -
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 0 := by rfl

theorem nonAssocNAL_r05_skew :
    nonAssocNAL_r05 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r05 = 0 :=
  tmul_sub_skew _ _

/-- **Proposition 7.21 Condition `(4)` Erratum** (`main.tex:2139`, `-` vs `+`): on `NonAssocNAL`
with `nonAssocNAL_r05`, `IsLRYBESolution`, `IsNearlyCoassociative`, `IsLRCoalgebra`, repaired
Conditions `(1)`, `(2)`, `(3)`, `(5)`, `(6)`, and the printed Condition `(4)` (`-`) all hold, yet
the repaired Condition `(4)` (`+`) fails at `x = y = e₁`, `f₁ = f₂ = coord 5` (`2 ≠ 0`), so
`coboundaryComul nonAssocNAL_r05` is not a nearly associative bialgebra. -/
theorem erratum_prop721_cond4_printed_minus_false :
    IsNALAlgebra NonAssocNAL ∧
      nonAssocNAL_r05 + TensorProduct.comm ℚ NonAssocNAL NonAssocNAL nonAssocNAL_r05 = 0 ∧
      IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r05 ∧
      IsNearlyCoassociative (coboundaryComul nonAssocNAL_r05) ∧
      IsLRCoalgebra (coboundaryComul nonAssocNAL_r05) ∧
      (∀ x y : NonAssocNAL, (TensorProduct.map (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ y) -
        TensorProduct.map (LinearMap.mulRight ℚ x) (LinearMap.mulLeft ℚ y))
          nonAssocNAL_r05 = 0) ∧
      (∀ x y : NonAssocNAL, (TensorProduct.map (LinearMap.mulLeft ℚ y) (LinearMap.mulLeft ℚ x) -
        TensorProduct.map (LinearMap.mulRight ℚ y) (LinearMap.mulRight ℚ x))
          nonAssocNAL_r05 = 0) ∧
      (∀ x y : NonAssocNAL, (LinearMap.id - (TensorProduct.comm ℚ NonAssocNAL NonAssocNAL
        ).toLinearMap : NonAssocNAL ⊗[ℚ] NonAssocNAL →ₗ[ℚ] NonAssocNAL ⊗[ℚ] NonAssocNAL)
          ((adLinear ℚ (x * y)).rTensor NonAssocNAL nonAssocNAL_r05) = 0) ∧
      (∀ (x y : NonAssocNAL) (f₁ f₂ : Module.Dual ℚ NonAssocNAL),
        f₁ (rTensorToLinear nonAssocNAL_r05
            (dualAdLinear ℚ y (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x f₂))) -
          f₂ (rTensorToLinear nonAssocNAL_r05
            (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x (dualAdLinear ℚ y f₁))) = 0) ∧
      ¬ (∀ (x y : NonAssocNAL) (f₁ f₂ : Module.Dual ℚ NonAssocNAL),
        f₁ (rTensorToLinear nonAssocNAL_r05
            (dualAdLinear ℚ y (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x f₂))) +
          f₂ (rTensorToLinear nonAssocNAL_r05
            (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x (dualAdLinear ℚ y f₁))) = 0) ∧
      ¬ IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r05) := by
  have hm5 : ∀ x : NonAssocNAL,
      x * NonAssocNAL.basis 5 = 0 ∧ NonAssocNAL.basis 5 * x = 0 := fun x ↦
    ⟨funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply],
      funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]⟩
  have hm0 : ∀ x : NonAssocNAL,
      x * NonAssocNAL.basis 0 = x 1 • NonAssocNAL.basis 3 + x 4 • NonAssocNAL.basis 5 ∧
      NonAssocNAL.basis 0 * x = x 1 • NonAssocNAL.basis 2 + x 4 • NonAssocNAL.basis 5 := fun x ↦
    ⟨funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply],
      funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]⟩
  have hm2 : ∀ x : NonAssocNAL,
      x * NonAssocNAL.basis 2 = x 1 • NonAssocNAL.basis 5 ∧
      NonAssocNAL.basis 2 * x = (2 * x 1) • NonAssocNAL.basis 5 := fun x ↦
    ⟨funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply],
      funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]⟩
  have hm3 : ∀ x : NonAssocNAL,
      x * NonAssocNAL.basis 3 = (2 * x 1) • NonAssocNAL.basis 5 ∧
      NonAssocNAL.basis 3 * x = x 1 • NonAssocNAL.basis 5 := fun x ↦
    ⟨funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply],
      funext fun i ↦ by fin_cases i <;>
        simp [-NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]⟩
  have hm00 : NonAssocNAL.basis 0 * NonAssocNAL.basis 0 = 0 := by
    rw [(hm0 _).1]; simp [NonAssocNAL.basis_apply]
  have hlrybe : IsLRYBESolution ℚ NonAssocNAL nonAssocNAL_r05 := by
    rw [isLRYBESolution_iff, lrYBETensor_def, nonAssocNAL_r05_def]
    simp only [map_sub, LinearMap.sub_apply, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
      hm00, (hm5 _).1, (hm5 _).2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self]
  have hΔ : ∀ x : NonAssocNAL, coboundaryComul nonAssocNAL_r05 x =
      (x * NonAssocNAL.basis 0) ⊗ₜ[ℚ] NonAssocNAL.basis 5 +
        NonAssocNAL.basis 5 ⊗ₜ[ℚ] (NonAssocNAL.basis 0 * x) := fun x ↦ by
    rw [nonAssocNAL_r05_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul, (hm5 x).1, (hm5 x).2, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      sub_zero, zero_sub, sub_neg_eq_add]
  have hΔ2 : coboundaryComul nonAssocNAL_r05 (NonAssocNAL.basis 2) = 0 := by
    rw [hΔ, (hm0 _).1, (hm0 _).2]; simp [NonAssocNAL.basis_apply]
  have hΔ3 : coboundaryComul nonAssocNAL_r05 (NonAssocNAL.basis 3) = 0 := by
    rw [hΔ, (hm0 _).1, (hm0 _).2]; simp [NonAssocNAL.basis_apply]
  have hΔ5 : coboundaryComul nonAssocNAL_r05 (NonAssocNAL.basis 5) = 0 := by
    rw [hΔ, (hm5 _).1, (hm5 _).2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hiter_r :
      (coboundaryComul nonAssocNAL_r05).rTensor NonAssocNAL ∘ₗ coboundaryComul nonAssocNAL_r05 =
        0 := by
    ext x; rw [LinearMap.comp_apply, hΔ x, (hm0 x).1, (hm0 x).2]
    simp [map_add, map_smul, LinearMap.rTensor_tmul, hΔ3, hΔ5]
  have hiter_l :
      (coboundaryComul nonAssocNAL_r05).lTensor NonAssocNAL ∘ₗ coboundaryComul nonAssocNAL_r05 =
        0 := by
    ext x; rw [LinearMap.comp_apply, hΔ x, (hm0 x).1, (hm0 x).2]
    simp [map_add, map_smul, LinearMap.lTensor_tmul, hΔ2, hΔ5]
  have hnc : IsNearlyCoassociative (coboundaryComul nonAssocNAL_r05) := by
    rw [isNearlyCoassociative_iff, hiter_r, hiter_l, LinearMap.comp_zero, LinearMap.comp_zero]
  have hlr : IsLRCoalgebra (coboundaryComul nonAssocNAL_r05) := by
    rw [isLRCoalgebra_iff, isLCoalgebra_iff, isRCoalgebra_iff, hiter_l, hiter_r,
      LinearMap.comp_zero, LinearMap.comp_zero]
    exact ⟨rfl, rfl⟩
  have hc3 : ∀ x y : NonAssocNAL,
      (TensorProduct.map (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ y) -
        TensorProduct.map (LinearMap.mulRight ℚ x) (LinearMap.mulLeft ℚ y))
          nonAssocNAL_r05 = 0 := fun x y ↦ by
    rw [nonAssocNAL_r05_def, LinearMap.sub_apply, map_sub, map_sub,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul]
    simp [(hm5 y).1, (hm5 y).2, (hm5 x).1, (hm5 x).2]
  have hc5 : ∀ x y : NonAssocNAL,
      (TensorProduct.map (LinearMap.mulLeft ℚ y) (LinearMap.mulLeft ℚ x) -
        TensorProduct.map (LinearMap.mulRight ℚ y) (LinearMap.mulRight ℚ x))
          nonAssocNAL_r05 = 0 := fun x y ↦ by
    rw [nonAssocNAL_r05_def, LinearMap.sub_apply, map_sub, map_sub,
      TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul]
    simp [(hm5 x).1, (hm5 x).2, (hm5 y).1, (hm5 y).2]
  have hc6 : ∀ x y : NonAssocNAL,
      (LinearMap.id - (TensorProduct.comm ℚ NonAssocNAL NonAssocNAL).toLinearMap :
          NonAssocNAL ⊗[ℚ] NonAssocNAL →ₗ[ℚ] NonAssocNAL ⊗[ℚ] NonAssocNAL)
        ((adLinear ℚ (x * y)).rTensor NonAssocNAL nonAssocNAL_r05) = 0 := fun x y ↦ by
    have had0 : adLinear ℚ (x * y) (NonAssocNAL.basis 0) = 0 := by
      have h0 : (x * y) 1 = 0 := rfl
      rw [adLinear_apply, (hm0 _).1, (hm0 _).2]
      simp only [h0, zero_smul, zero_add, sub_self]
    have had5 : adLinear ℚ (x * y) (NonAssocNAL.basis 5) = 0 := by
      rw [adLinear_apply, (hm5 _).1, (hm5 _).2, sub_self]
    rw [nonAssocNAL_r05_def, map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      had0, had5]
    simp
  have hpr4 : ∀ (x y : NonAssocNAL) (f₁ f₂ : Module.Dual ℚ NonAssocNAL),
      f₁ (rTensorToLinear nonAssocNAL_r05
          (dualAdLinear ℚ y (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x f₂))) -
        f₂ (rTensorToLinear nonAssocNAL_r05
          (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x (dualAdLinear ℚ y f₁))) = 0 := by
    intro x y f₁ f₂
    have ht1 : rTensorToLinear nonAssocNAL_r05
        (dualAdLinear ℚ y (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x f₂)) =
        (x 1 * y 1 * f₂ (NonAssocNAL.basis 5)) • NonAssocNAL.basis 5 := by
      rw [nonAssocNAL_r05_def, rTensorToLinear_sub, LinearMap.sub_apply, rTensorToLinear_tmul,
        rTensorToLinear_tmul]
      simp only [dualAdLinear_apply, dualLeftMap_apply, LinearMap.flip_apply,
        LinearMap.mul_apply', (hm5 y).1, (hm5 y).2, sub_self, map_zero, zero_smul,
        sub_zero, (hm0 y).1, (hm0 y).2]
      have hmul : (y 1 • NonAssocNAL.basis 2 + y 4 • NonAssocNAL.basis 5 -
          (y 1 • NonAssocNAL.basis 3 + y 4 • NonAssocNAL.basis 5)) * x =
          (x 1 * y 1) • NonAssocNAL.basis 5 := by
        have hsub : y 1 • NonAssocNAL.basis 2 + y 4 • NonAssocNAL.basis 5 -
            (y 1 • NonAssocNAL.basis 3 + y 4 • NonAssocNAL.basis 5) =
            y 1 • (NonAssocNAL.basis 2 - NonAssocNAL.basis 3) := by module
        rw [hsub, smul_mul_assoc, sub_mul, (hm2 x).2, (hm3 x).2, ← sub_smul, smul_smul]
        congr 1; ring
      rw [hmul, map_smul, smul_eq_mul]
    have ht2 : rTensorToLinear nonAssocNAL_r05
        (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x (dualAdLinear ℚ y f₁)) =
        (x 1 * y 1 * f₁ (NonAssocNAL.basis 5)) • NonAssocNAL.basis 5 := by
      rw [nonAssocNAL_r05_def, rTensorToLinear_sub, LinearMap.sub_apply, rTensorToLinear_tmul,
        rTensorToLinear_tmul]
      simp only [dualLeftMap_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        dualAdLinear_apply, (hm5 x).2, (hm5 y).1, (hm5 y).2, sub_self, map_zero, zero_smul,
        sub_zero, (hm0 x).2, map_add, map_smul]
      have hsub2 : NonAssocNAL.basis 2 * y - y * NonAssocNAL.basis 2 =
          y 1 • NonAssocNAL.basis 5 := by
        rw [(hm2 y).2, (hm2 y).1, ← sub_smul]
        congr 1; ring
      rw [hsub2]
      simp only [map_smul, smul_eq_mul]
      congr 1; ring
    rw [ht1, ht2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hnot_rep4 : ¬ (∀ (x y : NonAssocNAL) (f₁ f₂ : Module.Dual ℚ NonAssocNAL),
      f₁ (rTensorToLinear nonAssocNAL_r05
          (dualAdLinear ℚ y (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x f₂))) +
        f₂ (rTensorToLinear nonAssocNAL_r05
          (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip x (dualAdLinear ℚ y f₁))) = 0) := by
    intro h4
    have hsp := h4 (NonAssocNAL.basis 1) (NonAssocNAL.basis 1)
      (NonAssocNAL.coord 5) (NonAssocNAL.coord 5)
    have ht1 : rTensorToLinear nonAssocNAL_r05
        (dualAdLinear ℚ (NonAssocNAL.basis 1)
          (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip (NonAssocNAL.basis 1)
            (NonAssocNAL.coord 5))) = NonAssocNAL.basis 5 := by
      rw [nonAssocNAL_r05_def, rTensorToLinear_sub, LinearMap.sub_apply, rTensorToLinear_tmul,
        rTensorToLinear_tmul]
      simp [dualAdLinear_apply, dualLeftMap_apply, (hm5 _).2,
        -NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]
      norm_num
    have ht2 : rTensorToLinear nonAssocNAL_r05
        (dualLeftMap (LinearMap.mul ℚ NonAssocNAL).flip (NonAssocNAL.basis 1)
          (dualAdLinear ℚ (NonAssocNAL.basis 1) (NonAssocNAL.coord 5))) =
        NonAssocNAL.basis 5 := by
      rw [nonAssocNAL_r05_def, rTensorToLinear_sub, LinearMap.sub_apply, rTensorToLinear_tmul,
        rTensorToLinear_tmul]
      simp [dualAdLinear_apply, dualLeftMap_apply, (hm5 _).2,
        -NonAssocNAL.mul_apply, NonAssocNAL.mul_coords, NonAssocNAL.basis_apply]
      norm_num
    rw [ht1, ht2, NonAssocNAL.coord_apply, NonAssocNAL.basis_apply] at hsp
    norm_num at hsp
  have hnot_bi : ¬ IsNearlyAssociativeBialgebra (coboundaryComul nonAssocNAL_r05) := by
    intro hb
    have h4 := ((isNearlyAssociativeBialgebra_coboundaryComul_iff_rTensorToLinear
      nonAssocNAL_r05_skew).mp hb).2.2.2.1
    exact hnot_rep4 h4
  exact ⟨inferInstance, nonAssocNAL_r05_skew, hlrybe, hnc, hlr, hc3, hc5, hc6, hpr4,
    hnot_rep4, hnot_bi⟩

end Papers.arxiv_2409_00390

end
