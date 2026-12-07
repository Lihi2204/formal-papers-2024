module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabete Barreiro, Saïd Benayadi, Carla
   Rizzo, "Bialgebra theory for nearly associative algebras and LR-algebras: Equivalence,
   characterization, and LR-Yang-Baxter equation", arXiv:2409.00390v2,
   https://arxiv.org/abs/2409.00390v2, DOI: https://doi.org/10.1016/j.laa.2025.02.017. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_00390.OperatorForm
public import Papers.arxiv_2409_00390.NALAlgebras

/-!
# Section 7 Source Discrepancy Counterexamples

Compiling counterexamples on genuine carriers under standard Lean axioms for the first two
Section 7 source discrepancies in E. Barreiro, S. Benayadi, and C. Rizzo (`arXiv:2409.00390v2`,
`main.tex`). For the Proposition 7.21 operator-form errata
(Conditions `(1)` and `(4)`), see `Papers/arxiv_2409_00390/OperatorFormErrata.lean`.

1. **Proposition 7.1 (`main.tex:1625`), inherited in Theorem 7.10(2) (`1863`), Corollary 7.17(1)
   (`2031`), and Proposition 7.21(2) (`2130`)**: `CommCubeAlg` (`ℚ[x]_+ / (x⁴)`) is a
   commutative associative `NAL`-algebra with skew-symmetric `commCube_r01` satisfying
   `PrintedCoboundaryNearlyCoassoc commCube_r01` (using `ξ`) and printed Proposition 7.21(2),
   while failing `IsNearlyCoassociative (coboundaryComul commCube_r01)` (`ξ⁻¹`)
   (`erratum_prop71_printed_nearlyCoassoc_false`).
2. **Corollary 7.16 (`main.tex:2021`)**: `M6bAlg` is a `6`-dimensional nearly associative
   (non-`L`) algebra with skew-symmetric `LRYBE` solution `m6b_r12` whose coboundary
   comultiplication fails `IsLCoalgebra`, `IsRCoalgebra`, and `IsLRCoalgebra`
   (`erratum_cor716_missing_nal_false`).
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

section Helpers

private lemma tmul_sub_skew {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] (a b : A) :
    (a ⊗ₜ[R] b - b ⊗ₜ[R] a) + TensorProduct.comm R A A (a ⊗ₜ[R] b - b ⊗ₜ[R] a) = 0 := by
  simp only [map_sub, TensorProduct.comm_tmul]; abel

private def tripleDual {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A) (f ⊗ₜ[R] TensorProduct.dualDistrib R A A (g ⊗ₜ[R] h))

@[simp] private lemma tripleDual_tmul {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (f g h : Module.Dual R A) (x y z : A) :
    tripleDual f g h (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = f x * (g y * h z) := rfl

end Helpers

/-! ### 1. Proposition 7.1 & Proposition 7.21(2) (`ξ` vs `ξ⁻¹`): `CommCubeAlg` -/

/-- Three-dimensional commutative associative `NAL`-algebra `ℚ[x]_+ / (x⁴)` (`e₀² = e₁`,
`e₀ e₁ = e₁ e₀ = e₂`, other products `0`). -/
@[expose] def CommCubeAlg : Type := Fin 3 → ℚ

namespace CommCubeAlg

instance instAddCommGroup : AddCommGroup CommCubeAlg :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
instance instModule : Module ℚ CommCubeAlg := inferInstanceAs (Module ℚ (Fin 3 → ℚ))
instance instNontrivial : Nontrivial CommCubeAlg := inferInstanceAs (Nontrivial (Fin 3 → ℚ))

/-- Bilinear multiplication on `CommCubeAlg`. -/
@[expose] def mulOp (x y : CommCubeAlg) : CommCubeAlg
  | 0 => 0
  | 1 => x 0 * y 0
  | 2 => x 0 * y 1 + x 1 * y 0

instance instMul : Mul CommCubeAlg := ⟨mulOp⟩

@[simp, grind =] theorem mul_apply (x y : CommCubeAlg) (i : Fin 3) :
    (x * y) i = mulOp x y i := by rfl
@[simp, grind =] theorem zero_apply (i : Fin 3) : (0 : CommCubeAlg) i = 0 := by rfl
@[simp, grind =] theorem add_apply (x y : CommCubeAlg) (i : Fin 3) :
    (x + y) i = x i + y i := by rfl
@[simp, grind =] theorem sub_apply (x y : CommCubeAlg) (i : Fin 3) :
    (x - y) i = x i - y i := by rfl
@[simp, grind =] theorem neg_apply (x : CommCubeAlg) (i : Fin 3) : (-x) i = -x i := by rfl
@[simp, grind =] theorem smul_apply (r : ℚ) (x : CommCubeAlg) (i : Fin 3) :
    (r • x) i = r * x i := by rfl

/-- Explicit coordinate formulas for multiplication in `CommCubeAlg`. -/
theorem mul_coords (x y : CommCubeAlg) :
    (x * y) 0 = 0 ∧ (x * y) 1 = x 0 * y 0 ∧ (x * y) 2 = x 0 * y 1 + x 1 * y 0 :=
  ⟨rfl, rfl, rfl⟩

instance instNonUnitalCommRing : NonUnitalCommRing CommCubeAlg where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  mul_assoc _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring
  mul_comm _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

instance instIsScalarTower : IsScalarTower ℚ CommCubeAlg CommCubeAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩
instance instSMulCommClass : SMulCommClass ℚ CommCubeAlg CommCubeAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩

instance instIsNALAlgebra : IsNALAlgebra CommCubeAlg where
  nearly_assoc x y z := by rw [mul_assoc x y z, mul_comm x (y * z), mul_assoc]
  left_comm_mul x y z := by rw [← mul_assoc, mul_comm x y, mul_assoc]

private def equivFun : CommCubeAlg ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

instance instModuleFree : Module.Free ℚ CommCubeAlg := Module.Free.of_equiv equivFun.symm
instance instModuleFinite : Module.Finite ℚ CommCubeAlg := Module.Finite.equiv equivFun.symm

/-- Standard basis vector `e_k` in `CommCubeAlg`. -/
def basis (k : Fin 3) : CommCubeAlg := fun i ↦ if i = k then 1 else 0
@[simp, grind =] theorem basis_apply (k i : Fin 3) :
    basis k i = if i = k then 1 else 0 := by rfl

/-- Standard dual coordinate functional `e_k^*` on `CommCubeAlg`. -/
def coord (k : Fin 3) : Module.Dual ℚ CommCubeAlg where
  toFun x := x k; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem coord_apply (k : Fin 3) (x : CommCubeAlg) : coord k x = x k := by rfl

end CommCubeAlg

/-- Skew-symmetric tensor `r = e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `CommCubeAlg`. -/
def commCube_r01 : CommCubeAlg ⊗[ℚ] CommCubeAlg :=
  CommCubeAlg.basis 0 ⊗ₜ[ℚ] CommCubeAlg.basis 1 - CommCubeAlg.basis 1 ⊗ₜ[ℚ] CommCubeAlg.basis 0

theorem commCube_r01_def :
    commCube_r01 =
      CommCubeAlg.basis 0 ⊗ₜ[ℚ] CommCubeAlg.basis 1 -
        CommCubeAlg.basis 1 ⊗ₜ[ℚ] CommCubeAlg.basis 0 := by rfl

theorem commCube_r01_skew :
    commCube_r01 + TensorProduct.comm ℚ CommCubeAlg CommCubeAlg commCube_r01 = 0 :=
  tmul_sub_skew _ _

/-- **Proposition 7.1 & Proposition 7.21(2) Erratum** (`main.tex:1625, 2130`): on the commutative
associative `NAL`-algebra `CommCubeAlg` with skew-symmetric `commCube_r01`,
`PrintedCoboundaryNearlyCoassoc` (`ξ`), `UnrepairedNearlyCoassoc`, printed Proposition 7.21(2),
and Theorem 7.10 Conditions `(3)`–`(6)` all hold, yet `IsNearlyCoassociative` (`ξ⁻¹`) and
`IsNearlyAssociativeBialgebra` fail (`-2 ≠ 2` on `e₁ ⊗ₜ e₁ ⊗ₜ e₂` at `e₀`). -/
theorem erratum_prop71_printed_nearlyCoassoc_false :
    IsNALAlgebra CommCubeAlg ∧
      commCube_r01 + TensorProduct.comm ℚ CommCubeAlg CommCubeAlg commCube_r01 = 0 ∧
      PrintedCoboundaryNearlyCoassoc commCube_r01 ∧
      UnrepairedNearlyCoassoc (coboundaryComul commCube_r01) ∧
      (∀ (x : CommCubeAlg) (f₁ f₂ f₃ : Module.Dual ℚ CommCubeAlg),
        f₁ (adLinear ℚ x (rTensorToLinear commCube_r01 f₃) * rTensorToLinear commCube_r01 f₂) -
          f₁ (rTensorToLinear commCube_r01 (dualAdLinear ℚ x f₃) *
            rTensorToLinear commCube_r01 f₂) +
          f₂ (rTensorToLinear commCube_r01 f₁ * adLinear ℚ x (rTensorToLinear commCube_r01 f₃)) -
          f₂ (rTensorToLinear commCube_r01 f₁ *
            rTensorToLinear commCube_r01 (dualAdLinear ℚ x f₃)) = 0) ∧
      (∀ x y : CommCubeAlg, (TensorProduct.map (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ y) -
        TensorProduct.map (LinearMap.mulRight ℚ x) (LinearMap.mulLeft ℚ y)) commCube_r01 = 0) ∧
      (∀ x y : CommCubeAlg, ((adLinear ℚ y ∘ₗ LinearMap.mulRight ℚ x).rTensor CommCubeAlg -
        (LinearMap.mulRight ℚ x ∘ₗ adLinear ℚ y).lTensor CommCubeAlg) commCube_r01 = 0) ∧
      (∀ x y : CommCubeAlg, (TensorProduct.map (LinearMap.mulLeft ℚ y) (LinearMap.mulLeft ℚ x) -
        TensorProduct.map (LinearMap.mulRight ℚ y) (LinearMap.mulRight ℚ x)) commCube_r01 = 0) ∧
      (∀ x y : CommCubeAlg, (LinearMap.id - (TensorProduct.comm ℚ CommCubeAlg CommCubeAlg
        ).toLinearMap : CommCubeAlg ⊗[ℚ] CommCubeAlg →ₗ[ℚ] CommCubeAlg ⊗[ℚ] CommCubeAlg)
          ((adLinear ℚ (x * y)).rTensor CommCubeAlg commCube_r01) = 0) ∧
      ¬ IsNearlyCoassociative (coboundaryComul commCube_r01) ∧
      ¬ IsNearlyAssociativeBialgebra (coboundaryComul commCube_r01) := by
  have had0 : ∀ x : CommCubeAlg, adLinear ℚ x = 0 := fun x ↦ by
    ext y; simp [adLinear_apply, mul_comm x y]
  have hdad0 : ∀ x : CommCubeAlg, dualAdLinear ℚ x = 0 := fun x ↦ by
    ext f y; simp [dualAdLinear_apply, mul_comm y x]
  have hp71 : PrintedCoboundaryNearlyCoassoc commCube_r01 := by
    rw [printedCoboundaryNearlyCoassoc_iff]; intro x
    have hz1 : TensorProduct.map (LinearMap.mul' ℚ CommCubeAlg)
        (0 : CommCubeAlg ⊗[ℚ] CommCubeAlg →ₗ[ℚ] CommCubeAlg ⊗[ℚ] CommCubeAlg) = 0 :=
      TensorProduct.ext' fun _ _ ↦ by simp
    have hz2 : TensorProduct.map (LinearMap.mul' ℚ CommCubeAlg)
        (0 : CommCubeAlg →ₗ[ℚ] CommCubeAlg) = 0 :=
      TensorProduct.ext' fun _ _ ↦ by simp
    simp [had0 x, LinearMap.rTensor_zero, LinearMap.lTensor_zero, hz1, hz2]
  have hc3 : ∀ x y : CommCubeAlg,
      (TensorProduct.map (LinearMap.mulLeft ℚ x) (LinearMap.mulRight ℚ y) -
        TensorProduct.map (LinearMap.mulRight ℚ x) (LinearMap.mulLeft ℚ y)) commCube_r01 = 0 := by
    intro x y
    have hl : LinearMap.mulLeft ℚ x = LinearMap.mulRight ℚ x := LinearMap.ext fun z ↦ mul_comm x z
    have hr : LinearMap.mulLeft ℚ y = LinearMap.mulRight ℚ y := LinearMap.ext fun z ↦ mul_comm y z
    rw [hl, hr, sub_self, LinearMap.zero_apply]
  have hc5 : ∀ x y : CommCubeAlg,
      (TensorProduct.map (LinearMap.mulLeft ℚ y) (LinearMap.mulLeft ℚ x) -
        TensorProduct.map (LinearMap.mulRight ℚ y) (LinearMap.mulRight ℚ x)) commCube_r01 = 0 := by
    intro x y
    have hl : LinearMap.mulLeft ℚ y = LinearMap.mulRight ℚ y := LinearMap.ext fun z ↦ mul_comm y z
    have hr : LinearMap.mulLeft ℚ x = LinearMap.mulRight ℚ x := LinearMap.ext fun z ↦ mul_comm x z
    rw [hl, hr, sub_self, LinearMap.zero_apply]
  have hm00 : CommCubeAlg.basis 0 * CommCubeAlg.basis 0 = CommCubeAlg.basis 1 := by
    funext i; fin_cases i <;>
      simp [-CommCubeAlg.mul_apply, CommCubeAlg.mul_coords, CommCubeAlg.basis_apply]
  have hm01 : CommCubeAlg.basis 0 * CommCubeAlg.basis 1 = CommCubeAlg.basis 2 := by
    funext i; fin_cases i <;>
      simp [-CommCubeAlg.mul_apply, CommCubeAlg.mul_coords, CommCubeAlg.basis_apply]
  have hm10 : CommCubeAlg.basis 1 * CommCubeAlg.basis 0 = CommCubeAlg.basis 2 := by
    rw [mul_comm]; exact hm01
  have hm11 : CommCubeAlg.basis 1 * CommCubeAlg.basis 1 = 0 := by
    funext i; fin_cases i <;>
      simp [-CommCubeAlg.mul_apply, CommCubeAlg.mul_coords, CommCubeAlg.basis_apply]
  have hm2 : ∀ b : CommCubeAlg, b * CommCubeAlg.basis 2 = 0 ∧ CommCubeAlg.basis 2 * b = 0 :=
    fun b ↦ ⟨funext fun i ↦ by fin_cases i <;>
      simp [-CommCubeAlg.mul_apply, CommCubeAlg.mul_coords, CommCubeAlg.basis_apply],
      funext fun i ↦ by fin_cases i <;>
      simp [-CommCubeAlg.mul_apply, CommCubeAlg.mul_coords, CommCubeAlg.basis_apply]⟩
  have hΔ0 : coboundaryComul commCube_r01 (CommCubeAlg.basis 0) =
      (2 : ℚ) • (CommCubeAlg.basis 1 ⊗ₜ[ℚ] CommCubeAlg.basis 1) -
        CommCubeAlg.basis 0 ⊗ₜ[ℚ] CommCubeAlg.basis 2 -
        CommCubeAlg.basis 2 ⊗ₜ[ℚ] CommCubeAlg.basis 0 := by
    rw [commCube_r01_def, coboundaryComul_sub, LinearMap.sub_apply,
      coboundaryComul_tmul, coboundaryComul_tmul, hm00, hm10, hm01]
    module
  have hΔ1 : coboundaryComul commCube_r01 (CommCubeAlg.basis 1) =
      CommCubeAlg.basis 2 ⊗ₜ[ℚ] CommCubeAlg.basis 1 +
        CommCubeAlg.basis 1 ⊗ₜ[ℚ] CommCubeAlg.basis 2 := by
    rw [commCube_r01_def, coboundaryComul_sub, LinearMap.sub_apply,
      coboundaryComul_tmul, coboundaryComul_tmul, hm10, hm11, hm01,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero, zero_sub, sub_neg_eq_add]
  have hΔ2 : coboundaryComul commCube_r01 (CommCubeAlg.basis 2) = 0 := by
    rw [commCube_r01_def, coboundaryComul_sub, LinearMap.sub_apply,
      coboundaryComul_tmul, coboundaryComul_tmul, (hm2 _).1, (hm2 _).2, (hm2 _).1, (hm2 _).2]
    simp
  have hnot_nc : ¬ IsNearlyCoassociative (coboundaryComul commCube_r01) := by
    intro h
    have hx := LinearMap.congr_fun ((isNearlyCoassociative_iff _).mp h) (CommCubeAlg.basis 0)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx
    rw [hΔ0] at hx
    simp only [map_sub, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      hΔ0, hΔ1, hΔ2, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero,
      TensorProduct.add_tmul, TensorProduct.sub_tmul, TensorProduct.smul_tmul,
      TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_smul,
      TensorProduct.assoc_tmul, TensorProduct.cyclicPermRight_tmul] at hx
    have hv := congrArg
      (tripleDual (CommCubeAlg.coord 1) (CommCubeAlg.coord 1) (CommCubeAlg.coord 2)) hx
    simp [CommCubeAlg.basis_apply] at hv
    norm_num at hv
  have hnot_bi : ¬ IsNearlyAssociativeBialgebra (coboundaryComul commCube_r01) := fun hb ↦
    hnot_nc ((isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat _).mp
      hb).1.toIsNearlyCoassociative
  refine ⟨inferInstance, commCube_r01_skew, hp71,
    (printedCoboundaryNearlyCoassoc_iff_unrepaired commCube_r01_skew).mp hp71,
    fun x f₁ f₂ f₃ ↦ ?_, hc3, fun x y ↦ ?_, hc5, fun x y ↦ ?_, hnot_nc, hnot_bi⟩
  · simp [had0 x, hdad0 x]
  · simp [had0 y, LinearMap.rTensor_zero, LinearMap.lTensor_zero]
  · simp [had0 (x * y), LinearMap.rTensor_zero]

/-! ### 2. Corollary 7.16 (missing `IsNALAlgebra` / `IsLAlgebra` hypothesis): `M6bAlg` -/

/-- Six-dimensional nearly associative non-`L` algebra over `ℚ` (`e₀ e₁ = e₃`, `e₃ e₂ = e₄`,
`e₂ e₀ = e₅`, `e₁ e₅ = e₄`, all other products `0`). -/
@[expose] def M6bAlg : Type := Fin 6 → ℚ

namespace M6bAlg

instance instAddCommGroup : AddCommGroup M6bAlg := inferInstanceAs (AddCommGroup (Fin 6 → ℚ))
instance instModule : Module ℚ M6bAlg := inferInstanceAs (Module ℚ (Fin 6 → ℚ))
instance instNontrivial : Nontrivial M6bAlg := inferInstanceAs (Nontrivial (Fin 6 → ℚ))

/-- Bilinear multiplication on `M6bAlg`. -/
@[expose] def mulOp (x y : M6bAlg) : M6bAlg
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => x 0 * y 1
  | 4 => x 3 * y 2 + x 1 * y 5
  | 5 => x 2 * y 0

instance instMul : Mul M6bAlg := ⟨mulOp⟩

@[simp, grind =] theorem mul_apply (x y : M6bAlg) (i : Fin 6) : (x * y) i = mulOp x y i := by rfl
@[simp, grind =] theorem zero_apply (i : Fin 6) : (0 : M6bAlg) i = 0 := by rfl
@[simp, grind =] theorem add_apply (x y : M6bAlg) (i : Fin 6) :
    (x + y) i = x i + y i := by rfl
@[simp, grind =] theorem sub_apply (x y : M6bAlg) (i : Fin 6) :
    (x - y) i = x i - y i := by rfl
@[simp, grind =] theorem neg_apply (x : M6bAlg) (i : Fin 6) : (-x) i = -x i := by rfl
@[simp, grind =] theorem smul_apply (r : ℚ) (x : M6bAlg) (i : Fin 6) :
    (r • x) i = r * x i := by rfl

/-- Explicit coordinate formulas for multiplication in `M6bAlg`. -/
theorem mul_coords (x y : M6bAlg) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = 0 ∧ (x * y) 3 = x 0 * y 1 ∧
      (x * y) 4 = x 3 * y 2 + x 1 * y 5 ∧ (x * y) 5 = x 2 * y 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing M6bAlg where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring

instance instIsScalarTower : IsScalarTower ℚ M6bAlg M6bAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩
instance instSMulCommClass : SMulCommClass ℚ M6bAlg M6bAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩

instance instIsNearlyAssociative : IsNearlyAssociative M6bAlg where
  nearly_assoc _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring

/-- Standard basis vector `e_k` in `M6bAlg`. -/
def basis (k : Fin 6) : M6bAlg := fun i ↦ if i = k then 1 else 0
@[simp, grind =] theorem basis_apply (k i : Fin 6) : basis k i = if i = k then 1 else 0 := by rfl

/-- Standard dual coordinate functional `e_k^*` on `M6bAlg`. -/
def coord (k : Fin 6) : Module.Dual ℚ M6bAlg where
  toFun x := x k; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem coord_apply (k : Fin 6) (x : M6bAlg) : coord k x = x k := by rfl

end M6bAlg

/-- Skew-symmetric tensor `r = e₁ ⊗ₜ e₂ - e₂ ⊗ₜ e₁` on `M6bAlg`. -/
def m6b_r12 : M6bAlg ⊗[ℚ] M6bAlg :=
  M6bAlg.basis 1 ⊗ₜ[ℚ] M6bAlg.basis 2 - M6bAlg.basis 2 ⊗ₜ[ℚ] M6bAlg.basis 1

theorem m6b_r12_def :
    m6b_r12 = M6bAlg.basis 1 ⊗ₜ[ℚ] M6bAlg.basis 2 - M6bAlg.basis 2 ⊗ₜ[ℚ] M6bAlg.basis 1 := by rfl

theorem m6b_r12_skew : m6b_r12 + TensorProduct.comm ℚ M6bAlg M6bAlg m6b_r12 = 0 :=
  tmul_sub_skew _ _

/-- **Corollary 7.16 Erratum** (`main.tex:2021`, missing `IsNALAlgebra`/`IsLAlgebra` hypothesis):
on the nearly associative non-`L` algebra `M6bAlg`, `m6b_r12` is a skew-symmetric solution of the
`LRYBE`, yet `coboundaryComul m6b_r12` fails `IsLCoalgebra`, `IsRCoalgebra`, and `IsLRCoalgebra`.
-/
theorem erratum_cor716_missing_nal_false :
    IsNearlyAssociative M6bAlg ∧ ¬ IsLAlgebra M6bAlg ∧
      m6b_r12 + TensorProduct.comm ℚ M6bAlg M6bAlg m6b_r12 = 0 ∧
      IsLRYBESolution ℚ M6bAlg m6b_r12 ∧
      ¬ IsLCoalgebra (coboundaryComul m6b_r12) ∧
      ¬ IsRCoalgebra (coboundaryComul m6b_r12) ∧
      ¬ IsLRCoalgebra (coboundaryComul m6b_r12) := by
  have hnot_L : ¬ IsLAlgebra M6bAlg := by
    intro hl
    have he := ((NearlyAssociative.isLAlgebra_iff M6bAlg).mp hl)
      (M6bAlg.basis 1) (M6bAlg.basis 2) (M6bAlg.basis 0)
    have h4 := congrFun he 4
    simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply] at h4
  have h11 : M6bAlg.basis 1 * M6bAlg.basis 1 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h12 : M6bAlg.basis 1 * M6bAlg.basis 2 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h21 : M6bAlg.basis 2 * M6bAlg.basis 1 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h22 : M6bAlg.basis 2 * M6bAlg.basis 2 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have hlrybe : IsLRYBESolution ℚ M6bAlg m6b_r12 := by
    rw [isLRYBESolution_iff, lrYBETensor_def, m6b_r12_def]
    simp only [map_sub, LinearMap.sub_apply, leg12Mul23_tmul, leg13Mul12_tmul, leg23Mul13_tmul,
      h11, h12, h21, h22, TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_zero]
  have h01 : M6bAlg.basis 0 * M6bAlg.basis 1 = M6bAlg.basis 3 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h20 : M6bAlg.basis 2 * M6bAlg.basis 0 = M6bAlg.basis 5 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h02 : M6bAlg.basis 0 * M6bAlg.basis 2 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h10 : M6bAlg.basis 1 * M6bAlg.basis 0 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h31 : M6bAlg.basis 3 * M6bAlg.basis 1 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h32 : M6bAlg.basis 3 * M6bAlg.basis 2 = M6bAlg.basis 4 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h13 : M6bAlg.basis 1 * M6bAlg.basis 3 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h23 : M6bAlg.basis 2 * M6bAlg.basis 3 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h51 : M6bAlg.basis 5 * M6bAlg.basis 1 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h52 : M6bAlg.basis 5 * M6bAlg.basis 2 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h15 : M6bAlg.basis 1 * M6bAlg.basis 5 = M6bAlg.basis 4 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have h25 : M6bAlg.basis 2 * M6bAlg.basis 5 = 0 := by
    funext i; fin_cases i <;> simp [-M6bAlg.mul_apply, M6bAlg.mul_coords, M6bAlg.basis_apply]
  have hΔ0 : coboundaryComul m6b_r12 (M6bAlg.basis 0) =
      M6bAlg.basis 3 ⊗ₜ[ℚ] M6bAlg.basis 2 - M6bAlg.basis 1 ⊗ₜ[ℚ] M6bAlg.basis 5 := by
    rw [m6b_r12_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul, h01, h20, h02, h10]
    simp
  have hΔ1 : coboundaryComul m6b_r12 (M6bAlg.basis 1) = 0 := by
    rw [m6b_r12_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul]
    simp [h11, h21, h12]
  have hΔ2 : coboundaryComul m6b_r12 (M6bAlg.basis 2) = 0 := by
    rw [m6b_r12_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul]
    simp [h21, h22, h12]
  have hΔ3 : coboundaryComul m6b_r12 (M6bAlg.basis 3) = -(M6bAlg.basis 4 ⊗ₜ[ℚ] M6bAlg.basis 1) := by
    rw [m6b_r12_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul]
    simp [h31, h23, h32, h13]
  have hΔ5 : coboundaryComul m6b_r12 (M6bAlg.basis 5) = M6bAlg.basis 2 ⊗ₜ[ℚ] M6bAlg.basis 4 := by
    rw [m6b_r12_def, coboundaryComul_sub, LinearMap.sub_apply, coboundaryComul_tmul,
      coboundaryComul_tmul]
    simp [h51, h25, h52, h15]
  have hnot_Lco : ¬ IsLCoalgebra (coboundaryComul m6b_r12) := by
    intro hl
    have hx := LinearMap.congr_fun ((isLCoalgebra_iff _).mp hl) (M6bAlg.basis 0)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ0, map_sub,
      LinearMap.lTensor_tmul, hΔ2, hΔ5, TensorProduct.tmul_zero, zero_sub] at hx
    have hv := congrArg
      (tripleDual (M6bAlg.coord 1) (M6bAlg.coord 2) (M6bAlg.coord 4)) hx
    simp [M6bAlg.basis_apply] at hv
  have hnot_Rco : ¬ IsRCoalgebra (coboundaryComul m6b_r12) := by
    intro hr
    have hx := LinearMap.congr_fun ((isRCoalgebra_iff _).mp hr) (M6bAlg.basis 0)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hΔ0, map_sub, map_neg,
      LinearMap.rTensor_tmul, hΔ3, hΔ1, TensorProduct.zero_tmul, sub_zero,
      TensorProduct.neg_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
      TensorProduct.comm_tmul] at hx
    have hv := congrArg
      (tripleDual (M6bAlg.coord 4) (M6bAlg.coord 1) (M6bAlg.coord 2)) hx
    simp [M6bAlg.basis_apply] at hv
  exact ⟨inferInstance, hnot_L, m6b_r12_skew, hlrybe, hnot_Lco, hnot_Rco,
    fun hlr ↦ hnot_Lco ((isLRCoalgebra_iff _).mp hlr).1⟩

end Papers.arxiv_2409_00390

end
