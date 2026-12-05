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

public import Papers.arxiv_2409_00390.Bialgebras
public import Papers.arxiv_2409_00390.CoalgebraDuality
public import Papers.arxiv_2409_00390.NALAlgebras
public import Mathlib.Algebra.Algebra.NonUnitalHom

/-!
# Low-Dimensional Nearly Associative Bialgebra Examples (Section 6)

Formalization of Examples 6.6 and 6.7 from E. Barreiro, S. Benayadi, and C. Rizzo
(`arXiv:2409.00390v1`, `main.tex` lines `1579–1589`) under standard
Lean axioms.

## Main declarations

- **Example 6.6 (`main.tex:1579–1585`)**: `AssocFourAlg`, `assocFourEquivHeisenberg`,
  `assocFourEquivHeisenberg_smul`, `assocFourToHeisenberg`, `assocFourComul`,
  `assocFourComul_ne_zero`, `isNALCoalgebra_assocFourComul`, `isBialgebraCompat_assocFourComul`,
  `isNearlyAssociativeBialgebra_assocFourComul`.
- **Example 6.7 (`main.tex:1587–1589`) & separation witness**: `nonAssocSixComul`,
  `nonAssocSixComul_ne_zero`, `isNALCoalgebra_nonAssocSixComul`,
  `isBialgebraCompat_nonAssocSixComul`, `isNearlyAssociativeBialgebra_nonAssocSixComul`,
  `nonAssocDiagZeroComul`, `nalCoalgebra_not_bialgebra_separation`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative TensorProduct

/-! ### 1. Example 6.6: 4-dimensional associative noncommutative bialgebra -/

/-- Four-dimensional associative noncommutative `NAL`-algebra over `ℚ` (`ex: NA-bilagebra dim 4`,
`main.tex:1579`): `e₀² = e₃`, `e₁² = e₃`, `e₀ e₁ = e₂ + e₃`, `e₁ e₀ = -e₂ + e₃`. -/
@[expose] def AssocFourAlg : Type := Fin 4 → ℚ

namespace AssocFourAlg

instance instAddCommGroup : AddCommGroup AssocFourAlg := inferInstanceAs (AddCommGroup (Fin 4 → ℚ))
instance instModule : Module ℚ AssocFourAlg := inferInstanceAs (Module ℚ (Fin 4 → ℚ))
instance instNontrivial : Nontrivial AssocFourAlg := inferInstanceAs (Nontrivial (Fin 4 → ℚ))

/-- Bilinear multiplication on `AssocFourAlg`. -/
@[expose] def mulOp (x y : AssocFourAlg) : AssocFourAlg
  | 0 => 0
  | 1 => 0
  | 2 => x 0 * y 1 - x 1 * y 0
  | 3 => x 0 * y 0 + x 1 * y 1 + x 0 * y 1 + x 1 * y 0

instance instMul : Mul AssocFourAlg := ⟨mulOp⟩

@[simp, grind =] theorem mul_apply (x y : AssocFourAlg) (i : Fin 4) :
    (x * y) i = mulOp x y i := by rfl

/-- Coordinate evaluation of `0` in `AssocFourAlg`. -/
@[simp, grind =] theorem zero_apply (i : Fin 4) : (0 : AssocFourAlg) i = 0 := by rfl
/-- Coordinate evaluation of `+` in `AssocFourAlg`. -/
@[simp, grind =] theorem add_apply (x y : AssocFourAlg) (i : Fin 4) :
    (x + y) i = x i + y i := by rfl
/-- Coordinate evaluation of `-` (subtraction) in `AssocFourAlg`. -/
@[simp, grind =] theorem sub_apply (x y : AssocFourAlg) (i : Fin 4) :
    (x - y) i = x i - y i := by rfl
/-- Coordinate evaluation of `-` (negation) in `AssocFourAlg`. -/
@[simp, grind =] theorem neg_apply (x : AssocFourAlg) (i : Fin 4) : (-x) i = -x i := by rfl
/-- Coordinate evaluation of `•` in `AssocFourAlg`. -/
@[simp, grind =] theorem smul_apply (r : ℚ) (x : AssocFourAlg) (i : Fin 4) :
    (r • x) i = r * x i := by rfl
/-- Explicit coordinate formulas for multiplication in `AssocFourAlg`. -/
theorem mul_coords (x y : AssocFourAlg) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = x 0 * y 1 - x 1 * y 0 ∧
      (x * y) 3 = x 0 * y 0 + x 1 * y 1 + x 0 * y 1 + x 1 * y 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

instance instNonUnitalRing : NonUnitalRing AssocFourAlg where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  mul_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]

instance instIsScalarTower : IsScalarTower ℚ AssocFourAlg AssocFourAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩

instance instSMulCommClass : SMulCommClass ℚ AssocFourAlg AssocFourAlg :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩

instance instIsNALAlgebra : IsNALAlgebra AssocFourAlg where
  nearly_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_comm_mul _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]

/-- Standard basis vector `e_k` in `AssocFourAlg`. -/
def basis (k : Fin 4) : AssocFourAlg := fun i ↦ if i = k then 1 else 0
@[simp, grind =] theorem basis_apply (k i : Fin 4) :
    basis k i = if i = k then 1 else 0 := by rfl

/-- Coordinate functional `x ↦ x k` on `AssocFourAlg`. -/
def coord (k : Fin 4) : Module.Dual ℚ AssocFourAlg where
  toFun x := x k; map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem coord_apply (k : Fin 4) (x : AssocFourAlg) : coord k x = x k := by rfl

/-- Canonical `ℚ`-linear equivalence identifying `AssocFourAlg` with `Fin 4 → ℚ`. -/
def equivFun : AssocFourAlg ≃ₗ[ℚ] (Fin 4 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem equivFun_apply (x : AssocFourAlg) (i : Fin 4) :
    equivFun x i = x i := by rfl
@[simp, grind =] theorem equivFun_symm_apply (x : Fin 4 → ℚ) (i : Fin 4) :
    equivFun.symm x i = x i := by rfl

instance instModuleFree : Module.Free ℚ AssocFourAlg := Module.Free.of_equiv equivFun.symm
instance instModuleFinite : Module.Finite ℚ AssocFourAlg := Module.Finite.equiv equivFun.symm

/-- `AssocFourAlg` is noncommutative (`e₀ * e₁ ≠ e₁ * e₀`). -/
theorem exists_mul_ne_comm : ∃ x y : AssocFourAlg, x * y ≠ y * x := by
  refine ⟨basis 0, basis 1, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  simp [mulOp] at h2; norm_num at h2

end AssocFourAlg

/-- Explicit ring isomorphism `AssocFourAlg ≃+* HeisenbergNAL ℚ` sending
`e₀ ↦ (X, 0)`, `e₁ ↦ (Y, 0)`, `e₂ ↦ (Z, 0)`, `e₃ ↦ (0, 1)` (`main.tex:1584`). -/
noncomputable def assocFourEquivHeisenberg : AssocFourAlg ≃+* HeisenbergNAL ℚ where
  toFun x := HeisenbergNAL.mk
    ((TauCeti.heisenbergEquivFun ℚ).symm
      ![AssocFourAlg.equivFun x 0, AssocFourAlg.equivFun x 1, AssocFourAlg.equivFun x 2],
     AssocFourAlg.equivFun x 3)
  invFun p := AssocFourAlg.equivFun.symm
    ![TauCeti.heisenbergEquivFun ℚ (HeisenbergNAL.val p).1 0,
      TauCeti.heisenbergEquivFun ℚ (HeisenbergNAL.val p).1 1,
      TauCeti.heisenbergEquivFun ℚ (HeisenbergNAL.val p).1 2, (HeisenbergNAL.val p).2]
  left_inv x := AssocFourAlg.equivFun.injective <| funext fun i ↦ by
    have hval (a : TauCeti.heisenberg ℚ × ℚ) : HeisenbergNAL.val (HeisenbergNAL.mk a) = a := rfl
    fin_cases i <;>
      simp [hval, TauCeti.heisenbergEquivFun_apply,
        TauCeti.coe_heisenbergX, TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ]
  right_inv p := HeisenbergNAL.ext (by
    have hval (a : TauCeti.heisenberg ℚ × ℚ) : HeisenbergNAL.val (HeisenbergNAL.mk a) = a := rfl
    apply (TauCeti.heisenbergEquivFun ℚ).injective
    change (TauCeti.heisenbergEquivFun ℚ) ((HeisenbergNAL.val (HeisenbergNAL.mk _)).1) =
      (TauCeti.heisenbergEquivFun ℚ) (HeisenbergNAL.val p).1
    rw [hval, LinearEquiv.apply_symm_apply]
    ext i; fin_cases i <;> rfl) rfl
  map_mul' x y := by
    have hmat (z : AssocFourAlg) :
        let M : Matrix (Fin 3) (Fin 3) ℚ :=
          ((TauCeti.heisenbergEquivFun ℚ).symm
            ![AssocFourAlg.equivFun z 0, AssocFourAlg.equivFun z 1, AssocFourAlg.equivFun z 2] :
            TauCeti.heisenberg ℚ)
        M 0 1 = AssocFourAlg.equivFun z 0 ∧ M 1 2 = AssocFourAlg.equivFun z 1 := by
      simp [TauCeti.heisenbergEquivFun_symm_apply, TauCeti.coe_heisenbergX,
        TauCeti.coe_heisenbergY, TauCeti.coe_heisenbergZ]
    have hx01 := (hmat x).1; have hx12 := (hmat x).2
    have hy01 := (hmat y).1; have hy12 := (hmat y).2
    have hmk1 (a : TauCeti.heisenberg ℚ) (b : ℚ) : (HeisenbergNAL.mk (a, b)).1 = a := rfl
    apply HeisenbergNAL.ext
    · change (TauCeti.heisenbergEquivFun ℚ).symm
          ![AssocFourAlg.equivFun (x * y) 0, AssocFourAlg.equivFun (x * y) 1,
            AssocFourAlg.equivFun (x * y) 2] =
        (HeisenbergNAL.mk ((TauCeti.heisenbergEquivFun ℚ).symm
            ![AssocFourAlg.equivFun x 0, AssocFourAlg.equivFun x 1, AssocFourAlg.equivFun x 2],
            AssocFourAlg.equivFun x 3) *
          HeisenbergNAL.mk ((TauCeti.heisenbergEquivFun ℚ).symm
            ![AssocFourAlg.equivFun y 0, AssocFourAlg.equivFun y 1, AssocFourAlg.equivFun y 2],
            AssocFourAlg.equivFun y 3)).1
      rw [HeisenbergNAL.mul_fst, TauCeti.lie_eq_smul_heisenbergZ, hmk1, hmk1]
      rw [hx01, hx12, hy01, hy12, TauCeti.heisenbergEquivFun_symm_apply]
      have hm0 : AssocFourAlg.equivFun (x * y) 0 = 0 := rfl
      have hm1 : AssocFourAlg.equivFun (x * y) 1 = 0 := rfl
      have hm2 : AssocFourAlg.equivFun (x * y) 2 =
          AssocFourAlg.equivFun x 0 * AssocFourAlg.equivFun y 1 -
            AssocFourAlg.equivFun x 1 * AssocFourAlg.equivFun y 0 := rfl
      rw [hm0, hm1, hm2]
      simp [zero_smul, zero_add]
      congr 1; ring
    · change AssocFourAlg.equivFun (x * y) 3 =
        (HeisenbergNAL.mk ((TauCeti.heisenbergEquivFun ℚ).symm
            ![AssocFourAlg.equivFun x 0, AssocFourAlg.equivFun x 1, AssocFourAlg.equivFun x 2],
            AssocFourAlg.equivFun x 3) *
          HeisenbergNAL.mk ((TauCeti.heisenbergEquivFun ℚ).symm
            ![AssocFourAlg.equivFun y 0, AssocFourAlg.equivFun y 1, AssocFourAlg.equivFun y 2],
            AssocFourAlg.equivFun y 3)).2
      rw [HeisenbergNAL.mul_snd, HeisenbergNAL.phi_apply, hmk1, hmk1]
      rw [hx01, hx12, hy01, hy12]
      have hm3 : AssocFourAlg.equivFun (x * y) 3 =
          AssocFourAlg.equivFun x 0 * AssocFourAlg.equivFun y 0 +
            AssocFourAlg.equivFun x 1 * AssocFourAlg.equivFun y 1 +
            AssocFourAlg.equivFun x 0 * AssocFourAlg.equivFun y 1 +
            AssocFourAlg.equivFun x 1 * AssocFourAlg.equivFun y 0 := rfl
      rw [hm3]; ring
  map_add' x y := HeisenbergNAL.ext (by
    change (TauCeti.heisenbergEquivFun ℚ).symm
        ![AssocFourAlg.equivFun (x + y) 0, AssocFourAlg.equivFun (x + y) 1,
          AssocFourAlg.equivFun (x + y) 2] =
      (TauCeti.heisenbergEquivFun ℚ).symm
        ![AssocFourAlg.equivFun x 0, AssocFourAlg.equivFun x 1, AssocFourAlg.equivFun x 2] +
      (TauCeti.heisenbergEquivFun ℚ).symm
        ![AssocFourAlg.equivFun y 0, AssocFourAlg.equivFun y 1, AssocFourAlg.equivFun y 2]
    rw [← map_add]; congr 1; ext i; fin_cases i <;> rfl) rfl

/-- `ℚ`-linearity of `assocFourEquivHeisenberg`. -/
theorem assocFourEquivHeisenberg_smul (r : ℚ) (x : AssocFourAlg) :
    assocFourEquivHeisenberg (r • x) = r • assocFourEquivHeisenberg x :=
  HeisenbergNAL.ext (by
    change (TauCeti.heisenbergEquivFun ℚ).symm
        ![AssocFourAlg.equivFun (r • x) 0, AssocFourAlg.equivFun (r • x) 1,
          AssocFourAlg.equivFun (r • x) 2] =
      r • (TauCeti.heisenbergEquivFun ℚ).symm
        ![AssocFourAlg.equivFun x 0, AssocFourAlg.equivFun x 1, AssocFourAlg.equivFun x 2]
    rw [← map_smul]; congr 1; ext i; fin_cases i <;> rfl) rfl

/-- Bijective `ℚ`-algebra homomorphism `AssocFourAlg →ₙₐ[ℚ] HeisenbergNAL ℚ` (`main.tex:1584`). -/
noncomputable def assocFourToHeisenberg : AssocFourAlg →ₙₐ[ℚ] HeisenbergNAL ℚ where
  toFun := assocFourEquivHeisenberg
  map_zero' := map_zero assocFourEquivHeisenberg
  map_add' := map_add assocFourEquivHeisenberg
  map_mul' := map_mul assocFourEquivHeisenberg
  map_smul' := assocFourEquivHeisenberg_smul

theorem assocFourToHeisenberg_bijective : Function.Bijective assocFourToHeisenberg :=
  assocFourEquivHeisenberg.bijective

@[simp, grind =] theorem assocFourEquivHeisenberg_fst (x : AssocFourAlg) :
    (assocFourEquivHeisenberg x).1 = (TauCeti.heisenbergEquivFun ℚ).symm
      ![x 0, x 1, x 2] := by rfl

@[simp, grind =] theorem assocFourEquivHeisenberg_snd (x : AssocFourAlg) :
    (assocFourEquivHeisenberg x).2 = x 3 := by rfl

private lemma equivFun_symm_single (k : Fin 4) :
    AssocFourAlg.equivFun.symm (Pi.single k (1 : ℚ)) = AssocFourAlg.basis k := by
  funext i; simp [Pi.single_apply]

/-- Comultiplication on `AssocFourAlg` transported from `nilpotentFourComul` (Example 6.6,
`main.tex:1584`). -/
def assocFourComul : AssocFourAlg →ₗ[ℚ] AssocFourAlg ⊗[ℚ] AssocFourAlg :=
  (TensorProduct.congr AssocFourAlg.equivFun.symm AssocFourAlg.equivFun.symm).toLinearMap ∘ₗ
    nilpotentFourComul ∘ₗ AssocFourAlg.equivFun.toLinearMap

theorem assocFourComul_def :
    assocFourComul =
      (TensorProduct.congr AssocFourAlg.equivFun.symm AssocFourAlg.equivFun.symm).toLinearMap ∘ₗ
        nilpotentFourComul ∘ₗ AssocFourAlg.equivFun.toLinearMap := by rfl

@[simp, grind =] theorem assocFourComul_apply (x : AssocFourAlg) :
    assocFourComul x =
      x 0 • ((2 : ℚ) • (AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 3)) +
        x 1 • (AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 2 -
          AssocFourAlg.basis 2 ⊗ₜ[ℚ] AssocFourAlg.basis 3 +
          (2 : ℚ) • (AssocFourAlg.basis 3 ⊗ₜ[ℚ] AssocFourAlg.basis 3)) := by
  rw [assocFourComul_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, nilpotentFourComul_apply]
  simp only [map_add, map_sub, map_smul, TensorProduct.congr_tmul, equivFun_symm_single]
  rfl

theorem assocFourComul_ne_zero : assocFourComul ≠ 0 := by
  intro h0
  have h1 := congrArg (TensorProduct.dualDistrib ℚ AssocFourAlg AssocFourAlg
      (AssocFourAlg.coord 3 ⊗ₜ[ℚ] AssocFourAlg.coord 3))
    (LinearMap.congr_fun h0 (AssocFourAlg.basis 0))
  simp at h1

theorem isNALCoalgebra_assocFourComul : IsNALCoalgebra assocFourComul := by
  have h20 : assocFourComul (AssocFourAlg.basis 2) = 0 := by simp
  have h30 : assocFourComul (AssocFourAlg.basis 3) = 0 := by simp
  have hl : assocFourComul.lTensor AssocFourAlg ∘ₗ assocFourComul = 0 := by ext x; simp [h20, h30]
  have hr : assocFourComul.rTensor AssocFourAlg ∘ₗ assocFourComul = 0 := by ext x; simp [h20, h30]
  refine (isNALCoalgebra_iff _).mpr ⟨?_, ?_⟩
  · rw [isNearlyCoassociative_iff, hr, hl, LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [isLCoalgebra_iff, hl, LinearMap.comp_zero]

private lemma assocFourAlg_mul_two_three (y : AssocFourAlg) :
    y * AssocFourAlg.basis 2 = 0 ∧ AssocFourAlg.basis 2 * y = 0 ∧
      y * AssocFourAlg.basis 3 = 0 ∧ AssocFourAlg.basis 3 * y = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [AssocFourAlg.mulOp]

theorem isBialgebraCompat_assocFourComul : IsBialgebraCompat assocFourComul := by
  rw [isBialgebraCompat_iff]; intro x y
  have hxy : assocFourComul (x * y) = 0 := by
    have h0 : (x * y) 0 = 0 := rfl; have h1 : (x * y) 1 = 0 := rfl
    rw [assocFourComul_apply, h0, h1, zero_smul, zero_smul, add_zero]
  have hann (z w : AssocFourAlg) :
      (LinearMap.mulRight ℚ w).lTensor AssocFourAlg (assocFourComul z) = 0 ∧
      (LinearMap.mulLeft ℚ w).rTensor AssocFourAlg (assocFourComul z) = 0 ∧
      (LinearMap.mulRight ℚ w).rTensor AssocFourAlg (assocFourComul z) = 0 ∧
      (LinearMap.mulLeft ℚ w).lTensor AssocFourAlg (assocFourComul z) = 0 := by
    obtain ⟨hL2, hR2, hL3, hR3⟩ := assocFourAlg_mul_two_three w
    rw [assocFourComul_apply]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hL2, hR2, hL3, hR3]
  rcases hann x y with ⟨h1, h2, h3, h4⟩; rcases hann y x with ⟨g1, g2, g3, g4⟩
  simp only [hxy, h1, h2, h3, h4, g1, g2, g3, g4, map_zero, add_zero, and_self]

/-- Example 6.6 (`ex: NA-bilagebra dim 4`, `main.tex:1579`): `(AssocFourAlg, assocFourComul)` is a
`4`-dimensional associative noncommutative nearly associative bialgebra over `ℚ`. -/
theorem isNearlyAssociativeBialgebra_assocFourComul :
    IsNearlyAssociativeBialgebra assocFourComul :=
  (isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat assocFourComul).mpr
    ⟨isNALCoalgebra_assocFourComul, isBialgebraCompat_assocFourComul⟩

/-! ### 2. Example 6.7: 6-dimensional nonassociative bialgebra and separation witness -/

private lemma nonAssocNAL_mul_coords (x y : NonAssocNAL) : (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧
    (x * y) 2 = x 0 * y 1 ∧ (x * y) 3 = x 1 * y 0 ∧ (x * y) 4 = x 1 * y 1 ∧ (x * y) 5 =
      x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 3 * y 1 + 2 * x 1 * y 3 + 2 * x 2 * y 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma nonAssocNAL_mul_5_ann (y : NonAssocNAL) :
    y * NonAssocNAL.basis 5 = 0 ∧ NonAssocNAL.basis 5 * y = 0 := by
  have hz : ∀ j : Fin 6, (0 : NonAssocNAL) j = 0 := fun _ ↦ rfl
  constructor <;> funext i <;> fin_cases i <;>
    simp [-NonAssocNAL.mul_apply, nonAssocNAL_mul_coords, hz]

/-- Example 6.7 (`ex: NA-bialgebra dim 6`, `main.tex:1587`): comultiplication
`Δ(x) = x 0 • (e₅ ⊗ₜ e₅)` on `NonAssocNAL`. -/
def nonAssocSixComul : NonAssocNAL →ₗ[ℚ] NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  (NonAssocNAL.coord 0).smulRight (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5)

theorem nonAssocSixComul_def :
    nonAssocSixComul =
      (NonAssocNAL.coord 0).smulRight (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by rfl

@[simp, grind =] theorem nonAssocSixComul_apply (x : NonAssocNAL) :
    nonAssocSixComul x = x 0 • (NonAssocNAL.basis 5 ⊗ₜ[ℚ] NonAssocNAL.basis 5) := by
  rw [nonAssocSixComul_def, LinearMap.smulRight_apply, NonAssocNAL.coord_apply]

theorem nonAssocSixComul_ne_zero : nonAssocSixComul ≠ 0 := by
  intro h0
  have h1 := congrArg (TensorProduct.dualDistrib ℚ NonAssocNAL NonAssocNAL
      (NonAssocNAL.coord 5 ⊗ₜ[ℚ] NonAssocNAL.coord 5))
    (LinearMap.congr_fun h0 (NonAssocNAL.basis 0))
  simp at h1

theorem isNALCoalgebra_nonAssocSixComul : IsNALCoalgebra nonAssocSixComul := by
  have hl : nonAssocSixComul.lTensor NonAssocNAL ∘ₗ nonAssocSixComul = 0 := by ext x; simp
  have hr : nonAssocSixComul.rTensor NonAssocNAL ∘ₗ nonAssocSixComul = 0 := by ext x; simp
  refine (isNALCoalgebra_iff _).mpr ⟨?_, ?_⟩
  · rw [isNearlyCoassociative_iff, hr, hl, LinearMap.comp_zero, LinearMap.comp_zero]
  · rw [isLCoalgebra_iff, hl, LinearMap.comp_zero]

theorem isBialgebraCompat_nonAssocSixComul : IsBialgebraCompat nonAssocSixComul := by
  rw [isBialgebraCompat_iff]; intro x y
  have hxy : nonAssocSixComul (x * y) = 0 := by
    rw [nonAssocSixComul_apply, show (x * y) 0 = 0 from rfl, zero_smul]
  have hL (u v : NonAssocNAL) :
      (LinearMap.mulLeft ℚ v).lTensor NonAssocNAL (nonAssocSixComul u) = 0 ∧
      (LinearMap.mulRight ℚ v).lTensor NonAssocNAL (nonAssocSixComul u) = 0 ∧
      (LinearMap.mulLeft ℚ v).rTensor NonAssocNAL (nonAssocSixComul u) = 0 ∧
      (LinearMap.mulRight ℚ v).rTensor NonAssocNAL (nonAssocSixComul u) = 0 := by
    obtain ⟨hLy, hRy⟩ := nonAssocNAL_mul_5_ann v; simp [hLy, hRy]
  rcases hL x y with ⟨h1, h2, h3, h4⟩; rcases hL y x with ⟨g1, g2, g3, g4⟩
  simp only [hxy, h1, h2, h3, h4, g1, g2, g3, g4, map_zero, add_zero, and_self]

/-- Example 6.7 (`ex: NA-bialgebra dim 6`, `main.tex:1587`): `(NonAssocNAL, nonAssocSixComul)` is
a `6`-dimensional nonassociative nearly associative bialgebra over `ℚ`. -/
theorem isNearlyAssociativeBialgebra_nonAssocSixComul :
    IsNearlyAssociativeBialgebra nonAssocSixComul :=
  (isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat nonAssocSixComul).mpr
    ⟨isNALCoalgebra_nonAssocSixComul, isBialgebraCompat_nonAssocSixComul⟩

/-- Diagonal comultiplication `Δ₀(x) = x 0 • (e₀ ⊗ₜ e₀)` on `NonAssocNAL`: an `NAL`-coalgebra
on an `NAL`-algebra that fails `IsBialgebraCompat` and `IsNearlyAssociativeBialgebra`. -/
def nonAssocDiagZeroComul : NonAssocNAL →ₗ[ℚ] NonAssocNAL ⊗[ℚ] NonAssocNAL :=
  (NonAssocNAL.coord 0).smulRight (NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 0)

theorem nonAssocDiagZeroComul_def :
    nonAssocDiagZeroComul =
      (NonAssocNAL.coord 0).smulRight (NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 0) := by rfl

@[simp, grind =] theorem nonAssocDiagZeroComul_apply (x : NonAssocNAL) :
    nonAssocDiagZeroComul x = x 0 • (NonAssocNAL.basis 0 ⊗ₜ[ℚ] NonAssocNAL.basis 0) := by
  rw [nonAssocDiagZeroComul_def, LinearMap.smulRight_apply, NonAssocNAL.coord_apply]

theorem isNALCoalgebra_nonAssocDiagZeroComul : IsNALCoalgebra nonAssocDiagZeroComul := by
  refine (isNALCoalgebra_iff _).mpr ⟨?_, ?_⟩
  · rw [isNearlyCoassociative_iff]; ext x; simp
  · rw [isLCoalgebra_iff]; ext x; simp

theorem not_isBialgebraCompat_nonAssocDiagZeroComul :
    ¬ IsBialgebraCompat nonAssocDiagZeroComul := by
  intro hcompat
  let e₀ := NonAssocNAL.basis 0; let e₁ := NonAssocNAL.basis 1
  have h1 := ((isBialgebraCompat_iff _).mp hcompat e₀ e₁).1
  have hlhs : nonAssocDiagZeroComul (e₀ * e₁) = 0 := by
    rw [nonAssocDiagZeroComul_apply, show (e₀ * e₁) 0 = 0 from rfl, zero_smul]
  have hrhs1 : (LinearMap.mulRight ℚ e₁).lTensor NonAssocNAL (nonAssocDiagZeroComul e₀) =
      e₀ ⊗ₜ[ℚ] (e₀ * e₁) := by simp [e₀]
  have hrhs2 : (LinearMap.mulRight ℚ e₀).lTensor NonAssocNAL (nonAssocDiagZeroComul e₁) = 0 := by
    simp [e₁]
  rw [hlhs, hrhs1, hrhs2, map_zero, add_zero] at h1
  have heval := congrArg (TensorProduct.dualDistrib ℚ NonAssocNAL NonAssocNAL
    (NonAssocNAL.coord 0 ⊗ₜ[ℚ] NonAssocNAL.coord 2)) h1
  have hmul2 : (e₀ * e₁) 2 = 1 := by
    rw [(nonAssocNAL_mul_coords e₀ e₁).2.2.1]; simp [e₀, e₁]
  simp only [map_zero, TensorProduct.dualDistrib_apply, NonAssocNAL.coord_apply,
    NonAssocNAL.basis_apply, ↓reduceIte, hmul2, mul_one, zero_ne_one, e₀] at heval

theorem not_isNearlyAssociativeBialgebra_nonAssocDiagZeroComul :
    ¬ IsNearlyAssociativeBialgebra nonAssocDiagZeroComul := fun hb ↦
  not_isBialgebraCompat_nonAssocDiagZeroComul
    ((isNearlyAssociativeBialgebra_iff_isNALCoalgebra_and_compat nonAssocDiagZeroComul).mp hb).2

/-- Separation witness showing that `IsNALAlgebra A` together with `IsNALCoalgebra Δ` (hence
`IsNALAlgebra (DualAlg Δ)`) does not imply `IsBialgebraCompat Δ` or
`IsNearlyAssociativeBialgebra Δ`. -/
theorem nalCoalgebra_not_bialgebra_separation :
    IsNALAlgebra NonAssocNAL ∧ IsNALCoalgebra nonAssocDiagZeroComul ∧
      IsNALAlgebra (DualAlg nonAssocDiagZeroComul) ∧
      ¬ IsBialgebraCompat nonAssocDiagZeroComul ∧
      ¬ IsNearlyAssociativeBialgebra nonAssocDiagZeroComul :=
  ⟨inferInstance, isNALCoalgebra_nonAssocDiagZeroComul,
    isNALCoalgebra_nonAssocDiagZeroComul.isNALAlgebra_dualAlg,
    not_isBialgebraCompat_nonAssocDiagZeroComul,
    not_isNearlyAssociativeBialgebra_nonAssocDiagZeroComul⟩

end Papers.arxiv_2409_00390

end
