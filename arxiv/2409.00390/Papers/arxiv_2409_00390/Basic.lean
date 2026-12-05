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

public import Papers.arxiv_2409_00390.Defs

/-!
# Basic Properties of Nearly Associative Algebras, `LR`-Algebras, and Quadratic Forms

Formalization of Section 2 (`main.tex`, lines `331–616`) of
E. Barreiro, S. Benayadi, and C. Rizzo (`arXiv:2409.00390v1`), under standard Lean axioms.

## Main declarations

- `skewCenter_eq_center`, `isFlexible_iff_associator_add_swap`, `isNearlyAssociative_tfae`,
  `associator_eq_two_smul_bracket`, `isFlexible_iff_symm_mem_center`,
  `isFlexible_iff_squareSubmodule_le_center`.
- `isLieAdmissible_iff_jacobi_sum`, `isLieAdmissible_iff_lieAdmissibleRing`,
  `isLiePoissonJordanAdmissible_iff_bbr`, `erratum_liePoissonJordan_typo_false`,
  `isSolvable_normSkewAlg_and_isCommJordan_normSymAlg`,
  `isNearlyAssociative_iff_normSkewAlg_lie_and_symm`.
- `isRAlgebra_iff_mulRight_comm`, `isLAlgebra_iff_mulLeft_comm`, `isLRAlgebra_iff_laws`,
  `isNearlyAssociative_of_associative_isLRAlgebra`, `mulOpposite_isNearlyAssociative_and_swaps_lr`,
  `example_nearlyAssoc_not_lr`, `example_lr_not_nearlyAssoc`, `isRAlgebra_iff_isLAlgebra`.
- `isQuadratic_of_isSymm_separatingLeft_isInvariant`,
  `quadratic_isNearlyAssociative_iff_isLRAlgebra`, `quadratic_r_l_na_tfae`.

## Formalization Notes

- **Definition 2.5(3) (`main.tex`, line 432)**: prints
  `[x, y \bullet z] = [x, y] \bullet z + y \bullet [x, y]` instead of the derivation law
  `[x, y \bullet z] = [x, y] \bullet z + y \bullet [x, z]`. Disproved in
  `erratum_liePoissonJordan_typo_false` and repaired via `isLiePoissonJordanAdmissible_iff_bbr`.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open PaperLib
open scoped NearlyAssociative

/-- When `A` is nearly associative, `skewCenter K A` agrees with `LieAlgebra.center K (A⁻)`. -/
theorem skewCenter_eq_center (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    skewCenter K A = (LieAlgebra.center K (NormSkewAlg K A)).toSubmodule := by
  ext m
  simp only [mem_skewCenter_iff, LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
  exact ⟨fun h z ↦ by rw [← lie_skew, h z, neg_zero],
    fun h z ↦ by rw [← lie_skew, h z, neg_zero]⟩

/-- Over a field `K` of characteristic zero, `A` is flexible iff
`associator x y z + associator z y x = 0` for all `x, y, z : A`. -/
theorem isFlexible_iff_associator_add_swap {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] :
    IsFlexible A ↔ ∀ x y z : A, associator x y z + associator z y x = 0 := by
  refine ⟨fun _ x y z ↦ associator_add_swap_outer x y z, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  have h2 : (2 : K) • associator x y x = 0 := by rw [two_smul]; exact h x y x
  have h' := congrArg ((2 : K)⁻¹ • ·) h2
  rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_zero, associator_apply,
    sub_eq_zero] at h'

/-- Four-way operator characterization (`rmk: left and righ multiplication`) of near associativity
via `L_x = LinearMap.mulLeft K x` and `R_x = LinearMap.mulRight K x`. -/
theorem isNearlyAssociative_tfae {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] :
    List.TFAE
      [IsNearlyAssociative A,
       ∀ x y : A,
         LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y =
           LinearMap.mulRight K y ∘ₗ LinearMap.mulRight K x,
       ∀ x y : A,
         LinearMap.mulLeft K x ∘ₗ LinearMap.mulRight K y = LinearMap.mulLeft K (y * x),
       ∀ x y : A,
         LinearMap.mulRight K x ∘ₗ LinearMap.mulLeft K y = LinearMap.mulRight K (x * y)] := by
  tfae_have 1 ↔ 2 := isNearlyAssociative_iff_mulLeft_comp K
  tfae_have 1 ↔ 3 := isNearlyAssociative_iff_mulLeft_mulRight K
  tfae_have 1 ↔ 4 := isNearlyAssociative_iff_mulRight_mulLeft K
  tfae_finish

/-- Proposition 2.3 (`pro: consequnces def NA`): `associator x y z = 2 • [y, z * x]`. -/
theorem associator_eq_two_smul_bracket {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsNearlyAssociative A] (x y z : A) :
    associator x y z =
      (2 : K) • NormSkewAlg.ofNormSkew
        ⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K (z * x)⁆ :=
  IsNearlyAssociative.associator_eq_two_smul_bracket x y z

/-- Proposition 2.4 (`pro: A flexible and center condition`, elementwise form): `A` is flexible
iff every symmetric product `x • y` lies in `LieAlgebra.center K (NormSkewAlg K A)`. -/
theorem isFlexible_iff_symm_mem_center {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsFlexible A ↔
      ∀ x y : A,
        NormSkewAlg.toNormSkew K
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K y)) ∈
          LieAlgebra.center K (NormSkewAlg K A) :=
  IsNearlyAssociative.isFlexible_iff_symm_mem_center

/-- Proposition 2.4 (`pro: A flexible and center condition`, submodule form): `A` is flexible iff
`A • A ⊆ Z(A⁻)`. -/
theorem isFlexible_iff_squareSubmodule_le_center {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsFlexible A ↔
      (NonAssocAlgebra.squareSubmodule K (NormSymAlg K A)).map
          ((NormSkewAlg.linearEquiv K).toLinearMap ∘ₗ
            (NormSymAlg.linearEquiv K).symm.toLinearMap) ≤
        (LieAlgebra.center K (NormSkewAlg K A)).toSubmodule := by
  rw [IsNearlyAssociative.isFlexible_iff_symm_mem_center (R := K),
    NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def,
    Submodule.map_span, Submodule.span_le]
  refine ⟨fun h z hz ↦ ?_, fun h x y ↦ h ?_⟩
  · rcases hz with ⟨w, ⟨a, -, b, -, rfl⟩, rfl⟩
    change NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym (a * b)) ∈ _
    rw [← NormSymAlg.toNormSym_ofNormSym a, ← NormSymAlg.toNormSym_ofNormSym b]
    exact h _ _
  · exact ⟨_, ⟨NormSymAlg.toNormSym K x, Submodule.mem_top, NormSymAlg.toNormSym K y,
      Submodule.mem_top, rfl⟩, rfl⟩

/-- Cyclic-sum Jacobi characterization of `IsLieAdmissible K A`. -/
theorem isLieAdmissible_iff_jacobi_sum (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsLieAdmissible K A ↔
      ∀ x y z : NormSkewAlg K A, ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
  rw [isLieAdmissible_iff]
  refine ⟨fun h x y z ↦ ?_, fun h x y z ↦ ?_⟩
  · have hxy : ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := eq_sub_of_add_eq (h x y z).symm
    rw [hxy, NormSkewAlg.bracket_skew ⁅y, z⁆ x, NormSkewAlg.bracket_skew z x,
      NormSkewAlg.neg_bracket, NormSkewAlg.bracket_skew ⁅x, z⁆ y, neg_neg]
    abel
  · have hxyz := h x y z
    rw [NormSkewAlg.bracket_skew ⁅y, z⁆ x, NormSkewAlg.bracket_skew z x,
      NormSkewAlg.neg_bracket, NormSkewAlg.bracket_skew ⁅x, z⁆ y, neg_neg] at hxyz
    have hsub : (⁅x, ⁅y, z⁆⁆ : NormSkewAlg K A) - (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) =
        -(⁅⁅x, y⁆, z⁆ + -⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅x, z⁆⁆) := by abel
    rw [← sub_eq_zero, hsub, hxyz, neg_zero]

/-- Equivalence between `IsLieAdmissible K A` and Mathlib's `LieAdmissibleRing A` when `2` is
invertible in `K`. -/
theorem isLieAdmissible_iff_lieAdmissibleRing (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [instA : NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsLieAdmissible K A ↔
      ∃ inst : LieAdmissibleRing A, inst.toNonUnitalNonAssocRing = instA := by
  rw [isLieAdmissible_iff_jacobi_sum]
  have hrel (x y z : A) :
      (4 : K) • NormSkewAlg.ofNormSkew
          (⁅⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆,
            NormSkewAlg.toNormSkew K z⁆ +
          ⁅⁅NormSkewAlg.toNormSkew K y, NormSkewAlg.toNormSkew K z⁆,
            NormSkewAlg.toNormSkew K x⁆ +
          ⁅⁅NormSkewAlg.toNormSkew K z, NormSkewAlg.toNormSkew K x⁆,
            NormSkewAlg.toNormSkew K y⁆) =
        (associator x y z + associator z x y + associator y z x) -
          (associator y x z + associator z y x + associator x z y) := by
    have h4 : (4 : K) * (⅟(2 : K) * ⅟(2 : K)) = 1 := by
      calc (4 : K) * (⅟(2 : K) * ⅟(2 : K)) = (2 * ⅟(2 : K)) * (2 * ⅟(2 : K)) := by ring
        _ = 1 := by rw [mul_invOf_self, one_mul]
    simp only [NormSkewAlg.ofNormSkew_add, NormSkewAlg.ofNormSkew_bracket,
      NormSkewAlg.ofNormSkew_toNormSkew, smul_add, smul_mul_assoc, mul_smul_comm, ← smul_sub,
      smul_smul, h4, one_smul, associator_apply, sub_mul, mul_sub]
    abel
  refine ⟨fun h ↦ ⟨{ instA with assoc_def := fun x y z ↦ ?_ }, rfl⟩, ?_⟩
  · apply sub_eq_zero.mp
    rw [← hrel x y z, h (NormSkewAlg.toNormSkew K x) (NormSkewAlg.toNormSkew K y)
      (NormSkewAlg.toNormSkew K z), NormSkewAlg.ofNormSkew_zero, smul_zero]
  · rintro ⟨inst, hinst⟩ x y z
    have had := @LieAdmissibleRing.assoc_def A inst (NormSkewAlg.ofNormSkew x)
      (NormSkewAlg.ofNormSkew y) (NormSkewAlg.ofNormSkew z)
    cases inst; cases hinst
    apply NormSkewAlg.ext; rw [NormSkewAlg.ofNormSkew_zero]
    have h0 := hrel (NormSkewAlg.ofNormSkew x) (NormSkewAlg.ofNormSkew y)
      (NormSkewAlg.ofNormSkew z)
    rw [NormSkewAlg.toNormSkew_ofNormSkew, NormSkewAlg.toNormSkew_ofNormSkew,
      NormSkewAlg.toNormSkew_ofNormSkew, had, sub_self] at h0
    have h' := congrArg ((⅟(2 : K) * ⅟(2 : K)) • ·) h0
    have h4 : (⅟(2 : K) * ⅟(2 : K)) * (4 : K) = 1 := by
      calc (⅟(2 : K) * ⅟(2 : K)) * (4 : K) = (⅟(2 : K) * 2) * (⅟(2 : K) * 2) := by ring
        _ = 1 := by rw [invOf_mul_self, one_mul]
    rwa [smul_smul, h4, one_smul, smul_zero] at h'

/-- Definition 2.5(3) (`defi` line 427): characterization of `IsLiePoissonJordanAdmissible K A`
via `IsLieAdmissible K A`, `IsJordanAdmissible A`, and `[x, y • z] = [x, y] • z + y • [x, z]`. -/
theorem isLiePoissonJordanAdmissible_iff_bbr (K A : Type*) [CommRing K] [Invertible (2 : K)]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsLiePoissonJordanAdmissible K A ↔
      IsLieAdmissible K A ∧ IsJordanAdmissible A ∧
      ∀ x y z : A,
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K z))⁆ =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym K
              (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) *
            NormSymAlg.toNormSym K z) +
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym K y * NormSymAlg.toNormSym K
            (NormSkewAlg.ofNormSkew
              ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K z⁆)) :=
  ⟨fun h ↦ ⟨⟨h.leibniz_lie⟩, h.toIsJordanAdmissible, h.lie_normSym_leibniz⟩,
   fun ⟨hl, hj, hleib⟩ ↦ ⟨hl.leibniz_lie, hj, hleib⟩⟩

private def upperTriangularMul (x y : Fin 3 → ℚ) : Fin 3 → ℚ
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 2
  | 2 => x 2 * y 2

private def UpperTri2 : Type := Fin 3 → ℚ
private instance instAddCommGroupUpperTri2 : AddCommGroup UpperTri2 :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℚ))
private instance instModuleUpperTri2 : Module ℚ UpperTri2 := inferInstanceAs (Module ℚ (Fin 3 → ℚ))
private instance instMulUpperTri2 : Mul UpperTri2 := ⟨upperTriangularMul⟩
@[simp] private lemma upperTri2_zero (i : Fin 3) : (0 : UpperTri2) i = 0 := rfl
@[simp] private lemma upperTri2_add (x y : UpperTri2) (i : Fin 3) : (x + y) i = x i + y i := rfl
@[simp] private lemma upperTri2_sub (x y : UpperTri2) (i : Fin 3) : (x - y) i = x i - y i := rfl
@[simp] private lemma upperTri2_smul (r : ℚ) (x : UpperTri2) (i : Fin 3) :
    (r • x) i = r * x i := rfl
@[simp] private lemma upperTri2_mul (x y : UpperTri2) (i : Fin 3) :
    (x * y) i = upperTriangularMul x y i := rfl
private instance instNonUnitalNonAssocRingUpperTri2 : NonUnitalNonAssocRing UpperTri2 where
  __ := instAddCommGroupUpperTri2; __ := instMulUpperTri2
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul] <;> ring
private instance instIsScalarTowerUpperTri2 : IsScalarTower ℚ UpperTri2 UpperTri2 where
  smul_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul] <;> ring
private instance instSMulCommClassUpperTri2 : SMulCommClass ℚ UpperTri2 UpperTri2 where
  smul_comm _ _ _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul] <;> ring
private instance instSemigroupUpperTri2 : Semigroup UpperTri2 where
  mul_assoc _ _ _ := funext fun i ↦ by fin_cases i <;> simp [upperTriangularMul] <;> ring
private def equivFunUpperTri2 : UpperTri2 ≃ₗ[ℚ] (Fin 3 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private instance instModuleFiniteUpperTri2 : Module.Finite ℚ UpperTri2 :=
  Module.Finite.equiv equivFunUpperTri2.symm

/-- Disproof of the printed typo `[x, y • z] = [x, y] • z + y • [x, y]` in Definition 2.5(3)
(`main.tex`, line 432) on the associative `ℚ`-algebra of `2 × 2` upper-triangular matrices. -/
theorem erratum_liePoissonJordan_typo_false :
    ∃ (A : Type) (_ : NonUnitalRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (_ : Module.Finite ℚ A),
      IsLiePoissonJordanAdmissible ℚ A ∧
      ¬ ∀ x y z : A,
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew ℚ x, NormSkewAlg.toNormSkew ℚ
            (NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℚ y * NormSymAlg.toNormSym ℚ z))⁆ =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℚ
              (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew ℚ x, NormSkewAlg.toNormSkew ℚ y⁆) *
            NormSymAlg.toNormSym ℚ z) +
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℚ y * NormSymAlg.toNormSym ℚ
            (NormSkewAlg.ofNormSkew
              ⁅NormSkewAlg.toNormSkew ℚ x, NormSkewAlg.toNormSkew ℚ y⁆)) := by
  let _ : NonUnitalRing UpperTri2 := { instNonUnitalNonAssocRingUpperTri2,
    instSemigroupUpperTri2 with }
  have hlpj : IsLiePoissonJordanAdmissible ℚ UpperTri2 := by
    have _ : IsFlexible UpperTri2 := ⟨fun x y ↦ mul_assoc x y x⟩
    have _ : IsAlternative UpperTri2 := Semigroup.toIsAlternative
    refine ⟨fun x y z ↦ ?_, inferInstance, fun x y z ↦ ?_⟩
    · have hadm := (isLieAdmissible_iff_lieAdmissibleRing ℚ UpperTri2).mpr
        ⟨{ instNonUnitalNonAssocRingUpperTri2 with
           assoc_def := fun a b c ↦ by
             simp only [associator_apply, mul_assoc, sub_self, add_zero] }, rfl⟩
      exact hadm.leibniz_lie x y z
    · have h := IsFlexible.commutator_antiComm_leibniz x y z
      simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
        NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, smul_mul_assoc, mul_smul_comm,
        ← smul_sub, ← smul_add, smul_smul]
      exact congrArg ((⅟(2 : ℚ) * ⅟(2 : ℚ)) • ·) h
  refine ⟨UpperTri2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hlpj, fun h ↦ ?_⟩
  let x : UpperTri2 := fun i ↦ if i = 1 then 1 else 0
  let y : UpperTri2 := fun i ↦ if i = 0 then 1 else 0
  have h1 := congrFun (h x y 0) 1
  simp only [NormSkewAlg.ofNormSkew_bracket, NormSkewAlg.ofNormSkew_toNormSkew,
    NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym, mul_zero, zero_mul, add_zero,
    sub_self, smul_zero, zero_add, upperTri2_zero, upperTri2_smul, upperTri2_add, upperTri2_sub,
    upperTri2_mul, upperTriangularMul, invOf_eq_inv] at h1
  simp only [x, y] at h1; norm_num at h1

/-- Proposition 2.6 (`pro: A^+ Jordan A^- Lie`): for any nearly associative algebra `A` over a
characteristic-zero field `K`, `A⁻` is a solvable Lie algebra and `A⁺` is a commutative Jordan
algebra. -/
theorem isSolvable_normSkewAlg_and_isCommJordan_normSymAlg {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsLieAdmissible K A ∧ LieAlgebra.IsSolvable (NormSkewAlg K A) ∧
      IsJordanAdmissible A ∧ IsCommJordan (NormSymAlg K A) :=
  ⟨⟨fun x y z ↦ leibniz_lie x y z⟩, IsNearlyAssociative.isSolvable_normSkewAlg,
    inferInstance, inferInstance⟩

/-- Proposition 2.7 (`very`): three-condition characterization of nearly associative algebras over
a field `K` of characteristic zero. -/
theorem isNearlyAssociative_iff_normSkewAlg_lie_and_symm {K A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsNearlyAssociative A ↔
      IsLieAdmissible K A ∧
      (∀ x y z : A,
        NormSymAlg.ofNormSym (associator (NormSymAlg.toNormSym K x)
          (NormSymAlg.toNormSym K y) (NormSymAlg.toNormSym K z)) =
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K y,
          ⁅NormSkewAlg.toNormSkew K z, NormSkewAlg.toNormSkew K x⁆⁆) ∧
      (∀ x y z : A,
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym K
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K y⁆) *
          NormSymAlg.toNormSym K z) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K y)), NormSkewAlg.toNormSkew K z⁆ +
        NormSymAlg.ofNormSym (NormSymAlg.toNormSym K
          (NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K x, NormSkewAlg.toNormSkew K z⁆) *
          NormSymAlg.toNormSym K y) +
        NormSkewAlg.ofNormSkew ⁅NormSkewAlg.toNormSkew K (NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym K x * NormSymAlg.toNormSym K z)),
          NormSkewAlg.toNormSkew K y⁆ = 0) := by
  rw [NearlyAssociative.isNearlyAssociative_iff_normSkewAlg_lie_and_symm K,
    isLieAdmissible_iff_jacobi_sum]

/-- Definition 2.8 (`def LR-algebra`, `R`-algebra operator form): `R_x ∘ₗ R_y = R_y ∘ₗ R_x`. -/
theorem isRAlgebra_iff_mulRight_comm {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] :
    IsRAlgebra A ↔
      ∀ x y : A,
        LinearMap.mulRight K x ∘ₗ LinearMap.mulRight K y =
          LinearMap.mulRight K y ∘ₗ LinearMap.mulRight K x :=
  NearlyAssociative.isRAlgebra_iff_mulRight_comm K

/-- Definition 2.8 (`def LR-algebra`, `L`-algebra operator form): `L_x ∘ₗ L_y = L_y ∘ₗ L_x`. -/
theorem isLAlgebra_iff_mulLeft_comm {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] :
    IsLAlgebra A ↔
      ∀ x y : A,
        LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y =
          LinearMap.mulLeft K y ∘ₗ LinearMap.mulLeft K x :=
  NearlyAssociative.isLAlgebra_iff_mulLeft_comm K

/-- Definition 2.8 (`def LR-algebra`, equational form): left- and right-commutativity. -/
theorem isLRAlgebra_iff_laws (A : Type*) [Mul A] :
    IsLRAlgebra A ↔
      (∀ x y z : A, x * (y * z) = y * (x * z)) ∧ (∀ x y z : A, x * y * z = x * z * y) := by
  rw [NearlyAssociative.isLRAlgebra_iff, NearlyAssociative.isLAlgebra_iff,
    NearlyAssociative.isRAlgebra_iff]

/-- Remark 2.9 (`main.tex`, line 493): every associative `LR`-algebra is nearly associative. -/
theorem isNearlyAssociative_of_associative_isLRAlgebra {A : Type*} [NonUnitalRing A]
    [IsLRAlgebra A] : IsNearlyAssociative A :=
  NearlyAssociative.instIsNearlyAssociativeOfSemigroupOfIsLRAlgebra

/-- Remark 2.10 (`rmk: opposite algebra`): opposite algebra preserves near associativity and swaps
`L`- and `R`-algebras. -/
theorem mulOpposite_isNearlyAssociative_and_swaps_lr (A : Type*) [Mul A] :
    (IsNearlyAssociative Aᵐᵒᵖ ↔ IsNearlyAssociative A) ∧
      (IsLAlgebra Aᵐᵒᵖ ↔ IsRAlgebra A) ∧ (IsRAlgebra Aᵐᵒᵖ ↔ IsLAlgebra A) :=
  ⟨isNearlyAssociative_mop_iff, isLAlgebra_mop_iff, isRAlgebra_mop_iff⟩

/-- Example 2.11 (`exa:NA not LR`): six-dimensional nearly associative algebra `SixDimNearlyAssoc`
that is neither an `L`-algebra, an `R`-algebra, nor an `LR`-algebra. -/
theorem example_nearlyAssoc_not_lr :
    IsNearlyAssociative SixDimNearlyAssoc ∧ ¬ IsLAlgebra SixDimNearlyAssoc ∧
      ¬ IsRAlgebra SixDimNearlyAssoc ∧ ¬ IsLRAlgebra SixDimNearlyAssoc :=
  ⟨SixDimNearlyAssoc.separation.1, SixDimNearlyAssoc.separation.2.1,
    SixDimNearlyAssoc.separation.2.2.1,
    fun hlr ↦ SixDimNearlyAssoc.separation.2.1 hlr.toIsLAlgebra⟩

/-- Example 2.12 (`exa:LR not NA`): three-dimensional `LR`-algebra `ThreeDimBicommutative` that is
not nearly associative. -/
theorem example_lr_not_nearlyAssoc :
    IsLRAlgebra ThreeDimBicommutative ∧ ¬ IsNearlyAssociative ThreeDimBicommutative :=
  ⟨inferInstance, ThreeDimBicommutative.not_isNearlyAssociative_and_nonassoc.1⟩

/-- Lemma 2.13 (`lem:R-L`): a nearly associative algebra `A` is an `R`-algebra iff it is an
`L`-algebra. -/
theorem isRAlgebra_iff_isLAlgebra (A : Type*) [Mul A] [IsNearlyAssociative A] :
    IsRAlgebra A ↔ IsLAlgebra A := by
  refine ⟨fun hr ↦ ⟨fun x y z ↦ ?_⟩, fun hl ↦ ?_⟩
  · calc x * (y * z) = z * x * y := (IsNearlyAssociative.nearly_assoc z x y).symm
      _ = z * y * x := hr.right_comm_mul z x y
      _ = y * (x * z) := IsNearlyAssociative.nearly_assoc z y x
  · rw [← isLAlgebra_mop_iff]
    have hr_mop : IsRAlgebra Aᵐᵒᵖ := inferInstance
    exact ⟨fun x y z ↦
      calc x * (y * z) = z * x * y := (IsNearlyAssociative.nearly_assoc z x y).symm
        _ = z * y * x := hr_mop.right_comm_mul z x y
        _ = y * (x * z) := IsNearlyAssociative.nearly_assoc z y x⟩

/-- Definitions 2.14–2.15 (`main.tex`, lines 549–573): a symmetric, left-nondegenerate, invariant
bilinear form `B` makes `A` quadratic. -/
theorem isQuadratic_of_isSymm_separatingLeft_isInvariant {K A : Type*} [CommSemiring K]
    [AddCommMonoid A] [Module K A] [Mul A] {B : LinearMap.BilinForm K A}
    (hsymm : B.IsSymm) (hsep : B.SeparatingLeft) (hinv : B.IsInvariant) :
    IsQuadratic B :=
  (NearlyAssociative.isQuadratic_iff B).mpr
    ⟨hsymm, ⟨hsep, fun y hy ↦ hsep y fun x ↦ by rw [hsymm.eq]; exact hy x⟩, hinv⟩

/-- Theorem 2.16 (`Teo characterization quad NA algebras`): a quadratic algebra `(A, B)` is nearly
associative iff it is an `LR`-algebra. -/
theorem quadratic_isNearlyAssociative_iff_isLRAlgebra {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] {B : LinearMap.BilinForm K A} (hB : IsQuadratic B) :
    IsNearlyAssociative A ↔ IsLRAlgebra A :=
  NearlyAssociative.quadratic_isNearlyAssociative_iff_isLRAlgebra hB

/-- Proposition 2.17 (`pro:LRN`): in a quadratic algebra `(A, B)`, `IsRAlgebra A`, `IsLAlgebra A`,
and `IsNearlyAssociative A` are pairwise equivalent. -/
theorem quadratic_r_l_na_tfae {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    {B : LinearMap.BilinForm K A} (hB : IsQuadratic B) :
    List.TFAE [IsRAlgebra A, IsLAlgebra A, IsNearlyAssociative A] := by
  have h := NearlyAssociative.quadratic_r_l_lr_na_tfae hB
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 2 ↔ 3 := h.out 2 4
  tfae_finish

end Papers.arxiv_2409_00390

end
