module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.SuperBiderivations
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Construction and Basis of `sl(2|1)` over `ℂ` (`arXiv:2407.05581` §4.6)

Constructs the `8`-dimensional complex classical simple Lie superalgebra `sl(2|1)` inside
`M_{2|1}(ℂ)` via the supertrace kernel and the block-diagonal/off-diagonal parity involution, and
exhibits its explicit `8`-element homogeneous basis `{E, F, H, Z; U₀, U₁, V₀, V₁}` supporting
the concrete Section 4.6 witness in `Papers.arxiv_2407_05581.ClassicalSuperWitness`.

## Main declarations

- `Papers.arxiv_2407_05581.Mat21`, `Papers.arxiv_2407_05581.gl21Grading`,
  `Papers.arxiv_2407_05581.gl21LieSuper`: ambient matrix Lie superalgebra `gl(2|1)`.
- `Papers.arxiv_2407_05581.Sl21`, `Papers.arxiv_2407_05581.sl21Grading`,
  `Papers.arxiv_2407_05581.instLieSuperalgebraSl21Grading`: `sl(2|1)` and its `ZMod 2`-graded
  Lie superalgebra structure.
- `Papers.arxiv_2407_05581.sl21E`, `Papers.arxiv_2407_05581.sl21F`,
  `Papers.arxiv_2407_05581.sl21H`, `Papers.arxiv_2407_05581.sl21Z`,
  `Papers.arxiv_2407_05581.sl21U0`, `Papers.arxiv_2407_05581.sl21U1`,
  `Papers.arxiv_2407_05581.sl21V0`, `Papers.arxiv_2407_05581.sl21V1`,
  `Papers.arxiv_2407_05581.sl21Basis`, `Papers.arxiv_2407_05581.finrank_sl21`: explicit
  `8`-element homogeneous basis and complex dimension `8`.

## Source correspondence

- Section 4.6 (`main.tex`, lines 797–801):
  matrix realization of `sl(2|1)` used by `ClassicalSuperWitness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti Superalgebra

open scoped Papers.arxiv_2407_05581

/-! ### Ambient matrix superalgebra `gl(2|1)` and supertrace kernel `sl(2|1)` -/

/-- Ambient `(2|1) × (2|1)` complex matrix space. -/
abbrev Mat21 := Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℂ

private lemma eq_zero_of_neg_eq_c {z : ℂ} (h : -z = z) : z = 0 :=
  (mul_eq_zero.mp (by linear_combination -h : (2 : ℂ) * z = 0)).resolve_left two_ne_zero

/-- Block parity sign `+1` on the even indices (`Fin 2`) and `-1` on the odd index (`Fin 1`). -/
@[expose] def paritySign : Fin 2 ⊕ Fin 1 → ℂ
  | .inl _ => 1
  | .inr _ => -1

private lemma paritySign_mul_self (i : Fin 2 ⊕ Fin 1) : paritySign i * paritySign i = 1 := by
  rcases i with i | i <;> simp [paritySign]

/-- Conjugation by `diag(1, 1, -1)` as a `ℂ`-linear involution on `(2|1) × (2|1)` matrices. -/
@[expose] def gl21Parity : Mat21 →ₗ[ℂ] Mat21 where
  toFun M := Matrix.of fun i j ↦ paritySign i * paritySign j * M i j
  map_add' A B := Matrix.ext fun i j ↦ by simp [mul_add]
  map_smul' c A := Matrix.ext fun i j ↦ by simp [RingHom.id_apply]; ring

private lemma gl21Parity_apply (M : Mat21) (i j : Fin 2 ⊕ Fin 1) :
    gl21Parity M i j = paritySign i * paritySign j * M i j := rfl

private lemma gl21Parity_gl21Parity (M : Mat21) : gl21Parity (gl21Parity M) = M :=
  Matrix.ext fun i j ↦ by
    simp only [gl21Parity_apply]
    calc paritySign i * paritySign j * (paritySign i * paritySign j * M i j)
        = (paritySign i * paritySign i) * (paritySign j * paritySign j) * M i j := by ring
      _ = M i j := by rw [paritySign_mul_self, paritySign_mul_self, one_mul, one_mul]

private theorem gl21Parity_comp_self : gl21Parity.comp gl21Parity = LinearMap.id :=
  LinearMap.ext gl21Parity_gl21Parity

private theorem gl21Parity_one : gl21Parity 1 = 1 := Matrix.ext fun i j ↦ by
  simp only [gl21Parity_apply, Matrix.one_apply]
  split_ifs with h
  · subst h; rw [paritySign_mul_self, one_mul]
  · simp

private theorem gl21Parity_mul (A B : Mat21) :
    gl21Parity (A * B) = gl21Parity A * gl21Parity B := Matrix.ext fun i j ↦ by
  simp only [gl21Parity_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc paritySign i * paritySign j * (A i k * B k j)
      = paritySign i * paritySign j * (paritySign k * paritySign k) * (A i k * B k j) := by
          rw [paritySign_mul_self, mul_one]
    _ = (paritySign i * paritySign k * A i k) * (paritySign k * paritySign j * B k j) := by ring

/-- The `ZMod 2`-grading on `M_{2|1}(ℂ)` induced by `gl21Parity`. -/
@[expose] def gl21Grading : ZMod 2 → Submodule ℂ Mat21 :=
  Superalgebra.involutionGrading gl21Parity

/-- Associative `ZMod 2`-graded algebra structure on `M_{2|1}(ℂ)` (`gl(2|1)`). -/
@[instance_reducible] noncomputable def gl21GradedAlg : GradedAlgebra gl21Grading :=
  { Superalgebra.decompositionInvolutionGrading gl21Parity_comp_self with
    one_mem := (mem_involutionGrading_zero_iff).mpr gl21Parity_one
    mul_mem := fun {i j A B} hA hB ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        change A * B ∈ involutionGrading gl21Parity _
      · rw [add_zero, mem_involutionGrading_zero_iff, gl21Parity_mul,
          mem_involutionGrading_zero_iff.mp hA, mem_involutionGrading_zero_iff.mp hB]
      · rw [zero_add, mem_involutionGrading_one_iff, gl21Parity_mul,
          mem_involutionGrading_zero_iff.mp hA, mem_involutionGrading_one_iff.mp hB, mul_neg]
      · rw [add_zero, mem_involutionGrading_one_iff, gl21Parity_mul,
          mem_involutionGrading_one_iff.mp hA, mem_involutionGrading_zero_iff.mp hB, neg_mul]
      · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_involutionGrading_zero_iff, gl21Parity_mul,
          mem_involutionGrading_one_iff.mp hA, mem_involutionGrading_one_iff.mp hB, neg_mul_neg] }

/-- Ambient Lie superalgebra `gl(2|1)` on `M_{2|1}(ℂ)`. -/
@[instance_reducible] noncomputable def gl21LieSuper :
    @LieSuperalgebra ℂ Mat21 _ _ _ gl21Grading gl21GradedAlg.toDecomposition :=
  @LieSuperalgebra.ofGradedAlgebra ℂ Mat21 _ _ _ gl21Grading gl21GradedAlg

/-- Even block-diagonal characterization of `gl21Grading 0`. -/
theorem mem_gl21Grading_zero_iff {M : Mat21} :
    M ∈ gl21Grading 0 ↔
      (∀ (a : Fin 2) (b : Fin 1), M (.inl a) (.inr b) = 0) ∧
      (∀ (a : Fin 1) (b : Fin 2), M (.inr a) (.inl b) = 0) := by
  rw [gl21Grading, mem_involutionGrading_zero_iff]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩, fun ⟨h01, h10⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  · have h1 := congrFun (congrFun h (.inl a)) (.inr b)
    simp only [gl21Parity_apply, paritySign, mul_neg, mul_one, neg_mul, one_mul] at h1
    exact eq_zero_of_neg_eq_c h1
  · have h1 := congrFun (congrFun h (.inr a)) (.inl b)
    simp only [gl21Parity_apply, paritySign, neg_mul, one_mul] at h1
    exact eq_zero_of_neg_eq_c h1
  · rcases i with i | i <;> rcases j with j | j <;> simp [gl21Parity_apply, paritySign, h01, h10]

/-- Odd off-diagonal characterization of `gl21Grading 1`. -/
theorem mem_gl21Grading_one_iff {M : Mat21} :
    M ∈ gl21Grading 1 ↔
      (∀ a b : Fin 2, M (.inl a) (.inl b) = 0) ∧
      (∀ a b : Fin 1, M (.inr a) (.inr b) = 0) := by
  rw [gl21Grading, mem_involutionGrading_one_iff]
  refine ⟨fun h ↦ ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩, fun ⟨h00, h11⟩ ↦ Matrix.ext fun i j ↦ ?_⟩
  · have h1 := congrFun (congrFun h (.inl a)) (.inl b)
    simp only [gl21Parity_apply, paritySign, one_mul, Matrix.neg_apply] at h1
    exact eq_zero_of_neg_eq_c h1.symm
  · have h1 := congrFun (congrFun h (.inr a)) (.inr b)
    simp only [gl21Parity_apply, paritySign, neg_mul, neg_neg, one_mul, Matrix.neg_apply] at h1
    exact eq_zero_of_neg_eq_c h1.symm
  · rcases i with i | i <;> rcases j with j | j <;> simp [gl21Parity_apply, paritySign, h00, h11]

/-- Supertrace functional `M₀₀ + M₁₁ - M₂₂` on `(2|1) × (2|1)` matrices. -/
@[expose] def strMat21 : Mat21 →ₗ[ℂ] ℂ where
  toFun M := M (.inl 0) (.inl 0) + M (.inl 1) (.inl 1) - M (.inr 0) (.inr 0)
  map_add' A B := by simp only [Matrix.add_apply]; ring
  map_smul' c A := by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Evaluation formula for `strMat21`. -/
@[simp] theorem strMat21_apply (M : Mat21) :
    strMat21 M = M (.inl 0) (.inl 0) + M (.inl 1) (.inl 1) - M (.inr 0) (.inr 0) := rfl

private theorem strMat21_gl21Parity (M : Mat21) : strMat21 (gl21Parity M) = strMat21 M := by
  simp [strMat21_apply, gl21Parity_apply, paritySign]

private theorem strMat21_eq_zero_of_mem_one {M : Mat21} (hM : M ∈ gl21Grading 1) :
    strMat21 M = 0 := by
  obtain ⟨h00, h11⟩ := mem_gl21Grading_one_iff.mp hM
  simp [strMat21_apply, h00, h11]

private theorem strMat21_supercommutator {i j : ZMod 2} {A B : Mat21}
    (hA : A ∈ gl21Grading i) (hB : B ∈ gl21Grading j) :
    strMat21 (supercommutator i j A B) = 0 := by
  have _ : GradedAlgebra gl21Grading := gl21GradedAlg
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · obtain ⟨hA01, hA10⟩ := mem_gl21Grading_zero_iff.mp hA
    obtain ⟨hB01, hB10⟩ := mem_gl21Grading_zero_iff.mp hB
    simp only [strMat21_apply, supercommutator_def, koszulSign_zero_left, one_smul,
      Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [hA01, hA10, hB01, hB10, mul_zero, add_zero]; ring
  · exact strMat21_eq_zero_of_mem_one (by simpa only [zero_add] using supercommutator_mem hA hB)
  · exact strMat21_eq_zero_of_mem_one (by simpa only [add_zero] using supercommutator_mem hA hB)
  · obtain ⟨hA00, hA11⟩ := mem_gl21Grading_one_iff.mp hA
    obtain ⟨hB00, hB11⟩ := mem_gl21Grading_one_iff.mp hB
    simp only [strMat21_apply, supercommutator_one_one, Matrix.add_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [hA00, hA11, hB00, hB11, mul_zero, zero_add]; ring

/-! ### The Lie superalgebra `sl(2|1)` -/

/-- An element of the classical simple Lie superalgebra `sl(2|1)` over `ℂ`, realized as a
`(2|1) × (2|1)` complex matrix with vanishing supertrace. -/
@[ext]
structure Sl21 where
  /-- The underlying `(2|1) × (2|1)` complex matrix. -/
  toMatrix : Mat21
  /-- The supertrace vanishes: `M₀₀ + M₁₁ - M₂₂ = 0`. -/
  str_eq_zero : strMat21 toMatrix = 0

/-- Injectivity of `Sl21.toMatrix`. -/
theorem Sl21.toMatrix_injective : Function.Injective Sl21.toMatrix := fun _ _ h ↦ Sl21.ext h

instance instAddCommGroupSl21 : AddCommGroup Sl21 where
  zero := ⟨0, by rw [map_zero]⟩
  add x y := ⟨x.toMatrix + y.toMatrix, by rw [map_add, x.str_eq_zero, y.str_eq_zero, add_zero]⟩
  neg x := ⟨-x.toMatrix, by rw [map_neg, x.str_eq_zero, neg_zero]⟩
  sub x y := ⟨x.toMatrix - y.toMatrix, by rw [map_sub, x.str_eq_zero, y.str_eq_zero, sub_zero]⟩
  nsmul n x := ⟨n • x.toMatrix, by rw [map_nsmul, x.str_eq_zero, smul_zero]⟩
  zsmul n x := ⟨n • x.toMatrix, by rw [map_zsmul, x.str_eq_zero, smul_zero]⟩
  add_assoc _ _ _ := Sl21.ext (add_assoc _ _ _); zero_add _ := Sl21.ext (zero_add _)
  add_zero _ := Sl21.ext (add_zero _); neg_add_cancel _ := Sl21.ext (neg_add_cancel _)
  add_comm _ _ := Sl21.ext (add_comm _ _); sub_eq_add_neg _ _ := Sl21.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := Sl21.ext (zero_smul ℕ _); nsmul_succ _ _ := Sl21.ext (succ_nsmul _ _)
  zsmul_zero' _ := Sl21.ext (zero_smul ℤ _)
  zsmul_succ' n a := Sl21.ext (SubNegMonoid.zsmul_succ' n a.toMatrix)
  zsmul_neg' n a := Sl21.ext (SubNegMonoid.zsmul_neg' n a.toMatrix)

instance instModuleSl21 : Module ℂ Sl21 where
  smul c x := ⟨c • x.toMatrix, by rw [map_smul, x.str_eq_zero, smul_zero]⟩
  one_smul _ := Sl21.ext (one_smul _ _); mul_smul _ _ _ := Sl21.ext (mul_smul _ _ _)
  smul_zero _ := Sl21.ext (smul_zero _); smul_add _ _ _ := Sl21.ext (smul_add _ _ _)
  add_smul _ _ _ := Sl21.ext (add_smul _ _ _); zero_smul _ := Sl21.ext (zero_smul ℂ _)

@[simp] theorem Sl21.toMatrix_zero : (0 : Sl21).toMatrix = 0 := rfl
@[simp] theorem Sl21.toMatrix_add (x y : Sl21) : (x + y).toMatrix = x.toMatrix + y.toMatrix := rfl
@[simp] theorem Sl21.toMatrix_neg (x : Sl21) : (-x).toMatrix = -x.toMatrix := rfl
@[simp] theorem Sl21.toMatrix_sub (x y : Sl21) : (x - y).toMatrix = x.toMatrix - y.toMatrix := rfl
@[simp] theorem Sl21.toMatrix_smul (c : ℂ) (x : Sl21) : (c • x).toMatrix = c • x.toMatrix := rfl

/-- The injective `ℂ`-linear embedding `Sl21 →ₗ[ℂ] Mat21`. -/
@[expose] def Sl21.toMatrixLinearMap : Sl21 →ₗ[ℂ] Mat21 where
  toFun := Sl21.toMatrix; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- Evaluation of `Sl21.toMatrixLinearMap`. -/
@[simp] theorem Sl21.toMatrixLinearMap_apply (x : Sl21) :
    Sl21.toMatrixLinearMap x = x.toMatrix := rfl

instance instFiniteDimensionalSl21 : FiniteDimensional ℂ Sl21 :=
  FiniteDimensional.of_injective Sl21.toMatrixLinearMap Sl21.toMatrix_injective

/-- Block parity involution `gl21Parity` restricted to `sl(2|1)`. -/
@[expose] def sl21Parity : Sl21 →ₗ[ℂ] Sl21 where
  toFun x := ⟨gl21Parity x.toMatrix, by rw [strMat21_gl21Parity, x.str_eq_zero]⟩
  map_add' _ _ := Sl21.ext (map_add _ _ _)
  map_smul' _ _ := Sl21.ext (map_smul _ _ _)

/-- Involution identity `sl21Parity ∘ₗ sl21Parity = id`. -/
theorem sl21Parity_comp_self : sl21Parity.comp sl21Parity = LinearMap.id :=
  LinearMap.ext fun x ↦ Sl21.ext (gl21Parity_gl21Parity x.toMatrix)

/-- The `ZMod 2`-grading on `sl(2|1)` into even block-diagonal and odd off-diagonal matrices. -/
@[expose] def sl21Grading : ZMod 2 → Submodule ℂ Sl21 :=
  Superalgebra.involutionGrading sl21Parity

/-- Definitional unfolding of `sl21Grading`. -/
theorem sl21Grading_def : sl21Grading = Superalgebra.involutionGrading sl21Parity := by rfl

/-- Membership in `sl21Grading i` reduces to membership of `x.toMatrix` in `gl21Grading i`. -/
@[simp, grind =]
theorem mem_sl21Grading_iff {i : ZMod 2} {x : Sl21} :
    x ∈ sl21Grading i ↔ x.toMatrix ∈ gl21Grading i := by
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [sl21Grading, mem_involutionGrading_zero_iff, gl21Grading, mem_involutionGrading_zero_iff]
    exact ⟨fun h ↦ congrArg Sl21.toMatrix h, fun h ↦ Sl21.ext h⟩
  · rw [sl21Grading, mem_involutionGrading_one_iff, gl21Grading, mem_involutionGrading_one_iff]
    exact ⟨fun h ↦ congrArg Sl21.toMatrix h, fun h ↦ Sl21.ext h⟩

noncomputable instance instDecompositionSl21Grading : DirectSum.Decomposition sl21Grading :=
  Superalgebra.decompositionInvolutionGrading sl21Parity_comp_self

/-- Supertrace vanishing for `gl(2|1)` brackets of `sl(2|1)` elements. -/
theorem strMat21_gl21Bracket (x y : Sl21) :
    strMat21 (gl21LieSuper.bracket x.toMatrix y.toMatrix) = 0 := by
  have _ : GradedAlgebra gl21Grading := gl21GradedAlg
  rw [← @proj_zero_add_proj_one _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition x.toMatrix,
    ← @proj_zero_add_proj_one _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition y.toMatrix]
  simp only [map_add, LinearMap.add_apply]
  have hp {p q : ZMod 2} : strMat21 (gl21LieSuper.bracket
      (@proj _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition p x.toMatrix)
      (@proj _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition q y.toMatrix)) = 0 := by
    rw [gl21LieSuper, @LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem ℂ Mat21 _ _ _
      gl21Grading gl21GradedAlg p q _ _
      (@proj_mem _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition p x.toMatrix)
      (@proj_mem _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition q y.toMatrix)]
    exact strMat21_supercommutator
      (@proj_mem _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition p x.toMatrix)
      (@proj_mem _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition q y.toMatrix)
  rw [hp, hp, hp, hp, add_zero, add_zero]

/-- The superbracket on `sl(2|1)` restricted from `gl(2|1)`. -/
@[expose] noncomputable def sl21Bracket : Sl21 →ₗ[ℂ] Sl21 →ₗ[ℂ] Sl21 :=
  LinearMap.mk₂ ℂ (fun x y ↦ ⟨gl21LieSuper.bracket x.toMatrix y.toMatrix, strMat21_gl21Bracket x y⟩)
    (fun _ _ _ ↦ Sl21.ext (by simp)) (fun _ _ _ ↦ Sl21.ext (by simp))
    (fun _ _ _ ↦ Sl21.ext (by simp)) (fun _ _ _ ↦ Sl21.ext (by simp))

noncomputable instance instLieSuperalgebraSl21Grading : LieSuperalgebra ℂ sl21Grading where
  bracket := sl21Bracket
  bracket_mem_grading := fun {_ _ _ _} hx hy ↦
    mem_sl21Grading_iff.mpr (@LieSuperalgebra.bracket_mem_grading _ _ _ _ _ gl21Grading
      gl21GradedAlg.toDecomposition gl21LieSuper _ _ _ _
      (mem_sl21Grading_iff.mp hx) (mem_sl21Grading_iff.mp hy))
  bracket_skew := fun {i j x y} hx hy ↦ Sl21.ext <| by
    have hs := @LieSuperalgebra.bracket_skew _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition
      gl21LieSuper i j x.toMatrix y.toMatrix
      (mem_sl21Grading_iff.mp hx) (mem_sl21Grading_iff.mp hy)
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simpa [sl21Bracket, h] using hs
  bracket_jacobi := fun {i j x y} z hx hy ↦ Sl21.ext <| by
    have hj := @LieSuperalgebra.bracket_jacobi _ _ _ _ _ gl21Grading gl21GradedAlg.toDecomposition
      gl21LieSuper i j x.toMatrix y.toMatrix z.toMatrix
      (mem_sl21Grading_iff.mp hx) (mem_sl21Grading_iff.mp hy)
    rcases Int.units_eq_one_or (koszulSign i j) with h | h <;> simpa [sl21Bracket, h] using hj

/-- On homogeneous elements of `sl(2|1)`, the superbracket matrix is `supercommutator`. -/
theorem toMatrix_sl21Bracket_of_mem {i j : ZMod 2} {x y : Sl21}
    (hx : x ∈ sl21Grading i) (hy : y ∈ sl21Grading j) :
    (LieSuperalgebra.bracket sl21Grading x y).toMatrix =
      supercommutator i j x.toMatrix y.toMatrix :=
  @LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem ℂ Mat21 _ _ _ gl21Grading gl21GradedAlg
    i j x.toMatrix y.toMatrix (mem_sl21Grading_iff.mp hx) (mem_sl21Grading_iff.mp hy)

/-! ### Explicit `8`-element homogeneous basis -/

/-- Even basis matrix `E = E_{01}` in `sl(2|1)`. -/
def sl21E : Sl21 := ⟨Matrix.single (.inl 0) (.inl 1) 1, by simp⟩
/-- Even basis matrix `F = E_{10}` in `sl(2|1)`. -/
def sl21F : Sl21 := ⟨Matrix.single (.inl 1) (.inl 0) 1, by simp⟩
/-- Even basis matrix `H = E_{00} - E_{11}` in `sl(2|1)`. -/
def sl21H : Sl21 :=
  ⟨Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inl 1) (.inl 1) 1, by simp⟩
/-- Central even basis matrix `Z = E_{00} + E_{11} + 2 E_{22}` in `sl(2|1)`. -/
def sl21Z : Sl21 :=
  ⟨Matrix.single (.inl 0) (.inl 0) 1 + Matrix.single (.inl 1) (.inl 1) 1 +
    Matrix.single (.inr 0) (.inr 0) 2, by simp; ring⟩
/-- Odd basis matrix `U₀ = E_{02}` in `sl(2|1)`. -/
def sl21U0 : Sl21 := ⟨Matrix.single (.inl 0) (.inr 0) 1, by simp⟩
/-- Odd basis matrix `U₁ = E_{12}` in `sl(2|1)`. -/
def sl21U1 : Sl21 := ⟨Matrix.single (.inl 1) (.inr 0) 1, by simp⟩
/-- Odd basis matrix `V₀ = E_{20}` in `sl(2|1)`. -/
def sl21V0 : Sl21 := ⟨Matrix.single (.inr 0) (.inl 0) 1, by simp⟩
/-- Odd basis matrix `V₁ = E_{21}` in `sl(2|1)`. -/
def sl21V1 : Sl21 := ⟨Matrix.single (.inr 0) (.inl 1) 1, by simp⟩

@[simp] theorem sl21E_toMatrix : sl21E.toMatrix = Matrix.single (.inl 0) (.inl 1) 1 := by rfl
@[simp] theorem sl21F_toMatrix : sl21F.toMatrix = Matrix.single (.inl 1) (.inl 0) 1 := by rfl
@[simp] theorem sl21H_toMatrix :
    sl21H.toMatrix = Matrix.single (.inl 0) (.inl 0) 1 - Matrix.single (.inl 1) (.inl 1) 1 := by rfl
@[simp] theorem sl21Z_toMatrix :
    sl21Z.toMatrix = Matrix.single (.inl 0) (.inl 0) 1 + Matrix.single (.inl 1) (.inl 1) 1 +
      Matrix.single (.inr 0) (.inr 0) 2 := by rfl
@[simp] theorem sl21U0_toMatrix : sl21U0.toMatrix = Matrix.single (.inl 0) (.inr 0) 1 := by rfl
@[simp] theorem sl21U1_toMatrix : sl21U1.toMatrix = Matrix.single (.inl 1) (.inr 0) 1 := by rfl
@[simp] theorem sl21V0_toMatrix : sl21V0.toMatrix = Matrix.single (.inr 0) (.inl 0) 1 := by rfl
@[simp] theorem sl21V1_toMatrix : sl21V1.toMatrix = Matrix.single (.inr 0) (.inl 1) 1 := by rfl

/-- `sl21E` lies in `sl21Grading 0`. -/
theorem sl21E_mem_zero : sl21E ∈ sl21Grading 0 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_zero_iff.mpr ⟨by simp [sl21E], by simp [sl21E]⟩
/-- `sl21F` lies in `sl21Grading 0`. -/
theorem sl21F_mem_zero : sl21F ∈ sl21Grading 0 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_zero_iff.mpr ⟨by simp [sl21F], by simp [sl21F]⟩
/-- `sl21H` lies in `sl21Grading 0`. -/
theorem sl21H_mem_zero : sl21H ∈ sl21Grading 0 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_zero_iff.mpr ⟨by simp [sl21H], by simp [sl21H]⟩
/-- `sl21Z` lies in `sl21Grading 0`. -/
theorem sl21Z_mem_zero : sl21Z ∈ sl21Grading 0 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_zero_iff.mpr ⟨by simp [sl21Z], by simp [sl21Z]⟩
/-- `sl21U0` lies in `sl21Grading 1`. -/
theorem sl21U0_mem_one : sl21U0 ∈ sl21Grading 1 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_one_iff.mpr ⟨by simp [sl21U0], by simp [sl21U0]⟩
/-- `sl21U1` lies in `sl21Grading 1`. -/
theorem sl21U1_mem_one : sl21U1 ∈ sl21Grading 1 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_one_iff.mpr ⟨by simp [sl21U1], by simp [sl21U1]⟩
/-- `sl21V0` lies in `sl21Grading 1`. -/
theorem sl21V0_mem_one : sl21V0 ∈ sl21Grading 1 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_one_iff.mpr ⟨by simp [sl21V0], by simp [sl21V0]⟩
/-- `sl21V1` lies in `sl21Grading 1`. -/
theorem sl21V1_mem_one : sl21V1 ∈ sl21Grading 1 :=
  mem_sl21Grading_iff.mpr <| mem_gl21Grading_one_iff.mpr ⟨by simp [sl21V1], by simp [sl21V1]⟩

/-- The `8`-element homogeneous family indexing the standard basis of `sl(2|1)`. -/
def sl21BasisVec : Fin 8 → Sl21
  | 0 => sl21E | 1 => sl21F | 2 => sl21H | 3 => sl21Z
  | 4 => sl21U0 | 5 => sl21U1 | 6 => sl21V0 | 7 => sl21V1

/-- Coordinate expansion of an arbitrary `x : Sl21` in terms of `sl21BasisVec`. -/
theorem sl21_eq_sum_coords (x : Sl21) :
    x = x.toMatrix (.inl 0) (.inl 1) • sl21E + x.toMatrix (.inl 1) (.inl 0) • sl21F +
      ((2⁻¹ : ℂ) * (x.toMatrix (.inl 0) (.inl 0) - x.toMatrix (.inl 1) (.inl 1))) • sl21H +
      ((2⁻¹ : ℂ) * (x.toMatrix (.inl 0) (.inl 0) + x.toMatrix (.inl 1) (.inl 1))) • sl21Z +
      x.toMatrix (.inl 0) (.inr 0) • sl21U0 + x.toMatrix (.inl 1) (.inr 0) • sl21U1 +
      x.toMatrix (.inr 0) (.inl 0) • sl21V0 + x.toMatrix (.inr 0) (.inl 1) • sl21V1 := by
  have hstr : x.toMatrix (.inr 0) (.inr 0) =
      x.toMatrix (.inl 0) (.inl 0) + x.toMatrix (.inl 1) (.inl 1) := by
    have h := x.str_eq_zero; rw [strMat21_apply] at h; linear_combination -h
  apply Sl21.ext; ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [sl21E, sl21F, sl21H, sl21Z, sl21U0, sl21U1, sl21V0, sl21V1, hstr] <;> ring

private lemma sl21_linearIndependent : LinearIndependent ℂ sl21BasisVec := by
  rw [Fintype.linearIndependent_iff]; intro c hsum k
  have hmat := congrArg Sl21.toMatrix hsum
  simp only [Fin.sum_univ_eight, Sl21.toMatrix_add, Sl21.toMatrix_smul, Sl21.toMatrix_zero,
    sl21BasisVec] at hmat
  have atEntry (r s) := congrFun (congrFun hmat r) s
  have e01 := atEntry (.inl 0) (.inl 1); have e10 := atEntry (.inl 1) (.inl 0)
  have e00 := atEntry (.inl 0) (.inl 0); have e11 := atEntry (.inl 1) (.inl 1)
  have e02 := atEntry (.inl 0) (.inr 0); have e12 := atEntry (.inl 1) (.inr 0)
  have e20 := atEntry (.inr 0) (.inl 0); have e21 := atEntry (.inr 0) (.inl 1)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, sl21E, sl21F,
    sl21H, sl21Z, sl21U0, sl21U1, sl21V0, sl21V1, Matrix.sub_apply, Matrix.single_apply,
    Sum.inl.injEq, reduceCtorEq, Fin.isValue, and_self, ↓reduceIte, mul_one, mul_zero, add_zero,
    zero_add, sub_zero, zero_sub, mul_neg, and_false, Fin.reduceEq, and_true]
    at e01 e10 e00 e11 e02 e12 e20 e21
  have hc2 : c 2 = 0 := by linear_combination (2⁻¹ : ℂ) * (e00 - e11)
  have hc3 : c 3 = 0 := by linear_combination (2⁻¹ : ℂ) * (e00 + e11)
  fin_cases k <;> assumption

/-- Explicit `8`-element `ℂ`-basis of `sl(2|1)`. -/
noncomputable def sl21Basis : Module.Basis (Fin 8) ℂ Sl21 :=
  Module.Basis.mk sl21_linearIndependent fun x _ ↦ by
    rw [sl21_eq_sum_coords x]
    have m (k : Fin 8) (c : ℂ) : c • sl21BasisVec k ∈ Submodule.span ℂ (Set.range sl21BasisVec) :=
      Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.add_mem _ (m 0 _) (m 1 _)) (m 2 _)) (m 3 _)) (m 4 _)) (m 5 _)) (m 6 _))
      (m 7 _)

/-- `sl(2|1)` has complex dimension `8`. -/
theorem finrank_sl21 : Module.finrank ℂ Sl21 = 8 := by
  rw [Module.finrank_eq_card_basis sl21Basis, Fintype.card_fin]

end Papers.arxiv_2407_05581
