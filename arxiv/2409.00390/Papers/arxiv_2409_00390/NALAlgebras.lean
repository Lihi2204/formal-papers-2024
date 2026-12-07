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

public import Papers.arxiv_2409_00390.Defs
public import Papers.arxiv_2409_00390.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Basic

/-!
# Nearly Associative `L`-Algebras (`NAL`-Algebras)

Formalization of Section 4 (Part 1: Definition 4.1, Remarks 4.2, 4.4, 4.6, and Examples 4.3, 4.5)
of E. Barreiro, S. Benayadi, and C. Rizzo (`arXiv:2409.00390v2`),
`main.tex` lines `965–1020`, under standard Lean axioms. For
Propositions 4.7–4.17 and Corollaries 4.10–4.14, see `Papers.arxiv_2409_00390.NALStructure`.
Errata: none in Section 4.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative

/-! ### 1. Definition, operator characterizations, and associative separations -/

/-- Definition 4.1 (`main.tex:970`): equational characterization of `IsNALAlgebra`. -/
theorem isNALAlgebra_iff_laws (A : Type*) [Mul A] : IsNALAlgebra A ↔
    (∀ x y z : A, x * y * z = y * (z * x)) ∧ (∀ x y z : A, x * (y * z) = y * (x * z)) := by
  rw [isNALAlgebra_iff, isNearlyAssociative_iff, isLAlgebra_iff]

/-- Operator form of Definition 4.1 via `LinearMap.mulLeft` and `LinearMap.mulRight`. -/
theorem isNALAlgebra_iff_operator_laws (K A : Type*) [CommSemiring K]
    [NonUnitalNonAssocSemiring A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] :
    IsNALAlgebra A ↔ (∀ x y : A, LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y =
        LinearMap.mulRight K y ∘ₗ LinearMap.mulRight K x) ∧
      (∀ x y : A, LinearMap.mulLeft K x ∘ₗ LinearMap.mulLeft K y =
        LinearMap.mulLeft K y ∘ₗ LinearMap.mulLeft K x) := by
  rw [isNALAlgebra_iff, isNearlyAssociative_iff_mulLeft_comp K,
    NearlyAssociative.isLAlgebra_iff_mulLeft_comm K]

/-- Remark 4.2 (`main.tex:979`): strictness of `IsNALAlgebra`. -/
theorem nal_strict_subclass_witnesses :
    (IsNearlyAssociative SixDimNearlyAssoc ∧ ¬ IsLAlgebra SixDimNearlyAssoc) ∧
      (IsLAlgebra ThreeDimBicommutative ∧ ¬ IsNearlyAssociative ThreeDimBicommutative) :=
  ⟨⟨example_nearlyAssoc_not_lr.1, example_nearlyAssoc_not_lr.2.1⟩,
    ⟨example_lr_not_nearlyAssoc.1.toIsLAlgebra, example_lr_not_nearlyAssoc.2⟩⟩

/-- Remark 4.4 (`main.tex:998`, part 1): every associative `LR`-algebra is a `NAL`-algebra. -/
theorem isNALAlgebra_of_associative_isLRAlgebra {A : Type*} [NonUnitalRing A] [IsLRAlgebra A] :
    IsNALAlgebra A :=
  { toIsNearlyAssociative := isNearlyAssociative_of_associative_isLRAlgebra
    toIsLAlgebra := inferInstance }

private def ExteriorPlusThree : Type := Fin 7 → ℚ
private instance : AddCommGroup ExteriorPlusThree := inferInstanceAs (AddCommGroup (Fin 7 → ℚ))
private instance : Module ℚ ExteriorPlusThree := inferInstanceAs (Module ℚ (Fin 7 → ℚ))
private def ext3MulOp (x y : ExteriorPlusThree) : ExteriorPlusThree
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => x 1 * y 2 - x 2 * y 1 | 4 => x 2 * y 0 - x 0 * y 2
  | 5 => x 0 * y 1 - x 1 * y 0
  | 6 => x 0 * y 3 + x 1 * y 4 + x 2 * y 5 + x 3 * y 0 + x 4 * y 1 + x 5 * y 2
private instance : Mul ExteriorPlusThree := ⟨ext3MulOp⟩
@[simp] private lemma ext3_0 (i : Fin 7) : (0 : ExteriorPlusThree) i = 0 := rfl
@[simp] private lemma ext3_a (x y : ExteriorPlusThree) (i : Fin 7) : (x + y) i = x i + y i := rfl
@[simp] private lemma ext3_s (r : ℚ) (x : ExteriorPlusThree) (i : Fin 7) :
    (r • x) i = r * x i := rfl
@[simp] private lemma ext3_m (x y : ExteriorPlusThree) (i : Fin 7) :
    (x * y) i = ext3MulOp x y i := rfl
private instance : NonUnitalRing ExteriorPlusThree where
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [ext3MulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [ext3MulOp]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [ext3MulOp] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [ext3MulOp] <;> ring
  mul_assoc _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [ext3MulOp]); ring
private instance : IsScalarTower ℚ ExteriorPlusThree ExteriorPlusThree :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [ext3MulOp] <;> ring⟩
private instance : SMulCommClass ℚ ExteriorPlusThree ExteriorPlusThree :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [ext3MulOp] <;> ring⟩

private def equivFunExt3 : ExteriorPlusThree ≃ₗ[ℚ] (Fin 7 → ℚ) :=
  { toFun := fun x i ↦ x i, invFun := fun x i ↦ x i, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
private instance : Module.Finite ℚ ExteriorPlusThree := Module.Finite.equiv equivFunExt3.symm

/-- Remark 4.4 (`main.tex:998`, part 2): associative nearly associative `⋀⁺(ℚ³)` not `LR`. -/
theorem exists_associative_nearlyAssociative_not_isLRAlgebra :
    ∃ (A : Type) (_ : NonUnitalRing A) (_ : Module ℚ A) (_ : IsScalarTower ℚ A A)
      (_ : SMulCommClass ℚ A A) (_ : Module.Finite ℚ A),
      IsNearlyAssociative A ∧ ¬ IsLRAlgebra A := by
  refine ⟨ExteriorPlusThree, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    ⟨fun _ _ _ ↦ funext fun i ↦ by (fin_cases i <;> simp [ext3MulOp]); ring⟩, fun hlr ↦ ?_⟩
  let e₀ : ExteriorPlusThree := fun i ↦ if i = 0 then 1 else 0
  let e₁ : ExteriorPlusThree := fun i ↦ if i = 1 then 1 else 0
  let e₂ : ExteriorPlusThree := fun i ↦ if i = 2 then 1 else 0
  have h6 : ext3MulOp e₀ (ext3MulOp e₁ e₂) 6 = ext3MulOp e₁ (ext3MulOp e₀ e₂) 6 :=
    congrFun (hlr.left_comm_mul e₀ e₁ e₂) 6
  simp only [ext3MulOp, e₀, e₁, e₂] at h6; norm_num at h6

/-- Remark 4.6 (`rmk: NAL-alg is R-alg`, `main.tex:1017`): `NAL` implies `R` and `LR`. -/
theorem nal_isRAlgebra_and_isLRAlgebra (A : Type*) [Mul A] [IsNALAlgebra A] :
    IsRAlgebra A ∧ IsLRAlgebra A := ⟨IsNALAlgebra.toIsRAlgebra, IsNALAlgebra.toIsLRAlgebra⟩

/-! ### 2. Example 4.3: Associative `4`-dimensional `NAL`-algebra via `TauCeti.heisenberg` -/

/-- Carrier for Example 4.3 (`ex: NAL-algebra associaitve`, `main.tex:985`). -/
@[expose] def HeisenbergNAL (K : Type*) [CommRing K] : Type _ := TauCeti.heisenberg K × K

namespace HeisenbergNAL
section Algebraic
variable {K : Type*} [CommRing K]
/-- Constructor from `TauCeti.heisenberg K × K` into `HeisenbergNAL K`. -/
@[expose] def mk (p : TauCeti.heisenberg K × K) : HeisenbergNAL K := p
/-- Underlying pair in `TauCeti.heisenberg K × K`. -/
@[expose] def val (a : HeisenbergNAL K) : TauCeti.heisenberg K × K := a
/-- Extensionality for `HeisenbergNAL K`. -/
@[ext] theorem ext {a b : HeisenbergNAL K} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b :=
  Prod.ext h1 h2
instance instAddCommGroup : AddCommGroup (HeisenbergNAL K) :=
  inferInstanceAs (AddCommGroup (TauCeti.heisenberg K × K))
instance instModule : Module K (HeisenbergNAL K) :=
  inferInstanceAs (Module K (TauCeti.heisenberg K × K))
instance instNontrivial [Nontrivial K] : Nontrivial (HeisenbergNAL K) :=
  inferInstanceAs (Nontrivial (TauCeti.heisenberg K × K))
/-- Bilinear form `φ` on `TauCeti.heisenberg K` with `φ(X,X) = φ(X,Y) = φ(Y,Y) = 1`, `φ(-,Z) = 0`.
-/
@[expose] def phi (x y : TauCeti.heisenberg K) : K :=
  (TauCeti.heisenbergEquivFun K x 0 + TauCeti.heisenbergEquivFun K x 1) *
    (TauCeti.heisenbergEquivFun K y 0 + TauCeti.heisenbergEquivFun K y 1)
/-- Matrix-entry evaluation of `HeisenbergNAL.phi`. -/
@[simp, grind =] theorem phi_apply (x y : TauCeti.heisenberg K) :
    phi x y = ((x : Matrix (Fin 3) (Fin 3) K) 0 1 + (x : Matrix (Fin 3) (Fin 3) K) 1 2) *
      ((y : Matrix (Fin 3) (Fin 3) K) 0 1 + (y : Matrix (Fin 3) (Fin 3) K) 1 2) := by
  simp [phi, TauCeti.heisenbergEquivFun_apply]
/-- Multiplication on `HeisenbergNAL K`: `(x, v) * (y, w) = (⁅x, y⁆, φ x y)`. -/
@[expose] def mulOp (a b : HeisenbergNAL K) : HeisenbergNAL K := (⁅a.1, b.1⁆, phi a.1 b.1)
instance instMul : Mul (HeisenbergNAL K) := ⟨mulOp⟩
/-- First component of multiplication in `HeisenbergNAL K`. -/
@[simp, grind =] theorem mul_fst (a b : HeisenbergNAL K) : (a * b).1 = ⁅a.1, b.1⁆ := by rfl
/-- Second component of multiplication in `HeisenbergNAL K`. -/
@[simp, grind =] theorem mul_snd (a b : HeisenbergNAL K) : (a * b).2 = phi a.1 b.1 := by rfl
@[simp] private lemma z2 : (0 : HeisenbergNAL K).2 = 0 := rfl
@[simp] private lemma a1 (a b : HeisenbergNAL K) : (a + b).1 = a.1 + b.1 := rfl
@[simp] private lemma a2 (a b : HeisenbergNAL K) : (a + b).2 = a.2 + b.2 := rfl
@[simp] private lemma s1 (r : K) (a : HeisenbergNAL K) : (r • a).1 = r • a.1 := rfl
@[simp] private lemma s2 (r : K) (a : HeisenbergNAL K) : (r • a).2 = r • a.2 := rfl
instance instNonUnitalRing : NonUnitalRing (HeisenbergNAL K) where
  __ := instAddCommGroup; __ := instMul
  zero_mul a := ext (zero_lie a.1) (by
    change phi (0 : TauCeti.heisenberg K) a.1 = (0 : HeisenbergNAL K).2
    simp [phi_apply, ZeroMemClass.coe_zero])
  mul_zero a := ext (lie_zero a.1) (by
    change phi a.1 (0 : TauCeti.heisenberg K) = (0 : HeisenbergNAL K).2
    simp [phi_apply, ZeroMemClass.coe_zero])
  left_distrib a b c := ext (lie_add a.1 b.1 c.1)
    (by simp only [mul_snd, a2, a1, phi_apply, AddMemClass.coe_add, Matrix.add_apply]; ring)
  right_distrib a b c := ext (add_lie a.1 b.1 c.1)
    (by simp only [mul_snd, a2, a1, phi_apply, AddMemClass.coe_add, Matrix.add_apply]; ring)
  mul_assoc a b c := ext ((TauCeti.lie_lie_heisenberg_eq_zero a.1 b.1 c.1).trans
    (TauCeti.lie_lie_heisenberg_eq_zero' a.1 b.1 c.1).symm) (by
      simp only [mul_snd, mul_fst]; rw [TauCeti.lie_eq_smul_heisenbergZ,
        TauCeti.lie_eq_smul_heisenbergZ]; simp [phi_apply, SetLike.val_smul])
instance instIsScalarTower : IsScalarTower K (HeisenbergNAL K) (HeisenbergNAL K) where
  smul_assoc r a b := ext (smul_lie r a.1 b.1) (by
    simp only [mul_snd, s2, s1, phi_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)
instance instSMulCommClass : SMulCommClass K (HeisenbergNAL K) (HeisenbergNAL K) where
  smul_comm r a b := ext (lie_smul r a.1 b.1).symm (by
    simp only [mul_snd, s2, s1, phi_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]; ring)
instance instIsNALAlgebra : IsNALAlgebra (HeisenbergNAL K) where
  nearly_assoc a b c := ext ((TauCeti.lie_lie_heisenberg_eq_zero a.1 b.1 c.1).trans
    (TauCeti.lie_lie_heisenberg_eq_zero' b.1 c.1 a.1).symm) (by
      simp only [mul_snd, mul_fst]; rw [TauCeti.lie_eq_smul_heisenbergZ,
        TauCeti.lie_eq_smul_heisenbergZ]; simp [phi_apply, SetLike.val_smul])
  left_comm_mul a b c := ext ((TauCeti.lie_lie_heisenberg_eq_zero' a.1 b.1 c.1).trans
    (TauCeti.lie_lie_heisenberg_eq_zero' b.1 a.1 c.1).symm) (by
      simp only [mul_snd, mul_fst]; rw [TauCeti.lie_eq_smul_heisenbergZ,
        TauCeti.lie_eq_smul_heisenbergZ]; simp [phi_apply, SetLike.val_smul])
instance instModuleFree : Module.Free K (HeisenbergNAL K) :=
  let _ : Module.Free K (TauCeti.heisenberg K) :=
    Module.Free.of_equiv (TauCeti.heisenbergEquivFun K).symm
  inferInstanceAs (Module.Free K (TauCeti.heisenberg K × K))
instance instModuleFinite : Module.Finite K (HeisenbergNAL K) :=
  let _ : Module.Finite K (TauCeti.heisenberg K) :=
    Module.Finite.equiv (TauCeti.heisenbergEquivFun K).symm
  inferInstanceAs (Module.Finite K (TauCeti.heisenberg K × K))
end Algebraic
/-- Verification of `φ` on `(X, Y, Z)` from Example 4.3. -/
theorem phi_basis_values (K : Type*) [CommRing K] :
    phi (TauCeti.heisenbergX K) (TauCeti.heisenbergX K) = 1 ∧
      phi (TauCeti.heisenbergX K) (TauCeti.heisenbergY K) = 1 ∧
      phi (TauCeti.heisenbergY K) (TauCeti.heisenbergY K) = 1 ∧
      (∀ x : TauCeti.heisenberg K,
        phi x (TauCeti.heisenbergZ K) = 0 ∧ phi (TauCeti.heisenbergZ K) x = 0) := by
  refine ⟨?_, ?_, ?_, fun x ↦ ⟨?_, ?_⟩⟩ <;> simp
/-- Example 4.3 (`ex: NAL-algebra associaitve`): `4`-dim associative noncommutative `NAL`-alg. -/
theorem noncomm_and_assoc :
    IsNALAlgebra (HeisenbergNAL ℚ) ∧ (∀ a b c : HeisenbergNAL ℚ, associator a b c = 0) ∧
      (∃ a b : HeisenbergNAL ℚ, a * b ≠ b * a) ∧ Module.finrank ℚ (HeisenbergNAL ℚ) = 4 := by
  refine ⟨inferInstance, fun a b c ↦ by simp [associator_apply, mul_assoc],
    ⟨(TauCeti.heisenbergX ℚ, 0), (TauCeti.heisenbergY ℚ, 0), fun h ↦ ?_⟩, ?_⟩
  · have h1 : ⁅TauCeti.heisenbergX ℚ, TauCeti.heisenbergY ℚ⁆ =
        ⁅TauCeti.heisenbergY ℚ, TauCeti.heisenbergX ℚ⁆ := congrArg Prod.fst h
    rw [TauCeti.lie_heisenbergX_heisenbergY, TauCeti.lie_heisenbergY_heisenbergX] at h1
    have h2 : (2 : ℚ) • TauCeti.heisenbergZ ℚ = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
    exact TauCeti.heisenbergZ_ne_zero (by simpa [smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) h2)
  · have _ : FiniteDimensional ℚ (TauCeti.heisenberg ℚ) :=
      (TauCeti.heisenbergEquivFun ℚ).symm.finiteDimensional
    exact (Module.finrank_prod (R := ℚ)).trans <| by
      rw [TauCeti.finrank_heisenberg, Module.finrank_self]
end HeisenbergNAL

/-! ### 3. Example 4.5: Nonassociative `6`-dimensional `NAL`-algebra `NonAssocNAL` -/

/-- Six-dimensional nonassociative `NAL`-algebra over `ℚ` (`ex: NAL-algebra`, `main.tex:1005`). -/
@[expose] def NonAssocNAL : Type := Fin 6 → ℚ
namespace NonAssocNAL
instance instAddCommGroup : AddCommGroup NonAssocNAL := inferInstanceAs (AddCommGroup (Fin 6 → ℚ))
instance instModule : Module ℚ NonAssocNAL := inferInstanceAs (Module ℚ (Fin 6 → ℚ))
instance instNontrivial : Nontrivial NonAssocNAL := inferInstanceAs (Nontrivial (Fin 6 → ℚ))
/-- Bilinear multiplication on `NonAssocNAL`. -/
@[expose] def mulOp (x y : NonAssocNAL) : NonAssocNAL
  | 0 => 0 | 1 => 0 | 2 => x 0 * y 1 | 3 => x 1 * y 0 | 4 => x 1 * y 1
  | 5 => x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 3 * y 1 + 2 * x 1 * y 3 + 2 * x 2 * y 1
instance instMul : Mul NonAssocNAL := ⟨mulOp⟩
/-- Coordinate formula for multiplication in `NonAssocNAL`. -/
@[simp, grind =] theorem mul_apply (x y : NonAssocNAL) (i : Fin 6) :
    (x * y) i = mulOp x y i := by rfl
/-- Coordinate evaluation of `0` in `NonAssocNAL`. -/
@[simp, grind =] theorem zero_apply (i : Fin 6) : (0 : NonAssocNAL) i = 0 := by rfl
/-- Coordinate evaluation of `+` in `NonAssocNAL`. -/
@[simp, grind =] theorem add_apply (x y : NonAssocNAL) (i : Fin 6) :
    (x + y) i = x i + y i := by rfl
/-- Coordinate evaluation of `-` (subtraction) in `NonAssocNAL`. -/
@[simp, grind =] theorem sub_apply (x y : NonAssocNAL) (i : Fin 6) :
    (x - y) i = x i - y i := by rfl
/-- Coordinate evaluation of `-` (negation) in `NonAssocNAL`. -/
@[simp, grind =] theorem neg_apply (x : NonAssocNAL) (i : Fin 6) : (-x) i = -x i := by rfl
/-- Coordinate evaluation of `•` in `NonAssocNAL`. -/
@[simp, grind =] theorem smul_apply (r : ℚ) (x : NonAssocNAL) (i : Fin 6) :
    (r • x) i = r * x i := by rfl
/-- Explicit coordinate formulas for multiplication in `NonAssocNAL`. -/
theorem mul_coords (x y : NonAssocNAL) :
    (x * y) 0 = 0 ∧ (x * y) 1 = 0 ∧ (x * y) 2 = x 0 * y 1 ∧ (x * y) 3 = x 1 * y 0 ∧
      (x * y) 4 = x 1 * y 1 ∧
      (x * y) 5 = x 0 * y 4 + x 4 * y 0 + x 1 * y 2 + x 3 * y 1 + 2 * x 1 * y 3 + 2 * x 2 * y 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing NonAssocNAL where
  __ := instAddCommGroup; __ := instMul
  zero_mul _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  mul_zero _ := funext fun i ↦ by fin_cases i <;> simp [mulOp]
  left_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
  right_distrib _ _ _ := funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring
instance instIsScalarTower : IsScalarTower ℚ NonAssocNAL NonAssocNAL :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩
instance instSMulCommClass : SMulCommClass ℚ NonAssocNAL NonAssocNAL :=
  ⟨fun _ _ _ ↦ funext fun i ↦ by fin_cases i <;> simp [mulOp] <;> ring⟩
instance instIsNALAlgebra : IsNALAlgebra NonAssocNAL where
  nearly_assoc _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring
  left_comm_mul _ _ _ := funext fun i ↦ by (fin_cases i <;> simp [mulOp]); ring
instance instModuleFree : Module.Free ℚ NonAssocNAL := inferInstanceAs (Module.Free ℚ (Fin 6 → ℚ))
instance instModuleFinite : Module.Finite ℚ NonAssocNAL :=
  inferInstanceAs (Module.Finite ℚ (Fin 6 → ℚ))
/-- Standard basis vector `e_k` in `NonAssocNAL`. -/
def basis (k : Fin 6) : NonAssocNAL := fun i ↦ if i = k then 1 else 0
/-- Coordinate evaluation of `NonAssocNAL.basis`. -/
@[simp, grind =] theorem basis_apply (k i : Fin 6) :
    basis k i = if i = k then 1 else 0 := by rfl
/-- Standard dual coordinate functional `e_k^*` on `NonAssocNAL`. -/
def coord (k : Fin 6) : Module.Dual ℚ NonAssocNAL where
  toFun x := x k; map_add' _ _ := rfl; map_smul' _ _ := rfl
/-- Coordinate evaluation of `NonAssocNAL.coord`. -/
@[simp, grind =] theorem coord_apply (k : Fin 6) (x : NonAssocNAL) : coord k x = x k := by rfl
/-- Expansion of any element of `NonAssocNAL` in `NonAssocNAL.basis`. -/
theorem eq_sum_basis (y : NonAssocNAL) : y = ∑ j : Fin 6, y j • basis j := by
  funext i; rw [show (∑ j : Fin 6, y j • basis j) i = ∑ j : Fin 6, (y j • basis j) i from
    Finset.sum_apply i Finset.univ (fun j ↦ (y j • basis j : Fin 6 → ℚ)),
    Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
/-- Example 4.5 (`ex: NAL-algebra`): `NonAssocNAL` is a nonassociative `NAL`-algebra. -/
theorem nonassoc : IsNALAlgebra NonAssocNAL ∧ ∃ x y z : NonAssocNAL, associator x y z ≠ 0 := by
  refine ⟨inferInstance, basis 0, basis 1, basis 1, fun h ↦ ?_⟩
  have h5 := congrFun h 5; simp [associator_apply, mulOp] at h5; norm_num at h5
/-- `NonAssocNAL` admits no quadratic bilinear form (`main.tex:1005`). -/
theorem not_exists_isQuadratic : ¬ ∃ B : LinearMap.BilinForm ℚ NonAssocNAL, IsQuadratic B := by
  rintro ⟨B, hB⟩; rw [isQuadratic_iff] at hB
  have hinv := (LinearMap.BilinForm.isInvariant_iff B).mp hB.2.2
  have hB0 (j : Fin 6) : B (basis 5) (basis j) = 0 := by
    by_cases hj : j = 0
    · subst hj; rw [show basis 5 = basis 1 * basis 2 from funext fun i ↦ by fin_cases i <;>
        simp [mulOp], hinv _ _ _, show basis 2 * basis 0 = 0 from funext fun i ↦ by
        fin_cases i <;> simp [mulOp], LinearMap.BilinForm.zero_right]
    · rw [show basis 5 = basis 0 * basis 4 from funext fun i ↦ by fin_cases i <;> simp [mulOp],
        hinv _ _ _, show basis 4 * basis j = 0 from funext fun i ↦ by
        fin_cases j <;> (try contradiction) <;> fin_cases i <;> simp [mulOp],
        LinearMap.BilinForm.zero_right]
  have he5 : basis 5 = 0 := hB.2.1.1 (basis 5) fun y ↦ by
    conv_lhs => rw [eq_sum_basis y, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [LinearMap.BilinForm.smul_right, hB0 j, mul_zero]
  exact absurd (congrFun he5 5) (by simp)
end NonAssocNAL

end Papers.arxiv_2409_00390

end
