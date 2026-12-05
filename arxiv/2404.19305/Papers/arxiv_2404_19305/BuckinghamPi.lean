module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "Species of structure
   and physical dimensions", arXiv:2404.19305 (v1), https://arxiv.org/abs/2404.19305v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2404_19305.AffineQuot
public import Papers.arxiv_2404_19305.DerivedQuantities
public import Papers.arxiv_2404_19305.PositiveRanges
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Torsor.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Buckingham's Π-Theorem in Affine Dimensional Geometry

This module formalizes Buckingham's Π-theorem (`TPi`) and its affine-geometric proof (`sec:Pi`),
together with Figure `PIG`, integer kernel bases, and `(ker A)ᗮ = range Aᵀ`, under standard Lean
axioms.

## Main declarations

* `DilationGroup`, `RPlus`, `QPlus`, `PiPlus`: dilation group and positive quantity spaces.
* `dilateR`, `dilateQ`, `derivedProdMap`, `IsDilationInvariantSubset`, `IsDilationInvariantLaw`.
* `derivedProdAffineMap`, `exists_int_ker_basis`, `rank_nullity_realMatrix`,
  `dotOrth_ker_eq_range_transpose`.
* `piProd`, `piProd_dilateQ`, `psiAffineMap`, `psi_eq_iff_dilation`, `lemma_psi_factor_bij`,
  `buckingham_pi_theorem`, and `buckingham_pi_nonvacuous_witness`.

## Source correspondence

* `SSPDRevision.tex` (`arXiv:2404.19305v1`), Section 3.2 `sec:BPT` (lines 627–807), Figure `PIG`
  (lines 754–769), and Appendix A `sec:Pi` (lines 1773–1882).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_19305

universe u

open Module Matrix FiniteDimensional

/-! ### Dilation group, positive quantity spaces, and dilation invariance -/

/-- The multiplicative abelian group of `N`-tuples of positive real dilations. -/
abbrev DilationGroup (N : ℕ) : Type := Fin N → PosReal

/-- Positive fundamental parameter space `ℛ₊ = ∏ i, P i`. -/
structure RPlus {N : ℕ} {R : Fin N → Type u} (P : ∀ i, Set (R i)) : Type u where
  /-- Component values in each fundamental positive ray `P i`. -/
  toFun : ∀ i : Fin N, {r : R i // r ∈ P i}
instance instDFunLikeRPlus {N : ℕ} {R : Fin N → Type u} (P : ∀ i, Set (R i)) :
    DFunLike (RPlus P) (Fin N) (fun i ↦ {r : R i // r ∈ P i}) :=
  ⟨fun r ↦ r.toFun, fun ⟨_⟩ ⟨_⟩ h ↦ congrArg RPlus.mk h⟩
@[ext] theorem RPlus.ext {N : ℕ} {R : Fin N → Type u} {P : ∀ i, Set (R i)} {r₁ r₂ : RPlus P}
    (h : ∀ i, (r₁ i).1 = (r₂ i).1) : r₁ = r₂ := DFunLike.ext r₁ r₂ fun i ↦ Subtype.ext (h i)
@[simp] theorem RPlus.apply_mk {N : ℕ} {R : Fin N → Type u} {P : ∀ i, Set (R i)}
    (f : ∀ i : Fin N, {r : R i // r ∈ P i}) (i : Fin N) : (RPlus.mk f) i = f i := rfl

/-- Positive derived parameter space `𝒬₊ = ∏ ℓ, (ℛ^(A_{·,ℓ}))_{>0}`. -/
structure QPlus {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
    (P : ∀ i, Set (R i)) (A : Matrix (Fin N) (Fin L) ℤ) : Type u where
  /-- Component values in each derived positive ray `derivedPos P (fun i ↦ A i ℓ)`. -/
  toFun : ∀ ℓ : Fin L,
    {q : derivedRange R (fun i ↦ A i ℓ) // q ∈ derivedPos P (fun i ↦ A i ℓ)}
instance instDFunLikeQPlus {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (P : ∀ i, Set (R i)) (A : Matrix (Fin N) (Fin L) ℤ) :
    DFunLike (QPlus P A) (Fin L)
      (fun ℓ ↦ {q : derivedRange R (fun i ↦ A i ℓ) // q ∈ derivedPos P (fun i ↦ A i ℓ)}) :=
  ⟨fun Q ↦ Q.toFun, fun ⟨_⟩ ⟨_⟩ h ↦ congrArg QPlus.mk h⟩
@[ext] theorem QPlus.ext {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} {A : Matrix (Fin N) (Fin L) ℤ}
    {Q₁ Q₂ : QPlus P A} (h : ∀ ℓ, (Q₁ ℓ).1 = (Q₂ ℓ).1) : Q₁ = Q₂ :=
  DFunLike.ext Q₁ Q₂ fun ℓ ↦ Subtype.ext (h ℓ)
@[simp] theorem QPlus.apply_mk {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} {A : Matrix (Fin N) (Fin L) ℤ}
    (f : ∀ ℓ : Fin L,
      {q : derivedRange R (fun i ↦ A i ℓ) // q ∈ derivedPos P (fun i ↦ A i ℓ)})
    (ℓ : Fin L) : (QPlus.mk f) ℓ = f ℓ := rfl

/-- Dimensionless positive Π-group parameter space `Π₊ = ∏ k : Fin K, ℝ_{>0}`. -/
structure PiPlus (K : ℕ) : Type where
  /-- Coordinate tuple of strictly positive dimensionless real values. -/
  toFun : Fin K → PosReal
instance instDFunLikePiPlus (K : ℕ) : DFunLike (PiPlus K) (Fin K) (fun _ ↦ PosReal) :=
  ⟨fun p ↦ p.toFun, fun ⟨_⟩ ⟨_⟩ h ↦ congrArg PiPlus.mk h⟩
@[ext] theorem PiPlus.ext {K : ℕ} {p₁ p₂ : PiPlus K} (h : ∀ k, (p₁ k).1 = (p₂ k).1) : p₁ = p₂ :=
  DFunLike.ext p₁ p₂ fun k ↦ Subtype.ext (h k)
@[simp] theorem PiPlus.apply_mk {K : ℕ} (f : Fin K → PosReal) (k : Fin K) :
    (PiPlus.mk f) k = f k := rfl

/-- Typeclass asserting that each `P i` is a one-dimensional positive ray. -/
class IsPosRayFamily {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] (P : ∀ i, Set (R i)) : Prop where
  /-- Every factor `P i` is a one-dimensional positive ray. -/
  isOneDimPosRay : ∀ i, IsOneDimPosRay (P i)
/-- Canonical `IsPosRayFamily` instance for positive rays of `IsOneDimOrderedSpace` spaces. -/
instance instIsPosRayFamilyPosRay {N : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] [∀ i, LinearOrder (R i)] [∀ i, IsOneDimOrderedSpace (R i)] :
    IsPosRayFamily (fun i ↦ posRay (R i)) where
  isOneDimPosRay i := isOneDimPosRay_posRay (R i)

section DilationSetup

private theorem posReal_prod_val {ι : Type*} (s : Finset ι) (f : ι → PosReal) :
    (∏ i ∈ s, f i : PosReal).1 = ∏ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Positive.val_one]
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Positive.val_mul, ih]

variable {N L : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
  {P : ∀ i, Set (R i)}

/-- Induced dilation scalar `Λ_ℓ = ∏ i, λ_i^{A_{i,ℓ}}` on the `ℓ`-th derived quantity. -/
noncomputable def dilationFactor (A : Matrix (Fin N) (Fin L) ℤ) (lam : DilationGroup N)
    (ℓ : Fin L) : PosReal := ∏ i : Fin N, lam i ^ A i ℓ
theorem dilationFactor_def (A : Matrix (Fin N) (Fin L) ℤ) (lam : DilationGroup N) (ℓ : Fin L) :
    dilationFactor A lam ℓ = ∏ i : Fin N, lam i ^ A i ℓ := by unfold dilationFactor; rfl
@[simp] theorem dilationFactor_one (A : Matrix (Fin N) (Fin L) ℤ) (ℓ : Fin L) :
    dilationFactor A 1 ℓ = 1 := by simp [dilationFactor_def]
theorem dilationFactor_mul (A : Matrix (Fin N) (Fin L) ℤ) (lam₁ lam₂ : DilationGroup N)
    (ℓ : Fin L) :
    dilationFactor A (lam₁ * lam₂) ℓ = dilationFactor A lam₁ ℓ * dilationFactor A lam₂ ℓ := by
  simp only [dilationFactor_def, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

/-- Dilation action of `DilationGroup N` on `RPlus P`. -/
def dilateR (hP : ∀ i, IsOneDimPosRay (P i)) (lam : DilationGroup N) (r : RPlus P) :
    RPlus P := ⟨fun i ↦ ⟨(lam i).1 • (r i).1, (hP i).smul_mem (lam i).2 (r i).2⟩⟩
@[simp] theorem dilateR_apply (hP : ∀ i, IsOneDimPosRay (P i)) (lam : DilationGroup N)
    (r : RPlus P) (i : Fin N) : (dilateR hP lam r i).1 = (lam i).1 • (r i).1 := by
  unfold dilateR; rfl
@[simp] theorem dilateR_one (hP : ∀ i, IsOneDimPosRay (P i)) (r : RPlus P) :
    dilateR hP 1 r = r := by ext i; simp
theorem dilateR_mul (hP : ∀ i, IsOneDimPosRay (P i)) (lam₁ lam₂ : DilationGroup N)
    (r : RPlus P) : dilateR hP (lam₁ * lam₂) r = dilateR hP lam₁ (dilateR hP lam₂ r) := by
  ext i; simp [Positive.val_mul, smul_smul]

/-- Induced dilation action of `DilationGroup N` on `QPlus P A`. -/
noncomputable def dilateQ (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (lam : DilationGroup N) (Q : QPlus P A) : QPlus P A :=
  ⟨fun ℓ ↦ ⟨(dilationFactor A lam ℓ).1 • (Q ℓ).1,
    (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ)).smul_mem (dilationFactor A lam ℓ).2 (Q ℓ).2⟩⟩
@[simp] theorem dilateQ_apply (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (lam : DilationGroup N) (Q : QPlus P A) (ℓ : Fin L) :
    (dilateQ hP A lam Q ℓ).1 = (dilationFactor A lam ℓ).1 • (Q ℓ).1 := by
  unfold dilateQ; rfl
@[simp] theorem dilateQ_one (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (Q : QPlus P A) : dilateQ hP A 1 Q = Q := by ext ℓ; simp
theorem dilateQ_mul (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (lam₁ lam₂ : DilationGroup N) (Q : QPlus P A) :
    dilateQ hP A (lam₁ * lam₂) Q = dilateQ hP A lam₁ (dilateQ hP A lam₂ Q) := by
  ext ℓ; simp [dilationFactor_mul, Positive.val_mul, smul_smul]

/-- Monomial map `RPlus P → QPlus P A` sending `(R_i)` to `Q_ℓ = ∏ i, R_i^{A_{i,ℓ}}`. -/
noncomputable def derivedProdMap (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (r : RPlus P) : QPlus P A :=
  ⟨fun ℓ ↦ ⟨derivedMonomial (fun i ↦ (hP i).finrank_eq_one) (fun i ↦ (r i).1)
    (fun i ↦ (hP i).ne_zero_of_mem (r i).2) (fun i ↦ A i ℓ),
    derivedMonomial_mem_derivedPos hP (fun i ↦ (r i).2) (fun i ↦ A i ℓ)⟩⟩
@[simp] theorem derivedProdMap_apply (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) (r : RPlus P) (ℓ : Fin L) :
    (derivedProdMap hP A r ℓ).1 = derivedMonomial (fun i ↦ (hP i).finrank_eq_one)
      (fun i ↦ (r i).1) (fun i ↦ (hP i).ne_zero_of_mem (r i).2) (fun i ↦ A i ℓ) := by
  unfold derivedProdMap; rfl

/-- Equivariance of `derivedProdMap` with respect to fundamental and derived dilations. -/
theorem derivedProdMap_dilateR (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (lam : DilationGroup N) (r : RPlus P) :
    derivedProdMap hP A (dilateR hP lam r) = dilateQ hP A lam (derivedProdMap hP A r) := by
  ext ℓ; rw [dilateQ_apply, derivedProdMap_apply, derivedProdMap_apply, show
    (dilationFactor A lam ℓ).1 = ∏ i : Fin N, (lam i).1 ^ A i ℓ from by
      rw [dilationFactor_def, posReal_prod_val]; exact Finset.prod_congr rfl fun i _ ↦ rfl]
  simpa only [dilateR_apply] using derivedMonomial_smul (fun i ↦ (hP i).finrank_eq_one)
    (fun i ↦ (r i).1) (fun i ↦ (hP i).ne_zero_of_mem (r i).2) (fun i ↦ (lam i).2.ne') _

/-- A subset `Qtilde ⊆ QPlus P A` is dilation-invariant when it is closed under `dilateQ`. -/
def IsDilationInvariantSubset (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (Qtilde : Set (QPlus P A)) : Prop :=
  ∀ (Q : QPlus P A) (lam : DilationGroup N), Q ∈ Qtilde ↔ dilateQ hP A lam Q ∈ Qtilde
theorem isDilationInvariantSubset_def (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) (Qtilde : Set (QPlus P A)) :
    IsDilationInvariantSubset hP A Qtilde =
      ∀ (Q : QPlus P A) (lam : DilationGroup N), Q ∈ Qtilde ↔ dilateQ hP A lam Q ∈ Qtilde := by
  unfold IsDilationInvariantSubset; rfl
theorem isDilationInvariantSubset_iff_forall_mem (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) {Qtilde : Set (QPlus P A)} :
    IsDilationInvariantSubset hP A Qtilde ↔
      ∀ Q ∈ Qtilde, ∀ lam : DilationGroup N, dilateQ hP A lam Q ∈ Qtilde :=
  ⟨fun h Q hQ lam ↦ (h Q lam).mp hQ, fun h Q lam ↦ ⟨fun hQ ↦ h Q hQ lam, fun hd ↦ by
    have hb := h _ hd lam⁻¹; rwa [← dilateQ_mul, inv_mul_cancel, dilateQ_one] at hb⟩⟩

/-- A physical law `f Q = 0` on `Qtilde` is dilation-invariant when its zero set in `Qtilde` is
preserved by all dilations. -/
def IsDilationInvariantLaw (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (Qtilde : Set (QPlus P A)) (f : QPlus P A → ℝ) : Prop :=
  ∀ Q ∈ Qtilde, ∀ lam : DilationGroup N, f Q = 0 ↔ f (dilateQ hP A lam Q) = 0
theorem isDilationInvariantLaw_def (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) (Qtilde : Set (QPlus P A)) (f : QPlus P A → ℝ) :
    IsDilationInvariantLaw hP A Qtilde f =
      ∀ Q ∈ Qtilde, ∀ lam : DilationGroup N, f Q = 0 ↔ f (dilateQ hP A lam Q) = 0 := by
  unfold IsDilationInvariantLaw; rfl
theorem isDilationInvariantSubset_zeroSet_iff (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) {Qtilde : Set (QPlus P A)}
    (hQtilde : IsDilationInvariantSubset hP A Qtilde) {f : QPlus P A → ℝ} :
    IsDilationInvariantSubset hP A {Q ∈ Qtilde | f Q = 0} ↔
      IsDilationInvariantLaw hP A Qtilde f :=
  ⟨fun h Q hQ lam ↦ ⟨fun hf ↦ ((h _ lam).mp ⟨hQ, hf⟩).2,
      fun hfd ↦ ((h _ lam).mpr ⟨(hQtilde Q lam).mp hQ, hfd⟩).2⟩,
    fun h Q lam ↦ ⟨fun ⟨hQ, hf⟩ ↦ ⟨(hQtilde Q lam).mp hQ, (h Q hQ lam).mp hf⟩,
      fun ⟨hQd, hfd⟩ ↦ ⟨(hQtilde Q lam).mpr hQd, (h Q ((hQtilde Q lam).mpr hQd) lam).mpr hfd⟩⟩⟩

end DilationSetup

/-! ### Exponential affine structures on `RPlus`, `QPlus`, and `PiPlus` -/

/-- Integer matrix `A` coerced to `ℝ` entrywise. -/
abbrev realMatrix {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) : Matrix (Fin N) (Fin L) ℝ :=
  A.map (Int.castRingHom ℝ)
/-- Integer matrix `A` coerced to `ℚ` entrywise. -/
abbrev ratMatrix {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) : Matrix (Fin N) (Fin L) ℚ :=
  A.map (Int.castRingHom ℚ)

section AffineStructures

private lemma exp_log_rayRatio {W : Type u} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (hS : IsOneDimPosRay S) {x y : W} (hx : x ∈ S) (hy : y ∈ S) :
    Real.exp (Real.log (rayRatio hS hy x)) • y = x := by
  rw [Real.exp_log (rayRatio_pos hS hx hy), rayRatio_smul_right]
private lemma log_rayRatio_exp {W : Type u} [AddCommGroup W] [Module ℝ W] {S : Set W}
    (hS : IsOneDimPosRay S) (c : ℝ) {x : W} (hx : x ∈ S) :
    Real.log (rayRatio hS hx (Real.exp c • x)) = c := by
  rw [rayRatio_smul_left, rayRatio_self, mul_one, Real.log_exp]

variable {N L K : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
  {P : ∀ i, Set (R i)}

/-- Nonemptiness of `RPlus P` from nonemptiness of each positive ray `P i`. -/
instance instNonemptyRPlus [IsPosRayFamily P] : Nonempty (RPlus P) :=
  ⟨⟨fun i ↦ ⟨_, (IsPosRayFamily.isOneDimPosRay i).nonempty.choose_spec⟩⟩⟩
/-- Affine space (`AddTorsor`) structure on `RPlus P` over `Fin N → ℝ`. -/
noncomputable instance instAddTorsorRPlus [IsPosRayFamily P] :
    AddTorsor (Fin N → ℝ) (RPlus P) where
  vadd x r := ⟨fun i ↦ ⟨Real.exp (x i) • (r i).1,
    (IsPosRayFamily.isOneDimPosRay i).smul_mem (Real.exp_pos (x i)) (r i).2⟩⟩
  vsub r₁ r₂ i := Real.log (rayRatio (IsPosRayFamily.isOneDimPosRay i) (r₂ i).2 (r₁ i).1)
  zero_vadd r := RPlus.ext fun i ↦ by
    change Real.exp ((0 : Fin N → ℝ) i) • (r i).1 = (r i).1
    simp
  add_vadd x y r := RPlus.ext fun i ↦ by
    change Real.exp ((x + y) i) • (r i).1 = Real.exp (x i) • (Real.exp (y i) • (r i).1)
    simp [Real.exp_add, mul_smul]
  vsub_vadd' r₁ r₂ := RPlus.ext fun i ↦ by
    change Real.exp (Real.log (rayRatio (IsPosRayFamily.isOneDimPosRay i)
      (r₂ i).2 (r₁ i).1)) • (r₂ i).1 = (r₁ i).1
    rw [Real.exp_log (rayRatio_pos (IsPosRayFamily.isOneDimPosRay i) (r₁ i).2 (r₂ i).2),
      rayRatio_smul_right]
  vadd_vsub' x r := funext fun i ↦ by
    change Real.log (rayRatio (IsPosRayFamily.isOneDimPosRay i) (r i).2
      (Real.exp (x i) • (r i).1)) = x i
    rw [rayRatio_smul_left, rayRatio_self, mul_one, Real.log_exp]
@[simp] theorem RPlus.vadd_apply [IsPosRayFamily P] (x : Fin N → ℝ) (r : RPlus P) (i : Fin N) :
    ((x +ᵥ r) i).1 = Real.exp (x i) • (r i).1 := by
  change ((instAddTorsorRPlus.vadd x r) i).1 = _
  unfold instAddTorsorRPlus; rfl
@[simp] theorem RPlus.vsub_apply [IsPosRayFamily P] (r₁ r₂ : RPlus P) (i : Fin N) :
    (r₁ -ᵥ r₂) i = Real.log (rayRatio (IsPosRayFamily.isOneDimPosRay i) (r₂ i).2 (r₁ i).1) := by
  unfold instAddTorsorRPlus; rfl

/-- Nonemptiness of `QPlus P A`. -/
instance instNonemptyQPlus [IsPosRayFamily P] {A : Matrix (Fin N) (Fin L) ℤ} :
    Nonempty (QPlus P A) :=
  ⟨derivedProdMap IsPosRayFamily.isOneDimPosRay A (Classical.arbitrary (RPlus P))⟩
/-- Affine space (`AddTorsor`) structure on `QPlus P A` over `Fin L → ℝ`. -/
noncomputable instance instAddTorsorQPlus [IsPosRayFamily P]
    {A : Matrix (Fin N) (Fin L) ℤ} :
    AddTorsor (Fin L → ℝ) (QPlus P A) where
  vadd y Q := ⟨fun ℓ ↦ ⟨Real.exp (y ℓ) • (Q ℓ).1,
    (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay (fun i ↦ A i ℓ)).smul_mem
      (Real.exp_pos (y ℓ)) (Q ℓ).2⟩⟩
  vsub Q₁ Q₂ ℓ := Real.log (rayRatio
    (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay (fun i ↦ A i ℓ)) (Q₂ ℓ).2 (Q₁ ℓ).1)
  zero_vadd Q := QPlus.ext fun ℓ ↦ by
    change Real.exp ((0 : Fin L → ℝ) ℓ) • (Q ℓ).1 = (Q ℓ).1
    simp
  add_vadd x y Q := QPlus.ext fun ℓ ↦ by
    change Real.exp ((x + y) ℓ) • (Q ℓ).1 = Real.exp (x ℓ) • (Real.exp (y ℓ) • (Q ℓ).1)
    simp [Real.exp_add, mul_smul]
  vsub_vadd' Q₁ Q₂ := QPlus.ext fun ℓ ↦ by
    change Real.exp (Real.log (rayRatio (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay _)
      (Q₂ ℓ).2 (Q₁ ℓ).1)) • (Q₂ ℓ).1 = (Q₁ ℓ).1
    rw [Real.exp_log (rayRatio_pos (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay _)
      (Q₁ ℓ).2 (Q₂ ℓ).2), rayRatio_smul_right]
  vadd_vsub' y Q := funext fun ℓ ↦ by
    change Real.log (rayRatio (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay _) (Q ℓ).2
      (Real.exp (y ℓ) • (Q ℓ).1)) = y ℓ
    rw [rayRatio_smul_left, rayRatio_self, mul_one, Real.log_exp]
@[simp] theorem QPlus.vadd_apply [IsPosRayFamily P] {A : Matrix (Fin N) (Fin L) ℤ} (y : Fin L → ℝ)
    (Q : QPlus P A) (ℓ : Fin L) : ((y +ᵥ Q) ℓ).1 = Real.exp (y ℓ) • (Q ℓ).1 := by
  change ((instAddTorsorQPlus.vadd y Q) ℓ).1 = _
  unfold instAddTorsorQPlus; rfl
@[simp] theorem QPlus.vsub_apply [IsPosRayFamily P] {A : Matrix (Fin N) (Fin L) ℤ}
    (Q₁ Q₂ : QPlus P A) (ℓ : Fin L) :
    (Q₁ -ᵥ Q₂) ℓ = Real.log (rayRatio
      (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay (fun i ↦ A i ℓ))
      (Q₂ ℓ).2 (Q₁ ℓ).1) := by
  unfold instAddTorsorQPlus; rfl

/-- Nonemptiness of `PiPlus K`. -/
instance instNonemptyPiPlus : Nonempty (PiPlus K) := ⟨⟨fun _ ↦ 1⟩⟩
/-- Affine space (`AddTorsor`) structure on `PiPlus K` over `Fin K → ℝ`. -/
noncomputable instance instAddTorsorPiPlus : AddTorsor (Fin K → ℝ) (PiPlus K) where
  vadd x p := ⟨fun k ↦ ⟨Real.exp (x k) * (p k).1, mul_pos (Real.exp_pos (x k)) (p k).2⟩⟩
  vsub p₁ p₂ k := Real.log ((p₁ k).1 / (p₂ k).1)
  zero_vadd p := PiPlus.ext fun k ↦ by
    change Real.exp ((0 : Fin K → ℝ) k) * (p k).1 = (p k).1
    simp
  add_vadd x y p := PiPlus.ext fun k ↦ by
    change Real.exp ((x + y) k) * (p k).1 = Real.exp (x k) * (Real.exp (y k) * (p k).1)
    simp [Real.exp_add, mul_assoc]
  vsub_vadd' p₁ p₂ := PiPlus.ext fun k ↦ by
    change Real.exp (Real.log ((p₁ k).1 / (p₂ k).1)) * (p₂ k).1 = (p₁ k).1
    rw [Real.exp_log (div_pos (p₁ k).2 (p₂ k).2), div_mul_cancel₀ _ (p₂ k).2.ne']
  vadd_vsub' x p := funext fun k ↦ by
    change Real.log (Real.exp (x k) * (p k).1 / (p k).1) = x k
    rw [mul_div_cancel_right₀ _ (p k).2.ne', Real.log_exp]
@[simp] theorem PiPlus.vadd_apply (x : Fin K → ℝ) (p : PiPlus K) (k : Fin K) :
    ((x +ᵥ p) k).1 = Real.exp (x k) * (p k).1 := by
  change ((instAddTorsorPiPlus.vadd x p) k).1 = _
  unfold instAddTorsorPiPlus; rfl
@[simp] theorem PiPlus.vsub_apply (p₁ p₂ : PiPlus K) (k : Fin K) :
    (p₁ -ᵥ p₂) k = Real.log ((p₁ k).1 / (p₂ k).1) := by
  unfold instAddTorsorPiPlus; rfl

theorem dilateR_eq_vadd [IsPosRayFamily P] (lam : DilationGroup N) (r : RPlus P) :
    dilateR IsPosRayFamily.isOneDimPosRay lam r = (fun i ↦ Real.log (lam i).1) +ᵥ r := by
  ext i; rw [dilateR_apply, RPlus.vadd_apply, Real.exp_log (lam i).2]

private theorem dilationFactor_eq_exp_mulVec (A : Matrix (Fin N) (Fin L) ℤ)
    (lam : DilationGroup N) (ℓ : Fin L) :
    (dilationFactor A lam ℓ).1 =
      Real.exp (((realMatrix A)ᵀ.mulVecLin (fun i ↦ Real.log (lam i).1)) ℓ) := by
  rw [← Real.exp_log (dilationFactor A lam ℓ).2]; congr 1
  rw [dilationFactor_def, posReal_prod_val, Real.log_prod fun i _ ↦ (lam i ^ A i ℓ).2.ne']
  simp [vecMul, dotProduct, Real.log_zpow, mul_comm]

theorem dilateQ_eq_vadd [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    (lam : DilationGroup N) (Q : QPlus P A) :
    dilateQ IsPosRayFamily.isOneDimPosRay A lam Q =
      ((realMatrix A)ᵀ.mulVecLin (fun i ↦ Real.log (lam i).1)) +ᵥ Q := by
  ext ℓ; rw [dilateQ_apply, QPlus.vadd_apply, dilationFactor_eq_exp_mulVec]

/-- Two points `Q, Q' : QPlus P A` lie on the same dilation orbit iff `Q' -ᵥ Q ∈ range Aᵀ`. -/
theorem dilation_orbit_iff_vsub_mem_range [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    (Q Q' : QPlus P A) :
    Q' -ᵥ Q ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin ↔
      ∃ lam : DilationGroup N, Q' = dilateQ IsPosRayFamily.isOneDimPosRay A lam Q :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ ⟨Real.exp (x i), Real.exp_pos (x i)⟩, by
    rw [dilateQ_eq_vadd, (funext fun i ↦ Real.log_exp (x i) :
      (fun i ↦ Real.log ((⟨Real.exp (x i), Real.exp_pos (x i)⟩ : PosReal).1)) = x), hx,
      vsub_vadd]⟩,
    fun ⟨lam, h⟩ ↦ ⟨fun i ↦ Real.log (lam i).1, by rw [h, dilateQ_eq_vadd, vadd_vsub]⟩⟩

/-- Affine monomial map `RPlus P →ᵃ[ℝ] QPlus P A` with underlying linear map `Aᵀ`. -/
noncomputable def derivedProdAffineMap (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) : RPlus P →ᵃ[ℝ] QPlus P A where
  toFun := derivedProdMap IsPosRayFamily.isOneDimPosRay A
  linear := (realMatrix A)ᵀ.mulVecLin
  map_vadd' r x := by
    let lam : DilationGroup N := fun i ↦ ⟨Real.exp (x i), Real.exp_pos (x i)⟩
    have hx : x +ᵥ r = dilateR IsPosRayFamily.isOneDimPosRay lam r :=
      RPlus.ext fun i ↦ by rw [RPlus.vadd_apply, dilateR_apply]
    rw [hx, derivedProdMap_dilateR, dilateQ_eq_vadd]
    simp [lam]

@[simp] theorem derivedProdAffineMap_apply (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) (r : RPlus P) :
    derivedProdAffineMap P A r = derivedProdMap IsPosRayFamily.isOneDimPosRay A r := by
  unfold derivedProdAffineMap; rfl
@[simp] theorem derivedProdAffineMap_linear (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) :
    (derivedProdAffineMap P A).linear = (realMatrix A)ᵀ.mulVecLin := by
  unfold derivedProdAffineMap; rfl

/-- Parallelogram preservation (`Qsss`) for `derivedProdMap`. -/
theorem derivedProdMap_parallelogram [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    {r r' r'' r''' : RPlus P} (h : r' -ᵥ r = r''' -ᵥ r'') :
    derivedProdMap IsPosRayFamily.isOneDimPosRay A r''' -ᵥ
        derivedProdMap IsPosRayFamily.isOneDimPosRay A r'' =
      derivedProdMap IsPosRayFamily.isOneDimPosRay A r' -ᵥ
        derivedProdMap IsPosRayFamily.isOneDimPosRay A r := by
  rw [← derivedProdAffineMap_apply P A r''', ← derivedProdAffineMap_apply P A r'',
    ← derivedProdAffineMap_apply P A r', ← derivedProdAffineMap_apply P A r,
    ← (derivedProdAffineMap P A).linear_apply_vsub r''' r'',
    ← (derivedProdAffineMap P A).linear_apply_vsub r' r, h]

end AffineStructures

/-! ### Integer kernel basis, rank-nullity, and orthogonal complement `(ker A)ᗮ = range Aᵀ` -/

private theorem range_mulVecLin_eq_span_cols {F : Type*} [Field F] {N L : ℕ}
    (M : Matrix (Fin N) (Fin L) F) :
    LinearMap.range M.mulVecLin = Submodule.span F (Set.range M.col) := by
  classical
  refine le_antisymm (fun _ ⟨v, hv⟩ ↦ ?_) (Submodule.span_le.mpr fun _ ⟨ℓ, hℓ⟩ ↦
    ⟨Pi.single ℓ 1, hℓ ▸ funext fun i ↦ by simp [mulVec, dotProduct, Pi.single_apply]⟩)
  rw [← hv, show v = ∑ ℓ : Fin L, v ℓ • Pi.single ℓ (1 : F) from
      funext fun j ↦ by simp [Pi.single_apply], map_sum]
  refine Submodule.sum_mem _ fun ℓ _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨ℓ, funext fun i ↦ by simp [mulVec, dotProduct, Pi.single_apply]⟩)

private theorem finrank_range_mulVecLin_eq_rank {F : Type*} [Field F] {N L : ℕ}
    (M : Matrix (Fin N) (Fin L) F) :
    Module.finrank F (LinearMap.range M.mulVecLin) = Matrix.rank M := by
  rw [range_mulVecLin_eq_span_cols, Matrix.rank_eq_finrank_span_cols]

/-- Rank-nullity identity `K + rank(A) = L` for `realMatrix A`. -/
theorem rank_nullity_realMatrix {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) :
    Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) +
      Module.finrank ℝ (LinearMap.range (realMatrix A).mulVecLin) = L := by
  rw [add_comm, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

private theorem finrank_ker_ratMatrix_eq_realMatrix {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) :
    Module.finrank ℚ (LinearMap.ker (ratMatrix A).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) := by
  have hq := LinearMap.finrank_range_add_finrank_ker (ratMatrix A).mulVecLin
  have hr := rank_nullity_realMatrix A
  have hrk : Module.finrank ℝ (LinearMap.range (realMatrix A).mulVecLin) =
      Module.finrank ℚ (LinearMap.range (ratMatrix A).mulVecLin) := by
    rw [finrank_range_mulVecLin_eq_rank, finrank_range_mulVecLin_eq_rank,
      show realMatrix A = (ratMatrix A).map (Rat.castHom ℝ) from by ext; simp, Matrix.rank_map]
  rw [Module.finrank_fin_fun] at hq; omega

/-- Existence of an integer basis `p : Fin K → Fin L → ℤ` of `ker (realMatrix A).mulVecLin`,
obtained by clearing denominators from a rational basis of `ker (ratMatrix A).mulVecLin`. -/
theorem exists_int_ker_basis {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) :
    ∃ (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → Fin L → ℤ)
      (_ : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
      (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin))) ℝ
        (LinearMap.ker (realMatrix A).mulVecLin)),
      ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ) := by
  classical
  set K := Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)
  let bQ := (Module.finBasis ℚ (LinearMap.ker (ratMatrix A).mulVecLin)).reindex
    (finCongr (finrank_ker_ratMatrix_eq_realMatrix A))
  let den : Fin K → ℕ := fun k ↦ ∏ ℓ : Fin L, ((bQ k : Fin L → ℚ) ℓ).den
  let p : Fin K → Fin L → ℤ := fun k ℓ ↦
    ((bQ k : Fin L → ℚ) ℓ).num * ∏ j ∈ Finset.univ.erase ℓ, (((bQ k : Fin L → ℚ) j).den : ℤ)
  have hp_rat : ∀ k ℓ, (p k ℓ : ℚ) = (den k : ℚ) * (bQ k : Fin L → ℚ) ℓ := fun k ℓ ↦ by
    simp only [p, Int.cast_mul, Int.cast_prod, Int.cast_natCast, den, Nat.cast_prod]
    rw [← Rat.den_mul_eq_num, mul_assoc, mul_comm ((bQ k : Fin L → ℚ) ℓ), ← mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun j ↦ (((bQ k : Fin L → ℚ) j).den : ℚ))
        (Finset.mem_univ ℓ), mul_comm]
  have hp_int : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0 := fun k i ↦ Int.cast_injective (α := ℚ) <| by
    have hki := congrFun (bQ k).2 i
    simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Int.coe_castRingHom,
      Pi.zero_apply] at hki
    simp only [Int.cast_sum, Int.cast_mul, hp_rat, Int.cast_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ (den k : ℚ) _, ← Finset.mul_sum, hki,
      mul_zero]
  let P_rat : Matrix (Fin K) (Fin L) ℚ := Matrix.of fun k ℓ ↦ (p k ℓ : ℚ)
  have hrow_rat : LinearIndependent ℚ P_rat.row := by
    have hli := (bQ.unitsSMul fun k ↦ Units.mk0 (den k : ℚ) (Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun ℓ _ ↦ Nat.pos_of_ne_zero
        ((bQ k : Fin L → ℚ) ℓ).den_nz).ne')).linearIndependent.map'
      (Submodule.subtype _) (Submodule.ker_subtype _)
    convert hli using 1; ext k ℓ; simp [P_rat, hp_rat, Basis.unitsSMul_apply, Units.smul_def]
  let v : Fin K → LinearMap.ker (realMatrix A).mulVecLin := fun k ↦ ⟨fun ℓ ↦ (p k ℓ : ℝ), by
    ext i
    simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Int.coe_castRingHom, Pi.zero_apply]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      congrArg (Int.cast (R := ℝ)) (hp_int k i)⟩
  have hv_li : LinearIndependent ℝ v := by
    have hrow := (Matrix.linearIndependent_map_algebraMap_row_iff (S := ℝ)).mpr hrow_rat
    rw [show (P_rat.map (algebraMap ℚ ℝ)).row = fun k ↦ Submodule.subtype _ (v k) from
      funext fun k ↦ funext fun ℓ ↦ by simp [v, P_rat]] at hrow
    exact LinearIndependent.of_comp (Submodule.subtype _) hrow
  exact ⟨p, hp_int, basisOfLinearIndependentOfCardEqFinrank' v hv_li (Fintype.card_fin K),
    fun k ℓ ↦ by simp [coe_basisOfLinearIndependentOfCardEqFinrank', v]⟩

/-- Orthogonal complement of a subspace `U ≤ (Fin L → ℝ)` with respect to the dot product. -/
def dotOrth {L : ℕ} (U : Submodule ℝ (Fin L → ℝ)) : Submodule ℝ (Fin L → ℝ) where
  carrier := {y | ∀ x ∈ U, y ⬝ᵥ x = 0}
  zero_mem' x _ := zero_dotProduct x
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [add_dotProduct, h₁ x hx, h₂ x hx, add_zero]
  smul_mem' c y hy x hx := by rw [smul_dotProduct, hy x hx, smul_eq_mul, mul_zero]
@[simp] theorem mem_dotOrth_iff {L : ℕ} {U : Submodule ℝ (Fin L → ℝ)} {y : Fin L → ℝ} :
    y ∈ dotOrth U ↔ ∀ x ∈ U, y ⬝ᵥ x = 0 := Iff.rfl

private theorem dotOrth_inf_self {L : ℕ} (U : Submodule ℝ (Fin L → ℝ)) : U ⊓ dotOrth U = ⊥ := by
  rw [eq_bot_iff]; intro x ⟨hxU, hxO⟩
  have hsq : ∑ ℓ : Fin L, x ℓ ^ 2 = 0 := by simpa [dotProduct, sq] using hxO x hxU
  ext ℓ; exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
    hsq ℓ (Finset.mem_univ ℓ))

/-- Fundamental orthogonality identity `(ker A)ᗮ = range Aᵀ`. -/
theorem dotOrth_ker_eq_range_transpose {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ) :
    dotOrth (LinearMap.ker (realMatrix A).mulVecLin) =
      LinearMap.range (realMatrix A)ᵀ.mulVecLin := by
  have hle : LinearMap.range (realMatrix A)ᵀ.mulVecLin ≤
      dotOrth (LinearMap.ker (realMatrix A).mulVecLin) := fun _ ⟨v, hv⟩ x hx ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    rw [← hv, mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, vecMul_transpose, hx,
      zero_dotProduct]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (realMatrix A).mulVecLin)
    (dotOrth (LinearMap.ker (realMatrix A).mulVecLin))
  rw [dotOrth_inf_self, finrank_bot, add_zero] at hsum
  have hle_tot : Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) +
      Module.finrank ℝ (dotOrth (LinearMap.ker (realMatrix A).mulVecLin)) ≤ L := by
    rw [← hsum]; simpa [Module.finrank_fin_fun] using Submodule.finrank_le
      (LinearMap.ker (realMatrix A).mulVecLin ⊔ dotOrth (LinearMap.ker (realMatrix A).mulVecLin))
  have hrn := rank_nullity_realMatrix A
  have hdim : Module.finrank ℝ (LinearMap.range (realMatrix A)ᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range (realMatrix A).mulVecLin) := by
    rw [finrank_range_mulVecLin_eq_rank, finrank_range_mulVecLin_eq_rank, Matrix.rank_transpose]
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- For any basis `p` of `ker A`, `y ∈ range Aᵀ` iff `y` is orthogonal to every basis vector
`p k`. -/
theorem mem_range_transpose_iff_dotProduct_basis_eq_zero {N L : ℕ} (A : Matrix (Fin N) (Fin L) ℤ)
    {K : ℕ} (p : Fin K → Fin L → ℤ) (b : Basis (Fin K) ℝ (LinearMap.ker (realMatrix A).mulVecLin))
    (hb : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ)) (y : Fin L → ℝ) :
    y ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin ↔
      ∀ k : Fin K, ∑ ℓ : Fin L, y ℓ * (p k ℓ : ℝ) = 0 := by
  rw [← dotOrth_ker_eq_range_transpose A, mem_dotOrth_iff]
  refine ⟨fun hy k ↦ by simpa [dotProduct, hb k] using hy (b k).1 (b k).2, fun hp x hx ↦ ?_⟩
  rw [show x = ∑ k : Fin K, b.repr ⟨x, hx⟩ k • (b k : Fin L → ℝ) from by
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm, dotProduct_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [dotProduct_smul, smul_eq_mul, (by simpa [dotProduct, hb k] using hp k :
      y ⬝ᵥ (b k : Fin L → ℝ) = 0), mul_zero]

/-! ### `piProd`, Lemma 1 (`Lpsi`), Figure `PIG`, and Theorem 1 (`TPi`) -/

section PiTheorem

variable {N L K : ℕ} {R : Fin N → Type u} [∀ i, AddCommGroup (R i)] [∀ i, Module ℝ (R i)]
  {P : ∀ i, Set (R i)}

private theorem sum_int_smul_col_eq_zero (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin L → ℤ)
    (hp : ∀ i, ∑ ℓ : Fin L, A i ℓ * p ℓ = 0) : (∑ ℓ : Fin L, p ℓ • fun i ↦ A i ℓ) = 0 := by
  ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa [mul_comm] using hp i

private lemma derivedFinProd_mem_derivedPos_zero {R : Fin N → Type u} [∀ i, AddCommGroup (R i)]
    [∀ i, Module ℝ (R i)] {P : ∀ i, Set (R i)} {n : Fin N → ℤ} (hn : n = 0)
    {z : derivedRange R n} (hz : z ∈ derivedPos P n) :
    cast (congrArg (derivedRange R) hn) z ∈ derivedPos P 0 := by
  subst hn; exact hz

/-- Dimensionless Π-group monomial `Π_k = ∏ ℓ, Q_ℓ^{p_ℓ^(k)}` landing in `PiPlus K` when each
exponent tuple `p k` lies in `ker A`. -/
noncomputable def piProd (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin K → Fin L → ℤ) (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) (Q : QPlus P A) :
    PiPlus K :=
  ⟨fun k ↦ ⟨derivedZeroEquiv R
      (cast (congrArg (derivedRange R) (sum_int_smul_col_eq_zero A (p k) (hp k)))
        (derivedFinProd (fun i ↦ (hP i).finrank_eq_one) (fun ℓ ↦ (Q ℓ).1)
          (fun ℓ ↦ (isOneDimPosRay_derivedPos hP _).ne_zero_of_mem (Q ℓ).2) (p k))),
      (derivedZeroEquiv_pos_iff hP).mpr
        (derivedFinProd_mem_derivedPos_zero (sum_int_smul_col_eq_zero A (p k) (hp k))
          (derivedFinProd_mem_derivedPos hP (fun ℓ ↦ (Q ℓ).2) (p k)))⟩⟩

private theorem derivedZeroEquiv_cast_smul {n : Fin N → ℤ} (hn : n = 0) (c : ℝ)
    (z : derivedRange R n) :
    derivedZeroEquiv R (cast (congrArg (derivedRange R) hn) (c • z)) =
      c * derivedZeroEquiv R (cast (congrArg (derivedRange R) hn) z) := by subst hn; simp
private theorem cast_derivedMonomial_zero (hdim : ∀ i, Module.finrank ℝ (R i) = 1) (v : ∀ i, R i)
    (hv : ∀ i, v i ≠ 0) {n : Fin N → ℤ} (hn : n = 0) :
    cast (congrArg (derivedRange R) hn) (derivedMonomial hdim v hv n) =
      derivedMonomial hdim v hv 0 := by subst hn; rfl

/-- Dimensionlessness (`Pidimless`): evaluating `piProd` on `derivedProdMap A r` yields `1`. -/
@[simp] theorem piProd_derivedProdMap (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) (r : RPlus P) (k : Fin K) :
    (piProd hP A p hp (derivedProdMap hP A r) k).1 = 1 := by
  change derivedZeroEquiv R (cast _ (derivedFinProd _ _ _ _)) = 1
  set hdim := fun i ↦ (hP i).finrank_eq_one
  rw [derivedFinProd_eq_with_units hdim _ _ (p k) (fun i ↦ (r i).1)
    (fun i ↦ (hP i).ne_zero_of_mem (r i).2)]
  simp only [derivedProdMap_apply, basisDerivedRange_repr_derivedMonomial, _root_.one_zpow,
    Finset.prod_const_one, one_smul]
  rw [cast_derivedMonomial_zero hdim _ _ (sum_int_smul_col_eq_zero A (p k) (hp k)),
    derivedZeroEquiv_derivedMonomial]

private theorem exp_sum_int_mul {M : ℕ} (p : Fin M → ℤ) (x : Fin M → ℝ) :
    Real.exp (∑ ℓ : Fin M, (p ℓ : ℝ) * x ℓ) = ∏ ℓ : Fin M, (Real.exp (x ℓ)) ^ p ℓ := by
  rw [Real.exp_sum]; exact Finset.prod_congr rfl fun ℓ _ ↦ by
    rw [← Real.exp_log (zpow_pos (Real.exp_pos (x ℓ)) (p ℓ)), Real.log_zpow, Real.log_exp, mul_comm]

/-- Unit-coordinate formula for `piProd` relative to positive units `u`. -/
theorem piProd_apply_eq_prod_rayRatio (hP : ∀ i, IsOneDimPosRay (P i))
    (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) (Q : QPlus P A) (u : RPlus P) (k : Fin K) :
    (piProd hP A p hp Q k).1 =
      ∏ ℓ : Fin L, rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ))
        (derivedProdMap hP A u ℓ).2 (Q ℓ).1 ^ p k ℓ := by
  change derivedZeroEquiv R (cast _ (derivedFinProd _ _ _ _)) = _
  set hdim := fun i ↦ (hP i).finrank_eq_one; set hsum := sum_int_smul_col_eq_zero A (p k) (hp k)
  rw [derivedFinProd_eq_with_units hdim _ _ (p k) (fun i ↦ (u i).1)
    (fun i ↦ (hP i).ne_zero_of_mem (u i).2)]
  have hcoord : ∀ ℓ : Fin L, (basisDerivedRange hdim (fun i ↦ (u i).1)
      (fun i ↦ (hP i).ne_zero_of_mem (u i).2) (fun i ↦ A i ℓ)).repr (Q ℓ).1 () =
      rayRatio (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ))
        (derivedProdMap hP A u ℓ).2 (Q ℓ).1 := fun ℓ ↦ by
    conv_lhs => rw [← rayRatio_smul_right (isOneDimPosRay_derivedPos hP (fun i ↦ A i ℓ))
      (derivedProdMap hP A u ℓ).2 (Q ℓ).1]
    rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      show ((basisDerivedRange hdim (fun i ↦ (u i).1) (fun i ↦ (hP i).ne_zero_of_mem (u i).2)
        (fun i ↦ A i ℓ)).repr (derivedProdMap hP A u ℓ).1) () = 1 from by
          rw [derivedProdMap_apply, basisDerivedRange_repr_derivedMonomial],
      mul_one]
  simp only [hcoord]
  rw [derivedZeroEquiv_cast_smul hsum, cast_derivedMonomial_zero hdim _ _ hsum,
    derivedZeroEquiv_derivedMonomial, mul_one]

/-- Translation equivariance of `piProd` under exponential shifts `y +ᵥ Q`. -/
theorem piProd_vadd [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) (y : Fin L → ℝ) (Q : QPlus P A) :
    piProd IsPosRayFamily.isOneDimPosRay A p hp (y +ᵥ Q) =
      (fun k ↦ ∑ ℓ : Fin L, (p k ℓ : ℝ) * y ℓ) +ᵥ
        piProd IsPosRayFamily.isOneDimPosRay A p hp Q := by
  ext k; rw [PiPlus.vadd_apply]
  change derivedZeroEquiv R (cast _ (derivedFinProd _ _ _ _)) =
    _ * derivedZeroEquiv R (cast _ (derivedFinProd _ _ _ _))
  set hdim := fun i ↦ (IsPosRayFamily.isOneDimPosRay (P := P) i).finrank_eq_one
  set hne := fun ℓ ↦
    (isOneDimPosRay_derivedPos IsPosRayFamily.isOneDimPosRay (fun i ↦ A i ℓ)).ne_zero_of_mem
      (Q ℓ).2
  rw [show derivedFinProd hdim (fun ℓ ↦ ((y +ᵥ Q) ℓ).1) _ (p k) =
      (∏ ℓ : Fin L, (Real.exp (y ℓ)) ^ p k ℓ) • derivedFinProd hdim (fun ℓ ↦ (Q ℓ).1) hne (p k)
    from by simpa only [funext fun ℓ ↦ QPlus.vadd_apply y Q ℓ] using
      derivedFinProd_smul hdim (fun ℓ ↦ (Q ℓ).1) hne (fun ℓ ↦ (Real.exp_pos (y ℓ)).ne') (p k),
    derivedZeroEquiv_cast_smul (sum_int_smul_col_eq_zero A (p k) (hp k)),
    (exp_sum_int_mul (p k) y).symm]

/-- Dilation invariance (`proof1`) of dimensionless monomials `piProd` under `dilateQ`. -/
@[simp] theorem piProd_dilateQ (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin K → Fin L → ℤ) (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
    (lam : DilationGroup N) (Q : QPlus P A) :
    piProd hP A p hp (dilateQ hP A lam Q) = piProd hP A p hp Q := by
  have : IsPosRayFamily P := ⟨hP⟩
  rw [dilateQ_eq_vadd, piProd_vadd]; ext k
  have h : (∑ ℓ : Fin L, (p k ℓ : ℝ) *
      ((realMatrix A)ᵀ.mulVecLin (fun i ↦ Real.log (lam i).1)) ℓ) = 0 := by
    simp only [mulVecLin_apply, mulVec_transpose, vecMul, dotProduct, map_apply,
      Int.coe_castRingHom, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun i _ ↦ by
      have hi := congrArg (Int.cast (R := ℝ)) (hp k i)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hi
      rw [show (∑ ℓ : Fin L, (p k ℓ : ℝ) * (Real.log (lam i).1 * (A i ℓ : ℝ))) =
        (∑ ℓ : Fin L, (A i ℓ : ℝ) * (p k ℓ : ℝ)) * Real.log (lam i).1 from by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hi, zero_mul]
  rw [PiPlus.vadd_apply]
  change Real.exp (∑ ℓ : Fin L, (p k ℓ : ℝ) *
      ((realMatrix A)ᵀ.mulVecLin (fun i ↦ Real.log (lam i).1)) ℓ) *
    (piProd hP A p hp Q k).1 = (piProd hP A p hp Q k).1
  rw [h, Real.exp_zero, one_mul]

/-- Affine map `ψ : QPlus P A →ᵃ[ℝ] PiPlus K` induced by integer kernel exponents `p`. -/
noncomputable def psiAffineMap (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) : QPlus P A →ᵃ[ℝ] PiPlus K where
  toFun := piProd IsPosRayFamily.isOneDimPosRay A p hp
  linear := (Matrix.of fun k ℓ ↦ (p k ℓ : ℝ)).mulVecLin
  map_vadd' Q y := by rw [piProd_vadd A p hp y Q]; rfl

@[simp] theorem psiAffineMap_apply (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) (Q : QPlus P A) :
    psiAffineMap P A p hp Q = piProd IsPosRayFamily.isOneDimPosRay A p hp Q := by
  unfold psiAffineMap; rfl
@[simp] theorem psiAffineMap_linear (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ) (p : Fin K → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0) :
    (psiAffineMap P A p hp).linear = (Matrix.of fun k ℓ ↦ (p k ℓ : ℝ)).mulVecLin := by
  unfold psiAffineMap; rfl

/-- When `p` spans `ker A`, `ψ Q' = ψ Q` iff `Q' -ᵥ Q ∈ range Aᵀ` iff `Q' = dilateQ lam Q`. -/
theorem psi_eq_iff_dilation [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin K → Fin L → ℤ) (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
    (b : Basis (Fin K) ℝ (LinearMap.ker (realMatrix A).mulVecLin))
    (hb : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ)) (Q Q' : QPlus P A) :
    (psiAffineMap P A p hp Q' = psiAffineMap P A p hp Q ↔
        Q' -ᵥ Q ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin) ∧
      (Q' -ᵥ Q ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin ↔
        ∃ lam : DilationGroup N, Q' = dilateQ IsPosRayFamily.isOneDimPosRay A lam Q) := by
  refine ⟨?_, dilation_orbit_iff_vsub_mem_range A Q Q'⟩
  rw [← vsub_eq_zero_iff_eq (p₁ := psiAffineMap P A p hp Q') (p₂ := psiAffineMap P A p hp Q),
    ← (psiAffineMap P A p hp).linear_apply_vsub Q' Q, psiAffineMap_linear,
    mem_range_transpose_iff_dotProduct_basis_eq_zero A p b hb]
  exact ⟨fun h k ↦ by simpa [mulVecLin_apply, mulVec, dotProduct, mul_comm] using congrFun h k,
    fun h ↦ by ext k; simpa [mulVecLin_apply, mulVec, dotProduct, mul_comm] using h k⟩

/-- Lemma 1 (`Lpsi`): `ψ : QPlus P A →ᵃ[ℝ] PiPlus K` factors uniquely through a bijective affine
equivalence `χ : AffineQuot (range Aᵀ) (QPlus P A) ≃ᵃ[ℝ] PiPlus K`. -/
theorem lemma_psi_factor_bij (P : ∀ i, Set (R i)) [IsPosRayFamily P]
    (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → Fin L → ℤ)
    (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
    (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin))) ℝ
      (LinearMap.ker (realMatrix A).mulVecLin))
    (hb : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ)) :
    ∃ χ : AffineQuot (LinearMap.range (realMatrix A)ᵀ.mulVecLin) (QPlus P A) ≃ᵃ[ℝ]
        PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)),
      (χ.toAffineMap.comp (affineQuotMk (LinearMap.range (realMatrix A)ᵀ.mulVecLin) (QPlus P A)) =
        psiAffineMap P A p hp) ∧
      (∀ χ' : AffineQuot (LinearMap.range (realMatrix A)ᵀ.mulVecLin) (QPlus P A) →ᵃ[ℝ]
          PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)),
        χ'.comp (affineQuotMk (LinearMap.range (realMatrix A)ᵀ.mulVecLin) (QPlus P A)) =
          psiAffineMap P A p hp → χ' = χ.toAffineMap) := by
  let U := LinearMap.range (realMatrix A)ᵀ.mulVecLin; let ψ := psiAffineMap P A p hp
  have hc : ∀ Q₁ Q₂ : QPlus P A, Q₂ -ᵥ Q₁ ∈ U → ψ Q₁ = ψ Q₂ :=
    fun Q₁ Q₂ h ↦ ((psi_eq_iff_dilation A p hp b hb Q₁ Q₂).1.mpr h).symm
  have hinj : Function.Injective (factorAffineQuot ψ hc) := fun q₁ q₂ hq ↦ by
    induction q₁ using affineQuot_inductionOn with | h Q₁ =>
    induction q₂ using affineQuot_inductionOn with | h Q₂ =>
    rw [factorAffineQuot_apply, factorAffineQuot_apply] at hq
    exact (affineQuotMk_eq_iff U).mpr ((psi_eq_iff_dilation A p hp b hb Q₁ Q₂).1.mp hq.symm)
  have hsurj : Function.Surjective (factorAffineQuot ψ hc) := fun pi ↦ by
    have hq := Submodule.finrank_quotient_add_finrank U; have hrn := rank_nullity_realMatrix A
    have hfin : Module.finrank ℝ (Fin L → ℝ) = L := Module.finrank_fin_fun ℝ
    have hdimU : Module.finrank ℝ U =
      Module.finrank ℝ (LinearMap.range (realMatrix A).mulVecLin) := by
      simp only [U, finrank_range_mulVecLin_eq_rank, Matrix.rank_transpose]
    have hfinK : Module.finrank ℝ (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) →
      ℝ) =
        Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) := Module.finrank_fin_fun ℝ
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by omega :
      Module.finrank ℝ ((Fin L → ℝ) ⧸ U) = Module.finrank ℝ
        (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → ℝ))).mp
      ((AffineMap.linear_injective_iff _).mpr hinj)
      (pi -ᵥ factorAffineQuot ψ hc (Classical.arbitrary _))
    exact ⟨v +ᵥ Classical.arbitrary _, by rw [(factorAffineQuot ψ hc).map_vadd, hv, vsub_vadd]⟩
  exact ⟨AffineEquiv.ofBijective ⟨hinj, hsurj⟩, factorAffineQuot_comp ψ hc,
    fun _ hχ' ↦ factorAffineQuot_unique ψ hc hχ'⟩

/-- Geometric representation (`PIG` / `sublaw` / `defSpp`): the solution set `𝒮` in `QPlus`,
its equivalence-class image `𝒮'` in `AffineQuot`, and its image `𝒮''` in `PiPlus`. -/
theorem lawSubset_iff_mem_piImage [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin K → Fin L → ℤ) (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
    (b : Basis (Fin K) ℝ (LinearMap.ker (realMatrix A).mulVecLin))
    (hb : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ)) (Qtilde : Set (QPlus P A))
    (hQtilde : IsDilationInvariantSubset IsPosRayFamily.isOneDimPosRay A Qtilde)
    (f : QPlus P A → ℝ) (hf : IsDilationInvariantLaw IsPosRayFamily.isOneDimPosRay A Qtilde f) :
    let U := LinearMap.range (realMatrix A)ᵀ.mulVecLin
    let S : Set (QPlus P A) := {Q ∈ Qtilde | f Q = 0}
    let S' : Set (AffineQuot U (QPlus P A)) := affineQuotMk U (QPlus P A) '' S
    let S'' : Set (PiPlus K) := psiAffineMap P A p hp '' S
    ∀ Q ∈ Qtilde,
      (Q ∈ S ↔ affineQuotMk U (QPlus P A) Q ∈ S') ∧
        (Q ∈ S ↔ psiAffineMap P A p hp Q ∈ S'') := by
  intro U S S' S'' Q _
  have hS := (isDilationInvariantSubset_zeroSet_iff IsPosRayFamily.isOneDimPosRay A hQtilde).mpr hf
  refine ⟨⟨fun h ↦ ⟨Q, h, rfl⟩, fun ⟨Q', hQ', hq⟩ ↦ ?_⟩, ⟨fun h ↦ ⟨Q, h, rfl⟩, fun ⟨Q', hQ',
    hp'⟩ ↦ ?_⟩⟩
  · obtain ⟨lam, rfl⟩ :=
    (dilation_orbit_iff_vsub_mem_range A Q' Q).mp ((affineQuotMk_eq_iff U).mp hq)
    exact (hS Q' lam).mp hQ'
  · obtain ⟨lam, rfl⟩ := (psi_eq_iff_dilation A p hp b hb Q' Q).2.mp
      ((psi_eq_iff_dilation A p hp b hb Q' Q).1.mp hp'.symm)
    exact (hS Q' lam).mp hQ'

/-- Appendix A subset-of-orbits chain (`sublaw`, `defSpp`, `equivS`): for all `Q : QPlus P A`,
the solution set `𝒮 = {Q ∈ Qtilde | f Q = 0}`, the orbit set
`𝒮' = {q | ∀ Q', π Q' = q → Q' ∈ 𝒮}`, and `𝒮'' = χ '' 𝒮'` satisfy `𝒮' = π '' 𝒮`,
`𝒮'' = ψ '' 𝒮`, and `Q ∈ 𝒮 ↔ π Q ∈ 𝒮' ↔ χ (π Q) ∈ 𝒮'' ↔ ψ Q ∈ 𝒮''`. -/
theorem lawSubset_orbit_chain [IsPosRayFamily P] (A : Matrix (Fin N) (Fin L) ℤ)
    (p : Fin K → Fin L → ℤ) (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
    (b : Basis (Fin K) ℝ (LinearMap.ker (realMatrix A).mulVecLin))
    (hb : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ)) (Qtilde : Set (QPlus P A))
    (hQtilde : IsDilationInvariantSubset IsPosRayFamily.isOneDimPosRay A Qtilde)
    (f : QPlus P A → ℝ) (hf : IsDilationInvariantLaw IsPosRayFamily.isOneDimPosRay A Qtilde f)
    (χ : AffineQuot (LinearMap.range (realMatrix A)ᵀ.mulVecLin) (QPlus P A) ≃ᵃ[ℝ] PiPlus K)
    (hχ : χ.toAffineMap.comp (affineQuotMk (LinearMap.range (realMatrix A)ᵀ.mulVecLin)
      (QPlus P A)) = psiAffineMap P A p hp) :
    let U := LinearMap.range (realMatrix A)ᵀ.mulVecLin
    let π := affineQuotMk U (QPlus P A)
    let S : Set (QPlus P A) := {Q ∈ Qtilde | f Q = 0}
    let S' : Set (AffineQuot U (QPlus P A)) := {q | ∀ Q', π Q' = q → Q' ∈ S}
    let S'' : Set (PiPlus K) := χ '' S'
    ∀ Q : QPlus P A,
      (S' = π '' S) ∧
        (S'' = psiAffineMap P A p hp '' S) ∧
        (Q ∈ S ↔ π Q ∈ S') ∧
        (π Q ∈ S' ↔ χ (π Q) ∈ S'') ∧
        (χ (π Q) ∈ S'' ↔ psiAffineMap P A p hp Q ∈ S'') := by
  intro U π S S' S'' Q
  have hS := (isDilationInvariantSubset_zeroSet_iff IsPosRayFamily.isOneDimPosRay A hQtilde).mpr hf
  have hS'_eq : S' = π '' S := by
    ext q
    induction q using affineQuot_inductionOn with | h Q₀ =>
    refine ⟨fun hq ↦ ⟨Q₀, hq Q₀ rfl, rfl⟩, fun ⟨Q', hQ', hq⟩ Q₁ hQ₁ ↦ ?_⟩
    obtain ⟨lam, rfl⟩ := (dilation_orbit_iff_vsub_mem_range A Q' Q₁).mp
      ((affineQuotMk_eq_iff U).mp (hq.trans hQ₁.symm))
    exact (hS Q' lam).mp hQ'
  have hχπ : ∀ Q' : QPlus P A, χ (π Q') = psiAffineMap P A p hp Q' :=
    fun Q' ↦ DFunLike.congr_fun hχ Q'
  have hS''_eq : S'' = psiAffineMap P A p hp '' S := by
    dsimp only [S'']
    rw [hS'_eq, Set.image_image]
    exact Set.image_congr fun Q' _ ↦ hχπ Q'
  refine ⟨hS'_eq, hS''_eq, ?_, ?_, ?_⟩
  · refine ⟨fun hQ Q' hQ' ↦ ?_, fun hq ↦ hq Q rfl⟩
    obtain ⟨lam, rfl⟩ := (dilation_orbit_iff_vsub_mem_range A Q Q').mp
      ((affineQuotMk_eq_iff U).mp hQ'.symm)
    exact (hS Q lam).mp hQ
  · refine ⟨fun h ↦ ⟨π Q, h, rfl⟩, fun h ↦ ?_⟩
    rw [hS''_eq] at h
    obtain ⟨Q', hQ', hψ⟩ := h
    rw [(affineQuotMk_eq_iff U).mpr
      ((psi_eq_iff_dilation A p hp b hb Q Q').1.mp (hψ.trans (hχπ Q))), hS'_eq]
    exact ⟨Q', hQ', rfl⟩
  · rw [hχπ Q]

/-- Buckingham's Π-theorem (`TPi`): every physical law `f Q = 0` that is dilationally invariant in
a dilationally invariant domain `Qtilde ⊆ QPlus P A` reduces to an equivalent law
`F (Π_1, ..., Π_K) = 0` on a basis of `K = dim (ker A)` dimensionless monomials `Π_k`. -/
theorem buckingham_pi_theorem (hP : ∀ i, IsOneDimPosRay (P i)) (A : Matrix (Fin N) (Fin L) ℤ)
    (Qtilde : Set (QPlus P A)) (hQtilde : IsDilationInvariantSubset hP A Qtilde)
    (f : QPlus P A → ℝ) (hf : IsDilationInvariantLaw hP A Qtilde f) :
    ∃ (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → Fin L → ℤ)
      (hp : ∀ k i, ∑ ℓ : Fin L, A i ℓ * p k ℓ = 0)
      (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin))) ℝ
        (LinearMap.ker (realMatrix A).mulVecLin))
      (_ : ∀ k ℓ, (b k : Fin L → ℝ) ℓ = (p k ℓ : ℝ))
      (F : PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → ℝ),
      (∀ Q ∈ Qtilde, ∀ lam : DilationGroup N,
        piProd hP A p hp (dilateQ hP A lam Q) = piProd hP A p hp Q) ∧
      (∀ Q ∈ Qtilde, f Q = 0 ↔ F (piProd hP A p hp Q) = 0) := by
  classical
  have : IsPosRayFamily P := ⟨hP⟩
  obtain ⟨p, hp, b, hb⟩ := exists_int_ker_basis A
  let S'' := psiAffineMap P A p hp '' {Q ∈ Qtilde | f Q = 0}
  refine ⟨p, hp, b, hb, (fun pi ↦ if pi ∈ S'' then 0 else 1),
    fun Q _ lam ↦ piProd_dilateQ hP A p hp lam Q, fun Q hQ ↦ ?_⟩
  have hiff := (lawSubset_iff_mem_piImage A p hp b hb Qtilde hQtilde f hf Q hQ).2
  have hpi : piProd hP A p hp Q = psiAffineMap P A p hp Q := (psiAffineMap_apply P A p hp Q).symm
  rw [hpi]
  dsimp only
  by_cases hmem : psiAffineMap P A p hp Q ∈ S''
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
    exact ⟨fun _ ↦ rfl, fun _ ↦ (hiff.mpr hmem).2⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmem h).elim]
    exact ⟨fun hfQ ↦ (hmem (hiff.mp ⟨hQ, hfQ⟩)).elim, by norm_num⟩

/-- Non-vacuous witness instantiating `buckingham_pi_theorem` on `R = ![ℝ, ℝ]` with a nontrivial
rank-`1`, nullity-`1` exponent matrix `A`. -/
theorem buckingham_pi_nonvacuous_witness :
    let R : Fin 2 → Type := fun _ ↦ ℝ
    let P : ∀ i, Set (R i) := fun _ ↦ posRay ℝ
    let hP : ∀ i, IsOneDimPosRay (P i) := fun _ ↦ isOneDimPosRay_posRay ℝ
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun
      | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => -1 | 1, 1 => -2
    ∃ (p : Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → Fin 2 → ℤ)
      (hp : ∀ k i, ∑ ℓ : Fin 2, A i ℓ * p k ℓ = 0)
      (b : Basis (Fin (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin))) ℝ
        (LinearMap.ker (realMatrix A).mulVecLin))
      (F : PiPlus (Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin)) → ℝ)
      (Q₀ Q₁ : QPlus P A),
      Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) = 1 ∧
      (∀ k ℓ, (b k : Fin 2 → ℝ) ℓ = (p k ℓ : ℝ)) ∧
      (∀ Q : QPlus P A, ∀ lam : DilationGroup 2,
        piProd hP A p hp (dilateQ hP A lam Q) = piProd hP A p hp Q) ∧
      F (piProd hP A p hp Q₀) = 0 ∧ F (piProd hP A p hp Q₁) ≠ 0 := by
  intro R P hP A
  have hker : Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) = 1 := by
    have hrn := rank_nullity_realMatrix A
    have h1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (realMatrix A).mulVecLin) :=
      Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨(![2, -1] : Fin 2 → ℝ),
        funext fun i ↦ by fin_cases i <;> simp [A, mulVec, dotProduct],
        fun h ↦ by simpa using congrFun h 0⟩)
    have h2 : 1 ≤ Module.finrank ℝ (LinearMap.range (realMatrix A).mulVecLin) :=
      Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨_, ⟨![1, 0], rfl⟩,
        fun h ↦ by simpa [A, mulVec, dotProduct] using congrFun h 0⟩)
    omega
  let h0 := isOneDimPosRay_derivedPos hP (fun i ↦ A i 0)
  let h1 := isOneDimPosRay_derivedPos hP (fun i ↦ A i 1)
  let uQ : QPlus P A := derivedProdMap hP A ⟨fun _ ↦ ⟨1, mem_posRay_iff.mpr one_pos⟩⟩
  let f : QPlus P A → ℝ := fun Q ↦
    (rayRatio h0 (uQ 0).2 (Q 0).1) ^ 2 / rayRatio h1 (uQ 1).2 (Q 1).1 - 1
  obtain ⟨p, hp, b, hb, F, hinv, hiff⟩ := buckingham_pi_theorem hP A Set.univ (fun _ _ ↦ Iff.rfl) f
    fun Q _ lam ↦ by
      dsimp only [f]; rw [dilateQ_apply, dilateQ_apply, rayRatio_smul_left, rayRatio_smul_left]
      have hd0 : (dilationFactor A lam 0).1 = (lam 0).1 / (lam 1).1 := by
        rw [dilationFactor_def, Fin.prod_univ_two]; simp [A, div_eq_mul_inv]
      have hd1 : (dilationFactor A lam 1).1 = ((lam 0).1 / (lam 1).1) ^ 2 := by
        rw [dilationFactor_def, Fin.prod_univ_two]; simp [A, div_eq_mul_inv]; ring
      rw [hd0, hd1, mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero 2 (div_ne_zero (lam 0).2.ne' (lam 1).2.ne'))]
  let Q₁ : QPlus P A := ⟨fun ℓ ↦ match ℓ with
    | 0 => ⟨(2 : ℝ) • (uQ 0).1, h0.smul_mem two_pos (uQ 0).2⟩ | 1 => uQ 1⟩
  exact ⟨p, hp, b, F, uQ, Q₁, hker, hb, fun Q lam ↦ hinv Q (Set.mem_univ Q) lam,
    (hiff uQ (Set.mem_univ uQ)).mp (by dsimp [f]; simp),
    fun hF ↦ (by dsimp [f, Q₁]; simp; norm_num : f Q₁ ≠ 0)
      ((hiff Q₁ (Set.mem_univ Q₁)).mpr hF)⟩

end PiTheorem

end Papers.arxiv_2404_19305
