module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.End.LocallyNilpotentSet
public import PaperLib.RingTheory.OreLocalization.DenominatorSet
public import PaperLib.RingTheory.OreLocalization.NormalElement
public import PaperLib.RingTheory.TwoSidedIdeal.PrimeSpectrum
public import PaperLib.RingTheory.WeylAlgebra.Simplicity
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.OreExtension.SkewPolynomial

import PaperLib.Algebra.OreExtension.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Generalized Weyl Algebras and $\Delta$-Local Nilpotence

This module formalizes under standard Lean axioms the theory of rank-$n$ generalized Weyl
algebras $A = D[X, Y; \sigma, a]$, their $\mathbb{Z}^n$-graded structure and realizations of Weyl
algebras $A_n$ and $A_1$, and the $\Delta$-local nilpotence criterion with respect to inner
derivations of coordinate generators (Section 2, lines 1425–1474 and Lemma 2.3 `\label{a1Jan20}`).

## Main declarations

- `Papers.«arxiv-2406.07569».IsGWAData`, `Papers.«arxiv-2406.07569».GWA`,
  `Papers.«arxiv-2406.07569».RingGWA`: compatibility predicate, universal presentation of
  $D[X, Y; \sigma, a]$, universal mapping property (`GWA.lift`), swap symmetry
  (`GWA.swapAlgEquiv`), and $\mathbb{Z}^n$-grading (`GWA.pbwLinearEquiv`, `GWA.isInternal_grade`,
  `GWA.gradedMonoid_grade`).
- `Papers.«arxiv-2406.07569».weylAlgebraGWAAlgEquiv`,
  `Papers.«arxiv-2406.07569».firstWeylAlgebraGWA1AlgEquiv`: realizations of $A_n$ and $A_1$ as
  generalized Weyl algebras over polynomial rings.
- `Papers.«arxiv-2406.07569».GWA.isUniformlyLocallyNilpotentSet_deltaX_iff`,
  `Papers.«arxiv-2406.07569».GWA.isUniformlyLocallyNilpotentSet_deltaY_iff`: $\Delta$- and
  $\Delta'$-local nilpotence criteria for $D[X, Y; \sigma, a]$.

## Source correspondence

- `main.tex` lines 1425–1452: `IsGWAData`, `GWA`, `RingGWA`,
  `GWA.lift`, `GWA.pbwLinearEquiv`, `GWA.isInternal_grade`, `GWA.gradedMonoid_grade`, `GWA1`,
  `weylAlgebraGWAAlgEquiv`, `firstWeylAlgebraGWA1AlgEquiv`.
- Lemma 2.3 (`\label{a1Jan20}`, lines 1453–1474): `GWA.polySubalgebraX`, `GWA.polySubalgebraY`,
  `sigmaSubOne`, `sigmaInvSubOne`, `sigmaInvSubOne_pow`, `isLocallyNilpotent_sigmaSubOne_iff`,
  `GWA.swapAlgEquiv`, `GWA.isUniformlyLocallyNilpotentSet_deltaX_iff`,
  `GWA.isUniformlyLocallyNilpotentSet_deltaY_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

/-! ### 1. Rank-$n$ generalized Weyl algebras $A = D[X, Y; \sigma, a]$ -/

/-- Upgrade a ring equivalence `e : D ≃+* D` on any associative unital ring `D` to `D ≃ₐ[ℤ] D`. -/
@[expose] def ringEquivToIntAlgEquiv {D : Type*} [Ring D] (e : D ≃+* D) : D ≃ₐ[ℤ] D :=
  { e with commutes' := by intro m; simp }
/-- Evaluation of `ringEquivToIntAlgEquiv` agrees with `e`. -/
@[simp, grind =] theorem ringEquivToIntAlgEquiv_apply {D : Type*} [Ring D] (e : D ≃+* D) (d : D) :
    ringEquivToIntAlgEquiv e d = e d := rfl
/-- Evaluation of `(ringEquivToIntAlgEquiv e).symm` agrees with `e.symm`. -/
@[simp, grind =] theorem ringEquivToIntAlgEquiv_symm_apply {D : Type*} [Ring D] (e : D ≃+* D)
    (d : D) : (ringEquivToIntAlgEquiv e).symm d = e.symm d := rfl

/-- Compatibility conditions on commuting $K$-algebra automorphisms `σ` of a $K$-algebra `D` and
central defining elements `a : Fin n → D` with `σ i (a j) = a j` whenever `i ≠ j`. -/
structure IsGWAData {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
    (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) : Prop where
  /-- The defining automorphisms `σ i` and `σ j` commute pointwise on `D`. -/
  comm_σ : ∀ (i j : Fin n) (d : D), σ i (σ j d) = σ j (σ i d)
  /-- Each defining element `a i` belongs to the center of `D`. -/
  mem_center : ∀ (i : Fin n), a i ∈ Subring.center D
  /-- Distinct-index invariance `σ i (a j) = a j` for `i ≠ j`. -/
  fix_other : ∀ ⦃i j : Fin n⦄, i ≠ j → σ i (a j) = a j

/-- Unfolding characterization of `IsGWAData`. -/
@[grind =] theorem isGWAData_iff {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
    {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D} :
    IsGWAData σ a ↔ (∀ (i j : Fin n) (d : D), σ i (σ j d) = σ j (σ i d)) ∧
      (∀ (i : Fin n), a i ∈ Subring.center D) ∧ (∀ ⦃i j : Fin n⦄, i ≠ j → σ i (a j) = a j) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace IsGWAData
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D}
private theorem mul_a_comm (h : IsGWAData σ a) (i : Fin n) (d : D) : d * a i = a i * d :=
  Subring.mem_center_iff.mp (h.mem_center i) d
private theorem mul_σ_a_comm (h : IsGWAData σ a) (i : Fin n) (d : D) :
    d * σ i (a i) = σ i (a i) * d := by
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using
    congrArg (σ i) (h.mul_a_comm i ((σ i).symm d))
private theorem symm_comm_σ (h : IsGWAData σ a) (i j : Fin n) (d : D) :
    (σ i).symm (σ j d) = σ j ((σ i).symm d) :=
  (σ i).injective <| by rw [AlgEquiv.apply_symm_apply, h.comm_σ i j, AlgEquiv.apply_symm_apply]
private theorem symm_comm_symm (h : IsGWAData σ a) (i j : Fin n) (d : D) :
    (σ i).symm ((σ j).symm d) = (σ j).symm ((σ i).symm d) :=
  (σ i).injective <| by
    rw [AlgEquiv.apply_symm_apply, ← h.symm_comm_σ j i, AlgEquiv.apply_symm_apply]
private theorem symm_fix_other (h : IsGWAData σ a) {i j : Fin n} (hij : i ≠ j) :
    (σ i).symm (a j) = a j := (σ i).injective <| by rw [AlgEquiv.apply_symm_apply, h.fix_other hij]
private theorem fix_σ_other (h : IsGWAData σ a) {i j : Fin n} (hij : i ≠ j) :
    σ i (σ j (a j)) = σ j (a j) := by rw [h.comm_σ i j, h.fix_other hij]
private theorem symm_fix_σ_other (h : IsGWAData σ a) {i j : Fin n} (hij : i ≠ j) :
    (σ i).symm (σ j (a j)) = σ j (a j) := by rw [h.symm_comm_σ i j, h.symm_fix_other hij]
/-- Swapping `σ i ↦ (σ i).symm` and `a i ↦ σ i (a i)` preserves `IsGWAData`. -/
theorem swap (h : IsGWAData σ a) : IsGWAData (fun i ↦ (σ i).symm) (fun i ↦ σ i (a i)) :=
  ⟨h.symm_comm_symm, fun i ↦ Subring.mem_center_iff.mpr (h.mul_σ_a_comm i),
    fun _ _ hij ↦ h.symm_fix_σ_other hij⟩
end IsGWAData

/-- Compatibility predicate for ring-level GWA data `(σ : Fin n → D ≃+* D)` and `a : Fin n → D`. -/
def IsRingGWAData {D : Type*} [Ring D] {n : ℕ} (σ : Fin n → (D ≃+* D)) (a : Fin n → D) : Prop :=
  IsGWAData (K := ℤ) (fun i ↦ ringEquivToIntAlgEquiv (σ i)) a
/-- Unfolding characterization of `IsRingGWAData`. -/
@[grind =] theorem isRingGWAData_iff {D : Type*} [Ring D] {n : ℕ}
    {σ : Fin n → (D ≃+* D)} {a : Fin n → D} :
    IsRingGWAData σ a ↔ (∀ (i j : Fin n) (d : D), σ i (σ j d) = σ j (σ i d)) ∧
      (∀ (i : Fin n), a i ∈ Subring.center D) ∧ (∀ ⦃i j : Fin n⦄, i ≠ j → σ i (a j) = a j) :=
  isGWAData_iff

namespace GWA
/-- Defining relations on `FreeAlgebra K (D ⊕ Fin n ⊕ Fin n)` presenting $D[X, Y; \sigma, a]$. -/
inductive Rel (K D : Type*) [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
    (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) :
    FreeAlgebra K (D ⊕ Fin n ⊕ Fin n) → FreeAlgebra K (D ⊕ Fin n ⊕ Fin n) → Prop
  | algMap (k : K) : Rel K D σ a (FreeAlgebra.ι K (Sum.inl (algebraMap K D k))) (algebraMap K _ k)
  | add (d₁ d₂ : D) : Rel K D σ a (FreeAlgebra.ι K (Sum.inl (d₁ + d₂)))
      (FreeAlgebra.ι K (Sum.inl d₁) + FreeAlgebra.ι K (Sum.inl d₂))
  | mul (d₁ d₂ : D) : Rel K D σ a (FreeAlgebra.ι K (Sum.inl (d₁ * d₂)))
      (FreeAlgebra.ι K (Sum.inl d₁) * FreeAlgebra.ι K (Sum.inl d₂))
  | y_mul_x (i : Fin n) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inr i)) * FreeAlgebra.ι K (Sum.inr (Sum.inl i)))
      (FreeAlgebra.ι K (Sum.inl (a i)))
  | x_mul_y (i : Fin n) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inl i)) * FreeAlgebra.ι K (Sum.inr (Sum.inr i)))
      (FreeAlgebra.ι K (Sum.inl (σ i (a i))))
  | x_mul_base (i : Fin n) (d : D) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inl i)) * FreeAlgebra.ι K (Sum.inl d))
      (FreeAlgebra.ι K (Sum.inl (σ i d)) * FreeAlgebra.ι K (Sum.inr (Sum.inl i)))
  | y_mul_base (i : Fin n) (d : D) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inr i)) * FreeAlgebra.ι K (Sum.inl d))
      (FreeAlgebra.ι K (Sum.inl ((σ i).symm d)) * FreeAlgebra.ι K (Sum.inr (Sum.inr i)))
  | x_comm (i j : Fin n) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inl i)) * FreeAlgebra.ι K (Sum.inr (Sum.inl j)))
      (FreeAlgebra.ι K (Sum.inr (Sum.inl j)) * FreeAlgebra.ι K (Sum.inr (Sum.inl i)))
  | y_comm (i j : Fin n) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inr i)) * FreeAlgebra.ι K (Sum.inr (Sum.inr j)))
      (FreeAlgebra.ι K (Sum.inr (Sum.inr j)) * FreeAlgebra.ι K (Sum.inr (Sum.inr i)))
  | x_y_comm {i j : Fin n} (hij : i ≠ j) : Rel K D σ a
      (FreeAlgebra.ι K (Sum.inr (Sum.inl i)) * FreeAlgebra.ι K (Sum.inr (Sum.inr j)))
      (FreeAlgebra.ι K (Sum.inr (Sum.inr j)) * FreeAlgebra.ι K (Sum.inr (Sum.inl i)))
end GWA

/-- The rank-$n$ generalized Weyl algebra $A = D[X, Y; \sigma, a]$ over `K` and `D`. -/
@[expose] def GWA (K D : Type*) [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
    (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) : Type _ := RingQuot (GWA.Rel K D σ a)
/-- Specialization of `GWA` to `K = ℤ`, giving $D[X, Y; \sigma, a]$ over an arbitrary ring `D`. -/
abbrev RingGWA (D : Type*) [Ring D] {n : ℕ} (σ : Fin n → (D ≃+* D)) (a : Fin n → D) : Type _ :=
  GWA ℤ D (fun i ↦ ringEquivToIntAlgEquiv (σ i)) a
/-- Rank-$1$ generalized Weyl algebra $D[x, y; \sigma, a]$ over a $K$-algebra `D`. -/
abbrev GWA1 (K D : Type*) [CommRing K] [Ring D] [Algebra K D]
    (σ : D ≃ₐ[K] D) (a : D) : Type _ := GWA K D (fun _ : Fin 1 ↦ σ) (fun _ : Fin 1 ↦ a)

namespace GWA
section Instances
variable (K D : Type*) [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D)
instance instRing : Ring (GWA K D σ a) := inferInstanceAs (Ring (RingQuot (Rel K D σ a)))
instance instInhabited : Inhabited (GWA K D σ a) :=
  inferInstanceAs (Inhabited (RingQuot (Rel K D σ a)))
instance (priority := 900) instSMul {R : Type*} [CommSemiring R] [Algebra R K] :
    SMul R (GWA K D σ a) := inferInstanceAs (SMul R (RingQuot (Rel K D σ a)))
instance (priority := 900) instAlgebraTower {R : Type*} [CommSemiring R] [Algebra R K] :
    Algebra R (GWA K D σ a) := inferInstanceAs (Algebra R (RingQuot (Rel K D σ a)))
instance instAlgebra : Algebra K (GWA K D σ a) := inferInstance
instance instIsScalarTower {R S : Type*} [CommSemiring R] [CommSemiring S]
    [SMul R S] [Algebra R K] [Algebra S K] [IsScalarTower R S K] :
    IsScalarTower R S (GWA K D σ a) :=
  inferInstanceAs (IsScalarTower R S (RingQuot (Rel K D σ a)))
instance instSMulCommClass {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R K] [Algebra S K] : SMulCommClass R S (GWA K D σ a) :=
  inferInstanceAs (SMulCommClass R S (RingQuot (Rel K D σ a)))
end Instances

section Presentation
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D}
/-- Canonical $K$-algebra homomorphism embedding the base ring `D` into `GWA K D σ a`. -/
@[expose] def ιD : D →ₐ[K] GWA K D σ a where
  toFun d := RingQuot.mkAlgHom K (Rel K D σ a) (FreeAlgebra.ι K (Sum.inl d))
  map_one' := by
    have h := RingQuot.mkAlgHom_rel K (Rel.algMap (K := K) (D := D) (σ := σ) (a := a) 1)
    rw [map_one, map_one, map_one] at h; exact h
  map_mul' d₁ d₂ := (RingQuot.mkAlgHom_rel K (Rel.mul d₁ d₂)).trans (map_mul _ _ _)
  map_zero' := by
    have h := RingQuot.mkAlgHom_rel K (Rel.algMap (K := K) (D := D) (σ := σ) (a := a) 0)
    rw [map_zero, map_zero, map_zero] at h; exact h
  map_add' d₁ d₂ := (RingQuot.mkAlgHom_rel K (Rel.add d₁ d₂)).trans (map_add _ _ _)
  commutes' k := (RingQuot.mkAlgHom_rel K (Rel.algMap k)).trans (AlgHom.commutes _ k)
/-- The $i$-th positive generator $X_i \in D[X, Y; \sigma, a]$. -/
@[expose] def X (i : Fin n) : GWA K D σ a :=
  RingQuot.mkAlgHom K (Rel K D σ a) (FreeAlgebra.ι K (Sum.inr (Sum.inl i)))
/-- The $i$-th negative generator $Y_i \in D[X, Y; \sigma, a]$. -/
@[expose] def Y (i : Fin n) : GWA K D σ a :=
  RingQuot.mkAlgHom K (Rel K D σ a) (FreeAlgebra.ι K (Sum.inr (Sum.inr i)))
/-- Defining relation $Y_i X_i = a_i$ in `GWA K D σ a`. -/
@[simp, grind =] theorem Y_mul_X (i : Fin n) : Y (σ := σ) (a := a) i * X i = ιD (a i) :=
  (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel K (Rel.y_mul_x i))
/-- Defining relation $X_i Y_i = \sigma_i(a_i)$ in `GWA K D σ a`. -/
@[simp, grind =] theorem X_mul_Y (i : Fin n) : X (σ := σ) (a := a) i * Y i = ιD (σ i (a i)) :=
  (map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel K (Rel.x_mul_y i))
/-- Skew commutation $X_i d = \sigma_i(d) X_i$ in `GWA K D σ a`. -/
theorem X_mul_ιD (i : Fin n) (d : D) : X (σ := σ) (a := a) i * ιD d = ιD (σ i d) * X i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel K (Rel.x_mul_base i d)).trans (map_mul _ _ _))
/-- Skew commutation $Y_i d = \sigma_i^{-1}(d) Y_i$ in `GWA K D σ a`. -/
theorem Y_mul_ιD (i : Fin n) (d : D) :
    Y (σ := σ) (a := a) i * ιD d = ιD ((σ i).symm d) * Y i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel K (Rel.y_mul_base i d)).trans (map_mul _ _ _))
/-- Commutation $X_i X_j = X_j X_i$ in `GWA K D σ a`. -/
theorem X_mul_X (i j : Fin n) : X (σ := σ) (a := a) i * X j = X j * X i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel K (Rel.x_comm i j)).trans (map_mul _ _ _))
/-- Commutation $Y_i Y_j = Y_j Y_i$ in `GWA K D σ a`. -/
theorem Y_mul_Y (i j : Fin n) : Y (σ := σ) (a := a) i * Y j = Y j * Y i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel K (Rel.y_comm i j)).trans (map_mul _ _ _))
/-- Off-diagonal commutation $X_i Y_j = Y_j X_i$ for $i \neq j$ in `GWA K D σ a`. -/
theorem X_mul_Y_of_ne {i j : Fin n} (hij : i ≠ j) :
    X (σ := σ) (a := a) i * Y j = Y j * X i :=
  (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel K (Rel.x_y_comm hij)).trans (map_mul _ _ _))
/-- Off-diagonal commutation $Y_i X_j = X_j Y_i$ for $i \neq j$ in `GWA K D σ a`. -/
theorem Y_mul_X_of_ne {i j : Fin n} (hij : i ≠ j) :
    Y (σ := σ) (a := a) i * X j = X j * Y i := (X_mul_Y_of_ne hij.symm).symm

/-- Predicate characterizing triples `(f, x, y)` in `B` satisfying the relations of `GWA K D σ a`.
-/
structure IsLiftTarget {B : Type*} [Ring B] [Algebra K B]
    (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) (f : D →ₐ[K] B) (x y : Fin n → B) : Prop where
  /-- Relation $y_i x_i = f(a_i)$. -/
  y_mul_x : ∀ i, y i * x i = f (a i)
  /-- Relation $x_i y_i = f(\sigma_i(a_i))$. -/
  x_mul_y : ∀ i, x i * y i = f (σ i (a i))
  /-- Skew commutation $x_i f(d) = f(\sigma_i(d)) x_i$. -/
  x_mul_base : ∀ i d, x i * f d = f (σ i d) * x i
  /-- Skew commutation $y_i f(d) = f(\sigma_i^{-1}(d)) y_i$. -/
  y_mul_base : ∀ i d, y i * f d = f ((σ i).symm d) * y i
  /-- Commutation $x_i x_j = x_j x_i$. -/
  x_comm : ∀ i j, x i * x j = x j * x i
  /-- Commutation $y_i y_j = y_j y_i$. -/
  y_comm : ∀ i j, y i * y j = y j * y i
  /-- Off-diagonal commutation $x_i y_j = y_j x_i$ for $i \neq j$. -/
  x_y_comm : ∀ ⦃i j⦄, i ≠ j → x i * y j = y j * x i

private theorem lift_freeAlgebra_rel {B : Type*} [Ring B] [Algebra K B]
    {f : D →ₐ[K] B} {x y : Fin n → B} (h : IsLiftTarget σ a f x y)
    {u v : FreeAlgebra K (D ⊕ Fin n ⊕ Fin n)} (hrel : Rel K D σ a u v) :
    FreeAlgebra.lift K (Sum.elim f (Sum.elim x y)) u =
      FreeAlgebra.lift K (Sum.elim f (Sum.elim x y)) v := by
  rcases hrel with ⟨k⟩ | ⟨d₁, d₂⟩ | ⟨d₁, d₂⟩ | ⟨i⟩ | ⟨i⟩ | ⟨i, d⟩ | ⟨i, d⟩ | ⟨i, j⟩ | ⟨i, j⟩ |
    @⟨i, j, hij⟩
  exacts [by simp [AlgHom.commutes], by simp [map_add], by simp [map_mul], by simp [h.y_mul_x i],
    by simp [h.x_mul_y i], by simp [h.x_mul_base i d], by simp [h.y_mul_base i d],
    by simp [h.x_comm i j], by simp [h.y_comm i j], by simp [h.x_y_comm hij]]

/-- Universal mapping property of `GWA K D σ a`. -/
def lift {B : Type*} [Ring B] [Algebra K B] :
    {t : (D →ₐ[K] B) × (Fin n → B) × (Fin n → B) //
      IsLiftTarget σ a t.1 t.2.1 t.2.2} ≃ (GWA K D σ a →ₐ[K] B) where
  toFun t := RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (Sum.elim t.1.1 (Sum.elim t.1.2.1 t.1.2.2)),
      fun _ _ hrel ↦ lift_freeAlgebra_rel t.2 hrel⟩
  invFun F := ⟨(F.comp ιD, F ∘ X, F ∘ Y),
    { y_mul_x := fun i ↦ by
        dsimp only [Function.comp_apply, AlgHom.comp_apply]; rw [← map_mul, Y_mul_X]
      x_mul_y := fun i ↦ by
        dsimp only [Function.comp_apply, AlgHom.comp_apply]; rw [← map_mul, X_mul_Y]
      x_mul_base := fun i d ↦ by
        dsimp only [Function.comp_apply, AlgHom.comp_apply]; rw [← map_mul, ← map_mul, X_mul_ιD]
      y_mul_base := fun i d ↦ by
        dsimp only [Function.comp_apply, AlgHom.comp_apply]; rw [← map_mul, ← map_mul, Y_mul_ιD]
      x_comm := fun i j ↦ by dsimp only [Function.comp_apply]; rw [← map_mul, ← map_mul, X_mul_X]
      y_comm := fun i j ↦ by dsimp only [Function.comp_apply]; rw [← map_mul, ← map_mul, Y_mul_Y]
      x_y_comm := fun i j hij ↦ by
        dsimp only [Function.comp_apply]; rw [← map_mul, ← map_mul, X_mul_Y_of_ne hij] }⟩
  left_inv t := Subtype.ext <| Prod.ext
    (AlgHom.ext fun d ↦ (RingQuot.liftAlgHom_mkAlgHom_apply K _ _
      (FreeAlgebra.ι K (Sum.inl d))).trans (FreeAlgebra.lift_ι_apply _ _))
    (Prod.ext
      (funext fun i ↦ (RingQuot.liftAlgHom_mkAlgHom_apply K _ _
        (FreeAlgebra.ι K (Sum.inr (Sum.inl i)))).trans (FreeAlgebra.lift_ι_apply _ _))
      (funext fun i ↦ (RingQuot.liftAlgHom_mkAlgHom_apply K _ _
        (FreeAlgebra.ι K (Sum.inr (Sum.inr i)))).trans (FreeAlgebra.lift_ι_apply _ _)))
  right_inv F := by
    apply RingQuot.ringQuot_ext' K; apply FreeAlgebra.hom_ext; ext (d | i | i) <;>
      exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Evaluating `GWA.lift` on `ιD d`. -/
@[simp, grind =] theorem lift_ιD {B : Type*} [Ring B] [Algebra K B]
    (t : {t : (D →ₐ[K] B) × (Fin n → B) × (Fin n → B) // IsLiftTarget σ a t.1 t.2.1 t.2.2})
    (d : D) : lift t (ιD d) = t.1.1 d :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
/-- Evaluating `GWA.lift` on `X i`. -/
@[simp, grind =] theorem lift_X {B : Type*} [Ring B] [Algebra K B]
    (t : {t : (D →ₐ[K] B) × (Fin n → B) × (Fin n → B) // IsLiftTarget σ a t.1 t.2.1 t.2.2})
    (i : Fin n) : lift t (X i) = t.1.2.1 i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
/-- Evaluating `GWA.lift` on `Y i`. -/
@[simp, grind =] theorem lift_Y {B : Type*} [Ring B] [Algebra K B]
    (t : {t : (D →ₐ[K] B) × (Fin n → B) × (Fin n → B) // IsLiftTarget σ a t.1 t.2.1 t.2.2})
    (i : Fin n) : lift t (Y i) = t.1.2.2 i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
/-- Extensionality of $K$-algebra homomorphisms out of `GWA K D σ a`. -/
@[ext (iff := false)] theorem algHom_ext {B : Type*} [Ring B] [Algebra K B]
    {f g : GWA K D σ a →ₐ[K] B} (hD : ∀ d : D, f (ιD d) = g (ιD d))
    (hX : ∀ i : Fin n, f (X i) = g (X i)) (hY : ∀ i : Fin n, f (Y i) = g (Y i)) : f = g :=
  lift.symm.injective <| Subtype.ext <| Prod.ext (AlgHom.ext hD) (Prod.ext (funext hX) (funext hY))

/-- Structural induction principle on `GWA K D σ a`. -/
@[elab_as_elim] theorem induction_on {motive : GWA K D σ a → Prop} (w : GWA K D σ a)
    (hbase : ∀ d : D, motive (ιD d)) (hX : ∀ i : Fin n, motive (X i))
    (hY : ∀ i : Fin n, motive (Y i)) (hadd : ∀ u v, motive u → motive v → motive (u + v))
    (hmul : ∀ u v, motive u → motive v → motive (u * v)) : motive w := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K D σ a) w
  induction u with
  | grade0 k =>
    have hk : RingQuot.mkAlgHom K (Rel K D σ a)
        (algebraMap K (FreeAlgebra K (D ⊕ Fin n ⊕ Fin n)) k) =
        ιD (σ := σ) (a := a) (algebraMap K D k) :=
      (AlgHom.commutes _ k).trans ((ιD (σ := σ) (a := a)).commutes k).symm
    exact hk ▸ hbase (algebraMap K D k)
  | grade1 s => rcases s with d | i | i; exacts [hbase d, hX i, hY i]
  | add _ _ ih₁ ih₂ => rw [map_add]; exact hadd _ _ ih₁ ih₂
  | mul _ _ ih₁ ih₂ => rw [map_mul]; exact hmul _ _ ih₁ ih₂

private theorem isLiftTarget_swap (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) :
    IsLiftTarget σ a (ιD (K := K) (σ := fun i ↦ (σ i).symm) (a := fun i ↦ σ i (a i)))
      (Y (K := K) (σ := fun i ↦ (σ i).symm) (a := fun i ↦ σ i (a i)))
      (X (K := K) (σ := fun i ↦ (σ i).symm) (a := fun i ↦ σ i (a i))) :=
  { y_mul_x := fun i ↦ (X_mul_Y i).trans (by rw [AlgEquiv.symm_apply_apply]),
    x_mul_y := fun i ↦ Y_mul_X i, x_mul_base := fun i d ↦ Y_mul_ιD i d,
    y_mul_base := fun i d ↦ X_mul_ιD i d, x_comm := Y_mul_Y, y_comm := X_mul_X,
    x_y_comm := fun _ _ hij ↦ Y_mul_X_of_ne hij }
private theorem isLiftTarget_swap_inv (σ : Fin n → (D ≃ₐ[K] D)) (a : Fin n → D) :
    IsLiftTarget (fun i ↦ (σ i).symm) (fun i ↦ σ i (a i)) (ιD (K := K) (σ := σ) (a := a))
      (Y (K := K) (σ := σ) (a := a)) (X (K := K) (σ := σ) (a := a)) :=
  { y_mul_x := fun i ↦ X_mul_Y i,
    x_mul_y := fun i ↦ (Y_mul_X i).trans (by rw [AlgEquiv.symm_apply_apply]),
    x_mul_base := fun i d ↦ Y_mul_ιD i d, y_mul_base := fun i d ↦ X_mul_ιD i d,
    x_comm := Y_mul_Y, y_comm := X_mul_X, x_y_comm := fun _ _ hij ↦ Y_mul_X_of_ne hij }

/-- Generator-swap $K$-algebra isomorphism
$D[X, Y; \sigma, a] \simeq_K D[Y, X; \sigma^{-1}, \sigma(a)]$ exchanging $X_i$ and $Y_i$. -/
def swapAlgEquiv : GWA K D σ a ≃ₐ[K] GWA K D (fun i ↦ (σ i).symm) (fun i ↦ σ i (a i)) :=
  AlgEquiv.ofAlgHom (lift ⟨(ιD, Y, X), isLiftTarget_swap σ a⟩)
    (lift ⟨(ιD, Y, X), isLiftTarget_swap_inv σ a⟩)
    (algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
    (algHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))
/-- `swapAlgEquiv` fixes `ιD d`. -/
@[simp, grind =] theorem swapAlgEquiv_ιD (d : D) :
    swapAlgEquiv (σ := σ) (a := a) (ιD d) = ιD d := by simp [swapAlgEquiv]
/-- `swapAlgEquiv` sends `X i` to `Y i`. -/
@[simp, grind =] theorem swapAlgEquiv_X (i : Fin n) :
    swapAlgEquiv (σ := σ) (a := a) (X i) = Y i := by simp [swapAlgEquiv]
/-- `swapAlgEquiv` sends `Y i` to `X i`. -/
@[simp, grind =] theorem swapAlgEquiv_Y (i : Fin n) :
    swapAlgEquiv (σ := σ) (a := a) (Y i) = X i := by simp [swapAlgEquiv]
end Presentation

/-! ### $\mathbb{Z}^n$-graded decomposition $A = \bigoplus_{\alpha \in \mathbb{Z}^n} D v_\alpha$ -/

section Grading
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D}
private def unitVec {n : ℕ} (i : Fin n) (m : ℤ) : Fin n → ℤ := fun j ↦ if j = i then m else 0
@[simp] private theorem unitVec_same {n : ℕ} (i : Fin n) (m : ℤ) : unitVec i m i = m := by
  simp [unitVec]
@[simp] private theorem unitVec_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (m : ℤ) :
    unitVec i m j = 0 := by simp [unitVec, h]
@[simp] private theorem unitVec_zero {n : ℕ} (i : Fin n) : unitVec i 0 = 0 := by
  ext j; simp [unitVec]

/-- Signed generator power $v_{\alpha_i}(i)$, equal to $X_i^m$ ($m \ge 0$) or $Y_i^{-m}$ ($m < 0$).
-/
def genPow (i : Fin n) (m : ℤ) : GWA K D σ a :=
  if 0 ≤ m then X i ^ m.toNat else Y i ^ (-m).toNat
/-- At exponent `0`, `genPow i 0 = 1`. -/
@[simp, grind =] theorem genPow_zero (i : Fin n) : genPow (σ := σ) (a := a) i 0 = 1 := by
  simp [genPow]
/-- Non-negative values of `genPow` give powers of `X i`. -/
theorem genPow_ofNat (i : Fin n) (k : ℕ) : genPow (σ := σ) (a := a) i (k : ℤ) = X i ^ k := by
  simp [genPow]
/-- Non-positive values of `genPow` give powers of `Y i`. -/
theorem genPow_neg_ofNat (i : Fin n) (k : ℕ) : genPow (σ := σ) (a := a) i (-(k : ℤ)) = Y i ^ k := by
  dsimp only [genPow]; split_ifs with h
  · obtain rfl : k = 0 := by omega
    simp
  · simp
private theorem swapAlgEquiv_genPow (i : Fin n) (m : ℤ) :
    swapAlgEquiv (σ := σ) (a := a) (genPow i m) = genPow i (-m) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    rw [genPow_ofNat, genPow_neg_ofNat, map_pow, swapAlgEquiv_X]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [neg_neg, genPow_neg_ofNat, genPow_ofNat, map_pow, swapAlgEquiv_Y]
private theorem commute_X_genPow_of_ne {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    Commute (X (σ := σ) (a := a) i) (genPow j m) := by
  dsimp only [genPow]; split_ifs
  exacts [Commute.pow_right (X_mul_X i j) _, Commute.pow_right (X_mul_Y_of_ne hij) _]

/-- Canonical $\mathbb{Z}^n$-graded monomial $v_\alpha = v_{\alpha_1}(1) \cdots v_{\alpha_n}(n)$. -/
def v (α : Fin n → ℤ) : GWA K D σ a := ((List.finRange n).map fun i ↦ genPow i (α i)).prod
/-- At multi-index `0`, `v 0 = 1`. -/
@[simp, grind =] theorem v_zero : v (σ := σ) (a := a) 0 = 1 := by simp [v]
private theorem swapAlgEquiv_v (α : Fin n → ℤ) :
    swapAlgEquiv (σ := σ) (a := a) (v α) = v (-α) := by
  dsimp only [v]
  have haux : ∀ l : List (Fin n),
      swapAlgEquiv (σ := σ) (a := a) ((l.map fun i ↦ genPow i (α i)).prod) =
        (l.map fun i ↦ genPow i ((-α) i)).prod := fun l ↦ by
    induction l with | nil => simp | cons i tl ih => simp [map_mul, swapAlgEquiv_genPow, ih]
  exact haux (List.finRange n)
private theorem ιD_commute_genPow_of_fixed {d : D} {j : Fin n}
    (h1 : σ j d = d) (h2 : (σ j).symm d = d) (m : ℤ) :
    Commute (ιD (σ := σ) (a := a) d) (genPow j m) := by
  have hx : Commute (ιD (σ := σ) (a := a) d) (X j) := (X_mul_ιD j d).trans (by rw [h1]) |>.symm
  have hy : Commute (ιD (σ := σ) (a := a) d) (Y j) := (Y_mul_ιD j d).trans (by rw [h2]) |>.symm
  dsimp only [genPow]; split_ifs; exacts [hx.pow_right _, hy.pow_right _]
private theorem X_mul_genPow_self (i : Fin n) (m : ℤ) :
    X (σ := σ) (a := a) i * genPow i m =
      (if 0 ≤ m then 1 else ιD (σ i (a i))) * genPow i (m + 1) := by
  split_ifs with hm
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    rw [one_mul, genPow_ofNat, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
      genPow_ofNat, pow_succ']
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
    rw [genPow_neg_ofNat, show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega, genPow_neg_ofNat,
      pow_succ', ← mul_assoc, X_mul_Y]
private theorem list_prod_mul_at_index {l : List (Fin n)} (hl : l.Nodup) {i : Fin n} (hi : i ∈ l)
    (u c : GWA K D σ a) (f g : Fin n → GWA K D σ a)
    (hfg_ne : ∀ j ∈ l, j ≠ i → f j = g j) (hu_comm : ∀ j ∈ l, j ≠ i → Commute u (f j))
    (hc_comm : ∀ j ∈ l, j ≠ i → Commute (f j) c) (hi_eq : u * f i = c * g i) :
    u * (l.map f).prod = c * (l.map g).prod := by
  induction l with
  | nil => cases hi
  | cons j tl ih =>
    rw [List.nodup_cons] at hl; rcases List.mem_cons.mp hi with rfl | hitl
    · simp only [List.map_cons, List.prod_cons, ← mul_assoc, hi_eq]; congr 2
      exact List.map_congr_left fun k hk ↦
        hfg_ne k (List.mem_cons_of_mem _ hk) (fun hki ↦ hl.1 (hki ▸ hk))
    · have hji : j ≠ i := fun h ↦ hl.1 (h ▸ hitl)
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, (hu_comm j List.mem_cons_self hji).eq, mul_assoc,
        ih hl.2 hitl (fun k hk ↦ hfg_ne k (List.mem_cons_of_mem _ hk))
          (fun k hk ↦ hu_comm k (List.mem_cons_of_mem _ hk))
          (fun k hk ↦ hc_comm k (List.mem_cons_of_mem _ hk)),
        ← mul_assoc, (hc_comm j List.mem_cons_self hji).eq, hfg_ne j List.mem_cons_self hji,
        mul_assoc]
private theorem X_mul_v_unitVec (h : IsGWAData σ a) (i : Fin n) (α : Fin n → ℤ) :
    X (σ := σ) (a := a) i * v α =
      (if 0 ≤ α i then 1 else ιD (σ i (a i))) * v (α + unitVec i 1) :=
  list_prod_mul_at_index (List.nodup_finRange n) (List.mem_finRange i)
    (X i) (if 0 ≤ α i then 1 else ιD (σ i (a i)))
    (fun j ↦ genPow j (α j)) (fun j ↦ genPow j ((α + unitVec i 1) j))
    (fun j _ hji ↦ by simp [hji]) (fun j _ hji ↦ commute_X_genPow_of_ne hji.symm (α j))
    (fun j _ hji ↦ by split_ifs; exacts [Commute.one_right _,
      (ιD_commute_genPow_of_fixed (h.fix_σ_other hji) (h.symm_fix_σ_other hji) (α j)).symm])
    (by simp [X_mul_genPow_self])
private theorem Y_mul_v_unitVec (h : IsGWAData σ a) (i : Fin n) (α : Fin n → ℤ) :
    Y (σ := σ) (a := a) i * v α =
      (if α i ≤ 0 then 1 else ιD (a i)) * v (α - unitVec i 1) := by
  apply swapAlgEquiv.injective
  rw [map_mul, swapAlgEquiv_Y, swapAlgEquiv_v, X_mul_v_unitVec h.swap, map_mul, swapAlgEquiv_v]
  have hidx : -α + unitVec i 1 = -(α - unitVec i 1) := by
    ext j; by_cases hji : j = i <;> simp [unitVec, hji]; omega
  rw [hidx]; congr 1; simp only [Pi.neg_apply]
  split_ifs with h1 h2; exacts [by simp, by omega, by omega, by simp]

private noncomputable def repBaseAlgHom : D →ₐ[K] Module.End K ((Fin n → ℤ) →₀ D) where
  toFun d := Finsupp.lsum K fun α ↦ (Finsupp.lsingle α).comp (LinearMap.mulLeft K d)
  map_one' := Finsupp.lhom_ext fun _ _ ↦ by simp
  map_mul' _ _ := Finsupp.lhom_ext fun _ _ ↦ by simp
  map_zero' := Finsupp.lhom_ext fun _ _ ↦ by simp
  map_add' _ _ := Finsupp.lhom_ext fun _ _ ↦ by simp [add_mul]
  commutes' _ := Finsupp.lhom_ext fun _ _ ↦ by simp [Algebra.smul_def]
private noncomputable def repX (i : Fin n) : Module.End K ((Fin n → ℤ) →₀ D) :=
  Finsupp.lsum K fun α ↦ (Finsupp.lsingle (α + unitVec i 1)).comp
    (if 0 ≤ α i then (σ i).toLinearMap
     else (LinearMap.mulRight K (σ i (a i))).comp (σ i).toLinearMap)
private noncomputable def repY (i : Fin n) : Module.End K ((Fin n → ℤ) →₀ D) :=
  Finsupp.lsum K fun α ↦ (Finsupp.lsingle (α - unitVec i 1)).comp
    (if α i ≤ 0 then (σ i).symm.toLinearMap
     else (LinearMap.mulRight K (a i)).comp (σ i).symm.toLinearMap)
@[simp] private theorem repBaseAlgHom_single (d : D) (α : Fin n → ℤ) (c : D) :
    repBaseAlgHom (K := K) d (Finsupp.single α c) = Finsupp.single α (d * c) := by
  simp [repBaseAlgHom]
@[simp] private theorem repX_single (i : Fin n) (α : Fin n → ℤ) (c : D) :
    repX (K := K) (σ := σ) (a := a) i (Finsupp.single α c) =
      Finsupp.single (α + unitVec i 1) (if 0 ≤ α i then σ i c else σ i c * σ i (a i)) := by
  dsimp only [repX]; rw [Finsupp.lsum_single]; split_ifs <;> rfl
@[simp] private theorem repY_single (i : Fin n) (α : Fin n → ℤ) (c : D) :
    repY (K := K) (σ := σ) (a := a) i (Finsupp.single α c) =
      Finsupp.single (α - unitVec i 1)
        (if α i ≤ 0 then (σ i).symm c else (σ i).symm c * a i) := by
  dsimp only [repY]; rw [Finsupp.lsum_single]; split_ifs <;> rfl
private theorem isLiftTarget_rep (h : IsGWAData σ a) :
    IsLiftTarget σ a (repBaseAlgHom (K := K)) (repX (K := K) (σ := σ) (a := a))
      (repY (K := K) (σ := σ) (a := a)) where
  y_mul_x i := Finsupp.lhom_ext fun α c ↦ by
    simp only [mul_apply_eq_comp, repX_single, repY_single, repBaseAlgHom_single,
      add_sub_cancel_right, Pi.add_apply, unitVec_same]
    split_ifs with h1 h2; all_goals try omega
    all_goals simp [h.mul_a_comm i c]
  x_mul_y i := Finsupp.lhom_ext fun α c ↦ by
    simp only [mul_apply_eq_comp, repX_single, repY_single, repBaseAlgHom_single,
      sub_add_cancel, Pi.sub_apply, unitVec_same]
    split_ifs with h1 h2; all_goals try omega
    all_goals simp [h.mul_σ_a_comm i c]
  x_mul_base i d := Finsupp.lhom_ext fun α c ↦ by
    simp only [mul_apply_eq_comp, repX_single, repBaseAlgHom_single, map_mul]
    split_ifs <;> simp [mul_assoc]
  y_mul_base i d := Finsupp.lhom_ext fun α c ↦ by
    simp only [mul_apply_eq_comp, repY_single, repBaseAlgHom_single, map_mul]
    split_ifs <;> simp [mul_assoc]
  x_comm i j := by
    rcases eq_or_ne i j with rfl | hij; · rfl
    refine Finsupp.lhom_ext fun α c ↦ ?_
    simp only [mul_apply_eq_comp, repX_single, Pi.add_apply, unitVec_of_ne hij,
      unitVec_of_ne hij.symm, add_zero, add_right_comm α]; congr 1; split_ifs
    · exact h.comm_σ i j c
    · rw [map_mul, h.comm_σ i j, h.fix_σ_other hij]
    · rw [map_mul, h.comm_σ i j, h.fix_σ_other hij.symm]
    · rw [map_mul, map_mul, h.comm_σ i j, h.fix_σ_other hij, h.fix_σ_other hij.symm,
        mul_assoc, ← h.mul_σ_a_comm j (σ i (a i)), ← mul_assoc]
  y_comm i j := by
    rcases eq_or_ne i j with rfl | hij; · rfl
    refine Finsupp.lhom_ext fun α c ↦ ?_
    simp only [mul_apply_eq_comp, repY_single, Pi.sub_apply, unitVec_of_ne hij,
      unitVec_of_ne hij.symm, sub_zero, sub_right_comm α]; congr 1
    split_ifs <;> simp only [map_mul, h.symm_comm_symm i j, h.symm_fix_other hij,
      h.symm_fix_other hij.symm, mul_assoc, h.mul_a_comm j]
  x_y_comm i j hij := Finsupp.lhom_ext fun α c ↦ by
    have hidx : α - unitVec j 1 + unitVec i 1 = α + unitVec i 1 - unitVec j 1 := by
      ext k; simp [sub_eq_add_neg, add_right_comm]
    simp only [mul_apply_eq_comp, repX_single, repY_single, Pi.sub_apply, Pi.add_apply,
      unitVec_of_ne hij.symm, unitVec_of_ne hij, sub_zero, add_zero, hidx]; congr 1; split_ifs
    · exact (h.symm_comm_σ j i c).symm
    · rw [map_mul, h.symm_comm_σ j i, h.fix_other hij]
    · rw [map_mul, h.symm_comm_σ j i, h.symm_fix_σ_other hij.symm]
    · rw [map_mul, map_mul, h.symm_comm_σ j i, h.fix_other hij, h.symm_fix_σ_other hij.symm,
        mul_assoc, ← h.mul_a_comm j (σ i (a i)), ← mul_assoc]
private noncomputable def repAlgHom (h : IsGWAData σ a) :
    GWA K D σ a →ₐ[K] Module.End K ((Fin n → ℤ) →₀ D) :=
  lift (K := K) (D := D) (σ := σ) (a := a) (B := Module.End K ((Fin n → ℤ) →₀ D))
    ⟨(repBaseAlgHom (K := K), repX (K := K) (σ := σ) (a := a),
      repY (K := K) (σ := σ) (a := a)), isLiftTarget_rep h⟩

/-- Universal $\mathbb{Z}^n$-graded PBW map `((Fin n → ℤ) →₀ D) →ₗ[K] GWA K D σ a`. -/
noncomputable def pbwLinearMap : ((Fin n → ℤ) →₀ D) →ₗ[K] GWA K D σ a :=
  Finsupp.lsum K fun α ↦ (LinearMap.mulRight K (v (σ := σ) (a := a) α)).comp ιD.toLinearMap
/-- Evaluation of `pbwLinearMap` on a single homogeneous term. -/
@[simp, grind =] theorem pbwLinearMap_single (α : Fin n → ℤ) (d : D) :
    pbwLinearMap (σ := σ) (a := a) (Finsupp.single α d) = ιD d * v α := by simp [pbwLinearMap]
private theorem mul_pbwLinearMap_eq (h : IsGWAData σ a) (w : GWA K D σ a)
    (f : (Fin n → ℤ) →₀ D) : w * pbwLinearMap f = pbwLinearMap (repAlgHom h w f) := by
  induction w using induction_on generalizing f with
  | hbase d =>
    refine Finsupp.induction_linear f (by simp) (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])
      fun α c ↦ by simp [repAlgHom, ← mul_assoc, ← map_mul]
  | hX i =>
    refine Finsupp.induction_linear f (by simp) (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])
      fun α c ↦ ?_
    rw [pbwLinearMap_single, ← mul_assoc, X_mul_ιD, mul_assoc, X_mul_v_unitVec h, repAlgHom,
      lift_X, repX_single, pbwLinearMap_single]; split_ifs <;> simp [mul_assoc]
  | hY i =>
    refine Finsupp.induction_linear f (by simp) (fun _ _ h₁ h₂ ↦ by simp [mul_add, h₁, h₂])
      fun α c ↦ ?_
    rw [pbwLinearMap_single, ← mul_assoc, Y_mul_ιD, mul_assoc, Y_mul_v_unitVec h, repAlgHom,
      lift_Y, repY_single, pbwLinearMap_single]; split_ifs <;> simp [mul_assoc]
  | hadd _ _ ih₁ ih₂ => simp [add_mul, ih₁, ih₂]
  | hmul _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ih₁, map_mul, mul_apply_eq_comp]
private theorem repAlgHom_genPow_single_exists (h : IsGWAData σ a) (i : Fin n) (m : ℤ)
    (α : Fin n → ℤ) (c : D) : ∃ c' : D, (α i = 0 ∧ c = 1 → c' = 1) ∧
      repAlgHom h (genPow i m) (Finsupp.single α c) = Finsupp.single (α + unitVec i m) c' := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) := ⟨m.toNat, by omega⟩
    clear hm; rw [genPow_ofNat, map_pow]
    induction k with
    | zero => exact ⟨c, fun ⟨_, hc⟩ ↦ hc, by simp⟩
    | succ k ih =>
      obtain ⟨c', hc1, ih⟩ := ih
      have hst : α + unitVec i (k : ℤ) + unitVec i 1 = α + unitVec i ((k + 1 : ℕ) : ℤ) := by
        ext j; by_cases hji : j = i <;> simp [unitVec, hji, add_assoc]
      refine ⟨if 0 ≤ (α + unitVec i (k : ℤ)) i then σ i c' else σ i c' * σ i (a i),
        fun ⟨hα0, hc⟩ ↦ ?_, by rw [pow_succ', mul_apply_eq_comp, ih, repAlgHom, lift_X, repX_single,
          hst]⟩
      have hge : 0 ≤ (α + unitVec i (k : ℤ)) i := by simp [hα0]
      split_ifs; rw [hc1 ⟨hα0, hc⟩, map_one]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    clear hm; rw [genPow_neg_ofNat, map_pow]
    induction k with
    | zero => exact ⟨c, fun ⟨_, hc⟩ ↦ hc, by simp⟩
    | succ k ih =>
      obtain ⟨c', hc1, ih⟩ := ih
      have hst : α + unitVec i (-(k : ℤ)) - unitVec i 1 = α + unitVec i (-((k + 1 : ℕ) : ℤ)) := by
        ext j; by_cases hji : j = i <;> simp [unitVec, hji]; omega
      refine ⟨if (α + unitVec i (-(k : ℤ))) i ≤ 0 then (σ i).symm c' else (σ i).symm c' * a i,
        fun ⟨hα0, hc⟩ ↦ ?_, by rw [pow_succ', mul_apply_eq_comp, ih, repAlgHom, lift_Y, repY_single,
          hst]⟩
      have hle : (α + unitVec i (-(k : ℤ))) i ≤ 0 := by simp [hα0]
      split_ifs; rw [hc1 ⟨hα0, hc⟩, map_one]
private theorem repAlgHom_v_single_zero (h : IsGWAData σ a) (α : Fin n → ℤ) :
    repAlgHom h (v α) (Finsupp.single 0 1) = Finsupp.single α 1 := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      repAlgHom h ((l.map fun i ↦ genPow i (α i)).prod) (Finsupp.single 0 1) =
        Finsupp.single (fun j ↦ if j ∈ l then α j else 0) 1 := fun l hl ↦ by
    induction l with
    | nil => simp [show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl]
    | cons i tl ih =>
      rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp,
        ih hl.2]
      obtain ⟨c', hc1, hrep⟩ := repAlgHom_genPow_single_exists h i (α i)
        (fun j ↦ if j ∈ tl then α j else 0) 1
      rw [hrep, hc1 ⟨by simp [hl.1], rfl⟩]
      congr 1; ext j; by_cases hji : j = i <;> simp [unitVec, hji, hl.1]
  simpa [v, List.mem_finRange] using haux (List.finRange n) (List.nodup_finRange n)

/-- $\mathbb{Z}^n$-graded PBW $K$-linear equivalence `((Fin n → ℤ) →₀ D) ≃ₗ[K] GWA K D σ a`. -/
noncomputable def pbwLinearEquiv (h : IsGWAData σ a) :
    ((Fin n → ℤ) →₀ D) ≃ₗ[K] GWA K D σ a :=
  LinearEquiv.ofBijective pbwLinearMap
    ⟨Function.LeftInverse.injective (g := fun w ↦ repAlgHom h w (Finsupp.single 0 1)) fun f ↦
        Finsupp.induction_linear f (by simp) (fun _ _ h₁ h₂ ↦ by simp [map_add, h₁, h₂])
          fun α d ↦ by
            dsimp only; rw [pbwLinearMap_single, map_mul, mul_apply_eq_comp,
              repAlgHom_v_single_zero h]; simp [repAlgHom],
      fun w ↦ ⟨repAlgHom h w (Finsupp.single 0 1), by
        simpa using (mul_pbwLinearMap_eq h w (Finsupp.single 0 1)).symm⟩⟩
/-- Evaluation of `pbwLinearEquiv` on a single homogeneous term. -/
@[simp, grind =] theorem pbwLinearEquiv_single (h : IsGWAData σ a) (α : Fin n → ℤ) (d : D) :
    pbwLinearEquiv h (Finsupp.single α d) = ιD d * v α := pbwLinearMap_single α d
/-- Inverse of `pbwLinearEquiv` on `ιD d * v α`. -/
@[simp, grind =] theorem pbwLinearEquiv_symm_ιD_mul_v (h : IsGWAData σ a) (α : Fin n → ℤ) (d : D) :
    (pbwLinearEquiv h).symm (ιD d * v α) = Finsupp.single α d :=
  (pbwLinearEquiv h).symm_apply_eq.mpr (pbwLinearEquiv_single h α d).symm
/-- Under `IsGWAData σ a`, the canonical map `ιD : D →ₐ[K] GWA K D σ a` is injective. -/
theorem ιD_injective (h : IsGWAData σ a) :
    Function.Injective (ιD (K := K) (σ := σ) (a := a)) := fun d₁ d₂ hd ↦ by
  have hs : Finsupp.single (0 : Fin n → ℤ) d₁ = Finsupp.single 0 d₂ := by
    rw [← pbwLinearEquiv_symm_ιD_mul_v h 0 d₁, ← pbwLinearEquiv_symm_ιD_mul_v h 0 d₂,
      v_zero, mul_one, mul_one, hd]
  simpa using congrArg (fun f : (Fin n → ℤ) →₀ D ↦ f 0) hs
/-- Under `IsGWAData σ a`, `ιD d * v α = 0` holds if and only if `d = 0`. -/
@[simp, grind =] theorem ιD_mul_v_eq_zero_iff (h : IsGWAData σ a) (α : Fin n → ℤ) (d : D) :
    ιD (σ := σ) (a := a) d * v α = 0 ↔ d = 0 :=
  ⟨fun h0 ↦ by simpa using congrArg (fun w ↦ (pbwLinearEquiv h).symm w α) h0,
    fun hd ↦ by simp [hd]⟩

/-- Homogeneous $\alpha$-component $D v_\alpha$ of `GWA K D σ a` as a $K$-submodule. -/
noncomputable def grade (α : Fin n → ℤ) : Submodule K (GWA K D σ a) :=
  LinearMap.range ((LinearMap.mulRight K (v (σ := σ) (a := a) α)).comp ιD.toLinearMap)
/-- Membership in `GWA.grade α` means having the form `ιD d * v α` for some `d : D`. -/
@[simp, grind =] theorem mem_grade_iff {α : Fin n → ℤ} {w : GWA K D σ a} :
    w ∈ grade (K := K) (σ := σ) (a := a) α ↔ ∃ d : D, ιD d * v α = w := LinearMap.mem_range
/-- Graded multiplication law $D v_\alpha \cdot D v_\beta \subseteq D v_{\alpha + \beta}$. -/
theorem mul_mem_grade (h : IsGWAData σ a) {α β : Fin n → ℤ} {u w : GWA K D σ a}
    (hu : u ∈ grade (K := K) (σ := σ) (a := a) α)
    (hw : w ∈ grade (K := K) (σ := σ) (a := a) β) : u * w ∈ grade (α + β) := by
  obtain ⟨d₁, rfl⟩ := mem_grade_iff.mp hu; obtain ⟨d₂, rfl⟩ := mem_grade_iff.mp hw
  have hv : ∀ (l : List (Fin n)), l.Nodup →
      ∃ c : D, repAlgHom h ((l.map fun i ↦ genPow i (α i)).prod) (Finsupp.single β d₂) =
        Finsupp.single (β + fun j ↦ if j ∈ l then α j else 0) c := fun l hl ↦ by
    induction l with
    | nil => exact ⟨d₂, by simp [show (fun _ : Fin n ↦ (0 : ℤ)) = 0 from rfl]⟩
    | cons i tl ih =>
      rw [List.nodup_cons] at hl; obtain ⟨c₀, hc₀⟩ := ih hl.2
      obtain ⟨c', -, hrep⟩ := repAlgHom_genPow_single_exists h i (α i) _ c₀
      refine ⟨c', ?_⟩
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply_eq_comp, hc₀, hrep]
      congr 1; ext j; by_cases hji : j = i <;> simp [unitVec, hji, hl.1]
  obtain ⟨c, hc⟩ := hv (List.finRange n) (List.nodup_finRange n)
  have hidx : (β + fun j ↦ if j ∈ List.finRange n then α j else 0) = α + β := by
    ext j; simp [List.mem_finRange, add_comm]
  have hvc : repAlgHom h (v α) (Finsupp.single β d₂) = Finsupp.single (α + β) c := by
    dsimp only [v]; rw [hc, hidx]
  rw [mul_assoc, ← pbwLinearMap_single β d₂, mul_pbwLinearMap_eq h, hvc,
    pbwLinearMap_single, ← mul_assoc, ← map_mul]
  exact mem_grade_iff.mpr ⟨d₁ * c, rfl⟩
/-- Multiplicative $\mathbb{Z}^n$-graded monoid structure on `GWA.grade`. -/
theorem gradedMonoid_grade (h : IsGWAData σ a) :
    SetLike.GradedMonoid (grade (K := K) (σ := σ) (a := a)) where
  one_mem := mem_grade_iff.mpr ⟨1, by simp⟩
  mul_mem _ _ _ _ hu hw := mul_mem_grade h hu hw
private theorem v_unitVec_ofNat (i : Fin n) (m : ℕ) :
    v (σ := σ) (a := a) (unitVec i (m : ℤ)) = X i ^ m := by
  have haux : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.map fun j ↦ genPow (σ := σ) (a := a) j (unitVec i (m : ℤ) j)).prod = X i ^ m :=
    fun l hl hi ↦ by
      induction l with
      | nil => cases hi
      | cons j tl ih =>
        rw [List.nodup_cons] at hl; rcases List.mem_cons.mp hi with rfl | hitl
        · simp only [List.map_cons, List.prod_cons, unitVec_same, genPow_ofNat]
          rw [List.prod_eq_one fun x hx ↦ by
            obtain ⟨k, hktl, rfl⟩ := List.mem_map.mp hx
            simp [unitVec_of_ne (fun h : k = i ↦ hl.1 (h ▸ hktl))], mul_one]
        · simp [unitVec_of_ne (fun h : j = i ↦ hl.1 (h ▸ hitl)), ih hl.2 hitl]
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)
/-- Internal direct sum decomposition $A = \bigoplus_{\alpha \in \mathbb{Z}^n} D v_\alpha$. -/
theorem isInternal_grade (h : IsGWAData σ a) :
    DirectSum.IsInternal (grade (K := K) (σ := σ) (a := a)) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun α ↦ disjoint_iff.mpr ?_, eq_top_iff.mpr fun w _ ↦ ?_⟩
  · ext w; simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hwα, hwsup⟩ ↦ ?_, fun hw0 ↦ by simp [hw0]⟩
    obtain ⟨d, rfl⟩ := mem_grade_iff.mp hwα
    let projα : GWA K D σ a →ₗ[K] D := (Finsupp.lapply α).comp (pbwLinearEquiv h).symm.toLinearMap
    have hker : ⨆ (β : Fin n → ℤ) (_ : β ≠ α), grade (K := K) (σ := σ) (a := a) β ≤
        LinearMap.ker projα := iSup₂_le fun β hβα _ hwβ ↦ by
      obtain ⟨c, rfl⟩ := mem_grade_iff.mp hwβ; simp [projα, Finsupp.single_eq_of_ne hβα.symm]
    have hd0 : d = 0 := by simpa [projα] using hker hwsup
    simp [hd0]
  · rw [← (pbwLinearEquiv h).apply_symm_apply w]
    refine Finsupp.induction_linear ((pbwLinearEquiv h).symm w) (by simp)
      (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂) fun α d ↦ ?_
    rw [pbwLinearEquiv_single]; exact Submodule.mem_iSup_of_mem α (mem_grade_iff.mpr ⟨d, rfl⟩)
end Grading
end GWA

namespace GWA1
section RankOne
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {σ : D ≃ₐ[K] D} {a : D}
/-- Positive generator $x \in D[x, y; \sigma, a]$ of a rank-$1$ generalized Weyl algebra. -/
@[expose] def x : GWA1 K D σ a := GWA.X 0
/-- Negative generator $y \in D[x, y; \sigma, a]$ of a rank-$1$ generalized Weyl algebra. -/
@[expose] def y : GWA1 K D σ a := GWA.Y 0
/-- Base-ring inclusion $D \to D[x, y; \sigma, a]$ of a rank-$1$ generalized Weyl algebra. -/
@[expose] def ιD : D →ₐ[K] GWA1 K D σ a := GWA.ιD
/-- Rank-$1$ GWA compatibility from `a ∈ Subring.center D`. -/
theorem isGWAData_of_mem_center (ha : a ∈ Subring.center D) :
    IsGWAData (fun _ : Fin 1 ↦ σ) (fun _ : Fin 1 ↦ a) :=
  ⟨fun i j _ ↦ by fin_cases i; fin_cases j; rfl, fun _ ↦ ha,
    fun i j hij ↦ by fin_cases i; fin_cases j; exact False.elim (hij rfl)⟩
/-- $\mathbb{Z}$-graded basis element $v_m \in D[x, y; \sigma, a]$. -/
def v₁ (m : ℤ) : GWA1 K D σ a := GWA.v (fun _ : Fin 1 ↦ m)
/-- `v₁ 0 = 1`. -/
@[simp, grind =] theorem v₁_zero : v₁ (K := K) (σ := σ) (a := a) 0 = 1 := GWA.v_zero
/-- `v₁ k = x ^ k` for `k : ℕ`. -/
theorem v₁_ofNat (k : ℕ) : v₁ (K := K) (σ := σ) (a := a) (k : ℤ) = x ^ k := by
  simp [v₁, GWA.v, List.finRange_succ, GWA.genPow_ofNat, x]
/-- `v₁ (-k) = y ^ k` for `k : ℕ`. -/
theorem v₁_neg_ofNat (k : ℕ) : v₁ (K := K) (σ := σ) (a := a) (-(k : ℤ)) = y ^ k := by
  simp [v₁, GWA.v, List.finRange_succ, GWA.genPow_neg_ofNat, y]
/-- $\mathbb{Z}$-graded PBW $K$-linear equivalence `(ℤ →₀ D) ≃ₗ[K] GWA1 K D σ a`. -/
noncomputable def pbwLinearEquiv (ha : a ∈ Subring.center D) :
    (ℤ →₀ D) ≃ₗ[K] GWA1 K D σ a :=
  (Finsupp.domLCongr (Equiv.funUnique (Fin 1) ℤ).symm).trans
    (GWA.pbwLinearEquiv (isGWAData_of_mem_center ha))
/-- Evaluation of `GWA1.pbwLinearEquiv` on `Finsupp.single m d`. -/
@[simp, grind =] theorem pbwLinearEquiv_single (ha : a ∈ Subring.center D) (m : ℤ) (d : D) :
    pbwLinearEquiv (K := K) (σ := σ) ha (Finsupp.single m d) = ιD d * v₁ m := by
  simp [pbwLinearEquiv, v₁, ιD]; rfl
end RankOne

/-- Rank-$1$ GWA compatibility over any commutative $K$-algebra `D`. -/
theorem isGWAData_of_commRing {K D : Type*} [CommRing K] [CommRing D] [Algebra K D]
    (σ : D ≃ₐ[K] D) (a : D) : IsGWAData (fun _ : Fin 1 ↦ σ) (fun _ : Fin 1 ↦ a) :=
  isGWAData_of_mem_center (Subring.mem_center_iff.mpr fun d ↦ mul_comm d a)
end GWA1

/-! ### 2. Realizations of the Weyl algebras $A_n$ and $A_1$ as generalized Weyl algebras -/

section WeylIsomorphisms
/-- Coordinate shift $K$-algebra automorphism $\sigma_i(H_j) = H_j - \delta_{ij}$ on
`MvPolynomial (Fin n) K`. -/
noncomputable def weylShiftEquiv (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun j : Fin n ↦ MvPolynomial.X j - if i = j then 1 else 0)
    (MvPolynomial.aeval fun j : Fin n ↦ MvPolynomial.X j + if i = j then 1 else 0)
    (MvPolynomial.algHom_ext fun j ↦ by simp) (MvPolynomial.algHom_ext fun j ↦ by simp)
/-- Diagonal action $\sigma_i(H_i) = H_i - 1$. -/
@[simp, grind =] theorem weylShiftEquiv_X_self (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    weylShiftEquiv K i (MvPolynomial.X i) = MvPolynomial.X i - 1 := by simp [weylShiftEquiv]
/-- Off-diagonal action $\sigma_i(H_j) = H_j$ for $i \neq j$. -/
theorem weylShiftEquiv_X_of_ne (K : Type*) [CommRing K] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    weylShiftEquiv K i (MvPolynomial.X j) = MvPolynomial.X j := by simp [weylShiftEquiv, hij]
/-- Inverse diagonal action $\sigma_i^{-1}(H_i) = H_i + 1$. -/
@[simp, grind =] theorem weylShiftEquiv_symm_X_self (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    (weylShiftEquiv K i).symm (MvPolynomial.X i) = MvPolynomial.X i + 1 := by simp [weylShiftEquiv]
/-- Inverse off-diagonal action $\sigma_i^{-1}(H_j) = H_j$ for $i \neq j$. -/
theorem weylShiftEquiv_symm_X_of_ne (K : Type*) [CommRing K] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) : (weylShiftEquiv K i).symm (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [weylShiftEquiv, hij]
/-- `weylShiftEquiv K` and `MvPolynomial.X` form valid rank-$n$ GWA data. -/
theorem isGWAData_weylShiftEquiv (K : Type*) [CommRing K] (n : ℕ) :
    IsGWAData (weylShiftEquiv K (n := n)) MvPolynomial.X where
  comm_σ i j := by
    suffices (weylShiftEquiv K i).toAlgHom.comp (weylShiftEquiv K j).toAlgHom =
        (weylShiftEquiv K j).toAlgHom.comp (weylShiftEquiv K i).toAlgHom from
      fun d ↦ AlgHom.congr_fun this d
    apply MvPolynomial.algHom_ext; intro m
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, weylShiftEquiv, AlgEquiv.ofAlgHom_apply,
      MvPolynomial.aeval_X, map_sub, apply_ite (MvPolynomial.aeval _), map_one, map_zero]; abel
  mem_center i := Subring.mem_center_iff.mpr fun d ↦ mul_comm d (MvPolynomial.X i)
  fix_other _ _ hij := weylShiftEquiv_X_of_ne K hij

private noncomputable def evalCommutingMvPoly (K : Type*) {A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {n : ℕ} (h : Fin n → A) (hcomm : ∀ i j : Fin n, Commute (h i) (h j)) :
    MvPolynomial (Fin n) K →ₐ[K] A :=
  let S := Algebra.adjoin K (Set.range h)
  have hmc : IsMulCommutative S := Algebra.isMulCommutative_adjoin K
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact hcomm i j)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := isMulCommutative_iff.mp hmc }
  S.val.comp (MvPolynomial.aeval fun i ↦ (⟨h i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : S))
@[simp] private theorem evalCommutingMvPoly_X (K : Type*) {A : Type*} [CommRing K] [Ring A]
    [Algebra K A] {n : ℕ} (h : Fin n → A) (hcomm : ∀ i j : Fin n, Commute (h i) (h j))
    (i : Fin n) : evalCommutingMvPoly K h hcomm (MvPolynomial.X i) = h i := by
  simp [evalCommutingMvPoly]
private theorem isWeylPair_gwaWeyl (K : Type*) [CommRing K] (n : ℕ) :
    IsWeylPair (GWA.X (K := K) (σ := weylShiftEquiv K (n := n)) (a := MvPolynomial.X))
      (GWA.Y (K := K) (σ := weylShiftEquiv K (n := n)) (a := MvPolynomial.X)) :=
  ⟨GWA.X_mul_X, GWA.Y_mul_Y, fun _ _ hij ↦ GWA.Y_mul_X_of_ne hij, fun i ↦ by
    rw [GWA.Y_mul_X, GWA.X_mul_Y, weylShiftEquiv_X_self, map_sub, map_one, sub_add_cancel]⟩
private theorem commute_weylDX (K : Type*) [CommRing K] {n : ℕ} (i j : Fin n) :
    Commute (WeylAlgebra.D K i * WeylAlgebra.X K i) (WeylAlgebra.D K j * WeylAlgebra.X K j) := by
  rcases eq_or_ne i j with rfl | hij; · exact Commute.refl _
  exact ((WeylAlgebra.commute_D i j).mul_right (WeylAlgebra.commute_D_X_of_ne hij)).mul_left
    (((WeylAlgebra.commute_D_X_of_ne hij.symm).symm).mul_right (WeylAlgebra.commute_X i j))
private theorem commute_evalMvPoly {K A : Type*} [CommRing K] [Ring A] [Algebra K A] {n : ℕ}
    (f : MvPolynomial (Fin n) K →ₐ[K] A) (τ : MvPolynomial (Fin n) K ≃ₐ[K] MvPolynomial (Fin n) K)
    (u : A) (hX : ∀ j : Fin n, u * f (MvPolynomial.X j) = f (τ (MvPolynomial.X j)) * u)
    (d : MvPolynomial (Fin n) K) : u * f d = f (τ d) * u := by
  induction d using MvPolynomial.induction_on with
  | C k => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes,
      AlgHom.commutes, Algebra.commutes]
  | add _ _ hp hq => simp [map_add, mul_add, add_mul, hp, hq]
  | mul_X p j hp => rw [map_mul, map_mul, map_mul, ← mul_assoc, hp, mul_assoc, hX j, ← mul_assoc]
private theorem isLiftTarget_weylAlgebra (K : Type*) [CommRing K] (n : ℕ) :
    GWA.IsLiftTarget (weylShiftEquiv K (n := n)) MvPolynomial.X
      (evalCommutingMvPoly K (fun i : Fin n ↦ WeylAlgebra.D K i * WeylAlgebra.X K i)
        (commute_weylDX K))
      (WeylAlgebra.X K) (WeylAlgebra.D K) where
  y_mul_x i := by rw [evalCommutingMvPoly_X]
  x_mul_y i := by rw [weylShiftEquiv_X_self, map_sub, map_one, evalCommutingMvPoly_X,
    WeylAlgebra.D_mul_X_self, add_sub_cancel_right]
  x_mul_base i := commute_evalMvPoly _ _ _ fun j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · have hxd := eq_sub_of_add_eq (WeylAlgebra.D_mul_X_self (k := K) i).symm
      rw [weylShiftEquiv_X_self, map_sub, map_one, evalCommutingMvPoly_X, ← hxd, mul_assoc]
    · rw [weylShiftEquiv_X_of_ne K hij, evalCommutingMvPoly_X]
      exact (((WeylAlgebra.commute_D_X_of_ne hij.symm).symm).mul_right
        (WeylAlgebra.commute_X i j)).eq
  y_mul_base i := commute_evalMvPoly _ _ _ fun j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · have hxd := eq_sub_of_add_eq (WeylAlgebra.D_mul_X_self (k := K) i).symm
      rw [weylShiftEquiv_symm_X_self, map_add, map_one, evalCommutingMvPoly_X, add_mul, one_mul,
        mul_assoc, hxd, mul_sub, mul_one, sub_add_cancel]
    · rw [weylShiftEquiv_symm_X_of_ne K hij, evalCommutingMvPoly_X]
      exact ((WeylAlgebra.commute_D i j).mul_right (WeylAlgebra.commute_D_X_of_ne hij)).eq
  x_comm := WeylAlgebra.X_mul_X
  y_comm := WeylAlgebra.D_mul_D
  x_y_comm _ _ hij := (WeylAlgebra.D_mul_X_of_ne hij.symm).symm

/-- Canonical $K$-algebra isomorphism between `WeylAlgebra K (Fin n)` and
$K[H_1, \dots, H_n][X, Y; \sigma, H]$ with $\sigma_i(H_j) = H_j - \delta_{ij}$ and $a_i = H_i$. -/
noncomputable def weylAlgebraGWAAlgEquiv (K : Type*) [CommRing K] (n : ℕ) :
    WeylAlgebra K (Fin n) ≃ₐ[K]
      GWA K (MvPolynomial (Fin n) K) (weylShiftEquiv K) MvPolynomial.X :=
  let fwd := WeylAlgebra.lift K ⟨(GWA.X, GWA.Y), isWeylPair_gwaWeyl K n⟩
  let rev := GWA.lift ⟨(evalCommutingMvPoly K
    (fun i : Fin n ↦ WeylAlgebra.D K i * WeylAlgebra.X K i) (commute_weylDX K),
    WeylAlgebra.X K, WeylAlgebra.D K), isLiftTarget_weylAlgebra K n⟩
  AlgEquiv.ofAlgHom fwd rev
    (GWA.algHom_ext (fun d ↦ by
      have heq : (fwd.comp rev).comp GWA.ιD = GWA.ιD :=
        MvPolynomial.algHom_ext fun i ↦ by
          simp only [fwd, rev, AlgHom.comp_apply, GWA.lift_ιD, evalCommutingMvPoly_X, map_mul,
            WeylAlgebra.lift_D, WeylAlgebra.lift_X, GWA.Y_mul_X]
      exact AlgHom.congr_fun heq d)
      (fun _ ↦ by simp [fwd, rev]) (fun _ ↦ by simp [fwd, rev]))
    (WeylAlgebra.algHom_ext (fun _ ↦ by simp [fwd, rev]) (fun _ ↦ by simp [fwd, rev]))
/-- `weylAlgebraGWAAlgEquiv` sends `WeylAlgebra.X K i` to `GWA.X i`. -/
@[simp, grind =] theorem weylAlgebraGWAAlgEquiv_X (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    weylAlgebraGWAAlgEquiv K n (WeylAlgebra.X K i) = GWA.X i := by simp [weylAlgebraGWAAlgEquiv]
/-- `weylAlgebraGWAAlgEquiv` sends `WeylAlgebra.D K i` to `GWA.Y i`. -/
@[simp, grind =] theorem weylAlgebraGWAAlgEquiv_D (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    weylAlgebraGWAAlgEquiv K n (WeylAlgebra.D K i) = GWA.Y i := by simp [weylAlgebraGWAAlgEquiv]
/-- `weylAlgebraGWAAlgEquiv` sends `D_i * X_i` to `ιD (H_i)`. -/
@[simp, grind =]
theorem weylAlgebraGWAAlgEquiv_D_mul_X (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    weylAlgebraGWAAlgEquiv K n (WeylAlgebra.D K i * WeylAlgebra.X K i) =
      GWA.ιD (MvPolynomial.X i) := by
  rw [map_mul, weylAlgebraGWAAlgEquiv_D, weylAlgebraGWAAlgEquiv_X, GWA.Y_mul_X]

/-- Univariate shift $K$-algebra automorphism $\sigma(h) = h - 1$ on `Polynomial K`. -/
noncomputable def polyShiftSubOne (K : Type*) [CommRing K] : Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom (Polynomial.aeval (Polynomial.X - 1 : Polynomial K))
    (Polynomial.aeval (Polynomial.X + 1 : Polynomial K))
    (Polynomial.algHom_ext (by simp)) (Polynomial.algHom_ext (by simp))
/-- `polyShiftSubOne` sends `Polynomial.X` to `Polynomial.X - 1`. -/
@[simp, grind =] theorem polyShiftSubOne_X (K : Type*) [CommRing K] :
    polyShiftSubOne K Polynomial.X = Polynomial.X - 1 := by simp [polyShiftSubOne]
/-- `(polyShiftSubOne K).symm` sends `Polynomial.X` to `Polynomial.X + 1`. -/
@[simp, grind =] theorem polyShiftSubOne_symm_X (K : Type*) [CommRing K] :
    (polyShiftSubOne K).symm Polynomial.X = Polynomial.X + 1 := by simp [polyShiftSubOne]
private theorem isWeylPair_gwa1Weyl (K : Type*) [CommRing K] :
    IsWeylPair (fun _ : Unit ↦ GWA1.x (K := K) (σ := polyShiftSubOne K) (a := Polynomial.X + 1))
      (fun _ : Unit ↦ GWA1.y (K := K) (σ := polyShiftSubOne K) (a := Polynomial.X + 1)) := by
  refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ False.elim (h rfl), fun _ ↦ ?_⟩
  change GWA.Y 0 * GWA.X 0 = GWA.X 0 * GWA.Y 0 + 1
  rw [GWA.Y_mul_X, GWA.X_mul_Y, map_add (polyShiftSubOne K), polyShiftSubOne_X, map_one,
    sub_add_cancel, map_add, map_one]
private theorem commute_aeval_of_shift {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (u h : A) (τ : Polynomial K ≃ₐ[K] Polynomial K)
    (huh : u * h = Polynomial.aeval h (τ Polynomial.X) * u) (p : Polynomial K) :
    u * Polynomial.aeval h p = Polynomial.aeval h (τ p) * u := by
  induction p using Polynomial.induction_on with
  | C k => rw [← Polynomial.algebraMap_eq, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes,
      Algebra.commutes]
  | add _ _ hp hq => simp [map_add, mul_add, add_mul, hp, hq]
  | monomial m c ih =>
    have hstep : Polynomial.C c * Polynomial.X ^ (m + 1) =
        (Polynomial.C c * Polynomial.X ^ m) * Polynomial.X := by rw [pow_succ, ← mul_assoc]
    rw [hstep, map_mul (Polynomial.aeval h) _ Polynomial.X, map_mul τ _ Polynomial.X,
      map_mul (Polynomial.aeval h) (τ _) (τ Polynomial.X), ← mul_assoc, ih, Polynomial.aeval_X,
      mul_assoc, huh, ← mul_assoc]
private theorem isLiftTarget_firstWeylAlgebra (K : Type*) [CommRing K] :
    GWA.IsLiftTarget (fun _ : Fin 1 ↦ polyShiftSubOne K) (fun _ : Fin 1 ↦ Polynomial.X + 1)
      (Polynomial.aeval (WeylAlgebra.X K () * WeylAlgebra.D K ()))
      (fun _ : Fin 1 ↦ WeylAlgebra.X K ()) (fun _ : Fin 1 ↦ WeylAlgebra.D K ()) where
  y_mul_x _ := by rw [WeylAlgebra.D_mul_X_self, map_add, map_one, Polynomial.aeval_X]
  x_mul_y _ := by rw [map_add, polyShiftSubOne_X, map_one, sub_add_cancel, Polynomial.aeval_X]
  x_mul_base _ p := commute_aeval_of_shift _ _ (polyShiftSubOne K) (by
    simp only [polyShiftSubOne_X, map_sub, map_one, Polynomial.aeval_X, sub_mul, one_mul]
    rw [mul_assoc, WeylAlgebra.D_mul_X_self, mul_add, mul_one, add_sub_cancel_right]) p
  y_mul_base _ p := commute_aeval_of_shift _ _ (polyShiftSubOne K).symm (by
    simp only [polyShiftSubOne_symm_X, map_add, map_one, Polynomial.aeval_X]
    rw [← mul_assoc, WeylAlgebra.D_mul_X_self]) p
  x_comm _ _ := rfl
  y_comm _ _ := rfl
  x_y_comm i j hij := by fin_cases i; fin_cases j; exact False.elim (hij rfl)

/-- Canonical $K$-algebra isomorphism $A_1 \simeq K[h][x, \partial; \sigma, h + 1]$ between
`WeylAlgebra K Unit` and the rank-$1$ GWA over `Polynomial K` with $\sigma(h) = h - 1$, $a = h + 1$,
and $h = x \partial$. -/
noncomputable def firstWeylAlgebraGWA1AlgEquiv (K : Type*) [CommRing K] :
    WeylAlgebra K Unit ≃ₐ[K] GWA1 K (Polynomial K) (polyShiftSubOne K) (Polynomial.X + 1) :=
  let fwd := WeylAlgebra.lift K ⟨(fun _ ↦ GWA1.x, fun _ ↦ GWA1.y), isWeylPair_gwa1Weyl K⟩
  let rev := GWA.lift ⟨(Polynomial.aeval (WeylAlgebra.X K () * WeylAlgebra.D K ()),
    fun _ ↦ WeylAlgebra.X K (), fun _ ↦ WeylAlgebra.D K ()), isLiftTarget_firstWeylAlgebra K⟩
  AlgEquiv.ofAlgHom fwd rev
    (GWA.algHom_ext (fun p ↦ AlgHom.congr_fun
      (Polynomial.algHom_ext (f := (fwd.comp rev).comp GWA.ιD) (g := GWA.ιD) (by
        simp only [fwd, rev, AlgHom.comp_apply, GWA.lift_ιD, Polynomial.aeval_X, map_mul,
          WeylAlgebra.lift_X, WeylAlgebra.lift_D]
        change GWA.X 0 * GWA.Y 0 = GWA.ιD Polynomial.X
        rw [GWA.X_mul_Y, map_add, polyShiftSubOne_X, map_one, sub_add_cancel])) p)
      (fun i ↦ by fin_cases i; simp [fwd, rev, GWA1.x])
      (fun i ↦ by fin_cases i; simp [fwd, rev, GWA1.y]))
    (WeylAlgebra.algHom_ext (fun _ ↦ by simp [fwd, rev, GWA1.x])
      (fun _ ↦ by simp [fwd, rev, GWA1.y]))
/-- `firstWeylAlgebraGWA1AlgEquiv` sends `WeylAlgebra.X K ()` to `GWA1.x`. -/
@[simp, grind =] theorem firstWeylAlgebraGWA1AlgEquiv_X (K : Type*) [CommRing K] :
    firstWeylAlgebraGWA1AlgEquiv K (WeylAlgebra.X K ()) = GWA1.x := by
  simp [firstWeylAlgebraGWA1AlgEquiv]
/-- `firstWeylAlgebraGWA1AlgEquiv` sends `WeylAlgebra.D K ()` to `GWA1.y`. -/
@[simp, grind =] theorem firstWeylAlgebraGWA1AlgEquiv_D (K : Type*) [CommRing K] :
    firstWeylAlgebraGWA1AlgEquiv K (WeylAlgebra.D K ()) = GWA1.y := by
  simp [firstWeylAlgebraGWA1AlgEquiv]
/-- `firstWeylAlgebraGWA1AlgEquiv` sends `x * ∂` to `GWA1.ιD Polynomial.X`. -/
@[simp, grind =] theorem firstWeylAlgebraGWA1AlgEquiv_X_mul_D (K : Type*) [CommRing K] :
    firstWeylAlgebraGWA1AlgEquiv K (WeylAlgebra.X K () * WeylAlgebra.D K ()) =
      GWA1.ιD Polynomial.X := by
  rw [map_mul, firstWeylAlgebraGWA1AlgEquiv_X, firstWeylAlgebraGWA1AlgEquiv_D]
  change GWA.X 0 * GWA.Y 0 = GWA.ιD Polynomial.X
  rw [GWA.X_mul_Y, map_add, polyShiftSubOne_X, map_one, sub_add_cancel]
/-- `(firstWeylAlgebraGWA1AlgEquiv K).symm` sends `GWA1.ιD p` to `Polynomial.aeval (x * ∂) p`. -/
@[simp, grind =] theorem firstWeylAlgebraGWA1AlgEquiv_symm_ιD (K : Type*) [CommRing K]
    (p : Polynomial K) :
    (firstWeylAlgebraGWA1AlgEquiv K).symm (GWA1.ιD p) =
      Polynomial.aeval (WeylAlgebra.X K () * WeylAlgebra.D K ()) p :=
  AlgHom.congr_fun
    (Polynomial.algHom_ext
      (f := (firstWeylAlgebraGWA1AlgEquiv K).symm.toAlgHom.comp (GWA1.ιD))
      (g := Polynomial.aeval (WeylAlgebra.X K () * WeylAlgebra.D K ()))
      (by rw [AlgHom.comp_apply, Polynomial.aeval_X]; dsimp only [AlgEquiv.coe_toAlgHom]
          rw [← firstWeylAlgebraGWA1AlgEquiv_X_mul_D K, AlgEquiv.symm_apply_apply]))
    p
end WeylIsomorphisms

/-! ### 3. Skew derivations and $\Delta$-local nilpotence of generalized Weyl algebras -/

section LocallyNilpotentGWA
/-- The $\sigma$-derivation $\sigma - 1 : D \to D$ associated to a $K$-algebra automorphism. -/
@[expose] def sigmaSubOne {K D : Type*} [CommRing K] [Ring D] [Algebra K D] (σ : D ≃ₐ[K] D) :
    TauCeti.SigmaDerivation σ.toAlgHom where
  toLinearMap := σ.toLinearMap - LinearMap.id
  leibniz' a b := by
    simp only [LinearMap.sub_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
      LinearMap.id_apply, map_mul, sub_mul, mul_sub]; abel
  map_one' := by simp
/-- Evaluation of `sigmaSubOne σ` at `d`. -/
@[simp, grind =] theorem sigmaSubOne_apply {K D : Type*} [CommRing K] [Ring D] [Algebra K D]
    (σ : D ≃ₐ[K] D) (d : D) : sigmaSubOne σ d = σ d - d := rfl
/-- The $\sigma^{-1}$-derivation $\sigma^{-1} - 1 : D \to D$. -/
@[expose] def sigmaInvSubOne {K D : Type*} [CommRing K] [Ring D] [Algebra K D] (σ : D ≃ₐ[K] D) :
    TauCeti.SigmaDerivation σ.symm.toAlgHom := sigmaSubOne σ.symm
/-- Evaluation of `sigmaInvSubOne σ` at `d`. -/
@[simp, grind =] theorem sigmaInvSubOne_apply {K D : Type*} [CommRing K] [Ring D] [Algebra K D]
    (σ : D ≃ₐ[K] D) (d : D) : sigmaInvSubOne σ d = σ.symm d - d := rfl
/-- Power identity $(\sigma^{-1} - 1)^m = (-1)^m \sigma^{-m} (\sigma - 1)^m$ in `Module.End K D`.
-/
theorem sigmaInvSubOne_pow {K D : Type*} [CommRing K] [Ring D] [Algebra K D]
    (σ : D ≃ₐ[K] D) (m : ℕ) :
    (sigmaInvSubOne σ).toLinearMap ^ m =
      (-1 : ℤ) ^ m • ((σ.symm.toLinearMap ^ m) * ((sigmaSubOne σ).toLinearMap ^ m)) := by
  let u : Module.End K D := σ.symm.toLinearMap
  let f : Module.End K D := (sigmaSubOne σ).toLinearMap
  have heq : (sigmaInvSubOne σ).toLinearMap = (-u) * f := by
    ext d; simp [u, f, sigmaInvSubOne, sub_eq_neg_add]
  have hcomm : Commute (-u) f := by ext d; simp [u, f]
  have hneg : ∀ k : ℕ, (-u) ^ k = (-1 : ℤ) ^ k • u ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, smul_mul_assoc, mul_neg, smul_neg]
      simp [pow_succ]
  rw [heq, hcomm.mul_pow, hneg, smul_mul_assoc]
/-- Equivalence of local nilpotence of $\sigma - 1$ and $\sigma^{-1} - 1$ on $D$. -/
theorem isLocallyNilpotent_sigmaSubOne_iff {K D : Type*} [CommRing K] [Ring D] [Algebra K D]
    (σ : D ≃ₐ[K] D) :
    (∀ d : D, ∃ m : ℕ, ((sigmaSubOne σ).toLinearMap ^ m) d = 0) ↔
      (∀ d : D, ∃ m : ℕ, ((sigmaInvSubOne σ).toLinearMap ^ m) d = 0) := by
  have hdir : ∀ τ : D ≃ₐ[K] D,
      (∀ d : D, ∃ m : ℕ, ((sigmaSubOne τ).toLinearMap ^ m) d = 0) →
        ∀ d : D, ∃ m : ℕ, ((sigmaInvSubOne τ).toLinearMap ^ m) d = 0 := fun τ h d ↦ by
    obtain ⟨m, hm⟩ := h d
    exact ⟨m, by rw [sigmaInvSubOne_pow, LinearMap.smul_apply, mul_apply_eq_comp, hm,
      map_zero, smul_zero]⟩
  exact ⟨hdir σ, hdir σ.symm⟩

private theorem isUniformlyLocallyNilpotentSet_range_iff_of_commute {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {n : ℕ} {f : Fin n → Module.End R M}
    (hcomm : ∀ i j : Fin n, Commute (f i) (f j)) :
    Module.End.IsUniformlyLocallyNilpotentSet (Set.range f) ↔
      ∀ (i : Fin n) (x : M), ∃ m : ℕ, (f i ^ m) x = 0 := by
  constructor
  · intro h i x; rw [Module.End.isUniformlyLocallyNilpotentSet_iff] at h; obtain ⟨m, -, hw⟩ := h x
    have hmem : ∀ F ∈ List.replicate m (f i), F ∈ Set.range f := fun F hF ↦
      (List.eq_of_mem_replicate hF) ▸ ⟨i, rfl⟩
    exact ⟨m, by simpa using hw (List.replicate m (f i)) hmem List.length_replicate⟩
  · intro h; rcases eq_or_ne n 0 with rfl | hn
    · have hemp : Set.range f = ∅ := by
        ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
        exact fun i ↦ Fin.elim0 i
      rw [hemp]; exact Module.End.isUniformlyLocallyNilpotentSet_empty
    · rw [Module.End.isUniformlyLocallyNilpotentSet_iff]; intro x
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      choose m hm using fun i : Fin n ↦ h i x
      refine ⟨(∑ i : Fin n, m i) + 1, Nat.succ_pos _, fun w hw hlen ↦ ?_⟩
      have hex_idx : ∀ (l : List (Module.End R M)),
          (∀ F ∈ l, F ∈ Set.range f) → ∃ idx : List (Fin n), idx.map f = l := fun l hl ↦ by
        induction l with
        | nil => exact ⟨[], rfl⟩
        | cons F tl ih =>
          obtain ⟨i, rfl⟩ := hl F List.mem_cons_self
          obtain ⟨idx, rfl⟩ := ih fun G hG ↦ hl G (List.mem_cons_of_mem _ hG)
          exact ⟨i :: idx, rfl⟩
      obtain ⟨idx, rfl⟩ := hex_idx w hw
      have hsum_count : ∀ l : List (Fin n), ∑ i : Fin n, l.count i = l.length := fun l ↦ by
        induction l with
        | nil => simp
        | cons j tl ih =>
          have hcnt : ∀ i : Fin n, (j :: tl).count i = tl.count i + if j = i then 1 else 0 :=
            fun i ↦ by rw [List.count_cons]; simp [beq_iff_eq]
          simp [hcnt, Finset.sum_add_distrib, ih]
      have hex_i : ∃ i : Fin n, m i ≤ idx.count i := by
        by_contra! hlt
        have hlt_sum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i
        rw [List.length_map] at hlen; rw [hsum_count, hlen] at hlt_sum; omega
      obtain ⟨i, hi⟩ := hex_i
      have hfac : ∀ l : List (Fin n),
          ∃ g : Module.End R M, Commute (f i) g ∧ (l.map f).prod = g * f i ^ l.count i := fun l ↦ by
        induction l with
        | nil => exact ⟨1, Commute.one_right _, by simp⟩
        | cons j tl ih =>
          obtain ⟨g, hcg, hg⟩ := ih; rcases eq_or_ne j i with rfl | hji
          · exact ⟨g, hcg, by simp only [List.map_cons, List.prod_cons, hg,
              List.count_cons_self, pow_succ']; rw [← mul_assoc, hcg.eq, mul_assoc]⟩
          · have hcne : (j :: tl).count i = tl.count i := by
              rw [List.count_cons]; simp [beq_iff_eq, hji]
            exact ⟨f j * g, (hcomm i j).mul_right hcg, by simp [hcne, hg, mul_assoc]⟩
      obtain ⟨g, -, hprod⟩ := hfac idx
      rw [hprod, mul_apply_eq_comp, Module.End.pow_map_zero_of_le hi (hm i), map_zero]

private theorem derivation_pow_mul_eq_zero {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (δ : Module.End K A) (hleib : ∀ u v : A, δ (u * v) = δ u * v + u * δ v) :
    ∀ (s : ℕ) {a b : ℕ} {u v : A},
      a + b = s → (δ ^ a) u = 0 → (δ ^ b) v = 0 → (δ ^ s) (u * v) = 0 := fun s ↦ by
  induction s with
  | zero =>
    intro a b u v hs hu _; obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp only [pow_zero, one_apply_eq_self] at hu ⊢; simp [hu]
  | succ s ih =>
    intro a b u v hs hu hv; rcases eq_or_ne a 0 with rfl | ha
    · simp only [pow_zero, one_apply_eq_self] at hu; simp [hu]
    · rcases eq_or_ne b 0 with rfl | hb
      · simp only [pow_zero, one_apply_eq_self] at hv; simp [hv]
      · obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
        rw [pow_succ, mul_apply_eq_comp, hleib, map_add]
        have hu' : (δ ^ a') (δ u) = 0 := by rwa [pow_succ, mul_apply_eq_comp] at hu
        have hv' : (δ ^ b') (δ v) = 0 := by rwa [pow_succ, mul_apply_eq_comp] at hv
        rw [ih (by omega) hu' hv, ih (by omega) hu hv', add_zero]

namespace GWA
variable {K D : Type*} [CommRing K] [Ring D] [Algebra K D] {n : ℕ}
  {σ : Fin n → (D ≃ₐ[K] D)} {a : Fin n → D}
/-- The $K$-subalgebra $P_n = K[X_1, \dots, X_n] \subseteq D[X, Y; \sigma, a]$. -/
def polySubalgebraX : Subalgebra K (GWA K D σ a) :=
  Algebra.adjoin K (Set.range (X (K := K) (σ := σ) (a := a)))
/-- The $K$-subalgebra $P_n' = K[Y_1, \dots, Y_n] \subseteq D[X, Y; \sigma, a]$. -/
def polySubalgebraY : Subalgebra K (GWA K D σ a) :=
  Algebra.adjoin K (Set.range (Y (K := K) (σ := σ) (a := a)))
/-- Inner derivation $\mathrm{ad}_{X_i} : u \mapsto X_i u - u X_i$ on `GWA K D σ a`. -/
@[expose] def adX (i : Fin n) : Module.End K (GWA K D σ a) :=
  LinearMap.mulLeft K (X i) - LinearMap.mulRight K (X i)
/-- Inner derivation $\mathrm{ad}_{Y_i} : u \mapsto Y_i u - u Y_i$ on `GWA K D σ a`. -/
@[expose] def adY (i : Fin n) : Module.End K (GWA K D σ a) :=
  LinearMap.mulLeft K (Y i) - LinearMap.mulRight K (Y i)
/-- The set $\Delta = \{ \mathrm{ad}_{X_i} \mid i \in \mathrm{Fin}\; n \}$ on `GWA K D σ a`. -/
def deltaX : Set (Module.End K (GWA K D σ a)) := Set.range (adX (K := K) (σ := σ) (a := a))
/-- The set $\Delta' = \{ \mathrm{ad}_{Y_i} \mid i \in \mathrm{Fin}\; n \}$ on `GWA K D σ a`. -/
def deltaY : Set (Module.End K (GWA K D σ a)) := Set.range (adY (K := K) (σ := σ) (a := a))
/-- Evaluation of `adX i` as commutator with `X i`. -/
@[simp, grind =] theorem adX_apply (i : Fin n) (w : GWA K D σ a) :
    adX i w = X i * w - w * X i := rfl
/-- Evaluation of `adY i` as commutator with `Y i`. -/
@[simp, grind =] theorem adY_apply (i : Fin n) (w : GWA K D σ a) :
    adY i w = Y i * w - w * Y i := rfl
/-- Every $\mathrm{ad}_{X_i}$ vanishes on $P_n = K[X_1, \dots, X_n]$. -/
theorem adX_eq_zero_of_mem_polySubalgebraX (i : Fin n) {p : GWA K D σ a}
    (hp : p ∈ polySubalgebraX) : adX i p = 0 :=
  Algebra.adjoin_induction (by rintro _ ⟨j, rfl⟩; rw [adX_apply, X_mul_X, sub_self])
    (fun k ↦ by rw [adX_apply, Algebra.commutes, sub_self])
    (fun _ _ _ _ hu hv ↦ by simp [map_add, hu, hv])
    (fun u v _ _ hu hv ↦ by
      have hl : adX i (u * v) = adX i u * v + u * adX i v := by
        simp only [adX_apply, mul_sub, sub_mul, mul_assoc]; abel
      rw [hl, hu, hv, zero_mul, mul_zero, add_zero]) hp
/-- Every $\mathrm{ad}_{Y_i}$ vanishes on $P_n' = K[Y_1, \dots, Y_n]$. -/
theorem adY_eq_zero_of_mem_polySubalgebraY (i : Fin n) {p : GWA K D σ a}
    (hp : p ∈ polySubalgebraY) : adY i p = 0 := by
  have himg : swapAlgEquiv p ∈ polySubalgebraX (K := K) :=
    Algebra.adjoin_induction
      (by rintro _ ⟨j, rfl⟩; rw [swapAlgEquiv_Y]; exact Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun k ↦ by rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ k)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact Subalgebra.add_mem _ hu hv)
      (fun _ _ _ _ hu hv ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ hu hv) hp
  apply swapAlgEquiv.injective
  simpa [adX_apply, adY_apply, map_sub, map_mul] using adX_eq_zero_of_mem_polySubalgebraX i himg
/-- The inner derivations `adX i` and `adX j` commute. -/
theorem commute_adX (i j : Fin n) : Commute (adX (K := K) (σ := σ) (a := a) i) (adX j) := by
  ext w; simp only [mul_apply_eq_comp, adX_apply, mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc (X i) (X j) w, X_mul_X i j, mul_assoc, X_mul_X j i]; abel
/-- The inner derivations `adY i` and `adY j` commute. -/
theorem commute_adY (i j : Fin n) : Commute (adY (K := K) (σ := σ) (a := a) i) (adY j) := by
  ext w; simp only [mul_apply_eq_comp, adY_apply, mul_sub, sub_mul, mul_assoc]
  rw [← mul_assoc (Y i) (Y j) w, Y_mul_Y i j, mul_assoc, Y_mul_Y j i]; abel
/-- Iterated commutator identity
$\mathrm{ad}_{X_i}^m(\iota_D(d)) = \iota_D((\sigma_i - 1)^m(d)) X_i^m$. -/
theorem adX_pow_ιD (i : Fin n) (m : ℕ) (d : D) :
    (adX (K := K) (σ := σ) (a := a) i ^ m) (ιD d) =
      ιD (((sigmaSubOne (σ i)).toLinearMap ^ m) d) * X i ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, adX_apply, ← mul_assoc, X_mul_ιD, mul_assoc, ← pow_succ',
      mul_assoc, ← pow_succ, ← sub_mul, ← map_sub, pow_succ' ((sigmaSubOne (σ i)).toLinearMap)]; rfl
private theorem swapAlgEquiv_adY_pow (i : Fin n) (m : ℕ) (w : GWA K D σ a) :
    swapAlgEquiv ((adY i ^ m) w) = (adX i ^ m) (swapAlgEquiv w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, adY_apply, map_sub, map_mul, map_mul, swapAlgEquiv_Y, ih,
      ← adX_apply, ← mul_apply_eq_comp, ← pow_succ']
/-- Iterated commutator identity
$\mathrm{ad}_{Y_i}^m(\iota_D(d)) = \iota_D((\sigma_i^{-1} - 1)^m(d)) Y_i^m$. -/
theorem adY_pow_ιD (i : Fin n) (m : ℕ) (d : D) :
    (adY (K := K) (σ := σ) (a := a) i ^ m) (ιD d) =
      ιD (((sigmaInvSubOne (σ i)).toLinearMap ^ m) d) * Y i ^ m := by
  apply swapAlgEquiv.injective
  rw [swapAlgEquiv_adY_pow, swapAlgEquiv_ιD, adX_pow_ιD, map_mul, swapAlgEquiv_ιD, map_pow,
    swapAlgEquiv_Y]; rfl
/-- The generalized Weyl algebra $D[X, Y; \sigma, a]$ is $\Delta$-locally nilpotent with respect to
$\Delta = \{ \mathrm{ad}_{X_i} \mid i \in \mathrm{Fin}\; n \}$ if and only if every $\sigma_i - 1$
is locally nilpotent on $D$. -/
theorem isUniformlyLocallyNilpotentSet_deltaX_iff (h : IsGWAData σ a) :
    Module.End.IsUniformlyLocallyNilpotentSet (deltaX (K := K) (σ := σ) (a := a)) ↔
      ∀ (i : Fin n) (d : D), ∃ m : ℕ, ((sigmaSubOne (σ i)).toLinearMap ^ m) d = 0 := by
  rw [deltaX, isUniformlyLocallyNilpotentSet_range_iff_of_commute commute_adX]
  refine ⟨fun had i d ↦ ?_, fun hσ i w ↦ ?_⟩
  · obtain ⟨m, hm⟩ := had i (ιD d)
    rw [adX_pow_ιD, ← v_unitVec_ofNat, ιD_mul_v_eq_zero_iff h] at hm; exact ⟨m, hm⟩
  · have hleib : ∀ u v : GWA K D σ a, adX i (u * v) = adX i u * v + u * adX i v := fun u v ↦ by
      simp only [adX_apply, mul_sub, sub_mul, mul_assoc]; abel
    induction w using induction_on with
    | hbase d => obtain ⟨m, hm⟩ := hσ i d; exact ⟨m, by rw [adX_pow_ιD, hm, map_zero, zero_mul]⟩
    | hX j => exact ⟨1, by rw [pow_one, adX_apply, X_mul_X, sub_self]⟩
    | hY j =>
      rcases eq_or_ne i j with rfl | hij
      · obtain ⟨m, hm⟩ := hσ i (σ i (a i) - a i)
        exact ⟨m + 1, by rw [pow_succ, mul_apply_eq_comp, adX_apply, X_mul_Y, Y_mul_X, ← map_sub,
          adX_pow_ιD, hm, map_zero, zero_mul]⟩
      · exact ⟨1, by rw [pow_one, adX_apply, X_mul_Y_of_ne hij, sub_self]⟩
    | hadd _ _ ihu ihv =>
      obtain ⟨mu, hmu⟩ := ihu; obtain ⟨mv, hmv⟩ := ihv
      exact ⟨max mu mv, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hmu,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hmv, add_zero]⟩
    | hmul _ _ ihu ihv =>
      obtain ⟨mu, hmu⟩ := ihu; obtain ⟨mv, hmv⟩ := ihv
      exact ⟨mu + mv, derivation_pow_mul_eq_zero (adX i) hleib (mu + mv) rfl hmu hmv⟩
/-- The generalized Weyl algebra $D[X, Y; \sigma, a]$ is $\Delta'$-locally nilpotent with respect
to $\Delta' = \{ \mathrm{ad}_{Y_i} \mid i \in \mathrm{Fin}\; n \}$ if and only if every
$\sigma_i^{-1} - 1$ (equivalently, every $\sigma_i - 1$) is locally nilpotent on $D$. -/
theorem isUniformlyLocallyNilpotentSet_deltaY_iff (h : IsGWAData σ a) :
    Module.End.IsUniformlyLocallyNilpotentSet (deltaY (K := K) (σ := σ) (a := a)) ↔
      ∀ (i : Fin n) (d : D), ∃ m : ℕ, ((sigmaInvSubOne (σ i)).toLinearMap ^ m) d = 0 := by
  have hiff := isUniformlyLocallyNilpotentSet_deltaX_iff h.swap
  rw [deltaY, isUniformlyLocallyNilpotentSet_range_iff_of_commute commute_adY]
  rw [deltaX, isUniformlyLocallyNilpotentSet_range_iff_of_commute commute_adX] at hiff
  refine Iff.trans ?_ hiff; refine ⟨fun hy i w' ↦ ?_, fun hx i w ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hy i (swapAlgEquiv.symm w')
    exact ⟨m, by simpa [swapAlgEquiv_adY_pow] using congrArg swapAlgEquiv hm⟩
  · obtain ⟨m, hm⟩ := hx i (swapAlgEquiv w)
    exact ⟨m, swapAlgEquiv.injective (by simpa [swapAlgEquiv_adY_pow] using hm)⟩
end GWA
end LocallyNilpotentGWA

end Papers.arxiv_2406_07569
