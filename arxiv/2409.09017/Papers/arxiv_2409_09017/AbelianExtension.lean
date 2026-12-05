module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Prod

/-!
# Abelian Extensions of Lie Algebras with Split Abelian Ideal

This module formalizes Section 1 (Propositions 1.1 and 1.2) of
R. García-Delgado, *Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`).

Given a Lie algebra `H` over a commutative ring `R`, a trivial `H`-module `A`, an `H`-module `I`,
and a `1`-cocycle `φ : H →ₗ[R] (A →ₗ[R] I)` for `x ↦ (τ ↦ ad_I(x) ∘ τ)`, we define the low-degree
coboundary operators `dTrivialOne`, `dTrivialTwo`, `ePhiOne`, `ePhiTwo`, `dModOne`, and `dModTwo`,
construct the split abelian extension bracket on `H × A × I`, prove that it satisfies the Jacobi
identity if and only if `(λ, μ)` is a `2`-cocycle (`isJacobi_extBracket_iff`), and show that
cohomologous `2`-cocycles yield Lie-isomorphic extensions restricting to the identity on `A` and `I`
(`cohomologous_lieEquiv`).

## Main declarations

* `Papers.arxiv_2409_09017.AbelianExt`: carrier `H × A × I` of a split abelian extension.
* `Papers.arxiv_2409_09017.IsCocycleOne`: `1`-cocycle condition for `φ : H →ₗ[R] (A →ₗ[R] I)`.
* `Papers.arxiv_2409_09017.IsExtCocycle`: `2`-cocycle condition `d_R(λ, μ) = 0`.
* `Papers.arxiv_2409_09017.isJacobi_extBracket_iff`: characterization of the Lie bracket on
  `H ⊕ A ⊕ I` (Proposition 1.1).
* `Papers.arxiv_2409_09017.AbelianExtLieAlgebra`: bundled Lie algebra `H(λ, μ, φ, ρ)`.
* `Papers.arxiv_2409_09017.cohomologous_lieEquiv`: isomorphism of extensions in the same
  cohomology class (Proposition 1.2).

## Source correspondence

* Section 1, Equations (4), (8), and (10): `IsCocycleOne`, `dTrivialOne`, `dTrivialTwo`,
  `ePhiOne`, `ePhiTwo`, `dModOne`, `dModTwo`, `ePhiTwo_dTrivialOne`.
* Section 1, Proposition 1.1: `isJacobi_extBracket_iff`, `AbelianExtLieAlgebra`.
* Section 1, Proposition 1.2: `cohomologous_lieEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

section AbelianExtDef

/-- Carrier space `H ⊕ A ⊕ I` for an abelian extension of a Lie algebra `H` by a split abelian
ideal `A ⊕ I` with `[H, A ⊕ I] ⊆ I`. -/
@[ext]
structure AbelianExt (H A I : Type*) where
  /-- Component in the complementary subspace `H`. -/
  h : H
  /-- Component in the trivial-action summand `A`. -/
  a : A
  /-- Component in the ideal summand `I`. -/
  i : I

section ModuleInst

variable {R H A I : Type*} [CommRing R]
  [AddCommGroup H] [Module R H]
  [AddCommGroup A] [Module R A]
  [AddCommGroup I] [Module R I]

instance : Zero (AbelianExt H A I) where
  zero := ⟨0, 0, 0⟩

instance : Add (AbelianExt H A I) where
  add p q := ⟨p.h + q.h, p.a + q.a, p.i + q.i⟩

instance : Neg (AbelianExt H A I) where
  neg p := ⟨-p.h, -p.a, -p.i⟩

instance : Sub (AbelianExt H A I) where
  sub p q := ⟨p.h - q.h, p.a - q.a, p.i - q.i⟩

instance : SMul ℕ (AbelianExt H A I) where
  smul n p := ⟨n • p.h, n • p.a, n • p.i⟩

instance : SMul ℤ (AbelianExt H A I) where
  smul n p := ⟨n • p.h, n • p.a, n • p.i⟩

instance : SMul R (AbelianExt H A I) where
  smul r p := ⟨r • p.h, r • p.a, r • p.i⟩

@[simp] theorem AbelianExt.zero_h : (0 : AbelianExt H A I).h = 0 := rfl
@[simp] theorem AbelianExt.zero_a : (0 : AbelianExt H A I).a = 0 := rfl
@[simp] theorem AbelianExt.zero_i : (0 : AbelianExt H A I).i = 0 := rfl
@[simp] theorem AbelianExt.add_h (p q : AbelianExt H A I) : (p + q).h = p.h + q.h := rfl
@[simp] theorem AbelianExt.add_a (p q : AbelianExt H A I) : (p + q).a = p.a + q.a := rfl
@[simp] theorem AbelianExt.add_i (p q : AbelianExt H A I) : (p + q).i = p.i + q.i := rfl
@[simp] theorem AbelianExt.neg_h (p : AbelianExt H A I) : (-p).h = -p.h := rfl
@[simp] theorem AbelianExt.neg_a (p : AbelianExt H A I) : (-p).a = -p.a := rfl
@[simp] theorem AbelianExt.neg_i (p : AbelianExt H A I) : (-p).i = -p.i := rfl
@[simp] theorem AbelianExt.sub_h (p q : AbelianExt H A I) : (p - q).h = p.h - q.h := rfl
@[simp] theorem AbelianExt.sub_a (p q : AbelianExt H A I) : (p - q).a = p.a - q.a := rfl
@[simp] theorem AbelianExt.sub_i (p q : AbelianExt H A I) : (p - q).i = p.i - q.i := rfl
@[simp] theorem AbelianExt.smul_h (r : R) (p : AbelianExt H A I) : (r • p).h = r • p.h := rfl
@[simp] theorem AbelianExt.smul_a (r : R) (p : AbelianExt H A I) : (r • p).a = r • p.a := rfl
@[simp] theorem AbelianExt.smul_i (r : R) (p : AbelianExt H A I) : (r • p).i = r • p.i := rfl

instance : AddCommGroup (AbelianExt H A I) where
  add_assoc p q r := by ext <;> exact add_assoc _ _ _
  zero_add p := by ext <;> exact zero_add _
  add_zero p := by ext <;> exact add_zero _
  nsmul n p := n • p
  nsmul_zero p := by ext <;> exact zero_nsmul _
  nsmul_succ n p := by ext <;> exact succ_nsmul _ _
  zsmul n p := n • p
  zsmul_zero' p := by ext <;> exact zero_zsmul _
  zsmul_succ' n p := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n p := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel p := by ext <;> exact neg_add_cancel _
  add_comm p q := by ext <;> exact add_comm _ _
  sub_eq_add_neg p q := by ext <;> exact sub_eq_add_neg _ _

instance : Module R (AbelianExt H A I) where
  one_smul p := by ext <;> exact one_smul _ _
  mul_smul r s p := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r p q := by ext <;> exact smul_add _ _ _
  add_smul r s p := by ext <;> exact add_smul _ _ _
  zero_smul p := by ext <;> exact zero_smul _ _

variable (R H A I)

/-- Linear equivalence identifying `AbelianExt H A I` with `H × A × I`. -/
def AbelianExt.toProdLinearEquiv : AbelianExt H A I ≃ₗ[R] H × A × I where
  toFun p := (p.h, p.a, p.i)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv p := by ext <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical embedding of `H` as a submodule of `AbelianExt H A I`. -/
def AbelianExt.subH : Submodule R (AbelianExt H A I) where
  carrier := {p | p.a = 0 ∧ p.i = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq := ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
  smul_mem' r {p} hp := ⟨by simp [hp.1], by simp [hp.2]⟩

/-- Canonical embedding of `A` as a submodule of `AbelianExt H A I`. -/
def AbelianExt.subA : Submodule R (AbelianExt H A I) where
  carrier := {p | p.h = 0 ∧ p.i = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq := ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
  smul_mem' r {p} hp := ⟨by simp [hp.1], by simp [hp.2]⟩

/-- Canonical embedding of `I` as a submodule of `AbelianExt H A I`. -/
def AbelianExt.subI : Submodule R (AbelianExt H A I) where
  carrier := {p | p.h = 0 ∧ p.a = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {p q} hp hq := ⟨by simp [hp.1, hq.1], by simp [hp.2, hq.2]⟩
  smul_mem' r {p} hp := ⟨by simp [hp.1], by simp [hp.2]⟩

variable {R H A I}

@[simp]
theorem AbelianExt.mem_subH_iff {p : AbelianExt H A I} :
    p ∈ AbelianExt.subH R H A I ↔ p.a = 0 ∧ p.i = 0 := Iff.rfl

@[simp]
theorem AbelianExt.mem_subA_iff {p : AbelianExt H A I} :
    p ∈ AbelianExt.subA R H A I ↔ p.h = 0 ∧ p.i = 0 := Iff.rfl

@[simp]
theorem AbelianExt.mem_subI_iff {p : AbelianExt H A I} :
    p ∈ AbelianExt.subI R H A I ↔ p.h = 0 ∧ p.a = 0 := Iff.rfl

end ModuleInst

end AbelianExtDef

section CocyclesAndBracket

variable {R H A I : Type*} [CommRing R]
  [LieRing H] [LieAlgebra R H]
  [AddCommGroup A] [Module R A]
  [AddCommGroup I] [Module R I] [LieRingModule H I] [LieModule R H I]

/-- A linear map `φ : H →ₗ[R] (A →ₗ[R] I)` is a `1`-cocycle with respect to `x ↦ (τ ↦ ad_I(x) ∘ τ)`
when `φ ⁅x, y⁆ u = ⁅x, φ y u⁆ - ⁅y, φ x u⁆` for all `x, y : H` and `u : A`. -/
def IsCocycleOne (φ : H →ₗ[R] (A →ₗ[R] I)) : Prop :=
  ∀ (x y : H) (u : A), φ ⁅x, y⁆ u = ⁅x, φ y u⁆ - ⁅y, φ x u⁆

/-- Chevalley–Eilenberg `1`-coboundary `d_a(L)(x, y) = -L ⁅x, y⁆` into a trivial `H`-module `A`. -/
def dTrivialOne (L : H →ₗ[R] A) : H →ₗ[R] H →ₗ[R] A where
  toFun x :=
    { toFun := fun y ↦ -L ⁅x, y⁆
      map_add' := fun y z ↦ by simp [lie_add]; abel
      map_smul' := fun r y ↦ by simp [lie_smul] }
  map_add' x y := by
    ext z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_lie, map_add]
    rw [neg_add_rev, add_comm]
  map_smul' r x := by ext z; simp [smul_lie]

@[simp]
theorem dTrivialOne_apply (L : H →ₗ[R] A) (x y : H) : dTrivialOne L x y = -L ⁅x, y⁆ := rfl

/-- Chevalley–Eilenberg `2`-coboundary evaluation `d_a(λ)(x, y, z)` for a skew-symmetric bilinear
`2`-cochain `λ : H →ₗ[R] H →ₗ[R] A` with values in a trivial `H`-module `A`. -/
def dTrivialTwo (lam : H →ₗ[R] H →ₗ[R] A) (x y z : H) : A :=
  lam x ⁅y, z⁆ + lam y ⁅z, x⁆ + lam z ⁅x, y⁆

@[simp]
theorem dTrivialTwo_apply (lam : H →ₗ[R] H →ₗ[R] A) (x y z : H) :
    dTrivialTwo lam x y z = lam x ⁅y, z⁆ + lam y ⁅z, x⁆ + lam z ⁅x, y⁆ := rfl

/-- Connecting map `e_φ : C^1(H; A) → C^2(H; I)` given by
`e_φ(L)(x, y) = φ x (L y) - φ y (L x)`. -/
def ePhiOne (φ : H →ₗ[R] (A →ₗ[R] I)) (L : H →ₗ[R] A) : H →ₗ[R] H →ₗ[R] I where
  toFun x :=
    { toFun := fun y ↦ φ x (L y) - φ y (L x)
      map_add' := fun y z ↦ by simp [map_add]; abel
      map_smul' := fun r y ↦ by simp [map_smul, smul_sub] }
  map_add' x y := by ext z; simp [map_add]; abel
  map_smul' r x := by ext z; simp [map_smul, smul_sub]

omit [LieRingModule H I] [LieModule R H I] in
@[simp]
theorem ePhiOne_apply (φ : H →ₗ[R] (A →ₗ[R] I)) (L : H →ₗ[R] A) (x y : H) :
    ePhiOne φ L x y = φ x (L y) - φ y (L x) := rfl

/-- Connecting map `e_φ : C^2(H; A) → C^3(H; I)` evaluated on `(x, y, z)`:
`e_φ(λ)(x, y, z) = φ x (λ y z) - φ y (λ x z) + φ z (λ x y)`. -/
def ePhiTwo (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A) (x y z : H) : I :=
  φ x (lam y z) - φ y (lam x z) + φ z (lam x y)

omit [LieRingModule H I] [LieModule R H I] in
@[simp]
theorem ePhiTwo_apply (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A) (x y z : H) :
    ePhiTwo φ lam x y z = φ x (lam y z) - φ y (lam x z) + φ z (lam x y) := rfl

/-- Chevalley–Eilenberg `1`-coboundary `d_ρ(M)(x, y) = ⁅x, M y⁆ - ⁅y, M x⁆ - M ⁅x, y⁆` into an
`H`-module `I`. -/
def dModOne (M : H →ₗ[R] I) : H →ₗ[R] H →ₗ[R] I where
  toFun x :=
    { toFun := fun y ↦ ⁅x, M y⁆ - ⁅y, M x⁆ - M ⁅x, y⁆
      map_add' := fun y z ↦ by simp [lie_add, add_lie]; abel
      map_smul' := fun r y ↦ by simp [lie_smul, smul_lie, smul_sub] }
  map_add' x y := by ext z; simp [add_lie, lie_add]; abel
  map_smul' r x := by ext z; simp [smul_lie, lie_smul, smul_sub]

@[simp]
theorem dModOne_apply (M : H →ₗ[R] I) (x y : H) :
    dModOne M x y = ⁅x, M y⁆ - ⁅y, M x⁆ - M ⁅x, y⁆ := rfl

/-- Chevalley–Eilenberg `2`-coboundary evaluation `d_ρ(μ)(x, y, z)` for a skew-symmetric bilinear
`2`-cochain `μ : H →ₗ[R] H →ₗ[R] I` with values in an `H`-module `I`. -/
def dModTwo (mu : H →ₗ[R] H →ₗ[R] I) (x y z : H) : I :=
  ⁅x, mu y z⁆ - ⁅y, mu x z⁆ + ⁅z, mu x y⁆ + mu x ⁅y, z⁆ + mu y ⁅z, x⁆ + mu z ⁅x, y⁆

omit [LieModule R H I] in
@[simp]
theorem dModTwo_apply (mu : H →ₗ[R] H →ₗ[R] I) (x y z : H) :
    dModTwo mu x y z =
      ⁅x, mu y z⁆ - ⁅y, mu x z⁆ + ⁅z, mu x y⁆ + mu x ⁅y, z⁆ + mu y ⁅z, x⁆ + mu z ⁅x, y⁆ := rfl

omit [LieModule R H I] in
/-- Anti-commutation `e_φ ∘ d_a = -d_ρ ∘ e_φ` in degree `1`. -/
theorem ePhiTwo_dTrivialOne {φ : H →ₗ[R] (A →ₗ[R] I)} (hφ : IsCocycleOne φ)
    (L : H →ₗ[R] A) (x y z : H) :
    ePhiTwo φ (dTrivialOne L) x y z = -dModTwo (ePhiOne φ L) x y z := by
  simp only [ePhiTwo, dTrivialOne_apply, dModTwo, ePhiOne_apply, LinearMap.map_neg, lie_sub]
  rw [hφ y z (L x), hφ z x (L y), hφ x y (L z)]
  have hzx : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
  simp only [hzx, LinearMap.map_neg]
  abel

/-- Vanishing of `d_ρ ∘ d_ρ` on `1`-cochains `M : H →ₗ[R] I`. -/
theorem dModTwo_dModOne (M : H →ₗ[R] I) (x y z : H) :
    dModTwo (dModOne M) x y z = 0 := by
  have h1 : ⁅x, ⁅y, M z⁆⁆ = ⁅⁅x, y⁆, M z⁆ + ⁅y, ⁅x, M z⁆⁆ := leibniz_lie x y (M z)
  have h2 : ⁅x, ⁅z, M y⁆⁆ = ⁅⁅x, z⁆, M y⁆ + ⁅z, ⁅x, M y⁆⁆ := leibniz_lie x z (M y)
  have h3 : ⁅y, ⁅z, M x⁆⁆ = ⁅⁅y, z⁆, M x⁆ + ⁅z, ⁅y, M x⁆⁆ := leibniz_lie y z (M x)
  have h4 : M (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) = 0 := by
    rw [lie_jacobi, map_zero]
  have hzx : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
  simp only [dModTwo, dModOne_apply, lie_sub, map_add] at h4 ⊢
  calc ⁅x, ⁅y, M z⁆⁆ - ⁅x, ⁅z, M y⁆⁆ - ⁅x, M ⁅y, z⁆⁆ -
        (⁅y, ⁅x, M z⁆⁆ - ⁅y, ⁅z, M x⁆⁆ - ⁅y, M ⁅x, z⁆⁆) +
        (⁅z, ⁅x, M y⁆⁆ - ⁅z, ⁅y, M x⁆⁆ - ⁅z, M ⁅x, y⁆⁆) +
        (⁅x, M ⁅y, z⁆⁆ - ⁅⁅y, z⁆, M x⁆ - M ⁅x, ⁅y, z⁆⁆) +
        (⁅y, M ⁅z, x⁆⁆ - ⁅⁅z, x⁆, M y⁆ - M ⁅y, ⁅z, x⁆⁆) +
        (⁅z, M ⁅x, y⁆⁆ - ⁅⁅x, y⁆, M z⁆ - M ⁅z, ⁅x, y⁆⁆)
      = (⁅x, ⁅y, M z⁆⁆ - ⁅⁅x, y⁆, M z⁆ - ⁅y, ⁅x, M z⁆⁆) -
        (⁅x, ⁅z, M y⁆⁆ - ⁅⁅x, z⁆, M y⁆ - ⁅z, ⁅x, M y⁆⁆) +
        (⁅y, ⁅z, M x⁆⁆ - ⁅⁅y, z⁆, M x⁆ - ⁅z, ⁅y, M x⁆⁆) -
        (M ⁅x, ⁅y, z⁆⁆ + M ⁅y, ⁅z, x⁆⁆ + M ⁅z, ⁅x, y⁆⁆) +
        (⁅y, M (⁅x, z⁆ + ⁅z, x⁆)⁆ - ⁅⁅x, z⁆ + ⁅z, x⁆, M y⁆) := by
          simp only [map_add, lie_add, add_lie]; abel
    _ = 0 := by
          rw [h1, h2, h3, h4, hzx, add_neg_cancel, map_zero, lie_zero, zero_lie]
          abel

/-- Vanishing of `d_a ∘ d_a` on `1`-cochains `L : H →ₗ[R] A`. -/
theorem dTrivialTwo_dTrivialOne (L : H →ₗ[R] A) (x y z : H) :
    dTrivialTwo (dTrivialOne L) x y z = 0 := by
  simp only [dTrivialTwo, dTrivialOne_apply, ← neg_add, ← map_add, lie_jacobi, map_zero, neg_zero]

/-! ### Bracket on `H ⊕ A ⊕ I` and Proposition 1.1 (`Prop ext abelianas 1`) -/

/-- The candidate bracket on `AbelianExt H A I` defined by
`[(x, u, α), (y, v, β)] = ([x, y]_H, λ(x, y), μ(x, y) + φ(x)(v) - φ(y)(u) + ⁅x, β⁆ - ⁅y, α⁆)`. -/
def extBracket (φ : H →ₗ[R] (A →ₗ[R] I))
    (lam : H →ₗ[R] H →ₗ[R] A) (mu : H →ₗ[R] H →ₗ[R] I)
    (p q : AbelianExt H A I) : AbelianExt H A I where
  h := ⁅p.h, q.h⁆
  a := lam p.h q.h
  i := mu p.h q.h + φ p.h q.a - φ q.h p.a + ⁅p.h, q.i⁆ - ⁅q.h, p.i⁆

omit [LieModule R H I] in
@[simp]
theorem extBracket_h (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (p q : AbelianExt H A I) :
    (extBracket φ lam mu p q).h = ⁅p.h, q.h⁆ := rfl

omit [LieModule R H I] in
@[simp]
theorem extBracket_a (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (p q : AbelianExt H A I) :
    (extBracket φ lam mu p q).a = lam p.h q.h := rfl

omit [LieModule R H I] in
@[simp]
theorem extBracket_i (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (p q : AbelianExt H A I) :
    (extBracket φ lam mu p q).i =
      mu p.h q.h + φ p.h q.a - φ q.h p.a + ⁅p.h, q.i⁆ - ⁅q.h, p.i⁆ := rfl

omit [LieModule R H I] in
theorem extBracket_add_left (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (p₁ p₂ q : AbelianExt H A I) :
    extBracket φ lam mu (p₁ + p₂) q = extBracket φ lam mu p₁ q + extBracket φ lam mu p₂ q := by
  ext <;> simp [add_lie, map_add]; abel

omit [LieModule R H I] in
theorem extBracket_add_right (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (p q₁ q₂ : AbelianExt H A I) :
    extBracket φ lam mu p (q₁ + q₂) = extBracket φ lam mu p q₁ + extBracket φ lam mu p q₂ := by
  ext <;> simp [lie_add, map_add]; abel

theorem extBracket_smul_left (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (r : R) (p q : AbelianExt H A I) :
    extBracket φ lam mu (r • p) q = r • extBracket φ lam mu p q := by
  ext <;> simp [smul_lie, map_smul, smul_add, smul_sub]

theorem extBracket_smul_right (φ : H →ₗ[R] (A →ₗ[R] I)) (lam : H →ₗ[R] H →ₗ[R] A)
    (mu : H →ₗ[R] H →ₗ[R] I) (r : R) (p q : AbelianExt H A I) :
    extBracket φ lam mu p (r • q) = r • extBracket φ lam mu p q := by
  ext <;> simp [lie_smul, map_smul, smul_add, smul_sub]

omit [LieModule R H I] in
theorem extBracket_self {φ : H →ₗ[R] (A →ₗ[R] I)} {lam : H →ₗ[R] H →ₗ[R] A}
    {mu : H →ₗ[R] H →ₗ[R] I} (hlam : ∀ x, lam x x = 0) (hmu : ∀ x, mu x x = 0)
    (p : AbelianExt H A I) :
    extBracket φ lam mu p p = 0 := by
  ext <;> simp [hlam, hmu]

omit [LieModule R H I] in
/-- **Proposition 1.1 (`Prop ext abelianas 1`)**: Given a `1`-cocycle `φ : H →ₗ[R] (A →ₗ[R] I)` and
alternating bilinear maps `λ : H →ₗ[R] H →ₗ[R] A`, `μ : H →ₗ[R] H →ₗ[R] I`, the split abelian
extension bracket on `H ⊕ A ⊕ I` satisfies the Jacobi identity if and only if
`d_a(λ) = 0` and `e_φ(λ) + d_ρ(μ) = 0`. -/
theorem isJacobi_extBracket_iff {φ : H →ₗ[R] (A →ₗ[R] I)} (hφ : IsCocycleOne φ)
    {lam : H →ₗ[R] H →ₗ[R] A} (hlam : ∀ x, lam x x = 0)
    {mu : H →ₗ[R] H →ₗ[R] I} (hmu : ∀ x, mu x x = 0) :
    (∀ p q r : AbelianExt H A I,
      extBracket φ lam mu p (extBracket φ lam mu q r) =
        extBracket φ lam mu (extBracket φ lam mu p q) r +
          extBracket φ lam mu q (extBracket φ lam mu p r)) ↔
      (∀ x y z : H, dTrivialTwo lam x y z = 0) ∧
        (∀ x y z : H, ePhiTwo φ lam x y z + dModTwo mu x y z = 0) := by
  have hlam_skew : ∀ x y : H, lam y x = -lam x y := by
    intro x y
    have h0 := hlam (x + y)
    simp only [map_add, LinearMap.add_apply, hlam] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
  have hmu_skew : ∀ x y : H, mu y x = -mu x y := by
    intro x y
    have h0 := hmu (x + y)
    simp only [map_add, LinearMap.add_apply, hmu] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
  constructor
  · intro hjac
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · have ha := congrArg AbelianExt.a (hjac ⟨x, 0, 0⟩ ⟨y, 0, 0⟩ ⟨z, 0, 0⟩)
      simp only [extBracket_a, extBracket_h, AbelianExt.add_a] at ha
      rw [hlam_skew z ⁅x, y⁆, ← sub_eq_zero] at ha
      have hzx : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
      simp only [dTrivialTwo, hzx, map_neg]
      calc lam x ⁅y, z⁆ + -lam y ⁅x, z⁆ + lam z ⁅x, y⁆
          = lam x ⁅y, z⁆ - (-lam z ⁅x, y⁆ + lam y ⁅x, z⁆) := by abel
        _ = 0 := ha
    · have hi := congrArg AbelianExt.i (hjac ⟨x, 0, 0⟩ ⟨y, 0, 0⟩ ⟨z, 0, 0⟩)
      simp only [extBracket_i, extBracket_h, extBracket_a, AbelianExt.add_i, map_zero, sub_zero,
        lie_zero, add_zero] at hi
      rw [hmu_skew z ⁅x, y⁆, ← sub_eq_zero] at hi
      have hzx : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
      simp only [ePhiTwo, dModTwo, hzx, map_neg]
      calc φ x (lam y z) - φ y (lam x z) + φ z (lam x y) +
            (⁅x, mu y z⁆ - ⁅y, mu x z⁆ + ⁅z, mu x y⁆ + mu x ⁅y, z⁆ + (-mu y ⁅x, z⁆) + mu z ⁅x, y⁆)
          = mu x ⁅y, z⁆ + φ x (lam y z) + ⁅x, mu y z⁆ -
              (-mu z ⁅x, y⁆ - φ z (lam x y) - ⁅z, mu x y⁆ +
                (mu y ⁅x, z⁆ + φ y (lam x z) + ⁅y, mu x z⁆)) := by abel
        _ = 0 := hi
  · rintro ⟨hd_lam, hd_mu⟩ p q r
    ext
    · exact leibniz_lie p.h q.h r.h
    · have h0 := hd_lam p.h q.h r.h
      have hzx : ⁅r.h, p.h⁆ = -⁅p.h, r.h⁆ := (lie_skew r.h p.h).symm
      simp only [dTrivialTwo, hzx, map_neg] at h0
      simp only [extBracket_a, extBracket_h, AbelianExt.add_a]
      rw [hlam_skew r.h ⁅p.h, q.h⁆, ← sub_eq_zero]
      calc lam p.h ⁅q.h, r.h⁆ - (-lam r.h ⁅p.h, q.h⁆ + lam q.h ⁅p.h, r.h⁆)
          = lam p.h ⁅q.h, r.h⁆ + -lam q.h ⁅p.h, r.h⁆ + lam r.h ⁅p.h, q.h⁆ := by abel
        _ = 0 := h0
    · have h0 := hd_mu p.h q.h r.h
      have hzx : ⁅r.h, p.h⁆ = -⁅p.h, r.h⁆ := (lie_skew r.h p.h).symm
      simp only [ePhiTwo, dModTwo, hzx, map_neg] at h0
      simp only [extBracket_i, extBracket_h, extBracket_a, AbelianExt.add_i, lie_add, lie_sub]
      rw [hmu_skew r.h ⁅p.h, q.h⁆, hφ p.h q.h r.a, hφ q.h r.h p.a, hφ p.h r.h q.a, ← sub_eq_zero]
      calc mu p.h ⁅q.h, r.h⁆ + φ p.h (lam q.h r.h) - (⁅q.h, φ r.h p.a⁆ - ⁅r.h, φ q.h p.a⁆) +
              (⁅p.h, mu q.h r.h⁆ + ⁅p.h, φ q.h r.a⁆ - ⁅p.h, φ r.h q.a⁆ +
                ⁅p.h, ⁅q.h, r.i⁆⁆ - ⁅p.h, ⁅r.h, q.i⁆⁆) -
              ⁅⁅q.h, r.h⁆, p.i⁆ -
            (-mu r.h ⁅p.h, q.h⁆ + (⁅p.h, φ q.h r.a⁆ - ⁅q.h, φ p.h r.a⁆) - φ r.h (lam p.h q.h) +
              ⁅⁅p.h, q.h⁆, r.i⁆ -
              (⁅r.h, mu p.h q.h⁆ + ⁅r.h, φ p.h q.a⁆ - ⁅r.h, φ q.h p.a⁆ +
                ⁅r.h, ⁅p.h, q.i⁆⁆ - ⁅r.h, ⁅q.h, p.i⁆⁆) +
              (mu q.h ⁅p.h, r.h⁆ + φ q.h (lam p.h r.h) - (⁅p.h, φ r.h q.a⁆ - ⁅r.h, φ p.h q.a⁆) +
                (⁅q.h, mu p.h r.h⁆ + ⁅q.h, φ p.h r.a⁆ - ⁅q.h, φ r.h p.a⁆ +
                  ⁅q.h, ⁅p.h, r.i⁆⁆ - ⁅q.h, ⁅r.h, p.i⁆⁆) -
                ⁅⁅p.h, r.h⁆, q.i⁆))
          = (φ p.h (lam q.h r.h) - φ q.h (lam p.h r.h) + φ r.h (lam p.h q.h) +
              (⁅p.h, mu q.h r.h⁆ - ⁅q.h, mu p.h r.h⁆ + ⁅r.h, mu p.h q.h⁆ +
                mu p.h ⁅q.h, r.h⁆ + -mu q.h ⁅p.h, r.h⁆ + mu r.h ⁅p.h, q.h⁆)) +
            (⁅p.h, ⁅q.h, r.i⁆⁆ - ⁅⁅p.h, q.h⁆, r.i⁆ - ⁅q.h, ⁅p.h, r.i⁆⁆) -
            (⁅p.h, ⁅r.h, q.i⁆⁆ - ⁅⁅p.h, r.h⁆, q.i⁆ - ⁅r.h, ⁅p.h, q.i⁆⁆) +
            (⁅q.h, ⁅r.h, p.i⁆⁆ - ⁅⁅q.h, r.h⁆, p.i⁆ - ⁅r.h, ⁅q.h, p.i⁆⁆) := by abel
        _ = 0 := by
              rw [h0, leibniz_lie p.h q.h r.i, leibniz_lie p.h r.h q.i, leibniz_lie q.h r.h p.i]
              abel

/-- Bundled cocycle data `d_R(λ, μ) = 0` defining a split abelian extension `H(λ, μ, φ, ρ)`. -/
structure IsExtCocycle (φ : H →ₗ[R] (A →ₗ[R] I))
    (lam : H →ₗ[R] H →ₗ[R] A) (mu : H →ₗ[R] H →ₗ[R] I) : Prop where
  /-- `φ` is a `1`-cocycle with values in `Hom(A, I)`. -/
  cocycle_φ : IsCocycleOne φ
  /-- `λ` is alternating. -/
  alt_lam : ∀ x : H, lam x x = 0
  /-- `μ` is alternating. -/
  alt_mu : ∀ x : H, mu x x = 0
  /-- `d_a(λ) = 0`. -/
  closed_lam : ∀ x y z : H, dTrivialTwo lam x y z = 0
  /-- `e_φ(λ) + d_ρ(μ) = 0`. -/
  closed_mu : ∀ x y z : H, ePhiTwo φ lam x y z + dModTwo mu x y z = 0

/-- The Lie algebra `H(λ, μ, φ, ρ)` on `H ⊕ A ⊕ I` associated to a split abelian extension
cocycle `hcoc : IsExtCocycle φ lam mu`. -/
@[ext]
structure AbelianExtLieAlgebra {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam : H →ₗ[R] H →ₗ[R] A} {mu : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) where
  /-- Underlying vector in `H ⊕ A ⊕ I`. -/
  toExt : AbelianExt H A I

section ExtLieInst

variable {φ : H →ₗ[R] (A →ₗ[R] I)} {lam : H →ₗ[R] H →ₗ[R] A}
  {mu : H →ₗ[R] H →ₗ[R] I} (hcoc : IsExtCocycle φ lam mu)

instance : Zero (AbelianExtLieAlgebra hcoc) where zero := ⟨0⟩
instance : Add (AbelianExtLieAlgebra hcoc) where add p q := ⟨p.toExt + q.toExt⟩
instance : Neg (AbelianExtLieAlgebra hcoc) where neg p := ⟨-p.toExt⟩
instance : Sub (AbelianExtLieAlgebra hcoc) where sub p q := ⟨p.toExt - q.toExt⟩
instance : SMul ℕ (AbelianExtLieAlgebra hcoc) where smul n p := ⟨n • p.toExt⟩
instance : SMul ℤ (AbelianExtLieAlgebra hcoc) where smul n p := ⟨n • p.toExt⟩
instance : SMul R (AbelianExtLieAlgebra hcoc) where smul r p := ⟨r • p.toExt⟩

instance : AddCommGroup (AbelianExtLieAlgebra hcoc) where
  add_assoc _ _ _ := AbelianExtLieAlgebra.ext (add_assoc _ _ _)
  zero_add _ := AbelianExtLieAlgebra.ext (zero_add _)
  add_zero _ := AbelianExtLieAlgebra.ext (add_zero _)
  nsmul n p := n • p
  nsmul_zero _ := AbelianExtLieAlgebra.ext (zero_nsmul _)
  nsmul_succ _ _ := AbelianExtLieAlgebra.ext (succ_nsmul _ _)
  zsmul n p := n • p
  zsmul_zero' _ := AbelianExtLieAlgebra.ext (zero_zsmul _)
  zsmul_succ' _ _ := AbelianExtLieAlgebra.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := AbelianExtLieAlgebra.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := AbelianExtLieAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := AbelianExtLieAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AbelianExtLieAlgebra.ext (sub_eq_add_neg _ _)

instance : Module R (AbelianExtLieAlgebra hcoc) where
  one_smul _ := AbelianExtLieAlgebra.ext (one_smul _ _)
  mul_smul _ _ _ := AbelianExtLieAlgebra.ext (mul_smul _ _ _)
  smul_zero _ := AbelianExtLieAlgebra.ext (smul_zero _)
  smul_add _ _ _ := AbelianExtLieAlgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := AbelianExtLieAlgebra.ext (add_smul _ _ _)
  zero_smul _ := AbelianExtLieAlgebra.ext (zero_smul _ _)

instance : Bracket (AbelianExtLieAlgebra hcoc) (AbelianExtLieAlgebra hcoc) where
  bracket p q := ⟨extBracket φ lam mu p.toExt q.toExt⟩

omit [LieModule R H I] in
@[simp]
theorem AbelianExtLieAlgebra.add_toExt (p q : AbelianExtLieAlgebra hcoc) :
    (p + q).toExt = p.toExt + q.toExt := rfl

omit [LieModule R H I] in
@[simp]
theorem AbelianExtLieAlgebra.smul_toExt (r : R) (p : AbelianExtLieAlgebra hcoc) :
    (r • p).toExt = r • p.toExt := rfl

omit [LieModule R H I] in
@[simp]
theorem AbelianExtLieAlgebra.bracket_toExt (p q : AbelianExtLieAlgebra hcoc) :
    ⁅p, q⁆.toExt = extBracket φ lam mu p.toExt q.toExt := rfl

instance : LieRing (AbelianExtLieAlgebra hcoc) where
  add_lie p q r := AbelianExtLieAlgebra.ext
    (extBracket_add_left φ lam mu p.toExt q.toExt r.toExt)
  lie_add p q r := AbelianExtLieAlgebra.ext
    (extBracket_add_right φ lam mu p.toExt q.toExt r.toExt)
  lie_self p := AbelianExtLieAlgebra.ext
    (extBracket_self hcoc.alt_lam hcoc.alt_mu p.toExt)
  leibniz_lie p q r := AbelianExtLieAlgebra.ext
    ((isJacobi_extBracket_iff hcoc.cocycle_φ hcoc.alt_lam hcoc.alt_mu).mpr
      ⟨hcoc.closed_lam, hcoc.closed_mu⟩ p.toExt q.toExt r.toExt)

instance : LieAlgebra R (AbelianExtLieAlgebra hcoc) where
  lie_smul r p q := AbelianExtLieAlgebra.ext
    (extBracket_smul_right φ lam mu r p.toExt q.toExt)

/-- Linear equivalence between `AbelianExtLieAlgebra hcoc` and `AbelianExt H A I`. -/
def AbelianExtLieAlgebra.toExtLinearEquiv : AbelianExtLieAlgebra hcoc ≃ₗ[R] AbelianExt H A I where
  toFun := AbelianExtLieAlgebra.toExt
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ExtLieInst

/-! ### Cohomologous Extensions and Proposition 1.2 (`criterio cohomologico`) -/

/-- If `hcoc : IsExtCocycle φ lam mu` and `(L, M) : (H →ₗ[R] A) × (H →ₗ[R] I)`, then the
cohomologous pair `(λ + d_a(L), μ + e_φ(L) + d_ρ(M))` also satisfies `IsExtCocycle`. -/
theorem IsExtCocycle.add_coboundary {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam : H →ₗ[R] H →ₗ[R] A} {mu : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) (L : H →ₗ[R] A) (M : H →ₗ[R] I) :
    IsExtCocycle φ (lam + dTrivialOne L) (mu + ePhiOne φ L + dModOne M) where
  cocycle_φ := hcoc.cocycle_φ
  alt_lam x := by simp [hcoc.alt_lam]
  alt_mu x := by simp [hcoc.alt_mu]
  closed_lam x y z := by
    have h1 := hcoc.closed_lam x y z
    have h2 := dTrivialTwo_dTrivialOne L x y z
    simp only [dTrivialTwo, LinearMap.add_apply] at h1 h2 ⊢
    calc lam x ⁅y, z⁆ + dTrivialOne L x ⁅y, z⁆ +
          (lam y ⁅z, x⁆ + dTrivialOne L y ⁅z, x⁆) +
          (lam z ⁅x, y⁆ + dTrivialOne L z ⁅x, y⁆)
        = (lam x ⁅y, z⁆ + lam y ⁅z, x⁆ + lam z ⁅x, y⁆) +
          (dTrivialOne L x ⁅y, z⁆ + dTrivialOne L y ⁅z, x⁆ + dTrivialOne L z ⁅x, y⁆) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  closed_mu x y z := by
    have h1 := hcoc.closed_mu x y z
    have h2 := ePhiTwo_dTrivialOne hcoc.cocycle_φ L x y z
    have h3 := dModTwo_dModOne M x y z
    simp only [ePhiTwo, dModTwo, LinearMap.add_apply, map_add, lie_add] at h1 h2 h3 ⊢
    calc φ x (lam y z) + φ x (dTrivialOne L y z) -
          (φ y (lam x z) + φ y (dTrivialOne L x z)) +
          (φ z (lam x y) + φ z (dTrivialOne L x y)) +
          (⁅x, mu y z⁆ + ⁅x, ePhiOne φ L y z⁆ + ⁅x, dModOne M y z⁆ -
            (⁅y, mu x z⁆ + ⁅y, ePhiOne φ L x z⁆ + ⁅y, dModOne M x z⁆) +
            (⁅z, mu x y⁆ + ⁅z, ePhiOne φ L x y⁆ + ⁅z, dModOne M x y⁆) +
            (mu x ⁅y, z⁆ + ePhiOne φ L x ⁅y, z⁆ + dModOne M x ⁅y, z⁆) +
            (mu y ⁅z, x⁆ + ePhiOne φ L y ⁅z, x⁆ + dModOne M y ⁅z, x⁆) +
            (mu z ⁅x, y⁆ + ePhiOne φ L z ⁅x, y⁆ + dModOne M z ⁅x, y⁆))
        = (φ x (lam y z) - φ y (lam x z) + φ z (lam x y) +
            (⁅x, mu y z⁆ - ⁅y, mu x z⁆ + ⁅z, mu x y⁆ + mu x ⁅y, z⁆ + mu y ⁅z, x⁆ + mu z ⁅x, y⁆)) +
          ((φ x (dTrivialOne L y z) - φ y (dTrivialOne L x z) + φ z (dTrivialOne L x y)) +
            (⁅x, ePhiOne φ L y z⁆ - ⁅y, ePhiOne φ L x z⁆ + ⁅z, ePhiOne φ L x y⁆ +
              ePhiOne φ L x ⁅y, z⁆ + ePhiOne φ L y ⁅z, x⁆ + ePhiOne φ L z ⁅x, y⁆)) +
          (⁅x, dModOne M y z⁆ - ⁅y, dModOne M x z⁆ + ⁅z, dModOne M x y⁆ +
            dModOne M x ⁅y, z⁆ + dModOne M y ⁅z, x⁆ + dModOne M z ⁅x, y⁆) := by abel
      _ = 0 := by rw [h1, h2, h3, neg_add_cancel, zero_add, add_zero]

/-- **Proposition 1.2 (`criterio cohomologico`)**: If `(λ', μ') = (λ + d_a(L), μ + e_φ(L) + d_ρ(M))`
is cohomologous to `(λ, μ)`, then `Ψ(x + u + α) = x + (u - L x) + (α - M x)` is a Lie algebra
isomorphism `H(λ, μ, φ, ρ) ≃ₗ[R] H(λ', μ', φ, ρ)` restricting to the identity on `A` and `I`. -/
def cohomologous_lieEquiv {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam lam' : H →ₗ[R] H →ₗ[R] A} {mu mu' : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) (hcoc' : IsExtCocycle φ lam' mu')
    (L : H →ₗ[R] A) (M : H →ₗ[R] I)
    (hlam_eq : lam' = lam + dTrivialOne L)
    (hmu_eq : mu' = mu + ePhiOne φ L + dModOne M) :
    AbelianExtLieAlgebra hcoc ≃ₗ⁅R⁆ AbelianExtLieAlgebra hcoc' where
  toFun p := ⟨⟨p.toExt.h, p.toExt.a - L p.toExt.h, p.toExt.i - M p.toExt.h⟩⟩
  invFun p := ⟨⟨p.toExt.h, p.toExt.a + L p.toExt.h, p.toExt.i + M p.toExt.h⟩⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    apply AbelianExtLieAlgebra.ext
    ext <;> simp [map_add] <;> abel
  map_smul' r p := by
    apply AbelianExtLieAlgebra.ext
    ext <;> simp [map_smul, smul_sub]
  map_lie' {p q} := by
    apply AbelianExtLieAlgebra.ext
    ext
    · rfl
    · simp [hlam_eq, sub_eq_add_neg]
    · simp only [AbelianExtLieAlgebra.bracket_toExt, extBracket_i, extBracket_h,
        hmu_eq, LinearMap.add_apply, ePhiOne_apply, dModOne_apply, map_sub, lie_sub]
      abel

@[simp]
theorem cohomologous_lieEquiv_apply {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam lam' : H →ₗ[R] H →ₗ[R] A} {mu mu' : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) (hcoc' : IsExtCocycle φ lam' mu')
    (L : H →ₗ[R] A) (M : H →ₗ[R] I)
    (hlam_eq : lam' = lam + dTrivialOne L) (hmu_eq : mu' = mu + ePhiOne φ L + dModOne M)
    (p : AbelianExtLieAlgebra hcoc) :
    (cohomologous_lieEquiv hcoc hcoc' L M hlam_eq hmu_eq p).toExt =
      ⟨p.toExt.h, p.toExt.a - L p.toExt.h, p.toExt.i - M p.toExt.h⟩ := rfl

theorem cohomologous_lieEquiv_apply_a {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam lam' : H →ₗ[R] H →ₗ[R] A} {mu mu' : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) (hcoc' : IsExtCocycle φ lam' mu')
    (L : H →ₗ[R] A) (M : H →ₗ[R] I)
    (hlam_eq : lam' = lam + dTrivialOne L) (hmu_eq : mu' = mu + ePhiOne φ L + dModOne M)
    (u : A) :
    cohomologous_lieEquiv hcoc hcoc' L M hlam_eq hmu_eq ⟨⟨0, u, 0⟩⟩ = ⟨⟨0, u, 0⟩⟩ := by
  apply AbelianExtLieAlgebra.ext
  ext <;> simp

theorem cohomologous_lieEquiv_apply_i {φ : H →ₗ[R] (A →ₗ[R] I)}
    {lam lam' : H →ₗ[R] H →ₗ[R] A} {mu mu' : H →ₗ[R] H →ₗ[R] I}
    (hcoc : IsExtCocycle φ lam mu) (hcoc' : IsExtCocycle φ lam' mu')
    (L : H →ₗ[R] A) (M : H →ₗ[R] I)
    (hlam_eq : lam' = lam + dTrivialOne L) (hmu_eq : mu' = mu + ePhiOne φ L + dModOne M)
    (α : I) :
    cohomologous_lieEquiv hcoc hcoc' L M hlam_eq hmu_eq ⟨⟨0, 0, α⟩⟩ = ⟨⟨0, 0, α⟩⟩ := by
  apply AbelianExtLieAlgebra.ext
  ext <;> simp

end CocyclesAndBracket

end Papers.arxiv_2409_09017
