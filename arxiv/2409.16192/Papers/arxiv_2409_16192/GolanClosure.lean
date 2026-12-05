module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On semisubtractive ideals
   of semirings", arXiv:2409.16192 (v1), https://arxiv.org/abs/2409.16192. Original paper
   copyright (c) 2024 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16192.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# Homomorphisms and Golan Closures of Semisubtractive Ideals

This module formalizes the second half of Section 2.1 (`SSI.tex:196–263`, Proposition 2.6 and
Proposition 2.7) of Amartya Goswami, "On semisubtractive ideals of semirings"
(`arXiv:2409.16192v1`), under standard Lean axioms.

We study contractions, kernels, and surjective homomorphic images of semisubtractive ideals along
semiring homomorphisms (`Proposition 2.6`), followed by the Golan closure operator
`golanClosure` (`c_G` in the source) assigning to each ideal `I` of `S` the smallest
semisubtractive ideal containing `I` (`Proposition 2.7`).

## Main declarations

- `Papers.arxiv_2409_16192.SemisubtractiveIdeal.comap`,
  `Papers.arxiv_2409_16192.kerSemisubtractiveIdeal`: contraction and kernel constructions for
  semiring homomorphisms (`SSI.tex:197–208`).
- `Papers.arxiv_2409_16192.exists_surjective_map_not_isSemisubtractive`,
  `Papers.arxiv_2409_16192.isSemisubtractive_map_iff_of_surjective`,
  `Papers.arxiv_2409_16192.IsSemisubtractive.map_of_surjective_of_mem_addInvSet`,
  `Papers.arxiv_2409_16192.IsSemisubtractive.map_of_surjective_of_addInvSet_eq_univ`:
  counterexample, exact kernel-lifting criterion, and sufficient additive-inverse repairs for
  surjective homomorphic images (`SSI.tex:211–218`).
- `Papers.arxiv_2409_16192.golanClosure`,
  `Papers.arxiv_2409_16192.golanClosureSemisubtractive`: the Golan closure `c_G(I)` of an ideal
  (`SSI.tex:223–258`).
- `Papers.arxiv_2409_16192.golanClosure_iInf_le`,
  `Papers.arxiv_2409_16192.exists_golanClosure_inf_lt`,
  `Papers.arxiv_2409_16192.golanClosure_iInf_of_isSemisubtractive`: general inclusion,
  binary-intersection counterexample, and repaired equality for Golan closures of intersections
  (`SSI.tex:250`).

## Source correspondence

- Proposition 2.6 (`\label{cep}`, `SSI.tex:199–218`): `IsSemisubtractive.comap`,
  `SemisubtractiveIdeal.comap`, `isSemisubtractive_ker`, `kerSemisubtractiveIdeal`,
  `comap_inf_eq`, `SemisubtractiveIdeal.comap_inf`, `comap_mul_le`, `comap_colon_le`,
  `mem_map_iff_of_surjective`, `exists_surjective_map_not_isSemisubtractive`,
  `isSemisubtractive_map_iff_of_surjective`,
  `IsSemisubtractive.map_of_surjective_of_mem_addInvSet`,
  `IsSemisubtractive.map_of_surjective_of_addInvSet_eq_univ`.
- Proposition 2.7 (`\label{lclk}`, `SSI.tex:231–263`): `isSemisubtractive_golanClosure`,
  `le_golanClosure`, `golanClosure_minimal`, `golanClosure_bot`, `golanClosure_top`,
  `golanClosure_idem`, `golanClosure_mono`, `golanClosure_union_subset_golanClosure_span`,
  `golanClosure_iInf_le`, `exists_golanClosure_inf_lt`, `golanClosure_iInf_of_isSemisubtractive`,
  `isSemisubtractive_iff_golanClosure_eq`, `golanClosure_sup_eq`, `golanClosure_add_eq`,
  `golanClosure_le_radical`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Proposition 2.6: Semiring homomorphisms, contractions, kernels, and images -/

/-- The contraction `Ideal.comap φ B` of a semisubtractive ideal `B` along a semiring homomorphism
`φ : S →+* S'` is semisubtractive (`SSI.tex:205`, Proposition 2.6(1)). -/
theorem IsSemisubtractive.comap {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') {B : Ideal S'} (hB : IsSemisubtractive B) :
    IsSemisubtractive (Ideal.comap φ B) := by
  intro x y hxy hx
  rw [Ideal.mem_comap] at hx ⊢
  have hφxy : φ x + φ y = 0 := by rw [← map_add, hxy, map_zero]
  exact hB hφxy hx

/-- Bundled contraction `φ⁻¹(B)` of a `SemisubtractiveIdeal S'` along `φ : S →+* S'`. -/
def SemisubtractiveIdeal.comap {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B : SemisubtractiveIdeal S') : SemisubtractiveIdeal S :=
  ⟨Ideal.comap φ B.toIdeal, by exact B.isSemisubtractive.comap φ⟩

/-- Underlying ideal of `SemisubtractiveIdeal.comap φ B`. -/
@[simp]
theorem toIdeal_comap {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B : SemisubtractiveIdeal S') :
    (SemisubtractiveIdeal.comap φ B).toIdeal = Ideal.comap φ B.toIdeal :=
  rfl

/-- Membership in `SemisubtractiveIdeal.comap φ B` holds if and only if `φ x ∈ B`. -/
@[simp]
theorem mem_comap {S S' : Type*} [CommSemiring S] [CommSemiring S']
    {φ : S →+* S'} {B : SemisubtractiveIdeal S'} {x : S} :
    x ∈ SemisubtractiveIdeal.comap φ B ↔ φ x ∈ B :=
  Iff.rfl

/-- The kernel `RingHom.ker φ` of a semiring homomorphism `φ : S →+* S'` is a semisubtractive ideal
of `S` (`SSI.tex:207`, Proposition 2.6(2)). -/
theorem isSemisubtractive_ker {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') : IsSemisubtractive (RingHom.ker φ) := by
  rw [RingHom.ker_eq_comap_bot]
  exact isSemisubtractive_bot.comap φ

/-- The kernel of `φ : S →+* S'` as a bundled `SemisubtractiveIdeal S`. -/
def kerSemisubtractiveIdeal {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') : SemisubtractiveIdeal S :=
  ⟨RingHom.ker φ, by exact isSemisubtractive_ker φ⟩

/-- Underlying ideal of `kerSemisubtractiveIdeal φ`. -/
@[simp]
theorem toIdeal_kerSemisubtractiveIdeal {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') : (kerSemisubtractiveIdeal φ).toIdeal = RingHom.ker φ :=
  rfl

/-- Contraction along a semiring homomorphism commutes with binary intersection of ideals
(`SSI.tex:209`, Proposition 2.6(3)). -/
theorem comap_inf_eq {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B₁ B₂ : Ideal S') :
    Ideal.comap φ (B₁ ⊓ B₂) = Ideal.comap φ B₁ ⊓ Ideal.comap φ B₂ := by
  ext x
  simp

/-- Bundled contraction commutes with binary intersection in `SemisubtractiveIdeal`
(`SSI.tex:209`, Proposition 2.6(3)). -/
@[simp]
theorem SemisubtractiveIdeal.comap_inf {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B₁ B₂ : SemisubtractiveIdeal S') :
    SemisubtractiveIdeal.comap φ (B₁ ⊓ B₂) =
      SemisubtractiveIdeal.comap φ B₁ ⊓ SemisubtractiveIdeal.comap φ B₂ := by
  ext x
  simp

/-- The product of contracted ideals is contained in the contraction of the product ideal
(`SSI.tex:209`, Proposition 2.6(3)). -/
theorem comap_mul_le {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B₁ B₂ : Ideal S') :
    Ideal.comap φ B₁ * Ideal.comap φ B₂ ≤ Ideal.comap φ (B₁ * B₂) :=
  Ideal.le_comap_mul φ

/-- The contraction of a colon ideal `(B₁ : B₂)` is contained in `(φ⁻¹(B₁) : φ⁻¹(B₂))`
(`SSI.tex:209`, Proposition 2.6(3)). -/
theorem comap_colon_le {S S' : Type*} [CommSemiring S] [CommSemiring S']
    (φ : S →+* S') (B₁ B₂ : Ideal S') :
    Ideal.comap φ (B₁.colon (B₂ : Set S')) ≤
      (Ideal.comap φ B₁).colon (Ideal.comap φ B₂ : Set S) := by
  intro x hx
  rw [Ideal.mem_comap, Submodule.mem_colon] at hx
  rw [Submodule.mem_colon]
  intro y hy
  rw [SetLike.mem_coe, Ideal.mem_comap] at hy
  rw [smul_eq_mul, Ideal.mem_comap, map_mul]
  exact hx (φ y) hy

/-- When `φ : S →+* S'` is surjective, `Ideal.map φ A` has underlying set `φ '' A`: an element `y`
lies in `Ideal.map φ A` if and only if `y = φ x` for some `x ∈ A`. -/
theorem mem_map_iff_of_surjective {S S' : Type*} [CommSemiring S] [CommSemiring S']
    {φ : S →+* S'} (hφ : Function.Surjective φ) {A : Ideal S} {y : S'} :
    y ∈ Ideal.map φ A ↔ ∃ x ∈ A, φ x = y := by
  constructor
  · intro hy
    rw [Ideal.map] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · exact ⟨0, A.zero_mem, map_zero φ⟩
    · rintro _ _ _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
      exact ⟨x₁ + x₂, A.add_mem hx₁ hx₂, map_add φ x₁ x₂⟩
    · rintro r' _ _ ⟨x, hx, rfl⟩
      obtain ⟨r, rfl⟩ := hφ r'
      exact ⟨r * x, A.mul_mem_left r hx, by rw [map_mul]; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact Ideal.mem_map_of_mem φ hx

/-- Auxiliary dual-number semiring `{(c₀, d) ∈ ℕ × ℤ}` with `(c₀, d) * (c₀', d') =
(c₀ c₀', c₀ d' + d c₀')`, isomorphic to the subsemiring of `ℤ[z]/(z^2)` with `0 ≤ c₀`. -/
@[ext]
private structure DualNatInt where
  c0 : ℕ
  d : ℤ
  deriving DecidableEq

private instance : Zero DualNatInt := ⟨⟨0, 0⟩⟩
private instance : One DualNatInt := ⟨⟨1, 0⟩⟩
private instance : Add DualNatInt := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.d + y.d⟩⟩
private instance : Mul DualNatInt :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, (x.c0 : ℤ) * y.d + x.d * (y.c0 : ℤ)⟩⟩

@[simp] private theorem dni_zero_c0 : (0 : DualNatInt).c0 = 0 := rfl
@[simp] private theorem dni_zero_d : (0 : DualNatInt).d = 0 := rfl
@[simp] private theorem dni_one_c0 : (1 : DualNatInt).c0 = 1 := rfl
@[simp] private theorem dni_one_d : (1 : DualNatInt).d = 0 := rfl
@[simp] private theorem dni_add_c0 (x y : DualNatInt) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem dni_add_d (x y : DualNatInt) : (x + y).d = x.d + y.d := rfl
@[simp] private theorem dni_mul_c0 (x y : DualNatInt) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem dni_mul_d (x y : DualNatInt) :
    (x * y).d = (x.c0 : ℤ) * y.d + x.d * (y.c0 : ℤ) := rfl

private instance : CommSemiring DualNatInt where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial DualNatInt :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg DualNatInt.c0 h⟩⟩

/-- Auxiliary semiring `ℕ[u, v]/(u^2, u v, v^2)` represented on `ℕ × ℕ × ℕ`. -/
@[ext]
private structure DualNatPair where
  c0 : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

private instance : Zero DualNatPair := ⟨⟨0, 0, 0⟩⟩
private instance : One DualNatPair := ⟨⟨1, 0, 0⟩⟩
private instance : Add DualNatPair := ⟨fun x y ↦ ⟨x.c0 + y.c0, x.a + y.a, x.b + y.b⟩⟩
private instance : Mul DualNatPair :=
  ⟨fun x y ↦ ⟨x.c0 * y.c0, x.c0 * y.a + x.a * y.c0, x.c0 * y.b + x.b * y.c0⟩⟩

@[simp] private theorem dnp_zero_c0 : (0 : DualNatPair).c0 = 0 := rfl
@[simp] private theorem dnp_zero_a : (0 : DualNatPair).a = 0 := rfl
@[simp] private theorem dnp_zero_b : (0 : DualNatPair).b = 0 := rfl
@[simp] private theorem dnp_one_c0 : (1 : DualNatPair).c0 = 1 := rfl
@[simp] private theorem dnp_one_a : (1 : DualNatPair).a = 0 := rfl
@[simp] private theorem dnp_one_b : (1 : DualNatPair).b = 0 := rfl
@[simp] private theorem dnp_add_c0 (x y : DualNatPair) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] private theorem dnp_add_a (x y : DualNatPair) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem dnp_add_b (x y : DualNatPair) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem dnp_mul_c0 (x y : DualNatPair) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] private theorem dnp_mul_a (x y : DualNatPair) :
    (x * y).a = x.c0 * y.a + x.a * y.c0 := rfl
@[simp] private theorem dnp_mul_b (x y : DualNatPair) :
    (x * y).b = x.c0 * y.b + x.b * y.c0 := rfl

private instance : CommSemiring DualNatPair where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

private instance : Nontrivial DualNatPair :=
  ⟨⟨0, 1, fun h ↦ by simpa using congrArg DualNatPair.c0 h⟩⟩

/-- Counterexample showing that the image of a semisubtractive ideal under a surjective semiring
homomorphism need not be semisubtractive (`SSI.tex:211–218`, Proposition 2.6(4)), even though
`Ideal.map φ A` equals `φ '' A` setwise. -/
theorem exists_surjective_map_not_isSemisubtractive :
    ∃ (S S' : Type) (_ : CommSemiring S) (_ : Nontrivial S)
      (_ : CommSemiring S') (_ : Nontrivial S') (φ : S →+* S') (A : Ideal S),
      Function.Surjective φ ∧ IsSemisubtractive A ∧
        (Ideal.map φ A : Set S') = φ '' (A : Set S) ∧ ¬ IsSemisubtractive (Ideal.map φ A) := by
  let φ : DualNatPair →+* DualNatInt :=
    { toFun := fun x ↦ ⟨x.c0, (x.a : ℤ) - (x.b : ℤ)⟩
      map_one' := by ext <;> simp
      map_mul' := fun _ _ ↦ by ext <;> simp; ring
      map_zero' := by ext <;> simp
      map_add' := fun _ _ ↦ by ext <;> simp; ring }
  have hsurj : Function.Surjective φ := fun y ↦
    ⟨⟨y.c0, y.d.toNat, (-y.d).toNat⟩, by ext <;> dsimp [φ]; omega⟩
  let A : Ideal DualNatPair :=
    { carrier := {x | x.c0 = 0 ∧ x.b = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {x y} ⟨h1, h2⟩ ⟨g1, g2⟩ ↦
        ⟨by change x.c0 + y.c0 = 0; omega, by change x.b + y.b = 0; omega⟩
      smul_mem' := fun r x ⟨h1, h2⟩ ↦
        ⟨by change r.c0 * x.c0 = 0; simp [h1],
          by change r.c0 * x.b + r.b * x.c0 = 0; simp [h1, h2]⟩ }
  have hA : IsSemisubtractive A := fun x y hxy _ ↦ by
    have hc0 : x.c0 + y.c0 = 0 := congrArg DualNatPair.c0 hxy
    have hb : x.b + y.b = 0 := congrArg DualNatPair.b hxy
    exact ⟨by omega, by omega⟩
  have hset : (Ideal.map φ A : Set DualNatInt) = φ '' (A : Set DualNatPair) :=
    Set.ext fun _ ↦ mem_map_iff_of_surjective hsurj
  refine ⟨DualNatPair, DualNatInt, inferInstance, inferInstance, inferInstance, inferInstance,
    φ, A, hsurj, hA, hset, fun hmap ↦ ?_⟩
  have hy : (⟨0, 1⟩ : DualNatInt) ∈ Ideal.map φ A :=
    (mem_map_iff_of_surjective hsurj).mpr ⟨⟨0, 1, 0⟩, ⟨rfl, rfl⟩, rfl⟩
  have hsum : (⟨0, 1⟩ : DualNatInt) + ⟨0, -1⟩ = 0 := by decide
  obtain ⟨x, ⟨_, hxb⟩, hφx⟩ := (mem_map_iff_of_surjective hsurj).mp (hmap hsum hy)
  have hd : (x.a : ℤ) - (x.b : ℤ) = -1 := congrArg DualNatInt.d hφx
  rw [hxb] at hd
  omega

/-- Exact criterion for semisubtractivity of a surjective homomorphic image (`SSI.tex:211–218`):
for a surjective homomorphism `φ : S →+* S'` and an ideal `A` of `S`, `Ideal.map φ A` is
semisubtractive if and only if every `x ∈ A` with `φ x ∈ addInvSet S'` admits `x' ∈ A` such that
`x + x' ∈ RingHom.ker φ`. -/
theorem isSemisubtractive_map_iff_of_surjective {S S' : Type*}
    [CommSemiring S] [CommSemiring S'] {φ : S →+* S'} (hφ : Function.Surjective φ)
    (A : Ideal S) :
    IsSemisubtractive (Ideal.map φ A) ↔
      ∀ x ∈ A, φ x ∈ addInvSet S' → ∃ x' ∈ A, x + x' ∈ RingHom.ker φ := by
  constructor
  · intro hmap x hxA ⟨z, hyz⟩
    have hz : z ∈ Ideal.map φ A := hmap hyz (Ideal.mem_map_of_mem φ hxA)
    obtain ⟨x', hx'A, rfl⟩ := (mem_map_iff_of_surjective hφ).mp hz
    refine ⟨x', hx'A, ?_⟩
    rw [RingHom.mem_ker, map_add]
    exact hyz
  · intro hlift y z hyz hy
    obtain ⟨x, hxA, rfl⟩ := (mem_map_iff_of_surjective hφ).mp hy
    obtain ⟨x', hx'A, hker⟩ := hlift x hxA ⟨z, hyz⟩
    rw [RingHom.mem_ker, map_add] at hker
    rw [← add_inv_unique hker hyz]
    exact Ideal.mem_map_of_mem φ hx'A

/-- Repaired surjective-image theorem (`SSI.tex:211–218`, Proposition 2.6(4)): if `φ : S →+* S'`
is surjective, `A` is a semisubtractive ideal of `S`, and every `x ∈ A` with `φ x ∈ addInvSet S'`
satisfies `x ∈ addInvSet S`, then `Ideal.map φ A` is semisubtractive. -/
theorem IsSemisubtractive.map_of_surjective_of_mem_addInvSet {S S' : Type*}
    [CommSemiring S] [CommSemiring S'] {φ : S →+* S'} (hφ : Function.Surjective φ)
    {A : Ideal S} (hA : IsSemisubtractive A)
    (hV : ∀ x ∈ A, φ x ∈ addInvSet S' → x ∈ addInvSet S) :
    IsSemisubtractive (Ideal.map φ A) := by
  rw [isSemisubtractive_map_iff_of_surjective hφ A]
  intro x hxA hφx
  have hxV : x ∈ addInvSet S := hV x hxA hφx
  refine ⟨addInv hxV, hA (add_addInv hxV) hxA, ?_⟩
  rw [RingHom.mem_ker, add_addInv hxV, map_zero]

/-- When `φ : S →+* S'` is surjective and `addInvSet S' = Set.univ`, the image `φ '' A` of an ideal
`A` of `S` coincides with `Ideal.map φ A` and is semisubtractive in `S'`. -/
theorem IsSemisubtractive.map_of_surjective_of_addInvSet_eq_univ {S S' : Type*}
    [CommSemiring S] [CommSemiring S'] {φ : S →+* S'} (hφ : Function.Surjective φ)
    (A : Ideal S) (hV : addInvSet S' = Set.univ) :
    (Ideal.map φ A : Set S') = φ '' (A : Set S) ∧ IsSemisubtractive (Ideal.map φ A) :=
  ⟨Set.ext fun _ ↦ mem_map_iff_of_surjective hφ,
    isSemisubtractive_of_addInvSet_eq_univ hV (Ideal.map φ A)⟩

/-! ### Proposition 2.7: The Golan closure operator `c_G` -/

/-- The *Golan closure* `c_G(I)` of an ideal `I` of a commutative semiring `S`, defined as the
infimum of all semisubtractive ideals of `S` containing `I` (`SSI.tex:223–227`). -/
def golanClosure {S : Type*} [CommSemiring S] (I : Ideal S) : Ideal S :=
  sInf {J : Ideal S | IsSemisubtractive J ∧ I ≤ J}

/-- Definitional expansion of `golanClosure I`. -/
theorem golanClosure_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    golanClosure I = sInf {J : Ideal S | IsSemisubtractive J ∧ I ≤ J} :=
  rfl

/-- For every ideal `I` of `S`, its Golan closure `golanClosure I` is semisubtractive
(`SSI.tex:235`, Proposition 2.7(1)). -/
theorem isSemisubtractive_golanClosure {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsSemisubtractive (golanClosure I) :=
  isSemisubtractive_sInf fun _ hJ ↦ hJ.1

/-- The Golan closure of `I` bundled as an element of `SemisubtractiveIdeal S`. -/
def golanClosureSemisubtractive {S : Type*} [CommSemiring S] (I : Ideal S) :
    SemisubtractiveIdeal S :=
  ⟨golanClosure I, by exact isSemisubtractive_golanClosure I⟩

/-- Underlying ideal of `golanClosureSemisubtractive I`. -/
@[simp]
theorem toIdeal_golanClosureSemisubtractive {S : Type*} [CommSemiring S] (I : Ideal S) :
    (golanClosureSemisubtractive I).toIdeal = golanClosure I :=
  rfl

/-- Every ideal `I` is contained in its Golan closure `golanClosure I`
(`SSI.tex:235`, Proposition 2.7(1)). -/
theorem le_golanClosure {S : Type*} [CommSemiring S] (I : Ideal S) :
    I ≤ golanClosure I :=
  le_sInf fun _ hJ ↦ hJ.2

/-- `golanClosure I` is the smallest semisubtractive ideal containing `I`
(`SSI.tex:235`, Proposition 2.7(1)). -/
theorem golanClosure_minimal {S : Type*} [CommSemiring S] {I J : Ideal S}
    (hIJ : I ≤ J) (hJ : IsSemisubtractive J) : golanClosure I ≤ J :=
  sInf_le ⟨hJ, hIJ⟩

/-- An ideal `I` is semisubtractive only if `golanClosure I = I`. -/
theorem IsSemisubtractive.golanClosure_eq {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsSemisubtractive I) : golanClosure I = I :=
  le_antisymm (golanClosure_minimal le_rfl hI) (le_golanClosure I)

/-- An ideal `I` is semisubtractive if and only if it equals its Golan closure `golanClosure I`
(`SSI.tex:252`, Proposition 2.7(8)). -/
theorem isSemisubtractive_iff_golanClosure_eq {S : Type*} [CommSemiring S] {I : Ideal S} :
    IsSemisubtractive I ↔ golanClosure I = I :=
  ⟨IsSemisubtractive.golanClosure_eq, fun h ↦ h ▸ isSemisubtractive_golanClosure I⟩

/-- The Golan closure of the zero ideal `⊥` is `⊥` (`SSI.tex:238`, Proposition 2.7(2)). -/
@[simp]
theorem golanClosure_bot {S : Type*} [CommSemiring S] :
    golanClosure (⊥ : Ideal S) = ⊥ :=
  isSemisubtractive_bot.golanClosure_eq

/-- The Golan closure of the unit ideal `⊤` is `⊤` (`SSI.tex:241`, Proposition 2.7(3)). -/
@[simp]
theorem golanClosure_top {S : Type*} [CommSemiring S] :
    golanClosure (⊤ : Ideal S) = ⊤ :=
  isSemisubtractive_top.golanClosure_eq

/-- The Golan closure operator is idempotent (`SSI.tex:243`, Proposition 2.7(4)). -/
@[simp]
theorem golanClosure_idem {S : Type*} [CommSemiring S] (I : Ideal S) :
    golanClosure (golanClosure I) = golanClosure I :=
  (isSemisubtractive_golanClosure I).golanClosure_eq

/-- The Golan closure operator is monotone (`SSI.tex:245`, Proposition 2.7(5)). -/
theorem golanClosure_mono {S : Type*} [CommSemiring S] {I J : Ideal S} (h : I ≤ J) :
    golanClosure I ≤ golanClosure J :=
  golanClosure_minimal (h.trans (le_golanClosure J)) (isSemisubtractive_golanClosure J)

/-- The union of `golanClosure I` and `golanClosure J` is contained in the Golan closure of the
ideal generated by `I ∪ J` (`SSI.tex:248`, Proposition 2.7(6)). -/
theorem golanClosure_union_subset_golanClosure_span {S : Type*} [CommSemiring S]
    (I J : Ideal S) :
    (golanClosure I : Set S) ∪ (golanClosure J : Set S) ⊆
      (golanClosure (Ideal.span ((I : Set S) ∪ (J : Set S))) : Set S) := by
  have hI : I ≤ Ideal.span ((I : Set S) ∪ (J : Set S)) :=
    Set.subset_union_left.trans Ideal.subset_span
  have hJ : J ≤ Ideal.span ((I : Set S) ∪ (J : Set S)) :=
    Set.subset_union_right.trans Ideal.subset_span
  exact Set.union_subset (golanClosure_mono hI) (golanClosure_mono hJ)

/-- The Golan closure of an indexed intersection of ideals is contained in the intersection of
their Golan closures (`SSI.tex:250`, Proposition 2.7(7)). -/
theorem golanClosure_iInf_le {S : Type*} [CommSemiring S] {ι : Sort*} (f : ι → Ideal S) :
    golanClosure (⨅ i, f i) ≤ ⨅ i, golanClosure (f i) :=
  le_iInf fun i ↦ golanClosure_mono (iInf_le f i)

/-- Counterexample showing that `golanClosure (I₁ ⊓ I₂)` can be strictly smaller than
`golanClosure I₁ ⊓ golanClosure I₂` (`SSI.tex:250`, Proposition 2.7(7)): on `DualNatInt`,
`I₁ = {(0, d) | 0 ≤ d}` and `I₂ = {(0, d) | d ≤ 0}` satisfy `I₁ ⊓ I₂ = ⊥` while both Golan
closures equal `{(0, d) | d ∈ ℤ}`. -/
theorem exists_golanClosure_inf_lt :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S) (I₁ I₂ : Ideal S),
      golanClosure (I₁ ⊓ I₂) < golanClosure I₁ ⊓ golanClosure I₂ := by
  let I₁ : Ideal DualNatInt :=
    { carrier := {x | x.c0 = 0 ∧ 0 ≤ x.d}
      zero_mem' := ⟨rfl, le_rfl⟩
      add_mem' := fun {x y} ⟨h1, h2⟩ ⟨g1, g2⟩ ↦
        ⟨by change x.c0 + y.c0 = 0; omega, add_nonneg h2 g2⟩
      smul_mem' := fun r x ⟨h1, h2⟩ ↦
        ⟨by change (r * x).c0 = 0; simp [h1],
          by change 0 ≤ (r * x).d; simp [h1, mul_nonneg (Nat.cast_nonneg r.c0) h2]⟩ }
  let I₂ : Ideal DualNatInt :=
    { carrier := {x | x.c0 = 0 ∧ x.d ≤ 0}
      zero_mem' := ⟨rfl, le_rfl⟩
      add_mem' := fun {x y} ⟨h1, h2⟩ ⟨g1, g2⟩ ↦
        ⟨by change x.c0 + y.c0 = 0; omega, add_nonpos h2 g2⟩
      smul_mem' := fun r x ⟨h1, h2⟩ ↦
        ⟨by change (r * x).c0 = 0; simp [h1], by
          change (r * x).d ≤ 0
          simpa [h1] using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r.c0) h2⟩ }
  have hinf_bot : I₁ ⊓ I₂ = ⊥ := by
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨hc0, hd1⟩, ⟨_, hd2⟩⟩
      ext
      · exact hc0
      · change x.d = 0
        omega
    · rintro rfl
      exact ⟨⟨rfl, le_rfl⟩, ⟨rfl, le_rfl⟩⟩
  refine ⟨DualNatInt, inferInstance, inferInstance, I₁, I₂, ?_⟩
  rw [hinf_bot, golanClosure_bot, bot_lt_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]
  push Not
  refine ⟨⟨0, 1⟩, ⟨le_golanClosure I₁ ⟨rfl, by decide⟩, ?_⟩,
    fun h ↦ by simpa using congrArg DualNatInt.d h⟩
  have hm1 : (⟨0, -1⟩ : DualNatInt) ∈ golanClosure I₂ := le_golanClosure I₂ ⟨rfl, by decide⟩
  have hsum : (⟨0, -1⟩ : DualNatInt) + ⟨0, 1⟩ = 0 := by ext <;> simp
  exact isSemisubtractive_golanClosure I₂ hsum hm1

/-- Repaired intersection identity (`SSI.tex:250`, Proposition 2.7(7)): for any family of
semisubtractive ideals `f i`, the Golan closure commutes with `⨅ i, f i`. -/
theorem golanClosure_iInf_of_isSemisubtractive {S : Type*} [CommSemiring S] {ι : Sort*}
    (f : ι → Ideal S) (hf : ∀ i, IsSemisubtractive (f i)) :
    golanClosure (⨅ i, f i) = ⨅ i, golanClosure (f i) := by
  rw [(isSemisubtractive_iInf hf).golanClosure_eq]
  simp_rw [(hf _).golanClosure_eq]

/-- The Golan closure distributes over binary suprema of ideals:
`golanClosure (I ⊔ J) = golanClosure I ⊔ golanClosure J`. -/
theorem golanClosure_sup_eq {S : Type*} [CommSemiring S] (I J : Ideal S) :
    golanClosure (I ⊔ J) = golanClosure I ⊔ golanClosure J := by
  refine le_antisymm ?_ (sup_le (golanClosure_mono le_sup_left) (golanClosure_mono le_sup_right))
  exact golanClosure_minimal (sup_le_sup (le_golanClosure I) (le_golanClosure J))
    ((isSemisubtractive_golanClosure I).sup (isSemisubtractive_golanClosure J))

/-- Golan closure identity for ideal sums (`SSI.tex:254`, Proposition 2.7(9)):
`golanClosure (I + J) = golanClosure (golanClosure I + golanClosure J)`. -/
theorem golanClosure_add_eq {S : Type*} [CommSemiring S] (I J : Ideal S) :
    golanClosure (I + J) = golanClosure (golanClosure I + golanClosure J) := by
  simp only [Submodule.add_eq_sup]
  rw [golanClosure_sup_eq,
    ((isSemisubtractive_golanClosure I).sup (isSemisubtractive_golanClosure J)).golanClosure_eq]

/-- For every ideal `I` of a commutative semiring `S`, its Golan closure is contained in its
radical `I.radical` (`SSI.tex:256`, Proposition 2.7(10)). -/
theorem golanClosure_le_radical {S : Type*} [CommSemiring S] (I : Ideal S) :
    golanClosure I ≤ I.radical :=
  golanClosure_minimal I.le_radical (isSemisubtractive_radical I)

end Papers.arxiv_2409_16192
