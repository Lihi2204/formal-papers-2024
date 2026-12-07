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
import Papers.arxiv_2409_00390.Basic

/-!
# Representations and Coadjoint Duality for Nearly Associative Algebras

Formalization of Section 3 (Part 1: Semidirect product, adjoint & coadjoint representations) of
E. Barreiro, S. Benayadi, and C. Rizzo, *Bialgebra theory for nearly associative algebras and
$LR$-algebras: Equivalence, characterization, and $LR$-Yang-Baxter equation* (`arXiv:2409.00390v2`),
under standard Lean axioms. See `QuadraticBimodules.lean` for Section 3 (Part 2: bimodule
morphisms and self-duality characterization of quadratic algebras).

## Main declarations

- **Semidirect product & representations**: `Semidirect`, `Semidirect.toSemidirect`,
  `Semidirect.ofSemidirect`, `Semidirect.linearEquiv`, `isNearlyAssociative_semidirect_iff`,
  `isNearlyAssociative_semidirect_iff_isRepresentation`, `isRepresentation_adjoint`,
  `isNearlyAssociative_semidirect_adjoint`.
- **Dual maps & coadjoint representation**: `sixDimNearlyAssoc_not_isRepresentation_coadjoint`,
  `lie_unswapped_dual_jacobi_iff_two_nilpotent`, `isRepresentation_coadjoint_iff`,
  `coadjoint_condition_tfae`, `coadjoint_representation_tfae`,
  `isRepresentation_coadjoint_iff_isLRAlgebra`, `isRepresentation_coadjoint_iff_isNALAlgebra`,
  `isNearlyAssociative_semidirect_coadjoint`, `isRepresentation_coadjoint_of_quadratic`.

## Source correspondence

`main.tex` (Section 3, lines `620–856`):
- `def: representation` (`627`), `defi` (`647`): `Semidirect`, `IsRepresentation` (in `Defs.lean`).
- `pro:representation` (`654`): `isNearlyAssociative_semidirect_iff`,
  `isNearlyAssociative_semidirect_iff_isRepresentation`.
- `pro` (`708`): `isRepresentation_adjoint`, `isNearlyAssociative_semidirect_adjoint`.
- `eq: def dual maps` (`725`), `rmk` (`734, 739`): `dualLeftMap`, `dualRightMap` (in `Defs.lean`),
  `sixDimNearlyAssoc_not_isRepresentation_coadjoint`,
  `lie_unswapped_dual_jacobi_iff_two_nilpotent`.
- `lem:dual` (`753`), `rmk` (`800`): `isRepresentation_coadjoint_iff`, `coadjoint_condition_tfae`.
- `pro:coajoint representation` (`815`), `rmk` (`837`), `cor` (`847`):
  `coadjoint_representation_tfae`, `isRepresentation_coadjoint_iff_isLRAlgebra`,
  `isRepresentation_coadjoint_iff_isNALAlgebra`, `isNearlyAssociative_semidirect_coadjoint`,
  `isRepresentation_coadjoint_of_quadratic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_00390

open NearlyAssociative
open scoped NearlyAssociative

universe u v w

/-! ### 1. Semidirect product algebra `A ⊕ V` -/

/-- The *semidirect product* `Semidirect l r` of a nonassociative `R`-algebra `A` with an
`R`-module `V` along linear maps `l, r : A →ₗ[R] Module.End R V`, carrying multiplication
`(x, u) * (y, v) = (x * y, l x v + r y u)`. -/
@[expose] def Semidirect {R : Type u} {A : Type v} {V : Type w} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid V] [Module R V] :
    (A →ₗ[R] Module.End R V) → (A →ₗ[R] Module.End R V) → Type (max v w) :=
  fun _ _ ↦ A × V

namespace Semidirect

section Basic

variable {R A V : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
  [AddCommMonoid V] [Module R V]

/-- Canonical bijection from `A × V` to `Semidirect l r`. -/
@[expose] def toSemidirect (l r : A →ₗ[R] Module.End R V) : A × V ≃ Semidirect l r :=
  Equiv.refl _

/-- Canonical bijection from `Semidirect l r` to `A × V`. -/
@[expose] def ofSemidirect {l r : A →ₗ[R] Module.End R V} : Semidirect l r ≃ A × V :=
  Equiv.refl _

@[simp, grind =] theorem ofSemidirect_toSemidirect {l r : A →ₗ[R] Module.End R V} (p : A × V) :
    ofSemidirect (toSemidirect l r p) = p := by rfl

@[simp, grind =] theorem toSemidirect_ofSemidirect {l r : A →ₗ[R] Module.End R V}
    (p : Semidirect l r) : toSemidirect l r (ofSemidirect p) = p := by rfl

/-- Extensionality for elements of `Semidirect l r` via `ofSemidirect`. -/
@[ext] theorem ext {l r : A →ₗ[R] Module.End R V} {p q : Semidirect l r}
    (h : ofSemidirect p = ofSemidirect q) : p = q := h

/-- `Nontrivial` transfers from `A × V` to `Semidirect l r`. -/
instance instNontrivial [Nontrivial (A × V)] {l r : A →ₗ[R] Module.End R V} :
    Nontrivial (Semidirect l r) := ‹Nontrivial (A × V)›

/-- `Subsingleton` transfers to `Semidirect l r` when both `A` and `V` are subsingletons. -/
instance instSubsingleton [Subsingleton A] [Subsingleton V] {l r : A →ₗ[R] Module.End R V} :
    Subsingleton (Semidirect l r) := inferInstanceAs (Subsingleton (A × V))

/-- Default inhabited witness `(0, 0)` on `Semidirect l r`. -/
instance instInhabited {l r : A →ₗ[R] Module.End R V} : Inhabited (Semidirect l r) :=
  ⟨toSemidirect l r (0, 0)⟩

/-- Zero element on `Semidirect l r` inherited from `A × V`. -/
instance instZero {l r : A →ₗ[R] Module.End R V} : Zero (Semidirect l r) :=
  inferInstanceAs (Zero (A × V))

/-- Scalar multiplication on `Semidirect l r` inherited componentwise from `A × V`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S V] {l r : A →ₗ[R] Module.End R V} :
    SMul S (Semidirect l r) := inferInstanceAs (SMul S (A × V))

/-- Semidirect multiplication `(x, u) * (y, v) = (x * y, l x v + r y u)`. -/
instance instMul [Mul A] {l r : A →ₗ[R] Module.End R V} : Mul (Semidirect l r) :=
  ⟨fun p q ↦ toSemidirect l r ((ofSemidirect p).1 * (ofSemidirect q).1,
    l (ofSemidirect p).1 (ofSemidirect q).2 + r (ofSemidirect q).1 (ofSemidirect p).2)⟩

/-- Explicit multiplication formula in `Semidirect l r`. -/
theorem mul_def [Mul A] {l r : A →ₗ[R] Module.End R V} (p q : Semidirect l r) :
    p * q = toSemidirect l r ((ofSemidirect p).1 * (ofSemidirect q).1,
      l (ofSemidirect p).1 (ofSemidirect q).2 + r (ofSemidirect q).1 (ofSemidirect p).2) := by
  rfl

@[simp, grind =] theorem ofSemidirect_mul [Mul A] {l r : A →ₗ[R] Module.End R V}
    (p q : Semidirect l r) : ofSemidirect (p * q) = ((ofSemidirect p).1 * (ofSemidirect q).1,
      l (ofSemidirect p).1 (ofSemidirect q).2 + r (ofSemidirect q).1 (ofSemidirect p).2) := by
  rfl

@[simp, grind =] theorem toSemidirect_mul_toSemidirect [Mul A] {l r : A →ₗ[R] Module.End R V}
    (p q : A × V) : toSemidirect l r p * toSemidirect l r q =
      toSemidirect l r (p.1 * q.1, l p.1 q.2 + r q.1 p.2) := by rfl

@[simp, grind =] theorem toSemidirect_zero {l r : A →ₗ[R] Module.End R V} :
    toSemidirect l r (0 : A × V) = 0 := by rfl

@[simp, grind =] theorem ofSemidirect_zero {l r : A →ₗ[R] Module.End R V} :
    ofSemidirect (0 : Semidirect l r) = 0 := by rfl

@[simp, grind =] theorem toSemidirect_smul {S : Type*} [SMul S A] [SMul S V]
    {l r : A →ₗ[R] Module.End R V} (s : S) (p : A × V) :
    toSemidirect l r (s • p) = s • toSemidirect l r p := by rfl

@[simp, grind =] theorem ofSemidirect_smul {S : Type*} [SMul S A] [SMul S V]
    {l r : A →ₗ[R] Module.End R V} (s : S) (p : Semidirect l r) :
    ofSemidirect (s • p) = s • ofSemidirect p := by rfl

end Basic

section RingOps

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Additive commutative group structure on `Semidirect l r` inherited from `A × V`. -/
instance instAddCommGroup {l r : A →ₗ[R] Module.End R V} : AddCommGroup (Semidirect l r) :=
  inferInstanceAs (AddCommGroup (A × V))

/-- `Module` structure on `Semidirect l r` inherited from `A × V`. -/
instance instModule {S : Type*} [Semiring S] [Module S A] [Module S V]
    {l r : A →ₗ[R] Module.End R V} : Module S (Semidirect l r) :=
  inferInstanceAs (Module S (A × V))

@[simp, grind =] theorem toSemidirect_add {l r : A →ₗ[R] Module.End R V} (p q : A × V) :
    toSemidirect l r (p + q) = toSemidirect l r p + toSemidirect l r q := by rfl

@[simp, grind =] theorem ofSemidirect_add {l r : A →ₗ[R] Module.End R V} (p q : Semidirect l r) :
    ofSemidirect (p + q) = ofSemidirect p + ofSemidirect q := by rfl

@[simp, grind =] theorem toSemidirect_neg {l r : A →ₗ[R] Module.End R V} (p : A × V) :
    toSemidirect l r (-p) = -toSemidirect l r p := by rfl

@[simp, grind =] theorem ofSemidirect_neg {l r : A →ₗ[R] Module.End R V} (p : Semidirect l r) :
    ofSemidirect (-p) = -ofSemidirect p := by rfl

@[simp, grind =] theorem toSemidirect_sub {l r : A →ₗ[R] Module.End R V} (p q : A × V) :
    toSemidirect l r (p - q) = toSemidirect l r p - toSemidirect l r q := by rfl

@[simp, grind =] theorem ofSemidirect_sub {l r : A →ₗ[R] Module.End R V} (p q : Semidirect l r) :
    ofSemidirect (p - q) = ofSemidirect p - ofSemidirect q := by rfl

/-- Canonical `R`-linear equivalence `(A × V) ≃ₗ[R] Semidirect l r`. -/
def linearEquiv (l r : A →ₗ[R] Module.End R V) : (A × V) ≃ₗ[R] Semidirect l r :=
  { toSemidirect l r with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem linearEquiv_apply (l r : A →ₗ[R] Module.End R V) (p : A × V) :
    linearEquiv l r p = toSemidirect l r p := by rfl

@[simp, grind =] theorem linearEquiv_symm_apply (l r : A →ₗ[R] Module.End R V)
    (p : Semidirect l r) : (linearEquiv l r).symm p = ofSemidirect p := by rfl

end RingOps

section NonUnitalNonAssocRing

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- `NonUnitalNonAssocRing` structure on `Semidirect l r`. -/
instance instNonUnitalNonAssocRing {l r : A →ₗ[R] Module.End R V} :
    NonUnitalNonAssocRing (Semidirect l r) where
  __ := instAddCommGroup
  __ := instMul
  zero_mul p := ext <| Prod.ext (zero_mul _) (by simp)
  mul_zero p := ext <| Prod.ext (mul_zero _) (by simp)
  left_distrib p q t := ext <| Prod.ext (mul_add _ _ _) (by
    simp only [ofSemidirect_mul, ofSemidirect_add, Prod.snd_add, Prod.fst_add, map_add,
      LinearMap.add_apply]
    abel)
  right_distrib p q t := ext <| Prod.ext (add_mul _ _ _) (by
    simp only [ofSemidirect_mul, ofSemidirect_add, Prod.fst_add, Prod.snd_add, map_add,
      LinearMap.add_apply]
    abel)

/-- Left scalar tower compatibility on `Semidirect l r`. -/
instance instIsScalarTower [IsScalarTower R A A] {l r : A →ₗ[R] Module.End R V} :
    IsScalarTower R (Semidirect l r) (Semidirect l r) where
  smul_assoc s p q := ext <| by simp [smul_mul_assoc, smul_add]

/-- Right scalar commutativity on `Semidirect l r`. -/
instance instSMulCommClass [SMulCommClass R A A] {l r : A →ₗ[R] Module.End R V} :
    SMulCommClass R (Semidirect l r) (Semidirect l r) where
  smul_comm s p q := ext <| by simp [mul_smul_comm, smul_add]

end NonUnitalNonAssocRing

end Semidirect

/-! ### 2. Characterization of representations and the adjoint representation -/

section Representation

/-- The semidirect product `Semidirect l r` is nearly associative if and only if `A` is nearly
associative and `(l, r)` satisfies the three representation identities. -/
theorem isNearlyAssociative_semidirect_iff {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [AddCommGroup V] [Module R V] (l r : A →ₗ[R] Module.End R V) :
    IsNearlyAssociative (Semidirect l r) ↔ IsNearlyAssociative A ∧ IsRepresentation l r := by
  rw [NearlyAssociative.isNearlyAssociative_iff, NearlyAssociative.isNearlyAssociative_iff,
    isRepresentation_iff]
  refine ⟨fun h ↦ ⟨fun x y z ↦ ?_, fun x y ↦ ⟨LinearMap.ext fun v ↦ ?_,
      LinearMap.ext fun v ↦ ?_, LinearMap.ext fun v ↦ ?_⟩⟩, ?_⟩
  · simpa using congrArg (Prod.fst ∘ Semidirect.ofSemidirect) (h
      (Semidirect.toSemidirect l r (x, 0))
      (Semidirect.toSemidirect l r (y, 0))
      (Semidirect.toSemidirect l r (z, 0)))
  · simpa using (congrArg (Prod.snd ∘ Semidirect.ofSemidirect) (h
      (Semidirect.toSemidirect l r (0, v))
      (Semidirect.toSemidirect l r (x, 0))
      (Semidirect.toSemidirect l r (y, 0)))).symm
  · simpa using (congrArg (Prod.snd ∘ Semidirect.ofSemidirect) (h
      (Semidirect.toSemidirect l r (y, 0))
      (Semidirect.toSemidirect l r (x, 0))
      (Semidirect.toSemidirect l r (0, v)))).symm
  · simpa using congrArg (Prod.snd ∘ Semidirect.ofSemidirect) (h
      (Semidirect.toSemidirect l r (y, 0))
      (Semidirect.toSemidirect l r (0, v))
      (Semidirect.toSemidirect l r (x, 0)))
  · rintro ⟨hna, hrep⟩ a b c
    apply Semidirect.ext
    refine Prod.ext (hna _ _ _) ?_
    simp only [Semidirect.ofSemidirect_mul, map_add]
    have h1 := LinearMap.congr_fun (hrep (Semidirect.ofSemidirect b).1
      (Semidirect.ofSemidirect c).1).1 (Semidirect.ofSemidirect a).2
    have h2 := LinearMap.congr_fun (hrep (Semidirect.ofSemidirect b).1
      (Semidirect.ofSemidirect a).1).2.1 (Semidirect.ofSemidirect c).2
    have h3 := LinearMap.congr_fun (hrep (Semidirect.ofSemidirect c).1
      (Semidirect.ofSemidirect a).1).2.2 (Semidirect.ofSemidirect b).2
    simp only [LinearMap.comp_apply] at h1 h2 h3
    rw [← h1, ← h2, h3]
    abel

/-- For any nearly associative `R`-algebra `A`, `Semidirect l r` is nearly associative if and only
if `(l, r)` is a representation of `A` on `V`. -/
theorem isNearlyAssociative_semidirect_iff_isRepresentation {R A V : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [AddCommGroup V] [Module R V]
    [IsNearlyAssociative A] (l r : A →ₗ[R] Module.End R V) :
    IsNearlyAssociative (Semidirect l r) ↔ IsRepresentation l r :=
  (isNearlyAssociative_semidirect_iff l r).trans (and_iff_right inferInstance)

/-- The adjoint pair `(LinearMap.mul K A, (LinearMap.mul K A).flip)` of left and right
multiplications is a representation of any nearly associative `K`-algebra `A` on itself. -/
theorem isRepresentation_adjoint {K A : Type*} [CommSemiring K] [NonUnitalNonAssocSemiring A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsNearlyAssociative A] :
    IsRepresentation (LinearMap.mul K A) (LinearMap.mul K A).flip := by
  rw [isRepresentation_iff]
  intro x y
  refine ⟨LinearMap.ext fun z ↦ ?_, LinearMap.ext fun z ↦ ?_, LinearMap.ext fun z ↦ ?_⟩
  · exact (IsNearlyAssociative.nearly_assoc z x y).symm
  · exact (IsNearlyAssociative.nearly_assoc y x z).symm
  · exact IsNearlyAssociative.nearly_assoc y z x

/-- The semidirect product `A ⊕ A` formed via the adjoint representation of a nearly associative
algebra `A` is nearly associative. -/
theorem isNearlyAssociative_semidirect_adjoint {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsNearlyAssociative (Semidirect (LinearMap.mul K A) (LinearMap.mul K A).flip) :=
  (isNearlyAssociative_semidirect_iff_isRepresentation _ _).mpr isRepresentation_adjoint

end Representation

/-! ### 3. Dual maps and characterization of the coadjoint representation -/

section Coadjoint

private lemma isRepresentation_coadjoint_of_mulLeft_eq_mulRight {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [IsNearlyAssociative A]
    (h : ∀ x y : A, LinearMap.mulLeft R (x * y) = LinearMap.mulRight R (y * x)) :
    IsRepresentation (dualLeftMap (LinearMap.mul R A).flip) (dualRightMap (LinearMap.mul R A)) := by
  rw [isRepresentation_iff]
  intro x y
  refine ⟨LinearMap.ext fun f ↦ LinearMap.ext fun z ↦ ?_,
    LinearMap.ext fun f ↦ LinearMap.ext fun z ↦ ?_,
    LinearMap.ext fun f ↦ LinearMap.ext fun z ↦ ?_⟩ <;>
    simp only [LinearMap.comp_apply, dualLeftMap_apply, dualRightMap_apply,
      LinearMap.mul_apply', LinearMap.flip_apply]
  · rw [IsNearlyAssociative.nearly_assoc z x y]
  · rw [← IsNearlyAssociative.nearly_assoc x y z]
    exact congrArg f (LinearMap.congr_fun (h x y) z)
  · rw [IsNearlyAssociative.nearly_assoc x z y]
    exact congrArg f (LinearMap.congr_fun (h x y) z).symm

/-- For a Lie algebra `L` over a field `K` with `char(K) ≠ 2`, the adjoint map `ad` satisfies
`ad ⁅x, y⁆ = ad x ∘ₗ ad y - ad y ∘ₗ ad x`, whereas the unswapped transpose action
`dualRightMap ad x f = f ∘ₗ ad x` on `Module.Dual K L` satisfies the Lie representation law if and
only if `L` is `2`-step nilpotent (`∀ x y z : L, ⁅⁅x, y⁆, z⁆ = 0`). -/
theorem lie_unswapped_dual_jacobi_iff_two_nilpotent {K L : Type*} [Field K] [NeZero (2 : K)]
    [LieRing L] [LieAlgebra K L] :
    let ad : L →ₗ[K] Module.End K L := LieAlgebra.ad K L
    (∀ x y : L, ad ⁅x, y⁆ = ad x ∘ₗ ad y - ad y ∘ₗ ad x) ∧
    ((∀ x y : L,
      dualRightMap ad ⁅x, y⁆ =
        dualRightMap ad x ∘ₗ dualRightMap ad y - dualRightMap ad y ∘ₗ dualRightMap ad x) ↔
      ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = 0) := by
  intro ad
  refine ⟨fun x y ↦ LinearMap.ext fun z ↦ ?_, ⟨fun h x y z ↦ ?_, fun h x y ↦ ?_⟩⟩
  · simp only [ad, LieHom.coe_toLinearMap, LieAlgebra.ad_apply, LinearMap.sub_apply,
      LinearMap.comp_apply]
    rw [leibniz_lie x y z]
    abel
  · refine (Module.forall_dual_apply_eq_zero_iff K ⁅⁅x, y⁆, z⁆).mp fun f ↦ ?_
    have hf := LinearMap.congr_fun (LinearMap.congr_fun (h x y) f) z
    simp only [ad, dualRightMap_apply, LieHom.coe_toLinearMap, LieAlgebra.ad_apply,
      LinearMap.sub_apply, LinearMap.comp_apply] at hf
    have hjac : f ⁅y, ⁅x, z⁆⁆ - f ⁅x, ⁅y, z⁆⁆ = -f ⁅⁅x, y⁆, z⁆ := by
      have hl : ⁅y, ⁅x, z⁆⁆ - ⁅x, ⁅y, z⁆⁆ = -⁅⁅x, y⁆, z⁆ := by rw [leibniz_lie x y z]; abel
      rw [← map_sub, hl, map_neg]
    rw [hjac] at hf
    exact (mul_eq_zero.mp (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp hf)).resolve_left
      (NeZero.ne (2 : K))
  · refine LinearMap.ext fun f ↦ LinearMap.ext fun z ↦ ?_
    simp only [ad, dualRightMap_apply, LieHom.coe_toLinearMap, LieAlgebra.ad_apply,
      LinearMap.sub_apply, LinearMap.comp_apply]
    have hjac : ⁅y, ⁅x, z⁆⁆ - ⁅x, ⁅y, z⁆⁆ = -⁅⁅x, y⁆, z⁆ := by
      rw [leibniz_lie x y z]
      abel
    rw [← map_sub, hjac, h x y z, neg_zero]

/-- Over a field `K`, the dual pair `(dualLeftMap R, dualRightMap L)` on `Module.Dual K A` is a
representation of a nearly associative algebra `A` if and only if
`LinearMap.mulLeft K (x * y) = LinearMap.mulRight K (y * x)` for all `x, y : A`. -/
theorem isRepresentation_coadjoint_iff {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsNearlyAssociative A] :
    IsRepresentation (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)) ↔
      ∀ x y : A, LinearMap.mulLeft K (x * y) = LinearMap.mulRight K (y * x) := by
  refine ⟨fun h x y ↦ LinearMap.ext fun z ↦ sub_eq_zero.mp ?_,
    isRepresentation_coadjoint_of_mulLeft_eq_mulRight⟩
  refine (Module.forall_dual_apply_eq_zero_iff K _).mp fun f ↦ ?_
  have h2 := LinearMap.congr_fun
    (LinearMap.congr_fun ((isRepresentation_iff _ _).mp h x y).2.1 f) z
  simp only [LinearMap.comp_apply, dualLeftMap_apply, dualRightMap_apply,
    LinearMap.mul_apply', LinearMap.flip_apply] at h2
  rw [← IsNearlyAssociative.nearly_assoc x y z] at h2
  have h2' : f (LinearMap.mulLeft K (x * y) z) = f (LinearMap.mulRight K (y * x) z) := h2
  rw [map_sub, h2', sub_self]

/-- Three-way equivalence of the coadjoint condition in any nearly associative `K`-algebra `A`:
`L_{x * y} = R_{y * x}`, `L_y ∘ₗ R_x = R_y ∘ₗ L_x`, and `(x * y) * z = z * (y * x)`. -/
theorem coadjoint_condition_tfae {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
    [IsScalarTower K A A] [SMulCommClass K A A] [IsNearlyAssociative A] :
    List.TFAE
      [∀ x y : A, LinearMap.mulLeft K (x * y) = LinearMap.mulRight K (y * x),
       ∀ x y : A,
         LinearMap.mulLeft K y ∘ₗ LinearMap.mulRight K x =
           LinearMap.mulRight K y ∘ₗ LinearMap.mulLeft K x,
       ∀ x y z : A, x * y * z = z * (y * x)] := by
  have h1 := (isNearlyAssociative_iff_mulLeft_mulRight K).mp (inferInstance : IsNearlyAssociative A)
  have h2 := (isNearlyAssociative_iff_mulRight_mulLeft K).mp (inferInstance : IsNearlyAssociative A)
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
    · rw [h1 y x, h2 y x, h x y]
    · rw [← h1 y x, ← h2 y x, h x y]
  tfae_have 1 ↔ 3 :=
    ⟨fun h x y z ↦ LinearMap.congr_fun (h x y) z, fun h x y ↦ LinearMap.ext (h x y)⟩
  tfae_finish

/-- Over a field `K`, the coadjoint pair on `Module.Dual K A` is a representation of a nearly
associative algebra `A` if and only if `A` is an `L`-algebra, if and only if `A` is an
`R`-algebra. -/
theorem coadjoint_representation_tfae {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsNearlyAssociative A] :
    List.TFAE
      [IsRepresentation (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)),
       IsLAlgebra A,
       IsRAlgebra A] := by
  tfae_have 1 ↔ 2 := by
    rw [isRepresentation_coadjoint_iff, NearlyAssociative.isLAlgebra_iff]
    refine ⟨fun h x y z ↦ ?_, fun h x y ↦ ?_⟩
    · calc x * (y * z) = z * x * y := (IsNearlyAssociative.nearly_assoc z x y).symm
        _ = LinearMap.mulRight K (x * z) y := by rw [← h z x]; rfl
        _ = y * (x * z) := rfl
    · have hl : IsLAlgebra A := ⟨h⟩
      have _ : IsNALAlgebra A := { toIsNearlyAssociative := inferInstance, toIsLAlgebra := hl }
      exact LinearMap.ext fun z ↦ IsNALAlgebra.quasi_comm x y z
  tfae_have 2 ↔ 3 := (isRAlgebra_iff_isLAlgebra A).symm
  tfae_finish

/-- Over a field `K`, the coadjoint pair on `Module.Dual K A` is a representation of a nearly
associative algebra `A` if and only if `A` is an `LR`-algebra. -/
theorem isRepresentation_coadjoint_iff_isLRAlgebra {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsRepresentation (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)) ↔
      IsLRAlgebra A := by
  rw [NearlyAssociative.isLRAlgebra_iff]
  have h12 := (coadjoint_representation_tfae (K := K) (A := A)).out 1 2
  have h13 := (coadjoint_representation_tfae (K := K) (A := A)).out 1 3
  exact ⟨fun h ↦ ⟨h12.mp h, h13.mp h⟩, fun h ↦ h12.mpr h.1⟩

/-- Over a field `K`, the coadjoint pair on `Module.Dual K A` is a representation of a nearly
associative algebra `A` if and only if `A` is a nearly associative `L`-algebra (`IsNALAlgebra`). -/
theorem isRepresentation_coadjoint_iff_isNALAlgebra {K A : Type*} [Field K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] :
    IsRepresentation (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)) ↔
      IsNALAlgebra A := by
  rw [isNALAlgebra_iff, and_iff_right (inferInstance : IsNearlyAssociative A)]
  exact (coadjoint_representation_tfae (K := K) (A := A)).out 1 2

/-- For any nearly associative `L`-algebra `A`, the dual space `Module.Dual K A` forms an
`A`-bimodule whose semidirect product `A ⊕ A*` is nearly associative. -/
theorem isNearlyAssociative_semidirect_coadjoint {K A : Type*} [Field K] [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [IsNALAlgebra A] :
    IsNearlyAssociative
      (Semidirect (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A))) :=
  (isNearlyAssociative_semidirect_iff_isRepresentation _ _).mpr
    ((isRepresentation_coadjoint_iff_isNALAlgebra (K := K) (A := A)).mpr inferInstance)

/-- On the six-dimensional nearly associative algebra `SixDimNearlyAssoc`, the adjoint pair is a
representation whereas the dual pair `(L*, R*)` on `Module.Dual ℚ SixDimNearlyAssoc` fails to be a
representation. -/
theorem sixDimNearlyAssoc_not_isRepresentation_coadjoint :
    IsNearlyAssociative SixDimNearlyAssoc ∧
      IsRepresentation (LinearMap.mul ℚ SixDimNearlyAssoc)
        (LinearMap.mul ℚ SixDimNearlyAssoc).flip ∧
      ¬ IsRepresentation (dualLeftMap (LinearMap.mul ℚ SixDimNearlyAssoc).flip)
          (dualRightMap (LinearMap.mul ℚ SixDimNearlyAssoc)) := by
  refine ⟨inferInstance, isRepresentation_adjoint, fun hcoadj ↦ ?_⟩
  have hl : IsLAlgebra SixDimNearlyAssoc :=
    ((coadjoint_representation_tfae (K := ℚ) (A := SixDimNearlyAssoc)).out 1 2).mp hcoadj
  exact SixDimNearlyAssoc.separation.2.1 hl

/-- Every quadratic nearly associative `K`-algebra `(A, B)` admits the coadjoint representation on
`Module.Dual K A`. -/
theorem isRepresentation_coadjoint_of_quadratic {K A : Type*} [CommRing K]
    [NonUnitalNonAssocRing A] [Module K A] [IsScalarTower K A A] [SMulCommClass K A A]
    [IsNearlyAssociative A] {B : LinearMap.BilinForm K A} (hB : IsQuadratic B) :
    IsRepresentation (dualLeftMap (LinearMap.mul K A).flip) (dualRightMap (LinearMap.mul K A)) := by
  have hl : IsLAlgebra A :=
    (NearlyAssociative.quadratic_isNearlyAssociative_iff_isLAlgebra hB).mp inferInstance
  have _ : IsNALAlgebra A := { toIsNearlyAssociative := inferInstance, toIsLAlgebra := hl }
  exact isRepresentation_coadjoint_of_mulLeft_eq_mulRight fun x y ↦
    LinearMap.ext fun z ↦ IsNALAlgebra.quasi_comm x y z

end Coadjoint

end Papers.arxiv_2409_00390

end
