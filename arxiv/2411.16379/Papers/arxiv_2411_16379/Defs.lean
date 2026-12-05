module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Parker, Martin van Beek, "Lifting
   polynomial representations of $\mathrm{SL}_2(p^r)$ from $\mathbb{F}_p$ to
   $\mathbb{Z}/p^s\mathbb{Z}$", arXiv:2411.16379v2, https://arxiv.org/abs/2411.16379v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RepresentationTheory.RestrictScalars

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Definitions for Lifting Polynomial Representations of $\mathrm{SL}_2(p^r)$

Core definitions and equivalence bridges for modular representation lifting from $\mathbb{F}_p$ to
$\mathbb{Z}/p^s\mathbb{Z}$, $\mathbb{Z}_p$, and $\mathbb{Q}_p$, together with the homogeneous
polynomial representations $V_n(p^r)$ and dual modules $\Lambda(p^r)$ of $\mathrm{SL}_2(p^r)$ and
Pascal matrices.

## Main declarations

- `Papers.arxiv_2411_16379.SL2`: the special linear group $\mathrm{SL}_2(\mathbb{F}_{p^r})$.
- `Papers.arxiv_2411_16379.IsoRep`: isomorphism of group representations over a commutative
  semiring.
- `Papers.arxiv_2411_16379.pTimesSubmodule`, `Papers.arxiv_2411_16379.QuotientModP`,
  `Papers.arxiv_2411_16379.quotientPrimeRep`, and
  `Papers.arxiv_2411_16379.quotientPrimeRepOfSubmodule`: the mod-$p$ quotient module $W / pW$
  and its induced $\mathbb{F}_p G$-representation.
- `Papers.arxiv_2411_16379.LiftsMatrixModPow`: liftability of a matrix representation
  $\theta : G \to \mathrm{GL}_n(\mathbb{F}_p)$ to $\mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z})$.
- `Papers.arxiv_2411_16379.LiftsSubgroupModPow`: liftability of a subgroup
  $H \le \mathrm{GL}_n(\mathbb{F}_p)$ to $\mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z})$.
- `Papers.arxiv_2411_16379.LiftsModPow`: liftability of an $\mathbb{F}_p G$-module to a free
  $(\mathbb{Z}/p^s\mathbb{Z})G$-module.
- `Papers.arxiv_2411_16379.LiftsToPadicInt` and `Papers.arxiv_2411_16379.LiftsToPadic`:
  liftability of an $\mathbb{F}_p G$-module to $\mathbb{Z}_p$ and $\mathbb{Q}_p$.
- `Papers.arxiv_2411_16379.PolySpace`, `Papers.arxiv_2411_16379.polyRightAlgHom`,
  `Papers.arxiv_2411_16379.polyAlgHom`, `Papers.arxiv_2411_16379.polyRep`,
  `Papers.arxiv_2411_16379.polyRepFp`, `Papers.arxiv_2411_16379.lambdaRep`, and
  `Papers.arxiv_2411_16379.lambdaRepFp`: the degree-$n$ homogeneous polynomial representations
  $V_n(p^r)$ and the dual module $\Lambda(p^r) = V_p(p^r)^*$.
- `Papers.arxiv_2411_16379.pascalMatrix`: lower-triangular binomial Pascal matrices.

## Source correspondence

- `LiftingRepresentations.tex` (`arXiv:2411.16379v2`), Section 1 (liftability to
  $\mathbb{Q}_p$), Section 2 (Definitions 2.1 and 2.2, module formulation, Corollary 2.6,
  Pascal matrices), and Section 3 ($V_n(p^r)$ and $\Lambda(p^r)$). Note that Definition 2.1
  uses the well-typed composition order $\pi_s \circ \widehat{\theta} = \theta$.
-/

public section

namespace Papers.arxiv_2411_16379

open Matrix MvPolynomial

/-- The special linear group $\mathrm{SL}_2(\mathbb{F}_{p^r})$. -/
abbrev SL2 (p r : ℕ) [Fact p.Prime] :=
  Matrix.SpecialLinearGroup (Fin 2) (GaloisField p r)

section IsoRep

universe u₁ u₂ u₃

/-- Two representations of a monoid $G$ over $k$ are isomorphic if there is an equivariant linear
isomorphism between their representation spaces. -/
def IsoRep {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) : Prop :=
  Nonempty (ρ₁.Equiv ρ₂)

theorem isoRep_def {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsoRep ρ₁ ρ₂ = Nonempty (ρ₁.Equiv ρ₂) := by
  simp [IsoRep]

@[simp]
theorem isoRep_iff {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsoRep ρ₁ ρ₂ ↔ ∃ e : V₁ ≃ₗ[k] V₂, ∀ g v, e (ρ₁ g v) = ρ₂ g (e v) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toLinearEquiv, fun g v ↦ LinearMap.congr_fun (e.isIntertwining' g) v⟩
  · rintro ⟨e, he⟩
    refine ⟨Representation.Equiv.mk e fun g ↦ ?_⟩
    ext v
    exact he g v

theorem isoRep_iff_repIso {k : Type u₁} {G : Type u₂} {V₁ V₂ : Type u₃}
    [CommRing k] [Monoid G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂) :
    IsoRep ρ₁ ρ₂ ↔ Nonempty (Rep.of ρ₁ ≅ Rep.of ρ₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨Rep.mkIso e⟩, fun ⟨i⟩ ↦ ⟨Representation.equivOfIso i⟩⟩

theorem IsoRep.refl {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (ρ : Representation k G V) : IsoRep ρ ρ :=
  ⟨Representation.Equiv.refl ρ⟩

theorem IsoRep.symm {k G V₁ V₂ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h : IsoRep ρ₁ ρ₂) : IsoRep ρ₂ ρ₁ :=
  let ⟨i⟩ := h
  ⟨i.symm⟩

theorem IsoRep.trans {k G V₁ V₂ V₃ : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid V₃] [Module k V₃]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (h₁ : IsoRep ρ₁ ρ₂) (h₂ : IsoRep ρ₂ ρ₃) : IsoRep ρ₁ ρ₃ :=
  let ⟨i₁⟩ := h₁
  let ⟨i₂⟩ := h₂
  ⟨i₁.trans i₂⟩

theorem IsoRep.dual {k G V₁ V₂ : Type*} [CommRing k] [Group G]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    (h : IsoRep ρ₁ ρ₂) : IsoRep ρ₁.dual ρ₂.dual := by
  rw [isoRep_iff] at h ⊢
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm.dualMap, fun g φ ↦ ?_⟩
  ext v
  simp only [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
    LinearEquiv.dualMap_apply]
  have hinv : e.symm (ρ₂ g⁻¹ v) = ρ₁ g⁻¹ (e.symm v) := by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  rw [hinv]

end IsoRep

section QuotientModule

/-- The $R$-submodule $p W = (p : R) \cdot W$ of a module $W$. -/
def pTimesSubmodule (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] : Submodule R W :=
  LinearMap.range ((p : R) • (LinearMap.id : W →ₗ[R] W))

theorem pTimesSubmodule_def (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] :
    pTimesSubmodule p (R := R) (W := W) =
      LinearMap.range ((p : R) • (LinearMap.id : W →ₗ[R] W)) :=
  (rfl)

@[simp]
theorem mem_pTimesSubmodule_iff (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w : W) :
    w ∈ pTimesSubmodule p (R := R) (W := W) ↔ ∃ x : W, (p : R) • x = w :=
  Iff.rfl

theorem pTimesSubmodule_le_comap (p : ℕ) {R G W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup W] [Module R W] (ρW : Representation R G W) (g : G) :
    pTimesSubmodule p (R := R) (W := W) ≤
      (pTimesSubmodule p (R := R) (W := W)).comap (ρW g) := by
  rintro w ⟨x, rfl⟩
  exact ⟨ρW g x, by simp⟩

/-- The quotient $W / pW$ equipped with its canonical $\mathbb{F}_p$-module structure, wrapped
so that its $\mathbb{Z}/p\mathbb{Z}$-scalar action does not collide with the ambient $R$-module
structure on $W / pW$. -/
@[ext]
structure QuotientModP (p : ℕ) (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W] where
  ofQuotient ::
  /-- The underlying element in the submodule quotient $W / pW$. -/
  toQuotient : W ⧸ (pTimesSubmodule p (R := R) (W := W))

/-- Canonical quotient projection $W \to W / pW$. -/
def QuotientModP.mk (p : ℕ) {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (w : W) : QuotientModP p R W :=
  ⟨Submodule.Quotient.mk w⟩

instance instAddCommGroupQuotientModP (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] : AddCommGroup (QuotientModP p R W) where
  add x y := ⟨x.toQuotient + y.toQuotient⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toQuotient⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  neg x := ⟨-x.toQuotient⟩
  sub x y := ⟨x.toQuotient - y.toQuotient⟩
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toQuotient⟩
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by
    ext
    change ((n + 1 : ℕ) : ℤ) • x.toQuotient = (n : ℤ) • x.toQuotient + x.toQuotient
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    ext
    change Int.negSucc n • x.toQuotient = -(((n.succ : ℕ) : ℤ) • x.toQuotient)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _

/-- Scalar action of $\mathbb{Z}/p\mathbb{Z}$ on $W / pW$. -/
instance instSMulZModQuotientModP (p : ℕ) {R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W] :
    SMul (ZMod p) (QuotientModP p R W) where
  smul a x := ⟨(a.val : R) • x.toQuotient⟩

@[simp]
theorem QuotientModP.mk_zero (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] :
    QuotientModP.mk p (R := R) (0 : W) = 0 :=
  (rfl)

@[simp]
theorem QuotientModP.mk_add (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w₁ w₂ : W) :
    QuotientModP.mk p (R := R) (w₁ + w₂) =
      QuotientModP.mk p (R := R) w₁ + QuotientModP.mk p (R := R) w₂ :=
  (rfl)

@[simp]
theorem QuotientModP.mk_neg (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w : W) :
    QuotientModP.mk p (R := R) (-w) = -QuotientModP.mk p (R := R) w :=
  (rfl)

@[simp]
theorem QuotientModP.mk_sub (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w₁ w₂ : W) :
    QuotientModP.mk p (R := R) (w₁ - w₂) =
      QuotientModP.mk p (R := R) w₁ - QuotientModP.mk p (R := R) w₂ :=
  (rfl)

@[simp]
theorem QuotientModP.mk_smul (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (a : ZMod p) (w : W) :
    a • QuotientModP.mk p (R := R) w = QuotientModP.mk p (R := R) ((a.val : R) • w) :=
  (rfl)

theorem QuotientModP.mk_surjective (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] :
    Function.Surjective (QuotientModP.mk p (R := R) (W := W)) := by
  rintro ⟨q⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
  exact ⟨w, rfl⟩

theorem QuotientModP.mk_eq_zero_iff (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w : W) :
    QuotientModP.mk p (R := R) w = 0 ↔ w ∈ pTimesSubmodule p (R := R) (W := W) := by
  rw [QuotientModP.ext_iff]
  exact Submodule.Quotient.mk_eq_zero _

theorem QuotientModP.mk_eq_mk_iff (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] (w₁ w₂ : W) :
    QuotientModP.mk p (R := R) w₁ = QuotientModP.mk p (R := R) w₂ ↔
      w₁ - w₂ ∈ pTimesSubmodule p (R := R) (W := W) := by
  rw [← sub_eq_zero, ← QuotientModP.mk_sub, QuotientModP.mk_eq_zero_iff]

/-- Canonical $\mathbb{Z}/p\mathbb{Z}$-module structure on $W / pW$. -/
instance instModuleZModQuotientModP (p : ℕ) [Fact p.Prime] {R W : Type*}
    [CommRing R] [AddCommGroup W] [Module R W] :
    Module (ZMod p) (QuotientModP p R W) where
  one_smul x := by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    have : Fact (1 < p) := ⟨Nat.Prime.one_lt Fact.out⟩
    rw [QuotientModP.mk_smul, ZMod.val_one, Nat.cast_one, one_smul]
  mul_smul a b x := by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [QuotientModP.mk_smul, QuotientModP.mk_smul, QuotientModP.mk_smul,
      QuotientModP.mk_eq_mk_iff]
    have hnat : (a * b).val + p * (a.val * b.val / p) = a.val * b.val :=
      ZMod.val_mul a b ▸ Nat.mod_add_div (a.val * b.val) p
    have hmul : ((a * b).val : R) + (p : R) * ((a.val * b.val / p : ℕ) : R) =
        (a.val : R) * (b.val : R) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, hnat]
    have hdiff : ((a * b).val : R) - (a.val : R) * (b.val : R) =
        -((p : R) * ((a.val * b.val / p : ℕ) : R)) := by
      rw [← hmul]
      ring
    rw [← mul_smul, ← sub_smul, hdiff, neg_smul, mul_smul]
    exact ⟨-(((a.val * b.val / p : ℕ) : R) • w), by simp⟩
  smul_zero a := by
    ext
    exact smul_zero (a.val : R)
  smul_add a x y := by
    ext
    exact smul_add (a.val : R) x.toQuotient y.toQuotient
  add_smul a b x := by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [QuotientModP.mk_smul, QuotientModP.mk_smul, QuotientModP.mk_smul,
      ← QuotientModP.mk_add, QuotientModP.mk_eq_mk_iff]
    have hnat : (a + b).val + p * ((a.val + b.val) / p) = a.val + b.val :=
      ZMod.val_add a b ▸ Nat.mod_add_div (a.val + b.val) p
    have hadd : ((a + b).val : R) + (p : R) * (((a.val + b.val) / p : ℕ) : R) =
        (a.val : R) + (b.val : R) := by
      rw [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add, hnat]
    have hdiff : ((a + b).val : R) - ((a.val : R) + (b.val : R)) =
        -((p : R) * (((a.val + b.val) / p : ℕ) : R)) := by
      rw [← hadd]
      ring
    rw [← add_smul, ← sub_smul, hdiff, neg_smul, mul_smul]
    exact ⟨-((((a.val + b.val) / p : ℕ) : R) • w), by simp⟩
  zero_smul x := by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    rw [QuotientModP.mk_smul, ZMod.val_zero, Nat.cast_zero, zero_smul, QuotientModP.mk_zero]

/-- Additive equivalence identifying `QuotientModP p R W` with Mathlib's `W ⧸ pTimesSubmodule p`. -/
def QuotientModP.equivSubmoduleQuotient (p : ℕ) {R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] :
    QuotientModP p R W ≃+ (W ⧸ pTimesSubmodule p (R := R) (W := W)) where
  toFun := QuotientModP.toQuotient
  invFun := QuotientModP.ofQuotient
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Descend an additive homomorphism `f : W →+ V` into a `ZMod p`-module `V` to a
`ZMod p`-linear map `QuotientModP p R W →ₗ[ZMod p] V`. -/
def QuotientModP.liftAddHom (p : ℕ) [Fact p.Prime] {R W V : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [AddCommGroup V] [Module (ZMod p) V]
    (f : W →+ V) : QuotientModP p R W →ₗ[ZMod p] V :=
  let hf : ∀ w ∈ (pTimesSubmodule p (R := R) (W := W)).toAddSubgroup, f w = 0 := by
    rintro _ ⟨x, rfl⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
      zero_smul]
  let g : (W ⧸ (pTimesSubmodule p (R := R) (W := W)).toAddSubgroup) →+ V :=
    QuotientAddGroup.lift (pTimesSubmodule p (R := R) (W := W)).toAddSubgroup f hf
  { toFun := fun x ↦ g x.toQuotient
    map_add' := fun x y ↦ g.map_add x.toQuotient y.toQuotient
    map_smul' := fun a x ↦ by
      rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
      simp only [RingHom.id_apply, QuotientModP.mk_smul]
      change f ((a.val : R) • w) = a • f w
      rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ZMod.natCast_zmod_val] }

@[simp]
theorem QuotientModP.liftAddHom_mk (p : ℕ) [Fact p.Prime] {R W V : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] [AddCommGroup V] [Module (ZMod p) V]
    (f : W →+ V) (w : W) :
    QuotientModP.liftAddHom p f (QuotientModP.mk p (R := R) w) = f w :=
  (rfl)

private def quotientPrimeMap (p : ℕ) [Fact p.Prime] {R G W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup W] [Module R W] (ρW : Representation R G W) (g : G) :
    QuotientModP p R W →ₗ[ZMod p] QuotientModP p R W where
  toFun x :=
    ⟨Submodule.mapQ (pTimesSubmodule p (R := R) (W := W))
      (pTimesSubmodule p (R := R) (W := W)) (ρW g) (pTimesSubmodule_le_comap p ρW g) x.toQuotient⟩
  map_add' x y := by
    ext
    exact map_add
      (Submodule.mapQ (pTimesSubmodule p (R := R) (W := W))
        (pTimesSubmodule p (R := R) (W := W)) (ρW g) (pTimesSubmodule_le_comap p ρW g))
      x.toQuotient y.toQuotient
  map_smul' a x := by
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    ext
    change Submodule.mapQ _ _ (ρW g) _ (Submodule.Quotient.mk ((a.val : R) • w)) =
      (a.val : R) • Submodule.mapQ _ _ (ρW g) _ (Submodule.Quotient.mk w)
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, map_smul]
    rfl

private lemma quotientPrimeMap_mk (p : ℕ) [Fact p.Prime] {R G W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup W] [Module R W] (ρW : Representation R G W) (g : G) (w : W) :
    quotientPrimeMap p ρW g (QuotientModP.mk p (R := R) w) =
      QuotientModP.mk p (R := R) (ρW g w) :=
  rfl

/-- The induced $\mathbb{F}_p G$-representation on $W / pW$. -/
def quotientPrimeRep (p : ℕ) [Fact p.Prime] {R G W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup W] [Module R W] (ρW : Representation R G W) :
    Representation (ZMod p) G (QuotientModP p R W) where
  toFun := quotientPrimeMap p ρW
  map_one' := by
    apply LinearMap.ext
    intro x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change quotientPrimeMap p ρW 1 (QuotientModP.mk p (R := R) w) = QuotientModP.mk p (R := R) w
    rw [quotientPrimeMap_mk, map_one, one_apply_eq_self]
  map_mul' g₁ g₂ := by
    apply LinearMap.ext
    intro x
    rcases QuotientModP.mk_surjective p x with ⟨w, rfl⟩
    change quotientPrimeMap p ρW (g₁ * g₂) (QuotientModP.mk p (R := R) w) =
      quotientPrimeMap p ρW g₁ (quotientPrimeMap p ρW g₂ (QuotientModP.mk p (R := R) w))
    rw [quotientPrimeMap_mk, quotientPrimeMap_mk, quotientPrimeMap_mk, map_mul]
    rfl

@[simp]
theorem quotientPrimeRep_apply_mk (p : ℕ) [Fact p.Prime] {R G W : Type*} [CommRing R] [Monoid G]
    [AddCommGroup W] [Module R W] (ρW : Representation R G W) (g : G) (w : W) :
    quotientPrimeRep p ρW g (QuotientModP.mk p (R := R) w) =
      QuotientModP.mk p (R := R) (ρW g w) := by
  simp [quotientPrimeRep, quotientPrimeMap_mk]

/-- The induced $\mathbb{F}_p G$-representation on $W / pW$ for a $G$-stable $R$-submodule
$W \le U$. -/
def quotientPrimeRepOfSubmodule (p : ℕ) [Fact p.Prime] {R G U : Type*} [CommRing R] [Monoid G]
    [AddCommGroup U] [Module R U] (ρU : Representation R G U) (W : Submodule R U)
    (le_comap : ∀ g, W ≤ W.comap (ρU g)) :
    Representation (ZMod p) G (QuotientModP p R W) :=
  quotientPrimeRep p (ρU.subrepresentation W le_comap)

theorem quotientPrimeRepOfSubmodule_def (p : ℕ) [Fact p.Prime] {R G U : Type*} [CommRing R]
    [Monoid G] [AddCommGroup U] [Module R U] (ρU : Representation R G U) (W : Submodule R U)
    (le_comap : ∀ g, W ≤ W.comap (ρU g)) :
    quotientPrimeRepOfSubmodule p ρU W le_comap =
      quotientPrimeRep p (ρU.subrepresentation W le_comap) := by
  simp [quotientPrimeRepOfSubmodule]

end QuotientModule

section LiftingDefs

/-- The reduction homomorphism $\mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z}) \to
\mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ for $s \ge 1$. -/
def glReduceModPow (p s n : ℕ) (hs : 1 ≤ s) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s)) →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod p) :=
  Matrix.GeneralLinearGroup.map
    (ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p))

@[simp]
theorem glReduceModPow_apply_entry (p s n : ℕ) (hs : 1 ≤ s)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s))) (i j : Fin n) :
    (glReduceModPow p s n hs A : Matrix (Fin n) (Fin n) (ZMod p)) i j =
      ZMod.castHom (dvd_pow_self p (Nat.ne_zero_of_lt hs)) (ZMod p)
        ((A : Matrix (Fin n) (Fin n) (ZMod (p ^ s))) i j) := by
  simp [glReduceModPow]

/-- Matrix representation lifting: $\theta : G \to \mathrm{GL}_n(\mathbb{F}_p)$ lifts to
$\mathbb{Z}/p^s\mathbb{Z}$ if there exists
$\widehat{\theta} : G \to \mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z})$ with
$\pi_s \circ \widehat{\theta} = \theta$. -/
def LiftsMatrixModPow (p s n : ℕ) (hs : 1 ≤ s) {G : Type*} [Group G]
    (θ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) : Prop :=
  ∃ θ_hat : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s)),
    (glReduceModPow p s n hs).comp θ_hat = θ

/-- Subgroup lifting: $H \le \mathrm{GL}_n(\mathbb{F}_p)$ lifts to
$\mathbb{Z}/p^s\mathbb{Z}$ if there exists $H_1 \le \mathrm{GL}_n(\mathbb{Z}/p^s\mathbb{Z})$
mapping bijectively onto $H$ under $\pi_s$. -/
def LiftsSubgroupModPow (p s n : ℕ) (hs : 1 ≤ s)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) : Prop :=
  ∃ H_hat : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s))),
    Set.BijOn (glReduceModPow p s n hs) (H_hat : Set _) (H : Set _)

/-- Module formulation of lifting to $\mathbb{Z}/p^s\mathbb{Z}$: an $\mathbb{F}_p G$-module
$V$ lifts to $\mathbb{Z}/p^s\mathbb{Z}$ if there exists a finite free
$(\mathbb{Z}/p^s\mathbb{Z})G$-module $W$ with $W / pW \cong V$ as $\mathbb{F}_p G$-modules. -/
def LiftsModPow (p s : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod (p ^ s)) W)
    (_ : Module.Free (ZMod (p ^ s)) W) (_ : Module.Finite (ZMod (p ^ s)) W)
    (ρW : Representation (ZMod (p ^ s)) G W), IsoRep (quotientPrimeRep p ρW) ρ

/-- Liftability of an $\mathbb{F}_p G$-module $V$ to a finite free $\mathbb{Z}_p G$-lattice $W$
with $W / pW \cong V$ as $\mathbb{F}_p G$-modules. -/
def LiftsToPadicInt (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℤ_[p] W)
    (_ : Module.Free ℤ_[p] W) (_ : Module.Finite ℤ_[p] W)
    (ρW : Representation ℤ_[p] G W), IsoRep (quotientPrimeRep p ρW) ρ

/-- Liftability of an $\mathbb{F}_p G$-module $V$ to $\mathbb{Q}_p$: there exists a
finite-dimensional $\mathbb{Q}_p G$-module $U$ and a $G$-stable full-rank $\mathbb{Z}_p$-lattice
$W \subseteq U$ with $W / pW \cong V$ as $\mathbb{F}_p G$-modules. -/
def LiftsToPadic (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) : Prop :=
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℚ_[p] U) (_ : FiniteDimensional ℚ_[p] U)
    (ρU : Representation ℚ_[p] G U)
    (_ : Module ℤ_[p] U) (_ : IsScalarTower ℤ_[p] ℚ_[p] U) (W : Submodule ℤ_[p] U)
    (le_comap : ∀ g, W ≤ W.comap (ρU.restrictScalars ℤ_[p] g))
    (_ : Module.Free ℤ_[p] W) (_ : Module.Finite ℤ_[p] W),
    Module.finrank ℤ_[p] W = Module.finrank ℚ_[p] U ∧
      IsoRep (quotientPrimeRepOfSubmodule p (ρU.restrictScalars ℤ_[p]) W le_comap) ρ

theorem liftsMatrixModPow_def (p s n : ℕ) (hs : 1 ≤ s) {G : Type*} [Group G]
    (θ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)) :
    LiftsMatrixModPow p s n hs θ =
      (∃ θ_hat : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s)),
        (glReduceModPow p s n hs).comp θ_hat = θ) :=
  (rfl)

theorem liftsSubgroupModPow_def (p s n : ℕ) (hs : 1 ≤ s)
    (H : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p))) :
    LiftsSubgroupModPow p s n hs H =
      (∃ H_hat : Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ s))),
        Set.BijOn (glReduceModPow p s n hs) (H_hat : Set _) (H : Set _)) :=
  (rfl)

theorem liftsModPow_def (p s : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    LiftsModPow p s ρ =
      (∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod (p ^ s)) W)
        (_ : Module.Free (ZMod (p ^ s)) W) (_ : Module.Finite (ZMod (p ^ s)) W)
        (ρW : Representation (ZMod (p ^ s)) G W), IsoRep (quotientPrimeRep p ρW) ρ) :=
  (rfl)

theorem liftsToPadicInt_def (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    LiftsToPadicInt p ρ =
      (∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℤ_[p] W)
        (_ : Module.Free ℤ_[p] W) (_ : Module.Finite ℤ_[p] W)
        (ρW : Representation ℤ_[p] G W), IsoRep (quotientPrimeRep p ρW) ρ) :=
  (rfl)

theorem liftsToPadic_def (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] (ρ : Representation (ZMod p) G V) :
    LiftsToPadic p ρ =
      (∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℚ_[p] U) (_ : FiniteDimensional ℚ_[p] U)
        (ρU : Representation ℚ_[p] G U)
        (_ : Module ℤ_[p] U) (_ : IsScalarTower ℤ_[p] ℚ_[p] U) (W : Submodule ℤ_[p] U)
        (le_comap : ∀ g, W ≤ W.comap (ρU.restrictScalars ℤ_[p] g))
        (_ : Module.Free ℤ_[p] W) (_ : Module.Finite ℤ_[p] W),
        Module.finrank ℤ_[p] W = Module.finrank ℚ_[p] U ∧
          IsoRep (quotientPrimeRepOfSubmodule p (ρU.restrictScalars ℤ_[p]) W le_comap) ρ) :=
  (rfl)

theorem LiftsModPow.congr {p s : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
    (h : IsoRep ρ₁ ρ₂) : LiftsModPow p s ρ₁ ↔ LiftsModPow p s ρ₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, h1, h2, h3, h4, ρW, hW⟩
    exact ⟨W, h1, h2, h3, h4, ρW, hW.trans h⟩
  · rintro ⟨W, h1, h2, h3, h4, ρW, hW⟩
    exact ⟨W, h1, h2, h3, h4, ρW, hW.trans h.symm⟩

theorem LiftsToPadicInt.congr {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
    (h : IsoRep ρ₁ ρ₂) : LiftsToPadicInt p ρ₁ ↔ LiftsToPadicInt p ρ₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, h1, h2, h3, h4, ρW, hW⟩
    exact ⟨W, h1, h2, h3, h4, ρW, hW.trans h⟩
  · rintro ⟨W, h1, h2, h3, h4, ρW, hW⟩
    exact ⟨W, h1, h2, h3, h4, ρW, hW.trans h.symm⟩

theorem LiftsToPadic.congr {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂]
    {ρ₁ : Representation (ZMod p) G V₁} {ρ₂ : Representation (ZMod p) G V₂}
    (h : IsoRep ρ₁ ρ₂) : LiftsToPadic p ρ₁ ↔ LiftsToPadic p ρ₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, hW⟩
    exact ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, hW.trans h⟩
  · rintro ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, hW⟩
    exact ⟨U, h1, h2, h3, ρU, h4, h5, W, lc, h6, h7, hfr, hW.trans h.symm⟩

theorem liftsMatrixModPow_iff_liftsSubgroupModPow {p s n : ℕ} (hs : 1 ≤ s) {G : Type*} [Group G]
    {θ : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod p)} (hinj : Function.Injective θ) :
    LiftsMatrixModPow p s n hs θ ↔ LiftsSubgroupModPow p s n hs θ.range := by
  constructor
  · rintro ⟨θ_hat, hcomp⟩
    refine ⟨θ_hat.range, ⟨?_, ?_, ?_⟩⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨g, (DFunLike.congr_fun hcomp g).symm⟩
    · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ h
      have h1 : θ g₁ = θ g₂ := by
        simpa [← DFunLike.congr_fun hcomp] using h
      rw [hinj h1]
    · rintro _ ⟨g, rfl⟩
      exact ⟨θ_hat g, ⟨g, rfl⟩, DFunLike.congr_fun hcomp g⟩
  · rintro ⟨H_hat, hbij⟩
    have hsurj : ∀ g : G, ∃ x ∈ H_hat, glReduceModPow p s n hs x = θ g := fun g ↦
      hbij.2.2 ⟨g, rfl⟩
    choose f hfH hfπ using hsurj
    refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, ?_⟩
    · apply hbij.2.1 (hfH 1) H_hat.one_mem
      rw [hfπ 1, map_one, map_one]
    · intro g₁ g₂
      apply hbij.2.1 (hfH (g₁ * g₂)) (H_hat.mul_mem (hfH g₁) (hfH g₂))
      rw [map_mul, hfπ (g₁ * g₂), map_mul, hfπ g₁, hfπ g₂]
    · ext g : 1
      exact hfπ g

end LiftingDefs

section PolynomialReps

/-- The space $V_n(p^r)$ of homogeneous polynomials of degree $n$ in $\mathbb{F}_{p^r}[x, y]$. -/
noncomputable abbrev PolySpace (p r n : ℕ) [Fact p.Prime] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) (GaloisField p r) n

/-- The right $\mathbb{F}_{p^r}$-algebra action of $\mathrm{SL}_2(\mathbb{F}_{p^r})$ on
$\mathbb{F}_{p^r}[x, y]$ sending $x \mapsto a x + b y$ and $y \mapsto c x + d y$ for
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ (`LiftingRepresentations.tex`, line 309). -/
noncomputable def polyRightAlgHom (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    MvPolynomial (Fin 2) (GaloisField p r) →ₐ[GaloisField p r]
      MvPolynomial (Fin 2) (GaloisField p r) :=
  MvPolynomial.aeval
    ![g.1 0 0 • X 0 + g.1 0 1 • X 1, g.1 1 0 • X 0 + g.1 1 1 • X 1]

@[simp]
theorem polyRightAlgHom_X_zero (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyRightAlgHom p r g (X 0) = g.1 0 0 • X 0 + g.1 0 1 • X 1 := by
  simp [polyRightAlgHom]

@[simp]
theorem polyRightAlgHom_X_one (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyRightAlgHom p r g (X 1) = g.1 1 0 • X 0 + g.1 1 1 • X 1 := by
  simp [polyRightAlgHom]

theorem polyRightAlgHom_one (p r : ℕ) [Fact p.Prime] :
    polyRightAlgHom p r 1 = AlgHom.id (GaloisField p r) _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp

theorem polyRightAlgHom_mul (p r : ℕ) [Fact p.Prime] (g₁ g₂ : SL2 p r) :
    polyRightAlgHom p r (g₁ * g₂) =
      (polyRightAlgHom p r g₂).comp (polyRightAlgHom p r g₁) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_smul, mul_smul, smul_add] <;> ring

/-- The left $\mathbb{F}_{p^r}$-algebra action of $g \in \mathrm{SL}_2(\mathbb{F}_{p^r})$ on
$\mathbb{F}_{p^r}[x, y]$ obtained by composing the right action with $g^{-1}$. -/
noncomputable def polyAlgHom (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    MvPolynomial (Fin 2) (GaloisField p r) →ₐ[GaloisField p r]
      MvPolynomial (Fin 2) (GaloisField p r) :=
  polyRightAlgHom p r g⁻¹

@[simp]
theorem polyAlgHom_X_zero (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyAlgHom p r g (X 0) = (g⁻¹).1 0 0 • X 0 + (g⁻¹).1 0 1 • X 1 := by
  simp [polyAlgHom]

@[simp]
theorem polyAlgHom_X_one (p r : ℕ) [Fact p.Prime] (g : SL2 p r) :
    polyAlgHom p r g (X 1) = (g⁻¹).1 1 0 • X 0 + (g⁻¹).1 1 1 • X 1 := by
  simp [polyAlgHom]

theorem polyAlgHom_one (p r : ℕ) [Fact p.Prime] :
    polyAlgHom p r 1 = AlgHom.id (GaloisField p r) _ := by
  simp [polyAlgHom, polyRightAlgHom_one]

theorem polyAlgHom_mul (p r : ℕ) [Fact p.Prime] (g₁ g₂ : SL2 p r) :
    polyAlgHom p r (g₁ * g₂) = (polyAlgHom p r g₁).comp (polyAlgHom p r g₂) := by
  simp [polyAlgHom, _root_.mul_inv_rev, polyRightAlgHom_mul]

theorem polyRightAlgHom_isHomogeneous (p r n : ℕ) [Fact p.Prime] (g : SL2 p r)
    {f : MvPolynomial (Fin 2) (GaloisField p r)} (hf : f.IsHomogeneous n) :
    (polyRightAlgHom p r g f).IsHomogeneous n := by
  change f.IsWeightedHomogeneous 1 n at hf
  induction hf using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => simpa using MvPolynomial.isHomogeneous_zero (Fin 2) (GaloisField p r) n
  | add _ _ _ _ h1 h2 =>
    rw [map_add]
    exact MvPolynomial.IsHomogeneous.add h1 h2
  | monomial d c hd =>
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C]
    apply MvPolynomial.IsHomogeneous.C_mul
    rw [Finsupp.prod_of_support_subset (s := Finset.univ) _ (Finset.subset_univ _) _ (by simp)]
    rw [Fin.prod_univ_two, map_mul, map_pow, map_pow, polyRightAlgHom_X_zero,
      polyRightAlgHom_X_one]
    have hmdeg : d 0 + d 1 = n := by
      have hw : (Finsupp.weight 1 : (Fin 2 →₀ ℕ) →+ ℕ) d = n := hd
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hw
    rw [← hmdeg, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    refine MvPolynomial.IsHomogeneous.mul ?_ ?_
    · simpa only [one_mul] using
        ((MvPolynomial.isHomogeneous_C_mul_X _ (0 : Fin 2)).add
          (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 2))).pow (d 0)
    · simpa only [one_mul] using
        ((MvPolynomial.isHomogeneous_C_mul_X _ (0 : Fin 2)).add
          (MvPolynomial.isHomogeneous_C_mul_X _ (1 : Fin 2))).pow (d 1)

theorem polyAlgHom_isHomogeneous (p r n : ℕ) [Fact p.Prime] (g : SL2 p r)
    {f : MvPolynomial (Fin 2) (GaloisField p r)} (hf : f.IsHomogeneous n) :
    (polyAlgHom p r g f).IsHomogeneous n :=
  polyRightAlgHom_isHomogeneous p r n g⁻¹ hf

/-- The $\mathbb{F}_{p^r}\mathrm{SL}_2(p^r)$-representation $V_n(p^r)$ on homogeneous
polynomials of degree $n$ in $\mathbb{F}_{p^r}[x, y]$. -/
noncomputable def polyRep (p r n : ℕ) [Fact p.Prime] :
    Representation (GaloisField p r) (SL2 p r) (PolySpace p r n) where
  toFun g :=
    { toFun := fun f ↦ ⟨polyAlgHom p r g f.1, polyAlgHom_isHomogeneous p r n g f.2⟩
      map_add' := fun f₁ f₂ ↦ by ext1; exact map_add _ f₁.1 f₂.1
      map_smul' := fun c f ↦ by
        ext1
        exact AlgHom.map_smul_of_tower _ c f.1 }
  map_one' := by
    ext f
    simp [polyAlgHom_one]
  map_mul' g₁ g₂ := by
    ext f
    simp [polyAlgHom_mul]

@[simp]
theorem polyRep_apply_val (p r n : ℕ) [Fact p.Prime] (g : SL2 p r) (f : PolySpace p r n) :
    (polyRep p r n g f).1 = polyAlgHom p r g f.1 := by
  simp [polyRep]

/-- The representation $V_n(p^r)$ viewed as an $\mathbb{F}_p\mathrm{SL}_2(p^r)$-module via
restriction of scalars along $\mathbb{F}_p \hookrightarrow \mathbb{F}_{p^r}$. -/
noncomputable def polyRepFp (p r n : ℕ) [Fact p.Prime] :
    Representation (ZMod p) (SL2 p r) (PolySpace p r n) :=
  (polyRep p r n).restrictScalars (ZMod p)

@[simp]
theorem polyRepFp_apply (p r n : ℕ) [Fact p.Prime] (g : SL2 p r) (f : PolySpace p r n) :
    polyRepFp p r n g f = polyRep p r n g f := by
  simp [polyRepFp, Representation.restrictScalars_apply]

/-- The dual $\mathbb{F}_{p^r}\mathrm{SL}_2(p^r)$-representation
$\Lambda(p^r) := V_p(p^r)^*$. -/
noncomputable def lambdaRep (p r : ℕ) [Fact p.Prime] :
    Representation (GaloisField p r) (SL2 p r)
      (Module.Dual (GaloisField p r) (PolySpace p r p)) :=
  (polyRep p r p).dual

theorem lambdaRep_def (p r : ℕ) [Fact p.Prime] :
    lambdaRep p r = (polyRep p r p).dual := by
  simp [lambdaRep]

/-- The module $\Lambda(p^r)$ viewed as an $\mathbb{F}_p\mathrm{SL}_2(p^r)$-module via
restriction of scalars along $\mathbb{F}_p \hookrightarrow \mathbb{F}_{p^r}$. -/
noncomputable def lambdaRepFp (p r : ℕ) [Fact p.Prime] :
    Representation (ZMod p) (SL2 p r)
      (Module.Dual (GaloisField p r) (PolySpace p r p)) :=
  (lambdaRep p r).restrictScalars (ZMod p)

@[simp]
theorem lambdaRepFp_apply (p r : ℕ) [Fact p.Prime] (g : SL2 p r)
    (φ : Module.Dual (GaloisField p r) (PolySpace p r p)) :
    lambdaRepFp p r g φ = (polyRep p r p).dual g φ := by
  simp [lambdaRepFp, lambdaRep, Representation.restrictScalars_apply]

/-- The monomial basis $e_k = x^{n-k} y^k$ ($0 \le k \le n$) of $V_n(p^r)$. -/
noncomputable def polyMonomial (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    PolySpace p r n :=
  ⟨X 0 ^ (n - k.1) * X 1 ^ k.1, by
    have h1 : ((X 0 : MvPolynomial (Fin 2) (GaloisField p r)) ^ (n - k.1)).IsHomogeneous
        (n - k.1) := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X (GaloisField p r) 0).pow (n - k.1)
    have h2 : ((X 1 : MvPolynomial (Fin 2) (GaloisField p r)) ^ k.1).IsHomogeneous k.1 := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X (GaloisField p r) 1).pow k.1
    have h := h1.mul h2
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp k.2)] at h⟩

@[simp]
theorem polyMonomial_val (p r n : ℕ) [Fact p.Prime] (k : Fin (n + 1)) :
    (polyMonomial p r n k).1 = X 0 ^ (n - k.1) * X 1 ^ k.1 := by
  simp [polyMonomial]

/-- The $n \times n$ lower-triangular Pascal matrix with $(i, j)$-entry $\binom{i}{j}$ for
$0$-indexed $i, j \in \mathrm{Fin}\,n$ (matching $\binom{i-1}{j-1}$ for $1$-indexed entries). -/
def pascalMatrix (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (Nat.choose i.1 j.1 : R)

@[simp]
theorem pascalMatrix_apply (R : Type*) [Semiring R] (n : ℕ) (i j : Fin n) :
    pascalMatrix R n i j = (Nat.choose i.1 j.1 : R) := by
  simp [pascalMatrix]

end PolynomialReps

end Papers.arxiv_2411_16379
