module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v3, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Papers.arxiv_2405_07002.ExponentLattice
public import Papers.arxiv_2405_07002.IntegralOrders
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
public import TauCeti.RingTheory.IntegralOrder.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.Idempotents.Primitive.Decomposition

/-!
# Corner Gluing and Order Unit Groups (`arXiv:2405.07002`, Section 4)

Formalizes corner rings, corner orders, the fiber-product gluing lemma (`\label{lemma:order}`),
and the full multi-step iterative correctness of the repaired order unit-group algorithm
(`\label{alg:unit_group_order}`) together with finite generation of the unit group of every order
from Section 4 of Martin Kreuzer and Florian Walsh, *Computing the unit group of a commutative
finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`).

## Main declarations

* `Papers.«arxiv-2405.07002».cornerOrder`, `Papers.«arxiv-2405.07002».cornerOrderProj`,
  `Papers.«arxiv-2405.07002».cornerIdeal`, `Papers.«arxiv-2405.07002».corner_isReduced`,
  `Papers.«arxiv-2405.07002».corner_module_finite_rat`,
  `Papers.«arxiv-2405.07002».cornerOrder_isOrder`,
  `Papers.«arxiv-2405.07002».primitive_corner_isField`,
  `Papers.«arxiv-2405.07002».primitive_cornerOrder_units_fg`: corner rings, corner orders, and
  number-field corner orders at primitive idempotents.
* `Papers.«arxiv-2405.07002».glueIdeal`, `Papers.«arxiv-2405.07002».glueIdeal_def`,
  `Papers.«arxiv-2405.07002».glueHomLeft`, `Papers.«arxiv-2405.07002».glueHomRight`,
  `Papers.«arxiv-2405.07002».mem_order_add_iff_glueHom_eq`,
  `Papers.«arxiv-2405.07002».order_eq_fiber_product`,
  `Papers.«arxiv-2405.07002».order_units_fiber_product`,
  `Papers.«arxiv-2405.07002».order_units_step_exponentLattice`: fiber-product characterization of
  orders and unit groups along complementary idempotents $e_1 + e_2 = 1$, and single-step
  unit-group gluing via exponent lattices.
* `Papers.«arxiv-2405.07002».partialIdem`, `Papers.«arxiv-2405.07002».partialIdem_isIdempotentElem`,
  `Papers.«arxiv-2405.07002».cornerOrder_of_subIdem_equiv`,
  `Papers.«arxiv-2405.07002».order_units_partial_step_exponentLattice`,
  `Papers.«arxiv-2405.07002».order_units_algorithm_correct`,
  `Papers.«arxiv-2405.07002».order_units_fg`: multi-step iterative correctness of the repaired
  Algorithm `\label{alg:unit_group_order}` (forming the gluing ideal inside
  $\mathcal{O}_j = (f + e_j)\mathcal{O}$) and finite generation of $\mathcal{O}^\times$ for every
  order $\mathcal{O}$ in a reduced finite-dimensional $\mathbb{Q}$-algebra.

## Source correspondence

* `unit_group_paper.tex`, Section 4 (`arXiv:2405.07002`):
  * Lemma (`\label{lemma:order}`, lines 667–681): `cornerOrder`, `cornerOrderProj`, `cornerIdeal`,
    `cornerOrder_isOrder`, `primitive_corner_isField`, `glueIdeal`, `glueHomLeft`, `glueHomRight`,
    `order_eq_fiber_product`, `order_units_fiber_product`.
  * Algorithm (`\label{alg:unit_group_order}`, lines 690–726): `order_units_step_exponentLattice`,
    `partialIdem`, `order_units_partial_step_exponentLattice`, `order_units_algorithm_correct`,
    `order_units_fg`.

## Formalization notes

* In Algorithm `\label{alg:unit_group_order}` (lines 697–707 of `arXiv:2405.07002`), for
  $m \ge 3$ and $2 \le j < m$, Step 5 forms the gluing ideal
  $J = (f\mathcal{O} \cap \mathcal{O}) + (e_j\mathcal{O} \cap \mathcal{O})$ in $\mathcal{O}$
  rather than inside the partial corner order $\mathcal{O}_j = (f + e_j)\mathcal{O}$. Because
  $f + e_j \neq 1$ in $A$ for $j < m$, Lemma `\label{lemma:order}` applies inside
  $(f + e_j)A$ with order $\mathcal{O}_j$ and gluing ideal
  $J_j = (f\mathcal{O}_j \cap \mathcal{O}_j) + (e_j\mathcal{O}_j \cap \mathcal{O}_j)$, as
  formalized in `order_units_algorithm_correct`.
-/

public section

namespace Papers.arxiv_2405_07002

/-! ### Corner rings, corner orders, and Lemma `\label{lemma:order}` -/

section CornerRingsAndGluing

/-- Scalar tower `ℤ → ℚ → he.Corner` for an idempotent `e` in a commutative `ℚ`-algebra `A`,
compatible with `TauCeti`'s `IsIdempotentElem.Corner.instAlgebra`. -/
theorem isScalarTower_int_rat_corner {A : Type*} [CommRing A] [Algebra ℚ A] {e : A}
    (he : IsIdempotentElem e) :
    @IsScalarTower ℤ ℚ he.Corner (Ring.toIntAlgebra ℚ).toSMul
      IsIdempotentElem.Corner.instAlgebra.toSMul IsIdempotentElem.Corner.instAlgebra.toSMul :=
  @IsScalarTower.of_algebraMap_eq ℤ ℚ he.Corner _ _ _ (Ring.toIntAlgebra ℚ)
    IsIdempotentElem.Corner.instAlgebra IsIdempotentElem.Corner.instAlgebra fun z ↦
    Subtype.ext <| by
      change z • e = (z : ℚ) • e
      rw [Int.cast_smul_eq_zsmul]

/-- The corner order `e𝒪` as a `ℤ`-subalgebra of the corner ring `he.Corner`.
Polymorphic in `[Algebra ℤ A]` so iterated corner orders `cornerOrder hf' (cornerOrder hg 𝒪)` use
the same `Algebra ℤ` instance without diamonds. -/
def cornerOrder {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) : Subalgebra ℤ he.Corner where
  carrier := {x : he.Corner | ∃ a ∈ 𝒪, e * a = x.1}
  mul_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, 𝒪.mul_mem ha hb, ?_⟩
    change e * (a * b) = x.1 * y.1
    rw [← hax, ← hby]
    calc e * (a * b) = (e * e) * (a * b) := by rw [he.eq]
      _ = (e * a) * (e * b) := by ring
  one_mem' := ⟨1, 𝒪.one_mem, mul_one e⟩
  add_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    exact ⟨a + b, 𝒪.add_mem ha hb, by change e * (a + b) = x.1 + y.1; rw [mul_add, hax, hby]⟩
  zero_mem' := ⟨0, 𝒪.zero_mem, mul_zero e⟩
  algebraMap_mem' n := ⟨algebraMap ℤ A n, 𝒪.algebraMap_mem n, by
    change e * algebraMap ℤ A n = n • e
    rw [zsmul_eq_mul, mul_comm, eq_intCast (algebraMap ℤ A) n]⟩

instance cornerOrder.instCommRing {A : Type*} [CommRing A] [Algebra ℤ A] {e : A}
    (he : IsIdempotentElem e) (𝒪 : Subalgebra ℤ A) : CommRing (cornerOrder he 𝒪) :=
  @Subalgebra.toCommRing ℤ he.Corner Int.instCommRing _ IsIdempotentElem.Corner.instAlgebra
    (cornerOrder he 𝒪)

@[simp]
theorem mem_cornerOrder_iff {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) (x : he.Corner) :
    x ∈ cornerOrder he 𝒪 ↔ ∃ a ∈ 𝒪, e * a = x.1 :=
  Iff.rfl

/-- The canonical projection `𝒪 →+* e𝒪` sending `a ↦ e * a`. -/
def cornerOrderProj {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) : 𝒪 →+* cornerOrder he 𝒪 where
  toFun a :=
    ⟨⟨e * (a : A), (Subsemigroup.mem_corner_iff he).mpr
        ⟨by rw [← mul_assoc, he.eq], by rw [mul_right_comm, he.eq]⟩⟩,
      ⟨(a : A), a.2, rfl⟩⟩
  map_one' := Subtype.ext <| Subtype.ext (mul_one e)
  map_mul' a b := Subtype.ext <| Subtype.ext (by
    change e * ((a : A) * (b : A)) = (e * (a : A)) * (e * (b : A))
    calc e * ((a : A) * (b : A)) = (e * e) * ((a : A) * (b : A)) := by rw [he.eq]
      _ = (e * (a : A)) * (e * (b : A)) := by ring)
  map_zero' := Subtype.ext <| Subtype.ext (mul_zero e)
  map_add' a b := Subtype.ext <| Subtype.ext (mul_add e (a : A) (b : A))

@[simp]
theorem coe_cornerOrderProj {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) (a : 𝒪) :
    ((cornerOrderProj he 𝒪 a : cornerOrder he 𝒪).1).1 = e * (a : A) := by
  simp [cornerOrderProj]

/-- The projection `𝒪 →+* cornerOrder he 𝒪` is surjective. -/
theorem cornerOrderProj_surjective {A : Type*} [CommRing A] [Algebra ℤ A] {e : A}
    (he : IsIdempotentElem e) (𝒪 : Subalgebra ℤ A) :
    Function.Surjective (cornerOrderProj he 𝒪) := by
  rintro ⟨x, a, ha, hax⟩
  exact ⟨⟨a, ha⟩, Subtype.ext <| Subtype.ext hax⟩

/-- The ideal `e𝒪 ∩ 𝒪` inside `𝒪`, consisting of all `a ∈ 𝒪` fixed by multiplication by `e`. -/
def cornerIdeal {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (_he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) : Ideal 𝒪 where
  carrier := {a : 𝒪 | e * (a : A) = (a : A)}
  add_mem' {a b} ha hb := by
    change e * ((a : A) + (b : A)) = (a : A) + (b : A); rw [mul_add, ha, hb]
  zero_mem' := mul_zero e
  smul_mem' c a ha := by
    change e * ((c : A) * (a : A)) = (c : A) * (a : A); rw [mul_left_comm, ha]

@[simp]
theorem mem_cornerIdeal_iff {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (𝒪 : Subalgebra ℤ A) (a : 𝒪) :
    a ∈ cornerIdeal he 𝒪 ↔ e * (a : A) = (a : A) :=
  Iff.rfl

/-- Membership in `cornerIdeal he 𝒪` coincides with membership in `e𝒪 ∩ 𝒪`. -/
theorem mem_cornerIdeal_iff_exists {A : Type*} [CommRing A] [Algebra ℤ A] {e : A}
    (he : IsIdempotentElem e) (𝒪 : Subalgebra ℤ A) (a : 𝒪) :
    a ∈ cornerIdeal he 𝒪 ↔ ∃ b ∈ 𝒪, e * b = (a : A) :=
  ⟨fun ha ↦ ⟨a.1, a.2, ha⟩,
    fun ⟨_, _, hb⟩ ↦ by change e * (a : A) = (a : A); rw [← hb, ← mul_assoc, he.eq]⟩

/-- Any corner ring of a reduced commutative ring is reduced. -/
theorem corner_isReduced {A : Type*} [CommRing A] [IsReduced A] {e : A}
    (he : IsIdempotentElem e) : IsReduced he.Corner := by
  refine ⟨fun x ⟨k, hxk⟩ ↦ ?_⟩
  cases k with
  | zero =>
    have h10 : (1 : he.Corner) = 0 := by simpa using hxk
    rw [← mul_one x, h10, mul_zero]
  | succ k =>
    have hpow : ∀ m : ℕ, (x ^ (m + 1) : he.Corner).1 = x.1 ^ (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul : (x ^ (m + 1 + 1) : he.Corner).1 = (x ^ (m + 1) : he.Corner).1 * x.1 := rfl
        rw [hmul, ih, ← pow_succ]
    exact Subtype.ext (IsReduced.eq_zero x.1 ⟨k + 1, by rw [← hpow k, hxk]; rfl⟩)

private def cornerProjRat {A : Type*} [CommRing A] [Algebra ℚ A] {e : A}
    (he : IsIdempotentElem e) : A →ₗ[ℚ] he.Corner where
  toFun a := ⟨e * a, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← mul_assoc, he.eq], by rw [mul_right_comm, he.eq]⟩⟩
  map_add' a b := Subtype.ext (mul_add e a b)
  map_smul' q a := Subtype.ext (mul_smul_comm q e a)

private lemma cornerProjRat_surjective {A : Type*} [CommRing A] [Algebra ℚ A] {e : A}
    (he : IsIdempotentElem e) : Function.Surjective (cornerProjRat he) :=
  fun x ↦ ⟨x.1, Subtype.ext ((Subsemigroup.mem_corner_iff he).mp x.2).1⟩

/-- Any corner ring of a finite-dimensional `ℚ`-algebra is finite-dimensional over `ℚ`. -/
theorem corner_module_finite_rat {A : Type*} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A]
    {e : A} (he : IsIdempotentElem e) : Module.Finite ℚ he.Corner :=
  Module.Finite.of_surjective (cornerProjRat he) (cornerProjRat_surjective he)

/-- If `𝒪` is a `ℤ`-order in a `ℚ`-algebra `A`, then `cornerOrder he 𝒪` is a `ℤ`-order in
`he.Corner`. -/
theorem cornerOrder_isOrder {A : Type*} [CommRing A] [Algebra ℚ A] {e : A}
    (he : IsIdempotentElem e) {𝒪 : Subalgebra ℤ A}
    (h𝒪 : TauCeti.IntegralOrder.IsOrder ℚ 𝒪) :
    TauCeti.IntegralOrder.IsOrder ℚ (cornerOrder he 𝒪) := by
  rw [TauCeti.IntegralOrder.isOrder_iff]
  rw [TauCeti.IntegralOrder.isOrder_iff] at h𝒪
  have : Module.Finite ℤ 𝒪 := h𝒪.1
  let f : 𝒪 →ₗ[ℤ] cornerOrder he 𝒪 :=
    { toFun := cornerOrderProj he 𝒪
      map_add' := (cornerOrderProj he 𝒪).map_add
      map_smul' := fun z a ↦ Subtype.ext <| Subtype.ext <| by
        change e * (z • (a : A)) = z • (e * (a : A)); rw [mul_smul_comm] }
  refine ⟨Module.Finite.of_surjective f (cornerOrderProj_surjective he 𝒪), ?_⟩
  have himg : (cornerProjRat he) '' (𝒪 : Set A) = (cornerOrder he 𝒪 : Set he.Corner) := by
    ext x
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩,
      by rintro ⟨a, ha, hax⟩; exact ⟨a, ha, Subtype.ext hax⟩⟩
  rw [← himg, ← Submodule.map_span, h𝒪.2, Submodule.map_top,
    LinearMap.range_eq_top.mpr (cornerProjRat_surjective he)]

/-- For a primitive idempotent `e` in a reduced finite-dimensional `ℚ`-algebra `A`, the corner
ring `he.Corner` is a field. -/
theorem primitive_corner_isField {A : Type*} [CommRing A] [Algebra ℚ A] [IsReduced A]
    [Module.Finite ℚ A] {e : A} (he : TauCeti.IsPrimitiveIdempotent e) :
    IsField he.isIdempotentElem.Corner := by
  classical
  have : IsReduced he.isIdempotentElem.Corner := corner_isReduced he.isIdempotentElem
  have : Module.Finite ℚ he.isIdempotentElem.Corner := corner_module_finite_rat he.isIdempotentElem
  let hst : @IsScalarTower ℚ he.isIdempotentElem.Corner he.isIdempotentElem.Corner
      IsIdempotentElem.Corner.instSMul inferInstance inferInstance :=
    ⟨fun q x y ↦ smul_mul_assoc q x y⟩
  have : IsArtinianRing he.isIdempotentElem.Corner :=
    @IsArtinianRing.of_finite ℚ he.isIdempotentElem.Corner _ _
      (IsIdempotentElem.Corner.instModule) hst inferInstance this
  have : Nontrivial he.isIdempotentElem.Corner :=
    ⟨⟨1, 0, fun h ↦ he.ne_zero (congrArg Subtype.val h)⟩⟩
  have hidem : ∀ f : he.isIdempotentElem.Corner, IsIdempotentElem f → f = 0 ∨ f = 1 := fun f hf ↦ by
    have hmul := (Subsemigroup.mem_corner_iff he.isIdempotentElem).mp f.2
    exact (he.eq_zero_or_eq (congrArg Subtype.val hf.eq) hmul.1 hmul.2).imp Subtype.ext Subtype.ext
  obtain ⟨M₀, hM₀⟩ := Ideal.exists_maximal he.isIdempotentElem.Corner
  let m₀ : MaximalSpectrum he.isIdempotentElem.Corner := ⟨M₀, hM₀⟩
  have hsub : Subsingleton (MaximalSpectrum he.isIdempotentElem.Corner) := ⟨fun m₁ m₂ ↦ by
    by_contra hne12
    let ePi := IsArtinianRing.equivPi he.isIdempotentElem.Corner
    let s₁ : ∀ m : MaximalSpectrum he.isIdempotentElem.Corner,
        he.isIdempotentElem.Corner ⧸ m.asIdeal :=
      Pi.single (M := fun m : MaximalSpectrum he.isIdempotentElem.Corner ↦
        he.isIdempotentElem.Corner ⧸ m.asIdeal) m₁ 1
    let f : he.isIdempotentElem.Corner := ePi.symm s₁
    have hf_idem : IsIdempotentElem f := by
      have hsingle : IsIdempotentElem s₁ := by
        ext m; by_cases h : m = m₁
        · subst h; simp [s₁]
        · simp [s₁, h]
      exact hsingle.map ePi.symm
    rcases hidem f hf_idem with hf0 | hf1
    · have hval := congrArg (fun x ↦ ePi x m₁) hf0
      simp only [f, map_zero, Pi.zero_apply, AlgEquiv.apply_symm_apply, s₁,
        Pi.single_eq_same] at hval
      have : Nontrivial (he.isIdempotentElem.Corner ⧸ m₁.asIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr m₁.isMaximal.ne_top
      exact one_ne_zero hval
    · have hval := congrArg (fun x ↦ ePi x m₂) hf1
      simp only [f, map_one, Pi.one_apply, AlgEquiv.apply_symm_apply, s₁,
        Pi.single_eq_of_ne (Ne.symm hne12)] at hval
      have : Nontrivial (he.isIdempotentElem.Corner ⧸ m₂.asIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr m₂.isMaximal.ne_top
      exact zero_ne_one hval⟩
  have : Unique (MaximalSpectrum he.isIdempotentElem.Corner) :=
    { default := m₀, uniq := fun m ↦ Subsingleton.elim m m₀ }
  let eB : he.isIdempotentElem.Corner ≃+*
      (he.isIdempotentElem.Corner ⧸
        (default : MaximalSpectrum he.isIdempotentElem.Corner).asIdeal) :=
    (IsArtinianRing.equivPi he.isIdempotentElem.Corner).toRingEquiv.trans (RingEquiv.piUnique _)
  have : (default : MaximalSpectrum he.isIdempotentElem.Corner).asIdeal.IsMaximal :=
    (default : MaximalSpectrum he.isIdempotentElem.Corner).isMaximal
  exact eB.toMulEquiv.isField (Ideal.Quotient.field _).toIsField

/-- For a primitive idempotent `e` in a reduced finite-dimensional `ℚ`-algebra `A` and an order
`𝒪` in `A`, the corner order `cornerOrder he.isIdempotentElem 𝒪` is an integral finite
`ℤ`-algebra, hence has a finitely generated unit group. -/
theorem primitive_cornerOrder_units_fg {A : Type*} [CommRing A] [Algebra ℚ A] [IsReduced A]
    [Module.Finite ℚ A] {e : A} (he : TauCeti.IsPrimitiveIdempotent e) {𝒪 : Subalgebra ℤ A}
    (h𝒪 : TauCeti.IntegralOrder.IsOrder ℚ 𝒪) :
    Group.FG (cornerOrder he.isIdempotentElem 𝒪)ˣ := by
  have : IsDomain he.isIdempotentElem.Corner := (primitive_corner_isField he).isDomain
  have : Module.Finite ℤ 𝒪 := h𝒪.finite
  have hfin : @Module.Finite ℤ (cornerOrder he.isIdempotentElem 𝒪) _ _
      (AddCommGroup.toIntModule _) := by
    let f : 𝒪 →ₗ[ℤ] cornerOrder he.isIdempotentElem 𝒪 :=
      { toFun := cornerOrderProj he.isIdempotentElem 𝒪
        map_add' := (cornerOrderProj he.isIdempotentElem 𝒪).map_add
        map_smul' := fun z a ↦ Subtype.ext <| Subtype.ext <| by
          change e * (z • (a : A)) = z • (e * (a : A)); rw [mul_smul_comm] }
    have hf : Module.Finite ℤ (cornerOrder he.isIdempotentElem 𝒪) :=
      Module.Finite.of_surjective f (cornerOrderProj_surjective he.isIdempotentElem 𝒪)
    have hmod_eq : (inferInstance : Module ℤ (cornerOrder he.isIdempotentElem 𝒪)) =
        AddCommGroup.toIntModule _ := Subsingleton.elim _ _
    exact hmod_eq ▸ hf
  exact @integral_finite_int_algebra_units_fg (cornerOrder he.isIdempotentElem 𝒪) _ _ hfin

/-- The gluing ideal `J = (e₁𝒪 ∩ 𝒪) + (e₂𝒪 ∩ 𝒪)` inside `𝒪` (`\label{lemma:order}`). -/
def glueIdeal {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A} (he₁ : IsIdempotentElem e₁)
    (he₂ : IsIdempotentElem e₂) (𝒪 : Subalgebra ℤ A) : Ideal 𝒪 :=
  cornerIdeal he₁ 𝒪 ⊔ cornerIdeal he₂ 𝒪

/-- Definitional unfolding of `glueIdeal`. -/
theorem glueIdeal_def {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (𝒪 : Subalgebra ℤ A) :
    glueIdeal he₁ he₂ 𝒪 = cornerIdeal he₁ 𝒪 ⊔ cornerIdeal he₂ 𝒪 := by
  rfl

/-- The kernel of `cornerOrderProj he₁ 𝒪` is `cornerIdeal he₂ 𝒪` when `e₁ + e₂ = 1` and
`e₁ * e₂ = 0`. -/
theorem ker_cornerOrderProj_eq_cornerIdeal {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) :
    RingHom.ker (cornerOrderProj he₁ 𝒪) = cornerIdeal he₂ 𝒪 := by
  ext a
  simp only [RingHom.mem_ker, mem_cornerIdeal_iff]
  constructor
  · intro ha
    have h0 : e₁ * (a : A) = 0 := congrArg (fun x : cornerOrder he₁ 𝒪 ↦ x.1.1) ha
    calc e₂ * (a : A) = (e₁ + e₂) * (a : A) := by rw [add_mul, h0, zero_add]
      _ = (a : A) := by rw [hsum, one_mul]
  · intro ha
    apply Subtype.ext; apply Subtype.ext
    change e₁ * (a : A) = 0
    rw [← ha, ← mul_assoc, hmul, zero_mul]

/-- The left gluing ring homomorphism `φ₁ : e₁𝒪 →+* 𝒪 ⧸ J` sending `e₁a ↦ a + J`
(`\label{lemma:order}`). -/
noncomputable def glueHomLeft {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) :
    cornerOrder he₁ 𝒪 →+* 𝒪 ⧸ glueIdeal he₁ he₂ 𝒪 :=
  (Ideal.Quotient.lift (RingHom.ker (cornerOrderProj he₁ 𝒪))
      (Ideal.Quotient.mk (glueIdeal he₁ he₂ 𝒪)) fun a ha ↦ by
        rw [ker_cornerOrderProj_eq_cornerIdeal he₁ he₂ hsum hmul 𝒪] at ha
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ha)).comp
    (RingHom.quotientKerEquivOfSurjective (cornerOrderProj_surjective he₁ 𝒪)).symm.toRingHom

@[simp]
theorem glueHomLeft_proj {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) (a : 𝒪) :
    glueHomLeft he₁ he₂ hsum hmul 𝒪 (cornerOrderProj he₁ 𝒪 a) =
      Ideal.Quotient.mk (glueIdeal he₁ he₂ 𝒪) a := by
  dsimp [glueHomLeft]
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl

/-- The right gluing ring homomorphism `φ₂ : e₂𝒪 →+* 𝒪 ⧸ J` sending `e₂a ↦ a + J`
(`\label{lemma:order}`). -/
noncomputable def glueHomRight {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) :
    cornerOrder he₂ 𝒪 →+* 𝒪 ⧸ glueIdeal he₁ he₂ 𝒪 :=
  (Ideal.Quotient.lift (RingHom.ker (cornerOrderProj he₂ 𝒪))
      (Ideal.Quotient.mk (glueIdeal he₁ he₂ 𝒪)) fun a ha ↦ by
        rw [ker_cornerOrderProj_eq_cornerIdeal he₂ he₁ (by rwa [add_comm]) (by rwa [mul_comm]) 𝒪]
          at ha
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left ha)).comp
    (RingHom.quotientKerEquivOfSurjective (cornerOrderProj_surjective he₂ 𝒪)).symm.toRingHom

@[simp]
theorem glueHomRight_proj {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) (a : 𝒪) :
    glueHomRight he₁ he₂ hsum hmul 𝒪 (cornerOrderProj he₂ 𝒪 a) =
      Ideal.Quotient.mk (glueIdeal he₁ he₂ 𝒪) a := by
  dsimp [glueHomRight]
  rw [RingHom.quotientKerEquivOfSurjective_symm_apply]; rfl

/-- Elementwise fiber-product criterion (`\label{lemma:order}`): for `a₁ ∈ e₁𝒪` and `a₂ ∈ e₂𝒪`,
the sum `a₁ + a₂` belongs to `𝒪` if and only if `φ₁(a₁) = φ₂(a₂)` in `𝒪 ⧸ J`. -/
theorem mem_order_add_iff_glueHom_eq {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A)
    (a₁ : cornerOrder he₁ 𝒪) (a₂ : cornerOrder he₂ 𝒪) :
    (a₁.1.1 + a₂.1.1) ∈ 𝒪 ↔
      glueHomLeft he₁ he₂ hsum hmul 𝒪 a₁ = glueHomRight he₁ he₂ hsum hmul 𝒪 a₂ := by
  obtain ⟨x₁, rfl⟩ := cornerOrderProj_surjective he₁ 𝒪 a₁
  obtain ⟨x₂, rfl⟩ := cornerOrderProj_surjective he₂ 𝒪 a₂
  rw [coe_cornerOrderProj, coe_cornerOrderProj, glueHomLeft_proj, glueHomRight_proj]
  constructor
  · intro hmem
    let y : 𝒪 := ⟨e₁ * (x₁ : A) + e₂ * (x₂ : A), hmem⟩
    have hy₁ : cornerOrderProj he₁ 𝒪 y = cornerOrderProj he₁ 𝒪 x₁ := by
      apply Subtype.ext; apply Subtype.ext
      change e₁ * (e₁ * (x₁ : A) + e₂ * (x₂ : A)) = e₁ * (x₁ : A)
      rw [mul_add, ← mul_assoc, he₁.eq, ← mul_assoc, hmul, zero_mul, add_zero]
    have hy₂ : cornerOrderProj he₂ 𝒪 y = cornerOrderProj he₂ 𝒪 x₂ := by
      apply Subtype.ext; apply Subtype.ext
      change e₂ * (e₁ * (x₁ : A) + e₂ * (x₂ : A)) = e₂ * (x₂ : A)
      rw [mul_add, ← mul_assoc, mul_comm e₂ e₁, hmul, zero_mul, zero_add, ← mul_assoc, he₂.eq]
    rw [← glueHomLeft_proj he₁ he₂ hsum hmul 𝒪, ← hy₁, glueHomLeft_proj,
      ← glueHomRight_proj he₁ he₂ hsum hmul 𝒪, hy₂, glueHomRight_proj]
  · intro heq
    have hsub : x₁ - x₂ ∈ glueIdeal he₁ he₂ 𝒪 := Ideal.Quotient.eq.mp heq
    rw [glueIdeal, Submodule.mem_sup] at hsub
    rcases hsub with ⟨u, hu, v, hv, huv⟩
    have huA : e₁ * (u : A) = (u : A) := hu
    have hvA : e₂ * (v : A) = (v : A) := hv
    have huvA : (u : A) + (v : A) = (x₁ : A) - (x₂ : A) := congrArg Subtype.val huv
    have he₁diff : e₁ * ((x₁ : A) - (x₂ : A)) = (u : A) := by
      rw [← huvA, mul_add, huA, ← hvA, ← mul_assoc, hmul, zero_mul, add_zero]
    have hval : e₁ * (x₁ : A) + e₂ * (x₂ : A) = (u : A) + (x₂ : A) := by
      calc e₁ * (x₁ : A) + e₂ * (x₂ : A)
          = e₁ * ((x₁ : A) - (x₂ : A)) + (e₁ + e₂) * (x₂ : A) := by ring
        _ = (u : A) + (x₂ : A) := by rw [he₁diff, hsum, one_mul]
    rw [hval]
    exact 𝒪.add_mem u.2 x₂.2

/-- Lemma `\label{lemma:order}`: for complementary orthogonal idempotents `e₁ + e₂ = 1` in a
commutative ring `A` and any `ℤ`-subalgebra `𝒪 ⊆ A`,
`𝒪 = {a₁ + a₂ | a₁ ∈ e₁𝒪, a₂ ∈ e₂𝒪, φ₁(a₁) = φ₂(a₂)}`. -/
theorem order_eq_fiber_product {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A) :
    (𝒪 : Set A) =
      {x : A | ∃ (a₁ : cornerOrder he₁ 𝒪) (a₂ : cornerOrder he₂ 𝒪),
        glueHomLeft he₁ he₂ hsum hmul 𝒪 a₁ = glueHomRight he₁ he₂ hsum hmul 𝒪 a₂ ∧
        x = a₁.1.1 + a₂.1.1} := by
  ext x
  refine ⟨fun hx ↦ ⟨cornerOrderProj he₁ 𝒪 ⟨x, hx⟩, cornerOrderProj he₂ 𝒪 ⟨x, hx⟩,
      by rw [glueHomLeft_proj, glueHomRight_proj],
      by simp only [coe_cornerOrderProj]; rw [← add_mul, hsum, one_mul]⟩,
    fun ⟨a₁, a₂, heq, hx⟩ ↦ hx ▸ (mem_order_add_iff_glueHom_eq he₁ he₂ hsum hmul 𝒪 a₁ a₂).mpr heq⟩

private lemma corner_mul_zero_of_ortho {A : Type*} [CommRing A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (hmul : e₁ * e₂ = 0)
    (x : he₁.Corner) (y : he₂.Corner) : x.1 * y.1 = 0 := by
  have h1 : e₁ * x.1 = x.1 := ((Subsemigroup.mem_corner_iff he₁).mp x.2).1
  have h2 : e₂ * y.1 = y.1 := ((Subsemigroup.mem_corner_iff he₂).mp y.2).1
  rw [← h1, ← h2]
  calc e₁ * x.1 * (e₂ * y.1) = (e₁ * e₂) * (x.1 * y.1) := by ring
    _ = 0 := by rw [hmul, zero_mul]

/-- Unit-group fiber-product characterization from Lemma `\label{lemma:order}`: a pair of units
`(u₁, u₂) ∈ (e₁𝒪)ˣ × (e₂𝒪)ˣ` glues to a unit `u ∈ 𝒪ˣ` with `u = u₁ + u₂` in `A` if and only if
`φ₁(u₁) = φ₂(u₂)` in `(𝒪 ⧸ J)ˣ`. -/
theorem order_units_fiber_product {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A)
    (u₁ : (cornerOrder he₁ 𝒪)ˣ) (u₂ : (cornerOrder he₂ 𝒪)ˣ) :
    (∃ u : 𝒪ˣ, ((u : 𝒪) : A) = (u₁ : cornerOrder he₁ 𝒪).1.1 + (u₂ : cornerOrder he₂ 𝒪).1.1) ↔
      Units.map (glueHomLeft he₁ he₂ hsum hmul 𝒪).toMonoidHom u₁ =
        Units.map (glueHomRight he₁ he₂ hsum hmul 𝒪).toMonoidHom u₂ := by
  constructor
  · rintro ⟨u, hu⟩
    apply Units.ext
    change glueHomLeft he₁ he₂ hsum hmul 𝒪 (u₁ : cornerOrder he₁ 𝒪) =
      glueHomRight he₁ he₂ hsum hmul 𝒪 (u₂ : cornerOrder he₂ 𝒪)
    rw [← mem_order_add_iff_glueHom_eq he₁ he₂ hsum hmul 𝒪, ← hu]
    exact (u : 𝒪).2
  · intro heq
    have hval : glueHomLeft he₁ he₂ hsum hmul 𝒪 (u₁ : cornerOrder he₁ 𝒪) =
        glueHomRight he₁ he₂ hsum hmul 𝒪 (u₂ : cornerOrder he₂ 𝒪) := congrArg Units.val heq
    have hinv_u : Units.map (glueHomLeft he₁ he₂ hsum hmul 𝒪).toMonoidHom u₁⁻¹ =
        Units.map (glueHomRight he₁ he₂ hsum hmul 𝒪).toMonoidHom u₂⁻¹ := by
      rw [map_inv, map_inv, heq]
    have hinv :
        glueHomLeft he₁ he₂ hsum hmul 𝒪 ((u₁⁻¹ : (cornerOrder he₁ 𝒪)ˣ) : cornerOrder he₁ 𝒪) =
        glueHomRight he₁ he₂ hsum hmul 𝒪 ((u₂⁻¹ : (cornerOrder he₂ 𝒪)ˣ) : cornerOrder he₂ 𝒪) :=
      congrArg Units.val hinv_u
    let x : 𝒪 := ⟨_, (mem_order_add_iff_glueHom_eq he₁ he₂ hsum hmul 𝒪 _ _).mpr hval⟩
    let y : 𝒪 := ⟨_, (mem_order_add_iff_glueHom_eq he₁ he₂ hsum hmul 𝒪 _ _).mpr hinv⟩
    have hxy : x * y = 1 := by
      apply Subtype.ext
      change ((u₁ : cornerOrder he₁ 𝒪).1.1 + (u₂ : cornerOrder he₂ 𝒪).1.1) *
        (((u₁⁻¹ : (cornerOrder he₁ 𝒪)ˣ) : cornerOrder he₁ 𝒪).1.1 +
          ((u₂⁻¹ : (cornerOrder he₂ 𝒪)ˣ) : cornerOrder he₂ 𝒪).1.1) = 1
      have h11 : (u₁ : cornerOrder he₁ 𝒪).1.1 *
          ((u₁⁻¹ : (cornerOrder he₁ 𝒪)ˣ) : cornerOrder he₁ 𝒪).1.1 = e₁ :=
        congrArg (fun z : cornerOrder he₁ 𝒪 ↦ z.1.1) u₁.mul_inv
      have h22 : (u₂ : cornerOrder he₂ 𝒪).1.1 *
          ((u₂⁻¹ : (cornerOrder he₂ 𝒪)ˣ) : cornerOrder he₂ 𝒪).1.1 = e₂ :=
        congrArg (fun z : cornerOrder he₂ 𝒪 ↦ z.1.1) u₂.mul_inv
      have h12 := corner_mul_zero_of_ortho he₁ he₂ hmul (u₁ : cornerOrder he₁ 𝒪).1
        ((u₂⁻¹ : (cornerOrder he₂ 𝒪)ˣ) : cornerOrder he₂ 𝒪).1
      have h21 := corner_mul_zero_of_ortho he₂ he₁ (by rwa [mul_comm]) (u₂ : cornerOrder he₂ 𝒪).1
        ((u₁⁻¹ : (cornerOrder he₁ 𝒪)ˣ) : cornerOrder he₁ 𝒪).1
      rw [mul_add, add_mul, add_mul, h11, h22, h12, h21, add_zero, zero_add, hsum]
    exact ⟨⟨x, y, hxy, by rwa [mul_comm]⟩, rfl⟩

private lemma exists_prod_zpow_eq_of_closure_range_eq_top {G : Type*} [CommGroup G] {k : ℕ}
    (g : Fin k → G) (hg : Subgroup.closure (Set.range g) = ⊤) (x : G) :
    ∃ c : Fin k → ℤ, ∏ i, g i ^ c i = x := by
  let H : Subgroup G :=
    { carrier := {y : G | ∃ c : Fin k → ℤ, ∏ i, g i ^ c i = y}
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [zpow_add, Finset.prod_mul_distrib]⟩
      one_mem' := ⟨0, by simp⟩
      inv_mem' := by rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [zpow_neg, Finset.prod_inv_distrib]⟩ }
  have hle : Subgroup.closure (Set.range g) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_⟩
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact hle (by rw [hg]; exact Subgroup.mem_top x)

/-- Single-step unit-group gluing via exponent lattices (`\label{alg:unit_group_order}` proof):
given generators `g` of `(e₁𝒪)ˣ`, generators `h` of `(e₂𝒪)ˣ`, and any `ℤ`-generating set `B` of
the exponent lattice of `(φ₁(g₁), …, φ₁(gₖ), φ₂(h₁)⁻¹, …, φ₂(hₗ)⁻¹)` in `𝒪 ⧸ J`, each `b ∈ B`
determines a unique unit `u_b ∈ 𝒪ˣ` and `{u_b | b ∈ B}` generates `𝒪ˣ`. -/
theorem order_units_step_exponentLattice {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hsum : e₁ + e₂ = 1) (hmul : e₁ * e₂ = 0) (𝒪 : Subalgebra ℤ A)
    {k l : ℕ} (g : Fin k → (cornerOrder he₁ 𝒪)ˣ) (h : Fin l → (cornerOrder he₂ 𝒪)ˣ)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (hh : Subgroup.closure (Set.range h) = ⊤)
    (B : Set (Fin (k + l) → ℤ))
    (hB : Submodule.span ℤ B =
      exponentLattice
        (Fin.append
          (Units.map (glueHomLeft he₁ he₂ hsum hmul 𝒪).toMonoidHom ∘ g)
          (fun j ↦ (Units.map (glueHomRight he₁ he₂ hsum hmul 𝒪).toMonoidHom (h j))⁻¹))) :
    (∀ b ∈ B, ∃! u : 𝒪ˣ,
      ((u : 𝒪) : A) =
        ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder he₁ 𝒪)ˣ) :
          cornerOrder he₁ 𝒪).1.1 +
        ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he₂ 𝒪)ˣ) :
          cornerOrder he₂ 𝒪).1.1) ∧
    Subgroup.closure
      {u : 𝒪ˣ | ∃ b ∈ B,
        ((u : 𝒪) : A) =
          ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder he₁ 𝒪)ˣ) :
            cornerOrder he₁ 𝒪).1.1 +
          ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he₂ 𝒪)ˣ) :
            cornerOrder he₂ 𝒪).1.1} = ⊤ := by
  let φ₁ := Units.map (glueHomLeft he₁ he₂ hsum hmul 𝒪).toMonoidHom
  let φ₂ := Units.map (glueHomRight he₁ he₂ hsum hmul 𝒪).toMonoidHom
  let tuple : Fin (k + l) → (𝒪 ⧸ glueIdeal he₁ he₂ 𝒪)ˣ :=
    Fin.append (φ₁ ∘ g) (fun j ↦ (φ₂ (h j))⁻¹)
  let u₁ (c : Fin (k + l) → ℤ) : (cornerOrder he₁ 𝒪)ˣ := ∏ i : Fin k, g i ^ c (Fin.castAdd l i)
  let u₂ (c : Fin (k + l) → ℤ) : (cornerOrder he₂ 𝒪)ˣ := ∏ j : Fin l, h j ^ c (Fin.natAdd k j)
  have hlat_iff : ∀ c : Fin (k + l) → ℤ,
      c ∈ exponentLattice tuple ↔ φ₁ (u₁ c) = φ₂ (u₂ c) := fun c ↦ by
    rw [mem_exponentLattice_iff, Fin.prod_univ_add]
    have hL : ∏ i : Fin k, tuple (Fin.castAdd l i) ^ c (Fin.castAdd l i) = φ₁ (u₁ c) := by
      simp only [tuple, Fin.append_left, Function.comp_apply, u₁, map_prod, map_zpow]
    have hR : ∏ j : Fin l, tuple (Fin.natAdd k j) ^ c (Fin.natAdd k j) = (φ₂ (u₂ c))⁻¹ := by
      simp only [tuple, Fin.append_right, u₂, map_prod, map_zpow, inv_zpow]
      exact Finset.prod_inv_distrib (s := Finset.univ)
        (f := fun j : Fin l ↦ φ₂ (h j) ^ c (Fin.natAdd k j))
    rw [hL, hR, mul_inv_eq_one]
  have huniq : ∀ c : Fin (k + l) → ℤ, c ∈ exponentLattice tuple →
      ∃! u : 𝒪ˣ, ((u : 𝒪) : A) = (u₁ c : cornerOrder he₁ 𝒪).1.1 +
        (u₂ c : cornerOrder he₂ 𝒪).1.1 := fun c hc ↦ by
    obtain ⟨u, hu⟩ := (order_units_fiber_product he₁ he₂ hsum hmul 𝒪 (u₁ c) (u₂ c)).mpr
      ((hlat_iff c).mp hc)
    exact ⟨u, hu, fun v hv ↦ Units.ext (Subtype.ext (hv.trans hu.symm))⟩
  refine ⟨fun b hb ↦ huniq b (hB ▸ Submodule.subset_span hb), eq_top_iff.mpr fun u _ ↦ ?_⟩
  let S : Subgroup 𝒪ˣ := Subgroup.closure
    {w : 𝒪ˣ | ∃ b ∈ B, ((w : 𝒪) : A) = (u₁ b : cornerOrder he₁ 𝒪).1.1 +
      (u₂ b : cornerOrder he₂ 𝒪).1.1}
  have hproj_eq : ∀ (w : 𝒪ˣ) (a₁ : (cornerOrder he₁ 𝒪)ˣ) (a₂ : (cornerOrder he₂ 𝒪)ˣ),
      ((w : 𝒪) : A) = (a₁ : cornerOrder he₁ 𝒪).1.1 + (a₂ : cornerOrder he₂ 𝒪).1.1 →
      Units.map (cornerOrderProj he₁ 𝒪).toMonoidHom w = a₁ ∧
      Units.map (cornerOrderProj he₂ 𝒪).toMonoidHom w = a₂ := fun w a₁ a₂ hw ↦
    ⟨Units.ext <| Subtype.ext <| Subtype.ext <| by
        change e₁ * ((w : 𝒪) : A) = (a₁ : cornerOrder he₁ 𝒪).1.1
        rw [hw, mul_add, he₁.mul_corner_val, ← he₂.mul_corner_val, ← mul_assoc, hmul,
          zero_mul, add_zero],
      Units.ext <| Subtype.ext <| Subtype.ext <| by
        change e₂ * ((w : 𝒪) : A) = (a₂ : cornerOrder he₂ 𝒪).1.1
        rw [hw, mul_add, ← he₁.mul_corner_val, ← mul_assoc, mul_comm e₂ e₁, hmul,
          zero_mul, zero_add, he₂.mul_corner_val]⟩
  have hmemS : ∀ c ∈ Submodule.span ℤ B, ∀ w : 𝒪ˣ,
      ((w : 𝒪) : A) = (u₁ c : cornerOrder he₁ 𝒪).1.1 + (u₂ c : cornerOrder he₂ 𝒪).1.1 →
      w ∈ S := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem b hb => intro w hw; exact Subgroup.subset_closure ⟨b, hb, hw⟩
    | zero =>
      intro w hw
      have hw1 : w = 1 := Units.ext (Subtype.ext (by
        rw [hw, show u₁ 0 = 1 by simp [u₁], show u₂ 0 = 1 by simp [u₂]]; exact hsum))
      exact hw1 ▸ S.one_mem
    | add c₁ c₂ hc₁ hc₂ ih₁ ih₂ =>
      intro w hw
      obtain ⟨w₁, hw₁, _⟩ := huniq c₁ (hB ▸ hc₁)
      obtain ⟨w₂, hw₂, _⟩ := huniq c₂ (hB ▸ hc₂)
      obtain ⟨h1a, h2a⟩ := hproj_eq w₁ (u₁ c₁) (u₂ c₁) hw₁
      obtain ⟨h1b, h2b⟩ := hproj_eq w₂ (u₁ c₂) (u₂ c₂) hw₂
      have hp1 : e₁ * (((w₁ * w₂ : 𝒪ˣ) : 𝒪) : A) = (u₁ (c₁ + c₂) : cornerOrder he₁ 𝒪).1.1 := by
        have h1 : Units.map (cornerOrderProj he₁ 𝒪).toMonoidHom (w₁ * w₂) = u₁ (c₁ + c₂) := by
          rw [map_mul, h1a, h1b]; simp [u₁, zpow_add, Finset.prod_mul_distrib]
        exact congrArg (fun x : (cornerOrder he₁ 𝒪)ˣ ↦ (x : cornerOrder he₁ 𝒪).1.1) h1
      have hp2 : e₂ * (((w₁ * w₂ : 𝒪ˣ) : 𝒪) : A) = (u₂ (c₁ + c₂) : cornerOrder he₂ 𝒪).1.1 := by
        have h2 : Units.map (cornerOrderProj he₂ 𝒪).toMonoidHom (w₁ * w₂) = u₂ (c₁ + c₂) := by
          rw [map_mul, h2a, h2b]; simp [u₂, zpow_add, Finset.prod_mul_distrib]
        exact congrArg (fun x : (cornerOrder he₂ 𝒪)ˣ ↦ (x : cornerOrder he₂ 𝒪).1.1) h2
      have hprod : (((w₁ * w₂ : 𝒪ˣ) : 𝒪) : A) =
          (u₁ (c₁ + c₂) : cornerOrder he₁ 𝒪).1.1 + (u₂ (c₁ + c₂) : cornerOrder he₂ 𝒪).1.1 := by
        rw [← hp1, ← hp2, ← add_mul, hsum, one_mul]
      exact (Units.ext (Subtype.ext (hw.trans hprod.symm))) ▸ S.mul_mem (ih₁ w₁ hw₁) (ih₂ w₂ hw₂)
    | smul z c hc ih =>
      intro w hw
      obtain ⟨w₀, hw₀, _⟩ := huniq c (hB ▸ hc)
      obtain ⟨hproj1, hproj2⟩ := hproj_eq w₀ (u₁ c) (u₂ c) hw₀
      have hp1 : e₁ * (((w₀ ^ z : 𝒪ˣ) : 𝒪) : A) = (u₁ (z • c) : cornerOrder he₁ 𝒪).1.1 := by
        have h1 : Units.map (cornerOrderProj he₁ 𝒪).toMonoidHom (w₀ ^ z) = u₁ (z • c) := by
          rw [map_zpow, hproj1]
          change (∏ i : Fin k, g i ^ c (Fin.castAdd l i)) ^ z =
            ∏ i : Fin k, g i ^ (z * c (Fin.castAdd l i))
          rw [← Finset.prod_zpow (fun i : Fin k ↦ g i ^ c (Fin.castAdd l i)) Finset.univ z]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_mul, mul_comm]
        exact congrArg (fun x : (cornerOrder he₁ 𝒪)ˣ ↦ (x : cornerOrder he₁ 𝒪).1.1) h1
      have hp2 : e₂ * (((w₀ ^ z : 𝒪ˣ) : 𝒪) : A) = (u₂ (z • c) : cornerOrder he₂ 𝒪).1.1 := by
        have h2 : Units.map (cornerOrderProj he₂ 𝒪).toMonoidHom (w₀ ^ z) = u₂ (z • c) := by
          rw [map_zpow, hproj2]
          change (∏ j : Fin l, h j ^ c (Fin.natAdd k j)) ^ z =
            ∏ j : Fin l, h j ^ (z * c (Fin.natAdd k j))
          rw [← Finset.prod_zpow (fun j : Fin l ↦ h j ^ c (Fin.natAdd k j)) Finset.univ z]
          exact Finset.prod_congr rfl fun j _ ↦ by rw [← zpow_mul, mul_comm]
        exact congrArg (fun x : (cornerOrder he₂ 𝒪)ˣ ↦ (x : cornerOrder he₂ 𝒪).1.1) h2
      have hzpow : (((w₀ ^ z : 𝒪ˣ) : 𝒪) : A) =
          (u₁ (z • c) : cornerOrder he₁ 𝒪).1.1 + (u₂ (z • c) : cornerOrder he₂ 𝒪).1.1 := by
        rw [← hp1, ← hp2, ← add_mul, hsum, one_mul]
      exact (Units.ext (Subtype.ext (hw.trans hzpow.symm))) ▸ S.zpow_mem (ih w₀ hw₀) z
  let w₁ : (cornerOrder he₁ 𝒪)ˣ := Units.map (cornerOrderProj he₁ 𝒪).toMonoidHom u
  let w₂ : (cornerOrder he₂ 𝒪)ˣ := Units.map (cornerOrderProj he₂ 𝒪).toMonoidHom u
  obtain ⟨c₁, hc₁⟩ := exists_prod_zpow_eq_of_closure_range_eq_top g hg w₁
  obtain ⟨c₂, hc₂⟩ := exists_prod_zpow_eq_of_closure_range_eq_top h hh w₂
  let c : Fin (k + l) → ℤ := Fin.append c₁ c₂
  have hu₁c : u₁ c = w₁ := by simpa [u₁, c, Fin.append_left] using hc₁
  have hu₂c : u₂ c = w₂ := by simpa [u₂, c, Fin.append_right] using hc₂
  have hu_eq : ((u : 𝒪) : A) =
      (u₁ c : cornerOrder he₁ 𝒪).1.1 + (u₂ c : cornerOrder he₂ 𝒪).1.1 := by
    rw [hu₁c, hu₂c]
    have hw1 : (w₁ : cornerOrder he₁ 𝒪).1.1 = e₁ * ((u : 𝒪) : A) := rfl
    have hw2 : (w₂ : cornerOrder he₂ 𝒪).1.1 = e₂ * ((u : 𝒪) : A) := rfl
    rw [hw1, hw2, ← add_mul, hsum, one_mul]
  exact hmemS c (by
    rw [hB, hlat_iff]
    exact (order_units_fiber_product he₁ he₂ hsum hmul 𝒪 (u₁ c) (u₂ c)).mp ⟨u, hu_eq⟩) u hu_eq

/-- The partial sum idempotent `e_0 + ⋯ + e_{k-1}` associated to a family `e : Fin m → A`. -/
def partialIdem {A : Type*} [CommRing A] {m : ℕ} (e : Fin m → A) (k : ℕ) : A :=
  ∑ i : Fin m with i.1 < k, e i

theorem partialIdem_zero {A : Type*} [CommRing A] {m : ℕ} (e : Fin m → A) :
    partialIdem e 0 = 0 := by simp [partialIdem]

theorem partialIdem_one {A : Type*} [CommRing A] {m : ℕ} (e : Fin m → A) (hm : 0 < m) :
    partialIdem e 1 = e ⟨0, hm⟩ := by
  unfold partialIdem
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · intro i hi hne; exfalso; rw [Finset.mem_filter] at hi
    exact hne (Fin.ext (Nat.lt_one_iff.mp hi.2))
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, hm⟩ : Fin m), Nat.zero_lt_one⟩) h

theorem partialIdem_succ {A : Type*} [CommRing A] {m : ℕ} (e : Fin m → A)
    {k : ℕ} (hk : k < m) : partialIdem e (k + 1) = partialIdem e k + e ⟨k, hk⟩ := by
  unfold partialIdem
  have hfilter : Finset.univ.filter (fun i : Fin m ↦ i.1 < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilter, Finset.sum_insert, add_comm]; simp

theorem partialIdem_full {A : Type*} [CommRing A] {m : ℕ} {e : Fin m → A}
    (he : CompleteOrthogonalIdempotents e) : partialIdem e m = 1 := by
  unfold partialIdem
  have hfilter : Finset.univ.filter (fun i : Fin m ↦ i.1 < m) = Finset.univ := by ext i; simp
  rw [hfilter, he.complete]

theorem partialIdem_isIdempotentElem {A : Type*} [CommRing A] {m : ℕ} {e : Fin m → A}
    (he : OrthogonalIdempotents e) (k : ℕ) : IsIdempotentElem (partialIdem e k) :=
  he.isIdempotentElem_sum

theorem partialIdem_mul_eq_zero {A : Type*} [CommRing A] {m : ℕ} {e : Fin m → A}
    (he : OrthogonalIdempotents e) {k : ℕ} (hk : k < m) :
    partialIdem e k * e ⟨k, hk⟩ = 0 := by
  unfold partialIdem; rw [mul_comm]; exact he.mul_sum_of_notMem (by simp)

/-- Transporting a corner order across an equality of idempotents. -/
def cornerOrderEquivOfEq {A : Type*} [CommRing A] [Algebra ℤ A] {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂) (heq : e₁ = e₂)
    (𝒪 : Subalgebra ℤ A) : cornerOrder he₁ 𝒪 ≃+* cornerOrder he₂ 𝒪 := by
  subst heq; exact RingEquiv.refl _

/-- For an idempotent `f` below `g` (`g * f = f`), viewing `f` as an idempotent `f'` inside the
corner ring `hg.Corner`, the iterated corner order `cornerOrder hf' (cornerOrder hg 𝒪)` is
canonically isomorphic to `cornerOrder hf 𝒪`. -/
def cornerOrder_of_subIdem_equiv {A : Type*} [CommRing A] [Algebra ℤ A] {f g : A}
    (hf : IsIdempotentElem f) (hg : IsIdempotentElem g) (hfg : g * f = f)
    (𝒪 : Subalgebra ℤ A) :
    let f' : hg.Corner := ⟨f, (Subsemigroup.mem_corner_iff hg).mpr ⟨hfg, by rwa [mul_comm]⟩⟩
    let hf' : IsIdempotentElem f' := Subtype.ext hf.eq
    cornerOrder hf' (cornerOrder hg 𝒪) ≃+* cornerOrder hf 𝒪 :=
  let f' : hg.Corner := ⟨f, (Subsemigroup.mem_corner_iff hg).mpr ⟨hfg, by rwa [mul_comm]⟩⟩
  let hf' : IsIdempotentElem f' := Subtype.ext hf.eq
  { toFun := fun x ↦
      ⟨⟨x.1.1.1, (Subsemigroup.mem_corner_iff hf).mpr
        ⟨congrArg Subtype.val ((Subsemigroup.mem_corner_iff hf').mp x.1.2).1,
          congrArg Subtype.val ((Subsemigroup.mem_corner_iff hf').mp x.1.2).2⟩⟩,
        by
          rcases x.2 with ⟨y, ⟨a, ha, hga⟩, hfy⟩
          refine ⟨a, ha, ?_⟩
          have h1 : f * y.1 = x.1.1.1 := congrArg Subtype.val hfy
          rw [← h1, ← hga, ← mul_assoc, mul_comm f g, hfg]⟩
    invFun := fun y ↦
      ⟨⟨⟨y.1.1, (Subsemigroup.mem_corner_iff hg).mpr
        ⟨by rw [← ((Subsemigroup.mem_corner_iff hf).mp y.1.2).1, ← mul_assoc, hfg],
          by rw [← ((Subsemigroup.mem_corner_iff hf).mp y.1.2).2, mul_assoc, mul_comm f g, hfg]⟩⟩,
        (Subsemigroup.mem_corner_iff hf').mpr
          ⟨Subtype.ext ((Subsemigroup.mem_corner_iff hf).mp y.1.2).1,
            Subtype.ext ((Subsemigroup.mem_corner_iff hf).mp y.1.2).2⟩⟩,
        by
          rcases y.2 with ⟨a, ha, hfa⟩
          refine ⟨⟨g * a, (Subsemigroup.mem_corner_iff hg).mpr
              ⟨by rw [← mul_assoc, hg.eq], by rw [mul_right_comm, hg.eq]⟩⟩,
            ⟨a, ha, rfl⟩, Subtype.ext ?_⟩
          change f * (g * a) = y.1.1
          rw [← mul_assoc, mul_comm f g, hfg, hfa]⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

/-- Corner order at the full idempotent `1` is canonically isomorphic to `𝒪`. -/
def cornerOrder_one_equiv {A : Type*} [CommRing A] [Algebra ℤ A] {e : A} (he : IsIdempotentElem e)
    (he1 : e = 1) (𝒪 : Subalgebra ℤ A) : cornerOrder he 𝒪 ≃+* 𝒪 := by
  subst he1
  exact
    { toFun := fun x ↦ ⟨x.1.1, by rcases x.2 with ⟨a, ha, hax⟩; rw [one_mul] at hax; exact hax ▸ ha⟩
      invFun := fun a ↦
        ⟨⟨(a : A), (Subsemigroup.mem_corner_iff he).mpr ⟨one_mul _, mul_one _⟩⟩,
          ⟨(a : A), a.2, one_mul _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Sum of two orthogonal idempotents is idempotent. -/
theorem isIdempotentElem_add_of_mul_zero {A : Type*} [CommRing A] {f e : A}
    (hf : IsIdempotentElem f) (he : IsIdempotentElem e) (hfe : f * e = 0) :
    IsIdempotentElem (f + e) := by
  change (f + e) * (f + e) = f + e
  rw [mul_add, add_mul, add_mul, hf.eq, he.eq, hfe, mul_comm e f, hfe, add_zero, zero_add]

/-- Single-step gluing inside a partial corner order `(f + e)𝒪` (`\label{alg:unit_group_order}`,
repaired Step 5): if `f` and `e` are orthogonal idempotents in `A`, `𝒪_fe = cornerOrder hfe 𝒪` is
the corner order inside `(f + e)A`, `g` generates `(cornerOrder hf' 𝒪_fe)ˣ`, `h` generates
`(cornerOrder he' 𝒪_fe)ˣ`, and `B` spans the exponent lattice in `𝒪_fe ⧸ J_fe`, then the glued
elements form units of `𝒪_fe` generating `𝒪_feˣ`. -/
theorem order_units_partial_step_exponentLattice {A : Type*} [CommRing A] [Algebra ℤ A] {g0 : A}
    (hfe : IsIdempotentElem g0) (𝒪 : Subalgebra ℤ A)
    {f' e' : hfe.Corner} (hf' : IsIdempotentElem f') (he' : IsIdempotentElem e')
    (hsum' : f' + e' = 1) (hmul' : f' * e' = 0)
    {k l : ℕ} (g : Fin k → (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ)
    (h : Fin l → (cornerOrder he' (cornerOrder hfe 𝒪))ˣ)
    (hg : Subgroup.closure (Set.range g) = ⊤)
    (hh : Subgroup.closure (Set.range h) = ⊤)
    (B : Set (Fin (k + l) → ℤ))
    (hB : Submodule.span ℤ B =
      exponentLattice
        (Fin.append
          (Units.map (glueHomLeft hf' he' hsum' hmul' (cornerOrder hfe 𝒪)).toMonoidHom ∘ g)
          (fun j ↦ (Units.map (glueHomRight hf' he' hsum' hmul' (cornerOrder hfe 𝒪)).toMonoidHom
            (h j))⁻¹))) :
    (∀ b ∈ B, ∃! u : (cornerOrder hfe 𝒪)ˣ,
      ((u : cornerOrder hfe 𝒪) : hfe.Corner).1 =
        ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder hf' (cornerOrder hfe 𝒪)).1.1.1 +
        ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder he' (cornerOrder hfe 𝒪)).1.1.1) ∧
    Subgroup.closure
      {u : (cornerOrder hfe 𝒪)ˣ | ∃ b ∈ B,
        ((u : cornerOrder hfe 𝒪) : hfe.Corner).1 =
          ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
            cornerOrder hf' (cornerOrder hfe 𝒪)).1.1.1 +
          ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
            cornerOrder he' (cornerOrder hfe 𝒪)).1.1.1} = ⊤ := by
  obtain ⟨huniq, hgen⟩ :=
    order_units_step_exponentLattice hf' he' hsum' hmul' (cornerOrder hfe 𝒪) g h hg hh B hB
  have hval_iff : ∀ (u : (cornerOrder hfe 𝒪)ˣ) (b : Fin (k + l) → ℤ),
      ((u : cornerOrder hfe 𝒪) : hfe.Corner).1 =
        ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder hf' (cornerOrder hfe 𝒪)).1.1.1 +
        ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder he' (cornerOrder hfe 𝒪)).1.1.1 ↔
      ((u : cornerOrder hfe 𝒪) : hfe.Corner) =
        ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder hf' (cornerOrder hfe 𝒪)).1.1 +
        ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
          cornerOrder he' (cornerOrder hfe 𝒪)).1.1 := fun u b ↦
    ⟨fun heq ↦ Subtype.ext heq, fun heq ↦ congrArg Subtype.val heq⟩
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · obtain ⟨u, hu, hu_uniq⟩ := huniq b hb
    exact ⟨u, (hval_iff u b).mpr hu, fun v hv ↦ hu_uniq v ((hval_iff v b).mp hv)⟩
  · have hset :
        {u : (cornerOrder hfe 𝒪)ˣ | ∃ b ∈ B,
          ((u : cornerOrder hfe 𝒪) : hfe.Corner).1 =
            ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
              cornerOrder hf' (cornerOrder hfe 𝒪)).1.1.1 +
            ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
              cornerOrder he' (cornerOrder hfe 𝒪)).1.1.1} =
        {u : (cornerOrder hfe 𝒪)ˣ | ∃ b ∈ B,
          ((u : cornerOrder hfe 𝒪) : hfe.Corner) =
            ((∏ i : Fin k, g i ^ b (Fin.castAdd l i) : (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ) :
              cornerOrder hf' (cornerOrder hfe 𝒪)).1.1 +
            ((∏ j : Fin l, h j ^ b (Fin.natAdd k j) : (cornerOrder he' (cornerOrder hfe 𝒪))ˣ) :
              cornerOrder he' (cornerOrder hfe 𝒪)).1.1} := by
      ext u; exact exists_congr fun b ↦ and_congr_right fun _ ↦ hval_iff u b
    rw [hset, hgen]

private lemma closure_range_mapEquiv {G H : Type*} [Group G] [Group H] {r : ℕ}
    (e : G ≃* H) (U : Fin r → G) (hU : Subgroup.closure (Set.range U) = ⊤) :
    Subgroup.closure (Set.range (e ∘ U)) = ⊤ := by
  rw [Set.range_comp, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.map_closure, hU]
  exact Subgroup.map_top_of_surjective _ e.surjective

private lemma order_units_step_fg {B : Type*} [CommRing B] [Algebra ℤ B] {f e : B}
    (hf : IsIdempotentElem f) (he : IsIdempotentElem e) (hsum : f + e = 1) (hmul : f * e = 0)
    (Λ : Subalgebra ℤ B)
    (h1 : Group.FG (cornerOrder hf Λ)ˣ) (h2 : Group.FG (cornerOrder he Λ)ˣ) :
    Group.FG Λˣ := by
  obtain ⟨r₁, g, hg⟩ := Group.fg_iff_exists_fin_generating_family.mp h1
  obtain ⟨r₂, h, hh⟩ := Group.fg_iff_exists_fin_generating_family.mp h2
  let tuple := Fin.append
    (Units.map (glueHomLeft hf he hsum hmul Λ).toMonoidHom ∘ g)
    (fun j ↦ (Units.map (glueHomRight hf he hsum hmul Λ).toMonoidHom (h j))⁻¹)
  obtain ⟨Bfin, hBfin⟩ : (exponentLattice tuple).FG := IsNoetherian.noetherian _
  obtain ⟨huniq, hgen⟩ :=
    order_units_step_exponentLattice hf he hsum hmul Λ g h hg hh (Bfin : Set _) hBfin
  let eB := (Fintype.equivFin Bfin).symm
  let uOfB : Bfin → Λˣ := fun b ↦ (huniq b.1 b.2).choose
  have hset : Set.range (uOfB ∘ eB) =
      {u : Λˣ | ∃ b ∈ (Bfin : Set (Fin (r₁ + r₂) → ℤ)),
        ((u : Λ) : B) =
          ((∏ i : Fin r₁, g i ^ b (Fin.castAdd r₂ i) : (cornerOrder hf Λ)ˣ) :
            cornerOrder hf Λ).1.1 +
          ((∏ j : Fin r₂, h j ^ b (Fin.natAdd r₁ j) : (cornerOrder he Λ)ˣ) :
            cornerOrder he Λ).1.1} := by
    ext u
    refine ⟨by rintro ⟨idx, rfl⟩; exact ⟨(eB idx).1, (eB idx).2,
        (huniq (eB idx).1 (eB idx).2).choose_spec.1⟩,
      fun ⟨b, hb, hu⟩ ↦ ⟨eB.symm ⟨b, hb⟩, by
        simp only [Function.comp_apply, Equiv.apply_symm_apply]
        exact ((huniq b hb).choose_spec.2 u hu).symm⟩⟩
  exact Group.fg_iff_exists_fin_generating_family.mpr
    ⟨Fintype.card Bfin, uOfB ∘ eB, by rw [hset, hgen]⟩

/-- Multi-step iterative correctness of repaired Algorithm `\label{alg:unit_group_order}`:
for any `ℤ`-order `𝒪` in a reduced finite-dimensional `ℚ`-algebra `A` and any complete family of
primitive orthogonal idempotents `e : Fin m → A` (`m ≥ 1`), starting with finite generators of
`(e_0 𝒪)ˣ` and iteratively applying `order_units_step_exponentLattice` inside the partial corner
order `𝒪_k = (e_0 + ⋯ + e_{k-1})𝒪` produces finite generating tuples for every `(𝒪_k)ˣ`
(`1 ≤ k ≤ m`), and at `k = m` yields a finite generating tuple of `𝒪ˣ`. -/
theorem order_units_algorithm_correct {A : Type*} [CommRing A] [Algebra ℚ A] [IsReduced A]
    [Module.Finite ℚ A] {m : ℕ} (hm : 0 < m) {e : Fin m → A}
    (he : CompleteOrthogonalIdempotents e)
    (hprim : ∀ i : Fin m, TauCeti.IsPrimitiveIdempotent (e i))
    (𝒪 : Subalgebra ℤ A) (h𝒪 : TauCeti.IntegralOrder.IsOrder ℚ 𝒪) :
    (∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ (r : ℕ) (U : Fin r →
        (cornerOrder (partialIdem_isIdempotentElem he.toOrthogonalIdempotents k) 𝒪)ˣ),
        Subgroup.closure (Set.range U) = ⊤) ∧
    ∃ (r : ℕ) (U : Fin r → 𝒪ˣ), Subgroup.closure (Set.range U) = ⊤ := by
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ m →
      Group.FG (cornerOrder (partialIdem_isIdempotentElem he.toOrthogonalIdempotents k) 𝒪)ˣ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ k ih =>
      intro hkm
      rcases eq_or_ne k 0 with rfl | hk0
      · have hfg0 := primitive_cornerOrder_units_fg (hprim ⟨0, hm⟩) h𝒪
        let eqv := cornerOrderEquivOfEq (he.idem ⟨0, hm⟩)
          (partialIdem_isIdempotentElem he.toOrthogonalIdempotents 1) (partialIdem_one e hm).symm 𝒪
        exact Group.fg_of_surjective (f := (Units.mapEquiv eqv.toMulEquiv).toMonoidHom)
          (Units.mapEquiv eqv.toMulEquiv).surjective
      · have hk1' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hkm' : k < m := Nat.lt_of_succ_le hkm
        have hfg_prev := ih hk1' (Nat.le_of_lt hkm')
        have hfg_curr := primitive_cornerOrder_units_fg (hprim ⟨k, hkm'⟩) h𝒪
        let f := partialIdem e k
        let ek := e ⟨k, hkm'⟩
        have hf : IsIdempotentElem f := partialIdem_isIdempotentElem he.toOrthogonalIdempotents k
        have hek : IsIdempotentElem ek := he.idem ⟨k, hkm'⟩
        have hmul : f * ek = 0 := partialIdem_mul_eq_zero he.toOrthogonalIdempotents hkm'
        have hfe_eq : partialIdem e (k + 1) = f + ek := partialIdem_succ e hkm'
        have hfe : IsIdempotentElem (f + ek) := hfe_eq ▸
          partialIdem_isIdempotentElem he.toOrthogonalIdempotents (k + 1)
        let f' : hfe.Corner := ⟨f, (Subsemigroup.mem_corner_iff hfe).mpr
          ⟨by rw [add_mul, hf.eq, mul_comm ek f, hmul, add_zero],
            by rw [mul_add, hf.eq, hmul, add_zero]⟩⟩
        let e' : hfe.Corner := ⟨ek, (Subsemigroup.mem_corner_iff hfe).mpr
          ⟨by rw [add_mul, hmul, hek.eq, zero_add],
            by rw [mul_add, mul_comm ek f, hmul, hek.eq, zero_add]⟩⟩
        have hf' : IsIdempotentElem f' := Subtype.ext hf.eq
        have he' : IsIdempotentElem e' := Subtype.ext hek.eq
        have hfg_f : (f + ek) * f = f := by rw [add_mul, hf.eq, mul_comm ek f, hmul, add_zero]
        have hfg_e : (f + ek) * ek = ek := by rw [add_mul, hmul, hek.eq, zero_add]
        let eqv_f := cornerOrder_of_subIdem_equiv hf hfe hfg_f 𝒪
        let eqv_e := cornerOrder_of_subIdem_equiv hek hfe hfg_e 𝒪
        have hfg1 : Group.FG (cornerOrder hf' (cornerOrder hfe 𝒪))ˣ :=
          Group.fg_of_surjective (f := (Units.mapEquiv eqv_f.symm.toMulEquiv).toMonoidHom)
            (Units.mapEquiv eqv_f.symm.toMulEquiv).surjective
        have hfg2 : Group.FG (cornerOrder he' (cornerOrder hfe 𝒪))ˣ :=
          Group.fg_of_surjective (f := (Units.mapEquiv eqv_e.symm.toMulEquiv).toMonoidHom)
            (Units.mapEquiv eqv_e.symm.toMulEquiv).surjective
        have hfg_fe : Group.FG (cornerOrder hfe 𝒪)ˣ :=
          order_units_step_fg hf' he' (Subtype.ext rfl) (Subtype.ext hmul) (cornerOrder hfe 𝒪)
            hfg1 hfg2
        let eqv_step := cornerOrderEquivOfEq hfe
          (partialIdem_isIdempotentElem he.toOrthogonalIdempotents (k + 1)) hfe_eq.symm 𝒪
        exact Group.fg_of_surjective (f := (Units.mapEquiv eqv_step.toMulEquiv).toMonoidHom)
          (Units.mapEquiv eqv_step.toMulEquiv).surjective
  refine ⟨fun k hk1 hkm ↦ Group.fg_iff_exists_fin_generating_family.mp (hstep k hk1 hkm), ?_⟩
  have hfg_m := hstep m hm le_rfl
  let eqv_full := cornerOrder_one_equiv
    (partialIdem_isIdempotentElem he.toOrthogonalIdempotents m) (partialIdem_full he) 𝒪
  have hfg_full : Group.FG 𝒪ˣ :=
    Group.fg_of_surjective (f := (Units.mapEquiv eqv_full.toMulEquiv).toMonoidHom)
      (Units.mapEquiv eqv_full.toMulEquiv).surjective
  exact Group.fg_iff_exists_fin_generating_family.mp hfg_full

/-- Every `ℤ`-order `𝒪` in a reduced finite-dimensional `ℚ`-algebra `A` has a finitely generated
unit group `𝒪ˣ`. -/
theorem order_units_fg {A : Type*} [CommRing A] [Algebra ℚ A] [IsReduced A] [Module.Finite ℚ A]
    (𝒪 : Subalgebra ℤ A) (h𝒪 : TauCeti.IntegralOrder.IsOrder ℚ 𝒪) : Group.FG 𝒪ˣ := by
  have : IsArtinianRing A := IsArtinianRing.of_finite ℚ A
  obtain ⟨m, e, he, hprim⟩ := TauCeti.exists_completeOrthogonalIdempotents_isPrimitiveIdempotent A
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h10 : (1 : A) = 0 := by simpa using he.complete.symm
    have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
    have : Subsingleton 𝒪ˣ := ⟨fun u v ↦ Units.ext (Subtype.ext (Subsingleton.elim _ _))⟩
    exact Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  · obtain ⟨_, r, U, hU⟩ := order_units_algorithm_correct hm he hprim 𝒪 h𝒪
    exact Group.fg_iff_exists_fin_generating_family.mpr ⟨r, U, hU⟩

end CornerRingsAndGluing

end Papers.arxiv_2405_07002
