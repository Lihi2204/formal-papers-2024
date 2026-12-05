module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17692.Arithmetic

import Mathlib.Data.Nat.Prime.Basic

/-!
# Greatest Common Leftmost Divisors and Endomorphisms of the Cyclic Free Magma

This module formalizes greatest common leftmost divisors, divisibility and primality of sums, and
the endomorphism monoid and automorphism group of `FreeAddMagma Unit` in Section 3 of Carles
Cardó, *Arithmetic and
$k$-maximality of the cyclic free magma* (`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17692.FreeAddMagma.leftGcd`, `FreeAddMagma.existsUnique_leftGcd`,
  `FreeAddMagma.dvd_leftGcd_iff`, `FreeAddMagma.leftGcd_mul_left`
- `Papers.arxiv_2407_17692.FreeAddMagma.dvd_add_iff`,
  `Papers.arxiv_2407_17692.FreeAddMagma.irreducible_add_iff`
- `Papers.arxiv_2407_17692.AddMagma.End`, `AddMagma.End.ofAddHom`, `AddMagma.End.toAddHom`,
  `Papers.arxiv_2407_17692.FreeAddMagma.mulLeftAddHom`,
  `Papers.arxiv_2407_17692.FreeAddMagma.addEndMulEquiv`,
  `Papers.arxiv_2407_17692.FreeAddMagma.addEndMulEquivFreeMonoid`,
  `FreeAddMagma.addHom_injective`, `FreeAddMagma.addHom_map_mul`,
  `FreeAddMagma.addHom_surjective_iff`, `FreeAddMagma.instUniqueAddEquivUnit`,
  `FreeAddMagma.addEquiv_eq_refl`, `FreeAddMagma.addEquiv_apply`

## Source correspondence

- `\label{DefProduct}`: `FreeAddMagma.leftGcd`, `FreeAddMagma.existsUnique_leftGcd`.
- `\label{LemmaDivisio}`: `FreeAddMagma.dvd_add_iff`, `FreeAddMagma.irreducible_add_iff`.
- `\label{HomoProperties}`: `AddMagma.End`, `FreeAddMagma.addEndMulEquiv`,
  `FreeAddMagma.addEndMulEquivFreeMonoid`, `FreeAddMagma.addHom_injective`,
  `FreeAddMagma.addHom_map_mul`, `FreeAddMagma.addHom_surjective_iff`,
  `FreeAddMagma.instUniqueAddEquivUnit`, `FreeAddMagma.addEquiv_eq_refl`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

namespace FreeAddMagma
open _root_.FreeAddMagma

/-! ### Part 3: Greatest common leftmost divisor and divisibility of sums -/

section LeftGcdAndDivisio

private noncomputable def listLongestCommonPrefix {α : Type*} : List α → List α → List α
  | [], _ => []
  | _, [] => []
  | a :: l₁, b :: l₂ =>
    by classical exact if a = b then a :: listLongestCommonPrefix l₁ l₂ else []

private theorem prefix_listLongestCommonPrefix_iff {α : Type*} {p l₁ l₂ : List α} :
    p <+: listLongestCommonPrefix l₁ l₂ ↔ p <+: l₁ ∧ p <+: l₂ := by
  induction p generalizing l₁ l₂ with
  | nil => simp
  | cons c ps ih =>
    cases l₁ with
    | nil => simp [listLongestCommonPrefix]
    | cons a l₁' =>
      cases l₂ with
      | nil => simp [listLongestCommonPrefix]
      | cons b l₂' =>
        classical
        dsimp only [listLongestCommonPrefix]
        split_ifs with hab
        · subst hab
          simp only [List.cons_prefix_cons, ih]
          tauto
        · refine ⟨fun h ↦ ?_, ?_⟩
          · rcases h with ⟨t, ht⟩
            cases ht
          · rintro ⟨h₁, h₂⟩
            rw [List.cons_prefix_cons] at h₁ h₂
            exact (hab (h₁.1.symm.trans h₂.1)).elim

private theorem freeMonoid_dvd_iff_isPrefix {α : Type*} {u v : FreeMonoid α} :
    u ∣ v ↔ u.toList <+: v.toList :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w.toList, congrArg FreeMonoid.toList hw.symm⟩,
    fun ⟨t, ht⟩ ↦ ⟨FreeMonoid.ofList t, FreeMonoid.ext ht.symm⟩⟩

private theorem mulEquiv_dvd_iff {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) {x y : M} :
    e x ∣ e y ↔ x ∣ y :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.injective (by simp [hz])⟩,
    fun ⟨z, hz⟩ ↦ ⟨e z, by rw [hz, map_mul]⟩⟩

/-- Existence and uniqueness of the greatest common leftmost divisor of any two elements `x, y` in
`FreeAddMagma Unit`. -/
theorem existsUnique_leftGcd (x y : FreeAddMagma Unit) :
    ∃! g : FreeAddMagma Unit, g ∣ x ∧ g ∣ y ∧ ∀ d, d ∣ x → d ∣ y → d ∣ g := by
  let e := freeMonoidIrreducibleEquiv
  let g := e (FreeMonoid.ofList
    (listLongestCommonPrefix (e.symm x).toList (e.symm y).toList))
  have hdvd : ∀ d : FreeAddMagma Unit, d ∣ g ↔ d ∣ x ∧ d ∣ y := fun d ↦ by
    have hdx : d ∣ x ↔ (e.symm d).toList <+: (e.symm x).toList := by
      rw [← mulEquiv_dvd_iff e.symm, freeMonoid_dvd_iff_isPrefix]
    have hdy : d ∣ y ↔ (e.symm d).toList <+: (e.symm y).toList := by
      rw [← mulEquiv_dvd_iff e.symm, freeMonoid_dvd_iff_isPrefix]
    have hdg : d ∣ g ↔
        (e.symm d).toList <+: listLongestCommonPrefix (e.symm x).toList (e.symm y).toList := by
      rw [← mulEquiv_dvd_iff e.symm, MulEquiv.symm_apply_apply, freeMonoid_dvd_iff_isPrefix,
        FreeMonoid.toList_ofList]
    rw [hdg, prefix_listLongestCommonPrefix_iff, hdx, hdy]
  have hgx : g ∣ x := ((hdvd g).mp dvd_rfl).1
  have hgy : g ∣ y := ((hdvd g).mp dvd_rfl).2
  exact ⟨g, ⟨hgx, hgy, fun d hx hy ↦ (hdvd d).mpr ⟨hx, hy⟩⟩,
    fun g' ⟨hg'x, hg'y, hmax⟩ ↦ dvd_antisymm ((hdvd g').mpr ⟨hg'x, hg'y⟩) (hmax g hgx hgy)⟩

/-- Greatest common leftmost divisor $\gcd(x, y)$ of `x` and `y` in `FreeAddMagma Unit`. -/
noncomputable def leftGcd (x y : FreeAddMagma Unit) : FreeAddMagma Unit :=
  (existsUnique_leftGcd x y).choose

theorem leftGcd_def (x y : FreeAddMagma Unit) :
    leftGcd x y = (existsUnique_leftGcd x y).choose := rfl

/-- `leftGcd x y` left-divides `x`. -/
theorem leftGcd_dvd_left (x y : FreeAddMagma Unit) : leftGcd x y ∣ x :=
  (existsUnique_leftGcd x y).choose_spec.1.1

/-- `leftGcd x y` left-divides `y`. -/
theorem leftGcd_dvd_right (x y : FreeAddMagma Unit) : leftGcd x y ∣ y :=
  (existsUnique_leftGcd x y).choose_spec.1.2.1

/-- Universal property of `leftGcd`: `d` left-divides `leftGcd x y` if and only if `d` left-divides
both `x` and `y`. -/
@[simp, grind =]
theorem dvd_leftGcd_iff {d x y : FreeAddMagma Unit} :
    d ∣ leftGcd x y ↔ d ∣ x ∧ d ∣ y :=
  ⟨fun hd ↦ ⟨hd.trans (leftGcd_dvd_left x y), hd.trans (leftGcd_dvd_right x y)⟩,
    fun ⟨hx, hy⟩ ↦ (existsUnique_leftGcd x y).choose_spec.1.2.2 d hx hy⟩

/-- Uniqueness characterization of `leftGcd x y` as the greatest common leftmost divisor. -/
theorem eq_leftGcd_iff {g x y : FreeAddMagma Unit} :
    g = leftGcd x y ↔ g ∣ x ∧ g ∣ y ∧ ∀ d, d ∣ x → d ∣ y → d ∣ g :=
  ⟨fun h ↦ h ▸ (existsUnique_leftGcd x y).choose_spec.1,
    fun hg ↦ (existsUnique_leftGcd x y).choose_spec.2 g hg⟩

@[simp]
theorem leftGcd_one_left (x : FreeAddMagma Unit) : leftGcd 1 x = 1 :=
  dvd_one_iff.mp (leftGcd_dvd_left 1 x)

@[simp]
theorem leftGcd_one_right (x : FreeAddMagma Unit) : leftGcd x 1 = 1 :=
  dvd_one_iff.mp (leftGcd_dvd_right x 1)

@[simp]
theorem leftGcd_self (x : FreeAddMagma Unit) : leftGcd x x = x :=
  dvd_antisymm (leftGcd_dvd_left x x) (dvd_leftGcd_iff.mpr ⟨dvd_rfl, dvd_rfl⟩)

/-- `leftGcd` is commutative. -/
theorem leftGcd_comm (x y : FreeAddMagma Unit) : leftGcd x y = leftGcd y x :=
  dvd_antisymm
    (dvd_leftGcd_iff.mpr ⟨leftGcd_dvd_right x y, leftGcd_dvd_left x y⟩)
    (dvd_leftGcd_iff.mpr ⟨leftGcd_dvd_right y x, leftGcd_dvd_left y x⟩)

/-- `leftGcd` is associative. -/
theorem leftGcd_assoc (x y z : FreeAddMagma Unit) :
    leftGcd (leftGcd x y) z = leftGcd x (leftGcd y z) :=
  dvd_antisymm
    (dvd_leftGcd_iff.mpr
      ⟨(leftGcd_dvd_left _ z).trans (leftGcd_dvd_left x y),
        dvd_leftGcd_iff.mpr
          ⟨(leftGcd_dvd_left _ z).trans (leftGcd_dvd_right x y), leftGcd_dvd_right _ z⟩⟩)
    (dvd_leftGcd_iff.mpr
      ⟨dvd_leftGcd_iff.mpr
          ⟨leftGcd_dvd_left x _, (leftGcd_dvd_right x _).trans (leftGcd_dvd_left y z)⟩,
        (leftGcd_dvd_right x _).trans (leftGcd_dvd_right y z)⟩)

/-- Common left factors pull out of `leftGcd`: `leftGcd (a * x) (a * y) = a * leftGcd x y`. -/
@[simp]
theorem leftGcd_mul_left (a x y : FreeAddMagma Unit) :
    leftGcd (a * x) (a * y) = a * leftGcd x y := by
  symm
  rw [eq_leftGcd_iff]
  refine ⟨mul_dvd_mul_left a (leftGcd_dvd_left x y),
    mul_dvd_mul_left a (leftGcd_dvd_right x y), fun d hdx hdy ↦ ?_⟩
  rcases hdx with ⟨u, hu⟩
  rcases equidivisible hu with ⟨v, hd_eq, _⟩ | ⟨v, ha_eq, _⟩
  · subst hd_eq
    have hvx : v ∣ x := ⟨u, mul_left_cancel (a := a) (by rw [← mul_assoc, ← hu])⟩
    rcases hdy with ⟨w, hw⟩
    have hvy : v ∣ y := ⟨w, mul_left_cancel (a := a) (by rw [← mul_assoc, ← hw])⟩
    exact mul_dvd_mul_left a (dvd_leftGcd_iff.mpr ⟨hvx, hvy⟩)
  · rw [ha_eq]
    exact ⟨v * leftGcd x y, mul_assoc d v (leftGcd x y)⟩

/-- Left divisibility of a sum in `FreeAddMagma Unit`: `a ∣ x + y` if and only if either `a`
left-divides both `x` and `y`, or `a = x + y`. -/
theorem dvd_add_iff {a x y : FreeAddMagma Unit} :
    a ∣ x + y ↔ (a ∣ x ∧ a ∣ y) ∨ a = x + y := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, ?_⟩
  · rcases eq_one_or_exists_add z with rfl | ⟨x', y', rfl⟩
    · rw [mul_one] at hz
      exact Or.inr hz.symm
    · rw [mul_add, add_inj] at hz
      exact Or.inl ⟨⟨x', hz.1⟩, ⟨y', hz.2⟩⟩
  · rintro (⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ | rfl)
    · exact ⟨x' + y', (mul_add a x' y').symm⟩
    · exact dvd_rfl

/-- Primality criterion for a sum in `FreeAddMagma Unit`: `x + y` is irreducible if and only if
`leftGcd x y = 1`. -/
theorem irreducible_add_iff {x y : FreeAddMagma Unit} :
    Irreducible (x + y) ↔ leftGcd x y = 1 := by
  refine ⟨fun hirr ↦ ?_, fun hgcd ↦ ?_⟩
  · have hdvd : leftGcd x y ∣ x + y :=
      dvd_add_iff.mpr (Or.inl ⟨leftGcd_dvd_left x y, leftGcd_dvd_right x y⟩)
    rcases (irreducible_iff_dvd.mp hirr).2 (leftGcd x y) hdvd with h1 | heq
    · exact h1
    · have hle : (x + y).length ≤ x.length :=
        heq ▸ length_le_of_dvd (leftGcd_dvd_left x y)
      have hy := length_pos y
      rw [length_add] at hle
      omega
  · refine irreducible_iff_dvd.mpr ⟨add_ne_one x y, fun d hd ↦ ?_⟩
    rcases dvd_add_iff.mp hd with ⟨hdx, hdy⟩ | rfl
    · have hd1 : d ∣ 1 := hgcd ▸ dvd_leftGcd_iff.mpr ⟨hdx, hdy⟩
      exact Or.inl (dvd_one_iff.mp hd1)
    · exact Or.inr rfl

end LeftGcdAndDivisio

end FreeAddMagma

/-! ### Part 4: Endomorphism monoid and automorphism group of `FreeAddMagma Unit` -/

namespace AddMagma

/-- The monoid of additive magma endomorphisms `M →ₙ+ M` under composition. -/
def End (M : Type*) [Add M] : Type _ := M →ₙ+ M

namespace End

variable {M : Type*} [Add M]

/-- Function coercion on `AddMagma.End M`. -/
instance instFunLike : FunLike (End M) M M :=
  inferInstanceAs (FunLike (M →ₙ+ M) M M)

/-- Additive homomorphism class instance on `AddMagma.End M`. -/
instance instAddHomClass : AddHomClass (End M) M M :=
  inferInstanceAs (AddHomClass (M →ₙ+ M) M M)

@[ext]
theorem ext {f g : End M} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Identity endomorphism `AddHom.id M` as `1 : AddMagma.End M`. -/
instance instOne : One (End M) where
  one := AddHom.id M

/-- Composition `AddHom.comp` as multiplication on `AddMagma.End M`. -/
instance instMul : Mul (End M) where
  mul := AddHom.comp

/-- Composition monoid structure on `AddMagma.End M`. -/
instance instMonoid : Monoid (End M) where
  mul := AddHom.comp
  one := AddHom.id M
  mul_assoc _ _ _ := AddHom.comp_assoc _ _ _
  mul_one := AddHom.comp_id
  one_mul := AddHom.id_comp

/-- Default element `1` of `AddMagma.End M`. -/
instance instInhabited : Inhabited (End M) := ⟨1⟩

/-- View an additive magma homomorphism `f : M →ₙ+ M` as an element of `AddMagma.End M`. -/
def ofAddHom (f : M →ₙ+ M) : End M := f

/-- Underlying additive magma homomorphism `M →ₙ+ M` of an element of `AddMagma.End M`. -/
def toAddHom (f : End M) : M →ₙ+ M := f

theorem one_def : (1 : End M) = ofAddHom (AddHom.id M) := rfl

theorem mul_def (f g : End M) : f * g = ofAddHom ((toAddHom f).comp (toAddHom g)) := rfl

@[simp]
theorem one_apply (x : M) : (1 : End M) x = x := rfl

@[simp]
theorem mul_apply (f g : End M) (x : M) : (f * g) x = f (g x) := rfl

@[simp]
theorem coe_ofAddHom (f : M →ₙ+ M) : ⇑(ofAddHom f) = ⇑f := rfl

@[simp]
theorem coe_toAddHom (f : End M) : ⇑(toAddHom f) = ⇑f := rfl

@[simp]
theorem toAddHom_ofAddHom (f : M →ₙ+ M) : toAddHom (ofAddHom f) = f := rfl

@[simp]
theorem ofAddHom_toAddHom (f : End M) : ofAddHom (toAddHom f) = f := rfl

@[simp]
theorem toAddHom_one : toAddHom (1 : End M) = AddHom.id M := rfl

@[simp]
theorem toAddHom_mul (f g : End M) : toAddHom (f * g) = (toAddHom f).comp (toAddHom g) := rfl

end End

end AddMagma

namespace FreeAddMagma
open _root_.FreeAddMagma

section EndomorphismsAndAutomorphisms

/-- Left multiplication `x ↦ a * x` as an additive magma endomorphism of `FreeAddMagma Unit`. -/
def mulLeftAddHom (a : FreeAddMagma Unit) : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit where
  toFun x := a * x
  map_add' := mul_add a

theorem mulLeftAddHom_def (a : FreeAddMagma Unit) :
    mulLeftAddHom a = ⟨fun x ↦ a * x, mul_add a⟩ := rfl

@[simp, grind =]
theorem mulLeftAddHom_apply (a x : FreeAddMagma Unit) : mulLeftAddHom a x = a * x := rfl

/-- Every additive magma endomorphism `f` of `FreeAddMagma Unit` acts by left multiplication by
`f 1`: `f x = f 1 * x`. -/
theorem addHom_apply_eq_mul (f : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit)
    (x : FreeAddMagma Unit) : f x = f 1 * x := by
  induction x with
  | ih1 _ =>
    change f 1 = f 1 * 1
    rw [mul_one]
  | ih2 y z ihy ihz => rw [map_add, mul_add, ihy, ihz]

/-- Every additive magma endomorphism of `FreeAddMagma Unit` equals `mulLeftAddHom a` for a unique
`a : FreeAddMagma Unit`. -/
theorem existsUnique_eq_mulLeftAddHom (f : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit) :
    ∃! a : FreeAddMagma Unit, f = mulLeftAddHom a :=
  ⟨f 1, DFunLike.ext _ _ (addHom_apply_eq_mul f), fun a ha ↦ by
    simpa only [mulLeftAddHom_apply, mul_one] using (DFunLike.congr_fun ha 1).symm⟩

/-- Canonical monoid isomorphism $(\mathrm{End}(\mathbb{M}); \circ) \cong (\mathbb{M}; \cdot)$
sending `f` to `f 1` and `a` to left multiplication `x ↦ a * x`. -/
def addEndMulEquiv : AddMagma.End (FreeAddMagma Unit) ≃* FreeAddMagma Unit where
  toFun f := f 1
  invFun a := AddMagma.End.ofAddHom (mulLeftAddHom a)
  left_inv f := AddMagma.End.ext fun x ↦ (addHom_apply_eq_mul (AddMagma.End.toAddHom f) x).symm
  right_inv a := mul_one a
  map_mul' f g := addHom_apply_eq_mul (AddMagma.End.toAddHom f) (g 1)

@[simp]
theorem addEndMulEquiv_apply (f : AddMagma.End (FreeAddMagma Unit)) :
    addEndMulEquiv f = f 1 := rfl

@[simp]
theorem addEndMulEquiv_symm_apply (a x : FreeAddMagma Unit) :
    addEndMulEquiv.symm a x = a * x := rfl

/-- Canonical monoid isomorphism $(\mathrm{End}(\mathbb{M}); \circ) \cong (\mathscr{P}^*; \cdot)$
between the endomorphism monoid of `FreeAddMagma Unit` and the free monoid on its irreducible
elements. -/
noncomputable def addEndMulEquivFreeMonoid :
    AddMagma.End (FreeAddMagma Unit) ≃*
      FreeMonoid {p : FreeAddMagma Unit // Irreducible p} :=
  addEndMulEquiv.trans freeMonoidIrreducibleEquiv.symm

theorem addEndMulEquivFreeMonoid_apply (f : AddMagma.End (FreeAddMagma Unit)) :
    addEndMulEquivFreeMonoid f = freeMonoidIrreducibleEquiv.symm (f 1) := rfl

theorem addEndMulEquivFreeMonoid_symm_apply
    (w : FreeMonoid {p : FreeAddMagma Unit // Irreducible p}) (x : FreeAddMagma Unit) :
    addEndMulEquivFreeMonoid.symm w x = freeMonoidIrreducibleEquiv w * x := rfl

/-- Every additive magma endomorphism of `FreeAddMagma Unit` is injective. -/
theorem addHom_injective (f : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit) :
    Function.Injective f := fun x y hxy ↦ by
  rw [addHom_apply_eq_mul f x, addHom_apply_eq_mul f y] at hxy
  exact mul_left_cancel hxy

/-- Every additive magma endomorphism of `FreeAddMagma Unit` commutes with right multiplication:
`f (x * b) = f x * b`. -/
theorem addHom_map_mul (f : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit)
    (x b : FreeAddMagma Unit) : f (x * b) = f x * b := by
  rw [addHom_apply_eq_mul f (x * b), addHom_apply_eq_mul f x, mul_assoc]

/-- An additive magma endomorphism of `FreeAddMagma Unit` is surjective if and only if it is the
identity homomorphism `AddHom.id (FreeAddMagma Unit)`. -/
theorem addHom_surjective_iff (f : FreeAddMagma Unit →ₙ+ FreeAddMagma Unit) :
    Function.Surjective f ↔ f = AddHom.id (FreeAddMagma Unit) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ Function.surjective_id⟩
  obtain ⟨x, hx⟩ := hf 1
  rw [addHom_apply_eq_mul f x] at hx
  have hf1 : f 1 = 1 := (mul_eq_one.mp hx).1
  refine DFunLike.ext f (AddHom.id (FreeAddMagma Unit)) fun y ↦ ?_
  rw [addHom_apply_eq_mul f y, hf1, one_mul, AddHom.id_apply]

/-- The automorphism group `FreeAddMagma Unit ≃+ FreeAddMagma Unit` consists solely of the
identity automorphism `AddEquiv.refl (FreeAddMagma Unit)`. -/
scoped instance instUniqueAddEquivUnit : Unique (FreeAddMagma Unit ≃+ FreeAddMagma Unit) where
  default := AddEquiv.refl (FreeAddMagma Unit)
  uniq e := AddEquiv.ext fun x ↦
    DFunLike.congr_fun ((addHom_surjective_iff e.toAddHom).mp e.surjective) x

/-- Every additive automorphism of `FreeAddMagma Unit` equals `AddEquiv.refl (FreeAddMagma Unit)`.
-/
theorem addEquiv_eq_refl (e : FreeAddMagma Unit ≃+ FreeAddMagma Unit) :
    e = AddEquiv.refl (FreeAddMagma Unit) :=
  Unique.eq_default e

theorem addEquiv_apply (e : FreeAddMagma Unit ≃+ FreeAddMagma Unit) (x : FreeAddMagma Unit) :
    e x = x := by
  rw [addEquiv_eq_refl e, AddEquiv.refl_apply]
attribute [scoped simp] addEquiv_apply

end EndomorphismsAndAutomorphisms

end FreeAddMagma

end Papers.arxiv_2407_17692
