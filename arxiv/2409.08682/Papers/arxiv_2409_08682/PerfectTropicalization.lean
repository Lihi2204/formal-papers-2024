module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVAlgebra.DeltaEquivalence
public import PaperLib.Algebra.Tropical.RumpSemifield
public import Papers.arxiv_2409_08682.LBisemiring
public import Papers.arxiv_2409_08682.ThetaCharacterization
public import Papers.arxiv_2409_08682.SemifieldEquivalences

/-!
# Tropicalization of Perfect MV-Algebras, Grothendieck Reconstruction, and $Perf_\mathbb{Q}$

Formalizes Section 3.3 of Di Nola, Lenzi, and Gerla (`arXiv:2409.08682v1`, `main.tex:366-410`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence
- `main.tex:373-380`: `IsTopCone`, `TopConeCat`, `TopConeCarrier`,
  `thetaDeltaEquivTopConeCarrier`, `IsPerfect.isTopCone_thetaSub`, `thetaPerfectFunctor`.
- `main.tex:381-383` (Theorem 3.2): `TopConeGrothendieck`, `topConeEquivAbelianLGroup`,
  `thetaCompDeltaEquivalence`, `thetaPerfectEquivalence`.
- `main.tex:385-392` (Corollary 3.1): `isPerfectQ`, `PerfQCat`, `thetaQFunctor`,
  `thetaQEquivEssentialImage`.
- `main.tex:395-408` (Theorem 3.3): `tropFunctorF`, `tropEquivalenceF`, and witnesses on
  `RumpSemifield ℤ`, `ChangChain`, `TopConeCarrier ℤ`, `Delta ℚ`, `PUnit`, and `Bool`.
-/

public section

universe u

namespace Papers.arxiv_2409_08682

open CategoryTheory Order MVAlgebra
open LBisemiring (oplus odot oplus_assoc oplus_comm oplus_bot bot_oplus oplus_mono_left)

/-! ### Positive Cones with Top (`IsTopCone`, `TopConeCat`, `TopConeCarrier`) -/

/-- An $\ell$-bisemiring `S` is a positive cone of an abelian $\ell$-group with top when
nontrivial, `LBisemiring.Inf S = S \ {⊤}`, and `S \ {⊤}` under `oplus` is closed, cancellative,
and naturally ordered. -/
structure IsTopCone (S : Type*) [LBisemiring S] : Prop where
  /-- Nontriviality (`⊥ ≠ ⊤`). -/ nontrivial : Nontrivial S
  /-- Infinitesimals equal non-top elements. -/
  mem_Inf_iff_ne_top : ∀ x : S, x ∈ LBisemiring.Inf S ↔ x ≠ ⊤
  /-- Closure under `oplus`. -/ inf_oplus_ne_top : ∀ {x y : S}, x ≠ ⊤ → y ≠ ⊤ → oplus x y ≠ ⊤
  /-- Right cancellation of `oplus`. -/
  inf_add_cancel : ∀ {x y z : S}, x ≠ ⊤ → y ≠ ⊤ → z ≠ ⊤ → oplus x z = oplus y z → x = y
  /-- Difference property. -/
  inf_exists_add_of_le : ∀ {x y : S}, x ≠ ⊤ → y ≠ ⊤ → x ≤ y → ∃ z : S, z ≠ ⊤ ∧ oplus x z = y

namespace IsTopCone
section
variable {S : Type*} [LBisemiring S]
theorem bot_ne_top (hS : IsTopCone S) : (⊥ : S) ≠ ⊤ := let _ := hS.nontrivial; _root_.bot_ne_top
theorem ne_top_of_le (hS : IsTopCone S) {x y : S} (hy : y ≠ ⊤) (h : x ≤ y) : x ≠ ⊤ :=
  (hS.mem_Inf_iff_ne_top x).mp (LBisemiring.Inf_mem_of_le ((hS.mem_Inf_iff_ne_top y).mpr hy) h)
theorem inf_ne_top (hS : IsTopCone S) {x y : S} (hx : x ≠ ⊤) (_ : y ≠ ⊤) : x ⊓ y ≠ ⊤ :=
  hS.ne_top_of_le hx inf_le_left
theorem sup_ne_top (hS : IsTopCone S) {x y : S} (hx : x ≠ ⊤) (hy : y ≠ ⊤) : x ⊔ y ≠ ⊤ :=
  hS.ne_top_of_le (hS.inf_oplus_ne_top hx hy)
    (sup_le (LBisemiring.le_oplus_left x y) (LBisemiring.le_oplus_right x y))
theorem odot_eq_bot_of_ne_top (hS : IsTopCone S) {x y : S} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    odot x y = ⊥ := LBisemiring.odot_eq_bot_of_mem_Inf_of_oplus_mem_Inf
  ((hS.mem_Inf_iff_ne_top _).mpr (hS.inf_oplus_ne_top hx hy))
theorem oplus_le_oplus_iff_left (hS : IsTopCone S) {x y z : S}
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) : oplus x z ≤ oplus y z ↔ x ≤ y := by
  refine ⟨fun hle ↦ ?_, oplus_mono_left z⟩
  obtain ⟨w, hw, hs⟩ :=
    hS.inf_exists_add_of_le (hS.inf_oplus_ne_top hx hz) (hS.inf_oplus_ne_top hy hz) hle
  rw [oplus_assoc, oplus_comm z w, ← oplus_assoc] at hs
  exact (hS.inf_add_cancel (hS.inf_oplus_ne_top hx hw) hy hz hs) ▸ LBisemiring.le_oplus_left x w
theorem oplus_sup_distrib_right (hS : IsTopCone S) {x y z : S}
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) : oplus (x ⊔ y) z = oplus x z ⊔ oplus y z := by
  refine le_antisymm ?_ (sup_le (oplus_mono_left z le_sup_left) (oplus_mono_left z le_sup_right))
  obtain ⟨w, hw, hzw⟩ := hS.inf_exists_add_of_le hz (hS.sup_ne_top (hS.inf_oplus_ne_top hx hz)
    (hS.inf_oplus_ne_top hy hz)) ((LBisemiring.le_oplus_right x z).trans le_sup_left)
  rw [oplus_comm] at hzw
  exact (oplus_mono_left z (sup_le ((hS.oplus_le_oplus_iff_left hx hw hz).mp (hzw ▸ le_sup_left))
    ((hS.oplus_le_oplus_iff_left hy hw hz).mp (hzw ▸ le_sup_right)))).trans hzw.le
theorem mem_Bool_iff (hS : IsTopCone S) {x : S} : x ∈ LBisemiring.Bool S ↔ x = ⊥ ∨ x = ⊤ :=
  ⟨fun hx ↦ by_cases Or.inr fun h ↦ Or.inl ((LBisemiring.mem_Bool_iff.mp hx).symm.trans
      (LBisemiring.mem_Inf_iff.mp ((hS.mem_Inf_iff_ne_top x).mpr h))),
    (·.elim (· ▸ LBisemiring.bot_mem_Bool) (· ▸ LBisemiring.top_mem_Bool))⟩
/-- Transport `IsTopCone` along an `LBisemiringEquiv`. -/
theorem of_lbisemiringEquiv {T : Type*} [LBisemiring T] (hT : IsTopCone T)
    (e : LBisemiringEquiv S T) : IsTopCone S :=
  let hinj := EquivLike.injective e
  have hnt : ∀ {a : S}, a ≠ ⊤ → e a ≠ ⊤ := fun ha h ↦ ha (hinj (h.trans e.map_top.symm))
  { nontrivial := let _ := hT.nontrivial; ⟨⟨⊥, ⊤, fun h ↦
      _root_.bot_ne_top ((e.map_bot.symm.trans (congrArg e h)).trans e.map_top)⟩⟩
    mem_Inf_iff_ne_top := fun x ↦ by
      rw [LBisemiring.mem_Inf_iff, ← hinj.eq_iff, e.map_odot, e.map_bot,
        ← LBisemiring.mem_Inf_iff, hT.mem_Inf_iff_ne_top, ← e.map_top, ne_eq, ne_eq, hinj.eq_iff]
    inf_oplus_ne_top := fun hx hy ht ↦
      hT.inf_oplus_ne_top (hnt hx) (hnt hy) ((e.map_oplus _ _).symm.trans (ht ▸ e.map_top))
    inf_add_cancel := fun hx hy hz he ↦ hinj <| hT.inf_add_cancel (hnt hx) (hnt hy) (hnt hz)
      (by rw [← e.map_oplus, ← e.map_oplus, he])
    inf_exists_add_of_le := fun hx hy hl ↦ by
      obtain ⟨w, hw, hs⟩ := hT.inf_exists_add_of_le (hnt hx) (hnt hy) (e.map_le_iff.mpr hl)
      exact ⟨e.symm w, fun h ↦ hw (by have h' := congrArg e h; rwa [e.apply_symm_apply,
        e.map_top] at h'), hinj (by rw [e.map_oplus, e.apply_symm_apply, hs])⟩ }
end
end IsTopCone

/-- Concrete category of positive cones of abelian $\ell$-groups with top. -/
structure TopConeCat : Type (u + 1) where
  /-- Construct an object of `TopConeCat`. -/ of ::
  /-- Underlying carrier type. -/ carrier : Type u
  /-- Underlying `LBisemiring` instance. -/ [instLBisemiring : LBisemiring carrier]
  /-- Proof that `carrier` satisfies `IsTopCone`. -/ isTopCone : IsTopCone carrier

namespace TopConeCat
instance instCoeSort : CoeSort TopConeCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] carrier
instance instLBisemiringObj (X : TopConeCat.{u}) : LBisemiring X := X.instLBisemiring
/-- Morphisms in `TopConeCat`, wrapping `LBisemiringHom`. -/
@[ext] structure Hom (X Y : TopConeCat.{u}) where
  /-- Construct a morphism in `TopConeCat`. -/ mk ::
  /-- Underlying `LBisemiringHom`. -/ hom' : LBisemiringHom X Y
instance instLargeCategory : LargeCategory.{u} TopConeCat.{u} :=
  { Hom := Hom, id := fun X ↦ ⟨LBisemiringHom.id X⟩, comp := fun f g ↦ ⟨g.hom'.comp f.hom'⟩ }
instance instConcreteCategory : ConcreteCategory TopConeCat.{u} (fun X Y ↦ LBisemiringHom X Y) :=
  { hom := fun f ↦ f.hom', ofHom := fun f ↦ ⟨f⟩ }
/-- Unwrap the underlying `LBisemiringHom`. -/
abbrev Hom.hom {X Y : TopConeCat.{u}} (f : X ⟶ Y) : LBisemiringHom X Y := f.hom'
/-- Lift an `LBisemiringHom` into `TopConeCat`. -/
abbrev ofHom {X Y : Type u} [LBisemiring X] [LBisemiring Y] (hX : IsTopCone X) (hY : IsTopCone Y)
    (f : LBisemiringHom X Y) : @TopConeCat.of X _ hX ⟶ @TopConeCat.of Y _ hY := ⟨f⟩
@[ext] theorem ext {X Y : TopConeCat.{u}} {f g : X ⟶ Y} (w : ∀ x : X, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ w
/-- Full and faithful forgetful functor `TopConeCat ⥤ LBisemiringCat`. -/
@[expose] def forgetToLBisemiringCat : TopConeCat.{u} ⥤ LBisemiringCat.{u} where
  obj X := LBisemiringCat.of X; map f := LBisemiringCat.ofHom f.hom
  map_id _ := LBisemiringCat.ext fun _ ↦ rfl; map_comp _ _ := LBisemiringCat.ext fun _ ↦ rfl
@[simp] theorem forgetToLBisemiringCat_obj (X : TopConeCat.{u}) :
    forgetToLBisemiringCat.obj X = LBisemiringCat.of X := rfl
@[simp] theorem forgetToLBisemiringCat_map {X Y : TopConeCat.{u}} (f : X ⟶ Y) :
    forgetToLBisemiringCat.map f = LBisemiringCat.ofHom f.hom := rfl
instance instFullForgetToLBisemiringCat : forgetToLBisemiringCat.{u}.Full :=
  ⟨fun f ↦ ⟨⟨f.hom⟩, rfl⟩⟩
instance instFaithfulForgetToLBisemiringCat : forgetToLBisemiringCat.{u}.Faithful :=
  ⟨fun h ↦ ext fun x ↦ congrArg (fun (φ : LBisemiringCat.of _ ⟶ LBisemiringCat.of _) ↦ φ x) h⟩
end TopConeCat

theorem LBisemiringHom.map_ne_top_of_isTopCone {X Y : Type*} [LBisemiring X] [LBisemiring Y]
    (hX : IsTopCone X) (hY : IsTopCone Y) (f : LBisemiringHom X Y) {x : X} (hx : x ≠ ⊤) :
    f x ≠ ⊤ := (hY.mem_Inf_iff_ne_top (f x)).mp (LBisemiring.mem_Inf_iff.mpr <| by
  rw [← f.map_odot, LBisemiring.mem_Inf_iff.mp ((hX.mem_Inf_iff_ne_top x).mpr hx), map_bot])

/-- Construct an `LBisemiringHom` between `IsTopCone` objects from a cone-and-top map. -/
@[expose] def topConeHomOfConeMap {X Y : Type*} [LBisemiring X] [LBisemiring Y] (hX : IsTopCone X)
    (hY : IsTopCone Y) (f : X → Y) (hbot : f ⊥ = ⊥) (htop : f ⊤ = ⊤)
    (hinf : ∀ x y : X, f (x ⊓ y) = f x ⊓ f y) (hsup : ∀ x y : X, f (x ⊔ y) = f x ⊔ f y)
    (hoplus : ∀ x y : X, f (oplus x y) = oplus (f x) (f y))
    (hne : ∀ x : X, x ≠ ⊤ → f x ≠ ⊤) : LBisemiringHom X Y :=
  { toFun := f, map_sup' := hsup, map_inf' := hinf, map_top' := htop, map_bot' := hbot,
    map_oplus' := hoplus, map_odot' := fun x y ↦ by
      by_cases hx : x = ⊤; · subst hx; rw [LBisemiring.top_odot, htop, LBisemiring.top_odot]
      by_cases hy : y = ⊤; · subst hy; rw [LBisemiring.odot_top, htop, LBisemiring.odot_top]
      rw [hX.odot_eq_bot_of_ne_top hx hy, hbot, hY.odot_eq_bot_of_ne_top (hne x hx) (hne y hy)] }

/-- A map `f : X → Y` between `IsTopCone` $\ell$-bisemirings underlies an `LBisemiringHom` iff it
preserves `⊥, ⊤, ⊓, ⊔, ⊕` and sends `X \ {⊤}` into `Y \ {⊤}`. -/
theorem topConeHom_iff_preserves_cone_and_top {X Y : Type*} [LBisemiring X] [LBisemiring Y]
    (hX : IsTopCone X) (hY : IsTopCone Y) (f : X → Y) :
    (∃ φ : LBisemiringHom X Y, (φ : X → Y) = f) ↔
      f ⊥ = ⊥ ∧ f ⊤ = ⊤ ∧ (∀ x y : X, f (x ⊓ y) = f x ⊓ f y) ∧
        (∀ x y : X, f (x ⊔ y) = f x ⊔ f y) ∧ (∀ x y : X, f (oplus x y) = oplus (f x) (f y)) ∧
        (∀ x : X, x ≠ ⊤ → f x ≠ ⊤) :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨map_bot φ, map_top φ, (map_inf φ · ·), (map_sup φ · ·),
      (φ.map_oplus · ·), fun _ hx ↦ φ.map_ne_top_of_isTopCone hX hY hx⟩,
   fun ⟨hb, ht, hi, hs, ho, hn⟩ ↦ ⟨topConeHomOfConeMap hX hY f hb ht hi hs ho hn, rfl⟩⟩

/-- Canonical positive cone with top `G⁺ ∪ {⊤}` attached to an abelian $\ell$-group `G`. -/
@[expose] def TopConeCarrier (G : Type*) [Zero G] [LE G] :
    Type _ := WithTop { g : G // 0 ≤ g }

namespace TopConeCarrier
section
variable {G : Type*} [Zero G] [LE G]
/-- Embed `g ≥ 0` into `TopConeCarrier G`. -/
@[expose] def of {g : G} (hg : 0 ≤ g) : TopConeCarrier G := Option.some ⟨g, hg⟩
/-- Embed `x : { g : G // 0 ≤ g }` into `TopConeCarrier G`. -/
@[expose] def coe (x : { g : G // 0 ≤ g }) : TopConeCarrier G := Option.some x
/-- Distinguished top element of `TopConeCarrier G`. -/
@[expose] def top : TopConeCarrier G := Option.none
/-- Case-split eliminator on `TopConeCarrier G` into `top` and `coe x`. -/
@[expose, reducible, elab_as_elim]
def recTopCoe {motive : TopConeCarrier G → Sort*} (topCase : motive top)
    (coeCase : ∀ x : { g : G // 0 ≤ g }, motive (coe x)) : ∀ x, motive x
  | Option.none => topCase | Option.some x => coeCase x
theorem of_eq_coe {g : G} (hg : 0 ≤ g) : of hg = coe ⟨g, hg⟩ := rfl
theorem coe_injective : Function.Injective (coe (G := G)) := fun _ _ h ↦ Option.some.inj h
theorem of_inj {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) : of h₁ = of h₂ ↔ g₁ = g₂ :=
  ⟨fun h ↦ congrArg Subtype.val (coe_injective h), fun h ↦ by subst h; rfl⟩
theorem coe_ne_top (x : { g : G // 0 ≤ g }) : coe x ≠ top := Option.some_ne_none x
theorem of_ne_top {g : G} (hg : 0 ≤ g) : of hg ≠ top := Option.some_ne_none _
/-- Recover the nonnegative element of `x : TopConeCarrier G` when `x ≠ top`. -/
@[expose] def untop : ∀ x : TopConeCarrier G, x ≠ top → { g : G // 0 ≤ g }
  | Option.none, h => False.elim (h rfl) | Option.some a, _ => a
@[simp] theorem untop_coe (a : { g : G // 0 ≤ g }) (h : coe a ≠ top) : untop (coe a) h = a := rfl
theorem coe_untop {x : TopConeCarrier G} (hx : x ≠ top) : coe (untop x hx) = x := by
  cases x with | none => exact False.elim (hx rfl) | some _ => rfl
end

section
variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]

instance instLBisemiring : LBisemiring (TopConeCarrier G) where
  le | _, none => True | none, some _ => False | some a, some b => a.1 ≤ b.1
  le_refl x := by cases x <;> [trivial; exact le_rfl]
  le_trans x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> first | trivial | exact h₁.trans h₂
  le_antisymm x y h₁ h₂ := by cases x <;> cases y <;>
    first | rfl | exact False.elim h₁ | exact False.elim h₂ |
      exact congrArg coe (Subtype.ext (le_antisymm h₁ h₂))
  sup
    | none, _ => none | _, none => none
    | some a, some b => some ⟨a.1 ⊔ b.1, le_sup_of_le_left a.2⟩
  le_sup_left x y := by cases x <;> cases y <;> first | trivial | exact le_sup_left
  le_sup_right x y := by cases x <;> cases y <;> first | trivial | exact le_sup_right
  sup_le x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> first | trivial | exact sup_le h₁ h₂
  inf | none, y => y | x, none => x | some a, some b => some ⟨a.1 ⊓ b.1, le_inf a.2 b.2⟩
  inf_le_left x y := by cases x <;> cases y <;> first | trivial | exact inf_le_left
  inf_le_right x y := by cases x <;> cases y <;> first | trivial | exact inf_le_right
  le_inf x y z h₁ h₂ := by cases x <;> cases y <;> cases z <;> first | trivial | exact le_inf h₁ h₂
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;>
    first | trivial | exact le_rfl | exact (_root_.sup_inf_left_of_addGroup _ _ _).ge
  top := top; le_top x := by cases x <;> trivial
  bot := of (le_rfl : (0 : G) ≤ 0)
  bot_le x := by cases x with | none => trivial | some a => exact a.2
  oplus
    | none, _ => none | _, none => none
    | some a, some b => some ⟨a.1 + b.1, add_nonneg a.2 b.2⟩
  odot | none, y => y | x, none => x | some _, some _ => some ⟨0, le_rfl⟩
  oplus_assoc x y z := by cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg coe (Subtype.ext (add_assoc _ _ _))
  oplus_comm x y := by cases x <;> cases y <;>
    first | rfl | exact congrArg coe (Subtype.ext (add_comm _ _))
  bot_oplus x := by cases x <;> first | rfl | exact congrArg coe (Subtype.ext (zero_add _))
  top_oplus x := by cases x <;> rfl
  oplus_inf_distrib_left x y z := by cases x <;> cases y <;> cases z <;>
    first | rfl | exact congrArg coe (Subtype.ext (add_inf _ _ _))
  odot_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  odot_comm x y := by cases x <;> cases y <;> rfl
  top_odot x := by cases x <;> rfl
  bot_odot x := by cases x <;> rfl
  odot_sup_distrib_left x y z := by
    cases x with | none => rfl | some a => cases y <;> cases z <;> exact congrArg coe (Subtype.ext
      (by first | exact (sup_idem a.1).symm | exact (sup_eq_left.mpr a.2).symm |
        exact (sup_eq_right.mpr a.2).symm | exact (sup_idem (0 : G)).symm))

theorem bot_eq_of_zero : (⊥ : TopConeCarrier G) = of (le_rfl : (0 : G) ≤ 0) := rfl
theorem top_eq_top : (⊤ : TopConeCarrier G) = top := rfl
@[simp, grind =] theorem coe_le_coe_iff (a b : { g : G // 0 ≤ g }) : coe a ≤ coe b ↔ a.1 ≤ b.1 :=
  Iff.rfl
@[simp, grind =] theorem of_le_of_iff {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    of h₁ ≤ of h₂ ↔ g₁ ≤ g₂ := Iff.rfl
@[simp, grind =] theorem coe_oplus_coe (a b : { g : G // 0 ≤ g }) :
    oplus (coe a) (coe b) = of (add_nonneg a.2 b.2) := rfl
@[simp, grind =] theorem of_oplus_of {g₁ g₂ : G} (h₁ : 0 ≤ g₁) (h₂ : 0 ≤ g₂) :
    oplus (of h₁) (of h₂) = of (add_nonneg h₁ h₂) := rfl
@[simp, grind =] theorem coe_odot_coe (a b : { g : G // 0 ≤ g }) : odot (coe a) (coe b) = ⊥ := rfl
end

/-- `TopConeCarrier G` is a positive cone with top (`IsTopCone`). -/
theorem isTopCone_topConeCarrier {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    IsTopCone (TopConeCarrier G) where
  nontrivial := ⟨⟨⊥, ⊤, Option.some_ne_none _⟩⟩
  mem_Inf_iff_ne_top x := by
    cases x using recTopCoe with
    | topCase =>
      rw [LBisemiring.mem_Inf_iff, ← top_eq_top, LBisemiring.top_odot, top_eq_top]
      exact iff_of_false (coe_ne_top ⟨0, le_rfl⟩).symm (· rfl)
    | coeCase a =>
      rw [LBisemiring.mem_Inf_iff, coe_odot_coe, top_eq_top]; exact iff_of_true rfl (coe_ne_top a)
  inf_oplus_ne_top hx hy := by
    rw [← coe_untop hx, ← coe_untop hy, coe_oplus_coe]; exact of_ne_top _
  inf_add_cancel {x y z} hx hy hz heq := by
    rw [← coe_untop hx, ← coe_untop hy, ← coe_untop hz, coe_oplus_coe, coe_oplus_coe] at heq
    rw [← coe_untop hx, ← coe_untop hy]
    exact congrArg coe (Subtype.ext (add_right_cancel ((of_inj _ _).mp heq)))
  inf_exists_add_of_le {x y} hx hy hle := by
    rw [← coe_untop hx, ← coe_untop hy] at hle ⊢
    exact ⟨of (sub_nonneg.mpr ((coe_le_coe_iff _ _).mp hle)), of_ne_top _,
      congrArg coe (Subtype.ext (add_sub_cancel _ _))⟩

section
variable {G H : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
  [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H]
/-- Functorial action of `LatticeAddMonoidHom G H` on `TopConeCarrier`. -/
@[expose] def map (f : LatticeAddMonoidHom G H) :
    LBisemiringHom (TopConeCarrier G) (TopConeCarrier H) :=
  topConeHomOfConeMap isTopCone_topConeCarrier isTopCone_topConeCarrier
    (recTopCoe ⊤ (fun a ↦ of (Delta.map_nonneg_of_map_inf f a.2)))
    (by exact congrArg coe (Subtype.ext (map_zero f))) rfl
    (fun x y ↦ by cases x <;> cases y <;>
      first | rfl | exact congrArg coe (Subtype.ext (map_inf f _ _)))
    (fun x y ↦ by cases x <;> cases y <;>
      first | rfl | exact congrArg coe (Subtype.ext (map_sup f _ _)))
    (fun x y ↦ by cases x <;> cases y <;>
      first | rfl | exact congrArg coe (Subtype.ext (map_add f _ _)))
    (fun x hx ↦ by rw [← coe_untop hx]; exact of_ne_top _)
@[simp, grind =] theorem map_top (f : LatticeAddMonoidHom G H) : map f ⊤ = ⊤ := rfl
@[simp, grind =] theorem map_of (f : LatticeAddMonoidHom G H) {g : G} (hg : 0 ≤ g) :
    map f (of hg) = of (Delta.map_nonneg_of_map_inf f hg) := rfl
@[simp, grind =] theorem map_coe (f : LatticeAddMonoidHom G H) (a : { g : G // 0 ≤ g }) :
    map f (coe a) = of (Delta.map_nonneg_of_map_inf f a.2) := rfl
end
end TopConeCarrier

export TopConeCarrier (isTopCone_topConeCarrier)

/-- Transport an `MVEquiv A B` between `V(C)`-algebras to an `LBisemiringEquiv`. -/
def MVEquiv.thetaLBisemiringEquiv {A B : Type*} [MVAlgebra A] [MVAlgebra B]
    (hA : IsInVC A) (hB : IsInVC B) (e : MVEquiv A B) :
    @LBisemiringEquiv (ThetaSub A) (ThetaSub B) (thetaLBisemiring hA) (thetaLBisemiring hB) :=
  let _ := thetaLBisemiring hA; let _ := thetaLBisemiring hB
  let f := MVHom.mapThetaSub hA hB e.toMVHom; let g := MVHom.mapThetaSub hB hA e.symm.toMVHom
  ⟨⟨f, g, fun x ↦ ThetaSub.ext (e.symm_apply_apply x.val),
    fun y ↦ ThetaSub.ext (e.apply_symm_apply y.val)⟩,
   map_bot f, map_top f, (map_inf f · ·), (map_sup f · ·), (f.map_oplus · ·), (f.map_odot · ·)⟩

/-- Explicit $\ell$-bisemiring isomorphism `ThetaSub (MVAlgebra.Delta G) ≃ TopConeCarrier G`. -/
noncomputable def thetaDeltaEquivTopConeCarrier (G : Type u)
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] :
    @LBisemiringEquiv (ThetaSub (Delta G)) (TopConeCarrier G)
      (thetaLBisemiring Delta.isPerfect.isInVC) _ := by
  classical
  let _ := thetaLBisemiring (A := Delta G) Delta.isPerfect.isInVC
  let rIso := Delta.radicalOrderIso G
  have h1 : (mvOne : Delta G) ∉ radical (Delta G) := mt mem_radical_iff_isInfinitesimal.mp
    (@not_isInfinitesimal_one _ _ Delta.isPerfect.nontrivial)
  let fwd : ThetaSub (Delta G) → TopConeCarrier G := fun x ↦
    if hx : x.val ∈ radical (Delta G) then TopConeCarrier.coe (rIso ⟨x.val, hx⟩) else ⊤
  let bwd : TopConeCarrier G → ThetaSub (Delta G) := TopConeCarrier.recTopCoe
    ⟨mvOne, mvOne_mem_theta⟩ (fun g ↦ ⟨(rIso.symm g).1, mem_theta_of_mem_radical (rIso.symm g).2⟩)
  have memInf := thetaSub_mem_Inf_or_eq_top_of_isPerfect (A := Delta G) Delta.isPerfect
  have radOf : ∀ {x : ThetaSub (Delta G)}, x ∈ LBisemiring.Inf _ →
      x.val ∈ radical (Delta G) := (mem_Inf_thetaSub_iff Delta.isPerfect.isInVC).mp
  have hft : fwd ⊤ = ⊤ := by simp only [fwd, thetaLBisemiring_top_val, h1, ↓reduceDIte]
  have hleft : ∀ x, bwd (fwd x) = x := fun x ↦ by
    rcases memInf x with hx | rfl
    · simp only [fwd, radOf hx, ↓reduceDIte, bwd]
      exact ThetaSub.ext (congrArg Subtype.val (rIso.symm_apply_apply ⟨x.val, radOf hx⟩))
    · rw [hft]; rfl
  have hright : ∀ y, fwd (bwd y) = y := fun y ↦ by
    cases y using TopConeCarrier.recTopCoe with | topCase => exact hft | coeCase g =>
      change fwd ⟨(rIso.symm g).1, _⟩ = TopConeCarrier.coe g
      simp only [fwd, (rIso.symm g).2, ↓reduceDIte, rIso.apply_symm_apply]
  have hle : ∀ x y, x ≤ y ↔ fwd x ≤ fwd y := fun x y ↦ by
    rcases memInf x with hx | rfl <;> rcases memInf y with hy | rfl
    · simp only [fwd, radOf hx, radOf hy, ↓reduceDIte, TopConeCarrier.coe_le_coe_iff]
      exact Delta.mvLe_iff_le.trans (rIso.map_rel_iff' (a := ⟨x.val, _⟩) (b := ⟨y.val, _⟩)).symm
    · simp only [fwd, radOf hx, ↓reduceDIte, hft]; exact iff_of_true (mvLe_one _) le_top
    · simp only [fwd, radOf hy, ↓reduceDIte, hft]
      exact iff_of_false (fun h ↦ h1 ((one_mvLe_iff.mp h) ▸ radOf hy))
        (by change ¬ TopConeCarrier.top ≤ TopConeCarrier.coe _; exact id)
    · simp only [hft, le_rfl]
  let eqv : ThetaSub (Delta G) ≃o TopConeCarrier G :=
    ⟨⟨fwd, bwd, hleft, hright⟩, fun {x y} ↦ (hle x y).symm⟩
  exact
    { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright,
      map_bot' := by
        simp only [fwd, thetaLBisemiring_bot_val, (radical (Delta G)).mvZero_mem, ↓reduceDIte]
        exact congrArg TopConeCarrier.coe (Subtype.ext Delta.radicalOrderIso_zero),
      map_top' := hft, map_inf' := eqv.map_inf, map_sup' := eqv.map_sup,
      map_oplus' := fun x y ↦ by
        rcases memInf x with hx | rfl <;> rcases memInf y with hy | rfl
        · have hrx := radOf hx; have hry := radOf hy; change fwd ⟨mvAdd x.val y.val, _⟩ = _
          simp only [fwd, (radical (Delta G)).mvAdd_mem hrx hry, hrx, hry, ↓reduceDIte,
            TopConeCarrier.coe_oplus_coe]
          exact congrArg TopConeCarrier.coe
            (Subtype.ext (Delta.radicalOrderIso_mvAdd ⟨x.val, hrx⟩ ⟨y.val, hry⟩))
        all_goals simp only [LBisemiring.oplus_top, LBisemiring.top_oplus, hft],
      map_odot' := fun x y ↦ by
        rcases memInf x with hx | rfl <;> rcases memInf y with hy | rfl
        · have hrx := radOf hx; have hry := radOf hy; change fwd ⟨mvMul x.val y.val, _⟩ = _
          simp only [fwd, mvMul_eq_zero_of_mem_radical Delta.isPerfect.isInVC hrx hry,
            (radical (Delta G)).mvZero_mem, hrx, hry, ↓reduceDIte, TopConeCarrier.coe_odot_coe]
          exact congrArg TopConeCarrier.coe (Subtype.ext Delta.radicalOrderIso_zero)
        all_goals simp only [LBisemiring.odot_top, LBisemiring.top_odot, hft] }

theorem thetaDeltaEquivTopConeCarrier_top {G : Type u} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] :
    let _ := thetaLBisemiring (A := Delta G) Delta.isPerfect.isInVC
    (thetaDeltaEquivTopConeCarrier G) ⊤ = ⊤ :=
  let _ := thetaLBisemiring (A := Delta G) Delta.isPerfect.isInVC
  (thetaDeltaEquivTopConeCarrier G).map_top

@[simp] theorem thetaDeltaEquivTopConeCarrier_ofZero {G : Type u} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {g : G} (hg : 0 ≤ g) :
    let x : ThetaSub (Delta G) :=
      ⟨Delta.ofZero hg, mem_theta_of_mem_radical (Delta.mem_radical_iff.mpr rfl)⟩
    thetaDeltaEquivTopConeCarrier G x = TopConeCarrier.of hg := by
  classical
  have hr : Delta.ofZero hg ∈ radical (Delta G) := Delta.mem_radical_iff.mpr rfl
  change (if hx : _ then TopConeCarrier.coe (Delta.radicalOrderIso G ⟨_, hx⟩) else ⊤) = _
  rw [dite_eq_left_of_eq_true (eq_true hr)]; rfl

/-- For every perfect MV-algebra `P`, `ThetaSub P` is a positive cone with top (`IsTopCone`). -/
theorem IsPerfect.isTopCone_thetaSub {P : Type*} [MVAlgebra P] (hP : IsPerfect P) :
    @IsTopCone (ThetaSub P) (thetaLBisemiring hP.isInVC) :=
  let _ := thetaLBisemiring hP.isInVC
  let _ := thetaLBisemiring (A := Delta (deltaInvCarrier P hP)) Delta.isPerfect.isInVC
  IsTopCone.of_lbisemiringEquiv isTopCone_topConeCarrier
    ((MVEquiv.thetaLBisemiringEquiv Delta.isPerfect.isInVC hP.isInVC hP.deltaEquiv).symm.trans
      (thetaDeltaEquivTopConeCarrier (deltaInvCarrier P hP)))

/-- The functor `θ : MVAlgebra.PerfectCat ⥤ TopConeCat`. -/
@[expose] def thetaPerfectFunctor : PerfectCat.{u} ⥤ TopConeCat.{u} where
  obj P := @TopConeCat.of (ThetaSub P) (thetaLBisemiring P.isPerfect.isInVC)
    (IsPerfect.isTopCone_thetaSub P.isPerfect)
  map {P Q} f := @TopConeCat.ofHom (ThetaSub P) (ThetaSub Q)
    (thetaLBisemiring P.isPerfect.isInVC) (thetaLBisemiring Q.isPerfect.isInVC)
    (IsPerfect.isTopCone_thetaSub P.isPerfect) (IsPerfect.isTopCone_thetaSub Q.isPerfect)
    (MVHom.mapThetaSub P.isPerfect.isInVC Q.isPerfect.isInVC f.hom)
  map_id _ := TopConeCat.ext fun _ ↦ ThetaSub.ext rfl
  map_comp _ _ := TopConeCat.ext fun _ ↦ ThetaSub.ext rfl

theorem thetaPerfectFunctor_obj_carrier (P : PerfectCat.{u}) :
    (thetaPerfectFunctor.obj P : Type u) = ThetaSub P := rfl
@[simp] theorem thetaPerfectFunctor_map_apply {P Q : PerfectCat.{u}} (f : P ⟶ Q)
    (x : ThetaSub P) : (thetaPerfectFunctor.map f x).val = f.hom x.val := rfl
theorem thetaPerfectFunctor_comp_forgetToLBisemiringCat :
    thetaPerfectFunctor.{u} ⋙ TopConeCat.forgetToLBisemiringCat.{u} =
      PerfectCat.forgetToVCCat.{u} ⋙ thetaFunctor.{u} := rfl

/-! ### Grothendieck Reconstruction and Categorical Equivalences -/

/-- Setoid defining the Grothendieck difference quotient on `{x : S // x ≠ ⊤}`. -/
@[expose] def coneSetoid (S : Type*) [LBisemiring S] (hS : IsTopCone S) :
    Setoid ({x : S // x ≠ ⊤} × {x : S // x ≠ ⊤}) where
  r p q := oplus p.1.1 q.2.1 = oplus q.1.1 p.2.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, fun {p q r} hpq hqr ↦ by
    let _ : Std.Associative (oplus (S := S)) := ⟨oplus_assoc⟩
    let _ : Std.Commutative (oplus (S := S)) := ⟨oplus_comm⟩
    exact hS.inf_add_cancel (hS.inf_oplus_ne_top p.1.2 r.2.2) (hS.inf_oplus_ne_top r.1.2 p.2.2)
      q.1.2 (by rw [show oplus (oplus p.1.1 r.2.1) q.1.1 = oplus p.1.1 (oplus q.1.1 r.2.1) by
        ac_rfl, hqr, show oplus p.1.1 (oplus r.1.1 q.2.1) = oplus (oplus p.1.1 q.2.1) r.1.1 by
        ac_rfl, hpq]; ac_rfl)⟩

/-- Grothendieck abelian $\ell$-group reconstructed from `{x : S // x ≠ ⊤}` for `IsTopCone S`. -/
@[expose] def TopConeGrothendieck (S : Type*) [LBisemiring S] (hS : IsTopCone S) : Type _ :=
  Quotient (coneSetoid S hS)

namespace TopConeGrothendieck
section
variable {S : Type*} [LBisemiring S] {hS : IsTopCone S}
local instance instAssocOplus : Std.Associative (oplus (S := S)) := ⟨oplus_assoc⟩
local instance instCommOplus : Std.Commutative (oplus (S := S)) := ⟨oplus_comm⟩

/-- Construct `a - b` in `TopConeGrothendieck S hS` from non-top elements `a, b : S`. -/
@[expose] def mk (a b : S) (ha : a ≠ ⊤) (hb : b ≠ ⊤) : TopConeGrothendieck S hS :=
  Quotient.mk (coneSetoid S hS) (⟨a, ha⟩, ⟨b, hb⟩)
theorem mk_eq_iff {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) :
    (mk a₁ b₁ ha₁ hb₁ : TopConeGrothendieck S hS) = mk a₂ b₂ ha₂ hb₂ ↔
      oplus a₁ b₂ = oplus a₂ b₁ := Quotient.eq (r := coneSetoid S hS)
@[elab_as_elim] theorem ind {motive : TopConeGrothendieck S hS → Prop}
    (h : ∀ (a b : S) (ha : a ≠ ⊤) (hb : b ≠ ⊤), motive (mk a b ha hb)) : ∀ x, motive x :=
  Quotient.ind fun p ↦ h p.1.1 p.2.1 p.1.2 p.2.2
theorem ind₂ {motive : TopConeGrothendieck S hS → TopConeGrothendieck S hS → Prop}
    (h : ∀ (a₁ b₁ : S) (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤) (a₂ b₂ : S) (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤),
      motive (mk a₁ b₁ ha₁ hb₁) (mk a₂ b₂ ha₂ hb₂)) (x y) : motive x y :=
  Quotient.ind₂ (fun p q ↦ h p.1.1 p.2.1 p.1.2 p.2.2 q.1.1 q.2.1 q.1.2 q.2.2) x y
theorem ind₃ {motive : TopConeGrothendieck S hS → TopConeGrothendieck S hS →
    TopConeGrothendieck S hS → Prop}
    (h : ∀ (a₁ b₁ : S) (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤) (a₂ b₂ : S) (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤)
      (a₃ b₃ : S) (ha₃ : a₃ ≠ ⊤) (hb₃ : b₃ ≠ ⊤),
      motive (mk a₁ b₁ ha₁ hb₁) (mk a₂ b₂ ha₂ hb₂) (mk a₃ b₃ ha₃ hb₃)) (x y z) :
    motive x y z := ind (fun a₁ b₁ ha₁ hb₁ ↦ ind₂ (h a₁ b₁ ha₁ hb₁) y z) x

instance instAddCommGroup : AddCommGroup (TopConeGrothendieck S hS) := by
  let z0 : Zero (TopConeGrothendieck S hS) := ⟨mk ⊥ ⊥ hS.bot_ne_top hS.bot_ne_top⟩
  let a0 : Add (TopConeGrothendieck S hS) := ⟨Quotient.lift₂
    (fun p q ↦ mk (oplus p.1.1 q.1.1) (oplus p.2.1 q.2.1)
      (hS.inf_oplus_ne_top p.1.2 q.1.2) (hS.inf_oplus_ne_top p.2.2 q.2.2))
    fun p₁ q₁ p₂ q₂ hp hq ↦ (mk_eq_iff _ _ _ _).mpr <| by
      rw [show oplus (oplus p₁.1.1 q₁.1.1) (oplus p₂.2.1 q₂.2.1) =
          oplus (oplus p₁.1.1 p₂.2.1) (oplus q₁.1.1 q₂.2.1) by ac_rfl, hp, hq]; ac_rfl⟩
  let n0 : Neg (TopConeGrothendieck S hS) := ⟨Quotient.lift (fun p ↦ mk p.2.1 p.1.1 p.2.2 p.1.2)
    fun p _ hp ↦ (mk_eq_iff _ _ _ _).mpr (by dsimp; rw [oplus_comm p.2.1, ← hp, oplus_comm])⟩
  exact
    { add := a0.add, zero := z0.zero, neg := n0.neg, nsmul := nsmulRec, zsmul := zsmulRec,
      add_assoc := ind₃ fun _ _ _ _ _ _ _ _ _ _ _ _ ↦
        (mk_eq_iff _ _ _ _).mpr (by dsimp [a0]; ac_rfl),
      zero_add := ind fun _ _ _ _ ↦
        (mk_eq_iff _ _ _ _).mpr (by dsimp [z0, a0]; rw [bot_oplus, bot_oplus]),
      add_zero := ind fun _ _ _ _ ↦
        (mk_eq_iff _ _ _ _).mpr (by dsimp [z0, a0]; rw [oplus_bot, oplus_bot]),
      neg_add_cancel := ind fun _ _ _ _ ↦
        (mk_eq_iff _ _ _ _).mpr (by dsimp [z0, a0, n0]; rw [oplus_bot, bot_oplus, oplus_comm]),
      add_comm := ind₂ fun _ _ _ _ _ _ _ _ ↦ (mk_eq_iff _ _ _ _).mpr (by dsimp [a0]; ac_rfl) }

theorem zero_def : (0 : TopConeGrothendieck S hS) = mk ⊥ ⊥ hS.bot_ne_top hS.bot_ne_top := rfl
@[simp, grind =] theorem mk_add_mk {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤)
    (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) : (mk a₁ b₁ ha₁ hb₁ : TopConeGrothendieck S hS) +
      mk a₂ b₂ ha₂ hb₂ = mk (oplus a₁ a₂) (oplus b₁ b₂)
      (hS.inf_oplus_ne_top ha₁ ha₂) (hS.inf_oplus_ne_top hb₁ hb₂) := rfl
@[simp, grind =] theorem neg_mk {a b : S} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    -(mk a b ha hb : TopConeGrothendieck S hS) = mk b a hb ha := rfl

instance instLattice : Lattice (TopConeGrothendieck S hS) := by
  have le_wd : ∀ {p₁ q₁ p₂ q₂ : {x : S // x ≠ ⊤} × {x : S // x ≠ ⊤}},
      oplus p₁.1.1 p₂.2.1 = oplus p₂.1.1 p₁.2.1 →
      oplus q₁.1.1 q₂.2.1 = oplus q₂.1.1 q₁.2.1 →
      oplus p₁.1.1 q₁.2.1 ≤ oplus q₁.1.1 p₁.2.1 → oplus p₂.1.1 q₂.2.1 ≤ oplus q₂.1.1 p₂.2.1 :=
    fun {p₁ q₁ p₂ q₂} hp hq hle ↦ (hS.oplus_le_oplus_iff_left (hS.inf_oplus_ne_top p₂.1.2 q₂.2.2)
      (hS.inf_oplus_ne_top q₂.1.2 p₂.2.2) (hS.inf_oplus_ne_top q₁.1.2 p₁.2.2)).mp <| by
      calc oplus (oplus p₂.1.1 q₂.2.1) (oplus q₁.1.1 p₁.2.1)
          = oplus (oplus p₂.1.1 p₁.2.1) (oplus q₁.1.1 q₂.2.1) := by ac_rfl
        _ = oplus (oplus p₁.1.1 q₁.2.1) (oplus p₂.2.1 q₂.1.1) := by rw [← hp, hq]; ac_rfl
        _ ≤ oplus (oplus q₁.1.1 p₁.2.1) (oplus p₂.2.1 q₂.1.1) := oplus_mono_left _ hle
        _ = oplus (oplus q₂.1.1 p₂.2.1) (oplus q₁.1.1 p₁.2.1) := by ac_rfl
  have bin_wd (op : S → S → S) (hd : ∀ {u v w : S}, u ≠ ⊤ → v ≠ ⊤ → w ≠ ⊤ →
      oplus (op u v) w = op (oplus u w) (oplus v w))
      {p₁ q₁ p₂ q₂ : {x : S // x ≠ ⊤} × {x : S // x ≠ ⊤}}
      (hp : oplus p₁.1.1 p₂.2.1 = oplus p₂.1.1 p₁.2.1)
      (hq : oplus q₁.1.1 q₂.2.1 = oplus q₂.1.1 q₁.2.1) :
      oplus (op (oplus p₁.1.1 q₁.2.1) (oplus q₁.1.1 p₁.2.1)) (oplus p₂.2.1 q₂.2.1) =
      oplus (op (oplus p₂.1.1 q₂.2.1) (oplus q₂.1.1 p₂.2.1)) (oplus p₁.2.1 q₁.2.1) := by
    have cx : ∀ a b c d e f : S, oplus a d = oplus c b →
        oplus (oplus a e) (oplus d f) = oplus (oplus c f) (oplus b e) := fun a b c d e f h ↦ by
      rw [show oplus (oplus a e) (oplus d f) = oplus (oplus a d) (oplus e f) by ac_rfl, h]; ac_rfl
    rw [hd (hS.inf_oplus_ne_top p₁.1.2 q₁.2.2) (hS.inf_oplus_ne_top q₁.1.2 p₁.2.2)
        (hS.inf_oplus_ne_top p₂.2.2 q₂.2.2), hd (hS.inf_oplus_ne_top p₂.1.2 q₂.2.2)
        (hS.inf_oplus_ne_top q₂.1.2 p₂.2.2) (hS.inf_oplus_ne_top p₁.2.2 q₁.2.2),
      cx _ _ _ _ _ _ hp, oplus_comm p₂.2.1 q₂.2.1, cx _ _ _ _ _ _ hq, oplus_comm q₁.2.1 p₁.2.1]
  have hrotL : ∀ (x y z w u : S), oplus x u ≤ oplus y z →
      oplus (oplus x w) u ≤ oplus y (oplus z w) :=
    fun x y z w u h ↦ (show oplus (oplus x w) u = oplus (oplus x u) w by ac_rfl) ▸
      (show oplus y (oplus z w) = oplus (oplus y z) w by ac_rfl) ▸ oplus_mono_left w h
  have hrotR : ∀ (x y z w u : S), oplus x z ≤ oplus y u →
      oplus x (oplus z w) ≤ oplus (oplus y w) u :=
    fun x y z w u h ↦ (show oplus x (oplus z w) = oplus (oplus x z) w by ac_rfl) ▸
      (show oplus (oplus y w) u = oplus (oplus y u) w by ac_rfl) ▸ oplus_mono_left w h
  exact
    { le := Quotient.lift₂ (fun p q ↦ oplus p.1.1 q.2.1 ≤ oplus q.1.1 p.2.1)
        fun _ _ _ _ hp hq ↦ propext ⟨le_wd hp hq, le_wd hp.symm hq.symm⟩,
      le_refl := ind fun _ _ _ _ ↦ le_rfl,
      le_trans := ind₃ fun a₁ b₁ ha₁ hb₁ a₂ b₂ ha₂ hb₂ a₃ b₃ ha₃ hb₃ hxy hyz ↦ by
        change oplus a₁ b₃ ≤ oplus a₃ b₁
        rw [← hS.oplus_le_oplus_iff_left (hS.inf_oplus_ne_top ha₁ hb₃)
          (hS.inf_oplus_ne_top ha₃ hb₁) (hS.inf_oplus_ne_top ha₂ hb₂),
          show oplus (oplus a₁ b₃) (oplus a₂ b₂) = oplus (oplus a₁ b₂) (oplus a₂ b₃) by ac_rfl,
          show oplus (oplus a₃ b₁) (oplus a₂ b₂) = oplus (oplus a₂ b₁) (oplus a₃ b₂) by ac_rfl]
        exact LBisemiring.oplus_mono hxy hyz,
      le_antisymm := ind₂ fun _ _ _ _ _ _ _ _ h₁ h₂ ↦ (mk_eq_iff _ _ _ _).mpr (le_antisymm h₁ h₂),
      sup := Quotient.lift₂ (fun p q ↦ mk (oplus p.1.1 q.2.1 ⊔ oplus q.1.1 p.2.1)
        (oplus p.2.1 q.2.1) (hS.sup_ne_top (hS.inf_oplus_ne_top p.1.2 q.2.2)
          (hS.inf_oplus_ne_top q.1.2 p.2.2)) (hS.inf_oplus_ne_top p.2.2 q.2.2))
        fun _ _ _ _ hp hq ↦ (mk_eq_iff _ _ _ _).mpr
          (bin_wd (· ⊔ ·) hS.oplus_sup_distrib_right hp hq),
      le_sup_left := Quotient.ind₂ fun p₁ p₂ ↦
        show oplus p₁.1.1 (oplus p₁.2.1 p₂.2.1) ≤
            oplus (oplus p₁.1.1 p₂.2.1 ⊔ oplus p₂.1.1 p₁.2.1) p₁.2.1 from
          (show oplus p₁.1.1 (oplus p₁.2.1 p₂.2.1) = oplus (oplus p₁.1.1 p₂.2.1) p₁.2.1 by
            ac_rfl) ▸ oplus_mono_left p₁.2.1 le_sup_left,
      le_sup_right := Quotient.ind₂ fun p₁ p₂ ↦
        show oplus p₂.1.1 (oplus p₁.2.1 p₂.2.1) ≤
            oplus (oplus p₁.1.1 p₂.2.1 ⊔ oplus p₂.1.1 p₁.2.1) p₂.2.1 from
          (oplus_assoc p₂.1.1 p₁.2.1 p₂.2.1) ▸ oplus_mono_left p₂.2.1 le_sup_right,
      sup_le := ind₃ fun a₁ b₁ ha₁ hb₁ a₂ b₂ ha₂ hb₂ c d _ hd hxz hyz ↦
        show oplus (oplus a₁ b₂ ⊔ oplus a₂ b₁) d ≤ oplus c (oplus b₁ b₂) from by
          rw [hS.oplus_sup_distrib_right (hS.inf_oplus_ne_top ha₁ hb₂)
            (hS.inf_oplus_ne_top ha₂ hb₁) hd]
          exact sup_le (hrotL _ _ _ _ _ hxz)
            ((show oplus c (oplus b₁ b₂) = oplus c (oplus b₂ b₁) by ac_rfl) ▸ hrotL _ _ _ _ _ hyz),
      inf := Quotient.lift₂ (fun p q ↦ mk (oplus p.1.1 q.2.1 ⊓ oplus q.1.1 p.2.1)
        (oplus p.2.1 q.2.1) (hS.inf_ne_top (hS.inf_oplus_ne_top p.1.2 q.2.2)
          (hS.inf_oplus_ne_top q.1.2 p.2.2)) (hS.inf_oplus_ne_top p.2.2 q.2.2))
        fun _ _ _ _ hp hq ↦ (mk_eq_iff _ _ _ _).mpr
          (bin_wd (· ⊓ ·) (fun {u v w} _ _ _ ↦ LBisemiring.oplus_inf_distrib_right u v w) hp hq),
      inf_le_left := Quotient.ind₂ fun p₁ p₂ ↦
        show oplus (oplus p₁.1.1 p₂.2.1 ⊓ oplus p₂.1.1 p₁.2.1) p₁.2.1 ≤
            oplus p₁.1.1 (oplus p₁.2.1 p₂.2.1) from
          (show oplus p₁.1.1 (oplus p₁.2.1 p₂.2.1) = oplus (oplus p₁.1.1 p₂.2.1) p₁.2.1 by
            ac_rfl) ▸ oplus_mono_left p₁.2.1 inf_le_left,
      inf_le_right := Quotient.ind₂ fun p₁ p₂ ↦
        show oplus (oplus p₁.1.1 p₂.2.1 ⊓ oplus p₂.1.1 p₁.2.1) p₂.2.1 ≤
            oplus p₂.1.1 (oplus p₁.2.1 p₂.2.1) from
          (oplus_assoc p₂.1.1 p₁.2.1 p₂.2.1) ▸ oplus_mono_left p₂.2.1 inf_le_right,
      le_inf := ind₃ fun c d _ _ a₁ b₁ _ _ a₂ b₂ _ _ hxy hxz ↦
        show oplus c (oplus b₁ b₂) ≤ oplus (oplus a₁ b₂ ⊓ oplus a₂ b₁) d from by
          rw [LBisemiring.oplus_inf_distrib_right]
          exact le_inf (hrotR _ _ _ _ _ hxy)
            ((show oplus c (oplus b₁ b₂) = oplus c (oplus b₂ b₁) by ac_rfl) ▸ hrotR _ _ _ _ _ hxz) }

@[simp, grind =] theorem mk_le_iff {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤)
    (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) : (mk a₁ b₁ ha₁ hb₁ : TopConeGrothendieck S hS) ≤
      mk a₂ b₂ ha₂ hb₂ ↔ oplus a₁ b₂ ≤ oplus a₂ b₁ := Iff.rfl
@[simp, grind =] theorem mk_sup_mk {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤)
    (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) : (mk a₁ b₁ ha₁ hb₁ : TopConeGrothendieck S hS) ⊔
      mk a₂ b₂ ha₂ hb₂ = mk (oplus a₁ b₂ ⊔ oplus a₂ b₁) (oplus b₁ b₂)
      (hS.sup_ne_top (hS.inf_oplus_ne_top ha₁ hb₂) (hS.inf_oplus_ne_top ha₂ hb₁))
      (hS.inf_oplus_ne_top hb₁ hb₂) := rfl
@[simp, grind =] theorem mk_inf_mk {a₁ b₁ a₂ b₂ : S} (ha₁ : a₁ ≠ ⊤) (hb₁ : b₁ ≠ ⊤)
    (ha₂ : a₂ ≠ ⊤) (hb₂ : b₂ ≠ ⊤) : (mk a₁ b₁ ha₁ hb₁ : TopConeGrothendieck S hS) ⊓
      mk a₂ b₂ ha₂ hb₂ = mk (oplus a₁ b₂ ⊓ oplus a₂ b₁) (oplus b₁ b₂)
      (hS.inf_ne_top (hS.inf_oplus_ne_top ha₁ hb₂) (hS.inf_oplus_ne_top ha₂ hb₁))
      (hS.inf_oplus_ne_top hb₁ hb₂) := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (TopConeGrothendieck S hS) where
  add_le_add_left x y h z := by
    revert h; refine ind₃ (motive := fun x y z ↦ x ≤ y → x + z ≤ y + z)
      (fun a₁ b₁ ha₁ hb₁ a₂ b₂ ha₂ hb₂ c d hc hd h ↦ ?_) x y z
    rw [mk_add_mk, mk_add_mk, mk_le_iff,
      show oplus (oplus a₁ c) (oplus b₂ d) = oplus (oplus a₁ b₂) (oplus c d) by ac_rfl,
      show oplus (oplus a₂ c) (oplus b₁ d) = oplus (oplus a₂ b₁) (oplus c d) by ac_rfl,
      hS.oplus_le_oplus_iff_left (hS.inf_oplus_ne_top ha₁ hb₂) (hS.inf_oplus_ne_top ha₂ hb₁)
        (hS.inf_oplus_ne_top hc hd)]
    exact h

theorem zero_le_mk_bot {a : S} (ha : a ≠ ⊤) :
    (0 : TopConeGrothendieck S hS) ≤ mk a ⊥ ha hS.bot_ne_top := by
  rw [zero_def, mk_le_iff, bot_oplus, oplus_bot]; exact bot_le
theorem mk_bot_injective : ∀ {a₁ a₂ : S} (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤),
    (mk a₁ ⊥ ha₁ hS.bot_ne_top : TopConeGrothendieck S hS) =
      mk a₂ ⊥ ha₂ hS.bot_ne_top → a₁ = a₂ := fun _ _ heq ↦ by
  rw [mk_eq_iff, oplus_bot, oplus_bot] at heq; exact heq
theorem exists_eq_mk_bot {x : TopConeGrothendieck S hS} (hx : 0 ≤ x) :
    ∃ (a : S) (ha : a ≠ ⊤), x = mk a ⊥ ha hS.bot_ne_top := by
  induction x using ind with | h a b ha hb =>
  rw [zero_def, mk_le_iff, bot_oplus, oplus_bot] at hx
  obtain ⟨c, hc, hsum⟩ := hS.inf_exists_add_of_le hb ha hx
  exact ⟨c, hc, (mk_eq_iff ha hb hc hS.bot_ne_top).mpr (by rw [oplus_bot, oplus_comm, hsum])⟩
end

/-- Functorial `LatticeAddMonoidHom` induced by `φ : LBisemiringHom S T`. -/
@[expose] def map {S T : Type*} [LBisemiring S] [LBisemiring T] (hS : IsTopCone S)
    (hT : IsTopCone T) (φ : LBisemiringHom S T) :
    LatticeAddMonoidHom (TopConeGrothendieck S hS) (TopConeGrothendieck T hT) where
  toFun := Quotient.lift (fun p ↦ mk (φ p.1.1) (φ p.2.1) (φ.map_ne_top_of_isTopCone hS hT p.1.2)
      (φ.map_ne_top_of_isTopCone hS hT p.2.2)) fun _ _ hp ↦ (mk_eq_iff _ _ _ _).mpr <| by
    dsimp; rw [← φ.map_oplus, ← φ.map_oplus, hp]
  map_zero' := (mk_eq_iff _ _ _ _).mpr (by dsimp; rw [map_bot])
  map_add' := ind₂ fun _ _ _ _ _ _ _ _ ↦ (mk_eq_iff _ _ _ _).mpr (by
    dsimp; rw [φ.map_oplus, φ.map_oplus])
  map_sup' := ind₂ fun _ _ _ _ _ _ _ _ ↦ by
    rw [mk_sup_mk]; exact (mk_eq_iff _ _ _ _).mpr (by
      simp only [map_sup, φ.map_oplus])
  map_inf' := ind₂ fun _ _ _ _ _ _ _ _ ↦ by
    rw [mk_inf_mk]; exact (mk_eq_iff _ _ _ _).mpr (by
      simp only [map_inf, φ.map_oplus])

@[simp, grind =] theorem map_mk {S T : Type*} [LBisemiring S] [LBisemiring T] (hS : IsTopCone S)
    (hT : IsTopCone T) (φ : LBisemiringHom S T) {a b : S} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    map hS hT φ (mk a b ha hb) =
      mk (φ a) (φ b) (φ.map_ne_top_of_isTopCone hS hT ha) (φ.map_ne_top_of_isTopCone hS hT hb) :=
  rfl
end TopConeGrothendieck

/-- Grothendieck functor `TopConeCat ⥤ Order.AbelianLGroupCat`. -/
@[expose] def topConeToLGroupFunctor : TopConeCat.{u} ⥤ AbelianLGroupCat.{u} where
  obj S := AbelianLGroupCat.of (TopConeGrothendieck S S.isTopCone)
  map {S T} f := AbelianLGroupCat.ofHom (TopConeGrothendieck.map S.isTopCone T.isTopCone f.hom)
  map_id _ := AbelianLGroupCat.ext (TopConeGrothendieck.ind fun _ _ _ _ ↦ rfl)
  map_comp _ _ := AbelianLGroupCat.ext (TopConeGrothendieck.ind fun _ _ _ _ ↦ rfl)
/-- Functor `Order.AbelianLGroupCat ⥤ TopConeCat` sending `G` to `TopConeCarrier G`. -/
@[expose] def lgroupToTopConeFunctor : AbelianLGroupCat.{u} ⥤ TopConeCat.{u} where
  obj G := TopConeCat.of (TopConeCarrier G) isTopCone_topConeCarrier
  map f :=
    TopConeCat.ofHom isTopCone_topConeCarrier isTopCone_topConeCarrier (TopConeCarrier.map f.hom)
  map_id _ := TopConeCat.ext
    (TopConeCarrier.recTopCoe (TopConeCarrier.map_top _) (fun _ ↦ TopConeCarrier.map_coe _ _))
  map_comp f g := TopConeCat.ext fun x ↦ by
    cases x using TopConeCarrier.recTopCoe with
    | topCase =>
      change TopConeCarrier.map _ ⊤ = TopConeCarrier.map g.hom (TopConeCarrier.map f.hom ⊤)
      rw [TopConeCarrier.map_top, TopConeCarrier.map_top, TopConeCarrier.map_top]
    | coeCase a =>
      change TopConeCarrier.map _ (TopConeCarrier.coe a) =
        TopConeCarrier.map g.hom (TopConeCarrier.map f.hom (TopConeCarrier.coe a))
      rw [TopConeCarrier.map_coe, TopConeCarrier.map_coe, TopConeCarrier.map_of,
        TopConeCarrier.of_inj]; rfl

private noncomputable def topConeUnitFwd (S : TopConeCat.{u}) (x : S) :
    TopConeCarrier (TopConeGrothendieck S S.isTopCone) := by
  classical
  exact if hx : x = ⊤ then ⊤ else TopConeCarrier.of (TopConeGrothendieck.zero_le_mk_bot hx)

private theorem topConeUnitFwd_top (S : TopConeCat.{u}) :
    topConeUnitFwd S ⊤ = ⊤ := by
  classical
  exact dite_eq_left_of_eq_true (eq_true rfl)

private theorem topConeUnitFwd_of_ne_top (S : TopConeCat.{u}) {x : S} (hx : x ≠ ⊤) :
    topConeUnitFwd S x = TopConeCarrier.of (TopConeGrothendieck.zero_le_mk_bot hx) := by
  classical
  exact dite_eq_right_of_eq_false (eq_false hx)

private noncomputable def topConeUnitLBisemiringEquiv (S : TopConeCat.{u}) :
    LBisemiringEquiv S (TopConeCarrier (TopConeGrothendieck S S.isTopCone)) := by
  classical
  let G := TopConeGrothendieck S S.isTopCone
  let fwd : S → TopConeCarrier G := topConeUnitFwd S
  let bwd : TopConeCarrier G → S := TopConeCarrier.recTopCoe (⊤ : S)
    (fun g ↦ (TopConeGrothendieck.exists_eq_mk_bot g.2).choose)
  have hft : fwd ⊤ = ⊤ := topConeUnitFwd_top S
  have hfnt : ∀ {x : S} (hx : x ≠ ⊤),
      fwd x = TopConeCarrier.of (TopConeGrothendieck.zero_le_mk_bot hx) :=
    fun hx ↦ topConeUnitFwd_of_ne_top S hx
  have hleft : ∀ x : S, bwd (fwd x) = x := fun x ↦ by
    by_cases hx : x = ⊤; · subst hx; rw [hft]; rfl
    simp only [hfnt hx, bwd]
    have hs := (TopConeGrothendieck.exists_eq_mk_bot
      (TopConeGrothendieck.zero_le_mk_bot (hS := S.isTopCone) hx)).choose_spec
    exact TopConeGrothendieck.mk_bot_injective hs.choose hx hs.choose_spec.symm
  have hright : ∀ y : TopConeCarrier G, fwd (bwd y) = y := fun y ↦ by
    cases y using TopConeCarrier.recTopCoe with | topCase => exact hft | coeCase g =>
      have hs := (TopConeGrothendieck.exists_eq_mk_bot g.2).choose_spec
      dsimp only [bwd, TopConeCarrier.recTopCoe, TopConeCarrier.coe]; rw [hfnt hs.choose]
      exact congrArg TopConeCarrier.coe (Subtype.ext hs.choose_spec.symm)
  have hle : ∀ x y : S, x ≤ y ↔ fwd x ≤ fwd y := fun x y ↦ by
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
    · subst hx hy; simp only [hft, le_rfl]
    · subst hx; rw [hft, hfnt hy]; exact iff_of_false (fun h ↦ hy (top_le_iff.mp h))
        (by change ¬ TopConeCarrier.top ≤ TopConeCarrier.coe _; exact id)
    · subst hy; rw [hft]; exact iff_of_true le_top le_top
    · rw [hfnt hx, hfnt hy, TopConeCarrier.of_le_of_iff, TopConeGrothendieck.mk_le_iff,
        oplus_bot, oplus_bot]
  let eqv : S ≃o TopConeCarrier G := ⟨⟨fwd, bwd, hleft, hright⟩, fun {x y} ↦ (hle x y).symm⟩
  let homFwd := topConeHomOfConeMap S.isTopCone isTopCone_topConeCarrier fwd
    ((hfnt S.isTopCone.bot_ne_top).trans
      ((TopConeCarrier.of_inj _ _).mpr TopConeGrothendieck.zero_def.symm))
    hft eqv.map_inf eqv.map_sup
    (fun x y ↦ by
      by_cases hx : x = ⊤; · subst hx; simp only [LBisemiring.top_oplus, hft]
      by_cases hy : y = ⊤; · subst hy; simp only [LBisemiring.oplus_top, hft]
      rw [hfnt (S.isTopCone.inf_oplus_ne_top hx hy), hfnt hx, hfnt hy, TopConeCarrier.of_oplus_of,
        TopConeCarrier.of_inj, TopConeGrothendieck.mk_add_mk, TopConeGrothendieck.mk_eq_iff,
        oplus_bot])
    (fun x hx ↦ (hfnt hx).symm ▸ TopConeCarrier.of_ne_top _)
  exact ⟨⟨fwd, bwd, hleft, hright⟩, map_bot homFwd, map_top homFwd, (map_inf homFwd · ·),
    (map_sup homFwd · ·), (homFwd.map_oplus · ·), (homFwd.map_odot · ·)⟩

private theorem topConeUnitLBisemiringEquiv_apply (S : TopConeCat.{u}) (x : S) :
    topConeUnitLBisemiringEquiv S x = topConeUnitFwd S x := rfl

/-- Unit isomorphism `S ≅ TopConeCarrier (TopConeGrothendieck S hS)` in `TopConeCat`. -/
noncomputable def topConeUnitIso (S : TopConeCat.{u}) :
    S ≅ lgroupToTopConeFunctor.obj (topConeToLGroupFunctor.obj S) where
  hom := TopConeCat.ofHom S.isTopCone isTopCone_topConeCarrier
    (topConeUnitLBisemiringEquiv S).toLBisemiringHom
  inv := TopConeCat.ofHom isTopCone_topConeCarrier S.isTopCone
    (topConeUnitLBisemiringEquiv S).symm.toLBisemiringHom
  hom_inv_id := TopConeCat.ext (topConeUnitLBisemiringEquiv S).symm_apply_apply
  inv_hom_id := TopConeCat.ext (topConeUnitLBisemiringEquiv S).apply_symm_apply

theorem topConeUnitIso_hom_top (S : TopConeCat.{u}) : (topConeUnitIso S).hom ⊤ = ⊤ :=
  map_top (topConeUnitIso S).hom.hom
theorem topConeUnitIso_hom_of_ne_top (S : TopConeCat.{u}) {x : S} (hx : x ≠ ⊤) :
    (topConeUnitIso S).hom x = TopConeCarrier.of (TopConeGrothendieck.zero_le_mk_bot hx) :=
  (topConeUnitLBisemiringEquiv_apply S x).trans (topConeUnitFwd_of_ne_top S hx)

private theorem grothCone_ind {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {motive : TopConeGrothendieck (TopConeCarrier G) isTopCone_topConeCarrier → Prop}
    (h : ∀ a b : { g : G // 0 ≤ g }, motive (TopConeGrothendieck.mk (TopConeCarrier.coe a)
      (TopConeCarrier.coe b) (TopConeCarrier.coe_ne_top a) (TopConeCarrier.coe_ne_top b)))
    (x) : motive x := by
  induction x using TopConeGrothendieck.ind with | h a b ha hb =>
  cases a using TopConeCarrier.recTopCoe with | topCase => exact absurd rfl ha | coeCase a' =>
  cases b using TopConeCarrier.recTopCoe with | topCase => exact absurd rfl hb | coeCase b' =>
  exact h a' b'

/-- Counit isomorphism `TopConeGrothendieck (TopConeCarrier G) ≃+o G`. -/
@[expose] def topConeCounitOrderIso (G : Type u) [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] :
    TopConeGrothendieck (TopConeCarrier G) isTopCone_topConeCarrier ≃+o G where
  toFun := Quotient.lift (fun p ↦ (TopConeCarrier.untop p.1.1 p.1.2).1 -
      (TopConeCarrier.untop p.2.1 p.2.2).1) fun p q hp ↦ sub_eq_sub_iff_add_eq_add.mpr <| by
    have hp' : oplus (TopConeCarrier.coe (TopConeCarrier.untop p.1.1 p.1.2))
        (TopConeCarrier.coe (TopConeCarrier.untop q.2.1 q.2.2)) = oplus
        (TopConeCarrier.coe (TopConeCarrier.untop q.1.1 q.1.2))
        (TopConeCarrier.coe (TopConeCarrier.untop p.2.1 p.2.2)) := by
      simp only [TopConeCarrier.coe_untop]; exact hp
    simpa only [TopConeCarrier.coe_oplus_coe, TopConeCarrier.of_inj] using hp'
  invFun g := TopConeGrothendieck.mk (TopConeCarrier.of (le_sup_right : (0 : G) ≤ g ⊔ 0))
    (TopConeCarrier.of (le_sup_right : (0 : G) ≤ (-g) ⊔ 0))
    (TopConeCarrier.of_ne_top _) (TopConeCarrier.of_ne_top _)
  left_inv x := by
    induction x using grothCone_ind with | h a b =>
    refine (TopConeGrothendieck.mk_eq_iff _ _ _ _).mpr ?_
    rw [TopConeCarrier.of_eq_coe, TopConeCarrier.of_eq_coe, TopConeCarrier.coe_oplus_coe,
      TopConeCarrier.coe_oplus_coe, TopConeCarrier.of_inj]
    calc ((a.1 - b.1) ⊔ 0) + b.1 = a.1 ⊔ b.1 := by rw [sup_add, sub_add_cancel, zero_add]
      _ = (a.1 + 0) ⊔ (a.1 + (b.1 - a.1)) := by rw [add_zero, add_sub_cancel, sup_comm]
      _ = a.1 + ((-(a.1 - b.1)) ⊔ 0) := by rw [← add_sup, neg_sub, sup_comm]
  right_inv g := by
    change (g ⊔ 0) - ((-g) ⊔ 0) = g
    rw [sub_eq_iff_eq_add, add_comm, sup_add, neg_add_cancel, zero_add, sup_comm]
  map_add' x y := by
    induction x using grothCone_ind with | h a₁ b₁ =>
    induction y using grothCone_ind with | h a₂ b₂ =>
    rw [TopConeGrothendieck.mk_add_mk]; exact add_sub_add_comm a₁.1 a₂.1 b₁.1 b₂.1
  map_le_map_iff' {x y} := by
    induction x using grothCone_ind with | h a₁ b₁ =>
    induction y using grothCone_ind with | h a₂ b₂ =>
    rw [TopConeGrothendieck.mk_le_iff, TopConeCarrier.coe_oplus_coe,
      TopConeCarrier.coe_oplus_coe, TopConeCarrier.of_le_of_iff]
    exact sub_le_sub_iff
theorem topConeCounitOrderIso_mk {G : Type u} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (a b : { g : G // 0 ≤ g }) (ha : TopConeCarrier.coe a ≠ ⊤) (hb : TopConeCarrier.coe b ≠ ⊤) :
    topConeCounitOrderIso G (TopConeGrothendieck.mk (TopConeCarrier.coe a)
      (TopConeCarrier.coe b) ha hb) = a.1 - b.1 := rfl

/-- Categorical equivalence `TopConeCat ≌ Order.AbelianLGroupCat`. -/
@[expose] noncomputable def topConeEquivAbelianLGroup : TopConeCat.{u} ≌ AbelianLGroupCat.{u} where
  functor := topConeToLGroupFunctor; inverse := lgroupToTopConeFunctor
  unitIso := NatIso.ofComponents topConeUnitIso fun {S T} f ↦ TopConeCat.ext fun x ↦ by
    change (topConeUnitIso T).hom (f.hom x) = TopConeCarrier.map
      (TopConeGrothendieck.map S.isTopCone T.isTopCone f.hom) ((topConeUnitIso S).hom x)
    by_cases hx : x = ⊤
    · subst hx; rw [map_top f.hom, topConeUnitIso_hom_top, topConeUnitIso_hom_top]
      exact (TopConeCarrier.map_top _).symm
    · rw [topConeUnitIso_hom_of_ne_top S hx,
        topConeUnitIso_hom_of_ne_top T (f.hom.map_ne_top_of_isTopCone S.isTopCone T.isTopCone hx)]
      change TopConeCarrier.of _ = TopConeCarrier.map _ (TopConeCarrier.of _)
      rw [TopConeCarrier.map_of, TopConeCarrier.of_inj, TopConeGrothendieck.map_mk]
      exact (TopConeGrothendieck.mk_eq_iff _ _ _ _).mpr (by rw [map_bot])
  counitIso := NatIso.ofComponents
    (fun G ↦ ⟨AbelianLGroupCat.ofHom (topConeCounitOrderIso G).toLatticeAddMonoidHom,
      AbelianLGroupCat.ofHom (topConeCounitOrderIso G).symm.toLatticeAddMonoidHom,
      AbelianLGroupCat.ext (topConeCounitOrderIso G).symm_apply_apply,
      AbelianLGroupCat.ext (topConeCounitOrderIso G).apply_symm_apply⟩)
    (fun {G H} f ↦ AbelianLGroupCat.ext fun x ↦ by
      induction x using grothCone_ind with | h a b =>
      let m := TopConeGrothendieck.mk (hS := isTopCone_topConeCarrier)
        (TopConeCarrier.coe a) (TopConeCarrier.coe b)
        (TopConeCarrier.coe_ne_top a) (TopConeCarrier.coe_ne_top b)
      have hl : topConeCounitOrderIso H (TopConeGrothendieck.map isTopCone_topConeCarrier
          isTopCone_topConeCarrier (TopConeCarrier.map f.hom) m) = f.hom (a.1 - b.1) := by
        dsimp only [m]
        rw [TopConeGrothendieck.map_mk]
        simp only [TopConeCarrier.map_coe, TopConeCarrier.of_eq_coe, topConeCounitOrderIso_mk]
        exact (map_sub f.hom a.1 b.1).symm
      exact hl)
  functor_unitIso_comp S := AbelianLGroupCat.ext <| TopConeGrothendieck.ind fun a b ha hb ↦ by
    let φ : LBisemiringHom S (TopConeCarrier (TopConeGrothendieck S S.isTopCone)) :=
      (topConeUnitIso S).hom.hom
    change topConeCounitOrderIso _ (TopConeGrothendieck.map S.isTopCone isTopCone_topConeCarrier
      φ (TopConeGrothendieck.mk a b ha hb)) = TopConeGrothendieck.mk a b ha hb
    let ca := TopConeCarrier.coe ⟨_, TopConeGrothendieck.zero_le_mk_bot (hS := S.isTopCone) ha⟩
    let cb := TopConeCarrier.coe ⟨_, TopConeGrothendieck.zero_le_mk_bot (hS := S.isTopCone) hb⟩
    rw [TopConeGrothendieck.map_mk, show TopConeGrothendieck.mk (hS := isTopCone_topConeCarrier)
        (φ a) (φ b) _ _ = TopConeGrothendieck.mk (hS := isTopCone_topConeCarrier) ca cb
          (TopConeCarrier.coe_ne_top _) (TopConeCarrier.coe_ne_top _) from
        (TopConeGrothendieck.mk_eq_iff _ _ _ _).mpr (by
          rw [show φ a = ca from topConeUnitIso_hom_of_ne_top S ha,
            show φ b = cb from topConeUnitIso_hom_of_ne_top S hb]),
      topConeCounitOrderIso_mk, sub_eq_add_neg, TopConeGrothendieck.neg_mk,
      TopConeGrothendieck.mk_add_mk, TopConeGrothendieck.mk_eq_iff, oplus_bot, bot_oplus,
      oplus_comm]

/-- Natural isomorphism `MVAlgebra.deltaFunctor ⋙ thetaPerfectFunctor ≅ lgroupToTopConeFunctor`.
-/
@[expose] noncomputable def thetaCompDeltaIsoLGroupToTopCone :
    MVAlgebra.deltaFunctor.{u} ⋙ thetaPerfectFunctor.{u} ≅ lgroupToTopConeFunctor.{u} :=
  NatIso.ofComponents
    (fun G ↦ let _ := thetaLBisemiring (A := Delta G) Delta.isPerfect.isInVC
      ⟨TopConeCat.Hom.mk (thetaDeltaEquivTopConeCarrier G).toLBisemiringHom,
        TopConeCat.Hom.mk (thetaDeltaEquivTopConeCarrier G).symm.toLBisemiringHom,
        TopConeCat.ext (thetaDeltaEquivTopConeCarrier G).symm_apply_apply,
        TopConeCat.ext (thetaDeltaEquivTopConeCarrier G).apply_symm_apply⟩)
    (fun {G H} f ↦ TopConeCat.ext fun x ↦ by
      let _ := thetaLBisemiring (A := Delta G) Delta.isPerfect.isInVC
      let _ := thetaLBisemiring (A := Delta H) Delta.isPerfect.isInVC
      rcases thetaSub_mem_Inf_or_eq_top_of_isPerfect Delta.isPerfect x with hx | rfl
      · have h0 : x.val.fst = 0 :=
          Delta.mem_radical_iff.mp ((mem_Inf_thetaSub_iff Delta.isPerfect.isInVC).mp hx)
        have hsnd : 0 ≤ x.val.snd :=
          (Delta.dichotomy x.val).elim And.right fun h ↦ absurd (h0.symm.trans h.1) (by decide)
        rw [show x = ⟨Delta.ofZero hsnd, mem_theta_of_mem_radical (Delta.mem_radical_iff.mpr rfl)⟩
          from ThetaSub.ext (Delta.ext_coords h0 rfl)]
        change thetaDeltaEquivTopConeCarrier H ⟨Delta.map f.hom (Delta.ofZero hsnd), _⟩ =
          TopConeCarrier.map f.hom (thetaDeltaEquivTopConeCarrier G ⟨Delta.ofZero hsnd, _⟩)
        rw [thetaDeltaEquivTopConeCarrier_ofZero hsnd, TopConeCarrier.map_of,
          show (⟨Delta.map f.hom (Delta.ofZero hsnd), MVHom.map_mem_theta (Delta.map f.hom)
            (mem_theta_of_mem_radical (Delta.mem_radical_iff.mpr rfl))⟩ : ThetaSub (Delta H)) =
            ⟨Delta.ofZero _, mem_theta_of_mem_radical (Delta.mem_radical_iff.mpr rfl)⟩
            from ThetaSub.ext (Delta.map_ofZero f.hom hsnd), thetaDeltaEquivTopConeCarrier_ofZero]
      · change thetaDeltaEquivTopConeCarrier H
          (MVHom.mapThetaSub Delta.isPerfect.isInVC Delta.isPerfect.isInVC (Delta.map f.hom) ⊤) =
          TopConeCarrier.map f.hom (thetaDeltaEquivTopConeCarrier G ⊤)
        rw [map_top, thetaDeltaEquivTopConeCarrier_top, thetaDeltaEquivTopConeCarrier_top,
          TopConeCarrier.map_top])

/-- Categorical equivalence `θ ∘ Δ : Order.AbelianLGroupCat ≌ TopConeCat` whose forward functor
is `MVAlgebra.deltaFunctor ⋙ thetaPerfectFunctor`. -/
@[expose] noncomputable def thetaCompDeltaEquivalence : AbelianLGroupCat.{u} ≌ TopConeCat.{u} :=
  topConeEquivAbelianLGroup.symm.changeFunctor thetaCompDeltaIsoLGroupToTopCone.symm
theorem thetaCompDeltaEquivalence_functor : thetaCompDeltaEquivalence.{u}.functor =
    MVAlgebra.deltaFunctor.{u} ⋙ thetaPerfectFunctor.{u} := rfl
/-- Categorical equivalence `θ : MVAlgebra.PerfectCat ≌ TopConeCat` with forward functor
`thetaPerfectFunctor`. -/
@[expose] noncomputable def thetaPerfectEquivalence : PerfectCat.{u} ≌ TopConeCat.{u} :=
  (MVAlgebra.abelianLGroupEquivPerfectCat.{u}.symm.trans
    thetaCompDeltaEquivalence.{u}).changeFunctor ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight MVAlgebra.abelianLGroupEquivPerfectCat.{u}.counitIso
        thetaPerfectFunctor.{u} ≪≫ Functor.leftUnitor _)
theorem thetaPerfectEquivalence_functor :
    thetaPerfectEquivalence.{u}.functor = thetaPerfectFunctor.{u} := rfl
instance instIsEquivalenceThetaPerfectFunctor : Functor.IsEquivalence thetaPerfectFunctor.{u} :=
  thetaPerfectEquivalence.{u}.isEquivalence_functor

/-! ### Specialization to $Perf_\mathbb{Q}$ -/
/-- A perfect MV-algebra `P` lies in $Perf_\mathbb{Q}$ if `P ≃mv Delta H` for some `H ≤ ℚ`. -/
@[expose] def isPerfectQ (P : Type*) [MVAlgebra P] : Prop :=
  ∃ H : AddSubgroup ℚ, let _ : IsOrderedAddMonoid H :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left (α := ℚ) h c
      add_le_add_right := fun _ _ h c ↦ add_le_add_right (α := ℚ) h c }
    Nonempty (MVEquiv P (Delta H))
/-- Full subcategory `PerfQCat` of `MVAlgebra.PerfectCat` satisfying `isPerfectQ`. -/
abbrev PerfQCat : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun P : PerfectCat.{u} ↦ isPerfectQ P)
/-- Restriction `Θ_ℚ : PerfQCat ⥤ LBisemiringCat`. -/
@[expose] def thetaQFunctor : PerfQCat.{u} ⥤ LBisemiringCat.{u} :=
  ObjectProperty.ι _ ⋙ thetaPerfectFunctor.{u} ⋙ TopConeCat.forgetToLBisemiringCat.{u}
noncomputable instance instFullThetaQFunctor : thetaQFunctor.{u}.Full := Functor.Full.comp _ _
noncomputable instance instFaithfulThetaQFunctor : thetaQFunctor.{u}.Faithful :=
  Functor.Faithful.comp _ _
/-- `thetaQFunctor` is an equivalence onto its essential image in `LBisemiringCat`. -/
noncomputable def thetaQEquivEssentialImage : PerfQCat.{u} ≌ ObjectProperty.FullSubcategory
    (fun S : LBisemiringCat.{u} ↦ ∃ A : PerfQCat.{u}, Nonempty (thetaQFunctor.obj A ≅ S)) :=
  thetaQFunctor.{u}.toEssImage.asEquivalence

/-! ### Tropicalization Functor `F = θ ∘ Δ ∘ Detrop` and Witnesses -/
/-- The tropicalization functor `F = θ ∘ Δ ∘ Detrop : IdempotentSemifieldCat ⥤ TopConeCat`. -/
@[expose] noncomputable def tropFunctorF : Tropical.IdempotentSemifieldCat.{u} ⥤ TopConeCat.{u} :=
  Tropical.detropFunctor.{u} ⋙ MVAlgebra.deltaFunctor.{u} ⋙ thetaPerfectFunctor.{u}
/-- `tropFunctorF` is an equivalence from additively idempotent semifields to `TopConeCat`. -/
@[expose] noncomputable def tropEquivalenceF :
    Tropical.IdempotentSemifieldCat.{u} ≌ TopConeCat.{u} :=
  Tropical.rumpEquivalence.{u}.trans thetaCompDeltaEquivalence.{u}
theorem tropEquivalenceF_functor : tropEquivalenceF.{u}.functor = tropFunctorF.{u} := rfl
theorem topConeCarrier_punit_dichotomy (x : TopConeCarrier PUnit.{u + 1}) :
    (x = ⊥ ∨ x = ⊤) ∧ (⊥ : TopConeCarrier PUnit.{u + 1}) ≠ ⊤ :=
  ⟨TopConeCarrier.recTopCoe (Or.inr rfl)
    (fun a ↦ Or.inl (congrArg TopConeCarrier.coe (Subtype.ext (Subsingleton.elim a.1 0)))) x,
   isTopCone_topConeCarrier.bot_ne_top⟩
/-- Witness isomorphism `tropFunctorF (RumpSemifield ℤ) ≅ TopConeCarrier ℤ`. -/
noncomputable def tropRumpIntIsoTopConeInt :
    tropFunctorF.obj (Tropical.IdempotentSemifieldCat.of (Tropical.RumpSemifield ℤ)) ≅
      TopConeCat.of (TopConeCarrier ℤ) isTopCone_topConeCarrier :=
  thetaCompDeltaIsoLGroupToTopCone.app _ ≪≫
    lgroupToTopConeFunctor.mapIso detropRumpSemifieldIntIsoInt
/-- Explicit $\ell$-bisemiring isomorphism `ThetaSub ChangChain ≃ TopConeCarrier ℤ`. -/
noncomputable def thetaChangChainEquivTopConeCarrierInt : @LBisemiringEquiv (ThetaSub ChangChain)
    (TopConeCarrier ℤ) (thetaLBisemiring isInVC_changChain) _ :=
  let _ := thetaLBisemiring isInVC_changChain
  let _ := thetaLBisemiring (A := Delta ℤ) Delta.isPerfect.isInVC
  (MVEquiv.thetaLBisemiringEquiv isInVC_changChain Delta.isPerfect.isInVC
    Delta.changChainEquiv.symm).trans (thetaDeltaEquivTopConeCarrier ℤ)
/-- Categorical isomorphism `θ(ChangChain) ≅ TopConeCarrier ℤ` in `TopConeCat`. -/
noncomputable def thetaChangChainIsoTopConeInt :
    thetaPerfectFunctor.obj (PerfectCat.of ChangChain isPerfect_changChain) ≅
      TopConeCat.of (TopConeCarrier ℤ) isTopCone_topConeCarrier :=
  let _ := thetaLBisemiring isInVC_changChain
  ⟨⟨thetaChangChainEquivTopConeCarrierInt.toLBisemiringHom⟩,
    ⟨thetaChangChainEquivTopConeCarrierInt.symm.toLBisemiringHom⟩,
    TopConeCat.ext thetaChangChainEquivTopConeCarrierInt.symm_apply_apply,
    TopConeCat.ext thetaChangChainEquivTopConeCarrierInt.apply_symm_apply⟩
/-- Inverse witness `tropEquivalenceF.inverse (TopConeCarrier ℤ) ≅ RumpSemifield ℤ`. -/
noncomputable def tropEquivalenceF_inverse_topConeIntIsoRumpInt :
    tropEquivalenceF.inverse.obj (TopConeCat.of (TopConeCarrier ℤ) isTopCone_topConeCarrier) ≅
      Tropical.IdempotentSemifieldCat.of (Tropical.RumpSemifield ℤ) :=
  tropEquivalenceF.inverse.mapIso tropRumpIntIsoTopConeInt.symm ≪≫
    (tropEquivalenceF.unitIso.app _).symm
/-- Witness isomorphism `tropFunctorF (RumpSemifield PUnit) ≅ TopConeCarrier PUnit`. -/
noncomputable def tropRumpPUnitIsoTopConePUnit :
    tropFunctorF.obj (Tropical.IdempotentSemifieldCat.of (Tropical.RumpSemifield PUnit.{1})) ≅
      TopConeCat.of (TopConeCarrier PUnit.{1}) isTopCone_topConeCarrier :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  let PBool := @PerfectCat.of Bool (ofBooleanAlgebra Bool) isPerfect_bool
  let PPUnit := PerfectCat.of (Delta PUnit.{1}) Delta.isPerfect
  thetaPerfectFunctor.mapIso rumpSemifieldPUnitIsoBool ≪≫ thetaPerfectFunctor.mapIso
    ⟨PerfectCat.ofHom (X := PBool) (Y := PPUnit) Delta.punitEquivBool.symm.toMVHom,
      PerfectCat.ofHom (X := PPUnit) (Y := PBool) Delta.punitEquivBool.toMVHom,
      PerfectCat.ext Delta.punitEquivBool.apply_symm_apply,
      PerfectCat.ext Delta.punitEquivBool.symm_apply_apply⟩ ≪≫
    thetaCompDeltaIsoLGroupToTopCone.app (AbelianLGroupCat.of PUnit.{1})
private def deltaEquivOfOrderAddIso {G H : Type u} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] (e : G ≃+o H) :
    MVEquiv (Delta G) (Delta H) :=
  let f := Delta.map e.toLatticeAddMonoidHom
  ⟨⟨f, Delta.map e.symm.toLatticeAddMonoidHom, fun _ ↦ Delta.ext_coords rfl (e.symm_apply_apply _),
    fun _ ↦ Delta.ext_coords rfl (e.apply_symm_apply _)⟩,
   f.map_mvZero, (f.map_mvNeg ·), (f.map_mvAdd · ·)⟩
private abbrev instOrderedSub (H : AddSubgroup ℚ) : IsOrderedAddMonoid H :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left (α := ℚ) h c
    add_le_add_right := fun _ _ h c ↦ add_le_add_right (α := ℚ) h c }
theorem isPerfectQ_changChain : isPerfectQ ChangChain :=
  let H := (Int.castAddHom ℚ).range; let _ := instOrderedSub H
  ⟨H, ⟨Delta.changChainEquiv.symm.trans (deltaEquivOfOrderAddIso
    { toEquiv := Equiv.ofBijective (fun k : ℤ ↦ (⟨(k : ℚ), k, rfl⟩ : H))
        ⟨fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h),
         fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩,
      map_add' := fun a b ↦ Subtype.ext (Int.cast_add a b),
      map_le_map_iff' := Subtype.mk_le_mk.trans Int.cast_le })⟩⟩
theorem isPerfectQ_deltaRat : isPerfectQ (Delta ℚ) :=
  let _ := instOrderedSub ⊤
  ⟨⊤, ⟨deltaEquivOfOrderAddIso
    { toFun := fun q ↦ ⟨q, trivial⟩, invFun := fun q ↦ q.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_le_map_iff' := Iff.rfl }⟩⟩
theorem isPerfectQ_bool : @isPerfectQ Bool (ofBooleanAlgebra Bool) :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool; let _ := instOrderedSub ⊥
  ⟨⊥, ⟨Delta.punitEquivBool.symm.trans (deltaEquivOfOrderAddIso
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ PUnit.unit, left_inv := fun _ ↦ rfl,
      right_inv := fun x ↦ Subtype.ext (AddSubgroup.mem_bot.mp x.2).symm,
      map_add' := fun _ _ ↦ (add_zero 0).symm, map_le_map_iff' := fun {a b} ↦ by simp })⟩⟩

end Papers.arxiv_2409_08682
