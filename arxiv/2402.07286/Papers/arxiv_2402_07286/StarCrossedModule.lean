module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili, Osman Mucuk, Nazmiye Alemdar, Tunçar Şahan,
"From cssc-crossed modules to categorical groups", arXiv:2402.07286v1,
https://arxiv.org/abs/2402.07286v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2402_07286.CCrossedModule

/-!
# Special Isomorphisms and the Star cssc-Crossed Module

This module formalizes the structural special-isomorphism lemmas of Section 2.1 and
**Theorem 2.14** of Datuashvili, Mucuk, Alemdar, and Şahan,
*From cssc-crossed modules to categorical groups* (`arXiv:2402.07286`).

For a categorical group $\mathsf{C}$, building on `SpecialMorphism` and `IsCoherent` in
`CategoricalGroup.lean`, we define:
- `unitToInvUnitIso`, `conjUnitIso`, and `exists_specialMorphism_of_specialCong`: canonical
  special isomorphisms $\kappa : \mathbb{1}_C \cong -\mathbb{1}_C$ and
  $\gamma_r : \mathbb{1}_C \cong r \otimes (\mathbb{1}_C \otimes (-r))$, together with
  special-morphism witnesses for special congruences in $C_0$;
- `CatGroupStar C` ($\mathbf{Star}_{\mathsf{C}} 0 = \{f \in C_1 \mid d_0(f) = \mathbb{1}_C\}$):
  the c-group of morphisms with domain strictly equal to $\mathbb{1}_C$, equipped with
  $f +_{\mathrm{star}} f' = \lambda_{\mathbb{1}}^{-1} \gg (f \otimes f')$,
  $-_{\mathrm{star}} f = \kappa \gg (-f)$, and congruence induced by `IsMorphIso`;
- `starAction`: the conjugation action
  $r \cdot c = \gamma_r \gg (\mathrm{id}_r \otimes (c \otimes \mathrm{id}_{-r}))$ of $C_0$ on
  $\mathbf{Star}_{\mathsf{C}} 0$;
- **Theorem 2.14** (`starCrossedModule`, `starCrossedModule_isConnected`,
  `starCrossedModule_isStrict`, `starCrossedModule_lift_rel`,
  `starCrossedModule_unique_special_witness`, `starCrossedModule_isCSSC_of_thin`): for every
  categorical group $\mathsf{C}$, $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ is a connected,
  strict c-crossed module with congruence lifting (`lift_rel`); under `[IsCoherent C]`, it
  satisfies witness-carrying uniqueness of special lifts (`IsStarWeakSpecial`), and when
  $\mathsf{C}$ is thin (`∀ x y, Subsingleton (x ⟶ y)`), it satisfies literal `IsCSSC`.

## Main declarations

- `CategoricalGroup.unitToInvUnitIso`,
  `CategoricalGroup.conjUnitIso`: canonical structural special isomorphisms.
- `CategoricalGroup.exists_specialMorphism_of_specialCong`: `SpecialMorphism`
  witnesses for special congruences in `CatGroupObj C`.
- `CategoricalGroup.CatGroupStar`: carrier and `CGroup` instance for
  $\mathbf{Star}_{\mathsf{C}} 0$.
- `CategoricalGroup.CatGroupStar.starAction`: left action of $C_0$ on
  $\mathbf{Star}_{\mathsf{C}} 0$.
- `CategoricalGroup.CatGroupStar.peiffer_eq_star`: unconditional strict Peiffer
  identity in $\mathbf{Star}_{\mathsf{C}} 0$.
- `CategoricalGroup.CatGroupStar.starCrossedModule`: the c-crossed module
  $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ (Theorem 2.14).
- `CategoricalGroup.CatGroupStar.starCrossedModule_isStrict`,
  `CategoricalGroup.CatGroupStar.starCrossedModule_isConnected`,
  `CategoricalGroup.CatGroupStar.starCrossedModule_lift_rel`,
  `CategoricalGroup.CatGroupStar.starCrossedModule_unique_special_witness`,
  `CategoricalGroup.CatGroupStar.starCrossedModule_isCSSC_of_thin`.

## Source correspondence

- `main.tex` Section 2.1 & Section 2.3:
  - Structural special isomorphisms (Section 2.1): `unitToInvUnitIso`, `conjUnitIso`,
    `exists_specialMorphism_of_specialCong`.
  - $\mathbf{Star}_{\mathsf{C}} 0$ and Theorem 2.14 (Section 2.3): `CatGroupStar`, `starAction`,
    `peiffer_eq_star`, `starCrossedModule`, `starCrossedModule_isConnected`,
    `starCrossedModule_isStrict`, `starCrossedModule_lift_rel`, `IsStarWeakSpecial`,
    `starCrossedModule_unique_special_witness`, `starCrossedModule_isCSSC_of_thin`.
-/

@[expose] public section

universe v u

namespace Papers.arxiv_2402_07286

namespace CategoricalGroup

open CategoryTheory MonoidalCategory

/-- Special isomorphism $\kappa : \mathbb{1}_C \cong -\mathbb{1}_C$. -/
def unitToInvUnitIso (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C] :
    𝟙_ C ≅ invObj (𝟙_ C) :=
  (rightInvIso (𝟙_ C)).symm ≪≫ λ_ (invObj (𝟙_ C))

section SpecialMorphismLemmas

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- `unitToInvUnitIso` is a special morphism. -/
theorem specialMorphism_unitToInvUnitIso :
    SpecialMorphism (unitToInvUnitIso C).hom :=
  SpecialMorphism.comp
    (specialMorphism_iso_inv (rightInvIso (𝟙_ C)) (SpecialMorphism.rightInv _))
    (SpecialMorphism.leftUnitor _)

/-- Special isomorphism $\gamma_r : \mathbb{1}_C \cong r \otimes (\mathbb{1}_C \otimes (-r))$
used in the action of $C_0$ on $\mathbf{Star}_{\mathsf{C}} 0$. -/
def conjUnitIso (r : C) : 𝟙_ C ≅ r ⊗ (𝟙_ C ⊗ invObj r) :=
  (rightInvIso r).symm ≪≫ (Iso.refl r ⊗ᵢ (λ_ (invObj r)).symm)

/-- `conjUnitIso` is a special morphism. -/
theorem specialMorphism_conjUnitIso (r : C) :
    SpecialMorphism (conjUnitIso r).hom :=
  SpecialMorphism.comp
    (specialMorphism_iso_inv (rightInvIso r) (SpecialMorphism.rightInv r))
    (SpecialMorphism.tensor (SpecialMorphism.id r)
      (specialMorphism_iso_inv (λ_ (invObj r)) (SpecialMorphism.leftUnitor (invObj r))))

/-- Every `CGroup.SpecialCong` in `CatGroupObj C` is witnessed by a `SpecialMorphism` in `C`. -/
theorem exists_specialMorphism_of_specialCong {x y : CatGroupObj C}
    (h : CGroup.SpecialCong x y) : ∃ f : x.obj ⟶ y.obj, SpecialMorphism f := by
  induction h with
  | refl a => exact ⟨𝟙 a.obj, SpecialMorphism.id a.obj⟩
  | symm _ ih =>
    rcases ih with ⟨f, hf⟩
    exact ⟨Groupoid.inv f, SpecialMorphism.inv hf⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨f, hf⟩
    rcases ih₂ with ⟨g, hg⟩
    exact ⟨f ≫ g, SpecialMorphism.comp hf hg⟩
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨f, hf⟩
    rcases ih₂ with ⟨g, hg⟩
    exact ⟨f ⊗ₘ g, SpecialMorphism.tensor hf hg⟩
  | assoc a b c =>
    exact ⟨(α_ a.obj b.obj c.obj).inv,
      specialMorphism_iso_inv (α_ a.obj b.obj c.obj) (SpecialMorphism.assoc _ _ _)⟩
  | add_zero a => exact ⟨(ρ_ a.obj).hom, SpecialMorphism.rightUnitor a.obj⟩
  | zero_add a => exact ⟨(λ_ a.obj).hom, SpecialMorphism.leftUnitor a.obj⟩
  | add_neg a => exact ⟨(rightInvIso a.obj).hom, SpecialMorphism.rightInv a.obj⟩
  | neg_add a => exact ⟨(leftInvIso a.obj).hom, SpecialMorphism.leftInv a.obj⟩

end SpecialMorphismLemmas

section DomUnitArrows

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C]

/-- Any two morphisms `f : 𝟙_ C ⟶ x` and `g : 𝟙_ C ⟶ y` in a monoidal groupoid are isomorphic
as arrows (via `𝟙 (𝟙_ C)` on domains and `f⁻¹ ≫ g` on codomains). -/
theorem isMorphIso_of_dom_unit {x y : C} (f : 𝟙_ C ⟶ x) (g : 𝟙_ C ⟶ y) :
    IsMorphIso f g := by
  refine ⟨Iso.refl (𝟙_ C), (asIso f).symm ≪≫ asIso g, ?_⟩
  simp

end DomUnitArrows

/-- The **star c-group** $\mathbf{Star}_{\mathsf{C}} 0 = \{f \in C_1 \mid d_0(f) = \mathbb{1}_C\}$
of a categorical group `C`. -/
@[ext]
structure CatGroupStar (C : Type u) [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]
    where
  /-- Codomain object $d_1(f)$. -/
  cod : C
  /-- Underlying morphism $f : \mathbb{1}_C \to d_1(f)$. -/
  hom : 𝟙_ C ⟶ cod

namespace CatGroupStar

variable {C : Type u} [Groupoid.{v} C] [MonoidalCategory C] [CategoricalGroup C]

/-- Addition on $\mathbf{Star}_{\mathsf{C}} 0$:
$f + f' = \lambda_{\mathbb{1}}^{-1} \gg (f \otimes f')$. -/
def add (f g : CatGroupStar C) : CatGroupStar C :=
  ⟨f.cod ⊗ g.cod, (λ_ (𝟙_ C)).inv ≫ (f.hom ⊗ₘ g.hom)⟩

/-- Zero element on $\mathbf{Star}_{\mathsf{C}} 0$: $\mathrm{id}_{\mathbb{1}}$. -/
def zero : CatGroupStar C :=
  ⟨𝟙_ C, 𝟙 (𝟙_ C)⟩

/-- Opposite morphism on $\mathbf{Star}_{\mathsf{C}} 0$: $-f = \kappa \gg \mathrm{invHom}(f)$. -/
def neg (f : CatGroupStar C) : CatGroupStar C :=
  ⟨invObj f.cod, (unitToInvUnitIso C).hom ≫ invHom f.hom⟩

/-- `CGroup` instance on $\mathbf{Star}_{\mathsf{C}} 0$. -/
instance instCGroup : CGroup (CatGroupStar C) where
  add := add
  zero := zero
  neg := neg
  rel f g := IsMorphIso f.hom g.hom
  rel_equiv := ⟨fun f => isMorphIso_of_dom_unit f.hom f.hom,
    fun _ => isMorphIso_of_dom_unit _ _, fun _ _ => isMorphIso_of_dom_unit _ _⟩
  add_congr _ _ := isMorphIso_of_dom_unit _ _
  add_assoc_rel _ _ _ := isMorphIso_of_dom_unit _ _
  add_zero_rel _ := isMorphIso_of_dom_unit _ _
  zero_add_rel _ := isMorphIso_of_dom_unit _ _
  add_neg_rel _ := isMorphIso_of_dom_unit _ _
  neg_add_rel _ := isMorphIso_of_dom_unit _ _

@[simp]
theorem add_cod (f g : CatGroupStar C) : (f + g).cod = f.cod ⊗ g.cod := rfl

@[simp]
theorem add_hom (f g : CatGroupStar C) :
    (f + g).hom = (λ_ (𝟙_ C)).inv ≫ (f.hom ⊗ₘ g.hom) := rfl

@[simp]
theorem zero_cod : (zero (C := C)).cod = 𝟙_ C := rfl

@[simp]
theorem zero_hom : (zero (C := C)).hom = 𝟙 (𝟙_ C) := rfl

@[simp]
theorem neg_cod (f : CatGroupStar C) : (-f).cod = invObj f.cod := rfl

@[simp]
theorem neg_hom (f : CatGroupStar C) : (-f).hom = (unitToInvUnitIso C).hom ≫ invHom f.hom := rfl

/-- Every pair of elements in $\mathbf{Star}_{\mathsf{C}} 0$ is congruent (connectedness). -/
instance instIsConnected : CGroup.IsConnected (CatGroupStar C) where
  rel_all f g := isMorphIso_of_dom_unit f.hom g.hom

/-- Codomain c-group morphism $d : \mathbf{Star}_{\mathsf{C}} 0 \to C_0$. -/
def codHom : CGroupHom (CatGroupStar C) (CatGroupObj C) :=
  CGroupHom.ofMapZeroNegSpecial
    (fun f => ⟨f.cod⟩)
    (fun ⟨_, θ₁, _⟩ => ⟨θ₁⟩)
    (fun _ _ => rfl)
    (CGroup.SpecialCong.refl _)
    (fun _ => CGroup.SpecialCong.refl _)

@[simp]
theorem codHom_apply (f : CatGroupStar C) : codHom f = ⟨f.cod⟩ := rfl

/-- Left action of $C_0$ on $\mathbf{Star}_{\mathsf{C}} 0$:
$r \cdot c = \gamma_r \gg (\mathrm{id}_r \otimes (c \otimes \mathrm{id}_{-r}))$. -/
@[instance_reducible]
def starAction : CGroupAction (CatGroupObj C) (CatGroupStar C) where
  act r c := ⟨r.obj ⊗ (c.cod ⊗ invObj r.obj),
    (conjUnitIso r.obj).hom ≫ (𝟙 r.obj ⊗ₘ (c.hom ⊗ₘ 𝟙 (invObj r.obj)))⟩
  act_add _ _ _ := isMorphIso_of_dom_unit _ _
  add_act _ _ _ := isMorphIso_of_dom_unit _ _
  zero_act _ := isMorphIso_of_dom_unit _ _
  act_congr _ _ := isMorphIso_of_dom_unit _ _

/-- Unconditional unit-cancellation identity in the monoidal category underlying
the strict Peiffer law for $\mathbf{Star}_{\mathsf{C}} 0$. -/
private theorem peiffer_unit_cancel_uncond :
    (λ_ (𝟙_ C)).inv ≫
      (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
      (𝟙 (𝟙_ C) ⊗ₘ (λ_ (invObj (𝟙_ C))).hom) ≫
      (rightInvIso (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
  have h1 : (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
      (𝟙 (𝟙_ C) ⊗ₘ (λ_ (invObj (𝟙_ C))).hom) =
      𝟙 (𝟙_ C) ⊗ₘ ((λ_ (𝟙_ C)).hom ≫ (unitToInvUnitIso C).hom) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, id_tensorHom, id_tensorHom,
      leftUnitor_naturality, id_tensorHom]
  have h2 : (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
      (𝟙 (𝟙_ C) ⊗ₘ ((λ_ (𝟙_ C)).hom ≫ (unitToInvUnitIso C).hom)) =
      𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Iso.inv_hom_id_assoc]
  have h3 : (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom) =
      (unitToInvUnitIso C).hom ≫ (λ_ (invObj (𝟙_ C))).inv := by
    rw [id_tensorHom, ← leftUnitor_inv_naturality]
  have h4 : (λ_ (invObj (𝟙_ C))).inv ≫ (rightInvIso (𝟙_ C)).hom = (unitToInvUnitIso C).inv := by
    simp only [unitToInvUnitIso, Iso.trans_inv, Iso.symm_inv]
  calc
    (λ_ (𝟙_ C)).inv ≫
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (invObj (𝟙_ C))).hom) ≫
        (rightInvIso (𝟙_ C)).hom
      = (λ_ (𝟙_ C)).inv ≫
          (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
          (𝟙 (𝟙_ C) ⊗ₘ ((λ_ (𝟙_ C)).hom ≫ (unitToInvUnitIso C).hom)) ≫
          (rightInvIso (𝟙_ C)).hom := by
        rw [← Category.assoc (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)), h1]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom) ≫ (rightInvIso (𝟙_ C)).hom := by
        rw [← Category.assoc (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv), h2]
    _ = (unitToInvUnitIso C).hom ≫ (λ_ (invObj (𝟙_ C))).inv ≫ (rightInvIso (𝟙_ C)).hom := by
        rw [← Category.assoc (λ_ (𝟙_ C)).inv, h3, Category.assoc]
    _ = 𝟙 (𝟙_ C) := by
        rw [h4, Iso.hom_inv_id]

/-- Strict Peiffer identity in $\mathbf{Star}_{\mathsf{C}} 0$ for any categorical group `C`:
$d(a) \cdot a_1 = a + (a_1 + (-a))$. -/
theorem peiffer_eq_star (a a₁ : CatGroupStar C) :
    (starAction (C := C)).act (codHom a) a₁ = a + (a₁ + (-a)) := by
  have hhom :
      (conjUnitIso a.cod).hom ≫ (𝟙 a.cod ⊗ₘ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod))) =
      (λ_ (𝟙_ C)).inv ≫
        (a.hom ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a₁.hom ⊗ₘ ((unitToInvUnitIso C).hom ≫ invHom a.hom)))) := by
    have hfactor :
        (a.hom ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a₁.hom ⊗ₘ ((unitToInvUnitIso C).hom ≫ invHom a.hom)))) =
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
        (a.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom)) ≫
        (𝟙 a.cod ⊗ₘ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod))) := by
      have h1 : (λ_ (𝟙_ C)).inv ≫ (a₁.hom ⊗ₘ ((unitToInvUnitIso C).hom ≫ invHom a.hom)) =
          (λ_ (𝟙_ C)).inv ≫
          (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom) ≫
          (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom) ≫
          (a₁.hom ⊗ₘ 𝟙 (invObj a.cod)) := by
        congr 1
        rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
          tensorHom_comp_tensorHom, Category.id_comp]
      rw [h1]
      symm
      calc
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
            (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
            (a.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom)) ≫
            (𝟙 a.cod ⊗ₘ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod)))
          = (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
            (𝟙 (𝟙_ C) ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom)) ≫
            (a.hom ⊗ₘ ((𝟙 (𝟙_ C) ⊗ₘ invHom a.hom) ≫ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod)))) := by
            rw [tensorHom_comp_tensorHom, Category.comp_id]
        _ = (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).inv) ≫
            (a.hom ⊗ₘ ((𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom) ≫
              (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom) ≫ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod)))) := by
            rw [tensorHom_comp_tensorHom, Category.id_comp]
        _ = a.hom ⊗ₘ ((λ_ (𝟙_ C)).inv ≫
              (𝟙 (𝟙_ C) ⊗ₘ (unitToInvUnitIso C).hom) ≫
              (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom) ≫ (a₁.hom ⊗ₘ 𝟙 (invObj a.cod))) := by
            rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [hfactor]
    simp only [← Category.assoc]
    congr 1
    rw [← cancel_mono (conjUnitIso a.cod).inv, Iso.hom_inv_id]
    have hconj : (a.hom ⊗ₘ (𝟙 (𝟙_ C) ⊗ₘ invHom a.hom)) ≫ (conjUnitIso a.cod).inv =
        (𝟙 (𝟙_ C) ⊗ₘ (λ_ (invObj (𝟙_ C))).hom) ≫ (rightInvIso (𝟙_ C)).hom := by
      simp only [conjUnitIso, Iso.trans_inv, Iso.symm_inv, tensorIso_inv, Iso.refl_inv]
      rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id,
        id_tensorHom, leftUnitor_naturality, ← Category.id_comp a.hom,
        ← tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, rightInv_hom_naturality]
    simp only [Category.assoc]
    rw [hconj]
    exact (peiffer_unit_cancel_uncond (C := C)).symm
  exact congrArg (CatGroupStar.mk (a.cod ⊗ (a₁.cod ⊗ invObj a.cod))) hhom

/-- For any categorical group `C`, $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ is a
c-crossed module. -/
def starCrossedModule :
    @CCrossedModule (CatGroupStar C) (CatGroupObj C) _ _ starAction :=
  @CCrossedModule.mk (CatGroupStar C) (CatGroupObj C) _ _ starAction
    codHom
    (fun _ _ => rfl)
    (fun _ _ => isMorphIso_of_dom_unit _ _)

/-- $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ is connected for every categorical group `C`. -/
theorem starCrossedModule_isConnected :
    @CCrossedModule.IsConnected (CatGroupStar C) (CatGroupObj C) _ _ starAction
      (starCrossedModule (C := C)) :=
  @CCrossedModule.IsConnected.mk _ _ _ _ starAction _ (instIsConnected (C := C))

/-- $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ is strict for every categorical group `C`. -/
theorem starCrossedModule_isStrict :
    @CCrossedModule.IsStrict (CatGroupStar C) (CatGroupObj C) _ _ starAction
      (starCrossedModule (C := C)) :=
  @CCrossedModule.IsStrict.mk _ _ _ _ starAction _ (peiffer_eq_star (C := C))

/-- Congruence lifting in $\mathbf{Star}_{\mathsf{C}} 0$: for any
$c \in \mathbf{Star}_{\mathsf{C}} 0$ and isomorphism $\gamma : d(c) \cong r$ in `C`, the
composite $c' = c \gg \gamma$ satisfies $c' \sim c$ and $d(c') = r$. -/
theorem starCrossedModule_lift_rel (c : CatGroupStar C) (r : CatGroupObj C)
    (h : CGroup.rel (codHom c) r) :
    ∃ c' : CatGroupStar C, CGroup.rel c' c ∧ codHom c' = r := by
  rcases h with ⟨γ⟩
  refine ⟨⟨r.obj, c.hom ≫ γ.hom⟩, isMorphIso_of_dom_unit _ _, rfl⟩

/-- Witness-carrying weak special isomorphism in $\mathbf{Star}_{\mathsf{C}} 0$:
$c_1 \sim_{\mathrm{ws}} c_2$ via special isomorphisms $\theta_0 : \mathbb{1}_C \to \mathbb{1}_C$
and $\theta_1 : d(c_1) \to d(c_2)$ making $c_1 \gg \theta_1 = \theta_0 \gg c_2$. -/
def IsStarWeakSpecial (c₁ c₂ : CatGroupStar C) : Prop :=
  ∃ (θ₀ : 𝟙_ C ⟶ 𝟙_ C) (θ₁ : c₁.cod ⟶ c₂.cod),
    SpecialMorphism θ₀ ∧ SpecialMorphism θ₁ ∧ c₁.hom ≫ θ₁ = θ₀ ≫ c₂.hom

/-- Definitional unfolding of `IsStarWeakSpecial`. -/
theorem isStarWeakSpecial_def (c₁ c₂ : CatGroupStar C) :
    IsStarWeakSpecial c₁ c₂ ↔
      ∃ (θ₀ : 𝟙_ C ⟶ 𝟙_ C) (θ₁ : c₁.cod ⟶ c₂.cod),
        SpecialMorphism θ₀ ∧ SpecialMorphism θ₁ ∧ c₁.hom ≫ θ₁ = θ₀ ≫ c₂.hom :=
  Iff.rfl

/-- Witness-carrying uniqueness of special lifts in $\mathbf{Star}_{\mathsf{C}} 0$: in any
coherent categorical group `C`, if $c_1, c_2 \in \mathbf{Star}_{\mathsf{C}} 0$ are weakly
specially isomorphic to $c$ and satisfy $d(c_1) = d(c_2)$, then $c_1 = c_2$. -/
theorem starCrossedModule_unique_special_witness [IsCoherent C] {c c₁ c₂ : CatGroupStar C}
    (h₁ : IsStarWeakSpecial c₁ c) (h₂ : IsStarWeakSpecial c₂ c) (hcod : c₁.cod = c₂.cod) :
    c₁ = c₂ := by
  rcases c₁ with ⟨x₁, f₁⟩
  rcases c₂ with ⟨x₂, f₂⟩
  dsimp only at hcod
  subst hcod
  rcases h₁ with ⟨θ₀, θ₁, hθ₀, hθ₁, hcomm₁⟩
  rcases h₂ with ⟨η₀, η₁, hη₀, hη₁, hcomm₂⟩
  have hθ₀' : θ₀ = 𝟙 (𝟙_ C) := IsCoherent.special_eq hθ₀ (SpecialMorphism.id (𝟙_ C))
  have hη₀' : η₀ = 𝟙 (𝟙_ C) := IsCoherent.special_eq hη₀ (SpecialMorphism.id (𝟙_ C))
  have hθ₁' : θ₁ = η₁ := IsCoherent.special_eq hθ₁ hη₁
  rw [hθ₀', Category.id_comp, hθ₁'] at hcomm₁
  rw [hη₀', Category.id_comp] at hcomm₂
  have hf : f₁ = f₂ := (cancel_mono η₁).mp (hcomm₁.trans hcomm₂.symm)
  rw [hf]

/-- Literal `IsCSSC` for thin categorical groups: when `C` is thin (`Subsingleton (x ⟶ y)` for
all `x, y : C`), $(\mathbf{Star}_{\mathsf{C}} 0, C_0, d)$ satisfies literal `IsSpecial` and
hence `IsCSSC`. -/
theorem starCrossedModule_isCSSC_of_thin
    (hthin : ∀ x y : C, Subsingleton (x ⟶ y)) :
    @CCrossedModule.IsCSSC (CatGroupStar C) (CatGroupObj C) _ _ starAction
      (starCrossedModule (C := C)) := by
  have hconn := starCrossedModule_isConnected (C := C)
  have hstrict := starCrossedModule_isStrict (C := C)
  have hspec : @CCrossedModule.IsSpecial (CatGroupStar C) (CatGroupObj C) _ _ starAction
      (starCrossedModule (C := C)) :=
    @CCrossedModule.IsSpecial.mk _ _ _ _ starAction _
      (starCrossedModule_lift_rel (C := C))
      (by
        rintro c ⟨x₁, f₁⟩ ⟨x₂, f₂⟩ _ _ hcod
        have hx : x₁ = x₂ := congrArg CatGroupObj.obj hcod
        subst hx
        have hf : f₁ = f₂ := (hthin (𝟙_ C) x₁).elim f₁ f₂
        rw [hf])
  exact @CCrossedModule.IsCSSC.mk _ _ _ _ starAction _ hconn hstrict hspec

end CatGroupStar

end CategoricalGroup

end Papers.arxiv_2402_07286
