module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. B. Aberlé, David I. Spivak, "Polynomial
   Universes in Homotopy Type Theory", arXiv:2409.19176, https://arxiv.org/abs/2409.19176, DOI:
   https://doi.org/10.46298/entics.16885. Original paper copyright © C. Aberlé, D. Spivak (2025),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19176.Basic

/-!
# Composition of Polynomial Functors and Dependent Pair (`Σ`) Types

This module formalizes the identity polynomial `unitPoly` (`𝕪`), the composition position groupoid
`CompPos`, the substitution product `compPoly` (`p ◃ q`), the endofunctor composition equivalence
`p.eval (q.eval Y) ≃ (p ◃ q).eval Y`, the horizontal action `compLens` on lenses together with its
homotopy 2-functoriality `compLensHomotopy` and Cartesian preservation `compLens_isCartesian`, and
the type-theoretic `⊤` and `Σ` formation, introduction, elimination, `β`, and `η` rules induced by
Cartesian lenses into a polynomial, all formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.UnitPos`, `Papers.arxiv_2409_19176.unitPoly`,
  `Papers.arxiv_2409_19176.unitPolyEvalEquiv`: the unit position groupoid, identity polynomial
  functor, and its evaluation equivalence `unitPoly.eval Y ≃ Y`.
* `Papers.arxiv_2409_19176.CompPos`, `Papers.arxiv_2409_19176.CompPosHom`,
  `Papers.arxiv_2409_19176.compPoly`, `Papers.arxiv_2409_19176.compPolyEvalEquiv`: the
  composition position groupoid, substitution product `p ◃ q`, and endofunctor composition
  equivalence `p.eval (q.eval Y) ≃ (p ◃ q).eval Y`.
* `Papers.arxiv_2409_19176.compLens`, `Papers.arxiv_2409_19176.compLens_id`,
  `Papers.arxiv_2409_19176.compLens_comp`, `Papers.arxiv_2409_19176.compLensHomotopy`,
  `Papers.arxiv_2409_19176.compLens_isCartesian` (`compLensCart`): horizontal action of `◃` on
  lenses and 2-cells, and preservation of Cartesian lenses.
* `Papers.arxiv_2409_19176.unitTypeCode`, `Papers.arxiv_2409_19176.unitTermIntro`,
  `Papers.arxiv_2409_19176.unitTerm_eta`: unit type rules induced by a Cartesian lens
  `unitPoly ⇆ u`.
* `Papers.arxiv_2409_19176.sigmaCode`, `Papers.arxiv_2409_19176.sigmaFst`,
  `Papers.arxiv_2409_19176.sigmaSnd`, `Papers.arxiv_2409_19176.sigmaPair`,
  `Papers.arxiv_2409_19176.sigma_beta_fst`, `Papers.arxiv_2409_19176.sigma_beta_snd`,
  `Papers.arxiv_2409_19176.sigma_eta`: dependent pair type rules and `β`/`η` laws induced by a
  Cartesian lens `(u ◃ u) ⇆ u`.

## Source correspondence

* Section 3.1 (`main.tex`, lines 373–469) & Appendix C, module `sum` (`main.tex`,
  lines 1600–1637, 1681–1695): `unitPoly` (`𝕪`), `compPoly` (`_◃_`), `compLens` (`_◃◃[_]_`),
  `compLens_isCartesian` (`◃◃Cart`), and the `⊤`/`Σ` rules classified by Cartesian lenses.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

/-! ### Identity Polynomial `unitPoly` -/

/-- Dedicated one-point position type for the identity polynomial `unitPoly`. -/
inductive UnitPos : Type
  | tt : UnitPos

/-- `UnitPos` has a unique inhabitant `UnitPos.tt`. -/
instance instUniqueUnitPos : Unique UnitPos where
  default := .tt
  uniq x := by cases x; rfl

/-- Discrete `Groupoid.{0}` instance on `UnitPos`. -/
instance instGroupoidUnitPos : Groupoid.{0} UnitPos where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit

/-- Every hom-type in `UnitPos` is a subsingleton. -/
instance instSubsingletonUnitPosHom (x y : UnitPos) : Subsingleton (x ⟶ y) where
  allEq _ _ := rfl

/-- The identity polynomial functor `𝕪` with unique position `UnitPos.tt` and unit fiber `PUnit`. -/
@[implicit_reducible]
def unitPoly : Poly.{0, 0, 0} where
  A := UnitPos
  B :=
    { obj := fun _ ↦ PUnit
      map := fun _ ↦ 𝟙 PUnit }

/-- Position groupoid of `unitPoly`. -/
@[simp, grind =]
theorem unitPoly_A : unitPoly.A = UnitPos := rfl

/-- Fiber of `unitPoly` at any position `x : UnitPos`. -/
@[grind =]
theorem unitPoly_B_obj (x : UnitPos) : unitPoly.B.obj x = PUnit := rfl

/-- Transport map on the fiber of `unitPoly`. -/
@[simp, grind =]
theorem unitPoly_B_map_apply {x y : UnitPos} (u : x ⟶ y) (b : PUnit) :
    unitPoly.B.map u b = b := rfl

/-- Canonical evaluation equivalence `unitPoly.eval Y ≃ Y`. -/
def unitPolyEvalEquiv.{v} (Y : Type v) : unitPoly.eval Y ≃ Y where
  toFun x := x.2 PUnit.unit
  invFun y := ⟨.tt, fun _ ↦ y⟩
  left_inv x := by
    rcases x with ⟨a, γ⟩
    cases a
    refine Sigma.ext rfl (heq_of_eq (funext fun b ↦ ?_))
    cases b
    rfl
  right_inv _ := rfl

/-- Forward application of `unitPolyEvalEquiv`. -/
@[simp, grind =]
theorem unitPolyEvalEquiv_apply.{v} (Y : Type v) (x : unitPoly.eval Y) :
    unitPolyEvalEquiv Y x = x.2 PUnit.unit := rfl

/-- Inverse application of `unitPolyEvalEquiv`. -/
@[simp, grind =]
theorem unitPolyEvalEquiv_symm_apply.{v} (Y : Type v) (y : Y) :
    (unitPolyEvalEquiv Y).symm y = ⟨.tt, fun _ ↦ y⟩ := rfl

/-! ### Composition Position Groupoid `CompPos` -/

/-- Position type of the substitution product `p ◃ q`, consisting of a position `fst : p.A` and
a dependent family of positions `snd : p.B.obj fst → q.A`. -/
@[ext]
structure CompPos.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) : Type (max ℓ₀ κ₀ ℓ₁) where
  /-- Outer position in `p.A`. -/
  fst : p.A
  /-- Family of inner positions in `q.A` indexed by directions in `p.B.obj fst`. -/
  snd : p.B.obj fst → q.A

/-- Morphism in the composition groupoid `CompPos p q` from `x` to `y`, consisting of a base
morphism `fst : x.fst ⟶ y.fst` in `p.A` and fiberwise morphisms
`snd b : x.snd b ⟶ y.snd (p.B.map fst b)` in `q.A`. -/
structure CompPosHom.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    (x y : CompPos p q) : Type (max m₀ κ₀ m₁) where
  /-- Morphism between outer positions in `p.A`. -/
  fst : x.fst ⟶ y.fst
  /-- Family of morphisms between inner positions compatible with `p.B` transport. -/
  snd : ∀ b : p.B.obj x.fst, x.snd b ⟶ y.snd (p.B.map fst b)

namespace CompPosHom

/-- Extensionality of `CompPosHom` by equality of `fst` and heterogeneous equality of `snd`. -/
theorem ext_of_fst_heq.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    {m₁ m₂ : CompPosHom x y} (hf : m₁.fst = m₂.fst)
    (hs : ∀ b : p.B.obj x.fst, HEq (m₁.snd b) (m₂.snd b)) : m₁ = m₂ := by
  rcases m₁ with ⟨f₁, s₁⟩
  rcases m₂ with ⟨f₂, s₂⟩
  dsimp at hf hs
  subst hf
  congr 1
  funext b
  exact eq_of_heq (hs b)

/-- Extensionality of `CompPosHom` by equality of `fst` and `eqToHom`-transported equality of
`snd`. -/
theorem ext_of_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    {m₁ m₂ : CompPosHom x y} (hf : m₁.fst = m₂.fst)
    (hs : ∀ b : p.B.obj x.fst,
      m₁.snd b ≫ eqToHom (congrArg y.snd (by rw [hf])) = m₂.snd b) : m₁ = m₂ := by
  rcases m₁ with ⟨f₁, s₁⟩
  rcases m₂ with ⟨f₂, s₂⟩
  dsimp at hf hs
  subst hf
  congr 1
  funext b
  simpa using hs b

/-- Characterization of equality of `CompPosHom` morphisms given equality of their `fst`
components. -/
theorem ext_iff_of_fst_eq.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    {m₁ m₂ : CompPosHom x y} (hf : m₁.fst = m₂.fst) :
    m₁ = m₂ ↔
      ∀ b : p.B.obj x.fst,
        m₁.snd b ≫ eqToHom (congrArg y.snd (by rw [hf])) = m₂.snd b := by
  constructor
  · rintro rfl b
    simp
  · exact ext_of_fst hf

end CompPosHom

section CompPosGroupoidHelpers

private theorem heq_id_comp_helper.{u, v} {C : Type u} [Category.{v} C]
    {a₀ a₁ b₀ b₁ b₂ : C} (h₁ : a₀ = a₁) (h₂ : b₀ = b₁) (hb : b₁ = b₂)
    {s₁ : a₁ ⟶ b₀} {s₂ : a₀ ⟶ b₂} (hs : HEq s₁ s₂) :
    HEq (eqToHom h₁ ≫ s₁ ≫ eqToHom h₂) s₂ := by
  cases h₁; cases h₂; cases hb
  cases eq_of_heq hs
  simp

private theorem heq_comp_id_helper.{u, v} {C : Type u} [Category.{v} C]
    {a b c d : C} (s : a ⟶ b) (h₁ : b = c) (h₂ : c = d) :
    HEq (s ≫ eqToHom h₁ ≫ eqToHom h₂) s := by
  cases h₁; cases h₂
  simp

private theorem heq_assoc_helper.{u, v} {C : Type u} [Category.{v} C]
    {a b c₁ c₂ d₁ d₂ d₃ d₄ d₅ : C}
    (f : a ⟶ b) (g : b ⟶ c₁) (h₁ : c₁ = c₂)
    (k₁ : c₂ ⟶ d₁) (h₂ : d₁ = d₂)
    (k₂ : c₁ ⟶ d₃) (h₃ : d₃ = d₄) (h₄ : d₄ = d₅)
    (hd : d₁ = d₃) (hk : HEq k₁ k₂) :
    HEq ((f ≫ g ≫ eqToHom h₁) ≫ k₁ ≫ eqToHom h₂)
      (f ≫ (g ≫ k₂ ≫ eqToHom h₃) ≫ eqToHom h₄) := by
  cases h₁; cases h₂; cases h₃; cases h₄; cases hd
  cases eq_of_heq hk
  simp [Category.assoc]

private theorem heq_inv_comp_helper.{u, v} {C : Type u} [Groupoid.{v} C]
    {a b c₀ c₁ c₂ : C} (h₁ : c₀ = b) (s : a ⟶ b) (h₂ : b = c₁) (h₃ : c₀ = c₂) :
    HEq ((eqToHom h₁ ≫ Groupoid.inv s) ≫ s ≫ eqToHom h₂) (eqToHom h₃) := by
  cases h₁; cases h₂; cases h₃
  simp

private theorem heq_comp_inv_helper.{u, v} {C : Type u} [Groupoid.{v} C]
    {a₀ a₁ a₂ a₃ b₀ b₁ : C}
    (ha : a₀ = a₁) (hb : b₀ = b₁)
    (s₁ : a₀ ⟶ b₀) (h₁ : b₀ = b₁) (s₂ : a₁ ⟶ b₁) (h₂ : a₁ = a₂) (h₃ : a₀ = a₃)
    (hs : HEq s₁ s₂) :
    HEq (s₁ ≫ (eqToHom h₁ ≫ Groupoid.inv s₂) ≫ eqToHom h₂) (eqToHom h₃) := by
  cases ha; cases hb; cases h₁; cases h₂; cases h₃
  cases eq_of_heq hs
  simp

private theorem heq_snd_of_eq.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    (u : CompPosHom x y) {b₁ b₂ : p.B.obj x.fst} (hb : b₁ = b₂) :
    HEq (u.snd b₁) (u.snd b₂) := by
  cases hb
  rfl

private theorem heq_q_map_eqToHom.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {a : p.A} (f : p.B.obj a → q.A)
    {b₁ b₂ : p.B.obj a} (e : b₁ = b₂) (d : q.B.obj (f b₁)) :
    HEq (q.B.map (eqToHom (congrArg f e)) d) d := by
  cases e
  simp

end CompPosGroupoidHelpers

/-- Groupoid structure on the composition position type `CompPos p q`. -/
instance instGroupoidCompPos.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    Groupoid.{max m₀ κ₀ m₁} (CompPos p q) where
  Hom x y := CompPosHom x y
  id x :=
    { fst := 𝟙 x.fst
      snd := fun b ↦ eqToHom (congrArg x.snd (by simp)) }
  comp {x y z} u v :=
    { fst := u.fst ≫ v.fst
      snd := fun b ↦
        u.snd b ≫ v.snd (p.B.map u.fst b) ≫ eqToHom (congrArg z.snd (by simp)) }
  inv {x y} u :=
    { fst := Groupoid.inv u.fst
      snd := fun b' ↦
        eqToHom (congrArg y.snd (p.map_map_inv u.fst b').symm) ≫
          Groupoid.inv (u.snd (p.B.map (Groupoid.inv u.fst) b')) }
  id_comp {x y} u := by
    refine CompPosHom.ext_of_fst_heq (Category.id_comp u.fst) fun b ↦ ?_
    dsimp only
    have hb : p.B.map (𝟙 x.fst) b = b := by simp
    have hcod : y.snd (p.B.map (𝟙 x.fst ≫ u.fst) b) = y.snd (p.B.map u.fst b) :=
      congrArg y.snd (by rw [Category.id_comp])
    exact heq_id_comp_helper _ _ hcod (heq_snd_of_eq u hb)
  comp_id {x y} u := by
    refine CompPosHom.ext_of_fst_heq (Category.comp_id u.fst) fun b ↦ ?_
    dsimp only
    exact heq_comp_id_helper (u.snd b) _ _
  assoc {w x y z} u v t := by
    refine CompPosHom.ext_of_fst_heq (Category.assoc u.fst v.fst t.fst) fun b ↦ ?_
    dsimp only
    have hb₁ : p.B.map (u.fst ≫ v.fst) b = p.B.map v.fst (p.B.map u.fst b) := by simp
    have ht : HEq (t.snd (p.B.map (u.fst ≫ v.fst) b))
        (t.snd (p.B.map v.fst (p.B.map u.fst b))) := heq_snd_of_eq t hb₁
    have hd : z.snd (p.B.map t.fst (p.B.map (u.fst ≫ v.fst) b)) =
        z.snd (p.B.map t.fst (p.B.map v.fst (p.B.map u.fst b))) :=
      congrArg (fun b' ↦ z.snd (p.B.map t.fst b')) hb₁
    exact heq_assoc_helper (u.snd b) (v.snd (p.B.map u.fst b)) _
      (t.snd (p.B.map (u.fst ≫ v.fst) b)) _ (t.snd (p.B.map v.fst (p.B.map u.fst b))) _ _ hd ht
  inv_comp {x y} u := by
    refine CompPosHom.ext_of_fst_heq (Groupoid.inv_comp u.fst) fun b' ↦ ?_
    dsimp only
    exact heq_inv_comp_helper (congrArg y.snd (p.map_map_inv u.fst b').symm)
      (u.snd (p.B.map (Groupoid.inv u.fst) b')) _ _
  comp_inv {x y} u := by
    refine CompPosHom.ext_of_fst_heq (Groupoid.comp_inv u.fst) fun b ↦ ?_
    dsimp only
    let b₁ := p.B.map (Groupoid.inv u.fst) (p.B.map u.fst b)
    have hb : b = b₁ := (p.map_inv_map u.fst b).symm
    exact heq_comp_inv_helper (congrArg x.snd hb)
      (congrArg y.snd (congrArg (p.B.map u.fst) hb))
      (u.snd b) (congrArg y.snd (p.map_map_inv u.fst (p.B.map u.fst b)).symm)
      (u.snd b₁) _ _ (heq_snd_of_eq u hb)

namespace CompPos

/-- Underlying `p.A` morphism of the identity morphism in `CompPos p q`. -/
@[simp, grind =]
theorem id_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (x : CompPos p q) :
    (𝟙 x : x ⟶ x).fst = 𝟙 x.fst := rfl

/-- Underlying `p.A` morphism of a composite morphism in `CompPos p q`. -/
@[simp, grind =]
theorem comp_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y z : CompPos p q}
    (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).fst = u.fst ≫ v.fst := rfl

/-- Underlying `p.A` morphism of `Groupoid.inv u` in `CompPos p q`. -/
@[simp, grind =]
theorem inv_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    (u : x ⟶ y) :
    (Groupoid.inv u).fst = Groupoid.inv u.fst := rfl

/-- Fiberwise morphism of the identity morphism in `CompPos p q`. -/
@[simp, grind =]
theorem id_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (x : CompPos p q) (b : p.B.obj x.fst) :
    (𝟙 x : x ⟶ x).snd b = eqToHom (congrArg x.snd (by simp)) := rfl

/-- Fiberwise morphism of a composite morphism in `CompPos p q`. -/
@[simp, grind =]
theorem comp_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y z : CompPos p q}
    (u : x ⟶ y) (v : y ⟶ z) (b : p.B.obj x.fst) :
    (u ≫ v).snd b = u.snd b ≫ v.snd (p.B.map u.fst b) ≫
      eqToHom (congrArg z.snd (by simp)) := rfl

/-- Fiberwise morphism of `Groupoid.inv u` in `CompPos p q`. -/
@[simp, grind =]
theorem inv_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    (u : x ⟶ y) (b' : p.B.obj y.fst) :
    (Groupoid.inv u).snd b' =
      eqToHom (congrArg y.snd (p.map_map_inv u.fst b').symm) ≫
        Groupoid.inv (u.snd (p.B.map (Groupoid.inv u.fst) b')) := rfl

end CompPos

/-! ### Substitution Product `compPoly` (`p ◃ q`) -/

/-- Substitution (composition) product `p ◃ q` of groupoid-enriched polynomial functors. -/
@[implicit_reducible]
def compPoly.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    Poly.{max ℓ₀ κ₀ ℓ₁, max m₀ κ₀ m₁, max κ₀ κ₁} where
  A := CompPos p q
  B :=
    { obj := fun x ↦ Σ b : p.B.obj x.fst, q.B.obj (x.snd b)
      map := fun {x y} u ↦ TypeCat.ofHom fun ⟨b, d⟩ ↦ ⟨p.B.map u.fst b, q.B.map (u.snd b) d⟩
      map_id := fun x ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, d⟩
        change (⟨p.B.map (𝟙 x.fst) b, q.B.map ((𝟙 x : x ⟶ x).snd b) d⟩ :
            Σ b' : p.B.obj x.fst, q.B.obj (x.snd b')) = ⟨b, d⟩
        have hb : p.B.map (𝟙 x.fst) b = b := by simp
        refine Sigma.ext hb ?_
        exact heq_q_map_eqToHom x.snd hb.symm d
      map_comp := fun {x y z} u v ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, d⟩
        change (⟨p.B.map (u ≫ v).fst b, q.B.map ((u ≫ v).snd b) d⟩ :
            Σ b' : p.B.obj z.fst, q.B.obj (z.snd b')) =
          ⟨p.B.map v.fst (p.B.map u.fst b),
            q.B.map (v.snd (p.B.map u.fst b)) (q.B.map (u.snd b) d)⟩
        have hb : p.B.map (u.fst ≫ v.fst) b = p.B.map v.fst (p.B.map u.fst b) := by simp
        refine Sigma.ext hb ?_
        change q.B.map (u.snd b ≫ v.snd (p.B.map u.fst b) ≫
            eqToHom (congrArg z.snd hb.symm)) d ≍
          q.B.map (v.snd (p.B.map u.fst b)) (q.B.map (u.snd b) d)
        rw [q.B.map_comp, types_comp_apply, q.B.map_comp, types_comp_apply]
        exact heq_q_map_eqToHom z.snd hb.symm _ }

/-- Scoped composition product notation `p ◃ q` for `compPoly p q`. -/
scoped infixl:70 " ◃ " => compPoly

/-- Position groupoid of `p ◃ q`. -/
@[simp, grind =]
theorem compPoly_A.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (p ◃ q).A = CompPos p q := rfl

/-- Fiber of `p ◃ q` at position `x`. -/
@[grind =]
theorem compPoly_B_obj.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (x : CompPos p q) :
    (p ◃ q).B.obj x = Σ b : p.B.obj x.fst, q.B.obj (x.snd b) := rfl

/-- Fiber transport map of `p ◃ q` along `u : x ⟶ y`. -/
@[simp, grind =]
theorem compPoly_B_map_apply.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
    {x y : CompPos p q} (u : x ⟶ y) (b : p.B.obj x.fst) (d : q.B.obj (x.snd b)) :
    (p ◃ q).B.map u ⟨b, d⟩ = ⟨p.B.map u.fst b, q.B.map (u.snd b) d⟩ := rfl

/-- Endofunctor composition equivalence `p.eval (q.eval Y) ≃ (p ◃ q).eval Y`. -/
def compPolyEvalEquiv.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (Y : Type v) :
    p.eval (q.eval Y) ≃ (p ◃ q).eval Y where
  toFun x := ⟨⟨x.1, fun b ↦ (x.2 b).1⟩, fun bd ↦ (x.2 bd.1).2 bd.2⟩
  invFun z := ⟨z.1.fst, fun b ↦ ⟨z.1.snd b, fun d ↦ z.2 ⟨b, d⟩⟩⟩
  left_inv x := by
    rcases x with ⟨a, γ⟩
    rfl
  right_inv z := by
    rcases z with ⟨⟨a, f⟩, δ⟩
    rfl

/-- Forward application of `compPolyEvalEquiv`. -/
@[simp, grind =]
theorem compPolyEvalEquiv_apply.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (Y : Type v)
    (a : p.A) (γ : p.B.obj a → q.eval Y) :
    compPolyEvalEquiv p q Y ⟨a, γ⟩ =
      ⟨⟨a, fun b ↦ (γ b).1⟩, fun bd ↦ (γ bd.1).2 bd.2⟩ := rfl

/-- Inverse application of `compPolyEvalEquiv`. -/
@[simp, grind =]
theorem compPolyEvalEquiv_symm_apply.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (Y : Type v)
    (x : CompPos p q) (δ : (Σ b : p.B.obj x.fst, q.B.obj (x.snd b)) → Y) :
    (compPolyEvalEquiv p q Y).symm ⟨x, δ⟩ =
      ⟨x.fst, fun b ↦ ⟨x.snd b, fun d ↦ δ ⟨b, d⟩⟩⟩ := rfl

/-- Naturality of `compPolyEvalEquiv` with respect to maps `h : Y₁ → Y₂`. -/
theorem compPolyEvalEquiv_natural.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, v₁, v₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
    {Y₁ : Type v₁} {Y₂ : Type v₂} (h : Y₁ → Y₂) (x : p.eval (q.eval Y₁)) :
    (p ◃ q).evalMap h (compPolyEvalEquiv p q Y₁ x) =
      compPolyEvalEquiv p q Y₂ (p.evalMap (q.evalMap h) x) := by
  rcases x with ⟨a, γ⟩
  rfl

section CompLensHelpers

private theorem heq_compLens_map_id.{u, v, u', v'}
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (G : C ⥤ D) {a b : C} {c₀ c₁ c₂ c₃ : D}
    (h₁ : a = b) (h₂ : G.obj b = c₃) (h₃ : G.obj a = c₀)
    (e : c₁ = c₂) (hc₀ : c₀ = c₁) (hc₃ : c₂ = c₃) :
    HEq (G.map (eqToHom h₁) ≫ eqToHom h₂) (eqToHom e) := by
  cases h₁; cases h₂; cases h₃; cases e; cases hc₀; cases hc₃
  simp

private theorem heq_compLens_map_comp_eq.{u, v, u', v'}
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (G : C ⥤ D)
    {a b₀ b₁ c₀ c₁ c₂ : C}
    {d₁ d₂ d₃ : D}
    (hb : b₀ = b₁) (hc : c₀ = c₁)
    (m : a ⟶ b₀) (n₀ : b₀ ⟶ c₀) (n₁ : b₁ ⟶ c₁)
    (eL₁ : c₀ = c₂) (eL₂ : G.obj c₂ = d₁)
    (eR₁ : G.obj b₀ = G.obj b₁) (eR₂ : G.obj c₁ = d₂) (eR₃ : d₂ = d₃)
    (hd : d₁ = d₃) (hn : HEq n₀ n₁) :
    HEq (G.map (m ≫ n₀ ≫ eqToHom eL₁) ≫ eqToHom eL₂)
      ((G.map m ≫ eqToHom eR₁) ≫ (G.map n₁ ≫ eqToHom eR₂) ≫ eqToHom eR₃) := by
  cases hb; cases hc; cases eL₁; cases eL₂; cases eR₃; cases hd
  have h₁ : eR₁ = rfl := rfl
  have h₂ : eR₂ = rfl := rfl
  rw [h₁, h₂]
  cases eq_of_heq hn
  simp [G.map_comp]

private theorem heq_compLens_onDir_natural.{ℓ₁, m₁, κ₁, ℓ₃, m₃, κ₃}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (g : r ⇆ s) {a₀ b₀ b₁ : r.A} (hb : b₀ = b₁)
    (u : a₀ ⟶ b₀) (d' : s.B.obj (g.onPos.obj a₀)) :
    HEq (r.B.map u (g.onDir a₀ d'))
      (g.onDir b₁ (s.B.map (g.onPos.map u ≫ eqToHom (congrArg g.onPos.obj hb)) d')) := by
  cases hb
  simp [g.onDir_natural]

end CompLensHelpers

/-- Position functor `CompPos p r ⥤ CompPos q s` underlying horizontal composition of lenses. -/
def compLensOnPos.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) : CompPos p r ⥤ CompPos q s where
  obj x := ⟨f.onPos.obj x.fst, fun b' ↦ g.onPos.obj (x.snd (f.onDir x.fst b'))⟩
  map {x y} u :=
    { fst := f.onPos.map u.fst
      snd := fun b' ↦
        g.onPos.map (u.snd (f.onDir x.fst b')) ≫
          eqToHom (congrArg (g.onPos.obj ∘ y.snd) (f.onDir_natural u.fst b')) }
  map_id x := by
    refine CompPosHom.ext_of_fst_heq (f.onPos.map_id x.fst) fun b' ↦ ?_
    dsimp only
    rw [CompPos.id_snd, CompPos.id_snd]
    have hb : p.B.map (𝟙 x.fst) (f.onDir x.fst b') = f.onDir x.fst b' := by simp
    have hq₁ : b' = q.B.map (𝟙 (f.onPos.obj x.fst)) b' := by simp
    have hq₂ : q.B.map (𝟙 (f.onPos.obj x.fst)) b' = q.B.map (f.onPos.map (𝟙 x.fst)) b' := by
      rw [f.onPos.map_id]
    exact heq_compLens_map_id g.onPos (congrArg x.snd hb.symm)
      (congrArg (g.onPos.obj ∘ x.snd) (f.onDir_natural (𝟙 x.fst) b'))
      rfl
      (congrArg (fun b'' ↦ g.onPos.obj (x.snd (f.onDir x.fst b''))) hq₁)
      rfl
      (congrArg (fun b'' ↦ g.onPos.obj (x.snd (f.onDir x.fst b''))) hq₂)
  map_comp {x y z} u v := by
    refine CompPosHom.ext_of_fst_heq (f.onPos.map_comp u.fst v.fst) fun b' ↦ ?_
    dsimp only
    rw [CompPos.comp_snd, CompPos.comp_snd]
    dsimp only
    have he₁ : p.B.map u.fst (f.onDir x.fst b') =
        f.onDir y.fst (q.B.map (f.onPos.map u.fst) b') := f.onDir_natural u.fst b'
    have he₂ : p.B.map v.fst (p.B.map u.fst (f.onDir x.fst b')) =
        p.B.map (u.fst ≫ v.fst) (f.onDir x.fst b') := by simp
    have hv : HEq (v.snd (p.B.map u.fst (f.onDir x.fst b')))
        (v.snd (f.onDir y.fst (q.B.map (f.onPos.map u.fst) b'))) := by
      have hsub : ∀ {b₁ b₂ : p.B.obj y.fst} (hb : b₁ = b₂),
          HEq (v.snd b₁) (v.snd b₂) := by
        rintro b₁ _ rfl
        rfl
      exact hsub he₁
    have hq₁ : q.B.map (f.onPos.map (u.fst ≫ v.fst)) b' =
        q.B.map (f.onPos.map u.fst ≫ f.onPos.map v.fst) b' := by
      rw [f.onPos.map_comp]
    have hq₂ : q.B.map (f.onPos.map v.fst) (q.B.map (f.onPos.map u.fst) b') =
        q.B.map (f.onPos.map u.fst ≫ f.onPos.map v.fst) b' := by simp
    exact heq_compLens_map_comp_eq g.onPos
      (congrArg y.snd he₁) (congrArg z.snd (congrArg (p.B.map v.fst) he₁))
      (u.snd (f.onDir x.fst b'))
      (v.snd (p.B.map u.fst (f.onDir x.fst b')))
      (v.snd (f.onDir y.fst (q.B.map (f.onPos.map u.fst) b')))
      (congrArg z.snd he₂)
      (congrArg (g.onPos.obj ∘ z.snd) (f.onDir_natural (u.fst ≫ v.fst) b'))
      (congrArg (g.onPos.obj ∘ y.snd) (f.onDir_natural u.fst b'))
      (congrArg (g.onPos.obj ∘ z.snd) (f.onDir_natural v.fst (q.B.map (f.onPos.map u.fst) b')))
      (congrArg (fun b'' ↦ g.onPos.obj (z.snd (f.onDir z.fst b''))) hq₂)
      (congrArg (fun b'' ↦ g.onPos.obj (z.snd (f.onDir z.fst b''))) hq₁)
      hv

/-- Horizontal action of `◃` on dependent lenses: given `f : p ⇆ q` and `g : r ⇆ s`,
constructs `compLens f g : (p ◃ r) ⇆ (q ◃ s)`. -/
def compLens.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) : (p ◃ r) ⇆ (q ◃ s) where
  onPos := compLensOnPos f g
  onDir x bd := ⟨f.onDir x.fst bd.1, g.onDir (x.snd (f.onDir x.fst bd.1)) bd.2⟩
  onDir_natural {x y} u bd := by
    rcases bd with ⟨b', d'⟩
    have hb : p.B.map u.fst (f.onDir x.fst b') =
        f.onDir y.fst (q.B.map (f.onPos.map u.fst) b') := f.onDir_natural u.fst b'
    change (⟨p.B.map u.fst (f.onDir x.fst b'),
      r.B.map (u.snd (f.onDir x.fst b')) (g.onDir (x.snd (f.onDir x.fst b')) d')⟩ :
        Σ b : p.B.obj y.fst, r.B.obj (y.snd b)) =
      ⟨f.onDir y.fst (q.B.map (f.onPos.map u.fst) b'),
        g.onDir (y.snd (f.onDir y.fst (q.B.map (f.onPos.map u.fst) b')))
          (s.B.map (g.onPos.map (u.snd (f.onDir x.fst b')) ≫
            eqToHom (congrArg (g.onPos.obj ∘ y.snd) hb)) d')⟩
    refine Sigma.ext hb ?_
    exact heq_compLens_onDir_natural g (congrArg y.snd hb) (u.snd (f.onDir x.fst b')) d'

/-- Forward outer position of `(compLens f g).onPos.obj x`. -/
@[simp, grind =]
theorem compLens_onPos_obj_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) (x : CompPos p r) :
    ((compLens f g).onPos.obj x).fst = f.onPos.obj x.fst := rfl

/-- Inner position family of `(compLens f g).onPos.obj x`. -/
@[simp, grind =]
theorem compLens_onPos_obj_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) (x : CompPos p r) (b' : q.B.obj (f.onPos.obj x.fst)) :
    ((compLens f g).onPos.obj x).snd b' = g.onPos.obj (x.snd (f.onDir x.fst b')) := rfl

/-- Outer morphism component of `(compLens f g).onPos.map u`. -/
@[simp, grind =]
theorem compLens_onPos_map_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) {x y : CompPos p r} (u : x ⟶ y) :
    ((compLens f g).onPos.map u).fst = f.onPos.map u.fst := rfl

/-- Inner morphism component of `(compLens f g).onPos.map u`. -/
@[simp, grind =]
theorem compLens_onPos_map_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) {x y : CompPos p r} (u : x ⟶ y)
    (b' : q.B.obj (f.onPos.obj x.fst)) :
    ((compLens f g).onPos.map u).snd b' =
      g.onPos.map (u.snd (f.onDir x.fst b')) ≫
        eqToHom (congrArg (g.onPos.obj ∘ y.snd) (f.onDir_natural u.fst b')) := rfl

/-- Backward direction map of `compLens f g`. -/
@[simp, grind =]
theorem compLens_onDir.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : r ⇆ s) (x : CompPos p r)
    (b' : q.B.obj (f.onPos.obj x.fst))
    (d' : s.B.obj (g.onPos.obj (x.snd (f.onDir x.fst b')))) :
    (compLens f g).onDir x ⟨b', d'⟩ =
      ⟨f.onDir x.fst b', g.onDir (x.snd (f.onDir x.fst b')) d'⟩ := rfl

private theorem heq_compLens_id_map.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₁, m₁, κ₁}}
    {x y : CompPos p r} (u : x ⟶ y) :
    (compLensOnPos (Lens.id p) (Lens.id r)).map u =
      eqToHom (by cases x; rfl) ≫ u ≫ eqToHom (by cases y; rfl) := by
  have hwrap : ∀ {a b : CompPos p r} (m n : a ⟶ b),
      m = n → m = eqToHom (rfl : a = a) ≫ n ≫ eqToHom (rfl : b = b) := by
    rintro a b m n rfl
    simp
  cases x; cases y
  refine hwrap _ _ ?_
  refine CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_
  dsimp [compLensOnPos]
  exact heq_of_eq (by
    change u.snd b ≫ eqToHom rfl = u.snd b
    simp)

/-- Horizontal composition preserves identity lenses strictly. -/
@[simp, grind =]
theorem compLens_id.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) :
    compLens (Lens.id p) (Lens.id r) = Lens.id (p ◃ r) := by
  have hF : (compLens (Lens.id p) (Lens.id r)).onPos = (Lens.id (p ◃ r)).onPos :=
    CategoryTheory.Functor.ext (fun x ↦ by cases x; rfl) (fun {x y} u ↦ heq_compLens_id_map u)
  refine Lens.ext hF ?_
  refine Function.hfunext rfl fun x₁ x₂ hx ↦ ?_
  cases hx
  refine Function.hfunext rfl fun bd₁ bd₂ hbd ↦ ?_
  cases hbd
  rcases bd₁ with ⟨b, d⟩
  rfl

private theorem heq_compLens_comp_map.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂,
    ℓ₃, m₃, κ₃, ℓ₄, m₄, κ₄, ℓ₅, m₅, κ₅}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}} {t : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} {w : Poly.{ℓ₅, m₅, κ₅}}
    (f₁ : p ⇆ q) (f₂ : q ⇆ t) (g₁ : r ⇆ s) (g₂ : s ⇆ w)
    {x y : CompPos p r} (u : x ⟶ y) :
    (compLensOnPos f₁ g₁ ⋙ compLensOnPos f₂ g₂).map u =
      eqToHom (rfl : (compLensOnPos f₁ g₁ ⋙ compLensOnPos f₂ g₂).obj x =
          (compLensOnPos (f₁.comp f₂) (g₁.comp g₂)).obj x) ≫
        (compLensOnPos (f₁.comp f₂) (g₁.comp g₂)).map u ≫
        eqToHom (rfl : (compLensOnPos (f₁.comp f₂) (g₁.comp g₂)).obj y =
          (compLensOnPos f₁ g₁ ⋙ compLensOnPos f₂ g₂).obj y) := by
  have hwrap : ∀ {a b : CompPos t w} (m n : a ⟶ b),
      m = n → m = eqToHom (rfl : a = a) ≫ n ≫ eqToHom (rfl : b = b) := by
    rintro a b m n rfl
    simp
  refine hwrap _ _ ?_
  refine CompPosHom.ext_of_fst_heq rfl fun b'' ↦ ?_
  dsimp only [Functor.comp_map, compLensOnPos]
  have hs : ∀ {a b c : s.A} (m : a ⟶ b) (e : b = c),
      HEq (g₂.onPos.map (m ≫ eqToHom e)) (g₂.onPos.map m) := by
    rintro a b _ m rfl
    simp
  have hg := hs (g₁.onPos.map (u.snd (f₁.onDir x.fst (f₂.onDir (f₁.onPos.obj x.fst) b''))))
    (congrArg (g₁.onPos.obj ∘ y.snd)
      (f₁.onDir_natural u.fst (f₂.onDir (f₁.onPos.obj x.fst) b'')))
  have hwrap_m : ∀ {a b₀ b₁ c₀ c₁ : w.A} (m₀ : a ⟶ b₀) (m₁ : a ⟶ b₁) (e₀ : b₀ = c₀) (e₁ : b₁ = c₁)
      (hc : c₀ = c₁) (hm : HEq m₀ m₁),
      HEq (m₀ ≫ eqToHom e₀) (m₁ ≫ eqToHom e₁) := by
    rintro a b₀ _ c₀ _ m₀ m₁ rfl rfl rfl hm
    cases eq_of_heq hm
    rfl
  exact hwrap_m _ _ _ _ rfl hg

/-- Horizontal composition preserves lens composition strictly. -/
@[simp, grind =]
theorem compLens_comp.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂,
    ℓ₃, m₃, κ₃, ℓ₄, m₄, κ₄, ℓ₅, m₅, κ₅}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}} {t : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} {w : Poly.{ℓ₅, m₅, κ₅}}
    (f₁ : p ⇆ q) (f₂ : q ⇆ t) (g₁ : r ⇆ s) (g₂ : s ⇆ w) :
    (compLens f₁ g₁).comp (compLens f₂ g₂) = compLens (f₁.comp f₂) (g₁.comp g₂) := by
  have hF : ((compLens f₁ g₁).comp (compLens f₂ g₂)).onPos =
      (compLens (f₁.comp f₂) (g₁.comp g₂)).onPos :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {x y} u ↦ heq_compLens_comp_map f₁ f₂ g₁ g₂ u)
  refine Lens.ext hF ?_
  refine Function.hfunext rfl fun x₁ x₂ hx ↦ ?_
  cases hx
  refine Function.hfunext rfl fun bd₁ bd₂ hbd ↦ ?_
  cases hbd
  rcases bd₁ with ⟨b'', d''⟩
  rfl

private theorem heq_compLensHomotopy_nat_core.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {g₁ g₂ : r ⇆ s} (e₂ : LensHomotopy g₁ g₂)
    {x y : CompPos p r} (u : x ⟶ y)
    {b₀ b₁ : p.B.obj x.fst} (hb_src : b₀ = b₁)
    {c₀ c₁ c₂ c₃ : p.B.obj y.fst}
    (hc₀ : p.B.map u.fst b₀ = c₀) (hc₁ : p.B.map u.fst b₁ = c₁)
    (hc₂ : c₀ = c₂) (hc₃ : c₁ = c₃) (h₂₃ : c₃ = c₂)
    {d_target₀ d_target₁ : s.A}
    (hd₀ : g₂.onPos.obj (y.snd c₂) = d_target₀)
    (hd₁ : g₂.onPos.obj (y.snd c₃) = d_target₁)
    (hdt : d_target₀ = d_target₁) :
    HEq
      ((g₁.onPos.map (u.snd b₀) ≫ eqToHom (congrArg (g₁.onPos.obj ∘ y.snd) hc₀)) ≫
        (e₂.onPosHom.app (y.snd c₀) ≫ eqToHom (congrArg (g₂.onPos.obj ∘ y.snd) hc₂)) ≫
          eqToHom hd₀)
      ((e₂.onPosHom.app (x.snd b₀) ≫ eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) hb_src)) ≫
        (g₂.onPos.map (u.snd b₁) ≫ eqToHom (congrArg (g₂.onPos.obj ∘ y.snd) hc₁)) ≫
          eqToHom ((congrArg (g₂.onPos.obj ∘ y.snd) hc₃).trans hd₁)) := by
  cases hb_src; cases hc₀; cases hc₁; cases hc₂; cases hc₃; cases hd₀; cases hdt
  have hh : h₂₃ = rfl := rfl
  have hd : hd₁ = rfl := rfl
  subst hh
  subst hd
  simp only [eqToHom_refl, Category.comp_id]
  exact heq_of_eq (e₂.onPosHom.naturality (u.snd b₀))

private theorem heq_compLensHomotopy_inner.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {f₁ f₂ : p ⇆ q} {g₁ g₂ : r ⇆ s}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂)
    {x y : CompPos p r} (u : x ⟶ y) (b' : q.B.obj (f₁.onPos.obj x.fst)) :
    HEq
      ((((compLensOnPos f₁ g₁).map u ≫
          ({ fst := e₁.onPosHom.app y.fst
             snd := fun b'' ↦
               e₂.onPosHom.app (y.snd (f₁.onDir y.fst b'')) ≫
                 eqToHom (congrArg (g₂.onPos.obj ∘ y.snd) (e₁.onDir_eq y.fst b'')) } :
            (compLensOnPos f₁ g₁).obj y ⟶ (compLensOnPos f₂ g₂).obj y)) :
          (compLensOnPos f₁ g₁).obj x ⟶ (compLensOnPos f₂ g₂).obj y).snd b')
      ((((({ fst := e₁.onPosHom.app x.fst
             snd := fun b'' ↦
               e₂.onPosHom.app (x.snd (f₁.onDir x.fst b'')) ≫
                 eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) (e₁.onDir_eq x.fst b'')) } :
            (compLensOnPos f₁ g₁).obj x ⟶ (compLensOnPos f₂ g₂).obj x) ≫
          (compLensOnPos f₂ g₂).map u) :
          (compLensOnPos f₁ g₁).obj x ⟶ (compLensOnPos f₂ g₂).obj y)).snd b') := by
  dsimp only [compLensOnPos]
  rw [CompPos.comp_snd, CompPos.comp_snd]
  dsimp only
  have hb₁ : p.B.map u.fst (f₁.onDir x.fst b') =
      f₁.onDir y.fst (q.B.map (f₁.onPos.map u.fst) b') := f₁.onDir_natural u.fst b'
  have hx₁ : f₁.onDir x.fst b' =
      f₂.onDir x.fst (q.B.map (e₁.onPosHom.app x.fst) b') := e₁.onDir_eq x.fst b'
  have hy₁ : f₁.onDir y.fst (q.B.map (f₁.onPos.map u.fst) b') =
      f₂.onDir y.fst (q.B.map (e₁.onPosHom.app y.fst) (q.B.map (f₁.onPos.map u.fst) b')) :=
    e₁.onDir_eq y.fst (q.B.map (f₁.onPos.map u.fst) b')
  have hm₁ : p.B.map u.fst (f₂.onDir x.fst (q.B.map (e₁.onPosHom.app x.fst) b')) =
      f₂.onDir y.fst (q.B.map (f₂.onPos.map u.fst) (q.B.map (e₁.onPosHom.app x.fst) b')) :=
    f₂.onDir_natural u.fst (q.B.map (e₁.onPosHom.app x.fst) b')
  have h₁ : q.B.map (f₂.onPos.map u.fst) (q.B.map (e₁.onPosHom.app x.fst) b') =
      q.B.map (e₁.onPosHom.app x.fst ≫ f₂.onPos.map u.fst) b' := by
    rw [q.B.map_comp]; rfl
  have h₂ : q.B.map (e₁.onPosHom.app y.fst) (q.B.map (f₁.onPos.map u.fst) b') =
      q.B.map (f₁.onPos.map u.fst ≫ e₁.onPosHom.app y.fst) b' := by
    rw [q.B.map_comp]; rfl
  have hnat_q : q.B.map (f₂.onPos.map u.fst) (q.B.map (e₁.onPosHom.app x.fst) b') =
      q.B.map (e₁.onPosHom.app y.fst) (q.B.map (f₁.onPos.map u.fst) b') :=
    (h₁.trans (congrArg (fun φ ↦ q.B.map φ b') (e₁.onPosHom.naturality u.fst).symm)).trans
      h₂.symm
  have hd_eq : f₂.onDir y.fst (q.B.map (f₂.onPos.map u.fst) (q.B.map (e₁.onPosHom.app x.fst) b')) =
      f₂.onDir y.fst (q.B.map (e₁.onPosHom.app y.fst) (q.B.map (f₁.onPos.map u.fst) b')) :=
    congrArg (f₂.onDir y.fst) hnat_q
  have hd₀ : g₂.onPos.obj (y.snd (f₂.onDir y.fst (q.B.map (e₁.onPosHom.app y.fst)
        (q.B.map (f₁.onPos.map u.fst) b')))) =
      g₂.onPos.obj (y.snd (f₂.onDir y.fst
        (q.B.map (f₁.onPos.map u.fst ≫ e₁.onPosHom.app y.fst) b'))) :=
    congrArg (fun b'' ↦ g₂.onPos.obj (y.snd (f₂.onDir y.fst b''))) h₂
  have hd₁ : g₂.onPos.obj (y.snd (f₂.onDir y.fst (q.B.map (f₂.onPos.map u.fst)
        (q.B.map (e₁.onPosHom.app x.fst) b')))) =
      g₂.onPos.obj (y.snd (f₂.onDir y.fst
        (q.B.map (e₁.onPosHom.app x.fst ≫ f₂.onPos.map u.fst) b'))) :=
    congrArg (fun b'' ↦ g₂.onPos.obj (y.snd (f₂.onDir y.fst b''))) h₁
  have htarget : g₂.onPos.obj (y.snd (f₂.onDir y.fst
        (q.B.map (f₁.onPos.map u.fst ≫ e₁.onPosHom.app y.fst) b'))) =
      g₂.onPos.obj (y.snd (f₂.onDir y.fst
        (q.B.map (e₁.onPosHom.app x.fst ≫ f₂.onPos.map u.fst) b'))) := by
    rw [e₁.onPosHom.naturality u.fst]
  exact heq_compLensHomotopy_nat_core e₂ u hx₁ hb₁ hm₁ hy₁ rfl hd_eq hd₀ hd₁ htarget

private theorem heq_compLensHomotopy_onDir.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {f₁ f₂ : p ⇆ q} {g₁ g₂ : r ⇆ s}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂)
    (x : CompPos p r) (b' : q.B.obj (f₁.onPos.obj x.fst))
    (d' : s.B.obj (g₁.onPos.obj (x.snd (f₁.onDir x.fst b')))) :
    HEq (g₁.onDir (x.snd (f₁.onDir x.fst b')) d')
      (g₂.onDir (x.snd (f₂.onDir x.fst (q.B.map (e₁.onPosHom.app x.fst) b')))
        (s.B.map (e₂.onPosHom.app (x.snd (f₁.onDir x.fst b')) ≫
          eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) (e₁.onDir_eq x.fst b'))) d')) := by
  rw [e₂.onDir_eq (x.snd (f₁.onDir x.fst b')) d', s.B.map_comp, types_comp_apply]
  have hsub : ∀ {b₁ b₂ : p.B.obj x.fst} (hb : b₁ = b₂)
      (z₀ : s.B.obj (g₂.onPos.obj (x.snd b₁))),
      HEq (g₂.onDir (x.snd b₁) z₀)
        (g₂.onDir (x.snd b₂) (s.B.map (eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) hb)) z₀)) := by
    rintro b₁ _ rfl z₀
    simp
  exact hsub (e₁.onDir_eq x.fst b') _

/-- 2-functoriality of `compLens` on `LensHomotopy`. -/
def compLensHomotopy.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {f₁ f₂ : p ⇆ q} {g₁ g₂ : r ⇆ s}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂) :
    LensHomotopy (compLens f₁ g₁) (compLens f₂ g₂) where
  onPosHom :=
    { app := fun x ↦
        { fst := e₁.onPosHom.app x.fst
          snd := fun b' ↦
            e₂.onPosHom.app (x.snd (f₁.onDir x.fst b')) ≫
              eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) (e₁.onDir_eq x.fst b')) }
      naturality := fun {x y} u ↦ by
        exact CompPosHom.ext_of_fst_heq (e₁.onPosHom.naturality u.fst) fun b' ↦
          heq_compLensHomotopy_inner e₁ e₂ u b' }
  onDir_eq := fun x bd ↦ by
    rcases bd with ⟨b', d'⟩
    change (⟨f₁.onDir x.fst b', g₁.onDir (x.snd (f₁.onDir x.fst b')) d'⟩ :
        (p ◃ r).B.obj x) =
      ⟨f₂.onDir x.fst (q.B.map (e₁.onPosHom.app x.fst) b'),
        g₂.onDir (x.snd (f₂.onDir x.fst (q.B.map (e₁.onPosHom.app x.fst) b')))
          (s.B.map (e₂.onPosHom.app (x.snd (f₁.onDir x.fst b')) ≫
            eqToHom (congrArg (g₂.onPos.obj ∘ x.snd) (e₁.onDir_eq x.fst b'))) d')⟩
    exact Sigma.ext (e₁.onDir_eq x.fst b') (heq_compLensHomotopy_onDir e₁ e₂ x b' d')

/-- Horizontal composition preserves Cartesian lenses (`◃◃Cart`). -/
theorem compLens_isCartesian.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {f : p ⇆ q} {g : r ⇆ s} (hf : f.IsCartesian) (hg : g.IsCartesian) :
    (compLens f g).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  refine ⟨?_⟩
  change BiInvertible (fun bd : Σ b' : q.B.obj (f.onPos.obj x.fst),
      s.B.obj (g.onPos.obj (x.snd (f.onDir x.fst b'))) ↦
    (⟨f.onDir x.fst bd.1, g.onDir (x.snd (f.onDir x.fst bd.1)) bd.2⟩ :
      Σ b : p.B.obj x.fst, r.B.obj (x.snd b)))
  exact pairBiInvertible
    (A := q.B.obj (f.onPos.obj x.fst)) (A' := p.B.obj x.fst)
    (B := fun b' ↦ s.B.obj (g.onPos.obj (x.snd (f.onDir x.fst b'))))
    (B' := fun b ↦ r.B.obj (x.snd b))
    (f.onDir x.fst) (fun b' ↦ g.onDir (x.snd (f.onDir x.fst b')))
    (BiInvertible.ofEquiv (hf.onDirEquiv x.fst))
    (fun b' ↦ BiInvertible.ofEquiv (hg.onDirEquiv (x.snd (f.onDir x.fst b'))))

/-- Alias `compLensCart` for `compLens_isCartesian`. -/
theorem compLensCart.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂, ℓ₃, m₃, κ₃}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {f : p ⇆ q} {g : r ⇆ s} (hf : f.IsCartesian) (hg : g.IsCartesian) :
    (compLens f g).IsCartesian :=
  compLens_isCartesian hf hg

/-! ### Type-Theoretic `⊤` and `Σ` Rules from Cartesian Lenses -/

/-- Code in `u.A` classifying the unit type `⊤` extracted from a lens `η : unitPoly ⇆ u`. -/
def unitTypeCode.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (η : unitPoly ⇆ u) : u.A :=
  η.onPos.obj UnitPos.tt

/-- Term introduction for the unit type classified by a Cartesian lens `η : unitPoly ⇆ u`. -/
noncomputable def unitTermIntro.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (η : unitPoly ⇆ u)
    (hη : η.IsCartesian) : u.B.obj (unitTypeCode η) :=
  (hη.onDirEquiv UnitPos.tt).symm PUnit.unit

/-- Uniqueness (`η`-law) for terms of the unit type classified by `η : unitPoly ⇆ u`. -/
theorem unitTerm_eta.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (η : unitPoly ⇆ u)
    (hη : η.IsCartesian) (x : u.B.obj (unitTypeCode η)) :
    x = unitTermIntro η hη := by
  apply (hη UnitPos.tt).injective
  have hL : η.onDir UnitPos.tt x = PUnit.unit := rfl
  have hR : η.onDir UnitPos.tt (unitTermIntro η hη) = PUnit.unit :=
    hη.onDir_onDirEquiv_symm UnitPos.tt PUnit.unit
  exact hL.trans hR.symm

/-- Formation rule for dependent pair types `Σ x : A, B x` in `u` classified by
`σ : (u ◃ u) ⇆ u`. -/
def sigmaCode.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (A : u.A) (B : u.B.obj A → u.A) : u.A :=
  σ.onPos.obj ⟨A, B⟩

/-- First projection elimination rule for dependent pair types classified by `σ`. -/
def sigmaFst.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (A : u.A) (B : u.B.obj A → u.A) (p : u.B.obj (sigmaCode σ A B)) : u.B.obj A :=
  (σ.onDir ⟨A, B⟩ p).1

/-- Second projection elimination rule for dependent pair types classified by `σ`. -/
def sigmaSnd.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (A : u.A) (B : u.B.obj A → u.A) (p : u.B.obj (sigmaCode σ A B)) :
    u.B.obj (B (sigmaFst σ A B p)) :=
  (σ.onDir ⟨A, B⟩ p).2

/-- Pair introduction rule for dependent pair types classified by a Cartesian lens
`σ : (u ◃ u) ⇆ u`. -/
noncomputable def sigmaPair.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (hσ : σ.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (a : u.B.obj A) (b : u.B.obj (B a)) : u.B.obj (sigmaCode σ A B) :=
  (hσ.onDirEquiv ⟨A, B⟩).symm ⟨a, b⟩

/-- First `β`-computation rule for dependent pair types classified by a Cartesian lens `σ`. -/
@[simp]
theorem sigma_beta_fst.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (hσ : σ.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (a : u.B.obj A) (b : u.B.obj (B a)) :
    sigmaFst σ A B (sigmaPair σ hσ A B a b) = a := by
  dsimp [sigmaFst, sigmaPair]
  change (σ.onDir (⟨A, B⟩ : CompPos u u)
    ((hσ.onDirEquiv (⟨A, B⟩ : CompPos u u)).symm ⟨a, b⟩)).1 = a
  rw [hσ.onDir_onDirEquiv_symm (⟨A, B⟩ : CompPos u u) ⟨a, b⟩]

/-- Heterogeneous second `β`-computation rule for dependent pair types classified by `σ`. -/
theorem sigma_beta_snd_heq.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (hσ : σ.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (a : u.B.obj A) (b : u.B.obj (B a)) :
    HEq (sigmaSnd σ A B (sigmaPair σ hσ A B a b)) b := by
  dsimp [sigmaSnd, sigmaPair]
  change HEq (σ.onDir (⟨A, B⟩ : CompPos u u)
    ((hσ.onDirEquiv (⟨A, B⟩ : CompPos u u)).symm ⟨a, b⟩)).2 b
  rw [hσ.onDir_onDirEquiv_symm (⟨A, B⟩ : CompPos u u) ⟨a, b⟩]

/-- Second `β`-computation rule for dependent pair types classified by a Cartesian lens `σ`. -/
theorem sigma_beta_snd.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (hσ : σ.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (a : u.B.obj A) (b : u.B.obj (B a)) :
    sigmaSnd σ A B (sigmaPair σ hσ A B a b) = (sigma_beta_fst σ hσ A B a b).symm ▸ b := by
  apply eq_of_heq
  refine (sigma_beta_snd_heq σ hσ A B a b).trans ?_
  have h : sigmaFst σ A B (sigmaPair σ hσ A B a b) = a := sigma_beta_fst σ hσ A B a b
  have hsub : ∀ {a₁ : u.B.obj A} (ha : a = a₁) (b₀ : u.B.obj (B a)),
      HEq b₀ (ha ▸ b₀) := by
    rintro _ rfl b₀
    rfl
  exact hsub h.symm b

/-- Uniqueness (`η`-law) for dependent pair types classified by a Cartesian lens `σ`. -/
@[simp]
theorem sigma_eta.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (σ : (u ◃ u) ⇆ u)
    (hσ : σ.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (p : u.B.obj (sigmaCode σ A B)) :
    sigmaPair σ hσ A B (sigmaFst σ A B p) (sigmaSnd σ A B p) = p := by
  dsimp [sigmaPair, sigmaFst, sigmaSnd]
  exact hσ.onDirEquiv_symm_onDir (⟨A, B⟩ : CompPos u u) p

end Papers.arxiv_2409_19176

