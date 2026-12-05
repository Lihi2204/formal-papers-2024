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

public import Papers.arxiv_2409_19176.Composition

/-!
# Dirichlet Tensor Product, Charts, and Double Category Squares

This module formalizes the symmetric monoidal Dirichlet (tensor) product `tensorPoly` (`p ⊗ q`) on
groupoid-enriched polynomial functors, the normal duoidal independence comparison lens `indep`
(`p ⊗ q ⇆ p ◃ q`), covariant polynomial charts (`Chart p q`, written `p ↛ q`), the arrow-category
and fiberwise-opposite characterizations of discrete charts, the Cartesian product universal
property of `⊗` on charts together with the first-projection chart `chartCompFst` on `◃`, and
commuting squares (`DoubleSquare`) of lenses and charts in the polynomial double category, all
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.TensorPos`, `Papers.arxiv_2409_19176.TensorPosHom`,
  `Papers.arxiv_2409_19176.tensorPoly`: product position groupoid and Dirichlet product `p ⊗ q`.
* `Papers.arxiv_2409_19176.tensorLens`, `Papers.arxiv_2409_19176.isCartesian_tensorLens`,
  `Papers.arxiv_2409_19176.tensorSymm`, `Papers.arxiv_2409_19176.isCartesian_tensorSymm`,
  `Papers.arxiv_2409_19176.tensorUnitLeft`, `Papers.arxiv_2409_19176.tensorUnitRight`:
  functorial action of `⊗` on lenses and homotopies, braiding, unitors, and Cartesianness.
* `Papers.arxiv_2409_19176.indep`, `Papers.arxiv_2409_19176.isCartesian_indep`,
  `Papers.arxiv_2409_19176.tensorLens_comp_indep`: duoidal independence lens `(p ⊗ q) ⇆ (p ◃ q)`,
  its Cartesianness, and strict naturality with respect to `tensorLens` and `compLens`.
* `Papers.arxiv_2409_19176.Chart`, `Papers.arxiv_2409_19176.chartOfFamilyEquivArrowSq`,
  `Papers.arxiv_2409_19176.chartOverIdEquivLensOpposite`: polynomial charts (`p ↛ q`), arrow
  squares on discrete families, and fiberwise-opposite duality with vertical lenses.
* `Papers.arxiv_2409_19176.chartTensorFst`, `Papers.arxiv_2409_19176.chartTensorSnd`,
  `Papers.arxiv_2409_19176.chartTensorPair`, `Papers.arxiv_2409_19176.chartOfTensorEquivProd`,
  `Papers.arxiv_2409_19176.chartCompFst`: Cartesian product of charts and projection on `◃`.
* `Papers.arxiv_2409_19176.DoubleSquare`, `Papers.arxiv_2409_19176.DoubleSquare.idHoriz`,
  `Papers.arxiv_2409_19176.DoubleSquare.idVert`, `Papers.arxiv_2409_19176.DoubleSquare.hcomp`,
  `Papers.arxiv_2409_19176.DoubleSquare.vcomp`: double category squares, pasting, and homotopy
  invariance (`ofTopHomotopy`, `ofBotHomotopy`, `equivOfHomotopy`).

## Source correspondence

* Section 4.1 (`main.tex`, lines 852–905): `tensorPoly` (lines 856–858), `indep` (line 858),
  `Chart` (lines 860–869), discrete chart characterizations (lines 869–870), `chartTensorPair` and
  `chartCompFst` (lines 871–873), and `DoubleSquare` (lines 875–904).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

universe ℓ ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃ ℓ₄ m₄ κ₄ ℓ₅ m₅ κ₅

/-! ### Dirichlet Tensor Product `tensorPoly` (`p ⊗ q`) -/

/-- Position type of the Dirichlet tensor product `p ⊗ q`, consisting of positions `fst : p.A` and
`snd : q.A`. -/
@[ext]
structure TensorPos.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) : Type (max u₀ u₁) where
  /-- First position in `p.A`. -/
  fst : p.A
  /-- Second position in `q.A`. -/
  snd : q.A

/-- Morphism in the product position groupoid `TensorPos p q` from `x` to `y`. -/
@[ext]
structure TensorPosHom.{u₀, v₀, w₀, u₁, v₁, w₁} {p : Poly.{u₀, v₀, w₀}} {q : Poly.{u₁, v₁, w₁}}
    (x y : TensorPos p q) : Type (max v₀ v₁) where
  /-- Morphism between first positions in `p.A`. -/
  fst : x.fst ⟶ y.fst
  /-- Morphism between second positions in `q.A`. -/
  snd : x.snd ⟶ y.snd

/-- Product groupoid structure on `TensorPos p q`. -/
instance instGroupoidTensorPos.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) :
    Groupoid.{max v₀ v₁} (TensorPos p q) where
  Hom x y := TensorPosHom x y
  id x := { fst := 𝟙 x.fst, snd := 𝟙 x.snd }
  comp u v := { fst := u.fst ≫ v.fst, snd := u.snd ≫ v.snd }
  inv u := { fst := Groupoid.inv u.fst, snd := Groupoid.inv u.snd }
  id_comp u := by ext <;> simp
  comp_id u := by ext <;> simp
  assoc u v w := by ext <;> simp [Category.assoc]
  inv_comp u := by ext <;> simp
  comp_inv u := by ext <;> simp

namespace TensorPos
variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}

/-- Extensionality for morphisms `x ⟶ y` in `TensorPos p q`. -/
@[ext] theorem hom_ext {x y : TensorPos p q} {u v : x ⟶ y}
    (hf : u.fst = v.fst) (hs : u.snd = v.snd) : u = v := TensorPosHom.ext hf hs

/-- First component of the identity morphism in `TensorPos p q`. -/
@[simp, grind =] theorem id_fst (x : TensorPos p q) : (𝟙 x : x ⟶ x).fst = 𝟙 x.fst := rfl

/-- Second component of the identity morphism in `TensorPos p q`. -/
@[simp, grind =] theorem id_snd (x : TensorPos p q) : (𝟙 x : x ⟶ x).snd = 𝟙 x.snd := rfl

/-- First component of a composite morphism in `TensorPos p q`. -/
@[simp, grind =] theorem comp_fst {x y z : TensorPos p q} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).fst = u.fst ≫ v.fst := rfl

/-- Second component of a composite morphism in `TensorPos p q`. -/
@[simp, grind =] theorem comp_snd {x y z : TensorPos p q} (u : x ⟶ y) (v : y ⟶ z) :
    (u ≫ v).snd = u.snd ≫ v.snd := rfl

/-- First component of `Groupoid.inv u` in `TensorPos p q`. -/
@[simp, grind =] theorem inv_fst {x y : TensorPos p q} (u : x ⟶ y) :
    (Groupoid.inv u).fst = Groupoid.inv u.fst := rfl

/-- Second component of `Groupoid.inv u` in `TensorPos p q`. -/
@[simp, grind =] theorem inv_snd {x y : TensorPos p q} (u : x ⟶ y) :
    (Groupoid.inv u).snd = Groupoid.inv u.snd := rfl
end TensorPos

/-- Dirichlet (tensor) product `p ⊗ q` of groupoid-enriched polynomial functors, with position
groupoid `TensorPos p q` and fiber `p.B.obj x.fst × q.B.obj x.snd` over `x`. -/
@[implicit_reducible]
def tensorPoly.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) :
    Poly.{max u₀ u₁, max v₀ v₁, max w₀ w₁} where
  A := TensorPos p q
  B :=
    { obj := fun x ↦ p.B.obj x.fst × q.B.obj x.snd
      map := fun u ↦ TypeCat.ofHom fun bd ↦ (p.B.map u.fst bd.1, q.B.map u.snd bd.2)
      map_id := fun x ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨b, d⟩
        change (p.B.map (𝟙 x.fst) b, q.B.map (𝟙 x.snd) d) = (b, d); simp
      map_comp := fun u v ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨b, d⟩
        change (p.B.map (u.fst ≫ v.fst) b, q.B.map (u.snd ≫ v.snd) d) =
          (p.B.map v.fst (p.B.map u.fst b), q.B.map v.snd (q.B.map u.snd d)); simp }

/-- Scoped Dirichlet tensor product notation `p ⊗ q` for `tensorPoly p q`. -/
scoped infixl:72 " ⊗ " => tensorPoly

section TensorAPI
variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})

/-- Position groupoid of `p ⊗ q`. -/
@[simp, grind =] theorem tensorPoly_A : (p ⊗ q).A = TensorPos p q := rfl

/-- Fiber of `p ⊗ q` at position `x`. -/
@[grind =] theorem tensorPoly_B_obj (x : TensorPos p q) :
    (p ⊗ q).B.obj x = (p.B.obj x.fst × q.B.obj x.snd) := rfl

/-- Fiber transport map of `p ⊗ q` along `u : x ⟶ y`. -/
@[simp, grind =] theorem tensorPoly_B_map_apply {x y : TensorPos p q} (u : x ⟶ y)
    (bd : p.B.obj x.fst × q.B.obj x.snd) :
    (p ⊗ q).B.map u bd = (p.B.map u.fst bd.1, q.B.map u.snd bd.2) := rfl
end TensorAPI

/-! ### Horizontal Functoriality, Symmetry, Unitors, and `indep` -/

section TensorLens
variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
  {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}

/-- Horizontal action of `⊗` on dependent lenses: given `f : p ⇆ q` and `g : r ⇆ s`, constructs
`tensorLens f g : (p ⊗ r) ⇆ (q ⊗ s)`. -/
def tensorLens (f : p ⇆ q) (g : r ⇆ s) : (p ⊗ r) ⇆ (q ⊗ s) where
  onPos :=
    { obj := fun x ↦ ⟨f.onPos.obj x.fst, g.onPos.obj x.snd⟩
      map := fun u ↦ { fst := f.onPos.map u.fst, snd := g.onPos.map u.snd }
      map_id := fun _ ↦ TensorPosHom.ext (by simp) (by simp)
      map_comp := fun _ _ ↦ TensorPosHom.ext (by simp) (by simp) }
  onDir x bd := (f.onDir x.fst bd.1, g.onDir x.snd bd.2)
  onDir_natural u bd := by
    change (p.B.map u.fst (f.onDir _ bd.1), r.B.map u.snd (g.onDir _ bd.2)) =
      (f.onDir _ (q.B.map (f.onPos.map u.fst) bd.1),
        g.onDir _ (s.B.map (g.onPos.map u.snd) bd.2))
    rw [f.onDir_natural, g.onDir_natural]

/-- Object action of `(tensorLens f g).onPos`. -/
@[simp, grind =] theorem tensorLens_onPos_obj (f : p ⇆ q) (g : r ⇆ s) (x : TensorPos p r) :
    (tensorLens f g).onPos.obj x = ⟨f.onPos.obj x.fst, g.onPos.obj x.snd⟩ := rfl

/-- First morphism component of `(tensorLens f g).onPos.map u`. -/
@[simp, grind =] theorem tensorLens_onPos_map_fst (f : p ⇆ q) (g : r ⇆ s) {x y : TensorPos p r}
    (u : x ⟶ y) : ((tensorLens f g).onPos.map u).fst = f.onPos.map u.fst := rfl

/-- Second morphism component of `(tensorLens f g).onPos.map u`. -/
@[simp, grind =] theorem tensorLens_onPos_map_snd (f : p ⇆ q) (g : r ⇆ s) {x y : TensorPos p r}
    (u : x ⟶ y) : ((tensorLens f g).onPos.map u).snd = g.onPos.map u.snd := rfl

/-- Backward direction map of `tensorLens f g`. -/
@[simp, grind =] theorem tensorLens_onDir (f : p ⇆ q) (g : r ⇆ s) (x : TensorPos p r)
    (bd : q.B.obj (f.onPos.obj x.fst) × s.B.obj (g.onPos.obj x.snd)) :
    (tensorLens f g).onDir x bd = (f.onDir x.fst bd.1, g.onDir x.snd bd.2) := rfl

/-- 2-functoriality of `tensorLens` on `LensHomotopy`. -/
def tensorLensHomotopy {f₁ f₂ : p ⇆ q} {g₁ g₂ : r ⇆ s}
    (e₁ : LensHomotopy f₁ f₂) (e₂ : LensHomotopy g₁ g₂) :
    LensHomotopy (tensorLens f₁ g₁) (tensorLens f₂ g₂) where
  onPosHom :=
    { app := fun x ↦ { fst := e₁.onPosHom.app x.fst, snd := e₂.onPosHom.app x.snd }
      naturality := fun _ _ u ↦
        TensorPosHom.ext (e₁.onPosHom.naturality u.fst) (e₂.onPosHom.naturality u.snd) }
  onDir_eq x bd := Prod.ext (e₁.onDir_eq x.fst bd.1) (e₂.onDir_eq x.snd bd.2)

/-- `tensorLens` preserves Cartesian lenses. -/
theorem isCartesian_tensorLens {f : p ⇆ q} {g : r ⇆ s}
    (hf : f.IsCartesian) (hg : g.IsCartesian) : (tensorLens f g).IsCartesian := by
  rw [Lens.isCartesian_iff] at hf hg ⊢
  refine fun x ↦ ⟨fun _ _ h ↦
    Prod.ext ((hf x.fst).1 (congrArg Prod.fst h)) ((hg x.snd).1 (congrArg Prod.snd h)),
    fun bd ↦ ?_⟩
  obtain ⟨b', hb'⟩ := (hf x.fst).2 bd.1
  obtain ⟨d', hd'⟩ := (hg x.snd).2 bd.2
  exact ⟨(b', d'), Prod.ext hb' hd'⟩

end TensorLens

/-- `tensorLens` preserves identity lenses strictly. -/
@[simp, grind =] theorem tensorLens_id (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) :
    tensorLens (Lens.id p) (Lens.id r) = Lens.id (p ⊗ r) := rfl

/-- `tensorLens` preserves lens composition strictly. -/
@[simp, grind =] theorem tensorLens_comp
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}} {t : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} {w : Poly.{ℓ₅, m₅, κ₅}}
    (f₁ : p ⇆ q) (f₂ : q ⇆ t) (g₁ : r ⇆ s) (g₂ : s ⇆ w) :
    (tensorLens f₁ g₁).comp (tensorLens f₂ g₂) = tensorLens (f₁.comp f₂) (g₁.comp g₂) := rfl

section TensorSymm
variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})

/-- Symmetry braiding `(p ⊗ q) ⇆ (q ⊗ p)` for the Dirichlet tensor product. -/
def tensorSymm : (p ⊗ q) ⇆ (q ⊗ p) :=
  { onPos := { obj := fun x ↦ ⟨x.snd, x.fst⟩, map := fun u ↦ { fst := u.snd, snd := u.fst } }
    onDir := fun _ bd ↦ (bd.2, bd.1), onDir_natural := fun _ _ ↦ rfl }

/-- Object action of `(tensorSymm p q).onPos`. -/
@[simp, grind =] theorem tensorSymm_onPos_obj (x : TensorPos p q) :
    (tensorSymm p q).onPos.obj x = ⟨x.snd, x.fst⟩ := rfl

/-- First morphism component of `(tensorSymm p q).onPos.map u`. -/
@[simp, grind =] theorem tensorSymm_onPos_map_fst {x y : TensorPos p q} (u : x ⟶ y) :
    ((tensorSymm p q).onPos.map u).fst = u.snd := rfl

/-- Second morphism component of `(tensorSymm p q).onPos.map u`. -/
@[simp, grind =] theorem tensorSymm_onPos_map_snd {x y : TensorPos p q} (u : x ⟶ y) :
    ((tensorSymm p q).onPos.map u).snd = u.fst := rfl

/-- Backward direction map of `tensorSymm p q`. -/
@[simp, grind =] theorem tensorSymm_onDir (x : TensorPos p q) (bd : q.B.obj x.snd × p.B.obj x.fst) :
    (tensorSymm p q).onDir x bd = (bd.2, bd.1) := rfl

/-- The symmetry braiding `tensorSymm` is a strict involution. -/
@[simp, grind =] theorem tensorSymm_comp_tensorSymm :
    (tensorSymm p q).comp (tensorSymm q p) = Lens.id (p ⊗ q) := rfl

/-- The symmetry braiding `tensorSymm p q` is Cartesian. -/
theorem isCartesian_tensorSymm : (tensorSymm p q).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦ ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h), fun ⟨b, d⟩ ↦ ⟨(d, b), rfl⟩⟩
end TensorSymm

/-- Naturality of `tensorSymm` with respect to `tensorLens`. -/
theorem tensorLens_comp_tensorSymm {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} (f : p ⇆ q) (g : r ⇆ s) :
    (tensorLens f g).comp (tensorSymm q s) = (tensorSymm p r).comp (tensorLens g f) := rfl

private theorem hom_eq_of_heq.{u, v} {C : Type u} [Category.{v} C] {a₁ a₂ b₁ b₂ : C}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂) (hm : HEq m₁ m₂) :
    m₁ = eqToHom ha ≫ m₂ ≫ eqToHom hb.symm := by
  cases ha; cases hb; cases eq_of_heq hm; simp

section TensorUnitors
variable (p : Poly.{ℓ₀, m₀, κ₀})

/-- Left unitor lens `(unitPoly ⊗ p) ⇆ p` for the Dirichlet tensor product. -/
def tensorUnitLeft : (unitPoly ⊗ p) ⇆ p :=
  { onPos := { obj := fun x ↦ x.snd, map := fun u ↦ u.snd }
    onDir := fun _ b ↦ (PUnit.unit, b), onDir_natural := fun _ _ ↦ rfl }

/-- Inverse left unitor lens `p ⇆ (unitPoly ⊗ p)` for the Dirichlet tensor product. -/
def tensorUnitLeftInv : p ⇆ (unitPoly ⊗ p) :=
  { onPos := { obj := fun a ↦ ⟨UnitPos.tt, a⟩, map := fun u ↦ { fst := PUnit.unit, snd := u } }
    onDir := fun _ bd ↦ bd.2, onDir_natural := fun _ _ ↦ rfl }

/-- Right-inverse law `(tensorUnitLeftInv p).comp (tensorUnitLeft p) = Lens.id p`. -/
@[simp, grind =] theorem tensorUnitLeftInv_comp_tensorUnitLeft :
    (tensorUnitLeftInv p).comp (tensorUnitLeft p) = Lens.id p := rfl

/-- Left-inverse law `(tensorUnitLeft p).comp (tensorUnitLeftInv p) = Lens.id (unitPoly ⊗ p)`. -/
@[simp, grind =] theorem tensorUnitLeft_comp_tensorUnitLeftInv :
    (tensorUnitLeft p).comp (tensorUnitLeftInv p) = Lens.id (unitPoly ⊗ p) := by
  have hF : ((tensorUnitLeft p).comp (tensorUnitLeftInv p)).onPos =
      (Lens.id (unitPoly ⊗ p)).onPos :=
    CategoryTheory.Functor.ext (fun ⟨⟨⟩, _⟩ ↦ rfl) (fun {x y} _ ↦ by
      rcases x with ⟨⟨⟩, _⟩; rcases y with ⟨⟨⟩, _⟩
      exact hom_eq_of_heq rfl rfl _ _ HEq.rfl)
  refine Lens.ext hF (Function.hfunext rfl fun x₁ _ hx ↦ ?_)
  cases hx; rcases x₁ with ⟨⟨⟩, _⟩
  exact Function.hfunext rfl fun ⟨⟨⟩, _⟩ _ hbd ↦ by cases hbd; rfl

/-- `tensorUnitLeft p` is Cartesian. -/
theorem isCartesian_tensorUnitLeft : (tensorUnitLeft p).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦
    ⟨fun _ _ h ↦ congrArg Prod.snd h, fun ⟨⟨⟩, b⟩ ↦ ⟨b, rfl⟩⟩

/-- `tensorUnitLeftInv p` is Cartesian. -/
theorem isCartesian_tensorUnitLeftInv : (tensorUnitLeftInv p).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦
    ⟨fun ⟨⟨⟩, _⟩ ⟨⟨⟩, _⟩ h ↦ congrArg (Prod.mk PUnit.unit) h, fun b ↦ ⟨(PUnit.unit, b), rfl⟩⟩

/-- Right unitor lens `(p ⊗ unitPoly) ⇆ p` for the Dirichlet tensor product. -/
def tensorUnitRight : (p ⊗ unitPoly) ⇆ p :=
  { onPos := { obj := fun x ↦ x.fst, map := fun u ↦ u.fst }
    onDir := fun _ b ↦ (b, PUnit.unit), onDir_natural := fun _ _ ↦ rfl }

/-- Inverse right unitor lens `p ⇆ (p ⊗ unitPoly)` for the Dirichlet tensor product. -/
def tensorUnitRightInv : p ⇆ (p ⊗ unitPoly) :=
  { onPos := { obj := fun a ↦ ⟨a, UnitPos.tt⟩, map := fun u ↦ { fst := u, snd := PUnit.unit } }
    onDir := fun _ bd ↦ bd.1, onDir_natural := fun _ _ ↦ rfl }

/-- Right-inverse law `(tensorUnitRightInv p).comp (tensorUnitRight p) = Lens.id p`. -/
@[simp, grind =] theorem tensorUnitRightInv_comp_tensorUnitRight :
    (tensorUnitRightInv p).comp (tensorUnitRight p) = Lens.id p := rfl

/-- Left-inverse law `(tensorUnitRight p).comp (tensorUnitRightInv p) = Lens.id (p ⊗ unitPoly)`. -/
@[simp, grind =] theorem tensorUnitRight_comp_tensorUnitRightInv :
    (tensorUnitRight p).comp (tensorUnitRightInv p) = Lens.id (p ⊗ unitPoly) := by
  have hF : ((tensorUnitRight p).comp (tensorUnitRightInv p)).onPos =
      (Lens.id (p ⊗ unitPoly)).onPos :=
    CategoryTheory.Functor.ext (fun ⟨_, ⟨⟩⟩ ↦ rfl) (fun {x y} _ ↦ by
      rcases x with ⟨_, ⟨⟩⟩; rcases y with ⟨_, ⟨⟩⟩
      exact hom_eq_of_heq rfl rfl _ _ HEq.rfl)
  refine Lens.ext hF (Function.hfunext rfl fun x₁ _ hx ↦ ?_)
  cases hx; rcases x₁ with ⟨_, ⟨⟩⟩
  exact Function.hfunext rfl fun ⟨_, ⟨⟩⟩ _ hbd ↦ by cases hbd; rfl

/-- `tensorUnitRight p` is Cartesian. -/
theorem isCartesian_tensorUnitRight : (tensorUnitRight p).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦
    ⟨fun _ _ h ↦ congrArg Prod.fst h, fun ⟨b, ⟨⟩⟩ ↦ ⟨b, rfl⟩⟩

/-- `tensorUnitRightInv p` is Cartesian. -/
theorem isCartesian_tensorUnitRightInv : (tensorUnitRightInv p).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦
    ⟨fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ h ↦ congrArg (fun b ↦ (b, PUnit.unit)) h,
      fun b ↦ ⟨(b, PUnit.unit), rfl⟩⟩
end TensorUnitors

/-- Normal duoidal independence comparison lens `(p ⊗ q) ⇆ (p ◃ q)` exhibiting independent tensor
combination as constant-inner-family substitution. -/
def indep.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) : (p ⊗ q) ⇆ (p ◃ q) where
  onPos :=
    { obj := fun x ↦ ⟨x.fst, fun _ ↦ x.snd⟩
      map := fun u ↦ { fst := u.fst, snd := fun _ ↦ u.snd }
      map_id := fun _ ↦ CompPosHom.ext_of_fst_heq rfl fun _ ↦ heq_of_eq (by simp)
      map_comp := fun _ _ ↦ CompPosHom.ext_of_fst_heq rfl fun _ ↦ heq_of_eq (by simp) }
  onDir _ bd := (bd.1, bd.2)
  onDir_natural _ bd := by rcases bd with ⟨_, _⟩; rfl

section IndepAPI
variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})

/-- Object action of `(indep p q).onPos`. -/
@[simp, grind =] theorem indep_onPos_obj (x : TensorPos p q) :
    (indep p q).onPos.obj x = ⟨x.fst, fun _ ↦ x.snd⟩ := rfl

/-- Outer morphism component of `(indep p q).onPos.map u`. -/
@[simp, grind =] theorem indep_onPos_map_fst {x y : TensorPos p q} (u : x ⟶ y) :
    ((indep p q).onPos.map u).fst = u.fst := rfl

/-- Inner morphism component of `(indep p q).onPos.map u`. -/
@[simp, grind =] theorem indep_onPos_map_snd {x y : TensorPos p q} (u : x ⟶ y)
    (b : p.B.obj x.fst) : ((indep p q).onPos.map u).snd b = u.snd := rfl

/-- Backward direction map of `indep p q`. -/
@[simp, grind =] theorem indep_onDir (x : TensorPos p q) (bd : Σ _ : p.B.obj x.fst, q.B.obj x.snd) :
    (indep p q).onDir x bd = (bd.1, bd.2) := rfl

/-- The independence comparison lens `indep p q` is Cartesian. -/
theorem isCartesian_indep : (indep p q).IsCartesian :=
  (Lens.isCartesian_iff _).mpr fun _ ↦ ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)),
    fun ⟨b, d⟩ ↦ ⟨⟨b, d⟩, rfl⟩⟩
end IndepAPI

/-- Strict naturality of `indep` with respect to `tensorLens` and `compLens`. -/
theorem tensorLens_comp_indep {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} (f : p ⇆ q) (g : r ⇆ s) :
    (tensorLens f g).comp (indep q s) = (indep p r).comp (compLens f g) := by
  have hF : ((tensorLens f g).comp (indep q s)).onPos =
      ((indep p r).comp (compLens f g)).onPos := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {x y} u ↦ ?_)
    have hm : ((tensorLens f g).comp (indep q s)).onPos.map u =
        ((indep p r).comp (compLens f g)).onPos.map u := by
      refine CompPosHom.ext_of_fst_heq rfl fun _ ↦ ?_
      change HEq (g.onPos.map u.snd) (g.onPos.map u.snd ≫ eqToHom rfl)
      exact heq_of_eq (by simp)
    exact hom_eq_of_heq rfl rfl _ _ (heq_of_eq hm)
  refine Lens.ext hF (Function.hfunext rfl fun x₁ _ hx ↦ ?_)
  cases hx
  exact Function.hfunext rfl fun ⟨_, _⟩ _ hbd ↦ by cases hbd; rfl

/-! ### Covariant Polynomial Charts (`Chart p q`, written `p ↛ q`) -/

/-- A chart between groupoid-enriched polynomial functors `p` and `q`, consisting of a forward
functor `onPos : p.A ⥤ q.A` on position groupoids and natural covariant forward direction maps
`onDir : ∀ a, p.B.obj a → q.B.obj (onPos.obj a)`. -/
@[ext]
structure Chart.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) :
    Type (max u₀ v₀ w₀ u₁ v₁ w₁) where
  /-- Forward functor on base groupoids of positions. -/
  onPos : p.A ⥤ q.A
  /-- Covariant forward fiber map on directions over each position `a : p.A`. -/
  onDir : ∀ a : p.A, p.B.obj a → q.B.obj (onPos.obj a)
  /-- Naturality of `onDir` with respect to morphisms in `p.A`. -/
  onDir_natural : ∀ {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) (b : p.B.obj a₁),
    q.B.map (onPos.map u) (onDir a₁ b) = onDir a₂ (p.B.map u b)

/-- Scoped chart arrow notation `p ↛ q` for `Chart p q`. -/
scoped infixr:25 " ↛ " => Chart

namespace Chart

/-- Identity chart on a polynomial functor `p`. -/
def id (p : Poly.{ℓ₀, m₀, κ₀}) : p ↛ p :=
  { onPos := 𝟭 p.A, onDir := fun _ b ↦ b, onDir_natural := fun _ _ ↦ rfl }

/-- Position functor of `Chart.id`. -/
@[simp, grind =] theorem onPos_id (p : Poly.{ℓ₀, m₀, κ₀}) : (Chart.id p).onPos = 𝟭 p.A := rfl

/-- Direction map of `Chart.id`. -/
@[simp, grind =] theorem onDir_id (p : Poly.{ℓ₀, m₀, κ₀}) (a : p.A) (b : p.B.obj a) :
    (Chart.id p).onDir a b = b := rfl

/-- Diagrammatic composition of charts `f : p ↛ q` and `g : q ↛ r`. -/
def comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ↛ q) (g : q ↛ r) : p ↛ r where
  onPos := f.onPos ⋙ g.onPos
  onDir a b := g.onDir (f.onPos.obj a) (f.onDir a b)
  onDir_natural u b := by
    change r.B.map (g.onPos.map (f.onPos.map u)) (g.onDir (f.onPos.obj _) (f.onDir _ b)) =
      g.onDir (f.onPos.obj _) (f.onDir _ (p.B.map u b))
    rw [g.onDir_natural, f.onDir_natural]

/-- Position functor of `Chart.comp`. -/
@[simp, grind =] theorem onPos_comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} (f : p ↛ q) (g : q ↛ r) : (f.comp g).onPos = f.onPos ⋙ g.onPos := rfl

/-- Direction map of `Chart.comp`. -/
@[simp, grind =] theorem onDir_comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} (f : p ↛ q) (g : q ↛ r) (a : p.A) (b : p.B.obj a) :
    (f.comp g).onDir a b = g.onDir (f.onPos.obj a) (f.onDir a b) := rfl

/-- Left identity law for `Chart.comp`. -/
@[simp, grind =] theorem id_comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ↛ q) :
    (Chart.id p).comp f = f := rfl

/-- Right identity law for `Chart.comp`. -/
@[simp, grind =] theorem comp_id {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ↛ q) :
    f.comp (Chart.id q) = f := rfl

/-- Associativity of `Chart.comp`. -/
@[simp, grind =] theorem comp_assoc {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} (f : p ↛ q) (g : q ↛ r) (h : r ↛ s) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

/-- Construct a chart between discrete families `Poly.ofFamily A B` and `Poly.ofFamily C D` from a
base map `f : A → C` and covariant fiber maps `g : ∀ a, B a → D (f a)`. -/
def ofFamilyMk {A : Type ℓ₀} {B : A → Type κ₀} {C : Type ℓ₁} {D : C → Type κ₁}
    (f : A → C) (g : ∀ a : A, B a → D (f a)) : Poly.ofFamily A B ↛ Poly.ofFamily C D where
  onPos :=
    { obj a := ⟨f a.as⟩
      map h := ⟨congrArg f h.down⟩
      map_id _ := rfl
      map_comp _ _ := PLift.ext (Subsingleton.elim _ _) }
  onDir a b := g a.as b
  onDir_natural {a₁ a₂} u b := by
    have hn : ∀ (x₁ x₂ : A) (e : x₁ = x₂) (z : B x₁),
        ((congrArg f e) ▸ g x₁ z : D (f x₂)) = g x₂ (e ▸ z) := by rintro _ _ rfl _; rfl
    exact hn a₁.as a₂.as u.down b

end Chart

/-- Equivalence between charts `Poly.ofFamily A B ↛ Poly.ofFamily C D` and dependent pairs
`Σ f : A → C, ∀ a : A, B a → D (f a)`. -/
def chartOfFamilyEquivSigma {A : Type ℓ₀} {B : A → Type κ₀} {C : Type ℓ₁} {D : C → Type κ₁} :
    (Poly.ofFamily A B ↛ Poly.ofFamily C D) ≃ (Σ f : A → C, ∀ a : A, B a → D (f a)) where
  toFun c := ⟨fun a ↦ (c.onPos.obj ⟨a⟩).as, fun a b ↦ c.onDir ⟨a⟩ b⟩
  invFun fg := Chart.ofFamilyMk fg.1 fg.2
  left_inv := fun ⟨onPos, onDir, _⟩ ↦ by
    have hF : (Chart.ofFamilyMk (B := B) (D := D)
        (fun a ↦ (onPos.obj ⟨a⟩).as) (fun a b ↦ onDir ⟨a⟩ b)).onPos = onPos :=
      CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) fun _ _ _ ↦ PLift.ext (Subsingleton.elim _ _)
    refine Chart.ext hF (Function.hfunext rfl fun ⟨_⟩ _ ha ↦ ?_)
    cases ha
    exact Function.hfunext rfl fun _ _ hb ↦ by cases hb; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Equivalence between charts `Poly.ofFamily A B ↛ Poly.ofFamily C D` and commutative squares
`(f₀ : A → C, f₁ : (Σ a, B a) → (Σ c, D c))` with `∀ x, (f₁ x).1 = f₀ x.1` over representative
projection maps in the arrow category of types. -/
def chartOfFamilyEquivArrowSq {A : Type ℓ₀} {B : A → Type κ₀} {C : Type ℓ₁} {D : C → Type κ₁} :
    (Poly.ofFamily A B ↛ Poly.ofFamily C D) ≃
      { sq : (A → C) × ((Σ a : A, B a) → Σ c : C, D c) // ∀ x, (sq.2 x).1 = sq.1 x.1 } :=
  chartOfFamilyEquivSigma.trans
    { toFun := fun ⟨f₀, g⟩ ↦ ⟨(f₀, fun ⟨a, b⟩ ↦ ⟨f₀ a, g a b⟩), fun ⟨_, _⟩ ↦ rfl⟩
      invFun := fun ⟨⟨f₀, f₁⟩, hcomm⟩ ↦
        ⟨f₀, fun a b ↦ cast (congrArg D (hcomm ⟨a, b⟩)) (f₁ ⟨a, b⟩).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨f₀, f₁⟩, hcomm⟩ ↦ by
        refine Subtype.ext (Prod.ext rfl (funext fun ⟨a, b⟩ ↦ ?_))
        have hpair : ∀ (y : Σ c : C, D c) (h : y.1 = f₀ a),
            (⟨f₀ a, cast (congrArg D h) y.2⟩ : Σ c : C, D c) = y := by
          intro ⟨c, d⟩ h; dsimp at h; subst h; rfl
        exact hpair (f₁ ⟨a, b⟩) (hcomm ⟨a, b⟩) }

/-- Base map extracted by `chartOfFamilyEquivArrowSq`. -/
@[simp, grind =] theorem chartOfFamilyEquivArrowSq_coe_fst {A : Type ℓ₀} {B : A → Type κ₀}
    {C : Type ℓ₁} {D : C → Type κ₁} (c : Poly.ofFamily A B ↛ Poly.ofFamily C D) (a : A) :
    (chartOfFamilyEquivArrowSq c).1.1 a = (c.onPos.obj ⟨a⟩).as := rfl

/-- Total-space map extracted by `chartOfFamilyEquivArrowSq`. -/
@[simp, grind =] theorem chartOfFamilyEquivArrowSq_coe_snd {A : Type ℓ₀} {B : A → Type κ₀}
    {C : Type ℓ₁} {D : C → Type κ₁} (c : Poly.ofFamily A B ↛ Poly.ofFamily C D)
    (a : A) (b : B a) :
    (chartOfFamilyEquivArrowSq c).1.2 ⟨a, b⟩ = ⟨(c.onPos.obj ⟨a⟩).as, c.onDir ⟨a⟩ b⟩ := rfl

private theorem id_transport_natural {A : Type ℓ} {B : A → Type κ₀} {B' : A → Type κ₁}
    (φ : ∀ a : A, B a → B' a) {x₁ x₂ : A} (e : x₁ = x₂) (z : B x₁) :
    (e ▸ φ x₁ z : B' x₂) = φ x₂ (e ▸ z) := by subst e; rfl

/-- Equivalence between vertical charts `Poly.ofFamily A B ↛ Poly.ofFamily A B'` over `𝟭 _` and
fiberwise maps `∀ a : A, B a → B' a`. -/
def verticalChartEquivPi {A : Type ℓ} {B : A → Type κ₀} {B' : A → Type κ₁} :
    { f : Poly.ofFamily A B ↛ Poly.ofFamily A B' // f.onPos = 𝟭 _ } ≃ (∀ a : A, B a → B' a) where
  toFun f a b :=
    cast (congrArg (fun F ↦ (Poly.ofFamily A B').B.obj (F.obj ⟨a⟩)) f.2) (f.1.onDir ⟨a⟩ b)
  invFun φ := ⟨{ onPos := 𝟭 _, onDir := fun a b ↦ φ a.as b
                 onDir_natural := fun u b ↦ by exact id_transport_natural φ u.down b }, rfl⟩
  left_inv := by
    rintro ⟨⟨_, _, _⟩, hf⟩; dsimp at hf; subst hf
    exact Subtype.ext (Chart.ext rfl (heq_of_eq (funext fun ⟨_⟩ ↦ funext fun _ ↦ rfl)))
  right_inv _ := rfl

/-- Equivalence between vertical lenses `Poly.ofFamily A B' ⇆ Poly.ofFamily A B` over `𝟭 _` and
fiberwise maps `∀ a : A, B a → B' a`. -/
def verticalLensEquivPi {A : Type ℓ} {B : A → Type κ₀} {B' : A → Type κ₁} :
    { g : Poly.ofFamily A B' ⇆ Poly.ofFamily A B // g.onPos = 𝟭 _ } ≃ (∀ a : A, B a → B' a) where
  toFun g a b :=
    g.1.onDir ⟨a⟩ (cast (congrArg (fun F ↦ (Poly.ofFamily A B).B.obj (F.obj ⟨a⟩)) g.2).symm b)
  invFun φ := ⟨{ onPos := 𝟭 _, onDir := fun a b ↦ φ a.as b
                 onDir_natural := fun u b ↦ by exact id_transport_natural φ u.down b }, rfl⟩
  left_inv := by
    rintro ⟨⟨_, _, _⟩, hg⟩; dsimp at hg; subst hg
    exact Subtype.ext (Lens.ext rfl (heq_of_eq (funext fun ⟨_⟩ ↦ funext fun _ ↦ rfl)))
  right_inv _ := rfl

/-- Fiberwise-opposite duality over a fixed discrete base `A`: vertical charts
`Poly.ofFamily A B ↛ Poly.ofFamily A B'` over `𝟭 _` correspond bijectively to vertical lenses
`Poly.ofFamily A B' ⇆ Poly.ofFamily A B` in the opposite direction over `𝟭 _`. -/
def chartOverIdEquivLensOpposite {A : Type ℓ} {B : A → Type κ₀} {B' : A → Type κ₁} :
    { f : Poly.ofFamily A B ↛ Poly.ofFamily A B' // f.onPos = 𝟭 _ } ≃
      { g : Poly.ofFamily A B' ⇆ Poly.ofFamily A B // g.onPos = 𝟭 _ } :=
  verticalChartEquivPi.trans verticalLensEquivPi.symm

/-! ### Cartesian Product Structure of `⊗` on Charts and First Projection on `◃` -/

section ChartProduct
variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})

/-- First-projection chart `π₁ : (p ⊗ q) ↛ p` for the Dirichlet tensor product. -/
def chartTensorFst : (p ⊗ q) ↛ p :=
  { onPos := { obj := fun x ↦ x.fst, map := fun u ↦ u.fst }
    onDir := fun _ bd ↦ bd.1, onDir_natural := fun _ _ ↦ rfl }

/-- Object action of `(chartTensorFst p q).onPos`. -/
@[simp, grind =] theorem chartTensorFst_onPos_obj (x : TensorPos p q) :
    (chartTensorFst p q).onPos.obj x = x.fst := rfl

/-- Morphism action of `(chartTensorFst p q).onPos`. -/
@[simp, grind =] theorem chartTensorFst_onPos_map {x y : TensorPos p q} (u : x ⟶ y) :
    (chartTensorFst p q).onPos.map u = u.fst := rfl

/-- Direction map of `chartTensorFst p q`. -/
@[simp, grind =] theorem chartTensorFst_onDir (x : TensorPos p q)
    (bd : p.B.obj x.fst × q.B.obj x.snd) : (chartTensorFst p q).onDir x bd = bd.1 := rfl

/-- Second-projection chart `π₂ : (p ⊗ q) ↛ q` for the Dirichlet tensor product. -/
def chartTensorSnd : (p ⊗ q) ↛ q :=
  { onPos := { obj := fun x ↦ x.snd, map := fun u ↦ u.snd }
    onDir := fun _ bd ↦ bd.2, onDir_natural := fun _ _ ↦ rfl }

/-- Object action of `(chartTensorSnd p q).onPos`. -/
@[simp, grind =] theorem chartTensorSnd_onPos_obj (x : TensorPos p q) :
    (chartTensorSnd p q).onPos.obj x = x.snd := rfl

/-- Morphism action of `(chartTensorSnd p q).onPos`. -/
@[simp, grind =] theorem chartTensorSnd_onPos_map {x y : TensorPos p q} (u : x ⟶ y) :
    (chartTensorSnd p q).onPos.map u = u.snd := rfl

/-- Direction map of `chartTensorSnd p q`. -/
@[simp, grind =] theorem chartTensorSnd_onDir (x : TensorPos p q)
    (bd : p.B.obj x.fst × q.B.obj x.snd) : (chartTensorSnd p q).onDir x bd = bd.2 := rfl
end ChartProduct

section ChartPairing
variable {r : Poly.{ℓ₂, m₂, κ₂}} {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}

/-- Universal pairing of charts `f : r ↛ p` and `g : r ↛ q` into `p ⊗ q`. -/
def chartTensorPair (f : r ↛ p) (g : r ↛ q) : r ↛ (p ⊗ q) where
  onPos :=
    { obj := fun a ↦ ⟨f.onPos.obj a, g.onPos.obj a⟩
      map := fun u ↦ { fst := f.onPos.map u, snd := g.onPos.map u }
      map_id := fun _ ↦ TensorPosHom.ext (by simp) (by simp)
      map_comp := fun _ _ ↦ TensorPosHom.ext (by simp) (by simp) }
  onDir a b := (f.onDir a b, g.onDir a b)
  onDir_natural u b := by
    change (p.B.map (f.onPos.map u) (f.onDir _ b), q.B.map (g.onPos.map u) (g.onDir _ b)) =
      (f.onDir _ (r.B.map u b), g.onDir _ (r.B.map u b))
    rw [f.onDir_natural, g.onDir_natural]

/-- Object action of `(chartTensorPair f g).onPos`. -/
@[simp, grind =] theorem chartTensorPair_onPos_obj (f : r ↛ p) (g : r ↛ q) (a : r.A) :
    (chartTensorPair f g).onPos.obj a = ⟨f.onPos.obj a, g.onPos.obj a⟩ := rfl

/-- First morphism component of `(chartTensorPair f g).onPos.map u`. -/
@[simp, grind =] theorem chartTensorPair_onPos_map_fst (f : r ↛ p) (g : r ↛ q)
    {a₁ a₂ : r.A} (u : a₁ ⟶ a₂) : ((chartTensorPair f g).onPos.map u).fst = f.onPos.map u := rfl

/-- Second morphism component of `(chartTensorPair f g).onPos.map u`. -/
@[simp, grind =] theorem chartTensorPair_onPos_map_snd (f : r ↛ p) (g : r ↛ q)
    {a₁ a₂ : r.A} (u : a₁ ⟶ a₂) : ((chartTensorPair f g).onPos.map u).snd = g.onPos.map u := rfl

/-- Direction map of `chartTensorPair f g`. -/
@[simp, grind =] theorem chartTensorPair_onDir (f : r ↛ p) (g : r ↛ q) (a : r.A) (b : r.B.obj a) :
    (chartTensorPair f g).onDir a b = (f.onDir a b, g.onDir a b) := rfl

/-- First `β`-projection law `(chartTensorPair f g).comp (chartTensorFst p q) = f`. -/
@[simp, grind =] theorem chartTensorPair_fst (f : r ↛ p) (g : r ↛ q) :
    (chartTensorPair f g).comp (chartTensorFst p q) = f := rfl

/-- Second `β`-projection law `(chartTensorPair f g).comp (chartTensorSnd p q) = g`. -/
@[simp, grind =] theorem chartTensorPair_snd (f : r ↛ p) (g : r ↛ q) :
    (chartTensorPair f g).comp (chartTensorSnd p q) = g := rfl

/-- Uniqueness (`η`-law) for chart pairing into `p ⊗ q`. -/
theorem chartTensorPair_eta (h : r ↛ (p ⊗ q)) :
    chartTensorPair (h.comp (chartTensorFst p q)) (h.comp (chartTensorSnd p q)) = h := rfl
end ChartPairing

/-- Binary Cartesian product universal property of `⊗` on charts:
`(r ↛ (p ⊗ q)) ≃ (r ↛ p) × (r ↛ q)`. -/
def chartOfTensorEquivProd (r : Poly.{ℓ₂, m₂, κ₂}) (p : Poly.{ℓ₀, m₀, κ₀})
    (q : Poly.{ℓ₁, m₁, κ₁}) : (r ↛ (p ⊗ q)) ≃ (r ↛ p) × (r ↛ q) :=
  { toFun := fun h ↦ (h.comp (chartTensorFst p q), h.comp (chartTensorSnd p q))
    invFun := fun fg ↦ chartTensorPair fg.1 fg.2
    left_inv := chartTensorPair_eta
    right_inv := fun fg ↦ Prod.ext (chartTensorPair_fst fg.1 fg.2) (chartTensorPair_snd fg.1 fg.2) }

/-- Functorial action of `⊗` on charts `f : p ↛ q` and `g : r ↛ s`. -/
def chartTensor {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}} (f : p ↛ q) (g : r ↛ s) :
    (p ⊗ r) ↛ (q ⊗ s) :=
  chartTensorPair ((chartTensorFst p r).comp f) ((chartTensorSnd p r).comp g)

/-- Canonical terminal chart `p ↛ unitPoly`. -/
def chartTerminal (p : Poly.{ℓ₀, m₀, κ₀}) : p ↛ unitPoly :=
  { onPos := { obj := fun _ ↦ UnitPos.tt, map := fun _ ↦ PUnit.unit }
    onDir := fun _ _ ↦ PUnit.unit, onDir_natural := fun _ _ ↦ rfl }

/-- `unitPoly` is terminal in the category of polynomial functors and charts. -/
instance instUniqueChartUnitPoly (p : Poly.{ℓ₀, m₀, κ₀}) : Unique (p ↛ unitPoly) where
  default := chartTerminal p
  uniq f := by
    have hobj : ∀ a : p.A, f.onPos.obj a = UnitPos.tt := fun a ↦ by
      cases (f.onPos.obj a : UnitPos); rfl
    have hF : f.onPos = (chartTerminal p).onPos := CategoryTheory.Functor.ext hobj fun _ _ _ ↦ rfl
    refine Chart.ext hF (Function.hfunext rfl fun a₁ _ ha ↦ ?_)
    cases ha; refine Function.hfunext rfl fun b₁ _ hb ↦ ?_; cases hb
    exact heq_of_eq (by cases (f.onDir a₁ b₁ : PUnit); rfl)

/-- First-projection chart `π₁ : (p ◃ q) ↛ p` projecting both outer positions and outer
directions of the substitution product `p ◃ q`. -/
def chartCompFst.{u₀, v₀, w₀, u₁, v₁, w₁}
    (p : Poly.{u₀, v₀, w₀}) (q : Poly.{u₁, v₁, w₁}) : (p ◃ q) ↛ p :=
  { onPos := { obj := fun x ↦ x.fst, map := fun u ↦ u.fst }
    onDir := fun _ bd ↦ bd.1, onDir_natural := fun _ ⟨_, _⟩ ↦ rfl }

section ChartCompFstAPI
variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})

/-- Object action of `(chartCompFst p q).onPos`. -/
@[simp, grind =] theorem chartCompFst_onPos_obj (x : CompPos p q) :
    (chartCompFst p q).onPos.obj x = x.fst := rfl

/-- Morphism action of `(chartCompFst p q).onPos`. -/
@[simp, grind =] theorem chartCompFst_onPos_map {x y : CompPos p q} (u : x ⟶ y) :
    (chartCompFst p q).onPos.map u = u.fst := rfl

/-- Direction map of `chartCompFst p q`. -/
@[simp, grind =] theorem chartCompFst_onDir (x : CompPos p q)
    (bd : Σ b : p.B.obj x.fst, q.B.obj (x.snd b)) : (chartCompFst p q).onDir x bd = bd.1 := rfl

/-- Compatibility of `indep` with `chartCompFst` and `chartTensorFst` on position functors. -/
@[simp, grind =] theorem indep_onPos_comp_chartCompFst :
    (indep p q).onPos ⋙ (chartCompFst p q).onPos = (chartTensorFst p q).onPos := rfl
end ChartCompFstAPI

/-! ### Double Category Squares (`DoubleSquare`) -/

/-- A commuting square in the polynomial double category with horizontal lenses `φ : p ⇆ q` (top)
and `φ' : p' ⇆ q'` (bottom) and vertical charts `f : p ↛ p'` (left) and `g : q ↛ q'` (right),
consisting of a natural transformation `posHom : φ.onPos ⋙ g.onPos ⟶ f.onPos ⋙ φ'.onPos` on
position groupoids together with direction coherence matching the two compatibility diagrams of a
lens-chart square. -/
@[ext]
structure DoubleSquare.{u₀, v₀, w₀, u₁, v₁, w₁, u₂, v₂, w₂, u₃, v₃, w₃}
    {p : Poly.{u₀, v₀, w₀}} {q : Poly.{u₁, v₁, w₁}}
    {p' : Poly.{u₂, v₂, w₂}} {q' : Poly.{u₃, v₃, w₃}}
    (φ : p ⇆ q) (φ' : p' ⇆ q') (f : p ↛ p') (g : q ↛ q') where
  /-- Natural transformation witnessing commutation of the square of position functors. -/
  posHom : φ.onPos ⋙ g.onPos ⟶ f.onPos ⋙ φ'.onPos
  /-- Coherence between backward lens direction maps and forward chart direction maps along
  `posHom`. -/
  dir_eq : ∀ (a : p.A) (d : q.B.obj (φ.onPos.obj a)),
    f.onDir a (φ.onDir a d) =
      φ'.onDir (f.onPos.obj a) (q'.B.map (posHom.app a) (g.onDir (φ.onPos.obj a) d))

namespace DoubleSquare

/-- Extensionality of `DoubleSquare` by pointwise equality of component morphisms in `q'.A`. -/
theorem ext_app {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {p' : Poly.{ℓ₂, m₂, κ₂}} {q' : Poly.{ℓ₃, m₃, κ₃}}
    {φ : p ⇆ q} {φ' : p' ⇆ q'} {f : p ↛ p'} {g : q ↛ q'} {sq₁ sq₂ : DoubleSquare φ φ' f g}
    (h : ∀ a : p.A, sq₁.posHom.app a = sq₂.posHom.app a) : sq₁ = sq₂ := by ext a; exact h a

/-- Horizontal identity double square along a vertical chart `f : p ↛ p'`. -/
def idHoriz {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₂, m₂, κ₂}} (f : p ↛ p') :
    DoubleSquare (Lens.id p) (Lens.id p') f f where
  posHom := 𝟙 f.onPos
  dir_eq a d := by change f.onDir a d = p'.B.map (𝟙 (f.onPos.obj a)) (f.onDir a d); simp

/-- Component of `DoubleSquare.idHoriz` at `a`. -/
@[simp, grind =] theorem idHoriz_posHom_app {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₂, m₂, κ₂}}
    (f : p ↛ p') (a : p.A) : (idHoriz f).posHom.app a = 𝟙 (f.onPos.obj a) := rfl

/-- Vertical identity double square along a horizontal `LensHomotopy φ φ'`. -/
def idVert {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {φ φ' : p ⇆ q}
    (e : LensHomotopy φ φ') : DoubleSquare φ φ' (Chart.id p) (Chart.id q) :=
  { posHom := e.onPosHom, dir_eq := e.onDir_eq }

/-- Component of `DoubleSquare.idVert` at `a`. -/
@[simp, grind =] theorem idVert_posHom_app {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {φ φ' : p ⇆ q} (e : LensHomotopy φ φ') (a : p.A) :
    (idVert e).posHom.app a = e.onPosHom.app a := rfl

/-- Extract a `LensHomotopy φ φ'` from a vertical-identity `DoubleSquare`. -/
def toLensHomotopy {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {φ φ' : p ⇆ q}
    (sq : DoubleSquare φ φ' (Chart.id p) (Chart.id q)) : LensHomotopy φ φ' :=
  { onPosHom := sq.posHom, onDir_eq := sq.dir_eq }

/-- Equivalence identifying vertical-identity double squares with `LensHomotopy`. -/
def idVertEquivLensHomotopy {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (φ φ' : p ⇆ q) :
    DoubleSquare φ φ' (Chart.id p) (Chart.id q) ≃ LensHomotopy φ φ' :=
  { toFun := toLensHomotopy, invFun := idVert, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Canonical double square witnessing compatibility of `indep p q` with `chartTensorFst p q` and
`chartCompFst p q`. -/
def indepFst (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    DoubleSquare (indep p q) (Lens.id p) (chartTensorFst p q) (chartCompFst p q) where
  posHom := 𝟙 (chartTensorFst p q).onPos
  dir_eq x bd := by change bd.1 = p.B.map (𝟙 x.fst) bd.1; simp

section Pasting
variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₄, m₄, κ₄}}
  {p' : Poly.{ℓ₂, m₂, κ₂}} {q' : Poly.{ℓ₃, m₃, κ₃}} {r' : Poly.{ℓ₅, m₅, κ₅}}

/-- Horizontal pasting of two double squares sharing an intermediate vertical chart `g : q ↛ q'`. -/
def hcomp {φ₁ : p ⇆ q} {φ₁' : p' ⇆ q'} {φ₂ : q ⇆ r} {φ₂' : q' ⇆ r'}
    {f : p ↛ p'} {g : q ↛ q'} {h : r ↛ r'}
    (sq₁ : DoubleSquare φ₁ φ₁' f g) (sq₂ : DoubleSquare φ₂ φ₂' g h) :
    DoubleSquare (φ₁.comp φ₂) (φ₁'.comp φ₂') f h where
  posHom := Functor.whiskerLeft φ₁.onPos sq₂.posHom ≫ Functor.whiskerRight sq₁.posHom φ₂'.onPos
  dir_eq a d := by
    let d' : r.B.obj (φ₂.onPos.obj (φ₁.onPos.obj a)) := d
    let u₁ : g.onPos.obj (φ₁.onPos.obj a) ⟶ φ₁'.onPos.obj (f.onPos.obj a) := sq₁.posHom.app a
    let u₂ : h.onPos.obj (φ₂.onPos.obj (φ₁.onPos.obj a)) ⟶
        φ₂'.onPos.obj (g.onPos.obj (φ₁.onPos.obj a)) := sq₂.posHom.app (φ₁.onPos.obj a)
    change f.onDir a (φ₁.onDir a (φ₂.onDir (φ₁.onPos.obj a) d')) =
      φ₁'.onDir (f.onPos.obj a) (φ₂'.onDir (φ₁'.onPos.obj (f.onPos.obj a))
        (r'.B.map (u₂ ≫ φ₂'.onPos.map u₁) (h.onDir (φ₂.onPos.obj (φ₁.onPos.obj a)) d')))
    rw [sq₁.dir_eq a (φ₂.onDir (φ₁.onPos.obj a) d'), sq₂.dir_eq (φ₁.onPos.obj a) d']
    change φ₁'.onDir (f.onPos.obj a)
        (q'.B.map u₁ (φ₂'.onDir (g.onPos.obj (φ₁.onPos.obj a))
          (r'.B.map u₂ (h.onDir (φ₂.onPos.obj (φ₁.onPos.obj a)) d')))) = _
    rw [φ₂'.onDir_natural u₁, r'.B.map_comp, types_comp_apply]

/-- Component of `DoubleSquare.hcomp` at `a`. -/
@[simp, grind =] theorem hcomp_posHom_app {φ₁ : p ⇆ q} {φ₁' : p' ⇆ q'} {φ₂ : q ⇆ r} {φ₂' : q' ⇆ r'}
    {f : p ↛ p'} {g : q ↛ q'} {h : r ↛ r'}
    (sq₁ : DoubleSquare φ₁ φ₁' f g) (sq₂ : DoubleSquare φ₂ φ₂' g h) (a : p.A) :
    (sq₁.hcomp sq₂).posHom.app a =
      sq₂.posHom.app (φ₁.onPos.obj a) ≫ φ₂'.onPos.map (sq₁.posHom.app a) := rfl

/-- Vertical pasting of two double squares sharing an intermediate horizontal lens `φ'`. -/
def vcomp {φ : p ⇆ q} {φ' : p' ⇆ q'} {φ'' : r ⇆ r'}
    {f₁ : p ↛ p'} {g₁ : q ↛ q'} {f₂ : p' ↛ r} {g₂ : q' ↛ r'}
    (sq₁ : DoubleSquare φ φ' f₁ g₁) (sq₂ : DoubleSquare φ' φ'' f₂ g₂) :
    DoubleSquare φ φ'' (f₁.comp f₂) (g₁.comp g₂) where
  posHom := Functor.whiskerRight sq₁.posHom g₂.onPos ≫ Functor.whiskerLeft f₁.onPos sq₂.posHom
  dir_eq a d := by
    let u₁ : g₁.onPos.obj (φ.onPos.obj a) ⟶ φ'.onPos.obj (f₁.onPos.obj a) := sq₁.posHom.app a
    let u₂ : g₂.onPos.obj (φ'.onPos.obj (f₁.onPos.obj a)) ⟶
        φ''.onPos.obj (f₂.onPos.obj (f₁.onPos.obj a)) := sq₂.posHom.app (f₁.onPos.obj a)
    change f₂.onDir (f₁.onPos.obj a) (f₁.onDir a (φ.onDir a d)) =
      φ''.onDir (f₂.onPos.obj (f₁.onPos.obj a))
        (r'.B.map (g₂.onPos.map u₁ ≫ u₂)
          (g₂.onDir (g₁.onPos.obj (φ.onPos.obj a)) (g₁.onDir (φ.onPos.obj a) d)))
    rw [sq₁.dir_eq a d, sq₂.dir_eq (f₁.onPos.obj a)]
    change φ''.onDir (f₂.onPos.obj (f₁.onPos.obj a))
        (r'.B.map u₂ (g₂.onDir (φ'.onPos.obj (f₁.onPos.obj a))
          (q'.B.map u₁ (g₁.onDir (φ.onPos.obj a) d)))) = _
    rw [← g₂.onDir_natural u₁, r'.B.map_comp, types_comp_apply]

/-- Component of `DoubleSquare.vcomp` at `a`. -/
@[simp, grind =] theorem vcomp_posHom_app {φ : p ⇆ q} {φ' : p' ⇆ q'} {φ'' : r ⇆ r'}
    {f₁ : p ↛ p'} {g₁ : q ↛ q'} {f₂ : p' ↛ r} {g₂ : q' ↛ r'}
    (sq₁ : DoubleSquare φ φ' f₁ g₁) (sq₂ : DoubleSquare φ' φ'' f₂ g₂) (a : p.A) :
    (sq₁.vcomp sq₂).posHom.app a =
      g₂.onPos.map (sq₁.posHom.app a) ≫ sq₂.posHom.app (f₁.onPos.obj a) := rfl
end Pasting

section HomotopyInvariance
variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {p' : Poly.{ℓ₂, m₂, κ₂}} {q' : Poly.{ℓ₃, m₃, κ₃}}

/-- Transport a `DoubleSquare` along a `LensHomotopy` on the top horizontal lens. -/
def ofTopHomotopy {φ₁ φ₂ : p ⇆ q} {φ' : p' ⇆ q'} {f : p ↛ p'} {g : q ↛ q'}
    (e : LensHomotopy φ₁ φ₂) (sq : DoubleSquare φ₁ φ' f g) : DoubleSquare φ₂ φ' f g :=
  (idVert e.symm).vcomp sq

/-- Component of `DoubleSquare.ofTopHomotopy` at `a`. -/
@[simp, grind =] theorem ofTopHomotopy_posHom_app {φ₁ φ₂ : p ⇆ q} {φ' : p' ⇆ q'}
    {f : p ↛ p'} {g : q ↛ q'} (e : LensHomotopy φ₁ φ₂) (sq : DoubleSquare φ₁ φ' f g) (a : p.A) :
    (ofTopHomotopy e sq).posHom.app a =
      g.onPos.map (Groupoid.inv (e.onPosHom.app a)) ≫ sq.posHom.app a := rfl

/-- Transport a `DoubleSquare` along a `LensHomotopy` on the bottom horizontal lens. -/
def ofBotHomotopy {φ : p ⇆ q} {φ'₁ φ'₂ : p' ⇆ q'} {f : p ↛ p'} {g : q ↛ q'}
    (e : LensHomotopy φ'₁ φ'₂) (sq : DoubleSquare φ φ'₁ f g) : DoubleSquare φ φ'₂ f g :=
  sq.vcomp (idVert e)

/-- Component of `DoubleSquare.ofBotHomotopy` at `a`. -/
@[simp, grind =] theorem ofBotHomotopy_posHom_app {φ : p ⇆ q} {φ'₁ φ'₂ : p' ⇆ q'}
    {f : p ↛ p'} {g : q ↛ q'} (e : LensHomotopy φ'₁ φ'₂) (sq : DoubleSquare φ φ'₁ f g) (a : p.A) :
    (ofBotHomotopy e sq).posHom.app a =
      sq.posHom.app a ≫ e.onPosHom.app (f.onPos.obj a) := rfl

private theorem cancel_conj_groupoid {C : Type*} [Category* C] {D : Type*} [Category* D]
    (G : C ⥤ D) {x y : C} {z w : D} (u : x ⟶ y) (v : y ⟶ x) (huv : u ≫ v = 𝟙 x)
    (s : G.obj x ⟶ z) (t : z ⟶ w) (t' : w ⟶ z) (htt' : t ≫ t' = 𝟙 z) :
    (G.map u ≫ (G.map v ≫ s) ≫ t) ≫ t' = s := by
  have hG : G.map u ≫ G.map v = 𝟙 (G.obj x) := by rw [← G.map_comp, huv, G.map_id]
  calc _ = (G.map u ≫ G.map v) ≫ s ≫ (t ≫ t') := by simp [Category.assoc]
    _ = s := by rw [hG, htt', Category.comp_id, Category.id_comp]

/-- Equivalence of `DoubleSquare`s induced by `LensHomotopy` on both top and bottom horizontal
lenses. -/
def equivOfHomotopy {φ₁ φ₂ : p ⇆ q} {φ'₁ φ'₂ : p' ⇆ q'} {f : p ↛ p'} {g : q ↛ q'}
    (eTop : LensHomotopy φ₁ φ₂) (eBot : LensHomotopy φ'₁ φ'₂) :
    DoubleSquare φ₁ φ'₁ f g ≃ DoubleSquare φ₂ φ'₂ f g where
  toFun sq := ofBotHomotopy eBot (ofTopHomotopy eTop sq)
  invFun sq := ofBotHomotopy eBot.symm (ofTopHomotopy eTop.symm sq)
  left_inv sq := by
    exact ext_app fun a ↦
      cancel_conj_groupoid g.onPos (Groupoid.inv (Groupoid.inv (eTop.onPosHom.app a)))
        (Groupoid.inv (eTop.onPosHom.app a)) (Groupoid.inv_comp _) (sq.posHom.app a)
        (eBot.onPosHom.app (f.onPos.obj a)) (Groupoid.inv (eBot.onPosHom.app (f.onPos.obj a)))
        (Groupoid.comp_inv _)
  right_inv sq := by
    exact ext_app fun a ↦
      cancel_conj_groupoid g.onPos (Groupoid.inv (eTop.onPosHom.app a))
        (Groupoid.inv (Groupoid.inv (eTop.onPosHom.app a))) (Groupoid.comp_inv _) (sq.posHom.app a)
        (Groupoid.inv (eBot.onPosHom.app (f.onPos.obj a))) (eBot.onPosHom.app (f.onPos.obj a))
        (Groupoid.inv_comp _)
end HomotopyInvariance

end DoubleSquare

end Papers.arxiv_2409_19176
