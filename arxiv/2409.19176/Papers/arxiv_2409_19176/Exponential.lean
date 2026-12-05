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

public import Papers.arxiv_2409_19176.CompositionMonoidal

/-!
# The Exponential Functor `⇈`, Twisted-Arrow Action, and Dependent Function (`Π`) Types

This module formalizes the twisted-arrow exponential functor `twExpPoly` (`p ⇈[q][f] r`), the
ordinary polynomial exponential `expPoly` (`p ⇈ r`), their functorial actions on lenses
(`twExpLens`, `expLens`) and preservation of Cartesian lenses (`isCartesian_twExpLens`,
`isCartesian_expLens`), the retract lens structure `RetractLens` (`\mathbf{Poly}_R`), the
type-theoretic `Π`-type formation, application, `λ`-abstraction, `β`, and `η` rules classified by
Cartesian lenses `(u ⇈ u) ⇆ u`, and the monoidal action and colax monoidal coherence lenses
relating `⇈` and `◃` together with their Cartesianness, all formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.twExpPoly`, `Papers.arxiv_2409_19176.expPoly`: the twisted-arrow
  polynomial exponential `p ⇈[q][f] r` and its specialization `p ⇈ r` (`expPoly p r`).
* `Papers.arxiv_2409_19176.twExpLens`, `Papers.arxiv_2409_19176.isCartesian_twExpLens`:
  functorial action of `twExpPoly` on twisted-arrow morphisms and preservation of Cartesianness.
* `Papers.arxiv_2409_19176.RetractLens`, `Papers.arxiv_2409_19176.expLens`,
  `Papers.arxiv_2409_19176.isCartesian_expLens`: lenses equipped with left homotopy inverses
  (`\mathbf{Poly}_R`), closure under identity, composition, and `◃`, and the induced functorial
  action on `p ⇈ q`.
* `Papers.arxiv_2409_19176.piCode`, `Papers.arxiv_2409_19176.piApp`,
  `Papers.arxiv_2409_19176.piLam`, `Papers.arxiv_2409_19176.pi_beta`,
  `Papers.arxiv_2409_19176.pi_eta`: dependent function type rules and `β`/`η` computation laws
  induced by a Cartesian lens `(u ⇈ u) ⇆ u`.
* `Papers.arxiv_2409_19176.unitTwExp`, `Papers.arxiv_2409_19176.unitExp`,
  `Papers.arxiv_2409_19176.twExpCurry`, `Papers.arxiv_2409_19176.expCurry`,
  `Papers.arxiv_2409_19176.twExpUnit`, `Papers.arxiv_2409_19176.expUnit`,
  `Papers.arxiv_2409_19176.twExpDistr`, `Papers.arxiv_2409_19176.expDistr`, and their
  `isCartesian_*` theorems: monoidal action and colax monoidal lenses for `twExpPoly` and
  `expPoly`.

## Source correspondence

* Section 3.2 (`main.tex`, lines 543–738) & Appendix D, module `prod` (`main.tex`,
  lines 1756–1992): `expPoly` (`_⇈_`), `expLens` (`⇈Lens`), `RetractLens` (`\mathbf{Poly}_R`),
  `Π`-type rules (lines 613–644), `unitExp` (`𝕪⇈`), `isCartesian_unitExp` (`𝕪⇈Cart`),
  `expCurry` (`⇈Curry`), `isCartesian_expCurry` (`⇈CurryCart`), `expUnit` (`⇈𝕪`),
  `isCartesian_expUnit` (`⇈𝕪Cart`), `expDistr` (`⇈Distr`), `isCartesian_expDistr` (`⇈DistrCart`),
  `twExpPoly` (`_⇈[_][_] _`), `twExpLens` (`⇈[]Lens`), `isCartesian_twExpLens` (`⇈[]LensCart`),
  `unitTwExp` (`𝕪⇈[]`), `twExpCurry` (`⇈[]Curry`), `twExpUnit` (`⇈[]𝕪`), `twExpDistr` (`⇈[]Distr`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

universe ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃ ℓ₄ m₄ κ₄ ℓ₅ m₅ κ₅ ℓ m κ

/-! ### Private Groupoid and `HEq` Helpers -/

section PrivateHelpers

private theorem groupoid_inv_id.{u, v} {C : Type u} [Groupoid.{v} C] (a : C) :
    Groupoid.inv (𝟙 a) = 𝟙 a :=
  (Category.comp_id _).symm.trans (Groupoid.inv_comp (𝟙 a))

private theorem groupoid_inv_comp.{u, v} {C : Type u} [Groupoid.{v} C]
    {a b c : C} (u : a ⟶ b) (v : b ⟶ c) :
    Groupoid.inv (u ≫ v) = Groupoid.inv v ≫ Groupoid.inv u := by
  calc
    Groupoid.inv (u ≫ v)
        = (Groupoid.inv (u ≫ v) ≫ (u ≫ v)) ≫ (Groupoid.inv v ≫ Groupoid.inv u) := by
            simp [Category.assoc]
    _ = Groupoid.inv v ≫ Groupoid.inv u := by rw [Groupoid.inv_comp, Category.id_comp]

private theorem groupoid_eq_inv_of_comp_eq_id.{u, v} {C : Type u} [Groupoid.{v} C]
    {a b : C} {α : b ⟶ a} {β : a ⟶ b} (h : α ≫ β = 𝟙 b) :
    α = Groupoid.inv β := by
  calc
    α = (α ≫ β) ≫ Groupoid.inv β := by simp [Category.assoc]
    _ = Groupoid.inv β := by rw [h, Category.id_comp]

private theorem inv_comp_eqToHom_cancel.{u, v} {D : Type u} [Groupoid.{v} D]
    {a b c d : D} (φ : a ⟶ b) (e₁ : b = c) (e₂ : d = c) (e₃ : b = d) :
    (eqToHom e₂ ≫ Groupoid.inv (φ ≫ eqToHom e₁)) ≫ (φ ≫ eqToHom e₃) = 𝟙 d := by
  subst e₁; subst e₂; simp

private theorem heq_eqToHom_id {C : Type ℓ} [Category.{m} C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 a) := by cases h; simp

private theorem heq_comp_eqToHom_right {C : Type ℓ} [Category.{m} C]
    {a b c d : C} (u : a ⟶ b) (v : b ⟶ c) (e : c = d) :
    HEq (u ≫ v ≫ eqToHom e) (u ≫ v) := by cases e; simp

private theorem heq_snd_of_arg_eq
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    (u : x ⟶ y) {b₁ b₂ : p.B.obj x.fst} (hb : b₁ = b₂) :
    HEq (u.snd b₁) (u.snd b₂) := by cases hb; rfl

private theorem eqToHom_compPos_fst
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CompPos.fst h) := by cases h; rfl

private theorem eqToHom_compPos_snd
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q} (h : x = y)
    (b : p.B.obj x.fst) :
    HEq ((eqToHom h).snd b) (𝟙 (x.snd b)) := by
  cases h; rw [eqToHom_refl, CompPos.id_snd]; exact heq_eqToHom_id _

private theorem compPosHom_comp_eqToHom_fst
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z w : CompPos p q} (u₁ : x ⟶ y) (v₁ : y ⟶ z) (h : z = w) :
    HEq (u₁ ≫ v₁ ≫ eqToHom h).fst (u₁.fst ≫ v₁.fst) := by cases h; simp

private theorem compPosHom_comp_eqToHom_snd
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z w : CompPos p q} (u₁ : x ⟶ y) (v₁ : y ⟶ z) (h : z = w) (d : p.B.obj x.fst) :
    HEq ((u₁ ≫ v₁ ≫ eqToHom h).snd d) (u₁.snd d ≫ v₁.snd (p.B.map u₁.fst d)) := by
  cases h; rw [eqToHom_refl, Category.comp_id, CompPos.comp_snd]
  exact heq_comp_eqToHom_right _ _ _

private theorem heq_compPosHom_eqToHom
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {a b c : CompPos p q}
    (m : a ⟶ b) (hab : a = b) (hac : a = c) (hf : HEq m.fst (𝟙 a.fst))
    (hs : ∀ d : p.B.obj a.fst, HEq (m.snd d) (𝟙 (a.snd d))) : HEq m (eqToHom hac) := by
  subst hab; subst hac; rw [eqToHom_refl]
  refine heq_of_eq (CompPosHom.ext_of_fst_heq (eq_of_heq hf) fun d ↦ ?_)
  rw [CompPos.id_snd]; exact (hs d).trans (heq_eqToHom_id _).symm

private theorem heq_compPosHom_comp_eqToHom
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {a b c d₁ d₂ : CompPos p q}
    (m : a ⟶ d₁) (u₁ : a ⟶ b) (v₁ : b ⟶ c) (hcd₂ : c = d₂) (hd : d₁ = d₂)
    (hf : HEq m.fst (u₁.fst ≫ v₁.fst))
    (hs : ∀ z : p.B.obj a.fst, HEq (m.snd z) (u₁.snd z ≫ v₁.snd (p.B.map u₁.fst z))) :
    HEq m (u₁ ≫ v₁ ≫ eqToHom hcd₂) := by
  subst hd; subst hcd₂; rw [eqToHom_refl, Category.comp_id]
  refine heq_of_eq (CompPosHom.ext_of_fst_heq (eq_of_heq hf) fun z ↦ ?_)
  rw [CompPos.comp_snd]; exact (hs z).trans (heq_comp_eqToHom_right _ _ _).symm

private theorem twExp_map_id_aux
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q)
    {r : Poly.{ℓ₂, m₂, κ₂}} (x : CompPos p r)
    (Ϝ : ∀ d : q.B.obj (f.onPos.obj x.fst), r.B.obj (x.snd (f.onDir x.fst d)))
    {d₀ d' : q.B.obj (f.onPos.obj x.fst)} (hd : d₀ = d')
    (e : x.snd (f.onDir x.fst d₀) = x.snd (f.onDir x.fst d')) :
    r.B.map (eqToHom e) (Ϝ d₀) = Ϝ d' := by cases hd; simp

private theorem twExp_map_eval_eq
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q)
    {r : Poly.{ℓ₂, m₂, κ₂}} (x : CompPos p r) {c : r.A}
    (Ϝ : ∀ d : q.B.obj (f.onPos.obj x.fst), r.B.obj (x.snd (f.onDir x.fst d)))
    {d₁ d₀ : q.B.obj (f.onPos.obj x.fst)} (hd : d₁ = d₀)
    {m₁ : x.snd (f.onDir x.fst d₁) ⟶ c} {m₂ : x.snd (f.onDir x.fst d₀) ⟶ c}
    (hm : HEq m₁ m₂) : r.B.map m₁ (Ϝ d₁) = r.B.map m₂ (Ϝ d₀) := by
  cases hd; cases eq_of_heq hm; rfl

private theorem heq_twExp_comp_hom.{u, v} {C : Type u} [Category.{v} C]
    {a₁ a₀ mid₁ mid₀ mid₂ end₁ end₂ end₃ c : C}
    (ha : a₁ = a₀) (hmid₀ : mid₁ = mid₀) (hmid₂ : mid₀ = mid₂)
    (hend₁ : end₁ = end₃) (hend₂ : end₂ = c) (hend₃ : end₃ = c)
    {u₁ : a₁ ⟶ mid₁} {u₀ : a₀ ⟶ mid₀} (hu : HEq u₁ u₀)
    {v₁ : mid₁ ⟶ end₁} {v₀ : mid₂ ⟶ end₂} (hv : HEq v₁ v₀) :
    HEq ((u₁ ≫ v₁ ≫ eqToHom hend₁) ≫ eqToHom hend₃)
      ((u₀ ≫ eqToHom hmid₂) ≫ (v₀ ≫ eqToHom hend₂)) := by
  subst ha; subst hmid₀; subst hmid₂; subst hend₁; subst hend₂; subst hend₃
  cases eq_of_heq hu; cases eq_of_heq hv; simp

end PrivateHelpers

/-! ### Twisted-Arrow Exponential `twExpPoly` (`p ⇈[q][f] r`) -/

/-- Direction transport identity along `Groupoid.inv (f.onPos.map u)` for a lens `f : p ⇆ q`. -/
theorem twExp_dir_eq {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q)
    {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) (d' : q.B.obj (f.onPos.obj a₂)) :
    p.B.map u (f.onDir a₁ (q.B.map (Groupoid.inv (f.onPos.map u)) d')) = f.onDir a₂ d' :=
  (f.onDir_natural u _).trans (congrArg (f.onDir a₂) (q.map_map_inv (f.onPos.map u) d'))

/-- The twisted-arrow exponential polynomial `p ⇈[q][f] r` associated to a lens `f : p ⇆ q` and a
polynomial functor `r`, with positions `CompPos p r` and directions at `⟨a, ε⟩` given by
`∀ d : q.B.obj (f.onPos.obj a), r.B.obj (ε (f.onDir a d))`. -/
@[implicit_reducible]
def twExpPoly (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q)
    (r : Poly.{ℓ₂, m₂, κ₂}) : Poly.{max ℓ₀ κ₀ ℓ₂, max m₀ κ₀ m₂, max κ₁ κ₂} where
  A := CompPos p r
  B :=
    { obj := fun x ↦ ∀ d : q.B.obj (f.onPos.obj x.fst), r.B.obj (x.snd (f.onDir x.fst d))
      map := fun {x y} u ↦ TypeCat.ofHom fun Ϝ d' ↦
        let d₀ := q.B.map (Groupoid.inv (f.onPos.map u.fst)) d'
        r.B.map (u.snd (f.onDir x.fst d₀) ≫ eqToHom (congrArg y.snd (twExp_dir_eq f u.fst d')))
          (Ϝ d₀)
      map_id := fun x ↦ by
        apply ConcreteCategory.hom_ext
        intro Ϝ; funext d'
        let d₀ : q.B.obj (f.onPos.obj x.fst) := q.B.map (Groupoid.inv (f.onPos.map (𝟙 x.fst))) d'
        change r.B.map ((𝟙 x : x ⟶ x).snd (f.onDir x.fst d₀) ≫
            eqToHom (congrArg x.snd (twExp_dir_eq f (𝟙 x.fst) d'))) (Ϝ d₀) = Ϝ d'
        have hd : d₀ = d' := by
          dsimp [d₀]; rw [f.onPos.map_id, groupoid_inv_id, q.B.map_id, types_id_apply]
        rw [CompPos.id_snd, eqToHom_trans]
        exact twExp_map_id_aux f x Ϝ hd _
      map_comp := fun {x y z} u v ↦ by
        apply ConcreteCategory.hom_ext
        intro Ϝ; funext d''
        let d' : q.B.obj (f.onPos.obj y.fst) := q.B.map (Groupoid.inv (f.onPos.map v.fst)) d''
        let d₀ : q.B.obj (f.onPos.obj x.fst) := q.B.map (Groupoid.inv (f.onPos.map u.fst)) d'
        let d₁ : q.B.obj (f.onPos.obj x.fst) :=
          q.B.map (Groupoid.inv (f.onPos.map (u ≫ v).fst)) d''
        change r.B.map ((u ≫ v).snd (f.onDir x.fst d₁) ≫
            eqToHom (congrArg z.snd (twExp_dir_eq f (u ≫ v).fst d''))) (Ϝ d₁) =
          r.B.map (v.snd (f.onDir y.fst d') ≫ eqToHom (congrArg z.snd (twExp_dir_eq f v.fst d'')))
            (r.B.map (u.snd (f.onDir x.fst d₀) ≫ eqToHom (congrArg y.snd (twExp_dir_eq f u.fst d')))
              (Ϝ d₀))
        rw [← types_comp_apply (r.B.map _) (r.B.map _), ← r.B.map_comp, CompPos.comp_snd]
        have hd : d₁ = d₀ := by
          dsimp [d₁, d₀, d']
          rw [f.onPos.map_comp, groupoid_inv_comp, q.B.map_comp, types_comp_apply]
        have hb : f.onDir x.fst d₁ = f.onDir x.fst d₀ := congrArg (f.onDir x.fst) hd
        exact twExp_map_eval_eq f x Ϝ hd (heq_twExp_comp_hom
          (congrArg x.snd hb) (congrArg (fun b ↦ y.snd (p.B.map u.fst b)) hb)
          (congrArg y.snd (twExp_dir_eq f u.fst d')) _
          (congrArg z.snd (twExp_dir_eq f v.fst d''))
          (congrArg z.snd (twExp_dir_eq f (u ≫ v).fst d''))
          (heq_snd_of_arg_eq u hb)
          (heq_snd_of_arg_eq v ((congrArg (p.B.map u.fst) hb).trans (twExp_dir_eq f u.fst d')))) }

section TwExpPolyAPI

variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q) (r : Poly.{ℓ₂, m₂, κ₂})

/-- Position groupoid of `twExpPoly p q f r`. -/
@[simp, grind =]
theorem twExpPoly_A : (twExpPoly p q f r).A = CompPos p r := rfl

/-- Fiber of `twExpPoly p q f r` at position `x`. -/
@[grind =]
theorem twExpPoly_B_obj (x : CompPos p r) :
    (twExpPoly p q f r).B.obj x =
      ∀ d : q.B.obj (f.onPos.obj x.fst), r.B.obj (x.snd (f.onDir x.fst d)) := rfl

/-- Fiber transport map of `twExpPoly p q f r` along a morphism `u : x ⟶ y`. -/
@[simp, grind =]
theorem twExpPoly_B_map_apply {x y : CompPos p r} (u : x ⟶ y)
    (Ϝ : (twExpPoly p q f r).B.obj x) (d' : q.B.obj (f.onPos.obj y.fst)) :
    (twExpPoly p q f r).B.map u Ϝ d' =
      r.B.map
        (u.snd (f.onDir x.fst (q.B.map (Groupoid.inv (f.onPos.map u.fst)) d')) ≫
          eqToHom (congrArg y.snd (twExp_dir_eq f u.fst d')))
        (Ϝ (q.B.map (Groupoid.inv (f.onPos.map u.fst)) d')) := rfl

end TwExpPolyAPI

/-! ### Ordinary Exponential `expPoly` (`p ⇈ r`) -/

/-- The polynomial exponential functor `p ⇈ r`, defined as `twExpPoly p p (Lens.id p) r`. -/
@[implicit_reducible]
def expPoly
    (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) :
    Poly.{max ℓ₀ κ₀ ℓ₁, max m₀ κ₀ m₁, max κ₀ κ₁} :=
  twExpPoly p p (Lens.id p) r

/-- Scoped exponential notation `p ⇈ r` for `expPoly p r`. -/
scoped infixr:75 " ⇈ " => expPoly

section ExpPolyAPI

variable (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁})

/-- Definitional identification `p ⇈ r = twExpPoly p p (Lens.id p) r`. -/
theorem expPoly_eq_twExpPoly : (p ⇈ r) = twExpPoly p p (Lens.id p) r := rfl

/-- Position groupoid of `p ⇈ r`. -/
@[simp, grind =]
theorem expPoly_A : (p ⇈ r).A = CompPos p r := rfl

/-- Fiber of `p ⇈ r` at position `x`. -/
@[grind =]
theorem expPoly_B_obj (x : CompPos p r) :
    (p ⇈ r).B.obj x = ∀ b : p.B.obj x.fst, r.B.obj (x.snd b) := rfl

/-- Fiber transport map of `p ⇈ r` along a morphism `u : x ⟶ y`. -/
@[simp, grind =]
theorem expPoly_B_map_apply {x y : CompPos p r} (u : x ⟶ y)
    (Ϝ : (p ⇈ r).B.obj x) (b' : p.B.obj y.fst) :
    (p ⇈ r).B.map u Ϝ b' =
      r.B.map
        (u.snd (p.B.map (Groupoid.inv u.fst) b') ≫
          eqToHom (congrArg y.snd (p.map_map_inv u.fst b')))
        (Ϝ (p.B.map (Groupoid.inv u.fst) b')) := rfl

end ExpPolyAPI

/-! ### Twisted-Arrow Functoriality `twExpLens` and Cartesianness -/

private theorem heq_twExpLens_nat_hom.{u, v, u', v'}
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (K : C ⥤ D)
    {a₀ a₁ a₂ b₀ b₁ c : C} {d₁ d₂ : D}
    (ha₀ : a₀ = a₂) (ha₁ : a₀ = a₁) (hb : b₀ = b₁) (hb₀ : b₀ = c)
    (hd₁ : K.obj b₁ = d₁) (hd₂ : d₁ = d₂) (hdc : d₂ = K.obj c)
    {u₂ : a₂ ⟶ b₀} {u₁ : a₁ ⟶ b₁} (hu : HEq u₂ u₁) :
    HEq (eqToHom (congrArg K.obj ha₀) ≫ K.map (u₂ ≫ eqToHom hb₀))
      (((K.map u₁ ≫ eqToHom hd₁) ≫ eqToHom hd₂) ≫ eqToHom hdc) := by
  subst ha₀; subst ha₁; subst hb; subst hb₀; subst hd₁; subst hd₂
  cases eq_of_heq hu; simp

private theorem twExpLens_eval_eq
    {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₃, m₃, κ₃}} {q' : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {r' : Poly.{ℓ₅, m₅, κ₅}}
    (f' : p' ⇆ q') (g : p ⇆ p') (k : r ⇆ r') (x : CompPos p r) {c : r'.A}
    (Ϝ : ∀ d' : q'.B.obj (f'.onPos.obj (g.onPos.obj x.fst)),
      r'.B.obj (k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst) d')))))
    {q₀ q₁ : q'.B.obj (f'.onPos.obj (g.onPos.obj x.fst))} (hq : q₀ = q₁)
    {m₀ : k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst) q₀))) ⟶ c}
    {m₁ : k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst) q₁))) ⟶ c}
    (hm : HEq m₀ m₁) :
    r'.B.map m₀ (Ϝ q₀) = r'.B.map m₁ (Ϝ q₁) := by
  subst hq; cases eq_of_heq hm; rfl

/-- Functorial action of the twisted-arrow exponential `twExpPoly` (`⇈[]Lens`): a twisted-arrow
morphism `(g, h, e)` from `f : p ⇆ q` to `f' : p' ⇆ q'` together with a lens `k : r ⇆ r'`
induces a lens `twExpPoly p q f r ⇆ twExpPoly p' q' f' r'`. -/
def twExpLens
    {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₃, m₃, κ₃}}
    (q : Poly.{ℓ₁, m₁, κ₁}) {q' : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₂, m₂, κ₂}} (r' : Poly.{ℓ₅, m₅, κ₅})
    (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q) (k : r ⇆ r')
    (e : LensHomotopy f (g.comp (f'.comp h))) :
    twExpPoly p q f r ⇆ twExpPoly p' q' f' r' where
  onPos := compLensOnPos g k
  onDir x Ϝ d :=
    k.onDir (x.snd (f.onDir x.fst d))
      (r'.B.map (eqToHom (congrArg (k.onPos.obj ∘ x.snd) (e.onDir_eq x.fst d).symm))
        (Ϝ (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) (q.B.map (e.onPosHom.app x.fst) d))))
  onDir_natural {x y} u Ϝ := by
    let x' : CompPos p r := x
    let y' : CompPos p r := y
    let u' : x' ⟶ y' := u
    funext (d' : q.B.obj (f.onPos.obj y'.fst))
    let d₀ : q.B.obj (f.onPos.obj x'.fst) := q.B.map (Groupoid.inv (f.onPos.map u'.fst)) d'
    let q₀ : q'.B.obj (f'.onPos.obj (g.onPos.obj x'.fst)) :=
      h.onDir (f'.onPos.obj (g.onPos.obj x'.fst)) (q.B.map (e.onPosHom.app x'.fst) d₀)
    let q'₁ : q'.B.obj (f'.onPos.obj (g.onPos.obj y'.fst)) :=
      h.onDir (f'.onPos.obj (g.onPos.obj y'.fst)) (q.B.map (e.onPosHom.app y'.fst) d')
    let q₁ : q'.B.obj (f'.onPos.obj (g.onPos.obj x'.fst)) :=
      q'.B.map (Groupoid.inv (f'.onPos.map (g.onPos.map u'.fst))) q'₁
    have hq : q₀ = q₁ := by
      apply (q'.map_bijective (f'.onPos.map (g.onPos.map u'.fst))).injective
      dsimp only [q₀, q₁, q'₁]
      rw [q'.map_map_inv,
        h.onDir_natural (f'.onPos.map (g.onPos.map u'.fst)) (q.B.map (e.onPosHom.app x'.fst) d₀)]
      congr 1
      change q.B.map ((g.comp (f'.comp h)).onPos.map u'.fst)
          (q.B.map (e.onPosHom.app x'.fst) d₀) = q.B.map (e.onPosHom.app y'.fst) d'
      rw [← types_comp_apply (q.B.map (e.onPosHom.app x'.fst)) (q.B.map _),
        ← q.B.map_comp, ← e.onPosHom.naturality u'.fst, q.B.map_comp, types_comp_apply]
      exact congrArg (q.B.map (e.onPosHom.app y'.fst)) (q.map_map_inv (f.onPos.map u'.fst) d')
    let Ϝ' : ∀ d' : q'.B.obj (f'.onPos.obj (g.onPos.obj x'.fst)),
        r'.B.obj (k.onPos.obj (x'.snd (g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) d')))) := Ϝ
    have he₀ : k.onPos.obj (x'.snd (g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₀))) =
        k.onPos.obj (x'.snd (f.onDir x'.fst d₀)) :=
      congrArg (fun b ↦ k.onPos.obj (x'.snd b)) (e.onDir_eq x'.fst d₀).symm
    have he₁ : k.onPos.obj (y'.snd (g.onDir y'.fst (f'.onDir (g.onPos.obj y'.fst) q'₁))) =
        k.onPos.obj (y'.snd (f.onDir y'.fst d')) :=
      congrArg (fun b ↦ k.onPos.obj (y'.snd b)) (e.onDir_eq y'.fst d').symm
    change r.B.map
        (u'.snd (f.onDir x'.fst d₀) ≫ eqToHom (congrArg y'.snd (twExp_dir_eq f u'.fst d')))
        (k.onDir (x'.snd (f.onDir x'.fst d₀)) (r'.B.map (eqToHom he₀) (Ϝ' q₀))) =
      k.onDir (y'.snd (f.onDir y'.fst d'))
        (r'.B.map (eqToHom he₁)
          (r'.B.map
            ((k.onPos.map (u'.snd (g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₁))) ≫
                eqToHom (congrArg (fun b ↦ k.onPos.obj (y'.snd b))
                  (g.onDir_natural u'.fst (f'.onDir (g.onPos.obj x'.fst) q₁)))) ≫
              eqToHom (congrArg (fun b' ↦ k.onPos.obj (y'.snd (g.onDir y'.fst b')))
                (twExp_dir_eq f' (g.onPos.map u'.fst) q'₁))) (Ϝ' q₁)))
    rw [k.onDir_natural]; congr 1
    rw [← types_comp_apply (r'.B.map _) (r'.B.map _), ← r'.B.map_comp,
      ← types_comp_apply (r'.B.map _) (r'.B.map _), ← r'.B.map_comp]
    have hb₀ : g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₀) = f.onDir x'.fst d₀ :=
      (e.onDir_eq x'.fst d₀).symm
    have hb₁ : g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₀) =
        g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₁) :=
      congrArg (fun z ↦ g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) z)) hq
    have hb_step : f.onDir x'.fst d₀ = g.onDir x'.fst (f'.onDir (g.onPos.obj x'.fst) q₁) :=
      hb₀.symm.trans hb₁
    exact twExpLens_eval_eq f' g k x' Ϝ' hq
      (heq_twExpLens_nat_hom k.onPos (congrArg x'.snd hb₀) (congrArg x'.snd hb₁)
        (congrArg y'.snd (congrArg (p.B.map u'.fst) hb_step))
        (congrArg y'.snd (twExp_dir_eq f u'.fst d'))
        (congrArg (fun b ↦ k.onPos.obj (y'.snd b))
          (g.onDir_natural u'.fst (f'.onDir (g.onPos.obj x'.fst) q₁)))
        (congrArg (fun b' ↦ k.onPos.obj (y'.snd (g.onDir y'.fst b')))
          (twExp_dir_eq f' (g.onPos.map u'.fst) q'₁)) he₁
        (heq_snd_of_arg_eq u' hb_step))

section TwExpLensAPI

variable {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₃, m₃, κ₃}}
  (q : Poly.{ℓ₁, m₁, κ₁}) {q' : Poly.{ℓ₄, m₄, κ₄}}
  {r : Poly.{ℓ₂, m₂, κ₂}} (r' : Poly.{ℓ₅, m₅, κ₅})

/-- Outer forward position of `(twExpLens q r' f f' g h k e).onPos.obj x`. -/
@[simp, grind =]
theorem twExpLens_onPos_obj_fst (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q)
    (k : r ⇆ r') (e : LensHomotopy f (g.comp (f'.comp h))) (x : CompPos p r) :
    ((twExpLens q r' f f' g h k e).onPos.obj x).fst = g.onPos.obj x.fst := rfl

/-- Inner forward position family of `(twExpLens q r' f f' g h k e).onPos.obj x`. -/
@[simp, grind =]
theorem twExpLens_onPos_obj_snd (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q)
    (k : r ⇆ r') (e : LensHomotopy f (g.comp (f'.comp h))) (x : CompPos p r)
    (b' : p'.B.obj (g.onPos.obj x.fst)) :
    ((twExpLens q r' f f' g h k e).onPos.obj x).snd b' =
      k.onPos.obj (x.snd (g.onDir x.fst b')) := rfl

/-- Outer morphism component of `(twExpLens q r' f f' g h k e).onPos.map u`. -/
@[simp, grind =]
theorem twExpLens_onPos_map_fst (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q)
    (k : r ⇆ r') (e : LensHomotopy f (g.comp (f'.comp h))) {x y : CompPos p r} (u : x ⟶ y) :
    ((twExpLens q r' f f' g h k e).onPos.map u).fst = g.onPos.map u.fst := rfl

/-- Inner morphism component of `(twExpLens q r' f f' g h k e).onPos.map u`. -/
@[simp, grind =]
theorem twExpLens_onPos_map_snd (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q)
    (k : r ⇆ r') (e : LensHomotopy f (g.comp (f'.comp h))) {x y : CompPos p r} (u : x ⟶ y)
    (b' : p'.B.obj (g.onPos.obj x.fst)) :
    ((twExpLens q r' f f' g h k e).onPos.map u).snd b' =
      k.onPos.map (u.snd (g.onDir x.fst b')) ≫
        eqToHom (congrArg (k.onPos.obj ∘ y.snd) (g.onDir_natural u.fst b')) := rfl

/-- Backward direction map of `twExpLens q r' f f' g h k e`. -/
@[simp, grind =]
theorem twExpLens_onDir (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q) (k : r ⇆ r')
    (e : LensHomotopy f (g.comp (f'.comp h))) (x : CompPos p r)
    (Ϝ : (twExpPoly p' q' f' r').B.obj ((twExpLens q r' f f' g h k e).onPos.obj x))
    (d : q.B.obj (f.onPos.obj x.fst)) :
    (twExpLens q r' f f' g h k e).onDir x Ϝ d =
      k.onDir (x.snd (f.onDir x.fst d))
        (r'.B.map (eqToHom (congrArg (k.onPos.obj ∘ x.snd) (e.onDir_eq x.fst d).symm))
          (Ϝ (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) (q.B.map (e.onPosHom.app x.fst) d)))) :=
  rfl

/-- Specialization of `twExpLens` direction map when `f = g.comp (f'.comp h)` and
`e = LensHomotopy.refl _`. -/
@[simp high, grind =]
theorem twExpLens_refl_onDir (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q) (k : r ⇆ r')
    (x : CompPos p r)
    (Ϝ : (twExpPoly p' q' f' r').B.obj
      ((twExpLens q r' (g.comp (f'.comp h)) f' g h k
        (LensHomotopy.refl (g.comp (f'.comp h)))).onPos.obj x))
    (d : q.B.obj ((g.comp (f'.comp h)).onPos.obj x.fst)) :
    (twExpLens q r' (g.comp (f'.comp h)) f' g h k
        (LensHomotopy.refl (g.comp (f'.comp h)))).onDir x Ϝ d =
      k.onDir (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
          (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d))))
        (Ϝ (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d)) := by
  let d' : q.B.obj (h.onPos.obj (f'.onPos.obj (g.onPos.obj x.fst))) := d
  let Ϝ' : ∀ z : q'.B.obj (f'.onPos.obj (g.onPos.obj x.fst)),
      r'.B.obj (k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst) z)))) := Ϝ
  have hd : q.B.map (𝟙 (h.onPos.obj (f'.onPos.obj (g.onPos.obj x.fst)))) d' = d' := by
    rw [q.B.map_id, types_id_apply]
  have he₀ : k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
        (h.onDir (f'.onPos.obj (g.onPos.obj x.fst))
          (q.B.map (𝟙 (h.onPos.obj (f'.onPos.obj (g.onPos.obj x.fst)))) d'))))) =
      k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
        (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d')))) :=
    congrArg (fun z ↦ k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
      (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) z))))) hd
  change k.onDir _
      (r'.B.map (eqToHom he₀)
        (Ϝ' (h.onDir (f'.onPos.obj (g.onPos.obj x.fst))
          (q.B.map (𝟙 (h.onPos.obj (f'.onPos.obj (g.onPos.obj x.fst)))) d')))) =
    k.onDir _ (Ϝ' (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d'))
  congr 1
  have haux : ∀ (d₁ : q.B.obj (h.onPos.obj (f'.onPos.obj (g.onPos.obj x.fst)))) (_ : d₁ = d')
      (he : k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
          (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d₁)))) =
        k.onPos.obj (x.snd (g.onDir x.fst (f'.onDir (g.onPos.obj x.fst)
          (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d'))))),
      r'.B.map (eqToHom he) (Ϝ' (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d₁)) =
        Ϝ' (h.onDir (f'.onPos.obj (g.onPos.obj x.fst)) d') := by
    rintro d₁ rfl _; simp [d']
  exact haux _ hd he₀

/-- `twExpLens` preserves Cartesianness whenever `h : q' ⇆ q` and `k : r ⇆ r'` are Cartesian
(`⇈[]LensCart`). -/
theorem isCartesian_twExpLens (f : p ⇆ q) (f' : p' ⇆ q') (g : p ⇆ p') (h : q' ⇆ q)
    (k : r ⇆ r') (e : LensHomotopy f (g.comp (f'.comp h)))
    (hh : h.IsCartesian) (hk : k.IsCartesian) :
    (twExpLens q r' f f' g h k e).IsCartesian := fun x ↦
  ((Equiv.piCongrRight fun d ↦ hk.onDirEquiv (x.snd (f.onDir x.fst d))).bijective.comp
    (Equiv.piCongrRight fun d ↦ Equiv.ofBijective
      (r'.B.map (eqToHom (congrArg (k.onPos.obj ∘ x.snd) (e.onDir_eq x.fst d).symm)))
      (r'.map_bijective _)).bijective).comp
    (((Equiv.piCongrLeft _ (Equiv.ofBijective (q.B.map (e.onPosHom.app x.fst))
      (q.map_bijective (e.onPosHom.app x.fst)))).symm.bijective).comp
      (Equiv.piCongrLeft _ (hh.onDirEquiv (f'.onPos.obj (g.onPos.obj x.fst)))).symm.bijective)

end TwExpLensAPI

section TwExpLensIdSpecializations

variable {p : Poly.{ℓ₀, m₀, κ₀}} (q : Poly.{ℓ₁, m₁, κ₁})
  {r : Poly.{ℓ₂, m₂, κ₂}} (r' : Poly.{ℓ₅, m₅, κ₅})

/-- Specialization of `twExpLens` direction map for identity twisted-arrow legs and `refl`. -/
@[simp high, grind =]
theorem twExpLens_id_refl_onDir (f : p ⇆ q) (k : r ⇆ r') (x : CompPos p r)
    (Ϝ : (twExpPoly p q f r').B.obj
      ((twExpLens q r' f f (Lens.id p) (Lens.id q) k (LensHomotopy.refl f)).onPos.obj x))
    (d : q.B.obj (f.onPos.obj x.fst)) :
    (twExpLens q r' f f (Lens.id p) (Lens.id q) k (LensHomotopy.refl f)).onDir x Ϝ d =
      k.onDir (x.snd (f.onDir x.fst d)) (Ϝ d) :=
  twExpLens_refl_onDir q r' f (Lens.id p) (Lens.id q) k x Ϝ d

/-- Specialization of `twExpLens` direction map when `f' = Lens.id p` and `g = Lens.id p`. -/
@[simp high, grind =]
theorem twExpLens_id_left_refl_onDir (h : p ⇆ q) (k : r ⇆ r') (x : CompPos p r)
    (Ϝ : (twExpPoly p p (Lens.id p) r').B.obj
      ((twExpLens q r' h (Lens.id p) (Lens.id p) h k (LensHomotopy.refl h)).onPos.obj x))
    (d : q.B.obj (h.onPos.obj x.fst)) :
    (twExpLens q r' h (Lens.id p) (Lens.id p) h k (LensHomotopy.refl h)).onDir x Ϝ d =
      k.onDir (x.snd (h.onDir x.fst d)) (Ϝ (h.onDir x.fst d)) :=
  twExpLens_refl_onDir q r' (Lens.id p) (Lens.id p) h k x Ϝ d

/-- Specialization of `twExpLens` direction map when `f' = Lens.id q` and `h = Lens.id q`. -/
@[simp high, grind =]
theorem twExpLens_id_right_refl_onDir (g : p ⇆ q) (k : r ⇆ r') (x : CompPos p r)
    (Ϝ : (twExpPoly q q (Lens.id q) r').B.obj
      ((twExpLens q r' g (Lens.id q) g (Lens.id q) k (LensHomotopy.refl g)).onPos.obj x))
    (d : q.B.obj (g.onPos.obj x.fst)) :
    (twExpLens q r' g (Lens.id q) g (Lens.id q) k (LensHomotopy.refl g)).onDir x Ϝ d =
      k.onDir (x.snd (g.onDir x.fst d)) (Ϝ d) :=
  twExpLens_refl_onDir q r' (Lens.id q) g (Lens.id q) k x Ϝ d

end TwExpLensIdSpecializations

/-! ### Retract Lenses (`\mathbf{Poly}_R`), `expLens` (`⇈Lens`), and `Π`-Type Rules -/

/-- A morphism in `\mathbf{Poly}_R` from `p` to `r`, consisting of a forward lens `f : p ⇆ r`,
a retraction `retract : r ⇆ p`, and a lens homotopy `Lens.id p ≃ f.comp retract`. -/
structure RetractLens (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁) where
  /-- The forward lens `p ⇆ r`. -/
  f : p ⇆ r
  /-- The left-inverse retraction lens `r ⇆ p`. -/
  retract : r ⇆ p
  /-- Homotopy witnessing that `f` followed by `retract` is homotopic to `Lens.id p`. -/
  retract_comp : LensHomotopy (Lens.id p) (f.comp retract)

namespace RetractLens

/-- Identity morphism in `\mathbf{Poly}_R` on a polynomial functor `p`. -/
def id (p : Poly.{ℓ, m, κ}) : RetractLens p p := ⟨Lens.id p, Lens.id p, LensHomotopy.refl _⟩

/-- Forward lens of `RetractLens.id p`. -/
@[simp, grind =]
theorem id_f (p : Poly.{ℓ, m, κ}) : (RetractLens.id p).f = Lens.id p := rfl

/-- Retraction lens of `RetractLens.id p`. -/
@[simp, grind =]
theorem id_retract (p : Poly.{ℓ, m, κ}) : (RetractLens.id p).retract = Lens.id p := rfl

/-- Diagrammatic composition of morphisms in `\mathbf{Poly}_R`. -/
def comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (φ : RetractLens p q) (ψ : RetractLens q r) : RetractLens p r :=
  ⟨φ.f.comp ψ.f, ψ.retract.comp φ.retract, φ.retract_comp.trans
    (LensHomotopy.whiskerLeft φ.f (LensHomotopy.whiskerRight ψ.retract_comp φ.retract))⟩

/-- Forward lens of `RetractLens.comp φ ψ`. -/
@[simp, grind =]
theorem comp_f {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (φ : RetractLens p q) (ψ : RetractLens q r) : (φ.comp ψ).f = φ.f.comp ψ.f := rfl

/-- Retraction lens of `RetractLens.comp φ ψ`. -/
@[simp, grind =]
theorem comp_retract {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
    (φ : RetractLens p q) (ψ : RetractLens q r) : (φ.comp ψ).retract = ψ.retract.comp φ.retract :=
  rfl

/-- Horizontal monoidal product `◃` restricted to `\mathbf{Poly}_R`. -/
def compPoly {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : RetractLens p q) (ψ : RetractLens r s) : RetractLens (p ◃ r) (q ◃ s) :=
  ⟨compLens φ.f ψ.f, compLens φ.retract ψ.retract,
    (LensHomotopy.ofEq (compLens_id p r).symm).trans
      ((compLensHomotopy φ.retract_comp ψ.retract_comp).trans
        (LensHomotopy.ofEq (compLens_comp φ.f φ.retract ψ.f ψ.retract).symm))⟩

/-- Forward lens of `RetractLens.compPoly φ ψ`. -/
@[simp, grind =]
theorem compPoly_f {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : RetractLens p q) (ψ : RetractLens r s) : (φ.compPoly ψ).f = compLens φ.f ψ.f := rfl

/-- Retraction lens of `RetractLens.compPoly φ ψ`. -/
@[simp, grind =]
theorem compPoly_retract {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₂, m₂, κ₂}}
    {r : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : RetractLens p q) (ψ : RetractLens r s) :
    (φ.compPoly ψ).retract = compLens φ.retract ψ.retract := rfl

end RetractLens

section ExpLens

variable {p : Poly.{ℓ₀, m₀, κ₀}} (r : Poly.{ℓ₂, m₂, κ₂})
  {q : Poly.{ℓ₁, m₁, κ₁}} (s : Poly.{ℓ₃, m₃, κ₃})

/-- Functorial action of `⇈` (`⇈Lens`): given `f : p ⇆ r` with left homotopy inverse `f' : r ⇆ p`
(`e : LensHomotopy (Lens.id p) (f.comp f')`) and a lens `g : q ⇆ s`, constructs `(p ⇈ q) ⇆ (r ⇈ s)`
as a specialization of `twExpLens`. -/
def expLens (f : p ⇆ r) (f' : r ⇆ p) (e : LensHomotopy (Lens.id p) (f.comp f'))
    (g : q ⇆ s) : (p ⇈ q) ⇆ (r ⇈ s) :=
  twExpLens p s (Lens.id p) (Lens.id r) f f' g e

/-- Definitional identification of `expLens` with `twExpLens` on identity lenses. -/
theorem expLens_eq_twExpLens (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s) :
    expLens r s f f' e g = twExpLens p s (Lens.id p) (Lens.id r) f f' g e := rfl

/-- Outer forward position of `(expLens r s f f' e g).onPos.obj x`. -/
@[simp, grind =]
theorem expLens_onPos_obj_fst (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s) (x : CompPos p q) :
    ((expLens r s f f' e g).onPos.obj x).fst = f.onPos.obj x.fst := rfl

/-- Inner forward position family of `(expLens r s f f' e g).onPos.obj x`. -/
@[simp, grind =]
theorem expLens_onPos_obj_snd (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s) (x : CompPos p q)
    (b' : r.B.obj (f.onPos.obj x.fst)) :
    ((expLens r s f f' e g).onPos.obj x).snd b' = g.onPos.obj (x.snd (f.onDir x.fst b')) := rfl

/-- Outer morphism component of `(expLens r s f f' e g).onPos.map u`. -/
@[simp, grind =]
theorem expLens_onPos_map_fst (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s) {x y : CompPos p q} (u : x ⟶ y) :
    ((expLens r s f f' e g).onPos.map u).fst = f.onPos.map u.fst := rfl

/-- Inner morphism component of `(expLens r s f f' e g).onPos.map u`. -/
@[simp, grind =]
theorem expLens_onPos_map_snd (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s) {x y : CompPos p q} (u : x ⟶ y)
    (b' : r.B.obj (f.onPos.obj x.fst)) :
    ((expLens r s f f' e g).onPos.map u).snd b' =
      g.onPos.map (u.snd (f.onDir x.fst b')) ≫
        eqToHom (congrArg (g.onPos.obj ∘ y.snd) (f.onDir_natural u.fst b')) := rfl

/-- Backward direction map of `expLens r s f f' e g`. -/
@[simp, grind =]
theorem expLens_onDir (f : p ⇆ r) (f' : r ⇆ p) (e : LensHomotopy (Lens.id p) (f.comp f'))
    (g : q ⇆ s) (x : CompPos p q)
    (Ϝ : (r ⇈ s).B.obj ((expLens r s f f' e g).onPos.obj x)) (b : p.B.obj x.fst) :
    (expLens r s f f' e g).onDir x Ϝ b =
      g.onDir (x.snd b)
        (s.B.map (eqToHom (congrArg (g.onPos.obj ∘ x.snd) (e.onDir_eq x.fst b).symm))
          (Ϝ (f'.onDir (f.onPos.obj x.fst) (p.B.map (e.onPosHom.app x.fst) b)))) := rfl

/-- `expLens` preserves Cartesianness whenever the retraction `f' : r ⇆ p` and second-argument lens
`g : q ⇆ s` are Cartesian. -/
theorem isCartesian_expLens (f : p ⇆ r) (f' : r ⇆ p)
    (e : LensHomotopy (Lens.id p) (f.comp f')) (g : q ⇆ s)
    (hf' : f'.IsCartesian) (hg : g.IsCartesian) :
    (expLens r s f f' e g).IsCartesian :=
  isCartesian_twExpLens p s (Lens.id p) (Lens.id r) f f' g e hf' hg

end ExpLens

/-- Specialization of `expLens` direction map when the first-argument retract is trivial
(`Lens.id p`, `Lens.id p`, `LensHomotopy.refl (Lens.id p)`). -/
@[simp high, grind =]
theorem expLens_id_refl_onDir (p : Poly.{ℓ₀, m₀, κ₀}) {q : Poly.{ℓ₁, m₁, κ₁}}
    (s : Poly.{ℓ₃, m₃, κ₃}) (g : q ⇆ s) (x : CompPos p q)
    (Ϝ : (p ⇈ s).B.obj
      ((expLens p s (Lens.id p) (Lens.id p) (LensHomotopy.refl (Lens.id p)) g).onPos.obj x))
    (b : p.B.obj x.fst) :
    (expLens p s (Lens.id p) (Lens.id p) (LensHomotopy.refl (Lens.id p)) g).onDir x Ϝ b =
      g.onDir (x.snd b) (Ϝ b) :=
  twExpLens_id_refl_onDir p s (Lens.id p) g x Ϝ b

/-- Functorial action `\mathbf{Poly}_R \times \mathbf{Poly} \to \mathbf{Poly}` of `⇈` packaged on a
`RetractLens`. -/
def RetractLens.expLens {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {q : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : RetractLens p r) (g : q ⇆ s) : (p ⇈ q) ⇆ (r ⇈ s) :=
  Papers.arxiv_2409_19176.expLens r s φ.f φ.retract φ.retract_comp g

/-- `RetractLens.expLens φ g` is Cartesian when `φ.retract` and `g` are Cartesian. -/
theorem RetractLens.isCartesian_expLens {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {q : Poly.{ℓ₁, m₁, κ₁}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : RetractLens p r) (g : q ⇆ s)
    (hφ : φ.retract.IsCartesian) (hg : g.IsCartesian) :
    (φ.expLens g).IsCartesian :=
  Papers.arxiv_2409_19176.isCartesian_expLens r s φ.f φ.retract φ.retract_comp g hφ hg

section PiRules

variable {u : Poly.{ℓ, m, κ}}

/-- Formation rule for `Π a : A, B a` in a polynomial universe `u` classified by `(u ⇈ u) ⇆ u`. -/
def piCode (π : (u ⇈ u) ⇆ u) (A : u.A) (B : u.B.obj A → u.A) : u.A := π.onPos.obj ⟨A, B⟩

/-- Elimination (application) rule for dependent function types classified by `π : (u ⇈ u) ⇆ u`. -/
def piApp (π : (u ⇈ u) ⇆ u) (A : u.A) (B : u.B.obj A → u.A)
    (f : u.B.obj (piCode π A B)) (a : u.B.obj A) : u.B.obj (B a) := π.onDir ⟨A, B⟩ f a

/-- Introduction (`λ`-abstraction) rule for `Π`-types classified by a Cartesian lens `π`. -/
noncomputable def piLam (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian)
    (A : u.A) (B : u.B.obj A → u.A) (f : ∀ a : u.B.obj A, u.B.obj (B a)) :
    u.B.obj (piCode π A B) := (hπ.onDirEquiv ⟨A, B⟩).symm f

/-- `β`-computation law `(λ x, f x) a = f a` for `Π`-types classified by a Cartesian lens `π`. -/
@[simp, grind =]
theorem pi_beta (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (f : ∀ a : u.B.obj A, u.B.obj (B a)) (a : u.B.obj A) :
    piApp π A B (piLam π hπ A B f) a = f a :=
  congrArg (fun g : ∀ x : u.B.obj A, u.B.obj (B x) ↦ g a)
    (hπ.onDir_onDirEquiv_symm (⟨A, B⟩ : CompPos u u) f)

/-- `η`-uniqueness law `(λ x, f x) = f` for `Π`-types classified by a Cartesian lens `π`. -/
@[simp, grind =]
theorem pi_eta (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) (A : u.A) (B : u.B.obj A → u.A)
    (f : u.B.obj (piCode π A B)) : piLam π hπ A B (piApp π A B f) = f :=
  hπ.onDirEquiv_symm_onDir (⟨A, B⟩ : CompPos u u) f

end PiRules

/-! ### Monoidal Action Lenses (`unitTwExp`, `unitExp`, `twExpCurry`, `expCurry`) -/

section UnitExp

variable (p : Poly.{ℓ, m, κ})

/-- Left-unit action lens `twExpPoly unitPoly unitPoly (Lens.id unitPoly) p ⇆ p` (`𝕪⇈[]`). -/
def unitTwExp : twExpPoly unitPoly unitPoly (Lens.id unitPoly) p ⇆ p where
  onPos := compUnitLeftOnPos p
  onDir _ b _ := b
  onDir_natural {_ _} u b := by
    funext _; change p.B.map (u.snd PUnit.unit ≫ eqToHom rfl) b = p.B.map (u.snd PUnit.unit) b; simp

/-- Forward position of `unitTwExp p`. -/
@[simp, grind =]
theorem unitTwExp_onPos_obj (x : CompPos unitPoly p) :
    (unitTwExp p).onPos.obj x = x.snd PUnit.unit := rfl

/-- Morphism map of `unitTwExp p`. -/
@[simp, grind =]
theorem unitTwExp_onPos_map {x y : CompPos unitPoly p} (u : x ⟶ y) :
    (unitTwExp p).onPos.map u = u.snd PUnit.unit := rfl

/-- Backward direction map of `unitTwExp p`. -/
@[simp, grind =]
theorem unitTwExp_onDir (x : CompPos unitPoly p) (b : p.B.obj (x.snd PUnit.unit))
    (d : unitPoly.B.obj x.fst) : (unitTwExp p).onDir x b d = b := rfl

/-- `unitTwExp p` is a Cartesian lens. -/
theorem isCartesian_unitTwExp : (unitTwExp p).IsCartesian := by
  rw [Lens.isCartesian_iff_biInvertible]
  exact fun _ ↦ ⟨⟨⟨fun Ϝ ↦ Ϝ PUnit.unit, fun _ ↦ rfl⟩, ⟨fun Ϝ ↦ Ϝ PUnit.unit, fun _ ↦ rfl⟩⟩⟩

/-- Left-unit action lens `(unitPoly ⇈ p) ⇆ p` (`𝕪⇈`). -/
def unitExp : (unitPoly ⇈ p) ⇆ p := unitTwExp p

/-- Definitional identification `unitExp p = unitTwExp p`. -/
theorem unitExp_eq_unitTwExp : unitExp p = unitTwExp p := rfl

/-- Forward position of `unitExp p`. -/
@[simp, grind =]
theorem unitExp_onPos_obj (x : CompPos unitPoly p) :
    (unitExp p).onPos.obj x = x.snd PUnit.unit := rfl

/-- Morphism map of `unitExp p`. -/
@[simp, grind =]
theorem unitExp_onPos_map {x y : CompPos unitPoly p} (u : x ⟶ y) :
    (unitExp p).onPos.map u = u.snd PUnit.unit := rfl

/-- Backward direction map of `unitExp p`. -/
@[simp, grind =]
theorem unitExp_onDir (x : CompPos unitPoly p) (b : p.B.obj (x.snd PUnit.unit))
    (d : unitPoly.B.obj x.fst) : (unitExp p).onDir x b d = b := rfl

/-- `unitExp p` is a Cartesian lens (`𝕪⇈Cart`). -/
theorem isCartesian_unitExp : (unitExp p).IsCartesian := isCartesian_unitTwExp p

end UnitExp

private theorem heq_curry_nat_hom
    {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₂, m₂, κ₂}} {t : Poly.{ℓ₄, m₄, κ₄}}
    {x y : CompPos (p ◃ r) t} (u : x ⟶ y)
    (b₀ : p.B.obj x.fst.fst) (b₁ : p.B.obj y.fst.fst) (hb : p.B.map u.fst.fst b₀ = b₁)
    (d₀ d₁ : r.B.obj (x.fst.snd b₀)) (hd : d₀ = d₁) (d' : r.B.obj (y.fst.snd b₁))
    (eL : y.snd ⟨p.B.map u.fst.fst b₀, r.B.map (u.fst.snd b₀) d₀⟩ = y.snd ⟨b₁, d'⟩) :
    let objy : CompPos p (twExpPoly r r (Lens.id r) t) :=
      ⟨y.fst.fst, fun b ↦ ⟨y.fst.snd b, fun d ↦ y.snd ⟨b, d⟩⟩⟩
    let N : (⟨x.fst.snd b₀, fun d ↦ x.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
        ⟨y.fst.snd b₁, fun d ↦ y.snd ⟨b₁, d⟩⟩ :=
      ({ fst := u.fst.snd b₀, snd := fun d ↦ u.snd ⟨b₀, d⟩ } :
          (⟨x.fst.snd b₀, fun d ↦ x.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
            ⟨y.fst.snd (p.B.map u.fst.fst b₀), fun d ↦ y.snd ⟨p.B.map u.fst.fst b₀, d⟩⟩) ≫
        eqToHom (congrArg objy.snd hb)
    ∀ (eR : y.snd ⟨b₁, r.B.map N.fst d₁⟩ = y.snd ⟨b₁, d'⟩),
      HEq (u.snd ⟨b₀, d₀⟩ ≫ eqToHom eL) (N.snd d₁ ≫ eqToHom eR) := by
  subst hb; subst hd; intro objy N eR
  have hN : N = { fst := u.fst.snd b₀, snd := fun d ↦ u.snd ⟨b₀, d⟩ } := by simp [N]
  have hNsnd : HEq (N.snd d₀) (u.snd ⟨b₀, d₀⟩) := by rw [hN]
  have hcod : r.B.map N.fst d₀ = r.B.map (u.fst.snd b₀) d₀ := by rw [hN]
  have hwrap : ∀ {a b₁ b₂ c : t.A} (m₁ : a ⟶ b₁) (m₂ : a ⟶ b₂)
      (_ : b₂ = b₁) (e₁ : b₁ = c) (e₂ : b₂ = c) (_ : HEq m₂ m₁),
      HEq (m₁ ≫ eqToHom e₁) (m₂ ≫ eqToHom e₂) := by
    rintro a b₁ _ c m₁ m₂ rfl rfl e₂ hm; cases eq_of_heq hm; simp
  exact hwrap (u.snd ⟨b₀, d₀⟩) (N.snd d₀)
    (congrArg (fun z ↦ y.snd ⟨p.B.map u.fst.fst b₀, z⟩) hcod) eL eR hNsnd

private theorem twExpCurry_eval_eq
    {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₂, m₂, κ₂}}
    {s : Poly.{ℓ₃, m₃, κ₃}} {t : Poly.{ℓ₄, m₄, κ₄}}
    (g : r ⇆ s) (x : CompPos (p ◃ r) t) (b₀ : p.B.obj x.fst.fst) {c : t.A}
    (Ϝ₀ : ∀ d : s.B.obj (g.onPos.obj (x.fst.snd b₀)),
      t.B.obj (x.snd ⟨b₀, g.onDir (x.fst.snd b₀) d⟩))
    {d₀ d₁ : s.B.obj (g.onPos.obj (x.fst.snd b₀))} (hd : d₀ = d₁)
    {m₀ : x.snd ⟨b₀, g.onDir (x.fst.snd b₀) d₀⟩ ⟶ c}
    {m₁ : x.snd ⟨b₀, g.onDir (x.fst.snd b₀) d₁⟩ ⟶ c} (hm : HEq m₀ m₁) :
    t.B.map m₀ (Ϝ₀ d₀) = t.B.map m₁ (Ϝ₀ d₁) := by
  subst hd; cases eq_of_heq hm; rfl

/-- Position functor `CompPos (p ◃ r) t ⥤ CompPos p (twExpPoly r s g t)` underlying currying of
polynomial exponentials. -/
def twExpCurryOnPos (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₂, m₂, κ₂})
    (s : Poly.{ℓ₃, m₃, κ₃}) (t : Poly.{ℓ₄, m₄, κ₄}) (g : r ⇆ s) :
    CompPos (p ◃ r) t ⥤ CompPos p (twExpPoly r s g t) where
  obj x := ⟨x.fst.fst, fun b ↦ ⟨x.fst.snd b, fun d ↦ x.snd ⟨b, d⟩⟩⟩
  map u := { fst := u.fst.fst, snd := fun b ↦ { fst := u.fst.snd b, snd := fun d ↦ u.snd ⟨b, d⟩ } }
  map_id x := by
    let objx : CompPos p (twExpPoly r s g t) :=
      ⟨x.fst.fst, fun b' ↦ ⟨x.fst.snd b', fun d ↦ x.snd ⟨b', d⟩⟩⟩
    refine CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_
    have hb : b = p.B.map (𝟙 x.fst.fst) b := by simp
    exact heq_compPosHom_eqToHom (p := r) (q := t) _ (congrArg objx.snd hb)
      (congrArg objx.snd hb) (heq_eqToHom_id (congrArg x.fst.snd hb)) fun d ↦
        heq_eqToHom_id (congrArg x.snd
          (by simp : (⟨b, d⟩ : (p ◃ r).B.obj x.fst) = (p ◃ r).B.map (𝟙 x.fst) ⟨b, d⟩))
  map_comp u v := by
    refine CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_
    exact heq_compPosHom_comp_eqToHom (p := r) (q := t) _ _ _ _ rfl
      (heq_comp_eqToHom_right (u.fst.snd b) (v.fst.snd (p.B.map u.fst.fst b)) _)
      fun d ↦ heq_comp_eqToHom_right (u.snd ⟨b, d⟩)
        (v.snd ⟨p.B.map u.fst.fst b, r.B.map (u.fst.snd b) d⟩) _

section TwExpCurry

variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
  (r : Poly.{ℓ₂, m₂, κ₂}) (s : Poly.{ℓ₃, m₃, κ₃}) (t : Poly.{ℓ₄, m₄, κ₄})
  (f : p ⇆ q) (g : r ⇆ s)

/-- Twisted-arrow currying lens
`twExpPoly (p ◃ r) (q ◃ s) (compLens f g) t ⇆ twExpPoly p q f (twExpPoly r s g t)` (`⇈[]Curry`). -/
def twExpCurry :
    twExpPoly (p ◃ r) (q ◃ s) (compLens f g) t ⇆ twExpPoly p q f (twExpPoly r s g t) where
  onPos := twExpCurryOnPos p r s t g
  onDir _ Ϝ bd := Ϝ bd.1 bd.2
  onDir_natural {x y} u Ϝ := by
    let x' : CompPos (p ◃ r) t := x; let y' : CompPos (p ◃ r) t := y; let u' : x' ⟶ y' := u
    funext (⟨b', d'⟩ : (q ◃ s).B.obj ((compLens f g).onPos.obj y'.fst))
    let M : (compLens f g).onPos.obj x'.fst ⟶ (compLens f g).onPos.obj y'.fst :=
      (compLens f g).onPos.map u'.fst
    let b₀' : q.B.obj (f.onPos.obj x'.fst.fst) :=
      q.B.map (Groupoid.inv (f.onPos.map u'.fst.fst)) b'
    let b₀ : p.B.obj x'.fst.fst := f.onDir x'.fst.fst b₀'
    let b₁ : p.B.obj y'.fst.fst := f.onDir y'.fst.fst b'
    have hb : p.B.map u'.fst.fst b₀ = b₁ := twExp_dir_eq f u'.fst.fst b'
    let objy : CompPos p (twExpPoly r s g t) := (twExpCurryOnPos p r s t g).obj y'
    let N : (⟨x'.fst.snd b₀, fun d ↦ x'.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
        ⟨y'.fst.snd b₁, fun d ↦ y'.snd ⟨b₁, d⟩⟩ :=
      ((twExpCurryOnPos p r s t g).map u').snd b₀ ≫ eqToHom (congrArg objy.snd hb)
    let d₀'_L : s.B.obj (g.onPos.obj (x'.fst.snd b₀)) := s.B.map ((Groupoid.inv M).snd b') d'
    let d₀'_R : s.B.obj (g.onPos.obj (x'.fst.snd b₀)) :=
      s.B.map (Groupoid.inv (g.onPos.map N.fst)) d'
    have hinv_eq : (Groupoid.inv M).snd b' = Groupoid.inv (g.onPos.map N.fst) := by
      apply groupoid_eq_inv_of_comp_eq_id
      have hNfst : N.fst = u'.fst.snd b₀ ≫ eqToHom (congrArg y'.fst.snd hb) :=
        (CompPos.comp_fst (p := r) (q := t)
          ({ fst := u'.fst.snd b₀, snd := fun d ↦ u'.snd ⟨b₀, d⟩ } :
            (⟨x'.fst.snd b₀, fun d ↦ x'.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
              ⟨y'.fst.snd (p.B.map u'.fst.fst b₀), fun d ↦ y'.snd ⟨p.B.map u'.fst.fst b₀, d⟩⟩)
          (eqToHom (congrArg objy.snd hb))).trans
          (congrArg (u'.fst.snd b₀ ≫ ·) (eqToHom_compPos_fst (p := r) (q := t)
            (congrArg objy.snd hb)))
      rw [CompPos.inv_snd (p := q) (q := s) M b', hNfst, g.onPos.map_comp, eqToHom_map]
      exact inv_comp_eqToHom_cancel (g.onPos.map (u'.fst.snd b₀))
        (congrArg (g.onPos.obj ∘ y'.fst.snd) (f.onDir_natural u'.fst.fst b₀'))
        (congrArg (fun z ↦ g.onPos.obj (y'.fst.snd (f.onDir y'.fst.fst z)))
          (q.map_map_inv (f.onPos.map u'.fst.fst) b').symm)
        (congrArg (g.onPos.obj ∘ y'.fst.snd) hb)
    have hd₀' : d₀'_L = d₀'_R := congrArg (fun ψ ↦ s.B.map ψ d') hinv_eq
    change t.B.map
        (u'.snd ⟨b₀, g.onDir (x'.fst.snd b₀) d₀'_L⟩ ≫
          eqToHom (congrArg y'.snd (twExp_dir_eq (compLens f g) u'.fst ⟨b', d'⟩)))
        (Ϝ b₀' d₀'_L) =
      t.B.map (N.snd (g.onDir (x'.fst.snd b₀) d₀'_R) ≫
          eqToHom (congrArg (fun d ↦ y'.snd ⟨b₁, d⟩) (twExp_dir_eq g N.fst d')))
        (Ϝ b₀' d₀'_R)
    exact twExpCurry_eval_eq g x' b₀ (Ϝ b₀') hd₀'
      (heq_curry_nat_hom u' b₀ b₁ hb (g.onDir (x'.fst.snd b₀) d₀'_L)
        (g.onDir (x'.fst.snd b₀) d₀'_R) (congrArg (g.onDir (x'.fst.snd b₀)) hd₀')
        (g.onDir (y'.fst.snd b₁) d')
        (congrArg y'.snd (twExp_dir_eq (compLens f g) u'.fst ⟨b', d'⟩))
        (congrArg (fun d ↦ y'.snd ⟨b₁, d⟩) (twExp_dir_eq g N.fst d')))

/-- Forward position of `twExpCurry p q r s t f g`. -/
@[simp, grind =]
theorem twExpCurry_onPos_obj (x : CompPos (p ◃ r) t) :
    (twExpCurry p q r s t f g).onPos.obj x =
      ⟨x.fst.fst, fun b ↦ ⟨x.fst.snd b, fun d ↦ x.snd ⟨b, d⟩⟩⟩ := rfl

/-- Outer morphism component of `(twExpCurry p q r s t f g).onPos.map u`. -/
@[simp, grind =]
theorem twExpCurry_onPos_map_fst {x y : CompPos (p ◃ r) t} (u : x ⟶ y) :
    ((twExpCurry p q r s t f g).onPos.map u).fst = u.fst.fst := rfl

/-- Inner morphism component of `(twExpCurry p q r s t f g).onPos.map u`. -/
@[simp, grind =]
theorem twExpCurry_onPos_map_snd {x y : CompPos (p ◃ r) t} (u : x ⟶ y) (b : p.B.obj x.fst.fst) :
    ((twExpCurry p q r s t f g).onPos.map u).snd b =
      { fst := u.fst.snd b, snd := fun d ↦ u.snd ⟨b, d⟩ } := rfl

/-- Backward direction map of `twExpCurry p q r s t f g`. -/
@[simp, grind =]
theorem twExpCurry_onDir (x : CompPos (p ◃ r) t)
    (Ϝ : (twExpPoly p q f (twExpPoly r s g t)).B.obj
      ((twExpCurry p q r s t f g).onPos.obj x))
    (bd : (q ◃ s).B.obj ((compLens f g).onPos.obj x.fst)) :
    (twExpCurry p q r s t f g).onDir x Ϝ bd = Ϝ bd.1 bd.2 := rfl

/-- `twExpCurry` is a Cartesian lens. -/
theorem isCartesian_twExpCurry : (twExpCurry p q r s t f g).IsCartesian := by
  rw [Lens.isCartesian_iff_biInvertible]
  exact fun _ ↦ ⟨⟨⟨fun k b' d' ↦ k ⟨b', d'⟩, fun _ ↦ rfl⟩,
    ⟨fun k b' d' ↦ k ⟨b', d'⟩, fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl⟩⟩⟩

end TwExpCurry

section ExpCurry

variable (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) (t : Poly.{ℓ₂, m₂, κ₂})

/-- Dependent currying lens `((p ◃ r) ⇈ t) ⇆ (p ⇈ (r ⇈ t))` (`⇈Curry`). -/
def expCurry : ((p ◃ r) ⇈ t) ⇆ (p ⇈ (r ⇈ t)) where
  onPos := twExpCurryOnPos p r r t (Lens.id r)
  onDir _ Ϝ bd := Ϝ bd.1 bd.2
  onDir_natural {x y} u Ϝ := by
    let x' : CompPos (p ◃ r) t := x
    let y' : CompPos (p ◃ r) t := y
    let u' : x' ⟶ y' := u
    funext (⟨b', d'⟩ : (p ◃ r).B.obj y'.fst)
    let b₀ : p.B.obj x'.fst.fst := p.B.map (Groupoid.inv u'.fst.fst) b'
    have hb : p.B.map u'.fst.fst b₀ = b' := p.map_map_inv u'.fst.fst b'
    let objy : CompPos p (r ⇈ t) := (twExpCurryOnPos p r r t (Lens.id r)).obj y'
    let N : (⟨x'.fst.snd b₀, fun d ↦ x'.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
        ⟨y'.fst.snd b', fun d ↦ y'.snd ⟨b', d⟩⟩ :=
      ((twExpCurryOnPos p r r t (Lens.id r)).map u').snd b₀ ≫ eqToHom (congrArg objy.snd hb)
    let d₀_L : r.B.obj (x'.fst.snd b₀) := r.B.map ((Groupoid.inv u'.fst).snd b') d'
    let d₀_R : r.B.obj (x'.fst.snd b₀) := r.B.map (Groupoid.inv N.fst) d'
    have hinv_eq : (Groupoid.inv u'.fst).snd b' = Groupoid.inv N.fst := by
      apply groupoid_eq_inv_of_comp_eq_id
      have hNfst : N.fst = u'.fst.snd b₀ ≫ eqToHom (congrArg y'.fst.snd hb) :=
        (CompPos.comp_fst (p := r) (q := t)
          ({ fst := u'.fst.snd b₀, snd := fun d ↦ u'.snd ⟨b₀, d⟩ } :
            (⟨x'.fst.snd b₀, fun d ↦ x'.snd ⟨b₀, d⟩⟩ : CompPos r t) ⟶
              ⟨y'.fst.snd (p.B.map u'.fst.fst b₀), fun d ↦ y'.snd ⟨p.B.map u'.fst.fst b₀, d⟩⟩)
          (eqToHom (congrArg objy.snd hb))).trans
          (congrArg (u'.fst.snd b₀ ≫ ·) (eqToHom_compPos_fst (p := r) (q := t)
            (congrArg objy.snd hb)))
      rw [hNfst, CompPos.inv_snd (p := p) (q := r) u'.fst b']
      have h_id_r : u'.fst.snd b₀ = u'.fst.snd b₀ ≫ eqToHom rfl := by simp
      have hlhs : eqToHom (congrArg y'.fst.snd (p.map_map_inv u'.fst.fst b').symm) ≫
          Groupoid.inv (u'.fst.snd b₀) =
        eqToHom (congrArg y'.fst.snd (p.map_map_inv u'.fst.fst b').symm) ≫
          Groupoid.inv (u'.fst.snd b₀ ≫ eqToHom rfl) := by rw [← h_id_r]
      rw [hlhs]
      exact inv_comp_eqToHom_cancel (u'.fst.snd b₀) rfl
        (congrArg y'.fst.snd (p.map_map_inv u'.fst.fst b').symm) (congrArg y'.fst.snd hb)
    have hd₀ : d₀_L = d₀_R := congrArg (fun ψ ↦ r.B.map ψ d') hinv_eq
    change t.B.map
        (u'.snd ⟨b₀, d₀_L⟩ ≫ eqToHom (congrArg y'.snd ((p ◃ r).map_map_inv u'.fst ⟨b', d'⟩)))
        (Ϝ b₀ d₀_L) =
      t.B.map (N.snd d₀_R ≫ eqToHom (congrArg (fun d ↦ y'.snd ⟨b', d⟩) (r.map_map_inv N.fst d')))
        (Ϝ b₀ d₀_R)
    exact twExpCurry_eval_eq (Lens.id r) x' b₀ (Ϝ b₀) hd₀
      (heq_curry_nat_hom u' b₀ b' hb d₀_L d₀_R hd₀ d'
        (congrArg y'.snd ((p ◃ r).map_map_inv u'.fst ⟨b', d'⟩))
        (congrArg (fun d ↦ y'.snd ⟨b', d⟩) (r.map_map_inv N.fst d')))

/-- Forward position of `expCurry p r t`. -/
@[simp, grind =]
theorem expCurry_onPos_obj (x : CompPos (p ◃ r) t) :
    (expCurry p r t).onPos.obj x =
      ⟨x.fst.fst, fun b ↦ ⟨x.fst.snd b, fun d ↦ x.snd ⟨b, d⟩⟩⟩ := rfl

/-- Outer morphism component of `(expCurry p r t).onPos.map u`. -/
@[simp, grind =]
theorem expCurry_onPos_map_fst {x y : CompPos (p ◃ r) t} (u : x ⟶ y) :
    ((expCurry p r t).onPos.map u).fst = u.fst.fst := rfl

/-- Inner morphism component of `(expCurry p r t).onPos.map u`. -/
@[simp, grind =]
theorem expCurry_onPos_map_snd {x y : CompPos (p ◃ r) t} (u : x ⟶ y) (b : p.B.obj x.fst.fst) :
    ((expCurry p r t).onPos.map u).snd b =
      { fst := u.fst.snd b, snd := fun d ↦ u.snd ⟨b, d⟩ } := rfl

/-- Backward direction map of `expCurry p r t`. -/
@[simp, grind =]
theorem expCurry_onDir (x : CompPos (p ◃ r) t)
    (Ϝ : (p ⇈ (r ⇈ t)).B.obj ((expCurry p r t).onPos.obj x)) (bd : (p ◃ r).B.obj x.fst) :
    (expCurry p r t).onDir x Ϝ bd = Ϝ bd.1 bd.2 := rfl

/-- `expCurry p r t` is a Cartesian lens (`⇈CurryCart`). -/
theorem isCartesian_expCurry : (expCurry p r t).IsCartesian := by
  rw [Lens.isCartesian_iff_biInvertible]
  exact fun _ ↦ ⟨⟨⟨fun k b d ↦ k ⟨b, d⟩, fun _ ↦ rfl⟩,
    ⟨fun k b d ↦ k ⟨b, d⟩, fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl⟩⟩⟩

end ExpCurry

/-! ### Colax Monoidal Lenses (`twExpUnit`, `expUnit`, `twExpDistr`, `expDistr`) -/

section ColaxUnit

/-- Colax counit lens `twExpPoly p q f unitPoly ⇆ unitPoly` (`⇈[]𝕪`). -/
def twExpUnit (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q) :
    twExpPoly p q f unitPoly ⇆ unitPoly :=
  ⟨{ obj := fun _ ↦ UnitPos.tt, map := fun _ ↦ PUnit.unit }, fun _ _ _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩

/-- Forward position of `twExpUnit p q f`. -/
@[simp, grind =]
theorem twExpUnit_onPos_obj (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q)
    (x : CompPos p unitPoly) : (twExpUnit p q f).onPos.obj x = UnitPos.tt := rfl

/-- Morphism map of `twExpUnit p q f`. -/
@[simp, grind =]
theorem twExpUnit_onPos_map (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q)
    {x y : CompPos p unitPoly} (u : x ⟶ y) : (twExpUnit p q f).onPos.map u = PUnit.unit := rfl

/-- Backward direction map of `twExpUnit p q f`. -/
@[simp, grind =]
theorem twExpUnit_onDir (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q)
    (x : CompPos p unitPoly) (u : PUnit) (d : q.B.obj (f.onPos.obj x.fst)) :
    (twExpUnit p q f).onDir x u d = PUnit.unit := rfl

/-- `twExpUnit p q f` is a Cartesian lens. -/
theorem isCartesian_twExpUnit (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (f : p ⇆ q) :
    (twExpUnit p q f).IsCartesian := by
  rw [Lens.isCartesian_iff_biInvertible]
  exact fun _ ↦ ⟨⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩, ⟨fun _ ↦ PUnit.unit, fun _ ↦ rfl⟩⟩⟩

/-- Colax counit lens `(p ⇈ unitPoly) ⇆ unitPoly` (`⇈𝕪`). -/
def expUnit (p : Poly.{ℓ, m, κ}) : (p ⇈ unitPoly) ⇆ unitPoly := twExpUnit p p (Lens.id p)

/-- Definitional identification `expUnit p = twExpUnit p p (Lens.id p)`. -/
theorem expUnit_eq_twExpUnit (p : Poly.{ℓ, m, κ}) : expUnit p = twExpUnit p p (Lens.id p) := rfl

/-- Forward position of `expUnit p`. -/
@[simp, grind =]
theorem expUnit_onPos_obj (p : Poly.{ℓ, m, κ}) (x : CompPos p unitPoly) :
    (expUnit p).onPos.obj x = UnitPos.tt := rfl

/-- Morphism map of `expUnit p`. -/
@[simp, grind =]
theorem expUnit_onPos_map (p : Poly.{ℓ, m, κ}) {x y : CompPos p unitPoly} (u : x ⟶ y) :
    (expUnit p).onPos.map u = PUnit.unit := rfl

/-- Backward direction map of `expUnit p`. -/
@[simp, grind =]
theorem expUnit_onDir (p : Poly.{ℓ, m, κ}) (x : CompPos p unitPoly) (u : PUnit)
    (b : p.B.obj x.fst) : (expUnit p).onDir x u b = PUnit.unit := rfl

/-- `expUnit p` is a Cartesian lens (`⇈𝕪Cart`). -/
theorem isCartesian_expUnit (p : Poly.{ℓ, m, κ}) : (expUnit p).IsCartesian :=
  isCartesian_twExpUnit p p (Lens.id p)

end ColaxUnit

/-! ### Twisted-Arrow and Ordinary Distributor Lenses (`twExpDistr`, `expDistr`) -/

section DistrHelpers

private theorem heq_distr_comp_inner.{u, v} {C : Type u} [Category.{v} C]
    {a b₁ b₂ c₁ c₁' d₁ d₂ d₃ : C}
    {m : a ⟶ c₁} (e₁ : c₁ = d₁) (u₀ : a ⟶ b₁) (e₂ : b₁ = b₂)
    (v₁ : b₁ ⟶ c₁') (v₂ : b₂ ⟶ d₂) (e₃ : d₂ = d₃)
    (hc : c₁' = d₂) (hd₃ : d₃ = d₁)
    (hm : HEq m (u₀ ≫ v₁)) (hv : HEq v₁ v₂) :
    HEq (m ≫ eqToHom e₁) ((u₀ ≫ eqToHom e₂) ≫ (v₂ ≫ eqToHom e₃)) := by
  subst e₁; subst e₂; subst hc; subst e₃; subst hd₃
  cases eq_of_heq hm; cases eq_of_heq hv; simp

private theorem heq_twExpDistr_k1_eval.{u₀, v₀, w₀, u₁, v₁, w₁, u₃, v₃, w₃, u₄, v₄, w₄}
    {p : Poly.{u₀, v₀, w₀}} {q : Poly.{u₁, v₁, w₁}}
    {s : Poly.{u₃, v₃, w₃}} {t : Poly.{u₄, v₄, w₄}}
    (f : p ⇆ q) {x y : CompPos p (s ◃ t)} (u : x ⟶ y)
    (k₁ : (twExpPoly p q f s).B.obj ⟨x.fst, fun b ↦ (x.snd b).fst⟩)
    (c : q.B.obj (f.onPos.obj x.fst)) :
    HEq (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c))
      ((twExpPoly p q f s).B.map
        ({ fst := u.fst, snd := fun b ↦ (u.snd b).fst } :
          (⟨x.fst, fun b ↦ (x.snd b).fst⟩ : CompPos p s) ⟶ ⟨y.fst, fun b ↦ (y.snd b).fst⟩)
        k₁ (q.B.map (f.onPos.map u.fst) c)) := by
  rw [twExpPoly_B_map_apply]; dsimp only
  have hc : q.B.map (Groupoid.inv (f.onPos.map u.fst)) (q.B.map (f.onPos.map u.fst) c) = c :=
    q.map_inv_map (f.onPos.map u.fst) c
  have hb : p.B.map u.fst (f.onDir x.fst c) = f.onDir y.fst (q.B.map (f.onPos.map u.fst) c) :=
    f.onDir_natural u.fst c
  have haux : ∀ (c₀ : q.B.obj (f.onPos.obj x.fst)) (_ : c₀ = c)
      (b₁ : p.B.obj y.fst) (_ : p.B.map u.fst (f.onDir x.fst c) = b₁)
      (hdir : p.B.map u.fst (f.onDir x.fst c₀) = b₁),
      HEq (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c))
        (s.B.map ((u.snd (f.onDir x.fst c₀)).fst ≫
          eqToHom (congrArg (fun b ↦ (y.snd b).fst) hdir)) (k₁ c₀)) := by
    rintro c₀ rfl b₁ rfl _; simp
  exact haux _ hc _ hb (twExp_dir_eq f u.fst (q.B.map (f.onPos.map u.fst) c))

private theorem heq_distr_onDir_snd.{u₀, v₀, w₀, u₃, v₃, w₃, u₄, v₄, w₄}
    {p : Poly.{u₀, v₀, w₀}} {s : Poly.{u₃, v₃, w₃}} {t : Poly.{u₄, v₄, w₄}}
    {x y : CompPos p (s ◃ t)} (u : x ⟶ y)
    (b₀ : p.B.obj x.fst) (b' : p.B.obj y.fst) (hb : p.B.map u.fst b₀ = b')
    (σ₀ : s.B.obj (x.snd b₀).fst) (σ_R : s.B.obj (y.snd b').fst)
    (hσ : HEq (s.B.map (u.snd b₀).fst σ₀) σ_R)
    (e_mid : (y.snd (p.B.map u.fst b₀)).snd (s.B.map (u.snd b₀).fst σ₀) = (y.snd b').snd σ_R)
    (e_end : (y.snd b').snd σ_R = (y.snd b').snd σ_R)
    (z₀ : t.B.obj ((x.snd b₀).snd σ₀)) :
    HEq (t.B.map ((u.snd b₀ ≫ eqToHom (congrArg y.snd hb)).snd σ₀) z₀)
      (t.B.map (((u.snd b₀).snd σ₀ ≫ eqToHom e_mid) ≫ eqToHom e_end) z₀) := by
  subst hb; cases eq_of_heq hσ
  have hm : u.snd b₀ ≫ eqToHom (rfl : y.snd (p.B.map u.fst b₀) = y.snd (p.B.map u.fst b₀)) =
      u.snd b₀ := by simp
  have haux : ∀ (φ : x.snd b₀ ⟶ y.snd (p.B.map u.fst b₀)) (_ : φ = u.snd b₀)
      (em : (y.snd (p.B.map u.fst b₀)).snd (s.B.map (u.snd b₀).fst σ₀) =
        (y.snd (p.B.map u.fst b₀)).snd (s.B.map (u.snd b₀).fst σ₀))
      (ee : (y.snd (p.B.map u.fst b₀)).snd (s.B.map (u.snd b₀).fst σ₀) =
        (y.snd (p.B.map u.fst b₀)).snd (s.B.map (u.snd b₀).fst σ₀)),
      HEq (t.B.map (φ.snd σ₀) z₀)
        (t.B.map (((u.snd b₀).snd σ₀ ≫ eqToHom em) ≫ eqToHom ee) z₀) := by
    rintro _ rfl _ _; simp
  exact haux _ hm e_mid e_end

private theorem pi_sigma_distr_bijective.{u₁, u₂, v₁, v₂}
    {C : Type u₁} {D : Type u₂} (eqv : D ≃ C)
    (S : C → Type v₁) (T : ∀ c : C, S c → Type v₂) :
    Function.Bijective
      (fun (k : Σ k₁ : ∀ c : C, S c, ∀ d : D, T (eqv d) (k₁ (eqv d))) (d : D) ↦
        (⟨k.1 (eqv d), k.2 d⟩ : Σ σ : S (eqv d), T (eqv d) σ)) := by
  rw [← nonempty_biInvertible_iff_bijective]
  let invK₁ : (∀ d : D, Σ σ : S (eqv d), T (eqv d) σ) → ∀ c : C, S c :=
    fun Ϝ c ↦ eqv.apply_symm_apply c ▸ (Ϝ (eqv.symm c)).1
  have hK₁ : ∀ (Ϝ : ∀ d : D, Σ σ : S (eqv d), T (eqv d) σ) (d : D),
      invK₁ Ϝ (eqv d) = (Ϝ d).1 := by
    intro Ϝ d; dsimp [invK₁]
    have haux : ∀ (d₀ : D) (_ : d₀ = d) (he : eqv d₀ = eqv d),
        (he ▸ (Ϝ d₀).1 : S (eqv d)) = (Ϝ d).1 := by rintro _ rfl _; rfl
    exact haux _ (eqv.symm_apply_apply d) _
  let invFun : (∀ d : D, Σ σ : S (eqv d), T (eqv d) σ) →
      Σ k₁ : ∀ c : C, S c, ∀ d : D, T (eqv d) (k₁ (eqv d)) :=
    fun Ϝ ↦ ⟨invK₁ Ϝ, fun d ↦ (hK₁ Ϝ d).symm ▸ (Ϝ d).2⟩
  refine ⟨IsoData.toBiInvertible ⟨invFun, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨k₁, k₂⟩
    have hk₁_eq : invK₁ (fun d ↦ ⟨k₁ (eqv d), k₂ d⟩) = k₁ := by
      funext c; dsimp [invK₁]
      have haux : ∀ (c₀ : C) (hc₀ : c₀ = c), (hc₀ ▸ k₁ c₀ : S c) = k₁ c := by rintro _ rfl; rfl
      exact haux _ (eqv.apply_symm_apply c)
    refine Sigma.ext hk₁_eq (Function.hfunext rfl fun d₁ d₂ hd ↦ ?_)
    cases hd
    have hpt : ∀ (k₁' : ∀ c : C, S c) (_ : k₁' = k₁) (hp : k₁' (eqv d₁) = k₁ (eqv d₁)),
        HEq (hp.symm ▸ k₂ d₁ : T (eqv d₁) (k₁' (eqv d₁))) (k₂ d₁) := by rintro _ rfl _; rfl
    exact hpt _ hk₁_eq (hK₁ (fun d ↦ ⟨k₁ (eqv d), k₂ d⟩) d₁)
  · intro Ϝ; funext d
    rcases h_eq : Ϝ d with ⟨σ, τ⟩
    have h₁ : invK₁ Ϝ (eqv d) = σ := (hK₁ Ϝ d).trans (congrArg Sigma.fst h_eq)
    refine Sigma.ext h₁ ?_; dsimp [invFun]
    have haux : ∀ (s₀ : S (eqv d)) (hs : s₀ = (Ϝ d).1) (_ : s₀ = σ),
        HEq (hs.symm ▸ (Ϝ d).2 : T (eqv d) s₀) τ := by
      rintro _ rfl hs'; rw [h_eq] at hs' ⊢
    exact haux _ (hK₁ Ϝ d) h₁

end DistrHelpers

/-- Coherence equality for the inner morphism of `twExpDistrOnPos` on `CompPos q t`. -/
theorem twExpDistr_map_cod_eq
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {s : Poly.{ℓ₃, m₃, κ₃}} {t : Poly.{ℓ₄, m₄, κ₄}}
    (f : p ⇆ q) {x y : CompPos p (s ◃ t)} (u : x ⟶ y)
    (k₁ : (twExpPoly p q f s).B.obj ⟨x.fst, fun b ↦ (x.snd b).fst⟩)
    (c : q.B.obj (f.onPos.obj x.fst)) :
    (y.snd (p.B.map u.fst (f.onDir x.fst c))).snd
        (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c)) =
      (y.snd (f.onDir y.fst (q.B.map (f.onPos.map u.fst) c))).snd
        ((twExpPoly p q f s).B.map
          ({ fst := u.fst, snd := fun b ↦ (u.snd b).fst } :
            (⟨x.fst, fun b ↦ (x.snd b).fst⟩ : CompPos p s) ⟶ ⟨y.fst, fun b ↦ (y.snd b).fst⟩)
          k₁ (q.B.map (f.onPos.map u.fst) c)) := by
  have haux : ∀ (b₁ b₂ : p.B.obj y.fst) (_ : b₁ = b₂)
      (σ₁ : s.B.obj (y.snd b₁).fst) (σ₂ : s.B.obj (y.snd b₂).fst) (_ : HEq σ₁ σ₂),
      (y.snd b₁).snd σ₁ = (y.snd b₂).snd σ₂ := by
    rintro b₁ _ rfl σ₁ σ₂ hσ; cases eq_of_heq hσ; rfl
  exact haux _ _ (f.onDir_natural u.fst c) _ _ (heq_twExpDistr_k1_eval f u k₁ c)

/-- Position functor underlying the twisted-arrow distributor lens `twExpDistr`. -/
def twExpDistrOnPos (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
    (s : Poly.{ℓ₃, m₃, κ₃}) (t : Poly.{ℓ₄, m₄, κ₄}) (f : p ⇆ q) (g : q ⇆ r) :
    CompPos p (s ◃ t) ⥤ CompPos (twExpPoly p q f s) (twExpPoly q r g t) where
  obj x := ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩,
    fun k₁ ↦ ⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩⟩
  map {x _} u :=
    { fst := { fst := u.fst, snd := fun b ↦ (u.snd b).fst }
      snd := fun k₁ ↦ { fst := f.onPos.map u.fst, snd := fun c ↦
        (u.snd (f.onDir x.fst c)).snd (k₁ c) ≫ eqToHom (twExpDistr_map_cod_eq f u k₁ c) } }
  map_id x := by
    let P₁ := twExpPoly p q f s; let P₂ := twExpPoly q r g t
    let X : CompPos P₁ P₂ := ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩,
      fun k₁ ↦ ⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩⟩
    have hfst : ({ fst := (𝟙 x : x ⟶ x).fst, snd := fun b ↦ ((𝟙 x : x ⟶ x).snd b).fst } :
        X.fst ⟶ X.fst) = 𝟙 X.fst := by
      refine CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_; dsimp only
      have hid_fst : ((𝟙 x : x ⟶ x).snd b).fst =
          eqToHom (congrArg (fun z ↦ (x.snd z).fst) (by simp : b = p.B.map (𝟙 x.fst) b)) :=
        eqToHom_compPos_fst (p := s) (q := t)
          (congrArg x.snd (by simp : b = p.B.map (𝟙 x.fst) b))
      exact (heq_of_eq hid_fst).trans ((heq_eqToHom_id _).trans
        ((heq_of_eq (CompPos.id_snd X.fst b)).trans (heq_eqToHom_id _)).symm)
    refine CompPosHom.ext_of_fst_heq hfst fun k₁ ↦ ?_
    rw [CompPos.id_snd]
    have hab : X.snd k₁ = X.snd (P₁.B.map
        ({ fst := (𝟙 x : x ⟶ x).fst, snd := fun b ↦ ((𝟙 x : x ⟶ x).snd b).fst } :
          X.fst ⟶ X.fst) k₁) := by rw [hfst, P₁.B.map_id, types_id_apply]
    refine heq_compPosHom_eqToHom (p := q) (q := t) _ hab _
      (heq_of_eq (f.onPos.map_id x.fst)) fun c ↦ ?_; dsimp only
    have hsnd : HEq (((𝟙 x : x ⟶ x).snd (f.onDir x.fst c)).snd (k₁ c))
        (𝟙 ((x.snd (f.onDir x.fst c)).snd (k₁ c))) :=
      eqToHom_compPos_snd (p := s) (q := t)
        (congrArg x.snd (by simp : f.onDir x.fst c = p.B.map (𝟙 x.fst) (f.onDir x.fst c))) (k₁ c)
    have hb_id : (x.snd (f.onDir x.fst c)).snd (k₁ c) =
        (x.snd (p.B.map (𝟙 x.fst) (f.onDir x.fst c))).snd
          (s.B.map ((𝟙 x : x ⟶ x).snd (f.onDir x.fst c)).fst (k₁ c)) := by
      have h1 : f.onDir x.fst c = p.B.map (𝟙 x.fst) (f.onDir x.fst c) := by simp
      have h2 : ((𝟙 x : x ⟶ x).snd (f.onDir x.fst c)).fst =
          eqToHom (congrArg (fun z ↦ (x.snd z).fst) h1) :=
        eqToHom_compPos_fst (p := s) (q := t) (congrArg x.snd h1)
      have haux : ∀ (b₁ b₂ : p.B.obj x.fst) (hb : b₁ = b₂) (σ : s.B.obj (x.snd b₁).fst),
          (x.snd b₁).snd σ =
            (x.snd b₂).snd (s.B.map (eqToHom (congrArg (fun z ↦ (x.snd z).fst) hb)) σ) := by
        rintro b₁ _ rfl σ; simp
      exact (haux _ _ h1 (k₁ c)).trans
        (congrArg (fun φ ↦ (x.snd (p.B.map (𝟙 x.fst) (f.onDir x.fst c))).snd (s.B.map φ (k₁ c)))
          h2.symm)
    have hcomp : ∀ {a b d : t.A} (_ : a = b) {m : a ⟶ b} (e : b = d) (_ : HEq m (𝟙 a)),
        HEq (m ≫ eqToHom e) (𝟙 a) := by rintro a _ _ rfl m rfl hm; cases eq_of_heq hm; simp
    exact hcomp hb_id _ hsnd
  map_comp {x y z} u v := by
    let P₁ := twExpPoly p q f s; let P₂ := twExpPoly q r g t
    let X : CompPos P₁ P₂ := ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩,
      fun k₁ ↦ ⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩⟩
    let Y : CompPos P₁ P₂ := ⟨⟨y.fst, fun b ↦ (y.snd b).fst⟩,
      fun k₁ ↦ ⟨f.onPos.obj y.fst, fun c ↦ (y.snd (f.onDir y.fst c)).snd (k₁ c)⟩⟩
    let Z : CompPos P₁ P₂ := ⟨⟨z.fst, fun b ↦ (z.snd b).fst⟩,
      fun k₁ ↦ ⟨f.onPos.obj z.fst, fun c ↦ (z.snd (f.onDir z.fst c)).snd (k₁ c)⟩⟩
    let U₁ : X.fst ⟶ Y.fst := { fst := u.fst, snd := fun b ↦ (u.snd b).fst }
    let V₁ : Y.fst ⟶ Z.fst := { fst := v.fst, snd := fun b ↦ (v.snd b).fst }
    let UV₁ : X.fst ⟶ Z.fst := { fst := (u ≫ v).fst, snd := fun b ↦ ((u ≫ v).snd b).fst }
    have hfst : UV₁ = U₁ ≫ V₁ := by
      refine CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_
      dsimp only [UV₁, U₁, V₁]; rw [CompPos.comp_snd, CompPos.comp_snd]
      exact (compPosHom_comp_eqToHom_fst (p := s) (q := t)
        (u.snd b) (v.snd (p.B.map u.fst b)) _).trans (heq_comp_eqToHom_right _ _ _).symm
    refine CompPosHom.ext_of_fst_heq hfst fun k₁ ↦ ?_
    rw [CompPos.comp_snd]
    have hd : Z.snd (P₁.B.map UV₁ k₁) = Z.snd (P₁.B.map (U₁ ≫ V₁) k₁) := by rw [hfst]
    refine heq_compPosHom_comp_eqToHom (p := q) (q := t) _ _ _ _ hd
      (heq_of_eq (f.onPos.map_comp u.fst v.fst)) fun c ↦ ?_; dsimp only
    let c' : q.B.obj (f.onPos.obj y.fst) := q.B.map (f.onPos.map u.fst) c
    have hm : HEq (((u ≫ v).snd (f.onDir x.fst c)).snd (k₁ c))
        ((u.snd (f.onDir x.fst c)).snd (k₁ c) ≫
          (v.snd (p.B.map u.fst (f.onDir x.fst c))).snd
            (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c))) :=
      compPosHom_comp_eqToHom_snd (p := s) (q := t)
        (u.snd (f.onDir x.fst c)) (v.snd (p.B.map u.fst (f.onDir x.fst c))) _ (k₁ c)
    have hcv :
        ((z.snd (p.B.map v.fst (p.B.map u.fst (f.onDir x.fst c)))).snd
          (s.B.map (v.snd (p.B.map u.fst (f.onDir x.fst c))).fst
            (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c))) =
          (z.snd (p.B.map v.fst (f.onDir y.fst c'))).snd
            (s.B.map (v.snd (f.onDir y.fst c')).fst (P₁.B.map U₁ k₁ c'))) ∧
        HEq ((v.snd (p.B.map u.fst (f.onDir x.fst c))).snd
            (s.B.map (u.snd (f.onDir x.fst c)).fst (k₁ c)))
          ((v.snd (f.onDir y.fst c')).snd (P₁.B.map U₁ k₁ c')) := by
      have haux : ∀ (b₁ b₂ : p.B.obj y.fst) (_ : b₁ = b₂)
          (σ₁ : s.B.obj (y.snd b₁).fst) (σ₂ : s.B.obj (y.snd b₂).fst) (_ : HEq σ₁ σ₂),
          ((z.snd (p.B.map v.fst b₁)).snd (s.B.map (v.snd b₁).fst σ₁) =
            (z.snd (p.B.map v.fst b₂)).snd (s.B.map (v.snd b₂).fst σ₂)) ∧
          HEq ((v.snd b₁).snd σ₁) ((v.snd b₂).snd σ₂) := by
        rintro b₁ _ rfl σ₁ σ₂ hσ'; cases eq_of_heq hσ'; exact ⟨rfl, HEq.rfl⟩
      exact haux _ _ (f.onDir_natural u.fst c) _ _ (heq_twExpDistr_k1_eval f u k₁ c)
    have hd₃ :
        (z.snd (f.onDir z.fst (q.B.map (f.onPos.map v.fst) c'))).snd
          (P₁.B.map V₁ (P₁.B.map U₁ k₁) (q.B.map (f.onPos.map v.fst) c')) =
        (z.snd (f.onDir z.fst (q.B.map (f.onPos.map (u ≫ v).fst) c))).snd
          (P₁.B.map UV₁ k₁ (q.B.map (f.onPos.map (u ≫ v).fst) c)) := by
      have hP₁ : P₁.B.map V₁ (P₁.B.map U₁ k₁) = P₁.B.map UV₁ k₁ := by rw [hfst, P₁.B.map_comp]; rfl
      have hq_comp : q.B.map (f.onPos.map v.fst) c' = q.B.map (f.onPos.map (u ≫ v).fst) c := by
        dsimp only [c']; rw [CompPos.comp_fst, f.onPos.map_comp, q.B.map_comp, types_comp_apply]
      rw [hP₁, hq_comp]
    exact heq_distr_comp_inner _ _ _ _ _ _ hcv.1 hd₃ hm hcv.2

section TwExpDistr

variable (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
  (s : Poly.{ℓ₃, m₃, κ₃}) (t : Poly.{ℓ₄, m₄, κ₄}) (f : p ⇆ q) (g : q ⇆ r)

/-- Twisted-arrow colax distributor lens
`twExpPoly p r (f.comp g) (s ◃ t) ⇆ (twExpPoly p q f s ◃ twExpPoly q r g t)` (`⇈[]Distr`). -/
def twExpDistr :
    twExpPoly p r (f.comp g) (s ◃ t) ⇆ (twExpPoly p q f s ◃ twExpPoly q r g t) where
  onPos := twExpDistrOnPos p q r s t f g
  onDir x k d := ⟨k.1 (g.onDir (f.onPos.obj x.fst) d), k.2 d⟩
  onDir_natural {x y} u k := by
    let x' : CompPos p (s ◃ t) := x; let y' : CompPos p (s ◃ t) := y; let u' : x' ⟶ y' := u
    rcases k with ⟨k₁, k₂⟩; funext (d' : r.B.obj (g.onPos.obj (f.onPos.obj y'.fst)))
    let d₀ : r.B.obj (g.onPos.obj (f.onPos.obj x'.fst)) :=
      r.B.map (Groupoid.inv (g.onPos.map (f.onPos.map u'.fst))) d'
    let c' : q.B.obj (f.onPos.obj y'.fst) := g.onDir (f.onPos.obj y'.fst) d'
    let c₀ : q.B.obj (f.onPos.obj x'.fst) := q.B.map (Groupoid.inv (f.onPos.map u'.fst)) c'
    have hc₀ : c₀ = g.onDir (f.onPos.obj x'.fst) d₀ := by
      apply (q.map_bijective (f.onPos.map u'.fst)).injective
      dsimp only [c₀, c', d₀]; rw [q.map_map_inv, g.onDir_natural, r.map_map_inv]
    let b₀ : p.B.obj x'.fst := f.onDir x'.fst (g.onDir (f.onPos.obj x'.fst) d₀)
    let b' : p.B.obj y'.fst := f.onDir y'.fst c'
    have hb : p.B.map u'.fst b₀ = b' := twExp_dir_eq (f.comp g) u'.fst d'
    let M_st : x'.snd b₀ ⟶ y'.snd b' := u'.snd b₀ ≫ eqToHom (congrArg y'.snd hb)
    let U₁ : (⟨x'.fst, fun b ↦ (x'.snd b).fst⟩ : CompPos p s) ⟶
        ⟨y'.fst, fun b ↦ (y'.snd b).fst⟩ := { fst := u'.fst, snd := fun b ↦ (u'.snd b).fst }
    change (⟨s.B.map M_st.fst (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)),
        t.B.map (M_st.snd (k₁ (g.onDir (f.onPos.obj x'.fst) d₀))) (k₂ d₀)⟩ :
          (s ◃ t).B.obj (y'.snd b')) =
      ⟨(twExpPoly p q f s).B.map U₁ k₁ c',
        t.B.map (((u'.snd b₀).snd (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)) ≫
            eqToHom (twExpDistr_map_cod_eq f u' k₁ (g.onDir (f.onPos.obj x'.fst) d₀))) ≫
          eqToHom (congrArg
            (fun z ↦ (y'.snd (f.onDir y'.fst z)).snd ((twExpPoly p q f s).B.map U₁ k₁ z))
            (twExp_dir_eq g (f.onPos.map u'.fst) d'))) (k₂ d₀)⟩
    have h1 : s.B.map M_st.fst (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)) =
        (twExpPoly p q f s).B.map U₁ k₁ c' := by
      have hm_fst : M_st.fst =
          (u'.snd b₀).fst ≫ eqToHom (congrArg CompPos.fst (congrArg y'.snd hb)) := by
        dsimp only [M_st]; rw [CompPos.comp_fst, eqToHom_compPos_fst (p := s) (q := t)]
      have hU₁ : (twExpPoly p q f s).B.map U₁ k₁ c' =
          s.B.map ((u'.snd (f.onDir x'.fst c₀)).fst ≫
            eqToHom (congrArg (fun b ↦ (y'.snd b).fst) (twExp_dir_eq f u'.fst c'))) (k₁ c₀) := rfl
      have haux : ∀ (φ : (x'.snd b₀).fst ⟶ (y'.snd b').fst)
          (_ : φ = (u'.snd b₀).fst ≫ eqToHom (congrArg CompPos.fst (congrArg y'.snd hb)))
          (c₁ : q.B.obj (f.onPos.obj x'.fst)) (_ : c₁ = g.onDir (f.onPos.obj x'.fst) d₀)
          (hdir : p.B.map u'.fst (f.onDir x'.fst c₁) = b'),
          s.B.map φ (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)) =
            s.B.map ((u'.snd (f.onDir x'.fst c₁)).fst ≫
              eqToHom (congrArg (fun b ↦ (y'.snd b).fst) hdir)) (k₁ c₁) := by
        rintro _ rfl _ rfl _; rfl
      exact (haux M_st.fst hm_fst c₀ hc₀ (twExp_dir_eq f u'.fst c')).trans hU₁.symm
    refine Sigma.ext h1 ?_
    have hq_eq : q.B.map (f.onPos.map u'.fst) (g.onDir (f.onPos.obj x'.fst) d₀) = c' :=
      twExp_dir_eq g (f.onPos.map u'.fst) d'
    have h2 : ∀ (c₂ : q.B.obj (f.onPos.obj y'.fst)) (hc₂ : c₂ = c')
        (_ : HEq (s.B.map (u'.snd b₀).fst (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)))
          ((twExpPoly p q f s).B.map U₁ k₁ c₂))
        (e_mid : (y'.snd (p.B.map u'.fst b₀)).snd
            (s.B.map (u'.snd b₀).fst (k₁ (g.onDir (f.onPos.obj x'.fst) d₀))) =
          (y'.snd (f.onDir y'.fst c₂)).snd ((twExpPoly p q f s).B.map U₁ k₁ c₂)),
        HEq (t.B.map ((u'.snd b₀ ≫ eqToHom (congrArg y'.snd hb)).snd
            (k₁ (g.onDir (f.onPos.obj x'.fst) d₀))) (k₂ d₀))
          (t.B.map (((u'.snd b₀).snd (k₁ (g.onDir (f.onPos.obj x'.fst) d₀)) ≫ eqToHom e_mid) ≫
            eqToHom (congrArg
              (fun z ↦ (y'.snd (f.onDir y'.fst z)).snd ((twExpPoly p q f s).B.map U₁ k₁ z)) hc₂))
            (k₂ d₀)) := by
      rintro _ rfl hσ_eval e_mid
      exact heq_distr_onDir_snd u' b₀ b' hb (k₁ (g.onDir (f.onPos.obj x'.fst) d₀))
        ((twExpPoly p q f s).B.map U₁ k₁ c') hσ_eval e_mid rfl (k₂ d₀)
    exact h2 _ hq_eq (heq_twExpDistr_k1_eval f u' k₁ (g.onDir (f.onPos.obj x'.fst) d₀))
      (twExpDistr_map_cod_eq f u' k₁ (g.onDir (f.onPos.obj x'.fst) d₀))

/-- Forward position of `twExpDistr p q r s t f g`. -/
@[simp, grind =]
theorem twExpDistr_onPos_obj (x : CompPos p (s ◃ t)) :
    (twExpDistr p q r s t f g).onPos.obj x =
      ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩,
        fun k₁ ↦ ⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩⟩ := rfl

/-- Outer morphism component of `(twExpDistr p q r s t f g).onPos.map u`. -/
@[simp, grind =]
theorem twExpDistr_onPos_map_fst {x y : CompPos p (s ◃ t)} (u : x ⟶ y) :
    ((twExpDistr p q r s t f g).onPos.map u).fst =
      { fst := u.fst, snd := fun b ↦ (u.snd b).fst } := rfl

/-- Inner morphism component of `(twExpDistr p q r s t f g).onPos.map u`. -/
@[simp, grind =]
theorem twExpDistr_onPos_map_snd {x y : CompPos p (s ◃ t)} (u : x ⟶ y)
    (k₁ : (twExpPoly p q f s).B.obj ⟨x.fst, fun b ↦ (x.snd b).fst⟩) :
    ((twExpDistr p q r s t f g).onPos.map u).snd k₁ =
      { fst := f.onPos.map u.fst, snd := fun c ↦
        (u.snd (f.onDir x.fst c)).snd (k₁ c) ≫ eqToHom (twExpDistr_map_cod_eq f u k₁ c) } := rfl

/-- Backward direction map of `twExpDistr p q r s t f g`. -/
@[simp, grind =]
theorem twExpDistr_onDir (x : CompPos p (s ◃ t))
    (k : (twExpPoly p q f s ◃ twExpPoly q r g t).B.obj ((twExpDistr p q r s t f g).onPos.obj x))
    (d : r.B.obj (g.onPos.obj (f.onPos.obj x.fst))) :
    (twExpDistr p q r s t f g).onDir x k d = ⟨k.1 (g.onDir (f.onPos.obj x.fst) d), k.2 d⟩ := rfl

/-- `twExpDistr p q r s t f g` is Cartesian whenever `g : q ⇆ r` is Cartesian. -/
theorem isCartesian_twExpDistr (hg : g.IsCartesian) :
    (twExpDistr p q r s t f g).IsCartesian := fun x ↦
  pi_sigma_distr_bijective (hg.onDirEquiv (f.onPos.obj x.fst))
    (fun c ↦ s.B.obj (x.snd (f.onDir x.fst c)).fst)
    (fun c σ ↦ t.B.obj ((x.snd (f.onDir x.fst c)).snd σ))

end TwExpDistr

section ExpDistr

variable (p : Poly.{ℓ₀, m₀, κ₀}) (s : Poly.{ℓ₁, m₁, κ₁}) (t : Poly.{ℓ₂, m₂, κ₂})

/-- Colax distributor lens `(p ⇈ (s ◃ t)) ⇆ ((p ⇈ s) ◃ (p ⇈ t))` (`⇈Distr`). -/
def expDistr : (p ⇈ (s ◃ t)) ⇆ ((p ⇈ s) ◃ (p ⇈ t)) :=
  twExpDistr p p p s t (Lens.id p) (Lens.id p)

/-- Definitional identification `expDistr p s t = twExpDistr p p p s t (Lens.id p) (Lens.id p)`. -/
theorem expDistr_eq_twExpDistr :
    expDistr p s t = twExpDistr p p p s t (Lens.id p) (Lens.id p) := rfl

/-- Forward position of `expDistr p s t`. -/
@[simp, grind =]
theorem expDistr_onPos_obj (x : CompPos p (s ◃ t)) :
    (expDistr p s t).onPos.obj x =
      ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩, fun k₁ ↦ ⟨x.fst, fun b ↦ (x.snd b).snd (k₁ b)⟩⟩ := rfl

/-- Outer morphism component of `(expDistr p s t).onPos.map u`. -/
@[simp, grind =]
theorem expDistr_onPos_map_fst {x y : CompPos p (s ◃ t)} (u : x ⟶ y) :
    ((expDistr p s t).onPos.map u).fst = { fst := u.fst, snd := fun b ↦ (u.snd b).fst } := rfl

/-- Inner morphism component of `(expDistr p s t).onPos.map u`. -/
@[simp, grind =]
theorem expDistr_onPos_map_snd {x y : CompPos p (s ◃ t)} (u : x ⟶ y)
    (k₁ : (p ⇈ s).B.obj ⟨x.fst, fun b ↦ (x.snd b).fst⟩) :
    ((expDistr p s t).onPos.map u).snd k₁ =
      { fst := u.fst, snd := fun b ↦
        (u.snd b).snd (k₁ b) ≫ eqToHom (twExpDistr_map_cod_eq (Lens.id p) u k₁ b) } := rfl

/-- Backward direction map of `expDistr p s t`. -/
@[simp, grind =]
theorem expDistr_onDir (x : CompPos p (s ◃ t))
    (k : ((p ⇈ s) ◃ (p ⇈ t)).B.obj ((expDistr p s t).onPos.obj x)) (b : p.B.obj x.fst) :
    (expDistr p s t).onDir x k b = ⟨k.1 b, k.2 b⟩ := rfl

/-- `expDistr p s t` is a Cartesian lens (`⇈DistrCart`), expressing the type-theoretic distributive
law of `Π`-types over `Σ`-types. -/
theorem isCartesian_expDistr : (expDistr p s t).IsCartesian :=
  isCartesian_twExpDistr p p p s t (Lens.id p) (Lens.id p) (Lens.IsCartesian.id p)

end ExpDistr

end Papers.arxiv_2409_19176
