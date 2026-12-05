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

public import Papers.arxiv_2409_19176.Exponential

/-!
# Polynomial Distributors, Induced Exponential Diagrams, and Distributive Laws

This module formalizes distributors `(p ◃ r) ⇆ (s ◃ q)` between groupoid-enriched polynomial
functors, unpacked distributor homotopies (`EqDistributor`), the canonical translation
`twExpToDistributor` (`⇈→Distributor`) from lenses out of the twisted-arrow exponential
`twExpPoly p q f r` to distributors, strict compatibility of `twExpToDistributor` with distributor
functoriality (`distrLens`), the two distributor compositions (`distrComp1`, `distrComp2`), and
the two distributor identities (`distrId1`, `distrId2`), the four induced Cartesian diagrams into
a univalent polynomial universe (`inducedDL1`–`inducedDL4`), and the self-distributive law theorem
(`IsDistributiveLaw`, `isDistributiveLaw_putativeDistrLaw`, `distrLaw1`–`distrLaw4`) for univalent
polynomial universes closed under `⊤`, `Σ`, and `Π` types, all formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_19176.EqDistributor`,
  `Papers.arxiv_2409_19176.eqDistributorEquivLensHomotopy`: unpacked 2-cells between
  distributors `(p ◃ r) ⇆ (s ◃ q)` and their equivalence with `LensHomotopy`.
* `Papers.arxiv_2409_19176.twExpToDistributor`, `Papers.arxiv_2409_19176.putativeDistrLaw`,
  `Papers.arxiv_2409_19176.twExpToDistributorHomotopy`,
  `Papers.arxiv_2409_19176.apTwExpToDistributor`: conversion from `twExpPoly p q f r ⇆ s` to
  `(p ◃ r) ⇆ (s ◃ q)`, the candidate distributive law from `(u ⇈ u) ⇆ u`, and 2-functoriality.
* `Papers.arxiv_2409_19176.distrLens`, `Papers.arxiv_2409_19176.twExpToDistributorLens`,
  `Papers.arxiv_2409_19176.distrLens_twExpToDistributor`,
  `Papers.arxiv_2409_19176.distrComp1`, `Papers.arxiv_2409_19176.twExpToDistributorComp1`,
  `Papers.arxiv_2409_19176.distrComp1_twExpToDistributor`,
  `Papers.arxiv_2409_19176.distrComp2`, `Papers.arxiv_2409_19176.twExpToDistributorComp2`,
  `Papers.arxiv_2409_19176.distrComp2_twExpToDistributor`,
  `Papers.arxiv_2409_19176.distrId1`,
  `Papers.arxiv_2409_19176.distrId1_eq_twExpToDistributor`,
  `Papers.arxiv_2409_19176.distrId2`,
  `Papers.arxiv_2409_19176.distrId2_eq_twExpToDistributor`: distributor operations and strict
  twisted-arrow pre-images.
* `Papers.arxiv_2409_19176.inducedDL1`–`Papers.arxiv_2409_19176.inducedDL4`,
  `Papers.arxiv_2409_19176.IsDistributiveLaw`,
  `Papers.arxiv_2409_19176.isDistributiveLaw_putativeDistrLaw`,
  `Papers.arxiv_2409_19176.distrLaw1`–`Papers.arxiv_2409_19176.distrLaw4`: induced Cartesian
  diagrams, distributive laws, and self-distributivity of univalent polynomial universes.

## Source correspondence

* Section 4 (`main.tex`, lines 784–850), Section 4.2 (`main.tex`, lines 919–963), and Appendix D,
  module `prod` (`main.tex`, lines 1885–1895, 1994–2358) of `arXiv:2409.19176`:
  `putativeDistrLaw` (`distrLaw?`), `EqDistributor`, `twExpToDistributor` (`⇈→Distributor`),
  `distrLens`, `twExpToDistributorLens` (`⇈→DistributorLens`), `distrLens_twExpToDistributor`
  (`⇈→DistributorLens≡`), `distrComp1`, `twExpToDistributorComp1` (`⇈→DistributorComp1`),
  `distrComp1_twExpToDistributor` (`⇈→DistributorComp1≡`), `distrComp2`,
  `twExpToDistributorComp2` (`⇈→DistributorComp2`), `distrComp2_twExpToDistributor`
  (`⇈→DistributorComp2≡`), `distrId1`, `distrId2`, `distrId1_eq_twExpToDistributor`
  (`⇈→DistributorId1≡`), `distrId2_eq_twExpToDistributor` (`⇈→DistributorId2≡`),
  `apTwExpToDistributor` (`ap⇈→Distributor`), `inducedDL1`–`inducedDL4`, and
  `distrLaw1`–`distrLaw4`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

universe ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃ ℓ₄ m₄ κ₄ ℓ₅ m₅ κ₅ ℓ₆ m₆ κ₆ ℓ₇ m₇ κ₇ ℓ m κ

/-! ### Private Groupoid, `CompPosHom`, and `Lens` Extensionality Helpers -/

private theorem heq_eqToHom_id {C : Type ℓ} [Category.{m} C] {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 a) := by cases h; simp

private theorem eqToHom_compPos_fst {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y : CompPos p q} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CompPos.fst h) := by cases h; rfl

private theorem eqToHom_compPos_snd {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y : CompPos p q} (h : x = y) (b : p.B.obj x.fst) :
    HEq ((eqToHom h).snd b) (𝟙 (x.snd b)) := by
  cases h; rw [eqToHom_refl, CompPos.id_snd]; exact heq_eqToHom_id _

private theorem comp_eqToHom_self {C : Type ℓ} [Category.{m} C] {a b : C} (φ : a ⟶ b)
    (e : b = b) : φ ≫ eqToHom e = φ := by simp

private theorem heq_hom_comp_eqToHom {C : Type ℓ} [Category.{m} C] {a b₁ b₂ c₁ c₂ : C}
    (φ₁ : a ⟶ b₁) (φ₂ : a ⟶ b₂) (e₁ : b₁ = c₁) (e₂ : b₂ = c₂)
    (hb : b₁ = b₂) (hc : c₁ = c₂) (hφ : HEq φ₁ φ₂) :
    HEq (φ₁ ≫ eqToHom e₁) (φ₂ ≫ eqToHom e₂) := by
  subst hb; subst e₁; subst hc; cases eq_of_heq hφ; simp

private theorem heq_comp_eqToHom_id_eqToHom {C : Type ℓ} [Category.{m} C] {a b c₁ c₂ d₁ d₂ : C}
    (φ : a ⟶ b) (eL : b = c₁) (e₁ : b = d₁) (ψ : d₁ ⟶ d₂) (hd₂ : d₁ = d₂) (hψ : HEq ψ (𝟙 d₁))
    (e₂ : d₂ = c₂) (hc : c₁ = c₂) :
    HEq (φ ≫ eqToHom eL) ((φ ≫ eqToHom e₁) ≫ ψ ≫ eqToHom e₂) := by
  subst eL; subst e₁; subst hd₂; subst hc; cases eq_of_heq hψ; simp

private theorem lens_ext_heq {P : Poly.{ℓ₀, m₀, κ₀}} {Q : Poly.{ℓ₁, m₁, κ₁}} {L₁ L₂ : P ⇆ Q}
    (hobj : ∀ x : P.A, L₁.onPos.obj x = L₂.onPos.obj x)
    (hmap : ∀ {x y : P.A} (u : x ⟶ y), HEq (L₁.onPos.map u) (L₂.onPos.map u))
    (hdir : ∀ (x : P.A) (d₁ : Q.B.obj (L₁.onPos.obj x)) (d₂ : Q.B.obj (L₂.onPos.obj x)),
      HEq d₁ d₂ → L₁.onDir x d₁ = L₂.onDir x d₂) :
    L₁ = L₂ := by
  have haux : ∀ {a₁ a₂ b₁ b₂ : Q.A} (ha : a₁ = a₂) (hb : b₁ = b₂) (m₁ : a₁ ⟶ b₁) (m₂ : a₂ ⟶ b₂),
      HEq m₁ m₂ → m₁ = eqToHom ha ≫ m₂ ≫ eqToHom hb.symm := by
    rintro a₁ _ b₁ _ rfl rfl m₁ m₂ hm; cases eq_of_heq hm; simp
  have hF : L₁.onPos = L₂.onPos :=
    CategoryTheory.Functor.ext hobj fun x y u ↦ haux (hobj x) (hobj y) _ _ (hmap u)
  refine Lens.ext hF (Function.hfunext rfl fun x₁ x₂ hx ↦ ?_)
  cases hx
  exact Function.hfunext (congrArg Q.B.obj (hobj x₁)) fun d₁ d₂ hd ↦ heq_of_eq (hdir x₁ d₁ d₂ hd)

private theorem heq_twExp_eval_natural {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} (f : p ⇆ q) {x y : CompPos p r} (u : x ⟶ y)
    (Ϝ : (twExpPoly p q f r).B.obj x) (d : q.B.obj (f.onPos.obj x.fst)) :
    HEq (r.B.map (u.snd (f.onDir x.fst d)) (Ϝ d))
      ((twExpPoly p q f r).B.map u Ϝ (q.B.map (f.onPos.map u.fst) d)) := by
  rw [twExpPoly_B_map_apply]
  have hd : q.B.map (Groupoid.inv (f.onPos.map u.fst)) (q.B.map (f.onPos.map u.fst) d) = d :=
    q.map_inv_map (f.onPos.map u.fst) d
  have hb : p.B.map u.fst (f.onDir x.fst d) = f.onDir y.fst (q.B.map (f.onPos.map u.fst) d) :=
    f.onDir_natural u.fst d
  have haux : ∀ (d₀ : q.B.obj (f.onPos.obj x.fst)) (_ : d₀ = d)
      (b₁ : p.B.obj y.fst) (_ : p.B.map u.fst (f.onDir x.fst d) = b₁)
      (hdir : p.B.map u.fst (f.onDir x.fst d₀) = b₁),
      HEq (r.B.map (u.snd (f.onDir x.fst d)) (Ϝ d))
        (r.B.map (u.snd (f.onDir x.fst d₀) ≫ eqToHom (congrArg y.snd hdir)) (Ϝ d₀)) := by
    rintro d₀ rfl b₁ rfl _; simp
  exact haux _ hd _ hb (twExp_dir_eq f u.fst (q.B.map (f.onPos.map u.fst) d))

private theorem compLensOnPos_id_map {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₁, m₁, κ₁}}
    {x y : CompPos p r} (u : x ⟶ y) :
    (compLensOnPos (Lens.id p) (Lens.id r)).map u = u := by
  refine CompPosHom.ext_of_fst_heq rfl fun b ↦ heq_of_eq ?_
  change u.snd b ≫ eqToHom rfl = u.snd b; simp

/-! ### Unpacked Distributor Homotopies (`EqDistributor`) -/

/-- Unpacked homotopy (2-cell) between parallel distributors `f g : (p ◃ r) ⇆ (s ◃ q)`,
resolving a `LensHomotopy f g` into outer position morphisms `fstHom` in `s.A`, inner position
morphisms `sndHom` in `q.A`, naturality of the assembled `CompPosHom` family, and compatibility
with the backward direction maps `f.onDir` and `g.onDir`. -/
structure EqDistributor (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
    (r : Poly.{ℓ₂, m₂, κ₂}) (s : Poly.{ℓ₃, m₃, κ₃}) (f g : (p ◃ r) ⇆ (s ◃ q)) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃) where
  /-- Outer position morphism component in `s.A` at `⟨a, γ⟩`. -/
  fstHom : ∀ (a : p.A) (γ : p.B.obj a → r.A),
    (f.onPos.obj ⟨a, γ⟩).fst ⟶ (g.onPos.obj ⟨a, γ⟩).fst
  /-- Inner position morphism component in `q.A` at `⟨a, γ⟩` and `x`. -/
  sndHom : ∀ (a : p.A) (γ : p.B.obj a → r.A) (x : s.B.obj (f.onPos.obj ⟨a, γ⟩).fst),
    (f.onPos.obj ⟨a, γ⟩).snd x ⟶ (g.onPos.obj ⟨a, γ⟩).snd (s.B.map (fstHom a γ) x)
  /-- Naturality of the assembled `CompPosHom` with respect to morphisms in `CompPos p r`. -/
  naturality : ∀ {z₁ z₂ : CompPos p r} (u : z₁ ⟶ z₂),
    f.onPos.map u ≫ ({ fst := fstHom z₂.fst z₂.snd, snd := sndHom z₂.fst z₂.snd } :
        f.onPos.obj z₂ ⟶ g.onPos.obj z₂) =
      ({ fst := fstHom z₁.fst z₁.snd, snd := sndHom z₁.fst z₁.snd } :
          f.onPos.obj z₁ ⟶ g.onPos.obj z₁) ≫ g.onPos.map u
  /-- Coherence between backward direction maps and fiber transport along `fstHom` and
  `sndHom`. -/
  onDir_eq : ∀ (a : p.A) (γ : p.B.obj a → r.A)
    (x : s.B.obj (f.onPos.obj ⟨a, γ⟩).fst) (y : q.B.obj ((f.onPos.obj ⟨a, γ⟩).snd x)),
    f.onDir ⟨a, γ⟩ ⟨x, y⟩ =
      g.onDir ⟨a, γ⟩ ⟨s.B.map (fstHom a γ) x, q.B.map (sndHom a γ x) y⟩

section EqDistributorAPI

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} {f g : (p ◃ r) ⇆ (s ◃ q)}

/-- Pack an `EqDistributor` witness into a `LensHomotopy`. -/
def EqDistributor.toLensHomotopy (e : EqDistributor p q r s f g) : LensHomotopy f g where
  onPosHom :=
    { app z := { fst := e.fstHom z.fst z.snd, snd := e.sndHom z.fst z.snd }
      naturality {_ _} u := e.naturality u }
  onDir_eq z xy := e.onDir_eq z.fst z.snd xy.1 xy.2

/-- Outer position morphism of `EqDistributor.toLensHomotopy`. -/
@[simp, grind =] theorem EqDistributor.toLensHomotopy_onPosHom_app_fst
    (e : EqDistributor p q r s f g) (z : CompPos p r) :
    (e.toLensHomotopy.onPosHom.app z).fst = e.fstHom z.fst z.snd := rfl

/-- Inner position morphism of `EqDistributor.toLensHomotopy`. -/
@[simp, grind =] theorem EqDistributor.toLensHomotopy_onPosHom_app_snd
    (e : EqDistributor p q r s f g) (z : CompPos p r) (x : s.B.obj (f.onPos.obj z).fst) :
    (e.toLensHomotopy.onPosHom.app z).snd x = e.sndHom z.fst z.snd x := rfl

/-- Unpack a `LensHomotopy` between parallel distributors into an `EqDistributor` witness. -/
def LensHomotopy.toEqDistributor (h : LensHomotopy f g) : EqDistributor p q r s f g where
  fstHom a γ := (h.onPosHom.app ⟨a, γ⟩).fst
  sndHom a γ x := (h.onPosHom.app ⟨a, γ⟩).snd x
  naturality u := h.onPosHom.naturality u
  onDir_eq a γ x y := h.onDir_eq ⟨a, γ⟩ ⟨x, y⟩

/-- Outer position morphism of `LensHomotopy.toEqDistributor`. -/
@[simp, grind =] theorem LensHomotopy.toEqDistributor_fstHom
    (h : LensHomotopy f g) (a : p.A) (γ : p.B.obj a → r.A) :
    h.toEqDistributor.fstHom a γ = (h.onPosHom.app ⟨a, γ⟩).fst := rfl

/-- Inner position morphism of `LensHomotopy.toEqDistributor`. -/
@[simp, grind =] theorem LensHomotopy.toEqDistributor_sndHom (h : LensHomotopy f g) (a : p.A)
    (γ : p.B.obj a → r.A) (x : s.B.obj (f.onPos.obj ⟨a, γ⟩).fst) :
    h.toEqDistributor.sndHom a γ x = (h.onPosHom.app ⟨a, γ⟩).snd x := rfl

/-- Left round-trip identity for `EqDistributor.toLensHomotopy` and
`LensHomotopy.toEqDistributor`. -/
@[simp, grind =] theorem EqDistributor.toLensHomotopy_toEqDistributor
    (e : EqDistributor p q r s f g) : e.toLensHomotopy.toEqDistributor = e := by cases e; rfl

/-- Right round-trip identity for `LensHomotopy.toEqDistributor` and
`EqDistributor.toLensHomotopy`. -/
@[simp, grind =] theorem LensHomotopy.toEqDistributor_toLensHomotopy (h : LensHomotopy f g) :
    h.toEqDistributor.toLensHomotopy = h := by ext z; rfl

/-- Canonical equivalence between unpacked distributor homotopies `EqDistributor p q r s f g` and
lens homotopies `LensHomotopy f g`. -/
def eqDistributorEquivLensHomotopy : EqDistributor p q r s f g ≃ LensHomotopy f g where
  toFun := EqDistributor.toLensHomotopy
  invFun := LensHomotopy.toEqDistributor
  left_inv := EqDistributor.toLensHomotopy_toEqDistributor
  right_inv := LensHomotopy.toEqDistributor_toLensHomotopy

/-- Forward evaluation of `eqDistributorEquivLensHomotopy`. -/
@[simp, grind =] theorem eqDistributorEquivLensHomotopy_apply (e : EqDistributor p q r s f g) :
    eqDistributorEquivLensHomotopy e = e.toLensHomotopy := rfl

/-- Inverse evaluation of `eqDistributorEquivLensHomotopy`. -/
@[simp, grind =] theorem eqDistributorEquivLensHomotopy_symm_apply (h : LensHomotopy f g) :
    eqDistributorEquivLensHomotopy.symm h = h.toEqDistributor := rfl

end EqDistributorAPI

namespace EqDistributor

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}

/-- Extensionality for `EqDistributor` via equality of outer and inner position morphisms. -/
theorem ext {f g : (p ◃ r) ⇆ (s ◃ q)} {e₁ e₂ : EqDistributor p q r s f g}
    (hfst : ∀ (a : p.A) (γ : p.B.obj a → r.A), e₁.fstHom a γ = e₂.fstHom a γ)
    (hsnd : ∀ (a : p.A) (γ : p.B.obj a → r.A) (x : s.B.obj (f.onPos.obj ⟨a, γ⟩).fst),
      HEq (e₁.sndHom a γ x) (e₂.sndHom a γ x)) :
    e₁ = e₂ :=
  eqDistributorEquivLensHomotopy.injective <|
    LensHomotopy.ext_app fun z ↦ CompPosHom.ext_of_fst_heq (hfst z.fst z.snd) (hsnd z.fst z.snd)

/-- Reflexive `EqDistributor` witness on a distributor `f : (p ◃ r) ⇆ (s ◃ q)`. -/
def refl (f : (p ◃ r) ⇆ (s ◃ q)) : EqDistributor p q r s f f :=
  (LensHomotopy.refl f).toEqDistributor

/-- Turn a strict equality `f = g` of distributors into an `EqDistributor` witness. -/
def ofEq {f g : (p ◃ r) ⇆ (s ◃ q)} (h : f = g) : EqDistributor p q r s f g :=
  (LensHomotopy.ofEq h).toEqDistributor

/-- Symmetry of unpacked distributor homotopies. -/
def symm {f g : (p ◃ r) ⇆ (s ◃ q)} (e : EqDistributor p q r s f g) : EqDistributor p q r s g f :=
  e.toLensHomotopy.symm.toEqDistributor

/-- Vertical composition (transitivity) of unpacked distributor homotopies. -/
def trans {f g h : (p ◃ r) ⇆ (s ◃ q)} (e₁ : EqDistributor p q r s f g)
    (e₂ : EqDistributor p q r s g h) : EqDistributor p q r s f h :=
  (e₁.toLensHomotopy.trans e₂.toLensHomotopy).toEqDistributor

end EqDistributor

/-! ### Twisted-Arrow Exponential to Distributor (`twExpToDistributor`, `putativeDistrLaw`) -/

/-- Position functor `CompPos p r ⥤ CompPos s q` underlying `twExpToDistributor`. -/
def twExpToDistributorOnPos {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} {f : p ⇆ q} (g : twExpPoly p q f r ⇆ s) :
    CompPos p r ⥤ CompPos s q where
  obj x := ⟨g.onPos.obj x, fun _ ↦ f.onPos.obj x.fst⟩
  map u := { fst := g.onPos.map u, snd := fun _ ↦ f.onPos.map u.fst }
  map_id x := by
    refine CompPosHom.ext_of_fst_heq (g.onPos.map_id x) fun _ ↦ ?_
    rw [CompPos.id_fst, f.onPos.map_id, CompPos.id_snd, eqToHom_refl]
  map_comp u v := by
    refine CompPosHom.ext_of_fst_heq (g.onPos.map_comp u v) fun _ ↦ ?_
    rw [CompPos.comp_fst, f.onPos.map_comp, CompPos.comp_snd, eqToHom_refl, Category.comp_id]

/-- Canonical conversion (`⇈→Distributor`) turning a lens `g : twExpPoly p q f r ⇆ s` out of a
twisted-arrow exponential into a distributor `(p ◃ r) ⇆ (s ◃ q)`. -/
def twExpToDistributor {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} {f : p ⇆ q} (g : twExpPoly p q f r ⇆ s) :
    (p ◃ r) ⇆ (s ◃ q) where
  onPos := twExpToDistributorOnPos g
  onDir x dd := ⟨f.onDir x.fst dd.2, g.onDir x dd.1 dd.2⟩
  onDir_natural {x _} u dd := by
    rcases dd with ⟨d', d⟩
    refine Sigma.ext (f.onDir_natural u.fst d) ?_
    exact (heq_twExp_eval_natural f u (g.onDir x d') d).trans
      (heq_of_eq (congrFun (g.onDir_natural u d') (q.B.map (f.onPos.map u.fst) d)))

section TwExpToDistributorAPI

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
  {s : Poly.{ℓ₃, m₃, κ₃}} {f : p ⇆ q} {h k : twExpPoly p q f r ⇆ s}

/-- Forward position of `twExpToDistributor g` at `x : CompPos p r`. -/
@[simp, grind =] theorem twExpToDistributor_onPos_obj (g : twExpPoly p q f r ⇆ s)
    (x : CompPos p r) :
    (twExpToDistributor g).onPos.obj x = ⟨g.onPos.obj x, fun _ ↦ f.onPos.obj x.fst⟩ := rfl

/-- Outer morphism component of `(twExpToDistributor g).onPos.map u`. -/
@[simp, grind =] theorem twExpToDistributor_onPos_map_fst (g : twExpPoly p q f r ⇆ s)
    {x y : CompPos p r} (u : x ⟶ y) : ((twExpToDistributor g).onPos.map u).fst = g.onPos.map u :=
  rfl

/-- Inner morphism component of `(twExpToDistributor g).onPos.map u`. -/
@[simp, grind =] theorem twExpToDistributor_onPos_map_snd (g : twExpPoly p q f r ⇆ s)
    {x y : CompPos p r} (u : x ⟶ y) (d' : s.B.obj (g.onPos.obj x)) :
    ((twExpToDistributor g).onPos.map u).snd d' = f.onPos.map u.fst := rfl

/-- Backward direction map of `twExpToDistributor g`. -/
@[simp, grind =] theorem twExpToDistributor_onDir (g : twExpPoly p q f r ⇆ s) (x : CompPos p r)
    (d' : s.B.obj (g.onPos.obj x)) (d : q.B.obj (f.onPos.obj x.fst)) :
    (twExpToDistributor g).onDir x ⟨d', d⟩ = ⟨f.onDir x.fst d, g.onDir x d' d⟩ := rfl

/-- 2-functorial action of `twExpToDistributor` on lens homotopies `LensHomotopy h k`. -/
def twExpToDistributorHomotopy (e : LensHomotopy h k) :
    LensHomotopy (twExpToDistributor h) (twExpToDistributor k) where
  onPosHom :=
    { app x := { fst := e.onPosHom.app x, snd := fun _ ↦ 𝟙 (f.onPos.obj x.fst) }
      naturality {_ _} u := by
        refine CompPosHom.ext_of_fst_heq (e.onPosHom.naturality u) fun _ ↦ ?_
        rw [CompPos.comp_snd, CompPos.comp_snd]
        dsimp [twExpToDistributor, twExpToDistributorOnPos]; simp }
  onDir_eq x dd := by
    rcases dd with ⟨d', d⟩
    let d₀ : q.B.obj (f.onPos.obj x.fst) := d
    change (⟨f.onDir x.fst d₀, h.onDir x d' d₀⟩ : (p ◃ r).B.obj x) =
      ⟨f.onDir x.fst (q.B.map (𝟙 (f.onPos.obj x.fst)) d₀),
        k.onDir x (s.B.map (e.onPosHom.app x) d') (q.B.map (𝟙 (f.onPos.obj x.fst)) d₀)⟩
    have hd : q.B.map (𝟙 (f.onPos.obj x.fst)) d₀ = d₀ := by rw [q.B.map_id, types_id_apply]
    rw [hd, e.onDir_eq x d']

/-- Outer position morphism of `twExpToDistributorHomotopy e`. -/
@[simp, grind =] theorem twExpToDistributorHomotopy_onPosHom_app_fst (e : LensHomotopy h k)
    (x : CompPos p r) :
    ((twExpToDistributorHomotopy e).onPosHom.app x).fst = e.onPosHom.app x := rfl

/-- Inner position morphism of `twExpToDistributorHomotopy e`. -/
@[simp, grind =] theorem twExpToDistributorHomotopy_onPosHom_app_snd (e : LensHomotopy h k)
    (x : CompPos p r) (d' : s.B.obj (h.onPos.obj x)) :
    ((twExpToDistributorHomotopy e).onPosHom.app x).snd d' = 𝟙 (f.onPos.obj x.fst) := rfl

/-- Action (`ap⇈→Distributor`) of `twExpToDistributor` on `LensHomotopy h k`, producing an
unpacked `EqDistributor` witness between `twExpToDistributor h` and `twExpToDistributor k`. -/
def apTwExpToDistributor (e : LensHomotopy h k) :
    EqDistributor p q r s (twExpToDistributor h) (twExpToDistributor k) :=
  (twExpToDistributorHomotopy e).toEqDistributor

/-- Outer position morphism of `apTwExpToDistributor e`. -/
@[simp, grind =] theorem apTwExpToDistributor_fstHom (e : LensHomotopy h k) (a : p.A)
    (γ : p.B.obj a → r.A) : (apTwExpToDistributor e).fstHom a γ = e.onPosHom.app ⟨a, γ⟩ := rfl

/-- Inner position morphism of `apTwExpToDistributor e`. -/
@[simp, grind =] theorem apTwExpToDistributor_sndHom (e : LensHomotopy h k) (a : p.A)
    (γ : p.B.obj a → r.A) (x : s.B.obj (h.onPos.obj ⟨a, γ⟩)) :
    (apTwExpToDistributor e).sndHom a γ x = 𝟙 (f.onPos.obj a) := rfl

/-- Packing `apTwExpToDistributor e` recovers `twExpToDistributorHomotopy e`. -/
@[simp, grind =] theorem apTwExpToDistributor_toLensHomotopy (e : LensHomotopy h k) :
    (apTwExpToDistributor e).toLensHomotopy = twExpToDistributorHomotopy e :=
  (twExpToDistributorHomotopy e).toEqDistributor_toLensHomotopy

end TwExpToDistributorAPI

/-- The candidate self-distributive law `(u ◃ u) ⇆ (u ◃ u)` (`distrLaw?`) induced by a lens
`π : (u ⇈ u) ⇆ u` via `twExpToDistributor` along `Lens.id u`. -/
def putativeDistrLaw (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u) : (u ◃ u) ⇆ (u ◃ u) :=
  twExpToDistributor (f := Lens.id u) π

/-- Unfolding equation for `putativeDistrLaw`. -/
theorem putativeDistrLaw_def (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u) :
    putativeDistrLaw u π = twExpToDistributor (f := Lens.id u) π := rfl

/-- Forward position of `putativeDistrLaw u π` at `x : CompPos u u`. -/
@[simp, grind =] theorem putativeDistrLaw_onPos_obj (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u)
    (x : CompPos u u) : (putativeDistrLaw u π).onPos.obj x = ⟨π.onPos.obj x, fun _ ↦ x.fst⟩ := rfl

/-- Outer morphism component of `(putativeDistrLaw u π).onPos.map m`. -/
@[simp, grind =] theorem putativeDistrLaw_onPos_map_fst (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u)
    {x y : CompPos u u} (m : x ⟶ y) : ((putativeDistrLaw u π).onPos.map m).fst = π.onPos.map m :=
  rfl

/-- Inner morphism component of `(putativeDistrLaw u π).onPos.map m`. -/
@[simp, grind =] theorem putativeDistrLaw_onPos_map_snd (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u)
    {x y : CompPos u u} (m : x ⟶ y) (d' : u.B.obj (π.onPos.obj x)) :
    ((putativeDistrLaw u π).onPos.map m).snd d' = m.fst := rfl

/-- Backward direction map of `putativeDistrLaw u π`. -/
@[simp, grind =] theorem putativeDistrLaw_onDir (u : Poly.{ℓ, m, κ}) (π : (u ⇈ u) ⇆ u)
    (x : CompPos u u) (d' : u.B.obj (π.onPos.obj x)) (d : u.B.obj x.fst) :
    (putativeDistrLaw u π).onDir x ⟨d', d⟩ = ⟨d, π.onDir x d' d⟩ := rfl

/-! ### Functoriality, Compositions, and Identities of Distributors -/

section DistributorLens

variable {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₄, m₄, κ₄}}
  {q : Poly.{ℓ₁, m₁, κ₁}} {q' : Poly.{ℓ₅, m₅, κ₅}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {r' : Poly.{ℓ₆, m₆, κ₆}}
  {s : Poly.{ℓ₃, m₃, κ₃}} {s' : Poly.{ℓ₇, m₇, κ₇}}

/-- Four-variable functorial action on distributors: given `g : p' ⇆ p`, `h : q ⇆ q'`,
`k : r' ⇆ r`, `l : s ⇆ s'`, and a distributor `j : (p ◃ r) ⇆ (s ◃ q)`, produces the distributor
`(compLens g k).comp (j.comp (compLens l h)) : (p' ◃ r') ⇆ (s' ◃ q')`. -/
def distrLens (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s') (j : (p ◃ r) ⇆ (s ◃ q)) :
    (p' ◃ r') ⇆ (s' ◃ q') := (compLens g k).comp (j.comp (compLens l h))

/-- Unfolding equation for `distrLens`. -/
theorem distrLens_def (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s')
    (j : (p ◃ r) ⇆ (s ◃ q)) : distrLens g h k l j = (compLens g k).comp (j.comp (compLens l h)) :=
  rfl

/-- 2-functorial action of `distrLens` on homotopies between distributors. -/
def distrLensHomotopy (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s')
    {j₁ j₂ : (p ◃ r) ⇆ (s ◃ q)} (e : LensHomotopy j₁ j₂) :
    LensHomotopy (distrLens g h k l j₁) (distrLens g h k l j₂) :=
  LensHomotopy.whiskerLeft (compLens g k) (LensHomotopy.whiskerRight e (compLens l h))

/-- Pre-image action (`⇈→DistributorLens`) of `(g, h, k, l)` on lenses out of `twExpPoly p q f r`,
producing `twExpPoly p' q' (g.comp (f.comp h)) r' ⇆ s'`. -/
def twExpToDistributorLens (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s')
    {f : p ⇆ q} (j : twExpPoly p q f r ⇆ s) : twExpPoly p' q' (g.comp (f.comp h)) r' ⇆ s' :=
  (twExpLens q' r (g.comp (f.comp h)) f g h k (LensHomotopy.refl _)).comp (j.comp l)

/-- Unfolding equation for `twExpToDistributorLens`. -/
theorem twExpToDistributorLens_def (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s')
    {f : p ⇆ q} (j : twExpPoly p q f r ⇆ s) :
    twExpToDistributorLens g h k l j =
      (twExpLens q' r (g.comp (f.comp h)) f g h k (LensHomotopy.refl _)).comp (j.comp l) := rfl

/-- Strict compatibility (`⇈→DistributorLens≡`) of `distrLens` with `twExpToDistributor`. -/
theorem distrLens_twExpToDistributor (g : p' ⇆ p) (h : q ⇆ q') (k : r' ⇆ r) (l : s ⇆ s')
    {f : p ⇆ q} (j : twExpPoly p q f r ⇆ s) :
    distrLens g h k l (twExpToDistributor j) =
      twExpToDistributor (twExpToDistributorLens g h k l j) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ heq_of_eq ?_) (fun x dd _ hd ↦ ?_)
  · refine CompPosHom.ext_of_fst_heq rfl fun _ ↦ heq_of_eq ?_
    exact comp_eqToHom_self (h.onPos.map (f.onPos.map (g.onPos.map u.fst))) rfl
  · cases eq_of_heq hd; rcases dd with ⟨d'', d⟩
    exact congrArg (Sigma.mk _) (twExpLens_refl_onDir q' r f g h k x
      (j.onDir ((compLens g k).onPos.obj x)
        (l.onDir (j.onPos.obj ((compLens g k).onPos.obj x)) d'')) d).symm

end DistributorLens

section DistributorComp

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}}
  {s : Poly.{ℓ₃, m₃, κ₃}} {t : Poly.{ℓ₄, m₄, κ₄}} {u : Poly.{ℓ₅, m₅, κ₅}} {v : Poly.{ℓ₆, m₆, κ₆}}

/-- First composition of distributors: given `h : (p ◃ s) ⇆ (t ◃ q)` and `k : (q ◃ u) ⇆ (v ◃ r)`,
forms `(p ◃ (s ◃ u)) ⇆ ((t ◃ v) ◃ r)` by reassociating `◃` and applying `h` on the left followed
by `k` on the right. -/
def distrComp1 (h : (p ◃ s) ⇆ (t ◃ q)) (k : (q ◃ u) ⇆ (v ◃ r)) : (p ◃ (s ◃ u)) ⇆ ((t ◃ v) ◃ r) :=
  (compAssocInv p s u).comp ((compLens h (Lens.id u)).comp
    ((compAssoc t q u).comp ((compLens (Lens.id t) k).comp (compAssocInv t v r))))

/-- Unfolding equation for `distrComp1`. -/
theorem distrComp1_def (h : (p ◃ s) ⇆ (t ◃ q)) (k : (q ◃ u) ⇆ (v ◃ r)) :
    distrComp1 h k = (compAssocInv p s u).comp ((compLens h (Lens.id u)).comp
      ((compAssoc t q u).comp ((compLens (Lens.id t) k).comp (compAssocInv t v r)))) := rfl

/-- 2-functorial action of `distrComp1` on homotopies between distributors. -/
def distrComp1Homotopy {h₁ h₂ : (p ◃ s) ⇆ (t ◃ q)} {k₁ k₂ : (q ◃ u) ⇆ (v ◃ r)}
    (eh : LensHomotopy h₁ h₂) (ek : LensHomotopy k₁ k₂) :
    LensHomotopy (distrComp1 h₁ k₁) (distrComp1 h₂ k₂) :=
  LensHomotopy.whiskerLeft (compAssocInv p s u) <|
    LensHomotopy.hcomp (compLensHomotopy eh (LensHomotopy.refl (Lens.id u))) <|
      LensHomotopy.whiskerLeft (compAssoc t q u) <|
        LensHomotopy.whiskerRight (compLensHomotopy (LensHomotopy.refl (Lens.id t)) ek)
          (compAssocInv t v r)

/-- Pre-image composition (`⇈→DistributorComp1`) on twisted-arrow exponential lenses via the colax
distributor `twExpDistr`. -/
def twExpToDistributorComp1 {f : p ⇆ q} {g : q ⇆ r}
    (h : twExpPoly p q f s ⇆ t) (k : twExpPoly q r g u ⇆ v) :
    twExpPoly p r (f.comp g) (s ◃ u) ⇆ (t ◃ v) :=
  (twExpDistr p q r s u f g).comp (compLens h k)

/-- Unfolding equation for `twExpToDistributorComp1`. -/
theorem twExpToDistributorComp1_def {f : p ⇆ q} {g : q ⇆ r}
    (h : twExpPoly p q f s ⇆ t) (k : twExpPoly q r g u ⇆ v) :
    twExpToDistributorComp1 h k = (twExpDistr p q r s u f g).comp (compLens h k) := rfl

/-- Strict compatibility (`⇈→DistributorComp1≡`) of `distrComp1` with `twExpToDistributor`. -/
theorem distrComp1_twExpToDistributor {f : p ⇆ q} {g : q ⇆ r}
    (h : twExpPoly p q f s ⇆ t) (k : twExpPoly q r g u ⇆ v) :
    distrComp1 (twExpToDistributor h) (twExpToDistributor k) =
      twExpToDistributor (twExpToDistributorComp1 h k) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {x y} m ↦ heq_of_eq ?_) (fun _ dd _ hd ↦ ?_)
  · let L_mid := ((compLens (Lens.id t) (twExpToDistributor k)).onPos.map
      ((compAssoc t q u).onPos.map ((compLens (twExpToDistributor h) (Lens.id u)).onPos.map
        ((compAssocInv p s u).onPos.map m)))).snd
    let M_L_fn := ((compAssoc t q u).onPos.map
      ((compLens (twExpToDistributor h) (Lens.id u)).onPos.map
        ((compAssocInv p s u).onPos.map m))).snd
    have hL_mid : ∀ τ, L_mid τ = (twExpToDistributor k).onPos.map (M_L_fn τ) :=
      fun τ ↦ comp_eqToHom_self ((twExpToDistributor k).onPos.map (M_L_fn τ)) _
    refine CompPosHom.ext_of_fst_heq (CompPosHom.ext_of_fst_heq rfl fun τ ↦ heq_of_eq ?_)
      fun ⟨τ, ν⟩ ↦ heq_of_eq ?_
    · let x_ps : CompPos p s := ⟨x.fst, fun b ↦ (x.snd b).fst⟩
      let y_ps : CompPos p s := ⟨y.fst, fun b ↦ (y.snd b).fst⟩
      let m_ps : x_ps ⟶ y_ps := { fst := m.fst, snd := fun b ↦ (m.snd b).fst }
      let k₁ : (twExpPoly p q f s).B.obj x_ps := h.onDir x_ps τ
      let F_qu : (twExpPoly p q f s).B.obj y_ps → CompPos q u :=
        fun k₁' ↦ ⟨f.onPos.obj y.fst, fun c ↦ (y.snd (f.onDir y.fst c)).snd (k₁' c)⟩
      let e_qu : F_qu ((twExpPoly p q f s).B.map m_ps k₁) =
          F_qu (h.onDir y_ps (t.B.map (h.onPos.map m_ps) τ)) :=
        congrArg F_qu (h.onDir_natural m_ps τ)
      let M_R : (⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩ :
            CompPos q u) ⟶ F_qu ((twExpPoly p q f s).B.map m_ps k₁) :=
        ((twExpDistr p q r s u f g).onPos.map m).snd k₁
      let M_L : (⟨f.onPos.obj x.fst, fun c ↦ (x.snd (f.onDir x.fst c)).snd (k₁ c)⟩ :
            CompPos q u) ⟶ F_qu (h.onDir y_ps (t.B.map (h.onPos.map m_ps) τ)) := M_L_fn τ
      have hM : M_L = M_R ≫ eqToHom e_qu := by
        have hfst : M_L.fst = (M_R ≫ eqToHom e_qu).fst := by
          rw [CompPos.comp_fst, eqToHom_compPos_fst e_qu]
          exact (comp_eqToHom_self (f.onPos.map m.fst) rfl).symm
        refine CompPosHom.ext_of_fst_heq hfst fun c ↦ ?_
        rw [CompPos.comp_snd]
        let c' := q.B.map (f.onPos.map m.fst) c
        let z_nat := F_qu (h.onDir y_ps (t.B.map (h.onPos.map m_ps) τ))
        have hc_eq : q.B.map (eqToHom e_qu).fst c' = c' := by
          rw [eqToHom_compPos_fst e_qu, eqToHom_refl, q.B.map_id, types_id_apply]
        have hd₂ : (F_qu ((twExpPoly p q f s).B.map m_ps k₁)).snd c' =
            z_nat.snd (q.B.map (eqToHom e_qu).fst c') := by
          rw [hc_eq]; exact congrArg (fun k₁' ↦ (F_qu k₁').snd c') (h.onDir_natural m_ps τ)
        have hc : z_nat.snd (q.B.map M_L.fst c) =
            z_nat.snd (q.B.map (M_R ≫ eqToHom e_qu).fst c) :=
          congrArg (fun φ ↦ z_nat.snd (q.B.map φ c)) hfst
        exact heq_comp_eqToHom_id_eqToHom ((m.snd (f.onDir x.fst c)).snd (k₁ c)) _
          (twExpDistr_map_cod_eq f m k₁ c) _ hd₂ (eqToHom_compPos_snd e_qu c') _ hc
      change (L_mid τ).fst =
        k.onPos.map M_R ≫ eqToHom (congrArg (k.onPos.obj ∘ F_qu) (h.onDir_natural m_ps τ))
      rw [hL_mid τ, twExpToDistributor_onPos_map_fst]
      change k.onPos.map M_L = _
      rw [hM, k.onPos.map_comp, eqToHom_map]
    · change (L_mid τ).snd ν = g.onPos.map (f.onPos.map m.fst); rw [hL_mid τ]; rfl
  · cases eq_of_heq hd; rcases dd with ⟨⟨τ, ν⟩, ρ⟩; rfl

/-- Second composition of distributors: given `h : (r ◃ t) ⇆ (u ◃ s)` and `k : (p ◃ u) ⇆ (v ◃ q)`,
forms `((p ◃ r) ◃ t) ⇆ (v ◃ (q ◃ s))` by reassociating `◃` and applying `h` on the inner factors
followed by `k` on the outer factors. -/
def distrComp2 (h : (r ◃ t) ⇆ (u ◃ s)) (k : (p ◃ u) ⇆ (v ◃ q)) : ((p ◃ r) ◃ t) ⇆ (v ◃ (q ◃ s)) :=
  (compAssoc p r t).comp ((compLens (Lens.id p) h).comp
    ((compAssocInv p u s).comp ((compLens k (Lens.id s)).comp (compAssoc v q s))))

/-- Unfolding equation for `distrComp2`. -/
theorem distrComp2_def (h : (r ◃ t) ⇆ (u ◃ s)) (k : (p ◃ u) ⇆ (v ◃ q)) :
    distrComp2 h k = (compAssoc p r t).comp ((compLens (Lens.id p) h).comp
      ((compAssocInv p u s).comp ((compLens k (Lens.id s)).comp (compAssoc v q s)))) := rfl

/-- 2-functorial action of `distrComp2` on homotopies between distributors. -/
def distrComp2Homotopy {h₁ h₂ : (r ◃ t) ⇆ (u ◃ s)} {k₁ k₂ : (p ◃ u) ⇆ (v ◃ q)}
    (eh : LensHomotopy h₁ h₂) (ek : LensHomotopy k₁ k₂) :
    LensHomotopy (distrComp2 h₁ k₁) (distrComp2 h₂ k₂) :=
  LensHomotopy.whiskerLeft (compAssoc p r t) <|
    LensHomotopy.hcomp (compLensHomotopy (LensHomotopy.refl (Lens.id p)) eh) <|
      LensHomotopy.whiskerLeft (compAssocInv p u s) <|
        LensHomotopy.whiskerRight (compLensHomotopy ek (LensHomotopy.refl (Lens.id s)))
          (compAssoc v q s)

/-- Pre-image composition (`⇈→DistributorComp2`) on twisted-arrow exponential lenses via
`twExpCurry` and `twExpLens`. -/
def twExpToDistributorComp2 {f : p ⇆ q} {g : r ⇆ s}
    (h : twExpPoly r s g t ⇆ u) (k : twExpPoly p q f u ⇆ v) :
    twExpPoly (p ◃ r) (q ◃ s) (compLens f g) t ⇆ v :=
  (twExpCurry p q r s t f g).comp
    ((twExpLens q u f f (Lens.id p) (Lens.id q) h (LensHomotopy.refl f)).comp k)

/-- Unfolding equation for `twExpToDistributorComp2`. -/
theorem twExpToDistributorComp2_def {f : p ⇆ q} {g : r ⇆ s}
    (h : twExpPoly r s g t ⇆ u) (k : twExpPoly p q f u ⇆ v) :
    twExpToDistributorComp2 h k = (twExpCurry p q r s t f g).comp
      ((twExpLens q u f f (Lens.id p) (Lens.id q) h (LensHomotopy.refl f)).comp k) := rfl

/-- Strict compatibility (`⇈→DistributorComp2≡`) of `distrComp2` with `twExpToDistributor`. -/
theorem distrComp2_twExpToDistributor {f : p ⇆ q} {g : r ⇆ s}
    (h : twExpPoly r s g t ⇆ u) (k : twExpPoly p q f u ⇆ v) :
    distrComp2 (twExpToDistributor h) (twExpToDistributor k) =
      twExpToDistributor (twExpToDistributorComp2 h k) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {x _} m ↦ heq_of_eq ?_) (fun x dd _ hd ↦ ?_)
  · let m₁ := (compAssoc p r t).onPos.map m
    let m₂ := (compLens (Lens.id p) (twExpToDistributor h)).onPos.map m₁
    let m₃ := (compAssocInv p u s).onPos.map m₂
    have hm₂ : ∀ b : p.B.obj x.fst.fst, m₂.snd b = (twExpToDistributor h).onPos.map (m₁.snd b) :=
      fun b ↦ comp_eqToHom_self ((twExpToDistributor h).onPos.map (m₁.snd b)) rfl
    have hm₃_fst : m₃.fst =
        (twExpLens q u f f (Lens.id p) (Lens.id q) h (LensHomotopy.refl f)).onPos.map
          ((twExpCurry p q r s t f g).onPos.map m) := by
      refine CompPosHom.ext_of_fst_heq rfl fun b ↦ heq_of_eq ?_
      have hb1 : (m₂.snd b).fst = h.onPos.map (m₁.snd b) := by rw [hm₂ b]; rfl
      exact hb1.trans (comp_eqToHom_self (h.onPos.map (m₁.snd b)) rfl).symm
    refine CompPosHom.ext_of_fst_heq (congrArg k.onPos.map hm₃_fst) fun ν ↦ heq_of_eq ?_
    refine CompPosHom.ext_of_fst_heq rfl fun q₀ ↦ ?_
    have hm₃_snd : m₃.snd ((twExpToDistributor k).onDir _ ⟨ν, q₀⟩) =
        g.onPos.map (m.fst.snd (f.onDir x.fst.fst q₀)) := by
      change (m₂.snd (f.onDir x.fst.fst q₀)).snd _ = _; rw [hm₂ (f.onDir x.fst.fst q₀)]; rfl
    exact heq_hom_comp_eqToHom (m₃.snd ((twExpToDistributor k).onDir _ ⟨ν, q₀⟩))
      (g.onPos.map (m.fst.snd (f.onDir x.fst.fst q₀))) _ _ rfl rfl (heq_of_eq hm₃_snd)
  · cases eq_of_heq hd; rcases dd with ⟨ν, ⟨q₀, σ₀⟩⟩
    exact congrArg (Sigma.mk _) (congrFun
      (twExpLens_id_refl_onDir q u f h ((twExpCurryOnPos p r s t g).obj x) (k.onDir _ ν) q₀).symm
      σ₀)

end DistributorComp

section DistributorId

variable (p : Poly.{ℓ, m, κ})

/-- First identity distributor `(p ◃ unitPoly) ⇆ (unitPoly ◃ p)`, formed by composing the right
unitor `compUnitRight p` with the inverse left unitor `compUnitLeftInv p`. -/
def distrId1 : (p ◃ unitPoly) ⇆ (unitPoly ◃ p) := (compUnitRight p).comp (compUnitLeftInv p)

/-- Unfolding equation for `distrId1`. -/
theorem distrId1_def : distrId1 p = (compUnitRight p).comp (compUnitLeftInv p) := rfl

/-- `distrId1 p` is a Cartesian lens. -/
theorem isCartesian_distrId1 : (distrId1 p).IsCartesian :=
  (isCartesian_compUnitRight p).comp (isCartesian_compUnitLeftInv p)

/-- Strict identification (`⇈→DistributorId1≡`) of `distrId1 p` with
`twExpToDistributor (twExpUnit p p (Lens.id p))`. -/
theorem distrId1_eq_twExpToDistributor :
    distrId1 p = twExpToDistributor (twExpUnit p p (Lens.id p)) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ dd _ hd ↦ ?_)
  cases eq_of_heq hd; rcases dd with ⟨⟨⟩, _⟩; rfl

/-- Second identity distributor `(unitPoly ◃ p) ⇆ (p ◃ unitPoly)`, formed by composing the left
unitor `compUnitLeft p` with the inverse right unitor `compUnitRightInv p`. -/
def distrId2 : (unitPoly ◃ p) ⇆ (p ◃ unitPoly) := (compUnitLeft p).comp (compUnitRightInv p)

/-- Unfolding equation for `distrId2`. -/
theorem distrId2_def : distrId2 p = (compUnitLeft p).comp (compUnitRightInv p) := rfl

/-- `distrId2 p` is a Cartesian lens. -/
theorem isCartesian_distrId2 : (distrId2 p).IsCartesian :=
  (isCartesian_compUnitLeft p).comp (isCartesian_compUnitRightInv p)

/-- Strict identification (`⇈→DistributorId2≡`) of `distrId2 p` with
`twExpToDistributor (unitTwExp p)`. -/
theorem distrId2_eq_twExpToDistributor : distrId2 p = twExpToDistributor (unitTwExp p) := by
  have hobj : ∀ x : CompPos unitPoly p,
      (distrId2 p).onPos.obj x = (twExpToDistributor (unitTwExp p)).onPos.obj x := by
    rintro ⟨⟨⟩, _⟩; rfl
  refine lens_ext_heq hobj (fun {x y} _ ↦ ?_) (fun x d₁ _ hd ↦ ?_)
  · rcases x with ⟨⟨⟩, _⟩; rcases y with ⟨⟨⟩, _⟩
    exact heq_of_eq (CompPosHom.ext_of_fst_heq rfl fun _ ↦ HEq.rfl)
  · rcases x with ⟨⟨⟩, _⟩; cases eq_of_heq hd; rcases d₁ with ⟨_, ⟨⟩⟩; rfl

end DistributorId

/-! ### Induced Cartesian Diagrams into a Univalent Polynomial Universe -/

/-- `twExpLens` preserves identity lenses strictly. -/
@[simp, grind =] theorem twExpLens_id
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) (f : p ⇆ q) :
    twExpLens q r f f (Lens.id p) (Lens.id q) (Lens.id r) (LensHomotopy.refl f) =
      Lens.id (twExpPoly p q f r) := by
  refine lens_ext_heq (fun x ↦ by cases x; rfl) (fun {x y} u ↦ ?_) (fun x Ϝ₁ _ hϜ ↦ ?_)
  · cases x; cases y; exact heq_of_eq (compLensOnPos_id_map u)
  · cases x; cases eq_of_heq hϜ; funext d; exact twExpLens_id_refl_onDir q r f (Lens.id r) _ Ϝ₁ d

/-- `expLens` preserves identity lenses strictly. -/
@[simp, grind =] theorem expLens_id (p : Poly.{ℓ₀, m₀, κ₀}) (r : Poly.{ℓ₁, m₁, κ₁}) :
    expLens p r (Lens.id p) (Lens.id p) (LensHomotopy.refl (Lens.id p)) (Lens.id r) =
      Lens.id (p ⇈ r) := twExpLens_id p p r (Lens.id p)

section InducedDiagrams

variable {u : Poly.{ℓ, m, κ}}

/-- Strict pre-image identification for the top-right composite of the first distributive law. -/
theorem putativeDistrLaw_dl1_lhs_eq (μ : (u ◃ u) ⇆ u) (π : (u ⇈ u) ⇆ u) :
    distrLens (Lens.id u) (Lens.id u) (Lens.id (u ◃ u)) μ
        (distrComp1 (putativeDistrLaw u π) (putativeDistrLaw u π)) =
      twExpToDistributor (((expDistr u u u).comp (compLens π π)).comp μ) := by
  rw [putativeDistrLaw_def, distrComp1_twExpToDistributor, distrLens_twExpToDistributor]
  dsimp only [twExpToDistributorLens, twExpToDistributorComp1, Lens.id_comp, Lens.comp_id]
  rw [twExpLens_id u u (u ◃ u) (Lens.id u), Lens.id_comp]; rfl

/-- Strict pre-image identification for the top-right composite of the second distributive law. -/
theorem putativeDistrLaw_dl2_lhs_eq (μ : (u ◃ u) ⇆ u) (π : (u ⇈ u) ⇆ u) :
    distrLens (Lens.id (u ◃ u)) μ (Lens.id u) (Lens.id u)
        (distrComp2 (putativeDistrLaw u π) (putativeDistrLaw u π)) =
      twExpToDistributor ((((twExpLens u u μ (Lens.id (u ◃ u)) (Lens.id (u ◃ u)) μ (Lens.id u)
        (LensHomotopy.refl μ)).comp (expCurry u u u)).comp
          (expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) π)).comp π) := by
  rw [putativeDistrLaw_def, distrComp2_twExpToDistributor, distrLens_twExpToDistributor]
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} m ↦ heq_of_eq ?_) (fun x dd _ hd ↦ ?_)
  · refine CompPosHom.ext_of_fst_heq rfl fun _ ↦ heq_of_eq ?_
    change μ.onPos.map ((compLensOnPos (Lens.id u) (Lens.id u)).map m.fst) = μ.onPos.map m.fst
    rw [compLensOnPos_id_map]; rfl
  · cases eq_of_heq hd; rcases dd with ⟨ν, d⟩
    let d₀ : u.B.obj (μ.onPos.obj x.fst) := d
    have h1 : ((compLens (Lens.id u) (Lens.id u)).comp μ).onDir x.fst d₀ = μ.onDir x.fst d₀ := by
      change (compLens (Lens.id u) (Lens.id u)).onDir x.fst (μ.onDir x.fst d₀) = μ.onDir x.fst d₀
      rcases μ.onDir x.fst d₀ with ⟨_, _⟩; rfl
    let Ϝ := (expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) π).onDir
      ((twExpCurryOnPos u u u u (Lens.id u)).obj x) (π.onDir _ ν)
    have h2 : (twExpToDistributorLens (Lens.id (u ◃ u)) μ (Lens.id u) (Lens.id u)
        (twExpToDistributorComp2 (f := Lens.id u) (g := Lens.id u) π π)).onDir x ν d₀ =
      ((((twExpLens u u μ (Lens.id (u ◃ u)) (Lens.id (u ◃ u)) μ (Lens.id u)
            (LensHomotopy.refl μ)).comp (expCurry u u u)).comp
          (expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) π)).comp π).onDir
        x ν d₀ :=
      (twExpLens_refl_onDir u u (compLens (Lens.id u) (Lens.id u)) (Lens.id (u ◃ u)) μ
          (Lens.id u) x ((twExpCurry u u u u u (Lens.id u) (Lens.id u)).onDir x Ϝ) d₀).trans
        (twExpLens_id_left_refl_onDir u u μ (Lens.id u) x ((expCurry u u u).onDir x Ϝ) d₀).symm
    exact Sigma.ext h1 (heq_of_eq h2)

/-- Strict pre-image identification for the top-right composite of the third distributive law. -/
theorem putativeDistrLaw_dl3_lhs_eq (η : unitPoly ⇆ u) :
    distrLens (Lens.id u) (Lens.id u) (Lens.id unitPoly) η (distrId1 u) =
      twExpToDistributor ((expUnit u).comp η) := by
  rw [distrId1_eq_twExpToDistributor, distrLens_twExpToDistributor]
  dsimp only [twExpToDistributorLens, Lens.id_comp, Lens.comp_id]
  rw [twExpLens_id u u unitPoly (Lens.id u), Lens.id_comp]; rfl

/-- Strict pre-image identification for the top-right composite of the fourth distributive law. -/
theorem putativeDistrLaw_dl4_lhs_eq (η : unitPoly ⇆ u) :
    distrLens (Lens.id unitPoly) η (Lens.id u) (Lens.id u) (distrId2 u) =
      twExpToDistributor ((twExpLens u u η (Lens.id unitPoly) (Lens.id unitPoly) η (Lens.id u)
        (LensHomotopy.refl η)).comp (unitExp u)) := by
  rw [distrId2_eq_twExpToDistributor, distrLens_twExpToDistributor]; rfl

/-- First induced Cartesian diagram (`(u ⇈ (u ◃ u)) ⇆ u`) into a univalent polynomial universe
`u`, witnessing the homotopy between `((expDistr u u u).comp (compLens π π)).comp μ` and
`(expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) μ).comp π`. -/
noncomputable def inducedDL1 (hu : u.IsUnivalent) (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    LensHomotopy (((expDistr u u u).comp (compLens π π)).comp μ)
      ((expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) μ).comp π) :=
  hu.lensHomotopy (((isCartesian_expDistr u u u).comp (compLens_isCartesian hπ hπ)).comp hμ)
    ((isCartesian_expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) μ
      (Lens.IsCartesian.id u) hμ).comp hπ)

/-- Second induced Cartesian diagram (`twExpPoly (u ◃ u) u μ u ⇆ u`) into a univalent polynomial
universe `u`, witnessing the homotopy between currying along `μ` followed by iterated `π` and
twisted-arrow reindexing along `μ` followed by `π`. -/
noncomputable def inducedDL2 (hu : u.IsUnivalent) (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    LensHomotopy ((((twExpLens u u μ (Lens.id (u ◃ u)) (Lens.id (u ◃ u)) μ (Lens.id u)
          (LensHomotopy.refl μ)).comp (expCurry u u u)).comp
        (expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) π)).comp π)
      ((twExpLens u u μ (Lens.id u) μ (Lens.id u) (Lens.id u) (LensHomotopy.refl μ)).comp π) :=
  hu.lensHomotopy ((((isCartesian_twExpLens u u μ (Lens.id (u ◃ u)) (Lens.id (u ◃ u)) μ
        (Lens.id u) (LensHomotopy.refl μ) hμ (Lens.IsCartesian.id u)).comp
      (isCartesian_expCurry u u u)).comp (isCartesian_expLens u u (Lens.id u) (Lens.id u)
        (LensHomotopy.refl (Lens.id u)) π (Lens.IsCartesian.id u) hπ)).comp hπ)
    ((isCartesian_twExpLens u u μ (Lens.id u) μ (Lens.id u) (Lens.id u) (LensHomotopy.refl μ)
      (Lens.IsCartesian.id u) (Lens.IsCartesian.id u)).comp hπ)

/-- Third induced Cartesian diagram (`(u ⇈ unitPoly) ⇆ u`) into a univalent polynomial universe
`u`, witnessing the homotopy between `(expUnit u).comp η` and `(expLens ... η).comp π`. -/
noncomputable def inducedDL3 (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    LensHomotopy ((expUnit u).comp η)
      ((expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) η).comp π) :=
  hu.lensHomotopy ((isCartesian_expUnit u).comp hη)
    ((isCartesian_expLens u u (Lens.id u) (Lens.id u) (LensHomotopy.refl (Lens.id u)) η
      (Lens.IsCartesian.id u) hη).comp hπ)

/-- Fourth induced Cartesian diagram (`twExpPoly unitPoly u η u ⇆ u`) into a univalent polynomial
universe `u`, witnessing the homotopy between unit elimination along `η` and twisted-arrow
reindexing along `η` followed by `π`. -/
noncomputable def inducedDL4 (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    LensHomotopy ((twExpLens u u η (Lens.id unitPoly) (Lens.id unitPoly) η (Lens.id u)
        (LensHomotopy.refl η)).comp (unitExp u))
      ((twExpLens u u η (Lens.id u) η (Lens.id u) (Lens.id u) (LensHomotopy.refl η)).comp π) :=
  hu.lensHomotopy ((isCartesian_twExpLens u u η (Lens.id unitPoly) (Lens.id unitPoly) η
      (Lens.id u) (LensHomotopy.refl η) hη (Lens.IsCartesian.id u)).comp (isCartesian_unitExp u))
    ((isCartesian_twExpLens u u η (Lens.id u) η (Lens.id u) (Lens.id u) (LensHomotopy.refl η)
      (Lens.IsCartesian.id u) (Lens.IsCartesian.id u)).comp hπ)

end InducedDiagrams

/-! ### Distributive Laws (`IsDistributiveLaw`) and Self-Distributivity of Univalent Universes -/

/-- A 1-dimensional distributive law of a polynomial monad `(m, η_m, μ_m)` over a polynomial monad
`(n, η_n, μ_n)` witnessed on a distributor `ℵ : (n ◃ m) ⇆ (m ◃ n)` by lens homotopies for the two
multiplication coherence pentagons (`dl1`, `dl2`) and two unit coherence triangles (`dl3`,
`dl4`). -/
structure IsDistributiveLaw (m : Poly.{ℓ₀, m₀, κ₀}) (η_m : unitPoly ⇆ m) (μ_m : (m ◃ m) ⇆ m)
    (n : Poly.{ℓ₁, m₁, κ₁}) (η_n : unitPoly ⇆ n) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁) where
  /-- Compatibility of `ℵ` with the multiplication `μ_m` of `m`. -/
  dl1 : LensHomotopy (distrLens (Lens.id n) (Lens.id n) (Lens.id (m ◃ m)) μ_m (distrComp1 ℵ ℵ))
    (distrLens (Lens.id n) (Lens.id n) μ_m (Lens.id m) ℵ)
  /-- Compatibility of `ℵ` with the multiplication `μ_n` of `n`. -/
  dl2 : LensHomotopy (distrLens (Lens.id (n ◃ n)) μ_n (Lens.id m) (Lens.id m) (distrComp2 ℵ ℵ))
    (distrLens μ_n (Lens.id n) (Lens.id m) (Lens.id m) ℵ)
  /-- Compatibility of `ℵ` with the unit `η_m` of `m`. -/
  dl3 : LensHomotopy (distrLens (Lens.id n) (Lens.id n) (Lens.id unitPoly) η_m (distrId1 n))
    (distrLens (Lens.id n) (Lens.id n) η_m (Lens.id m) ℵ)
  /-- Compatibility of `ℵ` with the unit `η_n` of `n`. -/
  dl4 : LensHomotopy (distrLens (Lens.id unitPoly) η_n (Lens.id m) (Lens.id m) (distrId2 m))
    (distrLens η_n (Lens.id n) (Lens.id m) (Lens.id m) ℵ)

/-- Transport an `IsDistributiveLaw` structure across a `LensHomotopy` between distributors. -/
def IsDistributiveLaw.ofHomotopy {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m}
    {μ_m : (m ◃ m) ⇆ m} {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n}
    {ℵ ℵ' : (n ◃ m) ⇆ (m ◃ n)} (D : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ)
    (e : LensHomotopy ℵ ℵ') : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ' where
  dl1 := (distrLensHomotopy (Lens.id n) (Lens.id n) (Lens.id (m ◃ m)) μ_m
      (distrComp1Homotopy e.symm e.symm)).trans
    (D.dl1.trans (distrLensHomotopy (Lens.id n) (Lens.id n) μ_m (Lens.id m) e))
  dl2 := (distrLensHomotopy (Lens.id (n ◃ n)) μ_n (Lens.id m) (Lens.id m)
      (distrComp2Homotopy e.symm e.symm)).trans
    (D.dl2.trans (distrLensHomotopy μ_n (Lens.id n) (Lens.id m) (Lens.id m) e))
  dl3 := D.dl3.trans (distrLensHomotopy (Lens.id n) (Lens.id n) η_m (Lens.id m) e)
  dl4 := D.dl4.trans (distrLensHomotopy η_n (Lens.id n) (Lens.id m) (Lens.id m) e)

section DistrLawTheorem

variable {u : Poly.{ℓ, m, κ}}

/-- First distributive law coherence (`distrLaw1`) in `EqDistributor` form for `putativeDistrLaw`
on a univalent polynomial universe `u`. -/
noncomputable def distrLaw1 (hu : u.IsUnivalent) (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    EqDistributor u u (u ◃ u) u
      (distrLens (Lens.id u) (Lens.id u) (Lens.id (u ◃ u)) μ
        (distrComp1 (putativeDistrLaw u π) (putativeDistrLaw u π)))
      (distrLens (Lens.id u) (Lens.id u) μ (Lens.id u) (putativeDistrLaw u π)) :=
  (EqDistributor.ofEq (putativeDistrLaw_dl1_lhs_eq μ π)).trans <|
    (apTwExpToDistributor (inducedDL1 hu μ hμ π hπ)).trans <| EqDistributor.ofEq
      (distrLens_twExpToDistributor (Lens.id u) (Lens.id u) μ (Lens.id u) π).symm

/-- Second distributive law coherence (`distrLaw2`) in `EqDistributor` form for `putativeDistrLaw`
on a univalent polynomial universe `u`. -/
noncomputable def distrLaw2 (hu : u.IsUnivalent) (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    EqDistributor (u ◃ u) u u u
      (distrLens (Lens.id (u ◃ u)) μ (Lens.id u) (Lens.id u)
        (distrComp2 (putativeDistrLaw u π) (putativeDistrLaw u π)))
      (distrLens μ (Lens.id u) (Lens.id u) (Lens.id u) (putativeDistrLaw u π)) :=
  (EqDistributor.ofEq (putativeDistrLaw_dl2_lhs_eq μ π)).trans <|
    (apTwExpToDistributor (inducedDL2 hu μ hμ π hπ)).trans <| EqDistributor.ofEq
      (distrLens_twExpToDistributor μ (Lens.id u) (Lens.id u) (Lens.id u) π).symm

/-- Third distributive law coherence (`distrLaw3`) in `EqDistributor` form for `putativeDistrLaw`
on a univalent polynomial universe `u`. -/
noncomputable def distrLaw3 (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    EqDistributor u u unitPoly u
      (distrLens (Lens.id u) (Lens.id u) (Lens.id unitPoly) η (distrId1 u))
      (distrLens (Lens.id u) (Lens.id u) η (Lens.id u) (putativeDistrLaw u π)) :=
  (EqDistributor.ofEq (putativeDistrLaw_dl3_lhs_eq η)).trans <|
    (apTwExpToDistributor (inducedDL3 hu η hη π hπ)).trans <| EqDistributor.ofEq
      (distrLens_twExpToDistributor (Lens.id u) (Lens.id u) η (Lens.id u) π).symm

/-- Fourth distributive law coherence (`distrLaw4`) in `EqDistributor` form for `putativeDistrLaw`
on a univalent polynomial universe `u`. -/
noncomputable def distrLaw4 (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    EqDistributor unitPoly u u u
      (distrLens (Lens.id unitPoly) η (Lens.id u) (Lens.id u) (distrId2 u))
      (distrLens η (Lens.id u) (Lens.id u) (Lens.id u) (putativeDistrLaw u π)) :=
  (EqDistributor.ofEq (putativeDistrLaw_dl4_lhs_eq η)).trans <|
    (apTwExpToDistributor (inducedDL4 hu η hη π hπ)).trans <| EqDistributor.ofEq
      (distrLens_twExpToDistributor η (Lens.id u) (Lens.id u) (Lens.id u) π).symm

/-- Self-distributive law theorem for univalent polynomial universes: if `u` is a univalent
polynomial functor equipped with Cartesian lenses `η : unitPoly ⇆ u`, `μ : (u ◃ u) ⇆ u`, and
`π : (u ⇈ u) ⇆ u`, then `putativeDistrLaw u π : (u ◃ u) ⇆ (u ◃ u)` is a distributive law of the
polynomial monad `(u, η, μ)` over itself. -/
noncomputable def isDistributiveLaw_putativeDistrLaw (hu : u.IsUnivalent)
    (η : unitPoly ⇆ u) (hη : η.IsCartesian) (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian)
    (π : (u ⇈ u) ⇆ u) (hπ : π.IsCartesian) :
    IsDistributiveLaw u η μ u η μ (putativeDistrLaw u π) where
  dl1 := (distrLaw1 hu μ hμ π hπ).toLensHomotopy
  dl2 := (distrLaw2 hu μ hμ π hπ).toLensHomotopy
  dl3 := (distrLaw3 hu η hη π hπ).toLensHomotopy
  dl4 := (distrLaw4 hu η hη π hπ).toLensHomotopy

end DistrLawTheorem

end Papers.arxiv_2409_19176
