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

public import Papers.arxiv_2409_19176.Distributors
public import Papers.arxiv_2409_19176.TensorChart

/-!
# Jump Structures on Polynomial Distributors and Closure under `Π`-Types

This module formalizes jump structures on polynomial distributors `d : (p ◃ q) ⇆ (r ◃ s)` via the
Dirichlet tensor product `⊗`, the duoidal independence lens `indep`, and double-category commuting
squares (`DoubleSquare`), establishes the equivalence between jump structures along `φ : p ⇆ s`
and homotopy factorizations of `d` through `twExpToDistributor f` for lenses
`f : twExpPoly p s φ q ⇆ r` together with an explicit distributor lacking any jump structure, and
proves that on a univalent polynomial universe `u` with Cartesian `⊤` and `Σ` lenses, the mere
existence of a Cartesian jump structure on a self-distributive law `ℵ : (u ◃ u) ⇆ (u ◃ u)` is
equivalent to closure of `u` under `Π`-types (`∃ π : (u ⇈ u) ⇆ u, π.IsCartesian`), all formalized
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.JumpStructure`, `Papers.arxiv_2409_19176.TotalJumpStructure`:
  jump structures of a lens `φ : p ⇆ s` on a distributor `d : (p ◃ q) ⇆ (r ◃ s)` factoring `d`
  up to homotopy through `indep r s` with a commuting `DoubleSquare` over `chartCompFst p q` and
  `chartTensorSnd r s`, and the total jump structure bundle summed over `φ`.
* `Papers.arxiv_2409_19176.twExpToTensor`, `Papers.arxiv_2409_19176.twExpToTensor_comp_indep`,
  `Papers.arxiv_2409_19176.twExpToTensorSquare`,
  `Papers.arxiv_2409_19176.JumpStructure.ofTwExpLens`: canonical factorization of
  `twExpToDistributor f` through `r ⊗ s` and the induced jump structure.
* `Papers.arxiv_2409_19176.JumpStructure.toTwExpLens`,
  `Papers.arxiv_2409_19176.JumpStructure.homotopy_twExpToDistributor`,
  `Papers.arxiv_2409_19176.JumpStructure.ofTwExpLens_toTwExpLens`,
  `Papers.arxiv_2409_19176.nonempty_jumpStructure_iff`,
  `Papers.arxiv_2409_19176.nonempty_totalJumpStructure_iff`: extraction of the corresponding
  twisted-arrow exponential lens from any jump structure, round-trip identity, and inhabitation
  characterizations.
* `Papers.arxiv_2409_19176.nonJumpDistributor`,
  `Papers.arxiv_2409_19176.isEmpty_totalJumpStructure_nonJumpDistributor`,
  `Papers.arxiv_2409_19176.exists_distributor_without_jumpStructure`: concrete distributor with
  non-constant inner position family admitting no jump structure.
* `Papers.arxiv_2409_19176.JumpStructure.IsCartesian`,
  `Papers.arxiv_2409_19176.lensHomotopy_id_of_dl3_jumpStructure`,
  `Papers.arxiv_2409_19176.exists_cartesian_pi_of_cartesian_jumpStructure`,
  `Papers.arxiv_2409_19176.exists_cartesian_jumpStructure_distributiveLaw_iff`: Cartesian jump
  structures, base-lens rigidity forced by the unit coherence `(DL3)`, and the equivalence between
  existence of a Cartesian jump structure on a distributive law on `u` and existence of a
  Cartesian `Π`-type classifier `(u ⇈ u) ⇆ u`.

## Source correspondence

* Section 4.1 (`main.tex`, lines 852–918) of `arXiv:2409.19176`: non-surjectivity of `∇_f` on
  distributors (line 853), `TotalJumpStructure` and `twExpToDistributor` characterization
  (lines 854–856), `JumpStructure` via `indep` and `DoubleSquare` (lines 906–917), and
  `JumpStructure.IsCartesian` and equivalence with closure of a polynomial universe under
  `Π`-types (lines 917–918).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

universe ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃ ℓ m κ

/-! ### Private Groupoid and Dependent-Transport Helpers -/

private theorem groupoid_inv_id.{u, v} {C : Type u} [Groupoid.{v} C] (a : C) :
    Groupoid.inv (𝟙 a) = 𝟙 a :=
  (Category.comp_id _).symm.trans (Groupoid.inv_comp (𝟙 a))

private theorem groupoid_inv_square.{u, v} {C : Type u} [Groupoid.{v} C]
    {a b c d : C} (m : a ⟶ b) (αx : a ⟶ c) (αy : b ⟶ d) (n : c ⟶ d)
    (h : m ≫ αy = αx ≫ n) :
    Groupoid.inv n ≫ Groupoid.inv αx ≫ m = Groupoid.inv αy := by
  calc
    Groupoid.inv n ≫ Groupoid.inv αx ≫ m
        = Groupoid.inv n ≫ Groupoid.inv αx ≫ (m ≫ αy) ≫ Groupoid.inv αy := by
            simp [Category.assoc]
    _ = Groupoid.inv n ≫ Groupoid.inv αx ≫ (αx ≫ n) ≫ Groupoid.inv αy := by rw [h]
    _ = Groupoid.inv αy := by simp [Category.assoc]

private theorem map_eqToHom_id_apply {q : Poly.{ℓ₁, m₁, κ₁}} {a : q.A} (e : a = a)
    (z : q.B.obj a) : q.B.map (eqToHom e) z = z := by simp

private theorem comp_eqToHom_self {C : Type ℓ} [Category.{m} C] {a b : C} (φ : a ⟶ b)
    (e : b = b) : φ ≫ eqToHom e = φ := by simp

private theorem heq_snd_of_arg_eq {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y : CompPos p q} (u : x ⟶ y) {b₁ b₂ : p.B.obj x.fst} (hb : b₁ = b₂) :
    HEq (u.snd b₁) (u.snd b₂) := by cases hb; rfl

private theorem map_congr_hom_heq {q : Poly.{ℓ₁, m₁, κ₁}} {a₁ a₂ c : q.A}
    (ha : a₁ = a₂) {m₁ : a₁ ⟶ c} {m₂ : a₂ ⟶ c} (hm : HEq m₁ m₂)
    {z₁ : q.B.obj a₁} {z₂ : q.B.obj a₂} (hz : HEq z₁ z₂) :
    q.B.map m₁ z₁ = q.B.map m₂ z₂ := by
  subst ha; cases eq_of_heq hm; cases eq_of_heq hz; rfl

private theorem heq_map_eqToHom {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {a : p.A} (γ : p.B.obj a → q.A) {b₁ b₂ : p.B.obj a} (e : b₁ = b₂)
    (z : q.B.obj (γ b₁)) :
    HEq (q.B.map (eqToHom (congrArg γ e)) z) z := by
  cases e; simp

private theorem heq_eqToHom_comp_comp_eqToHom {C : Type ℓ} [Category.{m} C]
    {a₀ a₁ b₀ b₁ c : C} (ha : a₀ = a₁) (hb : b₀ = b₁) (hb₁ : b₁ = c) (hb₀ : b₀ = c)
    {m₀ : a₀ ⟶ b₀} {m₁ : a₁ ⟶ b₁} (hm : HEq m₀ m₁) :
    HEq (eqToHom ha ≫ m₁ ≫ eqToHom hb₁) (m₀ ≫ eqToHom hb₀) := by
  subst ha; subst hb; subst hb₁; cases eq_of_heq hm; simp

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
  refine Lens.ext hF (Function.hfunext rfl fun x₁ _ hx ↦ ?_)
  cases hx
  exact Function.hfunext (congrArg Q.B.obj (hobj x₁)) fun d₁ d₂ hd ↦ heq_of_eq (hdir x₁ d₁ d₂ hd)

/-! ### Jump Structures on Polynomial Distributors (`JumpStructure`, `TotalJumpStructure`) -/

/-- A jump structure of a lens `φ : p ⇆ s` on a polynomial distributor `d : (p ◃ q) ⇆ (r ◃ s)`,
consisting of a factoring lens `factor : (p ◃ q) ⇆ (r ⊗ s)` through the Dirichlet tensor product,
a lens homotopy witnessing that `d` is homotopic to `factor.comp (indep r s)`, and a commuting
double-category square with top lens `factor`, bottom lens `φ`, left chart `chartCompFst p q`, and
right chart `chartTensorSnd r s`. -/
structure JumpStructure {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : p ⇆ s) (d : (p ◃ q) ⇆ (r ◃ s)) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃) where
  /-- The factoring lens `(p ◃ q) ⇆ (r ⊗ s)` through the Dirichlet tensor product. -/
  factor : (p ◃ q) ⇆ (r ⊗ s)
  /-- Homotopy witnessing that `d` factors through `indep r s` along `factor`. -/
  indep_homotopy : LensHomotopy d (factor.comp (indep r s))
  /-- Double-category square witnessing that `factor` acts as `φ` along projections. -/
  square : DoubleSquare factor φ (chartCompFst p q) (chartTensorSnd r s)

/-- The total space of jump structures on a distributor `d : (p ◃ q) ⇆ (r ◃ s)`, summing
`JumpStructure φ d` over all base lenses `φ : p ⇆ s`. -/
def TotalJumpStructure {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} (d : (p ◃ q) ⇆ (r ◃ s)) :
    Type (max ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃) :=
  Σ φ : p ⇆ s, JumpStructure φ d

/-- Unfolding equation for `TotalJumpStructure`. -/
theorem totalJumpStructure_def {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} (d : (p ◃ q) ⇆ (r ◃ s)) :
    TotalJumpStructure d = Σ φ : p ⇆ s, JumpStructure φ d := rfl

namespace JumpStructure

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}

/-- Transport a `JumpStructure` along a `LensHomotopy` on the distributor `d` and a `LensHomotopy`
on the base lens `φ`. -/
def ofHomotopy {φ₁ φ₂ : p ⇆ s} {d₁ d₂ : (p ◃ q) ⇆ (r ◃ s)}
    (eφ : LensHomotopy φ₁ φ₂) (ed : LensHomotopy d₁ d₂) (J : JumpStructure φ₁ d₁) :
    JumpStructure φ₂ d₂ where
  factor := J.factor
  indep_homotopy := ed.symm.trans J.indep_homotopy
  square := DoubleSquare.ofBotHomotopy eφ J.square

/-- Factoring lens of `JumpStructure.ofHomotopy`. -/
@[simp, grind =] theorem ofHomotopy_factor {φ₁ φ₂ : p ⇆ s} {d₁ d₂ : (p ◃ q) ⇆ (r ◃ s)}
    (eφ : LensHomotopy φ₁ φ₂) (ed : LensHomotopy d₁ d₂) (J : JumpStructure φ₁ d₁) :
    (J.ofHomotopy eφ ed).factor = J.factor := rfl

end JumpStructure

/-! ### Factorization of Twisted-Arrow Exponential Lenses Through `r ⊗ s` -/

section TwExpToTensor

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} {φ : p ⇆ s}

/-- Canonical lens `(p ◃ q) ⇆ (r ⊗ s)` factoring `twExpToDistributor f` through `indep r s` for
any twisted-arrow exponential lens `f : twExpPoly p s φ q ⇆ r`. -/
def twExpToTensor (f : twExpPoly p s φ q ⇆ r) : (p ◃ q) ⇆ (r ⊗ s) where
  onPos :=
    { obj := fun x ↦ ⟨f.onPos.obj x, φ.onPos.obj x.fst⟩
      map := fun u ↦ { fst := f.onPos.map u, snd := φ.onPos.map u.fst }
      map_id := fun x ↦ TensorPosHom.ext (f.onPos.map_id x) (φ.onPos.map_id x.fst)
      map_comp := fun u v ↦
        TensorPosHom.ext (f.onPos.map_comp u v) (φ.onPos.map_comp u.fst v.fst) }
  onDir x bd := ⟨φ.onDir x.fst bd.2, f.onDir x bd.1 bd.2⟩
  onDir_natural u bd :=
    (twExpToDistributor f).onDir_natural u ⟨bd.1, bd.2⟩

/-- Forward position of `twExpToTensor f` at `x : CompPos p q`. -/
@[simp, grind =] theorem twExpToTensor_onPos_obj (f : twExpPoly p s φ q ⇆ r) (x : CompPos p q) :
    (twExpToTensor f).onPos.obj x = ⟨f.onPos.obj x, φ.onPos.obj x.fst⟩ := rfl

/-- First morphism component of `(twExpToTensor f).onPos.map u`. -/
@[simp, grind =] theorem twExpToTensor_onPos_map_fst (f : twExpPoly p s φ q ⇆ r)
    {x y : CompPos p q} (u : x ⟶ y) :
    ((twExpToTensor f).onPos.map u).fst = f.onPos.map u := rfl

/-- Second morphism component of `(twExpToTensor f).onPos.map u`. -/
@[simp, grind =] theorem twExpToTensor_onPos_map_snd (f : twExpPoly p s φ q ⇆ r)
    {x y : CompPos p q} (u : x ⟶ y) :
    ((twExpToTensor f).onPos.map u).snd = φ.onPos.map u.fst := rfl

/-- Backward direction map of `twExpToTensor f`. -/
@[simp, grind =] theorem twExpToTensor_onDir (f : twExpPoly p s φ q ⇆ r) (x : CompPos p q)
    (bd : r.B.obj (f.onPos.obj x) × s.B.obj (φ.onPos.obj x.fst)) :
    (twExpToTensor f).onDir x bd = ⟨φ.onDir x.fst bd.2, f.onDir x bd.1 bd.2⟩ := rfl

/-- Strict factorization `(twExpToTensor f).comp (indep r s) = twExpToDistributor f`. -/
@[simp, grind =] theorem twExpToTensor_comp_indep (f : twExpPoly p s φ q ⇆ r) :
    (twExpToTensor f).comp (indep r s) = twExpToDistributor f := rfl

/-- Canonical commuting double square between `twExpToTensor f` and `φ` along `chartCompFst p q`
and `chartTensorSnd r s`. -/
def twExpToTensorSquare (f : twExpPoly p s φ q ⇆ r) :
    DoubleSquare (twExpToTensor f) φ (chartCompFst p q) (chartTensorSnd r s) where
  posHom := 𝟙 ((chartCompFst p q).onPos ⋙ φ.onPos)
  dir_eq x bd := by
    let d₂ : s.B.obj (φ.onPos.obj x.fst) := bd.2
    change φ.onDir x.fst d₂ = φ.onDir x.fst (s.B.map (𝟙 (φ.onPos.obj x.fst)) d₂)
    rw [s.B.map_id, types_id_apply]

/-- Position natural transformation component of `twExpToTensorSquare f` at `x`. -/
@[simp, grind =] theorem twExpToTensorSquare_posHom_app (f : twExpPoly p s φ q ⇆ r)
    (x : CompPos p q) :
    (twExpToTensorSquare f).posHom.app x = 𝟙 (φ.onPos.obj x.fst) := rfl

/-- Construct a `JumpStructure φ d` from a twisted-arrow exponential lens
`f : twExpPoly p s φ q ⇆ r` and a homotopy `LensHomotopy d (twExpToDistributor f)`. -/
def JumpStructure.ofTwExpLens (f : twExpPoly p s φ q ⇆ r) {d : (p ◃ q) ⇆ (r ◃ s)}
    (h : LensHomotopy d (twExpToDistributor f)) : JumpStructure φ d where
  factor := twExpToTensor f
  indep_homotopy := by simpa only [twExpToTensor_comp_indep] using h
  square := twExpToTensorSquare f

/-- Factoring lens of `JumpStructure.ofTwExpLens f h`. -/
@[simp, grind =] theorem JumpStructure.ofTwExpLens_factor (f : twExpPoly p s φ q ⇆ r)
    {d : (p ◃ q) ⇆ (r ◃ s)} (h : LensHomotopy d (twExpToDistributor f)) :
    (JumpStructure.ofTwExpLens f h).factor = twExpToTensor f := rfl

/-- Canonical `JumpStructure φ (twExpToDistributor f)` associated to any
`f : twExpPoly p s φ q ⇆ r`. -/
def JumpStructure.ofTwExpDistributor (f : twExpPoly p s φ q ⇆ r) :
    JumpStructure φ (twExpToDistributor f) :=
  JumpStructure.ofTwExpLens f (LensHomotopy.refl _)

end TwExpToTensor

/-! ### Extraction of Twisted-Arrow Exponential Lenses from Jump Structures -/

namespace JumpStructure

section Extraction

variable {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
  {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
  {φ : p ⇆ s} {d : (p ◃ q) ⇆ (r ◃ s)}

/-- Outer direction identity `(J.factor.onDir x (dr, s.B.map (Groupoid.inv α_x) ds)).1 =
φ.onDir x.fst ds` derived from the commuting double square of a jump structure `J`. -/
theorem factor_onDir_fst_eq (J : JumpStructure φ d) (x : CompPos p q)
    (dr : r.B.obj (J.factor.onPos.obj x).fst) (ds : s.B.obj (φ.onPos.obj x.fst)) :
    (J.factor.onDir x (dr, s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)).1 =
      φ.onDir x.fst ds := by
  have hsq := J.square.dir_eq x (dr, s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)
  change (J.factor.onDir x (dr, s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)).1 =
    φ.onDir x.fst
      (s.B.map (J.square.posHom.app x) (s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)) at hsq
  exact hsq.trans (congrArg (φ.onDir x.fst) (s.map_map_inv (J.square.posHom.app x) ds))

/-- Extract the canonical twisted-arrow exponential lens `twExpPoly p s φ q ⇆ r` corresponding to
a jump structure `J : JumpStructure φ d`. -/
def toTwExpLens (J : JumpStructure φ d) : twExpPoly p s φ q ⇆ r where
  onPos := J.factor.onPos ⋙ (chartTensorFst r s).onPos
  onDir x dr ds :=
    q.B.map (eqToHom (congrArg x.snd (J.factor_onDir_fst_eq x dr ds)))
      (J.factor.onDir x (dr, s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)).2
  onDir_natural {x y} u dr := by
    let x' : CompPos p q := x
    let y' : CompPos p q := y
    let u' : x' ⟶ y' := u
    funext (ds' : s.B.obj (φ.onPos.obj y'.fst))
    let αx : (J.factor.onPos.obj x').snd ⟶ φ.onPos.obj x'.fst := J.square.posHom.app x'
    let αy : (J.factor.onPos.obj y').snd ⟶ φ.onPos.obj y'.fst := J.square.posHom.app y'
    let ds₀ : s.B.obj (φ.onPos.obj x'.fst) := s.B.map (Groupoid.inv (φ.onPos.map u'.fst)) ds'
    let w₀ : s.B.obj (J.factor.onPos.obj x').snd := s.B.map (Groupoid.inv αx) ds₀
    let w' : s.B.obj (J.factor.onPos.obj y').snd := s.B.map (Groupoid.inv αy) ds'
    have hw : s.B.map (J.factor.onPos.map u').snd w₀ = w' := by
      have hinv := groupoid_inv_square (J.factor.onPos.map u').snd αx αy (φ.onPos.map u'.fst)
        (J.square.posHom.naturality u')
      dsimp only [w₀, ds₀, w']
      rw [← types_comp_apply (s.B.map (Groupoid.inv αx)) (s.B.map _), ← s.B.map_comp,
        ← types_comp_apply (s.B.map (Groupoid.inv (φ.onPos.map u'.fst))) (s.B.map _),
        ← s.B.map_comp, hinv]
    let pair₀ := J.factor.onDir x' (dr, w₀)
    let dr' : r.B.obj (J.factor.onPos.obj y').fst := r.B.map (J.factor.onPos.map u').fst dr
    let pair' := J.factor.onDir y' (dr', w')
    have hnat : (p ◃ q).B.map u' pair₀ = pair' := by
      have hfn := J.factor.onDir_natural u' (dr, w₀)
      change (p ◃ q).B.map u' pair₀ =
        J.factor.onDir y' (dr', s.B.map (J.factor.onPos.map u').snd w₀) at hfn
      rwa [hw] at hfn
    have hfst₀ : pair₀.1 = φ.onDir x'.fst ds₀ := J.factor_onDir_fst_eq x' dr ds₀
    have hfst' : pair'.1 = φ.onDir y'.fst ds' := J.factor_onDir_fst_eq y' dr' ds'
    have hsnd_heq : HEq (q.B.map (u'.snd pair₀.1) pair₀.2) pair'.2 := by
      have hnat' : (⟨p.B.map u'.fst pair₀.1, q.B.map (u'.snd pair₀.1) pair₀.2⟩ :
          (p ◃ q).B.obj y') = pair' := hnat
      exact (Sigma.ext_iff.mp hnat').2
    change q.B.map
        (u'.snd (φ.onDir x'.fst ds₀) ≫ eqToHom (congrArg y'.snd (twExp_dir_eq φ u'.fst ds')))
        (q.B.map (eqToHom (congrArg x'.snd hfst₀)) pair₀.2) =
      q.B.map (eqToHom (congrArg y'.snd hfst')) pair'.2
    rw [← types_comp_apply (q.B.map _) (q.B.map _), ← q.B.map_comp]
    have hb_nat : p.B.map u'.fst pair₀.1 = pair'.1 :=
      (Sigma.ext_iff.mp (hnat : (⟨p.B.map u'.fst pair₀.1, q.B.map (u'.snd pair₀.1) pair₀.2⟩ :
        (p ◃ q).B.obj y') = pair')).1
    have hhom_heq :
        HEq (eqToHom (congrArg x'.snd hfst₀) ≫
            u'.snd (φ.onDir x'.fst ds₀) ≫ eqToHom (congrArg y'.snd (twExp_dir_eq φ u'.fst ds')))
          (u'.snd pair₀.1 ≫ eqToHom (congrArg y'.snd (hb_nat.trans hfst'))) :=
      heq_eqToHom_comp_comp_eqToHom (congrArg x'.snd hfst₀)
        (congrArg (fun b ↦ y'.snd (p.B.map u'.fst b)) hfst₀)
        (congrArg y'.snd (twExp_dir_eq φ u'.fst ds'))
        (congrArg y'.snd (hb_nat.trans hfst'))
        (heq_snd_of_arg_eq u' hfst₀)
    have hstep := map_congr_hom_heq rfl hhom_heq (HEq.rfl (a := pair₀.2))
    rw [hstep, q.B.map_comp, types_comp_apply]
    have heq_eq : eqToHom (congrArg y'.snd (hb_nat.trans hfst')) =
        eqToHom (congrArg y'.snd hb_nat) ≫ eqToHom (congrArg y'.snd hfst') := by simp
    rw [heq_eq, q.B.map_comp, types_comp_apply]
    congr 1
    exact eq_of_heq ((heq_map_eqToHom y'.snd hb_nat
      (q.B.map (u'.snd pair₀.1) pair₀.2)).trans hsnd_heq)

/-- Forward position of `J.toTwExpLens` at `x : CompPos p q`. -/
@[simp, grind =] theorem toTwExpLens_onPos_obj (J : JumpStructure φ d) (x : CompPos p q) :
    J.toTwExpLens.onPos.obj x = (J.factor.onPos.obj x).fst := rfl

/-- Morphism action of `J.toTwExpLens.onPos`. -/
@[simp, grind =] theorem toTwExpLens_onPos_map (J : JumpStructure φ d)
    {x y : CompPos p q} (u : x ⟶ y) :
    J.toTwExpLens.onPos.map u = (J.factor.onPos.map u).fst := rfl

/-- Backward direction map of `J.toTwExpLens`. -/
@[simp, grind =] theorem toTwExpLens_onDir (J : JumpStructure φ d) (x : CompPos p q)
    (dr : r.B.obj (J.factor.onPos.obj x).fst) (ds : s.B.obj (φ.onPos.obj x.fst)) :
    J.toTwExpLens.onDir x dr ds =
      q.B.map (eqToHom (congrArg x.snd (J.factor_onDir_fst_eq x dr ds)))
        (J.factor.onDir x (dr, s.B.map (Groupoid.inv (J.square.posHom.app x)) ds)).2 := rfl

/-- Canonical homotopy between `J.factor.comp (indep r s)` and `twExpToDistributor J.toTwExpLens`
induced on inner positions by `J.square.posHom`. -/
def factorCompIndepHomotopy (J : JumpStructure φ d) :
    LensHomotopy (J.factor.comp (indep r s)) (twExpToDistributor J.toTwExpLens) where
  onPosHom :=
    { app := fun x ↦
        { fst := 𝟙 (J.factor.onPos.obj x).fst
          snd := fun _ ↦ J.square.posHom.app x }
      naturality := fun {x y} u ↦ by
        have hfst : ((indep r s).onPos.map (J.factor.onPos.map u) ≫
            ({ fst := 𝟙 (J.factor.onPos.obj y).fst,
               snd := fun _ ↦ J.square.posHom.app y } :
              (J.factor.comp (indep r s)).onPos.obj y ⟶
                (twExpToDistributor J.toTwExpLens).onPos.obj y)).fst =
          (({ fst := 𝟙 (J.factor.onPos.obj x).fst,
              snd := fun _ ↦ J.square.posHom.app x } :
              (J.factor.comp (indep r s)).onPos.obj x ⟶
                (twExpToDistributor J.toTwExpLens).onPos.obj x) ≫
            (twExpToDistributor J.toTwExpLens).onPos.map u).fst := by
          change (J.factor.onPos.map u).fst ≫ 𝟙 (J.factor.onPos.obj y).fst =
            𝟙 (J.factor.onPos.obj x).fst ≫ (J.factor.onPos.map u).fst
          simp
        refine CompPosHom.ext_of_fst_heq hfst fun _ ↦ heq_of_eq ?_
        rw [CompPos.comp_snd, CompPos.comp_snd]
        exact (congrArg ((J.factor.onPos.map u).snd ≫ ·)
            (comp_eqToHom_self (J.square.posHom.app y) _)).trans
          ((J.square.posHom.naturality u).trans
            (congrArg (J.square.posHom.app x ≫ ·)
              (comp_eqToHom_self (φ.onPos.map u.fst) _).symm)) }
  onDir_eq x bd := by
    rcases bd with ⟨dr, ds₀⟩
    let αx : (J.factor.onPos.obj x).snd ⟶ φ.onPos.obj x.fst := J.square.posHom.app x
    let dr₀ : r.B.obj (J.factor.onPos.obj x).fst := dr
    let w : s.B.obj (J.factor.onPos.obj x).snd := ds₀
    let ds' : s.B.obj (φ.onPos.obj x.fst) := s.B.map αx w
    have hdr : r.B.map (𝟙 (J.factor.onPos.obj x).fst) dr₀ = dr₀ := by
      rw [r.B.map_id, types_id_apply]
    have hw : s.B.map (Groupoid.inv αx) ds' = w := s.map_inv_map αx w
    have hfst : (J.factor.onDir x (dr₀, w)).1 = φ.onDir x.fst ds' := by
      have hsq := J.square.dir_eq x (dr₀, w)
      exact hsq
    change J.factor.onDir x (dr₀, w) =
      ⟨φ.onDir x.fst ds', J.toTwExpLens.onDir x (r.B.map (𝟙 (J.factor.onPos.obj x).fst) dr₀) ds'⟩
    rw [hdr, toTwExpLens_onDir]
    refine Sigma.ext hfst ?_
    have hpair : ∀ (w₁ : s.B.obj (J.factor.onPos.obj x).snd) (_ : w₁ = w)
        (hf₁ : (J.factor.onDir x (dr₀, w₁)).1 = φ.onDir x.fst ds'),
        HEq (J.factor.onDir x (dr₀, w)).2
          (q.B.map (eqToHom (congrArg x.snd hf₁)) (J.factor.onDir x (dr₀, w₁)).2) := by
      rintro w₁ rfl hf₁
      exact (heq_map_eqToHom x.snd hf₁ (J.factor.onDir x (dr₀, w₁)).2).symm
    exact hpair _ hw (J.factor_onDir_fst_eq x dr₀ ds')

/-- Every jump structure `J : JumpStructure φ d` canonically exhibits a homotopy
`LensHomotopy d (twExpToDistributor J.toTwExpLens)`. -/
def homotopy_twExpToDistributor (J : JumpStructure φ d) :
    LensHomotopy d (twExpToDistributor J.toTwExpLens) :=
  J.indep_homotopy.trans J.factorCompIndepHomotopy

/-- Extracting `toTwExpLens` from `JumpStructure.ofTwExpLens f h` strictly recovers `f`. -/
@[simp, grind =] theorem ofTwExpLens_toTwExpLens (f : twExpPoly p s φ q ⇆ r)
    (h : LensHomotopy d (twExpToDistributor f)) :
    (JumpStructure.ofTwExpLens f h).toTwExpLens = f := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun x dr₁ _ hdr ↦ ?_)
  cases eq_of_heq hdr
  funext ds
  change q.B.map (eqToHom _)
      (f.onDir x dr₁ (s.B.map (Groupoid.inv (𝟙 (φ.onPos.obj x.fst))) ds)) =
    f.onDir x dr₁ ds
  have hinv : s.B.map (Groupoid.inv (𝟙 (φ.onPos.obj x.fst))) ds = ds := by
    rw [groupoid_inv_id, s.B.map_id, types_id_apply]
  have haux : ∀ (ds₁ : s.B.obj (φ.onPos.obj x.fst)) (_ : ds₁ = ds)
      (e : x.snd (φ.onDir x.fst ds₁) = x.snd (φ.onDir x.fst ds)),
      q.B.map (eqToHom e) (f.onDir x dr₁ ds₁) = f.onDir x dr₁ ds := by
    rintro ds₁ rfl e; exact map_eqToHom_id_apply e _
  exact haux _ hinv _

/-- Extracting `toTwExpLens` from `JumpStructure.ofTwExpDistributor f` strictly recovers `f`. -/
@[simp, grind =] theorem ofTwExpDistributor_toTwExpLens (f : twExpPoly p s φ q ⇆ r) :
    (JumpStructure.ofTwExpDistributor f).toTwExpLens = f :=
  ofTwExpLens_toTwExpLens f (LensHomotopy.refl _)

end Extraction

end JumpStructure

/-- Inhabitation equivalence characterizing jump structures of `φ : p ⇆ s` on
`d : (p ◃ q) ⇆ (r ◃ s)`: `JumpStructure φ d` is nonempty if and only if `d` is homotopic to
`twExpToDistributor f` for some lens `f : twExpPoly p s φ q ⇆ r`. -/
theorem nonempty_jumpStructure_iff {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (φ : p ⇆ s) (d : (p ◃ q) ⇆ (r ◃ s)) :
    Nonempty (JumpStructure φ d) ↔
      ∃ f : twExpPoly p s φ q ⇆ r, Nonempty (LensHomotopy d (twExpToDistributor f)) :=
  ⟨fun ⟨J⟩ ↦ ⟨J.toTwExpLens, ⟨J.homotopy_twExpToDistributor⟩⟩,
   fun ⟨f, ⟨h⟩⟩ ↦ ⟨JumpStructure.ofTwExpLens f h⟩⟩

/-- Inhabitation equivalence characterizing `TotalJumpStructure d`: a distributor
`d : (p ◃ q) ⇆ (r ◃ s)` admits a jump structure if and only if it is homotopic to
`twExpToDistributor f` for some base lens `φ : p ⇆ s` and `f : twExpPoly p s φ q ⇆ r`. -/
theorem nonempty_totalJumpStructure_iff {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}} (d : (p ◃ q) ⇆ (r ◃ s)) :
    Nonempty (TotalJumpStructure d) ↔
      ∃ (φ : p ⇆ s) (f : twExpPoly p s φ q ⇆ r),
        Nonempty (LensHomotopy d (twExpToDistributor f)) :=
  ⟨fun ⟨⟨φ, J⟩⟩ ↦ ⟨φ, J.toTwExpLens, ⟨J.homotopy_twExpToDistributor⟩⟩,
   fun ⟨φ, f, ⟨h⟩⟩ ↦ ⟨⟨φ, JumpStructure.ofTwExpLens f h⟩⟩⟩

/-! ### Explicit Distributor Without Any Jump Structure -/

/-- Explicit distributor `(unitPoly ◃ unitPoly) ⇆ (Poly.ofFamily PUnit (fun _ ↦ Bool) ◃
Poly.ofFamily Bool (fun _ ↦ PUnit))` whose inner position family sends `true` to `⟨true⟩` and
`false` to `⟨false⟩`, and therefore cannot be homotopic to any constant-inner-family
`twExpToDistributor f`. -/
def nonJumpDistributor :
    (unitPoly ◃ unitPoly) ⇆
      (Poly.ofFamily PUnit (fun _ ↦ Bool) ◃ Poly.ofFamily Bool (fun _ ↦ PUnit)) where
  onPos :=
    { obj := fun _ ↦ ⟨⟨PUnit.unit⟩, fun b ↦ ⟨b⟩⟩
      map := fun _ ↦ { fst := ⟨rfl⟩, snd := fun _ ↦ ⟨rfl⟩ }
      map_id := fun _ ↦ CompPosHom.ext_of_fst_heq rfl fun _ ↦ HEq.rfl
      map_comp := fun _ _ ↦ CompPosHom.ext_of_fst_heq rfl fun _ ↦ HEq.rfl }
  onDir _ _ := ⟨PUnit.unit, PUnit.unit⟩
  onDir_natural _ _ := rfl

/-- `nonJumpDistributor` admits no jump structure over any base lens `φ`. -/
theorem isEmpty_totalJumpStructure_nonJumpDistributor :
    IsEmpty (TotalJumpStructure nonJumpDistributor) := by
  refine ⟨fun ⟨φ, J⟩ ↦ ?_⟩
  let h := J.homotopy_twExpToDistributor
  let x₀ : CompPos unitPoly unitPoly := ⟨UnitPos.tt, fun _ ↦ UnitPos.tt⟩
  have ht : (⟨true⟩ : (Poly.ofFamily Bool (fun _ ↦ PUnit)).A).as =
      (φ.onPos.obj UnitPos.tt).as :=
    ((h.onPosHom.app x₀).snd true).down
  have hf : (⟨false⟩ : (Poly.ofFamily Bool (fun _ ↦ PUnit)).A).as =
      (φ.onPos.obj UnitPos.tt).as :=
    ((h.onPosHom.app x₀).snd false).down
  exact Bool.noConfusion (ht.trans hf.symm)

/-- Not every distributor `d : (p ◃ q) ⇆ (r ◃ s)` admits a jump structure (equivalently, not every
distributor is homotopic to `twExpToDistributor f` for some `φ : p ⇆ s` and
`f : twExpPoly p s φ q ⇆ r`). -/
theorem exists_distributor_without_jumpStructure :
    ∃ (p q r s : Poly.{0, 0, 0}) (d : (p ◃ q) ⇆ (r ◃ s)), IsEmpty (TotalJumpStructure d) :=
  ⟨unitPoly, unitPoly, Poly.ofFamily PUnit (fun _ ↦ Bool), Poly.ofFamily Bool (fun _ ↦ PUnit),
   nonJumpDistributor, isEmpty_totalJumpStructure_nonJumpDistributor⟩

/-! ### Cartesian Jump Structures and Closure of Universes under `Π`-Types -/

/-- A jump structure `J : JumpStructure φ d` is Cartesian when its corresponding twisted-arrow
exponential lens `J.toTwExpLens : twExpPoly p s φ q ⇆ r` is Cartesian. -/
def JumpStructure.IsCartesian {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {φ : p ⇆ s} {d : (p ◃ q) ⇆ (r ◃ s)} (J : JumpStructure φ d) : Prop :=
  J.toTwExpLens.IsCartesian

/-- Unfolding lemma for `JumpStructure.IsCartesian`. -/
theorem JumpStructure.isCartesian_def {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {φ : p ⇆ s} {d : (p ◃ q) ⇆ (r ◃ s)} (J : JumpStructure φ d) :
    J.IsCartesian ↔ J.toTwExpLens.IsCartesian := Iff.rfl

/-- Characterization of `JumpStructure.IsCartesian` via `J.toTwExpLens.IsCartesian`. -/
@[simp, grind =] theorem JumpStructure.isCartesian_iff {p : Poly.{ℓ₀, m₀, κ₀}}
    {q : Poly.{ℓ₁, m₁, κ₁}} {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {φ : p ⇆ s} {d : (p ◃ q) ⇆ (r ◃ s)} (J : JumpStructure φ d) :
    J.IsCartesian ↔ J.toTwExpLens.IsCartesian := Iff.rfl

/-- `JumpStructure.ofTwExpLens f h` is Cartesian if and only if `f` is Cartesian. -/
theorem JumpStructure.isCartesian_ofTwExpLens_iff
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    {φ : p ⇆ s} (f : twExpPoly p s φ q ⇆ r) {d : (p ◃ q) ⇆ (r ◃ s)}
    (h : LensHomotopy d (twExpToDistributor f)) :
    (JumpStructure.ofTwExpLens f h).IsCartesian ↔ f.IsCartesian := by
  simp

/-- Base-lens rigidity from the third distributive law unit diagram `(DL3)`: if `η : unitPoly ⇆ u`
is Cartesian and a distributor `ℵ : (u ◃ u) ⇆ (u ◃ u)` satisfies `(DL3)` and carries a jump
structure `J : JumpStructure φ ℵ` along `φ : u ⇆ u`, then `Lens.id u` is homotopic to `φ`. -/
noncomputable def lensHomotopy_id_of_dl3_jumpStructure {u : Poly.{ℓ, m, κ}}
    (η : unitPoly ⇆ u) (hη : η.IsCartesian) {ℵ : (u ◃ u) ⇆ (u ◃ u)} {φ : u ⇆ u}
    (hdl3 : LensHomotopy (distrLens (Lens.id u) (Lens.id u) (Lens.id unitPoly) η (distrId1 u))
      (distrLens (Lens.id u) (Lens.id u) η (Lens.id u) ℵ))
    (J : JumpStructure φ ℵ) :
    LensHomotopy (Lens.id u) φ :=
  let L₁ : (u ◃ unitPoly) ⇆ (u ◃ u) :=
    distrLens (Lens.id u) (Lens.id u) (Lens.id unitPoly) η (distrId1 u)
  let L₂ : (u ◃ unitPoly) ⇆ (u ◃ u) :=
    distrLens (Lens.id u) (Lens.id u) η (Lens.id u) (twExpToDistributor J.toTwExpLens)
  let E : LensHomotopy L₁ L₂ :=
    hdl3.trans (distrLensHomotopy (Lens.id u) (Lens.id u) η (Lens.id u)
      J.homotopy_twExpToDistributor)
  let t₀ : u.B.obj (η.onPos.obj UnitPos.tt) := (hη.onDirEquiv UnitPos.tt).symm PUnit.unit
  let emb : u.A ⥤ CompPos u unitPoly := (compUnitRightInv u).onPos
  { onPosHom :=
      { app := fun a ↦ (E.onPosHom.app (emb.obj a)).snd t₀
        naturality := fun {a₁ a₂} m ↦ by
          change m ≫ (E.onPosHom.app (emb.obj a₂)).snd t₀ =
            (E.onPosHom.app (emb.obj a₁)).snd t₀ ≫ φ.onPos.map m
          have hnat := E.onPosHom.naturality (emb.map m)
          have hfst_nat : (L₁.onPos.map (emb.map m) ≫ E.onPosHom.app (emb.obj a₂)).fst =
              (E.onPosHom.app (emb.obj a₁) ≫ L₂.onPos.map (emb.map m)).fst :=
            congrArg CompPosHom.fst hnat
          have hsnd := (CompPosHom.ext_iff_of_fst_eq hfst_nat).mp hnat t₀
          have hcompL := CompPos.comp_snd (p := u) (q := u)
            (L₁.onPos.map (emb.map m)) (E.onPosHom.app (emb.obj a₂)) t₀
          have hcompR := CompPos.comp_snd (p := u) (q := u)
            (E.onPosHom.app (emb.obj a₁)) (L₂.onPos.map (emb.map m)) t₀
          rw [hcompL, hcompR] at hsnd
          have hL₁_snd' : (L₁.onPos.map (emb.map m)).snd t₀ = m := by
            have h1 : ∀ e : a₂ = a₂, m ≫ eqToHom e = m := fun _ ↦ by
              rw [eqToHom_refl, Category.comp_id]
            exact h1 _
          have hL₂_snd : ∀ z : u.B.obj (L₂.onPos.obj (emb.obj a₁)).fst,
              (L₂.onPos.map (emb.map m)).snd z = φ.onPos.map m := fun _ ↦ by
            have h1 : ∀ e : φ.onPos.obj a₂ = φ.onPos.obj a₂,
                φ.onPos.map m ≫ eqToHom e = φ.onPos.map m := fun _ ↦ by
              rw [eqToHom_refl, Category.comp_id]
            exact h1 _
          have ht₀ : u.B.map (L₁.onPos.map (emb.map m)).fst t₀ = t₀ := by
            change u.B.map (η.onPos.map (𝟙 UnitPos.tt)) t₀ = t₀
            rw [η.onPos.map_id, u.B.map_id, types_id_apply]
          have h_eqid : ∀ {x y : u.A} (g : x ⟶ y) (e : y = y), g ≫ eqToHom e = g :=
            fun g _ ↦ by rw [eqToHom_refl, Category.comp_id]
          have hL : ∀ (t₁ : (u.B.obj (L₁.onPos.obj (emb.obj a₂)).fst)) (_ : t₁ = t₀)
              (e₁ : φ.onPos.obj a₂ = φ.onPos.obj a₂) (e₂ : φ.onPos.obj a₂ = φ.onPos.obj a₂),
              (((L₁.onPos.map (emb.map m)).snd t₀ ≫
                  (E.onPosHom.app (emb.obj a₂)).snd t₁ ≫ eqToHom e₁) ≫
                eqToHom e₂) =
                m ≫ (E.onPosHom.app (emb.obj a₂)).snd t₀ := by
            rintro t₁ rfl e₁ e₂
            exact (h_eqid _ e₂).trans ((congrArg (· ≫ _) hL₁_snd').trans
              (congrArg (m ≫ ·) (h_eqid ((E.onPosHom.app (emb.obj a₂)).snd t₀) e₁)))
          have hR : ∀ (e₃ : φ.onPos.obj a₂ = φ.onPos.obj a₂),
              ((E.onPosHom.app (emb.obj a₁)).snd t₀ ≫
                (L₂.onPos.map (emb.map m)).snd
                  (u.B.map (E.onPosHom.app (emb.obj a₁)).fst t₀) ≫
                eqToHom e₃) =
              (E.onPosHom.app (emb.obj a₁)).snd t₀ ≫ φ.onPos.map m := fun e₃ ↦
            congrArg ((E.onPosHom.app (emb.obj a₁)).snd t₀ ≫ ·)
              ((h_eqid _ e₃).trans (hL₂_snd _))
          exact (hL _ ht₀ _ _).symm.trans (hsnd.trans (hR _)) }
    onDir_eq := fun a b ↦ congrArg Sigma.fst (E.onDir_eq (emb.obj a) ⟨t₀, b⟩) }

/-- Extracting a Cartesian `Π`-type lens `(u ⇈ u) ⇆ u` from any Cartesian jump structure `J` on a
distributor `ℵ : (u ◃ u) ⇆ (u ◃ u)` satisfying the third distributive law unit coherence
`(DL3)`. -/
theorem exists_cartesian_pi_of_dl3_cartesian_jumpStructure {u : Poly.{ℓ, m, κ}}
    (η : unitPoly ⇆ u) (hη : η.IsCartesian) {ℵ : (u ◃ u) ⇆ (u ◃ u)} {φ : u ⇆ u}
    (hdl3 : LensHomotopy (distrLens (Lens.id u) (Lens.id u) (Lens.id unitPoly) η (distrId1 u))
      (distrLens (Lens.id u) (Lens.id u) η (Lens.id u) ℵ))
    (J : JumpStructure φ ℵ) (hJ : J.IsCartesian) :
    ∃ π : (u ⇈ u) ⇆ u, π.IsCartesian := by
  let e : LensHomotopy (Lens.id u) φ := lensHomotopy_id_of_dl3_jumpStructure η hη hdl3 J
  let e' : LensHomotopy (Lens.id u) ((Lens.id u).comp (φ.comp (Lens.id u))) := e
  let tr : (u ⇈ u) ⇆ twExpPoly u u φ u :=
    twExpLens u u (Lens.id u) φ (Lens.id u) (Lens.id u) (Lens.id u) e'
  have htr : tr.IsCartesian :=
    isCartesian_twExpLens u u (Lens.id u) φ (Lens.id u) (Lens.id u) (Lens.id u) e'
      (Lens.IsCartesian.id u) (Lens.IsCartesian.id u)
  exact ⟨tr.comp J.toTwExpLens, htr.comp hJ⟩

/-- Extracting a Cartesian `Π`-type lens `(u ⇈ u) ⇆ u` from any Cartesian jump structure `J` on a
self-distributive law `ℵ : (u ◃ u) ⇆ (u ◃ u)` of `(u, η, μ)`. -/
theorem exists_cartesian_pi_of_cartesian_jumpStructure {u : Poly.{ℓ, m, κ}}
    (η : unitPoly ⇆ u) (hη : η.IsCartesian) (μ : (u ◃ u) ⇆ u)
    {ℵ : (u ◃ u) ⇆ (u ◃ u)} {φ : u ⇆ u}
    (D : IsDistributiveLaw u η μ u η μ ℵ)
    (J : JumpStructure φ ℵ) (hJ : J.IsCartesian) :
    ∃ π : (u ⇈ u) ⇆ u, π.IsCartesian :=
  exists_cartesian_pi_of_dl3_cartesian_jumpStructure η hη D.dl3 J hJ

/-- Equivalence between the mere existence of a Cartesian jump structure on a self-distributive
law `ℵ : (u ◃ u) ⇆ (u ◃ u)` and closure of a univalent polynomial universe `u` (equipped with
Cartesian `⊤` and `Σ` lenses `η` and `μ`) under `Π`-types (`∃ π : (u ⇈ u) ⇆ u, π.IsCartesian`). -/
theorem exists_cartesian_jumpStructure_distributiveLaw_iff {u : Poly.{ℓ, m, κ}}
    (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian) :
    (∃ (ℵ : (u ◃ u) ⇆ (u ◃ u)) (φ : u ⇆ u) (_ : IsDistributiveLaw u η μ u η μ ℵ)
      (J : JumpStructure φ ℵ), J.IsCartesian) ↔
      (∃ π : (u ⇈ u) ⇆ u, π.IsCartesian) := by
  constructor
  · rintro ⟨ℵ, φ, D, J, hJ⟩
    exact exists_cartesian_pi_of_cartesian_jumpStructure η hη μ D J hJ
  · rintro ⟨π, hπ⟩
    exact ⟨putativeDistrLaw u π, Lens.id u,
      isDistributiveLaw_putativeDistrLaw hu η hη μ hμ π hπ,
      JumpStructure.ofTwExpDistributor (φ := Lens.id u) π,
      (JumpStructure.isCartesian_ofTwExpLens_iff π _).mpr hπ⟩

end Papers.arxiv_2409_19176
