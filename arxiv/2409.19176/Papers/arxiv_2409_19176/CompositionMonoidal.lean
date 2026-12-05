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
# Monoidal Structure of Polynomial Composition and the Polynomial Monad Theorem

This module formalizes the monoidal coherence lenses of `◃` (the associator `compAssoc` and its
inverse `compAssocInv`, and the left/right unitors `compUnitLeft`/`compUnitRight` and their
inverses `compUnitLeftInv`/`compUnitRightInv`), proves their strict round-trip identities and
Cartesianness, and proves the polynomial monad theorem (`M1`, `M2`) for univalent polynomial
universes equipped with Cartesian `⊤` and `Σ` lenses, all formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.compAssoc`, `Papers.arxiv_2409_19176.compAssocInv`,
  `Papers.arxiv_2409_19176.compAssoc_comp_compAssocInv`,
  `Papers.arxiv_2409_19176.compAssocInv_comp_compAssoc`,
  `Papers.arxiv_2409_19176.isCartesian_compAssoc`,
  `Papers.arxiv_2409_19176.isCartesian_compAssocInv`: associator and inverse associator for `◃`,
  their strict inverse identities, and their Cartesianness.
* `Papers.arxiv_2409_19176.compUnitLeft`, `Papers.arxiv_2409_19176.compUnitLeftInv`,
  `Papers.arxiv_2409_19176.compUnitLeft_comp_compUnitLeftInv`,
  `Papers.arxiv_2409_19176.compUnitLeftInv_comp_compUnitLeft`,
  `Papers.arxiv_2409_19176.isCartesian_compUnitLeft`,
  `Papers.arxiv_2409_19176.isCartesian_compUnitLeftInv`: left unitor and inverse for `◃`.
* `Papers.arxiv_2409_19176.compUnitRight`, `Papers.arxiv_2409_19176.compUnitRightInv`,
  `Papers.arxiv_2409_19176.compUnitRight_comp_compUnitRightInv`,
  `Papers.arxiv_2409_19176.compUnitRightInv_comp_compUnitRight`,
  `Papers.arxiv_2409_19176.isCartesian_compUnitRight`,
  `Papers.arxiv_2409_19176.isCartesian_compUnitRightInv`: right unitor and inverse for `◃`.
* `Papers.arxiv_2409_19176.polyMonadUnitLeft`, `Papers.arxiv_2409_19176.polyMonadUnitRight`,
  `Papers.arxiv_2409_19176.polyMonadAssoc`, `Papers.arxiv_2409_19176.IsPolyMonad`,
  `Papers.arxiv_2409_19176.isPolyMonad_of_isUnivalent`: monad laws (`M1`, `M2`) for any
  univalent polynomial universe equipped with Cartesian `unitPoly ⇆ u` and `(u ◃ u) ⇆ u`
  lenses, together with contractibility of `IsPolyMonad u η μ`.

## Source correspondence

* Section 3.1 (`main.tex`, lines 470–542) & Appendix C, module `sum` (`main.tex`,
  lines 1638–1727): `compAssoc` (`◃assoc`), `compAssocInv` (`◃assoc⁻¹`), `compUnitLeft`
  (`◃unitl`), `compUnitLeftInv` (`◃unitl⁻¹`), `compUnitRight` (`◃unitr`), `compUnitRightInv`
  (`◃unitr⁻¹`), `isCartesian_compAssoc` (`◃assocCart`), `isCartesian_compAssocInv` (`◃assoc⁻¹Cart`),
  `isCartesian_compUnitLeft` (`◃unitlCart`), `isCartesian_compUnitLeftInv` (`◃unitl⁻¹Cart`),
  `isCartesian_compUnitRight` (`◃unitrCart`), `isCartesian_compUnitRightInv` (`◃unitr⁻¹Cart`).
* Section 4, monad theorem (`main.tex`, lines 780–783) & Appendix C, module `PolyMonad`
  (`main.tex`, lines 1732–1753): `polyMonadUnitLeft` (`idl`), `polyMonadUnitRight` (`idr`),
  `polyMonadAssoc` (`assoc`), `IsPolyMonad`, `isPolyMonad_of_isUnivalent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

/-! ### Private Helpers -/

private theorem comp_eqToHom_refl_eq.{ℓ, m} {C : Type ℓ} [Category.{m} C]
    {a b c : C} (u : a ⟶ b) (v : b ⟶ c) (e : c = c) :
    u ≫ v ≫ eqToHom e = u ≫ v := by
  simp

private theorem heq_eqToHom_id.{ℓ, m} {C : Type ℓ} [Category.{m} C]
    {a b : C} (h : a = b) :
    HEq (eqToHom h) (𝟙 a) := by
  cases h
  simp

private theorem heq_comp_eqToHom_right.{ℓ, m} {C : Type ℓ} [Category.{m} C]
    {a b c d : C} (u : a ⟶ b) (v : b ⟶ c) (e : c = d) :
    HEq (u ≫ v ≫ eqToHom e) (u ≫ v) := by
  cases e
  simp

private theorem eqToHom_compPos_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg CompPos.fst h) := by
  cases h
  rfl

private theorem eqToHom_compPos_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q} (h : x = y)
    (b : p.B.obj x.fst) :
    HEq ((eqToHom h).snd b) (𝟙 (x.snd b)) := by
  cases h
  rw [eqToHom_refl, CompPos.id_snd]
  exact heq_eqToHom_id _

private theorem compPosHom_eq_eqToHom.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} {x y : CompPos p q}
    (m : x ⟶ y) (h : x = y)
    (hf : HEq m.fst (𝟙 x.fst))
    (hs : ∀ b : p.B.obj x.fst, HEq (m.snd b) (𝟙 (x.snd b))) :
    m = eqToHom h := by
  cases h
  rw [eqToHom_refl]
  refine CompPosHom.ext_of_fst_heq (eq_of_heq hf) fun b ↦ ?_
  rw [CompPos.id_snd]
  exact (hs b).trans (heq_eqToHom_id _).symm

private theorem compPosHom_eq_comp_eqToHom.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z w : CompPos p q} (m : x ⟶ w) (u₁ : x ⟶ y) (v₁ : y ⟶ z) (h : z = w)
    (hf : HEq m.fst (u₁.fst ≫ v₁.fst))
    (hs : ∀ b : p.B.obj x.fst, HEq (m.snd b) (u₁.snd b ≫ v₁.snd (p.B.map u₁.fst b))) :
    m = u₁ ≫ v₁ ≫ eqToHom h := by
  cases h
  rw [eqToHom_refl, Category.comp_id]
  refine CompPosHom.ext_of_fst_heq (eq_of_heq hf) fun b ↦ ?_
  rw [CompPos.comp_snd]
  exact (hs b).trans (heq_comp_eqToHom_right (u₁.snd b) (v₁.snd (p.B.map u₁.fst b)) _).symm

private theorem compPosHom_comp_eqToHom_fst.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z w : CompPos p q} (u₁ : x ⟶ y) (v₁ : y ⟶ z) (h : z = w) :
    HEq (u₁ ≫ v₁ ≫ eqToHom h).fst (u₁.fst ≫ v₁.fst) := by
  cases h
  simp

private theorem compPosHom_comp_eqToHom_snd.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁}
    {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z w : CompPos p q} (u₁ : x ⟶ y) (v₁ : y ⟶ z) (h : z = w) (d : p.B.obj x.fst) :
    HEq ((u₁ ≫ v₁ ≫ eqToHom h).snd d) (u₁.snd d ≫ v₁.snd (p.B.map u₁.fst d)) := by
  cases h
  rw [eqToHom_refl, Category.comp_id, CompPos.comp_snd]
  exact heq_comp_eqToHom_right _ _ _

private theorem lens_eq_id_of_onPos_eq.{ℓ, m, κ} {p : Poly.{ℓ, m, κ}}
    {F : p.A ⥤ p.A} (hF : F = 𝟭 p.A)
    (D : ∀ x : p.A, p.B.obj (F.obj x) → p.B.obj x)
    (hNat : ∀ {a₁ a₂ : p.A} (u : a₁ ⟶ a₂) (d : p.B.obj (F.obj a₁)),
      p.B.map u (D a₁ d) = D a₂ (p.B.map (F.map u) d))
    (hD : ∀ (x : p.A) (d : p.B.obj (F.obj x)), HEq (D x d) d) :
    ({ onPos := F, onDir := D, onDir_natural := hNat } : p ⇆ p) = Lens.id p := by
  cases hF
  refine Lens.ext rfl (heq_of_eq ?_)
  funext x d
  exact eq_of_heq (hD x d)

/-! ### Associator `compAssoc` and `compAssocInv` -/

/-- Forward associator position functor `((p ◃ q) ◃ r).A ⥤ (p ◃ (q ◃ r)).A`. -/
def compAssocOnPos.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    CompPos (p ◃ q) r ⥤ CompPos p (q ◃ r) where
  obj x := ⟨x.fst.fst, fun b ↦ ⟨x.fst.snd b, fun d ↦ x.snd ⟨b, d⟩⟩⟩
  map {x y} u :=
    { fst := u.fst.fst
      snd := fun b ↦
        { fst := u.fst.snd b
          snd := fun d ↦ u.snd ⟨b, d⟩ } }
  map_id x := by
    let objx : CompPos p (q ◃ r) := ⟨x.fst.fst, fun b' ↦ ⟨x.fst.snd b', fun d ↦ x.snd ⟨b', d⟩⟩⟩
    refine CompPosHom.ext_of_fst_heq rfl fun b ↦ heq_of_eq ?_
    have hb : b = p.B.map (𝟙 x.fst.fst) b := by simp
    refine compPosHom_eq_eqToHom (p := q) (q := r) _ (congrArg objx.snd hb) ?_ fun d ↦ ?_
    · exact heq_eqToHom_id (congrArg x.fst.snd hb)
    · exact heq_eqToHom_id
        (congrArg x.snd (by simp : (⟨b, d⟩ : (p ◃ q).B.obj x.fst) = (p ◃ q).B.map (𝟙 x.fst) ⟨b, d⟩))
  map_comp {x y z} u v := by
    refine CompPosHom.ext_of_fst_heq rfl fun b ↦ heq_of_eq ?_
    refine compPosHom_eq_comp_eqToHom (p := q) (q := r) _ _ _ _ ?_ fun d ↦ ?_
    · exact heq_comp_eqToHom_right (u.fst.snd b) (v.fst.snd (p.B.map u.fst.fst b)) _
    · exact heq_comp_eqToHom_right (u.snd ⟨b, d⟩)
        (v.snd ⟨p.B.map u.fst.fst b, q.B.map (u.fst.snd b) d⟩) _

/-- Associator lens `((p ◃ q) ◃ r) ⇆ (p ◃ (q ◃ r))` (`◃assoc`). -/
def compAssoc.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    ((p ◃ q) ◃ r) ⇆ (p ◃ (q ◃ r)) where
  onPos := compAssocOnPos p q r
  onDir _ bdx := ⟨⟨bdx.1, bdx.2.1⟩, bdx.2.2⟩
  onDir_natural _ _ := rfl

/-- Forward position of `compAssoc p q r`. -/
@[simp, grind =]
theorem compAssoc_onPos_obj.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
    (x : CompPos (p ◃ q) r) :
    (compAssoc p q r).onPos.obj x =
      ⟨x.fst.fst, fun b ↦ ⟨x.fst.snd b, fun d ↦ x.snd ⟨b, d⟩⟩⟩ := rfl

/-- Backward direction map of `compAssoc p q r`. -/
@[simp, grind =]
theorem compAssoc_onDir.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
    (x : CompPos (p ◃ q) r)
    (bdx : (p ◃ (q ◃ r)).B.obj ((compAssoc p q r).onPos.obj x)) :
    (compAssoc p q r).onDir x bdx = ⟨⟨bdx.1, bdx.2.1⟩, bdx.2.2⟩ := rfl

/-- Inverse associator position functor `(p ◃ (q ◃ r)).A ⥤ ((p ◃ q) ◃ r).A`. -/
def compAssocInvOnPos.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    CompPos p (q ◃ r) ⥤ CompPos (p ◃ q) r where
  obj x := ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩, fun bd ↦ (x.snd bd.1).snd bd.2⟩
  map {x y} u :=
    { fst :=
        { fst := u.fst
          snd := fun b ↦ (u.snd b).fst }
      snd := fun bd ↦ (u.snd bd.1).snd bd.2 }
  map_id x := by
    let obj₂ : CompPos (p ◃ q) r :=
      ⟨⟨x.fst, fun b' ↦ (x.snd b').fst⟩, fun bd' ↦ (x.snd bd'.1).snd bd'.2⟩
    refine CompPosHom.ext_of_fst_heq (CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_) fun bd ↦ ?_
    · have hb : b = p.B.map (𝟙 x.fst) b := by simp
      have h1 : ((𝟙 x : x ⟶ x).snd b).fst =
          eqToHom (congrArg CompPos.fst (congrArg x.snd hb)) :=
        eqToHom_compPos_fst (p := q) (q := r) (congrArg x.snd hb)
      exact (heq_of_eq h1).trans
        ((heq_eqToHom_id _).trans (heq_eqToHom_id (congrArg (fun b' ↦ (x.snd b').fst) hb)).symm)
    · have hbd : bd.1 = p.B.map (𝟙 x.fst) bd.1 := by simp
      have h2 : HEq (((𝟙 x : x ⟶ x).snd bd.1).snd bd.2) (𝟙 ((x.snd bd.1).snd bd.2)) :=
        eqToHom_compPos_snd (p := q) (q := r) (congrArg x.snd hbd) bd.2
      exact h2.trans
        (heq_eqToHom_id (congrArg obj₂.snd (by simp : bd = (p ◃ q).B.map (𝟙 obj₂.fst) bd))).symm
  map_comp {x y z} u v := by
    refine CompPosHom.ext_of_fst_heq (CompPosHom.ext_of_fst_heq rfl fun b ↦ ?_) fun bd ↦ ?_
    · have hL : HEq (((u ≫ v).snd b).fst)
          ((u.snd b).fst ≫ (v.snd (p.B.map u.fst b)).fst) :=
        compPosHom_comp_eqToHom_fst (p := q) (q := r) (u.snd b) (v.snd (p.B.map u.fst b)) _
      exact hL.trans
        (heq_comp_eqToHom_right ((u.snd b).fst) ((v.snd (p.B.map u.fst b)).fst) _).symm
    · have hL : HEq (((u ≫ v).snd bd.1).snd bd.2)
          ((u.snd bd.1).snd bd.2 ≫
            (v.snd (p.B.map u.fst bd.1)).snd (q.B.map (u.snd bd.1).fst bd.2)) :=
        compPosHom_comp_eqToHom_snd (p := q) (q := r)
          (u.snd bd.1) (v.snd (p.B.map u.fst bd.1)) _ bd.2
      exact hL.trans
        (heq_comp_eqToHom_right ((u.snd bd.1).snd bd.2)
          ((v.snd (p.B.map u.fst bd.1)).snd (q.B.map (u.snd bd.1).fst bd.2)) _).symm

/-- Inverse associator lens `(p ◃ (q ◃ r)) ⇆ ((p ◃ q) ◃ r)` (`◃assoc⁻¹`). -/
def compAssocInv.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    (p ◃ (q ◃ r)) ⇆ ((p ◃ q) ◃ r) where
  onPos := compAssocInvOnPos p q r
  onDir _ bdx := ⟨bdx.1.1, ⟨bdx.1.2, bdx.2⟩⟩
  onDir_natural _ _ := rfl

/-- Forward position of `compAssocInv p q r`. -/
@[simp, grind =]
theorem compAssocInv_onPos_obj.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
    (x : CompPos p (q ◃ r)) :
    (compAssocInv p q r).onPos.obj x =
      ⟨⟨x.fst, fun b ↦ (x.snd b).fst⟩, fun bd ↦ (x.snd bd.1).snd bd.2⟩ := rfl

/-- Backward direction map of `compAssocInv p q r`. -/
@[simp, grind =]
theorem compAssocInv_onDir.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂})
    (x : CompPos p (q ◃ r))
    (bdx : ((p ◃ q) ◃ r).B.obj ((compAssocInv p q r).onPos.obj x)) :
    (compAssocInv p q r).onDir x bdx = ⟨bdx.1.1, ⟨bdx.1.2, bdx.2⟩⟩ := rfl

/-- `compAssoc` and `compAssocInv` compose strictly to `Lens.id` on the left. -/
@[simp, grind =]
theorem compAssoc_comp_compAssocInv.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    (compAssoc p q r).comp (compAssocInv p q r) = Lens.id ((p ◃ q) ◃ r) := by
  have hF : ((compAssoc p q r).comp (compAssocInv p q r)).onPos =
      (Lens.id ((p ◃ q) ◃ r)).onPos := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y u ↦ ?_
    change ((compAssoc p q r).comp (compAssocInv p q r)).onPos.map u =
      eqToHom rfl ≫ u ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact CompPosHom.ext_of_fst_heq (CompPosHom.ext_of_fst_heq rfl fun _ ↦ HEq.rfl)
      fun _ ↦ HEq.rfl
  refine lens_eq_id_of_onPos_eq hF _ _ fun x d ↦ ?_
  rcases d with ⟨⟨b, d'⟩, z⟩
  rfl

/-- `compAssocInv` and `compAssoc` compose strictly to `Lens.id` on the right. -/
@[simp, grind =]
theorem compAssocInv_comp_compAssoc.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    (compAssocInv p q r).comp (compAssoc p q r) = Lens.id (p ◃ (q ◃ r)) := by
  have hF : ((compAssocInv p q r).comp (compAssoc p q r)).onPos =
      (Lens.id (p ◃ (q ◃ r))).onPos := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y u ↦ ?_
    change ((compAssocInv p q r).comp (compAssoc p q r)).onPos.map u =
      eqToHom rfl ≫ u ≫ eqToHom rfl
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact CompPosHom.ext_of_fst_heq rfl fun b ↦
      heq_of_eq (CompPosHom.ext_of_fst_heq rfl fun _ ↦ HEq.rfl)
  refine lens_eq_id_of_onPos_eq hF _ _ fun x d ↦ ?_
  rcases d with ⟨b, ⟨d', z⟩⟩
  rfl

/-- `compAssoc` is a Cartesian lens (`◃assocCart`). -/
theorem isCartesian_compAssoc.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    (compAssoc p q r).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  rcases x with ⟨⟨a, γ⟩, δ⟩
  refine ⟨⟨
    ⟨fun bd ↦ ⟨bd.1.1, ⟨bd.1.2, bd.2⟩⟩, fun bd ↦ by rcases bd with ⟨_, ⟨_, _⟩⟩; rfl⟩,
    ⟨fun bd ↦ ⟨bd.1.1, ⟨bd.1.2, bd.2⟩⟩, fun bd ↦ by rcases bd with ⟨⟨_, _⟩, _⟩; rfl⟩⟩⟩

/-- `compAssocInv` is a Cartesian lens (`◃assoc⁻¹Cart`). -/
theorem isCartesian_compAssocInv.{ℓ₀, m₀, κ₀, ℓ₁, m₁, κ₁, ℓ₂, m₂, κ₂}
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) (r : Poly.{ℓ₂, m₂, κ₂}) :
    (compAssocInv p q r).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  rcases x with ⟨a, γ⟩
  refine ⟨⟨
    ⟨fun bd ↦ ⟨⟨bd.1, bd.2.1⟩, bd.2.2⟩, fun bd ↦ by rcases bd with ⟨⟨_, _⟩, _⟩; rfl⟩,
    ⟨fun bd ↦ ⟨⟨bd.1, bd.2.1⟩, bd.2.2⟩, fun bd ↦ by rcases bd with ⟨_, ⟨_, _⟩⟩; rfl⟩⟩⟩

/-! ### Left and Right Unitors `compUnitLeft`, `compUnitRight` and Inverses -/

/-- Left unitor position functor `(unitPoly ◃ p).A ⥤ p.A`. -/
def compUnitLeftOnPos.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    CompPos unitPoly p ⥤ p.A where
  obj x := x.snd PUnit.unit
  map u := u.snd PUnit.unit
  map_id x := by
    exact CategoryTheory.eqToHom_refl (x.snd PUnit.unit) rfl
  map_comp u v := by
    exact comp_eqToHom_refl_eq (u.snd PUnit.unit) (v.snd PUnit.unit) rfl

/-- Left unitor lens `(unitPoly ◃ p) ⇆ p` (`◃unitl`). -/
def compUnitLeft.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (unitPoly ◃ p) ⇆ p where
  onPos := compUnitLeftOnPos p
  onDir _ b := ⟨PUnit.unit, b⟩
  onDir_natural _ _ := rfl

/-- Forward position of `compUnitLeft p`. -/
@[simp, grind =]
theorem compUnitLeft_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (x : CompPos unitPoly p) :
    (compUnitLeft p).onPos.obj x = x.snd PUnit.unit := rfl

/-- Morphism map of `compUnitLeft p`. -/
@[simp, grind =]
theorem compUnitLeft_onPos_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ})
    {x y : CompPos unitPoly p} (u : x ⟶ y) :
    (compUnitLeft p).onPos.map u = u.snd PUnit.unit := rfl

/-- Backward direction map of `compUnitLeft p`. -/
@[simp, grind =]
theorem compUnitLeft_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ})
    (x : CompPos unitPoly p) (b : p.B.obj (x.snd PUnit.unit)) :
    (compUnitLeft p).onDir x b = ⟨PUnit.unit, b⟩ := rfl

/-- Inverse left unitor position functor `p.A ⥤ (unitPoly ◃ p).A`. -/
def compUnitLeftInvOnPos.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    p.A ⥤ CompPos unitPoly p where
  obj a := ⟨UnitPos.tt, fun _ ↦ a⟩
  map u :=
    { fst := PUnit.unit
      snd := fun _ ↦ u }
  map_id a := by
    exact (compPosHom_eq_eqToHom (p := unitPoly) (q := p)
      ({ fst := PUnit.unit, snd := fun _ ↦ 𝟙 a } :
        (⟨UnitPos.tt, fun _ ↦ a⟩ : CompPos unitPoly p) ⟶ ⟨UnitPos.tt, fun _ ↦ a⟩)
      rfl HEq.rfl fun _ ↦ HEq.rfl).trans (eqToHom_refl _ rfl)
  map_comp {a b c} u v := by
    let xa : CompPos unitPoly p := ⟨UnitPos.tt, fun _ ↦ a⟩
    let xb : CompPos unitPoly p := ⟨UnitPos.tt, fun _ ↦ b⟩
    let xc : CompPos unitPoly p := ⟨UnitPos.tt, fun _ ↦ c⟩
    let U : xa ⟶ xb := { fst := PUnit.unit, snd := fun _ ↦ u }
    let V : xb ⟶ xc := { fst := PUnit.unit, snd := fun _ ↦ v }
    exact (compPosHom_eq_comp_eqToHom (p := unitPoly) (q := p)
      ({ fst := PUnit.unit, snd := fun _ ↦ u ≫ v } : xa ⟶ xc) U V rfl
      HEq.rfl fun _ ↦ HEq.rfl).trans (by rw [eqToHom_refl, Category.comp_id])

/-- Inverse left unitor lens `p ⇆ (unitPoly ◃ p)` (`◃unitl⁻¹`). -/
def compUnitLeftInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    p ⇆ (unitPoly ◃ p) where
  onPos := compUnitLeftInvOnPos p
  onDir _ bd := bd.2
  onDir_natural _ _ := rfl

/-- Forward position of `compUnitLeftInv p`. -/
@[simp, grind =]
theorem compUnitLeftInv_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) :
    (compUnitLeftInv p).onPos.obj a = ⟨UnitPos.tt, fun _ ↦ a⟩ := rfl

/-- Backward direction map of `compUnitLeftInv p`. -/
@[simp, grind =]
theorem compUnitLeftInv_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A)
    (bd : (unitPoly ◃ p).B.obj ⟨UnitPos.tt, fun _ ↦ a⟩) :
    (compUnitLeftInv p).onDir a bd = bd.2 := rfl

private theorem heq_compUnitLeft_roundtrip_map.{ℓ, m, κ} {p : Poly.{ℓ, m, κ}}
    {x₀ x y₀ y : CompPos unitPoly p} (hx : x₀ = x) (hy : y₀ = y)
    (m : x₀ ⟶ y₀) (u : x ⟶ y)
    (hfst : HEq m.fst u.fst)
    (hm : ∀ x' : PUnit, HEq (m.snd x') (u.snd x')) :
    m = eqToHom hx ≫ u ≫ eqToHom hy.symm := by
  cases hx; cases hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CompPosHom.ext_of_fst_heq (eq_of_heq hfst) fun x' ↦ hm x'

/-- `compUnitLeft` and `compUnitLeftInv` compose to `Lens.id (unitPoly ◃ p)`. -/
@[simp, grind =]
theorem compUnitLeft_comp_compUnitLeftInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitLeft p).comp (compUnitLeftInv p) = Lens.id (unitPoly ◃ p) := by
  have hobj : ∀ x : CompPos unitPoly p,
      ((compUnitLeft p).comp (compUnitLeftInv p)).onPos.obj x = x := by
    rintro ⟨⟨⟩, γ⟩
    refine CompPos.ext rfl (heq_of_eq (funext fun x' ↦ ?_))
    cases x'
    rfl
  have hF : ((compUnitLeft p).comp (compUnitLeftInv p)).onPos =
      (Lens.id (unitPoly ◃ p)).onPos := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro x y u
    refine heq_compUnitLeft_roundtrip_map (hobj x) (hobj y) _ u ?_ fun x' ↦ ?_
    · rcases x with ⟨⟨⟩, _⟩
      rcases y with ⟨⟨⟩, _⟩
      exact heq_of_eq (Subsingleton.elim (PUnit.unit : UnitPos.tt ⟶ UnitPos.tt) u.fst)
    · rcases x with ⟨⟨⟩, γ⟩
      rcases x' with ⟨⟩
      exact HEq.rfl
  refine lens_eq_id_of_onPos_eq hF _ _ fun x d ↦ ?_
  rcases x with ⟨⟨⟩, γ⟩
  rcases d with ⟨⟨⟩, b⟩
  rfl

/-- `compUnitLeftInv` and `compUnitLeft` compose strictly to `Lens.id p`. -/
@[simp, grind =]
theorem compUnitLeftInv_comp_compUnitLeft.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitLeftInv p).comp (compUnitLeft p) = Lens.id p := by
  have hF : ((compUnitLeftInv p).comp (compUnitLeft p)).onPos = (Lens.id p).onPos :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {x y} u ↦ by
      change u = eqToHom rfl ≫ u ≫ eqToHom rfl
      simp)
  exact lens_eq_id_of_onPos_eq hF _ _ fun _ _ ↦ HEq.rfl

/-- `compUnitLeft` is a Cartesian lens (`◃unitlCart`). -/
theorem isCartesian_compUnitLeft.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitLeft p).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  rcases x with ⟨⟨⟩, γ⟩
  refine ⟨⟨
    ⟨fun bd ↦ bd.2, fun _ ↦ rfl⟩,
    ⟨fun bd ↦ bd.2, fun bd ↦ by rcases bd with ⟨⟨⟩, _⟩; rfl⟩⟩⟩

/-- `compUnitLeftInv` is a Cartesian lens (`◃unitl⁻¹Cart`). -/
theorem isCartesian_compUnitLeftInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitLeftInv p).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  refine ⟨⟨
    ⟨fun b ↦ ⟨PUnit.unit, b⟩, fun bd ↦ by rcases bd with ⟨⟨⟩, _⟩; rfl⟩,
    ⟨fun b ↦ ⟨PUnit.unit, b⟩, fun _ ↦ rfl⟩⟩⟩

/-- Right unitor position functor `(p ◃ unitPoly).A ⥤ p.A`. -/
def compUnitRightOnPos.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    CompPos p unitPoly ⥤ p.A where
  obj x := x.fst
  map u := u.fst
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right unitor lens `(p ◃ unitPoly) ⇆ p` (`◃unitr`). -/
def compUnitRight.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (p ◃ unitPoly) ⇆ p where
  onPos := compUnitRightOnPos p
  onDir _ b := ⟨b, PUnit.unit⟩
  onDir_natural _ _ := rfl

/-- Forward position of `compUnitRight p`. -/
@[simp, grind =]
theorem compUnitRight_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (x : CompPos p unitPoly) :
    (compUnitRight p).onPos.obj x = x.fst := rfl

/-- Morphism map of `compUnitRight p`. -/
@[simp, grind =]
theorem compUnitRight_onPos_map.{ℓ, m, κ} (p : Poly.{ℓ, m, κ})
    {x y : CompPos p unitPoly} (u : x ⟶ y) :
    (compUnitRight p).onPos.map u = u.fst := rfl

/-- Backward direction map of `compUnitRight p`. -/
@[simp, grind =]
theorem compUnitRight_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ})
    (x : CompPos p unitPoly) (b : p.B.obj x.fst) :
    (compUnitRight p).onDir x b = ⟨b, PUnit.unit⟩ := rfl

/-- Inverse right unitor position functor `p.A ⥤ (p ◃ unitPoly).A`. -/
def compUnitRightInvOnPos.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    p.A ⥤ CompPos p unitPoly where
  obj a := ⟨a, fun _ ↦ UnitPos.tt⟩
  map u :=
    { fst := u
      snd := fun _ ↦ PUnit.unit }
  map_id a := CompPosHom.ext_of_fst_heq rfl fun b ↦
    heq_of_eq (Subsingleton.elim (PUnit.unit : UnitPos.tt ⟶ UnitPos.tt) _)
  map_comp {a b c} u v := by
    refine CompPosHom.ext_of_fst_heq rfl fun x ↦ ?_
    have h1 : ∀ {m : UnitPos.tt ⟶ UnitPos.tt}, HEq (PUnit.unit : UnitPos.tt ⟶ UnitPos.tt) m :=
      fun {m} ↦ heq_of_eq (Subsingleton.elim _ m)
    exact h1

/-- Inverse right unitor lens `p ⇆ (p ◃ unitPoly)` (`◃unitr⁻¹`). -/
def compUnitRightInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    p ⇆ (p ◃ unitPoly) where
  onPos := compUnitRightInvOnPos p
  onDir _ bd := bd.1
  onDir_natural _ _ := rfl

/-- Forward position of `compUnitRightInv p`. -/
@[simp, grind =]
theorem compUnitRightInv_onPos_obj.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A) :
    (compUnitRightInv p).onPos.obj a = ⟨a, fun _ ↦ UnitPos.tt⟩ := rfl

/-- Backward direction map of `compUnitRightInv p`. -/
@[simp, grind =]
theorem compUnitRightInv_onDir.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) (a : p.A)
    (bd : (p ◃ unitPoly).B.obj ⟨a, fun _ ↦ UnitPos.tt⟩) :
    (compUnitRightInv p).onDir a bd = bd.1 := rfl

private theorem heq_compUnitRight_roundtrip_map.{ℓ, m, κ} {p : Poly.{ℓ, m, κ}}
    {x₀ x y₀ y : CompPos p unitPoly} (hx : x₀ = x) (hy : y₀ = y)
    (m : x₀ ⟶ y₀) (u : x ⟶ y) (hfst : HEq m.fst u.fst) :
    m = eqToHom hx ≫ u ≫ eqToHom hy.symm := by
  cases hx; cases hy
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact CompPosHom.ext_of_fst_heq (eq_of_heq hfst) fun b ↦
    heq_of_eq (instSubsingletonUnitPosHom _ _ |>.elim _ _)

/-- `compUnitRight` and `compUnitRightInv` compose to `Lens.id (p ◃ unitPoly)`. -/
@[simp, grind =]
theorem compUnitRight_comp_compUnitRightInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitRight p).comp (compUnitRightInv p) = Lens.id (p ◃ unitPoly) := by
  have hobj : ∀ x : CompPos p unitPoly,
      ((compUnitRight p).comp (compUnitRightInv p)).onPos.obj x = x := by
    rintro ⟨a, γ⟩
    refine CompPos.ext rfl (heq_of_eq (funext fun b ↦ ?_))
    cases γ b
    rfl
  have hF : ((compUnitRight p).comp (compUnitRightInv p)).onPos =
      (Lens.id (p ◃ unitPoly)).onPos := by
    refine CategoryTheory.Functor.ext hobj ?_
    intro x y u
    exact heq_compUnitRight_roundtrip_map (hobj x) (hobj y) _ u HEq.rfl
  refine lens_eq_id_of_onPos_eq hF _ _ fun x d ↦ ?_
  rcases x with ⟨a, γ⟩
  rcases d with ⟨b, ⟨⟩⟩
  rfl

/-- `compUnitRightInv` and `compUnitRight` compose strictly to `Lens.id p`. -/
@[simp, grind =]
theorem compUnitRightInv_comp_compUnitRight.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitRightInv p).comp (compUnitRight p) = Lens.id p := by
  have hF : ((compUnitRightInv p).comp (compUnitRight p)).onPos = (Lens.id p).onPos :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {x y} u ↦ by
      change u = eqToHom rfl ≫ u ≫ eqToHom rfl
      simp)
  exact lens_eq_id_of_onPos_eq hF _ _ fun _ _ ↦ HEq.rfl

/-- `compUnitRight` is a Cartesian lens (`◃unitrCart`). -/
theorem isCartesian_compUnitRight.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitRight p).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  rcases x with ⟨a, γ⟩
  refine ⟨⟨
    ⟨fun bd ↦ bd.1, fun _ ↦ rfl⟩,
    ⟨fun bd ↦ bd.1, fun bd ↦ by rcases bd with ⟨_, ⟨⟩⟩; rfl⟩⟩⟩

/-- `compUnitRightInv` is a Cartesian lens (`◃unitr⁻¹Cart`). -/
theorem isCartesian_compUnitRightInv.{ℓ, m, κ} (p : Poly.{ℓ, m, κ}) :
    (compUnitRightInv p).IsCartesian := by
  intro x
  rw [← nonempty_biInvertible_iff_bijective]
  refine ⟨⟨
    ⟨fun b ↦ ⟨b, PUnit.unit⟩, fun bd ↦ by rcases bd with ⟨_, ⟨⟩⟩; rfl⟩,
    ⟨fun b ↦ ⟨b, PUnit.unit⟩, fun _ ↦ rfl⟩⟩⟩

/-! ### Monad Laws (`M1`, `M2`) for Univalent Polynomial Universes -/

/-- The left unit triangle `(M1)` for a polynomial universe `u` with unit `η : unitPoly ⇆ u` and
multiplication `μ : (u ◃ u) ⇆ u` (`idl`). -/
noncomputable def polyMonadUnitLeft.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian) :
    LensHomotopy (compUnitLeft u) ((compLens η (Lens.id u)).comp μ) :=
  hu.lensHomotopy (isCartesian_compUnitLeft u)
    ((compLens_isCartesian hη (Lens.IsCartesian.id u)).comp hμ)

/-- The right unit triangle `(M1)` for a polynomial universe `u` with unit `η : unitPoly ⇆ u` and
multiplication `μ : (u ◃ u) ⇆ u` (`idr`). -/
noncomputable def polyMonadUnitRight.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian) :
    LensHomotopy (compUnitRight u) ((compLens (Lens.id u) η).comp μ) :=
  hu.lensHomotopy (isCartesian_compUnitRight u)
    ((compLens_isCartesian (Lens.IsCartesian.id u) hη).comp hμ)

/-- The associativity pentagon `(M2)` for a polynomial universe `u` with multiplication
`μ : (u ◃ u) ⇆ u` (`assoc`). -/
noncomputable def polyMonadAssoc.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}} (hu : u.IsUnivalent)
    (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian) :
    LensHomotopy
      ((compAssoc u u u).comp ((compLens (Lens.id u) μ).comp μ))
      ((compLens μ (Lens.id u)).comp μ) :=
  hu.lensHomotopy
    ((isCartesian_compAssoc u u u).comp
      ((compLens_isCartesian (Lens.IsCartesian.id u) hμ).comp hμ))
    ((compLens_isCartesian hμ (Lens.IsCartesian.id u)).comp hμ)

/-- A 1-monad structure on a polynomial `u` with unit `η : unitPoly ⇆ u` and multiplication
`μ : (u ◃ u) ⇆ u`, witnessing the commutativity of diagrams `M1` and `M2`. -/
structure IsPolyMonad.{ℓ, m, κ} (u : Poly.{ℓ, m, κ})
    (η : unitPoly ⇆ u) (μ : (u ◃ u) ⇆ u) : Type (max ℓ m κ) where
  /-- Left unit law (`M1`, left triangle): `◃unitl ≃ μ ∘ (η ◃ id)`. -/
  unitLeft : LensHomotopy (compUnitLeft u) ((compLens η (Lens.id u)).comp μ)
  /-- Right unit law (`M1`, right triangle): `◃unitr ≃ μ ∘ (id ◃ η)`. -/
  unitRight : LensHomotopy (compUnitRight u) ((compLens (Lens.id u) η).comp μ)
  /-- Associativity law (`M2`): `μ ∘ (id ◃ μ) ∘ ◃assoc ≃ μ ∘ (μ ◃ id)`. -/
  assoc : LensHomotopy
    ((compAssoc u u u).comp ((compLens (Lens.id u) μ).comp μ))
    ((compLens μ (Lens.id u)).comp μ)

/-- Theorem (monad structure of univalent universes): any univalent polynomial universe `u`
equipped with Cartesian lenses `η : unitPoly ⇆ u` and `μ : (u ◃ u) ⇆ u` satisfies the monad
diagrams `M1` and `M2`. Moreover, the witnessing 2-cells in `IsPolyMonad u η μ` are unique. -/
@[implicit_reducible]
noncomputable def isPolyMonad_of_isUnivalent.{ℓ, m, κ} {u : Poly.{ℓ, m, κ}}
    (hu : u.IsUnivalent) (η : unitPoly ⇆ u) (hη : η.IsCartesian)
    (μ : (u ◃ u) ⇆ u) (hμ : μ.IsCartesian) :
    Unique (IsPolyMonad u η μ) where
  default :=
    { unitLeft := polyMonadUnitLeft hu η hη μ hμ
      unitRight := polyMonadUnitRight hu η hη μ hμ
      assoc := polyMonadAssoc hu μ hμ }
  uniq m := by
    cases m
    have huL := (hu.subsingleton_lensHomotopy (compUnitLeft u)
      ((compLens_isCartesian hη (Lens.IsCartesian.id u)).comp hμ)).elim
    have huR := (hu.subsingleton_lensHomotopy (compUnitRight u)
      ((compLens_isCartesian (Lens.IsCartesian.id u) hη).comp hμ)).elim
    have ha := (hu.subsingleton_lensHomotopy
      ((compAssoc u u u).comp ((compLens (Lens.id u) μ).comp μ))
      ((compLens_isCartesian hμ (Lens.IsCartesian.id u)).comp hμ)).elim
    congr 1
    · exact huL _ _
    · exact huR _ _
    · exact ha _ _

end Papers.arxiv_2409_19176
