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

/-!
# Strict Monoidal Coherence of `(Poly, ◃)` and Beck's Composite Polynomial Monad

This module establishes the strict monoidal naturality, Mac Lane pentagon, and unit triangle
coherence identities for polynomial substitution `(Poly, ◃)` (`compAssoc`, `compAssocInv`,
`compUnitLeft`, `compUnitLeftInv`, `compUnitRight`, `compUnitRightInv`), and constructs Beck's
composite polynomial monad structure (`distrCompMonadUnit`, `distrMiddleSwap`,
`distrCompMonadMul`, `distrCompPolyMonad`) on `m ◃ n` induced by polynomial monads `(m, η_m, μ_m)`
and `(n, η_n, μ_n)` together with a 1-dimensional distributive law `ℵ : (n ◃ m) ⇆ (m ◃ n)` of `m`
over `n`, all formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19176.compAssoc_natural`, `Papers.arxiv_2409_19176.compAssocInv_natural`,
  `Papers.arxiv_2409_19176.compAssoc_pentagon`,
  `Papers.arxiv_2409_19176.compAssocInv_pentagon`: naturality with respect to `compLens` and
  strict Mac Lane pentagon identities for `compAssoc` and `compAssocInv`.
* `Papers.arxiv_2409_19176.compUnitLeft_natural`,
  `Papers.arxiv_2409_19176.compUnitLeftInv_natural`,
  `Papers.arxiv_2409_19176.compUnitRight_natural`,
  `Papers.arxiv_2409_19176.compUnitRightInv_natural`,
  `Papers.arxiv_2409_19176.compAssoc_compUnitLeft`,
  `Papers.arxiv_2409_19176.compAssoc_mid_unit`,
  `Papers.arxiv_2409_19176.compAssocInv_compUnitRight`,
  `Papers.arxiv_2409_19176.compUnitLeft_unitPoly_eq_compUnitRight`,
  `Papers.arxiv_2409_19176.compUnitLeftInv_unitPoly_eq_compUnitRightInv`: left and right unitor
  naturality, unit triangle coherences, and coincidence of unitors on `unitPoly`.
* `Papers.arxiv_2409_19176.distrCompMonadUnit`, `Papers.arxiv_2409_19176.distrMiddleSwap`,
  `Papers.arxiv_2409_19176.distrCompMonadMul`, `Papers.arxiv_2409_19176.distrCompPolyMonad`:
  unit lens, middle-four interchange lens, multiplication lens, and Beck composite `IsPolyMonad`
  structure on `m ◃ n` induced by `IsPolyMonad m`, `IsPolyMonad n`, and `IsDistributiveLaw`.

## Source correspondence

* Section 3.1 (`main.tex`, lines 470–542): monoidal coherence of polynomial substitution `◃`
  (`compAssoc_natural`, `compAssocInv_natural`, `compAssoc_pentagon`, `compAssocInv_pentagon`,
  `compUnitLeft_natural`, `compUnitLeftInv_natural`, `compUnitRight_natural`,
  `compUnitRightInv_natural`, `compAssoc_compUnitLeft`, `compAssoc_mid_unit`,
  `compAssocInv_compUnitRight`, `compUnitLeft_unitPoly_eq_compUnitRight`,
  `compUnitLeftInv_unitPoly_eq_compUnitRightInv`).
* Section 4 (`main.tex`, line 786) & Section 5.2, Example 5.1 (`main.tex`, line 1000) of
  `arXiv:2409.19176`: composite polynomial monad `m ◃ n` induced by a 1-dimensional distributive
  law `ℵ : n ◃ m ⇆ m ◃ n` (`distrCompMonadUnit`, `distrMiddleSwap`, `distrCompMonadMul`,
  `distrCompPolyMonad`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_19176

open CategoryTheory

universe ℓ₀ m₀ κ₀ ℓ₁ m₁ κ₁ ℓ₂ m₂ κ₂ ℓ₃ m₃ κ₃ ℓ₄ m₄ κ₄ ℓ₅ m₅ κ₅ ℓ m κ

/-! ### Private `HEq` and `Lens` Extensionality Helpers -/

private theorem heq_comp_eqToHom_right {C : Type ℓ} [Category.{m} C] {a b c : C}
    (φ : a ⟶ b) (e : b = c) : HEq (φ ≫ eqToHom e) φ := by
  cases e; simp

private theorem heq_comp_eqToHom_fst {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z : CompPos p q} (φ : x ⟶ y) (e : y = z) :
    HEq (φ ≫ eqToHom e).fst φ.fst := by
  cases e; simp

private theorem heq_comp_eqToHom_snd {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {x y z : CompPos p q} (φ : x ⟶ y) (e : y = z) (b : p.B.obj x.fst) :
    HEq ((φ ≫ eqToHom e).snd b) (φ.snd b) := by
  cases e; rw [eqToHom_refl, Category.comp_id]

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

private theorem lens_assoc {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {s : Poly.{ℓ₃, m₃, κ₃}}
    (f : p ⇆ q) (g : q ⇆ r) (h : r ⇆ s) : (f.comp g).comp h = f.comp (g.comp h) :=
  Eq.trans (Lens.comp_assoc f g h) (Eq.refl _)

private theorem lens_id_comp {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    (Lens.id p).comp f = f :=
  Eq.trans (Lens.id_comp f) (Eq.refl _)

private theorem lens_comp_id {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    f.comp (Lens.id q) = f :=
  Eq.trans (Lens.comp_id f) (Eq.refl _)

private theorem compLens_comp_id_left {p : Poly.{ℓ₀, m₀, κ₀}} {r : Poly.{ℓ₁, m₁, κ₁}}
    {s : Poly.{ℓ₂, m₂, κ₂}} {t : Poly.{ℓ₃, m₃, κ₃}} (g₁ : r ⇆ s) (g₂ : s ⇆ t) :
    compLens (Lens.id p) (g₁.comp g₂) =
      (compLens (Lens.id p) g₁).comp (compLens (Lens.id p) g₂) := by
  rw [compLens_comp, Lens.id_comp]

private theorem compLens_comp_id_right {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}}
    {t : Poly.{ℓ₂, m₂, κ₂}} {r : Poly.{ℓ₃, m₃, κ₃}} (f₁ : p ⇆ q) (f₂ : q ⇆ t) :
    compLens (f₁.comp f₂) (Lens.id r) =
      (compLens f₁ (Lens.id r)).comp (compLens f₂ (Lens.id r)) := by
  rw [compLens_comp, Lens.comp_id]

/-! ### Strict Monoidal Coherence of Polynomial Substitution `(Poly, ◃)` -/

/-- Naturality of the forward associator `compAssoc` with respect to `compLens`. -/
theorem compAssoc_natural {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₃, m₃, κ₃}}
    {q : Poly.{ℓ₁, m₁, κ₁}} {q' : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {r' : Poly.{ℓ₅, m₅, κ₅}}
    (f : p ⇆ p') (g : q ⇆ q') (h : r ⇆ r') :
    (compLens (compLens f g) h).comp (compAssoc p' q' r') =
      (compAssoc p q r).comp (compLens f (compLens g h)) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {x y} u ↦ heq_of_eq ?_) (fun _ d _ hd ↦ ?_)
  · refine CompPosHom.ext_of_fst_heq rfl fun b' ↦ heq_of_eq ?_
    let M := (compLens g h).onPos.map (((compAssoc p q r).onPos.map u).snd (f.onDir x.fst.fst b'))
    let e := congrArg ((compLens g h).onPos.obj ∘ ((compAssoc p q r).onPos.obj y).snd)
      (f.onDir_natural u.fst.fst b')
    change (((compLens (compLens f g) h).comp (compAssoc p' q' r')).onPos.map u).snd b' =
      M ≫ eqToHom e
    refine CompPosHom.ext_of_fst_heq ?_ fun d' ↦ ?_
    · have hL := heq_comp_eqToHom_right (g.onPos.map (u.fst.snd (f.onDir x.fst.fst b')))
        (congrArg (g.onPos.obj ∘ y.fst.snd) (f.onDir_natural u.fst.fst b'))
      have hM : M.fst = g.onPos.map (u.fst.snd (f.onDir x.fst.fst b')) := rfl
      exact eq_of_heq (hL.trans ((heq_of_eq hM.symm).trans (heq_comp_eqToHom_fst M e).symm))
    · refine (heq_comp_eqToHom_right
          (h.onPos.map
            (u.snd ⟨f.onDir x.fst.fst b', g.onDir (x.fst.snd (f.onDir x.fst.fst b')) d'⟩))
          _).trans ?_
      have hM : HEq (M.snd d')
          (h.onPos.map (u.snd ⟨f.onDir x.fst.fst b',
            g.onDir (x.fst.snd (f.onDir x.fst.fst b')) d'⟩)) :=
        heq_comp_eqToHom_right _ _
      exact hM.symm.trans (heq_comp_eqToHom_snd M e d').symm
  · cases eq_of_heq hd; rcases d with ⟨_, ⟨_, _⟩⟩; rfl

/-- Naturality of the inverse associator `compAssocInv` with respect to `compLens`. -/
theorem compAssocInv_natural {p : Poly.{ℓ₀, m₀, κ₀}} {p' : Poly.{ℓ₃, m₃, κ₃}}
    {q : Poly.{ℓ₁, m₁, κ₁}} {q' : Poly.{ℓ₄, m₄, κ₄}}
    {r : Poly.{ℓ₂, m₂, κ₂}} {r' : Poly.{ℓ₅, m₅, κ₅}}
    (f : p ⇆ p') (g : q ⇆ q') (h : r ⇆ r') :
    (compLens f (compLens g h)).comp (compAssocInv p' q' r') =
      (compAssocInv p q r).comp (compLens (compLens f g) h) := by
  calc
    (compLens f (compLens g h)).comp (compAssocInv p' q' r')
        = ((compAssocInv p q r).comp (compAssoc p q r)).comp
            ((compLens f (compLens g h)).comp (compAssocInv p' q' r')) := by
              rw [compAssocInv_comp_compAssoc, Lens.id_comp]
    _ = (compAssocInv p q r).comp
          (((compAssoc p q r).comp (compLens f (compLens g h))).comp
            (compAssocInv p' q' r')) := by simp only [lens_assoc]
    _ = (compAssocInv p q r).comp
          (((compLens (compLens f g) h).comp (compAssoc p' q' r')).comp
            (compAssocInv p' q' r')) := by rw [← compAssoc_natural]
    _ = (compAssocInv p q r).comp (compLens (compLens f g) h) := by
          rw [Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.comp_id]

/-- Strict Mac Lane pentagon identity for `compAssoc` on polynomial functors. -/
theorem compAssoc_pentagon (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
    (r : Poly.{ℓ₂, m₂, κ₂}) (s : Poly.{ℓ₃, m₃, κ₃}) :
    ((compLens (compAssoc p q r) (Lens.id s)).comp (compAssoc p (q ◃ r) s)).comp
        (compLens (Lens.id p) (compAssoc q r s)) =
      (compAssoc (p ◃ q) r s).comp (compAssoc p q (r ◃ s)) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ heq_of_eq ?_) (fun _ d _ hd ↦ ?_)
  · refine CompPosHom.ext_of_fst_heq rfl fun b ↦ heq_of_eq ?_
    refine CompPosHom.ext_of_fst_heq ?_ fun d ↦ ?_
    · exact eq_of_heq (heq_comp_eqToHom_fst _ _)
    · refine (heq_comp_eqToHom_snd _ _ d).trans (heq_of_eq ?_)
      refine CompPosHom.ext_of_fst_heq rfl fun e ↦ ?_
      exact heq_comp_eqToHom_right (u.snd ⟨⟨b, d⟩, e⟩) _
  · cases eq_of_heq hd; rcases d with ⟨_, ⟨_, ⟨_, _⟩⟩⟩; rfl

/-- Strict Mac Lane pentagon identity for `compAssocInv` on polynomial functors. -/
theorem compAssocInv_pentagon (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁})
    (r : Poly.{ℓ₂, m₂, κ₂}) (s : Poly.{ℓ₃, m₃, κ₃}) :
    (compAssocInv p q (r ◃ s)).comp (compAssocInv (p ◃ q) r s) =
      (compLens (Lens.id p) (compAssocInv q r s)).comp
        ((compAssocInv p (q ◃ r) s).comp (compLens (compAssocInv p q r) (Lens.id s))) := by
  have cancel_R : (((compLens (compAssoc p q r) (Lens.id s)).comp (compAssoc p (q ◃ r) s)).comp
      (compLens (Lens.id p) (compAssoc q r s))).comp
      ((compLens (Lens.id p) (compAssocInv q r s)).comp
        ((compAssocInv p (q ◃ r) s).comp (compLens (compAssocInv p q r) (Lens.id s)))) =
      Lens.id (((p ◃ q) ◃ r) ◃ s) := by
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id p) (compAssoc q r s)), compLens_comp, Lens.id_comp,
      compAssoc_comp_compAssocInv, compLens_id, Lens.id_comp,
      ← Lens.comp_assoc (compAssoc p (q ◃ r) s), compAssoc_comp_compAssocInv, Lens.id_comp,
      compLens_comp, compAssoc_comp_compAssocInv, Lens.id_comp, compLens_id]
  have cancel_L : ((compAssocInv p q (r ◃ s)).comp (compAssocInv (p ◃ q) r s)).comp
      ((compAssoc (p ◃ q) r s).comp (compAssoc p q (r ◃ s))) =
      Lens.id (p ◃ (q ◃ (r ◃ s))) := by
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (p ◃ q) r s), compAssocInv_comp_compAssoc, Lens.id_comp,
      compAssocInv_comp_compAssoc]
  calc
    (compAssocInv p q (r ◃ s)).comp (compAssocInv (p ◃ q) r s)
        = (((compAssocInv p q (r ◃ s)).comp (compAssocInv (p ◃ q) r s)).comp
            ((compAssoc (p ◃ q) r s).comp (compAssoc p q (r ◃ s)))).comp
              ((compLens (Lens.id p) (compAssocInv q r s)).comp
                ((compAssocInv p (q ◃ r) s).comp
                  (compLens (compAssocInv p q r) (Lens.id s)))) := by
            rw [← compAssoc_pentagon, Lens.comp_assoc, cancel_R, Lens.comp_id]
    _ = (compLens (Lens.id p) (compAssocInv q r s)).comp
          ((compAssocInv p (q ◃ r) s).comp (compLens (compAssocInv p q r) (Lens.id s))) := by
            rw [cancel_L, Lens.id_comp]

/-- Naturality of the left unitor `compUnitLeft`. -/
theorem compUnitLeft_natural {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    (compLens (Lens.id unitPoly) f).comp (compUnitLeft q) = (compUnitLeft p).comp f := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ ?_) (fun _ _ _ hd ↦ ?_)
  · exact heq_comp_eqToHom_right (f.onPos.map (u.snd PUnit.unit)) _
  · cases eq_of_heq hd; rfl

/-- Naturality of the inverse left unitor `compUnitLeftInv`. -/
theorem compUnitLeftInv_natural {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    (compUnitLeftInv p).comp (compLens (Lens.id unitPoly) f) = f.comp (compUnitLeftInv q) := by
  calc
    (compUnitLeftInv p).comp (compLens (Lens.id unitPoly) f)
        = (compUnitLeftInv p).comp
            (((compLens (Lens.id unitPoly) f).comp (compUnitLeft q)).comp
              (compUnitLeftInv q)) := by
              simp only [lens_assoc, compUnitLeft_comp_compUnitLeftInv, lens_comp_id]
    _ = f.comp (compUnitLeftInv q) := by
          rw [compUnitLeft_natural, ← Lens.comp_assoc, ← Lens.comp_assoc,
            compUnitLeftInv_comp_compUnitLeft, Lens.id_comp]

/-- Naturality of the right unitor `compUnitRight`. -/
theorem compUnitRight_natural {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    (compLens f (Lens.id unitPoly)).comp (compUnitRight q) = (compUnitRight p).comp f := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ _ _ hd ↦ ?_)
  cases eq_of_heq hd; rfl

/-- Naturality of the inverse right unitor `compUnitRightInv`. -/
theorem compUnitRightInv_natural {p : Poly.{ℓ₀, m₀, κ₀}} {q : Poly.{ℓ₁, m₁, κ₁}} (f : p ⇆ q) :
    (compUnitRightInv p).comp (compLens f (Lens.id unitPoly)) = f.comp (compUnitRightInv q) := by
  calc
    (compUnitRightInv p).comp (compLens f (Lens.id unitPoly))
        = (compUnitRightInv p).comp
            (((compLens f (Lens.id unitPoly)).comp (compUnitRight q)).comp
              (compUnitRightInv q)) := by
                simp only [lens_assoc, compUnitRight_comp_compUnitRightInv, lens_comp_id]
    _ = f.comp (compUnitRightInv q) := by
          rw [compUnitRight_natural, ← Lens.comp_assoc, ← Lens.comp_assoc,
            compUnitRightInv_comp_compUnitRight, Lens.id_comp]

/-- Left unit coherence for `compAssoc`. -/
theorem compAssoc_compUnitLeft (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compAssoc unitPoly p q).comp (compUnitLeft (p ◃ q)) =
      compLens (compUnitLeft p) (Lens.id q) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ heq_of_eq ?_) (fun _ d _ hd ↦ ?_)
  · exact CompPosHom.ext_of_fst_heq rfl fun d ↦
      (heq_comp_eqToHom_right (u.snd ⟨PUnit.unit, d⟩) _).symm
  · cases eq_of_heq hd; rcases d with ⟨_, _⟩; rfl

/-- Middle unit triangle identity for `(Poly, ◃)`. -/
theorem compAssoc_mid_unit (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compAssoc p unitPoly q).comp (compLens (Lens.id p) (compUnitLeft q)) =
      compLens (compUnitRight p) (Lens.id q) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ heq_of_eq ?_) (fun _ d _ hd ↦ ?_)
  · exact CompPosHom.ext_of_fst_heq rfl fun b ↦ HEq.rfl
  · cases eq_of_heq hd; rcases d with ⟨_, _⟩; rfl

/-- Right unit coherence for `compAssocInv`. -/
theorem compAssocInv_compUnitRight (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compAssocInv p q unitPoly).comp (compUnitRight (p ◃ q)) =
      compLens (Lens.id p) (compUnitRight q) := by
  refine lens_ext_heq (fun _ ↦ rfl) (fun {_ _} u ↦ heq_of_eq ?_) (fun _ d _ hd ↦ ?_)
  · exact CompPosHom.ext_of_fst_heq rfl fun b ↦
      (heq_comp_eqToHom_right (u.snd b).fst _).symm
  · cases eq_of_heq hd; rcases d with ⟨_, _⟩; rfl

/-- Coincidence of left and right unitors on `unitPoly`. -/
theorem compUnitLeft_unitPoly_eq_compUnitRight :
    compUnitLeft unitPoly = compUnitRight unitPoly := by
  have hobj : ∀ x : CompPos unitPoly unitPoly,
      (compUnitLeft unitPoly).onPos.obj x = (compUnitRight unitPoly).onPos.obj x := by
    rintro ⟨⟨⟩, γ⟩; cases γ PUnit.unit; rfl
  refine lens_ext_heq hobj (fun {x y} _ ↦ ?_) (fun x d₁ _ hd ↦ ?_)
  · rcases x with ⟨⟨⟩, γ⟩; rcases y with ⟨⟨⟩, δ⟩
    cases γ PUnit.unit; cases δ PUnit.unit; exact HEq.rfl
  · cases eq_of_heq hd; rcases x with ⟨⟨⟩, _⟩; rcases d₁ with ⟨⟩; rfl

/-- Coincidence of inverse left and right unitors on `unitPoly`. -/
theorem compUnitLeftInv_unitPoly_eq_compUnitRightInv :
    compUnitLeftInv unitPoly = compUnitRightInv unitPoly := by
  calc
    compUnitLeftInv unitPoly
        = ((compUnitLeftInv unitPoly).comp (compUnitLeft unitPoly)).comp
            (compUnitRightInv unitPoly) := by
              rw [compUnitLeft_unitPoly_eq_compUnitRight, Lens.comp_assoc,
                compUnitRight_comp_compUnitRightInv, Lens.comp_id]
    _ = compUnitRightInv unitPoly := by rw [compUnitLeftInv_comp_compUnitLeft, Lens.id_comp]

/-! ### Beck Composite Polynomial Monad Induced by a Distributive Law -/

/-- Unit lens `unitPoly ⇆ (m ◃ n)` of the composite polynomial monad induced by `η_m` and `η_n`. -/
@[expose] def distrCompMonadUnit {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (η_m : unitPoly ⇆ m) (η_n : unitPoly ⇆ n) : unitPoly ⇆ (m ◃ n) :=
  (compUnitLeftInv unitPoly).comp (compLens η_m η_n)

/-- Unfolding equation for `distrCompMonadUnit`. -/
theorem distrCompMonadUnit_def {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (η_m : unitPoly ⇆ m) (η_n : unitPoly ⇆ n) :
    distrCompMonadUnit η_m η_n = (compUnitLeftInv unitPoly).comp (compLens η_m η_n) := by rfl

/-- Middle-four interchange lens `((m ◃ n) ◃ (m ◃ n)) ⇆ ((m ◃ m) ◃ (n ◃ n))` built from a
distributor `ℵ : (n ◃ m) ⇆ (m ◃ n)`. -/
@[expose] def distrMiddleSwap (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁})
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) : ((m ◃ n) ◃ (m ◃ n)) ⇆ ((m ◃ m) ◃ (n ◃ n)) :=
  (compAssoc m n (m ◃ n)).comp
    ((compLens (Lens.id m)
        ((compAssocInv n m n).comp ((compLens ℵ (Lens.id n)).comp (compAssoc m n n)))).comp
      (compAssocInv m m (n ◃ n)))

/-- Unfolding equation for `distrMiddleSwap`. -/
theorem distrMiddleSwap_def (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁})
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    distrMiddleSwap m n ℵ =
      (compAssoc m n (m ◃ n)).comp
        ((compLens (Lens.id m)
            ((compAssocInv n m n).comp ((compLens ℵ (Lens.id n)).comp (compAssoc m n n)))).comp
          (compAssocInv m m (n ◃ n))) := by rfl

/-- Multiplication lens `((m ◃ n) ◃ (m ◃ n)) ⇆ (m ◃ n)` of the composite polynomial monad induced
by `μ_m`, `μ_n`, and `ℵ`. -/
@[expose] def distrCompMonadMul {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    ((m ◃ n) ◃ (m ◃ n)) ⇆ (m ◃ n) :=
  (distrMiddleSwap m n ℵ).comp (compLens μ_m μ_n)

/-- Unfolding equation for `distrCompMonadMul`. -/
theorem distrCompMonadMul_def {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    distrCompMonadMul μ_m μ_n ℵ = (distrMiddleSwap m n ℵ).comp (compLens μ_m μ_n) := by rfl

section BeckCompositeMonadHelpers

private def swGen {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) (p : Poly.{ℓ₂, m₂, κ₂}) :
    (n ◃ (m ◃ p)) ⇆ (m ◃ (n ◃ p)) :=
  (compAssocInv n m p).comp ((compLens ℵ (Lens.id p)).comp (compAssoc m n p))

private theorem swGen_def {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) (p : Poly.{ℓ₂, m₂, κ₂}) :
    swGen ℵ p = (compAssocInv n m p).comp ((compLens ℵ (Lens.id p)).comp (compAssoc m n p)) :=
  Eq.trans rfl rfl

private theorem distrMiddleSwap_eq_swGen (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁})
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    distrMiddleSwap m n ℵ =
      (compAssoc m n (m ◃ n)).comp
        ((compLens (Lens.id m) (swGen ℵ n)).comp (compAssocInv m m (n ◃ n))) :=
  Eq.trans rfl rfl

private theorem swGen_natural {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) {p : Poly.{ℓ₂, m₂, κ₂}} {q : Poly.{ℓ₃, m₃, κ₃}} (f : p ⇆ q) :
    (compLens (Lens.id n) (compLens (Lens.id m) f)).comp (swGen ℵ q) =
      (swGen ℵ p).comp (compLens (Lens.id m) (compLens (Lens.id n) f)) := by
  simp only [swGen_def]
  rw [← Lens.comp_assoc, compAssocInv_natural, compLens_id, Lens.comp_assoc,
    ← Lens.comp_assoc (compLens (Lens.id (n ◃ m)) f), compLens_comp, Lens.id_comp, Lens.comp_id]
  have hmid : compLens ℵ f =
      (compLens ℵ (Lens.id p)).comp (compLens (compLens (Lens.id m) (Lens.id n)) f) := by
    rw [compLens_id, compLens_comp, Lens.comp_id, Lens.id_comp]
  rw [hmid, Lens.comp_assoc (compLens ℵ (Lens.id p)), compAssoc_natural, Lens.comp_assoc,
    Lens.comp_assoc]

private theorem compAssocInv_compLens_unitLeft (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compAssocInv unitPoly p q).comp (compLens (compUnitLeft p) (Lens.id q)) =
      compUnitLeft (p ◃ q) := by
  rw [← compAssoc_compUnitLeft, ← Lens.comp_assoc, compAssocInv_comp_compAssoc, Lens.id_comp]

private theorem compUnitRightInv_compAssoc_mid (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compLens (compUnitRightInv p) (Lens.id q)).comp (compAssoc p unitPoly q) =
      compLens (Lens.id p) (compUnitLeftInv q) := by
  calc
    (compLens (compUnitRightInv p) (Lens.id q)).comp (compAssoc p unitPoly q)
        = (compLens (compUnitRightInv p) (Lens.id q)).comp
            (((compAssoc p unitPoly q).comp (compLens (Lens.id p) (compUnitLeft q))).comp
              (compLens (Lens.id p) (compUnitLeftInv q))) := by
              simp only [lens_assoc, ← compLens_comp_id_left,
                compUnitLeft_comp_compUnitLeftInv, compLens_id, lens_comp_id]
    _ = compLens (Lens.id p) (compUnitLeftInv q) := by
          rw [compAssoc_mid_unit, ← Lens.comp_assoc, compLens_comp,
            compUnitRightInv_comp_compUnitRight, Lens.id_comp, compLens_id, Lens.id_comp]

private theorem compUnitRightInv_compAssocInv_right
    (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compLens (Lens.id p) (compUnitRightInv q)).comp (compAssocInv p q unitPoly) =
      compUnitRightInv (p ◃ q) := by
  calc
    (compLens (Lens.id p) (compUnitRightInv q)).comp (compAssocInv p q unitPoly)
        = ((compLens (Lens.id p) (compUnitRightInv q)).comp
            ((compAssocInv p q unitPoly).comp (compUnitRight (p ◃ q)))).comp
              (compUnitRightInv (p ◃ q)) := by
              simp only [lens_assoc, compUnitRight_comp_compUnitRightInv, lens_comp_id]
    _ = compUnitRightInv (p ◃ q) := by
          rw [compAssocInv_compUnitRight, compLens_comp, Lens.id_comp,
            compUnitRightInv_comp_compUnitRight, compLens_id, Lens.id_comp]

private theorem compAssoc_compLens_unitRight (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compAssoc p q unitPoly).comp (compLens (Lens.id p) (compUnitRight q)) =
      compUnitRight (p ◃ q) := by
  rw [← compAssocInv_compUnitRight, ← Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.id_comp]

private theorem compUnitLeftInv_compAssocInv_mid (p : Poly.{ℓ₀, m₀, κ₀}) (q : Poly.{ℓ₁, m₁, κ₁}) :
    (compLens (Lens.id p) (compUnitLeftInv q)).comp (compAssocInv p unitPoly q) =
      compLens (compUnitRightInv p) (Lens.id q) := by
  rw [← compUnitRightInv_compAssoc_mid, Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.comp_id]

private def distrCompUnitLeft {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hm : IsPolyMonad m η_m μ_m) (hn : IsPolyMonad n η_n μ_n)
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) :
    LensHomotopy (compUnitLeft (m ◃ n))
      ((compLens (distrCompMonadUnit η_m η_n) (Lens.id (m ◃ n))).comp
        (distrCompMonadMul μ_m μ_n ℵ)) := by
  have hdl4_eq : distrLens η_n (Lens.id n) (Lens.id m) (Lens.id m) ℵ =
      (compLens η_n (Lens.id m)).comp ℵ := by rw [distrLens_def, compLens_id, Lens.comp_id]
  have hdl4_lhs : distrLens (Lens.id unitPoly) η_n (Lens.id m) (Lens.id m) (distrId2 m) =
      (distrId2 m).comp (compLens (Lens.id m) η_n) := by
    rw [distrLens_def, compLens_id, Lens.id_comp]
  have e_dl4 : LensHomotopy ((compLens η_n (Lens.id m)).comp ℵ)
      ((distrId2 m).comp (compLens (Lens.id m) η_n)) :=
    (LensHomotopy.ofEq hdl4_eq.symm).trans (hℵ.dl4.symm.trans (LensHomotopy.ofEq hdl4_lhs))
  have hsw_lhs : (compLens η_n (Lens.id (m ◃ n))).comp (swGen ℵ n) =
      (compAssocInv unitPoly m n).comp
        ((compLens ((compLens η_n (Lens.id m)).comp ℵ) (Lens.id n)).comp (compAssoc m n n)) := by
    simp only [swGen_def]
    rw [← compLens_id m n, ← Lens.comp_assoc, compAssocInv_natural, Lens.comp_assoc,
      ← Lens.comp_assoc (compLens (compLens η_n (Lens.id m)) (Lens.id n)),
      compLens_comp, Lens.id_comp]
  have hsw_rhs : (compAssocInv unitPoly m n).comp
      ((compLens ((distrId2 m).comp (compLens (Lens.id m) η_n)) (Lens.id n)).comp
        (compAssoc m n n)) =
      (compUnitLeft (m ◃ n)).comp
        (compLens (Lens.id m) ((compUnitLeftInv n).comp (compLens η_n (Lens.id n)))) := by
    rw [distrId2_def, compLens_comp_id_right, compLens_comp_id_right]
    simp only [lens_assoc]
    rw [compAssoc_natural, ← Lens.comp_assoc (compLens (compUnitRightInv m) (Lens.id n)),
      compUnitRightInv_compAssoc_mid, ← Lens.comp_assoc (compAssocInv unitPoly m n),
      compAssocInv_compLens_unitLeft, compLens_comp_id_left]
  have e_sw : LensHomotopy ((compLens η_n (Lens.id (m ◃ n))).comp (swGen ℵ n))
      ((compUnitLeft (m ◃ n)).comp
        (compLens (Lens.id m) ((compUnitLeftInv n).comp (compLens η_n (Lens.id n))))) :=
    (LensHomotopy.ofEq hsw_lhs).trans
      ((LensHomotopy.whiskerLeft (compAssocInv unitPoly m n)
        (LensHomotopy.whiskerRight (compLensHomotopy e_dl4 (LensHomotopy.refl (Lens.id n)))
          (compAssoc m n n))).trans (LensHomotopy.ofEq hsw_rhs))
  have h_outer : (compLens (distrCompMonadUnit η_m η_n) (Lens.id (m ◃ n))).comp
        (distrCompMonadMul μ_m μ_n ℵ) =
      (compLens (Lens.id unitPoly) (compUnitLeftInv (m ◃ n))).comp
        ((compLens η_m ((compLens η_n (Lens.id (m ◃ n))).comp (swGen ℵ n))).comp
          ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) := by
    rw [distrCompMonadUnit_def, distrCompMonadMul_def, distrMiddleSwap_eq_swGen,
      compUnitLeftInv_unitPoly_eq_compUnitRightInv, compLens_comp_id_right]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (compLens η_m η_n) (Lens.id (m ◃ n))), compAssoc_natural]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (compUnitRightInv unitPoly) (Lens.id (m ◃ n)))
        (compAssoc unitPoly unitPoly (m ◃ n)),
      compUnitRightInv_compAssoc_mid]
    rw [← Lens.comp_assoc (compLens η_m (compLens η_n (Lens.id (m ◃ n)))),
      compLens_comp, Lens.comp_id]
  have h_after_sw : (compLens (Lens.id unitPoly) (compUnitLeftInv (m ◃ n))).comp
        ((compLens η_m ((compUnitLeft (m ◃ n)).comp
          (compLens (Lens.id m) ((compUnitLeftInv n).comp (compLens η_n (Lens.id n)))))).comp
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) =
      (compAssocInv unitPoly m n).comp
        (compLens ((compLens η_m (Lens.id m)).comp μ_m)
          ((compUnitLeftInv n).comp ((compLens η_n (Lens.id n)).comp μ_n))) := by
    rw [← Lens.comp_assoc (compLens (Lens.id unitPoly) _), compLens_comp, Lens.id_comp,
      ← Lens.comp_assoc (compUnitLeftInv (m ◃ n)), compUnitLeftInv_comp_compUnitLeft, Lens.id_comp,
      ← Lens.comp_assoc (compLens η_m _), compAssocInv_natural, Lens.comp_assoc,
      compLens_comp, Lens.comp_assoc]
  have e_units : LensHomotopy
      (compLens (compUnitLeft m) (Lens.id n))
      (compLens ((compLens η_m (Lens.id m)).comp μ_m)
        ((compUnitLeftInv n).comp ((compLens η_n (Lens.id n)).comp μ_n))) :=
    compLensHomotopy hm.unitLeft
      ((LensHomotopy.ofEq (compUnitLeftInv_comp_compUnitLeft n).symm).trans
        (LensHomotopy.whiskerLeft (compUnitLeftInv n) hn.unitLeft))
  exact ((LensHomotopy.ofEq (compAssocInv_compLens_unitLeft m n).symm).trans
    (LensHomotopy.whiskerLeft (compAssocInv unitPoly m n) e_units)).trans
      ((LensHomotopy.ofEq h_after_sw.symm).trans
        ((LensHomotopy.whiskerLeft (compLens (Lens.id unitPoly) (compUnitLeftInv (m ◃ n)))
          (LensHomotopy.whiskerRight (compLensHomotopy (LensHomotopy.refl η_m) e_sw)
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n)))).symm.trans
          (LensHomotopy.ofEq h_outer.symm)))

private def distrCompUnitRight {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hm : IsPolyMonad m η_m μ_m) (hn : IsPolyMonad n η_n μ_n)
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) :
    LensHomotopy (compUnitRight (m ◃ n))
      ((compLens (Lens.id (m ◃ n)) (distrCompMonadUnit η_m η_n)).comp
        (distrCompMonadMul μ_m μ_n ℵ)) := by
  have hdl3_eq : distrLens (Lens.id n) (Lens.id n) η_m (Lens.id m) ℵ =
      (compLens (Lens.id n) η_m).comp ℵ := by rw [distrLens_def, compLens_id, Lens.comp_id]
  have hdl3_lhs : distrLens (Lens.id n) (Lens.id n) (Lens.id unitPoly) η_m (distrId1 n) =
      (distrId1 n).comp (compLens η_m (Lens.id n)) := by
    rw [distrLens_def, compLens_id, Lens.id_comp]
  have e_dl3 : LensHomotopy ((compLens (Lens.id n) η_m).comp ℵ)
      ((distrId1 n).comp (compLens η_m (Lens.id n))) :=
    (LensHomotopy.ofEq hdl3_eq.symm).trans (hℵ.dl3.symm.trans (LensHomotopy.ofEq hdl3_lhs))
  have h_unit_split : distrCompMonadUnit η_m η_n =
      (compUnitRightInv unitPoly).comp
        ((compLens η_m (Lens.id unitPoly)).comp (compLens (Lens.id m) η_n)) := by
    rw [distrCompMonadUnit_def, compUnitLeftInv_unitPoly_eq_compUnitRightInv, compLens_comp,
      Lens.comp_id, Lens.id_comp]
  have hsw_lhs : (compLens (Lens.id n) (distrCompMonadUnit η_m η_n)).comp (swGen ℵ n) =
      (((compLens (Lens.id n) η_m).comp ℵ).comp (compUnitRightInv (m ◃ n))).comp
        ((compAssoc m n unitPoly).comp (compLens (Lens.id m) (compLens (Lens.id n) η_n))) := by
    rw [h_unit_split, compLens_comp_id_left, compLens_comp_id_left, Lens.comp_assoc,
      Lens.comp_assoc (compLens (Lens.id n) (compLens η_m (Lens.id unitPoly))),
      swGen_natural ℵ η_n]
    simp only [swGen_def]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id n) (compLens η_m (Lens.id unitPoly))),
      compAssocInv_natural]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id n) (compUnitRightInv unitPoly))
        (compAssocInv n unitPoly unitPoly),
      compUnitRightInv_compAssocInv_right]
    rw [← Lens.comp_assoc (compLens (compLens (Lens.id n) η_m) (Lens.id unitPoly)),
      compLens_comp, Lens.id_comp, ← Lens.comp_assoc (compUnitRightInv (n ◃ unitPoly)),
      compUnitRightInv_natural]
    simp only [lens_assoc]
  have hsw_rhs : (((distrId1 n).comp (compLens η_m (Lens.id n))).comp
        (compUnitRightInv (m ◃ n))).comp
          ((compAssoc m n unitPoly).comp (compLens (Lens.id m) (compLens (Lens.id n) η_n))) =
      (compUnitRight n).comp
        ((compUnitLeftInv n).comp
          (compLens η_m ((compUnitRightInv n).comp (compLens (Lens.id n) η_n)))) := by
    rw [distrId1_def, ← compUnitRightInv_compAssocInv_right m n]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv m n unitPoly), compAssocInv_comp_compAssoc, Lens.id_comp,
      ← compLens_comp_id_left, compLens_comp, Lens.comp_id, Lens.id_comp]
  have e_sw : LensHomotopy ((compLens (Lens.id n) (distrCompMonadUnit η_m η_n)).comp (swGen ℵ n))
      ((compUnitRight n).comp
        ((compUnitLeftInv n).comp
          (compLens η_m ((compUnitRightInv n).comp (compLens (Lens.id n) η_n))))) :=
    (LensHomotopy.ofEq hsw_lhs).trans
      ((LensHomotopy.whiskerRight
        (LensHomotopy.whiskerRight e_dl3 (compUnitRightInv (m ◃ n)))
        ((compAssoc m n unitPoly).comp (compLens (Lens.id m) (compLens (Lens.id n) η_n)))).trans
        (LensHomotopy.ofEq hsw_rhs))
  have h_outer : (compLens (Lens.id (m ◃ n)) (distrCompMonadUnit η_m η_n)).comp
        (distrCompMonadMul μ_m μ_n ℵ) =
      (compAssoc m n unitPoly).comp
        ((compLens (Lens.id m)
          ((compLens (Lens.id n) (distrCompMonadUnit η_m η_n)).comp (swGen ℵ n))).comp
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) := by
    rw [distrCompMonadMul_def, distrMiddleSwap_eq_swGen, ← compLens_id m n]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (compLens (Lens.id m) (Lens.id n)) _), compAssoc_natural]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens (Lens.id n) _)),
      ← compLens_comp_id_left]
  have h_after_sw : (compAssoc m n unitPoly).comp
        ((compLens (Lens.id m)
          ((compUnitRight n).comp ((compUnitLeftInv n).comp
            (compLens η_m ((compUnitRightInv n).comp (compLens (Lens.id n) η_n)))))).comp
              ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) =
      (compUnitRight (m ◃ n)).comp
        (compLens ((compUnitRightInv m).comp ((compLens (Lens.id m) η_m).comp μ_m))
          ((compUnitRightInv n).comp ((compLens (Lens.id n) η_n).comp μ_n))) := by
    rw [compLens_comp_id_left, compLens_comp_id_left]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssoc m n unitPoly), compAssoc_compLens_unitRight,
      ← Lens.comp_assoc (compLens (Lens.id m) (compLens η_m _)), compAssocInv_natural]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id m) (compUnitLeftInv n)),
      compUnitLeftInv_compAssocInv_mid, compLens_comp, compLens_comp, Lens.id_comp,
      Lens.comp_assoc]
  have e_units : LensHomotopy (Lens.id (m ◃ n))
      (compLens ((compUnitRightInv m).comp ((compLens (Lens.id m) η_m).comp μ_m))
        ((compUnitRightInv n).comp ((compLens (Lens.id n) η_n).comp μ_n))) :=
    (LensHomotopy.ofEq (compLens_id m n).symm).trans <|
      compLensHomotopy
        ((LensHomotopy.ofEq (compUnitRightInv_comp_compUnitRight m).symm).trans
          (LensHomotopy.whiskerLeft (compUnitRightInv m) hm.unitRight))
        ((LensHomotopy.ofEq (compUnitRightInv_comp_compUnitRight n).symm).trans
          (LensHomotopy.whiskerLeft (compUnitRightInv n) hn.unitRight))
  exact ((LensHomotopy.ofEq (Lens.comp_id (compUnitRight (m ◃ n))).symm).trans
    (LensHomotopy.whiskerLeft (compUnitRight (m ◃ n)) e_units)).trans
      ((LensHomotopy.ofEq h_after_sw.symm).trans
        ((LensHomotopy.whiskerLeft (compAssoc m n unitPoly)
          (LensHomotopy.whiskerRight (compLensHomotopy (LensHomotopy.refl (Lens.id m)) e_sw)
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n)))).symm.trans
          (LensHomotopy.ofEq h_outer.symm)))

private theorem pentagon_step_left (a : Poly.{ℓ₀, m₀, κ₀}) (b : Poly.{ℓ₁, m₁, κ₁})
    (c : Poly.{ℓ₂, m₂, κ₂}) (d : Poly.{ℓ₃, m₃, κ₃}) :
    (compAssocInv a (b ◃ c) d).comp (compLens (compAssocInv a b c) (Lens.id d)) =
      (compLens (Lens.id a) (compAssoc b c d)).comp
        ((compAssocInv a b (c ◃ d)).comp (compAssocInv (a ◃ b) c d)) := by
  calc
    (compAssocInv a (b ◃ c) d).comp (compLens (compAssocInv a b c) (Lens.id d))
        = (compLens (Lens.id a) (compAssoc b c d)).comp
            ((compLens (Lens.id a) (compAssocInv b c d)).comp
              ((compAssocInv a (b ◃ c) d).comp (compLens (compAssocInv a b c) (Lens.id d)))) := by
              rw [← Lens.comp_assoc, ← compLens_comp_id_left, compAssoc_comp_compAssocInv,
                compLens_id, Lens.id_comp]
    _ = (compLens (Lens.id a) (compAssoc b c d)).comp
          ((compAssocInv a b (c ◃ d)).comp (compAssocInv (a ◃ b) c d)) := by
            rw [← compAssocInv_pentagon]

private theorem pentagon_step_mid (a : Poly.{ℓ₀, m₀, κ₀}) (b : Poly.{ℓ₁, m₁, κ₁})
    (c : Poly.{ℓ₂, m₂, κ₂}) (d : Poly.{ℓ₃, m₃, κ₃}) :
    (compAssocInv (a ◃ b) c d).comp (compLens (compAssoc a b c) (Lens.id d)) =
      (compAssoc a b (c ◃ d)).comp
        ((compLens (Lens.id a) (compAssocInv b c d)).comp (compAssocInv a (b ◃ c) d)) := by
  calc
    (compAssocInv (a ◃ b) c d).comp (compLens (compAssoc a b c) (Lens.id d))
        = (compAssoc a b (c ◃ d)).comp
            (((compAssocInv a b (c ◃ d)).comp (compAssocInv (a ◃ b) c d)).comp
              (compLens (compAssoc a b c) (Lens.id d))) := by
              rw [← Lens.comp_assoc, ← Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.id_comp]
    _ = (compAssoc a b (c ◃ d)).comp
          ((compLens (Lens.id a) (compAssocInv b c d)).comp (compAssocInv a (b ◃ c) d)) := by
            rw [compAssocInv_pentagon]; simp only [lens_assoc]
            rw [compLens_comp, compAssocInv_comp_compAssoc, Lens.id_comp, compLens_id,
              Lens.comp_id]

private theorem pentagon_step_right (a : Poly.{ℓ₀, m₀, κ₀}) (b : Poly.{ℓ₁, m₁, κ₁})
    (c : Poly.{ℓ₂, m₂, κ₂}) (d : Poly.{ℓ₃, m₃, κ₃}) :
    ((compAssocInv a (b ◃ c) d).comp (compLens (compAssocInv a b c) (Lens.id d))).comp
        (compAssoc (a ◃ b) c d) =
      (compLens (Lens.id a) (compAssoc b c d)).comp (compAssocInv a b (c ◃ d)) := by
  rw [pentagon_step_left]; simp only [lens_assoc, compAssocInv_comp_compAssoc, lens_comp_id]

private theorem pentagon_step_end (a : Poly.{ℓ₀, m₀, κ₀}) (b : Poly.{ℓ₁, m₁, κ₁})
    (c : Poly.{ℓ₂, m₂, κ₂}) (d : Poly.{ℓ₃, m₃, κ₃}) :
    ((compAssocInv (a ◃ b) c d).comp (compLens (compAssoc a b c) (Lens.id d))).comp
        (compAssoc a (b ◃ c) d) =
      (compAssoc a b (c ◃ d)).comp (compLens (Lens.id a) (compAssocInv b c d)) := by
  rw [pentagon_step_mid]; simp only [lens_assoc, compAssocInv_comp_compAssoc, lens_comp_id]

private def swGenDL1 {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) (p : Poly.{ℓ₂, m₂, κ₂}) :
    LensHomotopy
      ((compLens (Lens.id n) (compLens μ_m (Lens.id p))).comp (swGen ℵ p))
      ((compLens (Lens.id n) (compAssoc m m p)).comp
        ((swGen ℵ (m ◃ p)).comp
          ((compLens (Lens.id m) (swGen ℵ p)).comp
            ((compAssocInv m m (n ◃ p)).comp (compLens μ_m (Lens.id (n ◃ p))))))) := by
  have hdl1_rhs : distrLens (Lens.id n) (Lens.id n) μ_m (Lens.id m) ℵ =
      (compLens (Lens.id n) μ_m).comp ℵ := by rw [distrLens_def, compLens_id, Lens.comp_id]
  have hdl1_lhs : distrLens (Lens.id n) (Lens.id n) (Lens.id (m ◃ m)) μ_m (distrComp1 ℵ ℵ) =
      (distrComp1 ℵ ℵ).comp (compLens μ_m (Lens.id n)) := by
    rw [distrLens_def, compLens_id, Lens.id_comp]
  have e_dl1 : LensHomotopy ((compLens (Lens.id n) μ_m).comp ℵ)
      ((distrComp1 ℵ ℵ).comp (compLens μ_m (Lens.id n))) :=
    (LensHomotopy.ofEq hdl1_rhs.symm).trans (hℵ.dl1.symm.trans (LensHomotopy.ofEq hdl1_lhs))
  have hL : (compLens (Lens.id n) (compLens μ_m (Lens.id p))).comp (swGen ℵ p) =
      (compAssocInv n (m ◃ m) p).comp
        ((compLens ((compLens (Lens.id n) μ_m).comp ℵ) (Lens.id p)).comp (compAssoc m n p)) := by
    simp only [swGen_def]
    rw [← Lens.comp_assoc, compAssocInv_natural, Lens.comp_assoc,
      ← Lens.comp_assoc (compLens (compLens (Lens.id n) μ_m) (Lens.id p)),
      compLens_comp, Lens.id_comp]
  have h_braid : (compAssocInv n (m ◃ m) p).comp
      ((compLens (distrComp1 ℵ ℵ) (Lens.id p)).comp (compAssoc (m ◃ m) n p)) =
      (compLens (Lens.id n) (compAssoc m m p)).comp
        ((swGen ℵ (m ◃ p)).comp
          ((compLens (Lens.id m) (swGen ℵ p)).comp (compAssocInv m m (n ◃ p)))) := by
    rw [distrComp1_def, compLens_comp_id_right, compLens_comp_id_right,
      compLens_comp_id_right, compLens_comp_id_right]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv n (m ◃ m) p), pentagon_step_left]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (n ◃ m) m p),
      ← compAssocInv_natural ℵ (Lens.id m) (Lens.id p), compLens_id]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (m ◃ n) m p), pentagon_step_mid]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv m (n ◃ m) p),
      ← compAssocInv_natural (Lens.id m) ℵ (Lens.id p)]
    simp only [lens_assoc]
    have hend := pentagon_step_right m m n p
    simp only [lens_assoc] at hend
    rw [hend]; simp only [swGen_def]
    rw [compLens_comp_id_left, compLens_comp_id_left]; simp only [lens_assoc]
  have hR : (compAssocInv n (m ◃ m) p).comp
      ((compLens ((distrComp1 ℵ ℵ).comp (compLens μ_m (Lens.id n))) (Lens.id p)).comp
        (compAssoc m n p)) =
      (compLens (Lens.id n) (compAssoc m m p)).comp
        ((swGen ℵ (m ◃ p)).comp
          ((compLens (Lens.id m) (swGen ℵ p)).comp
            ((compAssocInv m m (n ◃ p)).comp (compLens μ_m (Lens.id (n ◃ p)))))) := by
    rw [compLens_comp_id_right, Lens.comp_assoc (compLens (distrComp1 ℵ ℵ) (Lens.id p)),
      compAssoc_natural, compLens_id, ← Lens.comp_assoc (compLens (distrComp1 ℵ ℵ) (Lens.id p)),
      ← Lens.comp_assoc (compAssocInv n (m ◃ m) p), h_braid]
    simp only [lens_assoc]
  exact (LensHomotopy.ofEq hL).trans
    ((LensHomotopy.whiskerLeft (compAssocInv n (m ◃ m) p)
      (LensHomotopy.whiskerRight (compLensHomotopy e_dl1 (LensHomotopy.refl (Lens.id p)))
        (compAssoc m n p))).trans (LensHomotopy.ofEq hR))

private def swGenDL2 {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) (p : Poly.{ℓ₂, m₂, κ₂}) :
    LensHomotopy
      ((compLens μ_n (Lens.id (m ◃ p))).comp (swGen ℵ p))
      ((compAssoc n n (m ◃ p)).comp
        ((compLens (Lens.id n) (swGen ℵ p)).comp
          ((swGen ℵ (n ◃ p)).comp
            ((compLens (Lens.id m) (compAssocInv n n p)).comp
              (compLens (Lens.id m) (compLens μ_n (Lens.id p))))))) := by
  have hdl2_rhs : distrLens μ_n (Lens.id n) (Lens.id m) (Lens.id m) ℵ =
      (compLens μ_n (Lens.id m)).comp ℵ := by rw [distrLens_def, compLens_id, Lens.comp_id]
  have hdl2_lhs : distrLens (Lens.id (n ◃ n)) μ_n (Lens.id m) (Lens.id m) (distrComp2 ℵ ℵ) =
      (distrComp2 ℵ ℵ).comp (compLens (Lens.id m) μ_n) := by
    rw [distrLens_def, compLens_id, Lens.id_comp]
  have e_dl2 : LensHomotopy ((compLens μ_n (Lens.id m)).comp ℵ)
      ((distrComp2 ℵ ℵ).comp (compLens (Lens.id m) μ_n)) :=
    (LensHomotopy.ofEq hdl2_rhs.symm).trans (hℵ.dl2.symm.trans (LensHomotopy.ofEq hdl2_lhs))
  have hL : (compLens μ_n (Lens.id (m ◃ p))).comp (swGen ℵ p) =
      (compAssocInv (n ◃ n) m p).comp
        ((compLens ((compLens μ_n (Lens.id m)).comp ℵ) (Lens.id p)).comp (compAssoc m n p)) := by
    simp only [swGen_def]
    rw [← compLens_id m p, ← Lens.comp_assoc, compAssocInv_natural, Lens.comp_assoc,
      ← Lens.comp_assoc (compLens (compLens μ_n (Lens.id m)) (Lens.id p)),
      compLens_comp, Lens.id_comp]
  have h_braid : (compAssocInv (n ◃ n) m p).comp
      ((compLens (distrComp2 ℵ ℵ) (Lens.id p)).comp (compAssoc m (n ◃ n) p)) =
      (compAssoc n n (m ◃ p)).comp
        ((compLens (Lens.id n) (swGen ℵ p)).comp
          ((swGen ℵ (n ◃ p)).comp (compLens (Lens.id m) (compAssocInv n n p)))) := by
    rw [distrComp2_def, compLens_comp_id_right, compLens_comp_id_right,
      compLens_comp_id_right, compLens_comp_id_right]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (n ◃ n) m p), pentagon_step_mid]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv n (n ◃ m) p),
      ← compAssocInv_natural (Lens.id n) ℵ (Lens.id p)]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv n (m ◃ n) p), pentagon_step_left]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (n ◃ m) n p),
      ← compAssocInv_natural ℵ (Lens.id n) (Lens.id p), compLens_id]
    simp only [lens_assoc]
    have hend := pentagon_step_end m n n p
    simp only [lens_assoc] at hend
    rw [hend]; simp only [swGen_def]
    rw [compLens_comp_id_left, compLens_comp_id_left]; simp only [lens_assoc]
  have hR : (compAssocInv (n ◃ n) m p).comp
      ((compLens ((distrComp2 ℵ ℵ).comp (compLens (Lens.id m) μ_n)) (Lens.id p)).comp
        (compAssoc m n p)) =
      (compAssoc n n (m ◃ p)).comp
        ((compLens (Lens.id n) (swGen ℵ p)).comp
          ((swGen ℵ (n ◃ p)).comp
            ((compLens (Lens.id m) (compAssocInv n n p)).comp
              (compLens (Lens.id m) (compLens μ_n (Lens.id p)))))) := by
    rw [compLens_comp_id_right, Lens.comp_assoc (compLens (distrComp2 ℵ ℵ) (Lens.id p)),
      compAssoc_natural, ← Lens.comp_assoc (compLens (distrComp2 ℵ ℵ) (Lens.id p)),
      ← Lens.comp_assoc (compAssocInv (n ◃ n) m p), h_braid]
    simp only [lens_assoc]
  exact (LensHomotopy.ofEq hL).trans
    ((LensHomotopy.whiskerLeft (compAssocInv (n ◃ n) m p)
      (LensHomotopy.whiskerRight (compLensHomotopy e_dl2 (LensHomotopy.refl (Lens.id p)))
        (compAssoc m n p))).trans (LensHomotopy.ofEq hR))

private theorem swGen_whisker_right {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) (z : Poly.{ℓ₂, m₂, κ₂}) :
    (compLens (swGen ℵ n) (Lens.id z)).comp (compAssoc m (n ◃ n) z) =
      (compAssoc n (m ◃ n) z).comp
        ((compLens (Lens.id n) (compAssoc m n z)).comp
          ((swGen ℵ (n ◃ z)).comp (compLens (Lens.id m) (compAssocInv n n z)))) := by
  simp only [swGen_def]
  rw [compLens_comp_id_right, compLens_comp_id_right]
  simp only [lens_assoc]
  have hp1 : (compLens (compAssocInv n m n) (Lens.id z)) =
      (compAssoc n (m ◃ n) z).comp
        ((compLens (Lens.id n) (compAssoc m n z)).comp
          ((compAssocInv n m (n ◃ z)).comp (compAssocInv (n ◃ m) n z))) := by
    calc
      compLens (compAssocInv n m n) (Lens.id z)
          = (compAssoc n (m ◃ n) z).comp
              (((compAssocInv n (m ◃ n) z).comp (compLens (compAssocInv n m n) (Lens.id z)))) := by
              rw [← Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.id_comp]
      _ = (compAssoc n (m ◃ n) z).comp
            ((compLens (Lens.id n) (compAssoc m n z)).comp
              ((compAssocInv n m (n ◃ z)).comp (compAssocInv (n ◃ m) n z))) := by
              rw [pentagon_step_left]
  rw [hp1]; simp only [lens_assoc]
  rw [← Lens.comp_assoc (compAssocInv (n ◃ m) n z),
    ← compAssocInv_natural ℵ (Lens.id n) (Lens.id z), compLens_id]
  simp only [lens_assoc]
  have hend := pentagon_step_end m n n z
  simp only [lens_assoc] at hend
  rw [hend]

private theorem distrMiddleSwap_whisker_right {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) (z : Poly.{ℓ₂, m₂, κ₂}) :
    (compLens (distrMiddleSwap m n ℵ) (Lens.id z)).comp (compAssoc (m ◃ m) (n ◃ n) z) =
      (compAssoc (m ◃ n) (m ◃ n) z).comp
        ((compAssoc m n ((m ◃ n) ◃ z)).comp
          ((compLens (Lens.id m)
            ((compLens (Lens.id n) (compAssoc m n z)).comp (swGen ℵ (n ◃ z)))).comp
              ((compLens (Lens.id m) (compLens (Lens.id m) (compAssocInv n n z))).comp
                (compAssocInv m m ((n ◃ n) ◃ z))))) := by
  rw [distrMiddleSwap_eq_swGen, compLens_comp_id_right, compLens_comp_id_right]
  simp only [lens_assoc]
  have hp_end : (compLens (compAssocInv m m (n ◃ n)) (Lens.id z)).comp
        (compAssoc (m ◃ m) (n ◃ n) z) =
      (compAssoc m (m ◃ (n ◃ n)) z).comp
        ((compLens (Lens.id m) (compAssoc m (n ◃ n) z)).comp
          (compAssocInv m m ((n ◃ n) ◃ z))) := by
    calc
      (compLens (compAssocInv m m (n ◃ n)) (Lens.id z)).comp (compAssoc (m ◃ m) (n ◃ n) z)
          = (compAssoc m (m ◃ (n ◃ n)) z).comp
              (((compAssocInv m (m ◃ (n ◃ n)) z).comp
                (compLens (compAssocInv m m (n ◃ n)) (Lens.id z))).comp
                  (compAssoc (m ◃ m) (n ◃ n) z)) := by
              rw [← Lens.comp_assoc, ← Lens.comp_assoc, compAssoc_comp_compAssocInv, Lens.id_comp]
      _ = (compAssoc m (m ◃ (n ◃ n)) z).comp
            ((compLens (Lens.id m) (compAssoc m (n ◃ n) z)).comp
              (compAssocInv m m ((n ◃ n) ◃ z))) := by rw [pentagon_step_right]
  rw [hp_end, ← Lens.comp_assoc (compLens (compLens (Lens.id m) (swGen ℵ n)) (Lens.id z)),
    compAssoc_natural]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens (swGen ℵ n) (Lens.id z))),
    ← compLens_comp_id_left, swGen_whisker_right]
  rw [compLens_comp_id_left, compLens_comp_id_left, compLens_comp_id_left]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (compAssoc m n (m ◃ n)) (Lens.id z))
      (compAssoc m (n ◃ (m ◃ n)) z),
    ← Lens.comp_assoc
      ((compLens (compAssoc m n (m ◃ n)) (Lens.id z)).comp (compAssoc m (n ◃ (m ◃ n)) z))
      (compLens (Lens.id m) (compAssoc n (m ◃ n) z)),
    compAssoc_pentagon m n (m ◃ n) z]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens (Lens.id n) (compAssoc m n z))),
    ← compLens_comp_id_left]

private def assocR6 (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁}) :
    (((m ◃ n) ◃ (m ◃ n)) ◃ (m ◃ n)) ⇆ (m ◃ (n ◃ (m ◃ (n ◃ (m ◃ n))))) :=
  (compAssoc (m ◃ n) (m ◃ n) (m ◃ n)).comp
    ((compAssoc m n ((m ◃ n) ◃ (m ◃ n))).comp
      (compLens (Lens.id m) (compLens (Lens.id n) (compAssoc m n (m ◃ n)))))

private theorem assocR6_def (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁}) :
    assocR6 m n = (compAssoc (m ◃ n) (m ◃ n) (m ◃ n)).comp
      ((compAssoc m n ((m ◃ n) ◃ (m ◃ n))).comp
        (compLens (Lens.id m) (compLens (Lens.id n) (compAssoc m n (m ◃ n))))) :=
  Eq.trans rfl rfl

private def assocBraid {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    (m ◃ (n ◃ (m ◃ (n ◃ (m ◃ n))))) ⇆ (m ◃ (m ◃ (m ◃ (n ◃ (n ◃ n))))) :=
  (compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))).comp
    ((compLens (Lens.id m) (compLens (Lens.id m) (compLens (Lens.id n) (swGen ℵ n)))).comp
      (compLens (Lens.id m) (compLens (Lens.id m) (swGen ℵ (n ◃ n)))))

private theorem assocBraid_def {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    assocBraid ℵ = (compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))).comp
      ((compLens (Lens.id m) (compLens (Lens.id m) (compLens (Lens.id n) (swGen ℵ n)))).comp
        (compLens (Lens.id m) (compLens (Lens.id m) (swGen ℵ (n ◃ n))))) :=
  Eq.trans rfl rfl

private def assocReassoc (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁}) :
    (m ◃ (m ◃ (m ◃ (n ◃ (n ◃ n))))) ⇆ ((m ◃ (m ◃ m)) ◃ (n ◃ (n ◃ n))) :=
  (compLens (Lens.id m) (compAssocInv m m (n ◃ (n ◃ n)))).comp
    (compAssocInv m (m ◃ m) (n ◃ (n ◃ n)))

private theorem assocReassoc_def (m : Poly.{ℓ₀, m₀, κ₀}) (n : Poly.{ℓ₁, m₁, κ₁}) :
    assocReassoc m n =
      (compLens (Lens.id m) (compAssocInv m m (n ◃ (n ◃ n)))).comp
        (compAssocInv m (m ◃ m) (n ◃ (n ◃ n))) :=
  Eq.trans rfl rfl

private def assocDL2Rhs {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    ((n ◃ n) ◃ (m ◃ n)) ⇆ (m ◃ (n ◃ n)) :=
  (compAssoc n n (m ◃ n)).comp
    ((compLens (Lens.id n) (swGen ℵ n)).comp
      ((swGen ℵ (n ◃ n)).comp
        ((compLens (Lens.id m) (compAssocInv n n n)).comp
          (compLens (Lens.id m) (compLens μ_n (Lens.id n))))))

private theorem assocDL2Rhs_def {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    assocDL2Rhs μ_n ℵ = (compAssoc n n (m ◃ n)).comp
      ((compLens (Lens.id n) (swGen ℵ n)).comp
        ((swGen ℵ (n ◃ n)).comp
          ((compLens (Lens.id m) (compAssocInv n n n)).comp
            (compLens (Lens.id m) (compLens μ_n (Lens.id n)))))) :=
  Eq.trans rfl rfl

private theorem distrCompAssoc_lhs1 {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    (compAssoc (m ◃ n) (m ◃ n) (m ◃ n)).comp
        ((compLens (Lens.id (m ◃ n)) (distrCompMonadMul μ_m μ_n ℵ)).comp
          (distrCompMonadMul μ_m μ_n ℵ)) =
      (assocR6 m n).comp
        ((compLens (Lens.id m)
          ((compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))).comp
            ((compLens (Lens.id n) (compAssocInv m m (n ◃ n))).comp
              (((compLens (Lens.id n) (compLens μ_m (Lens.id (n ◃ n)))).comp
                (swGen ℵ (n ◃ n))).comp
                  (compLens (Lens.id m) (compLens (Lens.id n) μ_n)))))).comp
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) := by
  rw [assocR6_def, ← compLens_id m n, distrCompMonadMul_def, distrMiddleSwap_eq_swGen]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (compLens (Lens.id m) (Lens.id n)) _), compAssoc_natural]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens (Lens.id n) _)),
    ← compLens_comp_id_left]
  have h_inner : (compLens (Lens.id n) ((compAssoc m n (m ◃ n)).comp
        ((compLens (Lens.id m) (swGen ℵ n)).comp
          ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))))).comp (swGen ℵ n) =
      (compLens (Lens.id n) (compAssoc m n (m ◃ n))).comp
        ((compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))).comp
          ((compLens (Lens.id n) (compAssocInv m m (n ◃ n))).comp
            (((compLens (Lens.id n) (compLens μ_m (Lens.id (n ◃ n)))).comp
              (swGen ℵ (n ◃ n))).comp
                (compLens (Lens.id m) (compLens (Lens.id n) μ_n))))) := by
    have hμ : compLens μ_m μ_n =
        (compLens μ_m (Lens.id (n ◃ n))).comp (compLens (Lens.id m) μ_n) := by
      rw [compLens_comp, Lens.comp_id, Lens.id_comp]
    rw [hμ, compLens_comp_id_left, compLens_comp_id_left, compLens_comp_id_left,
      compLens_comp_id_left]
    simp only [lens_assoc]
    rw [swGen_natural ℵ μ_n]
  rw [h_inner, compLens_comp_id_left]; simp only [lens_assoc]

private theorem distrCompAssoc_mid1 {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    (assocR6 m n).comp
        ((compLens (Lens.id m)
          ((compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))).comp
            ((compLens (Lens.id n) (compAssocInv m m (n ◃ n))).comp
              (((compLens (Lens.id n) (compAssoc m m (n ◃ n))).comp
                ((swGen ℵ (m ◃ (n ◃ n))).comp
                  ((compLens (Lens.id m) (swGen ℵ (n ◃ n))).comp
                    ((compAssocInv m m (n ◃ (n ◃ n))).comp
                      (compLens μ_m (Lens.id (n ◃ (n ◃ n)))))))).comp
                  (compLens (Lens.id m) (compLens (Lens.id n) μ_n)))))).comp
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) =
      (assocR6 m n).comp ((assocBraid ℵ).comp ((assocReassoc m n).comp
        (compLens ((compLens (Lens.id m) μ_m).comp μ_m)
          ((compLens (Lens.id n) μ_n).comp μ_n)))) := by
  rw [assocBraid_def, assocReassoc_def]
  have h_in : (compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))).comp
        ((compLens (Lens.id n) (compAssocInv m m (n ◃ n))).comp
          (((compLens (Lens.id n) (compAssoc m m (n ◃ n))).comp
            ((swGen ℵ (m ◃ (n ◃ n))).comp
              ((compLens (Lens.id m) (swGen ℵ (n ◃ n))).comp
                ((compAssocInv m m (n ◃ (n ◃ n))).comp
                  (compLens μ_m (Lens.id (n ◃ (n ◃ n)))))))).comp
              (compLens (Lens.id m) (compLens (Lens.id n) μ_n)))) =
      (swGen ℵ (n ◃ (m ◃ n))).comp
        ((compLens (Lens.id m) (compLens (Lens.id n) (swGen ℵ n))).comp
          ((compLens (Lens.id m) (swGen ℵ (n ◃ n))).comp
            ((compAssocInv m m (n ◃ (n ◃ n))).comp
              (compLens μ_m (compLens (Lens.id n) μ_n))))) := by
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id n) (compAssocInv m m (n ◃ n))),
      ← compLens_comp_id_left, compAssocInv_comp_compAssoc, compLens_id, Lens.id_comp,
      ← Lens.comp_assoc (compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))),
      swGen_natural ℵ (swGen ℵ n)]
    simp only [lens_assoc]
    rw [compLens_comp, Lens.comp_id, Lens.id_comp]
  rw [h_in, compLens_comp_id_left, compLens_comp_id_left, compLens_comp_id_left,
    compLens_comp_id_left]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens μ_m (compLens (Lens.id n) μ_n))),
    compAssocInv_natural]
  simp only [lens_assoc, compLens_comp]

private theorem distrCompAssoc_mid2 {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    (assocR6 m n).comp ((assocBraid ℵ).comp ((assocReassoc m n).comp
        (compLens ((compAssocInv m m m).comp ((compLens μ_m (Lens.id m)).comp μ_m))
          ((compAssocInv n n n).comp ((compLens μ_n (Lens.id n)).comp μ_n))))) =
      (assocR6 m n).comp
        ((compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))).comp
          ((compAssocInv m m (n ◃ (n ◃ (m ◃ n)))).comp
            ((compLens μ_m ((compAssocInv n n (m ◃ n)).comp (assocDL2Rhs μ_n ℵ))).comp
              ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))))) := by
  rw [assocBraid_def, assocReassoc_def, assocDL2Rhs_def]
  have h_reassoc : ((compLens (Lens.id m) (compAssocInv m m (n ◃ (n ◃ n)))).comp
        (compAssocInv m (m ◃ m) (n ◃ (n ◃ n)))).comp
          (compLens ((compAssocInv m m m).comp ((compLens μ_m (Lens.id m)).comp μ_m))
            ((compAssocInv n n n).comp ((compLens μ_n (Lens.id n)).comp μ_n))) =
      (compAssocInv m m (m ◃ (n ◃ (n ◃ n)))).comp
        ((compLens μ_m (compLens (Lens.id m)
          ((compAssocInv n n n).comp (compLens μ_n (Lens.id n))))).comp
          ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) := by
    have hsplit : compLens ((compAssocInv m m m).comp ((compLens μ_m (Lens.id m)).comp μ_m))
          ((compAssocInv n n n).comp ((compLens μ_n (Lens.id n)).comp μ_n)) =
        (compLens (compAssocInv m m m) (Lens.id (n ◃ (n ◃ n)))).comp
          ((compLens (compLens μ_m (Lens.id m))
            ((compAssocInv n n n).comp (compLens μ_n (Lens.id n)))).comp
            (compLens μ_m μ_n)) := by
      simp only [compLens_comp, lens_id_comp, lens_assoc]
    rw [hsplit]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv m (m ◃ m) (n ◃ (n ◃ n)))
          (compLens (compAssocInv m m m) (Lens.id (n ◃ (n ◃ n)))),
      ← Lens.comp_assoc (compLens (Lens.id m) (compAssocInv m m (n ◃ (n ◃ n))))
        ((compAssocInv m (m ◃ m) (n ◃ (n ◃ n))).comp
          (compLens (compAssocInv m m m) (Lens.id (n ◃ (n ◃ n))))),
      ← compAssocInv_pentagon m m m (n ◃ (n ◃ n))]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compAssocInv (m ◃ m) m (n ◃ (n ◃ n))),
      ← compAssocInv_natural μ_m (Lens.id m)
        ((compAssocInv n n n).comp (compLens μ_n (Lens.id n)))]
    simp only [lens_assoc]
  simp only [lens_assoc]
  have h_reassoc' := h_reassoc
  simp only [lens_assoc] at h_reassoc'
  rw [h_reassoc']
  have h_comm : (compLens (Lens.id m) (compLens (Lens.id m)
        (compLens (Lens.id n) (swGen ℵ n)))).comp
        ((compLens (Lens.id m) (compLens (Lens.id m) (swGen ℵ (n ◃ n)))).comp
          ((compAssocInv m m (m ◃ (n ◃ (n ◃ n)))).comp
            (compLens μ_m (compLens (Lens.id m)
              ((compAssocInv n n n).comp (compLens μ_n (Lens.id n))))))) =
      (compAssocInv m m (n ◃ (n ◃ (m ◃ n)))).comp
        (compLens μ_m ((compAssocInv n n (m ◃ n)).comp
          ((compAssoc n n (m ◃ n)).comp
            ((compLens (Lens.id n) (swGen ℵ n)).comp
              ((swGen ℵ (n ◃ n)).comp
                ((compLens (Lens.id m) (compAssocInv n n n)).comp
                  (compLens (Lens.id m) (compLens μ_n (Lens.id n))))))))) := by
    rw [← Lens.comp_assoc (compAssocInv n n (m ◃ n)) (compAssoc n n (m ◃ n)),
      compAssocInv_comp_compAssoc, Lens.id_comp,
      ← Lens.comp_assoc
        (compLens (Lens.id m) (compLens (Lens.id m) (compLens (Lens.id n) (swGen ℵ n)))),
      ← compLens_comp_id_left (compLens (Lens.id m) _) (compLens (Lens.id m) _),
      ← compLens_comp_id_left (compLens (Lens.id n) (swGen ℵ n)) (swGen ℵ (n ◃ n)),
      ← Lens.comp_assoc, compAssocInv_natural, compLens_id]
    simp only [lens_assoc, compLens_comp, lens_id_comp, lens_comp_id]
  have h_comm_tail := congrArg
    (fun K ↦ K.comp ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) h_comm
  simp only [lens_assoc] at h_comm_tail ⊢
  rw [h_comm_tail]

private theorem distrCompAssoc_rhs {m : Poly.{ℓ₀, m₀, κ₀}} {n : Poly.{ℓ₁, m₁, κ₁}}
    (μ_m : (m ◃ m) ⇆ m) (μ_n : (n ◃ n) ⇆ n) (ℵ : (n ◃ m) ⇆ (m ◃ n)) :
    (assocR6 m n).comp
        ((compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))).comp
          ((compAssocInv m m (n ◃ (n ◃ (m ◃ n)))).comp
            ((compLens μ_m ((compAssocInv n n (m ◃ n)).comp
              ((compLens μ_n (Lens.id (m ◃ n))).comp (swGen ℵ n)))).comp
              ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))))) =
      (compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp
        (distrCompMonadMul μ_m μ_n ℵ) := by
  have h_prefix :
      (compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp (compAssoc m n (m ◃ n)) =
        (assocR6 m n).comp
          ((compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))).comp
            ((compAssocInv m m (n ◃ (n ◃ (m ◃ n)))).comp
              (compLens μ_m ((compAssocInv n n (m ◃ n)).comp
                (compLens μ_n (Lens.id (m ◃ n))))))) := by
    rw [assocR6_def, distrCompMonadMul_def, compLens_comp_id_right, Lens.comp_assoc,
      compAssoc_natural, ← Lens.comp_assoc, distrMiddleSwap_whisker_right ℵ (m ◃ n)]
    simp only [lens_assoc]
    rw [compLens_comp_id_left ((compLens (Lens.id n) (compAssoc m n (m ◃ n))))
      (swGen ℵ (n ◃ (m ◃ n)))]
    simp only [lens_assoc]
    rw [← Lens.comp_assoc (compLens (Lens.id m) (compLens (Lens.id m) _)),
      compAssocInv_natural, compLens_id]
    simp only [lens_assoc, compLens_comp, lens_id_comp]
  have hM_exp : distrCompMonadMul μ_m μ_n ℵ =
      (compAssoc m n (m ◃ n)).comp
        ((compLens (Lens.id m) (swGen ℵ n)).comp
          ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) := by
    rw [distrCompMonadMul_def, distrMiddleSwap_eq_swGen]; simp only [lens_assoc]
  have hM2 : (compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp
        (distrCompMonadMul μ_m μ_n ℵ) =
      ((compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp
        (compAssoc m n (m ◃ n))).comp
          ((compLens (Lens.id m) (swGen ℵ n)).comp
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))) :=
    (congrArg ((compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp ·) hM_exp).trans
      (lens_assoc _ _ _).symm
  rw [hM2, h_prefix]
  simp only [lens_assoc]
  rw [← Lens.comp_assoc
      (compLens μ_m ((compAssocInv n n (m ◃ n)).comp (compLens μ_n (Lens.id (m ◃ n)))))
      (compLens (Lens.id m) (swGen ℵ n)),
    compLens_comp, Lens.comp_id, Lens.comp_assoc]

private def distrCompAssoc {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hm : IsPolyMonad m η_m μ_m) (hn : IsPolyMonad n η_n μ_n)
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) :
    LensHomotopy
      ((compAssoc (m ◃ n) (m ◃ n) (m ◃ n)).comp
        ((compLens (Lens.id (m ◃ n)) (distrCompMonadMul μ_m μ_n ℵ)).comp
           (distrCompMonadMul μ_m μ_n ℵ)))
      ((compLens (distrCompMonadMul μ_m μ_n ℵ) (Lens.id (m ◃ n))).comp
        (distrCompMonadMul μ_m μ_n ℵ)) :=
  let e_step1 :=
    (LensHomotopy.ofEq (distrCompAssoc_lhs1 μ_m μ_n ℵ)).trans <|
      LensHomotopy.whiskerLeft (assocR6 m n) <|
        LensHomotopy.whiskerRight
          (compLensHomotopy (LensHomotopy.refl (Lens.id m)) <|
            LensHomotopy.whiskerLeft (compLens (Lens.id n) (compLens (Lens.id m) (swGen ℵ n))) <|
              LensHomotopy.whiskerLeft (compLens (Lens.id n) (compAssocInv m m (n ◃ n))) <|
                LensHomotopy.whiskerRight (swGenDL1 hℵ (n ◃ n))
                  (compLens (Lens.id m) (compLens (Lens.id n) μ_n)))
          ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))
  let e_assoc_m : LensHomotopy ((compLens (Lens.id m) μ_m).comp μ_m)
      ((compAssocInv m m m).comp ((compLens μ_m (Lens.id m)).comp μ_m)) :=
    (LensHomotopy.ofEq
      (by rw [← Lens.comp_assoc, compAssocInv_comp_compAssoc, Lens.id_comp])).trans
        (LensHomotopy.whiskerLeft (compAssocInv m m m) hm.assoc)
  let e_assoc_n : LensHomotopy ((compLens (Lens.id n) μ_n).comp μ_n)
      ((compAssocInv n n n).comp ((compLens μ_n (Lens.id n)).comp μ_n)) :=
    (LensHomotopy.ofEq
      (by rw [← Lens.comp_assoc, compAssocInv_comp_compAssoc, Lens.id_comp])).trans
        (LensHomotopy.whiskerLeft (compAssocInv n n n) hn.assoc)
  let e_step2 :=
    LensHomotopy.whiskerLeft (assocR6 m n) <|
      LensHomotopy.whiskerLeft (assocBraid ℵ) <|
        LensHomotopy.whiskerLeft (assocReassoc m n) <|
          compLensHomotopy e_assoc_m e_assoc_n
  let e_step3 :=
    LensHomotopy.whiskerLeft (assocR6 m n) <|
      LensHomotopy.whiskerLeft (compLens (Lens.id m) (swGen ℵ (n ◃ (m ◃ n)))) <|
        LensHomotopy.whiskerLeft (compAssocInv m m (n ◃ (n ◃ (m ◃ n)))) <|
          LensHomotopy.whiskerRight
            (compLensHomotopy (LensHomotopy.refl μ_m)
              (LensHomotopy.whiskerLeft (compAssocInv n n (m ◃ n)) (swGenDL2 hℵ n).symm))
            ((compAssocInv m m (n ◃ n)).comp (compLens μ_m μ_n))
  e_step1.trans
    ((LensHomotopy.ofEq (distrCompAssoc_mid1 μ_m μ_n ℵ)).trans
      (e_step2.trans
        ((LensHomotopy.ofEq (distrCompAssoc_mid2 μ_m μ_n ℵ)).trans
          (e_step3.trans (LensHomotopy.ofEq (distrCompAssoc_rhs μ_m μ_n ℵ))))))

end BeckCompositeMonadHelpers

/-- Beck's composite polynomial monad theorem: given polynomial monads `(m, η_m, μ_m)` and
`(n, η_n, μ_n)` together with a 1-dimensional distributive law `ℵ : (n ◃ m) ⇆ (m ◃ n)` of `m` over
`n`, the substitution composite `m ◃ n` inherits a canonical polynomial monad structure with unit
`distrCompMonadUnit η_m η_n` and multiplication `distrCompMonadMul μ_m μ_n ℵ`. -/
def distrCompPolyMonad {m : Poly.{ℓ₀, m₀, κ₀}} {η_m : unitPoly ⇆ m} {μ_m : (m ◃ m) ⇆ m}
    {n : Poly.{ℓ₁, m₁, κ₁}} {η_n : unitPoly ⇆ n} {μ_n : (n ◃ n) ⇆ n} {ℵ : (n ◃ m) ⇆ (m ◃ n)}
    (hm : IsPolyMonad m η_m μ_m) (hn : IsPolyMonad n η_n μ_n)
    (hℵ : IsDistributiveLaw m η_m μ_m n η_n μ_n ℵ) :
    IsPolyMonad (m ◃ n) (distrCompMonadUnit η_m η_n) (distrCompMonadMul μ_m μ_n ℵ) where
  unitLeft := distrCompUnitLeft hm hn hℵ
  unitRight := distrCompUnitRight hm hn hℵ
  assoc := distrCompAssoc hm hn hℵ

end Papers.arxiv_2409_19176
end
