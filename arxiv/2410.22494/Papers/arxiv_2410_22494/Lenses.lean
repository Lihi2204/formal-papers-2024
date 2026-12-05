module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Barbarossa, "An excursion into
   Dialectica and Differentiation", arXiv:2410.22494, https://arxiv.org/abs/2410.22494. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Dialectica.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Lens Categories, Euclidean Lenses, and Full-Subobject Dialectica Categories

This module formalizes the categorical lens constructions and their comparison with de Paiva's
Dialectica category from Sections 3, 4, and the Appendix of Barbarossa (`arXiv:2410.22494`),
building directly on Mathlib's `CategoryTheory.Dial` and pullback API.

## Main declarations

* `Papers.«arxiv-2410.22494».Lens`, `Papers.«arxiv-2410.22494».Lens.Hom`,
  `Papers.«arxiv-2410.22494».Lens.instCategory`: the category $\mathrm{Lens}(\mathcal{L})$ of
  dependent (pullback-span) lenses over a category with pullbacks (Definition 3.2, Proposition A.1).
* `Papers.«arxiv-2410.22494».Lens.isPullback_lensComp`: the pullback pasting lemma behind lens
  composition (Proposition A.1, Figure `fig:lens_cat`).
* `Papers.«arxiv-2410.22494».isPullback_prod_map_comp`: the technical product-pullback lemma
  justifying composition in $\mathcal{E}\mathrm{Lens}(\mathcal{L})$ (Lemma A.2, Figure
  `fig:tec_lemma`).
* `Papers.«arxiv-2410.22494».ELens`, `Papers.«arxiv-2410.22494».ELens.Hom`,
  `Papers.«arxiv-2410.22494».ELens.instCategory`, `Papers.«arxiv-2410.22494».ELens.toLens`: the
  category $\mathcal{E}\mathrm{Lens}(\mathcal{L})$ of Euclidean lenses over a category with binary
  products and its full and faithful embedding into $\mathrm{Lens}(\mathcal{L})$ (Definition 3.3).
* `Papers.«arxiv-2410.22494».EDial`, `Papers.«arxiv-2410.22494».ELens.toEDial`,
  `Papers.«arxiv-2410.22494».EDial.toELens`, `Papers.«arxiv-2410.22494».ELens.toDial`,
  `Papers.«arxiv-2410.22494».EDial.toDial`: the full-subobject Dialectica category
  $\mathcal{E}\mathrm{Dial}(\mathcal{L})$, the functor
  $G : \mathcal{E}\mathrm{Lens}(\mathcal{L}) \to \mathrm{Dial}(\mathcal{L})$ (Proposition 4.3),
  the strict isomorphism $G : \mathcal{E}\mathrm{Lens}(\mathcal{L}) \cong
  \mathcal{E}\mathrm{Dial}(\mathcal{L})$ (Proposition 4.4), and the diagram characterization of
  morphisms in `CategoryTheory.Dial` (Definition 4.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22494

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ### 1. Category of lenses `Lens L` (Definition 3.2, Proposition A.1) -/

section DependentLenses

variable (L : Type u) [Category.{v} L]

/-- An object of the category $\mathrm{Lens}(\mathcal{L})$ (Definition 3.2): an arrow
$p : \alpha \to A$ in $\mathcal{L}$, viewed as a fibre bundle over the base $A$. -/
@[ext]
structure Lens where
  /-- The base object $A$ of the bundle. -/
  base : L
  /-- The total object $\alpha$ of the bundle. -/
  total : L
  /-- The bundle projection $p : \alpha \to A$. -/
  proj : total ⟶ base

variable {L}

/-- A morphism in $\mathrm{Lens}(\mathcal{L})$ from $p : \alpha \to A$ to $q : \beta \to B$
(Definition 3.2) when $\mathcal{L}$ has pullbacks: a base morphism $f : A \to B$ together with a
backward morphism $F : f^*\beta \to \alpha$ over $A$, i.e. $F \gg p = f^*q$. -/
structure Lens.Hom [HasPullbacks L] (p q : Lens L) where
  /-- The forward base morphism $f : A \to B$. -/
  baseMap : p.base ⟶ q.base
  /-- The backward morphism $F : f^*\beta \to \alpha$ from the pullback of $q$ along $f$. -/
  backMap : pullback baseMap q.proj ⟶ p.total
  /-- Commutation of the left triangle $F \gg p = f^*q$ in Figure `fig:diag_lenses`. -/
  comm : backMap ≫ p.proj = pullback.fst baseMap q.proj := by cat_disch

attribute [reassoc (attr := simp)] Lens.Hom.comm

namespace Lens

variable [HasPullbacks L]

omit [HasPullbacks L] in
/-- Equal left legs yield equal pullback objects. -/
theorem pullback_eq {A B C : L} {f g : A ⟶ B} {q : C ⟶ B}
    [HasPullback f q] [HasPullback g q] (h : f = g) :
    pullback f q = pullback g q := by
  subst h
  rfl

omit [HasPullbacks L] in
private theorem eqToHom_pullback_fst {A B C : L} {f g : A ⟶ B} {q : C ⟶ B}
    [HasPullback f q] [HasPullback g q] (h : f = g) :
    eqToHom (pullback_eq (q := q) h) ≫ pullback.fst g q = pullback.fst f q := by
  subst h
  simp

omit [HasPullbacks L] in
private theorem eqToHom_pullback_snd {A B C : L} {f g : A ⟶ B} {q : C ⟶ B}
    [HasPullback f q] [HasPullback g q] (h : f = g) :
    eqToHom (pullback_eq (q := q) h) ≫ pullback.snd g q = pullback.snd f q := by
  subst h
  simp

/-- Construct a `Lens.Hom` from any arbitrary pullback square witnessing $f^*\beta$ together with
a backward morphism $F : P \to \alpha$ commuting with the projection $p$ (Figure
`fig:diag_lenses`). -/
@[expose] def Hom.ofIsPullback {p q : Lens L} {P : L}
    (f : p.base ⟶ q.base) (pbFst : P ⟶ p.base) (pbSnd : P ⟶ q.total)
    (hpb : IsPullback pbFst pbSnd f q.proj) (F : P ⟶ p.total) (hF : F ≫ p.proj = pbFst) :
    Lens.Hom p q where
  baseMap := f
  backMap := hpb.isoPullback.inv ≫ F
  comm := by
    rw [Category.assoc, hF]
    exact hpb.isoPullback_inv_fst

/-- Definitional unfolding of `Lens.Hom.ofIsPullback` on `baseMap`. -/
@[simp]
theorem Hom.ofIsPullback_baseMap {p q : Lens L} {P : L}
    (f : p.base ⟶ q.base) (pbFst : P ⟶ p.base) (pbSnd : P ⟶ q.total)
    (hpb : IsPullback pbFst pbSnd f q.proj) (F : P ⟶ p.total) (hF : F ≫ p.proj = pbFst) :
    (Hom.ofIsPullback f pbFst pbSnd hpb F hF).baseMap = f := rfl

/-- Definitional unfolding of `Lens.Hom.ofIsPullback` on `backMap`. -/
@[simp]
theorem Hom.ofIsPullback_backMap {p q : Lens L} {P : L}
    (f : p.base ⟶ q.base) (pbFst : P ⟶ p.base) (pbSnd : P ⟶ q.total)
    (hpb : IsPullback pbFst pbSnd f q.proj) (F : P ⟶ p.total) (hF : F ≫ p.proj = pbFst) :
    (Hom.ofIsPullback f pbFst pbSnd hpb F hF).backMap = hpb.isoPullback.inv ≫ F := rfl

/-- Extensionality for morphisms in `Lens L`: equal base maps and compatible backward maps under
`eqToHom` on the pullback vertex imply equality of lens morphisms. -/
theorem Hom.ext {p q : Lens L} {x y : Lens.Hom p q}
    (hbase : x.baseMap = y.baseMap)
    (hback : eqToHom (pullback_eq (q := q.proj) hbase.symm) ≫ x.backMap = y.backMap) : x = y := by
  cases x
  cases y
  dsimp at hbase
  subst hbase
  simpa using hback

omit [HasPullbacks L] in
/-- Pullback pasting lemma for lens composition (Proposition A.1, left diagram of Figure
`fig:lens_cat`): given pullback squares for $(f, q)$ and $(g, r)$, and a backward map
$G : g^*\gamma \to \beta$ over $B$, the pullback of $\overline{f}$ and $G$ yields a pullback square
for $(f \gg g, r)$. -/
theorem isPullback_lensComp {p q r : Lens L} {P Q R : L}
    {f : p.base ⟶ q.base} {g : q.base ⟶ r.base}
    {fPull : P ⟶ p.base} {fBar : P ⟶ q.total}
    {gPull : Q ⟶ q.base} {gBar : Q ⟶ r.total}
    {G : Q ⟶ q.total}
    {kLeft : R ⟶ P} {kRight : R ⟶ Q}
    (hpb₁ : IsPullback fPull fBar f q.proj)
    (hpb₂ : IsPullback gPull gBar g r.proj)
    (hG : G ≫ q.proj = gPull)
    (hpbTop : IsPullback kLeft kRight fBar G) :
    IsPullback (kLeft ≫ fPull) (kRight ≫ gBar) (f ≫ g) r.proj := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (kLeft ≫ fPull) (kRight ≫ gBar) ?_) ?_
  · calc
      (kLeft ≫ fPull) ≫ f ≫ g = kLeft ≫ (fPull ≫ f) ≫ g := by simp [Category.assoc]
      _ = kLeft ≫ (fBar ≫ q.proj) ≫ g := by rw [hpb₁.w]
      _ = (kLeft ≫ fBar) ≫ q.proj ≫ g := by simp [Category.assoc]
      _ = (kRight ≫ G) ≫ q.proj ≫ g := by rw [hpbTop.w]
      _ = kRight ≫ (G ≫ q.proj) ≫ g := by simp [Category.assoc]
      _ = kRight ≫ gPull ≫ g := by rw [hG]
      _ = kRight ≫ gBar ≫ r.proj := by rw [hpb₂.w]
      _ = (kRight ≫ gBar) ≫ r.proj := by simp [Category.assoc]
  · refine PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      (fun s m hm₁ hm₂ => ?_)
    · have hQ : (s.fst ≫ f) ≫ g = s.snd ≫ r.proj := by
        simpa [Category.assoc] using s.condition
      let uQ : s.pt ⟶ Q := hpb₂.lift (s.fst ≫ f) s.snd hQ
      have hP : s.fst ≫ f = (uQ ≫ G) ≫ q.proj := by
        rw [Category.assoc, hG]
        exact (hpb₂.lift_fst (s.fst ≫ f) s.snd hQ).symm
      let uP : s.pt ⟶ P := hpb₁.lift s.fst (uQ ≫ G) hP
      exact hpbTop.lift uP uQ (hpb₁.lift_snd s.fst (uQ ≫ G) hP)
    · dsimp
      rw [← Category.assoc, hpbTop.lift_fst, hpb₁.lift_fst]
    · dsimp
      rw [← Category.assoc, hpbTop.lift_snd, hpb₂.lift_snd]
    · have hmQ_fst : (m ≫ kRight) ≫ gPull = s.fst ≫ f := by
        calc
          (m ≫ kRight) ≫ gPull = m ≫ kRight ≫ G ≫ q.proj := by rw [← hG, Category.assoc]
          _ = m ≫ (kRight ≫ G) ≫ q.proj := by simp [Category.assoc]
          _ = m ≫ (kLeft ≫ fBar) ≫ q.proj := by rw [← hpbTop.w]
          _ = m ≫ kLeft ≫ fBar ≫ q.proj := by simp [Category.assoc]
          _ = m ≫ kLeft ≫ fPull ≫ f := by rw [← hpb₁.w]
          _ = (m ≫ kLeft ≫ fPull) ≫ f := by simp [Category.assoc]
          _ = s.fst ≫ f := by rw [hm₁]
      have hmQ_snd : (m ≫ kRight) ≫ gBar = s.snd := by
        rw [Category.assoc, hm₂]
      apply hpbTop.hom_ext
      · rw [hpbTop.lift_fst]
        apply hpb₁.hom_ext
        · rw [hpb₁.lift_fst, Category.assoc]
          exact hm₁
        · rw [hpb₁.lift_snd, Category.assoc, hpbTop.w, ← Category.assoc]
          congr 1
          apply hpb₂.hom_ext
          · rw [hpb₂.lift_fst]; exact hmQ_fst
          · rw [hpb₂.lift_snd]; exact hmQ_snd
      · rw [hpbTop.lift_snd]
        apply hpb₂.hom_ext
        · rw [hpb₂.lift_fst]; exact hmQ_fst
        · rw [hpb₂.lift_snd]; exact hmQ_snd

/-- Comparison morphism `pullback (f ≫ g) r ⟶ pullback f q` induced by a backward morphism
`G : pullback g r ⟶ β` over `q`. -/
@[expose] def compLift {A B C β γ : L} {q : β ⟶ B} {r : γ ⟶ C}
    (f : A ⟶ B) (g : B ⟶ C) (G : pullback g r ⟶ β) (hG : G ≫ q = pullback.fst g r) :
    pullback (f ≫ g) r ⟶ pullback f q :=
  pullback.lift
    (pullback.fst (f ≫ g) r)
    (pullback.lift
      (pullback.fst (f ≫ g) r ≫ f)
      (pullback.snd (f ≫ g) r)
      (by simp [pullback.condition]) ≫ G)
    (by simp [hG])

/-- Unfolding of `compLift` followed by `pullback.fst`. -/
@[reassoc (attr := simp)]
theorem compLift_fst {A B C β γ : L} {q : β ⟶ B} {r : γ ⟶ C}
    (f : A ⟶ B) (g : B ⟶ C) (G : pullback g r ⟶ β) (hG : G ≫ q = pullback.fst g r) :
    compLift f g G hG ≫ pullback.fst f q = pullback.fst (f ≫ g) r := by
  simp [compLift]

/-- Unfolding of `compLift` followed by `pullback.snd`. -/
@[reassoc (attr := simp)]
theorem compLift_snd {A B C β γ : L} {q : β ⟶ B} {r : γ ⟶ C}
    (f : A ⟶ B) (g : B ⟶ C) (G : pullback g r ⟶ β) (hG : G ≫ q = pullback.fst g r) :
    compLift f g G hG ≫ pullback.snd f q =
      pullback.lift
        (pullback.fst (f ≫ g) r ≫ f)
        (pullback.snd (f ≫ g) r)
        (by simp [pullback.condition]) ≫ G := by
  simp [compLift]

/-- Identity morphism on an object `p : Lens L` (Definition 3.2, right diagram of Figure
`fig:lens_cat`). -/
@[expose] def idHom (p : Lens L) : Lens.Hom p p where
  baseMap := 𝟙 p.base
  backMap := pullback.snd (𝟙 p.base) p.proj
  comm := by simpa using (pullback.condition (f := 𝟙 p.base) (g := p.proj)).symm

/-- Composition of morphisms in `Lens L` (Definition 3.2, Proposition A.1). -/
@[expose] def compHom {p q r : Lens L} (φ : Lens.Hom p q) (ψ : Lens.Hom q r) :
    Lens.Hom p r where
  baseMap := φ.baseMap ≫ ψ.baseMap
  backMap := compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm ≫ φ.backMap
  comm := by simp

/-- Category structure data on `Lens L` (Definition 3.2). -/
instance instCategoryStruct : CategoryStruct (Lens L) where
  Hom := Lens.Hom
  id := idHom
  comp := compHom

@[simp]
theorem id_baseMap (p : Lens L) : (𝟙 p : p ⟶ p).baseMap = 𝟙 p.base := rfl

@[simp]
theorem id_backMap (p : Lens L) :
    (𝟙 p : p ⟶ p).backMap = pullback.snd (𝟙 p.base) p.proj := rfl

@[simp]
theorem comp_baseMap {p q r : Lens L} (φ : p ⟶ q) (ψ : q ⟶ r) :
    (φ ≫ ψ).baseMap = φ.baseMap ≫ ψ.baseMap := rfl

@[simp]
theorem comp_backMap {p q r : Lens L} (φ : p ⟶ q) (ψ : q ⟶ r) :
    (φ ≫ ψ).backMap = compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm ≫ φ.backMap := rfl

/-- The category instance on `Lens L` (Proposition A.1, `prop:lens_well_def`). -/
instance instCategory : Category (Lens L) where
  id_comp {p q} φ := by
    refine Hom.ext (Category.id_comp φ.baseMap) ?_
    change eqToHom (pullback_eq (q := q.proj) (Category.id_comp φ.baseMap).symm) ≫
      compLift (𝟙 p.base) φ.baseMap φ.backMap φ.comm ≫ pullback.snd (𝟙 p.base) p.proj = φ.backMap
    rw [compLift_snd]
    have hcond : (pullback.fst (𝟙 p.base ≫ φ.baseMap) q.proj ≫ 𝟙 p.base) ≫ φ.baseMap =
        pullback.snd (𝟙 p.base ≫ φ.baseMap) q.proj ≫ q.proj := by
      simpa [Category.comp_id, Category.id_comp] using
        (pullback.condition (f := 𝟙 p.base ≫ φ.baseMap) (g := q.proj))
    have hlift :
        eqToHom (pullback_eq (q := q.proj) (Category.id_comp φ.baseMap).symm) ≫
          pullback.lift
            (pullback.fst (𝟙 p.base ≫ φ.baseMap) q.proj ≫ 𝟙 p.base)
            (pullback.snd (𝟙 p.base ≫ φ.baseMap) q.proj) hcond =
          𝟙 (pullback φ.baseMap q.proj) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id,
          eqToHom_pullback_fst (Category.id_comp φ.baseMap).symm, Category.id_comp]
      · rw [Category.assoc, pullback.lift_snd,
          eqToHom_pullback_snd (Category.id_comp φ.baseMap).symm, Category.id_comp]
    rw [← Category.assoc, hlift, Category.id_comp]
  comp_id {p q} φ := by
    refine Hom.ext (Category.comp_id φ.baseMap) ?_
    have hid : pullback.snd (𝟙 q.base) q.proj ≫ q.proj = pullback.fst (𝟙 q.base) q.proj := by
      simpa using (pullback.condition (f := 𝟙 q.base) (g := q.proj)).symm
    change eqToHom (pullback_eq (q := q.proj) (Category.comp_id φ.baseMap).symm) ≫
      compLift φ.baseMap (𝟙 q.base) (pullback.snd (𝟙 q.base) q.proj) hid ≫
        φ.backMap = φ.backMap
    have hlift :
        eqToHom (pullback_eq (q := q.proj) (Category.comp_id φ.baseMap).symm) ≫
          compLift φ.baseMap (𝟙 q.base) (pullback.snd (𝟙 q.base) q.proj) hid =
          𝟙 (pullback φ.baseMap q.proj) := by
      apply pullback.hom_ext
      · rw [Category.assoc, compLift_fst,
          eqToHom_pullback_fst (Category.comp_id φ.baseMap).symm, Category.id_comp]
      · rw [Category.assoc, compLift_snd, pullback.lift_snd,
          eqToHom_pullback_snd (Category.comp_id φ.baseMap).symm, Category.id_comp]
    rw [← Category.assoc, hlift, Category.id_comp]
  assoc {p q r s} φ ψ χ := by
    refine Hom.ext (Category.assoc φ.baseMap ψ.baseMap χ.baseMap) ?_
    have hψχ : (compLift ψ.baseMap χ.baseMap χ.backMap χ.comm ≫ ψ.backMap) ≫ q.proj =
        pullback.fst (ψ.baseMap ≫ χ.baseMap) s.proj := by simp
    change eqToHom (pullback_eq (q := s.proj) (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
      compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
        compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm ≫ φ.backMap =
      compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
        (compLift ψ.baseMap χ.baseMap χ.backMap χ.comm ≫ ψ.backMap) hψχ ≫ φ.backMap
    have hlift :
        eqToHom (pullback_eq (q := s.proj) (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
          compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
            compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm =
          compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
            (compLift ψ.baseMap χ.baseMap χ.backMap χ.comm ≫ ψ.backMap) hψχ := by
      apply pullback.hom_ext
      · simp only [Category.assoc, compLift_fst]
        exact eqToHom_pullback_fst (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm
      · simp only [Category.assoc, compLift_snd]
        have hmid :
            eqToHom (pullback_eq (q := s.proj)
              (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
              pullback.lift
                (pullback.fst (φ.baseMap ≫ ψ.baseMap) r.proj ≫ φ.baseMap)
                (pullback.snd (φ.baseMap ≫ ψ.baseMap) r.proj)
                (by simp [pullback.condition]) =
            pullback.lift
              (pullback.fst (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) s.proj ≫ φ.baseMap)
              (pullback.snd (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) s.proj)
              (by simp [pullback.condition]) ≫
            compLift ψ.baseMap χ.baseMap χ.backMap χ.comm := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst]
            rw [compLift_fst_assoc, compLift_fst, pullback.lift_fst]
            rw [← Category.assoc (eqToHom _)]
            congr 1
            exact eqToHom_pullback_fst (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm
          · simp only [Category.assoc, pullback.lift_snd, compLift_snd]
            have hmid2 :
                eqToHom (pullback_eq (q := s.proj)
                  (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
                pullback.lift (f := χ.baseMap) (g := s.proj)
                  (pullback.fst ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj ≫
                    φ.baseMap ≫ ψ.baseMap)
                  (pullback.snd ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj)
                  (by simpa [Category.assoc] using
                    (pullback.condition (f := (φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)
                      (g := s.proj))) =
                pullback.lift
                  (pullback.fst (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) s.proj ≫ φ.baseMap)
                  (pullback.snd (φ.baseMap ≫ ψ.baseMap ≫ χ.baseMap) s.proj)
                  (by simp [pullback.condition]) ≫
                pullback.lift (f := χ.baseMap) (g := s.proj)
                  (pullback.fst (ψ.baseMap ≫ χ.baseMap) s.proj ≫ ψ.baseMap)
                  (pullback.snd (ψ.baseMap ≫ χ.baseMap) s.proj)
                  (by simp [pullback.condition]) := by
              apply pullback.hom_ext
              · simp only [Category.assoc, pullback.lift_fst]
                rw [pullback.lift_fst_assoc, ← Category.assoc (eqToHom _),
                  eqToHom_pullback_fst (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm,
                  Category.assoc]
              · simp only [Category.assoc, pullback.lift_snd]
                exact eqToHom_pullback_snd (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm
            calc
              eqToHom (pullback_eq (q := s.proj)
                  (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
                pullback.lift (f := χ.baseMap) (g := s.proj)
                  (pullback.fst ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj ≫
                    φ.baseMap ≫ ψ.baseMap)
                  (pullback.snd ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj)
                  (by simpa [Category.assoc] using
                    (pullback.condition (f := (φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)
                      (g := s.proj))) ≫ χ.backMap
                = (eqToHom (pullback_eq (q := s.proj)
                    (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
                  pullback.lift (f := χ.baseMap) (g := s.proj)
                    (pullback.fst ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj ≫
                      φ.baseMap ≫ ψ.baseMap)
                    (pullback.snd ((φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap) s.proj)
                    (by simpa [Category.assoc] using
                      (pullback.condition (f := (φ.baseMap ≫ ψ.baseMap) ≫ χ.baseMap)
                        (g := s.proj)))) ≫ χ.backMap := by simp [Category.assoc]
              _ = _ := by rw [hmid2]; simp [Category.assoc]
        calc
          eqToHom (pullback_eq (q := s.proj)
              (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
              pullback.lift
                (pullback.fst (φ.baseMap ≫ ψ.baseMap) r.proj ≫ φ.baseMap)
                (pullback.snd (φ.baseMap ≫ ψ.baseMap) r.proj)
                (by simp [pullback.condition]) ≫ ψ.backMap
            = (eqToHom (pullback_eq (q := s.proj)
                (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
              compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
                pullback.lift
                  (pullback.fst (φ.baseMap ≫ ψ.baseMap) r.proj ≫ φ.baseMap)
                  (pullback.snd (φ.baseMap ≫ ψ.baseMap) r.proj)
                  (by simp [pullback.condition])) ≫ ψ.backMap := by simp [Category.assoc]
          _ = _ := by rw [hmid]; simp [Category.assoc]
    calc
      eqToHom (pullback_eq (q := s.proj) (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
          compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
            compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm ≫ φ.backMap
        = (eqToHom (pullback_eq (q := s.proj)
              (Category.assoc φ.baseMap ψ.baseMap χ.baseMap).symm) ≫
            compLift (φ.baseMap ≫ ψ.baseMap) χ.baseMap χ.backMap χ.comm ≫
              compLift φ.baseMap ψ.baseMap ψ.backMap ψ.comm) ≫ φ.backMap := by
          simp [Category.assoc]
      _ = compLift φ.baseMap (ψ.baseMap ≫ χ.baseMap)
            (compLift ψ.baseMap χ.baseMap χ.backMap χ.comm ≫ ψ.backMap) hψχ ≫ φ.backMap := by
          rw [hlift]

end Lens

end DependentLenses

/-! ### 2. Technical product-pullback lemma (Lemma A.2, Figure `fig:tec_lemma`) -/

section TechnicalLemma

variable {L : Type u} [Category.{v} L] [HasBinaryProducts L]

/-- **Lemma A.2** (`lm:tec_lm`, Figure `fig:tec_lemma`): In a category with binary products, given
$f : A \to B$ and $G : B \times Z \to B \times Y$ satisfying $G \gg \pi_1^{B,Y} = \pi_1^{B,Z}$,
the square with apex $A \times Z$, left leg $\langle \pi_1^{A,Z}, (f \times 1_Z) \gg G \gg
\pi_2^{B,Y} \rangle$, and right leg $f \times 1_Z$ is a pullback of
$A \times Y \xrightarrow{f \times 1_Y} B \times Y \xleftarrow{G} B \times Z$. -/
theorem isPullback_prod_map_comp {A B Y Z : L} (f : A ⟶ B) (G : B ⨯ Z ⟶ B ⨯ Y)
    (hG : G ≫ prod.fst = prod.fst) :
    IsPullback
      (prod.lift prod.fst (prod.map f (𝟙 Z) ≫ G ≫ prod.snd))
      (prod.map f (𝟙 Z))
      (prod.map f (𝟙 Y))
      G := by
  have hw :
      prod.lift prod.fst (prod.map f (𝟙 Z) ≫ G ≫ prod.snd) ≫ prod.map f (𝟙 Y) =
      prod.map f (𝟙 Z) ≫ G := by
    apply prod.hom_ext
    · simp [hG]
    · simp
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s => prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.snd))
    (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)
  · have hr : prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.snd) ≫ prod.map f (𝟙 Z) = s.snd := by
      apply prod.hom_ext
      · simp only [prod.lift_map, Category.comp_id, prod.lift_fst]
        calc
          (s.fst ≫ prod.fst) ≫ f = s.fst ≫ prod.map f (𝟙 Y) ≫ prod.fst := by simp
          _ = (s.fst ≫ prod.map f (𝟙 Y)) ≫ prod.fst := by rw [Category.assoc]
          _ = (s.snd ≫ G) ≫ prod.fst := by rw [s.condition]
          _ = s.snd ≫ prod.fst := by rw [Category.assoc, hG]
      · simp
    apply prod.hom_ext
    · simp
    · simp only [Category.assoc, prod.lift_snd]
      calc
        prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.snd) ≫ prod.map f (𝟙 Z) ≫ G ≫ prod.snd
          = (prod.lift (s.fst ≫ prod.fst) (s.snd ≫ prod.snd) ≫ prod.map f (𝟙 Z)) ≫
              G ≫ prod.snd := by simp [Category.assoc]
        _ = s.snd ≫ G ≫ prod.snd := by rw [hr]
        _ = (s.snd ≫ G) ≫ prod.snd := by rw [Category.assoc]
        _ = (s.fst ≫ prod.map f (𝟙 Y)) ≫ prod.snd := by rw [s.condition]
        _ = s.fst ≫ prod.snd := by simp
  · apply prod.hom_ext
    · simp only [prod.lift_map, Category.comp_id, prod.lift_fst]
      calc
        (s.fst ≫ prod.fst) ≫ f = s.fst ≫ prod.map f (𝟙 Y) ≫ prod.fst := by simp
        _ = (s.fst ≫ prod.map f (𝟙 Y)) ≫ prod.fst := by rw [Category.assoc]
        _ = (s.snd ≫ G) ≫ prod.fst := by rw [s.condition]
        _ = s.snd ≫ prod.fst := by rw [Category.assoc, hG]
    · simp
  · apply prod.hom_ext
    · simp only [prod.lift_fst]
      calc
        m ≫ prod.fst = m ≫ prod.lift prod.fst (prod.map f (𝟙 Z) ≫ G ≫ prod.snd) ≫ prod.fst := by
            simp
        _ = (m ≫ prod.lift prod.fst (prod.map f (𝟙 Z) ≫ G ≫ prod.snd)) ≫ prod.fst := by
            rw [Category.assoc]
        _ = s.fst ≫ prod.fst := by rw [hm₁]
    · simp only [prod.lift_snd]
      calc
        m ≫ prod.snd = m ≫ prod.map f (𝟙 Z) ≫ prod.snd := by simp
        _ = (m ≫ prod.map f (𝟙 Z)) ≫ prod.snd := by rw [Category.assoc]
        _ = s.snd ≫ prod.snd := by rw [hm₂]

/-- Standard pullback of a first projection $\pi_1 : B \times Y \to B$ along any morphism
$f : A \to B$ (Remark on lines 675–676 of the paper). -/
theorem isPullback_prod_fst {A B Y : L} (f : A ⟶ B) :
    IsPullback (prod.fst : A ⨯ Y ⟶ A) (prod.map f (𝟙 Y)) f (prod.fst : B ⨯ Y ⟶ B) := by
  have hw : (prod.fst : A ⨯ Y ⟶ A) ≫ f = prod.map f (𝟙 Y) ≫ prod.fst := by simp
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw) ?_
  refine PullbackCone.IsLimit.mk hw
    (fun s => prod.lift s.fst (s.snd ≫ prod.snd))
    (fun s => by simp)
    (fun s => by
      apply prod.hom_ext
      · simpa using s.condition
      · simp)
    (fun s m hm₁ hm₂ => by
      apply prod.hom_ext
      · simpa using hm₁
      · simpa using congrArg (· ≫ prod.snd) hm₂)

end TechnicalLemma

/-! ### 3. Euclidean lenses `ELens L` (Definition 3.3) -/

section EuclideanLenses

variable (L : Type u) [Category.{v} L]

/-- An object of the category $\mathcal{E}\mathrm{Lens}(\mathcal{L})$ of Euclidean lenses
(Definition 3.3): a pair $(A, X)$ representing the trivial bundle $\pi_1 : A \times X \to A$. -/
@[ext]
structure ELens where
  /-- The base object $A$. -/
  base : L
  /-- The fiber object $X$. -/
  fiber : L

variable {L}

/-- A morphism in $\mathcal{E}\mathrm{Lens}(\mathcal{L})$ from $(A, X)$ to $(B, Y)$
(Definition 3.3): a forward map $f : A \to B$ and a backward map $F : A \times Y \to A \times X$
preserving the base projection, $F \gg \pi_1^{A,X} = \pi_1^{A,Y}$. -/
@[ext]
structure ELens.Hom [HasBinaryProducts L] (P Q : ELens L) where
  /-- The forward base map $f : A \to B$. -/
  fwd : P.base ⟶ Q.base
  /-- The backward bundle map $F : A \times Y \to A \times X$. -/
  bwd : P.base ⨯ Q.fiber ⟶ P.base ⨯ P.fiber
  /-- Preservation of the first projection: $F \gg \pi_1^{A,X} = \pi_1^{A,Y}$. -/
  bwd_fst : bwd ≫ prod.fst = prod.fst := by cat_disch

attribute [reassoc (attr := simp)] ELens.Hom.bwd_fst

namespace ELens

variable [HasBinaryProducts L]

/-- Category structure on $\mathcal{E}\mathrm{Lens}(\mathcal{L})$ (Definition 3.3 and Remark
following it). -/
instance instCategory : Category (ELens L) where
  Hom := ELens.Hom
  id P :=
    { fwd := 𝟙 P.base
      bwd := 𝟙 (P.base ⨯ P.fiber)
      bwd_fst := Category.id_comp _ }
  comp {P Q R} φ ψ :=
    { fwd := φ.fwd ≫ ψ.fwd
      bwd := prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd) ≫ φ.bwd
      bwd_fst := by simp }
  id_comp {P Q} φ := by
    apply Hom.ext
    · exact Category.id_comp φ.fwd
    · simp only [prod.map_id_id, Category.id_comp, Category.comp_id]
      apply prod.hom_ext
      · simp
      · simp
  comp_id {P Q} φ := by
    apply Hom.ext
    · exact Category.comp_id φ.fwd
    · simp only [Category.id_comp, prod.map_snd, Category.comp_id]
      have h : prod.lift (prod.fst : P.base ⨯ Q.fiber ⟶ P.base) prod.snd =
          𝟙 (P.base ⨯ Q.fiber) := by
        apply prod.hom_ext <;> simp
      rw [h, Category.id_comp]
  assoc {P Q R S} φ ψ χ := by
    apply Hom.ext
    · exact Category.assoc φ.fwd ψ.fwd χ.fwd
    · dsimp
      rw [← Category.assoc]
      congr 1
      apply prod.hom_ext
      · simp
      · simp only [Category.assoc, prod.lift_snd]
        have hcomp :
            prod.map (φ.fwd ≫ ψ.fwd) (𝟙 S.fiber) =
            prod.map φ.fwd (𝟙 S.fiber) ≫ prod.map ψ.fwd (𝟙 S.fiber) := by
          apply prod.hom_ext <;> simp
        have hmid :
            prod.lift prod.fst (prod.map (φ.fwd ≫ ψ.fwd) (𝟙 S.fiber) ≫ χ.bwd ≫ prod.snd) ≫
              prod.map φ.fwd (𝟙 R.fiber) =
            prod.map φ.fwd (𝟙 S.fiber) ≫
              prod.lift prod.fst (prod.map ψ.fwd (𝟙 S.fiber) ≫ χ.bwd ≫ prod.snd) := by
          apply prod.hom_ext
          · simp
          · simp only [Category.assoc, prod.lift_snd, prod.map_snd, Category.comp_id]
            rw [hcomp, Category.assoc]
        rw [← Category.assoc, hmid, Category.assoc]

@[simp]
theorem id_fwd (P : ELens L) : (𝟙 P : P ⟶ P).fwd = 𝟙 P.base := rfl

@[simp]
theorem id_bwd (P : ELens L) : (𝟙 P : P ⟶ P).bwd = 𝟙 (P.base ⨯ P.fiber) := rfl

@[simp]
theorem comp_fwd {P Q R : ELens L} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (φ ≫ ψ).fwd = φ.fwd ≫ ψ.fwd := rfl

@[simp]
theorem comp_bwd {P Q R : ELens L} (φ : P ⟶ Q) (ψ : Q ⟶ R) :
    (φ ≫ ψ).bwd = prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd) ≫ φ.bwd :=
  rfl

/-- Inclusion functor $\mathcal{E}\mathrm{Lens}(\mathcal{L}) \to \mathrm{Lens}(\mathcal{L})$
sending $(A, X)$ to the trivial bundle $\pi_1 : A \times X \to A$ (Definition 3.3). -/
@[expose] def toLens [HasPullbacks L] : ELens L ⥤ Lens L where
  obj P := ⟨P.base, P.base ⨯ P.fiber, prod.fst⟩
  map {P Q} φ :=
    Lens.Hom.ofIsPullback (p := ⟨P.base, P.base ⨯ P.fiber, prod.fst⟩)
      (q := ⟨Q.base, Q.base ⨯ Q.fiber, prod.fst⟩)
      φ.fwd prod.fst (prod.map φ.fwd (𝟙 Q.fiber))
      (isPullback_prod_fst φ.fwd) φ.bwd φ.bwd_fst
  map_id P := by
    refine Lens.Hom.ext rfl ?_
    change eqToHom rfl ≫ (isPullback_prod_fst (𝟙 P.base)).isoPullback.inv ≫
      𝟙 (P.base ⨯ P.fiber) = pullback.snd (𝟙 P.base) (prod.fst : P.base ⨯ P.fiber ⟶ P.base)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    let hpb := isPullback_prod_fst (Y := P.fiber) (𝟙 P.base)
    apply prod.hom_ext
    · calc
        hpb.isoPullback.inv ≫ prod.fst = pullback.fst (𝟙 P.base) prod.fst :=
          hpb.isoPullback_inv_fst
        _ = pullback.fst (𝟙 P.base) prod.fst ≫ 𝟙 P.base := (Category.comp_id _).symm
        _ = pullback.snd (𝟙 P.base) prod.fst ≫ prod.fst := pullback.condition
    · have hsnd := congrArg (· ≫ prod.snd) hpb.isoPullback_inv_snd
      simpa [prod.map_id_id] using hsnd
  map_comp {P Q R} φ ψ := by
    refine Lens.Hom.ext rfl ?_
    let hpbPQ := isPullback_prod_fst (Y := Q.fiber) φ.fwd
    let hpbQR := isPullback_prod_fst (Y := R.fiber) ψ.fwd
    let hpbPR := isPullback_prod_fst (Y := R.fiber) (φ.fwd ≫ ψ.fwd)
    have hψcomm : (hpbQR.isoPullback.inv ≫ ψ.bwd) ≫ prod.fst =
        pullback.fst ψ.fwd (prod.fst : R.base ⨯ R.fiber ⟶ R.base) := by
      rw [Category.assoc, ψ.bwd_fst]
      exact hpbQR.isoPullback_inv_fst
    change eqToHom rfl ≫
      hpbPR.isoPullback.inv ≫
      (prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd) ≫ φ.bwd) =
      Lens.compLift φ.fwd ψ.fwd (hpbQR.isoPullback.inv ≫ ψ.bwd) hψcomm ≫
        hpbPQ.isoPullback.inv ≫ φ.bwd
    simp only [eqToHom_refl, Category.id_comp]
    have hEq :
        hpbPR.isoPullback.inv ≫
          prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd) =
        Lens.compLift φ.fwd ψ.fwd (hpbQR.isoPullback.inv ≫ ψ.bwd) hψcomm ≫
          hpbPQ.isoPullback.inv := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.lift_fst]
        rw [hpbPR.isoPullback_inv_fst, hpbPQ.isoPullback_inv_fst, Lens.compLift_fst]
      · simp only [Category.assoc, prod.lift_snd]
        have h2 := congrArg (· ≫ prod.snd) hpbPQ.isoPullback_inv_snd
        simp only [Category.assoc, prod.map_snd, Category.comp_id] at h2
        rw [h2, Lens.compLift_snd_assoc]
        have h3 : pullback.lift
            (pullback.fst (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base) ≫ φ.fwd)
            (pullback.snd (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base))
            (by simp [pullback.condition]) ≫ hpbQR.isoPullback.inv =
            hpbPR.isoPullback.inv ≫ prod.map φ.fwd (𝟙 R.fiber) := by
          apply prod.hom_ext
          · simp only [Category.assoc, hpbQR.isoPullback_inv_fst, pullback.lift_fst,
              prod.map_fst, hpbPR.isoPullback_inv_fst_assoc]
          · have hsndQR := congrArg (· ≫ prod.snd) hpbQR.isoPullback_inv_snd
            have hsndPR := congrArg (· ≫ prod.snd) hpbPR.isoPullback_inv_snd
            simp only [Category.assoc, prod.map_snd, Category.comp_id] at hsndQR hsndPR
            rw [Category.assoc, hsndQR, pullback.lift_snd_assoc, Category.assoc, prod.map_snd,
              Category.comp_id, hsndPR]
        calc
          hpbPR.isoPullback.inv ≫ prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd
            = (hpbPR.isoPullback.inv ≫ prod.map φ.fwd (𝟙 R.fiber)) ≫ ψ.bwd ≫ prod.snd :=
              (Category.assoc _ _ _).symm
          _ = (pullback.lift
                (pullback.fst (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base) ≫ φ.fwd)
                (pullback.snd (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base))
                (by simp [pullback.condition]) ≫ hpbQR.isoPullback.inv) ≫ ψ.bwd ≫ prod.snd := by
              rw [h3]
          _ = pullback.lift
                (pullback.fst (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base) ≫ φ.fwd)
                (pullback.snd (φ.fwd ≫ ψ.fwd) (prod.fst : R.base ⨯ R.fiber ⟶ R.base))
                (by simp [pullback.condition]) ≫ (hpbQR.isoPullback.inv ≫ ψ.bwd) ≫ prod.snd := by
              simp [Category.assoc]
    calc
      hpbPR.isoPullback.inv ≫
          (prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd) ≫ φ.bwd)
        = (hpbPR.isoPullback.inv ≫
            prod.lift prod.fst (prod.map φ.fwd (𝟙 R.fiber) ≫ ψ.bwd ≫ prod.snd)) ≫ φ.bwd :=
          (Category.assoc _ _ _).symm
      _ = (Lens.compLift φ.fwd ψ.fwd (hpbQR.isoPullback.inv ≫ ψ.bwd) hψcomm ≫
            hpbPQ.isoPullback.inv) ≫ φ.bwd := by rw [hEq]
      _ = Lens.compLift φ.fwd ψ.fwd (hpbQR.isoPullback.inv ≫ ψ.bwd) hψcomm ≫
            hpbPQ.isoPullback.inv ≫ φ.bwd := Category.assoc _ _ _

/-- `ELens.toLens` is faithful (Definition 3.3). -/
instance toLens_faithful [HasPullbacks L] : (toLens (L := L)).Faithful where
  map_injective {P Q} φ ψ h := by
    have hbase : φ.fwd = ψ.fwd := congrArg Lens.Hom.baseMap h
    apply Hom.ext hbase
    cases φ with | mk f F hF =>
    cases ψ with | mk g G hG =>
    simp only at hbase
    subst hbase
    dsimp [toLens, Lens.Hom.ofIsPullback] at h
    injection h with _ hback
    exact (cancel_epi (isPullback_prod_fst f).isoPullback.inv).1 hback

/-- `ELens.toLens` is full (Definition 3.3): every lens morphism between trivial bundles comes
from a unique Euclidean lens morphism. -/
instance toLens_full [HasPullbacks L] : (toLens (L := L)).Full where
  map_surjective {P Q} ψ := by
    rcases ψ with ⟨f, F, hF⟩
    dsimp [toLens] at f F hF
    let hpb := isPullback_prod_fst (A := P.base) (B := Q.base) (Y := Q.fiber) f
    refine ⟨{ fwd := f, bwd := hpb.isoPullback.hom ≫ F, bwd_fst := ?_ }, ?_⟩
    · rw [Category.assoc, hF]
      exact hpb.isoPullback_hom_fst
    · refine Lens.Hom.ext rfl ?_
      change eqToHom rfl ≫ hpb.isoPullback.inv ≫ hpb.isoPullback.hom ≫ F = F
      rw [eqToHom_refl, Category.id_comp, ← Category.assoc, hpb.isoPullback.inv_hom_id,
        Category.id_comp]

end ELens

end EuclideanLenses

/-! ### 4. Full-subobject Dialectica category `EDial L` & Propositions 4.3, 4.4 -/

section DialecticaComparison

variable (L : Type u) [Category.{v} L]

/-- The full-subobject Dialectica category $\mathcal{E}\mathrm{Dial}(\mathcal{L})$
(Proposition 4.4): objects are pairs $(A, X)$ (representing $(A, X, 1_{A \times X})$) and morphisms
from $(A, X)$ to $(B, Y)$ are unrestricted pairs $(f : A \to B, F : A \times Y \to X)$. Note that
this requires only binary products in $\mathcal{L}$, not arbitrary pullbacks. -/
@[ext]
structure EDial where
  /-- The witness/base object $A$. -/
  src : L
  /-- The counter/fiber object $X$. -/
  tgt : L

variable {L}

/-- A morphism in $\mathcal{E}\mathrm{Dial}(\mathcal{L})$ from $(A, X)$ to $(B, Y)$: a pair
$(f : A \to B, F : A \times Y \to X)$ (Proposition 4.4). -/
@[ext]
structure EDial.Hom [HasBinaryProducts L] (X Y : EDial L) where
  /-- Forward morphism $f : A \to B$. -/
  f : X.src ⟶ Y.src
  /-- Backward morphism $F : A \times Y \to X$. -/
  F : X.src ⨯ Y.tgt ⟶ X.tgt

namespace EDial

variable [HasBinaryProducts L]

/-- Category structure on $\mathcal{E}\mathrm{Dial}(\mathcal{L})$ (Proposition 4.4). -/
instance instCategory : Category (EDial L) where
  Hom := EDial.Hom
  id X := { f := 𝟙 X.src, F := prod.snd }
  comp {X Y Z} φ ψ :=
    { f := φ.f ≫ ψ.f
      F := prod.lift prod.fst (prod.map φ.f (𝟙 Z.tgt) ≫ ψ.F) ≫ φ.F }
  id_comp {X Y} φ := by
    apply Hom.ext
    · exact Category.id_comp φ.f
    · simp
  comp_id {X Y} φ := by
    apply Hom.ext
    · exact Category.comp_id φ.f
    · simp
  assoc {W X Y Z} φ ψ χ := by
    apply Hom.ext
    · exact Category.assoc φ.f ψ.f χ.f
    · dsimp
      rw [← Category.assoc]
      congr 1
      apply prod.hom_ext
      · simp
      · simp only [Category.assoc, prod.lift_snd]
        have hcomp :
            prod.map (φ.f ≫ ψ.f) (𝟙 Z.tgt) =
            prod.map φ.f (𝟙 Z.tgt) ≫ prod.map ψ.f (𝟙 Z.tgt) := by
          apply prod.hom_ext <;> simp
        have hmid :
            prod.lift prod.fst (prod.map (φ.f ≫ ψ.f) (𝟙 Z.tgt) ≫ χ.F) ≫
              prod.map φ.f (𝟙 Y.tgt) =
            prod.map φ.f (𝟙 Z.tgt) ≫
              prod.lift prod.fst (prod.map ψ.f (𝟙 Z.tgt) ≫ χ.F) := by
          apply prod.hom_ext
          · simp
          · simp only [Category.assoc, prod.lift_snd, prod.map_snd, Category.comp_id]
            rw [hcomp, Category.assoc]
        rw [← Category.assoc, hmid, Category.assoc]

@[simp]
theorem id_f (X : EDial L) : (𝟙 X : X ⟶ X).f = 𝟙 X.src := rfl

@[simp]
theorem id_F (X : EDial L) : (𝟙 X : X ⟶ X).F = prod.snd := rfl

@[simp]
theorem comp_f {X Y Z : EDial L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).f = φ.f ≫ ψ.f := rfl

@[simp]
theorem comp_F {X Y Z : EDial L} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    (φ ≫ ψ).F = prod.lift prod.fst (prod.map φ.f (𝟙 Z.tgt) ≫ ψ.F) ≫ φ.F := rfl

end EDial

/-- **Proposition 4.4** (`prop:Giso`, forward direction): the functor
$G : \mathcal{E}\mathrm{Lens}(\mathcal{L}) \to \mathcal{E}\mathrm{Dial}(\mathcal{L})$ sending
$(A, X) \mapsto (A, X)$ and $(f, F) \mapsto (f, F \gg \pi_2)$. -/
@[expose] def ELens.toEDial [HasBinaryProducts L] : ELens L ⥤ EDial L where
  obj P := ⟨P.base, P.fiber⟩
  map φ := ⟨φ.fwd, φ.bwd ≫ prod.snd⟩
  map_id _ := by
    apply EDial.Hom.ext <;> simp
  map_comp _ _ := by
    apply EDial.Hom.ext <;> simp

/-- **Proposition 4.4** (`prop:Giso`, inverse direction): the functor
$G^{-1} : \mathcal{E}\mathrm{Dial}(\mathcal{L}) \to \mathcal{E}\mathrm{Lens}(\mathcal{L})$
sending $(A, X) \mapsto (A, X)$ and $(f, F) \mapsto (f, \langle \pi_1, F \rangle)$. -/
@[expose] def EDial.toELens [HasBinaryProducts L] : EDial L ⥤ ELens L where
  obj X := ⟨X.src, X.tgt⟩
  map φ := ⟨φ.f, prod.lift prod.fst φ.F, by simp⟩
  map_id _ := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext <;> simp
  map_comp _ _ := by
    apply ELens.Hom.ext
    · rfl
    · apply prod.hom_ext <;> simp

/-- **Proposition 4.4** (`prop:Giso`): $G \ggg G^{-1} = \mathrm{id}_{\mathcal{E}\mathrm{Lens}}$. -/
theorem ELens.toEDial_comp_toELens [HasBinaryProducts L] :
    ELens.toEDial (L := L) ⋙ EDial.toELens = 𝟭 (ELens L) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun P Q φ => ?_)
  change EDial.toELens.map (ELens.toEDial.map φ) = eqToHom rfl ≫ φ ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine ELens.Hom.ext rfl ?_
  apply prod.hom_ext <;> simp [ELens.toEDial, EDial.toELens]

/-- **Proposition 4.4** (`prop:Giso`): $G^{-1} \ggg G = \mathrm{id}_{\mathcal{E}\mathrm{Dial}}$. -/
theorem EDial.toELens_comp_toEDial [HasBinaryProducts L] :
    EDial.toELens (L := L) ⋙ ELens.toEDial = 𝟭 (EDial L) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun X Y φ => ?_)
  change ELens.toEDial.map (EDial.toELens.map φ) = eqToHom rfl ≫ φ ≫ eqToHom rfl
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply EDial.Hom.ext <;> simp [ELens.toEDial, EDial.toELens]

/-- **Proposition 4.4** (`prop:Giso`): equivalence of categories
$\mathcal{E}\mathrm{Lens}(\mathcal{L}) \simeq \mathcal{E}\mathrm{Dial}(\mathcal{L})$ induced by
the strict inverse pair $(G, G^{-1})$. -/
@[expose] def ELens.equivEDial [HasBinaryProducts L] : ELens L ≌ EDial L where
  functor := ELens.toEDial
  inverse := EDial.toELens
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun φ => by
    change φ ≫ 𝟙 _ = 𝟙 _ ≫ EDial.toELens.map (ELens.toEDial.map φ)
    rw [Category.id_comp, Category.comp_id]
    refine ELens.Hom.ext rfl ?_
    apply prod.hom_ext <;> simp [ELens.toEDial, EDial.toELens])
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun φ => by
    change ELens.toEDial.map (EDial.toELens.map φ) ≫ 𝟙 _ = 𝟙 _ ≫ φ
    rw [Category.id_comp, Category.comp_id]
    apply EDial.Hom.ext <;> simp [ELens.toEDial, EDial.toELens])
  functor_unitIso_comp _ := by
    change ELens.toEDial.map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp

section FullDialectica

variable [HasFiniteProducts L] [HasPullbacks L]

/-- **Proposition 4.4** (`prop:Giso`): inclusion of $\mathcal{E}\mathrm{Dial}(\mathcal{L})$ as
the full subcategory of `CategoryTheory.Dial L` on full subobjects $(A, X, 1_{A \times X})$. -/
@[expose] def EDial.toDial : EDial L ⥤ Dial L where
  obj X := ⟨X.src, X.tgt, ⊤⟩
  map φ := ⟨φ.f, φ.F, by rw [Subobject.pullback_top, Subobject.pullback_top]⟩
  map_id _ := by
    apply Dial.hom_ext <;> rfl
  map_comp _ _ := by
    apply Dial.hom_ext <;> rfl

/-- `EDial.toDial` is faithful. -/
instance EDial.toDial_faithful : (EDial.toDial (L := L)).Faithful where
  map_injective h := EDial.Hom.ext (congrArg Dial.Hom.f h) (congrArg Dial.Hom.F h)

/-- `EDial.toDial` is full: morphisms in `Dial L` between full subobjects have no extra
constraint. -/
instance EDial.toDial_full : (EDial.toDial (L := L)).Full where
  map_surjective φ := ⟨⟨φ.f, φ.F⟩, Dial.hom_ext rfl rfl⟩

/-- The image of `EDial.toDial` consists precisely of objects of `Dial L` with full subobject
`rel = ⊤` (Proposition 4.4). -/
theorem EDial.mem_image_toDial_iff (X : Dial L) :
    (∃ Y : EDial L, EDial.toDial.obj Y = X) ↔ X.rel = ⊤ := by
  constructor
  · rintro ⟨Y, rfl⟩
    rfl
  · intro h
    refine ⟨⟨X.src, X.tgt⟩, ?_⟩
    cases X
    simp_all [EDial.toDial]

/-- **Proposition 4.3** (`prop:G`): the functor
$G : \mathcal{E}\mathrm{Lens}(\mathcal{L}) \to \mathrm{Dial}(\mathcal{L})$ sending
$\pi_1 : A \times X \to A$ to $(A, X, 1_{A \times X})$ and $(f, F)$ to $(f, F \gg \pi_2)$. -/
@[expose] def ELens.toDial : ELens L ⥤ Dial L :=
  ELens.toEDial ⋙ EDial.toDial

/-- Definitional unfolding of `ELens.toDial`. -/
theorem ELens.toDial_def :
    ELens.toDial (L := L) = ELens.toEDial ⋙ EDial.toDial := rfl

@[simp]
theorem ELens.toDial_obj (P : ELens L) :
    (ELens.toDial (L := L)).obj P = ⟨P.base, P.fiber, ⊤⟩ := rfl

@[simp]
theorem ELens.toDial_map_f {P Q : ELens L} (φ : P ⟶ Q) :
    ((ELens.toDial (L := L)).map φ).f = φ.fwd := rfl

@[simp]
theorem ELens.toDial_map_F {P Q : ELens L} (φ : P ⟶ Q) :
    ((ELens.toDial (L := L)).map φ).F = φ.bwd ≫ prod.snd := rfl

/-- **Definition 4.1** (`def:dial_cat`, Figure `fig:dial_cat`): The subobject-pullback inequality
in Mathlib's `CategoryTheory.Dial.Hom` is equivalent to the existence of a unique dotted morphism
between the two pullback subobjects commuting over $A \times Y$. -/
theorem dial_hom_le_iff_existsUnique {X Y : Dial L}
    (f : X.src ⟶ Y.src) (F : X.src ⨯ Y.tgt ⟶ X.tgt) :
    (Subobject.pullback (prod.lift prod.fst F)).obj X.rel ≤
      (Subobject.pullback (prod.map f (𝟙 Y.tgt))).obj Y.rel ↔
    ∃! u : ((Subobject.pullback (prod.lift prod.fst F)).obj X.rel : L) ⟶
        ((Subobject.pullback (prod.map f (𝟙 Y.tgt))).obj Y.rel : L),
      u ≫ ((Subobject.pullback (prod.map f (𝟙 Y.tgt))).obj Y.rel).arrow =
        ((Subobject.pullback (prod.lift prod.fst F)).obj X.rel).arrow := by
  constructor
  · intro hle
    refine ⟨Subobject.ofLE _ _ hle, Subobject.ofLE_arrow hle, fun u hu => ?_⟩
    rw [← cancel_mono ((Subobject.pullback (prod.map f (𝟙 Y.tgt))).obj Y.rel).arrow]
    exact hu.trans (Subobject.ofLE_arrow hle).symm
  · rintro ⟨u, hu, _⟩
    have h := Subobject.mk_le_mk_of_comm u hu
    simpa [Subobject.mk_arrow] using h

end FullDialectica

end DialecticaComparison

end Papers.arxiv_2410_22494
